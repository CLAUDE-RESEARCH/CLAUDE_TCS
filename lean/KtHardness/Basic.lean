import Mathlib

/-!
# Time-bounded Kolmogorov complexity: basic definitions

* `Machine`   : a deterministic time-bounded decompressor.
* `Kt M t x`  : `K^t_M(x)`, the length of a shortest program that makes `M` output `x` within `t` steps.
* `KD D x`    : plain (time-unbounded) complexity with respect to an arbitrary decompressor `D`.
-/

namespace KtHardness

/-- Binary strings. -/
abbrev Str := List Bool

/-- A deterministic time-bounded machine. `out p t x` means: on program `p`, the machine
halts within `t` steps with output `x`. -/
structure Machine where
  out : Str → ℕ → Str → Prop
  det : ∀ {p : Str} {t t' : ℕ} {x y : Str}, out p t x → out p t' y → x = y
  mono : ∀ {p : Str} {t t' : ℕ} {x : Str}, out p t x → t ≤ t' → out p t' x

/-- `K^t_M(x)`: the least length of a program on which `M` outputs `x` within `t` steps
(`⊤` if there is none). -/
noncomputable def Kt (M : Machine) (t : ℕ) (x : Str) : ℕ∞ :=
  ⨅ p : {p : Str // M.out p t x}, ((p : Str).length : ℕ∞)

/-- An arbitrary decompressor: a functional relation between programs and outputs. No
computability of any kind is assumed. -/
structure Decompressor where
  out : Str → Str → Prop
  det : ∀ {p x y : Str}, out p x → out p y → x = y

/-- Complexity with respect to an arbitrary decompressor. -/
noncomputable def KD (D : Decompressor) (x : Str) : ℕ∞ :=
  ⨅ p : {p : Str // D.out p x}, ((p : Str).length : ℕ∞)

/-- The time-unbounded decompressor underlying a machine. -/
def Machine.unbounded (M : Machine) : Decompressor where
  out p x := ∃ t, M.out p t x
  det := by
    rintro p x y ⟨t, h⟩ ⟨t', h'⟩
    exact M.det h h'

/-- Infimum over a subtype of natural-valued lengths: characterization of `≤`. -/
lemma iInf_length_le_iff {P : Str → Prop} {s : ℕ} :
    (⨅ p : {p : Str // P p}, ((p : Str).length : ℕ∞)) ≤ (s : ℕ∞) ↔ ∃ p, P p ∧ p.length ≤ s := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    have h1 : ((s + 1 : ℕ) : ℕ∞) ≤ ⨅ p : {p : Str // P p}, ((p : Str).length : ℕ∞) := by
      refine le_iInf ?_
      rintro ⟨p, hp⟩
      have := hcon p hp
      exact_mod_cast this
    have h2 := le_trans h1 h
    have h3 : s + 1 ≤ s := by exact_mod_cast h2
    omega
  · rintro ⟨p, hp, hlen⟩
    refine le_trans (iInf_le _ ⟨p, hp⟩) ?_
    exact_mod_cast hlen

lemma Kt_le_iff {M : Machine} {t : ℕ} {x : Str} {s : ℕ} :
    Kt M t x ≤ (s : ℕ∞) ↔ ∃ p, M.out p t x ∧ p.length ≤ s :=
  iInf_length_le_iff (P := fun p => M.out p t x)

lemma KD_le_iff {D : Decompressor} {x : Str} {s : ℕ} :
    KD D x ≤ (s : ℕ∞) ↔ ∃ p, D.out p x ∧ p.length ≤ s :=
  iInf_length_le_iff (P := fun p => D.out p x)

lemma KD_lt_iff {D : Decompressor} {x : Str} {s : ℕ} :
    KD D x < (s : ℕ∞) ↔ ∃ p, D.out p x ∧ p.length < s := by
  cases s with
  | zero => simp
  | succ s =>
    have : KD D x < ((s + 1 : ℕ) : ℕ∞) ↔ KD D x ≤ (s : ℕ∞) := by
      push_cast
      exact ENat.lt_add_one_iff (ENat.natCast_ne_top s)
    rw [this, KD_le_iff]
    simp

lemma Kt_mono_time {M : Machine} {t t' : ℕ} (h : t ≤ t') (x : Str) : Kt M t' x ≤ Kt M t x := by
  refine le_iInf ?_
  rintro ⟨p, hp⟩
  exact iInf_le (fun p : {p : Str // M.out p t' x} => ((p : Str).length : ℕ∞)) ⟨p, M.mono hp h⟩

lemma KD_unbounded_le_Kt (M : Machine) (t : ℕ) (x : Str) : KD M.unbounded x ≤ Kt M t x := by
  refine le_iInf ?_
  rintro ⟨p, hp⟩
  exact iInf_le (fun p : {p : Str // M.unbounded.out p x} => ((p : Str).length : ℕ∞)) ⟨p, t, hp⟩

/-- The number of strings of length `< m`, as a sigma type. -/
lemma card_short (m : ℕ) : Fintype.card (Σ i : Fin m, (Fin i → Bool)) = 2 ^ m - 1 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ i) m]
  exact Nat.geomSum_eq (le_refl 2) m |>.trans (by simp)

/-- **Counting lemma.** For an arbitrary decompressor, fewer than `2 ^ m` strings have
complexity `< m`. Stated for an injectively indexed finite family of strings. -/
lemma card_KD_lt {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Decompressor) (f : ι → Str)
    (hf : Function.Injective f) (m : ℕ) [DecidablePred fun i => KD D (f i) < (m : ℕ∞)] :
    (Finset.univ.filter fun i => KD D (f i) < (m : ℕ∞)).card < 2 ^ m := by
  classical
  -- choose a short program for every such index
  have hch : ∀ i : {i // KD D (f i) < (m : ℕ∞)}, ∃ p, D.out p (f i) ∧ p.length < m := by
    rintro ⟨i, hi⟩
    exact KD_lt_iff.mp hi
  choose g hg hlen using hch
  let F : {i // KD D (f i) < (m : ℕ∞)} → Σ i : Fin m, (Fin i → Bool) :=
    fun i => ⟨⟨(g i).length, hlen i⟩, fun j => (g i).get j⟩
  have hF : Function.Injective F := by
    intro a b hab
    have hlen_eq : (g a).length = (g b).length := by
      have := congrArg (fun z => (z.1 : ℕ)) hab
      simpa [F] using this
    have hgeq : g a = g b := by
      have h2 : List.ofFn (F a).2 = List.ofFn (F b).2 := by rw [hab]
      simpa [F] using h2
    have h1 := hg a
    rw [hgeq] at h1
    have := D.det h1 (hg b)
    exact Subtype.ext (hf this)
  have hcard := Fintype.card_le_of_injective F hF
  rw [card_short, Fintype.card_subtype] at hcard
  have hpos : 0 < 2 ^ m := by positivity
  omega

end KtHardness
