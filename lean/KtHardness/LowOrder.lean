import KtHardness.LfsrProgram

/-!
# An exact formula for the complexity with respect to perturbed machines

These are statements about abstract machines, without any computability assumption: the cost function
and the machine `V` are arbitrary. (The program-level theorem of this kind is
`NP_hardness_additive_all_times` in `VBMain`.)

Exact formula: for every machine `U` and every minimisation problem with solutions of length `b(n)`
and costs below `B(n)` there is a machine `V` with
`K_V^t(z) = B * ⌈(K_U^{t-D}(z) + 2b + 2) / B⌉ + OPT(z)` for *all* `z` and `t`.
So the residue of `K_V^t(z)` modulo `B` is the optimum. For decision problems `B = 2`: the parity
of `K_V^t(z)` decides the problem.

Barrier: hardness of this kind cannot survive an additive error as large as the complexity of
the queries: reductions from tally sets that tolerate such errors are useless.
-/

namespace KtHardness

open P

/-! ### Unique parsing of padded programs -/

lemma encBits_false_inj {w w' r r' : Str} (h : encBits w ++ false :: r = encBits w' ++ false :: r') :
    w = w' ∧ r = r' := by
  induction w generalizing w' with
  | nil =>
    cases w' with
    | nil => simpa using h
    | cons b w' => simp at h
  | cons b w ih =>
    cases w' with
    | nil => simp at h
    | cons b' w' =>
      simp only [encBits_cons, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := ih h.2
      exact ⟨by rw [h.1, h1], h2⟩

lemma replicate_false_true_inj {j j' : ℕ} {r r' : Str}
    (h : List.replicate j false ++ true :: r = List.replicate j' false ++ true :: r') :
    j = j' ∧ r = r' := by
  induction j generalizing j' with
  | zero =>
    cases j' with
    | zero => simpa using h
    | succ j' => simp [List.replicate_succ] at h
  | succ j ih =>
    cases j' with
    | zero => simp [List.replicate_succ] at h
    | succ j' =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := ih h
      exact ⟨by rw [h1], h2⟩

lemma pad_inj {p p' : Str} {j j' : ℕ}
    (h : p ++ true :: List.replicate j false = p' ++ true :: List.replicate j' false) :
    p = p' ∧ j = j' := by
  have h' := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.reverse_replicate, List.append_assoc,
    List.singleton_append] at h'
  obtain ⟨h1, h2⟩ := replicate_false_true_inj h'
  exact ⟨List.reverse_injective h2, h1⟩

/-- Programs of the perturbed machine: a solution `w`, a program `p` for `U`, and padding. -/
def padProg (w p : Str) (j : ℕ) : Str :=
  encBits w ++ false :: (p ++ true :: List.replicate j false)

lemma padProg_length (w p : Str) (j : ℕ) :
    (padProg w p j).length = p.length + 2 * w.length + 2 + j := by
  simp [padProg]; omega

lemma padProg_inj {w w' p p' : Str} {j j' : ℕ} (h : padProg w p j = padProg w' p' j') :
    w = w' ∧ p = p' ∧ j = j' := by
  obtain ⟨h1, h2⟩ := encBits_false_inj h
  obtain ⟨h3, h4⟩ := pad_inj h2
  exact ⟨h1, h3, h4⟩

/-! ### The perturbed machine -/

/-- Data of the perturbation: solution length `b`, modulus `B`, cost `c` and delay `D`. In
applications the cost is computable in time `D`. -/
structure Perturbation where
  b : ℕ → ℕ
  B : ℕ → ℕ
  c : Str → Str → ℕ
  D : ℕ → ℕ
  Bpos : ∀ n, 0 < B n
  c_lt : ∀ z w, w.length = b z.length → c z w < B z.length

namespace Perturbation

variable (Q : Perturbation) (M : Machine)

/-- The perturbed machine `V`: on `padProg w p j` it runs `M` on `p`, obtains `z`, waits `D(|z|)`
steps, and outputs `z` provided `w` has the right length, the total length of the program is
congruent to the cost `c(z,w)` modulo `B`, and the part of the length above the residue covers
the unpadded program. -/
def machine : Machine where
  out q t z := ∃ w p j, q = padProg w p j ∧ w.length = Q.b z.length ∧ Q.D z.length ≤ t ∧
    M.out p (t - Q.D z.length) z ∧ q.length % Q.B z.length = Q.c z w ∧
    p.length + 2 * w.length + 2 ≤ (q.length / Q.B z.length) * Q.B z.length
  det := by
    rintro q t t' x y ⟨w, p, j, hq, -, -, hx, -, -⟩ ⟨w', p', j', hq', -, -, hy, -, -⟩
    obtain ⟨-, e, -⟩ := padProg_inj (hq.symm.trans hq')
    subst e
    exact M.det hx hy
  mono := by
    rintro q t t' x ⟨w, p, j, hq, hw, hD, hx, hc, hl⟩ htt
    exact ⟨w, p, j, hq, hw, hD.trans htt, M.mono hx (by omega), hc, hl⟩

/-- The optimum of the minimisation problem. -/
noncomputable def opt (z : Str) : ℕ := sInf {m | ∃ w : Str, w.length = Q.b z.length ∧ Q.c z w = m}

lemma opt_spec (z : Str) : ∃ w : Str, w.length = Q.b z.length ∧ Q.c z w = Q.opt z :=
  Nat.sInf_mem (s := {m | ∃ w : Str, w.length = Q.b z.length ∧ Q.c z w = m})
    ⟨_, List.replicate (Q.b z.length) false, by simp, rfl⟩

lemma opt_le {z w : Str} (hw : w.length = Q.b z.length) : Q.opt z ≤ Q.c z w :=
  Nat.sInf_le ⟨w, hw, rfl⟩

lemma opt_lt (z : Str) : Q.opt z < Q.B z.length := by
  obtain ⟨w, hw, h⟩ := Q.opt_spec z
  rw [← h]; exact Q.c_lt z w hw

/-- **Exact formula.** If `K_M^{t-D}(z) = k` then
`K_V^t(z) = B * ⌈(k + 2b + 2) / B⌉ + OPT(z)`. -/
theorem Kt_eq {t : ℕ} {z : Str} {k : ℕ} (hD : Q.D z.length ≤ t)
    (hk : Kt M (t - Q.D z.length) z = (k : ℕ∞)) :
    Kt (Q.machine M) t z =
      ((Q.B z.length * ((k + 2 * Q.b z.length + 2 + (Q.B z.length - 1)) / Q.B z.length)
        + Q.opt z : ℕ) : ℕ∞) := by
  set B := Q.B z.length with hB
  set b := Q.b z.length with hb
  have hBpos : 0 < B := Q.Bpos _
  set C := (k + 2 * b + 2 + (B - 1)) / B with hC
  -- the ceiling
  have hC1 : k + 2 * b + 2 ≤ B * C := by
    have h := Nat.div_add_mod (k + 2 * b + 2 + (B - 1)) B
    have h2 := Nat.mod_lt (k + 2 * b + 2 + (B - 1)) hBpos
    rw [← hC] at h
    omega
  have hC2 : ∀ c, k + 2 * b + 2 ≤ B * c → C ≤ c := by
    intro c hc
    rw [hC]
    have : k + 2 * b + 2 + (B - 1) < B * (c + 1) := by
      rw [Nat.mul_succ]; omega
    have := (Nat.div_lt_iff_lt_mul hBpos).mpr
      (show k + 2 * b + 2 + (B - 1) < (c + 1) * B by rw [Nat.mul_comm (c + 1) B]; exact this)
    omega
  apply le_antisymm
  · -- upper bound
    obtain ⟨p, hp, hplen⟩ := Kt_le_iff.mp (le_of_eq hk)
    obtain ⟨w, hw, hcw⟩ := Q.opt_spec z
    have hcB := Q.c_lt z w hw
    rw [Kt_le_iff]
    refine ⟨padProg w p (B * C + Q.opt z - (p.length + 2 * w.length + 2)), ?_, ?_⟩
    · have hlen : (padProg w p (B * C + Q.opt z - (p.length + 2 * w.length + 2))).length
          = B * C + Q.opt z := by
        rw [padProg_length, hw]; rw [← hb]; omega
      refine ⟨w, p, _, rfl, hw, hD, hp, ?_, ?_⟩
      · rw [hlen, ← hB, Nat.mul_add_mod, hcw]
        exact Nat.mod_eq_of_lt (by rw [← hcw]; exact hcB)
      · rw [hlen, ← hB]
        have hdiv : (B * C + Q.opt z) / B = C := by
          rw [Nat.mul_add_div hBpos, Nat.div_eq_of_lt (Q.opt_lt z), Nat.add_zero]
        rw [hdiv, hw, ← hb, Nat.mul_comm C B]
        omega
    · rw [padProg_length, hw, ← hb]; omega
  · -- lower bound
    refine le_iInf ?_
    rintro ⟨q, w, p, j, hq, hw, -, hp, hc, hl⟩
    have hkp : k ≤ p.length := by
      have h1 : Kt M (t - Q.D z.length) z ≤ (p.length : ℕ∞) := Kt_le_iff.mpr ⟨p, hp, le_rfl⟩
      rw [hk] at h1
      exact_mod_cast h1
    have h2 : k + 2 * b + 2 ≤ B * (q.length / B) := by
      rw [Nat.mul_comm B (q.length / B)]; rw [hw, ← hb, ← hB] at hl; omega
    have h3 := hC2 _ h2
    have h4 := Q.opt_le hw
    have h5 := Nat.div_add_mod q.length B
    have h6 : B * C ≤ B * (q.length / B) := Nat.mul_le_mul_left _ h3
    have h7 : B * C + Q.opt z ≤ q.length := by rw [← hB] at hc; omega
    show ((B * C + Q.opt z : ℕ) : ℕ∞) ≤ (q.length : ℕ∞)
    exact_mod_cast h7

/-- If `U` has no program in the available time, neither has `V`. -/
theorem Kt_eq_top {t : ℕ} {z : Str} (h : t < Q.D z.length ∨ Kt M (t - Q.D z.length) z = ⊤) :
    Kt (Q.machine M) t z = ⊤ := by
  unfold Kt
  rw [iInf_eq_top]
  rintro ⟨q, w, p, j, hq, hw, hD, hp, hc, hl⟩
  exfalso
  rcases h with h | h
  · omega
  · have h1 : Kt M (t - Q.D z.length) z ≤ (p.length : ℕ∞) := Kt_le_iff.mpr ⟨p, hp, le_rfl⟩
    rw [h] at h1
    exact absurd h1 (by simp)

/-- The residue of the complexity is the optimum. -/
theorem Kt_mod_eq_opt {t : ℕ} {z : Str} {m : ℕ} (hm : Kt (Q.machine M) t z = (m : ℕ∞)) :
    m % Q.B z.length = Q.opt z := by
  by_cases hD : Q.D z.length ≤ t
  · by_cases htop : Kt M (t - Q.D z.length) z = ⊤
    · rw [Q.Kt_eq_top M (Or.inr htop)] at hm
      exact absurd hm (by simp)
    · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
      rw [Q.Kt_eq M hD hk.symm] at hm
      have hm' : Q.B z.length * ((k + 2 * Q.b z.length + 2 + (Q.B z.length - 1)) / Q.B z.length)
        + Q.opt z = m := by exact_mod_cast hm
      rw [← hm', Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (Q.opt_lt z)
  · rw [Q.Kt_eq_top M (Or.inl (by omega))] at hm
    exact absurd hm (by simp)

/-- Closeness, lower part. -/
theorem le_Kt (t : ℕ) (z : Str) : Kt M (t - Q.D z.length) z ≤ Kt (Q.machine M) t z := by
  refine le_iInf ?_
  rintro ⟨q, w, p, j, hq, hw, hD, hp, hc, hl⟩
  refine (Kt_le_iff.mpr ⟨p, hp, le_rfl⟩).trans ?_
  have : p.length ≤ q.length := by rw [hq, padProg_length]; omega
  exact_mod_cast this

/-- Closeness, upper part: the overhead is at most `2b + 2B + 1`. -/
theorem Kt_le (t : ℕ) (z : Str) (hD : Q.D z.length ≤ t) :
    Kt (Q.machine M) t z ≤
      Kt M (t - Q.D z.length) z + ((2 * Q.b z.length + 2 * Q.B z.length + 1 : ℕ) : ℕ∞) := by
  by_cases htop : Kt M (t - Q.D z.length) z = ⊤
  · rw [htop]; simp
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    rw [Q.Kt_eq M hD hk.symm, ← hk]
    have hBpos := Q.Bpos z.length
    have h1 := Nat.mul_div_le (k + 2 * Q.b z.length + 2 + (Q.B z.length - 1)) (Q.B z.length)
    have h2 := Q.opt_lt z
    have h3 : Q.B z.length * ((k + 2 * Q.b z.length + 2 + (Q.B z.length - 1)) / Q.B z.length)
        + Q.opt z ≤ k + (2 * Q.b z.length + 2 * Q.B z.length + 1) := by omega
    exact_mod_cast h3

end Perturbation

/-! ### Decision problems: the parity of `K^t` -/

/-- The perturbation attached to a witness relation. -/
noncomputable def relPerturbation (R : Str → Str → Prop) (b D : ℕ → ℕ) : Perturbation := by
  classical
  exact
  { b := b
    B := fun _ => 2
    c := fun z w => if R z w then 0 else 1
    D := D
    Bpos := fun _ => by norm_num
    c_lt := fun z w _ => by split_ifs <;> norm_num }

/-- **Decision version (parity).** This is a statement about *abstract* machines (no computability of
`R` or `V` is asserted; in applications `D` is the time needed to check `R`). For every machine `M`,
every witness relation `R` with witnesses of length `b(n)` and every delay `D` there is a machine `V`
such that for all `t` and all `z`:
* `K_M^{t-D}(z) ≤ K_V^t(z)`, and `K_V^t(z) ≤ K_M^{t-D}(z) + 2b + 5` if `D ≤ t`;
* whenever `K_V^t(z)` is finite, it is even iff `z` has a witness. -/
theorem parity_hardness (M : Machine) (R : Str → Str → Prop) (b D : ℕ → ℕ) :
    ∃ V : Machine, ∀ (t : ℕ) (z : Str),
      Kt M (t - D z.length) z ≤ Kt V t z ∧
      (D z.length ≤ t → Kt V t z ≤ Kt M (t - D z.length) z + ((2 * b z.length + 5 : ℕ) : ℕ∞)) ∧
      (∀ m : ℕ, Kt V t z = (m : ℕ∞) → (Even m ↔ ∃ w : Str, w.length = b z.length ∧ R z w)) := by
  classical
  refine ⟨(relPerturbation R b D).machine M, fun t z => ⟨?_, ?_, ?_⟩⟩
  · exact (relPerturbation R b D).le_Kt M t z
  · intro hD
    have h : Kt ((relPerturbation R b D).machine M) t z ≤
      Kt M (t - D z.length) z + ((2 * b z.length + 2 * 2 + 1 : ℕ) : ℕ∞) :=
        (relPerturbation R b D).Kt_le M t z hD
    exact h
  · intro m hm
    have h := (relPerturbation R b D).Kt_mod_eq_opt M hm
    have hB : (relPerturbation R b D).B z.length = 2 := rfl
    rw [hB] at h
    rw [Nat.even_iff, h]
    constructor
    · intro h0
      obtain ⟨w, hw, hcw⟩ := (relPerturbation R b D).opt_spec z
      rw [h0] at hcw
      refine ⟨w, hw, ?_⟩
      by_contra hR
      simp [relPerturbation, hR] at hcw
    · rintro ⟨w, hw, hR⟩
      have h1 := (relPerturbation R b D).opt_le (z := z) (w := w) hw
      simp [relPerturbation, hR] at h1
      exact h1

/-- With no witness at all: the parity of `K_V^t` can be any predicate `A` whatsoever, at the cost of
at most `5` additional bits. (Abstract machines; an implementation of `V` needs `A` to be decidable
in time about `D`.) -/
theorem parity_hardness_det (M : Machine) (A : Str → Prop) (D : ℕ → ℕ) :
    ∃ V : Machine, ∀ (t : ℕ) (z : Str),
      Kt M (t - D z.length) z ≤ Kt V t z ∧
      (D z.length ≤ t → Kt V t z ≤ Kt M (t - D z.length) z + ((5 : ℕ) : ℕ∞)) ∧
      (∀ m : ℕ, Kt V t z = (m : ℕ∞) → (Even m ↔ A z)) := by
  obtain ⟨V, hV⟩ := parity_hardness M (fun z _ => A z) (fun _ => 0) D
  refine ⟨V, fun t z => ⟨(hV t z).1, ?_, ?_⟩⟩
  · simpa using (hV t z).2.1
  · intro m hm
    rw [(hV t z).2.2 m hm]
    constructor
    · rintro ⟨w, _, h⟩; exact h
    · intro h; exact ⟨[], rfl, h⟩

/-! ### Nothing survives above the noise level -/

/-- Adaptive query algorithms with access to a numerical oracle. -/
inductive QTree where
  | leaf (b : Bool)
  | query (x : Str) (t : ℕ) (next : ℕ → QTree)

namespace QTree

/-- Run the algorithm with oracle `g`. -/
def run (g : Str → ℕ → ℕ) : QTree → Bool
  | leaf b => b
  | query x t next => (next (g x t)).run g

/-- Every query made when all answers are `0` satisfies `P`. -/
def AllZeroQueries (P : Str → ℕ → Prop) : QTree → Prop
  | leaf _ => True
  | query x t next => P x t ∧ (next 0).AllZeroQueries P

lemma run_congr_zero {P : Str → ℕ → Prop} {g : Str → ℕ → ℕ} (hg : ∀ x t, P x t → g x t = 0) :
    ∀ T : QTree, T.AllZeroQueries P → T.run g = T.run fun _ _ => 0
  | leaf _, _ => rfl
  | query x t next, h => by
    have h1 : g x t = 0 := hg x t h.1
    simp only [run, h1]
    exact run_congr_zero hg (next 0) h.2

end QTree

/-- **Nothing above the noise.** Let `T n` be an adaptive query algorithm that decides
a tally set `A` for *every* oracle that approximates `K_V^t` within additive error `e`. If, when
all answers are `0`, the queries `(x, t)` of `T n` satisfy `K_V^t(x) ≤ e(x)`, then `A` is decided
by `T` with the constant-`0` oracle: the oracle was useless. -/
theorem nothing_above_the_noise (V : Machine) (e : Str → ℕ) (A : ℕ → Prop) (T : ℕ → QTree)
    (hT : ∀ g : Str → ℕ → ℕ,
      (∀ (x : Str) (t k : ℕ), Kt V t x = (k : ℕ∞) → k ≤ g x t + e x ∧ g x t ≤ k + e x) →
      ∀ n, (T n).run g = true ↔ A n)
    (hq : ∀ n, (T n).AllZeroQueries fun x t => Kt V t x ≤ (e x : ℕ∞)) :
    ∀ n, A n ↔ (T n).run (fun _ _ => 0) = true := by
  classical
  intro n
  let g : Str → ℕ → ℕ := fun x t => if Kt V t x ≤ (e x : ℕ∞) then 0 else (Kt V t x).toNat
  have hg : ∀ (x : Str) (t k : ℕ), Kt V t x = (k : ℕ∞) →
      k ≤ g x t + e x ∧ g x t ≤ k + e x := by
    intro x t k hk
    by_cases h : Kt V t x ≤ (e x : ℕ∞)
    · have h1 : k ≤ e x := by rw [hk] at h; exact_mod_cast h
      have h2 : g x t = 0 := by
        show (if Kt V t x ≤ (e x : ℕ∞) then 0 else (Kt V t x).toNat) = 0
        simp [h]
      rw [h2]; omega
    · have h2 : g x t = k := by
        show (if Kt V t x ≤ (e x : ℕ∞) then 0 else (Kt V t x).toNat) = k
        rw [hk] at h ⊢
        simp only [h, ite_false, ENat.toNat_natCast]
      rw [h2]; omega
  rw [← hT g hg n, QTree.run_congr_zero (P := fun x t => Kt V t x ≤ (e x : ℕ∞)) _ (T n) (hq n)]
  intro x t h
  show (if Kt V t x ≤ (e x : ℕ∞) then 0 else (Kt V t x).toNat) = 0
  simp [h]

end KtHardness
