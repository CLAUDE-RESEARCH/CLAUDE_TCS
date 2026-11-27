import KtHardness.LfsrProgram

/-!
# Unconditional hardness of approximating time-bounded Kolmogorov complexity

A real threshold of `N` parities with `N * n < 2 ^ k` cannot separate strings with
`K^t ≤ 2k + 2 log n + O(1)`, `t = O(n^2)`, from strings whose complexity with respect to an
*arbitrary* (even noncomputable) decompressor is at least `n - k`.
-/

namespace KtHardness

open Finset

section Coset

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] [Fintype (F →ₗ[ZMod 2] ZMod 2)]

/-- Some translate of the code contains only strings of high complexity. -/
lemma exists_high_coset {k n : ℕ} (hkn : k ≤ n)
    (hcard : Fintype.card (F →ₗ[ZMod 2] ZMod 2) = 2 ^ k) (D : Decompressor) (α : F) :
    ∃ u : Fin n → ZMod 2, ∀ L : F →ₗ[ZMod 2] ZMod 2,
      ((n - k : ℕ) : ℕ∞) ≤ KD D (toStr (u + codeword n α L)) := by
  classical
  let bad : Finset (Fin n → ZMod 2) :=
    Finset.univ.filter fun x => KD D (toStr x) < ((n - k : ℕ) : ℕ∞)
  have hbad : bad.card < 2 ^ (n - k) := card_KD_lt D toStr toStr_injective (n - k)
  let badu : Finset (Fin n → ZMod 2) :=
    (bad ×ˢ (Finset.univ : Finset (F →ₗ[ZMod 2] ZMod 2))).image
      fun q => q.1 - codeword n α q.2
  have hbadu : badu.card < (Finset.univ : Finset (Fin n → ZMod 2)).card := by
    calc badu.card ≤ (bad ×ˢ (Finset.univ : Finset (F →ₗ[ZMod 2] ZMod 2))).card :=
          Finset.card_image_le
      _ = bad.card * 2 ^ k := by rw [Finset.card_product, Finset.card_univ, hcard]
      _ < 2 ^ (n - k) * 2 ^ k := Nat.mul_lt_mul_of_pos_right hbad (by positivity)
      _ = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel hkn]
      _ = (Finset.univ : Finset (Fin n → ZMod 2)).card := by simp
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hbadu
  refine ⟨u, fun L => ?_⟩
  by_contra hlt
  push Not at hlt
  apply hu
  refine Finset.mem_image.mpr ⟨(u + codeword n α L, L), ?_, by simp⟩
  simp only [Finset.mem_product, Finset.mem_univ, and_true, bad, Finset.mem_filter, true_and]
  exact hlt

end Coset

/-- The real span of the parities with masks in `𝒮`. -/
noncomputable def paritySpan {n : ℕ} (𝒮 : Finset (Fin n → ZMod 2)) :
    Submodule ℝ ((Fin n → ZMod 2) → ℝ) :=
  Submodule.span ℝ ((fun S => chi S) '' (𝒮 : Set (Fin n → ZMod 2)))

/-- **Main theorem, abstract form.** `M` is any machine that can run shift registers with `k`
taps at cost `s₀` in time `t`; `D` is any decompressor. -/
theorem thr_xor_lower_bound_abstract {k n : ℕ} (hk : k ≠ 0) (hkn : k ≤ n)
    (M : Machine) (t : ℕ) (s₀ : ℕ∞)
    (hM : ∀ g s : Str, g.length = k → s.length = k → Kt M t (lfsr g n s) ≤ s₀)
    (D : Decompressor) (𝒮 : Finset (Fin n → ZMod 2)) (h𝒮 : 𝒮.card * n < 2 ^ k)
    (f : (Fin n → ZMod 2) → ℝ) (hf : f ∈ paritySpan 𝒮) :
    ¬ ((∀ x, Kt M t (toStr x) ≤ s₀ → f x < 0) ∧
       (∀ x, ((n - k : ℕ) : ℕ∞) ≤ KD D (toStr x) → 0 < f x)) := by
  classical
  rintro ⟨hlow, hhigh⟩
  let F := GaloisField 2 k
  haveI : Fintype F := Fintype.ofFinite F
  haveI : Finite (F →ₗ[ZMod 2] ZMod 2) := DFunLike.finite _
  haveI : Fintype (F →ₗ[ZMod 2] ZMod 2) := Fintype.ofFinite _
  have hfin : Module.finrank (ZMod 2) F = k := GaloisField.finrank 2 hk
  have hcardF : Fintype.card F = 2 ^ k := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 k hk
  have hcardD : Fintype.card (F →ₗ[ZMod 2] ZMod 2) = 2 ^ k := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := Module.Dual (ZMod 2) F)
    rw [Subspace.dual_finrank_eq, hfin, ZMod.card] at h1
    exact h1
  obtain ⟨α, hα⟩ := exists_good_alpha (F := F) 𝒮 (by rw [hcardF]; exact h𝒮)
  obtain ⟨g, hg, hcode⟩ := codeword_eq_lfsr hfin α
  obtain ⟨u, hu⟩ := exists_high_coset hkn hcardD D α
  have heq := coset_sum_const 𝒮 α hα f hf 0 u
  have hne : (Finset.univ : Finset (F →ₗ[ZMod 2] ZMod 2)).Nonempty := ⟨0, Finset.mem_univ _⟩
  have hneg : ∑ L : F →ₗ[ZMod 2] ZMod 2, f (0 + codeword n α L) < 0 := by
    refine Finset.sum_neg (fun L _ => ?_) hne
    rw [zero_add]
    apply hlow
    obtain ⟨s, hs, hLs⟩ := hcode n L
    rw [hLs]
    exact hM g s hg hs
  have hpos : 0 < ∑ L : F →ₗ[ZMod 2] ZMod 2, f (u + codeword n α L) :=
    Finset.sum_pos (fun L _ => hhigh _ (hu L)) hne
  linarith

/-- The additive constant of the shift-register program. -/
def cLfsr : ℕ := 903

lemma cLfsr_eq : P.lfsrCmd.enc.length + 3 = cLfsr := by
  rw [P.lfsrCmd_enc_length]; rfl

/-- **Theorem C for the universal machine `U`.** Let `0 < k ≤ n` and let `f` be a real linear combination of
parities with masks in `𝒮`, where `#𝒮 * n < 2 ^ k`. Then `f` cannot be negative on all strings
with `K^t ≤ 2k + 2 log n + c` and positive on all strings whose complexity with respect to the
(arbitrary) decompressor `D` is at least `n - k`. Here `t = 40 (n+1)(n+k+1)`. -/
theorem thr_xor_lower_bound {k n : ℕ} (hk : k ≠ 0) (hkn : k ≤ n)
    (D : Decompressor) (𝒮 : Finset (Fin n → ZMod 2)) (h𝒮 : 𝒮.card * n < 2 ^ k)
    (f : (Fin n → ZMod 2) → ℝ) (hf : f ∈ paritySpan 𝒮) :
    ¬ ((∀ x, Kt U (40 * (n + 1) * (n + k + 1)) (toStr x) ≤
            ((2 * k + 2 * Nat.log 2 n + cLfsr : ℕ) : ℕ∞) → f x < 0) ∧
       (∀ x, ((n - k : ℕ) : ℕ∞) ≤ KD D (toStr x) → 0 < f x)) := by
  refine thr_xor_lower_bound_abstract hk hkn U _ _ ?_ D 𝒮 h𝒮 f hf
  intro g s hg hs
  have h := P.Kt_lfsr_le n g s (hg.trans hs.symm)
  rw [hg, cLfsr_eq] at h
  exact h

/-- **Every efficient universal machine.** If `V` simulates `U` with additive overhead `c` and
time overhead `τ`, the same lower bound holds for `V`, even when the hard side is measured by
the time-unbounded complexity with respect to `V` itself (or any other decompressor). -/
theorem thr_xor_lower_bound_universal (V : Machine) (c : ℕ) (τ : ℕ → ℕ)
    (hV : ∀ t x, Kt V (τ t) x ≤ Kt U t x + (c : ℕ∞))
    {k n : ℕ} (hk : k ≠ 0) (hkn : k ≤ n)
    (D : Decompressor) (𝒮 : Finset (Fin n → ZMod 2)) (h𝒮 : 𝒮.card * n < 2 ^ k)
    (f : (Fin n → ZMod 2) → ℝ) (hf : f ∈ paritySpan 𝒮) :
    ¬ ((∀ x, Kt V (τ (40 * (n + 1) * (n + k + 1))) (toStr x) ≤
            ((2 * k + 2 * Nat.log 2 n + cLfsr + c : ℕ) : ℕ∞) → f x < 0) ∧
       (∀ x, ((n - k : ℕ) : ℕ∞) ≤ KD D (toStr x) → 0 < f x)) := by
  refine thr_xor_lower_bound_abstract hk hkn V _ _ ?_ D 𝒮 h𝒮 f hf
  intro g s hg hs
  refine (hV _ _).trans ?_
  have h := P.Kt_lfsr_le n g s (hg.trans hs.symm)
  rw [hg, cLfsr_eq] at h
  calc Kt U (40 * (n + 1) * (n + k + 1)) (lfsr g n s) + (c : ℕ∞)
      ≤ ((2 * k + 2 * Nat.log 2 n + cLfsr : ℕ) : ℕ∞) + (c : ℕ∞) := by
        gcongr
    _ = ((2 * k + 2 * Nat.log 2 n + cLfsr + c : ℕ) : ℕ∞) := by
        push_cast; ring

end KtHardness
