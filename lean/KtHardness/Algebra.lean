import KtHardness.Basic

/-!
# Algebra: codes given by linear recurrences, and parities

For `α` in the field with `2^k` elements and a linear functional `L` on it, the word
`c_L = (L(α^i))_{i<n}` satisfies a linear recurrence of order `k`. If `α` is a root of none of
the polynomials attached to a family of parity masks, every one of these parities is balanced
on every translate of the code `{c_L}`.
-/

namespace KtHardness

open Polynomial Finset

/-- The sign character of `ZMod 2`. -/
def sgn (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

lemma sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h : ∀ a b : ZMod 2, (a + b = 0 ↔ (a = 0 ↔ b = 0)) := by decide
  unfold sgn
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [h, ha, hb]

@[simp] lemma sgn_zero : sgn 0 = 1 := by simp [sgn]
@[simp] lemma sgn_one : sgn 1 = -1 := by simp [sgn]

/-- The parity (character) with mask `S`. -/
def chi {n : ℕ} (S x : Fin n → ZMod 2) : ℝ := sgn (∑ i, S i * x i)

lemma chi_add {n : ℕ} (S x y : Fin n → ZMod 2) : chi S (x + y) = chi S x * chi S y := by
  unfold chi
  rw [← sgn_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_add]

@[simp] lemma chi_zero_mask {n : ℕ} (x : Fin n → ZMod 2) : chi 0 x = 1 := by simp [chi]

section Field

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

/-- The value at `α` of the polynomial attached to a mask. -/
def maskEval {n : ℕ} (S : Fin n → ZMod 2) (α : F) : F := ∑ i : Fin n, S i • α ^ (i : ℕ)

/-- The polynomial attached to a mask. -/
noncomputable def maskPoly (F : Type*) [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    (S : Fin n → ZMod 2) : F[X] :=
  ∑ i : Fin n, monomial (i : ℕ) (algebraMap (ZMod 2) F (S i))

lemma maskPoly_coeff {n : ℕ} (S : Fin n → ZMod 2) (j : Fin n) :
    (maskPoly F S).coeff (j : ℕ) = algebraMap (ZMod 2) F (S j) := by
  classical
  unfold maskPoly
  rw [finsetSum_coeff]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    have hne : (b : ℕ) ≠ (j : ℕ) := fun h => hb (Fin.ext h)
    simp [coeff_monomial, Finsupp.single_apply, hne]
  · intro h
    exact absurd (Finset.mem_univ j) h

lemma maskPoly_eval {n : ℕ} (S : Fin n → ZMod 2) (α : F) :
    (maskPoly F S).eval α = maskEval S α := by
  unfold maskPoly maskEval
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_monomial, Algebra.smul_def]

lemma maskPoly_ne_zero {n : ℕ} {S : Fin n → ZMod 2} (hS : S ≠ 0) : maskPoly F S ≠ 0 := by
  intro h
  apply hS
  funext j
  have h1 := maskPoly_coeff (F := F) S j
  rw [h, coeff_zero] at h1
  have := (algebraMap (ZMod 2) F).injective (h1.symm.trans (map_zero (algebraMap (ZMod 2) F)).symm)
  simpa using this

lemma maskPoly_degree {n : ℕ} (S : Fin n → ZMod 2) : (maskPoly F S).natDegree ≤ n - 1 := by
  unfold maskPoly
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro i _
  refine (natDegree_monomial_le _).trans ?_
  have := i.isLt
  omega

/-- If `#𝒮 * n < #F` some `α` is a root of no mask polynomial of a nonzero mask in `𝒮`. -/
lemma exists_good_alpha [Fintype F] {n : ℕ} (𝒮 : Finset (Fin n → ZMod 2))
    (h : 𝒮.card * n < Fintype.card F) :
    ∃ α : F, ∀ S ∈ 𝒮, S ≠ 0 → maskEval S α ≠ 0 := by
  classical
  let bad : Finset F := (𝒮.filter (fun S => S ≠ 0)).biUnion fun S => (maskPoly F S).roots.toFinset
  have hbad : bad.card ≤ 𝒮.card * n := by
    calc bad.card ≤ ∑ S ∈ 𝒮.filter (fun S => S ≠ 0), (maskPoly F S).roots.toFinset.card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ 𝒮.filter (fun S => S ≠ 0), n := by
          refine Finset.sum_le_sum fun S _ => ?_
          calc (maskPoly F S).roots.toFinset.card ≤ (maskPoly F S).roots.card :=
                Multiset.toFinset_card_le _
            _ ≤ (maskPoly F S).natDegree := card_roots' _
            _ ≤ n - 1 := maskPoly_degree S
            _ ≤ n := Nat.sub_le _ _
      _ = (𝒮.filter (fun S => S ≠ 0)).card * n := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 𝒮.card * n := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
  have hlt : bad.card < (Finset.univ : Finset F).card := by
    rw [Finset.card_univ]; exact lt_of_le_of_lt hbad h
  obtain ⟨α, _, hα⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨α, fun S hS hS0 hev => hα ?_⟩
  simp only [bad, Finset.mem_biUnion, Finset.mem_filter, Multiset.mem_toFinset]
  refine ⟨S, ⟨hS, hS0⟩, ?_⟩
  rw [mem_roots (maskPoly_ne_zero hS0), IsRoot.def, maskPoly_eval, hev]

/-- The codeword `(L(α^i))_{i<n}`. -/
def codeword (n : ℕ) (α : F) (L : F →ₗ[ZMod 2] ZMod 2) : Fin n → ZMod 2 :=
  fun i => L (α ^ (i : ℕ))

lemma sum_mask_codeword {n : ℕ} (S : Fin n → ZMod 2) (α : F) (L : F →ₗ[ZMod 2] ZMod 2) :
    ∑ i, S i * codeword n α L i = L (maskEval S α) := by
  unfold maskEval codeword
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.map_smul, smul_eq_mul]

lemma chi_codeword {n : ℕ} (S : Fin n → ZMod 2) (α : F) (L : F →ₗ[ZMod 2] ZMod 2) :
    chi S (codeword n α L) = sgn (L (maskEval S α)) := by
  unfold chi
  rw [sum_mask_codeword]

variable [Fintype (F →ₗ[ZMod 2] ZMod 2)]

/-- A nonzero field element is mapped to `0` and `1` equally often by linear functionals. -/
lemma sum_sgn_dual_eq_zero {β : F} (hβ : β ≠ 0) :
    ∑ L : F →ₗ[ZMod 2] ZMod 2, sgn (L β) = 0 := by
  classical
  have hex : ∃ L₀ : F →ₗ[ZMod 2] ZMod 2, L₀ β ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hβ ((Module.forall_dual_apply_eq_zero_iff (ZMod 2) β).mp hcon)
  obtain ⟨L₀, hL₀⟩ := hex
  have h1 : L₀ β = 1 := by
    have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    exact this _ hL₀
  have h2 : ∑ L : F →ₗ[ZMod 2] ZMod 2, sgn (L β)
      = ∑ L : F →ₗ[ZMod 2] ZMod 2, sgn ((L + L₀) β) :=
    (Equiv.sum_comp (Equiv.addRight L₀) (fun L => sgn (L β))).symm
  have h3 : ∑ L : F →ₗ[ZMod 2] ZMod 2, sgn ((L + L₀) β)
      = - ∑ L : F →ₗ[ZMod 2] ZMod 2, sgn (L β) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [LinearMap.add_apply, sgn_add, h1, sgn_one, mul_neg_one]
  linarith

/-- **Coset averages of sparse threshold functions.** If `f` is a real combination of parities
with masks in `𝒮`, and `α` is good for `𝒮`, the sum of `f` over a translate of the code does not
depend on the translate. -/
lemma coset_sum_const {n : ℕ} (𝒮 : Finset (Fin n → ZMod 2)) (α : F)
    (hα : ∀ S ∈ 𝒮, S ≠ 0 → maskEval S α ≠ 0) (f : (Fin n → ZMod 2) → ℝ)
    (hf : f ∈ Submodule.span ℝ ((fun S => chi S) '' (𝒮 : Set (Fin n → ZMod 2))))
    (u v : Fin n → ZMod 2) :
    ∑ L : F →ₗ[ZMod 2] ZMod 2, f (u + codeword n α L)
      = ∑ L : F →ₗ[ZMod 2] ZMod 2, f (v + codeword n α L) := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, hS, rfl⟩ := hg
    by_cases hS0 : S = 0
    · subst hS0; simp
    · have key : ∀ w : Fin n → ZMod 2,
          ∑ L : F →ₗ[ZMod 2] ZMod 2, chi S (w + codeword n α L) = 0 := by
        intro w
        simp only [chi_add, chi_codeword]
        rw [← Finset.mul_sum, sum_sgn_dual_eq_zero (hα S hS hS0), mul_zero]
      simp only [key]
  | zero => simp
  | add g h _ _ ihg ihh =>
    simp only [Pi.add_apply, Finset.sum_add_distrib, ihg, ihh]
  | smul a g _ ih =>
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ih]

end Field

end KtHardness
