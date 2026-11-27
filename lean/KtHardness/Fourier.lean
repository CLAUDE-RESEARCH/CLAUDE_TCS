import KtHardness.Algebra

/-!
# Fourier analysis on `F_2^m`: pseudorandomness of Cayley graphs of small-bias sets

`mixing`: if `s : Ω → F_2^m` has bias at most `ε`, averaging over the translates `x + s ω` is
`ε`-close, in the operator norm, to averaging over the whole space.
-/

namespace KtHardness

open Finset

variable {m : ℕ}

lemma chi_comm (S x : Fin m → ZMod 2) : chi S x = chi x S := by
  unfold chi
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

@[simp] lemma chi_zero_arg (S : Fin m → ZMod 2) : chi S 0 = 1 := by simp [chi]

lemma chi_add_mask (S T x : Fin m → ZMod 2) : chi (S + T) x = chi S x * chi T x := by
  rw [chi_comm, chi_add, chi_comm x S, chi_comm x T]

lemma chi_mul_self (S x : Fin m → ZMod 2) : chi S x * chi S x = 1 := by
  rw [← chi_add]
  have h : ∀ a : ZMod 2, a + a = 0 := by decide
  have : x + x = 0 := by funext i; simp [h]
  rw [this, chi_zero_arg]

/-- Orthogonality of characters. -/
lemma sum_chi_mask (x : Fin m → ZMod 2) :
    ∑ S : Fin m → ZMod 2, chi S x = if x = 0 then (2 : ℝ) ^ m else 0 := by
  classical
  split_ifs with hx
  · subst hx
    simp
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hx (funext hcon)
    have h1 : x i = 1 := by
      have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      exact this _ hi
    have h2 : chi (Pi.single i 1 : Fin m → ZMod 2) x = -1 := by
      unfold chi
      rw [Finset.sum_eq_single i]
      · simp [h1]
      · intro j _ hj; rw [Pi.single_eq_of_ne hj, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i) h
    have h3 : ∑ S : Fin m → ZMod 2, chi S x
        = ∑ S : Fin m → ZMod 2, chi (S + Pi.single i 1) x :=
      (Equiv.sum_comp (Equiv.addRight (Pi.single i 1 : Fin m → ZMod 2))
        (fun S => chi S x)).symm
    have h4 : ∑ S : Fin m → ZMod 2, chi (S + Pi.single i 1) x
        = - ∑ S : Fin m → ZMod 2, chi S x := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [chi_add_mask, h2, mul_neg_one]
    linarith

lemma sum_chi_arg (S : Fin m → ZMod 2) :
    ∑ x : Fin m → ZMod 2, chi S x = if S = 0 then (2 : ℝ) ^ m else 0 := by
  rw [← sum_chi_mask S]
  exact Finset.sum_congr rfl fun x _ => chi_comm S x

/-- The (unnormalized) Fourier transform. -/
def fhat (h : (Fin m → ZMod 2) → ℝ) (S : Fin m → ZMod 2) : ℝ := ∑ x, h x * chi S x

lemma add_eq_zero_iff_eq' (x y : Fin m → ZMod 2) : x + y = 0 ↔ y = x := by
  have h : ∀ a b : ZMod 2, a + b = 0 ↔ b = a := by decide
  constructor
  · intro hxy
    funext i
    exact (h _ _).mp (congrFun hxy i)
  · rintro rfl
    funext i
    exact (h _ _).mpr rfl

/-- Parseval's identity. -/
lemma parseval (h : (Fin m → ZMod 2) → ℝ) :
    ∑ S, fhat h S ^ 2 = (2 : ℝ) ^ m * ∑ x, h x ^ 2 := by
  classical
  have h1 : ∀ S : Fin m → ZMod 2, fhat h S ^ 2 = ∑ x, ∑ y, h x * h y * chi S (x + y) := by
    intro S
    rw [pow_two, fhat, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [chi_add]; ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  have h2 : ∀ y : Fin m → ZMod 2, ∑ S : Fin m → ZMod 2, h x * h y * chi S (x + y)
      = if y = x then (2 : ℝ) ^ m * h x ^ 2 else 0 := by
    intro y
    rw [← Finset.mul_sum, sum_chi_mask]
    by_cases hxy : y = x
    · have h3 : x + y = 0 := (add_eq_zero_iff_eq' x y).mpr hxy
      rw [if_pos h3, if_pos hxy, hxy]; ring
    · have h3 : x + y ≠ 0 := fun h => hxy ((add_eq_zero_iff_eq' x y).mp h)
      rw [if_neg h3, if_neg hxy, mul_zero]
  simp_rw [h2]
  simp

variable {Ω : Type*} [Fintype Ω]

/-- Average over the translates by a family of vectors, minus the average over the whole space. -/
noncomputable def avgDiff (s : Ω → (Fin m → ZMod 2)) (h : (Fin m → ZMod 2) → ℝ)
    (x : Fin m → ZMod 2) : ℝ :=
  (∑ ω, h (x + s ω)) / Fintype.card Ω - (∑ y, h y) / 2 ^ m

lemma add_self_cancel (x u : Fin m → ZMod 2) : x + u + u = x := by
  have h : ∀ a b : ZMod 2, a + b + b = a := by decide
  funext i
  exact h _ _

lemma fhat_avgDiff [Nonempty Ω] (s : Ω → (Fin m → ZMod 2)) (h : (Fin m → ZMod 2) → ℝ)
    (S : Fin m → ZMod 2) :
    fhat (avgDiff s h) S =
      ((∑ ω, chi S (s ω)) / Fintype.card Ω - if S = 0 then 1 else 0) * fhat h S := by
  classical
  have h1 : ∀ ω, ∑ x, h (x + s ω) * chi S x = chi S (s ω) * fhat h S := by
    intro ω
    rw [← Equiv.sum_comp (Equiv.addRight (s ω)) (fun x => h (x + s ω) * chi S x)]
    rw [fhat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Equiv.coe_addRight]
    rw [add_self_cancel, chi_add]; ring
  unfold fhat avgDiff
  have h2 : ∀ x, ((∑ ω, h (x + s ω)) / Fintype.card Ω - (∑ y, h y) / 2 ^ m) * chi S x
      = (∑ ω, h (x + s ω) * chi S x) / Fintype.card Ω - (∑ y, h y) / 2 ^ m * chi S x := by
    intro x
    rw [← Finset.sum_mul]
    ring
  simp_rw [h2]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_comm]
  simp_rw [h1]
  rw [← Finset.sum_mul, ← Finset.mul_sum, sum_chi_arg]
  have hpow : (2 : ℝ) ^ m ≠ 0 := by positivity
  by_cases hS : S = 0
  · subst hS
    simp only [chi_zero_mask, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      fhat]
    field_simp
  · simp only [if_neg hS, mul_zero, sub_zero, fhat]
    ring

/-- **Mixing.** If `s` has bias at most `ε`, the averaging operator is `ε`-close to the projection
on the constants. -/
theorem mixing [Nonempty Ω] (s : Ω → (Fin m → ZMod 2)) {ε : ℝ} (hε : 0 ≤ ε)
    (hs : ∀ S : Fin m → ZMod 2, S ≠ 0 → |∑ ω, chi S (s ω)| ≤ ε * Fintype.card Ω)
    (h : (Fin m → ZMod 2) → ℝ) :
    ∑ x, avgDiff s h x ^ 2 ≤ ε ^ 2 * ∑ x, h x ^ 2 := by
  classical
  have hpow : (0 : ℝ) < 2 ^ m := by positivity
  have hcard : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have h1 : ∑ S, fhat (avgDiff s h) S ^ 2 ≤ ε ^ 2 * ∑ S, fhat h S ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    rw [fhat_avgDiff, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    by_cases hS : S = 0
    · subst hS
      simp only [chi_zero_mask, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [div_self hcard.ne', sub_self]
      simpa using sq_nonneg ε
    · rw [if_neg hS, sub_zero, ← sq_abs, abs_div, abs_of_pos hcard]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      rw [div_le_iff₀ hcard]
      exact hs S hS
  rw [parseval, parseval] at h1
  have h2 : (2 : ℝ) ^ m * ∑ x, avgDiff s h x ^ 2 ≤ 2 ^ m * (ε ^ 2 * ∑ x, h x ^ 2) := by
    linarith
  exact le_of_mul_le_mul_left h2 hpow

end KtHardness
