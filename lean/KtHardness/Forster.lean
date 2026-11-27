import Mathlib

/-!
# A rescaling lemma in the spirit of Forster's theorem

Let `g_y ∈ ℝ^r`, `y ∈ Y`, be vectors in general position. There are positive weights `w_y` such that
all *leverage scores* `ℓ_y = w_y g_yᵀ (∑ w g gᵀ)⁻¹ g_y` are at most `2(r+1)/|Y|` (their average is
`r/|Y|`). Forster's theorem says that one can make them all equal; this weaker version has a short
proof: take weights that almost minimize `det(∑ w g gᵀ)^{|Y|} / ∏ w^r`; if a leverage score were too
large, halving its weight would decrease the potential too much.
-/

namespace KtHardness

open Finset Matrix

section Det

variable {r : ℕ}

/-- The matrix `v vᵀ`. -/
def outer (v : Fin r → ℝ) : Matrix (Fin r) (Fin r) ℝ := vecMulVec v v

lemma outer_posSemidef (v : Fin r → ℝ) : (outer v).PosSemidef := by
  have h := posSemidef_vecMulVec_self_star v
  simpa [outer] using h

/-- Matrix determinant lemma. -/
lemma det_add_smul_outer {A : Matrix (Fin r) (Fin r) ℝ} (hA : IsUnit A.det) (c : ℝ)
    (v : Fin r → ℝ) :
    (A + c • outer v).det = A.det * (1 + c * (v ⬝ᵥ (A⁻¹ *ᵥ v))) := by
  have h1 : c • outer v = replicateCol Unit (c • v) * replicateRow Unit v := by
    rw [← vecMulVec_eq, smul_vecMulVec, outer]
  rw [h1, det_add_replicateCol_mul_replicateRow hA]
  congr 1
  rw [det_unique]
  simp only [Matrix.add_apply, Matrix.one_apply_eq]
  congr 1
  simp only [Matrix.mul_apply, replicateRow_apply, replicateCol_apply, dotProduct, mulVec,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma det_le_det_add {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosDef) {c : ℝ} (hc : 0 ≤ c)
    (v : Fin r → ℝ) : A.det ≤ (A + c • outer v).det := by
  rw [det_add_smul_outer hA.det_pos.ne'.isUnit]
  have h1 : 0 ≤ v ⬝ᵥ (A⁻¹ *ᵥ v) := by
    have := hA.inv.posSemidef.dotProduct_mulVec_nonneg v
    simpa using this
  have h2 : 0 ≤ A.det * (c * (v ⬝ᵥ (A⁻¹ *ᵥ v))) :=
    mul_nonneg hA.det_pos.le (mul_nonneg hc h1)
  nlinarith

lemma posDef_add_sum {ι : Type*} [DecidableEq ι] {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosDef)
    (T : Finset ι) (w : ι → ℝ) (hw : ∀ y, 0 ≤ w y) (v : ι → Fin r → ℝ) :
    (A + ∑ y ∈ T, w y • outer (v y)).PosDef ∧ A.det ≤ (A + ∑ y ∈ T, w y • outer (v y)).det := by
  induction T using Finset.induction_on with
  | empty => simpa using hA
  | insert y T hy ih =>
    rw [Finset.sum_insert hy, add_comm (w y • outer (v y)), ← add_assoc]
    refine ⟨ih.1.add_posSemidef ((outer_posSemidef (v y)).smul (hw y)), ih.2.trans ?_⟩
    exact det_le_det_add ih.1 (hw y) (v y)

end Det

section Gram

variable {r : ℕ} {Y : Type*} [Fintype Y]

/-- The `y`-th column. -/
def colv (g : Matrix (Fin r) Y ℝ) (y : Y) : Fin r → ℝ := fun i => g i y

/-- The matrix `∑_y w_y g_y g_yᵀ`. -/
def gram (g : Matrix (Fin r) Y ℝ) (w : Y → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  ∑ y, w y • outer (colv g y)

/-- The part of the Gram matrix given by a window of `r` vectors. -/
lemma window_gram (g : Matrix (Fin r) Y ℝ) (w : Y → ℝ) (σ : Fin r → Y) :
    ∑ j, w (σ j) • outer (colv g (σ j)) =
      g.submatrix id σ * diagonal (fun j => w (σ j)) * (g.submatrix id σ)ᵀ := by
  ext i i'
  rw [Matrix.mul_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, outer, vecMulVec_apply, colv, smul_eq_mul,
    mul_diagonal, submatrix_apply, id, transpose_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma window_posDef (g : Matrix (Fin r) Y ℝ) {w : Y → ℝ} (hw : ∀ y, 0 < w y) (σ : Fin r → Y)
    (hσ : (g.submatrix id σ).det ≠ 0) :
    (∑ j, w (σ j) • outer (colv g (σ j))).PosDef := by
  rw [window_gram]
  have h1 : (diagonal (fun j => w (σ j))).PosDef := PosDef.diagonal fun j => hw (σ j)
  have h2 := h1.mul_mul_conjTranspose_same (B := g.submatrix id σ)
    (vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr (Ne.isUnit hσ)))
  simpa [conjTranspose_eq_transpose_of_trivial] using h2

lemma window_det (g : Matrix (Fin r) Y ℝ) (w : Y → ℝ) (σ : Fin r → Y) :
    (∑ j, w (σ j) • outer (colv g (σ j))).det =
      (g.submatrix id σ).det ^ 2 * ∏ j, w (σ j) := by
  rw [window_gram, det_mul, det_mul, det_diagonal, det_transpose]
  ring

lemma gram_split [DecidableEq Y] (g : Matrix (Fin r) Y ℝ) (w : Y → ℝ) (σ : Fin r → Y)
    (hσ : Function.Injective σ) :
    gram g w = (∑ j, w (σ j) • outer (colv g (σ j))) +
      ∑ y ∈ (univ.image σ)ᶜ, w y • outer (colv g y) := by
  unfold gram
  rw [← Finset.sum_add_sum_compl (univ.image σ), Finset.sum_image (fun a _ b _ h => hσ h)]

lemma gram_posDef [DecidableEq Y] (g : Matrix (Fin r) Y ℝ) {w : Y → ℝ} (hw : ∀ y, 0 < w y)
    {σ : Fin r → Y} (hσ : Function.Injective σ) (hd : (g.submatrix id σ).det ≠ 0) :
    (gram g w).PosDef := by
  rw [gram_split g w σ hσ]
  exact (posDef_add_sum (window_posDef g hw σ hd) _ w (fun y => (hw y).le) _).1

lemma le_det_gram [DecidableEq Y] (g : Matrix (Fin r) Y ℝ) {w : Y → ℝ} (hw : ∀ y, 0 < w y)
    {σ : Fin r → Y} (hσ : Function.Injective σ) (hd : (g.submatrix id σ).det ≠ 0) :
    (g.submatrix id σ).det ^ 2 * ∏ j, w (σ j) ≤ (gram g w).det := by
  rw [gram_split g w σ hσ, ← window_det]
  exact (posDef_add_sum (window_posDef g hw σ hd) _ w (fun y => (hw y).le) _).2

/-- The leverage score of `y`. -/
noncomputable def leverage (g : Matrix (Fin r) Y ℝ) (w : Y → ℝ) (y : Y) : ℝ :=
  w y * (colv g y ⬝ᵥ ((gram g w)⁻¹ *ᵥ colv g y))

lemma gram_update [DecidableEq Y] (g : Matrix (Fin r) Y ℝ) (w : Y → ℝ) (y : Y) :
    gram g (Function.update w y (w y / 2)) = gram g w + (-(w y / 2)) • outer (colv g y) := by
  rw [← sub_eq_iff_eq_add']
  unfold gram
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single y]
  · rw [Function.update_self, ← sub_smul]
    congr 1; ring
  · intro b _ hb
    rw [Function.update_of_ne hb, sub_self]
  · intro h; exact absurd (Finset.mem_univ y) h

/-- **Rescaling lemma.** If the vectors are in general position (for the translates of one window),
there are positive weights for which all leverage scores are at most `2(r+1)/|Y|`. -/
theorem exists_weights [DecidableEq Y] [AddCommGroup Y] (g : Matrix (Fin r) Y ℝ)
    (τ : Fin r → Y) (hτ : Function.Injective τ)
    (hdet : ∀ s : Y, (g.submatrix id fun j => s + τ j).det ≠ 0) :
    ∃ w : Y → ℝ, (∀ y, 0 < w y) ∧ (gram g w).PosDef ∧
      ∀ y, (Fintype.card Y : ℝ) * leverage g w y ≤ 2 * (r + 1) := by
  classical
  set N := Fintype.card Y with hN
  have hinj : ∀ s : Y, Function.Injective fun j => s + τ j := fun s a b h =>
    hτ (add_left_cancel h)
  have hpd : ∀ w : Y → ℝ, (∀ y, 0 < w y) → (gram g w).PosDef := fun w hw =>
    gram_posDef g hw (hinj 0) (hdet 0)
  -- a lower bound for the potential
  obtain ⟨δ, hδ, hδle⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ s : Y, δ ≤ (g.submatrix id fun j => s + τ j).det ^ 2 := by
    obtain ⟨s0, -, hs0⟩ := Finset.exists_min_image (univ : Finset Y)
      (fun s => (g.submatrix id fun j => s + τ j).det ^ 2) ⟨0, Finset.mem_univ _⟩
    exact ⟨_, by have := hdet s0; positivity, fun s => hs0 s (Finset.mem_univ _)⟩
  let Φ : (Y → ℝ) → ℝ := fun w => (gram g w).det ^ N / (∏ y, w y) ^ r
  have hprod : ∀ w : Y → ℝ, (∀ y, 0 < w y) → 0 < ∏ y, w y := fun w hw =>
    Finset.prod_pos fun y _ => hw y
  have hΦ : ∀ w : Y → ℝ, (∀ y, 0 < w y) → δ ^ N ≤ Φ w := by
    intro w hw
    rw [le_div_iff₀ (pow_pos (hprod w hw) r)]
    have h1 : ∀ s : Y, δ * ∏ j, w (s + τ j) ≤ (gram g w).det := fun s =>
      (mul_le_mul_of_nonneg_right (hδle s) (Finset.prod_nonneg fun j _ => (hw _).le)).trans
        (le_det_gram g hw (hinj s) (hdet s))
    have h2 : ∏ s : Y, (δ * ∏ j, w (s + τ j)) ≤ ∏ _s : Y, (gram g w).det :=
      Finset.prod_le_prod₀ (fun s _ => mul_nonneg hδ.le (Finset.prod_nonneg fun j _ => (hw _).le))
        fun s _ => h1 s
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_univ, ← hN,
      Finset.prod_comm] at h2
    have h3 : ∀ j : Fin r, ∏ s : Y, w (s + τ j) = ∏ y, w y := fun j =>
      Equiv.prod_comp (Equiv.addRight (τ j)) w
    simp_rw [h3] at h2
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
    exact h2
  -- almost minimal weights
  let S : Set ℝ := {a | ∃ w : Y → ℝ, (∀ y, 0 < w y) ∧ Φ w = a}
  have hSne : S.Nonempty := ⟨_, fun _ => 1, fun _ => one_pos, rfl⟩
  have hSbdd : BddBelow S := ⟨δ ^ N, by rintro _ ⟨w, hw, rfl⟩; exact hΦ w hw⟩
  have hI : 0 < sInf S := lt_of_lt_of_le (pow_pos hδ N)
    (le_csInf hSne (by rintro _ ⟨w, hw, rfl⟩; exact hΦ w hw))
  obtain ⟨_, ⟨w, hw, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hSne
    (show sInf S < 2 * sInf S by linarith)
  refine ⟨w, hw, hpd w hw, fun y => ?_⟩
  set ℓ := leverage g w y with hℓ
  set w' := Function.update w y (w y / 2) with hw'def
  have hw' : ∀ y', 0 < w' y' := by
    intro y'
    by_cases h : y' = y
    · subst h; rw [hw'def, Function.update_self]; exact half_pos (hw _)
    · rw [hw'def, Function.update_of_ne h]; exact hw y'
  have hdetpos := (hpd w hw).det_pos
  have hdet' : (gram g w').det = (gram g w).det * (1 - ℓ / 2) := by
    rw [hw'def, gram_update, det_add_smul_outer hdetpos.ne'.isUnit, hℓ, leverage]
    ring
  have hpos : 0 < 1 - ℓ / 2 := by
    have h1 := (hpd w' hw').det_pos
    rw [hdet'] at h1
    exact (pos_iff_pos_of_mul_pos h1).mp hdetpos
  have hprod' : ∏ y', w' y' = (∏ y', w y') / 2 := by
    rw [hw'def, Finset.prod_update_of_mem (Finset.mem_univ y),
      ← Finset.mul_prod_erase univ w (Finset.mem_univ y), Finset.sdiff_singleton_eq_erase]
    ring
  have hΦ' : Φ w' = Φ w * ((1 - ℓ / 2) ^ N * 2 ^ r) := by
    show (gram g w').det ^ N / (∏ y', w' y') ^ r =
      (gram g w).det ^ N / (∏ y', w y') ^ r * ((1 - ℓ / 2) ^ N * 2 ^ r)
    rw [hdet', hprod', mul_pow, div_pow]
    have := (hprod w hw).ne'
    field_simp
  have hΦpos : 0 < Φ w := lt_of_lt_of_le (pow_pos hδ N) (hΦ w hw)
  have hle : sInf S ≤ Φ w' := csInf_le hSbdd ⟨w', hw', rfl⟩
  have h5 : 1 < 2 * ((1 - ℓ / 2) ^ N * 2 ^ r) := by
    rw [hΦ'] at hle
    by_contra hcon
    push Not at hcon
    have h6 : Φ w * (2 * ((1 - ℓ / 2) ^ N * 2 ^ r)) ≤ Φ w * 1 :=
      mul_le_mul_of_nonneg_left hcon hΦpos.le
    have : Φ w < 2 * sInf S := hlt
    linarith
  have h6 : (1 - ℓ / 2) ^ N ≤ Real.exp (-(ℓ / 2) * N) := by
    have h7 : 1 - ℓ / 2 ≤ Real.exp (-(ℓ / 2)) := by
      have := Real.add_one_le_exp (-(ℓ / 2))
      linarith
    calc (1 - ℓ / 2) ^ N ≤ Real.exp (-(ℓ / 2)) ^ N := pow_le_pow_left₀ hpos.le h7 N
      _ = Real.exp (-(ℓ / 2) * N) := by rw [← Real.exp_nat_mul]; ring_nf
  have h8 : (2 : ℝ) ^ (r + 1) ≤ Real.exp (r + 1) := by
    have h9 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    calc (2 : ℝ) ^ (r + 1) ≤ Real.exp 1 ^ (r + 1) := pow_le_pow_left₀ (by norm_num) h9 _
      _ = Real.exp (r + 1) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have h10 : 1 < Real.exp (-(ℓ / 2) * N + (r + 1)) := by
    rw [Real.exp_add]
    calc (1 : ℝ) < 2 * ((1 - ℓ / 2) ^ N * 2 ^ r) := h5
      _ = (1 - ℓ / 2) ^ N * 2 ^ (r + 1) := by ring
      _ ≤ Real.exp (-(ℓ / 2) * N) * Real.exp (r + 1) :=
        mul_le_mul h6 h8 (by positivity) (Real.exp_pos _).le
  have h11 : 0 < -(ℓ / 2) * N + (r + 1) := Real.one_lt_exp_iff.mp h10
  linarith

end Gram

end KtHardness
