import KtHardness.Fourier
import KtHardness.Forster

/-!
# Sign-rank: a small-bias set against almost all pairs

If a real matrix `P` of rank `r` is negative on the edges `(x, x + s ω)` of a Cayley graph of a set of
bias `ε` in `F_2^m`, and positive on all pairs outside a set of density `η`, then
`1 / (2(r+1)) ≤ ε + 2η`.

The method is Forster's (2002); versions for partial matrices and for graphs with a spectral gap are due
to Razborov and Sherstov (2010) and to Alon, Moran and Yehudayoff (2016).
-/

namespace KtHardness

open Finset Matrix Filter Topology

section Perturb

variable {r : ℕ} {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

/-- A small perturbation moves the vectors into general position without changing strict signs. -/
lemma exists_perturbation (f : X → Fin r → ℝ) (g : Matrix (Fin r) Y ℝ) (τ : Fin r → Y)
    (hτ : Function.Injective τ) :
    ∃ g' : Matrix (Fin r) Y ℝ, (∀ s : Y, (g'.submatrix id fun j => s + τ j).det ≠ 0) ∧
      ∀ x y, (∑ i, f x i * g i y < 0 → ∑ i, f x i * g' i y < 0) ∧
        (0 < ∑ i, f x i * g i y → 0 < ∑ i, f x i * g' i y) := by
  classical
  let e : Y → ℝ := fun y => ((Fintype.equivFin Y y : ℕ) : ℝ)
  have he : Function.Injective e := by
    intro a b h
    have h1 : (Fintype.equivFin Y a : ℕ) = (Fintype.equivFin Y b : ℕ) := Nat.cast_injective h
    exact (Fintype.equivFin Y).injective (Fin.ext h1)
  let vand : Matrix (Fin r) Y ℝ := Matrix.of fun i y => e y ^ (i : ℕ)
  let G : ℝ → Matrix (Fin r) Y ℝ := fun η => Matrix.of fun i y => η * vand i y + g i y
  let p : Y → Polynomial ℝ := fun s =>
    det ((Polynomial.X : Polynomial ℝ) • (vand.submatrix id fun j => s + τ j).map Polynomial.C +
      (g.submatrix id fun j => s + τ j).map Polynomial.C)
  have hp : ∀ s, p s ≠ 0 := by
    intro s h0
    have h2 : (p s).coeff (Fintype.card (Fin r)) = (vand.submatrix id fun j => s + τ j).det :=
      Polynomial.coeff_det_X_add_C_card _ _
    rw [h0, Polynomial.coeff_zero] at h2
    have h3 : vand.submatrix id (fun j => s + τ j) = (vandermonde fun j => e (s + τ j))ᵀ := by
      ext i j
      simp only [vand, submatrix_apply, id, transpose_apply, vandermonde_apply, Matrix.of_apply]
    rw [h3, det_transpose] at h2
    exact (det_vandermonde_ne_zero_iff.mpr
      (fun a b h => hτ (add_left_cancel (he h)))) h2.symm
  have heval : ∀ s η, (p s).eval η = ((G η).submatrix id fun j => s + τ j).det := by
    intro s η
    show (Polynomial.evalRingHom η) (p s) = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [G, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      submatrix_apply, id, smul_eq_mul, map_add, Polynomial.coe_evalRingHom,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Matrix.of_apply]
  have hbad : (⋃ s : Y, {η : ℝ | (p s).IsRoot η}).Finite :=
    Set.finite_iUnion fun s => Polynomial.finite_setOfPred_isRoot (hp s)
  have h1 : ∀ᶠ η in 𝓝[≠] (0 : ℝ), η ∉ ⋃ s : Y, {η : ℝ | (p s).IsRoot η} :=
    hbad.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite 0)
  have hcont : ∀ x y, Continuous fun η : ℝ => ∑ i, f x i * G η i y := by
    intro x y
    simp only [G, Matrix.of_apply]
    refine continuous_finsetSum _ fun i _ => ?_
    exact continuous_const.mul ((continuous_id.mul continuous_const).add continuous_const)
  have hzero : ∀ x y, ∑ i, f x i * G 0 i y = ∑ i, f x i * g i y := by
    intro x y
    simp [G]
  have h2 : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ x y,
      (∑ i, f x i * g i y < 0 → ∑ i, f x i * G η i y < 0) ∧
        (0 < ∑ i, f x i * g i y → 0 < ∑ i, f x i * G η i y) := by
    rw [eventually_all]
    intro x
    rw [eventually_all]
    intro y
    refine Eventually.and ?_ ?_
    · by_cases h : ∑ i, f x i * g i y < 0
      · rw [← hzero] at h
        filter_upwards [(hcont x y).continuousAt.eventually (Iio_mem_nhds h)] with η hη _
        exact hη
      · exact Eventually.of_forall fun η h' => absurd h' h
    · by_cases h : 0 < ∑ i, f x i * g i y
      · rw [← hzero] at h
        filter_upwards [(hcont x y).continuousAt.eventually (Ioi_mem_nhds h)] with η hη _
        exact hη
      · exact Eventually.of_forall fun η h' => absurd h' h
  obtain ⟨η, hη1, hη2⟩ := (h1.and (h2.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨G η, fun s hs => hη1 ?_, hη2⟩
  rw [Set.mem_iUnion]
  exact ⟨s, by rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, heval, hs]⟩

end Perturb

section Projection

variable {r : ℕ} {Y : Type*} [Fintype Y]

/-- The rescaled vectors. -/
noncomputable def scaled (g : Matrix (Fin r) Y ℝ) (w : Y → ℝ) : Matrix (Fin r) Y ℝ :=
  Matrix.of fun i y => g i y * √(w y)

lemma scaled_apply (g : Matrix (Fin r) Y ℝ) (w : Y → ℝ) (i : Fin r) (y : Y) :
    scaled g w i y = g i y * √(w y) := rfl

lemma scaled_mul_transpose (g : Matrix (Fin r) Y ℝ) {w : Y → ℝ} (hw : ∀ y, 0 < w y) :
    scaled g w * (scaled g w)ᵀ = gram g w := by
  ext i i'
  unfold gram
  rw [Matrix.mul_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, outer, vecMulVec_apply, colv, smul_eq_mul,
    transpose_apply, scaled_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  have := Real.mul_self_sqrt (hw y).le
  calc g i y * √(w y) * (g i' y * √(w y)) = (√(w y) * √(w y)) * (g i y * g i' y) := by ring
    _ = _ := by rw [this]

/-- The orthogonal projection onto the row space of the rescaled vectors. -/
noncomputable def rowProj (g : Matrix (Fin r) Y ℝ) (w : Y → ℝ) : Matrix Y Y ℝ :=
  (scaled g w)ᵀ * (gram g w)⁻¹ * scaled g w

lemma gram_transpose (g : Matrix (Fin r) Y ℝ) {w : Y → ℝ} (hw : ∀ y, 0 < w y) :
    (gram g w)ᵀ = gram g w := by
  rw [← scaled_mul_transpose g hw, transpose_mul, transpose_transpose]

lemma rowProj_transpose (g : Matrix (Fin r) Y ℝ) {w : Y → ℝ} (hw : ∀ y, 0 < w y) :
    (rowProj g w)ᵀ = rowProj g w := by
  unfold rowProj
  rw [transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv,
    gram_transpose g hw, Matrix.mul_assoc]

lemma scaled_mul_rowProj (g : Matrix (Fin r) Y ℝ) {w : Y → ℝ} (hw : ∀ y, 0 < w y)
    (hpd : (gram g w).PosDef) : scaled g w * rowProj g w = scaled g w := by
  unfold rowProj
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, scaled_mul_transpose g hw,
    Matrix.mul_nonsing_inv _ hpd.det_pos.ne'.isUnit, Matrix.one_mul]

lemma rowProj_mul_self (g : Matrix (Fin r) Y ℝ) {w : Y → ℝ} (hw : ∀ y, 0 < w y)
    (hpd : (gram g w).PosDef) : rowProj g w * rowProj g w = rowProj g w := by
  nth_rewrite 1 [rowProj]
  rw [Matrix.mul_assoc, scaled_mul_rowProj g hw hpd]
  rfl

lemma rowProj_diag (g : Matrix (Fin r) Y ℝ) {w : Y → ℝ} (hw : ∀ y, 0 < w y) (y : Y) :
    rowProj g w y y = leverage g w y := by
  unfold rowProj leverage
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [transpose_apply, Matrix.mul_apply, dotProduct, mulVec, colv, scaled_apply]
  have h := Real.mul_self_sqrt (hw y).le
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc g i y * √(w y) * ((gram g w)⁻¹ i j * (g j y * √(w y)))
      = (√(w y) * √(w y)) * (g i y * ((gram g w)⁻¹ i j * g j y)) := by ring
    _ = _ := by rw [h]

lemma rowProj_sum_sq (g : Matrix (Fin r) Y ℝ) {w : Y → ℝ} (hw : ∀ y, 0 < w y)
    (hpd : (gram g w).PosDef) (y : Y) : ∑ y', rowProj g w y' y ^ 2 = leverage g w y := by
  rw [← rowProj_diag g hw y]
  conv_rhs => rw [← rowProj_mul_self g hw hpd]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y' _ => ?_
  have h : rowProj g w y y' = rowProj g w y' y := by
    conv_lhs => rw [← rowProj_transpose g hw]
    rfl
  rw [h, pow_two]

end Projection

section Main

variable {m r : ℕ} {Ω : Type*} [Fintype Ω]

lemma avgDiff_sum {ι : Type*} [Fintype ι] (s : Ω → (Fin m → ZMod 2)) (c : ι → ℝ)
    (h : ι → (Fin m → ZMod 2) → ℝ) (x : Fin m → ZMod 2) :
    avgDiff s (fun y => ∑ i, c i * h i y) x = ∑ i, c i * avgDiff s (h i) x := by
  unfold avgDiff
  have h1 : ∑ ω, ∑ i, c i * h i (x + s ω) = ∑ i, c i * ∑ ω, h i (x + s ω) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have h2 : ∑ y, ∑ i, c i * h i y = ∑ i, c i * ∑ y, h i y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  rw [h1, h2, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Sign-rank bound.** Let `s` have bias at most `ε`, let `bad` contain at most an `η`-fraction of
all pairs. If `∑_{i<r} f_i(x) g_i(y)` is negative on all pairs `(x, x + s ω)` and positive on all
pairs outside `bad`, then `1 / (2(r+1)) ≤ ε + 2η`. -/
theorem sign_rank_abstract [Nonempty Ω] (s : Ω → (Fin m → ZMod 2)) {ε : ℝ} (hε : 0 ≤ ε)
    (hs : ∀ S : Fin m → ZMod 2, S ≠ 0 → |∑ ω, chi S (s ω)| ≤ ε * Fintype.card Ω)
    (hr : r ≤ 2 ^ m)
    (f : (Fin m → ZMod 2) → Fin r → ℝ) (g : Matrix (Fin r) (Fin m → ZMod 2) ℝ)
    (bad : Finset ((Fin m → ZMod 2) × (Fin m → ZMod 2))) {η : ℝ}
    (hη : (bad.card : ℝ) ≤ η * (2 ^ m * 2 ^ m))
    (hlow : ∀ x ω, ∑ i, f x i * g i (x + s ω) < 0)
    (hhigh : ∀ x y, (x, y) ∉ bad → 0 < ∑ i, f x i * g i y) :
    1 / (2 * ((r : ℝ) + 1)) ≤ ε + 2 * η := by
  classical
  set N : ℝ := (2 : ℝ) ^ m with hN
  have hNpos : 0 < N := by positivity
  have hcardX : (Fintype.card (Fin m → ZMod 2) : ℝ) = N := by simp [hN]
  obtain ⟨τ⟩ : Nonempty (Fin r ↪ (Fin m → ZMod 2)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hr)
  obtain ⟨g', hdet, hsign⟩ := exists_perturbation f g τ τ.injective
  obtain ⟨w, hw, hpd, hlev⟩ := exists_weights g' τ τ.injective hdet
  set ρ : ℝ := 2 * (r + 1) / N with hρdef
  have hρ : 0 < ρ := by positivity
  have hlev' : ∀ y, leverage g' w y ≤ ρ := by
    intro y
    rw [hρdef, le_div_iff₀ hNpos, mul_comm, ← hcardX]
    exact hlev y
  set q : (Fin m → ZMod 2) → (Fin m → ZMod 2) → ℝ := fun x y => ∑ i, f x i * g' i y with hq
  have hqlow : ∀ x ω, q x (x + s ω) < 0 := fun x ω => (hsign x _).1 (hlow x ω)
  have hqhigh : ∀ x y, (x, y) ∉ bad → 0 < q x y := fun x y h => (hsign x y).2 (hhigh x y h)
  set a : (Fin m → ZMod 2) → ℝ := fun x => ∑ y, w y * q x y ^ 2 with ha
  have hapos : ∀ x, 0 < a x := by
    intro x
    obtain ⟨ω⟩ := ‹Nonempty Ω›
    have hne := (hqlow x ω).ne
    exact Finset.sum_pos' (fun y _ => mul_nonneg (hw y).le (sq_nonneg _))
      ⟨x + s ω, Finset.mem_univ _, mul_pos (hw _) (by positivity)⟩
  -- the rescaled matrix
  set F : Matrix (Fin m → ZMod 2) (Fin r) ℝ :=
    Matrix.of fun x i => f x i / √(ρ * a x) with hF
  set Q : Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℝ := F * scaled g' w with hQdef
  have hQ : ∀ x y, Q x y = √(w y) * q x y / √(ρ * a x) := by
    intro x y
    have h1 : √(w y) * q x y / √(ρ * a x) = ∑ i, f x i / √(ρ * a x) * (g' i y * √(w y)) := by
      show √(w y) * (∑ i, f x i * g' i y) / √(ρ * a x) = _
      generalize √(ρ * a x) = b
      rw [Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, hQdef, Matrix.mul_apply]
    rfl
  have hQP : Q * rowProj g' w = Q := by
    rw [hQdef, Matrix.mul_assoc, scaled_mul_rowProj g' hw hpd]
  have hQent : ∀ x y, Q x y = ∑ y', Q x y' * rowProj g' w y' y := by
    intro x y
    conv_lhs => rw [← hQP]
    exact Matrix.mul_apply
  have hQsq : ∀ x y, Q x y ^ 2 = w y * q x y ^ 2 / (ρ * a x) := by
    intro x y
    rw [hQ, div_pow, mul_pow, Real.sq_sqrt (hw y).le, Real.sq_sqrt (mul_pos hρ (hapos x)).le]
  have hrow : ∀ x, ∑ y, Q x y ^ 2 = 1 / ρ := by
    intro x
    simp_rw [hQsq]
    rw [← Finset.sum_div]
    show a x / (ρ * a x) = 1 / ρ
    have := (hapos x).ne'
    field_simp
  have hone : ∀ x y, Q x y ^ 2 ≤ 1 := by
    intro x y
    calc Q x y ^ 2 = (∑ y', Q x y' * rowProj g' w y' y) ^ 2 := by rw [← hQent]
      _ ≤ (∑ y', Q x y' ^ 2) * ∑ y', rowProj g' w y' y ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = 1 / ρ * leverage g' w y := by rw [hrow, rowProj_sum_sq g' hw hpd]
      _ ≤ 1 / ρ * ρ := mul_le_mul_of_nonneg_left (hlev' y) (by positivity)
      _ = 1 := by field_simp
  have hsqrt : ∀ x, 0 < √(ρ * a x) := fun x => Real.sqrt_pos.mpr (mul_pos hρ (hapos x))
  have hneg : ∀ x ω, Q x (x + s ω) ≤ 0 := by
    intro x ω
    rw [hQ]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (hsqrt x).le
    exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (hqlow x ω).le
  have hpos : ∀ x y, (x, y) ∉ bad → 0 < Q x y := by
    intro x y h
    rw [hQ]
    exact div_pos (mul_pos (Real.sqrt_pos.mpr (hw y)) (hqhigh x y h)) (hsqrt x)
  -- the sum of all entries is large
  have hsum : N * (1 / ρ) - 2 * bad.card ≤ ∑ x, ∑ y, Q x y := by
    have h1 : ∀ x y, Q x y ^ 2 - (if (x, y) ∈ bad then (2 : ℝ) else 0) ≤ Q x y := by
      intro x y
      have h2 := hone x y
      by_cases h : (x, y) ∈ bad
      · rw [if_pos h]
        nlinarith [sq_nonneg (Q x y + 1)]
      · rw [if_neg h]
        have h3 := hpos x y h
        nlinarith
    have h2 : ∑ x, ∑ y, (Q x y ^ 2 - (if (x, y) ∈ bad then (2 : ℝ) else 0)) ≤
        ∑ x, ∑ y, Q x y :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => h1 x y
    have h3 : ∑ x, ∑ y, (if (x, y) ∈ bad then (2 : ℝ) else 0) = 2 * bad.card := by
      rw [← Finset.sum_product', Finset.univ_product_univ, Finset.sum_ite_mem,
        Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    simp_rw [Finset.sum_sub_distrib] at h2
    rw [h3] at h2
    simp_rw [hrow] at h2
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardX] at h2
    exact h2
  -- the correlation with the Cayley graph
  set T : ℝ := ∑ x, avgDiff s (Q x) x with hT
  have hT1 : T ≤ -((∑ x, ∑ y, Q x y) / N) := by
    rw [hT, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    unfold avgDiff
    have h1 : (∑ ω, Q x (x + s ω)) / (Fintype.card Ω : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (Finset.sum_nonpos fun ω _ => hneg x ω) (by positivity)
    linarith
  have hT2 : T ^ 2 ≤ (ε * N) ^ 2 := by
    have h1 : T = ∑ z : (Fin m → ZMod 2) × (Fin m → ZMod 2),
        Q z.1 z.2 * avgDiff s (rowProj g' w z.2) z.1 := by
      rw [hT, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← avgDiff_sum s (fun y' => Q x y') (fun y' => rowProj g' w y') x]
      congr 1
      funext y
      exact hQent x y
    rw [h1]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
    have h2 : ∑ x, ∑ y, Q x y ^ 2 = N * (1 / ρ) := by
      simp_rw [hrow]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardX]
    have h3 : ∑ y', ∑ x, avgDiff s (rowProj g' w y') x ^ 2 ≤ ε ^ 2 * (N * ρ) := by
      calc ∑ y', ∑ x, avgDiff s (rowProj g' w y') x ^ 2
          ≤ ∑ y', ε ^ 2 * ∑ y, rowProj g' w y' y ^ 2 :=
            Finset.sum_le_sum fun y' _ => mixing s hε hs _
        _ = ε ^ 2 * ∑ y', leverage g' w y' := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y' _ => ?_
            congr 1
            rw [← rowProj_sum_sq g' hw hpd y']
            refine Finset.sum_congr rfl fun y _ => ?_
            congr 1
            conv_lhs => rw [← rowProj_transpose g' hw]
            rfl
        _ ≤ ε ^ 2 * ∑ _y' : Fin m → ZMod 2, ρ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y' _ => hlev' y') (sq_nonneg ε)
        _ = ε ^ 2 * (N * ρ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardX]
    calc (∑ x, ∑ y, Q x y ^ 2) * ∑ y', ∑ x, avgDiff s (rowProj g' w y') x ^ 2
        ≤ N * (1 / ρ) * (ε ^ 2 * (N * ρ)) := by
          rw [h2]
          exact mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (ε * N) ^ 2 := by field_simp
  have hT3 : -(ε * N) ≤ T := (abs_le_of_sq_le_sq' hT2 (by positivity)).1
  have hfin : N * (1 / ρ) ≤ (ε + 2 * η) * (N * N) := by
    have h1 : (∑ x, ∑ y, Q x y) / N ≤ ε * N := by linarith
    rw [div_le_iff₀ hNpos] at h1
    nlinarith
  have h1 : N * (1 / ρ) = 1 / (2 * ((r : ℝ) + 1)) * (N * N) := by
    rw [hρdef]
    field_simp
  rw [h1] at hfin
  exact le_of_mul_le_mul_right hfin (by positivity)

end Main

end KtHardness
