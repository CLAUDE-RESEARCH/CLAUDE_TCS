import KtHardness.ThrXor

/-!
# Corollaries: threshold degree and unbounded-error query algorithms

Low-degree polynomials, and randomized decision trees, are combinations of few parities. So
approximating `K^t` needs large threshold degree, and many queries even for randomized
algorithms that only have to be correct with probability larger than `1/2`.
-/

namespace KtHardness

open Finset

/-- Weight of a mask. -/
def wt {n : ℕ} (S : Fin n → ZMod 2) : ℕ := (Finset.univ.filter fun i => S i ≠ 0).card

/-- Masks of weight at most `d`. -/
def lowMasks (n d : ℕ) : Finset (Fin n → ZMod 2) := Finset.univ.filter fun S => wt S ≤ d

lemma wt_zero {n : ℕ} : wt (0 : Fin n → ZMod 2) = 0 := by simp [wt]

lemma wt_add_le {n : ℕ} (S T : Fin n → ZMod 2) : wt (S + T) ≤ wt S + wt T := by
  classical
  unfold wt
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Pi.add_apply] at hi ⊢
  by_contra hcon
  push Not at hcon
  exact hi (by rw [hcon.1, hcon.2, add_zero])

/-- There are `∑_{i ≤ d} C(n,i)` masks of weight at most `d`. -/
lemma card_lowMasks_le (n d : ℕ) :
    (lowMasks n d).card ≤ ∑ i ∈ Finset.range (d + 1), n.choose i := by
  classical
  have hsub : (lowMasks n d).card ≤
      ((Finset.range (d + 1)).biUnion fun i => (Finset.univ : Finset (Fin n)).powersetCard i).card := by
    refine Finset.card_le_card_of_injOn (fun S => Finset.univ.filter fun i => S i ≠ 0) ?_ ?_
    · intro S hS
      have hS' : wt S ≤ d := by simpa [lowMasks] using hS
      simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Finset.mem_range,
        Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨wt S, by omega, rfl⟩
    · intro S _ T _ h
      have hbit : ∀ a b : ZMod 2, (a ≠ 0 ↔ b ≠ 0) → a = b := by decide
      funext i
      apply hbit
      have := Finset.ext_iff.mp h i
      simpa using this
  refine hsub.trans (Finset.card_biUnion_le.trans (le_of_eq ?_))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Functions of degree at most `d` (combinations of parities of weight at most `d`). -/
noncomputable def lowDeg (n d : ℕ) : Submodule ℝ ((Fin n → ZMod 2) → ℝ) :=
  paritySpan (lowMasks n d)

lemma chi_mem_lowDeg {n d : ℕ} {S : Fin n → ZMod 2} (h : wt S ≤ d) : chi S ∈ lowDeg n d := by
  refine Submodule.subset_span ⟨S, ?_, rfl⟩
  simpa [lowMasks] using h

lemma one_mem_lowDeg (n d : ℕ) : (1 : (Fin n → ZMod 2) → ℝ) ∈ lowDeg n d := by
  have h : (1 : (Fin n → ZMod 2) → ℝ) = chi 0 := by
    funext x; simp
  rw [h]
  exact chi_mem_lowDeg (by rw [wt_zero]; exact Nat.zero_le d)

lemma lowDeg_mono {n d e : ℕ} (h : d ≤ e) : lowDeg n d ≤ lowDeg n e := by
  refine Submodule.span_mono (Set.image_mono ?_)
  intro S hS
  have hS' : wt S ≤ d := by simpa [lowMasks] using hS
  simpa [lowMasks] using hS'.trans h

lemma mul_mem_lowDeg {n d e : ℕ} {f g : (Fin n → ZMod 2) → ℝ} (hf : f ∈ lowDeg n d)
    (hg : g ∈ lowDeg n e) : f * g ∈ lowDeg n (d + e) := by
  have h1 : f * g ∈ lowDeg n d * lowDeg n e := Submodule.mul_mem_mul hf hg
  unfold lowDeg paritySpan at h1
  rw [Submodule.span_mul_span] at h1
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨_, ⟨S, hS, rfl⟩, _, ⟨T, hT, rfl⟩, rfl⟩
  have hS' : wt S ≤ d := by simpa [lowMasks] using hS
  have hT' : wt T ≤ e := by simpa [lowMasks] using hT
  refine ⟨S + T, ?_, ?_⟩
  · have := wt_add_le S T
    simp only [lowMasks, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    omega
  · funext x
    simp only [chi, Pi.mul_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib, sgn_add]

/-- The coordinate function `x ↦ x_i ∈ {0,1}`. -/
def coord {n : ℕ} (i : Fin n) : (Fin n → ZMod 2) → ℝ := fun x => if x i = 1 then 1 else 0

lemma coord_mem_lowDeg {n : ℕ} (i : Fin n) : coord i ∈ lowDeg n 1 := by
  classical
  have hwt : wt (Pi.single i 1 : Fin n → ZMod 2) ≤ 1 := by
    unfold wt
    refine le_trans (Finset.card_le_card (t := {i}) ?_) (by simp)
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hj ⊢
    by_contra hne
    exact hj (Pi.single_eq_of_ne hne 1)
  have h : coord i = (1 / 2 : ℝ) • (1 : (Fin n → ZMod 2) → ℝ)
      - (1 / 2 : ℝ) • chi (Pi.single i 1 : Fin n → ZMod 2) := by
    funext x
    have hsum : ∑ j, (Pi.single i 1 : Fin n → ZMod 2) j * x j = x i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; rw [Pi.single_eq_of_ne hj, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hcase : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    simp only [coord, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, chi, hsum]
    rcases hcase (x i) with hx | hx <;> rw [hx] <;> norm_num
  rw [h]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (one_mem_lowDeg n 1))
    (Submodule.smul_mem _ _ (chi_mem_lowDeg hwt))

/-! ### Threshold degree -/

/-- The function on the cube computed by a real polynomial. -/
noncomputable def polyFun {n : ℕ} (P : MvPolynomial (Fin n) ℝ) : (Fin n → ZMod 2) → ℝ :=
  fun x => MvPolynomial.eval (fun i => coord i x) P

lemma prod_pow_coord_mem {n : ℕ} (s : Finset (Fin n)) (m : Fin n → ℕ) :
    (∏ i ∈ s, coord i ^ m i) ∈ lowDeg n (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_lowDeg n 0
  | insert i s his ih =>
    rw [Finset.prod_insert his, Finset.sum_insert his]
    refine mul_mem_lowDeg ?_ ih
    generalize m i = e
    induction e with
    | zero => simpa using one_mem_lowDeg n 0
    | succ e ihe =>
      rw [pow_succ]
      exact mul_mem_lowDeg ihe (coord_mem_lowDeg i)

lemma polyFun_mem_lowDeg {n d : ℕ} (P : MvPolynomial (Fin n) ℝ) (hP : P.totalDegree ≤ d) :
    polyFun P ∈ lowDeg n d := by
  classical
  have h : polyFun P = ∑ m ∈ P.support, P.coeff m • ∏ i ∈ m.support, coord i ^ m i := by
    funext x
    simp only [polyFun, MvPolynomial.eval_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.prod_apply, Pi.pow_apply]
  rw [h]
  refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
  refine lowDeg_mono ?_ (prod_pow_coord_mem m.support (fun i => m i))
  exact (MvPolynomial.le_totalDegree hm).trans hP

/-- **Threshold degree.** A real polynomial of total degree `d` cannot be negative on strings
with small `K^t` and positive on strings of high complexity, if `(∑_{i≤d} C(n,i)) * n < 2^k`. -/
theorem threshold_degree_lower_bound {k n d : ℕ} (hk : k ≠ 0) (hkn : k ≤ n) (D : Decompressor)
    (hd : (∑ i ∈ Finset.range (d + 1), n.choose i) * n < 2 ^ k)
    (P : MvPolynomial (Fin n) ℝ) (hP : P.totalDegree ≤ d) :
    ¬ ((∀ x, Kt U (40 * (n + 1) * (n + k + 1)) (toStr x) ≤
            ((2 * k + 2 * Nat.log 2 n + cLfsr : ℕ) : ℕ∞) → polyFun P x < 0) ∧
       (∀ x, ((n - k : ℕ) : ℕ∞) ≤ KD D (toStr x) → 0 < polyFun P x)) :=
  thr_xor_lower_bound hk hkn D (lowMasks n d)
    (lt_of_le_of_lt (Nat.mul_le_mul_right n (card_lowMasks_le n d)) hd) _ (polyFun_mem_lowDeg P hP)

/-! ### Unbounded-error query algorithms -/

/-- Deterministic decision trees querying bits of the input. -/
inductive DTree (n : ℕ) where
  | leaf (b : Bool)
  | node (i : Fin n) (t0 t1 : DTree n)

namespace DTree
variable {n : ℕ}

/-- Maximal number of queries. -/
def depth : DTree n → ℕ
  | leaf _ => 0
  | node _ t0 t1 => max t0.depth t1.depth + 1

/-- The answer of the tree on input `x`. -/
def accepts : DTree n → (Fin n → ZMod 2) → Bool
  | leaf b, _ => b
  | node i t0 t1, x => if x i = 1 then t1.accepts x else t0.accepts x

/-- Acceptance indicator. -/
def ind (T : DTree n) : (Fin n → ZMod 2) → ℝ := fun x => if T.accepts x then 1 else 0

lemma ind_mem_lowDeg (T : DTree n) : T.ind ∈ lowDeg n T.depth := by
  induction T with
  | leaf b =>
    cases b with
    | false =>
      have : (leaf false : DTree n).ind = 0 := by funext x; simp [ind, accepts]
      rw [this]; exact Submodule.zero_mem _
    | true =>
      have : (leaf true : DTree n).ind = 1 := by funext x; simp [ind, accepts]
      rw [this]; exact one_mem_lowDeg n _
  | node i t0 t1 ih0 ih1 =>
    have h : (node i t0 t1).ind = (1 - coord i) * t0.ind + coord i * t1.ind := by
      funext x
      by_cases hx : x i = 1 <;> simp [ind, accepts, coord, hx]
    have hc : (1 - coord i : (Fin n → ZMod 2) → ℝ) ∈ lowDeg n 1 :=
      Submodule.sub_mem _ (one_mem_lowDeg n 1) (coord_mem_lowDeg i)
    rw [h]
    refine Submodule.add_mem _ ?_ ?_
    · refine lowDeg_mono ?_ (mul_mem_lowDeg hc ih0)
      simp only [depth]; have := le_max_left t0.depth t1.depth; omega
    · refine lowDeg_mono ?_ (mul_mem_lowDeg (coord_mem_lowDeg i) ih1)
      simp only [depth]; have := le_max_right t0.depth t1.depth; omega

end DTree

/-- **Unbounded-error query complexity.** Consider any probability distribution `p` over decision
trees making at most `d` queries, where `(∑_{i≤d} C(n,i)) * n < 2^k`. It cannot accept every
string with `K^t ≤ 2k + 2 log n + c` with probability `> 1/2` and accept every string of
`D`-complexity at least `n - k` with probability `< 1/2` - no matter how small the advantage. -/
theorem unbounded_error_query_lower_bound {k n d : ℕ} (hk : k ≠ 0) (hkn : k ≤ n)
    (D : Decompressor) (hd : (∑ i ∈ Finset.range (d + 1), n.choose i) * n < 2 ^ k)
    {ι : Type*} [Fintype ι] (p : ι → ℝ) (T : ι → DTree n) (hT : ∀ i, (T i).depth ≤ d) :
    ¬ ((∀ x, Kt U (40 * (n + 1) * (n + k + 1)) (toStr x) ≤
            ((2 * k + 2 * Nat.log 2 n + cLfsr : ℕ) : ℕ∞) → 1 / 2 < ∑ i, p i * (T i).ind x) ∧
       (∀ x, ((n - k : ℕ) : ℕ∞) ≤ KD D (toStr x) → ∑ i, p i * (T i).ind x < 1 / 2)) := by
  rintro ⟨h1, h2⟩
  let f : (Fin n → ZMod 2) → ℝ := (1 / 2 : ℝ) • (1 : (Fin n → ZMod 2) → ℝ) - ∑ i, p i • (T i).ind
  have hfx : ∀ x, f x = 1 / 2 - ∑ i, p i * (T i).ind x := by
    intro x
    simp [f, Finset.sum_apply]
  have hf : f ∈ lowDeg n d := by
    refine Submodule.sub_mem _ (Submodule.smul_mem _ _ (one_mem_lowDeg n d)) ?_
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact lowDeg_mono (hT i) (T i).ind_mem_lowDeg
  refine thr_xor_lower_bound hk hkn D (lowMasks n d)
    (lt_of_le_of_lt (Nat.mul_le_mul_right n (card_lowMasks_le n d)) hd) f hf ⟨?_, ?_⟩
  · intro x hx
    rw [hfx]; have := h1 x hx; linarith
  · intro x hx
    rw [hfx]; have := h2 x hx; linarith

end KtHardness
