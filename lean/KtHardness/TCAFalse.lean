import KtHardness.ThresholdXor

/-!
# The additive two-characteristic AND bound is false

The statement "an XOR splitting `q ⊕ h = AND_S` with `deg_{F₂} q ≤ D` and `deg_{F₃} h ≤ E` forces `|S| ≤ D + E`" fails.
Counterexample: on 54 variables, `q = ⊕_{i ∈ I} e_i` with `I = {2,3,4,6,7,9,11,12}` (so `q(T)` is the parity of
`Σ_{i ∈ I} C(|T|, i)`) has `F₂`-degree `≤ 12`, and `h = q ⊕ AND_54` has `F₃`-degree `≤ 41`, while `54 > 12 + 41`.

Both functions are symmetric, so their multilinear coefficients depend only on `|S|`; the `F₃` identity reduces to 55
numerical identities in binomial coefficients, which the kernel checks with a linear-time binomial (`binomMul`).
-/

open Finset LowWeight

namespace TCAFalse

/-- Binomial coefficients by the multiplicative recursion (linear in `k`, so the kernel evaluates it quickly). -/
def binomMul (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => binomMul n k * (n - k) / (k + 1)

lemma binomMul_eq (n k : ℕ) : binomMul n k = n.choose k := by
  induction k with
  | zero => simp [binomMul]
  | succ k ih =>
    rw [binomMul, ih, ← Nat.choose_succ_right_eq]
    exact Nat.mul_div_cancel _ (Nat.succ_pos k)

/-- The index set `I`. -/
def Iset : Finset ℕ := {2, 3, 4, 6, 7, 9, 11, 12}

/-- The `F₃`-coefficients of `h` by size (`j = 0, …, 41`; zero beyond). -/
def gamL : List (ZMod 3) := [0, 0, 1, 0, 1, 1, 1, 1, 2, 1, 0, 1, 2, 0, 1, 0, 0, 1, 2, 2, 2, 2, 0, 1, 1, 2, 0, 0, 0, 0, 0, 2,
  1, 2, 0, 0, 0, 0, 1, 1, 2, 2]

def gam (j : ℕ) : ZMod 3 := gamL.getD j 0

lemma gam_eq_zero {j : ℕ} (hj : 41 < j) : gam j = 0 := by
  unfold gam; rw [List.getD_eq_default]; simp [gamL]; omega

/-- The value of `q` on sets of size `n`. -/
def qv (n : ℕ) : Bool := decide ((∑ i ∈ Iset, n.choose i) % 2 = 1)

/-- The value of `h` on sets of size `n` (out of 54). -/
def hv (n : ℕ) : Bool := xor (qv n) (decide (n = 54))

/-- **The 55 numerical identities** (kernel-checked): for every size `n ≤ 54`, the value of `h` equals
`Σ_{j ≤ n} C(n, j) γ_j` in `ZMod 3`. -/
lemma table : ∀ n < 55, ((if xor (decide ((∑ i ∈ Iset, binomMul n i) % 2 = 1)) (decide (n = 54)) then 1 else 0 : ZMod 3))
    = ∑ j ∈ range (n + 1), ((binomMul n j : ℕ) : ZMod 3) * gam j := by
  decide +kernel

/-- Likewise for `q` in `ZMod 2`. -/
lemma tableQ : ∀ n < 55, ((if decide ((∑ i ∈ Iset, binomMul n i) % 2 = 1) then 1 else 0 : ZMod 2))
    = ∑ j ∈ range (n + 1), ((binomMul n j : ℕ) : ZMod 2) * (if j ∈ Iset then 1 else 0) := by
  decide +kernel

lemma qv_eq (n : ℕ) : qv n = decide ((∑ i ∈ Iset, binomMul n i) % 2 = 1) := by
  simp [qv, binomMul_eq]

theorem additive_bound_false :
    ¬ ∀ (m D E : ℕ) (S : Finset (Fin m)) (q h : Finset (Fin m) → Bool),
      DegLE D (fun T => if q T then (1 : ZMod 2) else 0) →
      DegLE E (fun T => if h T then (1 : ZMod 3) else 0) →
      (∀ T, (xor (q T) (h T) = true ↔ S ⊆ T)) → S.card ≤ D + E := by
  intro H
  have hcard : ∀ T : Finset (Fin 54), T.card < 55 := fun T => by
    have := T.card_le_univ; simp only [Fintype.card_fin] at this; omega
  have huniv : ∀ T : Finset (Fin 54), T = univ ↔ T.card = 54 := fun T => by
    rw [← Finset.card_eq_iff_eq_univ, Fintype.card_fin]
  have h1 := H 54 12 41 univ (fun T => qv T.card) (fun T => hv T.card)
    ⟨fun S => if S.card ∈ Iset then 1 else 0, fun S hS => by
        have : S.card ∉ Iset := by simp [Iset]; omega
        simp [this],
     fun T => by
        have e := sum_powerset_apply_card (fun m => (if m ∈ Iset then (1 : ZMod 2) else 0)) (x := T)
        have t := tableQ T.card (hcard T)
        simp only [binomMul_eq] at t
        show (if qv T.card = true then (1 : ZMod 2) else 0) = ∑ S ∈ T.powerset, (if S.card ∈ Iset then (1 : ZMod 2) else 0)
        rw [e]; simp only [nsmul_eq_mul]; unfold qv; exact t⟩
    ⟨fun S => gam S.card, fun S hS => gam_eq_zero hS,
     fun T => by
        have e := sum_powerset_apply_card gam (x := T)
        have t := table T.card (hcard T)
        simp only [binomMul_eq] at t
        show (if hv T.card = true then (1 : ZMod 3) else 0) = ∑ S ∈ T.powerset, gam S.card
        rw [e]; simp only [nsmul_eq_mul]; unfold hv qv; exact t⟩
    (fun T => by
        show (xor (qv T.card) (hv T.card)) = true ↔ univ ⊆ T
        unfold hv
        cases qv T.card <;> simp [Finset.univ_subset_iff, huniv])
  simp at h1

end TCAFalse
