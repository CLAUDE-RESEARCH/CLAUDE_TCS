import KtHardness.Circuit

/-!
# Lupanov's upper bound on circuit size

Every function of `a + b` variables has a circuit of size `≈ 2^{a+b} / s` as long as `2^{a+s}` and
`2^b` are small compared to this.
-/

namespace KtHardness

open Finset

namespace Circ

variable {n : ℕ} {𝒪 : Set (Bool → Bool → Bool)}

lemma mint_iff {a : ℕ} (e : Fin a → Fin n) (u : Fin a → Bool) (z : Fin n → Bool) :
    mint e u z = true ↔ u = fun i => z (e i) := by
  simp only [mint, decide_eq_true_eq]
  constructor
  · intro h; funext i; exact (h i).symm
  · rintro rfl i; rfl

/-- **Lupanov's construction.** The rows `u` are partitioned into `p` blocks of at most `s` rows. -/
theorem lupanov (h𝒪 : Full 𝒪) {a b p s : ℕ} (e1 : Fin a → Fin n) (e2 : Fin b → Fin n)
    (F : (Fin a → Bool) → (Fin b → Bool) → Bool) (blk : (Fin a → Bool) → Fin p)
    (hblk : ∀ i, (univ.filter fun u => blk u = i).card ≤ s) :
    Adds 𝒪 (2 ^ (a + 2) + 2 ^ (b + 2) + (p * 2 ^ s * s + p * 2 ^ b) + 2 * (p * 2 ^ s)) ∅
      {fun z : Fin n → Bool => F (fun i => z (e1 i)) (fun i => z (e2 i))} := by
  classical
  let fib : Fin p → Finset (Fin a → Bool) := fun i => univ.filter fun u => blk u = i
  let col : Fin p → (Fin b → Bool) → Finset (Fin a → Bool) := fun i v =>
    univ.filter fun u => blk u = i ∧ F u v = true
  let Q : Finset (Σ _ : Fin p, Finset (Fin a → Bool)) := univ.sigma fun i => (fib i).powerset
  have hcol : ∀ i v, col i v ⊆ fib i := by
    intro i v u hu
    simp only [col, fib, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact hu.1
  have hQcard : Q.card ≤ p * 2 ^ s := by
    rw [Finset.card_sigma]
    calc ∑ i, (fib i).powerset.card ≤ ∑ _i : Fin p, 2 ^ s := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Finset.card_powerset]
          exact Nat.pow_le_pow_right (by norm_num) (hblk i)
      _ = p * 2 ^ s := by simp
  let g : (Σ _ : Fin p, Finset (Fin a → Bool)) → BF n := fun q => Circ.orF q.2 (mint e1)
  let V : (Σ _ : Fin p, Finset (Fin a → Bool)) → Finset (Fin b → Bool) := fun q =>
    univ.filter fun v => col q.1 v = q.2
  let h : (Σ _ : Fin p, Finset (Fin a → Bool)) → BF n := fun q => Circ.orF (V q) (mint e2)
  let k : (Σ _ : Fin p, Finset (Fin a → Bool)) → BF n := fun q z => g q z && h q z
  set M : Set (BF n) := Set.range (mint e1) ∪ Set.range (mint e2) with hM
  have A12 : Adds 𝒪 (2 ^ (a + 2) + 2 ^ (b + 2)) ∅ M :=
    (adds_mint h𝒪 e1).trans ((adds_mint h𝒪 e2).mono le_rfl (Set.empty_subset _) le_rfl)
  have A3 : Adds 𝒪 (p * 2 ^ s * s) M (⋃ q ∈ Q, {g q}) := by
    refine (Adds.biUnion Q (fun q => q.2.card) (fun q => {g q}) fun q _ => ?_).mono ?_ le_rfl le_rfl
    · exact Adds.orF h𝒪 _ _ fun u _ => Or.inl ⟨u, rfl⟩
    · calc ∑ q ∈ Q, q.2.card ≤ ∑ _q ∈ Q, s := by
            refine Finset.sum_le_sum fun q hq => ?_
            have h1 := (Finset.mem_sigma.mp hq).2
            exact (Finset.card_le_card (Finset.mem_powerset.mp h1)).trans (hblk q.1)
        _ = Q.card * s := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ p * 2 ^ s * s := Nat.mul_le_mul_right _ hQcard
  have A4 : Adds 𝒪 (p * 2 ^ b) M (⋃ q ∈ Q, {h q}) := by
    refine (Adds.biUnion Q (fun q => (V q).card) (fun q => {h q}) fun q _ => ?_).mono ?_ le_rfl le_rfl
    · exact Adds.orF h𝒪 _ _ fun v _ => Or.inr ⟨v, rfl⟩
    · rw [Finset.sum_sigma]
      calc ∑ i : Fin p, ∑ W ∈ (fib i).powerset, (V ⟨i, W⟩).card = ∑ _i : Fin p, 2 ^ b := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have h1 := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin b → Bool)))
              (t := (fib i).powerset) (f := col i)
              (fun v _ => Finset.mem_coe.mpr (Finset.mem_powerset.mpr (hcol i v)))
            rw [← h1]
            simp
        _ ≤ p * 2 ^ b := by simp
  have A34 := A3.trans (A4.mono le_rfl (S' := M ∪ ⋃ q ∈ Q, {g q}) Set.subset_union_left le_rfl)
  have A5 : Adds 𝒪 (p * 2 ^ s) (M ∪ ((⋃ q ∈ Q, {g q}) ∪ ⋃ q ∈ Q, {h q})) (⋃ q ∈ Q, {k q}) := by
    refine (Adds.biUnion Q (fun _ => 1) (fun q => {k q}) fun q hq => ?_).mono ?_ le_rfl le_rfl
    · refine Adds.gate ⟨and, h𝒪.and_mem, g q, Or.inl (Or.inr (Or.inl ?_)), h q,
        Or.inl (Or.inr (Or.inr ?_)), rfl⟩
      · exact Set.mem_biUnion hq rfl
      · exact Set.mem_biUnion hq rfl
    · rw [Finset.sum_const, smul_eq_mul, mul_one]
      exact hQcard
  have A6 : Adds 𝒪 (p * 2 ^ s)
      (M ∪ ((⋃ q ∈ Q, {g q}) ∪ ⋃ q ∈ Q, {h q}) ∪ ⋃ q ∈ Q, {k q}) {Circ.orF Q k} := by
    refine (Adds.orF h𝒪 Q k fun q hq => Or.inr ?_).mono hQcard le_rfl le_rfl
    exact Set.mem_biUnion hq rfl
  have hfin : Circ.orF Q k = fun z : Fin n → Bool => F (fun i => z (e1 i)) (fun i => z (e2 i)) := by
    funext z
    rw [Bool.eq_iff_iff]
    simp only [Circ.orF, decide_eq_true_eq, k, g, h, Bool.and_eq_true, V, Finset.mem_filter,
      Finset.mem_univ, true_and, mint_iff]
    constructor
    · rintro ⟨⟨i, W⟩, hq, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
      simp only at hu hv
      rw [← hv] at hu
      exact (Finset.mem_filter.mp hu).2.2
    · intro hF
      refine ⟨⟨blk fun i => z (e1 i), col (blk fun i => z (e1 i)) fun i => z (e2 i)⟩, ?_,
        ⟨_, ?_, rfl⟩, ⟨_, rfl, rfl⟩⟩
      · exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_powerset.mpr (hcol _ _)⟩
      · simp [col, hF]
  rw [← hfin]
  have B1 := A12.trans ((A34.mono le_rfl (S' := ∅ ∪ M) Set.subset_union_right le_rfl).trans
    ((A5.mono le_rfl (S' := ∅ ∪ M ∪ ((⋃ q ∈ Q, {g q}) ∪ ⋃ q ∈ Q, {h q})) (by
      rw [Set.empty_union]) le_rfl).trans
      (A6.mono le_rfl (S' := ∅ ∪ M ∪ ((⋃ q ∈ Q, {g q}) ∪ ⋃ q ∈ Q, {h q}) ∪ ⋃ q ∈ Q, {k q}) (by
        rw [Set.empty_union]) le_rfl)))
  refine B1.mono ?_ le_rfl ?_
  · ring_nf
    exact le_rfl
  · exact fun x hx => Or.inr (Or.inr (Or.inr hx))

end Circ

end KtHardness
