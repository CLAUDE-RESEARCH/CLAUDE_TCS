import KtHardness.Lupanov

/-!
# Small circuits for shift-register codewords

The function `z ↦ L(α^z)`, where `z` is read as a number in binary, has circuits with
`n k (5k + 6) + 5k` gates if `L` is a linear functional on a field with `2^k` elements.
-/

namespace KtHardness

open Finset

namespace Circ

variable {n : ℕ} {𝒪 : Set (Bool → Bool → Bool)}

lemma ofB_toB (a : ZMod 2) : (if toB a = true then (1 : ZMod 2) else 0) = a := by
  revert a; decide

lemma sum_filter_one {ι : Type*} (I : Finset ι) (a m : ι → ZMod 2) :
    ∑ i ∈ I, a i * m i = ∑ i ∈ I with m i = 1, a i := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h (m i) with h | h <;> simp [h]

section Code

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] {k : ℕ}

/-- A linear functional of a product. -/
lemma functional_expand (bas : Module.Basis (Fin k) (ZMod 2) F) (L : F →ₗ[ZMod 2] ZMod 2) (x : F) :
    L x = ∑ r : Fin k with L (bas r) = 1, bas.repr x r := by
  conv_lhs => rw [← bas.sum_repr x]
  rw [map_sum, ← sum_filter_one]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [LinearMap.map_smul, smul_eq_mul]

/-- The product of selected constants. -/
def selProd {a : ℕ} (e : Fin a → Fin n) (α : Fin a → F) (z : Fin n → Bool) : F :=
  ∏ j, if z (e j) = true then α j else 1

/-- The coordinates of the product. -/
def coord (bas : Module.Basis (Fin k) (ZMod 2) F) {a : ℕ} (e : Fin a → Fin n) (α : Fin a → F)
    (r : Fin k) : BF n := fun z => toB (bas.repr (selProd e α z) r)

lemma adds_functional (h𝒪 : Full 𝒪) (bas : Module.Basis (Fin k) (ZMod 2) F) {a : ℕ} (e : Fin a → Fin n)
    (α : Fin a → F) (L : F →ₗ[ZMod 2] ZMod 2) :
    Adds 𝒪 (5 * k) (Set.range (coord bas e α)) {fun z => toB (L (selProd e α z))} := by
  classical
  have h := Adds.xorF (n := n) h𝒪 (univ.filter fun r : Fin k => L (bas r) = 1) (coord bas e α)
    (S := Set.range (coord bas e α)) (fun r _ => ⟨r, rfl⟩)
  have heq : Circ.xorF (univ.filter fun r : Fin k => L (bas r) = 1) (coord bas e α) =
      fun z => toB (L (selProd e α z)) := by
    funext z
    rw [functional_expand bas L]
    unfold Circ.xorF
    congr 1
    exact Finset.sum_congr rfl fun r _ => ofB_toB _
  rw [heq] at h
  exact h.mono (Nat.mul_le_mul_left 5 ((Finset.card_filter_le _ _).trans (by simp))) le_rfl le_rfl

lemma adds_coord (h𝒪 : Full 𝒪) (bas : Module.Basis (Fin k) (ZMod 2) F) {a : ℕ} (e : Fin a → Fin n)
    (α : Fin a → F) : Adds 𝒪 (a * (k * (5 * k + 6))) ∅ (Set.range (coord bas e α)) := by
  classical
  induction a with
  | zero =>
    refine (Adds.of_subset (S := ∅) ?_).mono (by omega) le_rfl le_rfl
    rintro _ ⟨r, rfl⟩
    refine Or.inr (Or.inr ⟨toB (bas.repr 1 r), ?_⟩)
    funext z; simp [coord, selProd]
  | succ a ih =>
    set e' : Fin a → Fin n := fun i => e i.castSucc with he'
    set α' : Fin a → F := fun i => α i.castSucc with hα'
    set β : F := α (Fin.last a) - 1 with hβ
    have h1 := ih e' α'
    have hsel : ∀ z : Fin n → Bool, selProd e α z =
        selProd e' α' z * (if z (e (Fin.last a)) = true then α (Fin.last a) else 1) := by
      intro z
      unfold selProd
      rw [Fin.prod_univ_castSucc]
    have hstep : ∀ r : Fin k, Adds 𝒪 (5 * k + 6) (∅ ∪ Set.range (coord bas e' α')) {coord bas e α r} := by
      intro r
      let Lr : F →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun x => bas.repr (x * β) r
          map_add' := fun x y => by simp [add_mul]
          map_smul' := fun c x => by simp }
      have h2 := (adds_functional h𝒪 bas e' α' Lr).mono le_rfl
        (S' := ∅ ∪ Set.range (coord bas e' α')) Set.subset_union_right le_rfl
      set D : BF n := fun z => toB (Lr (selProd e' α' z)) with hD
      set C : BF n := fun z => z (e (Fin.last a)) && D z with hC
      have h3 : Adds 𝒪 1 (∅ ∪ Set.range (coord bas e' α') ∪ {D}) {C} :=
        Adds.andG h𝒪 (f := fun z => z (e (Fin.last a))) (Or.inr (mem_base_proj _))
          (Or.inl (Or.inr rfl))
      have h4 : Adds 𝒪 5 (∅ ∪ Set.range (coord bas e' α') ∪ ({D} ∪ {C})) {coord bas e α r} := by
        have h6 := Adds.xorG h𝒪 (S := ∅ ∪ Set.range (coord bas e' α') ∪ ({D} ∪ {C}))
          (f := coord bas e' α' r) (g := C) (Or.inl (Or.inl (Or.inr ⟨r, rfl⟩)))
          (Or.inl (Or.inr (Or.inr rfl)))
        suffices hfun : (fun z => xor (coord bas e' α' r z) (C z)) = coord bas e α r by
          rwa [hfun] at h6
        funext z
        simp only [coord, hC, hD, hsel z]
        by_cases hz : z (e (Fin.last a)) = true
        · rw [if_pos hz, hz, Bool.true_and, ← toB_add]
          congr 1
          show bas.repr (selProd e' α' z) r + bas.repr (selProd e' α' z * β) r = _
          rw [← Finsupp.add_apply, ← map_add, hβ]
          congr 2
          ring
        · rw [if_neg hz, mul_one]
          have hz' : z (e (Fin.last a)) = false := by simpa using hz
          rw [hz']
          simp
      have h5 := (h2.trans h3).trans h4
      exact h5.mono (by omega) le_rfl Set.subset_union_right
    have h2 := Adds.biUnion univ (fun _ : Fin k => 5 * k + 6) (fun r => {coord bas e α r})
      fun r _ => hstep r
    refine (h1.trans h2).mono ?_ le_rfl ?_
    · simp
      ring_nf
      exact le_rfl
    · rintro _ ⟨r, rfl⟩
      refine Or.inr ?_
      simp

/-- **Circuits for `z ↦ L(∏ α_j^{z_j})`.** -/
theorem adds_code (h𝒪 : Full 𝒪) (bas : Module.Basis (Fin k) (ZMod 2) F) {a : ℕ} (e : Fin a → Fin n)
    (α : Fin a → F) (L : F →ₗ[ZMod 2] ZMod 2) :
    Adds 𝒪 (a * (k * (5 * k + 6)) + 5 * k) ∅ {fun z => toB (L (selProd e α z))} := by
  have h := (adds_coord h𝒪 bas e α).trans
    ((adds_functional h𝒪 bas e α L).mono le_rfl (S' := ∅ ∪ Set.range (coord bas e α))
      Set.subset_union_right le_rfl)
  exact h.mono le_rfl le_rfl Set.subset_union_right

end Code

/-! ### Numbering of the inputs -/

/-- Strings of length `a` as numbers below `2^a`. -/
def idx (a : ℕ) : (Fin a → Bool) ≃ Fin (2 ^ a) :=
  (Equiv.arrowCongr (Equiv.refl (Fin a)) finTwoEquiv.symm).trans finFunctionFinEquiv

lemma idx_val {a : ℕ} (u : Fin a → Bool) :
    ((idx a u : Fin (2 ^ a)) : ℕ) = ∑ j, (u j).toNat * 2 ^ (j : ℕ) := by
  unfold idx
  rw [Equiv.trans_apply, finFunctionFinEquiv_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  show ((finTwoEquiv.symm (u j) : Fin 2) : ℕ) = (u j).toNat
  cases u j <;> rfl

lemma pow_idx {F : Type*} [Field F] {a : ℕ} (α : F) (u : Fin a → Bool) :
    α ^ ((idx a u : Fin (2 ^ a)) : ℕ) = ∏ j, if u j = true then α ^ (2 ^ (j : ℕ)) else 1 := by
  rw [idx_val, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  cases u j <;> simp [pow_mul]

end Circ

end KtHardness
