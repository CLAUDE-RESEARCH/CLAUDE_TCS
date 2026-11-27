import KtHardness.SignRank
import KtHardness.Lfsr

/-!
# Boolean circuits: straight-line programs over a basis of binary operations

A circuit is a list of Boolean functions (latest first), each of which is an operation of the basis `𝒪`
applied to two functions that are inputs, constants, or occur earlier. The size is the number of gates.
Negation is the operation `fun x _ => !x`, and it is counted like every other gate.
-/

namespace KtHardness

open Finset

/-- Boolean functions of `n` variables. -/
abbrev BF (n : ℕ) := (Fin n → Bool) → Bool

namespace Circ

variable {n : ℕ}

/-- Inputs and constants. -/
def base (n : ℕ) : Set (BF n) := {g | (∃ i, g = fun z => z i) ∨ ∃ b, g = fun _ => b}

/-- The functions available after a list of gates. -/
def avail (L : List (BF n)) : Set (BF n) := base n ∪ {g | g ∈ L}

/-- `g` is computed by one gate from functions in `S`. -/
def IsGate (𝒪 : Set (Bool → Bool → Bool)) (S : Set (BF n)) (g : BF n) : Prop :=
  ∃ op ∈ 𝒪, ∃ a ∈ S, ∃ b ∈ S, g = fun z => op (a z) (b z)

/-- Circuits. -/
inductive IsCircuit (𝒪 : Set (Bool → Bool → Bool)) : List (BF n) → Prop
  | nil : IsCircuit 𝒪 []
  | cons {g : BF n} {L : List (BF n)} :
      IsCircuit 𝒪 L → IsGate 𝒪 (avail L) g → IsCircuit 𝒪 (g :: L)

/-- `f` is computed by a circuit over the basis `𝒪` with at most `s` gates. -/
def SizeLE (𝒪 : Set (Bool → Bool → Bool)) (f : BF n) (s : ℕ) : Prop :=
  ∃ L, IsCircuit 𝒪 L ∧ L.length ≤ s ∧ f ∈ avail L

/-- Negation, as a binary operation. -/
def notOp : Bool → Bool → Bool := fun x _ => !x

/-- The basis contains conjunction, disjunction and negation. -/
structure Full (𝒪 : Set (Bool → Bool → Bool)) : Prop where
  and_mem : and ∈ 𝒪
  or_mem : or ∈ 𝒪
  not_mem : notOp ∈ 𝒪

lemma full_univ : Full Set.univ := ⟨trivial, trivial, trivial⟩

/-- The De Morgan basis. -/
def deMorgan : Set (Bool → Bool → Bool) := {and, or, notOp}

lemma full_deMorgan : Full deMorgan := ⟨Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩

lemma IsGate.mono {𝒪 𝒪' : Set (Bool → Bool → Bool)} (h : 𝒪 ⊆ 𝒪') {S : Set (BF n)} {g : BF n}
    (hg : IsGate 𝒪 S g) : IsGate 𝒪' S g := by
  obtain ⟨op, hop, rest⟩ := hg
  exact ⟨op, h hop, rest⟩

lemma IsCircuit.mono {𝒪 𝒪' : Set (Bool → Bool → Bool)} (h : 𝒪 ⊆ 𝒪') {L : List (BF n)}
    (hL : IsCircuit 𝒪 L) : IsCircuit 𝒪' L := by
  induction hL with
  | nil => exact IsCircuit.nil
  | cons _ hg ih => exact ih.cons (hg.mono h)

lemma SizeLE.mono_basis {𝒪 𝒪' : Set (Bool → Bool → Bool)} (h : 𝒪 ⊆ 𝒪') {f : BF n} {s : ℕ}
    (hf : SizeLE 𝒪 f s) : SizeLE 𝒪' f s := by
  obtain ⟨L, h1, h2, h3⟩ := hf
  exact ⟨L, h1.mono h, h2, h3⟩

lemma base_subset (L : List (BF n)) : base n ⊆ avail L := Set.subset_union_left

lemma mem_base_proj (i : Fin n) : (fun z => z i : BF n) ∈ base n := Or.inl ⟨i, rfl⟩

lemma mem_base_const (b : Bool) : (fun _ => b : BF n) ∈ base n := Or.inr ⟨b, rfl⟩

lemma avail_cons (g : BF n) (L : List (BF n)) : avail (g :: L) = insert g (avail L) := by
  ext h
  simp only [avail, Set.mem_union, Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff]
  tauto

/-- From functions in `S` one can compute all functions in `T` with at most `c` more gates. -/
def Adds (𝒪 : Set (Bool → Bool → Bool)) (c : ℕ) (S T : Set (BF n)) : Prop :=
  ∀ L, IsCircuit 𝒪 L → S ⊆ avail L →
    ∃ L', IsCircuit 𝒪 L' ∧ avail L ⊆ avail L' ∧ T ⊆ avail L' ∧ L'.length ≤ L.length + c

variable {𝒪 : Set (Bool → Bool → Bool)}

lemma Adds.of_subset {S T : Set (BF n)} (h : T ⊆ S ∪ base n) : Adds 𝒪 0 S T := by
  intro L hL hS
  refine ⟨L, hL, le_rfl, fun g hg => ?_, by simp⟩
  rcases h hg with h | h
  · exact hS h
  · exact base_subset L h

lemma Adds.mono {c c' : ℕ} {S S' T T' : Set (BF n)} (h : Adds 𝒪 c S T) (hc : c ≤ c') (hS : S ⊆ S')
    (hT : T' ⊆ T) : Adds 𝒪 c' S' T' := by
  intro L hL hSL
  obtain ⟨L', h1, h2, h3, h4⟩ := h L hL (hS.trans hSL)
  exact ⟨L', h1, h2, hT.trans h3, by omega⟩

lemma Adds.trans {c c' : ℕ} {S T T' : Set (BF n)} (h : Adds 𝒪 c S T)
    (h' : Adds 𝒪 c' (S ∪ T) T') : Adds 𝒪 (c + c') S (T ∪ T') := by
  intro L hL hS
  obtain ⟨L1, h1, h2, h3, h4⟩ := h L hL hS
  obtain ⟨L2, k1, k2, k3, k4⟩ := h' L1 h1 (Set.union_subset (hS.trans h2) h3)
  exact ⟨L2, k1, h2.trans k2, Set.union_subset (h3.trans k2) k3, by omega⟩

lemma Adds.gate {S : Set (BF n)} {g : BF n} (h : IsGate 𝒪 (S ∪ base n) g) : Adds 𝒪 1 S {g} := by
  intro L hL hS
  have hsub : S ∪ base n ⊆ avail L := Set.union_subset hS (base_subset L)
  obtain ⟨op, hop, a, ha, b, hb, hg⟩ := h
  refine ⟨g :: L, hL.cons ⟨op, hop, a, hsub ha, b, hsub hb, hg⟩, ?_, ?_, by simp⟩
  · rw [avail_cons]; exact Set.subset_insert _ _
  · rw [avail_cons]; intro h hh; exact Or.inl hh

lemma Adds.biUnion {ι : Type*} (I : Finset ι) (c : ι → ℕ) {S : Set (BF n)} (T : ι → Set (BF n))
    (h : ∀ i ∈ I, Adds 𝒪 (c i) S (T i)) : Adds 𝒪 (∑ i ∈ I, c i) S (⋃ i ∈ I, T i) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact Adds.of_subset (by simp)
  | insert i I hi ih =>
    have h1 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have h2 := (h i (Finset.mem_insert_self i I)).mono le_rfl
      (S' := S ∪ ⋃ j ∈ I, T j) Set.subset_union_left le_rfl
    have h3 := h1.trans h2
    refine h3.mono (by rw [Finset.sum_insert hi, add_comm]) le_rfl ?_
    rw [Finset.set_biUnion_insert, Set.union_comm]

/-- Disjunctions. -/
def orF {ι : Type*} (I : Finset ι) (g : ι → BF n) : BF n := fun z => decide (∃ i ∈ I, g i z = true)

lemma Adds.orF (h𝒪 : Full 𝒪) {ι : Type*} (I : Finset ι) (g : ι → BF n) {S : Set (BF n)}
    (h : ∀ i ∈ I, g i ∈ S) : Adds 𝒪 I.card S {Circ.orF I g} := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine Adds.of_subset ?_
    rintro _ rfl
    refine Or.inr (Or.inr ⟨false, ?_⟩)
    funext z; simp [Circ.orF]
  | insert i I hi ih =>
    have h1 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have h2 : Adds 𝒪 1 (S ∪ {Circ.orF I g}) {Circ.orF (insert i I) g} := by
      refine Adds.gate ⟨or, h𝒪.or_mem, g i, Or.inl (Or.inl (h i (Finset.mem_insert_self i I))),
        Circ.orF I g, Or.inl (Or.inr rfl), ?_⟩
      funext z
      simp only [Circ.orF, Finset.mem_insert, exists_eq_or_imp]
      by_cases h3 : g i z = true <;> simp [h3]
    refine (h1.trans h2).mono (by rw [Finset.card_insert_of_notMem hi]) le_rfl Set.subset_union_right

/-- Negation costs one gate. -/
lemma Adds.notG (h𝒪 : Full 𝒪) {S : Set (BF n)} {f : BF n} (hf : f ∈ S ∪ base n) :
    Adds 𝒪 1 S {fun z => !(f z)} :=
  Adds.gate ⟨notOp, h𝒪.not_mem, f, hf, f, hf, rfl⟩

/-- Conjunction costs one gate. -/
lemma Adds.andG (h𝒪 : Full 𝒪) {S : Set (BF n)} {f g : BF n} (hf : f ∈ S ∪ base n)
    (hg : g ∈ S ∪ base n) : Adds 𝒪 1 S {fun z => f z && g z} :=
  Adds.gate ⟨and, h𝒪.and_mem, f, hf, g, hg, rfl⟩

/-- Exclusive or costs at most five gates. -/
lemma Adds.xorG (h𝒪 : Full 𝒪) {S : Set (BF n)} {f g : BF n} (hf : f ∈ S ∪ base n)
    (hg : g ∈ S ∪ base n) : Adds 𝒪 5 S {fun z => xor (f z) (g z)} := by
  have lift : ∀ {T : Set (BF n)} {h : BF n}, h ∈ S ∪ base n → h ∈ S ∪ T ∪ base n := by
    rintro T h (h1 | h1)
    · exact Or.inl (Or.inl h1)
    · exact Or.inr h1
  have h1 : Adds 𝒪 1 S {fun z => !(f z)} := Adds.notG h𝒪 hf
  have h2 := h1.trans (Adds.notG h𝒪 (S := S ∪ {fun z => !(f z)}) (lift hg))
  have h3 := h2.trans (Adds.andG h𝒪 (f := f) (g := fun z => !(g z)) (lift hf)
    (Or.inl (Or.inr (Or.inr rfl))))
  have h4 := h3.trans (Adds.andG h𝒪 (f := fun z => !(f z)) (g := g)
    (Or.inl (Or.inr (Or.inl (Or.inl rfl)))) (lift hg))
  have h5 := h4.trans (Adds.gate (𝒪 := 𝒪) (g := fun z => xor (f z) (g z))
    ⟨or, h𝒪.or_mem, fun z => f z && !(g z), Or.inl (Or.inr (Or.inl (Or.inr rfl))),
      fun z => !(f z) && g z, Or.inl (Or.inr (Or.inr rfl)), by
        funext z
        show xor (f z) (g z) = ((f z && !(g z)) || (!(f z) && g z))
        cases f z <;> cases g z <;> rfl⟩)
  exact h5.mono le_rfl le_rfl Set.subset_union_right

/-- Sums modulo two. -/
def xorF {ι : Type*} (I : Finset ι) (g : ι → BF n) : BF n :=
  fun z => toB (∑ i ∈ I, if g i z = true then (1 : ZMod 2) else 0)

lemma Adds.xorF (h𝒪 : Full 𝒪) {ι : Type*} (I : Finset ι) (g : ι → BF n) {S : Set (BF n)}
    (h : ∀ i ∈ I, g i ∈ S) : Adds 𝒪 (5 * I.card) S {Circ.xorF I g} := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine Adds.of_subset ?_
    rintro _ rfl
    refine Or.inr (Or.inr ⟨false, ?_⟩)
    funext z; simp [Circ.xorF]
  | insert i I hi ih =>
    have h1 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have h2 : Adds 𝒪 5 (S ∪ {Circ.xorF I g}) {Circ.xorF (insert i I) g} := by
      have h3 := Adds.xorG h𝒪 (S := S ∪ {Circ.xorF I g}) (f := g i) (g := Circ.xorF I g)
        (Or.inl (Or.inl (h i (Finset.mem_insert_self i I)))) (Or.inl (Or.inr rfl))
      have e : (fun z => xor (g i z) (Circ.xorF I g z)) = Circ.xorF (insert i I) g := by
        funext z
        simp only [Circ.xorF, Finset.sum_insert hi, toB_add]
        congr 1
        cases g i z <;> decide
      rwa [e] at h3
    refine (h1.trans h2).mono (by rw [Finset.card_insert_of_notMem hi]; omega) le_rfl
      Set.subset_union_right

lemma SizeLE.of_adds {c : ℕ} {T : Set (BF n)} (h : Adds 𝒪 c ∅ T) {f : BF n} (hf : f ∈ T) :
    SizeLE 𝒪 f c := by
  obtain ⟨L, h1, -, h3, h4⟩ := h [] IsCircuit.nil (Set.empty_subset _)
  exact ⟨L, h1, by simpa using h4, h3 hf⟩

lemma SizeLE.mono {f : BF n} {s s' : ℕ} (h : SizeLE 𝒪 f s) (hs : s ≤ s') : SizeLE 𝒪 f s' := by
  obtain ⟨L, h1, h2, h3⟩ := h
  exact ⟨L, h1, h2.trans hs, h3⟩

/-! ### Minterms -/

/-- The conjunction `⋀_i (z_{e i} = u_i)`. -/
def mint {a : ℕ} (e : Fin a → Fin n) (u : Fin a → Bool) : BF n :=
  fun z => decide (∀ i, z (e i) = u i)

/-- All minterms in `a` variables cost at most `2^{a+2}` gates. -/
lemma adds_mint (h𝒪 : Full 𝒪) {a : ℕ} (e : Fin a → Fin n) :
    Adds 𝒪 (2 ^ (a + 2)) ∅ (Set.range (mint e)) := by
  induction a with
  | zero =>
    refine (Adds.of_subset (S := ∅) ?_).mono (Nat.zero_le _) le_rfl le_rfl
    rintro _ ⟨u, rfl⟩
    refine Or.inr (Or.inr ⟨true, ?_⟩)
    funext z; simp [mint]
  | succ a ih =>
    have h1 := ih fun i => e i.castSucc
    set M : Set (BF n) := Set.range (mint fun i => e i.castSucc) with hM
    have hstep : ∀ u : Fin (a + 1) → Bool, Adds 𝒪 2 (∅ ∪ M) {mint e u} := by
      intro u
      have hmem : mint (fun i => e i.castSucc) (fun i => u i.castSucc) ∈ ∅ ∪ M ∪ base n :=
        Or.inl (Or.inr ⟨_, rfl⟩)
      cases hu : u (Fin.last a) with
      | true =>
        have h2 := Adds.andG h𝒪 (S := ∅ ∪ M) hmem
          (Or.inr (mem_base_proj (e (Fin.last a))))
        have e2 : (fun z => mint (fun i => e i.castSucc) (fun i => u i.castSucc) z &&
            z (e (Fin.last a))) = mint e u := by
          funext z
          simp only [mint, Fin.forall_fin_succ', hu]
          by_cases h3 : ∀ i : Fin a, z (e i.castSucc) = u i.castSucc <;>
            cases z (e (Fin.last a)) <;> simp [h3]
        rw [e2] at h2
        exact h2.mono (by norm_num) le_rfl le_rfl
      | false =>
        have h2 := Adds.notG h𝒪 (S := ∅ ∪ M) (Or.inr (mem_base_proj (e (Fin.last a))))
        have h3 := h2.trans (Adds.andG h𝒪
          (f := mint (fun i => e i.castSucc) (fun i => u i.castSucc))
          (g := fun z => !(z (e (Fin.last a))))
          (Or.inl (Or.inl (Or.inr ⟨_, rfl⟩))) (Or.inl (Or.inr rfl)))
        have e2 : (fun z => mint (fun i => e i.castSucc) (fun i => u i.castSucc) z &&
            !(z (e (Fin.last a)))) = mint e u := by
          funext z
          simp only [mint, Fin.forall_fin_succ', hu]
          by_cases h3 : ∀ i : Fin a, z (e i.castSucc) = u i.castSucc <;>
            cases z (e (Fin.last a)) <;> simp [h3]
        rw [e2] at h3
        exact h3.mono le_rfl le_rfl Set.subset_union_right
    have h2 := Adds.biUnion (univ : Finset (Fin (a + 1) → Bool)) (fun _ => 2)
      (fun u => {mint e u}) fun u _ => hstep u
    refine (h1.trans h2).mono ?_ le_rfl ?_
    · simp [pow_succ]
      ring_nf
      exact le_rfl
    · rintro _ ⟨u, rfl⟩
      refine Or.inr ?_
      simp

end Circ

end KtHardness
