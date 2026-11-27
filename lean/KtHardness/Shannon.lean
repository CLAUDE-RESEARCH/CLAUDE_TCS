import KtHardness.Circuit

/-!
# Shannon's counting bound, with the correct leading constant

At most `(192 s)^s · (s+1) s + …` Boolean functions have circuits with at most `s` gates. The factor
`s!` gained by forgetting the order of the gates is what makes the leading constant `1`.
-/

namespace KtHardness

open Finset

namespace Circ

variable {n : ℕ} {𝒪 : Set (Bool → Bool → Bool)}

/-! ### Normal form -/

lemma exists_nodup [DecidableEq (BF n)] {L : List (BF n)} (hL : IsCircuit 𝒪 L) :
    ∃ L', IsCircuit 𝒪 L' ∧ L'.Nodup ∧ avail L' = avail L ∧ L'.length ≤ L.length := by
  induction hL with
  | nil => exact ⟨[], IsCircuit.nil, List.nodup_nil, rfl, le_rfl⟩
  | @cons g L hL hg ih =>
    obtain ⟨L', h1, h2, h3, h4⟩ := ih
    by_cases hgL : g ∈ L'
    · refine ⟨L', h1, h2, ?_, by simp; omega⟩
      rw [avail_cons, ← h3, Set.insert_eq_of_mem (Or.inr hgL)]
    · refine ⟨g :: L', h1.cons (by rw [h3]; exact hg), List.nodup_cons.mpr ⟨hgL, h2⟩, ?_, by simp; omega⟩
      rw [avail_cons, avail_cons, h3]

/-! ### Descriptions -/

/-- Operands: a gate, an input, or a constant. -/
abbrev Src (n s : ℕ) := Fin s ⊕ (Fin n ⊕ Bool)

/-- Descriptions of circuits with `s` labelled gates. -/
abbrev Desc (n s : ℕ) := Fin s → (Bool → Bool → Bool) × Src n s × Src n s

/-- The value of an operand. -/
def val {s : ℕ} (τ : Fin s → BF n) : Src n s → BF n
  | .inl j => τ j
  | .inr (.inl i) => fun z => z i
  | .inr (.inr b) => fun _ => b

/-- `d` is an acyclic description of the gates `τ`. -/
def Realizes {s : ℕ} (τ : Fin s → BF n) (d : Desc n s) : Prop :=
  (∀ j, τ j = fun z => (d j).1 (val τ (d j).2.1 z) (val τ (d j).2.2 z)) ∧
    ∃ rank : Fin s → ℕ, ∀ j j', ((d j).2.1 = .inl j' ∨ (d j).2.2 = .inl j') → rank j' < rank j

lemma realizes_inj {s : ℕ} {τ τ' : Fin s → BF n} {d : Desc n s} (h : Realizes τ d)
    (h' : Realizes τ' d) : τ = τ' := by
  obtain ⟨h1, rank, hr⟩ := h
  obtain ⟨h1', -⟩ := h'
  have key : ∀ N j, rank j < N → τ j = τ' j := by
    intro N
    induction N with
    | zero => intro j hj; omega
    | succ N ih =>
      intro j hj
      have hval : ∀ src : Src n s, (∀ j', src = .inl j' → rank j' < rank j) →
          val τ src = val τ' src := by
        intro src hsrc
        rcases src with j' | i | b
        · exact ih j' (by have := hsrc j' rfl; omega)
        · rfl
        · rfl
      rw [h1 j, h1' j, hval _ fun j' e => hr j j' (Or.inl e), hval _ fun j' e => hr j j' (Or.inr e)]
  funext j
  exact key _ j (Nat.lt_succ_self _)

lemma realizes_perm {s : ℕ} {τ : Fin s → BF n} {d : Desc n s} (h : Realizes τ d)
    (π : Equiv.Perm (Fin s)) : ∃ d', Realizes (τ ∘ π) d' := by
  obtain ⟨h1, rank, hr⟩ := h
  let m : Src n s → Src n s := Sum.map π.symm id
  have hm : ∀ src, val (τ ∘ π) (m src) = val τ src := by
    intro src
    rcases src with j | i | b
    · simp [m, val]
    · rfl
    · rfl
  refine ⟨fun j => ((d (π j)).1, m (d (π j)).2.1, m (d (π j)).2.2), ?_, rank ∘ π, ?_⟩
  · intro j
    simp only [hm]
    exact h1 (π j)
  · intro j j' hj
    have hinl : ∀ src, m src = .inl j' → src = .inl (π j') := by
      intro src hsrc
      rcases src with j'' | i | b
      · simp only [m, Sum.map_inl, Sum.inl.injEq] at hsrc
        rw [← hsrc, Equiv.apply_symm_apply]
      · simp [m] at hsrc
      · simp [m] at hsrc
    exact hr (π j) (π j') (hj.imp (hinl _) (hinl _))

lemma IsCircuit.drop {L : List (BF n)} (hL : IsCircuit 𝒪 L) (j : ℕ) : IsCircuit 𝒪 (L.drop j) := by
  induction j generalizing L with
  | zero => simpa using hL
  | succ j ih =>
    cases hL with
    | nil => simpa using IsCircuit.nil
    | cons hL hg => simpa using ih hL

lemma IsCircuit.gate_getElem {L : List (BF n)} (hL : IsCircuit 𝒪 L) (j : ℕ) (hj : j < L.length) :
    IsGate 𝒪 (avail (L.drop (j + 1))) L[j] := by
  have h := hL.drop j
  rw [List.drop_eq_getElem_cons hj] at h
  cases h with
  | cons _ hg => exact hg

/-- Every circuit has a description. -/
lemma realizes_of_circuit {L : List (BF n)} (hL : IsCircuit 𝒪 L) :
    ∃ d, Realizes (fun j : Fin L.length => L[(j : ℕ)]) d := by
  classical
  have hsrc : ∀ (j : Fin L.length) (a : BF n), a ∈ avail (L.drop ((j : ℕ) + 1)) →
      ∃ src : Src n L.length, val (fun j : Fin L.length => L[(j : ℕ)]) src = a ∧
        ∀ j', src = .inl j' → j < j' := by
    rintro j a ((⟨i, rfl⟩ | ⟨b, rfl⟩) | ha)
    · exact ⟨.inr (.inl i), rfl, by simp⟩
    · exact ⟨.inr (.inr b), rfl, by simp⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_drop_iff_getElem.mp ha
      refine ⟨.inl ⟨(j : ℕ) + 1 + i, by omega⟩, rfl, ?_⟩
      intro j' hj'
      rw [← Sum.inl.inj hj']
      exact Fin.lt_def.mpr (by show (j : ℕ) < (j : ℕ) + 1 + i; omega)
  have hgate : ∀ j : Fin L.length, ∃ (op : Bool → Bool → Bool) (sa sb : Src n L.length),
      (L[(j : ℕ)] = fun z => op (val (fun j : Fin L.length => L[(j : ℕ)]) sa z)
        (val (fun j : Fin L.length => L[(j : ℕ)]) sb z)) ∧
      (∀ j', sa = .inl j' → j < j') ∧ (∀ j', sb = .inl j' → j < j') := by
    intro j
    obtain ⟨op, -, a, ha, b, hb, hg⟩ := hL.gate_getElem j j.isLt
    obtain ⟨sa, hsa, hsa'⟩ := hsrc j a ha
    obtain ⟨sb, hsb, hsb'⟩ := hsrc j b hb
    exact ⟨op, sa, sb, by rw [hsa, hsb]; exact hg, hsa', hsb'⟩
  choose op sa sb h1 h2 h3 using hgate
  refine ⟨fun j => (op j, sa j, sb j), h1, fun j => L.length - j, ?_⟩
  rintro j j' (hj | hj)
  · have := Fin.lt_def.mp (h2 j j' hj)
    have := j'.isLt
    show L.length - (j' : ℕ) < L.length - (j : ℕ)
    omega
  · have := Fin.lt_def.mp (h3 j j' hj)
    have := j'.isLt
    show L.length - (j' : ℕ) < L.length - (j : ℕ)
    omega

/-! ### Counting -/

/-- The sets of `s` gates of circuits. -/
noncomputable def gateSets (n s : ℕ) : Finset (Finset (BF n)) := by
  classical
  exact (univ.filter fun τ : Fin s → BF n => Function.Injective τ ∧ ∃ d, Realizes τ d).image
    fun τ => univ.image τ

/-- **Counting circuits up to renaming of the gates.** -/
lemma card_gateSets_mul (n s : ℕ) :
    (gateSets n s).card * s.factorial ≤ (16 * (s + (n + 2)) ^ 2) ^ s := by
  classical
  set T : Finset (Fin s → BF n) :=
    univ.filter fun τ : Fin s → BF n => Function.Injective τ ∧ ∃ d, Realizes τ d with hT
  have hTcard : T.card ≤ Fintype.card (Desc n s) := by
    have hch : ∀ τ : T, ∃ d, Realizes (τ : Fin s → BF n) d := fun τ =>
      (Finset.mem_filter.mp τ.2).2.2
    choose d hd using hch
    have hinj : Function.Injective d := by
      intro τ τ' h
      have h1 := hd τ
      rw [h] at h1
      exact Subtype.ext (realizes_inj h1 (hd τ'))
    simpa using Fintype.card_le_of_injective d hinj
  have hdesc : Fintype.card (Desc n s) = (16 * (s + (n + 2)) ^ 2) ^ s := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_prod, Fintype.card_sum, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool]
    congr 1
    norm_num
    ring
  have hfib : ∀ G ∈ gateSets n s, s.factorial ≤ (T.filter fun τ => univ.image τ = G).card := by
    intro G hG
    unfold gateSets at hG
    obtain ⟨τ, hτ, hτG⟩ := Finset.mem_image.mp hG
    obtain ⟨-, hinj, d, hd⟩ := Finset.mem_filter.mp hτ
    have h1 : (univ.image fun π : Equiv.Perm (Fin s) => τ ∘ π) ⊆
        T.filter fun τ => univ.image τ = G := by
      intro τ' hτ'
      obtain ⟨π, -, rfl⟩ := Finset.mem_image.mp hτ'
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hinj.comp π.injective, realizes_perm hd π⟩, ?_⟩
      rw [← hτG]
      ext g
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp]
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨π j, rfl⟩
      · rintro ⟨j, rfl⟩; exact ⟨π.symm j, by simp⟩
    have h2 : (univ.image fun π : Equiv.Perm (Fin s) => τ ∘ π).card = s.factorial := by
      rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      intro π π' h
      ext j
      have := congrFun h j
      exact congrArg Fin.val (hinj this)
    rw [← h2]
    exact Finset.card_le_card h1
  have hsum : T.card = ∑ G ∈ gateSets n s, (T.filter fun τ => univ.image τ = G).card := by
    refine Finset.card_eq_sum_card_fiberwise fun τ hτ => ?_
    unfold gateSets
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨τ, hτ, rfl⟩)
  calc (gateSets n s).card * s.factorial = ∑ _G ∈ gateSets n s, s.factorial := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ G ∈ gateSets n s, (T.filter fun τ => univ.image τ = G).card := Finset.sum_le_sum hfib
    _ = T.card := hsum.symm
    _ ≤ Fintype.card (Desc n s) := hTcard
    _ = (16 * (s + (n + 2)) ^ 2) ^ s := hdesc

/-- The inputs and constants, as a finite set. -/
noncomputable def baseFinset (n : ℕ) : Finset (BF n) := by
  classical
  exact (univ.image fun i : Fin n => (fun z => z i : BF n)) ∪ univ.image fun b : Bool => (fun _ => b : BF n)

lemma card_baseFinset_le (n : ℕ) : (baseFinset n).card ≤ n + 2 := by
  classical
  unfold baseFinset
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact Finset.card_image_le.trans (by simp)
  · exact Finset.card_image_le.trans (by simp)

/-- All functions with circuits of size `s` occur in a gate set. -/
lemma mem_of_sizeLE {f : BF n} {s : ℕ} (h : SizeLE 𝒪 f s) :
    f ∈ baseFinset n ∨ ∃ s' ∈ Finset.range (s + 1), ∃ G ∈ gateSets n s', f ∈ G := by
  classical
  obtain ⟨L, hL, hlen, hf⟩ := h
  obtain ⟨L', h1, h2, h3, h4⟩ := exists_nodup hL
  rw [← h3] at hf
  rcases hf with (⟨i, rfl⟩ | ⟨b, rfl⟩) | hf
  · left
    unfold baseFinset
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  · left
    unfold baseFinset
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩)
  · right
    refine ⟨L'.length, Finset.mem_range.mpr (by omega),
      univ.image (fun j : Fin L'.length => L'[(j : ℕ)]), ?_, ?_⟩
    · unfold gateSets
      refine Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
        realizes_of_circuit h1⟩, rfl⟩
      intro j j' hj
      exact Fin.ext ((List.Nodup.getElem_inj_iff h2).mp hj)
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
      exact Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩

lemma card_gateSet_le {s : ℕ} {G : Finset (BF n)} (hG : G ∈ gateSets n s) : G.card ≤ s := by
  classical
  unfold gateSets at hG
  obtain ⟨τ, -, rfl⟩ := Finset.mem_image.mp hG
  exact Finset.card_image_le.trans (by simp)

lemma pow_self_le (s : ℕ) : s ^ s ≤ 3 ^ s * s.factorial := by
  have h1 : (s : ℝ) ^ s / s.factorial ≤ Real.exp s := Real.pow_div_factorial_le_exp (s : ℝ) (by positivity) s
  have h2 : Real.exp s ≤ 3 ^ s := by
    have h3 : Real.exp (s : ℝ) = Real.exp 1 ^ s := by rw [← Real.exp_nat_mul, mul_one]
    rw [h3]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le s
  have h4 : (0 : ℝ) < s.factorial := by exact_mod_cast s.factorial_pos
  have h5 : (s : ℝ) ^ s ≤ 3 ^ s * s.factorial := by
    rw [div_le_iff₀ h4] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h2 h4.le)
  exact_mod_cast h5

/-- The number of gate sets, for at least `n + 2` gates. -/
lemma card_gateSets_le_of_le {s : ℕ} (hs : n + 2 ≤ s) : (gateSets n s).card ≤ (192 * s) ^ s := by
  have h1 := card_gateSets_mul n s
  have h2 := pow_self_le s
  have hs0 : 0 < s := by omega
  have h3 : (gateSets n s).card * s ^ s ≤ (192 * s) ^ s * s ^ s := by
    calc (gateSets n s).card * s ^ s ≤ (gateSets n s).card * (3 ^ s * s.factorial) :=
          Nat.mul_le_mul_left _ h2
      _ = 3 ^ s * ((gateSets n s).card * s.factorial) := by ring
      _ ≤ 3 ^ s * (16 * (s + (n + 2)) ^ 2) ^ s := Nat.mul_le_mul_left _ h1
      _ = (48 * (s + (n + 2)) ^ 2) ^ s := by rw [← mul_pow]; congr 1; ring
      _ ≤ (48 * (2 * s) ^ 2) ^ s := by
          refine Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)) s
      _ = (192 * s) ^ s * s ^ s := by rw [← mul_pow]; congr 1; ring
  exact Nat.le_of_mul_le_mul_right h3 (pow_pos hs0 s)

/-- The number of gate sets, for fewer than `n + 2` gates. -/
lemma card_gateSets_le_of_lt {s : ℕ} (hs : s < n + 2) :
    (gateSets n s).card ≤ (16 * (2 * (n + 2)) ^ 2) ^ (n + 2) := by
  have h1 := card_gateSets_mul n s
  calc (gateSets n s).card ≤ (gateSets n s).card * s.factorial :=
        Nat.le_mul_of_pos_right _ s.factorial_pos
    _ ≤ (16 * (s + (n + 2)) ^ 2) ^ s := h1
    _ ≤ (16 * (2 * (n + 2)) ^ 2) ^ s := by
        refine Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)) s
    _ ≤ (16 * (2 * (n + 2)) ^ 2) ^ (n + 2) := Nat.pow_le_pow_right (by positivity) hs.le

/-- **Shannon's counting bound**: every set of functions with circuits of size at most `s` is small. -/
theorem card_sizeLE_le {s X : ℕ} (hX1 : (192 * s) ^ s ≤ X)
    (hX2 : (16 * (2 * (n + 2)) ^ 2) ^ (n + 2) ≤ X)
    (B : Finset (BF n)) (hB : ∀ f ∈ B, SizeLE 𝒪 f s) :
    B.card ≤ (n + 2) + (s + 1) * (X * s) := by
  classical
  have hsub : B ⊆
      baseFinset n ∪ (Finset.range (s + 1)).biUnion fun s' => (gateSets n s').biUnion id := by
    intro f hf
    rcases mem_of_sizeLE (hB f hf) with h | ⟨s', hs', G, hG, hfG⟩
    · exact Finset.mem_union_left _ h
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s', hs', ?_⟩)
      exact Finset.mem_biUnion.mpr ⟨G, hG, hfG⟩
  have hG : ∀ s' ∈ Finset.range (s + 1), ((gateSets n s').biUnion id).card ≤ X * s := by
    intro s' hs'
    have hs'' : s' ≤ s := by have := Finset.mem_range.mp hs'; omega
    have h1 : (gateSets n s').card ≤ X := by
      by_cases h : n + 2 ≤ s'
      · refine (card_gateSets_le_of_le h).trans (le_trans ?_ hX1)
        calc (192 * s') ^ s' ≤ (192 * s) ^ s' := Nat.pow_le_pow_left (by omega) s'
          _ ≤ (192 * s) ^ s := Nat.pow_le_pow_right (by omega) hs''
      · exact (card_gateSets_le_of_lt (by omega)).trans hX2
    calc ((gateSets n s').biUnion id).card ≤ ∑ G ∈ gateSets n s', (id G).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _G ∈ gateSets n s', s := Finset.sum_le_sum fun G hG => (card_gateSet_le hG).trans hs''
      _ = (gateSets n s').card * s := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ X * s := Nat.mul_le_mul_right _ h1
  calc B.card
      ≤ (baseFinset n ∪ (Finset.range (s + 1)).biUnion
          fun s' => (gateSets n s').biUnion id).card := Finset.card_le_card hsub
    _ ≤ (baseFinset n).card + ((Finset.range (s + 1)).biUnion
          fun s' => (gateSets n s').biUnion id).card := Finset.card_union_le _ _
    _ ≤ (n + 2) + ∑ s' ∈ Finset.range (s + 1), ((gateSets n s').biUnion id).card :=
        Nat.add_le_add (card_baseFinset_le n) Finset.card_biUnion_le
    _ ≤ (n + 2) + ∑ _s' ∈ Finset.range (s + 1), X * s :=
        Nat.add_le_add_left (Finset.sum_le_sum hG) _
    _ = (n + 2) + (s + 1) * (X * s) := by rw [Finset.sum_const, smul_eq_mul, Finset.card_range]

end Circ

end KtHardness
