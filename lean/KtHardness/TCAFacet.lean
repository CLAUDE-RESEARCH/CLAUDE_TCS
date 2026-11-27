import KtHardness.TCAFalse

/-!
# The facet reduction for XOR splittings of AND

Let `q ⊕ h = AND_m` with `deg_{F₂} q ≤ D`, `deg_{F₃} h ≤ E` and `d = max D E < m`. On the facet `{x_i = 0}` the conjunction is
`0`, so `q` and `h` agree there, and the facet function `g_i = q|_{x_i = 0}` has `F₂`-degree `≤ D` and `F₃`-degree `≤ E`.

* `TCAFacet.facet_reduction`: some facet function `g_i` depends on at least `m - d` coordinates.

Proof. If `g_i` does not depend on `x_k` (`i ≠ k`), every monomial of `q` (over `F₂`) and of `h` (over `F₃`) containing `x_k`
also contains `x_i` (`coeff_vanish`). If this happens for `d` indices `i`, every monomial containing `x_k` has more than `d`
variables, so neither `q` nor `h` depends on `x_k` (`indep_of_many`), and then `q(1^m) = q(1^m - e_k) = h(1^m - e_k) = h(1^m)`,
contradicting `q ⊕ h = AND_m`. So each `x_k` is relevant to at least `m - d` facet functions, and double counting finishes.

With the theorem of Gopalan, Lovett and Shpilka (a Boolean function that depends on all of its `n` variables has
`deg_3 ≥ n / (deg_2 · 4^{deg_2})`; not formalized here) this gives `m ≤ max D E + D · E · 4^D`.
-/

open Finset LowWeight

namespace TCAFacet

variable {m : ℕ}

/-- The facet function: `f` with the coordinate `i` set to zero. -/
def facet (f : Finset (Fin m) → Bool) (i : Fin m) : Finset (Fin m) → Bool := fun T => f (T.erase i)

/-- `g` depends on the coordinate `k`. -/
def Dep (g : Finset (Fin m) → Bool) (k : Fin m) : Prop := ∃ T, k ∉ T ∧ g (insert k T) ≠ g T

instance (g : Finset (Fin m) → Bool) : DecidablePred (Dep g) := fun k => by unfold Dep; infer_instance

section Coeff

variable {K : Type*} [CommRing K]

/-- If `F` never changes when `k` is added to a set avoiding `i` and `k`, then every coefficient `c S` with `k ∈ S` and
`i ∉ S` vanishes. -/
theorem coeff_vanish (F c : Finset (Fin m) → K) (hc : ∀ T, F T = ∑ S ∈ T.powerset, c S) {i k : Fin m}
    (hind : ∀ T, i ∉ T → k ∉ T → F (insert k T) = F T) : ∀ S, i ∉ S → k ∈ S → c S = 0 := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hiS hkS
    have hk' : k ∉ S.erase k := Finset.notMem_erase k S
    have hi' : i ∉ S.erase k := fun h => hiS (Finset.mem_of_mem_erase h)
    have h1 := hind (S.erase k) hi' hk'
    rw [Finset.insert_erase hkS, hc S, hc (S.erase k)] at h1
    have hsplit : ∑ U ∈ S.powerset, c U =
        ∑ U ∈ (S.erase k).powerset, c U + ∑ U ∈ (S.erase k).powerset, c (insert k U) := by
      conv_lhs => rw [← Finset.insert_erase hkS]
      exact Finset.sum_powerset_insert hk' c
    have h2 : ∑ U ∈ (S.erase k).powerset, c (insert k U) = 0 := by
      rw [hsplit] at h1
      linear_combination h1
    rw [Finset.sum_eq_single (S.erase k)] at h2
    · rwa [Finset.insert_erase hkS] at h2
    · intro U hU hne
      rw [Finset.mem_powerset] at hU
      have hkU : k ∉ U := fun h => hk' (hU h)
      apply ih
      · refine Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.insert_subset hkS (hU.trans (Finset.erase_subset k S)), fun heq => hne ?_⟩
        rw [← heq, Finset.erase_insert hkU]
      · intro h
        rcases Finset.mem_insert.mp h with h | h
        · rw [h] at hiS
          exact hiS hkS
        · exact hiS (Finset.mem_of_mem_erase (hU h))
      · exact Finset.mem_insert_self k U
    · intro h
      exact absurd (Finset.mem_powerset_self _) h

/-- If a function of degree `≤ D` does not change in direction `k` on the facets `{x_i = 0}` for all `i` in a set `A ∌ k` with
`D ≤ |A|`, then it does not depend on `x_k` at all. -/
theorem indep_of_many (F c : Finset (Fin m) → K) (hc : ∀ T, F T = ∑ S ∈ T.powerset, c S) {D : ℕ}
    (hD : ∀ S : Finset (Fin m), D < S.card → c S = 0) {k : Fin m} (A : Finset (Fin m)) (hkA : k ∉ A)
    (hA : D ≤ A.card) (hind : ∀ i ∈ A, ∀ T, i ∉ T → k ∉ T → F (insert k T) = F T) :
    ∀ T, k ∉ T → F (insert k T) = F T := by
  have hzero : ∀ S, k ∈ S → c S = 0 := by
    intro S hkS
    by_cases hsub : A ⊆ S
    · apply hD
      have h1 : (insert k A).card ≤ S.card := Finset.card_le_card (Finset.insert_subset hkS hsub)
      rw [Finset.card_insert_of_notMem hkA] at h1
      omega
    · obtain ⟨i, hiA, hiS⟩ := Finset.not_subset.mp hsub
      exact coeff_vanish F c hc (hind i hiA) S hiS hkS
  intro T hkT
  have h0 : ∑ U ∈ T.powerset, c (insert k U) = 0 :=
    Finset.sum_eq_zero (fun U _ => hzero _ (Finset.mem_insert_self k U))
  rw [hc (insert k T), hc T, Finset.sum_powerset_insert hkT, h0, add_zero]

/-- The indicator of a Boolean value is injective. -/
theorem ind_inj [Nontrivial K] {a b : Bool} (h : (if a then (1 : K) else 0) = (if b then (1 : K) else 0)) : a = b := by
  cases a <;> cases b <;> simp_all

/-- A facet function of a function of degree `≤ D` has degree `≤ D`. -/
theorem facet_degLE {D : ℕ} (f : Finset (Fin m) → Bool) (i : Fin m)
    (hf : DegLE D (fun T => if f T then (1 : K) else 0)) :
    DegLE D (fun T => if facet f i T then (1 : K) else 0) := by
  obtain ⟨c, hc0, hc⟩ := hf
  refine ⟨fun S => if i ∈ S then 0 else c S, fun S hS => by simp [hc0 S hS], fun T => ?_⟩
  have hT : (if f (T.erase i) then (1 : K) else 0) = ∑ S ∈ (T.erase i).powerset, c S := hc (T.erase i)
  show (if f (T.erase i) then (1 : K) else 0) = ∑ S ∈ T.powerset, (if i ∈ S then 0 else c S)
  rw [hT, Finset.sum_ite, Finset.sum_const_zero, zero_add]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext S
  simp only [Finset.mem_powerset, Finset.mem_filter]
  constructor
  · intro hS
    exact ⟨hS.trans (Finset.erase_subset i T), fun hi => Finset.notMem_erase i T (hS hi)⟩
  · rintro ⟨hS, hi⟩ x hx
    exact Finset.mem_erase.mpr ⟨fun e => hi (by rw [← e]; exact hx), hS hx⟩

end Coeff

/-- Off the all-ones point the two parts of an XOR splitting of `AND_m` agree. -/
theorem facet_agree (q h : Finset (Fin m) → Bool) (hs : ∀ T, (xor (q T) (h T) = true ↔ univ ⊆ T)) {i : Fin m}
    {T : Finset (Fin m)} (hiT : i ∉ T) : q T = h T := by
  have hnot : ¬ univ ⊆ T := fun hu => hiT (hu (Finset.mem_univ i))
  have hx := (hs T).not.mpr hnot
  revert hx
  generalize q T = a
  generalize h T = b
  cases a <;> cases b <;> decide

/-- **The facet reduction.** If `q ⊕ h = AND_m` with `deg_{F₂} q ≤ D`, `deg_{F₃} h ≤ E` and `max D E < m`, then some facet
function `g_i = q|_{x_i = 0}` (which equals `h|_{x_i = 0}`) has `F₂`-degree `≤ D`, `F₃`-degree `≤ E`, and depends on at least
`m - max D E` coordinates. -/
theorem facet_reduction {D E : ℕ} (q h : Finset (Fin m) → Bool)
    (hq : DegLE D (fun T => if q T then (1 : ZMod 2) else 0))
    (hh : DegLE E (fun T => if h T then (1 : ZMod 3) else 0))
    (hs : ∀ T, (xor (q T) (h T) = true ↔ univ ⊆ T)) (hm : max D E < m) :
    ∃ i : Fin m, DegLE D (fun T => if facet q i T then (1 : ZMod 2) else 0) ∧
      DegLE E (fun T => if facet q i T then (1 : ZMod 3) else 0) ∧
      m - max D E ≤ (univ.filter (fun k => Dep (facet q i) k)).card := by
  -- Step 1: for every `k`, fewer than `max D E` facet functions are independent of `x_k`.
  have key : ∀ k : Fin m, (univ.filter (fun i => i ≠ k ∧ ¬ Dep (facet q i) k)).card < max D E := by
    intro k
    by_contra hcon
    push Not at hcon
    obtain ⟨A, hA⟩ : ∃ A : Finset (Fin m), A = univ.filter (fun i => i ≠ k ∧ ¬ Dep (facet q i) k) := ⟨_, rfl⟩
    rw [← hA] at hcon
    have hkA : k ∉ A := by simp [hA]
    have indq : ∀ i ∈ A, ∀ T, i ∉ T → k ∉ T → q (insert k T) = q T := by
      intro i hi T hiT hkT
      rw [hA, Finset.mem_filter] at hi
      obtain ⟨-, hik, hnd⟩ := hi
      unfold Dep at hnd
      push Not at hnd
      have h0 := hnd T hkT
      unfold facet at h0
      have hi2 : i ∉ insert k T := by
        rw [Finset.mem_insert]
        push Not
        exact ⟨hik, hiT⟩
      rwa [Finset.erase_eq_of_notMem hi2, Finset.erase_eq_of_notMem hiT] at h0
    have indh : ∀ i ∈ A, ∀ T, i ∉ T → k ∉ T → h (insert k T) = h T := by
      intro i hi T hiT hkT
      have hik : i ≠ k := by
        rw [hA, Finset.mem_filter] at hi
        exact hi.2.1
      have hi2 : i ∉ insert k T := by
        rw [Finset.mem_insert]
        push Not
        exact ⟨hik, hiT⟩
      rw [← facet_agree q h hs hi2, ← facet_agree q h hs hiT]
      exact indq i hi T hiT hkT
    obtain ⟨cq, hcq0, hcq⟩ := hq
    obtain ⟨ch, hch0, hch⟩ := hh
    have hq' := indep_of_many (fun T => if q T then (1 : ZMod 2) else 0) cq hcq hcq0 A hkA
      (le_trans (le_max_left D E) hcon) (fun i hi T hiT hkT => by simp only [indq i hi T hiT hkT])
    have hh' := indep_of_many (fun T => if h T then (1 : ZMod 3) else 0) ch hch hch0 A hkA
      (le_trans (le_max_right D E) hcon) (fun i hi T hiT hkT => by simp only [indh i hi T hiT hkT])
    have hk0 : k ∉ univ.erase k := Finset.notMem_erase k univ
    have e1 : q univ = q (univ.erase k) := by
      have h0 := hq' (univ.erase k) hk0
      rw [Finset.insert_erase (Finset.mem_univ k)] at h0
      exact ind_inj h0
    have e2 : h univ = h (univ.erase k) := by
      have h0 := hh' (univ.erase k) hk0
      rw [Finset.insert_erase (Finset.mem_univ k)] at h0
      exact ind_inj h0
    have e3 : q (univ.erase k) = h (univ.erase k) := facet_agree q h hs hk0
    have hx := (hs univ).mpr (Finset.Subset.refl _)
    rw [e1, e2, e3] at hx
    simp at hx
  -- Step 2: every `x_k` is relevant to at least `m - max D E` facet functions.
  have hB : ∀ k : Fin m, m - max D E ≤ (univ.filter (fun i => Dep (facet q i) k)).card := by
    intro k
    have hsplit := Finset.card_filter_add_card_filter_not (s := univ.erase k) (fun i => Dep (facet q i) k)
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin] at hsplit
    have h1 : (univ.erase k).filter (fun i => ¬ Dep (facet q i) k) =
        univ.filter (fun i => i ≠ k ∧ ¬ Dep (facet q i) k) := by
      ext i
      simp [Finset.mem_filter, Finset.mem_erase]
    have h2 : ((univ.erase k).filter (fun i => Dep (facet q i) k)).card ≤
        (univ.filter (fun i => Dep (facet q i) k)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset k univ))
    rw [h1] at hsplit
    have := key k
    omega
  -- Step 3: double counting.
  have hdc : ∑ k : Fin m, (univ.filter (fun i => Dep (facet q i) k)).card =
      ∑ i : Fin m, (univ.filter (fun k => Dep (facet q i) k)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hpos : 0 < m := by omega
  obtain ⟨i, hi⟩ : ∃ i : Fin m, m - max D E ≤ (univ.filter (fun k => Dep (facet q i) k)).card := by
    by_contra hcon
    push Not at hcon
    have hlt : ∑ i : Fin m, (univ.filter (fun k => Dep (facet q i) k)).card < ∑ _i : Fin m, (m - max D E) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hpos⟩, Finset.mem_univ _⟩ (fun i _ => hcon i)
    have hge : ∑ _k : Fin m, (m - max D E) ≤ ∑ k : Fin m, (univ.filter (fun i => Dep (facet q i) k)).card :=
      Finset.sum_le_sum (fun k _ => hB k)
    rw [hdc] at hge
    omega
  refine ⟨i, facet_degLE q i hq, ?_, hi⟩
  have hfa : facet q i = facet h i := by
    funext T
    exact facet_agree q h hs (Finset.notMem_erase i T)
  rw [hfa]
  exact facet_degLE h i hh

end TCAFacet
