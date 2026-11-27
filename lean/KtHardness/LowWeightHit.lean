import Mathlib

/-!
# Low-weight inputs hit every `MOD_p ∘ AND` circuit (`p` prime)

A point of the Boolean cube `{0,1}ⁿ` is the set `T : Finset (Fin n)` of its coordinates equal to one; its Hamming weight is
`T.card`. A function `f : Finset (Fin n) → K` has *degree at most `D`* (`DegLE D f`) if it is the zeta transform of a coefficient
function supported on sets of size at most `D`, i.e. a multilinear polynomial whose monomials have degree at most `D`.

* `LowWeight.exists_low`: a function of degree at most `D` that is not identically zero is nonzero at a point of weight at most `D`
  (take a monomial of minimal size with nonzero coefficient; the value at its indicator point is that coefficient).
* Closure: constants, literals, sums, products (degrees add), powers; an AND gate of fan-in `w` has degree at most `w`.
* `LowWeight.fermat_indicator`: over `ZMod p`, `∑_{a ∈ A} (1 - (z - a)^(p-1))` is the indicator of `z ∈ A` (Fermat).
* `LowWeight.ModAnd.exists_low_accept`: a `MOD_p` gate with any acceptance set over any number of AND gates of fan-in at most `D`
  that accepts some input accepts an input of weight at most `(p - 1) * D`.
* `LowWeight.hittingSet`: the points of weight at most `(p - 1) * D`, at most `(n + 1)^((p - 1) * D)` of them, hit every such
  circuit that accepts anything. No density, no size bound, no oracle.

In Santhanam's framework (CCC 2023) a uniformly random point of weight at most `(p - 1)D` is therefore an efficient non-trivial
sampler for this class (for `D` polylogarithmic, `(n + 1)^((p-1)D) ≤ 2ⁿ / n^k`), and it never evaluates the circuit. The class is a
toy: its lower bounds for NP are already known (OR has `F_p`-degree `n`). The single feature used is that the acceptance predicate
of the top gate is itself a polynomial over the same field (Fermat). For a composite modulus this fails: with `2^3 = 8` and `3^2 = 9`,
Lucas' theorem gives a `MOD_6 ∘ AND_8` circuit accepting exactly the inputs of weight `≡ 71 (mod 72)`, so the least accepted weight
can be `71 > 5 · 8` (the Barrington–Beigel–Rudich construction; these sets are sparse). Whether dense `MOD_6 ∘ AND_D` sets are hit
at weight `poly(D)` is open here, and for a general symmetric top gate low weight fails (the dense threshold `|x| > n/3`).
-/

namespace LowWeight

open Finset

variable {n : ℕ}

section Degree

variable {K : Type*} [CommRing K]

/-- `f` is a multilinear polynomial whose monomials have degree at most `D`. -/
def DegLE (D : ℕ) (f : Finset (Fin n) → K) : Prop :=
  ∃ c : Finset (Fin n) → K, (∀ S : Finset (Fin n), D < S.card → c S = 0) ∧
    ∀ T : Finset (Fin n), f T = ∑ S ∈ T.powerset, c S

/-- **Minimal monomial.** A function of degree at most `D` that is not identically zero is nonzero at a point of weight at
most `D`. -/
theorem exists_low {D : ℕ} {f : Finset (Fin n) → K} (hf : DegLE D f) (hne : ∃ T, f T ≠ 0) :
    ∃ T : Finset (Fin n), T.card ≤ D ∧ f T ≠ 0 := by
  classical
  obtain ⟨c, hc, hfc⟩ := hf
  have hA : (univ.filter (fun S : Finset (Fin n) => c S ≠ 0)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    obtain ⟨T, hT⟩ := hne
    apply hT
    rw [hfc]
    exact Finset.sum_eq_zero (fun S _ => by simpa using h (Finset.mem_univ S))
  obtain ⟨S, hSA, hSmin⟩ := Finset.exists_min_image _ Finset.card hA
  have hcS : c S ≠ 0 := (Finset.mem_filter.mp hSA).2
  refine ⟨S, ?_, ?_⟩
  · by_contra h
    exact hcS (hc S (by omega))
  · rw [hfc, Finset.sum_eq_single S]
    · exact hcS
    · intro S' hS' hne'
      by_contra h
      have hlt : S'.card < S.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hS', hne'⟩)
      have := hSmin S' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
    · intro h
      exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl S)) h

theorem degLE_mono {D D' : ℕ} {f : Finset (Fin n) → K} (h : D ≤ D') (hf : DegLE D f) : DegLE D' f := by
  obtain ⟨c, hc, hfc⟩ := hf
  exact ⟨c, fun S hS => hc S (by omega), hfc⟩

theorem degLE_const (a : K) : DegLE 0 (fun _ : Finset (Fin n) => a) := by
  classical
  refine ⟨fun S => if S = ∅ then a else 0, ?_, ?_⟩
  · intro S hS
    have : S ≠ ∅ := by
      intro h
      rw [h] at hS
      simp at hS
    simp [this]
  · intro T
    simp

theorem degLE_add {D : ℕ} {f g : Finset (Fin n) → K} (hf : DegLE D f) (hg : DegLE D g) :
    DegLE D (f + g) := by
  obtain ⟨a, ha, hfa⟩ := hf
  obtain ⟨b, hb, hgb⟩ := hg
  refine ⟨a + b, fun S hS => by simp [ha S hS, hb S hS], fun T => ?_⟩
  simp [hfa, hgb, Finset.sum_add_distrib]

theorem degLE_neg {D : ℕ} {f : Finset (Fin n) → K} (hf : DegLE D f) : DegLE D (-f) := by
  obtain ⟨a, ha, hfa⟩ := hf
  refine ⟨-a, fun S hS => by simp [ha S hS], fun T => ?_⟩
  simp [hfa, Finset.sum_neg_distrib]

theorem degLE_sub {D : ℕ} {f g : Finset (Fin n) → K} (hf : DegLE D f) (hg : DegLE D g) :
    DegLE D (f - g) := by
  rw [sub_eq_add_neg]
  exact degLE_add hf (degLE_neg hg)

/-- **Products.** Degrees add (the product of two monomials is the monomial of the union). -/
theorem degLE_mul {D₁ D₂ : ℕ} {f g : Finset (Fin n) → K} (hf : DegLE D₁ f) (hg : DegLE D₂ g) :
    DegLE (D₁ + D₂) (f * g) := by
  classical
  obtain ⟨a, ha, hfa⟩ := hf
  obtain ⟨b, hb, hgb⟩ := hg
  refine ⟨fun U => ∑ S : Finset (Fin n), ∑ S' : Finset (Fin n), if S ∪ S' = U then a S * b S' else 0, ?_, ?_⟩
  · intro U hU
    apply Finset.sum_eq_zero
    intro S _
    apply Finset.sum_eq_zero
    intro S' _
    split_ifs with h
    · have hcard : U.card ≤ S.card + S'.card := by
        rw [← h]
        exact Finset.card_union_le S S'
      by_cases h1 : D₁ < S.card
      · simp [ha S h1]
      · have h2 : D₂ < S'.card := by omega
        simp [hb S' h2]
    · rfl
  · intro T
    have hp : (univ.filter fun S : Finset (Fin n) => S ⊆ T) = T.powerset := by
      ext S
      simp
    calc (f * g) T = ∑ S ∈ T.powerset, ∑ S' ∈ T.powerset, a S * b S' := by
          rw [Pi.mul_apply, hfa, hgb, Finset.sum_mul_sum]
      _ = ∑ S : Finset (Fin n), ∑ S' : Finset (Fin n), if S ∪ S' ⊆ T then a S * b S' else 0 := by
          rw [← hp, Finset.sum_filter]
          refine Finset.sum_congr rfl (fun S _ => ?_)
          rw [Finset.sum_filter]
          by_cases h1 : S ⊆ T
          · rw [if_pos h1]
            refine Finset.sum_congr rfl (fun S' _ => ?_)
            by_cases h2 : S' ⊆ T
            · rw [if_pos h2, if_pos (Finset.union_subset h1 h2)]
            · rw [if_neg h2, if_neg (fun h => h2 (Finset.union_subset_iff.mp h).2)]
          · rw [if_neg h1]
            symm
            exact Finset.sum_eq_zero (fun S' _ => if_neg (fun h => h1 (Finset.union_subset_iff.mp h).1))
      _ = ∑ U ∈ T.powerset, ∑ S : Finset (Fin n), ∑ S' : Finset (Fin n),
            if S ∪ S' = U then a S * b S' else 0 := by
          symm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun S _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun S' _ => ?_)
          rw [Finset.sum_ite_eq]
          simp [Finset.mem_powerset]

theorem degLE_pow {D : ℕ} {f : Finset (Fin n) → K} (hf : DegLE D f) : ∀ k : ℕ, DegLE (k * D) (f ^ k)
  | 0 => by
      rw [zero_mul, pow_zero]
      exact degLE_const 1
  | k + 1 => by
      rw [pow_succ, add_mul, one_mul]
      exact degLE_mul (degLE_pow hf k) hf

/-- The `i`-th coordinate has degree one. -/
theorem degLE_var (i : Fin n) : DegLE 1 (fun T : Finset (Fin n) => if i ∈ T then (1 : K) else 0) := by
  classical
  refine ⟨fun S => if S = {i} then 1 else 0, ?_, ?_⟩
  · intro S hS
    have : S ≠ {i} := by
      intro h
      rw [h] at hS
      simp at hS
    simp [this]
  · intro T
    rw [Finset.sum_ite_eq']
    simp [Finset.mem_powerset, Finset.singleton_subset_iff]

end Degree

/-! ### `MOD_p ∘ AND` circuits -/

/-- A literal: the variable `var`, positive if `pos`. -/
structure Lit (n : ℕ) where
  var : Fin n
  pos : Bool

/-- Value of a literal at the point `T`. -/
def Lit.val (l : Lit n) (T : Finset (Fin n)) : Bool :=
  if l.pos then decide (l.var ∈ T) else !decide (l.var ∈ T)

/-- Value of an AND gate (a list of literals). -/
def andVal (g : List (Lit n)) (T : Finset (Fin n)) : Bool := g.all (fun l => l.val T)

/-- A `MOD_p ∘ AND` circuit: a list of AND gates (repetitions allowed, any number) under a `MOD_p` gate with acceptance set `acc`. -/
structure ModAnd (n p : ℕ) where
  gates : List (List (Lit n))
  acc : Finset (ZMod p)

/-- The number of satisfied AND gates. -/
def ModAnd.count {p : ℕ} (C : ModAnd n p) (T : Finset (Fin n)) : ℕ :=
  (C.gates.filter (fun g => andVal g T)).length

/-- The circuit accepts `T`: the number of satisfied AND gates, modulo `p`, lies in `acc`. -/
def ModAnd.accepts {p : ℕ} (C : ModAnd n p) (T : Finset (Fin n)) : Prop :=
  ((C.count T : ℕ) : ZMod p) ∈ C.acc

section Circuits

variable {K : Type*} [CommRing K]

theorem degLE_lit (l : Lit n) : DegLE 1 (fun T => if l.val T then (1 : K) else 0) := by
  cases hp : l.pos
  · have : (fun T => if l.val T then (1 : K) else 0) =
        (fun _ => (1 : K)) - (fun T => if l.var ∈ T then (1 : K) else 0) := by
      funext T
      by_cases h : l.var ∈ T <;> simp [Lit.val, hp, h]
    rw [this]
    exact degLE_sub (degLE_mono (Nat.zero_le 1) (degLE_const 1)) (degLE_var l.var)
  · have : (fun T => if l.val T then (1 : K) else 0) = (fun T => if l.var ∈ T then (1 : K) else 0) := by
      funext T
      by_cases h : l.var ∈ T <;> simp [Lit.val, hp, h]
    rw [this]
    exact degLE_var l.var

/-- An AND gate of fan-in `w` has degree at most `w`. -/
theorem degLE_and (g : List (Lit n)) : DegLE g.length (fun T => if andVal g T then (1 : K) else 0) := by
  induction g with
  | nil =>
      have : (fun T => if andVal ([] : List (Lit n)) T then (1 : K) else 0) = fun _ => 1 := by
        funext T
        simp [andVal]
      rw [this]
      exact degLE_const 1
  | cons l g ih =>
      have : (fun T => if andVal (l :: g) T then (1 : K) else 0) =
          (fun T => if l.val T then (1 : K) else 0) * (fun T => if andVal g T then (1 : K) else 0) := by
        funext T
        simp only [andVal, List.all_cons, Pi.mul_apply]
        by_cases h1 : l.val T = true <;> by_cases h2 : (g.all fun l => l.val T) = true <;> simp [h1, h2]
      rw [this, List.length_cons, add_comm]
      exact degLE_mul (degLE_lit l) ih

/-- The number of satisfied AND gates, read in a ring, has degree at most the largest fan-in. -/
theorem degLE_count (gs : List (List (Lit n))) (D : ℕ) (hD : ∀ g ∈ gs, g.length ≤ D) :
    DegLE D (fun T => (((gs.filter (fun g => andVal g T)).length : ℕ) : K)) := by
  induction gs with
  | nil =>
      have : (fun T => ((([] : List (List (Lit n))).filter (fun g => andVal g T)).length : K)) = fun _ => 0 := by
        funext T
        simp
      rw [this]
      exact degLE_mono (Nat.zero_le D) (degLE_const 0)
  | cons g gs ih =>
      have : (fun T => (((g :: gs).filter (fun g => andVal g T)).length : K)) =
          (fun T => if andVal g T then (1 : K) else 0) + (fun T => ((gs.filter (fun g => andVal g T)).length : K)) := by
        funext T
        simp only [List.filter_cons, Pi.add_apply]
        by_cases h : andVal g T = true
        · simp [h, add_comm]
        · simp [h]
      rw [this]
      exact degLE_add (degLE_mono (hD g (by simp)) (degLE_and g)) (ih (fun g' hg' => hD g' (by simp [hg'])))

end Circuits

/-- **Fermat.** Over `ZMod p`, `∑_{a ∈ A} (1 - (z - a)^(p-1))` is the indicator of `z ∈ A`. -/
theorem fermat_indicator {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) (z : ZMod p) :
    (∑ a ∈ A, (1 - (z - a) ^ (p - 1))) = if z ∈ A then 1 else 0 := by
  have hp : p - 1 ≠ 0 := by
    have := (Fact.out : p.Prime).two_le
    omega
  calc (∑ a ∈ A, (1 - (z - a) ^ (p - 1))) = ∑ a ∈ A, (if z = a then (1 : ZMod p) else 0) := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        by_cases h : z = a
        · subst h
          simp [zero_pow hp]
        · rw [ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr h), if_neg h, sub_self]
    _ = if z ∈ A then 1 else 0 := by
        rw [Finset.sum_ite_eq]

/-- **Low-weight hitting.** A `MOD_p` gate (any acceptance set) over any number of AND gates of fan-in at most `D` that accepts
some input accepts an input of Hamming weight at most `(p - 1) * D`. -/
theorem ModAnd.exists_low_accept {p : ℕ} [Fact p.Prime] (C : ModAnd n p) {D : ℕ}
    (hD : ∀ g ∈ C.gates, g.length ≤ D) (h : ∃ T, C.accepts T) :
    ∃ T : Finset (Fin n), T.card ≤ (p - 1) * D ∧ C.accepts T := by
  set P : Finset (Fin n) → ZMod p := fun T => ((C.count T : ℕ) : ZMod p) with hPdef
  have hP : DegLE D P := degLE_count C.gates D hD
  set F : Finset (Fin n) → ZMod p := fun T => ∑ a ∈ C.acc, (1 - (P T - a) ^ (p - 1)) with hFdef
  have hF : DegLE ((p - 1) * D) F := by
    have hsum : F = ∑ a ∈ C.acc, ((fun _ => (1 : ZMod p)) - (P - fun _ => a) ^ (p - 1)) := by
      funext T
      simp [hFdef, Finset.sum_apply, Pi.pow_apply]
    rw [hsum]
    refine Finset.sum_induction _ (DegLE ((p - 1) * D)) (fun _ _ => degLE_add)
      (degLE_mono (Nat.zero_le _) (degLE_const 0)) (fun a _ => ?_)
    exact degLE_sub (degLE_mono (Nat.zero_le _) (degLE_const 1))
      (degLE_pow (degLE_sub hP (degLE_mono (Nat.zero_le D) (degLE_const a))) (p - 1))
  have hval : ∀ T, F T = if P T ∈ C.acc then 1 else 0 := fun T => fermat_indicator C.acc (P T)
  obtain ⟨T0, hT0⟩ := h
  have hT0' : P T0 ∈ C.acc := hT0
  have hne : ∃ T, F T ≠ 0 := ⟨T0, by rw [hval, if_pos hT0']; exact one_ne_zero⟩
  obtain ⟨T, hTc, hT⟩ := exists_low hF hne
  refine ⟨T, hTc, ?_⟩
  by_contra hna
  have hna' : P T ∉ C.acc := hna
  apply hT
  rw [hval, if_neg hna']

/-- The number of points of weight at most `k` is at most `(n + 1)^k`. -/
theorem card_low_le (k : ℕ) : (univ.filter (fun T : Finset (Fin n) => T.card ≤ k)).card ≤ (n + 1) ^ k := by
  classical
  have hsub : (univ.filter (fun T : Finset (Fin n) => T.card ≤ k)) ⊆
      (range (k + 1)).biUnion (fun j => powersetCard j (univ : Finset (Fin n))) := by
    intro T hT
    rw [Finset.mem_filter] at hT
    rw [Finset.mem_biUnion]
    exact ⟨T.card, Finset.mem_range.mpr (by omega), Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, rfl⟩⟩
  calc (univ.filter (fun T : Finset (Fin n) => T.card ≤ k)).card
      ≤ ((range (k + 1)).biUnion (fun j => powersetCard j (univ : Finset (Fin n)))).card := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ range (k + 1), (powersetCard j (univ : Finset (Fin n))).card := Finset.card_biUnion_le
    _ = ∑ j ∈ range (k + 1), n.choose j := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∑ j ∈ range (k + 1), n ^ j * 1 ^ (k - j) * k.choose j := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hc : 1 ≤ k.choose j := Nat.choose_pos hjk
        calc n.choose j ≤ n ^ j := Nat.choose_le_pow n j
          _ ≤ n ^ j * 1 ^ (k - j) * k.choose j := by
              rw [one_pow, mul_one]
              exact Nat.le_mul_of_pos_right _ hc
    _ = (n + 1) ^ k := (add_pow n 1 k).symm

/-- **The hitting set.** The points of weight at most `(p - 1) * D`, at most `(n + 1)^((p - 1) * D)` of them, contain an accepted
input of every `MOD_p ∘ AND` circuit with fan-in at most `D` that accepts something (any number of gates). -/
theorem hittingSet {p : ℕ} [Fact p.Prime] (D : ℕ) :
    ∃ L : Finset (Finset (Fin n)), L.card ≤ (n + 1) ^ ((p - 1) * D) ∧
      ∀ C : ModAnd n p, (∀ g ∈ C.gates, g.length ≤ D) → (∃ T, C.accepts T) → ∃ T ∈ L, C.accepts T := by
  refine ⟨univ.filter (fun T : Finset (Fin n) => T.card ≤ (p - 1) * D), card_low_le _, ?_⟩
  intro C hD hC
  obtain ⟨T, hTc, hT⟩ := C.exists_low_accept hD hC
  exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTc⟩, hT⟩

end LowWeight
