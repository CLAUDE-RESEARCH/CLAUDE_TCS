import KtHardness.TCAFacet

/-!
# An unconditional bound for XOR splittings of AND, and thresholds

Let `q ⊕ h = AND_S` with `deg_{F₂} q ≤ D + 1` and `deg_{F₃} h ≤ E + 1`, and `j ∈ S`. The derivatives
`q'(T) = q(T ∖ j) ⊕ q(T ∪ j)` and `h'(T) = h(T ∖ j) ⊕ h(T ∪ j)` split `AND_{S ∖ j}`; `q'` is the `F₂`-derivative of `q`, of degree
`≤ D`, and `h' = (h(T ∪ j) - h(T ∖ j))²` over `F₃`, of degree `≤ 2E`. With the base cases (one part constant) this gives

* `TCADeriv.card_le_bnd`: `|S| ≤ bnd D E`, where `bnd 0 E = E`, `bnd (D+1) 0 = D+1`, `bnd (D+1) (E+1) = bnd D (2E) + 1`;
* `TCADeriv.bnd_two`: `bnd D (E + 2) = 2^D E + D + 2`, so `s(D, E) ≤ 2^D (E - 2) + D + 2` for `E ≥ 2`;
* `TCADeriv.threshold_lb`, `TCADeriv.majority_lb`: unconditionally, a `MOD_6 ∘ AND_D` circuit computing majority on
  `2W + 1` variables has `W + 1 ≤ 2^D · 2D + D + 2`, i.e. degree at least `log₂ n - log₂ log₂ n - O(1)`.
-/

open Finset LowWeight

namespace TCADeriv

variable {m : ℕ}

/-- The bound: `bnd 0 E = E`, `bnd (D+1) 0 = D+1`, `bnd (D+1) (E+1) = bnd D (2E) + 1`. -/
def bnd : ℕ → ℕ → ℕ
  | 0, E => E
  | D + 1, 0 => D + 1
  | D + 1, E + 1 => bnd D (2 * E) + 1

theorem bnd_two (D E : ℕ) : bnd D (E + 2) = 2 ^ D * E + D + 2 := by
  induction D generalizing E with
  | zero => simp [bnd]
  | succ D ih =>
    have h1 : bnd (D + 1) (E + 2) = bnd D (2 * (E + 1)) + 1 := rfl
    rw [h1, show 2 * (E + 1) = 2 * E + 2 by ring, ih]
    ring

theorem bnd_zero (D : ℕ) : bnd D 0 = D := by
  cases D <;> rfl

theorem bnd_le (D E : ℕ) : bnd D E ≤ 2 ^ D * E + D + 2 := by
  rcases E with _ | _ | E
  · rw [bnd_zero]; omega
  · cases D with
    | zero => simp [bnd]
    | succ D =>
      have h1 : bnd (D + 1) 1 = bnd D 0 + 1 := rfl
      rw [h1, bnd_zero]
      have : 1 ≤ 2 ^ (D + 1) := Nat.one_le_two_pow
      omega
  · rw [bnd_two]
    have : 2 ^ D * E ≤ 2 ^ D * (E + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
    omega

section Ring

variable {K : Type*} [CommRing K]

/-- The difference across the direction `j` is a sum of shifted coefficients. -/
theorem deriv_sum (F c : Finset (Fin m) → K) (hc : ∀ T, F T = ∑ S ∈ T.powerset, c S) (j : Fin m)
    (T : Finset (Fin m)) : F (insert j T) - F (T.erase j) = ∑ U ∈ (T.erase j).powerset, c (insert j U) := by
  have h1 : insert j T = insert j (T.erase j) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase]
    tauto
  rw [hc (insert j T), hc (T.erase j), h1, Finset.sum_powerset_insert (Finset.notMem_erase j T)]
  ring

/-- Summing over the subsets of `T ∖ j` keeps the degree bound. -/
theorem erase_sum_degLE {D : ℕ} (g : Finset (Fin m) → K) (hg : ∀ U : Finset (Fin m), D < U.card → g U = 0)
    (j : Fin m) : DegLE D (fun T => ∑ U ∈ (T.erase j).powerset, g U) := by
  refine ⟨fun U => if j ∈ U then 0 else g U, fun U hU => by simp [hg U hU], fun T => ?_⟩
  show ∑ U ∈ (T.erase j).powerset, g U = ∑ U ∈ T.powerset, (if j ∈ U then 0 else g U)
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext S
  simp only [Finset.mem_powerset, Finset.mem_filter]
  constructor
  · intro hS
    exact ⟨hS.trans (Finset.erase_subset j T), fun hi => Finset.notMem_erase j T (hS hi)⟩
  · rintro ⟨hS, hi⟩ x hx
    exact Finset.mem_erase.mpr ⟨fun e => hi (by rw [← e]; exact hx), hS hx⟩

/-- The coefficients of the difference across `j`, as a function of degree one less. -/
theorem shift_degLE {D : ℕ} (c : Finset (Fin m) → K) (hc0 : ∀ S : Finset (Fin m), D + 1 < S.card → c S = 0)
    (j : Fin m) : DegLE D (fun T => ∑ U ∈ (T.erase j).powerset, (if j ∈ U then 0 else c (insert j U))) := by
  apply erase_sum_degLE
  intro U hU
  split_ifs with hj
  · rfl
  · apply hc0
    rw [Finset.card_insert_of_notMem hj]
    omega

theorem shift_sum_eq (c : Finset (Fin m) → K) (j : Fin m) (T : Finset (Fin m)) :
    ∑ U ∈ (T.erase j).powerset, (if j ∈ U then 0 else c (insert j U)) =
      ∑ U ∈ (T.erase j).powerset, c (insert j U) := by
  apply Finset.sum_congr rfl
  intro U hU
  rw [Finset.mem_powerset] at hU
  have hjU : j ∉ U := fun hx => Finset.notMem_erase j T (hU hx)
  simp [hjU]

/-- A Boolean function of degree `0` is constant. -/
theorem const_of_degLE_zero [Nontrivial K] (f : Finset (Fin m) → Bool)
    (hf : DegLE 0 (fun T => if f T then (1 : K) else 0)) (T : Finset (Fin m)) : f T = f ∅ := by
  obtain ⟨c, hc0, hc⟩ := hf
  have key : ∀ T : Finset (Fin m), (if f T then (1 : K) else 0) = c ∅ := by
    intro T
    have e : (if f T then (1 : K) else 0) = ∑ S ∈ T.powerset, c S := hc T
    rw [e, Finset.sum_eq_single ∅]
    · intro U _ hU
      exact hc0 U (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU))
    · intro hx
      exact absurd (Finset.empty_mem_powerset T) hx
  exact TCAFacet.ind_inj ((key T).trans (key ∅).symm)

/-- If one part of an XOR splitting of `AND_S` is constant, the other has degree at least `|S|`. -/
theorem card_le_of_const [Nontrivial K] {E : ℕ} (f : Finset (Fin m) → Bool) (a : Bool) (S : Finset (Fin m))
    (hf : ∀ T, f T = xor a (decide (S ⊆ T))) (hdeg : DegLE E (fun T => if f T then (1 : K) else 0)) :
    S.card ≤ E := by
  have hr := ThresholdXor.degLE_restrict hdeg S
  have hsub : DegLE E (fun T => (if f (T ∩ S) then (1 : K) else 0) - (if a then (1 : K) else 0)) :=
    degLE_sub hr (degLE_mono (Nat.zero_le E) (degLE_const (if a then (1 : K) else 0)))
  have hS : (if f (S ∩ S) then (1 : K) else 0) - (if a then (1 : K) else 0) ≠ 0 := by
    rw [hf, Finset.inter_self, decide_eq_true (Finset.Subset.refl S)]
    cases a <;> simp
  obtain ⟨T, hT, hne⟩ := exists_low hsub ⟨S, hS⟩
  have hST : S ⊆ T := by
    by_contra hn
    apply hne
    have h1 : ¬ S ⊆ T ∩ S := fun hx => hn (hx.trans Finset.inter_subset_left)
    show (if f (T ∩ S) then (1 : K) else 0) - (if a then (1 : K) else 0) = 0
    rw [hf, decide_eq_false h1]
    cases a <;> simp
  exact (Finset.card_le_card hST).trans hT

end Ring

/-- The `F₂`-derivative lowers the degree. -/
theorem deriv2_degLE {D : ℕ} (q : Finset (Fin m) → Bool) (j : Fin m)
    (hq : DegLE (D + 1) (fun T => if q T then (1 : ZMod 2) else 0)) :
    DegLE D (fun T => if xor (q (T.erase j)) (q (insert j T)) then (1 : ZMod 2) else 0) := by
  obtain ⟨c, hc0, hc⟩ := hq
  have heq : (fun T => if xor (q (T.erase j)) (q (insert j T)) then (1 : ZMod 2) else 0) =
      (fun T => ∑ U ∈ (T.erase j).powerset, (if j ∈ U then 0 else c (insert j U))) := by
    funext T
    rw [shift_sum_eq, ← deriv_sum _ c hc j T]
    show (if xor (q (T.erase j)) (q (insert j T)) then (1 : ZMod 2) else 0) =
      (if q (insert j T) then (1 : ZMod 2) else 0) - (if q (T.erase j) then (1 : ZMod 2) else 0)
    generalize q (T.erase j) = a
    generalize q (insert j T) = b
    cases a <;> cases b <;> decide
  rw [heq]
  exact shift_degLE c hc0 j

/-- Over `F₃` the XOR across `j` is the square of the difference, so the degree at most doubles. -/
theorem deriv3_degLE {E : ℕ} (h : Finset (Fin m) → Bool) (j : Fin m)
    (hh : DegLE (E + 1) (fun T => if h T then (1 : ZMod 3) else 0)) :
    DegLE (2 * E) (fun T => if xor (h (T.erase j)) (h (insert j T)) then (1 : ZMod 3) else 0) := by
  obtain ⟨c, hc0, hc⟩ := hh
  have hC := shift_degLE c hc0 j
  have hCC := degLE_mul hC hC
  have heq : (fun T => if xor (h (T.erase j)) (h (insert j T)) then (1 : ZMod 3) else 0) =
      (fun T => ∑ U ∈ (T.erase j).powerset, (if j ∈ U then 0 else c (insert j U))) *
      (fun T => ∑ U ∈ (T.erase j).powerset, (if j ∈ U then 0 else c (insert j U))) := by
    funext T
    rw [Pi.mul_apply, shift_sum_eq, ← deriv_sum _ c hc j T]
    show (if xor (h (T.erase j)) (h (insert j T)) then (1 : ZMod 3) else 0) =
      ((if h (insert j T) then (1 : ZMod 3) else 0) - (if h (T.erase j) then (1 : ZMod 3) else 0)) *
      ((if h (insert j T) then (1 : ZMod 3) else 0) - (if h (T.erase j) then (1 : ZMod 3) else 0))
    generalize h (T.erase j) = a
    generalize h (insert j T) = b
    cases a <;> cases b <;> decide
  rw [heq, show 2 * E = E + E by ring]
  exact hCC

/-- The derivatives split the conjunction of `S ∖ j`. -/
theorem deriv_split (q h : Finset (Fin m) → Bool) (S : Finset (Fin m)) (hs : ∀ T, (xor (q T) (h T) = true ↔ S ⊆ T))
    {j : Fin m} (hj : j ∈ S) (T : Finset (Fin m)) :
    xor (xor (q (T.erase j)) (q (insert j T))) (xor (h (T.erase j)) (h (insert j T))) = true ↔ S.erase j ⊆ T := by
  have hA : ¬ (xor (q (T.erase j)) (h (T.erase j)) = true) :=
    (hs (T.erase j)).not.mpr (fun hS => Finset.notMem_erase j T (hS hj))
  have hB : xor (q (insert j T)) (h (insert j T)) = true ↔ S.erase j ⊆ T := by
    rw [hs]
    constructor
    · intro hS x hx
      rcases Finset.mem_insert.mp (hS (Finset.mem_of_mem_erase hx)) with h1 | h1
      · exact absurd h1 (Finset.ne_of_mem_erase hx)
      · exact h1
    · intro hS x hx
      by_cases hxj : x = j
      · rw [hxj]
        exact Finset.mem_insert_self j T
      · exact Finset.mem_insert_of_mem (hS (Finset.mem_erase.mpr ⟨hxj, hx⟩))
  rw [← hB]
  revert hA
  generalize q (T.erase j) = a1
  generalize q (insert j T) = b1
  generalize h (T.erase j) = a2
  generalize h (insert j T) = b2
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> decide

/-- **Unconditional bound for XOR splittings of AND.** If `q ⊕ h = AND_S` with `deg_{F₂} q ≤ D` and `deg_{F₃} h ≤ E`, then
`|S| ≤ bnd D E` (`= 2^D (E - 2) + D + 2` for `E ≥ 2`, by `bnd_two`). -/
theorem card_le_bnd : ∀ (D E : ℕ) (S : Finset (Fin m)) (q h : Finset (Fin m) → Bool),
    DegLE D (fun T => if q T then (1 : ZMod 2) else 0) →
    DegLE E (fun T => if h T then (1 : ZMod 3) else 0) →
    (∀ T, (xor (q T) (h T) = true ↔ S ⊆ T)) → S.card ≤ bnd D E := by
  intro D
  induction D with
  | zero =>
    intro E S q h hq hh hs
    show S.card ≤ E
    have hqc := const_of_degLE_zero q hq
    refine card_le_of_const h (q ∅) S (fun T => ?_) hh
    have hx := hs T
    rw [hqc T] at hx
    revert hx
    generalize q ∅ = a
    generalize h T = b
    by_cases hST : S ⊆ T <;> cases a <;> cases b <;> simp [hST]
  | succ D ih =>
    intro E S q h hq hh hs
    cases E with
    | zero =>
      show S.card ≤ D + 1
      have hhc := const_of_degLE_zero h hh
      refine card_le_of_const q (h ∅) S (fun T => ?_) hq
      have hx := hs T
      rw [hhc T] at hx
      revert hx
      generalize q T = a
      generalize h ∅ = b
      by_cases hST : S ⊆ T <;> cases a <;> cases b <;> simp [hST]
    | succ E =>
      show S.card ≤ bnd D (2 * E) + 1
      rcases S.eq_empty_or_nonempty with hS | ⟨j, hj⟩
      · rw [hS, Finset.card_empty]
        omega
      · have h1 := ih (2 * E) (S.erase j) (fun T => xor (q (T.erase j)) (q (insert j T)))
          (fun T => xor (h (T.erase j)) (h (insert j T))) (deriv2_degLE q j hq) (deriv3_degLE h j hh)
          (fun T => deriv_split q h S hs hj T)
        rw [Finset.card_erase_of_mem hj] at h1
        have : 0 < S.card := Finset.card_pos.mpr ⟨j, hj⟩
        omega

/-- **Unconditional threshold bound.** If a `MOD_6 ∘ AND_D` circuit computes `T ↦ (W < |T|)` with `2D ≤ W` and
`W + 2D + 1 ≤ n`, then `W + 1 ≤ bnd D (2D)`. -/
theorem threshold_lb {n : ℕ} (C : ModAnd n 6) {D W : ℕ} (hD : ∀ g ∈ C.gates, g.length ≤ D) (hW : 2 * D ≤ W)
    (hn : W + 2 * D + 1 ≤ n) (hC : ∀ T, C.accepts T ↔ W < T.card) : W + 1 ≤ bnd D (2 * D) := by
  have hcard : W + 1 ≤ (univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨q, h, hq, hh, hx⟩ := ThresholdXor.threshold_and_split C hD hW hn hC S hS
  have := card_le_bnd D (2 * D) S q h hq hh hx
  omega

/-- **Majority, unconditionally.** A `MOD_6 ∘ AND_D` circuit computing majority on `2W + 1` variables has
`W + 1 ≤ 2^D · 2D + D + 2`; so its degree is at least `log₂ n - log₂ log₂ n - O(1)`. -/
theorem majority_lb {W : ℕ} (C : ModAnd (2 * W + 1) 6) {D : ℕ} (hD : ∀ g ∈ C.gates, g.length ≤ D)
    (hC : ∀ T, C.accepts T ↔ W < T.card) : W + 1 ≤ 2 ^ D * (2 * D) + D + 2 := by
  by_cases h2 : 2 * D ≤ W
  · exact (threshold_lb C hD h2 (by omega) hC).trans (bnd_le D (2 * D))
  · have : 1 ≤ 2 ^ D := Nat.one_le_two_pow
    have : 2 * D ≤ 2 ^ D * (2 * D) := Nat.le_mul_of_pos_left _ this
    omega

end TCADeriv
