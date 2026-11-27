import KtHardness.ZeroRestr

/-!
# Thresholds force XOR-type `MOD_6` representations

A `MOD_6 ∘ AND_D` circuit (`LowWeight.ModAnd n 6` whose AND gates have fan-in at most `D`) accepts `T` when the number of
satisfied AND gates lies, modulo 6, in its acceptance set. Write `P₂, P₃` for that number modulo 2 and modulo 3.

* `ThresholdXor.threshold_xor`: if such a circuit computes the threshold `T ↦ (W < |T|)` with `2D ≤ W` and `W + 2D + 1 ≤ n`, then
  the threshold is `q ⊕ h` with `q` of `F₂`-degree at most `D` (it is `P₂`) and `h` of `F₃`-degree at most `2D` (a function of `P₃`).
  The argument: every nonempty level set of `P₂` or `P₃` has a point of weight `≤ 2D` (minimal monomial plus Fermat) and a point of
  weight `≥ n − 2D` (the same, applied to the circuit with all literals flipped), so every nonempty column `{P₃ = β}` contains both
  rejected and accepted points; since acceptance depends only on `(P₂, P₃)`, on each column acceptance is `[P₂ = a_β]`.
* `ThresholdXor.threshold_and_split`: restricting to a `(W+1)`-set `S` turns the threshold into the conjunction of `S`.
* `ThresholdXor.TCA2`: the two-characteristic AND statement at `E = 2D` (an XOR splitting of `AND_S` into parts of `F₂`-degree
  `≤ D` and `F₃`-degree `≤ 2D` forces `|S| ≤ 3D`), stated as a hypothesis. It is open (true for `D ≤ 2` on paper and for
  symmetric functions with `D ≤ 30` by computer). The general additive form `|S| ≤ D + E` is false.
* `ThresholdXor.threshold_lb_of_TCA2`: under `TCA2`, no `MOD_6 ∘ AND_D` circuit computes `T ↦ (W < |T|)` when `3D ≤ W` and
  `W + 2D + 1 ≤ n`. With `n = 2W + 1` this says that majority needs fan-in (degree) at least `(n + 1)/6`.
* `ThresholdXor.TCAc`, `ThresholdXor.threshold_lb_of_TCAc`: the same with a multiplicative constant `K` (`|S| ≤ K (D + E)`).
-/

namespace ThresholdXor

open Finset LowWeight

variable {n : ℕ}

/-- The count modulo 6 is determined by the counts modulo 2 and modulo 3. -/
theorem cast_six_of {a b : ℕ} (h2 : ((a : ℕ) : ZMod 2) = (b : ZMod 2)) (h3 : ((a : ℕ) : ZMod 3) = (b : ZMod 3)) :
    ((a : ℕ) : ZMod 6) = (b : ZMod 6) := by
  rw [ZMod.natCast_eq_natCast_iff'] at h2 h3 ⊢
  omega

/-- Fermat for one value: `1 - (z - a)^(p-1)` is the indicator of `z = a`. -/
theorem fermat_one {p : ℕ} [Fact p.Prime] (a z : ZMod p) :
    (1 : ZMod p) - (z - a) ^ (p - 1) = if z = a then 1 else 0 := by
  simpa using fermat_indicator ({a} : Finset (ZMod p)) z

/-- The indicator of a level set of the gate count modulo a prime `p` has `F_p`-degree at most `(p - 1) * D`. -/
theorem degLE_level {p' : ℕ} (C : ModAnd n p') (p : ℕ) [Fact p.Prime] {D : ℕ}
    (hD : ∀ g ∈ C.gates, g.length ≤ D) (a : ZMod p) :
    DegLE ((p - 1) * D) (fun T => (1 : ZMod p) - (((C.count T : ℕ) : ZMod p) - a) ^ (p - 1)) := by
  have hP : DegLE D (fun T => ((C.count T : ℕ) : ZMod p)) := degLE_count C.gates D hD
  exact degLE_sub (degLE_mono (Nat.zero_le _) (degLE_const (n := n) (1 : ZMod p)))
    (degLE_pow (degLE_sub hP (degLE_mono (Nat.zero_le D) (degLE_const a))) (p - 1))

/-- A nonempty level set of the gate count modulo a prime `p` has a point of weight at most `(p - 1) * D`. -/
theorem exists_low_level {p' : ℕ} (C : ModAnd n p') (p : ℕ) [Fact p.Prime] {D : ℕ}
    (hD : ∀ g ∈ C.gates, g.length ≤ D) (a : ZMod p) (hne : ∃ T, ((C.count T : ℕ) : ZMod p) = a) :
    ∃ T : Finset (Fin n), T.card ≤ (p - 1) * D ∧ ((C.count T : ℕ) : ZMod p) = a := by
  obtain ⟨T0, hT0⟩ := hne
  have hne' : ∃ T, (fun T => (1 : ZMod p) - (((C.count T : ℕ) : ZMod p) - a) ^ (p - 1)) T ≠ 0 :=
    ⟨T0, by dsimp only; rw [fermat_one, if_pos hT0]; exact one_ne_zero⟩
  obtain ⟨T, hTc, hT⟩ := exists_low (degLE_level C p hD a) hne'
  refine ⟨T, hTc, ?_⟩
  by_contra hna
  exact hT ((fermat_one a _).trans (if_neg hna))

/-- Flip the polarity of every literal. -/
def flipC {p : ℕ} (C : ModAnd n p) : ModAnd n p :=
  ⟨C.gates.map (fun g => g.map (fun l => (⟨l.var, !l.pos⟩ : Lit n))), C.acc⟩

theorem lit_flip_val (l : Lit n) (T : Finset (Fin n)) :
    Lit.val (⟨l.var, !l.pos⟩ : Lit n) T = l.val (univ \ T) := by
  cases h : l.pos <;> simp [Lit.val, h]

theorem andVal_flip (g : List (Lit n)) (T : Finset (Fin n)) :
    andVal (g.map (fun l => (⟨l.var, !l.pos⟩ : Lit n))) T = andVal g (univ \ T) := by
  simp only [andVal, List.all_map]
  congr 1
  funext l
  exact lit_flip_val l T

theorem count_flip {p : ℕ} (C : ModAnd n p) (T : Finset (Fin n)) : (flipC C).count T = C.count (univ \ T) := by
  simp only [ModAnd.count, flipC, List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro g _
  simp only [Function.comp_apply]
  exact andVal_flip g T

/-- A nonempty level set of the gate count modulo a prime `p` has a point of weight at least `n - (p - 1) * D`. -/
theorem exists_high_level {p' : ℕ} (C : ModAnd n p') (p : ℕ) [Fact p.Prime] {D : ℕ}
    (hD : ∀ g ∈ C.gates, g.length ≤ D) (a : ZMod p) (hne : ∃ T, ((C.count T : ℕ) : ZMod p) = a) :
    ∃ T : Finset (Fin n), n ≤ T.card + (p - 1) * D ∧ ((C.count T : ℕ) : ZMod p) = a := by
  have hD' : ∀ g ∈ (flipC C).gates, g.length ≤ D := by
    intro g hg
    simp only [flipC, List.mem_map] at hg
    obtain ⟨g', hg', rfl⟩ := hg
    rw [List.length_map]
    exact hD g' hg'
  obtain ⟨T0, hT0⟩ := hne
  have hne' : ∃ T, (((flipC C).count T : ℕ) : ZMod p) = a :=
    ⟨univ \ T0, by rw [count_flip, sdiff_sdiff_right_self, univ_inter]; exact hT0⟩
  obtain ⟨T, hTc, hT⟩ := exists_low_level (flipC C) p hD' a hne'
  refine ⟨univ \ T, ?_, by rw [count_flip] at hT; exact hT⟩
  have hsum := card_sdiff_add_card_eq_card (subset_univ T)
  rw [card_univ, Fintype.card_fin] at hsum
  omega

/-- Acceptance depends only on the counts modulo 2 and modulo 3. -/
theorem accepts_of_cell (C : ModAnd n 6) {T T' : Finset (Fin n)}
    (h2 : ((C.count T : ℕ) : ZMod 2) = ((C.count T' : ℕ) : ZMod 2))
    (h3 : ((C.count T : ℕ) : ZMod 3) = ((C.count T' : ℕ) : ZMod 3)) : C.accepts T ↔ C.accepts T' := by
  unfold ModAnd.accepts
  rw [cast_six_of h2 h3]

theorem zmod2_cases (a b c : ZMod 2) (hac : a ≠ c) (hbc : b ≠ c) : a = b := by
  revert a b c; decide

theorem zmod2_flip (a b : ZMod 2) (hab : a ≠ b) : decide (a = 1) = !decide (b = 1) := by
  revert a b; decide

theorem zmod2_ind (z : ZMod 2) : (if z = 1 then (1 : ZMod 2) else 0) = z := by
  revert z; decide

/-- Restricting to the subsets of `S` (setting the other variables to zero) does not increase the degree. -/
theorem degLE_restrict {K : Type*} [CommRing K] {D : ℕ} {f : Finset (Fin n) → K} (hf : DegLE D f)
    (S : Finset (Fin n)) : DegLE D (fun T => f (T ∩ S)) := by
  classical
  obtain ⟨c, hc, hfc⟩ := hf
  refine ⟨fun U => if U ⊆ S then c U else 0, fun U hU => by simp [hc U hU], fun T => ?_⟩
  show f (T ∩ S) = ∑ U ∈ T.powerset, (if U ⊆ S then c U else 0)
  rw [hfc, ← Finset.sum_filter]
  congr 1
  ext U
  simp

/-- **Thresholds force XOR type.** A `MOD_6 ∘ AND_D` circuit computing `T ↦ (W < |T|)` with `2D ≤ W` and `W + 2D + 1 ≤ n`
gives `q` of `F₂`-degree `≤ D` and `h` of `F₃`-degree `≤ 2D` whose XOR is the threshold. -/
theorem threshold_xor (C : ModAnd n 6) {D W : ℕ} (hD : ∀ g ∈ C.gates, g.length ≤ D) (hW : 2 * D ≤ W)
    (hn : W + 2 * D + 1 ≤ n) (hC : ∀ T, C.accepts T ↔ W < T.card) :
    ∃ q h : Finset (Fin n) → Bool,
      DegLE D (fun T => if q T then (1 : ZMod 2) else 0) ∧
      DegLE (2 * D) (fun T => if h T then (1 : ZMod 3) else 0) ∧
      ∀ T, (xor (q T) (h T) = true ↔ W < T.card) := by
  classical
  have h31 : (3 - 1) * D = 2 * D := by norm_num
  let P2 : Finset (Fin n) → ZMod 2 := fun T => ((C.count T : ℕ) : ZMod 2)
  let P3 : Finset (Fin n) → ZMod 3 := fun T => ((C.count T : ℕ) : ZMod 3)
  let q : Finset (Fin n) → Bool := fun T => decide (P2 T = 1)
  let h : Finset (Fin n) → Bool := fun T => xor (q T) (decide (W < T.card))
  -- `h` is constant on every column `{P₃ = β}`
  have hcol : ∀ U U' : Finset (Fin n), P3 U = P3 U' → h U = h U' := by
    intro U U' hUU'
    have hne : ∃ T, ((C.count T : ℕ) : ZMod 3) = P3 U := ⟨U, rfl⟩
    obtain ⟨Tl, hTl, hTlc⟩ := exists_low_level C 3 hD (P3 U) hne
    obtain ⟨Th, hTh, hThc⟩ := exists_high_level C 3 hD (P3 U) hne
    rw [h31] at hTl hTh
    have hlo : ¬ C.accepts Tl := by rw [hC]; omega
    have hhi : C.accepts Th := by rw [hC]; omega
    have hdiff : P2 Tl ≠ P2 Th := fun heq =>
      hlo ((accepts_of_cell C heq (hTlc.trans hThc.symm)).mpr hhi)
    have hval : ∀ V : Finset (Fin n), P3 V = P3 U → h V = !decide (P2 Th = 1) := by
      intro V hV
      by_cases hV2 : P2 V = P2 Th
      · have hacc : C.accepts V := (accepts_of_cell C hV2 (hV.trans hThc.symm)).mpr hhi
        have hW' : W < V.card := (hC V).mp hacc
        show xor (decide (P2 V = 1)) (decide (W < V.card)) = !decide (P2 Th = 1)
        rw [hV2, decide_eq_true hW', Bool.xor_true]
      · have hV2' : P2 V = P2 Tl := zmod2_cases _ _ _ hV2 hdiff
        have hrej : ¬ C.accepts V := fun hacc =>
          hlo ((accepts_of_cell C hV2' (hV.trans hTlc.symm)).mp hacc)
        have hW' : ¬ W < V.card := fun hw => hrej ((hC V).mpr hw)
        show xor (decide (P2 V = 1)) (decide (W < V.card)) = !decide (P2 Th = 1)
        rw [hV2', decide_eq_false hW', Bool.xor_false]
        exact zmod2_flip _ _ hdiff
    rw [hval U rfl, hval U' hUU'.symm]
  refine ⟨q, h, ?_, ?_, ?_⟩
  · -- `q` is `P₂`, a function of `F₂`-degree at most `D`
    have : (fun T => if q T then (1 : ZMod 2) else 0) = fun T => ((C.count T : ℕ) : ZMod 2) := by
      funext T
      show (if decide (P2 T = 1) = true then (1 : ZMod 2) else 0) = P2 T
      simp only [decide_eq_true_eq]
      exact zmod2_ind (P2 T)
    rw [this]
    exact degLE_count C.gates D hD
  · -- `h` is a function of `P₃`, hence a sum of Fermat indicators of `F₃`-degree at most `2D`
    set B : Finset (ZMod 3) := univ.filter (fun β => ∃ U, P3 U = β ∧ h U = true) with hB
    have hfun : (fun T => if h T then (1 : ZMod 3) else 0) =
        ∑ β ∈ B, (fun T => (1 : ZMod 3) - (((C.count T : ℕ) : ZMod 3) - β) ^ (3 - 1)) := by
      funext T
      rw [Finset.sum_apply]
      have hf := fermat_indicator B (P3 T)
      show (if h T then (1 : ZMod 3) else 0) = ∑ β ∈ B, ((1 : ZMod 3) - (P3 T - β) ^ (3 - 1))
      rw [hf]
      have hmem : P3 T ∈ B ↔ h T = true := by
        rw [hB, Finset.mem_filter]
        constructor
        · rintro ⟨-, U, hU, hUt⟩
          rw [← hUt]; exact hcol T U hU.symm
        · intro ht
          exact ⟨Finset.mem_univ _, T, rfl, ht⟩
      by_cases ht : h T = true
      · rw [if_pos ht, if_pos (hmem.mpr ht)]
      · rw [if_neg ht, if_neg (fun hm => ht (hmem.mp hm))]
    rw [hfun, ← h31]
    exact Finset.sum_induction _ (DegLE ((3 - 1) * D)) (fun _ _ => degLE_add)
      (degLE_mono (Nat.zero_le _) (degLE_const 0)) (fun β _ => degLE_level C 3 hD β)
  · intro T
    show xor (q T) (xor (q T) (decide (W < T.card))) = true ↔ W < T.card
    rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor, decide_eq_true_iff]

/-- Restricting the threshold to a `(W + 1)`-set `S` gives an XOR splitting of the conjunction of `S`. -/
theorem threshold_and_split (C : ModAnd n 6) {D W : ℕ} (hD : ∀ g ∈ C.gates, g.length ≤ D) (hW : 2 * D ≤ W)
    (hn : W + 2 * D + 1 ≤ n) (hC : ∀ T, C.accepts T ↔ W < T.card) (S : Finset (Fin n)) (hS : S.card = W + 1) :
    ∃ q h : Finset (Fin n) → Bool,
      DegLE D (fun T => if q T then (1 : ZMod 2) else 0) ∧
      DegLE (2 * D) (fun T => if h T then (1 : ZMod 3) else 0) ∧
      ∀ T, (xor (q T) (h T) = true ↔ S ⊆ T) := by
  obtain ⟨q, h, hq, hh, hx⟩ := threshold_xor C hD hW hn hC
  refine ⟨fun T => q (T ∩ S), fun T => h (T ∩ S), degLE_restrict hq S, degLE_restrict hh S, fun T => ?_⟩
  show xor (q (T ∩ S)) (h (T ∩ S)) = true ↔ S ⊆ T
  rw [hx]
  constructor
  · intro hlt
    have heq : T ∩ S = S := eq_of_subset_of_card_le inter_subset_right (by omega)
    rw [← heq]
    exact inter_subset_left
  · intro hST
    rw [inter_eq_right.mpr hST]
    omega

/-- **The two-characteristic AND statement at `E = 2D`** (open). An XOR splitting of the conjunction of `S` into a Boolean
function of `F₂`-degree `≤ D` and one of `F₃`-degree `≤ 2D` forces `|S| ≤ 3D`. It holds for `D ≤ 2` (paper proof) and, by
computer, for symmetric functions with `D ≤ 30`. The general additive form `|S| ≤ D + E` is false: the symmetric function
`⊕_{i ∈ {2,3,4,6,7,9,11,12}} e_i` on 54 variables has `F₂`-degree 12 while its XOR with `AND_54` has `F₃`-degree 41. -/
def TCA2 : Prop :=
  ∀ (m D : ℕ) (S : Finset (Fin m)) (q h : Finset (Fin m) → Bool),
    DegLE D (fun T => if q T then (1 : ZMod 2) else 0) →
    DegLE (2 * D) (fun T => if h T then (1 : ZMod 3) else 0) →
    (∀ T, (xor (q T) (h T) = true ↔ S ⊆ T)) → S.card ≤ 3 * D

/-- **Conditional threshold lower bound.** Under `TCA2`, no `MOD_6 ∘ AND_D` circuit computes `T ↦ (W < |T|)` when `3D ≤ W` and
`W + 2D + 1 ≤ n`. -/
theorem threshold_lb_of_TCA2 (hT : TCA2) (C : ModAnd n 6) {D W : ℕ} (hD : ∀ g ∈ C.gates, g.length ≤ D)
    (hW3 : 3 * D ≤ W) (hn : W + 2 * D + 1 ≤ n) : ¬ ∀ T, C.accepts T ↔ W < T.card := by
  intro hC
  have hcard : W + 1 ≤ (univ : Finset (Fin n)).card := by rw [card_univ, Fintype.card_fin]; omega
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq hcard
  obtain ⟨q, h, hq, hh, hx⟩ := threshold_and_split C hD (by omega) hn hC S hS
  have := hT n D S q h hq hh hx
  omega

/-- **Majority (conditional).** Under `TCA2`, a `MOD_6 ∘ AND_D` circuit computing majority on `2W + 1` variables needs
`3D > W`, i.e. degree at least `(n + 1)/6`. -/
theorem majority_lb_of_TCA2 (hT : TCA2) {W : ℕ} (C : ModAnd (2 * W + 1) 6) {D : ℕ}
    (hD : ∀ g ∈ C.gates, g.length ≤ D) (hD3 : 3 * D ≤ W) : ¬ ∀ T, C.accepts T ↔ W < T.card :=
  threshold_lb_of_TCA2 hT C hD hD3 (by omega)

/-- **Weakened two-characteristic AND statement with a multiplicative constant `K`** (open for every `K ≥ 1`): an XOR
splitting of the conjunction of `S` into a Boolean function of `F₂`-degree `≤ D` and one of `F₃`-degree `≤ E` forces
`|S| ≤ K (D + E)`. -/
def TCAc (K : ℕ) : Prop :=
  ∀ (m D E : ℕ) (S : Finset (Fin m)) (q h : Finset (Fin m) → Bool),
    DegLE D (fun T => if q T then (1 : ZMod 2) else 0) →
    DegLE E (fun T => if h T then (1 : ZMod 3) else 0) →
    (∀ T, (xor (q T) (h T) = true ↔ S ⊆ T)) → S.card ≤ K * (D + E)

/-- **Conditional threshold lower bound from the weakened statement.** Under `TCAc K` with `K ≥ 1`, no `MOD_6 ∘ AND_D`
circuit computes `T ↦ (W < |T|)` when `3 K D ≤ W` and `W + 2D + 1 ≤ n`. -/
theorem threshold_lb_of_TCAc {K : ℕ} (hK : 1 ≤ K) (hT : TCAc K) (C : ModAnd n 6) {D W : ℕ}
    (hD : ∀ g ∈ C.gates, g.length ≤ D) (hW : 3 * K * D ≤ W) (hn : W + 2 * D + 1 ≤ n) :
    ¬ ∀ T, C.accepts T ↔ W < T.card := by
  intro hC
  have h2 : 2 * D ≤ W := by nlinarith
  have hcard : W + 1 ≤ (univ : Finset (Fin n)).card := by rw [card_univ, Fintype.card_fin]; omega
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq hcard
  obtain ⟨q, h, hq, hh, hx⟩ := threshold_and_split C hD h2 hn hC S hS
  have hb := hT n D (2 * D) S q h hq hh hx
  rw [hS] at hb
  nlinarith

/-- **Majority (conditional on the weakened statement).** Under `TCAc K`, a `MOD_6 ∘ AND_D` circuit computing majority on
`2W + 1` variables needs `3 K D > W`, i.e. degree at least about `n / (6K)`. -/
theorem majority_lb_of_TCAc {K : ℕ} (hK : 1 ≤ K) (hT : TCAc K) {W : ℕ} (C : ModAnd (2 * W + 1) 6) {D : ℕ}
    (hD : ∀ g ∈ C.gates, g.length ≤ D) (hW : 3 * K * D ≤ W) : ¬ ∀ T, C.accepts T ↔ W < T.card := by
  have h2 : 2 * D ≤ W := by nlinarith
  exact threshold_lb_of_TCAc hK hT C hD hW (by omega)

end ThresholdXor
