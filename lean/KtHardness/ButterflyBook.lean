import Mathlib
import KtHardness.ButterflySeg

/-!
# The iterated butterfly is a 6-page multi-pushdown graph without small segregators

Number the `n = (2μ + 1) · 2^μ` vertices of the iterated butterfly of `ButterflySeg` by their position on a line (the
*spine*): layer `s` occupies the positions `s · 2^μ, …, s · 2^μ + 2^μ − 1`, in increasing binary order of the index when
`s` is even and in decreasing order when `s` is odd (`pos`).

Every edge then lies on one of six *pages* `page μ c k` (`edge_mem_page`): `c` is the parity of the layer the edge leaves
and `k` its kind (`0` straight, `1` cross edge setting the bit, `2` cross edge clearing the bit). Each page is a valid arc
family in the sense of Paul–Pippenger–Szemerédi–Trotter (FOCS 1983) and Santhanam (CCC 2001) (`page_valid`): its arcs go
forward inside `[0, n)`, no position has two incoming or two outgoing arcs, and two arcs are always nested or disjoint, so
no two arcs cross. Hence the butterfly is in the class `H₆(n)` of multi-pushdown graphs (with the spine added it is in
`H₆(n)` in Santhanam's convention and in `H₇(n)` in PPST's, where the spine is a page of its own).

`no_small_segregator`: in any graph on positions that contains these six pages (with or without the spine or any other
edges), every set `J` of positions with `2|J| < 2^μ` leaves a position `v ∉ J` reached, avoiding `J`, from at least
`(2^μ − 2|J|)(μ + 1)` positions. `quarter`: if `4|J| ≤ 2^μ`, some such cone has at least `n / 4` positions.

Since `2^μ ≥ n / (2 log₂ n + 1)`, segregators with cones below `n / 4` must have `Ω(n / log n)` vertices. So the class of
multi-pushdown graphs `H₆` has no `(o(n), o(n / log n))` segregators: the hypothesis of Santhanam's Theorem 2.7 (CCC 2001)
fails.
-/

namespace ButterflySeg

open Finset

/-! ### Binary values of indices -/

/-- The binary value of an index: bit `b` has weight `2^b`. -/
def val {μ : ℕ} (i : Idx μ) : ℕ := ∑ b : Fin μ, if i b then 2 ^ (b : ℕ) else 0

lemma val_succ {μ : ℕ} (i : Idx (μ + 1)) :
    val i = (if i 0 then 1 else 0) + 2 * val (Fin.tail i) := by
  unfold val
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  refine congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl (fun b _ => ?_))
  rcases Bool.eq_false_or_eq_true (i b.succ) with hb | hb <;> simp [Fin.tail, hb, pow_succ, mul_comm]

lemma val_lt : ∀ {μ : ℕ} (i : Idx μ), val i < 2 ^ μ
  | 0, i => by simp [val]
  | μ + 1, i => by
    rw [val_succ, pow_succ]
    have := val_lt (Fin.tail i)
    split_ifs <;> omega

lemma val_injective : ∀ {μ : ℕ}, Function.Injective (val (μ := μ))
  | 0 => fun _ _ _ => funext (fun b => b.elim0)
  | μ + 1 => fun i i' h => by
    rw [val_succ, val_succ] at h
    have h0 : i 0 = i' 0 := by
      cases hi : i 0 <;> cases hi' : i' 0
      · rfl
      · simp [hi, hi'] at h; omega
      · simp [hi, hi'] at h; omega
      · rfl
    have ht : Fin.tail i = Fin.tail i' := by
      apply val_injective
      rw [h0] at h
      omega
    funext b
    exact Fin.cases h0 (fun b => congrFun ht b) b

/-- Setting a cleared bit `β` adds `2^β`. -/
lemma val_update {μ : ℕ} (i : Idx μ) (β : Fin μ) (h : i β = false) :
    val (Function.update i β true) = val i + 2 ^ (β : ℕ) := by
  unfold val
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ β), ← Finset.add_sum_erase _ _ (Finset.mem_univ β)]
  have hrest : ∑ x ∈ univ.erase β, (if Function.update i β true x then 2 ^ (x : ℕ) else 0) =
      ∑ x ∈ univ.erase β, (if i x then 2 ^ (x : ℕ) else 0) :=
    Finset.sum_congr rfl (fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)])
  rw [hrest, Function.update_self, h]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  omega

/-- Along an edge out of layer `s`, the binary value stays the same, grows by `2^β` or drops by `2^β`, with
`β = s mod μ`. -/
lemma edge_val {μ : ℕ} {u w : V μ} (h : Edge μ u w) :
    val w.2 = val u.2 ∨ val w.2 = val u.2 + 2 ^ ((u.1 : ℕ) % μ) ∨
      val w.2 + 2 ^ ((u.1 : ℕ) % μ) = val u.2 := by
  rcases Nat.eq_zero_or_pos μ with hμ | hμ
  · subst hμ
    left
    congr 1
    funext b
    exact b.elim0
  · let β : Fin μ := ⟨(u.1 : ℕ) % μ, Nat.mod_lt _ hμ⟩
    have hβ : ((u.1 : ℕ) % μ) = (β : ℕ) := rfl
    have hoff : ∀ b : Fin μ, b ≠ β → w.2 b = u.2 b := fun b hb => h.2 b (fun hh => hb (Fin.ext hh))
    by_cases hb : w.2 β = u.2 β
    · left
      congr 1
      funext b
      by_cases hbb : b = β
      · rw [hbb]; exact hb
      · exact hoff b hbb
    · right
      rw [hβ]
      cases hu : u.2 β
      · -- the bit is set
        left
        have hwb : w.2 β = true := by
          cases hw : w.2 β
          · exact absurd (hw.trans hu.symm) hb
          · rfl
        have hw : w.2 = Function.update u.2 β true := by
          funext b
          by_cases hbb : b = β
          · rw [hbb, Function.update_self]; exact hwb
          · rw [Function.update_of_ne hbb]; exact hoff b hbb
        rw [hw, val_update _ _ hu]
      · -- the bit is cleared
        right
        have hwb : w.2 β = false := by
          cases hw : w.2 β
          · rfl
          · exact absurd (hw.trans hu.symm) hb
        have hu' : u.2 = Function.update w.2 β true := by
          funext b
          by_cases hbb : b = β
          · rw [hbb, Function.update_self]; exact hu
          · rw [Function.update_of_ne hbb]; exact (hoff b hbb).symm
        rw [hu', val_update _ _ hwb]

/-! ### Positions on the spine -/

/-- The position of a vertex: layer `s` fills `[s · 2^μ, (s + 1) · 2^μ)`, in increasing binary order for even `s` and in
decreasing order for odd `s`. -/
def pos {μ : ℕ} (v : V μ) : ℕ :=
  (v.1 : ℕ) * 2 ^ μ + (if (v.1 : ℕ) % 2 = 0 then val v.2 else 2 ^ μ - 1 - val v.2)

lemma pos_lo {μ : ℕ} (v : V μ) : (v.1 : ℕ) * 2 ^ μ ≤ pos v := by
  unfold pos; omega

lemma pos_hi {μ : ℕ} (v : V μ) : pos v < (v.1 : ℕ) * 2 ^ μ + 2 ^ μ := by
  have := val_lt v.2
  unfold pos
  split_ifs <;> omega

lemma pos_lt {μ : ℕ} (v : V μ) : pos v < (2 * μ + 1) * 2 ^ μ := by
  have h1 := pos_hi v
  have h2 : (v.1 : ℕ) + 1 ≤ 2 * μ + 1 := v.1.isLt
  have h3 := Nat.mul_le_mul_right (2 ^ μ) h2
  rw [add_one_mul] at h3
  omega

lemma pos_injective {μ : ℕ} : Function.Injective (pos (μ := μ)) := by
  intro v v' h
  have hl := pos_lo v
  have hh := pos_hi v
  have hl' := pos_lo v'
  have hh' := pos_hi v'
  have hs : (v.1 : ℕ) = (v'.1 : ℕ) := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := Nat.mul_le_mul_right (2 ^ μ) (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_mul] at this
      omega
    · have := Nat.mul_le_mul_right (2 ^ μ) (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_mul] at this
      omega
  have hv1 : v.1 = v'.1 := Fin.ext hs
  have hx := val_lt v.2
  have hx' := val_lt v'.2
  have hval : val v.2 = val v'.2 := by
    unfold pos at h
    rw [hs] at h
    split_ifs at h <;> omega
  exact Prod.ext hv1 (val_injective hval)

/-- The positions fill `[0, n)` exactly. -/
theorem pos_image (μ : ℕ) : (univ : Finset (V μ)).image pos = range ((2 * μ + 1) * 2 ^ μ) := by
  apply eq_of_subset_of_card_le
  · intro p hp
    simp only [mem_image, mem_univ, true_and] at hp
    obtain ⟨v, rfl⟩ := hp
    exact mem_range.2 (pos_lt v)
  · rw [card_image_of_injective _ pos_injective, card_range, card_univ]
    simp [Fintype.card_prod]

/-! ### The six pages -/

/-- The kind of an edge: `0` straight, `1` setting the bit, `2` clearing the bit. -/
def kind {μ : ℕ} (u w : V μ) : Fin 3 :=
  if val w.2 = val u.2 then 0 else if val u.2 < val w.2 then 1 else 2

/-- Page `(c, k)`: the arcs `(pos u, pos w)` of the edges `u → w` of kind `k` leaving layers of parity `c`. -/
def page (μ : ℕ) (c : Fin 2) (k : Fin 3) : Set (ℕ × ℕ) :=
  {e | ∃ u w : V μ, Edge μ u w ∧ (u.1 : ℕ) % 2 = c ∧ kind u w = k ∧ e = (pos u, pos w)}

/-- Every edge of the butterfly lies on one of the six pages. -/
theorem edge_mem_page {μ : ℕ} {u w : V μ} (h : Edge μ u w) :
    ∃ c k, (pos u, pos w) ∈ page μ c k :=
  ⟨⟨(u.1 : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩, kind u w, u, w, h, rfl, rfl, rfl⟩

/-- Two edges of the same kind out of the same layer shift the binary value by the same amount. -/
lemma shift {μ : ℕ} {u1 w1 u2 w2 : V μ} (h1 : Edge μ u1 w1) (h2 : Edge μ u2 w2)
    (hs : (u1.1 : ℕ) = (u2.1 : ℕ)) (hk : kind u1 w1 = kind u2 w2) :
    val w1.2 + val u2.2 = val w2.2 + val u1.2 := by
  have e1 := edge_val h1
  have e2 := edge_val h2
  rw [← hs] at e2
  have hp : 0 < 2 ^ ((u1.1 : ℕ) % μ) := by positivity
  unfold kind at hk
  rcases e1 with e1 | e1 | e1 <;> rcases e2 with e2 | e2 | e2 <;> split_ifs at hk <;> omega

/-- Facts about one edge used below: forward, inside one transition, positions in their layers. -/
lemma edge_layout {μ : ℕ} {u w : V μ} (h : Edge μ u w) :
    pos u < pos w ∧ (u.1 : ℕ) * 2 ^ μ ≤ pos u ∧ pos w < (u.1 : ℕ) * 2 ^ μ + 2 * 2 ^ μ := by
  have hw : (w.1 : ℕ) = (u.1 : ℕ) + 1 := h.1
  have a1 := pos_hi u
  have a2 := pos_lo w
  have a3 := pos_hi w
  have a4 := pos_lo u
  rw [hw, add_one_mul] at a2 a3
  refine ⟨by omega, a4, by omega⟩

/-- **The pages are valid.** Each page is a family of forward arcs inside `[0, n)` in which no position has two incoming
or two outgoing arcs, and any two arcs are nested or disjoint: if `i₁ < i₂ < j₁` then `j₂ < j₁`. This is the arc condition
of `H₁(n)` in both Paul–Pippenger–Szemerédi–Trotter's and Santhanam's definitions. -/
theorem page_valid (μ : ℕ) (c : Fin 2) (k : Fin 3) :
    (∀ e ∈ page μ c k, e.1 < e.2 ∧ e.2 < (2 * μ + 1) * 2 ^ μ) ∧
    (∀ e ∈ page μ c k, ∀ e' ∈ page μ c k, e.2 = e'.2 → e = e') ∧
    (∀ e ∈ page μ c k, ∀ e' ∈ page μ c k, e.1 = e'.1 → e = e') ∧
    (∀ e ∈ page μ c k, ∀ e' ∈ page μ c k, e.1 < e'.1 → e'.1 < e.2 → e'.2 < e.2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro e ⟨u, w, h, -, -, rfl⟩
    exact ⟨(edge_layout h).1, pos_lt w⟩
  · rintro e ⟨u1, w1, h1, hc1, hk1, rfl⟩ e' ⟨u2, w2, h2, hc2, hk2, rfl⟩ heq
    have hw : w1 = w2 := pos_injective heq
    have hs : (u1.1 : ℕ) = (u2.1 : ℕ) := by
      have a := h1.1; have b := h2.1; rw [hw] at a; omega
    have hsh := shift h1 h2 hs (hk1.trans hk2.symm)
    rw [hw] at hsh
    have hu : u1 = u2 := Prod.ext (Fin.ext hs) (val_injective (by omega))
    rw [hu, hw]
  · rintro e ⟨u1, w1, h1, hc1, hk1, rfl⟩ e' ⟨u2, w2, h2, hc2, hk2, rfl⟩ heq
    have hu : u1 = u2 := pos_injective heq
    have hs : (u1.1 : ℕ) = (u2.1 : ℕ) := by rw [hu]
    have hsh := shift h1 h2 hs (hk1.trans hk2.symm)
    rw [hu] at hsh
    have hl : (w1.1 : ℕ) = (w2.1 : ℕ) := by
      have a := h1.1; have b := h2.1; rw [hu] at a; omega
    have hw : w1 = w2 := Prod.ext (Fin.ext hl) (val_injective (by omega))
    rw [hu, hw]
  · rintro e ⟨u1, w1, h1, hc1, hk1, rfl⟩ e' ⟨u2, w2, h2, hc2, hk2, rfl⟩ hlt1 hlt2
    simp only at hlt1 hlt2 ⊢
    obtain ⟨f1, l1, r1⟩ := edge_layout h1
    obtain ⟨f2, l2, r2⟩ := edge_layout h2
    have hpar : (u1.1 : ℕ) % 2 = (u2.1 : ℕ) % 2 := by rw [hc1, hc2]
    rcases lt_trichotomy (u1.1 : ℕ) (u2.1 : ℕ) with hlt | heq | hgt
    · -- a later transition of the same parity starts after this arc ends
      have h2s : (u1.1 : ℕ) + 2 ≤ (u2.1 : ℕ) := by omega
      have := Nat.mul_le_mul_right (2 ^ μ) h2s
      rw [add_mul] at this
      omega
    · -- the same transition: the arcs are nested
      have hsh := shift h1 h2 heq (hk1.trans hk2.symm)
      have x1 := val_lt u1.2
      have x2 := val_lt u2.2
      have y1 := val_lt w1.2
      have y2 := val_lt w2.2
      have pu1 : pos u1 = (u1.1 : ℕ) * 2 ^ μ +
          (if (u1.1 : ℕ) % 2 = 0 then val u1.2 else 2 ^ μ - 1 - val u1.2) := rfl
      have pu2 : pos u2 = (u1.1 : ℕ) * 2 ^ μ +
          (if (u1.1 : ℕ) % 2 = 0 then val u2.2 else 2 ^ μ - 1 - val u2.2) := by
        unfold pos; rw [← heq]
      have pw1 : pos w1 = (u1.1 : ℕ) * 2 ^ μ + 2 ^ μ +
          (if ((u1.1 : ℕ) + 1) % 2 = 0 then val w1.2 else 2 ^ μ - 1 - val w1.2) := by
        unfold pos; rw [h1.1, add_one_mul]
      have pw2 : pos w2 = (u1.1 : ℕ) * 2 ^ μ + 2 ^ μ +
          (if ((u1.1 : ℕ) + 1) % 2 = 0 then val w2.2 else 2 ^ μ - 1 - val w2.2) := by
        unfold pos; rw [h2.1, ← heq, add_one_mul]
      rw [pu1, pu2] at hlt1
      rw [pu2, pw1] at hlt2
      rw [pw1, pw2]
      split_ifs at hlt1 hlt2 ⊢ <;> omega
    · -- an earlier transition of the same parity: the second arc would start before the first
      have h2s : (u2.1 : ℕ) + 2 ≤ (u1.1 : ℕ) := by omega
      have := Nat.mul_le_mul_right (2 ^ μ) h2s
      rw [add_mul] at this
      omega

/-! ### No small segregators -/

/-- `PathAvoid E J u v`: a directed path from `u` to `v` along `E` all of whose vertices avoid `J`. -/
inductive PathAvoid (E : ℕ → ℕ → Prop) (J : Finset ℕ) : ℕ → ℕ → Prop
  | refl (v : ℕ) : v ∉ J → PathAvoid E J v v
  | step (u w v : ℕ) : u ∉ J → E u w → PathAvoid E J w v → PathAvoid E J u v

open Classical in
/-- **Main theorem.** Let `E` be any edge relation on positions containing the six pages (for example the pages alone, or
the pages plus the spine `p → p + 1`). Every set `J` of positions with `2|J| < 2^μ` leaves a position `v < n`, `v ∉ J`,
reached avoiding `J` from at least `(2^μ − 2|J|)(μ + 1)` positions `u < n`. -/
theorem no_small_segregator (μ : ℕ) (E : ℕ → ℕ → Prop)
    (hE : ∀ c k p q, (p, q) ∈ page μ c k → E p q) (J : Finset ℕ) (hJ : 2 * J.card < 2 ^ μ) :
    ∃ v, v < (2 * μ + 1) * 2 ^ μ ∧ v ∉ J ∧
      (2 ^ μ - 2 * J.card) * (μ + 1) ≤
        ((range ((2 * μ + 1) * 2 ^ μ)).filter (fun u => PathAvoid E J u v)).card := by
  let J0 : Finset (V μ) := univ.filter (fun x => pos x ∈ J)
  have hJ0 : J0.card ≤ J.card :=
    card_le_card_of_injOn pos (fun x hx => by simpa [J0] using hx)
      (fun x _ y _ hxy => pos_injective hxy)
  have hnot : ∀ x : V μ, x ∉ J0 → pos x ∉ J := fun x hx h => hx (by simp [J0, h])
  have htrans : ∀ u v, Reach μ J0 u v → PathAvoid E J (pos u) (pos v) := by
    intro u v h
    induction h with
    | refl x hx => exact PathAvoid.refl _ (hnot x hx)
    | step x y z hx hxy _ ih =>
      obtain ⟨c, k, hck⟩ := edge_mem_page hxy
      exact PathAvoid.step _ _ _ (hnot x hx) (hE c k _ _ hck) ih
  obtain ⟨v, hv, hcount⟩ := main μ J0 (by omega)
  refine ⟨pos v, pos_lt v, hnot v hv, ?_⟩
  calc (2 ^ μ - 2 * J.card) * (μ + 1) ≤ (2 ^ μ - 2 * J0.card) * (μ + 1) :=
        Nat.mul_le_mul_right _ (by omega)
    _ ≤ (univ.filter (fun u => Reach μ J0 u v)).card := hcount
    _ = ((univ.filter (fun u => Reach μ J0 u v)).image pos).card :=
        (card_image_of_injective _ pos_injective).symm
    _ ≤ _ := by
        apply card_le_card
        intro p hp
        simp only [mem_image, mem_filter, mem_univ, true_and] at hp
        obtain ⟨u, hu, rfl⟩ := hp
        simp only [mem_filter, mem_range]
        exact ⟨pos_lt u, htrans u v hu⟩

open Classical in
/-- **Linear cones.** If `4|J| ≤ 2^μ`, some position `v ∉ J` is reached, avoiding `J`, from at least a quarter of the
`n = (2μ + 1) · 2^μ` positions. -/
theorem quarter (μ : ℕ) (E : ℕ → ℕ → Prop)
    (hE : ∀ c k p q, (p, q) ∈ page μ c k → E p q) (J : Finset ℕ) (hJ : 4 * J.card ≤ 2 ^ μ) :
    ∃ v, v < (2 * μ + 1) * 2 ^ μ ∧ v ∉ J ∧
      (2 * μ + 1) * 2 ^ μ ≤ 4 * ((range ((2 * μ + 1) * 2 ^ μ)).filter (fun u => PathAvoid E J u v)).card := by
  have hpos : 0 < 2 ^ μ := by positivity
  obtain ⟨v, hv, hvJ, hc⟩ := no_small_segregator μ E hE J (by omega)
  refine ⟨v, hv, hvJ, ?_⟩
  have h1 : 2 ^ μ ≤ 2 * (2 ^ μ - 2 * J.card) := by omega
  calc (2 * μ + 1) * 2 ^ μ ≤ 2 * (μ + 1) * 2 ^ μ := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 2 * (μ + 1) * (2 * (2 ^ μ - 2 * J.card)) := Nat.mul_le_mul_left _ h1
    _ = 4 * ((2 ^ μ - 2 * J.card) * (μ + 1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hc

end ButterflySeg
