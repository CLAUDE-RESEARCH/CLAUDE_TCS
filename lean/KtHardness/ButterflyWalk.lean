import Mathlib
import KtHardness.ButterflyBook

/-!
# Computation graphs of three-tape machines without small segregators

The *computation graph* of a block-respecting multitape machine (Hopcroft–Paul–Valiant; Paul–Pippenger–Szemerédi–
Trotter; Santhanam, CCC 2001, Section 2) has one vertex per time interval, an edge `i → i + 1`, and an edge `i → j`
whenever during interval `j` some head scans a block that it last scanned during interval `i`. It is determined by the
block-level walks of the heads, which move by at most one block per interval (`CompEdge`, `LastVisit`).

We give three explicit head walks (`walk`; they move by at most one block per step, `walk_step`) whose computation graph
contains a subdivision of the iterated butterfly of `ButterflySeg`, in which every subdividing interval is charged to at
most two butterfly vertices. Hence (`walk_no_small_segregator`): with `m = 2^μ` and `n = (2μ + 1) · 2m` intervals, every
set `J` of intervals with `4|J| < m` leaves an interval reached, avoiding `J`, from at least `(m − 4|J|)(μ + 1)`
intervals, and if `8|J| ≤ m` from at least `n / 8` of them (`walk_eighth`). So computation graphs of block-respecting
three-tape machines, the graphs the segregator method actually needs, have no `(o(n), o(n / log n))` segregators.

The walks: time `t = 2m · s + r` with `r < 2m`. During the *sweep* `r < m` every head visits index `ofs μ s r` (in
increasing order for even `s`, decreasing for odd `s`); during the *turnaround* `r ≥ m` head 0 waits, head 1 moves
`2^(s mod μ)` blocks left and head 2 the same distance right, then they wait. Head 1 thus produces the cross edges that
set bit `s mod μ`, head 2 those that clear it, and head 0 the straight edges.
-/

namespace ButterflySeg

open Finset

/-! ### Computation graphs -/

/-- At time `j` the walk `h` is at a block that it last visited at time `i`. -/
def LastVisit (h : ℕ → ℤ) (i j : ℕ) : Prop :=
  i < j ∧ h i = h j ∧ ∀ k, i < k → k < j → h k ≠ h j

/-- The edges of the computation graph of the head walks `h` (one per tape): the spine `i → i + 1` and the last-visit
arcs of every walk. -/
def CompEdge {r : ℕ} (h : Fin r → ℕ → ℤ) (i j : ℕ) : Prop :=
  j = i + 1 ∨ ∃ k, LastVisit (h k) i j

lemma PathAvoid.trans {E : ℕ → ℕ → Prop} {J : Finset ℕ} {a b c : ℕ}
    (h1 : PathAvoid E J a b) (h2 : PathAvoid E J b c) : PathAvoid E J a c := by
  induction h1 with
  | refl v _ => exact h2
  | step u w v hu huw _ ih => exact PathAvoid.step u w c hu huw (ih h2)

/-- A stretch of the spine that avoids `J` is a path. -/
lemma spine_path {r : ℕ} (h : Fin r → ℕ → ℤ) (J : Finset ℕ) :
    ∀ d a, (∀ t, a ≤ t → t ≤ a + d → t ∉ J) → PathAvoid (CompEdge h) J a (a + d)
  | 0, a, hJ => PathAvoid.refl _ (hJ a le_rfl (by omega))
  | d + 1, a, hJ => by
    refine PathAvoid.step a (a + 1) (a + (d + 1)) (hJ a le_rfl (by omega)) (Or.inl rfl) ?_
    have := spine_path h J d (a + 1) (fun t h1 h2 => hJ t (by omega) (by omega))
    rwa [show a + 1 + d = a + (d + 1) by ring] at this

lemma reach_head {μ : ℕ} {J : Finset (V μ)} {u v : V μ} (h : Reach μ J u v) : u ∉ J := by
  cases h with
  | refl _ hv => exact hv
  | step _ _ _ hu _ _ => exact hu

/-! ### Three head walks -/

/-- The shift after sweep `s`. -/
def shiftD (μ s : ℕ) : ℕ := 2 ^ (s % μ)

/-- The accumulated shift before sweep `s`. -/
def accD (μ : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => accD μ s + shiftD μ s

/-- The offset at which sweep `s` visits index `x`; also the index it visits at offset `x`. -/
def ofs (μ s x : ℕ) : ℕ := if s % 2 = 0 then x else 2 ^ μ - 1 - x

/-- The index at which sweep `s` ends and sweep `s + 1` starts. -/
def eidx (μ s : ℕ) : ℕ := if s % 2 = 0 then 2 ^ μ - 1 else 0

/-- The index whose cross edge after sweep `s` is routed through the turnaround. -/
def sidx (μ s : ℕ) : ℕ := if s % 2 = 0 then 2 ^ μ - 1 - shiftD μ s else shiftD μ s

/-- How far the drifting heads have moved after `r - 2^μ + 1` steps of turnaround `s`. -/
def tmove (μ s r : ℕ) : ℕ := min (r - 2 ^ μ + 1) (shiftD μ s)

/-- Head 0: sweeps back and forth, waiting at the end of each sweep. -/
def walk0 (μ t : ℕ) : ℤ :=
  if t % (2 * 2 ^ μ) < 2 ^ μ then (ofs μ (t / (2 * 2 ^ μ)) (t % (2 * 2 ^ μ)) : ℤ)
  else (eidx μ (t / (2 * 2 ^ μ)) : ℤ)

/-- Head 1: the same sweeps, drifting left by `shiftD μ s` during turnaround `s`. -/
def walk1 (μ t : ℕ) : ℤ :=
  if t % (2 * 2 ^ μ) < 2 ^ μ then
    (ofs μ (t / (2 * 2 ^ μ)) (t % (2 * 2 ^ μ)) : ℤ) - accD μ (t / (2 * 2 ^ μ))
  else (eidx μ (t / (2 * 2 ^ μ)) : ℤ) - accD μ (t / (2 * 2 ^ μ)) -
    tmove μ (t / (2 * 2 ^ μ)) (t % (2 * 2 ^ μ))

/-- Head 2: the same sweeps, drifting right by `shiftD μ s` during turnaround `s`. -/
def walk2 (μ t : ℕ) : ℤ :=
  if t % (2 * 2 ^ μ) < 2 ^ μ then
    (ofs μ (t / (2 * 2 ^ μ)) (t % (2 * 2 ^ μ)) : ℤ) + accD μ (t / (2 * 2 ^ μ))
  else (eidx μ (t / (2 * 2 ^ μ)) : ℤ) + accD μ (t / (2 * 2 ^ μ)) +
    tmove μ (t / (2 * 2 ^ μ)) (t % (2 * 2 ^ μ))

/-- The three head walks. -/
def walk (μ : ℕ) : Fin 3 → ℕ → ℤ := ![walk0 μ, walk1 μ, walk2 μ]

lemma phase_div (μ s r : ℕ) (hr : r < 2 * 2 ^ μ) : (2 * 2 ^ μ * s + r) / (2 * 2 ^ μ) = s := by
  rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hr, add_zero]

lemma phase_mod (μ s r : ℕ) (hr : r < 2 * 2 ^ μ) : (2 * 2 ^ μ * s + r) % (2 * 2 ^ μ) = r := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

lemma walk0_at (μ s r : ℕ) (hr : r < 2 * 2 ^ μ) :
    walk0 μ (2 * 2 ^ μ * s + r) = if r < 2 ^ μ then (ofs μ s r : ℤ) else (eidx μ s : ℤ) := by
  unfold walk0; rw [phase_div μ s r hr, phase_mod μ s r hr]

lemma walk1_at (μ s r : ℕ) (hr : r < 2 * 2 ^ μ) :
    walk1 μ (2 * 2 ^ μ * s + r) = if r < 2 ^ μ then (ofs μ s r : ℤ) - accD μ s
      else (eidx μ s : ℤ) - accD μ s - tmove μ s r := by
  unfold walk1; rw [phase_div μ s r hr, phase_mod μ s r hr]

lemma walk2_at (μ s r : ℕ) (hr : r < 2 * 2 ^ μ) :
    walk2 μ (2 * 2 ^ μ * s + r) = if r < 2 ^ μ then (ofs μ s r : ℤ) + accD μ s
      else (eidx μ s : ℤ) + accD μ s + tmove μ s r := by
  unfold walk2; rw [phase_div μ s r hr, phase_mod μ s r hr]

lemma shiftD_pos (μ s : ℕ) : 1 ≤ shiftD μ s := Nat.one_le_two_pow

lemma two_shiftD_le (μ s : ℕ) (hμ : 1 ≤ μ) : 2 * shiftD μ s ≤ 2 ^ μ := by
  unfold shiftD
  have h : s % μ + 1 ≤ μ := Nat.mod_lt _ (by omega)
  calc 2 * 2 ^ (s % μ) = 2 ^ (s % μ + 1) := by ring
    _ ≤ 2 ^ μ := Nat.pow_le_pow_right (by norm_num) h

/-- Times in `(P s + r₀, P s + P + r₁)` lie in the rest of period `s` or at the start of period `s + 1`. -/
lemma between (h : ℕ → ℤ) (P s r0 r1 : ℕ) (B : ℤ)
    (h1 : ∀ r, r0 < r → r < P → h (P * s + r) ≠ B)
    (h2 : ∀ r, r < r1 → h (P * s + P + r) ≠ B) :
    ∀ k, P * s + r0 < k → k < P * s + P + r1 → h k ≠ B := by
  intro k hk1 hk2
  by_cases hk : k < P * s + P
  · obtain ⟨r, rfl⟩ : ∃ r, k = P * s + r := ⟨k - P * s, by omega⟩
    exact h1 r (by omega) (by omega)
  · obtain ⟨r, rfl⟩ : ∃ r, k = P * s + P + r := ⟨k - (P * s + P), by omega⟩
    exact h2 r (by omega)

lemma next_period (μ s r : ℕ) : 2 * 2 ^ μ * s + 2 * 2 ^ μ + r = 2 * 2 ^ μ * (s + 1) + r := by ring

/-! ### The last-visit arcs realizing butterfly edges -/

/-- Straight edges, except at the end index of the sweep, are arcs of head 0. -/
lemma lv_straight (μ s x : ℕ) (hx : x < 2 ^ μ) (hne : x ≠ eidx μ s) :
    LastVisit (walk0 μ) (2 * 2 ^ μ * s + ofs μ s x) (2 * 2 ^ μ * s + 2 * 2 ^ μ + ofs μ (s + 1) x) := by
  have ho : ofs μ s x < 2 ^ μ := by unfold ofs; split_ifs <;> omega
  have ho' : ofs μ (s + 1) x < 2 ^ μ := by unfold ofs; split_ifs <;> omega
  have e1 : walk0 μ (2 * 2 ^ μ * s + ofs μ s x) = x := by
    rw [walk0_at μ s _ (by omega), ite_eq_left ho]; unfold ofs; split_ifs <;> omega
  have e2 : walk0 μ (2 * 2 ^ μ * s + 2 * 2 ^ μ + ofs μ (s + 1) x) = x := by
    rw [next_period, walk0_at μ (s + 1) _ (by omega), ite_eq_left ho']; unfold ofs; split_ifs <;> omega
  refine ⟨by omega, by rw [e1, e2], ?_⟩
  rw [e2]
  refine between (walk0 μ) (2 * 2 ^ μ) s (ofs μ s x) (ofs μ (s + 1) x) x ?_ ?_
  · intro r hr1 hr2
    rw [walk0_at μ s r hr2]
    unfold eidx at hne ⊢
    unfold ofs at hr1 ⊢
    split_ifs at hr1 hne ⊢ <;> omega
  · intro r hr
    rw [next_period, walk0_at μ (s + 1) r (by omega), ite_eq_left (by omega)]
    unfold ofs at hr ⊢
    split_ifs at hr ⊢ <;> omega

/-- Cross edges setting the bit are arcs of head 1, except the special one routed through the turnaround. -/
lemma lv_up (μ s x : ℕ) (hμ : 1 ≤ μ) (hx : x + shiftD μ s < 2 ^ μ)
    (hns : ¬ (s % 2 = 0 ∧ x = 2 ^ μ - 1 - shiftD μ s)) :
    LastVisit (walk1 μ) (2 * 2 ^ μ * s + ofs μ s x)
      (2 * 2 ^ μ * s + 2 * 2 ^ μ + ofs μ (s + 1) (x + shiftD μ s)) := by
  have hD1 := shiftD_pos μ s
  have hD2 := two_shiftD_le μ s hμ
  have ho : ofs μ s x < 2 ^ μ := by unfold ofs; split_ifs <;> omega
  have ho' : ofs μ (s + 1) (x + shiftD μ s) < 2 ^ μ := by unfold ofs; split_ifs <;> omega
  have hacc : accD μ (s + 1) = accD μ s + shiftD μ s := rfl
  have e1 : walk1 μ (2 * 2 ^ μ * s + ofs μ s x) = (x : ℤ) - accD μ s := by
    rw [walk1_at μ s _ (by omega), ite_eq_left ho]; unfold ofs; split_ifs <;> omega
  have e2 : walk1 μ (2 * 2 ^ μ * s + 2 * 2 ^ μ + ofs μ (s + 1) (x + shiftD μ s)) = (x : ℤ) - accD μ s := by
    rw [next_period, walk1_at μ (s + 1) _ (by omega), ite_eq_left ho', hacc]; unfold ofs; split_ifs <;> omega
  refine ⟨by omega, by rw [e1, e2], ?_⟩
  rw [e2]
  refine between (walk1 μ) (2 * 2 ^ μ) s (ofs μ s x) (ofs μ (s + 1) (x + shiftD μ s)) _ ?_ ?_
  · intro r hr1 hr2
    rw [walk1_at μ s r hr2]
    unfold tmove
    unfold eidx
    unfold ofs at hr1 ⊢
    split_ifs at hr1 hns ⊢ <;> omega
  · intro r hr
    rw [next_period, walk1_at μ (s + 1) r (by omega), ite_eq_left (by omega), hacc]
    unfold ofs at hr ⊢
    split_ifs at hr ⊢ <;> omega

/-- The special cross edge setting the bit after an even sweep: head 1 reaches its block during the turnaround. -/
lemma lv_up_special (μ s : ℕ) (hμ : 1 ≤ μ) (hs : s % 2 = 0) :
    LastVisit (walk1 μ) (2 * 2 ^ μ * s + ofs μ s (2 ^ μ - 1 - shiftD μ s))
      (2 * 2 ^ μ * s + (2 ^ μ - 1 + shiftD μ s)) := by
  have hD1 := shiftD_pos μ s
  have hD2 := two_shiftD_le μ s hμ
  have ho : ofs μ s (2 ^ μ - 1 - shiftD μ s) = 2 ^ μ - 1 - shiftD μ s := by unfold ofs; rw [ite_eq_left hs]
  rw [ho]
  have e1 : walk1 μ (2 * 2 ^ μ * s + (2 ^ μ - 1 - shiftD μ s)) =
      ((2 ^ μ - 1 - shiftD μ s : ℕ) : ℤ) - accD μ s := by
    rw [walk1_at μ s _ (by omega), ite_eq_left (by omega)]; unfold ofs; rw [ite_eq_left hs]
  have e2 : walk1 μ (2 * 2 ^ μ * s + (2 ^ μ - 1 + shiftD μ s)) =
      ((2 ^ μ - 1 - shiftD μ s : ℕ) : ℤ) - accD μ s := by
    rw [walk1_at μ s _ (by omega), ite_eq_right (by omega)]; unfold eidx tmove; rw [ite_eq_left hs]; omega
  refine ⟨by omega, by rw [e1, e2], ?_⟩
  rw [e2]
  intro k hk1 hk2
  obtain ⟨r, rfl⟩ : ∃ r, k = 2 * 2 ^ μ * s + r := ⟨k - 2 * 2 ^ μ * s, by omega⟩
  rw [walk1_at μ s r (by omega)]
  unfold tmove eidx ofs
  rw [ite_eq_left hs, ite_eq_left hs]
  split_ifs <;> omega

/-- Cross edges clearing the bit are arcs of head 2, except the special one routed through the turnaround. -/
lemma lv_down (μ s x : ℕ) (hμ : 1 ≤ μ) (hx : x < 2 ^ μ) (hxD : shiftD μ s ≤ x)
    (hns : ¬ (s % 2 = 1 ∧ x = shiftD μ s)) :
    LastVisit (walk2 μ) (2 * 2 ^ μ * s + ofs μ s x)
      (2 * 2 ^ μ * s + 2 * 2 ^ μ + ofs μ (s + 1) (x - shiftD μ s)) := by
  have hD1 := shiftD_pos μ s
  have hD2 := two_shiftD_le μ s hμ
  have ho : ofs μ s x < 2 ^ μ := by unfold ofs; split_ifs <;> omega
  have ho' : ofs μ (s + 1) (x - shiftD μ s) < 2 ^ μ := by unfold ofs; split_ifs <;> omega
  have hacc : accD μ (s + 1) = accD μ s + shiftD μ s := rfl
  have e1 : walk2 μ (2 * 2 ^ μ * s + ofs μ s x) = (x : ℤ) + accD μ s := by
    rw [walk2_at μ s _ (by omega), ite_eq_left ho]; unfold ofs; split_ifs <;> omega
  have e2 : walk2 μ (2 * 2 ^ μ * s + 2 * 2 ^ μ + ofs μ (s + 1) (x - shiftD μ s)) = (x : ℤ) + accD μ s := by
    rw [next_period, walk2_at μ (s + 1) _ (by omega), ite_eq_left ho', hacc]; unfold ofs; split_ifs <;> omega
  refine ⟨by omega, by rw [e1, e2], ?_⟩
  rw [e2]
  refine between (walk2 μ) (2 * 2 ^ μ) s (ofs μ s x) (ofs μ (s + 1) (x - shiftD μ s)) _ ?_ ?_
  · intro r hr1 hr2
    rw [walk2_at μ s r hr2]
    unfold tmove
    unfold eidx
    unfold ofs at hr1 ⊢
    split_ifs at hr1 hns ⊢ <;> omega
  · intro r hr
    rw [next_period, walk2_at μ (s + 1) r (by omega), ite_eq_left (by omega), hacc]
    unfold ofs at hr ⊢
    split_ifs at hr ⊢ <;> omega

/-- The special cross edge clearing the bit after an odd sweep: head 2 reaches its block during the turnaround. -/
lemma lv_down_special (μ s : ℕ) (hμ : 1 ≤ μ) (hs : s % 2 = 1) :
    LastVisit (walk2 μ) (2 * 2 ^ μ * s + ofs μ s (shiftD μ s))
      (2 * 2 ^ μ * s + (2 ^ μ - 1 + shiftD μ s)) := by
  have hD1 := shiftD_pos μ s
  have hD2 := two_shiftD_le μ s hμ
  have hs' : ¬ s % 2 = 0 := by omega
  have ho : ofs μ s (shiftD μ s) = 2 ^ μ - 1 - shiftD μ s := by unfold ofs; rw [ite_eq_right hs']
  rw [ho]
  have e1 : walk2 μ (2 * 2 ^ μ * s + (2 ^ μ - 1 - shiftD μ s)) = (shiftD μ s : ℤ) + accD μ s := by
    rw [walk2_at μ s _ (by omega), ite_eq_left (by omega)]; unfold ofs; rw [ite_eq_right hs']; omega
  have e2 : walk2 μ (2 * 2 ^ μ * s + (2 ^ μ - 1 + shiftD μ s)) = (shiftD μ s : ℤ) + accD μ s := by
    rw [walk2_at μ s _ (by omega), ite_eq_right (by omega)]; unfold eidx tmove; rw [ite_eq_right hs']; omega
  refine ⟨by omega, by rw [e1, e2], ?_⟩
  rw [e2]
  intro k hk1 hk2
  obtain ⟨r, rfl⟩ : ∃ r, k = 2 * 2 ^ μ * s + r := ⟨k - 2 * 2 ^ μ * s, by omega⟩
  rw [walk2_at μ s r (by omega)]
  unfold tmove eidx ofs
  rw [ite_eq_right hs', ite_eq_right hs']
  split_ifs <;> omega

/-! ### Embedding the butterfly -/

/-- The interval of butterfly vertex `v`: offset `ofs` in the sweep of its layer. -/
def phi (μ : ℕ) (v : V μ) : ℕ := 2 * 2 ^ μ * (v.1 : ℕ) + ofs μ v.1 (val v.2)

lemma ofs_lt (μ s x : ℕ) (hx : x < 2 ^ μ) : ofs μ s x < 2 ^ μ := by
  unfold ofs; split_ifs <;> omega

lemma phi_lt (μ : ℕ) (v : V μ) : phi μ v < (2 * μ + 1) * (2 * 2 ^ μ) := by
  have h1 := ofs_lt μ v.1 _ (val_lt v.2)
  have h2 : (v.1 : ℕ) + 1 ≤ 2 * μ + 1 := v.1.isLt
  have h3 := Nat.mul_le_mul_right (2 * 2 ^ μ) h2
  rw [add_mul, one_mul] at h3
  unfold phi
  rw [mul_comm (2 * 2 ^ μ) (v.1 : ℕ)]
  omega

lemma phi_injective (μ : ℕ) : Function.Injective (phi μ) := by
  intro v v' h
  have h1 := ofs_lt μ v.1 _ (val_lt v.2)
  have h2 := ofs_lt μ v'.1 _ (val_lt v'.2)
  have hdiv := congrArg (· / (2 * 2 ^ μ)) h
  have hmod := congrArg (· % (2 * 2 ^ μ)) h
  simp only [phi] at hdiv hmod
  rw [phase_div μ _ _ (by omega), phase_div μ _ _ (by omega)] at hdiv
  rw [phase_mod μ _ _ (by omega), phase_mod μ _ _ (by omega)] at hmod
  have hs : v.1 = v'.1 := Fin.ext hdiv
  have hx := val_lt v.2
  have hx' := val_lt v'.2
  rw [hdiv] at hmod
  have hval : val v.2 = val v'.2 := by unfold ofs at hmod; split_ifs at hmod <;> omega
  exact Prod.ext hs (val_injective hval)

/-- The butterfly vertices charged to interval `t`: the vertex placed there, or, for a turnaround interval, the two
vertices whose edge paths pass through the turnaround. -/
def charge (μ t : ℕ) : Finset (V μ) :=
  if t % (2 * 2 ^ μ) < 2 ^ μ then univ.filter (fun v => phi μ v = t)
  else univ.filter (fun v => (v.1 : ℕ) = t / (2 * 2 ^ μ) ∧
    (val v.2 = eidx μ (t / (2 * 2 ^ μ)) ∨ val v.2 = sidx μ (t / (2 * 2 ^ μ))))

lemma charge_card (μ t : ℕ) : (charge μ t).card ≤ 2 := by
  unfold charge
  split_ifs
  · calc (univ.filter (fun v => phi μ v = t)).card ≤ 1 := by
          rw [card_le_one]
          intro a ha b hb
          simp only [mem_filter, mem_univ, true_and] at ha hb
          exact phi_injective μ (ha.trans hb.symm)
      _ ≤ 2 := by norm_num
  · calc _ ≤ ({eidx μ (t / (2 * 2 ^ μ)), sidx μ (t / (2 * 2 ^ μ))} : Finset ℕ).card := by
          apply card_le_card_of_injOn (fun v => val v.2)
          · intro v hv
            simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv
            simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
            exact hv.2
          · intro a ha b hb hab
            simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
            exact Prod.ext (Fin.ext (ha.1.trans hb.1.symm)) (val_injective hab)
      _ ≤ 2 := card_le_two

lemma mem_charge_phi (μ : ℕ) (v : V μ) : v ∈ charge μ (phi μ v) := by
  have h1 := ofs_lt μ v.1 _ (val_lt v.2)
  unfold charge
  rw [ite_eq_left (by unfold phi; rw [phase_mod μ _ _ (by omega)]; exact h1)]
  simp

lemma mem_charge_turn (μ : ℕ) (v : V μ) (t : ℕ) (ht1 : 2 * 2 ^ μ * (v.1 : ℕ) + 2 ^ μ ≤ t)
    (ht2 : t < 2 * 2 ^ μ * (v.1 : ℕ) + 2 * 2 ^ μ)
    (hv : val v.2 = eidx μ v.1 ∨ val v.2 = sidx μ v.1) : v ∈ charge μ t := by
  obtain ⟨r, rfl⟩ : ∃ r, t = 2 * 2 ^ μ * (v.1 : ℕ) + r := ⟨t - 2 * 2 ^ μ * (v.1 : ℕ), by omega⟩
  unfold charge
  rw [phase_mod μ _ _ (by omega), ite_eq_right (by omega), phase_div μ _ _ (by omega)]
  simp only [mem_filter, mem_univ, true_and]
  exact hv

/-- Every butterfly edge whose endpoints are not charged to `J` gives a path avoiding `J` in the computation graph. -/
lemma edge_transfer (μ : ℕ) (J : Finset ℕ) (JB : Finset (V μ))
    (h1 : ∀ v, phi μ v ∈ J → v ∈ JB)
    (h2 : ∀ (v : V μ), ∀ t ∈ J, 2 * 2 ^ μ * (v.1 : ℕ) + 2 ^ μ ≤ t → t < 2 * 2 ^ μ * (v.1 : ℕ) + 2 * 2 ^ μ →
      (val v.2 = eidx μ v.1 ∨ val v.2 = sidx μ v.1) → v ∈ JB)
    {u w : V μ} (huw : Edge μ u w) (hu : u ∉ JB) (hw : w ∉ JB) :
    PathAvoid (CompEdge (walk μ)) J (phi μ u) (phi μ w) := by
  have hw1 : (w.1 : ℕ) = (u.1 : ℕ) + 1 := huw.1
  have hμ : 1 ≤ μ := by have := w.1.isLt; omega
  have hxm := val_lt u.2
  have hym := val_lt w.2
  have hD1 := shiftD_pos μ u.1
  have hD2 := two_shiftD_le μ u.1 hμ
  have hpw : phi μ w = 2 * 2 ^ μ * (u.1 : ℕ) + 2 * 2 ^ μ + ofs μ ((u.1 : ℕ) + 1) (val w.2) := by
    unfold phi; rw [hw1]; ring
  have hJu : phi μ u ∉ J := fun h => hu (h1 u h)
  have hJw : phi μ w ∉ J := fun h => hw (h1 w h)
  have direct : ∀ k : Fin 3, LastVisit (walk μ k) (phi μ u) (phi μ w) →
      PathAvoid (CompEdge (walk μ)) J (phi μ u) (phi μ w) :=
    fun k hk => PathAvoid.step _ _ _ hJu (Or.inr ⟨k, hk⟩) (PathAvoid.refl _ hJw)
  have turn_ok : ∀ t, 2 * 2 ^ μ * (u.1 : ℕ) + 2 ^ μ ≤ t → t < 2 * 2 ^ μ * (u.1 : ℕ) + 2 * 2 ^ μ →
      (val u.2 = eidx μ u.1 ∨ val u.2 = sidx μ u.1) → t ∉ J :=
    fun t ht1 ht2 hsp hJ => hu (h2 u t hJ ht1 ht2 hsp)
  -- the spine from `a` (inside the turnaround, or the last sweep interval) to the next period start `phi w`
  have tail_spine : ∀ a, 2 * 2 ^ μ * (u.1 : ℕ) + 2 ^ μ - 1 ≤ a → a ≤ 2 * 2 ^ μ * (u.1 : ℕ) + 2 * 2 ^ μ →
      (a < 2 * 2 ^ μ * (u.1 : ℕ) + 2 ^ μ → a = phi μ u) →
      (val u.2 = eidx μ u.1 ∨ val u.2 = sidx μ u.1) →
      phi μ w = 2 * 2 ^ μ * (u.1 : ℕ) + 2 * 2 ^ μ →
      PathAvoid (CompEdge (walk μ)) J a (phi μ w) := by
    intro a ha1 ha2 ha3 hsp hpw'
    have := spine_path (walk μ) J (2 * 2 ^ μ * (u.1 : ℕ) + 2 * 2 ^ μ - a) a (by
      intro t ht1 ht2
      by_cases hta : t < 2 * 2 ^ μ * (u.1 : ℕ) + 2 ^ μ
      · have : t = a := by omega
        rw [this, ha3 (by omega)]; exact hJu
      · by_cases htb : t = 2 * 2 ^ μ * (u.1 : ℕ) + 2 * 2 ^ μ
        · rw [htb, ← hpw']; exact hJw
        · exact turn_ok t (by omega) (by omega) hsp)
    rwa [show a + (2 * 2 ^ μ * (u.1 : ℕ) + 2 * 2 ^ μ - a) = phi μ w by omega] at this
  rcases edge_val huw with hv | hv | hv
  · -- straight edge
    by_cases hc : val u.2 = eidx μ u.1
    · have hpu : phi μ u = 2 * 2 ^ μ * (u.1 : ℕ) + 2 ^ μ - 1 := by
        unfold phi; unfold eidx at hc; unfold ofs; split_ifs at hc ⊢ <;> omega
      have hpw' : phi μ w = 2 * 2 ^ μ * (u.1 : ℕ) + 2 * 2 ^ μ := by
        rw [hpw, hv]; unfold eidx at hc; unfold ofs; split_ifs at hc ⊢ <;> omega
      exact tail_spine (phi μ u) (by omega) (by omega) (fun _ => rfl) (Or.inl hc) hpw'
    · apply direct 0
      have := lv_straight μ u.1 (val u.2) hxm hc
      rw [hpw, hv]
      exact this
  · -- cross edge setting the bit
    have hv' : val w.2 = val u.2 + shiftD μ u.1 := hv
    have hx : val u.2 + shiftD μ u.1 < 2 ^ μ := by omega
    by_cases hsp : (u.1 : ℕ) % 2 = 0 ∧ val u.2 = 2 ^ μ - 1 - shiftD μ u.1
    · have hpw' : phi μ w = 2 * 2 ^ μ * (u.1 : ℕ) + 2 * 2 ^ μ := by
        rw [hpw]; unfold ofs; split_ifs <;> omega
      have hlv := lv_up_special μ u.1 hμ hsp.1
      have hstart : phi μ u = 2 * 2 ^ μ * (u.1 : ℕ) + ofs μ u.1 (2 ^ μ - 1 - shiftD μ u.1) := by
        unfold phi; rw [hsp.2]
      refine PathAvoid.step _ _ _ hJu (Or.inr ⟨1, by rw [hstart]; exact hlv⟩) ?_
      exact tail_spine _ (by omega) (by omega) (by omega)
        (Or.inr (by unfold sidx; rw [ite_eq_left hsp.1]; exact hsp.2)) hpw'
    · apply direct 1
      have := lv_up μ u.1 (val u.2) hμ hx hsp
      rw [hpw, hv']
      exact this
  · -- cross edge clearing the bit
    have hv' : val w.2 + shiftD μ u.1 = val u.2 := hv
    have hxD : shiftD μ u.1 ≤ val u.2 := by omega
    by_cases hsp : (u.1 : ℕ) % 2 = 1 ∧ val u.2 = shiftD μ u.1
    · have hpw' : phi μ w = 2 * 2 ^ μ * (u.1 : ℕ) + 2 * 2 ^ μ := by
        rw [hpw]; unfold ofs; split_ifs <;> omega
      have hlv := lv_down_special μ u.1 hμ hsp.1
      have hstart : phi μ u = 2 * 2 ^ μ * (u.1 : ℕ) + ofs μ u.1 (shiftD μ u.1) := by
        unfold phi; rw [hsp.2]
      refine PathAvoid.step _ _ _ hJu (Or.inr ⟨2, by rw [hstart]; exact hlv⟩) ?_
      have hne : ¬ (u.1 : ℕ) % 2 = 0 := by omega
      exact tail_spine _ (by omega) (by omega) (by omega)
        (Or.inr (by unfold sidx; rw [ite_eq_right hne]; exact hsp.2)) hpw'
    · apply direct 2
      have := lv_down μ u.1 (val u.2) hμ hxm hxD hsp
      have hvw : val w.2 = val u.2 - shiftD μ u.1 := by omega
      rw [hpw, hvw]
      exact this

open Classical in
/-- **Main theorem.** In the computation graph of the three walks, with `n = (2μ + 1) · 2^(μ+1)` intervals, every set
`J` of intervals with `4|J| < 2^μ` leaves an interval `v < n`, `v ∉ J`, reached avoiding `J` from at least
`(2^μ − 4|J|)(μ + 1)` intervals. -/
theorem walk_no_small_segregator (μ : ℕ) (J : Finset ℕ) (hJ : 4 * J.card < 2 ^ μ) :
    ∃ v, v < (2 * μ + 1) * (2 * 2 ^ μ) ∧ v ∉ J ∧
      (2 ^ μ - 4 * J.card) * (μ + 1) ≤
        ((range ((2 * μ + 1) * (2 * 2 ^ μ))).filter (fun u => PathAvoid (CompEdge (walk μ)) J u v)).card := by
  let JB : Finset (V μ) := J.biUnion (charge μ)
  have hJB : JB.card ≤ 2 * J.card := by
    calc JB.card ≤ ∑ t ∈ J, (charge μ t).card := card_biUnion_le
      _ ≤ ∑ _t ∈ J, 2 := sum_le_sum (fun t _ => charge_card μ t)
      _ = 2 * J.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have h1 : ∀ v, phi μ v ∈ J → v ∈ JB := fun v hv => mem_biUnion.2 ⟨_, hv, mem_charge_phi μ v⟩
  have h2 : ∀ (v : V μ), ∀ t ∈ J, 2 * 2 ^ μ * (v.1 : ℕ) + 2 ^ μ ≤ t → t < 2 * 2 ^ μ * (v.1 : ℕ) + 2 * 2 ^ μ →
      (val v.2 = eidx μ v.1 ∨ val v.2 = sidx μ v.1) → v ∈ JB :=
    fun v t ht h1' h2' hv => mem_biUnion.2 ⟨t, ht, mem_charge_turn μ v t h1' h2' hv⟩
  have htrans : ∀ u v, Reach μ JB u v → PathAvoid (CompEdge (walk μ)) J (phi μ u) (phi μ v) := by
    intro u v h
    induction h with
    | refl x hx => exact PathAvoid.refl _ (fun h => hx (h1 x h))
    | step x y z hx hxy hyz ih =>
      exact (edge_transfer μ J JB h1 h2 hxy hx (reach_head hyz)).trans ih
  obtain ⟨v, hv, hcount⟩ := main μ JB (by omega)
  refine ⟨phi μ v, phi_lt μ v, fun h => hv (h1 v h), ?_⟩
  calc (2 ^ μ - 4 * J.card) * (μ + 1) ≤ (2 ^ μ - 2 * JB.card) * (μ + 1) :=
        Nat.mul_le_mul_right _ (by omega)
    _ ≤ (univ.filter (fun u => Reach μ JB u v)).card := hcount
    _ = ((univ.filter (fun u => Reach μ JB u v)).image (phi μ)).card :=
        (card_image_of_injective _ (phi_injective μ)).symm
    _ ≤ _ := by
        apply card_le_card
        intro p hp
        simp only [mem_image, mem_filter, mem_univ, true_and] at hp
        obtain ⟨u, hu, rfl⟩ := hp
        simp only [mem_filter, mem_range]
        exact ⟨phi_lt μ u, htrans u v hu⟩

open Classical in
/-- **Linear cones.** If `8|J| ≤ 2^μ`, some interval `v ∉ J` is reached, avoiding `J`, from at least an eighth of the
`n = (2μ + 1) · 2^(μ+1)` intervals. -/
theorem walk_eighth (μ : ℕ) (J : Finset ℕ) (hJ : 8 * J.card ≤ 2 ^ μ) :
    ∃ v, v < (2 * μ + 1) * (2 * 2 ^ μ) ∧ v ∉ J ∧
      (2 * μ + 1) * (2 * 2 ^ μ) ≤
        8 * ((range ((2 * μ + 1) * (2 * 2 ^ μ))).filter (fun u => PathAvoid (CompEdge (walk μ)) J u v)).card := by
  have hpos : 0 < 2 ^ μ := by positivity
  obtain ⟨v, hv, hvJ, hc⟩ := walk_no_small_segregator μ J (by omega)
  refine ⟨v, hv, hvJ, ?_⟩
  have h1 : 2 ^ μ ≤ 2 * (2 ^ μ - 4 * J.card) := by omega
  calc (2 * μ + 1) * (2 * 2 ^ μ) ≤ 4 * (μ + 1) * 2 ^ μ := by nlinarith
    _ ≤ 4 * (μ + 1) * (2 * (2 ^ μ - 4 * J.card)) := Nat.mul_le_mul_left _ h1
    _ = 8 * ((2 ^ μ - 4 * J.card) * (μ + 1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hc

/-! ### The walks move by at most one block per interval -/

theorem walk_step (μ : ℕ) (hμ : 1 ≤ μ) (k : Fin 3) (t : ℕ) : |walk μ k (t + 1) - walk μ k t| ≤ 1 := by
  set P := 2 * 2 ^ μ with hP
  have hm : 0 < 2 ^ μ := by positivity
  obtain ⟨s, r, hr, rfl⟩ : ∃ s r, r < P ∧ t = P * s + r :=
    ⟨t / P, t % P, Nat.mod_lt _ (by omega), (Nat.div_add_mod t P).symm⟩
  have hD1 := shiftD_pos μ s
  have hD2 := two_shiftD_le μ s hμ
  have hacc : accD μ (s + 1) = accD μ s + shiftD μ s := rfl
  rw [abs_le]
  by_cases hr1 : r + 1 < P
  · rw [show P * s + r + 1 = P * s + (r + 1) by ring]
    fin_cases k <;>
      simp only [walk, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
        Matrix.head_cons, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons]
    · rw [hP, walk0_at μ s _ (by omega), walk0_at μ s _ (by omega)]
      unfold eidx ofs; split_ifs <;> omega
    · rw [hP, walk1_at μ s _ (by omega), walk1_at μ s _ (by omega)]
      unfold eidx ofs tmove; split_ifs <;> omega
    · rw [hP, walk2_at μ s _ (by omega), walk2_at μ s _ (by omega)]
      unfold eidx ofs tmove; split_ifs <;> omega
  · have hrP : r = P - 1 := by omega
    rw [show P * s + r + 1 = P * (s + 1) + 0 by rw [mul_add, mul_one, add_zero]; omega]
    fin_cases k <;>
      simp only [walk, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
        Matrix.head_cons, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons]
    · rw [hP, walk0_at μ s _ (by omega), walk0_at μ (s + 1) _ (by omega)]
      unfold eidx ofs; split_ifs <;> omega
    · rw [hP, walk1_at μ s _ (by omega), walk1_at μ (s + 1) _ (by omega), hacc]
      unfold eidx ofs tmove; split_ifs <;> omega
    · rw [hP, walk2_at μ s _ (by omega), walk2_at μ (s + 1) _ (by omega), hacc]
      unfold eidx ofs tmove; split_ifs <;> omega

end ButterflySeg
