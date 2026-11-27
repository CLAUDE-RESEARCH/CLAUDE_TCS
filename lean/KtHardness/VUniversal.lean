import KtHardness.VSpecial

/-!
# `V_{g,κ,e}` is an efficient universal machine, and its behaviour on short time bounds
-/

namespace KtHardness

open P

/-- The machine `V_{g,κ,e}`. -/
def VM (g κ e : ℕ) : Machine := (V.vCmd g κ e).machine

/-- `v` accepts the input `y`: it halts with output `1`. -/
def Accepts (v : Cmd) (y : Str) : Prop := ∃ τ m, Exec v (initState y) τ m ∧ τ 1 = [true]

namespace V

open Mac

lemma VM_out {g κ e : ℕ} {q x : Str} {t : ℕ} :
    (VM g κ e).out q t x ↔
      ∃ τ m, Exec (vCmd g κ e) (st q [] [] [] [] [] [] [] [] [] []) τ m ∧ m ≤ t ∧ τ 1 = x := by
  show (∃ τ m, Exec (vCmd g κ e) (initState q) τ m ∧ m ≤ t ∧ τ 1 = x) ↔ _
  rw [initState_eq_st]

/-! ### The three modes -/

lemma pop0' (b : Bool) (r : Str) :
    Runs (.pop 0) (st (b :: r) [] [] [] [] [] [] [] [] [] []) 1
      (st r [] [] [] [] [] [] [] [] [] []) :=
  Runs.plain' (by decide) (by simp [Cmd.run]) (by decide)

lemma literal_runs (b : Bool) (y : Str) :
    Runs literal (st (b :: y) [] [] [] [] [] [] [] [] [] []) (8 * y.length + 3)
      (st [] y [] [] [] [] [] [] [] [] []) := by
  have h1 := pop0' b y
  have h2 := move_0_7 y [] [] [] [] [] [] [] [] [] []
  have h3 := move_7_1 (y.reverse ++ []) [] [] [] [] [] [] [] [] [] []
  have e : (y.reverse ++ []).reverse ++ [] = y := by simp
  rw [e] at h3
  refine Runs.mono (h1.seq (h2.seq h3)) ?_
  simp; omega

lemma univ_runs {κ e : ℕ} {b : Bool} {p x : Str} {t : ℕ} (h : U.out p t x) :
    Runs (univ κ e) (st (b :: p) [] [] [] [] [] [] [] [] [] [])
      (t + p.length + delayTime κ e x.length + 2)
      (st [] x [] [] [] [] [] [] [] [] []) := by
  obtain ⟨c, w, τ, m, hp, hex, hm, hx⟩ := h
  have h1 := pop0' b p
  have h2 : Runs .eval (st p [] [] [] [] [] [] [] [] [] []) (m + p.length + 1)
      (st [] x [] [] [] [] [] [] [] [] []) := by
    refine ⟨_, le_rfl, ?_⟩
    have h := Exec.eval (σ := st p [] [] [] [] [] [] [] [] [] []) (c := c) (w := w)
      (by simpa using hp) hex
    simpa [hx] using h
  exact Runs.mono (h1.seq (h2.seq (delay_runs κ e x))) (by omega)

/-- In universal mode, printing `x` takes more than `κ |x|^e` steps. -/
lemma univ_slow {κ e : ℕ} {b : Bool} {p : Str} {τ : State} {mm : ℕ}
    (h : Exec (univ κ e) (st (b :: p) [] [] [] [] [] [] [] [] [] []) τ mm) :
    κ * (τ 1).length ^ e < mm := by
  unfold univ at h
  cases h with
  | seq hp h =>
  obtain ⟨e1, -⟩ := runs_eq hp (pop0' b p)
  subst e1
  cases h with
  | seq he hd =>
  cases he with
  | eval h0 hx =>
  rw [st_u0, st_u1] at hd
  obtain ⟨h1, h2⟩ := delay_slow hd
  rw [h2]
  omega

/-! ### Universality -/

/-- **`V` is an efficient universal machine.** If `K_U^t(x) ≤ k` then `K_V^{t'}(x) ≤ k + 1` for
`t' = t + k + delayTime κ e |x| + 3`, a polynomial additive overhead. -/
theorem Kt_V_le_Kt_U (g κ e : ℕ) {t k : ℕ} {x : Str} (h : Kt U t x ≤ (k : ℕ∞)) :
    Kt (VM g κ e) (t + k + delayTime κ e x.length + 3) x ≤ ((k + 1 : ℕ) : ℕ∞) := by
  obtain ⟨p, hp, hlen⟩ := Kt_le_iff.mp h
  rw [Kt_le_iff]
  refine ⟨true :: p, ?_, by simp; omega⟩
  rw [VM_out]
  obtain ⟨m, hm, hex⟩ := univ_runs (κ := κ) (e := e) (b := true) hp
  refine ⟨_, m + 1, Exec.cond1 (l := p) (by simp) hex, by omega, rfl⟩

/-- Conversely `U` simulates `V` without time overhead. -/
theorem Kt_U_le_Kt_V (g κ e t : ℕ) (x : Str) :
    Kt U t x ≤ Kt (VM g κ e) t x + ((vCmd g κ e).enc.length : ℕ∞) :=
  Kt_U_le_machine (vCmd g κ e) t x

/-- Literal descriptions are available after `8 |x| + 6` steps. -/
theorem Kt_V_le_length (g κ e : ℕ) (x : Str) :
    Kt (VM g κ e) (8 * x.length + 6) x ≤ ((x.length + 2 : ℕ) : ℕ∞) := by
  rw [Kt_le_iff]
  refine ⟨false :: true :: x, ?_, by simp⟩
  rw [VM_out]
  obtain ⟨m0, hm0, h0⟩ := pop0' false (true :: x)
  obtain ⟨m, hm, hex⟩ := literal_runs true x
  refine ⟨_, _, Exec.cond0 (l := true :: x) (by simp)
    (Exec.seq h0 (Exec.cond1 (l := x) (by simp) hex)), by omega, rfl⟩

/-! ### Short time bounds -/

/-- The constant in the running time of the fast lane. -/
def cg (g : ℕ) : ℕ := 16 * g + 66

lemma fast_arith (g N P W mv m M Y : ℕ) (hW : W ≤ m) (hmv : mv ≤ M) (hm : m + M + 4 ≤ N)
    (hY : Y ≤ N + W) :
    3 + (17 * N + 10 * W + 60 + (mv + Y + 10 + (16 * g * P + 4 * P + 8 * N + 20)))
      ≤ 16 * g * N + 66 * N + (16 * g * P + 66 * P) := by
  have h := Nat.zero_le (16 * g * N)
  omega

/-- If `w` is an accepted witness, the fast lane prints the instance in time `cg g * |x|`. -/
lemma fast_lane (g κ e : ℕ) {v : Cmd} {z w : Str} {m M mv : ℕ} {τv : State} (hw : w.length ≤ m)
    (hmv : mv ≤ M) (hv : Exec v (initState (E z ++ w)) τv mv) (hacc : τv 1 = [true]) :
    (VM g κ e).out (false :: false :: (preStr m M v.enc z ++ w))
      (cg g * (outStr g (preStr m M v.enc z)).length) (outStr g (preStr m M v.enc z)) := by
  obtain ⟨h1, -⟩ := eval_s8 g m M v.enc z w (c := v) (w0 := E z ++ w) rfl hv
  obtain ⟨τ, hτ, hrun⟩ := h1 hacc
  obtain ⟨m1, hm1, h1⟩ := special_runs g false m M v.enc z w hw hrun
  obtain ⟨m0, hm0, h0⟩ := pop0' false (false :: (preStr m M v.enc z ++ w))
  rw [VM_out]
  refine ⟨τ, _, Exec.cond0 (l := false :: (preStr m M v.enc z ++ w)) (by simp)
    (Exec.seq h0 (Exec.cond0 (l := preStr m M v.enc z ++ w) (by simp) h1)), ?_, hτ⟩
  have hN := preStr_length m M v.enc z
  have hY : (v.enc ++ (E z ++ w)).length ≤ (preStr m M v.enc z).length + w.length := by
    rw [hN]; simp; omega
  have harith := fast_arith g (preStr m M v.enc z).length ((preStr m M v.enc z).length ^ g) w.length
    mv m M (v.enc ++ (E z ++ w)).length hw hmv (by omega) hY
  rw [outStr_length]
  have e1 : cg g * ((preStr m M v.enc z).length + (preStr m M v.enc z).length ^ g)
      = 16 * g * (preStr m M v.enc z).length + 66 * (preStr m M v.enc z).length +
        (16 * g * (preStr m M v.enc z).length ^ g + 66 * (preStr m M v.enc z).length ^ g) := by
    unfold cg; ring
  rw [e1]
  refine le_trans ?_ harith
  unfold parseTime acceptTime at hm1
  omega

/-- Conversely, within `κ |x|^e` steps the instance can only be printed literally, or by a program
that contains an accepted witness. -/
lemma fast_lane_inv (g κ e : ℕ) {v : Cmd} {z q : Str} {m M t : ℕ}
    (ht : t ≤ κ * (outStr g (preStr m M v.enc z)).length ^ e)
    (hout : (VM g κ e).out q t (outStr g (preStr m M v.enc z))) :
    q.length = (outStr g (preStr m M v.enc z)).length + 2 ∨
      ∃ w, w.length ≤ m ∧ Accepts v (E z ++ w) := by
  set x := outStr g (preStr m M v.enc z) with hx
  have hxne : x ≠ [] := by
    intro h
    have h1 := congrArg List.length h
    rw [hx, outStr_length, preStr_length, List.length_nil] at h1
    omega
  rw [VM_out] at hout
  obtain ⟨τ, mm, hex, hmm, hτ⟩ := hout
  unfold vCmd at hex
  cases hex with
  | condE h0 h =>
    exfalso
    cases h
    simp at hτ
    exact hxne hτ
  | cond1 h0 h =>
    exfalso
    simp only [st_0] at h0
    subst h0
    have := univ_slow h
    rw [hτ] at this
    omega
  | cond0 h0 h =>
    simp only [st_0] at h0
    subst h0
    rename_i l
    cases h with
    | seq hp h =>
    obtain ⟨e1, -⟩ := runs_eq hp (pop0' false l)
    subst e1
    cases h with
    | condE h1 h =>
      exfalso
      cases h
      simp at hτ
      exact hxne hτ
    | cond1 h1 h =>
      simp only [st_0] at h1
      subst h1
      rename_i y
      obtain ⟨e1, -⟩ := runs_eq h (literal_runs true y)
      subst e1
      simp only [st_1] at hτ
      subst hτ
      left
      simp
    | cond0 h1 h =>
      simp only [st_0] at h1
      subst h1
      rename_i r
      right
      obtain ⟨m', M', y1, y2, w, hr, hw, c, w0, τv, mv, hdec, hv⟩ := special_inv g false r h
      subst hr
      obtain ⟨hA, hR⟩ := eval_s8 g m' M' y1 y2 w hdec hv
      by_cases hacc : τv 1 = [true]
      · obtain ⟨τ', hτ', hrun⟩ := hA hacc
        obtain ⟨e1, -⟩ := runs_eq h (special_runs g false m' M' y1 y2 w hw hrun)
        subst e1
        rw [hτ] at hτ'
        have hpre := outStr_inj hτ'
        obtain ⟨e1, e1', e2, e3⟩ := preStr_inj hpre
        subst e1; subst e1'; subst e2; subst e3
        obtain ⟨e4, e5⟩ := Cmd.enc_inj hdec
        subst e4; subst e5
        exact ⟨w, hw, τv, mv, hv, hacc⟩
      · exfalso
        obtain ⟨τ', hτ', T, hrun⟩ := hR hacc
        obtain ⟨e1, -⟩ := runs_eq h (special_runs g false m' M' y1 y2 w hw hrun)
        subst e1
        rw [hτ] at hτ'
        exact hxne hτ'

/-- **Core of the reduction, yes-case.** -/
theorem core_yes (g κ e : ℕ) {v : Cmd} {z : Str} {m M t : ℕ}
    (hv : ∀ w : Str, w.length ≤ m → ∃ τ, Runs v (initState (E z ++ w)) M τ)
    (ht : cg g * (outStr g (preStr m M v.enc z)).length ≤ t)
    (hz : ∃ w, w.length ≤ m ∧ Accepts v (E z ++ w)) :
    Kt (VM g κ e) t (outStr g (preStr m M v.enc z)) ≤
      ((2 + (preStr m M v.enc z).length + m : ℕ) : ℕ∞) := by
  obtain ⟨w, hw, τ, m', hex, hacc⟩ := hz
  obtain ⟨τ', m1, hm1, hex'⟩ := hv w hw
  obtain ⟨e1, e2⟩ := hex.det hex'
  subst e1; subst e2
  rw [Kt_le_iff]
  exact ⟨_, (VM g κ e).mono (fast_lane g κ e hw hm1 hex hacc) ht, by simp; omega⟩

/-- **Core of the reduction, no-case**: the complexity is the maximum possible value. -/
theorem core_no (g κ e : ℕ) {v : Cmd} {z : Str} {m M t : ℕ}
    (ht1 : cg g * (outStr g (preStr m M v.enc z)).length ≤ t)
    (ht2 : t ≤ κ * (outStr g (preStr m M v.enc z)).length ^ e)
    (hz : ¬ ∃ w, w.length ≤ m ∧ Accepts v (E z ++ w)) :
    Kt (VM g κ e) t (outStr g (preStr m M v.enc z)) =
      (((outStr g (preStr m M v.enc z)).length + 2 : ℕ) : ℕ∞) := by
  apply le_antisymm
  · refine (Kt_mono_time ?_ _).trans (Kt_V_le_length g κ e _)
    refine le_trans ?_ ht1
    have h1 : 1 ≤ (outStr g (preStr m M v.enc z)).length := by
      rw [outStr_length, preStr_length]; omega
    have h2 : 66 * (outStr g (preStr m M v.enc z)).length ≤
        cg g * (outStr g (preStr m M v.enc z)).length :=
      Nat.mul_le_mul_right _ (by unfold cg; omega)
    omega
  · refine le_iInf ?_
    rintro ⟨q, hq⟩
    rcases fast_lane_inv g κ e ht2 hq with h | h
    · simp [h]
    · exact absurd h hz

end V

end KtHardness
