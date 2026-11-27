import KtHardness.Trivial

/-!
# NP-hardness of additive approximation, for all time bounds simultaneously

`vB g κ₁ κ₂` is a command with three modes:
* `0 p`            : run the universal machine on `p`, output `0 y`, after a delay `≥ κ₁ |y|`;
* `1 1 1^{4j} 0 p` : run it on `p`; if `j^g ≥ |y|`, output `1 y`, after a delay `≥ κ₂ |y|`;
* `1 0 E(w) p`     : run it on `p`; if the output is `y = 1^m 0 1^M 0 E(y₁) E(y₂) …`, `|w| ≤ m`, and
  the universal machine outputs `1` on `y₁ ++ E(y₂) ++ w`, then output `1 y`.

So describing `1 y` costs about `4 |y|^{1/g}` more bits than describing `0 y`, unless a witness is
available; and the delays are such that this holds for every time bound.
-/

namespace KtHardness

open P

namespace VB

open Mac

/-! ### The program -/

def need1 : Cmd := .cond 0 V.diverge V.diverge (.pop 0)

def padBody : Cmd :=
  .cond 0 V.diverge (.seq (.pop 0) (.pop 6))
    (.seq (.pop 0) (.seq need1 (.seq need1 (.seq need1 (.push 9 true)))))

def padParse : Cmd := .seq (.push 6 true) (.loop 6 padBody)

def cmpBody : Cmd := .seq (.cond 5 V.diverge V.diverge (.pop 5)) (move 1 8)

def padCheck (g : ℕ) : Cmd :=
  .seq (.loop 9 (move 9 4)) (.seq (.push 5 true) (.seq (powN g) (.seq (.loop 4 (.pop 4))
    (.seq (.loop 1 cmpBody) (.seq (.loop 5 (.pop 5)) (.loop 8 (move 8 1)))))))

def wBody : Cmd :=
  .cond 0 V.diverge (.seq (.pop 0) (.pop 6))
    (.seq (.pop 0)
      (.cond 0 V.diverge (.seq (.pop 0) (.push 9 false)) (.seq (.pop 0) (.push 9 true))))

def wParse : Cmd := .seq (.push 6 true) (.loop 6 wBody)

def body5' : Cmd := .seq (.cond 8 V.diverge V.diverge (.pop 8)) (move 10 5)

def fin : Cmd :=
  .cond 1 V.diverge V.diverge
    (.seq (.pop 1) (.cond 1 (.seq (.loop 2 (move 2 1)) (.push 1 true)) V.diverge V.diverge))

/-- Second part of the witness mode (after the first interpretation step). -/
def modeW2 : Cmd :=
  .seq (.loop 1 (move 1 7)) (.seq (.loop 7 (move 7 0)) (.seq V.s2 (.seq V.s2b (.seq V.s3 (.seq V.s4
    (.seq (.loop 0 (move 0 2)) (.seq (.loop 10 body5') (.seq V.s5c (.seq V.s6a (.seq V.s6b
      (.seq .eval fin)))))))))))

/-- Witness mode. -/
def modeW : Cmd :=
  .seq (.pop 0) (.seq wParse (.seq (.loop 9 (move 9 10)) (.seq .eval modeW2)))

/-- Padding mode. -/
def modeP (g κ₂ : ℕ) : Cmd :=
  .seq (.pop 0) (.seq padParse (.seq .eval (.seq (padCheck g) (.seq (V.delay κ₂ 1) (.push 1 true)))))

/-- Plain mode. -/
def mode0 (κ₁ : ℕ) : Cmd := .seq (.pop 0) (.seq .eval (.seq (V.delay κ₁ 1) (.push 1 false)))

/-- The machine. -/
def vB (g κ₁ κ₂ : ℕ) : Cmd :=
  .cond 0 .skip (mode0 κ₁) (.seq (.pop 0) (.cond 0 .skip modeW (modeP g κ₂)))

/-! ### Interpretation step -/

lemma eval_runs {p y : Str} {t : ℕ} (h : U.out p t y) (a2 a3 a4 a5 a6 a7 a8 a9 a10 : Str) :
    Runs .eval (st p [] a2 a3 a4 a5 a6 a7 a8 a9 a10) (t + p.length + 1)
      (st [] y a2 a3 a4 a5 a6 a7 a8 a9 a10) := by
  obtain ⟨c, w, τ, m, hp, hex, hm, hx⟩ := h
  have h := Exec.eval (σ := st p [] a2 a3 a4 a5 a6 a7 a8 a9 a10) (c := c) (w := w)
    (by simpa using hp) hex
  refine ⟨_, ?_, by simpa [hx] using h⟩
  omega

/-- Inversion of the interpretation step: the running time is at least `t + |p|`, where `t` is the
running time of `p`. -/
lemma eval_inv {p a2 a3 a4 a5 a6 a7 a8 a9 a10 : Str} {τ : State} {m : ℕ}
    (h : Exec .eval (st p [] a2 a3 a4 a5 a6 a7 a8 a9 a10) τ m) :
    ∃ y t, U.out p t y ∧ m = t + p.length + 1 ∧ τ = st [] y a2 a3 a4 a5 a6 a7 a8 a9 a10 := by
  cases h with
  | @eval _ τ' w c m' h0 hx =>
    rw [st_0] at h0
    refine ⟨τ' 1, m', ⟨c, w, τ', m', h0, hx, le_rfl, rfl⟩, rfl, ?_⟩
    simp

/-! ### Plain mode -/

/-- Upper bound for the running time of the plain mode, beyond `t + |p|`. -/
def time0 (κ₁ l : ℕ) : ℕ := (κ₁ + 30) * l + 40

lemma delay1_le (κ l : ℕ) : V.delayTime κ 1 l + 14 ≤ time0 κ l := by
  unfold V.delayTime time0
  rw [pow_one, pow_one]
  ring_nf
  omega

lemma mode0_runs {κ₁ : ℕ} {b : Bool} {p y : Str} {t : ℕ} (h : U.out p t y) :
    Runs (mode0 κ₁) (st (b :: p) [] [] [] [] [] [] [] [] [] [])
      (t + p.length + (time0 κ₁ y.length - 10)) (st [] (false :: y) [] [] [] [] [] [] [] [] []) := by
  have h1 := V.pop0' b p
  have h2 := eval_runs h [] [] [] [] [] [] [] [] []
  have h3 := V.delay_runs κ₁ 1 y
  have h4 : Runs (.push 1 false) (st [] y [] [] [] [] [] [] [] [] []) 1
      (st [] (false :: y) [] [] [] [] [] [] [] [] []) :=
    Runs.plain' (by decide) (by simp [Cmd.run]) (by decide)
  have := delay1_le κ₁ y.length
  exact Runs.mono (h1.seq (h2.seq (h3.seq h4))) (by omega)

lemma mode0_inv {κ₁ : ℕ} {b : Bool} {p : Str} {τ : State} {mm : ℕ}
    (h : Exec (mode0 κ₁) (st (b :: p) [] [] [] [] [] [] [] [] [] []) τ mm) :
    ∃ y t, U.out p t y ∧ τ 1 = false :: y ∧ t + p.length + κ₁ * y.length + 3 ≤ mm := by
  unfold mode0 at h
  cases h with
  | seq hp h =>
  obtain ⟨e, -⟩ := runs_eq hp (V.pop0' b p)
  subst e
  have hp1 := exec_pos hp
  cases h with
  | seq he h =>
  obtain ⟨y, t, hout, hm, e⟩ := eval_inv he
  subst e
  cases h with
  | seq hd hpush =>
  obtain ⟨h1, -⟩ := V.delay_slow hd
  obtain ⟨e, -⟩ := runs_eq hd (V.delay_runs κ₁ 1 y)
  subst e
  have hpush' : Runs (.push 1 false) (st [] y [] [] [] [] [] [] [] [] []) 1
      (st [] (false :: y) [] [] [] [] [] [] [] [] []) :=
    Runs.plain' (by decide) (by simp [Cmd.run]) (by decide)
  obtain ⟨e, -⟩ := runs_eq hpush hpush'
  subst e
  have hp2 := exec_pos hpush
  rw [pow_one] at h1
  exact ⟨y, t, hout, rfl, by omega⟩

/-! ### Padding mode -/

lemma need1_runs (r a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Str) :
    Runs need1 (st (true :: r) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10) 2
      (st r a1 a2 a3 a4 a5 a6 a7 a8 a9 a10) :=
  Runs.cond1 (by simp; rfl) (Runs.plain' (by decide) (by simp [Cmd.run]) (by decide))

lemma need1_inv {r a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Str} {τ : State} {m : ℕ}
    (h : Exec need1 (st r a1 a2 a3 a4 a5 a6 a7 a8 a9 a10) τ m) :
    ∃ r', r = true :: r' ∧ τ = st r' a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 := by
  rcases r with _ | ⟨b, r⟩
  · exfalso
    unfold need1 at h
    cases h with
    | condE _ hd => exact V.not_exec_diverge hd
    | cond0 hr _ => simp at hr
    | cond1 hr _ => simp at hr
  · cases b with
    | false =>
      exfalso
      unfold need1 at h
      cases h with
      | condE hr _ => simp at hr
      | cond0 _ hd => exact V.not_exec_diverge hd
      | cond1 hr _ => simp at hr
    | true =>
      exact ⟨r, rfl, (runs_eq h (need1_runs r a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)).1⟩

lemma padBody_four (r a1 a2 a3 a4 a5 a7 a8 a10 : Str) (j : ℕ) :
    Runs padBody (st (true :: true :: true :: true :: r) a1 a2 a3 a4 a5 [true] a7 a8 (rep j) a10) 9
      (st r a1 a2 a3 a4 a5 [true] a7 a8 (rep (j + 1)) a10) := by
  have h1 : Runs (.pop 0)
      (st (true :: true :: true :: true :: r) a1 a2 a3 a4 a5 [true] a7 a8 (rep j) a10) 1
      (st (true :: true :: true :: r) a1 a2 a3 a4 a5 [true] a7 a8 (rep j) a10) :=
    Runs.plain' (by decide) (by simp [Cmd.run]) (by decide)
  have h2 := need1_runs (true :: true :: r) a1 a2 a3 a4 a5 [true] a7 a8 (rep j) a10
  have h3 := need1_runs (true :: r) a1 a2 a3 a4 a5 [true] a7 a8 (rep j) a10
  have h4 := need1_runs r a1 a2 a3 a4 a5 [true] a7 a8 (rep j) a10
  have h5 : Runs (.push 9 true) (st r a1 a2 a3 a4 a5 [true] a7 a8 (rep j) a10) 1
      (st r a1 a2 a3 a4 a5 [true] a7 a8 (rep (j + 1)) a10) :=
    Runs.plain' (by decide) (by simp [Cmd.run, rep, List.replicate_succ]) (by decide)
  exact Runs.mono (Runs.cond1 (by simp; rfl) (h1.seq (h2.seq (h3.seq (h4.seq h5))))) (by omega)

lemma padBody_stop (r a1 a2 a3 a4 a5 a7 a8 a9 a10 : Str) :
    Runs padBody (st (false :: r) a1 a2 a3 a4 a5 [true] a7 a8 a9 a10) 3
      (st r a1 a2 a3 a4 a5 [] a7 a8 a9 a10) :=
  Runs.cond0 (by simp; rfl) (Runs.plain' (by decide) (by simp [Cmd.run]) (by decide))

lemma unary_four (j : ℕ) : unary (4 * (j + 1)) = true :: true :: true :: true :: unary (4 * j) := by
  have e : 4 * (j + 1) = 4 * j + 4 := by ring
  rw [e]; simp [unary, List.replicate_succ]

lemma pad_loop (j i : ℕ) (r a1 a2 a3 a4 a5 a7 a8 a10 : Str) :
    Runs (.loop 6 padBody)
      (st (unary (4 * j) ++ r) a1 a2 a3 a4 a5 [true] a7 a8 (rep i) a10) (10 * j + 5)
      (st r a1 a2 a3 a4 a5 [] a7 a8 (rep (i + j)) a10) := by
  induction j generalizing i with
  | zero =>
    have h := padBody_stop r a1 a2 a3 a4 a5 a7 a8 (rep i) a10
    exact Runs.mono (Runs.loopS (by simp) (by simpa [unary] using h) (Runs.loopE (by simp)))
      (by omega)
  | succ j ih =>
    have h1 := padBody_four (unary (4 * j) ++ r) a1 a2 a3 a4 a5 a7 a8 a10 i
    have h2 := ih (i + 1)
    have e : i + 1 + j = i + (j + 1) := by omega
    rw [e] at h2
    rw [unary_four]
    exact Runs.mono (Runs.loopS (by simp) h1 h2) (by omega)

lemma pad_loop_inv : ∀ (n : ℕ) (r a1 a2 a3 a4 a5 a7 a8 a10 : Str) (i : ℕ) {τ : State} {mm : ℕ},
    r.length ≤ n →
    Exec (.loop 6 padBody) (st r a1 a2 a3 a4 a5 [true] a7 a8 (rep i) a10) τ mm →
    ∃ j r', r = unary (4 * j) ++ r'
  | n, [], a1, a2, a3, a4, a5, a7, a8, a10, i, τ, mm, _, h => by
    exfalso
    cases h with
    | loopE h6 => simp at h6
    | loopS _ hb _ =>
      unfold padBody at hb
      cases hb with
      | condE _ hd => exact V.not_exec_diverge hd
      | cond0 hr _ => simp at hr
      | cond1 hr _ => simp at hr
  | n, false :: r, a1, a2, a3, a4, a5, a7, a8, a10, i, τ, mm, _, h => ⟨0, r, by simp [unary]⟩
  | 0, true :: r, a1, a2, a3, a4, a5, a7, a8, a10, i, τ, mm, hn, h => by simp at hn
  | n + 1, true :: r, a1, a2, a3, a4, a5, a7, a8, a10, i, τ, mm, hn, h => by
    cases h with
    | loopE h6 => simp at h6
    | loopS _ hb hl =>
      -- the body must consume four ones
      obtain ⟨r4, hr4⟩ : ∃ r4, r = true :: true :: true :: r4 := by
        have hb' := hb
        unfold padBody at hb'
        cases hb' with
        | condE hr _ => simp at hr
        | cond0 hr _ => simp at hr
        | cond1 hr hc =>
          cases hc with
          | seq h1 hc =>
            have h1' : Runs (.pop 0) (st (true :: r) a1 a2 a3 a4 a5 [true] a7 a8 (rep i) a10) 1
                (st r a1 a2 a3 a4 a5 [true] a7 a8 (rep i) a10) :=
              Runs.plain' (by decide) (by simp [Cmd.run]) (by decide)
            obtain ⟨e, -⟩ := runs_eq h1 h1'
            subst e
            cases hc with
            | seq h2 hc =>
              obtain ⟨r2, e2, e2'⟩ := need1_inv h2
              subst e2; subst e2'
              cases hc with
              | seq h3 hc =>
                obtain ⟨r3, e3, e3'⟩ := need1_inv h3
                subst e3; subst e3'
                cases hc with
                | seq h4 hc =>
                  obtain ⟨r4, e4, e4'⟩ := need1_inv h4
                  subst e4
                  exact ⟨r4, rfl⟩
      subst hr4
      obtain ⟨e, -⟩ := runs_eq hb (padBody_four r4 a1 a2 a3 a4 a5 a7 a8 a10 i)
      subst e
      obtain ⟨j, r', e⟩ := pad_loop_inv n r4 a1 a2 a3 a4 a5 a7 a8 a10 (i + 1)
        (by simp at hn; omega) hl
      exact ⟨j + 1, r', by rw [unary_four, e]; simp⟩

lemma padParse_runs (j : ℕ) (r : Str) :
    Runs padParse (st (unary (4 * j) ++ r) [] [] [] [] [] [] [] [] [] []) (10 * j + 6)
      (st r [] [] [] [] [] [] [] [] (rep j) []) := by
  have h1 := V.pushFlag (unary (4 * j) ++ r) [] [] [] [] [] [] [] [] []
  have h2 := pad_loop j 0 r [] [] [] [] [] [] [] []
  rw [Nat.zero_add] at h2
  exact Runs.mono (h1.seq h2) (by omega)

lemma padParse_inv {r : Str} {τ : State} {mm : ℕ}
    (h : Exec padParse (st r [] [] [] [] [] [] [] [] [] []) τ mm) :
    ∃ j r', r = unary (4 * j) ++ r' ∧ τ = st r' [] [] [] [] [] [] [] [] (rep j) [] := by
  have h' := h
  unfold padParse at h'
  cases h' with
  | seq hpush hloop =>
    obtain ⟨e, -⟩ := runs_eq hpush (V.pushFlag r [] [] [] [] [] [] [] [] [])
    subst e
    obtain ⟨j, r', e⟩ := pad_loop_inv r.length r [] [] [] [] [] [] [] [] 0 le_rfl hloop
    subst e
    exact ⟨j, r', rfl, (runs_eq h (padParse_runs j r')).1⟩

lemma cmp_loop (y a0 a2 a3 a4 a6 a7 a8 a9 a10 : Str) (J : ℕ) (hJ : y.length ≤ J) :
    Runs (.loop 1 cmpBody) (st a0 y a2 a3 a4 (rep J) a6 a7 a8 a9 a10) (6 * y.length + 1)
      (st a0 [] a2 a3 a4 (rep (J - y.length)) a6 a7 (y.reverse ++ a8) a9 a10) := by
  induction y generalizing a8 J with
  | nil => exact Runs.loopE (by simp)
  | cons b y ih =>
    obtain ⟨J, rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by simp at hJ; omega⟩
    have h1 : Runs (.cond 5 V.diverge V.diverge (.pop 5))
        (st a0 (b :: y) a2 a3 a4 (rep (J + 1)) a6 a7 a8 a9 a10) 2
        (st a0 (b :: y) a2 a3 a4 (rep J) a6 a7 a8 a9 a10) :=
      Runs.cond1 (l := rep J) (by simp [rep, List.replicate_succ])
        (Runs.plain' (by decide) (by simp [Cmd.run, rep, List.replicate_succ]) (by decide))
    have h2 : Runs (move 1 8) (st a0 (b :: y) a2 a3 a4 (rep J) a6 a7 a8 a9 a10) 3
        (st a0 y a2 a3 a4 (rep J) a6 a7 (b :: a8) a9 a10) := by
      refine Runs.plain' (by decide) ?_ (by decide)
      cases b <;> simp [move, Cmd.run]
    have h3 := ih (b :: a8) J (by simpa using hJ)
    have e1 : J - y.length = J + 1 - (b :: y).length := by simp
    have e2 : y.reverse ++ b :: a8 = (b :: y).reverse ++ a8 := by simp
    rw [e1, e2] at h3
    exact Runs.mono (Runs.loopS (by simp) (h1.seq h2) h3) (by simp; omega)

lemma cmp_loop_inv (y a0 a2 a3 a4 a6 a7 a8 a9 a10 : Str) (J : ℕ) {τ : State} {mm : ℕ}
    (h : Exec (.loop 1 cmpBody) (st a0 y a2 a3 a4 (rep J) a6 a7 a8 a9 a10) τ mm) :
    y.length ≤ J := by
  induction y generalizing a8 J mm with
  | nil => simp
  | cons b y ih =>
    cases h with
    | loopE h0 => simp at h0
    | loopS _ hb hl =>
      cases J with
      | zero =>
        exfalso
        unfold cmpBody at hb
        cases hb with
        | seq hc _ =>
          cases hc with
          | condE _ hd => exact V.not_exec_diverge hd
          | cond0 hr _ => simp at hr
          | cond1 hr _ => simp at hr
      | succ J =>
        have h1 : Runs (.cond 5 V.diverge V.diverge (.pop 5))
            (st a0 (b :: y) a2 a3 a4 (rep (J + 1)) a6 a7 a8 a9 a10) 2
            (st a0 (b :: y) a2 a3 a4 (rep J) a6 a7 a8 a9 a10) :=
          Runs.cond1 (l := rep J) (by simp [rep, List.replicate_succ])
            (Runs.plain' (by decide) (by simp [Cmd.run, rep, List.replicate_succ]) (by decide))
        have h2 : Runs (move 1 8) (st a0 (b :: y) a2 a3 a4 (rep J) a6 a7 a8 a9 a10) 3
            (st a0 y a2 a3 a4 (rep J) a6 a7 (b :: a8) a9 a10) := by
          refine Runs.plain' (by decide) ?_ (by decide)
          cases b <;> simp [move, Cmd.run]
        obtain ⟨e, -⟩ := runs_eq hb (h1.seq h2)
        subst e
        have := ih (b :: a8) J hl
        simp; omega

/-- Upper bound for the duration of the padding check. -/
def padTime (g j l : ℕ) : ℕ := 16 * g * (j + 1) ^ g + 2 * j ^ g + 10 * j + 10 * l + 20

lemma padCheck_pre (g j : ℕ) (y : Str) :
    Runs (.seq (.loop 9 (move 9 4)) (.seq (.push 5 true) (.seq (powN g) (.loop 4 (.pop 4)))))
      (st [] y [] [] [] [] [] [] [] (rep j) []) (16 * g * (j + 1) ^ g + 6 * j + 4)
      (st [] y [] [] [] (rep (j ^ g)) [] [] [] [] []) := by
  have h1 : Runs (.loop 9 (move 9 4)) (st [] y [] [] [] [] [] [] [] (rep j) []) (4 * j + 1)
      (st [] y [] [] (rep j) [] [] [] [] [] []) := by
    have h := moveLoop_runs (by decide : (9 : ℕ) ≠ 4) (rep j)
      (st [] y [] [] [] [] [] [] [] (rep j) []) rfl
    simpa [rep] using h
  have h2 : Runs (.push 5 true) (st [] y [] [] (rep j) [] [] [] [] [] []) 1
      (st [] y [] [] (rep j) (rep 1) [] [] [] [] []) :=
    Runs.plain' (by decide) (by simp [Cmd.run, rep]) (by decide)
  have h3 := powN_runs_one g j (j + 1) (by omega) (by omega) [] y [] [] [] [] []
  have h4 := V.clear_4 (rep j) [] y [] [] (rep (j ^ g)) [] [] [] [] []
  rw [List.length_replicate] at h4
  exact Runs.mono (h1.seq (h2.seq (h3.seq h4))) (by omega)

lemma padCheck_runs (g j : ℕ) (y : Str) (hj : y.length ≤ j ^ g) :
    Runs (padCheck g) (st [] y [] [] [] [] [] [] [] (rep j) []) (padTime g j y.length)
      (st [] y [] [] [] [] [] [] [] [] []) := by
  have h1 : Runs (.loop 9 (move 9 4)) (st [] y [] [] [] [] [] [] [] (rep j) []) (4 * j + 1)
      (st [] y [] [] (rep j) [] [] [] [] [] []) := by
    have h := moveLoop_runs (by decide : (9 : ℕ) ≠ 4) (rep j)
      (st [] y [] [] [] [] [] [] [] (rep j) []) rfl
    simpa [rep] using h
  have h2 : Runs (.push 5 true) (st [] y [] [] (rep j) [] [] [] [] [] []) 1
      (st [] y [] [] (rep j) (rep 1) [] [] [] [] []) :=
    Runs.plain' (by decide) (by simp [Cmd.run, rep]) (by decide)
  have h3 := powN_runs_one g j (j + 1) (by omega) (by omega) [] y [] [] [] [] []
  have h4 := V.clear_4 (rep j) [] y [] [] (rep (j ^ g)) [] [] [] [] []
  rw [List.length_replicate] at h4
  have h5 := cmp_loop y [] [] [] [] [] [] [] [] [] (j ^ g) hj
  rw [List.append_nil] at h5
  have h6 := V.clear_5 (rep (j ^ g - y.length)) [] [] [] [] [] [] [] y.reverse [] []
  rw [List.length_replicate] at h6
  have h7 := V.move_8_1 y.reverse [] [] [] [] [] [] [] [] [] []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h7
  refine Runs.mono (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq h7)))))) ?_
  unfold padTime
  omega

lemma padCheck_inv (g j : ℕ) (y : Str) {τ : State} {mm : ℕ}
    (h : Exec (padCheck g) (st [] y [] [] [] [] [] [] [] (rep j) []) τ mm) :
    y.length ≤ j ^ g := by
  unfold padCheck at h
  cases h with
  | seq h1 h =>
  have h1' : Runs (.loop 9 (move 9 4)) (st [] y [] [] [] [] [] [] [] (rep j) []) (4 * j + 1)
      (st [] y [] [] (rep j) [] [] [] [] [] []) := by
    have h := moveLoop_runs (by decide : (9 : ℕ) ≠ 4) (rep j)
      (st [] y [] [] [] [] [] [] [] (rep j) []) rfl
    simpa [rep] using h
  obtain ⟨e, -⟩ := runs_eq h1 h1'
  subst e
  cases h with
  | seq h2 h =>
  have h2' : Runs (.push 5 true) (st [] y [] [] (rep j) [] [] [] [] [] []) 1
      (st [] y [] [] (rep j) (rep 1) [] [] [] [] []) :=
    Runs.plain' (by decide) (by simp [Cmd.run, rep]) (by decide)
  obtain ⟨e, -⟩ := runs_eq h2 h2'
  subst e
  cases h with
  | seq h3 h =>
  obtain ⟨e, -⟩ := runs_eq h3 (powN_runs_one g j (j + 1) (by omega) (by omega) [] y [] [] [] [] [])
  subst e
  cases h with
  | seq h4 h =>
  obtain ⟨e, -⟩ := runs_eq h4 (V.clear_4 (rep j) [] y [] [] (rep (j ^ g)) [] [] [] [] [])
  subst e
  cases h with
  | seq h5 h =>
  exact cmp_loop_inv y [] [] [] [] [] [] [] [] [] (j ^ g) h5

lemma modeP_runs {g κ₂ : ℕ} {b : Bool} {j : ℕ} {p y : Str} {t : ℕ} (h : U.out p t y)
    (hj : y.length ≤ j ^ g) :
    Runs (modeP g κ₂) (st (b :: (unary (4 * j) ++ p)) [] [] [] [] [] [] [] [] [] [])
      (t + p.length + (10 * j + padTime g j y.length + time0 κ₂ y.length))
      (st [] (true :: y) [] [] [] [] [] [] [] [] []) := by
  have h1 := V.pop0' b (unary (4 * j) ++ p)
  have h2 := padParse_runs j p
  have h3 := eval_runs h [] [] [] [] [] [] [] (rep j) []
  have h4 := padCheck_runs g j y hj
  have h5 := V.delay_runs κ₂ 1 y
  have h6 : Runs (.push 1 true) (st [] y [] [] [] [] [] [] [] [] []) 1
      (st [] (true :: y) [] [] [] [] [] [] [] [] []) :=
    Runs.plain' (by decide) (by simp [Cmd.run]) (by decide)
  have := delay1_le κ₂ y.length
  exact Runs.mono (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq h6))))) (by omega)

lemma modeP_inv {g κ₂ : ℕ} {b : Bool} {r : Str} {τ : State} {mm : ℕ}
    (h : Exec (modeP g κ₂) (st (b :: r) [] [] [] [] [] [] [] [] [] []) τ mm) :
    ∃ j p y t, r = unary (4 * j) ++ p ∧ U.out p t y ∧ y.length ≤ j ^ g ∧ τ 1 = true :: y ∧
      t + p.length + κ₂ * y.length + 3 ≤ mm := by
  unfold modeP at h
  cases h with
  | seq hp h =>
  obtain ⟨e, -⟩ := runs_eq hp (V.pop0' b r)
  subst e
  have hp1 := exec_pos hp
  cases h with
  | seq hpp h =>
  obtain ⟨j, p, hr, e⟩ := padParse_inv hpp
  subst e
  cases h with
  | seq he h =>
  obtain ⟨y, t, hout, hm, e⟩ := eval_inv he
  subst e
  cases h with
  | seq hc h =>
  have hj := padCheck_inv g j y hc
  obtain ⟨e, -⟩ := runs_eq hc (padCheck_runs g j y hj)
  subst e
  cases h with
  | seq hd hpush =>
  obtain ⟨h1, -⟩ := V.delay_slow hd
  obtain ⟨e, -⟩ := runs_eq hd (V.delay_runs κ₂ 1 y)
  subst e
  have hpush' : Runs (.push 1 true) (st [] y [] [] [] [] [] [] [] [] []) 1
      (st [] (true :: y) [] [] [] [] [] [] [] [] []) :=
    Runs.plain' (by decide) (by simp [Cmd.run]) (by decide)
  obtain ⟨e, -⟩ := runs_eq hpush hpush'
  subst e
  have hp2 := exec_pos hpush
  rw [pow_one] at h1
  exact ⟨j, p, y, t, hr, hout, hj, rfl, by omega⟩

end VB

end KtHardness
