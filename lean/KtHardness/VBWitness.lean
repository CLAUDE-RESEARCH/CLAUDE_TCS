import KtHardness.VB

/-!
# The witness mode of the machine `vB`
-/

namespace KtHardness

open P

namespace VB

open Mac

/-! ### Parsing the witness -/

lemma wBody_bit (b : Bool) (r a1 a2 a3 a4 a5 a7 a8 a9 a10 : Str) :
    Runs wBody (st (true :: b :: r) a1 a2 a3 a4 a5 [true] a7 a8 a9 a10) 5
      (st r a1 a2 a3 a4 a5 [true] a7 a8 (b :: a9) a10) := by
  have h1 : Runs (.pop 0) (st (true :: b :: r) a1 a2 a3 a4 a5 [true] a7 a8 a9 a10) 1
      (st (b :: r) a1 a2 a3 a4 a5 [true] a7 a8 a9 a10) :=
    Runs.plain' (by decide) (by simp [Cmd.run]) (by decide)
  refine Runs.mono (Runs.cond1 (by simp; rfl) (h1.seq (T' := 3) ?_)) (by omega)
  cases b with
  | false => exact Runs.cond0 (by simp; rfl) (Runs.plain' (by decide) (by simp [Cmd.run]) (by decide))
  | true => exact Runs.cond1 (by simp; rfl) (Runs.plain' (by decide) (by simp [Cmd.run]) (by decide))

lemma wBody_stop (r a1 a2 a3 a4 a5 a7 a8 a9 a10 : Str) :
    Runs wBody (st (false :: r) a1 a2 a3 a4 a5 [true] a7 a8 a9 a10) 3
      (st r a1 a2 a3 a4 a5 [] a7 a8 a9 a10) :=
  Runs.cond0 (by simp; rfl) (Runs.plain' (by decide) (by simp [Cmd.run]) (by decide))

lemma w_loop (w r a1 a2 a3 a4 a5 a7 a8 a9 a10 : Str) :
    Runs (.loop 6 wBody) (st (E w ++ r) a1 a2 a3 a4 a5 [true] a7 a8 a9 a10) (6 * w.length + 5)
      (st r a1 a2 a3 a4 a5 [] a7 a8 (w.reverse ++ a9) a10) := by
  induction w generalizing a9 with
  | nil =>
    have h := wBody_stop r a1 a2 a3 a4 a5 a7 a8 a9 a10
    exact Runs.mono (Runs.loopS (by simp) (by simpa [E_nil] using h) (Runs.loopE (by simp)))
      (by simp)
  | cons b w ih =>
    have h1 := wBody_bit b (E w ++ r) a1 a2 a3 a4 a5 a7 a8 a9 a10
    have h2 := ih (b :: a9)
    have e : w.reverse ++ b :: a9 = (b :: w).reverse ++ a9 := by simp
    rw [e] at h2
    rw [E_cons]
    exact Runs.mono (Runs.loopS (by simp) h1 h2) (by simp; omega)

lemma w_loop_inv : ∀ (r a1 a2 a3 a4 a5 a7 a8 a9 a10 : Str) {τ : State} {mm : ℕ},
    Exec (.loop 6 wBody) (st r a1 a2 a3 a4 a5 [true] a7 a8 a9 a10) τ mm →
    ∃ w r', r = E w ++ r'
  | [], a1, a2, a3, a4, a5, a7, a8, a9, a10, τ, mm, h => by
    exfalso
    cases h with
    | loopE h6 => simp at h6
    | loopS _ hb _ =>
      unfold wBody at hb
      cases hb with
      | condE _ hd => exact V.not_exec_diverge hd
      | cond0 hr _ => simp at hr
      | cond1 hr _ => simp at hr
  | false :: r, a1, a2, a3, a4, a5, a7, a8, a9, a10, τ, mm, h => ⟨[], r, rfl⟩
  | [true], a1, a2, a3, a4, a5, a7, a8, a9, a10, τ, mm, h => by
    exfalso
    cases h with
    | loopE h6 => simp at h6
    | loopS _ hb _ =>
      unfold wBody at hb
      cases hb with
      | condE hr _ => simp at hr
      | cond0 hr _ => simp at hr
      | cond1 hr hc =>
        cases hc with
        | seq h1 h2 =>
          have h1' : Runs (.pop 0) (st [true] a1 a2 a3 a4 a5 [true] a7 a8 a9 a10) 1
              (st [] a1 a2 a3 a4 a5 [true] a7 a8 a9 a10) :=
            Runs.plain' (by decide) (by simp [Cmd.run]) (by decide)
          obtain ⟨e, -⟩ := runs_eq h1 h1'
          subst e
          cases h2 with
          | condE _ hd => exact V.not_exec_diverge hd
          | cond0 hr _ => simp at hr
          | cond1 hr _ => simp at hr
  | true :: b :: r, a1, a2, a3, a4, a5, a7, a8, a9, a10, τ, mm, h => by
    cases h with
    | loopE h6 => simp at h6
    | loopS _ hb hl =>
      obtain ⟨e, -⟩ := runs_eq hb (wBody_bit b r a1 a2 a3 a4 a5 a7 a8 a9 a10)
      subst e
      obtain ⟨w, r', e⟩ := w_loop_inv r _ _ _ _ _ _ _ _ _ hl
      exact ⟨b :: w, r', by simp [e, E_cons]⟩

lemma wParse_runs (w r : Str) :
    Runs wParse (st (E w ++ r) [] [] [] [] [] [] [] [] [] []) (6 * w.length + 6)
      (st r [] [] [] [] [] [] [] [] w.reverse []) := by
  have h1 := V.pushFlag (E w ++ r) [] [] [] [] [] [] [] [] []
  have h2 := w_loop w r [] [] [] [] [] [] [] [] []
  rw [List.append_nil] at h2
  exact Runs.mono (h1.seq h2) (by omega)

lemma wParse_inv {r : Str} {τ : State} {mm : ℕ}
    (h : Exec wParse (st r [] [] [] [] [] [] [] [] [] []) τ mm) :
    ∃ w r', r = E w ++ r' ∧ τ = st r' [] [] [] [] [] [] [] [] w.reverse [] := by
  have h' := h
  unfold wParse at h'
  cases h' with
  | seq hpush hloop =>
    obtain ⟨e, -⟩ := runs_eq hpush (V.pushFlag r [] [] [] [] [] [] [] [] [])
    subst e
    obtain ⟨w, r', e⟩ := w_loop_inv r [] [] [] [] [] [] [] [] [] hloop
    subst e
    exact ⟨w, r', rfl, (runs_eq h (wParse_runs w r')).1⟩

/-! ### Parsing the interpreted output -/

lemma mv_1_7 (y w : Str) :
    Runs (.loop 1 (move 1 7)) (st [] y [] [] [] [] [] [] [] [] w) (4 * y.length + 1)
      (st [] [] [] [] [] [] [] y.reverse [] [] w) := by
  simpa using moveLoop_runs (by decide : (1 : ℕ) ≠ 7) y (st [] y [] [] [] [] [] [] [] [] w) rfl

lemma mv_7_0 (y w : Str) :
    Runs (.loop 7 (move 7 0)) (st [] [] [] [] [] [] [] y.reverse [] [] w) (4 * y.length + 1)
      (st y [] [] (rep 0) [] [] [] [] (rep 0) [] w) := by
  simpa using moveLoop_runs (by decide : (7 : ℕ) ≠ 0) y.reverse
    (st [] [] [] [] [] [] [] y.reverse [] [] w) rfl

lemma a_s2 (m : ℕ) (rest w : Str) :
    Runs V.s2 (st (unary m ++ rest) [] [] (rep 0) [] [] [] [] (rep 0) [] w) (6 * m + 8)
      (st rest [] (unary m).reverse (rep (m + 1)) [] [] [] [] (rep m) [] w) := by
  have h := V.s2_runs m rest [] [] [] [] [] [] w 0 0
  simpa using h

lemma a_s2b (m M : ℕ) (rest w : Str) :
    Runs V.s2b (st (unary M ++ rest) [] (unary m).reverse (rep (m + 1)) [] [] [] [] (rep m) [] w)
      (6 * M + 8)
      (st rest [] ((unary M).reverse ++ (unary m).reverse) (rep (m + 1 + (M + 1)))
        [] [] [] [] (rep m) [] w) :=
  V.s2b_runs M rest [] (unary m).reverse [] [] [] (rep m) [] w (m + 1)

lemma a_s3 (m M : ℕ) (y1 rest w : Str) :
    Runs V.s3 (st (E y1 ++ rest) [] ((unary M).reverse ++ (unary m).reverse)
        (rep (m + 1 + (M + 1))) [] [] [] [] (rep m) [] w)
      (10 * y1.length + 8)
      (st rest [] ((E y1).reverse ++ ((unary M).reverse ++ (unary m).reverse))
        (rep (m + 1 + (M + 1) + (E y1).length)) y1.reverse [] [] [] (rep m) [] w) := by
  have h := V.s3_runs y1 rest [] ((unary M).reverse ++ (unary m).reverse) [] [] [] (rep m) [] w
    (m + 1 + (M + 1))
  simpa using h

lemma a_s4 (m M : ℕ) (y1 y2 rest w : Str) :
    Runs V.s4 (st (E y2 ++ rest) [] ((E y1).reverse ++ ((unary M).reverse ++ (unary m).reverse))
        (rep (m + 1 + (M + 1) + (E y1).length)) y1.reverse [] [] [] (rep m) [] w)
      (11 * y2.length + 9)
      (st rest [] (preStr m M y1 y2).reverse (rep (preStr m M y1 y2).length)
        y1.reverse (E y2).reverse [] [] (rep m) [] w) := by
  have h := V.s4_runs y2 rest [] ((E y1).reverse ++ ((unary M).reverse ++ (unary m).reverse))
    y1.reverse [] [] (rep m) [] w (m + 1 + (M + 1) + (E y1).length)
  have e1 : (preStr m M y1 y2).reverse =
      (E y2).reverse ++ ((E y1).reverse ++ ((unary M).reverse ++ (unary m).reverse)) := by
    simp [preStr]
  have e2 : (preStr m M y1 y2).length
      = m + 1 + (M + 1) + (E y1).length + (E y2).length := by
    rw [preStr_length, E_length, E_length]; ring
  rw [e1, e2]
  simpa using h

/-- The whole interpreted output is copied to the output buffer. -/
lemma a_rest (m M : ℕ) (y1 y2 rest w : Str) :
    Runs (.loop 0 (move 0 2)) (st rest [] (preStr m M y1 y2).reverse (rep (preStr m M y1 y2).length)
        y1.reverse (E y2).reverse [] [] (rep m) [] w) (4 * rest.length + 1)
      (st [] [] (preStr m M y1 y2 ++ rest).reverse (rep (preStr m M y1 y2).length)
        y1.reverse (E y2).reverse [] [] (rep m) [] w) := by
  have h := moveLoop_runs (by decide : (0 : ℕ) ≠ 2) rest (st rest [] (preStr m M y1 y2).reverse
    (rep (preStr m M y1 y2).length) y1.reverse (E y2).reverse [] [] (rep m) [] w) rfl
  simpa using h

lemma body5'_runs (b : Bool) (w a0 a1 a2 a3 a4 a5 a6 a7 a9 : Str) (M : ℕ) :
    Runs body5' (st a0 a1 a2 a3 a4 a5 a6 a7 (rep (M + 1)) a9 (b :: w)) 5
      (st a0 a1 a2 a3 a4 (b :: a5) a6 a7 (rep M) a9 w) := by
  have h1 : Runs (.cond 8 V.diverge V.diverge (.pop 8))
      (st a0 a1 a2 a3 a4 a5 a6 a7 (rep (M + 1)) a9 (b :: w)) 2
      (st a0 a1 a2 a3 a4 a5 a6 a7 (rep M) a9 (b :: w)) :=
    Runs.cond1 (l := rep M) (by simp [rep, List.replicate_succ])
      (Runs.plain' (by decide) (by simp [Cmd.run, rep, List.replicate_succ]) (by decide))
  have h2 : Runs (move 10 5) (st a0 a1 a2 a3 a4 a5 a6 a7 (rep M) a9 (b :: w)) 3
      (st a0 a1 a2 a3 a4 (b :: a5) a6 a7 (rep M) a9 w) := by
    refine Runs.plain' (by decide) ?_ (by decide)
    cases b <;> simp [move, Cmd.run]
  exact h1.seq h2

lemma s5'_runs (w a0 a1 a2 a3 a4 a5 a6 a7 a9 : Str) (M : ℕ) (hw : w.length ≤ M) :
    Runs (.loop 10 body5') (st a0 a1 a2 a3 a4 a5 a6 a7 (rep M) a9 w) (6 * w.length + 1)
      (st a0 a1 a2 a3 a4 (w.reverse ++ a5) a6 a7 (rep (M - w.length)) a9 []) := by
  induction w generalizing a5 M with
  | nil => exact Runs.loopE (by simp)
  | cons b w ih =>
    obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by simp at hw; omega⟩
    have h := ih (b :: a5) M (by simpa using hw)
    have e1 : M - w.length = M + 1 - (b :: w).length := by simp
    have e2 : w.reverse ++ b :: a5 = (b :: w).reverse ++ a5 := by simp
    rw [e1, e2] at h
    exact Runs.mono (Runs.loopS (by simp) (body5'_runs b w a0 a1 a2 a3 a4 a5 a6 a7 a9 M) h)
      (by simp; omega)

lemma s5'_inv (w a0 a1 a2 a3 a4 a5 a6 a7 a9 : Str) (M : ℕ) {τ : State} {mm : ℕ}
    (h : Exec (.loop 10 body5') (st a0 a1 a2 a3 a4 a5 a6 a7 (rep M) a9 w) τ mm) :
    w.length ≤ M := by
  induction w generalizing a5 M mm with
  | nil => simp
  | cons b w ih =>
    cases h with
    | loopE h0 => simp at h0
    | loopS _ hb hl =>
      cases M with
      | zero =>
        exfalso
        unfold body5' at hb
        cases hb with
        | seq hc _ =>
          cases hc with
          | condE _ hd => exact V.not_exec_diverge hd
          | cond0 hr _ => simp at hr
          | cond1 hr _ => simp at hr
      | succ M =>
        obtain ⟨e, -⟩ := runs_eq hb (body5'_runs b w a0 a1 a2 a3 a4 a5 a6 a7 a9 M)
        subst e
        have := ih (b :: a5) M hl
        simp; omega

lemma a_s5 (m : ℕ) (y y1 y2 w : Str) (N : ℕ) (hw : w.length ≤ m) :
    Runs (.loop 10 body5') (st [] [] y.reverse (rep N) y1.reverse (E y2).reverse [] [] (rep m) [] w)
      (6 * w.length + 1)
      (st [] [] y.reverse (rep N) y1.reverse (w.reverse ++ (E y2).reverse) [] []
        (rep (m - w.length)) [] []) :=
  s5'_runs w _ _ _ _ _ _ _ _ _ m hw

lemma a_s5c (m : ℕ) (y y1 y2 w : Str) (N : ℕ) :
    Runs V.s5c (st [] [] y.reverse (rep N) y1.reverse (w.reverse ++ (E y2).reverse) [] []
        (rep (m - w.length)) [] []) (2 * m + 1)
      (st [] [] y.reverse (rep N) y1.reverse (w.reverse ++ (E y2).reverse) [] [] [] [] []) := by
  have h := V.clear_8 (rep (m - w.length)) [] [] y.reverse (rep N) y1.reverse
    (w.reverse ++ (E y2).reverse) [] [] [] []
  exact h.mono (by rw [List.length_replicate]; omega)

lemma a_s6a (y y1 y2 w : Str) (N : ℕ) :
    Runs V.s6a (st [] [] y.reverse (rep N) y1.reverse (w.reverse ++ (E y2).reverse)
        [] [] [] [] []) (4 * (w.length + (E y2).length) + 1)
      (st (E y2 ++ w) [] y.reverse (rep N) y1.reverse [] [] [] [] [] []) := by
  have h := V.move_5_0 (w.reverse ++ (E y2).reverse) [] [] y.reverse (rep N) y1.reverse [] [] [] [] []
  have e : (w.reverse ++ (E y2).reverse).reverse ++ [] = E y2 ++ w := by simp
  rw [e] at h
  exact h.mono (by simp)

lemma a_s6b (y y1 y2 w : Str) (N : ℕ) :
    Runs V.s6b (st (E y2 ++ w) [] y.reverse (rep N) y1.reverse [] [] [] [] [] [])
      (4 * y1.length + 1)
      (st (y1 ++ (E y2 ++ w)) [] y.reverse (rep N) [] [] [] [] [] [] []) := by
  have h := V.move_4_0 y1.reverse (E y2 ++ w) [] y.reverse (rep N) [] [] [] [] [] []
  rw [List.reverse_reverse] at h
  exact h.mono (by simp)

lemma a_eval (y y1 y2 w : Str) (N : ℕ) {c : Cmd} {w0 : Str} {τv : State} {mv : ℕ}
    (hdec : y1 ++ (E y2 ++ w) = c.enc ++ w0) (hv : Exec c (initState w0) τv mv) :
    Runs .eval (st (y1 ++ (E y2 ++ w)) [] y.reverse (rep N) [] [] [] [] [] [] [])
      (mv + (y1 ++ (E y2 ++ w)).length + 1)
      (st [] (τv 1) y.reverse (rep N) [] [] [] [] [] [] []) := by
  refine ⟨_, le_rfl, ?_⟩
  have h := Exec.eval (σ := st (y1 ++ (E y2 ++ w)) [] y.reverse (rep N) [] [] [] [] [] [] [])
    (c := c) (w := w0) (by simpa using hdec) hv
  simpa using h

lemma fin_runs (y : Str) (N : ℕ) :
    Runs fin (st [] [true] y.reverse (rep N) [] [] [] [] [] [] []) (4 * y.length + 5)
      (st [] (true :: y) [] (rep N) [] [] [] [] [] [] []) := by
  have h1 : Runs (.pop 1) (st [] [true] y.reverse (rep N) [] [] [] [] [] [] []) 1
      (st [] [] y.reverse (rep N) [] [] [] [] [] [] []) :=
    Runs.plain' (by decide) (by simp [Cmd.run]) (by decide)
  have h2 := V.move_2_1 y.reverse [] [] (rep N) [] [] [] [] [] [] []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h2
  have h3 : Runs (.push 1 true) (st [] y [] (rep N) [] [] [] [] [] [] []) 1
      (st [] (true :: y) [] (rep N) [] [] [] [] [] [] []) :=
    Runs.plain' (by decide) (by simp [Cmd.run]) (by decide)
  exact Runs.mono (Runs.cond1 (l := []) (by simp)
    (h1.seq (Runs.condE (by simp) (h2.seq h3)))) (by omega)

lemma fin_inv {o y : Str} {N : ℕ} {τ : State} {mm : ℕ}
    (h : Exec fin (st [] o y.reverse (rep N) [] [] [] [] [] [] []) τ mm) :
    o = [true] ∧ τ 1 = true :: y := by
  have key : o = [true] := by
    unfold fin at h
    cases h with
    | condE _ hd => exact absurd hd V.not_exec_diverge
    | cond0 _ hd => exact absurd hd V.not_exec_diverge
    | cond1 hr h =>
      rw [st_1] at hr
      subst hr
      rename_i l
      cases h with
      | seq hp h =>
        have hp' : Runs (.pop 1) (st [] (true :: l) y.reverse (rep N) [] [] [] [] [] [] []) 1
            (st [] l y.reverse (rep N) [] [] [] [] [] [] []) :=
          Runs.plain' (by decide) (by simp [Cmd.run]) (by decide)
        obtain ⟨e, -⟩ := runs_eq hp hp'
        subst e
        cases h with
        | condE hr _ => rw [st_1] at hr; rw [hr]
        | cond0 _ hd => exact absurd hd V.not_exec_diverge
        | cond1 _ hd => exact absurd hd V.not_exec_diverge
  subst key
  obtain ⟨e, -⟩ := runs_eq h (fin_runs y N)
  subst e
  exact ⟨rfl, rfl⟩

/-! ### The witness mode as a whole -/

/-- Upper bound for the duration of the witness mode beyond the two interpreted runs. -/
def timeW (l : ℕ) : ℕ := 80 * l + 120

lemma modeW2_runs (m M : ℕ) (y1 y2 rest w : Str) (hw : w.length ≤ m) {c : Cmd} {w0 : Str}
    {τv : State} {mv : ℕ} (hdec : y1 ++ (E y2 ++ w) = c.enc ++ w0)
    (hv : Exec c (initState w0) τv mv) (hacc : τv 1 = [true]) :
    ∃ τ, Runs modeW2 (st [] (preStr m M y1 y2 ++ rest) [] [] [] [] [] [] [] [] w)
        (mv + 60 * (preStr m M y1 y2 ++ rest).length + 80) τ ∧
      τ 1 = true :: (preStr m M y1 y2 ++ rest) := by
  set y := preStr m M y1 y2 ++ rest with hy
  set N := (preStr m M y1 y2).length with hN
  have hNval : N = m + M + 2 * y1.length + 2 * y2.length + 4 := preStr_length m M y1 y2
  have hylen : y.length = N + rest.length := by rw [hy, List.length_append]
  have e : y = unary m ++ (unary M ++ (E y1 ++ (E y2 ++ rest))) := by rw [hy]; simp [preStr]
  have h1 := mv_1_7 y w
  have h2 := mv_7_0 y w
  have h3 := a_s2 m (unary M ++ (E y1 ++ (E y2 ++ rest))) w
  rw [← e] at h3
  have h4 := a_s2b m M (E y1 ++ (E y2 ++ rest)) w
  have h5 := a_s3 m M y1 (E y2 ++ rest) w
  have h6 := a_s4 m M y1 y2 rest w
  have h7 := a_rest m M y1 y2 rest w
  rw [← hy, ← hN] at h7
  rw [← hN] at h6
  have h8 := a_s5 m y y1 y2 w N hw
  have h9 := a_s5c m y y1 y2 w N
  have h10 := a_s6a y y1 y2 w N
  have h11 := a_s6b y y1 y2 w N
  have h12 := a_eval y y1 y2 w N hdec hv
  rw [hacc] at h12
  have h13 := fin_runs y N
  refine ⟨_, Runs.mono (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq (h8.seq (h9.seq
    (h10.seq (h11.seq (h12.seq h13)))))))))))) ?_, rfl⟩
  simp only [List.length_append, E_length]
  omega

lemma modeW_runs (b : Bool) {p y1 y2 rest w : Str} {m M t : ℕ}
    (hU : U.out p t (preStr m M y1 y2 ++ rest)) (hw : w.length ≤ m) {c : Cmd} {w0 : Str}
    {τv : State} {mv : ℕ} (hdec : y1 ++ (E y2 ++ w) = c.enc ++ w0)
    (hv : Exec c (initState w0) τv mv) (hmv : mv ≤ M) (hacc : τv 1 = [true]) :
    ∃ τ, Runs modeW (st (b :: (E w ++ p)) [] [] [] [] [] [] [] [] [] [])
        (t + p.length + timeW (preStr m M y1 y2 ++ rest).length) τ ∧
      τ 1 = true :: (preStr m M y1 y2 ++ rest) := by
  have hNval : (preStr m M y1 y2).length = m + M + 2 * y1.length + 2 * y2.length + 4 :=
    preStr_length m M y1 y2
  have h1 := V.pop0' b (E w ++ p)
  have h2 := wParse_runs w p
  have h3 : Runs (.loop 9 (move 9 10)) (st p [] [] [] [] [] [] [] [] w.reverse [])
      (4 * w.length + 1) (st p [] [] [] [] [] [] [] [] [] w) := by
    have h := moveLoop_runs (by decide : (9 : ℕ) ≠ 10) w.reverse
      (st p [] [] [] [] [] [] [] [] w.reverse []) rfl
    simpa using h
  have h4 := eval_runs hU [] [] [] [] [] [] [] [] w
  obtain ⟨τ, h5, hτ⟩ := modeW2_runs m M y1 y2 rest w hw hdec hv hacc
  refine ⟨τ, Runs.mono (h1.seq (h2.seq (h3.seq (h4.seq h5)))) ?_, hτ⟩
  unfold timeW
  simp only [List.length_append]
  omega

lemma modeW_inv {b : Bool} {r : Str} {τ : State} {mm : ℕ}
    (h : Exec modeW (st (b :: r) [] [] [] [] [] [] [] [] [] []) τ mm) :
    ∃ m M y1 y2 rest w, w.length ≤ m ∧ τ 1 = true :: (preStr m M y1 y2 ++ rest) ∧
      ∃ c w0 τv mv, y1 ++ (E y2 ++ w) = c.enc ++ w0 ∧ Exec c (initState w0) τv mv ∧
        τv 1 = [true] := by
  unfold modeW at h
  cases h with
  | seq hp h =>
  obtain ⟨e, -⟩ := runs_eq hp (V.pop0' b r)
  subst e
  cases h with
  | seq hw h =>
  obtain ⟨w, p, hr, e⟩ := wParse_inv hw
  subst e
  cases h with
  | seq h3 h =>
  have h3' : Runs (.loop 9 (move 9 10)) (st p [] [] [] [] [] [] [] [] w.reverse [])
      (4 * w.length + 1) (st p [] [] [] [] [] [] [] [] [] w) := by
    have h := moveLoop_runs (by decide : (9 : ℕ) ≠ 10) w.reverse
      (st p [] [] [] [] [] [] [] [] w.reverse []) rfl
    simpa using h
  obtain ⟨e, -⟩ := runs_eq h3 h3'
  subst e
  cases h with
  | seq he h =>
  obtain ⟨y, t, hout, hm, e⟩ := eval_inv he
  subst e
  unfold modeW2 at h
  cases h with
  | seq k1 h =>
  obtain ⟨e, -⟩ := runs_eq k1 (mv_1_7 y w)
  subst e
  cases h with
  | seq k2 h =>
  obtain ⟨e, -⟩ := runs_eq k2 (mv_7_0 y w)
  subst e
  cases h with
  | seq k3 h =>
  obtain ⟨m, r1, hy⟩ : ∃ m rest, y = unary m ++ rest := by
    have k3' := k3
    unfold V.s2 at k3'
    cases k3' with
    | seq hpush hloop =>
      obtain ⟨e, -⟩ := runs_eq hpush (V.pushFlag _ _ _ _ _ _ _ _ _ _)
      subst e
      exact V.s2_loop_inv _ _ _ _ _ _ _ _ _ _ hloop
  subst hy
  obtain ⟨e, -⟩ := runs_eq k3 (a_s2 m r1 w)
  subst e
  cases h with
  | seq k4 h =>
  obtain ⟨M, r2, hy⟩ : ∃ M rest, r1 = unary M ++ rest := by
    have k4' := k4
    unfold V.s2b at k4'
    cases k4' with
    | seq hpush hloop =>
      obtain ⟨e, -⟩ := runs_eq hpush (V.pushFlag _ _ _ _ _ _ _ _ _ _)
      subst e
      exact V.s2b_loop_inv _ _ _ _ _ _ _ _ _ _ hloop
  subst hy
  obtain ⟨e, -⟩ := runs_eq k4 (a_s2b m M r2 w)
  subst e
  cases h with
  | seq k5 h =>
  obtain ⟨y1, r3, hy⟩ : ∃ y rest, r2 = E y ++ rest := by
    have k5' := k5
    unfold V.s3 at k5'
    cases k5' with
    | seq hpush hloop =>
      obtain ⟨e, -⟩ := runs_eq hpush (V.pushFlag _ _ _ _ _ _ _ _ _ _)
      subst e
      exact V.s3_loop_inv _ _ _ _ _ _ _ _ _ _ hloop
  subst hy
  obtain ⟨e, -⟩ := runs_eq k5 (a_s3 m M y1 r3 w)
  subst e
  cases h with
  | seq k6 h =>
  obtain ⟨y2, rest, hy⟩ : ∃ y rest, r3 = E y ++ rest := by
    have k6' := k6
    unfold V.s4 at k6'
    cases k6' with
    | seq hpush hloop =>
      obtain ⟨e, -⟩ := runs_eq hpush (V.pushFlag _ _ _ _ _ _ _ _ _ _)
      subst e
      exact V.s4_loop_inv _ _ _ _ _ _ _ _ _ _ hloop
  subst hy
  obtain ⟨e, -⟩ := runs_eq k6 (a_s4 m M y1 y2 rest w)
  subst e
  cases h with
  | seq k7 h =>
  obtain ⟨e, -⟩ := runs_eq k7 (a_rest m M y1 y2 rest w)
  subst e
  cases h with
  | seq k8 h =>
  have hwm : w.length ≤ m := s5'_inv _ _ _ _ _ _ _ _ _ _ _ k8
  obtain ⟨e, -⟩ := runs_eq k8 (a_s5 m _ y1 y2 w _ hwm)
  subst e
  cases h with
  | seq k9 h =>
  obtain ⟨e, -⟩ := runs_eq k9 (a_s5c m _ y1 y2 w _)
  subst e
  cases h with
  | seq k10 h =>
  obtain ⟨e, -⟩ := runs_eq k10 (a_s6a _ y1 y2 w _)
  subst e
  cases h with
  | seq k11 h =>
  obtain ⟨e, -⟩ := runs_eq k11 (a_s6b _ y1 y2 w _)
  subst e
  cases h with
  | seq k12 h =>
  obtain ⟨o, tv, hoU, -, e⟩ := eval_inv k12
  subst e
  obtain ⟨ho, hτ⟩ := fin_inv h
  obtain ⟨c, w0, τv, mv, hdec, hv, -, hτv⟩ := hoU
  exact ⟨m, M, y1, y2, rest, w, hwm, hτ, c, w0, τv, mv, hdec, hv, by rw [hτv, ho]⟩

end VB

end KtHardness
