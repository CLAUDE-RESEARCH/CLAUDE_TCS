import KtHardness.VMachine

/-!
# Semantics of the fast lane of `V`
-/

namespace KtHardness

open P

namespace V

open Mac

lemma rep_cons (n : ℕ) : true :: rep n = rep (n + 1) := by simp [rep, List.replicate_succ]

/-! ### Forward runs of the parsing loops -/

lemma copyOut_run (b x : Bool) (rest a1 o a4 a5 a6 a7 a8 a9 a10 : Str) (N : ℕ) :
    (copyOut b).run (st (x :: rest) a1 o (rep N) a4 a5 a6 a7 a8 a9 a10)
      = st rest a1 (b :: o) (rep (N + 1)) a4 a5 a6 a7 a8 a9 a10 := by
  simp [copyOut, Cmd.run, rep, List.replicate_succ]

lemma copyOut_plain (b : Bool) : (copyOut b).Plain := by cases b <;> decide

lemma copyOut_runs (b x : Bool) (rest a1 o a4 a5 a6 a7 a8 a9 a10 : Str) (N : ℕ) :
    Runs (copyOut b) (st (x :: rest) a1 o (rep N) a4 a5 a6 a7 a8 a9 a10) 3
      (st rest a1 (b :: o) (rep (N + 1)) a4 a5 a6 a7 a8 a9 a10) :=
  Runs.plain' (copyOut_plain b) (copyOut_run _ _ _ _ _ _ _ _ _ _ _ _ _) (by cases b <;> decide)

lemma copyOutB_runs (b x : Bool) (rest a1 o a4 a5 a6 a7 a8 a9 a10 : Str) (N : ℕ) :
    Runs (copyOutB b) (st (x :: rest) a1 o (rep N) a4 a5 a6 a7 a8 a9 a10) 4
      (st rest a1 (b :: o) (rep (N + 1)) a4 (b :: a5) a6 a7 a8 a9 a10) := by
  refine Runs.plain' (by cases b <;> decide) ?_ (by cases b <;> decide)
  simp [copyOutB, Cmd.run, copyOut_run]

lemma body2_true (rest a1 o a4 a5 a7 a9 a10 : Str) (N M : ℕ) :
    Runs body2 (st (true :: rest) a1 o (rep N) a4 a5 [true] a7 (rep M) a9 a10) 5
      (st rest a1 (true :: o) (rep (N + 1)) a4 a5 [true] a7 (rep (M + 1)) a9 a10) := by
  refine Runs.cond1 (by simp; rfl) (Runs.plain' (by decide) ?_ (by decide))
  simp [Cmd.run, copyOut_run, rep, List.replicate_succ]

lemma stopRun (rest a1 o a4 a5 a7 a8 a9 a10 : Str) (N : ℕ) :
    Runs (.seq (copyOut false) (.pop 6))
      (st (false :: rest) a1 o (rep N) a4 a5 [true] a7 a8 a9 a10) 4
      (st rest a1 (false :: o) (rep (N + 1)) a4 a5 [] a7 a8 a9 a10) := by
  refine Runs.plain' (by decide) ?_ (by decide)
  simp [Cmd.run, copyOut_run]

lemma stopRunB (rest a1 o a4 a5 a7 a8 a9 a10 : Str) (N : ℕ) :
    Runs (.seq (copyOutB false) (.pop 6))
      (st (false :: rest) a1 o (rep N) a4 a5 [true] a7 a8 a9 a10) 5
      (st rest a1 (false :: o) (rep (N + 1)) a4 (false :: a5) [] a7 a8 a9 a10) := by
  refine Runs.plain' (by decide) ?_ (by decide)
  simp [Cmd.run, copyOutB, copyOut_run]

lemma body2_false (rest a1 o a4 a5 a7 a8 a9 a10 : Str) (N : ℕ) :
    Runs body2 (st (false :: rest) a1 o (rep N) a4 a5 [true] a7 a8 a9 a10) 5
      (st rest a1 (false :: o) (rep (N + 1)) a4 a5 [] a7 a8 a9 a10) :=
  Runs.cond0 (by simp; rfl) (stopRun rest a1 o a4 a5 a7 a8 a9 a10 N)

lemma s2_loop (m : ℕ) (rest a1 o a4 a5 a7 a9 a10 : Str) (N M : ℕ) :
    Runs (.loop 6 body2)
      (st (unary m ++ rest) a1 o (rep N) a4 a5 [true] a7 (rep M) a9 a10)
      (6 * m + 7)
      (st rest a1 ((unary m).reverse ++ o) (rep (N + (m + 1)))
        a4 a5 [] a7 (rep (M + m)) a9 a10) := by
  induction m generalizing o N M with
  | zero =>
    refine Runs.mono (Runs.loopS (T := 5) (T' := 1) (by simp)
      (body2_false rest a1 o a4 a5 a7 (rep M) a9 a10 N) ?_) (by omega)
    have h := Runs.loopE (r := 6) (c := body2) (σ := st rest a1 (false :: o)
      (rep (N + 1)) a4 a5 [] a7 (rep M) a9 a10) rfl
    simpa [unary] using h
  | succ m ih =>
    have h := ih (true :: o) (N + 1) (M + 1)
    have e : N + 1 + (m + 1) = N + (m + 1 + 1) := by ring
    have e2 : M + 1 + m = M + (m + 1) := by ring
    rw [e, e2] at h
    have h2 := Runs.loopS (r := 6) (c := body2) (by simp)
      (body2_true (unary m ++ rest) a1 o a4 a5 a7 a9 a10 N M) h
    refine Runs.mono ?_ (show 5 + (6 * m + 7) + 1 ≤ 6 * (m + 1) + 7 by omega)
    simpa [unary, List.replicate_succ] using h2

lemma pushFlag (r a1 o a3 a4 a5 a7 a8 a9 a10 : Str) :
    Runs (.push 6 true) (st r a1 o a3 a4 a5 [] a7 a8 a9 a10) 1
      (st r a1 o a3 a4 a5 [true] a7 a8 a9 a10) :=
  Runs.plain' (by decide) (by simp [Cmd.run]) (by decide)

lemma s2_runs (m : ℕ) (rest a1 o a4 a5 a7 a9 a10 : Str) (N M : ℕ) :
    Runs s2 (st (unary m ++ rest) a1 o (rep N) a4 a5 [] a7 (rep M) a9 a10)
      (6 * m + 8)
      (st rest a1 ((unary m).reverse ++ o) (rep (N + (m + 1)))
        a4 a5 [] a7 (rep (M + m)) a9 a10) :=
  Runs.mono ((pushFlag _ _ _ _ _ _ _ _ _ _).seq (s2_loop m rest a1 o a4 a5 a7 a9 a10 N M))
    (by omega)

lemma body2b_true (rest a1 o a4 a5 a7 a8 a9 a10 : Str) (N : ℕ) :
    Runs body2b (st (true :: rest) a1 o (rep N) a4 a5 [true] a7 a8 a9 a10) 5
      (st rest a1 (true :: o) (rep (N + 1)) a4 a5 [true] a7 a8 a9 a10) :=
  Runs.mono (Runs.cond1 (by simp; rfl)
    (copyOut_runs true true rest a1 o a4 a5 [true] a7 a8 a9 a10 N)) (by omega)

lemma body2b_false (rest a1 o a4 a5 a7 a8 a9 a10 : Str) (N : ℕ) :
    Runs body2b (st (false :: rest) a1 o (rep N) a4 a5 [true] a7 a8 a9 a10) 5
      (st rest a1 (false :: o) (rep (N + 1)) a4 a5 [] a7 a8 a9 a10) :=
  Runs.cond0 (by simp; rfl) (stopRun rest a1 o a4 a5 a7 a8 a9 a10 N)

lemma s2b_loop (m : ℕ) (rest a1 o a4 a5 a7 a8 a9 a10 : Str) (N : ℕ) :
    Runs (.loop 6 body2b)
      (st (unary m ++ rest) a1 o (rep N) a4 a5 [true] a7 a8 a9 a10)
      (6 * m + 7)
      (st rest a1 ((unary m).reverse ++ o) (rep (N + (m + 1))) a4 a5 [] a7 a8 a9 a10) := by
  induction m generalizing o N with
  | zero =>
    refine Runs.mono (Runs.loopS (T := 5) (T' := 1) (by simp)
      (body2b_false rest a1 o a4 a5 a7 a8 a9 a10 N) ?_) (by omega)
    have h := Runs.loopE (r := 6) (c := body2b) (σ := st rest a1 (false :: o)
      (rep (N + 1)) a4 a5 [] a7 a8 a9 a10) rfl
    simpa [unary] using h
  | succ m ih =>
    have h := ih (true :: o) (N + 1)
    have e : N + 1 + (m + 1) = N + (m + 1 + 1) := by ring
    rw [e] at h
    have h2 := Runs.loopS (r := 6) (c := body2b) (by simp)
      (body2b_true (unary m ++ rest) a1 o a4 a5 a7 a8 a9 a10 N) h
    refine Runs.mono ?_ (show 5 + (6 * m + 7) + 1 ≤ 6 * (m + 1) + 7 by omega)
    simpa [unary, List.replicate_succ] using h2

lemma s2b_runs (m : ℕ) (rest a1 o a4 a5 a7 a8 a9 a10 : Str) (N : ℕ) :
    Runs s2b (st (unary m ++ rest) a1 o (rep N) a4 a5 [] a7 a8 a9 a10)
      (6 * m + 8)
      (st rest a1 ((unary m).reverse ++ o) (rep (N + (m + 1))) a4 a5 [] a7 a8 a9 a10) :=
  Runs.mono ((pushFlag _ _ _ _ _ _ _ _ _ _).seq (s2b_loop m rest a1 o a4 a5 a7 a8 a9 a10 N))
    (by omega)

lemma body3_bit (b : Bool) (rest a1 o a4 a5 a7 a8 a9 a10 : Str) (N : ℕ) :
    Runs body3 (st (true :: b :: rest) a1 o (rep N) a4 a5 [true] a7 a8 a9 a10) 9
      (st rest a1 (b :: true :: o) (rep (N + 2)) (b :: a4) a5 [true] a7 a8 a9 a10) := by
  have h1 := copyOut_runs true true (b :: rest) a1 o a4 a5 [true] a7 a8 a9 a10 N
  have h2 := copyOut_runs b b rest a1 (true :: o) a4 a5 [true] a7 a8 a9 a10 (N + 1)
  have h3 : Runs (.push 4 b)
      (st rest a1 (b :: true :: o) (rep (N + 1 + 1)) a4 a5 [true] a7 a8 a9 a10) 1
      (st rest a1 (b :: true :: o) (rep (N + 1 + 1)) (b :: a4) a5 [true] a7 a8 a9 a10) :=
    Runs.plain' (by trivial) (by simp [Cmd.run]) (by exact le_rfl)
  refine Runs.mono (Runs.cond1 (by simp; rfl) (h1.seq (T' := 5) ?_)) (by omega)
  cases b with
  | false => exact Runs.cond0 (by simp; rfl) (h2.seq h3)
  | true => exact Runs.cond1 (by simp; rfl) (h2.seq h3)

lemma body3_stop (rest a1 o a4 a5 a7 a8 a9 a10 : Str) (N : ℕ) :
    Runs body3 (st (false :: rest) a1 o (rep N) a4 a5 [true] a7 a8 a9 a10) 5
      (st rest a1 (false :: o) (rep (N + 1)) a4 a5 [] a7 a8 a9 a10) :=
  Runs.cond0 (by simp; rfl) (stopRun rest a1 o a4 a5 a7 a8 a9 a10 N)

lemma s3_loop (y : Str) (rest a1 o a4 a5 a7 a8 a9 a10 : Str) (N : ℕ) :
    Runs (.loop 6 body3)
      (st (E y ++ rest) a1 o (rep N) a4 a5 [true] a7 a8 a9 a10)
      (10 * y.length + 7)
      (st rest a1 ((E y).reverse ++ o) (rep (N + (E y).length))
        (y.reverse ++ a4) a5 [] a7 a8 a9 a10) := by
  induction y generalizing o N a4 with
  | nil =>
    refine Runs.mono (Runs.loopS (T := 5) (T' := 1) (by simp)
      (body3_stop rest a1 o a4 a5 a7 a8 a9 a10 N) ?_) (by omega)
    have h := Runs.loopE (r := 6) (c := body3) (σ := st rest a1 (false :: o)
      (rep (N + 1)) a4 a5 [] a7 a8 a9 a10) rfl
    simpa [E_nil] using h
  | cons b y ih =>
    have h := ih (b :: true :: o) (b :: a4) (N + 2)
    have e : N + 2 + (E y).length = N + (E (b :: y)).length := by
      rw [E_cons]; simp; ring
    rw [e] at h
    have h2 := Runs.loopS (r := 6) (c := body3) (by simp)
      (body3_bit b (E y ++ rest) a1 o a4 a5 a7 a8 a9 a10 N) h
    refine Runs.mono ?_ (show 9 + (10 * y.length + 7) + 1 ≤ 10 * (b :: y).length + 7 by
      simp; omega)
    simpa [E_cons] using h2

lemma s3_runs (y : Str) (rest a1 o a4 a5 a7 a8 a9 a10 : Str) (N : ℕ) :
    Runs s3 (st (E y ++ rest) a1 o (rep N) a4 a5 [] a7 a8 a9 a10)
      (10 * y.length + 8)
      (st rest a1 ((E y).reverse ++ o) (rep (N + (E y).length))
        (y.reverse ++ a4) a5 [] a7 a8 a9 a10) :=
  Runs.mono ((pushFlag _ _ _ _ _ _ _ _ _ _).seq (s3_loop y rest a1 o a4 a5 a7 a8 a9 a10 N))
    (by omega)

lemma body4_bit (b : Bool) (rest a1 o a4 a5 a7 a8 a9 a10 : Str) (N : ℕ) :
    Runs body4 (st (true :: b :: rest) a1 o (rep N) a4 a5 [true] a7 a8 a9 a10) 10
      (st rest a1 (b :: true :: o) (rep (N + 2)) a4 (b :: true :: a5) [true] a7 a8 a9 a10) := by
  have h1 := copyOutB_runs true true (b :: rest) a1 o a4 a5 [true] a7 a8 a9 a10 N
  have h2 := copyOutB_runs b b rest a1 (true :: o) a4 (true :: a5) [true] a7 a8 a9 a10 (N + 1)
  refine Runs.mono (Runs.cond1 (by simp; rfl) (h1.seq (T' := 5) ?_)) (by omega)
  cases b with
  | false => exact Runs.cond0 (by simp; rfl) h2
  | true => exact Runs.cond1 (by simp; rfl) h2

lemma body4_stop (rest a1 o a4 a5 a7 a8 a9 a10 : Str) (N : ℕ) :
    Runs body4 (st (false :: rest) a1 o (rep N) a4 a5 [true] a7 a8 a9 a10) 6
      (st rest a1 (false :: o) (rep (N + 1)) a4 (false :: a5) [] a7 a8 a9 a10) :=
  Runs.cond0 (by simp; rfl) (stopRunB rest a1 o a4 a5 a7 a8 a9 a10 N)

lemma s4_loop (y : Str) (rest a1 o a4 a5 a7 a8 a9 a10 : Str) (N : ℕ) :
    Runs (.loop 6 body4)
      (st (E y ++ rest) a1 o (rep N) a4 a5 [true] a7 a8 a9 a10)
      (11 * y.length + 8)
      (st rest a1 ((E y).reverse ++ o) (rep (N + (E y).length))
        a4 ((E y).reverse ++ a5) [] a7 a8 a9 a10) := by
  induction y generalizing o N a5 with
  | nil =>
    refine Runs.mono (Runs.loopS (T := 6) (T' := 1) (by simp)
      (body4_stop rest a1 o a4 a5 a7 a8 a9 a10 N) ?_) (by omega)
    have h := Runs.loopE (r := 6) (c := body4) (σ := st rest a1 (false :: o)
      (rep (N + 1)) a4 (false :: a5) [] a7 a8 a9 a10) rfl
    simpa [E_nil] using h
  | cons b y ih =>
    have h := ih (b :: true :: o) (b :: true :: a5) (N + 2)
    have e : N + 2 + (E y).length = N + (E (b :: y)).length := by
      rw [E_cons]; simp; ring
    rw [e] at h
    have h2 := Runs.loopS (r := 6) (c := body4) (by simp)
      (body4_bit b (E y ++ rest) a1 o a4 a5 a7 a8 a9 a10 N) h
    refine Runs.mono ?_ (show 10 + (11 * y.length + 8) + 1 ≤ 11 * (b :: y).length + 8 by
      simp; omega)
    simpa [E_cons] using h2

lemma s4_runs (y : Str) (rest a1 o a4 a5 a7 a8 a9 a10 : Str) (N : ℕ) :
    Runs s4 (st (E y ++ rest) a1 o (rep N) a4 a5 [] a7 a8 a9 a10)
      (11 * y.length + 9)
      (st rest a1 ((E y).reverse ++ o) (rep (N + (E y).length))
        a4 ((E y).reverse ++ a5) [] a7 a8 a9 a10) :=
  Runs.mono ((pushFlag _ _ _ _ _ _ _ _ _ _).seq (s4_loop y rest a1 o a4 a5 a7 a8 a9 a10 N))
    (by omega)

lemma body5_runs (b : Bool) (w a1 a2 a3 a4 a5 a6 a7 a9 a10 : Str) (M : ℕ) :
    Runs body5 (st (b :: w) a1 a2 a3 a4 a5 a6 a7 (rep (M + 1)) a9 a10) 5
      (st w a1 a2 a3 a4 (b :: a5) a6 a7 (rep M) a9 a10) := by
  have h1 : Runs (.cond 8 diverge diverge (.pop 8))
      (st (b :: w) a1 a2 a3 a4 a5 a6 a7 (rep (M + 1)) a9 a10) 2
      (st (b :: w) a1 a2 a3 a4 a5 a6 a7 (rep M) a9 a10) :=
    Runs.cond1 (l := rep M) (by simp [rep, List.replicate_succ])
      (Runs.plain' (by decide) (by simp [Cmd.run, rep, List.replicate_succ]) (by decide))
  have h2 : Runs (move 0 5) (st (b :: w) a1 a2 a3 a4 a5 a6 a7 (rep M) a9 a10) 3
      (st w a1 a2 a3 a4 (b :: a5) a6 a7 (rep M) a9 a10) := by
    refine Runs.plain' (by decide) ?_ (by decide)
    cases b <;> simp [move, Cmd.run]
  exact h1.seq h2

lemma s5_runs (w a1 a2 a3 a4 a5 a6 a7 a9 a10 : Str) (M : ℕ) (hw : w.length ≤ M) :
    Runs s5 (st w a1 a2 a3 a4 a5 a6 a7 (rep M) a9 a10) (6 * w.length + 1)
      (st [] a1 a2 a3 a4 (w.reverse ++ a5) a6 a7 (rep (M - w.length)) a9 a10) := by
  unfold s5
  induction w generalizing a5 M with
  | nil => exact Runs.loopE (by simp)
  | cons b w ih =>
    obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by simp at hw; omega⟩
    have h := ih (b :: a5) M (by simpa using hw)
    have e1 : M - w.length = M + 1 - (b :: w).length := by simp
    have e2 : w.reverse ++ b :: a5 = (b :: w).reverse ++ a5 := by simp
    rw [e1, e2] at h
    exact Runs.mono (Runs.loopS (by simp) (body5_runs b w a1 a2 a3 a4 a5 a6 a7 a9 a10 M) h)
      (by simp; omega)

/-! ### Inversion: the parsing loops only terminate on well-formed inputs -/

lemma s2_loop_inv (r a1 o a4 a5 a7 a9 a10 : Str) (N M : ℕ) {τ : State} {mm : ℕ}
    (h : Exec (.loop 6 body2) (st r a1 o (rep N) a4 a5 [true] a7 (rep M) a9 a10) τ mm) :
    ∃ m rest, r = unary m ++ rest := by
  induction r generalizing o N M mm with
  | nil =>
    cases h with
    | loopE h6 => simp at h6
    | loopS _ hb _ =>
      unfold body2 at hb
      cases hb with
      | condE _ hd => exact absurd hd not_exec_diverge
      | cond0 hr _ => simp at hr
      | cond1 hr _ => simp at hr
  | cons b r ih =>
    cases b with
    | false => exact ⟨0, r, rfl⟩
    | true =>
      cases h with
      | loopE h6 => simp at h6
      | loopS _ hb hl =>
        obtain ⟨e, -⟩ := runs_eq hb (body2_true r a1 o a4 a5 a7 a9 a10 N M)
        subst e
        obtain ⟨m, rest, e⟩ := ih (true :: o) (N + 1) (M + 1) hl
        exact ⟨m + 1, rest, by simp [e, unary, List.replicate_succ]⟩

lemma s2b_loop_inv (r a1 o a4 a5 a7 a8 a9 a10 : Str) (N : ℕ) {τ : State} {mm : ℕ}
    (h : Exec (.loop 6 body2b) (st r a1 o (rep N) a4 a5 [true] a7 a8 a9 a10) τ mm) :
    ∃ m rest, r = unary m ++ rest := by
  induction r generalizing o N mm with
  | nil =>
    cases h with
    | loopE h6 => simp at h6
    | loopS _ hb _ =>
      unfold body2b at hb
      cases hb with
      | condE _ hd => exact absurd hd not_exec_diverge
      | cond0 hr _ => simp at hr
      | cond1 hr _ => simp at hr
  | cons b r ih =>
    cases b with
    | false => exact ⟨0, r, rfl⟩
    | true =>
      cases h with
      | loopE h6 => simp at h6
      | loopS _ hb hl =>
        obtain ⟨e, -⟩ := runs_eq hb (body2b_true r a1 o a4 a5 a7 a8 a9 a10 N)
        subst e
        obtain ⟨m, rest, e⟩ := ih (true :: o) (N + 1) hl
        exact ⟨m + 1, rest, by simp [e, unary, List.replicate_succ]⟩

lemma s3_loop_inv : ∀ (r a1 o a4 a5 a7 a8 a9 a10 : Str) (N : ℕ) {τ : State} {mm : ℕ},
    Exec (.loop 6 body3) (st r a1 o (rep N) a4 a5 [true] a7 a8 a9 a10) τ mm →
    ∃ y rest, r = E y ++ rest
  | [], a1, o, a4, a5, a7, a8, a9, a10, N, τ, mm, h => by
    exfalso
    cases h with
    | loopE h6 => simp at h6
    | loopS _ hb _ =>
      unfold body3 at hb
      cases hb with
      | condE _ hd => exact not_exec_diverge hd
      | cond0 hr _ => simp at hr
      | cond1 hr _ => simp at hr
  | false :: r, a1, o, a4, a5, a7, a8, a9, a10, N, τ, mm, h => ⟨[], r, rfl⟩
  | [true], a1, o, a4, a5, a7, a8, a9, a10, N, τ, mm, h => by
    exfalso
    cases h with
    | loopE h6 => simp at h6
    | loopS _ hb _ =>
      unfold body3 at hb
      cases hb with
      | condE hr _ => simp at hr
      | cond0 hr _ => simp at hr
      | cond1 hr hc =>
        cases hc with
        | seq h1 h2 =>
          obtain ⟨e, -⟩ := runs_eq h1 (copyOut_runs true true [] a1 o a4 a5 [true] a7 a8 a9 a10 N)
          subst e
          cases h2 with
          | condE _ hd => exact not_exec_diverge hd
          | cond0 hr _ => simp at hr
          | cond1 hr _ => simp at hr
  | true :: b :: r, a1, o, a4, a5, a7, a8, a9, a10, N, τ, mm, h => by
    cases h with
    | loopE h6 => simp at h6
    | loopS _ hb hl =>
      obtain ⟨e, -⟩ := runs_eq hb (body3_bit b r a1 o a4 a5 a7 a8 a9 a10 N)
      subst e
      obtain ⟨y, rest, e⟩ := s3_loop_inv r _ _ _ _ _ _ _ _ _ hl
      exact ⟨b :: y, rest, by simp [e, E_cons]⟩

lemma s4_loop_inv : ∀ (r a1 o a4 a5 a7 a8 a9 a10 : Str) (N : ℕ) {τ : State} {mm : ℕ},
    Exec (.loop 6 body4) (st r a1 o (rep N) a4 a5 [true] a7 a8 a9 a10) τ mm →
    ∃ y rest, r = E y ++ rest
  | [], a1, o, a4, a5, a7, a8, a9, a10, N, τ, mm, h => by
    exfalso
    cases h with
    | loopE h6 => simp at h6
    | loopS _ hb _ =>
      unfold body4 at hb
      cases hb with
      | condE _ hd => exact not_exec_diverge hd
      | cond0 hr _ => simp at hr
      | cond1 hr _ => simp at hr
  | false :: r, a1, o, a4, a5, a7, a8, a9, a10, N, τ, mm, h => ⟨[], r, rfl⟩
  | [true], a1, o, a4, a5, a7, a8, a9, a10, N, τ, mm, h => by
    exfalso
    cases h with
    | loopE h6 => simp at h6
    | loopS _ hb _ =>
      unfold body4 at hb
      cases hb with
      | condE hr _ => simp at hr
      | cond0 hr _ => simp at hr
      | cond1 hr hc =>
        cases hc with
        | seq h1 h2 =>
          obtain ⟨e, -⟩ := runs_eq h1 (copyOutB_runs true true [] a1 o a4 a5 [true] a7 a8 a9 a10 N)
          subst e
          cases h2 with
          | condE _ hd => exact not_exec_diverge hd
          | cond0 hr _ => simp at hr
          | cond1 hr _ => simp at hr
  | true :: b :: r, a1, o, a4, a5, a7, a8, a9, a10, N, τ, mm, h => by
    cases h with
    | loopE h6 => simp at h6
    | loopS _ hb hl =>
      obtain ⟨e, -⟩ := runs_eq hb (body4_bit b r a1 o a4 a5 a7 a8 a9 a10 N)
      subst e
      obtain ⟨y, rest, e⟩ := s4_loop_inv r _ _ _ _ _ _ _ _ _ hl
      exact ⟨b :: y, rest, by simp [e, E_cons]⟩

lemma s5_inv (w a1 a2 a3 a4 a5 a6 a7 a9 a10 : Str) (M : ℕ) {τ : State} {mm : ℕ}
    (h : Exec s5 (st w a1 a2 a3 a4 a5 a6 a7 (rep M) a9 a10) τ mm) : w.length ≤ M := by
  unfold s5 at h
  induction w generalizing a5 M mm with
  | nil => simp
  | cons b w ih =>
    cases h with
    | loopE h0 => simp at h0
    | loopS _ hb hl =>
      cases M with
      | zero =>
        exfalso
        unfold body5 at hb
        cases hb with
        | seq hc _ =>
          cases hc with
          | condE _ hd => exact not_exec_diverge hd
          | cond0 hr _ => simp at hr
          | cond1 hr _ => simp at hr
      | succ M =>
        obtain ⟨e, -⟩ := runs_eq hb (body5_runs b w a1 a2 a3 a4 a5 a6 a7 a9 a10 M)
        subst e
        have := ih (b :: a5) M hl
        simp; omega

/-! ### The fast lane up to the interpretation step -/

/-- The state in which the fast lane calls the interpreter. -/
def evalState (m M : ℕ) (y1 y2 w : Str) : State :=
  st (y1 ++ (E y2 ++ w)) [] (preStr m M y1 y2).reverse
    (rep (preStr m M y1 y2).length) [] [] [] [] [] [] []

/-- Remaining commands after the first parsing loop. -/
def tail2 (g : ℕ) : Cmd :=
  .seq s2b (.seq s3 (.seq s4 (.seq s5 (.seq s5c (.seq s6a (.seq s6b (.seq .eval (s8 g))))))))

lemma special_eq (g : ℕ) : special g = .seq (.pop 0) (.seq s2 (tail2 g)) := rfl

lemma pop0_runs (b : Bool) (r : Str) :
    Runs (.pop 0) (st (b :: r) [] [] [] [] [] [] [] [] [] []) 1
      (st r [] [] (rep 0) [] [] [] [] (rep 0) [] []) :=
  Runs.plain' (by decide) (by simp [Cmd.run]) (by decide)

lemma after_s2 (m : ℕ) (rest : Str) :
    Runs s2 (st (unary m ++ rest) [] [] (rep 0) [] [] [] [] (rep 0) [] [])
      (6 * m + 8)
      (st rest [] (unary m).reverse (rep (m + 1)) [] [] [] [] (rep m) [] []) := by
  have h := s2_runs m rest [] [] [] [] [] [] [] 0 0
  simpa using h

lemma after_s2b (m M : ℕ) (rest : Str) :
    Runs s2b (st (unary M ++ rest) [] (unary m).reverse (rep (m + 1)) [] [] [] [] (rep m) [] [])
      (6 * M + 8)
      (st rest [] ((unary M).reverse ++ (unary m).reverse) (rep (m + 1 + (M + 1)))
        [] [] [] [] (rep m) [] []) :=
  s2b_runs M rest [] (unary m).reverse [] [] [] (rep m) [] [] (m + 1)

lemma after_s3 (m M : ℕ) (y1 rest : Str) :
    Runs s3 (st (E y1 ++ rest) [] ((unary M).reverse ++ (unary m).reverse)
        (rep (m + 1 + (M + 1))) [] [] [] [] (rep m) [] [])
      (10 * y1.length + 8)
      (st rest [] ((E y1).reverse ++ ((unary M).reverse ++ (unary m).reverse))
        (rep (m + 1 + (M + 1) + (E y1).length)) y1.reverse [] [] [] (rep m) [] []) := by
  have h := s3_runs y1 rest [] ((unary M).reverse ++ (unary m).reverse) [] [] [] (rep m) [] []
    (m + 1 + (M + 1))
  simpa using h

lemma after_s4 (m M : ℕ) (y1 y2 w : Str) :
    Runs s4 (st (E y2 ++ w) [] ((E y1).reverse ++ ((unary M).reverse ++ (unary m).reverse))
        (rep (m + 1 + (M + 1) + (E y1).length)) y1.reverse [] [] [] (rep m) [] [])
      (11 * y2.length + 9)
      (st w [] (preStr m M y1 y2).reverse (rep (preStr m M y1 y2).length)
        y1.reverse (E y2).reverse [] [] (rep m) [] []) := by
  have h := s4_runs y2 w [] ((E y1).reverse ++ ((unary M).reverse ++ (unary m).reverse))
    y1.reverse [] [] (rep m) [] [] (m + 1 + (M + 1) + (E y1).length)
  have e1 : (preStr m M y1 y2).reverse =
      (E y2).reverse ++ ((E y1).reverse ++ ((unary M).reverse ++ (unary m).reverse)) := by
    simp [preStr]
  have e2 : (preStr m M y1 y2).length
      = m + 1 + (M + 1) + (E y1).length + (E y2).length := by
    rw [preStr_length, E_length, E_length]; ring
  rw [e1, e2]
  simpa using h

lemma after_s5 (m M : ℕ) (y1 y2 w : Str) (hw : w.length ≤ m) :
    Runs s5 (st w [] (preStr m M y1 y2).reverse (rep (preStr m M y1 y2).length)
        y1.reverse (E y2).reverse [] [] (rep m) [] []) (6 * w.length + 1)
      (st [] [] (preStr m M y1 y2).reverse (rep (preStr m M y1 y2).length)
        y1.reverse (w.reverse ++ (E y2).reverse) [] [] (rep (m - w.length)) [] []) :=
  s5_runs w _ _ _ _ _ _ _ _ _ m hw

lemma after_s5c (m M : ℕ) (y1 y2 w : Str) :
    Runs s5c (st [] [] (preStr m M y1 y2).reverse (rep (preStr m M y1 y2).length)
        y1.reverse (w.reverse ++ (E y2).reverse) [] [] (rep (m - w.length)) [] []) (2 * m + 1)
      (st [] [] (preStr m M y1 y2).reverse (rep (preStr m M y1 y2).length)
        y1.reverse (w.reverse ++ (E y2).reverse) [] [] [] [] []) := by
  have h := clear_8 (rep (m - w.length)) [] [] (preStr m M y1 y2).reverse
    (rep (preStr m M y1 y2).length) y1.reverse (w.reverse ++ (E y2).reverse) [] [] [] []
  exact h.mono (by rw [List.length_replicate]; omega)

lemma after_s6a (m M : ℕ) (y1 y2 w : Str) :
    Runs s6a (st [] [] (preStr m M y1 y2).reverse (rep (preStr m M y1 y2).length)
        y1.reverse (w.reverse ++ (E y2).reverse) [] [] [] [] [])
      (4 * (w.length + (E y2).length) + 1)
      (st (E y2 ++ w) [] (preStr m M y1 y2).reverse (rep (preStr m M y1 y2).length)
        y1.reverse [] [] [] [] [] []) := by
  have h := move_5_0 (w.reverse ++ (E y2).reverse) [] [] (preStr m M y1 y2).reverse
    (rep (preStr m M y1 y2).length) y1.reverse [] [] [] [] []
  have e : (w.reverse ++ (E y2).reverse).reverse ++ [] = E y2 ++ w := by simp
  rw [e] at h
  exact h.mono (by simp)

lemma after_s6b (m M : ℕ) (y1 y2 w : Str) :
    Runs s6b (st (E y2 ++ w) [] (preStr m M y1 y2).reverse (rep (preStr m M y1 y2).length)
        y1.reverse [] [] [] [] [] []) (4 * y1.length + 1) (evalState m M y1 y2 w) := by
  have h := move_4_0 y1.reverse (E y2 ++ w) [] (preStr m M y1 y2).reverse
    (rep (preStr m M y1 y2).length) [] [] [] [] [] []
  rw [List.reverse_reverse] at h
  exact h.mono (by simp)

/-- Duration of the accepting phase. -/
def acceptTime (g N : ℕ) : ℕ := 16 * g * N ^ g + 4 * N ^ g + 8 * N + 20

lemma accept_runs (g : ℕ) (pre : Str) (hpre : 1 ≤ pre.length) :
    ∃ τ, Runs (accept g) (st [] [] pre.reverse (rep pre.length) [] [] [] [] [] [] [])
        (acceptTime g pre.length) τ ∧ τ 1 = outStr g pre := by
  have h1 := move_3_4 (rep pre.length) [] [] pre.reverse [] [] [] [] [] [] []
  have e1 : (rep pre.length).reverse ++ [] = rep pre.length := by simp [rep]
  rw [e1] at h1
  have h2 : Runs (.push 5 true)
      (st [] [] pre.reverse [] (rep pre.length) [] [] [] [] [] []) 1
      (st [] [] pre.reverse [] (rep pre.length) (rep 1) [] [] [] [] []) :=
    Runs.plain' (by decide) (by simp [Cmd.run, rep]) (by decide)
  have h3 := powN_runs_one g pre.length pre.length hpre le_rfl [] [] pre.reverse [] [] [] []
  have h4 := move_5_1 (rep (pre.length ^ g)) [] [] pre.reverse [] (rep pre.length) [] [] [] [] []
  have h5 := move_2_1 pre.reverse [] ((rep (pre.length ^ g)).reverse ++ []) []
    (rep pre.length) [] [] [] [] [] []
  have e5 : pre.reverse.reverse ++ ((rep (pre.length ^ g)).reverse ++ []) = outStr g pre := by
    simp [outStr, rep]
  rw [e5] at h5
  refine ⟨_, Runs.mono (h1.seq (h2.seq (h3.seq (h4.seq h5)))) ?_, rfl⟩
  simp only [List.length_replicate, List.length_reverse, acceptTime]
  omega

/-- Analysis of `eval` followed by the final test. -/
lemma eval_s8 (g m M : ℕ) (y1 y2 w : Str) {c : Cmd} {w0 : Str}
    (hdec : y1 ++ (E y2 ++ w) = c.enc ++ w0) {τv : State} {mv : ℕ}
    (hv : Exec c (initState w0) τv mv) :
    (τv 1 = [true] → ∃ τ, τ 1 = outStr g (preStr m M y1 y2) ∧
        Runs (.seq .eval (s8 g)) (evalState m M y1 y2 w)
          (mv + (y1 ++ (E y2 ++ w)).length + 10 + acceptTime g (preStr m M y1 y2).length) τ) ∧
      (τv 1 ≠ [true] → ∃ τ, τ 1 = [] ∧
        ∃ T, Runs (.seq .eval (s8 g)) (evalState m M y1 y2 w) T τ) := by
  have hev : Runs .eval (evalState m M y1 y2 w) (mv + (y1 ++ (E y2 ++ w)).length + 1)
      (st [] (τv 1) (preStr m M y1 y2).reverse (rep (preStr m M y1 y2).length)
        [] [] [] [] [] [] []) := by
    refine ⟨_, le_rfl, ?_⟩
    have h := Exec.eval (σ := evalState m M y1 y2 w) (c := c) (w := w0)
      (by simpa [evalState] using hdec) hv
    simpa [evalState] using h
  by_cases hacc : τv 1 = [true]
  · refine ⟨fun _ => ?_, fun h => absurd hacc h⟩
    obtain ⟨τ, hτ, hτ1⟩ := accept_runs g (preStr m M y1 y2) (by rw [preStr_length]; omega)
    refine ⟨τ, hτ1, ?_⟩
    rw [hacc] at hev
    have h1 : Runs (.pop 1) (st [] [true] (preStr m M y1 y2).reverse
        (rep (preStr m M y1 y2).length) [] [] [] [] [] [] []) 1
        (st [] [] (preStr m M y1 y2).reverse
        (rep (preStr m M y1 y2).length) [] [] [] [] [] [] []) :=
      Runs.plain' (by decide) (by simp [Cmd.run]) (by decide)
    have hs8 : Runs (s8 g) (st [] [true] (preStr m M y1 y2).reverse
        (rep (preStr m M y1 y2).length) [] [] [] [] [] [] []) _ τ :=
      Runs.cond1 (l := []) (by simp) (h1.seq (Runs.condE (by simp) hτ))
    exact Runs.mono (hev.seq hs8) (by omega)
  · refine ⟨fun h => absurd h hacc, fun _ => ⟨st [] [] (preStr m M y1 y2).reverse
        (rep (preStr m M y1 y2).length) [] [] [] [] [] [] [], rfl, ?_⟩⟩
    cases hl : τv 1 with
    | nil =>
      rw [hl] at hev
      exact ⟨_, hev.seq (Runs.condE (by simp) (clear_1 [] _ _ _ _ _ _ _ _ _ _))⟩
    | cons b l =>
      rw [hl] at hev hacc
      cases b with
      | false =>
        exact ⟨_, hev.seq (Runs.cond0 (by simp; rfl) (clear_1 (false :: l) _ _ _ _ _ _ _ _ _ _))⟩
      | true =>
        cases l with
        | nil => exact absurd rfl hacc
        | cons b' l' =>
          have h1 : Runs (.pop 1) (st [] (true :: b' :: l') (preStr m M y1 y2).reverse
              (rep (preStr m M y1 y2).length) [] [] [] [] [] [] []) 1
              (st [] (b' :: l') (preStr m M y1 y2).reverse
              (rep (preStr m M y1 y2).length) [] [] [] [] [] [] []) :=
            Runs.plain' (by decide) (by simp [Cmd.run]) (by decide)
          have h2 := clear_1 (b' :: l') [] (preStr m M y1 y2).reverse
            (rep (preStr m M y1 y2).length) [] [] [] [] [] [] []
          cases b' with
          | false =>
            exact ⟨_, hev.seq (Runs.cond1 (by simp; rfl)
              (h1.seq (Runs.cond0 (by simp; rfl) h2)))⟩
          | true =>
            exact ⟨_, hev.seq (Runs.cond1 (by simp; rfl)
              (h1.seq (Runs.cond1 (by simp; rfl) h2)))⟩

/-- Time of the fast lane before the interpretation step. -/
def parseTime (N W : ℕ) : ℕ := 17 * N + 10 * W + 60

/-- The whole fast lane, given the behaviour after parsing. -/
lemma special_runs (g : ℕ) (b : Bool) (m M : ℕ) (y1 y2 w : Str) (hw : w.length ≤ m) {T : ℕ}
    {τ : State} (h : Runs (.seq .eval (s8 g)) (evalState m M y1 y2 w) T τ) :
    Runs (special g) (st (b :: (preStr m M y1 y2 ++ w)) [] [] [] [] [] [] [] [] [] [])
      (parseTime (preStr m M y1 y2).length w.length + T) τ := by
  have h0 := pop0_runs b (preStr m M y1 y2 ++ w)
  have e : preStr m M y1 y2 ++ w = unary m ++ (unary M ++ (E y1 ++ (E y2 ++ w))) := by
    simp [preStr]
  have h2 := after_s2 m (unary M ++ (E y1 ++ (E y2 ++ w)))
  rw [← e] at h2
  rw [special_eq]
  refine Runs.mono (h0.seq (h2.seq ((after_s2b m M (E y1 ++ (E y2 ++ w))).seq
    ((after_s3 m M y1 (E y2 ++ w)).seq ((after_s4 m M y1 y2 w).seq
    ((after_s5 m M y1 y2 w hw).seq ((after_s5c m M y1 y2 w).seq ((after_s6a m M y1 y2 w).seq
      ((after_s6b m M y1 y2 w).seq h))))))))) ?_
  rw [preStr_length, E_length]
  unfold parseTime
  omega

/-- Inversion: if the fast lane halts, its program is well formed and the interpreted program
halts. -/
lemma special_inv (g : ℕ) (b : Bool) (r : Str) {τ : State} {mm : ℕ}
    (h : Exec (special g) (st (b :: r) [] [] [] [] [] [] [] [] [] []) τ mm) :
    ∃ m M y1 y2 w, r = preStr m M y1 y2 ++ w ∧ w.length ≤ m ∧ ∃ c w0 τv mv,
      y1 ++ (E y2 ++ w) = c.enc ++ w0 ∧ Exec c (initState w0) τv mv := by
  rw [special_eq] at h
  cases h with
  | seq hp h =>
  obtain ⟨e, -⟩ := runs_eq hp (pop0_runs b r)
  subst e
  cases h with
  | seq h2 h =>
  obtain ⟨m, rest0, e⟩ : ∃ m rest, r = unary m ++ rest := by
    unfold s2 at h2
    cases h2 with
    | seq hpush hloop =>
      obtain ⟨e, -⟩ := runs_eq hpush (pushFlag _ _ _ _ _ _ _ _ _ _)
      subst e
      exact s2_loop_inv _ _ _ _ _ _ _ _ _ _ hloop
  subst e
  obtain ⟨e, -⟩ := runs_eq h2 (after_s2 m rest0)
  subst e
  unfold tail2 at h
  cases h with
  | seq h2b h =>
  obtain ⟨M, rest, e⟩ : ∃ M rest, rest0 = unary M ++ rest := by
    unfold s2b at h2b
    cases h2b with
    | seq hpush hloop =>
      obtain ⟨e, -⟩ := runs_eq hpush (pushFlag _ _ _ _ _ _ _ _ _ _)
      subst e
      exact s2b_loop_inv _ _ _ _ _ _ _ _ _ _ hloop
  subst e
  obtain ⟨e, -⟩ := runs_eq h2b (after_s2b m M rest)
  subst e
  cases h with
  | seq h3 h =>
  obtain ⟨y1, rest1, e⟩ : ∃ y rest1, rest = E y ++ rest1 := by
    unfold s3 at h3
    cases h3 with
    | seq hpush hloop =>
      obtain ⟨e, -⟩ := runs_eq hpush (pushFlag _ _ _ _ _ _ _ _ _ _)
      subst e
      exact s3_loop_inv _ _ _ _ _ _ _ _ _ _ hloop
  subst e
  obtain ⟨e, -⟩ := runs_eq h3 (after_s3 m M y1 rest1)
  subst e
  cases h with
  | seq h4 h =>
  obtain ⟨y2, w, e⟩ : ∃ y w, rest1 = E y ++ w := by
    unfold s4 at h4
    cases h4 with
    | seq hpush hloop =>
      obtain ⟨e, -⟩ := runs_eq hpush (pushFlag _ _ _ _ _ _ _ _ _ _)
      subst e
      exact s4_loop_inv _ _ _ _ _ _ _ _ _ _ hloop
  subst e
  obtain ⟨e, -⟩ := runs_eq h4 (after_s4 m M y1 y2 w)
  subst e
  cases h with
  | seq h5 h =>
  have hw : w.length ≤ m := s5_inv _ _ _ _ _ _ _ _ _ _ _ h5
  refine ⟨m, M, y1, y2, w, by simp [preStr], hw, ?_⟩
  obtain ⟨e, -⟩ := runs_eq h5 (after_s5 m M y1 y2 w hw)
  subst e
  cases h with
  | seq h5c h =>
  obtain ⟨e, -⟩ := runs_eq h5c (after_s5c m M y1 y2 w)
  subst e
  cases h with
  | seq h6 h =>
  obtain ⟨e, -⟩ := runs_eq h6 (after_s6a m M y1 y2 w)
  subst e
  cases h with
  | seq h7 h =>
  obtain ⟨e, -⟩ := runs_eq h7 (after_s6b m M y1 y2 w)
  subst e
  cases h with
  | seq h8 _ =>
  cases h8 with
  | eval h0 hx =>
    rw [evalState, st_0] at h0
    exact ⟨_, _, _, _, h0, hx⟩

end V

end KtHardness
