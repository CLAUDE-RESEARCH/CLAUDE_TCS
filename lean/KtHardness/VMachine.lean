import KtHardness.Macros

/-!
# A universal machine `V = V_{g,κ,e}` with a fast lane

`vCmd g κ e` is a command with three modes, selected by the first bits of its program:
* `1 p`   : run the universal machine on `p`, then wait for more than `κ |x|^e` steps
  (`x` = output);
* `0 1 y` : print `y` (takes `8 |y| + O(1)` steps);
* `0 0 r` : fast lane. `r` must be of the form `1^m 0 1^M 0 E(y₁) E(y₂) w` with `|w| ≤ m`; the
  universal machine is run on `y₁ ++ E(y₂) ++ w`, and if the output is `1`, the machine prints
  `pre ++ 1^{|pre|^g}` where `pre = 1^m 0 1^M 0 E(y₁) E(y₂)`.
-/

namespace KtHardness

open P

/-- Self-delimiting encoding of a string. -/
def E (y : Str) : Str := encBits y ++ [false]

@[simp] lemma E_length (y : Str) : (E y).length = 2 * y.length + 1 := by simp [E]

lemma E_cons (b : Bool) (y : Str) : E (b :: y) = true :: b :: E y := by simp [E]
lemma E_nil : E [] = [false] := rfl

lemma E_inj {y y' r r' : Str} (h : E y ++ r = E y' ++ r') : y = y' ∧ r = r' := by
  induction y generalizing y' with
  | nil =>
    cases y' with
    | nil => simpa [E] using h
    | cons b y' => simp [E] at h
  | cons b y ih =>
    cases y' with
    | nil => simp [E] at h
    | cons b' y' =>
      simp only [E, encBits_cons, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := ih (by simpa [E] using h.2)
      exact ⟨by rw [h.1, h1], h2⟩

/-- Public part of an instance. -/
def preStr (m M : ℕ) (y1 y2 : Str) : Str := unary m ++ (unary M ++ (E y1 ++ E y2))

lemma preStr_length (m M : ℕ) (y1 y2 : Str) :
    (preStr m M y1 y2).length = m + M + 2 * y1.length + 2 * y2.length + 4 := by
  simp [preStr, unary]; omega

lemma preStr_inj {m m' M M' : ℕ} {y1 y1' y2 y2' : Str}
    (h : preStr m M y1 y2 = preStr m' M' y1' y2') :
    m = m' ∧ M = M' ∧ y1 = y1' ∧ y2 = y2' := by
  obtain ⟨h1, h2⟩ := unary_inj h
  obtain ⟨h1', h2'⟩ := unary_inj h2
  obtain ⟨h3, h4⟩ := E_inj h2'
  obtain ⟨h5, -⟩ := E_inj (r := []) (r' := []) (by simpa using h4)
  exact ⟨h1, h1', h3, h5⟩

/-- Output of the fast lane. -/
def outStr (g : ℕ) (pre : Str) : Str := pre ++ rep (pre.length ^ g)

@[simp] lemma outStr_length (g : ℕ) (pre : Str) :
    (outStr g pre).length = pre.length + pre.length ^ g := by
  simp [outStr]

lemma outStr_inj {g : ℕ} {pre pre' : Str} (h : outStr g pre = outStr g pre') : pre = pre' := by
  have hlen := congrArg List.length h
  simp only [outStr_length] at hlen
  have : pre.length = pre'.length := by
    rcases lt_trichotomy pre.length pre'.length with hl | hl | hl
    · have := Nat.pow_le_pow_left hl.le g; omega
    · exact hl
    · have := Nat.pow_le_pow_left hl.le g; omega
  exact (List.append_inj h this).1

namespace V

open Mac

/-! ### The program -/

/-- An infinite loop. -/
def diverge : Cmd := .seq (.push 7 true) (.loop 7 .skip)

/-- Move the top symbol (known to be `b`) of stack 0 to the output buffer (stack 2), and count. -/
def copyOut (b : Bool) : Cmd := .seq (.pop 0) (.seq (.push 2 b) (.push 3 true))

def copyOutB (b : Bool) : Cmd := .seq (copyOut b) (.push 5 b)

def body2 : Cmd :=
  .cond 0 diverge (.seq (copyOut false) (.pop 6)) (.seq (copyOut true) (.push 8 true))

def body2b : Cmd := .cond 0 diverge (.seq (copyOut false) (.pop 6)) (copyOut true)

def body3 : Cmd :=
  .cond 0 diverge (.seq (copyOut false) (.pop 6))
    (.seq (copyOut true)
      (.cond 0 diverge (.seq (copyOut false) (.push 4 false)) (.seq (copyOut true) (.push 4 true))))

def body4 : Cmd :=
  .cond 0 diverge (.seq (copyOutB false) (.pop 6))
    (.seq (copyOutB true) (.cond 0 diverge (copyOutB false) (copyOutB true)))

def body5 : Cmd := .seq (.cond 8 diverge diverge (.pop 8)) (move 0 5)

def s2 : Cmd := .seq (.push 6 true) (.loop 6 body2)
def s2b : Cmd := .seq (.push 6 true) (.loop 6 body2b)
def s3 : Cmd := .seq (.push 6 true) (.loop 6 body3)
def s4 : Cmd := .seq (.push 6 true) (.loop 6 body4)
def s5 : Cmd := .loop 0 body5
def s5c : Cmd := .loop 8 (.pop 8)
def s6a : Cmd := .loop 5 (move 5 0)
def s6b : Cmd := .loop 4 (move 4 0)

def accept (g : ℕ) : Cmd :=
  .seq (.loop 3 (move 3 4)) (.seq (.push 5 true) (.seq (powN g)
    (.seq (.loop 5 (move 5 1)) (.loop 2 (move 2 1)))))
def reject : Cmd := .loop 1 (.pop 1)
def s8 (g : ℕ) : Cmd := .cond 1 reject reject (.seq (.pop 1) (.cond 1 (accept g) reject reject))

/-- Fast lane. -/
def special (g : ℕ) : Cmd :=
  .seq (.pop 0) (.seq s2 (.seq s2b (.seq s3 (.seq s4 (.seq s5 (.seq s5c (.seq s6a (.seq s6b
    (.seq .eval (s8 g))))))))))

/-- Literal printing. -/
def literal : Cmd := .seq (.pop 0) (.seq (.loop 0 (move 0 7)) (.loop 7 (move 7 1)))

def delayBody : Cmd := .seq (move 1 8) (.push 4 true)

/-- Do nothing for `k + 1` steps. -/
def skipN : ℕ → Cmd
  | 0 => .skip
  | k + 1 => .seq .skip (skipN k)

/-- Wait for more than `κ |x|^e` steps, where `x` is the contents of stack 1. -/
def delay (κ e : ℕ) : Cmd :=
  .seq (.loop 1 delayBody) (.seq (.push 5 true) (.seq (powN e)
    (.seq (.loop 5 (.seq (.pop 5) (skipN κ)))
      (.seq (.loop 4 (.pop 4)) (.loop 8 (move 8 1))))))

/-- Universal mode. -/
def univ (κ e : ℕ) : Cmd := .seq (.pop 0) (.seq .eval (delay κ e))

/-- The machine. -/
def vCmd (g κ e : ℕ) : Cmd :=
  .cond 0 .skip (.seq (.pop 0) (.cond 0 .skip (special g) literal)) (univ κ e)

/-! ### Divergence -/

lemma exec_loop_skip {σ τ : State} {m : ℕ} (h : Exec (.loop 7 .skip) σ τ m) : σ 7 = [] := by
  generalize hc : Cmd.loop 7 .skip = c at h
  induction h with
  | loopE hr => cases hc; exact hr
  | loopS hr h1 _ _ ih2 =>
    cases hc
    cases h1
    exact ih2 rfl
  | skip => cases hc
  | push => cases hc
  | pop => cases hc
  | seq => cases hc
  | condE => cases hc
  | cond0 => cases hc
  | cond1 => cases hc
  | eval => cases hc
  | evalT => cases hc

lemma not_exec_diverge {σ τ : State} {m : ℕ} : ¬ Exec diverge σ τ m := by
  intro h
  cases h with
  | seq h1 h2 =>
    cases h1
    have := exec_loop_skip h2
    simp at this

/-! ### Moving stacks -/

lemma move_5_0 (l a0 a1 a2 a3 a4 a6 a7 a8 a9 a10 : Str) :
    Runs (.loop 5 (move 5 0)) (st a0 a1 a2 a3 a4 l a6 a7 a8 a9 a10) (4 * l.length + 1)
      (st (l.reverse ++ a0) a1 a2 a3 a4 [] a6 a7 a8 a9 a10) := by
  simpa using moveLoop_runs (by decide : (5 : ℕ) ≠ 0) l (st a0 a1 a2 a3 a4 l a6 a7 a8 a9 a10) rfl

lemma move_4_0 (l a0 a1 a2 a3 a5 a6 a7 a8 a9 a10 : Str) :
    Runs (.loop 4 (move 4 0)) (st a0 a1 a2 a3 l a5 a6 a7 a8 a9 a10) (4 * l.length + 1)
      (st (l.reverse ++ a0) a1 a2 a3 [] a5 a6 a7 a8 a9 a10) := by
  simpa using moveLoop_runs (by decide : (4 : ℕ) ≠ 0) l (st a0 a1 a2 a3 l a5 a6 a7 a8 a9 a10) rfl

lemma move_3_4 (l a0 a1 a2 a4 a5 a6 a7 a8 a9 a10 : Str) :
    Runs (.loop 3 (move 3 4)) (st a0 a1 a2 l a4 a5 a6 a7 a8 a9 a10) (4 * l.length + 1)
      (st a0 a1 a2 [] (l.reverse ++ a4) a5 a6 a7 a8 a9 a10) := by
  simpa using moveLoop_runs (by decide : (3 : ℕ) ≠ 4) l (st a0 a1 a2 l a4 a5 a6 a7 a8 a9 a10) rfl

lemma move_5_1 (l a0 a1 a2 a3 a4 a6 a7 a8 a9 a10 : Str) :
    Runs (.loop 5 (move 5 1)) (st a0 a1 a2 a3 a4 l a6 a7 a8 a9 a10) (4 * l.length + 1)
      (st a0 (l.reverse ++ a1) a2 a3 a4 [] a6 a7 a8 a9 a10) := by
  simpa using moveLoop_runs (by decide : (5 : ℕ) ≠ 1) l (st a0 a1 a2 a3 a4 l a6 a7 a8 a9 a10) rfl

lemma move_2_1 (l a0 a1 a3 a4 a5 a6 a7 a8 a9 a10 : Str) :
    Runs (.loop 2 (move 2 1)) (st a0 a1 l a3 a4 a5 a6 a7 a8 a9 a10) (4 * l.length + 1)
      (st a0 (l.reverse ++ a1) [] a3 a4 a5 a6 a7 a8 a9 a10) := by
  simpa using moveLoop_runs (by decide : (2 : ℕ) ≠ 1) l (st a0 a1 l a3 a4 a5 a6 a7 a8 a9 a10) rfl

lemma move_0_7 (l a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Str) :
    Runs (.loop 0 (move 0 7)) (st l a1 a2 a3 a4 a5 a6 a7 a8 a9 a10) (4 * l.length + 1)
      (st [] a1 a2 a3 a4 a5 a6 (l.reverse ++ a7) a8 a9 a10) := by
  simpa using moveLoop_runs (by decide : (0 : ℕ) ≠ 7) l (st l a1 a2 a3 a4 a5 a6 a7 a8 a9 a10) rfl

lemma move_7_1 (l a0 a1 a2 a3 a4 a5 a6 a8 a9 a10 : Str) :
    Runs (.loop 7 (move 7 1)) (st a0 a1 a2 a3 a4 a5 a6 l a8 a9 a10) (4 * l.length + 1)
      (st a0 (l.reverse ++ a1) a2 a3 a4 a5 a6 [] a8 a9 a10) := by
  simpa using moveLoop_runs (by decide : (7 : ℕ) ≠ 1) l (st a0 a1 a2 a3 a4 a5 a6 l a8 a9 a10) rfl

lemma move_8_1 (l a0 a1 a2 a3 a4 a5 a6 a7 a9 a10 : Str) :
    Runs (.loop 8 (move 8 1)) (st a0 a1 a2 a3 a4 a5 a6 a7 l a9 a10) (4 * l.length + 1)
      (st a0 (l.reverse ++ a1) a2 a3 a4 a5 a6 a7 [] a9 a10) := by
  simpa using moveLoop_runs (by decide : (8 : ℕ) ≠ 1) l (st a0 a1 a2 a3 a4 a5 a6 a7 l a9 a10) rfl

lemma clear_1 (l a0 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Str) :
    Runs reject (st a0 l a2 a3 a4 a5 a6 a7 a8 a9 a10) (2 * l.length + 1)
      (st a0 [] a2 a3 a4 a5 a6 a7 a8 a9 a10) := by
  unfold reject
  simpa using clearLoop_runs 1 l (st a0 l a2 a3 a4 a5 a6 a7 a8 a9 a10) rfl

lemma clear_4 (l a0 a1 a2 a3 a5 a6 a7 a8 a9 a10 : Str) :
    Runs (.loop 4 (.pop 4)) (st a0 a1 a2 a3 l a5 a6 a7 a8 a9 a10) (2 * l.length + 1)
      (st a0 a1 a2 a3 [] a5 a6 a7 a8 a9 a10) := by
  simpa using clearLoop_runs 4 l (st a0 a1 a2 a3 l a5 a6 a7 a8 a9 a10) rfl

lemma clear_5 (l a0 a1 a2 a3 a4 a6 a7 a8 a9 a10 : Str) :
    Runs (.loop 5 (.pop 5)) (st a0 a1 a2 a3 a4 l a6 a7 a8 a9 a10) (2 * l.length + 1)
      (st a0 a1 a2 a3 a4 [] a6 a7 a8 a9 a10) := by
  simpa using clearLoop_runs 5 l (st a0 a1 a2 a3 a4 l a6 a7 a8 a9 a10) rfl

lemma clear_8 (l a0 a1 a2 a3 a4 a5 a6 a7 a9 a10 : Str) :
    Runs (.loop 8 (.pop 8)) (st a0 a1 a2 a3 a4 a5 a6 a7 l a9 a10) (2 * l.length + 1)
      (st a0 a1 a2 a3 a4 a5 a6 a7 [] a9 a10) := by
  simpa using clearLoop_runs 8 l (st a0 a1 a2 a3 a4 a5 a6 a7 l a9 a10) rfl

/-! ### Delay -/

lemma delay_loop1 (l a0 a2 a3 a5 a6 a7 a8 a9 a10 : Str) (A : ℕ) :
    Runs (.loop 1 delayBody) (st a0 l a2 a3 (rep A) a5 a6 a7 a8 a9 a10) (5 * l.length + 1)
      (st a0 [] a2 a3 (rep (A + l.length)) a5 a6 a7 (l.reverse ++ a8) a9 a10) := by
  induction l generalizing a8 A with
  | nil => exact Runs.loopE (by simp)
  | cons b l ih =>
    have h := ih (b :: a8) (A + 1)
    have e1 : A + 1 + l.length = A + (b :: l).length := by simp; omega
    have e2 : l.reverse ++ b :: a8 = (b :: l).reverse ++ a8 := by simp
    rw [e1, e2] at h
    refine Runs.mono (Runs.loopS (T := 4) (by simp) (Runs.plain' (by decide)
      (τ := st a0 l a2 a3 (rep (A + 1)) a5 a6 a7 (b :: a8) a9 a10) ?_ (by decide)) h)
      (by simp; omega)
    cases b <;> simp [delayBody, move, Cmd.run, rep, List.replicate_succ]

lemma skipN_exec (k : ℕ) (σ : State) : Exec (skipN k) σ σ (k + 1) := by
  induction k with
  | zero => exact .skip σ
  | succ k ih =>
    have h := Exec.seq (.skip σ) ih
    rwa [Nat.add_comm 1 (k + 1)] at h

lemma slow_5 (κ : ℕ) (l a0 a1 a2 a3 a4 a6 a7 a8 a9 a10 : Str) :
    Runs (.loop 5 (.seq (.pop 5) (skipN κ))) (st a0 a1 a2 a3 a4 l a6 a7 a8 a9 a10)
      ((κ + 3) * l.length + 1) (st a0 a1 a2 a3 a4 [] a6 a7 a8 a9 a10) := by
  induction l with
  | nil => exact Runs.loopE (by simp)
  | cons b l ih =>
    have h1 : Runs (.pop 5) (st a0 a1 a2 a3 a4 (b :: l) a6 a7 a8 a9 a10) 1
        (st a0 a1 a2 a3 a4 l a6 a7 a8 a9 a10) :=
      Runs.plain' (by decide) (by simp [Cmd.run]) (by decide)
    have h2 : Runs (skipN κ) (st a0 a1 a2 a3 a4 l a6 a7 a8 a9 a10) (κ + 1)
        (st a0 a1 a2 a3 a4 l a6 a7 a8 a9 a10) := ⟨_, le_rfl, skipN_exec κ _⟩
    refine Runs.mono (Runs.loopS (by simp) (h1.seq h2) ih) ?_
    simp only [List.length_cons]
    ring_nf
    omega

lemma slow_5_slow (κ k : ℕ) {σ τ : State} {m : ℕ} (hσ : σ 5 = rep k)
    (h : Exec (.loop 5 (.seq (.pop 5) (skipN κ))) σ τ m) : κ * k < m := by
  induction k generalizing σ m with
  | zero => have := exec_pos h; omega
  | succ k ih =>
    cases h with
    | loopE h0 => rw [hσ] at h0; simp [rep, List.replicate_succ] at h0
    | loopS _ h1 h2 =>
      cases h1 with
      | seq h3 h4 =>
        cases h3
        obtain ⟨e1, e2⟩ := h4.det (skipN_exec κ _)
        subst e1; subst e2
        have h5 : (Function.update σ 5 (σ 5).tail) 5 = rep k := by
          simp [hσ, rep, List.replicate_succ]
        have := ih h5 h2
        rw [Nat.mul_succ]
        omega

/-- Upper bound on the duration of the delay. -/
def delayTime (κ e l : ℕ) : ℕ := 16 * e * (l + 1) ^ e + (κ + 3) * l ^ e + 11 * l + 10

/-- The delay preserves the output and terminates. -/
lemma delay_runs (κ e : ℕ) (x : Str) :
    Runs (delay κ e) (st [] x [] [] [] [] [] [] [] [] []) (delayTime κ e x.length)
      (st [] x [] [] [] [] [] [] [] [] []) := by
  have h1 := delay_loop1 x [] [] [] [] [] [] [] [] [] 0
  rw [Nat.zero_add, List.append_nil] at h1
  have h2 : Runs (.push 5 true) (st [] [] [] [] (rep x.length) [] [] [] x.reverse [] []) 1
      (st [] [] [] [] (rep x.length) (rep 1) [] [] x.reverse [] []) :=
    Runs.plain' (by decide) (by simp [Cmd.run, rep]) (by decide)
  have h3 := powN_runs_one e x.length (x.length + 1) (by omega) (by omega)
    [] [] [] [] x.reverse [] []
  have h4 := slow_5 κ (rep (x.length ^ e)) [] [] [] [] (rep x.length) [] [] x.reverse [] []
  have h5 := clear_4 (rep x.length) [] [] [] [] [] [] [] x.reverse [] []
  have h6 := move_8_1 x.reverse [] [] [] [] [] [] [] [] [] []
  rw [List.reverse_reverse, List.append_nil] at h6
  refine Runs.mono (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq h6))))) ?_
  simp only [List.length_replicate, List.length_reverse, delayTime]
  omega

/-- The delay takes more than `κ |x|^e` steps. -/
lemma delay_slow {κ e : ℕ} {x : Str} {τ : State} {m : ℕ}
    (h : Exec (delay κ e) (st [] x [] [] [] [] [] [] [] [] []) τ m) :
    κ * x.length ^ e < m ∧ τ 1 = x := by
  have hres := runs_eq h (delay_runs κ e x)
  refine ⟨?_, by rw [hres.1]; rfl⟩
  unfold delay at h
  cases h with
  | seq h1 h =>
  have h1' := delay_loop1 x [] [] [] [] [] [] [] [] [] 0
  rw [Nat.zero_add, List.append_nil] at h1'
  obtain ⟨e1, -⟩ := runs_eq h1 h1'
  subst e1
  cases h with
  | seq h2 h =>
  have h2' : Runs (.push 5 true) (st [] [] [] [] (rep x.length) [] [] [] x.reverse [] []) 1
      (st [] [] [] [] (rep x.length) (rep 1) [] [] x.reverse [] []) :=
    Runs.plain' (by decide) (by simp [Cmd.run, rep]) (by decide)
  obtain ⟨e2, -⟩ := runs_eq h2 h2'
  subst e2
  cases h with
  | seq h3 h =>
  have h3' := powN_runs_one e x.length (x.length + 1) (by omega) (by omega)
    [] [] [] [] x.reverse [] []
  obtain ⟨e3, -⟩ := runs_eq h3 h3'
  subst e3
  cases h with
  | seq h4 h =>
  have := slow_5_slow κ (x.length ^ e) (by simp) h4
  omega

end V

end KtHardness
