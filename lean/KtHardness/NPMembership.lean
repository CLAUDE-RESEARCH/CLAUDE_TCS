import KtHardness.NPHardness

/-!
# `MINKT` is in NP, for every machine given by a command

The verifier runs the candidate program with the clocked interpreter `evalT` and compares the
output with the given string.
-/

namespace KtHardness

open P

namespace W

open Mac

/-! ### Output length is bounded by the running time -/

lemma run_output_le : ∀ (T : ℕ) (c : Cmd) (σ : State) (p : State × ℕ), run T c σ = some p →
    (p.1 1).length ≤ (σ 1).length + p.2
  | 0, c, σ, p, h => by simp [run] at h
  | T + 1, c, σ, p, h => by
    cases c with
    | skip => simp [run] at h; subst h; simp
    | push r b =>
      simp [run] at h; subst h
      by_cases hr : r = 1
      · subst hr; simp
      · simp only [Function.update_of_ne (Ne.symm hr)]; omega
    | pop r =>
      simp [run] at h; subst h
      by_cases hr : r = 1
      · subst hr; simp; omega
      · simp only [Function.update_of_ne (Ne.symm hr)]; omega
    | seq c d =>
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨p1, h1, p2, h2, h3⟩ := h
      split_ifs at h3 with h4
      cases h3
      have := run_output_le T c σ p1 h1
      have := run_output_le T d p1.1 p2 h2
      simp only; omega
    | cond r cE c0 c1 =>
      simp only [run] at h
      split at h <;>
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨p1, h1, h2⟩ := h
        cases h2
        have := run_output_le T _ σ p1 h1
        simp only; omega
    | loop r c =>
      simp only [run] at h
      split_ifs at h with h0
      · cases h; simp
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨p1, h1, p2, h2, h3⟩ := h
        split_ifs at h3 with h4
        cases h3
        have := run_output_le T c σ p1 h1
        have := run_output_le T _ p1.1 p2 h2
        simp only; omega
    | eval =>
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨cw, h1, p2, h2, h3⟩ := h
      split_ifs at h3 with h4
      cases h3
      have h5 := run_output_le T _ _ p2 h2
      have h6 : (initState cw.2 1).length = 0 := rfl
      simp only [Function.update_self]
      omega
    | evalT =>
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨cw, h1, h3⟩ := h
      split_ifs at h3 with h4
      cases h3
      simp only [Function.update_self]
      cases hr : clock (σ 2).length (run T cw.1 (initState cw.2)) with
      | none => simp [evalTOut]
      | some q =>
        unfold clock at hr
        rw [Option.bind_eq_some_iff] at hr
        obtain ⟨q', hq', hq''⟩ := hr
        split_ifs at hq'' with hK
        cases hq''
        have h5 := run_output_le T _ _ q hq'
        have h6 : (initState cw.2 1).length = 0 := rfl
        simp only [evalTOut, evalTTime, List.length_cons]
        omega

lemma output_length_le {c : Cmd} {σ τ : State} {m : ℕ} (h : Exec c σ τ m) :
    (τ 1).length ≤ (σ 1).length + m := run_output_le m c σ (τ, m) (run_of_exec h)

/-! ### The verifier -/

/-- Decode `E y` from stack 0 into (the reversal of) `y` on stack 2. -/
def bodyA : Cmd := .cond 0 (.pop 6) (.seq (.pop 0) (.pop 6)) (.seq (.pop 0) (move 0 2))
def sA : Cmd := .seq (.push 6 true) (.loop 6 bodyA)

/-- Parse a unary number from stack 4 onto stack `r`; stack 8 is a rejection flag. -/
def bodyU (r : ℕ) : Cmd :=
  .cond 4 (.seq (.push 8 true) (.pop 6)) (.seq (.pop 4) (.pop 6)) (.seq (.pop 4) (.push r true))
def sU (r : ℕ) : Cmd := .seq (.push 6 true) (.loop 6 (bodyU r))

/-- Move `w` back to stack 0, checking that it is not longer than stack 7. -/
def bodyF : Cmd := .seq (.cond 7 (.push 8 true) (.push 8 true) (.pop 7)) (move 3 0)
def sF : Cmd := .loop 3 bodyF

/-- Compare stacks 1 and 4; stack 8 is a rejection flag. -/
def bodyH : Cmd :=
  .cond 1 .skip
    (.cond 4 (.seq (.push 8 true) (.pop 1)) (.seq (.pop 4) (.pop 1)) (.seq (.push 8 true) (.pop 1)))
    (.cond 4 (.seq (.push 8 true) (.pop 1)) (.seq (.push 8 true) (.pop 1)) (.seq (.pop 4) (.pop 1)))
def compare : Cmd :=
  .seq (.loop 1 bodyH) (.seq (.cond 4 .skip (.push 8 true) (.push 8 true))
    (.cond 8 (.push 1 true) .skip .skip))

def proceed (c : Cmd) : Cmd :=
  .seq (.loop 5 (move 5 2)) (.seq (pushRev 0 c.enc.reverse) (.seq .evalT
    (.cond 1 .skip .skip (.seq (.pop 1) compare))))

/-- The verifier for `MINKT c.machine`. -/
def verCmd (c : Cmd) : Cmd :=
  .seq sA (.seq (.loop 0 (move 0 3)) (.seq (.loop 2 (move 2 4)) (.seq (sU 5) (.seq (sU 7)
    (.seq sF (.cond 8 (proceed c) .skip .skip))))))

/-! ### Verification of the parsing phases -/

lemma sA_loop (y : Str) (rest a1 a2 a3 a4 a5 a7 a8 a9 a10 : Str) :
    Runs (.loop 6 bodyA) (st (E y ++ rest) a1 a2 a3 a4 a5 [true] a7 a8 a9 a10)
      (6 * y.length + 5) (st rest a1 (y.reverse ++ a2) a3 a4 a5 [] a7 a8 a9 a10) := by
  induction y generalizing a2 with
  | nil =>
    have h1 : Runs bodyA (st (E [] ++ rest) a1 a2 a3 a4 a5 [true] a7 a8 a9 a10) 3
        (st rest a1 a2 a3 a4 a5 [] a7 a8 a9 a10) :=
      Runs.cond0 (l := rest) (by simp [E]) (Runs.plain' (by decide) (by simp [Cmd.run, E])
        (by decide))
    exact Runs.mono (Runs.loopS (by simp) h1 (Runs.loopE (by simp))) (by simp)
  | cons b y ih =>
    have h1 : Runs bodyA (st (E (b :: y) ++ rest) a1 a2 a3 a4 a5 [true] a7 a8 a9 a10) 5
        (st (E y ++ rest) a1 (b :: a2) a3 a4 a5 [true] a7 a8 a9 a10) := by
      refine Runs.cond1 (l := b :: (E y ++ rest)) (by simp [E_cons])
        (Runs.plain' (by decide) ?_ (by decide))
      cases b <;> simp [Cmd.run, move, E_cons]
    have h2 := ih (b :: a2)
    have e : y.reverse ++ b :: a2 = (b :: y).reverse ++ a2 := by simp
    rw [e] at h2
    exact Runs.mono (Runs.loopS (by simp) h1 h2) (by simp; omega)

lemma sA_runs (y w : Str) :
    Runs sA (st (E y ++ w) [] [] [] [] [] [] [] [] [] []) (6 * y.length + 6)
      (st w [] y.reverse [] [] [] [] [] [] [] []) := by
  have h1 : Runs (.push 6 true) (st (E y ++ w) [] [] [] [] [] [] [] [] [] []) 1
      (st (E y ++ w) [] [] [] [] [] [true] [] [] [] []) :=
    Runs.plain' (by decide) (by simp [Cmd.run]) (by decide)
  have h2 := sA_loop y w [] [] [] [] [] [] [] [] []
  rw [List.append_nil] at h2
  exact Runs.mono (h1.seq h2) (by omega)

/-- Every string is a unary number followed by a rest, or consists of ones only. -/
lemma unary_or_rep (l : Str) : (∃ n r, l = unary n ++ r) ∨ ∃ n, l = rep n := by
  induction l with
  | nil => exact Or.inr ⟨0, rfl⟩
  | cons b l ih =>
    cases b with
    | false => exact Or.inl ⟨0, l, rfl⟩
    | true =>
      rcases ih with ⟨n, r, h⟩ | ⟨n, h⟩
      · exact Or.inl ⟨n + 1, r, by simp [h, unary, List.replicate_succ]⟩
      · exact Or.inr ⟨n + 1, by simp [h, rep, List.replicate_succ]⟩

lemma unary_ne_rep (n k : ℕ) (r : Str) : unary n ++ r ≠ rep k := by
  intro h
  have : false ∈ rep k := by rw [← h]; simp [unary]
  simp [rep] at this

/-- Simultaneous treatment of the two parsing phases: stacks 5 and 7. -/
lemma sU5_good (n k : ℕ) (r a0 a1 a2 a3 a7 a8 a9 a10 : Str) :
    Runs (.loop 6 (bodyU 5)) (st a0 a1 a2 a3 (unary n ++ r) (rep k) [true] a7 a8 a9 a10)
      (4 * n + 5) (st a0 a1 a2 a3 r (rep (k + n)) [] a7 a8 a9 a10) := by
  induction n generalizing k with
  | zero =>
    have h1 : Runs (bodyU 5) (st a0 a1 a2 a3 (unary 0 ++ r) (rep k) [true] a7 a8 a9 a10) 3
        (st a0 a1 a2 a3 r (rep k) [] a7 a8 a9 a10) :=
      Runs.cond0 (l := r) (by simp [unary]) (Runs.plain' (by decide) (by simp [Cmd.run, unary])
        (by decide))
    exact Runs.mono (Runs.loopS (by simp) h1 (Runs.loopE (by simp))) (by omega)
  | succ n ih =>
    have h1 : Runs (bodyU 5) (st a0 a1 a2 a3 (unary (n + 1) ++ r) (rep k) [true] a7 a8 a9 a10) 3
        (st a0 a1 a2 a3 (unary n ++ r) (rep (k + 1)) [true] a7 a8 a9 a10) :=
      Runs.cond1 (l := unary n ++ r) (by simp [unary, List.replicate_succ])
        (Runs.plain' (by decide) (by simp [Cmd.run, unary, rep, List.replicate_succ]) (by decide))
    have h2 := ih (k + 1)
    have e : k + 1 + n = k + (n + 1) := by omega
    rw [e] at h2
    exact Runs.mono (Runs.loopS (by simp) h1 h2) (by omega)

lemma sU5_bad (n k : ℕ) (a0 a1 a2 a3 a7 a8 a9 a10 : Str) :
    Runs (.loop 6 (bodyU 5)) (st a0 a1 a2 a3 (rep n) (rep k) [true] a7 a8 a9 a10)
      (4 * n + 5) (st a0 a1 a2 a3 [] (rep (k + n)) [] a7 (true :: a8) a9 a10) := by
  induction n generalizing k with
  | zero =>
    have h1 : Runs (bodyU 5) (st a0 a1 a2 a3 (rep 0) (rep k) [true] a7 a8 a9 a10) 3
        (st a0 a1 a2 a3 [] (rep k) [] a7 (true :: a8) a9 a10) :=
      Runs.condE (by simp) (Runs.plain' (by decide) (by simp [Cmd.run]) (by decide))
    exact Runs.mono (Runs.loopS (by simp) h1 (Runs.loopE (by simp))) (by omega)
  | succ n ih =>
    have h1 : Runs (bodyU 5) (st a0 a1 a2 a3 (rep (n + 1)) (rep k) [true] a7 a8 a9 a10) 3
        (st a0 a1 a2 a3 (rep n) (rep (k + 1)) [true] a7 a8 a9 a10) :=
      Runs.cond1 (l := rep n) (by simp [rep, List.replicate_succ])
        (Runs.plain' (by decide) (by simp [Cmd.run, rep, List.replicate_succ]) (by decide))
    have h2 := ih (k + 1)
    have e : k + 1 + n = k + (n + 1) := by omega
    rw [e] at h2
    exact Runs.mono (Runs.loopS (by simp) h1 h2) (by omega)

lemma sU7_good (n k : ℕ) (r a0 a1 a2 a3 a5 a8 a9 a10 : Str) :
    Runs (.loop 6 (bodyU 7)) (st a0 a1 a2 a3 (unary n ++ r) a5 [true] (rep k) a8 a9 a10)
      (4 * n + 5) (st a0 a1 a2 a3 r a5 [] (rep (k + n)) a8 a9 a10) := by
  induction n generalizing k with
  | zero =>
    have h1 : Runs (bodyU 7) (st a0 a1 a2 a3 (unary 0 ++ r) a5 [true] (rep k) a8 a9 a10) 3
        (st a0 a1 a2 a3 r a5 [] (rep k) a8 a9 a10) :=
      Runs.cond0 (l := r) (by simp [unary]) (Runs.plain' (by decide) (by simp [Cmd.run, unary])
        (by decide))
    exact Runs.mono (Runs.loopS (by simp) h1 (Runs.loopE (by simp))) (by omega)
  | succ n ih =>
    have h1 : Runs (bodyU 7) (st a0 a1 a2 a3 (unary (n + 1) ++ r) a5 [true] (rep k) a8 a9 a10) 3
        (st a0 a1 a2 a3 (unary n ++ r) a5 [true] (rep (k + 1)) a8 a9 a10) :=
      Runs.cond1 (l := unary n ++ r) (by simp [unary, List.replicate_succ])
        (Runs.plain' (by decide) (by simp [Cmd.run, unary, rep, List.replicate_succ]) (by decide))
    have h2 := ih (k + 1)
    have e : k + 1 + n = k + (n + 1) := by omega
    rw [e] at h2
    exact Runs.mono (Runs.loopS (by simp) h1 h2) (by omega)

lemma sU7_bad (n k : ℕ) (a0 a1 a2 a3 a5 a8 a9 a10 : Str) :
    Runs (.loop 6 (bodyU 7)) (st a0 a1 a2 a3 (rep n) a5 [true] (rep k) a8 a9 a10)
      (4 * n + 5) (st a0 a1 a2 a3 [] a5 [] (rep (k + n)) (true :: a8) a9 a10) := by
  induction n generalizing k with
  | zero =>
    have h1 : Runs (bodyU 7) (st a0 a1 a2 a3 (rep 0) a5 [true] (rep k) a8 a9 a10) 3
        (st a0 a1 a2 a3 [] a5 [] (rep k) (true :: a8) a9 a10) :=
      Runs.condE (by simp) (Runs.plain' (by decide) (by simp [Cmd.run]) (by decide))
    exact Runs.mono (Runs.loopS (by simp) h1 (Runs.loopE (by simp))) (by omega)
  | succ n ih =>
    have h1 : Runs (bodyU 7) (st a0 a1 a2 a3 (rep (n + 1)) a5 [true] (rep k) a8 a9 a10) 3
        (st a0 a1 a2 a3 (rep n) a5 [true] (rep (k + 1)) a8 a9 a10) :=
      Runs.cond1 (l := rep n) (by simp [rep, List.replicate_succ])
        (Runs.plain' (by decide) (by simp [Cmd.run, rep, List.replicate_succ]) (by decide))
    have h2 := ih (k + 1)
    have e : k + 1 + n = k + (n + 1) := by omega
    rw [e] at h2
    exact Runs.mono (Runs.loopS (by simp) h1 h2) (by omega)

lemma flag6 (a0 a1 a2 a3 a4 a5 a7 a8 a9 a10 : Str) :
    Runs (.push 6 true) (st a0 a1 a2 a3 a4 a5 [] a7 a8 a9 a10) 1
      (st a0 a1 a2 a3 a4 a5 [true] a7 a8 a9 a10) :=
  Runs.plain' (by decide) (by simp [Cmd.run]) (by decide)

/-- Phase F: afterwards stack 8 is unchanged if `|l| ≤ s`, and nonempty otherwise. -/
lemma sF_runs (l : Str) (s : ℕ) (a0 a1 a2 a4 a5 a6 a8 a9 a10 : Str) :
    ∃ a7' a8' : Str, Runs sF (st a0 a1 a2 l a4 a5 a6 (rep s) a8 a9 a10) (6 * l.length + 1)
      (st (l.reverse ++ a0) a1 a2 [] a4 a5 a6 a7' a8' a9 a10) ∧
      (l.length ≤ s → a8' = a8) ∧ (s < l.length → a8' ≠ []) ∧ (a8 ≠ [] → a8' ≠ []) := by
  unfold sF
  induction l generalizing a0 s a8 with
  | nil => exact ⟨rep s, a8, Runs.loopE (by simp), fun _ => rfl, fun h => by simp at h, id⟩
  | cons b l ih =>
    have hmove : ∀ a7 a8 : Str, Runs (move 3 0) (st a0 a1 a2 (b :: l) a4 a5 a6 a7 a8 a9 a10) 3
        (st (b :: a0) a1 a2 l a4 a5 a6 a7 a8 a9 a10) := by
      intro a7 a8
      refine Runs.plain' (by decide) ?_ (by decide)
      cases b <;> simp [move, Cmd.run]
    cases s with
    | zero =>
      have h1 : Runs (.cond 7 (.push 8 true) (.push 8 true) (.pop 7))
          (st a0 a1 a2 (b :: l) a4 a5 a6 (rep 0) a8 a9 a10) 2
          (st a0 a1 a2 (b :: l) a4 a5 a6 (rep 0) (true :: a8) a9 a10) :=
        Runs.condE (by simp) (Runs.plain' (by decide) (by simp [Cmd.run]) (by decide))
      obtain ⟨a7', a8', hr, -, -, h3⟩ := ih 0 (b :: a0) (true :: a8)
      refine ⟨a7', a8', ?_, fun h => by simp at h, fun _ => h3 (by simp), fun _ => h3 (by simp)⟩
      have e : l.reverse ++ b :: a0 = (b :: l).reverse ++ a0 := by simp
      rw [e] at hr
      exact Runs.mono (Runs.loopS (by simp) (h1.seq (hmove _ _)) hr) (by simp; omega)
    | succ s =>
      have h1 : Runs (.cond 7 (.push 8 true) (.push 8 true) (.pop 7))
          (st a0 a1 a2 (b :: l) a4 a5 a6 (rep (s + 1)) a8 a9 a10) 2
          (st a0 a1 a2 (b :: l) a4 a5 a6 (rep s) a8 a9 a10) :=
        Runs.cond1 (l := rep s) (by simp [rep, List.replicate_succ])
          (Runs.plain' (by decide) (by simp [Cmd.run, rep, List.replicate_succ]) (by decide))
      obtain ⟨a7', a8', hr, h2, h3, h4⟩ := ih s (b :: a0) a8
      refine ⟨a7', a8', ?_, fun h => h2 (by simpa using h), fun h => h3 (by simpa using h), h4⟩
      have e : l.reverse ++ b :: a0 = (b :: l).reverse ++ a0 := by simp
      rw [e] at hr
      exact Runs.mono (Runs.loopS (by simp) (h1.seq (hmove _ _)) hr) (by simp; omega)

/-- Phase H, comparison loop: stack 8 stays empty iff stack 1 is a prefix of stack 4, and then
stack 4 contains the rest. -/
lemma cmp_loop (o x : Str) (a0 a2 a3 a5 a6 a7 a8 a9 a10 : Str) :
    ∃ x' a8' : Str, Runs (.loop 1 bodyH) (st a0 o a2 a3 x a5 a6 a7 a8 a9 a10) (5 * o.length + 1)
      (st a0 [] a2 a3 x' a5 a6 a7 a8' a9 a10) ∧
      (a8 ≠ [] → a8' ≠ []) ∧ ((a8' = [] ∧ x' = []) ↔ (a8 = [] ∧ o = x)) := by
  induction o generalizing x a8 with
  | nil =>
    refine ⟨x, a8, Runs.loopE (by simp), id, ?_⟩
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2.symm⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2.symm⟩
  | cons b o ih =>
    have hbad : ∀ x : Str, (x = [] ∨ ∃ b' l, x = b' :: l ∧ b' ≠ b) →
        Runs bodyH (st a0 (b :: o) a2 a3 x a5 a6 a7 a8 a9 a10) 4
          (st a0 o a2 a3 x a5 a6 a7 (true :: a8) a9 a10) := by
      rintro x (rfl | ⟨b', l, rfl, hne⟩)
      · refine Runs.plain' (by decide) ?_ (by decide)
        cases b <;> simp [bodyH, Cmd.run]
      · refine Runs.plain' (by decide) ?_ (by decide)
        cases b <;> cases b' <;> simp_all [bodyH, Cmd.run]
    have hgood : ∀ l : Str, Runs bodyH (st a0 (b :: o) a2 a3 (b :: l) a5 a6 a7 a8 a9 a10) 4
        (st a0 o a2 a3 l a5 a6 a7 a8 a9 a10) := by
      intro l
      refine Runs.plain' (by decide) ?_ (by decide)
      cases b <;> simp [bodyH, Cmd.run]
    by_cases hx : x = [] ∨ ∃ b' l, x = b' :: l ∧ b' ≠ b
    · obtain ⟨x', a8', hr, h1, h2⟩ := ih x (true :: a8)
      refine ⟨x', a8', Runs.mono (Runs.loopS (by simp) (hbad x hx) hr) (by simp; omega),
        fun _ => h1 (by simp), ?_⟩
      constructor
      · rintro ⟨h3, -⟩; exact absurd h3 (h1 (by simp))
      · rintro ⟨-, h3⟩
        exfalso
        rcases hx with hx | ⟨b', l, hx, hne⟩
        · rw [hx] at h3; cases h3
        · rw [hx] at h3; cases h3; exact hne rfl
    · push Not at hx
      obtain ⟨hx1, hx2⟩ := hx
      cases x with
      | nil => exact absurd rfl hx1
      | cons b' l =>
        have hb : b' = b := hx2 b' l rfl
        subst hb
        obtain ⟨x', a8', hr, h1, h2⟩ := ih l a8
        refine ⟨x', a8', Runs.mono (Runs.loopS (by simp) (hgood l) hr) (by simp; omega), h1, ?_⟩
        rw [h2]
        constructor
        · rintro ⟨h3, rfl⟩; exact ⟨h3, rfl⟩
        · rintro ⟨h3, h4⟩; cases h4; exact ⟨h3, rfl⟩

/-- Phase H: the comparison outputs `1` iff the two stacks are equal. -/
lemma compare_runs (o x : Str) (a0 a2 a3 a5 a6 a7 a9 a10 : Str) :
    ∃ τ, Runs compare (st a0 o a2 a3 x a5 a6 a7 [] a9 a10) (5 * o.length + 5) τ ∧
      (τ 1 = [true] ↔ o = x) := by
  obtain ⟨x', a8', h1, -, h2⟩ := cmp_loop o x a0 a2 a3 a5 a6 a7 [] a9 a10
  simp only [true_and] at h2
  have h3 : Runs (.cond 4 .skip (.push 8 true) (.push 8 true))
      (st a0 [] a2 a3 x' a5 a6 a7 a8' a9 a10) 2
      (st a0 [] a2 a3 x' a5 a6 a7 (if x' = [] then a8' else true :: a8') a9 a10) := by
    refine Runs.plain' (by decide) ?_ (by decide)
    rcases x' with _ | ⟨b, l⟩
    · simp [Cmd.run]
    · cases b <;> simp [Cmd.run]
  generalize hg : (if x' = [] then a8' else true :: a8') = a8'' at h3
  have hg' : a8'' = [] ↔ (a8' = [] ∧ x' = []) := by
    rw [← hg]
    by_cases hx : x' = []
    · simp [hx]
    · simp [hx]
  rcases a8'' with _ | ⟨b, l⟩
  · refine ⟨st a0 [true] a2 a3 x' a5 a6 a7 [] a9 a10, ?_, ?_⟩
    · have h4 : Runs (.cond 8 (.push 1 true) .skip .skip)
          (st a0 [] a2 a3 x' a5 a6 a7 [] a9 a10) 2
          (st a0 [true] a2 a3 x' a5 a6 a7 [] a9 a10) :=
        Runs.plain' (by decide) (by simp [Cmd.run]) (by decide)
      exact Runs.mono (h1.seq (h3.seq h4)) (by omega)
    · simp only [st_1, true_iff]
      exact h2.mp (hg'.mp rfl)
  · refine ⟨st a0 [] a2 a3 x' a5 a6 a7 (b :: l) a9 a10, ?_, ?_⟩
    · have h4 : Runs (.cond 8 (.push 1 true) .skip .skip)
          (st a0 [] a2 a3 x' a5 a6 a7 (b :: l) a9 a10) 2
          (st a0 [] a2 a3 x' a5 a6 a7 (b :: l) a9 a10) := by
        refine Runs.plain' (by decide) ?_ (by decide)
        cases b <;> simp [Cmd.run]
      exact Runs.mono (h1.seq (h3.seq h4)) (by omega)
    · simp only [st_1]
      constructor
      · intro h; simp at h
      · intro h
        have := hg'.mpr (h2.mpr h)
        simp at this

lemma machine_out_iff_run (c : Cmd) (q x : Str) (t : ℕ) :
    c.machine.out q t x ↔ ∃ p, run t c (initState q) = some p ∧ p.1 1 = x := by
  constructor
  · rintro ⟨τ, m, h, hm, hx⟩
    exact ⟨(τ, m), run_eq_some_iff.mpr ⟨h, hm⟩, hx⟩
  · rintro ⟨p, hp, hx⟩
    obtain ⟨h, hm⟩ := run_eq_some_iff.mp hp
    exact ⟨p.1, p.2, h, hm, hx⟩

/-- The decisive phase. -/
lemma proceed_runs (c : Cmd) (w x : Str) (t : ℕ) (a7 : Str) :
    ∃ τ, Runs (proceed c) (st w [] [] [] x (rep t) [] a7 [] [] [])
      (10 * t + 2 * c.enc.length + w.length + 20) τ ∧
      (τ 1 = [true] ↔ c.machine.out w t x) := by
  have h1 : Runs (.loop 5 (move 5 2)) (st w [] [] [] x (rep t) [] a7 [] [] []) (4 * t + 1)
      (st w [] (rep t) [] x [] [] a7 [] [] []) := by
    have h := moveLoop_runs (by decide : (5 : ℕ) ≠ 2) (rep t)
      (st w [] [] [] x (rep t) [] a7 [] [] []) rfl
    simpa [rep] using h
  have h2 : Runs (pushRev 0 c.enc.reverse) (st w [] (rep t) [] x [] [] a7 [] [] [])
      (c.enc.length + 1) (st (c.enc ++ w) [] (rep t) [] x [] [] a7 [] [] []) := by
    have h := pushRev_runs 0 c.enc (st w [] (rep t) [] x [] [] a7 [] [] [])
    rwa [st_u0, st_0] at h
  have h3 : Runs .evalT (st (c.enc ++ w) [] (rep t) [] x [] [] a7 [] [] [])
      (t + (c.enc.length + w.length) + 1)
      (st [] (evalTOut (run t c (initState w))) (rep t) [] x [] [] a7 [] [] []) := by
    have h := Exec.evalT (σ := st (c.enc ++ w) [] (rep t) [] x [] [] a7 [] [] [])
      (c := c) (w := w) (by simp)
    have hlen : (st (c.enc ++ w) [] (rep t) [] x [] [] a7 [] [] [] 2).length = t := by simp [rep]
    rw [hlen] at h
    refine ⟨_, ?_, by simpa using h⟩
    have hT : evalTTime t (run t c (initState w)) ≤ t := by
      cases hr : run t c (initState w) with
      | none => simp [evalTTime]
      | some p => exact (run_pos_le _ _ _ _ hr).2
    omega
  cases hr : run t c (initState w) with
  | none =>
    rw [hr] at h3
    simp only [evalTOut] at h3
    refine ⟨st [] [] (rep t) [] x [] [] a7 [] [] [], ?_, ?_⟩
    · have h4 : Runs (.cond 1 .skip .skip (.seq (.pop 1) compare))
          (st [] [] (rep t) [] x [] [] a7 [] [] []) 2 (st [] [] (rep t) [] x [] [] a7 [] [] []) :=
        Runs.condE (by simp) ⟨1, le_rfl, .skip _⟩
      exact Runs.mono (h1.seq (h2.seq (h3.seq h4))) (by omega)
    · rw [machine_out_iff_run, hr]
      simp
  | some p =>
    rw [hr] at h3
    simp only [evalTOut] at h3
    have hlen : (p.1 1).length ≤ t := by
      have h5 := run_output_le _ _ _ _ hr
      have h6 := (run_pos_le _ _ _ _ hr).2
      have h7 : (initState w 1).length = 0 := rfl
      omega
    obtain ⟨τ, hτ, hiff⟩ := compare_runs (p.1 1) x [] (rep t) [] [] [] a7 [] []
    refine ⟨τ, ?_, ?_⟩
    · have h4 : Runs (.pop 1) (st [] (true :: p.1 1) (rep t) [] x [] [] a7 [] [] []) 1
          (st [] (p.1 1) (rep t) [] x [] [] a7 [] [] []) :=
        Runs.plain' (by decide) (by simp [Cmd.run]) (by decide)
      have h5 : Runs (.cond 1 .skip .skip (.seq (.pop 1) compare))
          (st [] (true :: p.1 1) (rep t) [] x [] [] a7 [] [] []) _ τ :=
        Runs.cond1 (l := p.1 1) (by simp) (h4.seq hτ)
      exact Runs.mono (h1.seq (h2.seq (h3.seq h5))) (by omega)
    · rw [hiff, machine_out_iff_run, hr]
      constructor
      · intro h; exact ⟨p, rfl, h⟩
      · rintro ⟨p', hp', hx⟩; cases hp'; exact hx

/-- What the verifier is supposed to check. -/
def Good (c : Cmd) (y w : Str) : Prop :=
  ∃ t s x, y = unary t ++ (unary s ++ x) ∧ w.length ≤ s ∧ c.machine.out w t x

/-- Final phase, when the rejection flag is set. -/
lemma reject_runs (c : Cmd) (b : Bool) (l : Str) (σ : State) (h : σ 8 = b :: l) :
    Runs (.cond 8 (proceed c) .skip .skip) σ 2 σ := by
  cases b with
  | false => exact Runs.cond0 h ⟨1, le_rfl, .skip _⟩
  | true => exact Runs.cond1 h ⟨1, le_rfl, .skip _⟩

/-- **Correctness and running time of the verifier.** -/
lemma verCmd_runs (c : Cmd) (y w : Str) :
    ∃ τ, Runs (verCmd c) (initState (E y ++ w))
      (40 * y.length + 20 * w.length + 2 * c.enc.length + 80) τ ∧ (τ 1 = [true] ↔ Good c y w) := by
  have hA := sA_runs y w
  have hB : Runs (.loop 0 (move 0 3)) (st w [] y.reverse [] [] [] [] [] [] [] [])
      (4 * w.length + 1) (st [] [] y.reverse w.reverse [] [] [] [] [] [] []) := by
    have h := moveLoop_runs (by decide : (0 : ℕ) ≠ 3) w
      (st w [] y.reverse [] [] [] [] [] [] [] []) rfl
    simpa using h
  have hC : Runs (.loop 2 (move 2 4)) (st [] [] y.reverse w.reverse [] [] [] [] [] [] [])
      (4 * y.length + 1) (st [] [] [] w.reverse y [] [] [] [] [] []) := by
    have h := moveLoop_runs (by decide : (2 : ℕ) ≠ 4) y.reverse
      (st [] [] y.reverse w.reverse [] [] [] [] [] [] []) rfl
    simpa using h
  rw [initState_eq_st]
  rcases unary_or_rep y with ⟨t, r, hy⟩ | ⟨n, hy⟩
  · have hylen : y.length = t + 1 + r.length := by rw [hy]; simp [unary]; omega
    have hD : Runs (sU 5) (st [] [] [] w.reverse y [] [] [] [] [] []) (4 * t + 6)
        (st [] [] [] w.reverse r (rep t) [] [] [] [] []) := by
      have h := (flag6 [] [] [] w.reverse y [] [] [] [] []).seq
        (by rw [hy]; exact sU5_good t 0 r [] [] [] w.reverse [] [] [] [])
      rw [Nat.zero_add] at h
      exact Runs.mono h (by omega)
    rcases unary_or_rep r with ⟨s, x, hr⟩ | ⟨n, hr⟩
    · have hrlen : r.length = s + 1 + x.length := by rw [hr]; simp [unary]; omega
      have hE : Runs (sU 7) (st [] [] [] w.reverse r (rep t) [] [] [] [] []) (4 * s + 6)
          (st [] [] [] w.reverse x (rep t) [] (rep s) [] [] []) := by
        have h := (flag6 [] [] [] w.reverse r (rep t) [] [] [] []).seq
          (by rw [hr]; exact sU7_good s 0 x [] [] [] w.reverse (rep t) [] [] [])
        rw [Nat.zero_add] at h
        exact Runs.mono h (by omega)
      obtain ⟨a7', a8', hF, h1, h2, -⟩ := sF_runs w.reverse s [] [] [] x (rep t) [] [] [] []
      rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hF
      rw [List.length_reverse] at h1 h2
      by_cases hw : w.length ≤ s
      · rw [h1 hw] at hF
        obtain ⟨τ, hP, hiff⟩ := proceed_runs c w x t a7'
        have hG : Runs (.cond 8 (proceed c) .skip .skip)
            (st w [] [] [] x (rep t) [] a7' [] [] []) _ τ := Runs.condE (by simp) hP
        refine ⟨τ, Runs.mono (hA.seq (hB.seq (hC.seq (hD.seq (hE.seq (hF.seq hG)))))) (by omega), ?_⟩
        rw [hiff]
        constructor
        · intro h; exact ⟨t, s, x, by rw [hy, hr], hw, h⟩
        · rintro ⟨t', s', x', h3, h4, h5⟩
          rw [hy, hr] at h3
          obtain ⟨e1, e2⟩ := unary_inj h3
          obtain ⟨e3, e4⟩ := unary_inj e2
          subst e1; subst e4
          exact h5
      · obtain ⟨b, l, hbl⟩ : ∃ b l, a8' = b :: l := by
          have := h2 (by omega)
          cases a8' with
          | nil => exact absurd rfl this
          | cons b l => exact ⟨b, l, rfl⟩
        rw [hbl] at hF
        have hG := reject_runs c b l (st w [] [] [] x (rep t) [] a7' (b :: l) [] []) (by simp)
        refine ⟨_, Runs.mono (hA.seq (hB.seq (hC.seq (hD.seq (hE.seq (hF.seq hG)))))) (by omega), ?_⟩
        constructor
        · intro h; simp at h
        · rintro ⟨t', s', x', h3, h4, h5⟩
          rw [hy, hr] at h3
          obtain ⟨e1, e2⟩ := unary_inj h3
          obtain ⟨e3, e4⟩ := unary_inj e2
          omega
    · have hrlen : r.length = n := by rw [hr]; simp [rep]
      have hE : Runs (sU 7) (st [] [] [] w.reverse r (rep t) [] [] [] [] []) (4 * n + 6)
          (st [] [] [] w.reverse [] (rep t) [] (rep n) [true] [] []) := by
        have h := (flag6 [] [] [] w.reverse r (rep t) [] [] [] []).seq
          (by rw [hr]; exact sU7_bad n 0 [] [] [] w.reverse (rep t) [] [] [])
        rw [Nat.zero_add] at h
        exact Runs.mono h (by omega)
      obtain ⟨a7', a8', hF, -, -, h3⟩ := sF_runs w.reverse n [] [] [] [] (rep t) [] [true] [] []
      rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hF
      obtain ⟨b, l, hbl⟩ : ∃ b l, a8' = b :: l := by
        have := h3 (by simp)
        cases a8' with
        | nil => exact absurd rfl this
        | cons b l => exact ⟨b, l, rfl⟩
      rw [hbl] at hF
      have hG := reject_runs c b l (st w [] [] [] [] (rep t) [] a7' (b :: l) [] []) (by simp)
      refine ⟨_, Runs.mono (hA.seq (hB.seq (hC.seq (hD.seq (hE.seq (hF.seq hG)))))) (by omega), ?_⟩
      constructor
      · intro h; simp at h
      · rintro ⟨t', s', x', h3, h4, h5⟩
        rw [hy] at h3
        obtain ⟨e1, e2⟩ := unary_inj h3
        rw [hr] at e2
        exact absurd e2.symm (unary_ne_rep _ _ _)
  · have hylen : y.length = n := by rw [hy]; simp [rep]
    have hD : Runs (sU 5) (st [] [] [] w.reverse y [] [] [] [] [] []) (4 * n + 6)
        (st [] [] [] w.reverse [] (rep n) [] [] [true] [] []) := by
      have h := (flag6 [] [] [] w.reverse y [] [] [] [] []).seq
        (by rw [hy]; exact sU5_bad n 0 [] [] [] w.reverse [] [] [] [])
      rw [Nat.zero_add] at h
      exact Runs.mono h (by omega)
    have hE : Runs (sU 7) (st [] [] [] w.reverse [] (rep n) [] [] [true] [] []) 6
        (st [] [] [] w.reverse [] (rep n) [] (rep 0) [true, true] [] []) := by
      have h := (flag6 [] [] [] w.reverse [] (rep n) [] [true] [] []).seq
        (sU7_bad 0 0 [] [] [] w.reverse (rep n) [true] [] [])
      exact Runs.mono h (by omega)
    obtain ⟨a7', a8', hF, -, -, h3⟩ := sF_runs w.reverse 0 [] [] [] [] (rep n) [] [true, true] [] []
    rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hF
    obtain ⟨b, l, hbl⟩ : ∃ b l, a8' = b :: l := by
      have := h3 (by simp)
      cases a8' with
      | nil => exact absurd rfl this
      | cons b l => exact ⟨b, l, rfl⟩
    rw [hbl] at hF
    have hG := reject_runs c b l (st w [] [] [] [] (rep n) [] a7' (b :: l) [] []) (by simp)
    refine ⟨_, Runs.mono (hA.seq (hB.seq (hC.seq (hD.seq (hE.seq (hF.seq hG)))))) (by omega), ?_⟩
    constructor
    · intro h; simp at h
    · rintro ⟨t', s', x', h3, h4, h5⟩
      rw [hy] at h3
      exact absurd h3.symm (unary_ne_rep _ _ _)

end W

/-- **`MINKT` is in NP**, for every machine given by a command. -/
theorem MINKT_inNP (c : Cmd) : InNP (MINKT c.machine) := by
  refine ⟨W.verCmd c, 0, 1, 60 + (2 * c.enc.length + 80), 2, ?_, ?_⟩
  · intro y w hw
    obtain ⟨τ, h, -⟩ := W.verCmd_runs c y w
    refine ⟨τ, h.mono ?_⟩
    have hw' : w.length ≤ y.length := by simpa using hw
    set κ := 2 * c.enc.length + 80 with hκ
    have e : (y.length + (60 + κ)) ^ 2
        = y.length * y.length + (60 + κ) * (60 + κ) + 2 * (y.length * (60 + κ)) := by ring
    rw [e]
    have h1 : 60 * y.length ≤ y.length * (60 + κ) := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    have h2 : κ ≤ (60 + κ) * (60 + κ) := by nlinarith
    have h3 := Nat.zero_le (y.length * y.length)
    omega
  · intro y
    constructor
    · rintro ⟨t, s, x, hy, hK⟩
      obtain ⟨q, hq, hlen⟩ := Kt_le_iff.mp hK
      refine ⟨q, ?_, ?_⟩
      · have : y.length = t + 1 + (s + 1 + x.length) := by rw [hy]; simp [unary]; omega
        simp; omega
      · obtain ⟨τ, ⟨m, -, hex⟩, hiff⟩ := W.verCmd_runs c y q
        exact ⟨τ, m, hex, hiff.mpr ⟨t, s, x, hy, hlen, hq⟩⟩
    · rintro ⟨w, -, τ, m, hex, hacc⟩
      obtain ⟨τ', h, hiff⟩ := W.verCmd_runs c y w
      obtain ⟨e, -⟩ := Mac.runs_eq hex h
      subst e
      obtain ⟨t, s, x, hy, hlen, hout⟩ := hiff.mp hacc
      exact ⟨t, s, x, hy, Kt_le_iff.mpr ⟨w, hout, hlen⟩⟩

end KtHardness
