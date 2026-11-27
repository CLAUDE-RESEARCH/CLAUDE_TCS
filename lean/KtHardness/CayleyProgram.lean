import KtHardness.LfsrProgram

/-!
# Printing the edges of the Cayley graph of shift-register sequences

We write a command that reads a number `m` in binary, a string `x` of length `m`, and taps `g` and a
state `s` of a shift register, and outputs `x ++ (x ⊕ lfsr g m s)`. Hence
`K^t(x ++ (x ⊕ lfsr g m s)) ≤ m + 2k + 2 log m + O(1)` for `t = O((m+1)(m+k+1))`.
-/

namespace KtHardness

/-- Bitwise sum of two bit lists. -/
def xorStr (x c : Str) : Str := List.zipWith xor x c

lemma toStr_add {m : ℕ} (x y : Fin m → ZMod 2) : toStr (x + y) = xorStr (toStr x) (toStr y) := by
  unfold toStr xorStr
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [toB_add]

namespace P

/-! ### The program -/

/-- Move one bit of `x` from the input to stack 10, and one unit of the counter to stack 3. -/
def copyBody : Cmd := .seq (.pop 2) (.seq (.push 3 true) (move 0 10))

/-- Move the counter back. -/
def backN : Cmd := .seq (.pop 3) (.push 2 true)

/-- Move the negation of the top bit of stack `a` to stack `b`. -/
def moveNot (a b : ℕ) : Cmd :=
  .cond a .skip (.seq (.pop a) (.push b true)) (.seq (.pop a) (.push b false))

/-- Print one bit of `x ⊕ c`, and keep the bit of `x` on stack 8. -/
def xorBody : Cmd :=
  .cond 10 .skip
    (.seq (.pop 10) (.seq (.push 8 false) (move 9 1)))
    (.seq (.pop 10) (.seq (.push 8 true) (moveNot 9 1)))

/-- The program. -/
def cayleyCmd : Cmd :=
  .seq parseN (.seq (.loop 2 copyBody) (.seq (.loop 3 backN) (.seq parseGS (.seq (.loop 2 step)
    (.seq (.loop 10 xorBody) (.seq (.loop 8 (move 8 7)) (.loop 7 (move 7 1))))))))

/-! ### Verification -/

lemma copy_loop (x rest u : Str) (k : ℕ) (a1 a4 a5 a6 a7 a8 a9 : Str) :
    Runs (.loop 2 copyBody)
      (st (x ++ rest) a1 (List.replicate x.length true) (List.replicate k true) a4 a5 a6 a7 a8 a9 u)
      (6 * x.length + 1)
      (st rest a1 [] (List.replicate (k + x.length) true) a4 a5 a6 a7 a8 a9 (x.reverse ++ u)) := by
  induction x generalizing u k with
  | nil => exact Runs.loopE (by simp)
  | cons b x ih =>
    have h := ih (b :: u) (k + 1)
    have e1 : k + 1 + x.length = k + (b :: x).length := by simp; omega
    have e2 : x.reverse ++ (b :: u) = (b :: x).reverse ++ u := by simp
    rw [e1, e2] at h
    refine Runs.mono (Runs.loopS (T := 5) (by simp [List.replicate_succ])
      (Runs.plain' (by decide)
        (τ := st (x ++ rest) a1 (List.replicate x.length true) (List.replicate (k + 1) true)
          a4 a5 a6 a7 a8 a9 (b :: u)) ?_ (by decide)) h) (by simp; omega)
    cases b <;> simp [copyBody, move, Cmd.run, List.replicate_succ]

lemma back_count (k l : ℕ) (a0 a1 a4 a5 a6 a7 a8 a9 a10 : Str) :
    Runs (.loop 3 backN)
      (st a0 a1 (List.replicate l true) (List.replicate k true) a4 a5 a6 a7 a8 a9 a10)
      (3 * k + 1)
      (st a0 a1 (List.replicate (l + k) true) [] a4 a5 a6 a7 a8 a9 a10) := by
  induction k generalizing l with
  | zero => exact Runs.loopE (by simp)
  | succ k ih =>
    have h := ih (l + 1)
    rw [show l + 1 + k = l + (k + 1) by ring] at h
    refine Runs.mono (Runs.loopS (T := 2) (by simp [List.replicate_succ])
      (Runs.plain' (by decide)
        (τ := st a0 a1 (List.replicate (l + 1) true) (List.replicate k true)
          a4 a5 a6 a7 a8 a9 a10) ?_ (by decide)) h) (by omega)
    simp [backN, Cmd.run, List.replicate_succ]

lemma xor_loop (ps : List (Bool × Bool)) (o v : Str) (a0 a2 a3 a4 a5 a6 a7 : Str) :
    Runs (.loop 10 xorBody)
      (st a0 o a2 a3 a4 a5 a6 a7 v (ps.map Prod.snd) (ps.map Prod.fst))
      (7 * ps.length + 1)
      (st a0 ((ps.map fun p => xor p.1 p.2).reverse ++ o) a2 a3 a4 a5 a6 a7
        ((ps.map Prod.fst).reverse ++ v) [] []) := by
  induction ps generalizing o v with
  | nil => exact Runs.loopE (by simp)
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    have h := ih (xor a b :: o) (a :: v)
    refine Runs.mono (Runs.loopS (T := 6) (by simp) (Runs.plain' (by decide)
      (τ := st a0 (xor a b :: o) a2 a3 a4 a5 a6 a7 (a :: v) (ps.map Prod.snd) (ps.map Prod.fst))
        ?_ (by decide)) (by simpa using h)) (by simp; omega)
    cases a <;> cases b <;> simp [xorBody, move, moveNot, Cmd.run]

lemma move_8_7 (l u : Str) (a0 a1 a2 a3 a4 a5 a6 a9 a10 : Str) :
    Runs (.loop 8 (move 8 7)) (st a0 a1 a2 a3 a4 a5 a6 u l a9 a10) (4 * l.length + 1)
      (st a0 a1 a2 a3 a4 a5 a6 (l.reverse ++ u) [] a9 a10) := by
  induction l generalizing u with
  | nil => exact Runs.loopE (by simp)
  | cons b l ih =>
    refine Runs.mono (Runs.loopS (T := 3) (by simp) (Runs.plain' (by decide)
      (τ := st a0 a1 a2 a3 a4 a5 a6 (b :: u) l a9 a10) ?_ (by decide))
      (by simpa using ih (b :: u))) (by simp; omega)
    cases b <;> simp [move, Cmd.run]

lemma move_7_1' (l u : Str) (a0 a2 a3 a4 a5 a6 a8 a9 a10 : Str) :
    Runs (.loop 7 (move 7 1)) (st a0 u a2 a3 a4 a5 a6 l a8 a9 a10) (4 * l.length + 1)
      (st a0 (l.reverse ++ u) a2 a3 a4 a5 a6 [] a8 a9 a10) := by
  induction l generalizing u with
  | nil => exact Runs.loopE (by simp)
  | cons b l ih =>
    refine Runs.mono (Runs.loopS (T := 3) (by simp) (Runs.plain' (by decide)
      (τ := st a0 (b :: u) a2 a3 a4 a5 a6 l a8 a9 a10) ?_ (by decide))
      (by simpa using ih (b :: u))) (by simp; omega)
    cases b <;> simp [move, Cmd.run]

/-- The input of the program. -/
def cayleyInput (x g s : Str) : Str :=
  encBits (toBits x.length) ++ false :: (x ++ encPairs (List.zip g.reverse s.reverse))

lemma cayleyInput_length (x g s : Str) (hlen : g.length = s.length) :
    (cayleyInput x g s).length ≤ x.length + 2 * g.length + 2 * Nat.log 2 x.length + 3 := by
  have := toBits_length_le x.length
  simp [cayleyInput, hlen]
  omega

/-- **Correctness and running time.** -/
theorem cayleyCmd_runs (x g s : Str) (hlen : g.length = s.length) :
    ∃ τ, Runs cayleyCmd (initState (cayleyInput x g s))
        (60 * (x.length + 1) * (x.length + g.length + 1)) τ ∧
      τ 1 = x ++ xorStr x (lfsr g x.length s) := by
  set m := x.length with hm
  set c := lfsr g m s with hc
  have hcl : c.length = m := by simp [hc]
  have hg' : (List.zip g.reverse s.reverse).map Prod.fst = g.reverse := by
    rw [List.map_fst_zip]; simp [hlen]
  have hs' : (List.zip g.reverse s.reverse).map Prod.snd = s.reverse := by
    rw [List.map_snd_zip]; simp [hlen]
  have hzl' : (List.zip g.reverse s.reverse).length = g.length := by simp [hlen]
  set pairs := encPairs (List.zip g.reverse s.reverse) with hpairs
  have h1 := parseN_runs (toBits m) (x ++ pairs)
  rw [bitsVal_toBits] at h1
  have h2 := copy_loop x pairs [] 0 [] [] [] [] [] [] []
  rw [← hm, Nat.zero_add, List.append_nil] at h2
  have h3 := back_count m 0 pairs [] [] [] [] [] [] [] x.reverse
  rw [Nat.zero_add] at h3
  have h4 := parseGS_runs (List.zip g.reverse s.reverse) [] [] [] (List.replicate m true) []
    [] [] [] [] x.reverse
  rw [hg', hs', hzl'] at h4
  simp only [List.reverse_reverse, List.append_nil] at h4
  obtain ⟨sf, h5⟩ := main_loop m g s [] [] [] [] x.reverse hlen
  rw [← hc, List.append_nil] at h5
  have hz1 : (List.zip x.reverse c.reverse).map Prod.fst = x.reverse := by
    rw [List.map_fst_zip]; simp [hcl, hm]
  have hz2 : (List.zip x.reverse c.reverse).map Prod.snd = c.reverse := by
    rw [List.map_snd_zip]; simp [hcl, hm]
  have hzl : (List.zip x.reverse c.reverse).length = m := by simp [hcl, hm]
  have h6 := xor_loop (List.zip x.reverse c.reverse) [] [] [] [] [] g sf [] []
  rw [hz1, hz2, hzl] at h6
  simp only [List.reverse_reverse, List.append_nil] at h6
  set o6 := ((List.zip x.reverse c.reverse).map fun p => xor p.1 p.2).reverse with ho6
  have h7 := move_8_7 x [] [] o6 [] [] g sf [] [] []
  rw [← hm, List.append_nil] at h7
  have h8 := move_7_1' x.reverse o6 [] [] [] g sf [] [] [] []
  rw [List.reverse_reverse, List.length_reverse, ← hm] at h8
  have h := h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq h8))))))
  rw [initState_eq_st]
  refine ⟨_, Runs.mono h ?_, ?_⟩
  · have hL := toBits_length_le_self m
    have hL2 : (toBits m).length * (10 * m + 9) ≤ m * (10 * m + 9) := Nat.mul_le_mul_right _ hL
    nlinarith
  · show x ++ o6 = x ++ xorStr x c
    congr 1
    rw [ho6, xorStr, List.zip, List.map_zipWith, List.reverse_zipWith (by simp [hcl, hm])]
    simp

/-- **Edges of the Cayley graph have small time-bounded complexity.** -/
theorem Kt_cayley_le (x g s : Str) (hlen : g.length = s.length) :
    Kt U (60 * (x.length + 1) * (x.length + g.length + 1)) (x ++ xorStr x (lfsr g x.length s)) ≤
      ((x.length + 2 * g.length + 2 * Nat.log 2 x.length + (cayleyCmd.enc.length + 3) : ℕ) : ℕ∞) := by
  obtain ⟨τ, ⟨m, hm, hex⟩, hout⟩ := cayleyCmd_runs x g s hlen
  refine (Kt_U_le_of_exec hex hm hout).trans ?_
  have := cayleyInput_length x g s hlen
  have h2 : cayleyCmd.enc.length + (cayleyInput x g s).length ≤
      x.length + 2 * g.length + 2 * Nat.log 2 x.length + (cayleyCmd.enc.length + 3) := by omega
  exact_mod_cast h2

end P

end KtHardness
