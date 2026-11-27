import KtHardness.Lang
import KtHardness.Lfsr

/-!
# A shift-register program for the concrete machine

We write a command that reads a number `n` in binary together with taps `g` and a state `s`, and
outputs `lfsr g n s`. Hence `K^t(lfsr g n s) ≤ 2k + 2 log n + O(1)` for `t = O((n+1)(n+k+1))`.
-/

namespace KtHardness

/-- A state with named stacks: input, output, `N`, `T`, `G`, `S`, `G'`, `S'`, `P`, `O`, `F`. -/
def st (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Str) : State
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | 7 => a7
  | 8 => a8 | 9 => a9 | 10 => a10 | _ => []

section
variable (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 v : Str)

@[simp] lemma st_0 : st a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 0 = a0 := rfl
@[simp] lemma st_1 : st a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 1 = a1 := rfl
@[simp] lemma st_2 : st a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 2 = a2 := rfl
@[simp] lemma st_3 : st a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 3 = a3 := rfl
@[simp] lemma st_4 : st a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 4 = a4 := rfl
@[simp] lemma st_5 : st a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 5 = a5 := rfl
@[simp] lemma st_6 : st a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 6 = a6 := rfl
@[simp] lemma st_7 : st a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 7 = a7 := rfl
@[simp] lemma st_8 : st a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 8 = a8 := rfl
@[simp] lemma st_9 : st a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 9 = a9 := rfl
@[simp] lemma st_10 : st a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 10 = a10 := rfl

local macro "st_update" : tactic =>
  `(tactic| (funext r; rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r <;>
      simp [Function.update, st]))

@[simp] lemma st_u0 : Function.update (st a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10) 0 v
    = st v a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 := by st_update
@[simp] lemma st_u1 : Function.update (st a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10) 1 v
    = st a0 v a2 a3 a4 a5 a6 a7 a8 a9 a10 := by st_update
@[simp] lemma st_u2 : Function.update (st a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10) 2 v
    = st a0 a1 v a3 a4 a5 a6 a7 a8 a9 a10 := by st_update
@[simp] lemma st_u3 : Function.update (st a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10) 3 v
    = st a0 a1 a2 v a4 a5 a6 a7 a8 a9 a10 := by st_update
@[simp] lemma st_u4 : Function.update (st a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10) 4 v
    = st a0 a1 a2 a3 v a5 a6 a7 a8 a9 a10 := by st_update
@[simp] lemma st_u5 : Function.update (st a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10) 5 v
    = st a0 a1 a2 a3 a4 v a6 a7 a8 a9 a10 := by st_update
@[simp] lemma st_u6 : Function.update (st a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10) 6 v
    = st a0 a1 a2 a3 a4 a5 v a7 a8 a9 a10 := by st_update
@[simp] lemma st_u7 : Function.update (st a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10) 7 v
    = st a0 a1 a2 a3 a4 a5 a6 v a8 a9 a10 := by st_update
@[simp] lemma st_u8 : Function.update (st a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10) 8 v
    = st a0 a1 a2 a3 a4 a5 a6 a7 v a9 a10 := by st_update
@[simp] lemma st_u9 : Function.update (st a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10) 9 v
    = st a0 a1 a2 a3 a4 a5 a6 a7 a8 v a10 := by st_update
@[simp] lemma st_u10 : Function.update (st a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10) 10 v
    = st a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 v := by st_update
end

lemma initState_eq_st (w : Str) : initState w = st w [] [] [] [] [] [] [] [] [] [] := by
  funext r
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r <;> simp [initState, st]

namespace P

/-! ### The program -/

/-- Move the top bit of stack `a` to stack `b`. -/
def move (a b : ℕ) : Cmd :=
  .cond a .skip (.seq (.pop a) (.push b false)) (.seq (.pop a) (.push b true))

def dbl1 : Cmd := .seq (.pop 2) (.seq (.push 3 true) (.push 3 true))
def dbl2 : Cmd := .seq (.pop 3) (.push 2 true)
def addBit : Cmd := .cond 0 .skip (.pop 0) (.seq (.pop 0) (.push 2 true))

def bitBody : Cmd :=
  .cond 0 (.pop 10) (.seq (.pop 0) (.pop 10))
    (.seq (.pop 0) (.seq (.loop 2 dbl1) (.seq (.loop 3 dbl2) addBit)))

def parseN : Cmd := .seq (.push 10 true) (.loop 10 bitBody)

def pairBody : Cmd := .seq (move 0 4) (move 0 5)

def parseGS : Cmd := .loop 0 pairBody

def flipP : Cmd := .cond 8 .skip (.seq (.pop 8) (.push 8 true)) (.seq (.pop 8) (.push 8 false))

def fwdBody : Cmd :=
  .cond 4 .skip
    (.seq (.pop 4) (.seq (.push 6 false) (move 5 7)))
    (.seq (.pop 4) (.seq (.push 6 true)
      (.cond 5 .skip (.seq (.pop 5) (.push 7 false))
        (.seq (.pop 5) (.seq (.push 7 true) flipP)))))

def backBody : Cmd := .seq (move 6 4) (move 7 5)

def step : Cmd :=
  .seq (.pop 2) (.seq (.push 8 false) (.seq (.loop 4 fwdBody) (.seq (move 8 5)
    (.seq (.loop 6 backBody) (move 5 9)))))

def finalBody : Cmd := move 9 1

def lfsrCmd : Cmd :=
  .seq parseN (.seq parseGS (.seq (.loop 2 step) (.loop 9 finalBody)))

/-! ### Verification -/

lemma dbl1_loop (a : ℕ) (b : ℕ) (a0 a1 a4 a5 a6 a7 a8 a9 a10 : Str) :
    Runs (.loop 2 dbl1)
      (st a0 a1 (List.replicate a true) (List.replicate b true) a4 a5 a6 a7 a8 a9 a10)
      (4 * a + 1)
      (st a0 a1 [] (List.replicate (b + 2 * a) true) a4 a5 a6 a7 a8 a9 a10) := by
  induction a generalizing b with
  | zero => exact Runs.loopE (by simp)
  | succ a ih =>
    refine Runs.mono (Runs.loopS (T := 3) (T' := 4 * a + 1) (by simp [List.replicate_succ])
      (Runs.plain' (by decide) (τ := st a0 a1 (List.replicate a true)
        (List.replicate (b + 2) true) a4 a5 a6 a7 a8 a9 a10) ?_ (by decide)) ?_) (by omega)
    · simp [dbl1, Cmd.run, List.replicate_succ]
    · have := ih (b + 2)
      rwa [show b + 2 + 2 * a = b + 2 * (a + 1) by ring] at this

lemma dbl2_loop (a : ℕ) (b : ℕ) (a0 a1 a4 a5 a6 a7 a8 a9 a10 : Str) :
    Runs (.loop 3 dbl2)
      (st a0 a1 (List.replicate b true) (List.replicate a true) a4 a5 a6 a7 a8 a9 a10)
      (3 * a + 1)
      (st a0 a1 (List.replicate (b + a) true) [] a4 a5 a6 a7 a8 a9 a10) := by
  induction a generalizing b with
  | zero => exact Runs.loopE (by simp)
  | succ a ih =>
    refine Runs.mono (Runs.loopS (T := 2) (T' := 3 * a + 1) (by simp [List.replicate_succ])
      (Runs.plain' (by decide) (τ := st a0 a1 (List.replicate (b + 1) true)
        (List.replicate a true) a4 a5 a6 a7 a8 a9 a10) ?_ (by decide)) ?_) (by omega)
    · simp [dbl2, Cmd.run, List.replicate_succ]
    · have := ih (b + 1)
      rwa [show b + 1 + a = b + (a + 1) by ring] at this

/-- Self-delimiting encoding of a list of bits. -/
def encBits (bs : List Bool) : Str := bs.flatMap fun b => [true, b]

@[simp] lemma encBits_nil : encBits [] = [] := rfl
@[simp] lemma encBits_cons (b : Bool) (bs : List Bool) :
    encBits (b :: bs) = true :: b :: encBits bs := rfl

@[simp] lemma encBits_length (bs : List Bool) : (encBits bs).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [ih]; ring

/-- Value of a list of bits, most significant first, with a start value. -/
def bitsVal (v : ℕ) : List Bool → ℕ
  | [] => v
  | b :: bs => bitsVal (2 * v + b.toNat) bs

lemma le_bitsVal (v : ℕ) (bs : List Bool) : v ≤ bitsVal v bs := by
  induction bs generalizing v with
  | nil => exact le_rfl
  | cons b bs ih => exact le_trans (by omega) (ih (2 * v + b.toNat))

lemma bitsVal_append (v : ℕ) (bs cs : List Bool) :
    bitsVal v (bs ++ cs) = bitsVal (bitsVal v bs) cs := by
  induction bs generalizing v with
  | nil => rfl
  | cons b bs ih => simp [bitsVal, ih]

/-- Binary expansion, most significant bit first. -/
def toBits (n : ℕ) : List Bool :=
  if h : n = 0 then [] else toBits (n / 2) ++ [decide (n % 2 = 1)]
termination_by n
decreasing_by omega

lemma bitsVal_toBits (n : ℕ) : bitsVal 0 (toBits n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [toBits]
    split_ifs with h
    · simp [bitsVal, h]
    · rw [bitsVal_append, ih (n / 2) (by omega)]
      simp only [bitsVal]
      rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;> simp [h2] <;> omega

lemma toBits_length_le (n : ℕ) : (toBits n).length ≤ Nat.log 2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [toBits]
    split_ifs with h
    · simp
    · by_cases h1 : n = 1
      · subst h1; simp [toBits]
      · have h2 := ih (n / 2) (by omega)
        have h3 : Nat.log 2 n = Nat.log 2 (n / 2) + 1 := by
          rw [Nat.log_of_one_lt_of_le (by norm_num) (by omega)]
        simp only [List.length_append, List.length_singleton]
        omega

lemma toBits_length_le_self (n : ℕ) : (toBits n).length ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [toBits]
    split_ifs with h
    · simp
    · have h2 := ih (n / 2) (by omega)
      simp only [List.length_append, List.length_singleton]
      omega

lemma bitBody_stop (rest a1 a2 a3 a4 a5 a6 a7 a8 a9 : Str) :
    Runs bitBody (st (false :: rest) a1 a2 a3 a4 a5 a6 a7 a8 a9 [true]) 3
      (st rest a1 a2 a3 a4 a5 a6 a7 a8 a9 []) := by
  refine Runs.cond0 (T := 2) (by simp; rfl) (Runs.plain' (by decide) ?_ (by decide))
  simp [Cmd.run]

lemma bitBody_bit (b : Bool) (v : ℕ) (rest a1 a4 a5 a6 a7 a8 a9 : Str) :
    Runs bitBody (st (true :: b :: rest) a1 (List.replicate v true) [] a4 a5 a6 a7 a8 a9 [true])
      (10 * v + 8)
      (st rest a1 (List.replicate (2 * v + b.toNat) true) [] a4 a5 a6 a7 a8 a9 [true]) := by
  have h1 : Runs (.pop 0)
      (st (true :: b :: rest) a1 (List.replicate v true) [] a4 a5 a6 a7 a8 a9 [true]) 1
      (st (b :: rest) a1 (List.replicate v true) [] a4 a5 a6 a7 a8 a9 [true]) :=
    Runs.plain' (by decide) (by simp [Cmd.run]) (by decide)
  have h2 := dbl1_loop v 0 (b :: rest) a1 a4 a5 a6 a7 a8 a9 [true]
  have h3 := dbl2_loop (0 + 2 * v) 0 (b :: rest) a1 a4 a5 a6 a7 a8 a9 [true]
  have h4 : Runs addBit
      (st (b :: rest) a1 (List.replicate (0 + (0 + 2 * v)) true) [] a4 a5 a6 a7 a8 a9 [true]) 3
      (st rest a1 (List.replicate (2 * v + b.toNat) true) [] a4 a5 a6 a7 a8 a9 [true]) := by
    refine Runs.plain' (by decide) ?_ (by decide)
    cases b <;> simp [addBit, Cmd.run, List.replicate_succ]
  refine Runs.mono (Runs.cond1 (by simp; rfl) (h1.seq (h2.seq (h3.seq h4)))) ?_
  omega

lemma bit_loop (bs : List Bool) (v : ℕ) (rest a1 a4 a5 a6 a7 a8 a9 : Str) :
    Runs (.loop 10 bitBody)
      (st (encBits bs ++ false :: rest) a1 (List.replicate v true) [] a4 a5 a6 a7 a8 a9 [true])
      (bs.length * (10 * bitsVal v bs + 9) + 5)
      (st rest a1 (List.replicate (bitsVal v bs) true) [] a4 a5 a6 a7 a8 a9 []) := by
  induction bs generalizing v with
  | nil =>
    refine Runs.mono (Runs.loopS (by simp) (bitBody_stop rest a1 _ [] a4 a5 a6 a7 a8 a9)
      (Runs.loopE (by simp))) (by simp)
  | cons b bs ih =>
    have h1 := bitBody_bit b v (encBits bs ++ false :: rest) a1 a4 a5 a6 a7 a8 a9
    have h2 := ih (2 * v + b.toNat)
    have hv : v ≤ bitsVal (2 * v + b.toNat) bs := le_trans (by omega) (le_bitsVal _ bs)
    refine Runs.mono (Runs.loopS (by simp) h1 h2) ?_
    simp only [List.length_cons, bitsVal]
    nlinarith

lemma parseN_runs (bs : List Bool) (rest : Str) :
    Runs parseN (st (encBits bs ++ false :: rest) [] [] [] [] [] [] [] [] [] [])
      (bs.length * (10 * bitsVal 0 bs + 9) + 6)
      (st rest [] (List.replicate (bitsVal 0 bs) true) [] [] [] [] [] [] [] []) := by
  have h1 : Runs (.push 10 true) (st (encBits bs ++ false :: rest) [] [] [] [] [] [] [] [] [] []) 1
      (st (encBits bs ++ false :: rest) [] (List.replicate 0 true) [] [] [] [] [] [] [] [true]) :=
    Runs.plain' (by decide) (by simp [Cmd.run]) (by decide)
  refine Runs.mono (h1.seq (bit_loop bs 0 rest [] [] [] [] [] [] [])) (by omega)

/-- Interleaving of taps and state bits. -/
def encPairs (ps : List (Bool × Bool)) : Str := ps.flatMap fun p => [p.1, p.2]

@[simp] lemma encPairs_cons (p : Bool × Bool) (ps : List (Bool × Bool)) :
    encPairs (p :: ps) = p.1 :: p.2 :: encPairs ps := rfl

@[simp] lemma encPairs_length (ps : List (Bool × Bool)) :
    (encPairs ps).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons b bs ih => simp [ih]; ring

lemma parseGS_runs (ps : List (Bool × Bool)) (g s a1 a2 a3 a6 a7 a8 a9 a10 : Str) :
    Runs parseGS (st (encPairs ps) a1 a2 a3 g s a6 a7 a8 a9 a10)
      (7 * ps.length + 1)
      (st [] a1 a2 a3 ((ps.map Prod.fst).reverse ++ g) ((ps.map Prod.snd).reverse ++ s)
        a6 a7 a8 a9 a10) := by
  unfold parseGS
  induction ps generalizing g s with
  | nil => exact Runs.loopE (by simp [encPairs])
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    refine Runs.mono (Runs.loopS (T := 6) (by simp) (Runs.plain' (by decide)
      (τ := st (encPairs ps) a1 a2 a3 (a :: g) (b :: s) a6 a7 a8 a9 a10) ?_ (by decide))
      (by simpa using ih (a :: g) (b :: s))) (by simp; omega)
    cases a <;> cases b <;> simp [pairBody, move, Cmd.run]

lemma fwd_loop (ps : List (Bool × Bool)) (p : Bool) (g' s' a0 a1 a2 a3 a9 a10 : Str) :
    Runs (.loop 4 fwdBody)
      (st a0 a1 a2 a3 (ps.map Prod.fst) (ps.map Prod.snd) g' s' [p] a9 a10)
      (10 * ps.length + 1)
      (st a0 a1 a2 a3 [] [] ((ps.map Prod.fst).reverse ++ g') ((ps.map Prod.snd).reverse ++ s')
        [xor p (dot (ps.map Prod.fst) (ps.map Prod.snd))] a9 a10) := by
  induction ps generalizing p g' s' with
  | nil => simpa using Runs.loopE (r := 4) (c := fwdBody) (σ := st a0 a1 a2 a3 [] [] g' s' [p] a9 a10) rfl
  | cons q ps ih =>
    obtain ⟨a, b⟩ := q
    refine Runs.mono (Runs.loopS (T := 9) (by simp) (Runs.plain' (by decide)
      (τ := st a0 a1 a2 a3 (ps.map Prod.fst) (ps.map Prod.snd) (a :: g') (b :: s')
        [xor p (a && b)] a9 a10) ?_ (by decide))
      (by simpa using ih (xor p (a && b)) (a :: g') (b :: s'))) (by simp; omega)
    cases a <;> cases b <;> cases p <;> simp [fwdBody, move, flipP, Cmd.run]

lemma back_loop (ps : List (Bool × Bool)) (g s a0 a1 a2 a3 a8 a9 a10 : Str) :
    Runs (.loop 6 backBody)
      (st a0 a1 a2 a3 g s (ps.map Prod.fst) (ps.map Prod.snd) a8 a9 a10)
      (7 * ps.length + 1)
      (st a0 a1 a2 a3 ((ps.map Prod.fst).reverse ++ g) ((ps.map Prod.snd).reverse ++ s)
        [] [] a8 a9 a10) := by
  induction ps generalizing g s with
  | nil => exact Runs.loopE (by simp)
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    refine Runs.mono (Runs.loopS (T := 6) (by simp) (Runs.plain' (by decide)
      (τ := st a0 a1 a2 a3 (a :: g) (b :: s) (ps.map Prod.fst) (ps.map Prod.snd) a8 a9 a10)
        ?_ (by decide))
      (by simpa using ih (a :: g) (b :: s))) (by simp; omega)
    cases a <;> cases b <;> simp [backBody, move, Cmd.run]

/-- One step of the register, as performed by the program. -/
lemma step_runs (g s ns o a0 a1 a3 a10 : Str) (hlen : g.length = s.length) (b : Bool)
    (s' : Str) (hs : s ++ [dot g s] = b :: s') :
    Runs step (st a0 a1 (true :: ns) a3 g s [] [] [] o a10)
      (17 * g.length + 10)
      (st a0 a1 ns a3 g s' [] [] [] (b :: o) a10) := by
  have hg : (List.zip g s).map Prod.fst = g := by
    rw [List.map_fst_zip]; omega
  have hs2 : (List.zip g s).map Prod.snd = s := by
    rw [List.map_snd_zip]; omega
  have hzl : (List.zip g s).length = g.length := by simp [hlen]
  have h1 : Runs (.pop 2) (st a0 a1 (true :: ns) a3 g s [] [] [] o a10) 1
      (st a0 a1 ns a3 g s [] [] [] o a10) :=
    Runs.plain' (by decide) (by simp [Cmd.run]) (by decide)
  have h2 : Runs (.push 8 false) (st a0 a1 ns a3 g s [] [] [] o a10) 1
      (st a0 a1 ns a3 g s [] [] [false] o a10) :=
    Runs.plain' (by decide) (by simp [Cmd.run]) (by decide)
  have h3 := fwd_loop (List.zip g s) false [] [] a0 a1 ns a3 o a10
  rw [hg, hs2, hzl] at h3
  simp only [List.append_nil, Bool.false_bne] at h3
  have h4 : Runs (move 8 5) (st a0 a1 ns a3 [] [] g.reverse s.reverse [dot g s] o a10) 3
      (st a0 a1 ns a3 [] [dot g s] g.reverse s.reverse [] o a10) := by
    refine Runs.plain' (by decide) ?_ (by decide)
    cases dot g s <;> simp [move, Cmd.run]
  have h5 := back_loop (List.zip g.reverse s.reverse) [] [dot g s] a0 a1 ns a3 [] o a10
  have hg' : (List.zip g.reverse s.reverse).map Prod.fst = g.reverse := by
    rw [List.map_fst_zip]; simp [hlen]
  have hs' : (List.zip g.reverse s.reverse).map Prod.snd = s.reverse := by
    rw [List.map_snd_zip]; simp [hlen]
  have hzl' : (List.zip g.reverse s.reverse).length = g.length := by simp [hlen]
  rw [hg', hs', hzl'] at h5
  simp only [List.reverse_reverse, List.append_nil] at h5
  rw [hs] at h5
  have h6 : Runs (move 5 9) (st a0 a1 ns a3 g (b :: s') [] [] [] o a10) 3
      (st a0 a1 ns a3 g s' [] [] [] (b :: o) a10) := by
    refine Runs.plain' (by decide) ?_ (by decide)
    cases b <;> simp [move, Cmd.run]
  refine Runs.mono (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq h6))))) ?_
  omega

lemma main_loop (n : ℕ) (g s o a0 a1 a3 a10 : Str) (hlen : g.length = s.length) :
    ∃ sf : Str, Runs (.loop 2 step)
      (st a0 a1 (List.replicate n true) a3 g s [] [] [] o a10)
      (n * (17 * g.length + 11) + 1)
      (st a0 a1 [] a3 g sf [] [] [] ((lfsr g n s).reverse ++ o) a10) := by
  induction n generalizing s o with
  | zero =>
    refine ⟨s, ?_⟩
    have h0 : Runs (.loop 2 step) (st a0 a1 [] a3 g s [] [] [] o a10) 1
      (st a0 a1 [] a3 g s [] [] [] o a10) := Runs.loopE rfl
    simpa [lfsr] using h0
  | succ n ih =>
    obtain ⟨b, s', hs⟩ : ∃ b s', s ++ [dot g s] = b :: s' := by
      cases s with
      | nil => exact ⟨_, _, rfl⟩
      | cons b s => exact ⟨_, _, rfl⟩
    have hlen' : g.length = s'.length := by
      have := congrArg List.length hs
      simp at this; omega
    obtain ⟨sf, hsf⟩ := ih s' (b :: o) hlen'
    refine ⟨sf, ?_⟩
    have hl : lfsr g (n + 1) s = b :: lfsr g n s' := by rw [lfsr, hs]
    have h1 := step_runs g s (List.replicate n true) o a0 a1 a3 a10 hlen b s' hs
    rw [hl]
    have h2 := Runs.loopS (r := 2) (c := step) (by simp) h1 hsf
    refine Runs.mono (by simpa [List.replicate_succ] using h2) ?_
    ring_nf
    omega

lemma final_loop (o u a0 a2 a3 a4 a5 a6 a7 a8 a10 : Str) :
    Runs (.loop 9 finalBody) (st a0 u a2 a3 a4 a5 a6 a7 a8 o a10)
      (4 * o.length + 1)
      (st a0 (o.reverse ++ u) a2 a3 a4 a5 a6 a7 a8 [] a10) := by
  induction o generalizing u with
  | nil => exact Runs.loopE (by simp)
  | cons b o ih =>
    refine Runs.mono (Runs.loopS (T := 3) (by simp) (Runs.plain' (by decide)
      (τ := st a0 (b :: u) a2 a3 a4 a5 a6 a7 a8 o a10) ?_ (by decide))
      (by simpa using ih (b :: u))) (by simp; omega)
    cases b <;> simp [finalBody, move, Cmd.run]

/-- The input of the shift-register program. -/
def lfsrInput (n : ℕ) (g s : Str) : Str :=
  encBits (toBits n) ++ false :: encPairs (List.zip g.reverse s.reverse)

lemma lfsrInput_length (n : ℕ) (g s : Str) (hlen : g.length = s.length) :
    (lfsrInput n g s).length ≤ 2 * g.length + 2 * Nat.log 2 n + 3 := by
  have := toBits_length_le n
  simp [lfsrInput, hlen]
  omega

/-- **Correctness and running time of the shift-register program.** -/
theorem lfsrCmd_runs (n : ℕ) (g s : Str) (hlen : g.length = s.length) :
    ∃ τ, Runs lfsrCmd (initState (lfsrInput n g s)) (40 * (n + 1) * (n + g.length + 1)) τ ∧
      τ 1 = lfsr g n s := by
  have hg' : (List.zip g.reverse s.reverse).map Prod.fst = g.reverse := by
    rw [List.map_fst_zip]; simp [hlen]
  have hs' : (List.zip g.reverse s.reverse).map Prod.snd = s.reverse := by
    rw [List.map_snd_zip]; simp [hlen]
  have hzl' : (List.zip g.reverse s.reverse).length = g.length := by simp [hlen]
  have h1 := parseN_runs (toBits n) (encPairs (List.zip g.reverse s.reverse))
  rw [bitsVal_toBits] at h1
  have h2 := parseGS_runs (List.zip g.reverse s.reverse) [] [] [] (List.replicate n true) []
    [] [] [] [] []
  rw [hg', hs', hzl'] at h2
  simp only [List.reverse_reverse, List.append_nil] at h2
  obtain ⟨sf, h3⟩ := main_loop n g s [] [] [] [] [] hlen
  have h4 := final_loop ((lfsr g n s).reverse ++ []) [] [] [] [] g sf [] [] [] []
  have h5 := h1.seq (h2.seq (h3.seq h4))
  rw [initState_eq_st]
  refine ⟨_, Runs.mono h5 ?_, ?_⟩
  · have hL := toBits_length_le_self n
    have hL2 : (toBits n).length * (10 * n + 9) ≤ n * (10 * n + 9) := Nat.mul_le_mul_right _ hL
    simp only [List.length_append, List.length_reverse, lfsr_length, List.length_nil]
    nlinarith
  · simp

/-- **Shift-register strings have small time-bounded complexity.** -/
theorem Kt_lfsr_le (n : ℕ) (g s : Str) (hlen : g.length = s.length) :
    Kt U (40 * (n + 1) * (n + g.length + 1)) (lfsr g n s) ≤
      ((2 * g.length + 2 * Nat.log 2 n + (lfsrCmd.enc.length + 3) : ℕ) : ℕ∞) := by
  obtain ⟨τ, ⟨m, hm, hex⟩, hout⟩ := lfsrCmd_runs n g s hlen
  refine (Kt_U_le_of_exec hex hm hout).trans ?_
  have := lfsrInput_length n g s hlen
  have h2 : lfsrCmd.enc.length + (lfsrInput n g s).length ≤
      2 * g.length + 2 * Nat.log 2 n + (lfsrCmd.enc.length + 3) := by omega
  exact_mod_cast h2

set_option maxRecDepth 10000 in
/-- The encoded shift-register program has exactly `900` bits. -/
lemma lfsrCmd_enc_length : lfsrCmd.enc.length = 900 := by decide

end P

end KtHardness
