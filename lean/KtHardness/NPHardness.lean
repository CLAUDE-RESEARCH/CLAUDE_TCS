import KtHardness.Reduction

/-!
# Theorem A: NP-hardness of (approximating) `K^t` for the efficient universal machines `V_{g,e}`
-/

namespace KtHardness

open P

namespace R

open Mac

/-- The program computing `red`. -/
def redCmd0 (g : ℕ) (v : Cmd) (a d a' d' : ℕ) : Cmd :=
  .seq ph1 (.seq (pushN 4 true a) (.seq (.push 5 true) (.seq (powN d)
  (.seq (.loop 5 (move 5 8)) (.seq (.loop 4 (.pop 4))
  (.seq (addMul 4 3 9 1) (.seq (pushN 4 true a') (.seq (.push 5 true) (.seq (powN d')
  (.seq (.loop 4 (.pop 4))
  (.seq (addMul 4 8 3 1) (.seq (addMul 4 5 8 1) (.seq (addMul 4 9 10 2)
  (.seq (pushN 4 true (2 * v.enc.length + 4))
  (.seq (.push 5 true) (.seq (powN g)
  (.seq (addMul 1 5 9 1) (.seq printE (.seq (pushRev 1 (E v.enc).reverse)
  (.seq (.push 1 false) (.seq (addMul 1 8 5 1)
  (.seq (.push 1 false) (.seq (addMul 1 3 8 1)
  (.seq (.push 1 false) (.seq (addMul 1 4 3 1) (.seq (addMul 1 8 4 1)
    (pushN 1 true 2)))))))))))))))))))))))))))

/-- The program computing `redT`. -/
def redCmd (g C : ℕ) (v : Cmd) (a d a' d' : ℕ) : Cmd :=
  .seq (redCmd0 g v a d a' d')
    (.seq (.push 1 false) (.seq (addMul 1 3 8 C) (addMul 1 9 6 C)))

/-- Running time of `redCmd0`. -/
def T0 (g : ℕ) (v : Cmd) (a d a' d' n : ℕ) : ℕ :=
  (6 * n + 1) + ((a + 1) + (1 + ((16 * d * (n + a + 1) ^ d + 1) +
  ((4 * (n + a) ^ d + 1) + ((2 * (n + a) + 1) +
  (((1 + 4) * n + 1) + ((a' + 1) + (1 + ((16 * d' * (n + a' + 1) ^ d' + 1) +
  ((2 * (n + a') + 1) +
  (((1 + 4) * (n + a) ^ d + 1) + (((1 + 4) * (n + a') ^ d' + 1) + (((2 + 4) * n + 1) +
  ((2 * v.enc.length + 4 + 1) +
  (1 + ((16 * g * preLen v a d a' d' n ^ g + 1) +
  (((1 + 4) * preLen v a d a' d' n ^ g + 1) + ((5 * n + 2) + (((E v.enc).length + 1) +
  (1 + (((1 + 4) * (n + a') ^ d' + 1) +
  (1 + (((1 + 4) * (n + a) ^ d + 1) +
  (1 + (((1 + 4) * preLen v a d a' d' n + 1) + (((1 + 4) * (n + a) ^ d + 1) +
    (2 + 1)))))))))))))))))))))))))))

/-- Running time of `redCmd`. -/
def T1 (g C : ℕ) (v : Cmd) (a d a' d' n : ℕ) : ℕ :=
  T0 g v a d a' d' n +
    (1 + (((C + 4) * preLen v a d a' d' n + 1) + ((C + 4) * preLen v a d a' d' n ^ g + 1)))

lemma T0_polyBdd (g : ℕ) (v : Cmd) (a d a' d' : ℕ) : PolyBdd (T0 g v a d a' d') := by
  unfold T0 preLen
  repeat first
    | with_reducible exact PolyBdd.id
    | with_reducible exact PolyBdd.const _
    | with_reducible refine PolyBdd.add ?_ ?_
    | with_reducible refine PolyBdd.mul ?_ ?_
    | with_reducible refine PolyBdd.pow ?_ _

lemma T1_polyBdd (g C : ℕ) (v : Cmd) (a d a' d' : ℕ) : PolyBdd (T1 g C v a d a' d') := by
  unfold T1
  refine PolyBdd.add (T0_polyBdd g v a d a' d') ?_
  unfold preLen
  repeat first
    | with_reducible exact PolyBdd.id
    | with_reducible exact PolyBdd.const _
    | with_reducible refine PolyBdd.add ?_ ?_
    | with_reducible refine PolyBdd.mul ?_ ?_
    | with_reducible refine PolyBdd.pow ?_ _

lemma red_eq (g : ℕ) (v : Cmd) (a d a' d' : ℕ) (z : Str) :
    rep 2 ++ (rep (1 * (z.length + a) ^ d) ++ (rep (1 * preLen v a d a' d' z.length) ++ (false ::
      (rep (1 * (z.length + a) ^ d) ++ (false :: (rep (1 * (z.length + a') ^ d') ++ (false ::
        (E v.enc ++ (E z ++ (rep (1 * preLen v a d a' d' z.length ^ g) ++ []))))))))))
      = red g v a d a' d' z := by
  unfold red redS redX outStr
  rw [preLen_eq, redPre]
  generalize hm : (z.length + a) ^ d = m
  generalize hM : (z.length + a') ^ d' = M
  have e1 : ∀ r : Str, rep 2 ++ (rep (1 * m) ++ (rep (1 * preLen v a d a' d' z.length) ++
      (false :: r))) = unary (2 + preLen v a d a' d' z.length + m) ++ r := by
    intro r
    rw [← List.append_assoc, rep_add, ← List.append_assoc, rep_add]
    have : 2 + 1 * m + 1 * preLen v a d a' d' z.length
        = 2 + preLen v a d a' d' z.length + m := by ring
    rw [this]; simp [unary]
  rw [e1]
  simp [preStr, unary]

/-- The state reached by `redCmd0`. -/
def finSt (g : ℕ) (v : Cmd) (a d a' d' : ℕ) (z : Str) : State :=
  st [] (red g v a d a' d' z) [] (rep (preLen v a d a' d' z.length)) (rep ((z.length + a) ^ d))
    (rep ((z.length + a') ^ d')) [] [] [] (rep (preLen v a d a' d' z.length ^ g)) (rep z.length)

lemma redCmd0_runs (g : ℕ) (v : Cmd) (a d a' d' : ℕ) (z : Str) :
    Runs (redCmd0 g v a d a' d') (initState z) (T0 g v a d a' d' z.length)
      (finSt g v a d a' d' z) := by
  have hfin := red_eq g v a d a' d' z
  unfold finSt
  rw [← hfin]
  set n := z.length with hn
  set m := (n + a) ^ d with hm
  set M := (n + a') ^ d' with hM
  have hNdef : preLen v a d a' d' n = m + (M + (2 * n + (2 * v.enc.length + 4))) := rfl
  set N := preLen v a d a' d' n with hN
  have hN1 : 1 ≤ N := by omega
  have h1 : Runs ph1 (initState z) (6 * n + 1)
      (st [] [] z.reverse (rep n) (rep n) [] [] [] [] [] []) := by
    rw [initState_eq_st]
    have h := ph1_runs z [] 0 0
    simpa [rep, hn] using h
  have h2 := pushN4_runs a n [] [] z.reverse (rep n) [] [] [] [] [] []
  rw [Nat.add_comm a n] at h2
  have h3 := push5_runs [] [] z.reverse (rep n) (rep (n + a)) [] [] [] [] []
  have h4 := powN_runs_one d (n + a) (n + a + 1) (by omega) (by omega)
    [] [] z.reverse (rep n) [] [] []
  have h4b := move_5_8 m [] [] z.reverse (rep n) (rep (n + a)) [] [] [] []
  have h5 := V.clear_4 (rep (n + a)) [] [] z.reverse (rep n) [] [] [] (rep m) [] []
  rw [List.length_replicate] at h5
  have h6 := am_4_3_9 1 n 0 [] [] z.reverse [] [] [] (rep m) []
  rw [Nat.add_zero, Nat.one_mul] at h6
  have h7 := pushN4_runs a' n [] [] z.reverse [] [] [] [] (rep m) (rep n) []
  rw [Nat.add_comm a' n] at h7
  have h8 := push5_runs [] [] z.reverse [] (rep (n + a')) [] [] (rep m) (rep n) []
  have h9 := powN_runs_one d' (n + a') (n + a' + 1) (by omega) (by omega)
    [] [] z.reverse [] (rep m) (rep n) []
  have h10 := V.clear_4 (rep (n + a')) [] [] z.reverse [] (rep M) [] [] (rep m) (rep n) []
  rw [List.length_replicate] at h10
  have h11 := am_4_8_3 1 m 0 [] [] z.reverse (rep M) [] [] (rep n) []
  rw [Nat.add_zero, Nat.one_mul] at h11
  have h12 := am_4_5_8 1 M m [] [] z.reverse (rep m) [] [] (rep n) []
  rw [Nat.one_mul] at h12
  have h13 := am_4_9_10 2 n (M + m) [] [] z.reverse (rep m) [] [] [] (rep M)
  have h14 := pushN4_runs (2 * v.enc.length + 4) (2 * n + (M + m)) [] [] z.reverse (rep m) [] [] []
    (rep M) [] (rep n)
  have e14 : 2 * v.enc.length + 4 + (2 * n + (M + m)) = N := by rw [hNdef]; ring
  rw [e14] at h14
  have h15 := push5_runs [] [] z.reverse (rep m) (rep N) [] [] (rep M) [] (rep n)
  have h16 := powN_runs_one g N N hN1 le_rfl [] [] z.reverse (rep m) (rep M) [] (rep n)
  have h17 := am_1_5_9 1 (N ^ g) [] [] z.reverse (rep m) (rep N) [] [] (rep M) (rep n)
  set o17 := rep (1 * N ^ g) ++ ([] : Str) with ho17
  have h18 := printE_runs z o17 [] (rep m) (rep N) [] [] [] (rep M) (rep (N ^ g)) (rep n)
  set o18 := E z ++ o17 with ho18
  have h19 := pushRev1_runs (E v.enc) o18 [] [] (rep m) (rep N) [] [] [] (rep M) (rep (N ^ g))
    (rep n)
  set o19 := E v.enc ++ o18 with ho19
  have h20 := push1_runs false o19 [] [] (rep m) (rep N) [] [] [] (rep M) (rep (N ^ g)) (rep n)
  have h21 := am_1_8_5 1 M (false :: o19) [] [] (rep m) (rep N) [] [] (rep (N ^ g)) (rep n)
  set o21 := rep (1 * M) ++ (false :: o19) with ho21
  have h22 := push1_runs false o21 [] [] (rep m) (rep N) (rep M) [] [] [] (rep (N ^ g)) (rep n)
  have h23 := am_1_3_8 1 m (false :: o21) [] [] (rep N) (rep M) [] [] (rep (N ^ g)) (rep n)
  set o23 := rep (1 * m) ++ (false :: o21) with ho23
  have h24 := push1_runs false o23 [] [] [] (rep N) (rep M) [] [] (rep m) (rep (N ^ g)) (rep n)
  have h25 := am_1_4_3 1 N (false :: o23) [] [] (rep M) [] [] (rep m) (rep (N ^ g)) (rep n)
  set o25 := rep (1 * N) ++ (false :: o23) with ho25
  have h26 := am_1_8_4 1 m o25 [] [] (rep N) (rep M) [] [] (rep (N ^ g)) (rep n)
  set o26 := rep (1 * m) ++ o25 with ho26
  have h27 := pushN1_runs 2 o26 [] [] (rep N) (rep m) (rep M) [] [] [] (rep (N ^ g)) (rep n)
  exact h1.seq (h2.seq (h3.seq (h4.seq (h4b.seq (h5.seq (h6.seq (h7.seq (h8.seq (h9.seq (h10.seq
    (h11.seq (h12.seq (h13.seq (h14.seq (h15.seq (h16.seq (h17.seq (h18.seq (h19.seq (h20.seq
      (h21.seq (h22.seq (h23.seq (h24.seq (h25.seq (h26.seq h27))))))))))))))))))))))))))

lemma redCmd_runs (g C : ℕ) (v : Cmd) (a d a' d' : ℕ) (z : Str) :
    ∃ τ, Runs (redCmd g C v a d a' d') (initState z) (T1 g C v a d a' d' z.length) τ ∧
      τ 1 = redT g C v a d a' d' z := by
  have h0 := redCmd0_runs g v a d a' d' z
  unfold finSt at h0
  have h1 := push1_runs false (red g v a d a' d' z) [] [] (rep (preLen v a d a' d' z.length))
    (rep ((z.length + a) ^ d)) (rep ((z.length + a') ^ d')) [] [] []
    (rep (preLen v a d a' d' z.length ^ g)) (rep z.length)
  have h2 := am_1_3_8 C (preLen v a d a' d' z.length) (false :: red g v a d a' d' z) [] []
    (rep ((z.length + a) ^ d)) (rep ((z.length + a') ^ d')) [] []
    (rep (preLen v a d a' d' z.length ^ g)) (rep z.length)
  have h3 := am_1_9_6 C (preLen v a d a' d' z.length ^ g)
    (rep (C * preLen v a d a' d' z.length) ++ (false :: red g v a d a' d' z)) [] [] []
    (rep ((z.length + a) ^ d)) (rep ((z.length + a') ^ d')) []
    (rep (preLen v a d a' d' z.length)) (rep z.length)
  refine ⟨_, h0.seq (h1.seq (h2.seq h3)), ?_⟩
  rw [st_1, ← List.append_assoc, rep_add, redT, redX, outStr_length, preLen_eq]
  have : C * preLen v a d a' d' z.length ^ g + C * preLen v a d a' d' z.length
      = C * (preLen v a d a' d' z.length + preLen v a d a' d' z.length ^ g) := by ring
  rw [this]
  simp [unary]

lemma red_polyTime (g : ℕ) (v : Cmd) (a d a' d' : ℕ) : PolyTime (red g v a d a' d') :=
  polyTime_of_runs (T0_polyBdd g v a d a' d') fun z => ⟨_, redCmd0_runs g v a d a' d' z, rfl⟩

lemma redT_polyTime (g C : ℕ) (v : Cmd) (a d a' d' : ℕ) : PolyTime (redT g C v a d a' d') :=
  polyTime_of_runs (T1_polyBdd g C v a d a' d') fun z => redCmd_runs g C v a d a' d' z

/-- The threshold is at most `4 |x|^{1/g}`. -/
lemma redS_le (g : ℕ) (v : Cmd) (a d a' d' : ℕ) (z : Str) :
    redS v a d a' d' z ^ g ≤ 4 ^ g * (redX g v a d a' d' z).length := by
  have hN := preStr_length ((z.length + a) ^ d) ((z.length + a') ^ d') v.enc z
  unfold redS redX
  rw [outStr_length, redPre]
  set N := (preStr ((z.length + a) ^ d) ((z.length + a') ^ d') v.enc z).length with hNdef
  have h1 : 2 + N + (z.length + a) ^ d ≤ 4 * N := by omega
  calc (2 + N + (z.length + a) ^ d) ^ g ≤ (4 * N) ^ g := Nat.pow_le_pow_left h1 g
    _ = 4 ^ g * N ^ g := by rw [Nat.mul_pow]
    _ ≤ 4 ^ g * (N + N ^ g) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

end R

lemma redS_lt (g : ℕ) (hg : 1 ≤ g) (v : Cmd) (a d a' d' : ℕ) (z : Str) :
    R.redS v a d a' d' z < (R.redX g v a d a' d' z).length + 2 := by
  have hN := preStr_length ((z.length + a) ^ d) ((z.length + a') ^ d') v.enc z
  unfold R.redS R.redX
  rw [outStr_length, R.redPre]
  set N := (preStr ((z.length + a) ^ d) ((z.length + a') ^ d') v.enc z).length with hNdef
  have h1 : N ≤ N ^ g := Nat.le_self_pow (by omega) N
  omega

lemma length_le_redX (g : ℕ) (v : Cmd) (a d a' d' : ℕ) (z : Str) :
    z.length ≤ (R.redX g v a d a' d' z).length := by
  have hN := preStr_length ((z.length + a) ^ d) ((z.length + a') ^ d') v.enc z
  unfold R.redX
  rw [outStr_length, R.redPre]
  omega

/-- **NP-hardness of approximation, for a whole range of time bounds.** Let `g ≥ 1` and let `κ, e` be
arbitrary. For every `L ∈ NP` there are polynomial-time computable maps `z ↦ (s, x)` with
`|z| ≤ |x|`, `s < |x| + 2` and `s ≤ 4 |x|^{1/g}`, such that for *every* time bound `t` with
`(16g+66)|x| ≤ t ≤ κ|x|^e`:
* if `z ∈ L` then `K^t_V(x) ≤ s`;
* if `z ∉ L` then `K^t_V(x) = |x| + 2`, the largest possible value.
Here `V = V_{g,κ,e}`. In this range of time bounds no program of `V` in universal mode prints `x`, so
the statement is about the literal mode and the fast lane of `V` only. -/
theorem NP_hardness_of_approximation (g κ e : ℕ) (hg : 1 ≤ g) (L : Set Str) (hL : InNP L) :
    ∃ (s : Str → ℕ) (x : Str → Str),
      PolyTime (fun z => unary (s z) ++ x z) ∧
      (∀ z, z.length ≤ (x z).length ∧ s z < (x z).length + 2 ∧
        s z ^ g ≤ 4 ^ g * (x z).length) ∧
      (∀ z t, V.cg g * (x z).length ≤ t → t ≤ κ * (x z).length ^ e →
        (z ∈ L → Kt (VM g κ e) t (x z) ≤ (s z : ℕ∞)) ∧
        (z ∉ L → Kt (VM g κ e) t (x z) = (((x z).length + 2 : ℕ) : ℕ∞))) := by
  obtain ⟨v, a, d, a', d', hv, hL⟩ := hL
  refine ⟨R.redS v a d a' d', R.redX g v a d a' d', R.red_polyTime g v a d a' d',
    fun z => ⟨length_le_redX g v a d a' d' z, redS_lt g hg v a d a' d' z,
      R.redS_le g v a d a' d' z⟩, ?_⟩
  intro z t ht1 ht2
  constructor
  · intro hz
    exact V.core_yes g κ e (hv z) ht1 ((hL z).mp hz)
  · intro hz
    exact V.core_no g κ e ht1 ht2 (fun h => hz ((hL z).mpr h))

/-- **NP-hardness with a fixed time bound**: for every time bound `t` with
`(16g+66) n ≤ t(n) ≤ κ n^e`, deciding `K_V^{t(|x|)}(x) ≤ s` is NP-hard. -/
theorem MINKTfix_NPHard (g κ e : ℕ) (hg : 1 ≤ g) (t : ℕ → ℕ) (ht1 : ∀ n, V.cg g * n ≤ t n)
    (ht2 : ∀ n, t n ≤ κ * n ^ e) : NPHard (MINKTfix (VM g κ e) t) := by
  rintro L ⟨v, a, d, a', d', hv, hL⟩
  refine ⟨R.red g v a d a' d', R.red_polyTime g v a d a' d', fun z => ?_⟩
  unfold R.red
  rw [mem_MINKTfix]
  constructor
  · intro hz
    exact V.core_yes g κ e (hv z) (ht1 _) ((hL z).mp hz)
  · intro hK
    by_contra hz
    have h := V.core_no g κ e (v := v) (z := z) (m := (z.length + a) ^ d)
      (M := (z.length + a') ^ d')
      (ht1 _) (ht2 _) (fun h => hz ((hL z).mpr h))
    change Kt (VM g κ e) (t (R.redX g v a d a' d' z).length) (R.redX g v a d a' d' z) ≤ _ at hK
    change Kt (VM g κ e) (t (R.redX g v a d a' d' z).length) (R.redX g v a d a' d' z) = _ at h
    rw [h] at hK
    have h1 : (R.redX g v a d a' d' z).length + 2 ≤ R.redS v a d a' d' z := by exact_mod_cast hK
    have h2 := redS_lt g hg v a d a' d' z
    omega

/-- **NP-hardness of `MINKT`** (time bound part of the input, in unary) for the efficient universal
machine `V_{g,κ,e}`, whenever `(16g+66) n ≤ κ n^e`. -/
theorem MINKT_NPHard (g κ e : ℕ) (hg : 1 ≤ g) (he : ∀ n, V.cg g * n ≤ κ * n ^ e) :
    NPHard (MINKT (VM g κ e)) := by
  rintro L ⟨v, a, d, a', d', hv, hL⟩
  refine ⟨R.redT g (V.cg g) v a d a' d', R.redT_polyTime g (V.cg g) v a d a' d', fun z => ?_⟩
  unfold R.redT R.red
  rw [mem_MINKT]
  constructor
  · intro hz
    exact V.core_yes g κ e (hv z) le_rfl ((hL z).mp hz)
  · intro hK
    by_contra hz
    have h := V.core_no g κ e (v := v) (z := z) (m := (z.length + a) ^ d)
      (M := (z.length + a') ^ d')
      le_rfl (he _) (fun h => hz ((hL z).mpr h))
    change Kt (VM g κ e) (V.cg g * (R.redX g v a d a' d' z).length) (R.redX g v a d a' d' z) = _ at h
    rw [h] at hK
    have h1 : (R.redX g v a d a' d' z).length + 2 ≤ R.redS v a d a' d' z := by exact_mod_cast hK
    have h2 := redS_lt g hg v a d a' d' z
    omega

/-- A concrete instance: `MINKT` is NP-hard for the universal machine `V_{1,82,1}`, which has
linear time overhead. -/
theorem MINKT_NPHard_concrete : NPHard (MINKT (VM 1 82 1)) := by
  refine MINKT_NPHard 1 82 1 le_rfl fun n => ?_
  have h1 : V.cg 1 = 82 := rfl
  rw [h1, pow_one]

end KtHardness
