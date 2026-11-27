import KtHardness.VBWitness

/-!
# Theorem B: NP-hardness of additive approximation for all time bounds
-/

namespace KtHardness

open P

namespace R

open Mac

/-- The program computing `z ↦ 1^N 0 redX(z)` with `N = |redPre(z)|`. -/
def redCmdX (g : ℕ) (v : Cmd) (a d a' d' : ℕ) : Cmd :=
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
  (.seq (.push 1 false) (addMul 1 4 3 1)))))))))))))))))))))))))

/-- Running time of `redCmdX`. -/
def TX (g : ℕ) (v : Cmd) (a d a' d' n : ℕ) : ℕ :=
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
  (1 + ((1 + 4) * preLen v a d a' d' n + 1)))))))))))))))))))))))))

lemma TX_polyBdd (g : ℕ) (v : Cmd) (a d a' d' : ℕ) : PolyBdd (TX g v a d a' d') := by
  unfold TX preLen
  repeat first
    | with_reducible exact PolyBdd.id
    | with_reducible exact PolyBdd.const _
    | with_reducible refine PolyBdd.add ?_ ?_
    | with_reducible refine PolyBdd.mul ?_ ?_
    | with_reducible refine PolyBdd.pow ?_ _

lemma redX_eq (g : ℕ) (v : Cmd) (a d a' d' : ℕ) (z : Str) :
    (rep (1 * preLen v a d a' d' z.length) ++ (false ::
      (rep (1 * (z.length + a) ^ d) ++ (false :: (rep (1 * (z.length + a') ^ d') ++ (false ::
        (E v.enc ++ (E z ++ (rep (1 * preLen v a d a' d' z.length ^ g) ++ [])))))))))
      = unary (redPre v a d a' d' z).length ++ redX g v a d a' d' z := by
  unfold redX outStr
  rw [preLen_eq, redPre]
  simp [preStr, unary]

lemma redCmdX_runs (g : ℕ) (v : Cmd) (a d a' d' : ℕ) (z : Str) :
    ∃ τ, Runs (redCmdX g v a d a' d') (initState z) (TX g v a d a' d' z.length) τ ∧
      τ 1 = unary (redPre v a d a' d' z).length ++ redX g v a d a' d' z := by
  have hfin := redX_eq g v a d a' d' z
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
  exact ⟨_, h1.seq (h2.seq (h3.seq (h4.seq (h4b.seq (h5.seq (h6.seq (h7.seq (h8.seq (h9.seq (h10.seq
    (h11.seq (h12.seq (h13.seq (h14.seq (h15.seq (h16.seq (h17.seq (h18.seq (h19.seq (h20.seq
      (h21.seq (h22.seq (h23.seq (h24.seq h25)))))))))))))))))))))))), rfl⟩

lemma redX_polyTime (g : ℕ) (v : Cmd) (a d a' d' : ℕ) :
    PolyTime (fun z => unary (redPre v a d a' d' z).length ++ redX g v a d a' d' z) :=
  polyTime_of_runs (TX_polyBdd g v a d a' d') fun z => redCmdX_runs g v a d a' d' z

end R

namespace VB

open Mac

/-- The machine `V^B_g`. -/
def vBCmd (g : ℕ) : Cmd := vB g 200 300

lemma vB_out {g : ℕ} {q x : Str} {t : ℕ} :
    (vBCmd g).machine.out q t x ↔
      ∃ τ m, Exec (vB g 200 300) (st q [] [] [] [] [] [] [] [] [] []) τ m ∧ m ≤ t ∧ τ 1 = x := by
  show (∃ τ m, Exec (vB g 200 300) (initState q) τ m ∧ m ≤ t ∧ τ 1 = x) ↔ _
  rw [initState_eq_st]

/-! ### Programs of the three modes -/

lemma out0 (g : ℕ) {p y : Str} {t : ℕ} (h : U.out p t y) :
    (vBCmd g).machine.out (false :: p) (t + p.length + 230 * y.length + 31) (false :: y) := by
  rw [vB_out]
  obtain ⟨m, hm, hex⟩ := mode0_runs (κ₁ := 200) (b := false) h
  refine ⟨_, m + 1, Exec.cond0 (l := p) (by simp) hex, ?_, rfl⟩
  unfold time0 at hm
  omega

lemma outP (g : ℕ) {p y : Str} {t j : ℕ} (h : U.out p t y) (hj : y.length ≤ j ^ g) :
    (vBCmd g).machine.out (true :: true :: (unary (4 * j) ++ p))
      (t + p.length + (10 * j + padTime g j y.length + time0 300 y.length) + 3) (true :: y) := by
  rw [vB_out]
  obtain ⟨m0, hm0, h0⟩ := V.pop0' true (true :: (unary (4 * j) ++ p))
  obtain ⟨m, hm, hex⟩ := modeP_runs (κ₂ := 300) (b := true) h hj
  exact ⟨_, _, Exec.cond1 (l := true :: (unary (4 * j) ++ p)) (by simp)
    (Exec.seq h0 (Exec.cond1 (l := unary (4 * j) ++ p) (by simp) hex)), by omega, rfl⟩

lemma outW (g : ℕ) {p y1 y2 rest w : Str} {m M t : ℕ}
    (hU : U.out p t (preStr m M y1 y2 ++ rest)) (hw : w.length ≤ m) {c : Cmd} {w0 : Str}
    {τv : State} {mv : ℕ} (hdec : y1 ++ (E y2 ++ w) = c.enc ++ w0)
    (hv : Exec c (initState w0) τv mv) (hmv : mv ≤ M) (hacc : τv 1 = [true]) :
    (vBCmd g).machine.out (true :: false :: (E w ++ p))
      (t + p.length + timeW (preStr m M y1 y2 ++ rest).length + 3)
      (true :: (preStr m M y1 y2 ++ rest)) := by
  rw [vB_out]
  obtain ⟨m0, hm0, h0⟩ := V.pop0' true (false :: (E w ++ p))
  obtain ⟨τ, ⟨k, hk, hex⟩, hτ⟩ := modeW_runs false hU hw hdec hv hmv hacc
  exact ⟨τ, _, Exec.cond1 (l := false :: (E w ++ p)) (by simp)
    (Exec.seq h0 (Exec.cond0 (l := E w ++ p) (by simp) hex)), by omega, hτ⟩

/-- Analysis of all programs of `V^B_g` with nonempty output. -/
lemma out_cases {g : ℕ} {q x : Str} {t : ℕ} (hx : x ≠ []) (h : (vBCmd g).machine.out q t x) :
    (∃ p y tp, q = false :: p ∧ x = false :: y ∧ U.out p tp y ∧
      tp + p.length + 200 * y.length + 4 ≤ t) ∨
    (∃ j p y tp, q = true :: true :: (unary (4 * j) ++ p) ∧ x = true :: y ∧ U.out p tp y ∧
      y.length ≤ j ^ g ∧ tp + p.length + 300 * y.length + 6 ≤ t) ∨
    (∃ m M y1 y2 rest w, w.length ≤ m ∧ x = true :: (preStr m M y1 y2 ++ rest) ∧
      ∃ c w0 τv mv, y1 ++ (E y2 ++ w) = c.enc ++ w0 ∧ Exec c (initState w0) τv mv ∧
        τv 1 = [true]) := by
  rw [vB_out] at h
  obtain ⟨τ, mm, hex, hmm, hτ⟩ := h
  unfold vB at hex
  cases hex with
  | condE h0 h =>
    exfalso
    cases h
    simp at hτ
    exact hx hτ
  | cond0 h0 h =>
    left
    rw [st_0] at h0
    subst h0
    obtain ⟨y, tp, hU, hy, ht⟩ := mode0_inv h
    refine ⟨_, y, tp, rfl, by rw [← hτ, hy], hU, by omega⟩
  | cond1 h0 h =>
    right
    rw [st_0] at h0
    subst h0
    rename_i l
    cases h with
    | seq hp h =>
    obtain ⟨e1, -⟩ := runs_eq hp (V.pop0' true l)
    subst e1
    have hpos := exec_pos hp
    cases h with
    | condE h1 h =>
      exfalso
      cases h
      simp at hτ
      exact hx hτ
    | cond0 h1 h =>
      right
      rw [st_0] at h1
      subst h1
      obtain ⟨m, M, y1, y2, rest, w, hw, hy, hrest⟩ := modeW_inv h
      exact ⟨m, M, y1, y2, rest, w, hw, by rw [← hτ, hy], hrest⟩
    | cond1 h1 h =>
      left
      rw [st_0] at h1
      subst h1
      obtain ⟨j, p, y, tp, hr, hU, hj, hy, ht⟩ := modeP_inv h
      subst hr
      exact ⟨j, p, y, tp, rfl, by rw [← hτ, hy], hU, hj, by omega⟩

/-! ### Universality -/

/-- Strings starting with `0` are described with one additional bit. -/
theorem Kt_vB_false (g : ℕ) {t s : ℕ} {y : Str} (h : Kt U t y ≤ (s : ℕ∞)) :
    Kt (vBCmd g).machine (t + s + 230 * y.length + 31) (false :: y) ≤ ((s + 1 : ℕ) : ℕ∞) := by
  obtain ⟨p, hp, hlen⟩ := Kt_le_iff.mp h
  rw [Kt_le_iff]
  exact ⟨false :: p, (vBCmd g).machine.mono (out0 g hp) (by omega), by simp; omega⟩

/-- Strings starting with `1` are described with `4j + 3` additional bits, where `j^g ≥ |y|`. -/
theorem Kt_vB_true (g : ℕ) {t s j : ℕ} {y : Str} (h : Kt U t y ≤ (s : ℕ∞))
    (hj : y.length ≤ j ^ g) :
    Kt (vBCmd g).machine
        (t + s + (10 * j + padTime g j y.length + time0 300 y.length) + 3) (true :: y) ≤
      ((s + 4 * j + 3 : ℕ) : ℕ∞) := by
  obtain ⟨p, hp, hlen⟩ := Kt_le_iff.mp h
  rw [Kt_le_iff]
  refine ⟨true :: true :: (unary (4 * j) ++ p), (vBCmd g).machine.mono (outP g hp hj) (by omega), ?_⟩
  simp [unary]; omega

/-! ### The gap -/

lemma preStr_append_inj {m m' M M' : ℕ} {y1 y1' y2 y2' r r' : Str}
    (h : preStr m M y1 y2 ++ r = preStr m' M' y1' y2' ++ r') :
    m = m' ∧ M = M' ∧ y1 = y1' ∧ y2 = y2' ∧ r = r' := by
  simp only [preStr, List.append_assoc] at h
  obtain ⟨h1, h2⟩ := unary_inj h
  obtain ⟨h3, h4⟩ := unary_inj h2
  obtain ⟨h5, h6⟩ := E_inj h4
  obtain ⟨h7, h8⟩ := E_inj h6
  exact ⟨h1, h3, h5, h7, h8⟩

theorem gap_yes (g : ℕ) {v : Cmd} {z : Str} {m M : ℕ}
    (hv : ∀ w : Str, w.length ≤ m → ∃ τ, Runs v (initState (E z ++ w)) M τ)
    (hz : ∃ w, w.length ≤ m ∧ Accepts v (E z ++ w)) (t k : ℕ)
    (hk : Kt (vBCmd g).machine t (false :: outStr g (preStr m M v.enc z)) = (k : ℕ∞)) :
    Kt (vBCmd g).machine t (true :: outStr g (preStr m M v.enc z)) ≤
      ((k + 2 * m + 2 : ℕ) : ℕ∞) := by
  obtain ⟨w, hw, τ, m', hex, hacc⟩ := hz
  obtain ⟨τ', m1, hm1, hex'⟩ := hv w hw
  obtain ⟨e1, e2⟩ := hex.det hex'
  subst e1; subst e2
  obtain ⟨q, hq, hlen⟩ := Kt_le_iff.mp (le_of_eq hk)
  rcases out_cases (by simp) hq with ⟨p, y, tp, hqp, hxy, hU, ht⟩ | ⟨j, p, y, tp, -, hxy, -⟩ |
    ⟨m2, M2, y1, y2, rest, w2, -, hxy, -⟩
  · obtain rfl : outStr g (preStr m M v.enc z) = y := by simpa using hxy
    rw [Kt_le_iff]
    refine ⟨true :: false :: (E w ++ p), (vBCmd g).machine.mono
      (outW g (rest := rep ((preStr m M v.enc z).length ^ g)) hU hw (c := v) (w0 := E z ++ w) rfl
        hex hm1 hacc) ?_, ?_⟩
    · have hl : 1 ≤ (outStr g (preStr m M v.enc z)).length := by
        rw [outStr_length, preStr_length]; omega
      change tp + p.length + timeW (outStr g (preStr m M v.enc z)).length + 3 ≤ t
      unfold timeW
      omega
    · rw [hqp] at hlen
      simp only [List.length_cons] at hlen
      simp only [List.length_cons, List.length_append, E_length]
      omega
  · simp at hxy
  · simp at hxy

theorem gap_no (g : ℕ) (hg : 1 ≤ g) {v : Cmd} {z : Str} {m M : ℕ}
    (hz : ¬ ∃ w, w.length ≤ m ∧ Accepts v (E z ++ w)) (t k : ℕ)
    (hk : Kt (vBCmd g).machine t (false :: outStr g (preStr m M v.enc z)) = (k : ℕ∞)) :
    ((k + 4 * (preStr m M v.enc z).length + 2 : ℕ) : ℕ∞) ≤
      Kt (vBCmd g).machine t (true :: outStr g (preStr m M v.enc z)) := by
  refine le_iInf ?_
  rintro ⟨q, hq⟩
  show ((k + 4 * (preStr m M v.enc z).length + 2 : ℕ) : ℕ∞) ≤ (q.length : ℕ∞)
  rcases out_cases (by simp) hq with ⟨p, y, tp, -, hxy, -⟩ | ⟨j, p, y, tp, hqp, hxy, hU, hj, ht⟩ |
    ⟨m2, M2, y1, y2, rest, w2, hw2, hxy, c, w0, τv, mv, hdec, hv, hacc⟩
  · simp at hxy
  · obtain rfl : outStr g (preStr m M v.enc z) = y := by simpa using hxy
    have hl : 1 ≤ (outStr g (preStr m M v.enc z)).length := by
      rw [outStr_length, preStr_length]; omega
    have h0 := (vBCmd g).machine.mono (out0 g hU)
      (show tp + p.length + 230 * (outStr g (preStr m M v.enc z)).length + 31 ≤ t by omega)
    have h1 : Kt (vBCmd g).machine t (false :: outStr g (preStr m M v.enc z)) ≤
        ((p.length + 1 : ℕ) : ℕ∞) := Kt_le_iff.mpr ⟨false :: p, h0, by simp⟩
    rw [hk] at h1
    have h2 : k ≤ p.length + 1 := by exact_mod_cast h1
    have h3 : (preStr m M v.enc z).length ≤ j := by
      have h4 : (preStr m M v.enc z).length ^ g ≤ j ^ g := by
        rw [outStr_length] at hj; omega
      exact (Nat.pow_le_pow_iff_left (by omega)).mp h4
    have h5 : k + 4 * (preStr m M v.enc z).length + 2 ≤ q.length := by
      rw [hqp]; simp [unary]; omega
    exact_mod_cast h5
  · exfalso
    have hxy' : preStr m M v.enc z ++ rep ((preStr m M v.enc z).length ^ g) =
        preStr m2 M2 y1 y2 ++ rest := by simpa [outStr] using hxy
    obtain ⟨e1, e2, e3, e4, e5⟩ := preStr_append_inj hxy'
    subst e1; subst e2; subst e3; subst e4
    obtain ⟨e6, e7⟩ := Cmd.enc_inj hdec
    subst e6; subst e7
    exact hz ⟨w2, hw2, τv, mv, hv, hacc⟩

end VB

lemma padTime_mono (g : ℕ) {j j' l l' : ℕ} (hj : j ≤ j') (hl : l ≤ l') :
    VB.padTime g j l ≤ VB.padTime g j' l' := by
  unfold VB.padTime
  have h1 : (j + 1) ^ g ≤ (j' + 1) ^ g := Nat.pow_le_pow_left (by omega) g
  have h2 : j ^ g ≤ j' ^ g := Nat.pow_le_pow_left hj g
  have h3 : 16 * g * (j + 1) ^ g ≤ 16 * g * (j' + 1) ^ g := Nat.mul_le_mul_left _ h1
  omega

lemma PolyBdd.double {f : ℕ → ℕ} (hf : PolyBdd f) : PolyBdd fun n => f (2 * n) := by
  obtain ⟨a, d, hd⟩ := hf
  exact ((((PolyBdd.const 2).mul PolyBdd.id).add (PolyBdd.const a)).pow d).mono
    fun n => hd (2 * n)

/-- Deleting the first bit costs `O(1)`. -/
theorem Kt_U_tail : ∃ c : ℕ, ∀ (t s : ℕ) (b : Bool) (y : Str), Kt U t (b :: y) ≤ (s : ℕ∞) →
    Kt U (t + s + 2) y ≤ ((s + c : ℕ) : ℕ∞) := by
  refine ⟨(Cmd.seq .eval (.pop 1)).enc.length, fun t s b y h => ?_⟩
  obtain ⟨p, hp, hlen⟩ := Kt_le_iff.mp h
  obtain ⟨τ, m, hex, hm, hτ⟩ := eval_realises_U hp
  refine (Kt_U_le_of_exec (w := p) (Exec.seq hex (Exec.pop 1 τ)) (t := t + s + 2) (by omega)
    (by simp [hτ])).trans ?_
  have h1 : (Cmd.seq .eval (.pop 1)).enc.length + p.length ≤
      s + (Cmd.seq .eval (.pop 1)).enc.length := by omega
  exact_mod_cast h1

/-- Every string has a literal description: `K_U^{8|x|+2}(x) ≤ |x| + O(1)`. -/
theorem Kt_U_le_length : ∃ c : ℕ, ∀ x : Str,
    Kt U (8 * x.length + 2) x ≤ ((x.length + c : ℕ) : ℕ∞) := by
  refine ⟨(Cmd.seq (.loop 0 (move 0 7)) (.loop 7 (move 7 1))).enc.length, fun x => ?_⟩
  have h1 := V.move_0_7 x [] [] [] [] [] [] [] [] [] []
  have h2 := V.move_7_1 (x.reverse ++ []) [] [] [] [] [] [] [] [] [] []
  have e : (x.reverse ++ []).reverse ++ [] = x := by simp
  rw [e] at h2
  obtain ⟨m, hm, hex⟩ := h1.seq h2
  rw [← initState_eq_st] at hex
  refine (Kt_U_le_of_exec hex (t := 8 * x.length + 2) (by simp at hm; omega) rfl).trans ?_
  exact le_of_eq (by rw [Nat.add_comm])

namespace VB

lemma Kt_vB_nil (g : ℕ) : Kt (vBCmd g).machine 2 [] ≤ ((0 : ℕ) : ℕ∞) := by
  rw [Kt_le_iff]
  exact ⟨[], ⟨initState [], 2, Exec.condE (by simp [initState]) (Exec.skip _), le_rfl, by simp [initState]⟩, le_rfl⟩

/-- `V^B_g` is universal up to the additive term `4j + O(1)`, where `j^g ≥ |x|`. -/
theorem near_optimal (g : ℕ) : ∃ (c : ℕ) (P : ℕ → ℕ), PolyBdd P ∧
    ∀ (t s j : ℕ) (x : Str), Kt U t x ≤ (s : ℕ∞) → x.length ≤ j ^ g →
      Kt (vBCmd g).machine (t + 2 * s + P (j + x.length)) x ≤ ((s + 4 * j + c : ℕ) : ℕ∞) := by
  obtain ⟨c0, hc0⟩ := Kt_U_tail
  refine ⟨c0 + 3, fun n => 240 * n + (16 * g * (n + 1) ^ g + (2 * n ^ g + (10 * n + (10 * n + 20)))) +
      (330 * n + 40) + (c0 + 40), ?_, ?_⟩
  · repeat first
      | with_reducible exact PolyBdd.id
      | with_reducible exact PolyBdd.const _
      | with_reducible refine PolyBdd.add ?_ ?_
      | with_reducible refine PolyBdd.mul ?_ ?_
      | with_reducible refine PolyBdd.pow ?_ _
  · intro t s j x h hj
    rcases x with _ | ⟨b, y⟩
    · refine (Kt_mono_time (by dsimp only; omega) _).trans ((Kt_vB_nil g).trans ?_)
      exact_mod_cast Nat.zero_le _
    · have hy := hc0 t s b y h
      have hly : (b :: y).length = y.length + 1 := by simp
      cases b with
      | false =>
        refine (Kt_mono_time ?_ _).trans ((Kt_vB_false g hy).trans ?_)
        · dsimp only; omega
        · have h1 : s + c0 + 1 ≤ s + 4 * j + (c0 + 3) := by omega
          exact_mod_cast h1
      | true =>
        refine (Kt_mono_time ?_ _).trans ((Kt_vB_true g hy (j := j) (by omega)).trans ?_)
        · have h1 := padTime_mono g (show j ≤ j + (true :: y).length by omega)
            (show y.length ≤ j + (true :: y).length by omega)
          unfold VB.padTime at h1 ⊢
          unfold VB.time0
          dsimp only
          omega
        · have h1 : s + c0 + 4 * j + 3 ≤ s + 4 * j + (c0 + 3) := by omega
          exact_mod_cast h1

/-- For polynomial and larger time bounds the complexity with respect to `V^B_g` is finite. -/
theorem Kt_vB_finite (g : ℕ) (hg : 1 ≤ g) : ∃ Q : ℕ → ℕ, PolyBdd Q ∧
    ∀ (t : ℕ) (x : Str), Q x.length ≤ t → ∃ k : ℕ, Kt (vBCmd g).machine t x = (k : ℕ∞) := by
  obtain ⟨c, P, hP, h⟩ := near_optimal g
  obtain ⟨c1, h1⟩ := Kt_U_le_length
  refine ⟨fun n => (8 * n + 2) + 2 * (n + c1) + P (2 * n), ?_, fun t x ht => ?_⟩
  · refine PolyBdd.add (PolyBdd.add ?_ ?_) hP.double
    · exact ((PolyBdd.const 8).mul PolyBdd.id).add (PolyBdd.const 2)
    · exact (PolyBdd.const 2).mul (PolyBdd.id.add (PolyBdd.const c1))
  · have h2 := h _ _ x.length x (h1 x) (Nat.le_self_pow (by omega) _)
    rw [← two_mul] at h2
    have h3 : Kt (vBCmd g).machine t x ≤ _ := (Kt_mono_time ht x).trans h2
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp
      (ne_top_of_le_ne_top (ENat.natCast_ne_top _) h3)
    exact ⟨k, hk.symm⟩

end VB

/-- **Theorem B.** Let `g ≥ 1`. There is a machine `V`, given by an explicit command, such that:
* (near-optimality) if `K_U^t(x) ≤ s` and `|x| ≤ j^g` then `K_V^{t'}(x) ≤ s + 4j + O(1)` where `t'`
  is larger than `t + 2s` only by a polynomial in `j + |x|`; conversely
  `K_U^t(x) ≤ K_V^t(x) + O(1)`;
* (finiteness) `K_V^t(x) < ∞` as soon as `t ≥ Q(|x|)`, for a polynomial `Q`;
* (hardness) for every `L ∈ NP` there are a string `x = x(z)` and a number `N = N(z)`, both computable
  in polynomial time, with `1, |z| ≤ N` and `N^g ≤ |x| ≤ 2 N^g`, such that for **every** time bound
  `t` for which `k = K_V^t(0x)` is finite: if `z ∈ L` then `K_V^t(1x) ≤ k + 2N + 2`, and if `z ∉ L`
  then `K_V^t(1x) ≥ k + 4N + 2`.

So approximating `K_V^t` within an additive error smaller than `N/2` (about `|x|^{1/g}/2`) is NP-hard
for every time bound, see `additive_approximation_decides`. Note that the error is smaller than the
additive term `4j + O(1)` in the near-optimality of `V`. -/
theorem NP_hardness_additive_all_times (g : ℕ) (hg : 1 ≤ g) :
    ∃ V : Cmd,
      (∃ (c : ℕ) (P : ℕ → ℕ), PolyBdd P ∧ ∀ (t s j : ℕ) (x : Str), Kt U t x ≤ (s : ℕ∞) →
        x.length ≤ j ^ g →
        Kt V.machine (t + 2 * s + P (j + x.length)) x ≤ ((s + 4 * j + c : ℕ) : ℕ∞)) ∧
      (∀ (t : ℕ) (x : Str), Kt U t x ≤ Kt V.machine t x + (V.enc.length : ℕ∞)) ∧
      (∃ Q : ℕ → ℕ, PolyBdd Q ∧ ∀ (t : ℕ) (x : Str), Q x.length ≤ t →
        ∃ k : ℕ, Kt V.machine t x = (k : ℕ∞)) ∧
      ∀ L, InNP L → ∃ (N : Str → ℕ) (x : Str → Str),
        PolyTime (fun z => unary (N z) ++ x z) ∧
        (∀ z, 1 ≤ N z ∧ z.length ≤ N z ∧ N z ^ g ≤ (x z).length ∧
          (x z).length ≤ 2 * N z ^ g) ∧
        ∀ (z : Str) (t k : ℕ), Kt V.machine t (false :: x z) = (k : ℕ∞) →
          (z ∈ L → Kt V.machine t (true :: x z) ≤ ((k + 2 * N z + 2 : ℕ) : ℕ∞)) ∧
          (z ∉ L → ((k + 4 * N z + 2 : ℕ) : ℕ∞) ≤ Kt V.machine t (true :: x z)) := by
  refine ⟨VB.vBCmd g, VB.near_optimal g, fun t x => Kt_U_le_machine _ t x,
    VB.Kt_vB_finite g hg, ?_⟩
  rintro L ⟨v, a, d, a', d', hv, hL⟩
  refine ⟨fun z => (R.redPre v a d a' d' z).length, R.redX g v a d a' d',
    R.redX_polyTime g v a d a' d', fun z => ?_, fun z t k hk => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · have h0 := preStr_length ((z.length + a) ^ d) ((z.length + a') ^ d') v.enc z
    refine ⟨by unfold R.redPre; dsimp only; omega, by unfold R.redPre; dsimp only; omega, ?_⟩
    show (R.redPre v a d a' d' z).length ^ g ≤ (R.redX g v a d a' d' z).length ∧
      (R.redX g v a d a' d' z).length ≤ 2 * (R.redPre v a d a' d' z).length ^ g
    unfold R.redX
    rw [outStr_length]
    have h1 : (R.redPre v a d a' d' z).length ≤ (R.redPre v a d a' d' z).length ^ g :=
      Nat.le_self_pow (by omega) _
    omega
  · refine (VB.gap_yes g (hv z) ((hL z).mp hz) t k hk).trans ?_
    have h1 : (z.length + a) ^ d ≤ (R.redPre v a d a' d' z).length := by
      unfold R.redPre
      rw [preStr_length]; omega
    have h2 : k + 2 * (z.length + a) ^ d + 2 ≤ k + 2 * (R.redPre v a d a' d' z).length + 2 := by
      omega
    exact_mod_cast h2
  · exact VB.gap_no g hg (fun h => hz ((hL z).mpr h)) t k hk

/-- Consequently every function `A` that approximates `K_V^t` on the two strings `0x` and `1x` within
an additive error `e < N / 2` decides `L` with two queries, for any time bound `t` for which both
values are finite (so for all `t ≥ Q(|x| + 1)`). -/
theorem additive_approximation_decides {V : Cmd} {L : Set Str} {N : Str → ℕ} {x : Str → Str}
    (h : ∀ (z : Str) (t k : ℕ), Kt V.machine t (false :: x z) = (k : ℕ∞) →
      (z ∈ L → Kt V.machine t (true :: x z) ≤ ((k + 2 * N z + 2 : ℕ) : ℕ∞)) ∧
      (z ∉ L → ((k + 4 * N z + 2 : ℕ) : ℕ∞) ≤ Kt V.machine t (true :: x z)))
    {z : Str} {t k0 k1 e : ℕ} (h0 : Kt V.machine t (false :: x z) = (k0 : ℕ∞))
    (h1 : Kt V.machine t (true :: x z) = (k1 : ℕ∞)) (he : 2 * e < N z) (A : Str → ℕ)
    (ha0 : A (false :: x z) ≤ k0 + e ∧ k0 ≤ A (false :: x z) + e)
    (ha1 : A (true :: x z) ≤ k1 + e ∧ k1 ≤ A (true :: x z) + e) :
    z ∈ L ↔ A (true :: x z) < A (false :: x z) + 3 * N z + 2 := by
  obtain ⟨hy, hn⟩ := h z t k0 h0
  rw [h1] at hy hn
  constructor
  · intro hz
    have h2 : k1 ≤ k0 + 2 * N z + 2 := by exact_mod_cast hy hz
    omega
  · intro hlt
    by_contra hz
    have h2 : k0 + 4 * N z + 2 ≤ k1 := by exact_mod_cast hn hz
    omega

end KtHardness
