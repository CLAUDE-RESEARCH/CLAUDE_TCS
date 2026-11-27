import KtHardness.LowWeightHit

/-!
# What a hitting set already proves (Santhanam's framework)

Points of `{0,1}ⁿ` are `Finset (Fin n)` (the coordinates equal to one). A class `𝒞` of Boolean functions is *closed under
zero-restrictions* if `T ↦ f (T ∩ S)` (set the variables outside `S` to zero) is in `𝒞` whenever `f` is.

* `ZeroRestr.hit_iff_noAnd`: every function of `𝒞` that accepts something accepts a point of weight at most `W` if and only if
  `𝒞` contains no conjunction `T ↦ (S ⊆ T)` with `|S| > W`. (Take a minimal accepted set `S`; on the subsets of `S` the function
  is the conjunction of `S`.) So the least accepted weight of a class is exactly the largest arity of AND it computes, and density
  plays no role: for `MOD_p ∘ AND_D` it is at most `(p - 1) * D` (`LowWeight.ModAnd.not_and`); for `MOD_6 ∘ AND_D` it lies between
  `Ω(D²)` (Barrington–Beigel–Rudich) and `2^{O(D)}` (Tardos–Barrington), and closing this gap is the open `Ω(log n)` frontier of
  composite-degree lower bounds.
* `ZeroRestr.oblivious_lb`: if a set `L` of points meets every function of `𝒞` with at least `m` accepted points, and the complement
  of `L` has at least `m` points, then the indicator of the complement of `L` is not in `𝒞`. So an oblivious sampler (a uniform point
  of a fixed set `L` of size at most `2ⁿ / n^k`) proves a non-uniform lower bound for the complement of `L`: a function in `P` if `L`
  is decidable, in `coNP` if `L` is the image of a fixed-time generator. That is stronger than the uniform NP lower bound that
  Santhanam's Theorem 21 draws from the sampler; new uniform bounds need samplers that read the circuit.
-/

namespace ZeroRestr

open Finset

variable {n : ℕ}

/-- `𝒞` is closed under setting the variables outside `S` to zero. -/
def Closed (𝒞 : Set (Finset (Fin n) → Bool)) : Prop :=
  ∀ f ∈ 𝒞, ∀ S : Finset (Fin n), (fun T => f (T ∩ S)) ∈ 𝒞

/-- The conjunction of the variables in `S`. -/
def andOf (S : Finset (Fin n)) : Finset (Fin n) → Bool := fun T => decide (S ⊆ T)

/-- **Hitting weight = arity of AND.** For a class closed under zero-restrictions, every accepting function accepts a point of
weight at most `W` if and only if no conjunction of more than `W` variables is in the class. -/
theorem hit_iff_noAnd {𝒞 : Set (Finset (Fin n) → Bool)} (h𝒞 : Closed 𝒞) (W : ℕ) :
    (∀ f ∈ 𝒞, (∃ T, f T = true) → ∃ T : Finset (Fin n), T.card ≤ W ∧ f T = true) ↔
      ∀ S : Finset (Fin n), W < S.card → andOf S ∉ 𝒞 := by
  classical
  constructor
  · intro hhit S hS hmem
    obtain ⟨T, hTc, hT⟩ := hhit _ hmem ⟨S, by simp [andOf]⟩
    have hST : S ⊆ T := by simpa [andOf] using hT
    have := Finset.card_le_card hST
    omega
  · rintro hno f hf ⟨T0, hT0⟩
    have hA : (univ.filter (fun T => f T = true)).Nonempty := ⟨T0, by simp [hT0]⟩
    obtain ⟨S, hSA, hSmin⟩ := Finset.exists_min_image _ Finset.card hA
    have hfS : f S = true := (Finset.mem_filter.mp hSA).2
    refine ⟨S, ?_, hfS⟩
    by_contra hcard
    push_neg at hcard
    apply hno S hcard
    have heq : (fun T => f (T ∩ S)) = andOf S := by
      funext T
      by_cases hST : S ⊆ T
      · simp [andOf, hST, hfS]
      · have hsub : T ∩ S ⊂ S := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, ?_⟩
          intro h
          apply hST
          rw [← h]
          exact Finset.inter_subset_left
        have hlt := Finset.card_lt_card hsub
        have hf' : f (T ∩ S) ≠ true := by
          intro h
          have := hSmin (T ∩ S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          omega
        simp only [andOf, hST, decide_false]
        simpa using hf'
    rw [← heq]
    exact h𝒞 f hf S

/-- The accepted points of `f`. -/
def acc (f : Finset (Fin n) → Bool) : Finset (Finset (Fin n)) := univ.filter (fun T => f T = true)

/-- **Oblivious samplers prove lower bounds.** If `L` meets every function of `𝒞` with at least `m` accepted points and its
complement has at least `m` points, then the indicator of the complement of `L` is not in `𝒞`. -/
theorem oblivious_lb {𝒞 : Set (Finset (Fin n) → Bool)} (L : Finset (Finset (Fin n))) (m : ℕ)
    (hL : ∀ f ∈ 𝒞, m ≤ (acc f).card → ∃ T ∈ L, f T = true) (hc : m ≤ (univ \ L).card) :
    (fun T => decide (T ∉ L)) ∉ 𝒞 := by
  classical
  intro hmem
  have hacc : acc (fun T => decide (T ∉ L)) = univ \ L := by
    ext T
    simp [acc]
  obtain ⟨T, hTL, hT⟩ := hL _ hmem (by rw [hacc]; exact hc)
  simp [hTL] at hT

end ZeroRestr

namespace LowWeight

/-- A `MOD_p ∘ AND_D` circuit (`p` prime, any size) cannot compute the conjunction of more than `(p - 1) * D` variables. -/
theorem ModAnd.not_and {n p : ℕ} [Fact p.Prime] (C : ModAnd n p) {D : ℕ} (hD : ∀ g ∈ C.gates, g.length ≤ D)
    (S : Finset (Fin n)) (hS : (p - 1) * D < S.card) (hC : ∀ T, C.accepts T ↔ S ⊆ T) : False := by
  obtain ⟨T, hTc, hT⟩ := C.exists_low_accept hD ⟨S, (hC S).mpr (Finset.Subset.refl S)⟩
  have := Finset.card_le_card ((hC T).mp hT)
  omega

end LowWeight
