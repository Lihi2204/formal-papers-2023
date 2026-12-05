module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amine Bahayou, "Bialgebra Structures on
   Flat Lie Algebras and Their Poisson-Lie Groups", arXiv:2310.12966v2,
   https://arxiv.org/abs/2310.12966. Original paper copyright (c) 2023 Amine Bahayou, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12966.DualBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Invariant Bivectors on Flat Lie Algebras

Coordinate characterization of `ad`-invariant bivectors `(⋀^2 g)^g` on `FlatLieAlgebra k₀ l₀ m Λ`
(`arXiv:2310.12966v2`, Section 2).

## References

* Amine Bahayou, *Bialgebra Structures on Flat Lie Algebras and Their Poisson-Lie Groups*,
  `arXiv:2310.12966v2`, Section 2.
-/

public section

namespace Papers.arxiv_2310_12966

/-! ### 3. Coordinate Characterization of Invariant Bivectors (Proposition 2.5) -/

section InvariantBivectors

lemma charMatrix_row_nonzero {k₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}
    (hΛ : IsCharacteristicMatrix Λ) (j : Fin m) :
    ∃ l : Fin k₀, Λ j l ≠ 0 := by
  by_contra hall; push Not at hall
  exact hΛ.2.1 j (funext hall)

lemma charMatrix_mulVec_injective {k₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}
    (hΛ : IsCharacteristicMatrix Λ) :
    Function.Injective Λ.mulVecLin := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker] at hv
  have hlin := Fintype.linearIndependent_iff.mp hΛ.2.2.1 v
  have hsum : ∑ i : Fin k₀, v i • Λ.col i = 0 := by
    ext j
    have hj := congrFun hv j
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mul_comm] using hj
  ext i
  exact hlin hsum i

/-- Coordinate characterization of `ad`-invariant bivectors supporting Proposition 2.5 (`prop:inv2`)
of `arXiv:2310.12966v2`: for a flat Lie algebra with characteristic matrix `Λ`, a bivector `r` with
canonical coordinates `C = coeffsOfWedge2 r` is `ad`-invariant (`r ∈ invariantWedge2`) if and only
if `a = b = c = e = g = h = 0` and, for every `i < j`, either row `L_j = ε L_i` (`ε = ±1`) with
`p_{ij} = ε m_{ij}` and `n_{ji} = ε n_{ij}` (spanning `A_{ij} ⊕ B_{ij}`), or
`m_{ij} = p_{ij} = n_{ij} = n_{ji} = 0`. -/
theorem lemma_invariantWedge2 {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}
    (hΛ : IsCharacteristicMatrix Λ)
    (r : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)) :
    r ∈ invariantWedge2 ℝ (FlatLieAlgebra k₀ l₀ m Λ) ↔
      let C := coeffsOfWedge2 r
      (∀ i j : Fin k₀, C.a i j = 0) ∧
      (∀ i : Fin k₀, ∀ j : Fin l₀, C.b i j = 0) ∧
      (∀ i : Fin k₀, ∀ j : Fin m, C.c i j = 0) ∧
      (∀ i : Fin k₀, ∀ j : Fin m, C.e i j = 0) ∧
      (∀ i : Fin l₀, ∀ j : Fin m, C.g i j = 0) ∧
      (∀ i : Fin l₀, ∀ j : Fin m, C.h i j = 0) ∧
      (∀ i j : Fin m, i < j →
        (∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
          (∀ l : Fin k₀, Λ j l = ε * Λ i l) ∧
          C.pCoeff i j = ε * C.mCoeff i j ∧
          C.nCoeff j i = ε * C.nCoeff i j) ∨
        (C.mCoeff i j = 0 ∧ C.pCoeff i j = 0 ∧ C.nCoeff i j = 0 ∧ C.nCoeff j i = 0)) := by
  dsimp only
  set C := coeffsOfWedge2 r
  have hinj := charMatrix_mulVec_injective hΛ
  have hinv_basis : r ∈ invariantWedge2 ℝ (FlatLieAlgebra k₀ l₀ m Λ) ↔
      (∀ l : Fin k₀, adWedge2 (R := ℝ) (sVec k₀ l₀ m Λ l) r = 0) ∧
      (∀ l : Fin m, adWedge2 (R := ℝ) (dOdd k₀ l₀ m Λ l) r = 0) ∧
      (∀ l : Fin m, adWedge2 (R := ℝ) (dEven k₀ l₀ m Λ l) r = 0) := by
    rw [mem_invariantWedge2_iff]
    refine ⟨fun h ↦ ⟨fun l ↦ h _, fun l ↦ h _, fun l ↦ h _⟩, fun ⟨hs, ho, he⟩ x ↦ ?_⟩
    have had_add : ∀ a b : FlatLieAlgebra k₀ l₀ m Λ,
        adWedge2 (R := ℝ) (a + b) r = adWedge2 (R := ℝ) a r + adWedge2 (R := ℝ) b r := by
      intro a b
      have h : adWedge2 (R := ℝ) (a + b) = adWedge2 (R := ℝ) a + adWedge2 (R := ℝ) b := by
        apply linearMap_wedge2_ext; intro u v; simp [add_lie]; abel
      exact congrArg (fun f : ⋀[ℝ]^2 _ →ₗ[ℝ] ⋀[ℝ]^2 _ ↦ f r) h
    have had_smul : ∀ (c : ℝ) (a : FlatLieAlgebra k₀ l₀ m Λ),
        adWedge2 (R := ℝ) (c • a) r = c • adWedge2 (R := ℝ) a r := by
      intro c a
      have h : adWedge2 (R := ℝ) (c • a) = c • adWedge2 (R := ℝ) a := by
        apply linearMap_wedge2_ext; intro u v; simp [smul_lie, smul_add]
      exact congrArg (fun f : ⋀[ℝ]^2 _ →ₗ[ℝ] ⋀[ℝ]^2 _ ↦ f r) h
    have had_sum : ∀ (s : Finset (FlatLieIndex k₀ l₀ m))
        (f : FlatLieIndex k₀ l₀ m → FlatLieAlgebra k₀ l₀ m Λ),
        adWedge2 (R := ℝ) (∑ i ∈ s, f i) r = ∑ i ∈ s, adWedge2 (R := ℝ) (f i) r := by
      intro s f
      induction s using Finset.induction_on with
      | empty =>
          have h : adWedge2 (R := ℝ) (0 : FlatLieAlgebra k₀ l₀ m Λ) = 0 := by
            apply linearMap_wedge2_ext; intro u v; simp
          simp [congrArg (fun g : ⋀[ℝ]^2 _ →ₗ[ℝ] ⋀[ℝ]^2 _ ↦ g r) h]
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, had_add, ih]
    rw [← (flatLieBasis k₀ l₀ m Λ).sum_repr x, had_sum]
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    rw [had_smul]
    rcases idx with i | j | ⟨j, p⟩
    · change ((flatLieBasis k₀ l₀ m Λ).repr x) (Sum.inl i) •
        adWedge2 (R := ℝ) (sVec k₀ l₀ m Λ i) r = 0
      simp [hs]
    · change ((flatLieBasis k₀ l₀ m Λ).repr x) (Sum.inr (Sum.inl j)) •
        adWedge2 (R := ℝ) (zVec k₀ l₀ m Λ j) r = 0
      have hz0 : adWedge2 (R := ℝ) (zVec k₀ l₀ m Λ j) = 0 := by
        apply linearMap_wedge2_ext; intro u v; simp [adWedge2_wedge2]
      simp [hz0]
    · fin_cases p
      · change ((flatLieBasis k₀ l₀ m Λ).repr x) (Sum.inr (Sum.inr (j, 0))) •
          adWedge2 (R := ℝ) (dOdd k₀ l₀ m Λ j) r = 0
        simp [ho]
      · change ((flatLieBasis k₀ l₀ m Λ).repr x) (Sum.inr (Sum.inr (j, 1))) •
          adWedge2 (R := ℝ) (dEven k₀ l₀ m Λ j) r = 0
        simp [he]
  rw [hinv_basis]
  constructor
  · rintro ⟨hs, ho, he⟩
    have hce : ∀ i : Fin k₀, ∀ j : Fin m, C.c i j = 0 ∧ C.e i j = 0 := by
      intro i j
      have h1 : ∀ l : Fin k₀, Λ j l * C.e i j = 0 := fun l ↦ by
        have h0 := congrArg (pairWedge2 (sDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j)) (hs l)
        rw [pairWedge2_adWedge2] at h0
        simpa [C, coeffsOfWedge2_def, pairWedge2_neg_right] using h0
      have h2 : ∀ l : Fin k₀, Λ j l * C.c i j = 0 := fun l ↦ by
        have h0 := congrArg (pairWedge2 (sDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j)) (hs l)
        rw [pairWedge2_adWedge2] at h0
        simpa [C, coeffsOfWedge2_def, pairWedge2_neg_right] using h0
      obtain ⟨l, hl⟩ := charMatrix_row_nonzero hΛ j
      exact ⟨mul_eq_zero.mp (h2 l) |>.resolve_left hl, mul_eq_zero.mp (h1 l) |>.resolve_left hl⟩
    have hgh : ∀ i : Fin l₀, ∀ j : Fin m, C.g i j = 0 ∧ C.h i j = 0 := by
      intro i j
      have h1 : ∀ l : Fin k₀, Λ j l * C.h i j = 0 := fun l ↦ by
        have h0 := congrArg (pairWedge2 (zDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j)) (hs l)
        rw [pairWedge2_adWedge2] at h0
        simpa [C, coeffsOfWedge2_def, pairWedge2_neg_right] using h0
      have h2 : ∀ l : Fin k₀, Λ j l * C.g i j = 0 := fun l ↦ by
        have h0 := congrArg (pairWedge2 (zDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j)) (hs l)
        rw [pairWedge2_adWedge2] at h0
        simpa [C, coeffsOfWedge2_def, pairWedge2_neg_right] using h0
      obtain ⟨l, hl⟩ := charMatrix_row_nonzero hΛ j
      exact ⟨mul_eq_zero.mp (h2 l) |>.resolve_left hl, mul_eq_zero.mp (h1 l) |>.resolve_left hl⟩
    have ha : ∀ i j : Fin k₀, C.a i j = 0 := by
      have hpair_s : ∀ i p : Fin k₀, pairWedge2 (sDual k₀ l₀ m Λ i) (sDual k₀ l₀ m Λ p) r = 0 := by
        intro i p
        have hv : Λ.mulVecLin (fun q : Fin k₀ ↦
            pairWedge2 (sDual k₀ l₀ m Λ q) (sDual k₀ l₀ m Λ p) r) = Λ.mulVecLin 0 := by
          ext l
          have h0 := congrArg (pairWedge2 (sDual k₀ l₀ m Λ p) (dEvenDual k₀ l₀ m Λ l)) (ho l)
          rw [pairWedge2_adWedge2] at h0
          simp only [sDual_comp_ad_dOdd, dEvenDual_comp_ad_dOdd, ↓reduceIte,
            pairWedge2_zero_left, pairWedge2_neg_right, pairWedge2_sum_right,
            pairWedge2_smul_right, map_zero, zero_add, neg_eq_zero] at h0
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply,
            mul_zero, Finset.sum_const_zero]
          have h0' : ∑ q : Fin k₀,
              -(Λ l q * pairWedge2 (sDual k₀ l₀ m Λ p) (sDual k₀ l₀ m Λ q) r) = 0 := by
            simpa [Finset.sum_neg_distrib] using h0
          refine (Finset.sum_congr rfl fun q _ ↦ ?_).trans h0'
          rw [pairWedge2_swap (sDual k₀ l₀ m Λ p) (sDual k₀ l₀ m Λ q) r]
          ring
        exact congrFun (hinj hv) i
      intro i j
      simp only [C, coeffsOfWedge2_def]
      split_ifs with hlt
      · exact hpair_s i j
      · rfl
    have hb : ∀ i : Fin k₀, ∀ j : Fin l₀, C.b i j = 0 := by
      intro i j
      have hv : Λ.mulVecLin (fun q : Fin k₀ ↦
          pairWedge2 (sDual k₀ l₀ m Λ q) (zDual k₀ l₀ m Λ j) r) = Λ.mulVecLin 0 := by
        ext l
        have h0 := congrArg (pairWedge2 (zDual k₀ l₀ m Λ j) (dEvenDual k₀ l₀ m Λ l)) (ho l)
        rw [pairWedge2_adWedge2] at h0
        simp only [zDual_comp_ad_dOdd, dEvenDual_comp_ad_dOdd, ↓reduceIte,
          pairWedge2_zero_left, pairWedge2_neg_right, pairWedge2_sum_right,
          pairWedge2_smul_right, map_zero, zero_add, neg_eq_zero] at h0
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply,
          mul_zero, Finset.sum_const_zero]
        have h0' : ∑ q : Fin k₀,
            -(Λ l q * pairWedge2 (zDual k₀ l₀ m Λ j) (sDual k₀ l₀ m Λ q) r) = 0 := by
          simpa [Finset.sum_neg_distrib] using h0
        refine (Finset.sum_congr rfl fun q _ ↦ ?_).trans h0'
        rw [pairWedge2_swap (zDual k₀ l₀ m Λ j) (sDual k₀ l₀ m Λ q) r]
        ring
      exact congrFun (hinj hv) i
    have hmpn : ∀ i j : Fin m, i < j →
        (∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
          (∀ l : Fin k₀, Λ j l = ε * Λ i l) ∧
          C.pCoeff i j = ε * C.mCoeff i j ∧
          C.nCoeff j i = ε * C.nCoeff i j) ∨
        (C.mCoeff i j = 0 ∧ C.pCoeff i j = 0 ∧ C.nCoeff i j = 0 ∧ C.nCoeff j i = 0) := by
      intro i j hij
      have hsys1 : ∀ l : Fin k₀, -Λ j l * C.nCoeff i j + Λ i l * C.nCoeff j i = 0 := fun l ↦ by
        have h0 := congrArg (pairWedge2 (dOddDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j)) (hs l)
        rw [pairWedge2_adWedge2] at h0
        simp only [dOddDual_comp_ad_sVec, pairWedge2_smul_left, pairWedge2_smul_right,
          map_zero] at h0
        have hswap : pairWedge2 (dEvenDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j) r =
            -pairWedge2 (dOddDual k₀ l₀ m Λ j) (dEvenDual k₀ l₀ m Λ i) r :=
          pairWedge2_swap _ _ r
        rw [hswap] at h0
        change -Λ j l * pairWedge2 (dOddDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) r +
          Λ i l * pairWedge2 (dOddDual k₀ l₀ m Λ j) (dEvenDual k₀ l₀ m Λ i) r = 0
        linarith
      have hsys2 : ∀ l : Fin k₀, Λ j l * C.mCoeff i j - Λ i l * C.pCoeff i j = 0 := fun l ↦ by
        have h0 := congrArg (pairWedge2 (dOddDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j)) (hs l)
        rw [pairWedge2_adWedge2] at h0
        simp only [dOddDual_comp_ad_sVec, dEvenDual_comp_ad_sVec, pairWedge2_smul_left,
          pairWedge2_smul_right, map_zero] at h0
        change Λ j l *
            (if i < j then pairWedge2 (dOddDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j) r else 0) -
          Λ i l *
            (if i < j then pairWedge2 (dEvenDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) r else 0) =
          0
        simp only [hij, ↓reduceIte]
        linarith
      have hsys1' : ∀ l : Fin k₀, -Λ i l * C.nCoeff i j + Λ j l * C.nCoeff j i = 0 := fun l ↦ by
        have h0 := congrArg (pairWedge2 (dEvenDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j)) (hs l)
        rw [pairWedge2_adWedge2] at h0
        simp only [dEvenDual_comp_ad_sVec, pairWedge2_smul_left, pairWedge2_smul_right,
          map_zero] at h0
        have hswap : pairWedge2 (dEvenDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j) r =
            -pairWedge2 (dOddDual k₀ l₀ m Λ j) (dEvenDual k₀ l₀ m Λ i) r :=
          pairWedge2_swap _ _ r
        rw [hswap] at h0
        change -Λ i l * pairWedge2 (dOddDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) r +
          Λ j l * pairWedge2 (dOddDual k₀ l₀ m Λ j) (dEvenDual k₀ l₀ m Λ i) r = 0
        linarith
      have hsys2' : ∀ l : Fin k₀, -Λ i l * C.mCoeff i j + Λ j l * C.pCoeff i j = 0 := fun l ↦ by
        have h0 := congrArg (pairWedge2 (dEvenDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j)) (hs l)
        rw [pairWedge2_adWedge2] at h0
        simp only [dOddDual_comp_ad_sVec, dEvenDual_comp_ad_sVec, pairWedge2_smul_left,
          pairWedge2_smul_right, map_zero] at h0
        change -Λ i l *
            (if i < j then pairWedge2 (dOddDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j) r else 0) +
          Λ j l *
            (if i < j then pairWedge2 (dEvenDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) r else 0) =
          0
        simp only [hij, ↓reduceIte]
        linarith
      have hdet_zero : ∀ l : Fin k₀, (Λ j l) ^ 2 - (Λ i l) ^ 2 ≠ 0 →
          C.mCoeff i j = 0 ∧ C.pCoeff i j = 0 ∧ C.nCoeff i j = 0 ∧ C.nCoeff j i = 0 := by
        intro l hl
        have h1 := hsys1 l; have h2 := hsys2 l; have h1' := hsys1' l; have h2' := hsys2' l
        have hm0 : ((Λ j l) ^ 2 - (Λ i l) ^ 2) * C.mCoeff i j = 0 := by
          linear_combination Λ j l * h2 + Λ i l * h2'
        have hp0 : ((Λ j l) ^ 2 - (Λ i l) ^ 2) * C.pCoeff i j = 0 := by
          linear_combination Λ i l * h2 + Λ j l * h2'
        have hn10 : ((Λ j l) ^ 2 - (Λ i l) ^ 2) * C.nCoeff i j = 0 := by
          linear_combination -Λ j l * h1 + Λ i l * h1'
        have hn20 : ((Λ j l) ^ 2 - (Λ i l) ^ 2) * C.nCoeff j i = 0 := by
          linear_combination -Λ i l * h1 + Λ j l * h1'
        exact ⟨mul_eq_zero.mp hm0 |>.resolve_left hl, mul_eq_zero.mp hp0 |>.resolve_left hl,
          mul_eq_zero.mp hn10 |>.resolve_left hl, mul_eq_zero.mp hn20 |>.resolve_left hl⟩
      by_cases hpos : ∀ l : Fin k₀, Λ j l = Λ i l
      · left
        obtain ⟨l₀, hl₀⟩ := charMatrix_row_nonzero hΛ i
        have h1 := hsys1 l₀; have h2 := hsys2 l₀
        rw [hpos l₀] at h1 h2
        refine ⟨1, Or.inl rfl, fun l ↦ by simp [hpos l], ?_, ?_⟩
        · have : Λ i l₀ * (C.mCoeff i j - C.pCoeff i j) = 0 := by linear_combination h2
          have := mul_eq_zero.mp this |>.resolve_left hl₀
          linarith
        · have : Λ i l₀ * (C.nCoeff j i - C.nCoeff i j) = 0 := by linear_combination h1
          have := mul_eq_zero.mp this |>.resolve_left hl₀
          linarith
      · by_cases hneg : ∀ l : Fin k₀, Λ j l = -Λ i l
        · left
          obtain ⟨l₀, hl₀⟩ := charMatrix_row_nonzero hΛ i
          have h1 := hsys1 l₀; have h2 := hsys2 l₀
          rw [hneg l₀] at h1 h2
          refine ⟨-1, Or.inr rfl, fun l ↦ by simp [hneg l], ?_, ?_⟩
          · have : Λ i l₀ * (-C.mCoeff i j - C.pCoeff i j) = 0 := by linear_combination h2
            have := mul_eq_zero.mp this |>.resolve_left hl₀
            linarith
          · have : Λ i l₀ * (C.nCoeff i j + C.nCoeff j i) = 0 := by linear_combination h1
            have := mul_eq_zero.mp this |>.resolve_left hl₀
            linarith
        · right
          push Not at hpos hneg
          obtain ⟨l₁, hl₁⟩ := hpos
          obtain ⟨l₂, hl₂⟩ := hneg
          by_cases hsq1 : (Λ j l₁) ^ 2 - (Λ i l₁) ^ 2 ≠ 0
          · exact hdet_zero l₁ hsq1
          · by_cases hsq2 : (Λ j l₂) ^ 2 - (Λ i l₂) ^ 2 ≠ 0
            · exact hdet_zero l₂ hsq2
            · push Not at hsq1 hsq2
              have heq1 : Λ j l₁ = -Λ i l₁ :=
                (sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp hsq1)).resolve_left hl₁
              have heq2 : Λ j l₂ = Λ i l₂ :=
                (sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp hsq2)).resolve_right hl₂
              have hne1 : Λ i l₁ ≠ 0 := fun h0 ↦ hl₁ (by simp [heq1, h0])
              have hne2 : Λ i l₂ ≠ 0 := fun h0 ↦ hl₂ (by simp [heq2, h0])
              have ha1 := hsys1 l₁; have ha2 := hsys2 l₁
              have hb1 := hsys1 l₂; have hb2 := hsys2 l₂
              rw [heq1] at ha1 ha2; rw [heq2] at hb1 hb2
              have hp1 : C.pCoeff i j = -C.mCoeff i j := by
                have : Λ i l₁ * (-C.mCoeff i j - C.pCoeff i j) = 0 := by linear_combination ha2
                linarith [mul_eq_zero.mp this |>.resolve_left hne1]
              have hp2 : C.pCoeff i j = C.mCoeff i j := by
                have : Λ i l₂ * (C.mCoeff i j - C.pCoeff i j) = 0 := by linear_combination hb2
                linarith [mul_eq_zero.mp this |>.resolve_left hne2]
              have hn1 : C.nCoeff j i = -C.nCoeff i j := by
                have : Λ i l₁ * (C.nCoeff i j + C.nCoeff j i) = 0 := by linear_combination ha1
                linarith [mul_eq_zero.mp this |>.resolve_left hne1]
              have hn2 : C.nCoeff j i = C.nCoeff i j := by
                have : Λ i l₂ * (C.nCoeff j i - C.nCoeff i j) = 0 := by linear_combination hb1
                linarith [mul_eq_zero.mp this |>.resolve_left hne2]
              refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    exact ⟨ha, hb, fun i j ↦ (hce i j).1, fun i j ↦ (hce i j).2,
      fun i j ↦ (hgh i j).1, fun i j ↦ (hgh i j).2, hmpn⟩
  · rintro ⟨ha, hb, hc, he, hg, hh, hmpn⟩
    have hr_eq : r =
        (∑ i : Fin l₀, ∑ j : Fin l₀, if i < j then
          C.f i j • wedge2 (R := ℝ) (zVec k₀ l₀ m Λ i) (zVec k₀ l₀ m Λ j) else 0) +
        (∑ i : Fin m, ∑ j : Fin m, if i < j then
          C.mCoeff i j • wedge2 (R := ℝ) (dOdd k₀ l₀ m Λ i) (dOdd k₀ l₀ m Λ j) else 0) +
        (∑ i : Fin m, ∑ j : Fin m,
          C.nCoeff i j • wedge2 (R := ℝ) (dOdd k₀ l₀ m Λ i) (dEven k₀ l₀ m Λ j)) +
        (∑ i : Fin m, ∑ j : Fin m, if i < j then
          C.pCoeff i j • wedge2 (R := ℝ) (dEven k₀ l₀ m Λ i) (dEven k₀ l₀ m Λ j) else 0) := by
      conv_lhs => rw [← toWedge2_coeffsOfWedge2 r]
      simp only [C, BivectorCoeffs.toWedge2_def, ha, hb, hc, he, hg, hh, zero_smul, ite_self,
        Finset.sum_const_zero, add_zero, zero_add]
    refine ⟨fun l ↦ ?_, fun l ↦ ?_, fun l ↦ ?_⟩
    · rw [hr_eq]
      simp only [map_add, map_sum, map_smul, apply_ite (adWedge2 (sVec k₀ l₀ m Λ l)),
        map_zero, adWedge2_wedge2, bracket_zVec_right, wedge2_zero_left, wedge2_zero_right,
        add_zero, bracket_sVec_dOdd, bracket_sVec_dEven, wedge2_smul_left, wedge2_smul_right]
      -- Split nCoeff sum into diagonal (i = j) + off-diagonal (i < j and j < i)
      have hdiag : ∀ i : Fin m,
          C.nCoeff i i • (Λ i l • wedge2 (R := ℝ) (dEven k₀ l₀ m Λ i) (dEven k₀ l₀ m Λ i) +
            -Λ i l • wedge2 (R := ℝ) (dOdd k₀ l₀ m Λ i) (dOdd k₀ l₀ m Λ i)) = 0 := by
        intro i; simp
      have hpair : ∀ i j : Fin m, i < j →
          (C.mCoeff i j • (Λ i l • wedge2 (R := ℝ) (dEven k₀ l₀ m Λ i) (dOdd k₀ l₀ m Λ j) +
            Λ j l • wedge2 (R := ℝ) (dOdd k₀ l₀ m Λ i) (dEven k₀ l₀ m Λ j))) +
          (C.nCoeff i j • (Λ i l • wedge2 (R := ℝ) (dEven k₀ l₀ m Λ i) (dEven k₀ l₀ m Λ j) +
            -Λ j l • wedge2 (R := ℝ) (dOdd k₀ l₀ m Λ i) (dOdd k₀ l₀ m Λ j))) +
          (C.nCoeff j i • (Λ j l • wedge2 (R := ℝ) (dEven k₀ l₀ m Λ j) (dEven k₀ l₀ m Λ i) +
            -Λ i l • wedge2 (R := ℝ) (dOdd k₀ l₀ m Λ j) (dOdd k₀ l₀ m Λ i))) +
          (C.pCoeff i j • (-Λ i l • wedge2 (R := ℝ) (dOdd k₀ l₀ m Λ i) (dEven k₀ l₀ m Λ j) +
            -Λ j l • wedge2 (R := ℝ) (dEven k₀ l₀ m Λ i) (dOdd k₀ l₀ m Λ j))) = 0 := by
        intro i j hij
        rw [wedge2_swap (R := ℝ) (dEven k₀ l₀ m Λ j) (dEven k₀ l₀ m Λ i),
          wedge2_swap (R := ℝ) (dOdd k₀ l₀ m Λ j) (dOdd k₀ l₀ m Λ i)]
        rcases hmpn i j hij with ⟨ε, hε, hrow, hp, hn⟩ | ⟨hm0, hp0, hn10, hn20⟩
        · rcases hε with rfl | rfl <;> simp only [hrow l, hp, hn, one_mul, neg_one_mul,
            neg_neg, smul_add, smul_neg, neg_smul, smul_smul] <;> module
        · simp [hm0, hp0, hn10, hn20]
      -- Regroup the three double sums over Fin m into ∑ i < j of the 4-term block
      have hsplit_n :
          (∑ i : Fin m, ∑ j : Fin m,
            C.nCoeff i j • (Λ i l • wedge2 (R := ℝ) (dEven k₀ l₀ m Λ i) (dEven k₀ l₀ m Λ j) +
              -Λ j l • wedge2 (R := ℝ) (dOdd k₀ l₀ m Λ i) (dOdd k₀ l₀ m Λ j))) =
          (∑ i : Fin m, ∑ j : Fin m, if i < j then
            C.nCoeff i j • (Λ i l • wedge2 (R := ℝ) (dEven k₀ l₀ m Λ i) (dEven k₀ l₀ m Λ j) +
              -Λ j l • wedge2 (R := ℝ) (dOdd k₀ l₀ m Λ i) (dOdd k₀ l₀ m Λ j)) else 0) +
          (∑ i : Fin m, ∑ j : Fin m, if i < j then
            C.nCoeff j i • (Λ j l • wedge2 (R := ℝ) (dEven k₀ l₀ m Λ j) (dEven k₀ l₀ m Λ i) +
              -Λ i l • wedge2 (R := ℝ) (dOdd k₀ l₀ m Λ j) (dOdd k₀ l₀ m Λ i)) else 0) := by
        have htri : ∀ F : Fin m → Fin m → ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ),
            (∀ i, F i i = 0) →
            (∑ i : Fin m, ∑ j : Fin m, F i j) =
              (∑ i : Fin m, ∑ j : Fin m, if i < j then F i j else 0) +
              (∑ i : Fin m, ∑ j : Fin m, if i < j then F j i else 0) := by
          intro F hF0
          conv_rhs => rhs; rw [Finset.sum_comm]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · simp [hlt, hlt.not_gt]
          · simp [hF0]
          · simp [hgt, hgt.not_gt]
        exact htri _ hdiag
      rw [hsplit_n]
      simp only [smul_zero, ite_self, Finset.sum_const_zero, zero_add, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [← add_assoc]
      split_ifs with hij
      · exact hpair i j hij
      · simp
    · rw [hr_eq]
      simp [map_add, map_sum, map_smul, apply_ite (adWedge2 (dOdd k₀ l₀ m Λ l)),
        adWedge2_wedge2]
    · rw [hr_eq]
      have hbr : ∀ x : Fin m, ⁅dEven k₀ l₀ m Λ l, dOdd k₀ l₀ m Λ x⁆ = 0 := fun x ↦ by
        rw [← lie_skew, bracket_dOdd_dEven, neg_zero]
      simp [map_add, map_sum, map_smul, apply_ite (adWedge2 (dEven k₀ l₀ m Λ l)),
        adWedge2_wedge2, hbr]

/-- Corollary of `lemma_invariantWedge2` supporting Proposition 2.5 (`prop:inv2`,
`arXiv:2310.12966v2`, Section 2.3): when `IsNondegenerateCharMatrix Λ` and
`IsCharacteristicMatrix Λ`, the off-diagonal `m, p, n` coefficients vanish as well, so
`(⋀^2 \mathfrak{g})^{\mathfrak{g}} = (⋀^2 \mathfrak{z}) \oplus
(\bigoplus_{i=1}^m \bigwedge^2 P_i)`. -/
theorem lemma_invariantWedge2_nondegenerate {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}
    (hΛ : IsCharacteristicMatrix Λ) (hnd : IsNondegenerateCharMatrix Λ)
    (r : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)) :
    r ∈ invariantWedge2 ℝ (FlatLieAlgebra k₀ l₀ m Λ) ↔
      let C := coeffsOfWedge2 r
      (∀ i j : Fin k₀, C.a i j = 0) ∧
      (∀ i : Fin k₀, ∀ j : Fin l₀, C.b i j = 0) ∧
      (∀ i : Fin k₀, ∀ j : Fin m, C.c i j = 0) ∧
      (∀ i : Fin k₀, ∀ j : Fin m, C.e i j = 0) ∧
      (∀ i : Fin l₀, ∀ j : Fin m, C.g i j = 0) ∧
      (∀ i : Fin l₀, ∀ j : Fin m, C.h i j = 0) ∧
      (∀ i j : Fin m, i < j →
        C.mCoeff i j = 0 ∧ C.pCoeff i j = 0 ∧ C.nCoeff i j = 0 ∧ C.nCoeff j i = 0) := by
  rw [lemma_invariantWedge2 hΛ r]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall₃_congr fun i j hij ↦ ?_
  constructor
  · rintro (⟨ε, hε, hrow, _⟩ | hzero)
    · exact absurd (funext hrow) (hnd i j (ne_of_lt hij) ε hε)
    · exact hzero
  · exact Or.inr

end InvariantBivectors

end Papers.arxiv_2310_12966
