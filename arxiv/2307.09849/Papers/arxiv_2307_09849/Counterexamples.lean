module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatemeh Zamiri, Ali Ghaffari, Marjan
   Sheibani, "New additive results on *-DMP elements in Banach algebras", arXiv:2307.09849 (v1),
   https://arxiv.org/abs/2307.09849. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2307_09849.PeirceTriangular

/-!
# Complex Banach `⋆`-Algebra Specialization and Counterexamples for Statement Discrepancies

This module specializes the five-way `⋆`-DMP equivalence to unital complex Banach `⋆`-algebras and
constructs explicit counterexamples on genuine unital complex Banach `⋆`-algebras (`ℂ`,
`Matrix (Fin 2) (Fin 2) ℂ` equipped with the `L²` operator norm, `ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)`, and
`WithLp 2 (ℓ²(ℕ, ℂ) × ℓ²(ℕ, ℂ)) →L[ℂ] WithLp 2 (ℓ²(ℕ, ℂ) × ℓ²(ℕ, ℂ))`) documenting the statement
discrepancies in Fatemeh Zamiri, Ali Ghaffari, and Marjan Sheibani, *New additive results on \*-DMP
elements in Banach algebras* (`arXiv:2307.09849v1`).

## Main declarations

- `Papers.arxiv_2307_09849.isStarDMP_banach_tfae`: five-way `List.TFAE` equivalence for `⋆`-DMP
  elements in
  unital complex Banach `⋆`-algebras.
- `Papers.arxiv_2307_09849.counterexample_thm11_item4_complex`: `Complex.I : ℂ` is `⋆`-DMP with
  `star (pseudoCoreInverse Complex.I) = pseudoCoreInverse (star Complex.I)`, while
  `pseudoCoreInverse Complex.I ≠ pseudoCoreInverse (star Complex.I)`.
- `Papers.arxiv_2307_09849.counterexample_lem22_part1_unshifted_exp`,
  `Papers.arxiv_2307_09849.isStarProjection_fin2_e11`,
  `Papers.arxiv_2307_09849.counterexample_lem22_part2_unshifted_exp`: witnesses in `ℂ` and
  `Matrix (Fin 2) (Fin 2) ℂ` showing that the unshifted exponent-`i` off-diagonal sums vanish for
  every `m ≥ 1` while the upper-triangular element is not `⋆`-DMP.
- `Papers.arxiv_2307_09849.l2Nat`, `Papers.arxiv_2307_09849.l2RightShift`,
  `Papers.arxiv_2307_09849.star_l2RightShift_apply`,
  `Papers.arxiv_2307_09849.star_l2RightShift_mul_self`,
  `Papers.arxiv_2307_09849.not_isDrazinInvertible_l2RightShift`,
  `Papers.arxiv_2307_09849.not_isDrazinInvertible_star_l2RightShift`,
  `Papers.arxiv_2307_09849.not_isStarDMP_l2RightShift`,
  `Papers.arxiv_2307_09849.not_isStarDMP_star_l2RightShift`:
  the unilateral right shift on `ℓ²(ℕ, ℂ)` and its adjoint, neither of which is Drazin invertible
  or `⋆`-DMP.
- `Papers.arxiv_2307_09849.counterexample_lem22_part1_shift_unitary`,
  `Papers.arxiv_2307_09849.l2NatProd`, `Papers.arxiv_2307_09849.l2ProdBlockCLM`,
  `Papers.arxiv_2307_09849.l2ProdFstProj`,
  `Papers.arxiv_2307_09849.isStarProjection_l2ProdFstProj`,
  `Papers.arxiv_2307_09849.l2ProdShiftUnitary`,
  `Papers.arxiv_2307_09849.counterexample_lem22_part2_shift_unitary`: unitary (hence `⋆`-DMP)
  upper
  triangular block operators over `ℓ²(ℕ, ℂ)` whose diagonal blocks fail to be Drazin invertible or
  `⋆`-DMP and whose Drazin inverses have nonzero `(2, 1)` Peirce block.
- `Papers.arxiv_2307_09849.counterexample_thm23_and_thm33_unshifted_sums`,
  `Papers.arxiv_2307_09849.counterexample_cor24_unshifted_sums`: witnesses in `Matrix (Fin 2) (Fin
  2) ℂ`
  satisfying all hypotheses and unshifted sum equations of the additive `⋆`-DMP and EP criteria
  while `a + b` fails to be `⋆`-DMP or EP.

## Source correspondence

- Section 1, five-way `⋆`-DMP characterization on unital complex Banach `⋆`-algebras (`main.tex`,
  lines 64–71 and 79): `isStarDMP_banach_tfae`.
- Section 1, item (4) statement discrepancy (`main.tex`, line 69):
  `counterexample_thm11_item4_complex`.
- Section 2, upper-triangular `2 × 2` matrix and Peirce `⋆`-DMP criteria (`main.tex`, lines
  95–109): `counterexample_lem22_part1_unshifted_exp`, `counterexample_lem22_part2_unshifted_exp`,
  `counterexample_lem22_part1_shift_unitary`, and `counterexample_lem22_part2_shift_unitary`.
- Sections 2 and 3, orthogonal-perturbation and commuting-perturbation additive `⋆`-DMP and EP
  criteria (`main.tex`, lines 225–233, 292–300, and 352–360):
  `counterexample_thm23_and_thm33_unshifted_sums` and `counterexample_cor24_unshifted_sums`.

## Formalization Notes

1. **Section 1, item (4) (`main.tex`, line 69)**: prints `a^{\circled{D}} = (a^*)^{\circled{D}}`
   without an involution on the left-hand side; witnessed on `Complex.I ∈ ℂ` by
   `counterexample_thm11_item4_complex`.
2. **Section 2, upper-triangular matrix and Peirce `⋆`-DMP criteria (`main.tex`, lines 97–109)**:
   (a) prints unshifted exponents `d^i` and `a^i` in place of `d^{i - 1}` and `a^{i - 1}`,
   refuted on `ℂ` and `Matrix (Fin 2) (Fin 2) ℂ` by `counterexample_lem22_part1_unshifted_exp` and
   `counterexample_lem22_part2_unshifted_exp`; (b) omits the Djordjević–Stanimirović hypothesis
   that at least one diagonal block is Drazin invertible in infinite-dimensional Banach
   `⋆`-algebras, refuted via the unilateral shift on `ℓ²(ℕ, ℂ)` by
   `counterexample_lem22_part1_shift_unitary` and `counterexample_lem22_part2_shift_unitary`.
3. **Sections 2 and 3, additive `⋆`-DMP and EP criteria (`main.tex`, lines 230–231, 297–298, and
   357–358)**: inherit the unshifted sum exponents from Section 2, refuted on
   `Matrix (Fin 2) (Fin 2) ℂ` by `counterexample_thm23_and_thm33_unshifted_sums` and
   `counterexample_cor24_unshifted_sums`.
-/

@[expose] public section

namespace Papers.arxiv_2307_09849

open scoped ENNReal Matrix.Norms.L2Operator

section BanachSpecializationAndComplexCounterexample

/-- Five-way `List.TFAE` characterization of `⋆`-DMP elements in any unital complex C⋆-algebra
(and hence unital complex Banach `⋆`-algebra) `A`, with the repaired involution condition
`star (pseudoCoreInverse a) = pseudoCoreInverse (star a)` in the fourth item. -/
theorem isStarDMP_banach_tfae {A : Type*} [CStarAlgebra A] (a : A) : List.TFAE
    [StarRing.IsStarDMP a,
     IsDrazinInvertible a ∧ IsStarProjection (drazinSpectralIdempotent a),
     StarRing.IsPseudoCoreInvertible a ∧ StarRing.pseudoCoreInverse a = drazinInverse a,
     StarRing.IsPseudoCoreInvertible a ∧ StarRing.IsPseudoCoreInvertible (star a) ∧
       star (StarRing.pseudoCoreInverse a) = StarRing.pseudoCoreInverse (star a),
     ∃ e : A, IsStarProjection e ∧ Commute a e ∧ IsUnit (a + e) ∧ IsNilpotent (a * e)] :=
  isStarDMP_paper_tfae a

/-- In the unital complex Banach `⋆`-algebra `ℂ`, `Complex.I` is `⋆`-DMP and satisfies the repaired
involution identity `star (pseudoCoreInverse Complex.I) = pseudoCoreInverse (star Complex.I)`,
whereas the unstarred equality `pseudoCoreInverse Complex.I = pseudoCoreInverse (star Complex.I)`
fails. -/
theorem counterexample_thm11_item4_complex :
    StarRing.IsStarDMP Complex.I ∧
      StarRing.IsPseudoCoreInvertible Complex.I ∧
      StarRing.IsPseudoCoreInvertible (star Complex.I) ∧
      star (StarRing.pseudoCoreInverse Complex.I) =
        StarRing.pseudoCoreInverse (star Complex.I) ∧
      StarRing.pseudoCoreInverse Complex.I ≠
        StarRing.pseudoCoreInverse (star Complex.I) := by
  have hu : IsUnit Complex.I := isUnit_iff_ne_zero.mpr Complex.I_ne_zero
  have hdmp : StarRing.IsStarDMP Complex.I := hu.isStarDMP
  have h4 : StarRing.IsPseudoCoreInvertible Complex.I ∧
      StarRing.IsPseudoCoreInvertible (star Complex.I) ∧
      star (StarRing.pseudoCoreInverse Complex.I) =
        StarRing.pseudoCoreInverse (star Complex.I) :=
    ((isStarDMP_banach_tfae Complex.I).out 1 4).mp hdmp
  have h3 : StarRing.IsPseudoCoreInvertible Complex.I ∧
      StarRing.pseudoCoreInverse Complex.I = drazinInverse Complex.I :=
    ((isStarDMP_banach_tfae Complex.I).out 1 3).mp hdmp
  have hdraz : IsDrazinInverseOf Complex.I (-Complex.I) 1 :=
    ⟨Commute.all _ _, by simp, by simp⟩
  have hval : StarRing.pseudoCoreInverse Complex.I = -Complex.I :=
    h3.2.trans hdraz.eq_drazinInverse.symm
  refine ⟨hdmp, h4.1, h4.2.1, h4.2.2, fun heq ↦ ?_⟩
  have heq' := h4.2.2.trans heq.symm
  rw [hval, star_neg, Complex.star_def, Complex.conj_I, neg_neg] at heq'
  have him := congrArg Complex.im heq'
  norm_num at him

end BanachSpecializationAndComplexCounterexample

section FiniteMatrixHelpers

private lemma posDrazinIndex_eq_one_of_isIdempotentElem {R : Type*} [Ring R] {e : R}
    (he : IsIdempotentElem e) : posDrazinIndex e = 1 :=
  (isGroupInvertible_iff_isDrazinInvertible_and_posDrazinIndex_eq_one.mp he.isGroupInvertible).2

private lemma isIdempotentElem_fin2_one_one :
    IsIdempotentElem (Matrix.of ![![(1 : ℂ), 1], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℂ) := by
  change Matrix.of ![![(1 : ℂ), 1], ![0, 0]] * Matrix.of ![![(1 : ℂ), 1], ![0, 0]] = _
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma not_isStarDMP_fin2_one_one :
    ¬ StarRing.IsStarDMP (Matrix.of ![![(1 : ℂ), 1], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℂ) := by
  set x : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![0, 0]]
  intro hx
  have hsa : star (1 - x) = 1 - x := by
    rw [← isIdempotentElem_fin2_one_one.drazinSpectralIdempotent_eq_one_sub]
    exact hx.isStarProjection_drazinSpectralIdempotent.isSelfAdjoint.star_eq
  have h10 := congrFun (congrFun hsa 1) 0
  simp [x] at h10

/-- Coordinate matrix `Matrix.of ![![(1 : ℂ), 0], ![0, 0]]` is a star projection in the complex
Banach `⋆`-algebra `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem isStarProjection_fin2_e11 :
    IsStarProjection (Matrix.of ![![(1 : ℂ), 0], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine ⟨?_, isSelfAdjoint_iff.mpr ?_⟩
  · change Matrix.of ![![(1 : ℂ), 0], ![0, 0]] * Matrix.of ![![(1 : ℂ), 0], ![0, 0]] = _
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp

end FiniteMatrixHelpers

section UnshiftedPeirceAndMatrixCounterexamples

/-- For `a = 1`, `b = 1`, `d = 0` in the complex Banach `⋆`-algebra `ℂ`, both `a` and `d` are
`⋆`-DMP and both unshifted exponent-`i` off-diagonal sums vanish for every `m ≥ 1`, yet the upper
triangular `2 × 2` matrix `Matrix.of ![![a, b], ![0, d]]` is not `⋆`-DMP. -/
theorem counterexample_lem22_part1_unshifted_exp :
    let a : ℂ := 1
    let b : ℂ := 1
    let d : ℂ := 0
    StarRing.IsStarDMP a ∧
      StarRing.IsStarDMP d ∧
      max (posDrazinIndex a) (posDrazinIndex d) = 1 ∧
      (∀ m : ℕ, 1 ≤ m →
        (∑ i ∈ Finset.Icc 1 m, a ^ (m - i) * b * d ^ i * drazinSpectralIdempotent d) = 0 ∧
          (∑ i ∈ Finset.Icc 1 m, a ^ i * drazinSpectralIdempotent a * b * d ^ (m - i)) = 0) ∧
      ¬ StarRing.IsStarDMP (Matrix.of ![![a, b], ![0, d]] : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine ⟨StarRing.IsStarDMP.one, StarRing.IsStarDMP.zero, ?_, ?_, not_isStarDMP_fin2_one_one⟩
  · rw [posDrazinIndex_eq_one_of_isIdempotentElem IsIdempotentElem.one,
      posDrazinIndex_eq_one_of_isIdempotentElem IsIdempotentElem.zero, max_self]
  · intro m _
    refine ⟨Finset.sum_eq_zero fun i hi ↦ ?_, Finset.sum_eq_zero fun i _ ↦ ?_⟩
    · have hi0 : i ≠ 0 := Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hi).1
      rw [zero_pow hi0, mul_zero, zero_mul]
    · rw [drazinSpectralIdempotent_one, mul_zero, zero_mul, zero_mul]

/-- In the unital complex C⋆-algebra `Matrix (Fin 2) (Fin 2) ℂ`, relative to the star
projection `p = Matrix.of ![![1, 0], ![0, 0]]`, the upper-triangular matrix
`x = Matrix.of ![![1, 1], ![0, 0]]` has `⋆`-DMP Peirce corner compressions and vanishing unshifted
exponent-`i` off-diagonal sums for every `m ≥ 1`, yet `x` is not `⋆`-DMP. -/
theorem counterexample_lem22_part2_unshifted_exp :
    let p : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, 0]]
    let hp : IsStarProjection p := isStarProjection_fin2_e11
    let x : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![0, 0]]
    let a := p * x * p
    let b := p * x * (1 - p)
    let d := (1 - p) * x * (1 - p)
    Nonempty (CStarAlgebra (Matrix (Fin 2) (Fin 2) ℂ)) ∧
      (1 - p) * x * p = 0 ∧
      StarRing.IsStarDMP (hp.isIdempotentElem.compress x) ∧
      StarRing.IsStarDMP (hp.one_sub.isIdempotentElem.compress x) ∧
      max (posDrazinIndex (hp.isIdempotentElem.compress x))
        (posDrazinIndex (hp.one_sub.isIdempotentElem.compress x)) = 1 ∧
      (∀ m : ℕ, 1 ≤ m →
        (∑ i ∈ Finset.Icc 1 m, a ^ (m - i) * b * d ^ i * drazinSpectralIdempotent d) = 0 ∧
          (∑ i ∈ Finset.Icc 1 m, a ^ i * drazinSpectralIdempotent a * b * d ^ (m - i)) = 0) ∧
      ¬ StarRing.IsStarDMP x := by
  intro p hp x a b d
  have hxp : (1 - p) * x * p = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [p, x, Matrix.mul_apply]
  have ha_eq : p * x * p = p := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [p, x, Matrix.mul_apply]
  have hd_eq : (1 - p) * x * (1 - p) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [p, x, Matrix.mul_apply]
  have ha_dmp : StarRing.IsStarDMP (hp.isIdempotentElem.compress x) := by
    rw [isStarDMP_corner_iff hp, IsIdempotentElem.val_compress, ha_eq]
    exact hp.isStarDMP
  have hd_dmp : StarRing.IsStarDMP (hp.one_sub.isIdempotentElem.compress x) := by
    rw [isStarDMP_corner_iff hp.one_sub, IsIdempotentElem.val_compress, hd_eq]
    exact StarRing.IsStarDMP.zero
  have hmax : max (posDrazinIndex (hp.isIdempotentElem.compress x))
      (posDrazinIndex (hp.one_sub.isIdempotentElem.compress x)) = 1 := by
    rw [posDrazinIndex_corner hp, posDrazinIndex_corner hp.one_sub,
      IsIdempotentElem.val_compress, IsIdempotentElem.val_compress, ha_eq, hd_eq,
      posDrazinIndex_eq_one_of_isIdempotentElem hp.isIdempotentElem,
      posDrazinIndex_eq_one_of_isIdempotentElem IsIdempotentElem.zero, max_self]
  refine ⟨⟨inferInstance⟩, hxp, ha_dmp, hd_dmp, hmax, fun m _ ↦ ⟨?_, ?_⟩,
    not_isStarDMP_fin2_one_one⟩
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi0 : i ≠ 0 := Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hi).1
    change a ^ (m - i) * b * ((1 - p) * x * (1 - p)) ^ i * drazinSpectralIdempotent d = 0
    rw [hd_eq, zero_pow hi0, mul_zero, zero_mul]
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    obtain ⟨k, rfl⟩ :=
      Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hi).1)
    change (p * x * p) ^ (k + 1) * drazinSpectralIdempotent (p * x * p) * b * d ^ (m - (k + 1)) = 0
    rw [ha_eq, hp.isIdempotentElem.pow_succ_eq k,
      hp.isIdempotentElem.drazinSpectralIdempotent_eq_one_sub, hp.isIdempotentElem.mul_one_sub_self,
      zero_mul, zero_mul]

end UnshiftedPeirceAndMatrixCounterexamples

section InfiniteDimensionalShiftCounterexamples

/-- Complex sequence Hilbert space `ℓ²(ℕ, ℂ)`. -/
abbrev l2Nat : Type := lp (fun _ : ℕ ↦ ℂ) 2

/-- Unilateral right shift on `l2Nat = ℓ²(ℕ, ℂ)` as a continuous linear operator, sending index `0`
to `0` and index `n + 1` to `f n`. -/
noncomputable def l2RightShift : l2Nat →L[ℂ] l2Nat :=
  LinearMap.mkContinuous
    { toFun f := ⟨fun n ↦ match n with | 0 => 0 | m + 1 => f m, by
        have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
        set g : ℕ → ℂ := fun n ↦ match n with | 0 => 0 | m + 1 => f m
        have hf : HasSum (fun n ↦ ‖g (n + 1)‖ ^ (2 : ℝ≥0∞).toReal) (‖f‖ ^ (2 : ℝ≥0∞).toReal) :=
          lp.hasSum_norm hp2 f
        have hg := (hasSum_nat_add_iff (f := fun n ↦ ‖g n‖ ^ (2 : ℝ≥0∞).toReal) 1).mp hf
        exact memℓp_gen (by simpa [g, Finset.sum_range_one] using hg : HasSum _ _).summable⟩
      map_add' f g := by
        apply lp.ext; funext n
        change (match n with | 0 => (0 : ℂ) | m + 1 => (f + g) m) =
          (match n with | 0 => (0 : ℂ) | m + 1 => f m) +
            (match n with | 0 => (0 : ℂ) | m + 1 => g m)
        rcases n with _ | m
        · exact (add_zero 0).symm
        · rfl
      map_smul' c f := by
        apply lp.ext; funext n; rcases n with _ | m
        · exact (mul_zero c).symm
        · rfl }
    1
    (fun f ↦ by
      have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
      set g : ℕ → ℂ := fun n ↦ match n with | 0 => 0 | m + 1 => f m
      have hf : HasSum (fun n ↦ ‖g (n + 1)‖ ^ (2 : ℝ≥0∞).toReal) (‖f‖ ^ (2 : ℝ≥0∞).toReal) :=
        lp.hasSum_norm hp2 f
      have hg : HasSum (fun n ↦ ‖g n‖ ^ (2 : ℝ≥0∞).toReal) (‖f‖ ^ (2 : ℝ≥0∞).toReal) := by
        simpa [g, Finset.sum_range_one] using
          (hasSum_nat_add_iff (f := fun n ↦ ‖g n‖ ^ (2 : ℝ≥0∞).toReal) 1).mp hf
      rw [one_mul]
      exact lp.norm_le_of_tsum_le hp2 (norm_nonneg f) (le_of_eq hg.tsum_eq))

/-- Coordinatewise unfolding of `l2RightShift`. -/
theorem l2RightShift_apply_def (f : l2Nat) (n : ℕ) :
    l2RightShift f n = match n with | 0 => 0 | m + 1 => f m := rfl

@[simp, grind =]
theorem l2RightShift_apply_zero (f : l2Nat) : l2RightShift f 0 = 0 := rfl

@[simp, grind =]
theorem l2RightShift_apply_succ (f : l2Nat) (n : ℕ) : l2RightShift f (n + 1) = f n := rfl

private lemma l2RightShift_single (n : ℕ) :
    l2RightShift (lp.single 2 n (1 : ℂ)) = lp.single 2 (n + 1) (1 : ℂ) := by
  ext (_ | m)
  · simp
  · simp [Pi.single_apply]

private lemma inner_single_one_l2Nat (n : ℕ) (g : l2Nat) :
    inner ℂ (lp.single 2 n (1 : ℂ) : l2Nat) g = g n := by
  rw [lp.inner_single_left]
  simp

/-- The Hilbert-space adjoint `star l2RightShift` is the unilateral left shift
`f ↦ (n ↦ f (n + 1))`. -/
@[simp, grind =]
theorem star_l2RightShift_apply (f : l2Nat) (n : ℕ) :
    (star l2RightShift) f n = f (n + 1) := by
  calc (star l2RightShift) f n
      = inner ℂ (lp.single 2 n (1 : ℂ) : l2Nat) ((star l2RightShift) f) :=
        (inner_single_one_l2Nat n _).symm
    _ = inner ℂ (l2RightShift (lp.single 2 n (1 : ℂ))) f := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    _ = inner ℂ (lp.single 2 (n + 1) (1 : ℂ) : l2Nat) f := by rw [l2RightShift_single]
    _ = f (n + 1) := inner_single_one_l2Nat (n + 1) f

/-- Isometric identity `star l2RightShift * l2RightShift = 1` in `l2Nat →L[ℂ] l2Nat`. -/
@[simp, grind =]
theorem star_l2RightShift_mul_self : star l2RightShift * l2RightShift = 1 := by
  ext f n
  simp

private lemma star_pow_mul_pow_eq_one_of_mul_eq_one {R : Type*} [Monoid R] {u v : R}
    (huv : u * v = 1) : ∀ k : ℕ, u ^ k * v ^ k = 1
  | 0 => by simp
  | k + 1 => by
    calc u ^ (k + 1) * v ^ (k + 1) = u ^ k * (u * v) * v ^ k := by
          rw [pow_succ u k, pow_succ' v k]; simp only [mul_assoc]
      _ = 1 := by rw [huv, mul_one, star_pow_mul_pow_eq_one_of_mul_eq_one huv k]

/-- The unilateral right shift `l2RightShift` on `ℓ²(ℕ, ℂ)` is not Drazin invertible in the complex
Banach `⋆`-algebra `l2Nat →L[ℂ] l2Nat`. -/
theorem not_isDrazinInvertible_l2RightShift : ¬ IsDrazinInvertible l2RightShift := by
  rintro ⟨y, k, hy⟩
  have hpow : l2RightShift ^ k * (l2RightShift * y) = l2RightShift ^ k := by
    rw [hy.commute.eq, ← mul_assoc]; exact hy.pow_mul_self
  have hcancel : (star l2RightShift) ^ k * (l2RightShift ^ k * (l2RightShift * y)) =
      (star l2RightShift) ^ k * l2RightShift ^ k :=
    congrArg ((star l2RightShift) ^ k * ·) hpow
  rw [← mul_assoc, star_pow_mul_pow_eq_one_of_mul_eq_one star_l2RightShift_mul_self k,
    one_mul] at hcancel
  have heval := congrArg (fun T : l2Nat →L[ℂ] l2Nat ↦ T (lp.single 2 0 (1 : ℂ)) 0) hcancel
  simp at heval

/-- The unilateral left shift `star l2RightShift` on `ℓ²(ℕ, ℂ)` is not Drazin invertible in
`l2Nat →L[ℂ] l2Nat`. -/
theorem not_isDrazinInvertible_star_l2RightShift : ¬ IsDrazinInvertible (star l2RightShift) := by
  rintro ⟨y, k, hy⟩
  have hpow : (y * star l2RightShift) * (star l2RightShift) ^ k = (star l2RightShift) ^ k := by
    calc (y * star l2RightShift) * (star l2RightShift) ^ k
        = (star l2RightShift) ^ k * (y * star l2RightShift) :=
          ((hy.commute.symm.mul_left (Commute.refl _)).pow_right k).eq
      _ = (star l2RightShift) ^ k := by rw [← mul_assoc]; exact hy.pow_mul_self
  have hcancel : ((y * star l2RightShift) * (star l2RightShift) ^ k) * l2RightShift ^ k =
      (star l2RightShift) ^ k * l2RightShift ^ k :=
    congrArg (· * l2RightShift ^ k) hpow
  rw [mul_assoc, star_pow_mul_pow_eq_one_of_mul_eq_one star_l2RightShift_mul_self k,
    mul_one] at hcancel
  have hstar := congrArg star hcancel
  rw [star_mul, star_star, star_one] at hstar
  have heval := congrArg (fun T : l2Nat →L[ℂ] l2Nat ↦ T (lp.single 2 0 (1 : ℂ)) 0) hstar
  simp at heval

/-- The unilateral right shift `l2RightShift` is not `⋆`-DMP in `l2Nat →L[ℂ] l2Nat`. -/
theorem not_isStarDMP_l2RightShift : ¬ StarRing.IsStarDMP l2RightShift := fun h ↦
  not_isDrazinInvertible_l2RightShift h.isDrazinInvertible

/-- The unilateral left shift `star l2RightShift` is not `⋆`-DMP in `l2Nat →L[ℂ] l2Nat`. -/
theorem not_isStarDMP_star_l2RightShift : ¬ StarRing.IsStarDMP (star l2RightShift) := fun h ↦
  not_isDrazinInvertible_star_l2RightShift h.isDrazinInvertible

private lemma star_l2CLM_zero : star (0 : l2Nat →L[ℂ] l2Nat) = 0 :=
  map_zero ContinuousLinearMap.adjoint

private lemma star_l2CLM_sub (A B : l2Nat →L[ℂ] l2Nat) : star (A - B) = star A - star B :=
  map_sub ContinuousLinearMap.adjoint A B

private lemma l2ShiftDefectProj_props :
    let S := l2RightShift
    let P₀ : l2Nat →L[ℂ] l2Nat := 1 - S * star S
    star P₀ = P₀ ∧ P₀ * S = 0 ∧ star S * P₀ = 0 ∧ P₀ * P₀ = P₀ ∧ S * star S + P₀ = 1 ∧ P₀ ≠ 0 := by
  intro S P₀
  have hstar : star P₀ = P₀ := by
    change star (1 - S * star S) = 1 - S * star S
    rw [star_l2CLM_sub, star_one, star_mul, star_star]
  have hPS : P₀ * S = 0 := by
    change (1 - S * star S) * S = 0
    rw [sub_mul, one_mul, mul_assoc, star_l2RightShift_mul_self, mul_one, sub_self]
  have hSP : star S * P₀ = 0 := by
    change star S * (1 - S * star S) = 0
    rw [mul_sub, mul_one, ← mul_assoc, star_l2RightShift_mul_self, one_mul, sub_self]
  have hPP : P₀ * P₀ = P₀ := by
    calc P₀ * P₀ = P₀ * (1 - S * star S) := rfl
      _ = P₀ - (P₀ * S) * star S := by rw [mul_sub, mul_one, mul_assoc]
      _ = P₀ := by rw [hPS, zero_mul, sub_zero]
  have hsum : S * star S + P₀ = 1 := add_sub_cancel (S * star S) 1
  have hne : P₀ ≠ 0 := fun h0 ↦ by
    have heval := congrArg (fun T : l2Nat →L[ℂ] l2Nat ↦ T (lp.single 2 0 (1 : ℂ)) 0) h0
    simp [P₀, S] at heval
  exact ⟨hstar, hPS, hSP, hPP, hsum, hne⟩

private lemma matrix_fin2_mul {R : Type*} [Semiring R] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    Matrix.of ![![a₁, b₁], ![c₁, d₁]] * Matrix.of ![![a₂, b₂], ![c₂, d₂]] =
      Matrix.of ![![a₁ * a₂ + b₁ * c₂, a₁ * b₂ + b₁ * d₂],
        ![c₁ * a₂ + d₁ * c₂, c₁ * b₂ + d₁ * d₂]] := by
  refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma matrix_fin2_star {R : Type*} [Star R] (a b c d : R) :
    star (Matrix.of ![![a, b], ![c, d]] : Matrix (Fin 2) (Fin 2) R) =
      Matrix.of ![![star a, star c], ![star b, star d]] := by
  refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp

private lemma matrix_fin2_one {R : Type*} [Semiring R] :
    (1 : Matrix (Fin 2) (Fin 2) R) = Matrix.of ![![1, 0], ![0, 1]] := by
  refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp

/-- Over the unital complex Banach `⋆`-algebra `l2Nat →L[ℂ] l2Nat`, the upper-triangular `2 × 2`
block matrix `Matrix.of ![![l2RightShift, 1 - l2RightShift * star l2RightShift],
![0, star l2RightShift]]` is unitary (hence a unit and `⋆`-DMP), yet neither diagonal entry is
Drazin invertible or `⋆`-DMP and the `(2, 1)` entry of `drazinInverse U` is nonzero. -/
theorem counterexample_lem22_part1_shift_unitary :
    let P₀ : l2Nat →L[ℂ] l2Nat := 1 - l2RightShift * star l2RightShift
    let U : Matrix (Fin 2) (Fin 2) (l2Nat →L[ℂ] l2Nat) :=
      Matrix.of ![![l2RightShift, P₀], ![0, star l2RightShift]]
    U * star U = 1 ∧
      star U * U = 1 ∧
      IsUnit U ∧
      StarRing.IsStarDMP U ∧
      (drazinInverse U) 1 0 ≠ 0 ∧
      ¬ IsDrazinInvertible l2RightShift ∧
      ¬ IsDrazinInvertible (star l2RightShift) ∧
      ¬ StarRing.IsStarDMP l2RightShift ∧
      ¬ StarRing.IsStarDMP (star l2RightShift) := by
  intro P₀ U
  obtain ⟨hP_star, hPS, hSP, hPP, hsum, hP_ne⟩ := l2ShiftDefectProj_props
  have hstar_U : star U = Matrix.of ![![star l2RightShift, 0], ![P₀, l2RightShift]] := by
    rw [show U = Matrix.of ![![l2RightShift, P₀], ![0, star l2RightShift]] from rfl,
      matrix_fin2_star, star_l2CLM_zero, star_star]
    change Matrix.of ![![star l2RightShift, 0],
      ![star (1 - l2RightShift * star l2RightShift), l2RightShift]] = _
    rw [hP_star]
  have hU1 : U * star U = 1 := by
    rw [hstar_U, show U = Matrix.of ![![l2RightShift, P₀], ![0, star l2RightShift]] from rfl,
      matrix_fin2_mul, matrix_fin2_one]
    simp only [mul_zero, zero_mul, zero_add]
    rw [hPP, hsum, hPS, hSP, star_l2RightShift_mul_self]
  have hU2 : star U * U = 1 := by
    rw [hstar_U, show U = Matrix.of ![![l2RightShift, P₀], ![0, star l2RightShift]] from rfl,
      matrix_fin2_mul, matrix_fin2_one]
    simp only [mul_zero, add_zero, zero_mul]
    rw [star_l2RightShift_mul_self, hSP, hPS, hPP, add_comm P₀, hsum]
  have hunit : IsUnit U := isUnit_iff_exists.mpr ⟨star U, hU1, hU2⟩
  have hdraz : IsDrazinInverseOf U (star U) 1 :=
    ⟨hU1.trans hU2.symm, by rw [hU2, one_mul], by rw [pow_one, hU1, one_mul]⟩
  have h10 : (drazinInverse U) 1 0 ≠ 0 := by
    rw [← hdraz.eq_drazinInverse, hstar_U]
    exact hP_ne
  exact ⟨hU1, hU2, hunit, hunit.isStarDMP, h10,
    not_isDrazinInvertible_l2RightShift, not_isDrazinInvertible_star_l2RightShift,
    not_isStarDMP_l2RightShift, not_isStarDMP_star_l2RightShift⟩

/-- Hilbert direct sum `WithLp 2 (l2Nat × l2Nat)` of two copies of `ℓ²(ℕ, ℂ)`. -/
abbrev l2NatProd : Type := WithLp 2 (l2Nat × l2Nat)

/-- Continuous linear `2 × 2` block operator `(x, y) ↦ (a x + b y, c x + d y)` on `l2NatProd`. -/
noncomputable def l2ProdBlockCLM (a b c d : l2Nat →L[ℂ] l2Nat) :
    l2NatProd →L[ℂ] l2NatProd :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ l2Nat l2Nat).symm.toContinuousLinearMap.comp
    (((a.comp (WithLp.fstL 2 ℂ l2Nat l2Nat) + b.comp (WithLp.sndL 2 ℂ l2Nat l2Nat))).prod
      (c.comp (WithLp.fstL 2 ℂ l2Nat l2Nat) + d.comp (WithLp.sndL 2 ℂ l2Nat l2Nat)))

/-- Definitional evaluation of `l2ProdBlockCLM` on `l2NatProd`. -/
theorem l2ProdBlockCLM_def (a b c d : l2Nat →L[ℂ] l2Nat) (v : l2NatProd) :
    l2ProdBlockCLM a b c d v = WithLp.toLp 2 (a v.fst + b v.snd, c v.fst + d v.snd) := rfl

@[simp, grind =]
theorem fst_l2ProdBlockCLM_apply (a b c d : l2Nat →L[ℂ] l2Nat) (v : l2NatProd) :
    (l2ProdBlockCLM a b c d v).fst = a v.fst + b v.snd := rfl

@[simp, grind =]
theorem snd_l2ProdBlockCLM_apply (a b c d : l2Nat →L[ℂ] l2Nat) (v : l2NatProd) :
    (l2ProdBlockCLM a b c d v).snd = c v.fst + d v.snd := rfl

private lemma l2Prod_ext {T₁ T₂ : l2NatProd →L[ℂ] l2NatProd}
    (h₁ : ∀ v : l2NatProd, (T₁ v).fst = (T₂ v).fst)
    (h₂ : ∀ v : l2NatProd, (T₁ v).snd = (T₂ v).snd) : T₁ = T₂ := by
  ext v
  exact (WithLp.ofLp_injective 2) (Prod.ext (h₁ v) (h₂ v))

private lemma mul_l2ProdBlockCLM (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : l2Nat →L[ℂ] l2Nat) :
    l2ProdBlockCLM a₁ b₁ c₁ d₁ * l2ProdBlockCLM a₂ b₂ c₂ d₂ =
      l2ProdBlockCLM (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  refine l2Prod_ext (fun v ↦ ?_) (fun v ↦ ?_) <;> simp <;> abel

private lemma sub_l2ProdBlockCLM (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : l2Nat →L[ℂ] l2Nat) :
    l2ProdBlockCLM a₁ b₁ c₁ d₁ - l2ProdBlockCLM a₂ b₂ c₂ d₂ =
      l2ProdBlockCLM (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) (d₁ - d₂) := by
  refine l2Prod_ext (fun v ↦ ?_) (fun v ↦ ?_) <;> simp <;> abel

private lemma one_eq_l2ProdBlockCLM :
    (1 : l2NatProd →L[ℂ] l2NatProd) = l2ProdBlockCLM 1 0 0 1 :=
  l2Prod_ext (fun _ ↦ by simp) (fun _ ↦ by simp)

private lemma zero_eq_l2ProdBlockCLM :
    (0 : l2NatProd →L[ℂ] l2NatProd) = l2ProdBlockCLM 0 0 0 0 :=
  l2Prod_ext (fun _ ↦ by simp) (fun _ ↦ by simp)

private lemma star_l2ProdBlockCLM (a b c d : l2Nat →L[ℂ] l2Nat) :
    star (l2ProdBlockCLM a b c d) = l2ProdBlockCLM (star a) (star c) (star b) (star d) := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff _ (l2ProdBlockCLM a b c d)).mpr fun u v ↦ ?_
  simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, fst_l2ProdBlockCLM_apply,
    snd_l2ProdBlockCLM_apply, inner_add_left, inner_add_right, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]
  abel

/-- Orthogonal projection `(x, y) ↦ (x, 0)` onto the first summand of `l2NatProd`, viewed as an
element of the complex Banach `⋆`-algebra `l2NatProd →L[ℂ] l2NatProd`. -/
noncomputable def l2ProdFstProj : l2NatProd →L[ℂ] l2NatProd :=
  l2ProdBlockCLM 1 0 0 0

/-- Definitional characterization of `l2ProdFstProj` on `l2NatProd`. -/
theorem l2ProdFstProj_def (v : l2NatProd) :
    l2ProdFstProj v = WithLp.toLp 2 (v.fst, 0) := by
  rw [l2ProdFstProj, l2ProdBlockCLM_def]
  simp

@[simp, grind =]
theorem fst_l2ProdFstProj_apply (v : l2NatProd) : (l2ProdFstProj v).fst = v.fst := by
  simp [l2ProdFstProj]

@[simp, grind =]
theorem snd_l2ProdFstProj_apply (v : l2NatProd) : (l2ProdFstProj v).snd = 0 := by
  simp [l2ProdFstProj]

/-- `l2ProdFstProj` is a star projection in `l2NatProd →L[ℂ] l2NatProd`. -/
theorem isStarProjection_l2ProdFstProj : IsStarProjection l2ProdFstProj := by
  refine ⟨?_, isSelfAdjoint_iff.mpr ?_⟩
  · change l2ProdFstProj * l2ProdFstProj = l2ProdFstProj
    rw [l2ProdFstProj, mul_l2ProdBlockCLM]; simp
  · rw [l2ProdFstProj, star_l2ProdBlockCLM, star_one, star_l2CLM_zero]

/-- Unitary block operator `(x, y) ↦ (l2RightShift x + (1 - l2RightShift * star l2RightShift) y,
star l2RightShift y)` in the complex Banach `⋆`-algebra `l2NatProd →L[ℂ] l2NatProd`. -/
noncomputable def l2ProdShiftUnitary : l2NatProd →L[ℂ] l2NatProd :=
  l2ProdBlockCLM l2RightShift (1 - l2RightShift * star l2RightShift) 0 (star l2RightShift)

/-- Definitional characterization of `l2ProdShiftUnitary` on `l2NatProd`. -/
theorem l2ProdShiftUnitary_def (v : l2NatProd) :
    l2ProdShiftUnitary v =
      WithLp.toLp 2
        (l2RightShift v.fst + (1 - l2RightShift * star l2RightShift) v.snd,
          (star l2RightShift) v.snd) := by
  rw [l2ProdShiftUnitary, l2ProdBlockCLM_def]
  simp

@[simp, grind =]
theorem fst_l2ProdShiftUnitary_apply (v : l2NatProd) :
    (l2ProdShiftUnitary v).fst =
      l2RightShift v.fst + (1 - l2RightShift * star l2RightShift) v.snd := by
  simp [l2ProdShiftUnitary]

@[simp, grind =]
theorem snd_l2ProdShiftUnitary_apply (v : l2NatProd) :
    (l2ProdShiftUnitary v).snd = (star l2RightShift) v.snd := by
  simp [l2ProdShiftUnitary]

private lemma pow_l2ProdBlockCLM_diag (a d : l2Nat →L[ℂ] l2Nat) :
    ∀ k : ℕ, l2ProdBlockCLM a 0 0 d ^ k = l2ProdBlockCLM (a ^ k) 0 0 (d ^ k)
  | 0 => by rw [pow_zero, pow_zero, pow_zero, one_eq_l2ProdBlockCLM]
  | k + 1 => by
    rw [pow_succ, pow_l2ProdBlockCLM_diag a d k, mul_l2ProdBlockCLM]
    simp only [mul_zero, zero_mul, add_zero, zero_add]
    rw [← pow_succ a k, ← pow_succ d k]

/-- In the unital complex Banach `⋆`-algebra `l2NatProd →L[ℂ] l2NatProd`, relative to the star
projection `p = l2ProdFstProj`, the operator `U₂ = l2ProdShiftUnitary` satisfies `(1 - p) U₂ p = 0`,
is unitary, and is `⋆`-DMP, while `(1 - p) (drazinInverse U₂) p ≠ 0` and neither diagonal Peirce
block (nor its corner compression) is Drazin invertible or `⋆`-DMP. -/
theorem counterexample_lem22_part2_shift_unitary :
    let p : l2NatProd →L[ℂ] l2NatProd := l2ProdFstProj
    let hp : IsStarProjection p := isStarProjection_l2ProdFstProj
    let U₂ : l2NatProd →L[ℂ] l2NatProd := l2ProdShiftUnitary
    Nonempty (CStarAlgebra (l2NatProd →L[ℂ] l2NatProd)) ∧
      (1 - p) * U₂ * p = 0 ∧
      U₂ * star U₂ = 1 ∧
      star U₂ * U₂ = 1 ∧
      StarRing.IsStarDMP U₂ ∧
      (1 - p) * drazinInverse U₂ * p ≠ 0 ∧
      ¬ IsDrazinInvertible (p * U₂ * p) ∧
      ¬ IsDrazinInvertible ((1 - p) * U₂ * (1 - p)) ∧
      ¬ StarRing.IsStarDMP (hp.isIdempotentElem.compress U₂) ∧
      ¬ StarRing.IsStarDMP (hp.one_sub.isIdempotentElem.compress U₂) := by
  intro p hp U₂
  set S := l2RightShift
  set P₀ : l2Nat →L[ℂ] l2Nat := 1 - S * star S
  obtain ⟨hP_star, hPS, hSP, hPP, hsum, hP_ne⟩ := l2ShiftDefectProj_props
  have hp_eq : p = l2ProdBlockCLM 1 0 0 0 := rfl
  have h1p_eq : 1 - p = l2ProdBlockCLM 0 0 0 1 := by
    rw [one_eq_l2ProdBlockCLM, hp_eq, sub_l2ProdBlockCLM]
    simp only [sub_self, sub_zero]
  have hU₂_eq : U₂ = l2ProdBlockCLM S P₀ 0 (star S) := rfl
  have hstarU₂ : star U₂ = l2ProdBlockCLM (star S) 0 P₀ S := by
    rw [hU₂_eq, star_l2ProdBlockCLM, star_l2CLM_zero, star_star]
    change l2ProdBlockCLM (star S) 0 (star (1 - l2RightShift * star l2RightShift)) S = _
    rw [hP_star]
  have hupper : (1 - p) * U₂ * p = 0 := by
    rw [h1p_eq, hU₂_eq, hp_eq, mul_l2ProdBlockCLM, mul_l2ProdBlockCLM, zero_eq_l2ProdBlockCLM]
    simp
  have hU1 : U₂ * star U₂ = 1 := by
    rw [hstarU₂, hU₂_eq, mul_l2ProdBlockCLM, one_eq_l2ProdBlockCLM]
    simp only [mul_zero, zero_mul, zero_add]
    rw [hPP, hsum, hPS, hSP, star_l2RightShift_mul_self]
  have hU2 : star U₂ * U₂ = 1 := by
    rw [hstarU₂, hU₂_eq, mul_l2ProdBlockCLM, one_eq_l2ProdBlockCLM]
    simp only [mul_zero, add_zero, zero_mul]
    rw [star_l2RightShift_mul_self, hSP, hPS, hPP, add_comm P₀, hsum]
  have hunitU₂ : IsUnit U₂ := isUnit_iff_exists.mpr ⟨star U₂, hU1, hU2⟩
  have hdmpU₂ : StarRing.IsStarDMP U₂ := hunitU₂.isStarDMP
  have hdrazU₂ : IsDrazinInverseOf U₂ (star U₂) 1 :=
    ⟨hU1.trans hU2.symm, by rw [hU2, one_mul], by rw [pow_one, hU1, one_mul]⟩
  have hoff_ne : (1 - p) * drazinInverse U₂ * p ≠ 0 := by
    rw [← hdrazU₂.eq_drazinInverse, h1p_eq, hstarU₂, hp_eq, mul_l2ProdBlockCLM,
      mul_l2ProdBlockCLM]
    simp only [zero_mul, one_mul, mul_one, mul_zero, add_zero, zero_add]
    intro h0
    apply hP_ne
    ext f n
    have hv := congrArg
      (fun T : l2NatProd →L[ℂ] l2NatProd ↦ (T (WithLp.toLp 2 (f, 0))).snd n) h0
    simp only [snd_l2ProdBlockCLM_apply, WithLp.toLp_fst, WithLp.toLp_snd, map_zero, add_zero,
      zero_apply, WithLp.zero_snd, lp.coeFn_zero, Pi.zero_apply] at hv
    exact hv
  have hpUp_eq : p * U₂ * p = l2ProdBlockCLM S 0 0 0 := by
    rw [hp_eq, hU₂_eq, mul_l2ProdBlockCLM, mul_l2ProdBlockCLM]; simp
  have hqUq_eq : (1 - p) * U₂ * (1 - p) = l2ProdBlockCLM 0 0 0 (star S) := by
    rw [h1p_eq, hU₂_eq, mul_l2ProdBlockCLM, mul_l2ProdBlockCLM]; simp
  have hnot_draz_a : ¬ IsDrazinInvertible (p * U₂ * p) := by
    rw [hpUp_eq]
    rintro ⟨Y, k, hY⟩
    let ι₁ : l2Nat →L[ℂ] l2NatProd :=
      (WithLp.prodContinuousLinearEquiv 2 ℂ l2Nat l2Nat).symm.toContinuousLinearMap.comp
        (.inl ℂ l2Nat l2Nat)
    let y : l2Nat →L[ℂ] l2Nat := (WithLp.fstL 2 ℂ l2Nat l2Nat).comp (Y.comp ι₁)
    have hpow : l2ProdBlockCLM S 0 0 0 ^ k * (l2ProdBlockCLM S 0 0 0 * Y) =
        l2ProdBlockCLM S 0 0 0 ^ k := by
      rw [hY.commute.eq, ← mul_assoc]; exact hY.pow_mul_self
    have hSy : S ^ k * (S * y) = S ^ k := by
      ext f n
      have hv := congrArg (fun T : l2NatProd →L[ℂ] l2NatProd ↦ (T (ι₁ f)).fst n) hpow
      simpa [ι₁, y, pow_l2ProdBlockCLM_diag] using hv
    have hcancel : (star S) ^ k * (S ^ k * (S * y)) = (star S) ^ k * S ^ k :=
      congrArg ((star S) ^ k * ·) hSy
    rw [← mul_assoc, star_pow_mul_pow_eq_one_of_mul_eq_one star_l2RightShift_mul_self k,
      one_mul] at hcancel
    have heval := congrArg (fun T : l2Nat →L[ℂ] l2Nat ↦ T (lp.single 2 0 (1 : ℂ)) 0) hcancel
    simp [S] at heval
  have hnot_draz_d : ¬ IsDrazinInvertible ((1 - p) * U₂ * (1 - p)) := by
    rw [hqUq_eq]
    rintro ⟨Y, k, hY⟩
    let ι₂ : l2Nat →L[ℂ] l2NatProd :=
      (WithLp.prodContinuousLinearEquiv 2 ℂ l2Nat l2Nat).symm.toContinuousLinearMap.comp
        (.inr ℂ l2Nat l2Nat)
    let y : l2Nat →L[ℂ] l2Nat := (WithLp.sndL 2 ℂ l2Nat l2Nat).comp (Y.comp ι₂)
    have hpow : (Y * l2ProdBlockCLM 0 0 0 (star S)) * l2ProdBlockCLM 0 0 0 (star S) ^ k =
        l2ProdBlockCLM 0 0 0 (star S) ^ k := by
      calc (Y * l2ProdBlockCLM 0 0 0 (star S)) * l2ProdBlockCLM 0 0 0 (star S) ^ k
          = l2ProdBlockCLM 0 0 0 (star S) ^ k * (Y * l2ProdBlockCLM 0 0 0 (star S)) :=
            ((hY.commute.symm.mul_left (Commute.refl _)).pow_right k).eq
        _ = l2ProdBlockCLM 0 0 0 (star S) ^ k := by rw [← mul_assoc]; exact hY.pow_mul_self
    have hyS : (y * star S) * (star S) ^ k = (star S) ^ k := by
      ext f n
      have hv := congrArg (fun T : l2NatProd →L[ℂ] l2NatProd ↦ (T (ι₂ f)).snd n) hpow
      have harg : (l2ProdBlockCLM 0 0 0 (star S)) ((l2ProdBlockCLM 0 0 0 (star S) ^ k) (ι₂ f)) =
          ι₂ ((star S) ((star S ^ k) f)) := by
        apply (WithLp.ofLp_injective 2)
        refine Prod.ext ?_ ?_
        · simp [ι₂, pow_l2ProdBlockCLM_diag]
        · simp [ι₂, pow_l2ProdBlockCLM_diag]
      have hlhs :
          (((Y * l2ProdBlockCLM 0 0 0 (star S)) * l2ProdBlockCLM 0 0 0 (star S) ^ k) (ι₂ f)).snd =
            ((y * star S) * (star S) ^ k) f := by
        change (Y ((l2ProdBlockCLM 0 0 0 (star S))
          ((l2ProdBlockCLM 0 0 0 (star S) ^ k) (ι₂ f)))).snd = _
        rw [harg]; rfl
      have hrhs : ((l2ProdBlockCLM 0 0 0 (star S) ^ k) (ι₂ f)).snd = ((star S) ^ k) f := by
        simp [ι₂, pow_l2ProdBlockCLM_diag]
      rw [hlhs, hrhs] at hv
      exact hv
    have hcancel : ((y * star S) * (star S) ^ k) * S ^ k = (star S) ^ k * S ^ k :=
      congrArg (· * S ^ k) hyS
    rw [mul_assoc, star_pow_mul_pow_eq_one_of_mul_eq_one star_l2RightShift_mul_self k,
      mul_one] at hcancel
    have hstar := congrArg star hcancel
    rw [star_mul, star_star, star_one] at hstar
    have heval := congrArg (fun T : l2Nat →L[ℂ] l2Nat ↦ T (lp.single 2 0 (1 : ℂ)) 0) hstar
    simp [S] at heval
  have hnot_dmp_a : ¬ StarRing.IsStarDMP (hp.isIdempotentElem.compress U₂) := by
    rw [isStarDMP_corner_iff hp, IsIdempotentElem.val_compress]
    exact fun h ↦ hnot_draz_a h.isDrazinInvertible
  have hnot_dmp_d : ¬ StarRing.IsStarDMP (hp.one_sub.isIdempotentElem.compress U₂) := by
    rw [isStarDMP_corner_iff hp.one_sub, IsIdempotentElem.val_compress]
    exact fun h ↦ hnot_draz_d h.isDrazinInvertible
  exact ⟨⟨inferInstance⟩, hupper, hU1, hU2, hdmpU₂, hoff_ne, hnot_draz_a, hnot_draz_d,
    hnot_dmp_a, hnot_dmp_d⟩

end InfiniteDimensionalShiftCounterexamples

section AdditiveSumCounterexamples

/-- In the unital complex Banach `⋆`-algebra `Matrix (Fin 2) (Fin 2) ℂ`, `a = Matrix.of
![![1, 0], ![0, 0]]` and `b = Matrix.of ![![0, 1], ![0, 0]]` satisfy every hypothesis of both the
orthogonal-perturbation and commuting-perturbation additive `⋆`-DMP criteria together with
`IsStarDMP ((a + b) * a * drazinInverse a)` and both unshifted off-diagonal sum equations for all
`m ≥ 1`, yet `a + b` is not `⋆`-DMP. -/
theorem counterexample_thm23_and_thm33_unshifted_sums :
    let a : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, 0]]
    let b : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![0, 0]]
    let c := a * drazinInverse a * b - b * (a * drazinInverse a)
    StarRing.IsStarDMP a ∧
      StarRing.IsStarDMP b ∧
      StarRing.IsStarDMP (drazinSpectralIdempotent a * b) ∧
      drazinSpectralIdempotent a * a * b = 0 ∧
      drazinSpectralIdempotent a * b * a = 0 ∧
      drazinSpectralIdempotent a * star a * b = 0 ∧
      drazinSpectralIdempotent a * b * star a = 0 ∧
      StarRing.IsStarDMP ((a + b) * a * drazinInverse a) ∧
      max (posDrazinIndex a) (posDrazinIndex (a + b)) = 1 ∧
      (∀ m : ℕ, 1 ≤ m →
        (∑ i ∈ Finset.Icc 1 m,
            (a + b) ^ (m - i) * c * (a ^ i + b ^ i) *
              drazinSpectralIdempotent a * drazinSpectralIdempotent b) = 0 ∧
          (∑ i ∈ Finset.Icc 1 m,
            (a + b) ^ i * drazinSpectralIdempotent (a + b) * c *
              (a ^ (m - i) + b ^ (m - i))) = 0) ∧
      ¬ StarRing.IsStarDMP (a + b) := by
  intro a b c
  have ha_proj : IsStarProjection a := isStarProjection_fin2_e11
  have ha_idem : IsIdempotentElem a := ha_proj.isIdempotentElem
  have hb_sq : b * b = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [b, Matrix.mul_apply]
  have hb_nil : IsNilpotent b := ⟨2, by rwa [sq]⟩
  have hpa : drazinSpectralIdempotent a = 1 - a := ha_idem.drazinSpectralIdempotent_eq_one_sub
  have hpab : drazinSpectralIdempotent a * b = 0 := by
    rw [hpa]; ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, Matrix.mul_apply]
  have hpa_a : drazinSpectralIdempotent a * a = 0 := by rw [hpa, ha_idem.one_sub_mul_self]
  have hab_eq : a + b = Matrix.of ![![(1 : ℂ), 1], ![0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, b]
  have hab_idem : IsIdempotentElem (a + b) := hab_eq ▸ isIdempotentElem_fin2_one_one
  have hada : a * drazinInverse a = a := by rw [ha_idem.drazinInverse_eq_self, ha_idem.eq]
  have hab_ada : (a + b) * a * drazinInverse a = a := by
    rw [mul_assoc, hada]; ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, Matrix.mul_apply]
  have hc_eq : c = b := by
    change a * drazinInverse a * b - b * (a * drazinInverse a) = b
    rw [hada]; ext i j; fin_cases i <;> fin_cases j <;> simp [a, b]
  have hba : b * a = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, Matrix.mul_apply]
  have hmax : max (posDrazinIndex a) (posDrazinIndex (a + b)) = 1 := by
    rw [posDrazinIndex_eq_one_of_isIdempotentElem ha_idem,
      posDrazinIndex_eq_one_of_isIdempotentElem hab_idem, max_self]
  refine ⟨ha_proj.isStarDMP, hb_nil.isStarDMP, by rw [hpab]; exact StarRing.IsStarDMP.zero,
    by rw [hpa_a, zero_mul], by rw [hpab, zero_mul],
    by rw [ha_proj.isSelfAdjoint.star_eq, hpa_a, zero_mul],
    by rw [hpab, zero_mul], by rw [hab_ada]; exact ha_proj.isStarDMP, hmax, fun m _ ↦ ⟨?_, ?_⟩,
    by rw [hab_eq]; exact not_isStarDMP_fin2_one_one⟩
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    obtain ⟨k, rfl⟩ :=
      Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hi).1)
    have hcb : c * (a ^ (k + 1) + b ^ (k + 1)) = 0 := by
      rw [hc_eq, mul_add, pow_succ' a k, ← mul_assoc, hba, zero_mul, pow_succ' b k, ← mul_assoc,
        hb_sq, zero_mul, add_zero]
    rw [mul_assoc ((a + b) ^ (m - (k + 1))) c, hcb, mul_zero, zero_mul, zero_mul]
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    obtain ⟨k, rfl⟩ :=
      Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hi).1)
    rw [hab_idem.pow_succ_eq k, hab_idem.drazinSpectralIdempotent_eq_one_sub,
      hab_idem.mul_one_sub_self, zero_mul, zero_mul]

/-- In the unital complex Banach `⋆`-algebra `Matrix (Fin 2) (Fin 2) ℂ`, `a = Matrix.of
![![1, 0], ![0, 0]]` and `b = Matrix.of ![![-1, 1], ![0, 1]]` satisfy `IsEP a`, `IsEP b`,
`IsEP (drazinSpectralIdempotent a * b)`, `drazinSpectralIdempotent a * b * a = 0`,
`IsEP ((a + b) * a * drazinInverse a)`, and both unshifted off-diagonal sum equations for all
`m ≥ 1`, yet `a + b` is not EP. -/
theorem counterexample_cor24_unshifted_sums :
    let a : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, 0]]
    let b : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![-1, 1], ![0, 1]]
    let c := a * drazinInverse a * b - b * (a * drazinInverse a)
    StarRing.IsEP a ∧
      StarRing.IsEP b ∧
      StarRing.IsEP (drazinSpectralIdempotent a * b) ∧
      drazinSpectralIdempotent a * b * a = 0 ∧
      StarRing.IsEP ((a + b) * a * drazinInverse a) ∧
      max (posDrazinIndex a) (posDrazinIndex (a + b)) = 1 ∧
      (∀ m : ℕ, 1 ≤ m →
        (∑ i ∈ Finset.Icc 1 m,
            (a + b) ^ (m - i) * c * (a ^ i + b ^ i) *
              drazinSpectralIdempotent a * drazinSpectralIdempotent b) = 0 ∧
          (∑ i ∈ Finset.Icc 1 m,
            (a + b) ^ i * drazinSpectralIdempotent (a + b) * c *
              (a ^ (m - i) + b ^ (m - i))) = 0) ∧
      ¬ StarRing.IsEP (a + b) := by
  intro a b c
  have ha_proj : IsStarProjection a := isStarProjection_fin2_e11
  have ha_idem : IsIdempotentElem a := ha_proj.isIdempotentElem
  have hb_sq : b * b = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [b, Matrix.mul_apply]
  have hb_unit : IsUnit b := isUnit_iff_exists.mpr ⟨b, hb_sq, hb_sq⟩
  have hpa : drazinSpectralIdempotent a = 1 - a := ha_idem.drazinSpectralIdempotent_eq_one_sub
  have hpab : drazinSpectralIdempotent a * b = 1 - a := by
    rw [hpa]; ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, Matrix.mul_apply]
  have hada : a * drazinInverse a = a := by rw [ha_idem.drazinInverse_eq_self, ha_idem.eq]
  have hab_ada : (a + b) * a * drazinInverse a = 0 := by
    rw [mul_assoc, hada]; ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, Matrix.mul_apply]
  have hzero_ep : StarRing.IsEP (0 : Matrix (Fin 2) (Fin 2) ℂ) :=
    (⟨IsIdempotentElem.zero, IsSelfAdjoint.zero _⟩ :
      IsStarProjection (0 : Matrix (Fin 2) (Fin 2) ℂ)).isEP
  have hab_idem : IsIdempotentElem (a + b) := by
    change (a + b) * (a + b) = a + b
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, Matrix.mul_apply]
  have hmax : max (posDrazinIndex a) (posDrazinIndex (a + b)) = 1 := by
    rw [posDrazinIndex_eq_one_of_isIdempotentElem ha_idem,
      posDrazinIndex_eq_one_of_isIdempotentElem hab_idem, max_self]
  have hnot_ep : ¬ StarRing.IsEP (a + b) := by
    intro hep
    have hsa := hep.isStarDMP.isSelfAdjoint_mul_drazinInverse.star_eq
    rw [hab_idem.drazinInverse_eq_self, hab_idem.eq] at hsa
    have h10 := congrFun (congrFun hsa 1) 0
    simp [a, b] at h10
  refine ⟨ha_proj.isEP, hb_unit.isEP, by rw [hpab]; exact ha_proj.one_sub.isEP,
    by rw [hpab, ha_idem.one_sub_mul_self], by rw [hab_ada]; exact hzero_ep, hmax,
    fun m _ ↦ ⟨?_, ?_⟩, hnot_ep⟩
  · refine Finset.sum_eq_zero fun _ _ ↦ ?_
    rw [hb_unit.drazinSpectralIdempotent_eq_zero, mul_zero]
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    obtain ⟨k, rfl⟩ :=
      Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hi).1)
    rw [hab_idem.pow_succ_eq k, hab_idem.drazinSpectralIdempotent_eq_one_sub,
      hab_idem.mul_one_sub_self, zero_mul, zero_mul]

end AdditiveSumCounterexamples

end Papers.arxiv_2307_09849
