module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael P. Evers, Markus Kontny, "A
   Generalized Representation of Fa\'a di Bruno's Formula Using Multivariate Bell Polynomials",
   arXiv:2312.10491, https://arxiv.org/abs/2312.10491. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2312_10491.MatrixCalculus
public import Papers.arxiv_2312_10491.Symmetrizer
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Multivariate Moment-Generating Functions and Gaussian Moment Reduction

This module formalizes the first part of Section 6 of Evers and Kontny (`arXiv:2312.10491v1`)
under standard Lean axioms on `ProbabilityTheory.multivariateGaussian`.

## Main declarations

* `mvMgf`, `mvMomentRow`, `mvMgfVec`: multivariate moment-generating function, `n`-th order raw
  moment row vector, and `ℝ^1`-valued MGF map on `EuclideanSpace ℝ (Fin d)`.
* `mvMgf_multivariateGaussian`, `mvMomentRow_mul_symmetrizerMatrix`,
  `mvMomentRow_mul_colKroneckerPow`, `hasSum_mvMgf_multivariateGaussian`,
  `derivMatrix_mvMgfVec_zero_eq_mvMomentRow`: closed-form Gaussian MGF, right-symmetrizer
  invariance, directional moment contractions, globally convergent Taylor series, and matrix
  moment-derivative identity at `0`.
* `gaussianQuadArg`, `expVec`, `mvMgfVec_eq_comp`, `contDiff_gaussianQuadArg`, `contDiff_expVec`,
  `derivMatrix_expVec_zero`, `derivMatrix_one_gaussianQuadArg_zero`,
  `derivMatrix_two_gaussianQuadArg_zero`, `derivMatrix_ge_three_gaussianQuadArg_zero`: smooth
  factorization of the Gaussian MGF and derivative evaluations of the quadratic exponent at `0`.
* `unsymmGaussianMomentRow`, `unsymmGaussianMomentRow_eq_sum_bell_half`,
  `unsymmGaussianMomentRow_eq_sum_half`, `unsymmGaussianMomentRow_zero_mean_even`,
  `unsymmGaussianMomentRow_two_four`: unsymmetrized Bell-polynomial Gaussian moment reduction and
  centered even/bivariate fourth-order formulas.

## Source correspondence

* Section 6, multivariate MGF, power series, and moment-derivative identity (lines 840--854):
  `mvMgf`, `mvMomentRow`, `hasSum_mvMgf_multivariateGaussian`,
  `derivMatrix_mvMgfVec_zero_eq_mvMomentRow`.
* Section 6, multivariate normal MGF and Bell-polynomial moment reduction
  (`\label{eq:everskontny_moments}`, lines 878--930): `mvMgf_multivariateGaussian`,
  `derivMatrix_one_gaussianQuadArg_zero`, `derivMatrix_two_gaussianQuadArg_zero`,
  `derivMatrix_ge_three_gaussianQuadArg_zero`, `unsymmGaussianMomentRow_eq_sum_bell_half`,
  `unsymmGaussianMomentRow_eq_sum_half`, `unsymmGaussianMomentRow_zero_mean_even`,
  `unsymmGaussianMomentRow_two_four`.

## Formalization Notes

* `hasSum_mvMgf_multivariateGaussian` sums from `n = 0`, matching line 848 and retaining the unit
  `n = 0` term omitted in the later restatement on line 933; see
  `README.md#formalization-notes`.
-/

@[expose] public section
namespace Papers.arxiv_2312_10491
open MeasureTheory ProbabilityTheory
open scoped ContDiff InnerProductSpace Matrix MeasureTheory ProbabilityTheory Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Multivariate Moment-Generating Functions and Moment Row Vectors -/

/-- Multivariate MGF `M_X(t) = \int \exp(\langle t, x \rangle) \, dP(x)` on `ℝ^d`. -/
noncomputable def mvMgf {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (t : EuclideanSpace ℝ (Fin d)) : ℝ := ∫ x, Real.exp ⟪t, x⟫_ℝ ∂P
theorem mvMgf_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (t : EuclideanSpace ℝ (Fin d)) : mvMgf P t = ∫ x, Real.exp ⟪t, x⟫_ℝ ∂P := rfl

/-- Row vector `m_n = \int (x')^{\otimes n} \, dP(x)` of `n`-th order mixed raw moments. -/
noncomputable def mvMomentRow {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    Matrix (Fin 1) (Fin (d ^ n)) ℝ :=
  Matrix.of fun _ p ↦ ∫ x, (rowKroneckerPow n (vecToRow x)) 0 p ∂P
theorem mvMomentRow_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    mvMomentRow P n = Matrix.of fun _ p ↦ ∫ x, (rowKroneckerPow n (vecToRow x)) 0 p ∂P := rfl
@[simp] theorem mvMomentRow_apply {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (n : ℕ) (z : Fin 1) (p : Fin (d ^ n)) :
    mvMomentRow P n z p = ∫ x, (rowKroneckerPow n (vecToRow x)) 0 p ∂P := rfl

/-- `ℝ^1`-valued moment-generating map `t ↦ (M_X(t))` associated with `mvMgf P`. -/
noncomputable def mvMgfVec {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 fun _ ↦ mvMgf P t
theorem mvMgfVec_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) :
    mvMgfVec P = fun t ↦ WithLp.toLp 2 (fun _ ↦ mvMgf P t) := rfl
@[simp] theorem mvMgfVec_apply {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (t : EuclideanSpace ℝ (Fin d)) (i : Fin 1) : mvMgfVec P t i = mvMgf P t := rfl

/-! ### Closed-Form Gaussian MGF, Series Expansion, and Moment-Derivative Identity -/

private lemma inner_eq_dotProduct {d : ℕ} (u x : Euc d) : ⟪u, x⟫_ℝ = u.ofLp ⬝ᵥ x.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]
private lemma mvMgf_smul_eq_mgf {d : ℕ} (P : Measure (Euc d)) (u : Euc d) (s : ℝ) :
    mvMgf P (s • u) = mgf (innerSL ℝ u) P s := by
  simp only [mvMgf_def, mgf, real_inner_smul_left, innerSL_apply_apply]
private lemma rowKroneckerPow_apply_lex {d n : ℕ} (D : Matrix (Fin 1) (Fin d) ℝ)
    (idx : Fin n → Fin d) (z : Fin 1) :
    rowKroneckerPow n D z (finCongr (Fin.prod_const n d) (Matrix.lexMultiIndexEquiv _ idx)) =
      ∏ s : Fin n, D 0 (idx s) := by
  rw [Subsingleton.elim z 0, rowKroneckerPow_def, kroneckerPow_def, Matrix.submatrix_apply,
    Matrix.submatrix_apply, id_eq, show finCongr (Fin.prod_const n d).symm
      (finCongr (Fin.prod_const n d) (Matrix.lexMultiIndexEquiv _ idx)) =
      Matrix.lexMultiIndexEquiv _ idx by ext; simp,
    show finCongr (Fin.prod_const n 1).symm (finCongr (one_pow n).symm 0) =
      Matrix.lexMultiIndexEquiv (fun _ : Fin n ↦ 1) (fun _ ↦ 0) by
      ext; simp [Matrix.lexMultiIndexEquiv_val], Matrix.iteratedLexKronecker_apply_lex]
private lemma transpose_rowKroneckerPow_vecToRow {d n : ℕ} (u : Euc d) :
    (rowKroneckerPow n (vecToRow u))ᵀ = colKroneckerPow n (vecToCol u) := by
  rw [rowKroneckerPow_def, colKroneckerPow_def, kroneckerPow_def, kroneckerPow_def,
    Matrix.transpose_submatrix, Matrix.transpose_submatrix,
    Matrix.transpose_iteratedLexKronecker]; rfl
private lemma integrable_prod_coord_of_isGaussian {d n : ℕ} (P : Measure (Euc d)) [IsGaussian P]
    (idx : Fin n → Fin d) : Integrable (fun x : Euc d ↦ ∏ s : Fin n, x (idx s)) P := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hq : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hid : MemLp (fun x : Euc d ↦ x) ((1 : ENNReal) * .ofReal (n : ℝ)) P :=
      IsGaussian.memLp_id P _ (by finiteness)
    have hrpow : MemLp (fun x : Euc d ↦ ‖x‖ ^ (n : ℝ)) 1 P := by
      rw [memLp_iff, eLpNorm_norm_rpow (fun x ↦ x) hid.aestronglyMeasurable hq]
      exact ENNReal.rpow_lt_top_of_nonneg hq.le hid.ne
    have hpow : MemLp (fun x : Euc d ↦ ‖x‖ ^ n) 1 P := by simpa [Real.rpow_natCast] using hrpow
    have hcont : Continuous (fun x : Euc d ↦ ∏ s : Fin n, x (idx s)) := by fun_prop
    refine memLp_one_iff_integrable.mp
      (hpow.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_))
    change (‖∏ s : Fin n, x (idx s)‖₊ : ℝ) ≤ ((‖x‖₊ ^ n : NNReal) : ℝ)
    exact NNReal.coe_le_coe.mpr (by
      rw [nnNorm_prod]; simpa using Finset.prod_le_pow_card Finset.univ (fun s ↦ ‖x (idx s)‖₊)
        ‖x‖₊ fun s _ ↦ NNReal.coe_le_coe.mp (PiLp.norm_apply_le x _))
private lemma rowKroneckerPow_vecToRow_mul_colKroneckerPow_vecToCol {d n : ℕ} (x u : Euc d) :
    (rowKroneckerPow n (vecToRow x) * colKroneckerPow n (vecToCol u)) 0 0 = ⟪u, x⟫_ℝ ^ n := by
  let e := (Matrix.lexMultiIndexEquiv (fun _ : Fin n ↦ d)).trans (finCongr (Fin.prod_const n d))
  rw [← transpose_rowKroneckerPow_vecToRow u, Matrix.mul_apply, ← e.sum_comp]
  simp_rw [show ∀ idx : Fin n → Fin d, rowKroneckerPow n (vecToRow x) 0 (e idx) *
      (rowKroneckerPow n (vecToRow u))ᵀ (e idx) 0 = ∏ s : Fin n, u (idx s) * x (idx s) from
    fun idx ↦ by simp only [Matrix.transpose_apply, e, Equiv.trans_apply,
      rowKroneckerPow_apply_lex, vecToRow_apply, ← Finset.prod_mul_distrib, mul_comm]]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (i : Fin d) ↦ u i * x i)]
  simp [PiLp.inner_apply, mul_comm]

/-- Closed-form MGF `M_X(t) = \exp(t' \mu + \frac{1}{2} t' S t)` of `multivariateGaussian μ S`. -/
theorem mvMgf_multivariateGaussian {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (t : EuclideanSpace ℝ (Fin d)) :
    mvMgf (multivariateGaussian μ S) t =
      Real.exp (t.ofLp ⬝ᵥ μ.ofLp + (1 / 2 : ℝ) * (t.ofLp ⬝ᵥ (S *ᵥ t.ofLp))) := by
  let P := multivariateGaussian μ S; let L : StrongDual ℝ (Euc d) := innerSL ℝ t
  have hLaw : HasLaw L (gaussianReal (P[L]) (variance L P).toNNReal) P :=
    { aemeasurable := L.measurable.aemeasurable, map_eq := IsGaussian.map_eq_gaussianReal L }
  have hmean : P[L] = t.ofLp ⬝ᵥ μ.ofLp := by
    rw [IsGaussian.integral_dual L, integral_id_multivariateGaussian]
    exact inner_eq_dotProduct t μ
  have hvar : (variance L P).toNNReal = t.ofLp ⬝ᵥ (S *ᵥ t.ofLp) := by
    rw [Real.coe_toNNReal _ (variance_nonneg _ _)]
    exact (covarianceBilin_multivariateGaussian hS t t).symm.trans
      (covarianceBilin_self (μ := P) IsGaussian.memLp_two_id t) |>.symm
  rw [show mvMgf P t = mgf L P 1 by simpa [L] using mvMgf_smul_eq_mgf P t 1,
    mgf_gaussianReal hLaw 1, hmean, hvar]; congr 1; ring

private lemma mvMomentRow_mul_uniformShuffleMatrix {d n : ℕ} (P : Measure (Euc d))
    (σ : Equiv.Perm (Fin n)) :
    mvMomentRow P n * uniformShuffleMatrix d n σ = mvMomentRow P n := by
  let e := (Matrix.lexMultiIndexEquiv (fun _ : Fin n ↦ d)).trans (finCongr (Fin.prod_const n d))
  have he : ∀ v : Fin n → Fin d, finCongr (Fin.prod_const n d).symm (e v) =
      Matrix.lexMultiIndexEquiv _ v := fun v ↦ by ext; simp [e]
  ext z q; rw [Subsingleton.elim z 0]; obtain ⟨idx, rfl⟩ := e.surjective q
  have hshuf : ∀ u : Fin n → Fin d, uniformShuffleMatrix d n σ (e u) (e idx) =
      if u = fun s ↦ idx (σ.symm s) then 1 else 0 := fun u ↦ by
    rw [uniformShuffleMatrix_def, Matrix.submatrix_apply, shuffleMatrix_eq_kroneckerPermMatrix,
      he u, he idx, Matrix.kroneckerPermMatrix_apply]
    exact if_congr (by rw [← Equiv.eq_symm_apply, Matrix.lexPermEquiv_symm_lexMultiIndexEquiv,
      EmbeddingLike.apply_eq_iff_eq]) rfl rfl
  rw [Matrix.mul_apply, ← e.sum_comp]; simp_rw [hshuf, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq' Finset.univ (fun s ↦ idx (σ.symm s))]
  simp only [Finset.mem_univ, ↓reduceIte, mvMomentRow_apply]; congr 1; funext x
  simp only [e, Equiv.trans_apply, rowKroneckerPow_apply_lex]
  exact Equiv.Perm.prod_comp σ.symm Finset.univ (fun s ↦ vecToRow x 0 (idx s)) (by simp)

/-- Right-invariance of `mvMomentRow P n` under `symmetrizerMatrix d n`. -/
@[simp] theorem mvMomentRow_mul_symmetrizerMatrix {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    mvMomentRow P n * symmetrizerMatrix d n = mvMomentRow P n :=
  (mul_symmetrizerMatrix_eq_self_iff _).mpr (mvMomentRow_mul_uniformShuffleMatrix P)

private lemma integrableExpSet_inner_multivariateGaussian {d : ℕ} (μ : Euc d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (u : Euc d) :
    integrableExpSet (innerSL ℝ u) (multivariateGaussian μ S) = Set.univ := by
  ext s; simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  rw [← mgf_pos_iff, ← mvMgf_smul_eq_mgf _ u s, mvMgf_multivariateGaussian μ hS (s • u)]
  exact Real.exp_pos _

/-- Directional moment identity for `multivariateGaussian μ S` linking contractions of
`mvMomentRow` to directional moments and `n`-th derivatives of `s ↦ M_X(s u)` at `0`. -/
theorem mvMomentRow_mul_colKroneckerPow {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (n : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    (mvMomentRow (multivariateGaussian μ S) n * colKroneckerPow n (vecToCol u)) 0 0 =
      ∫ x, ⟪u, x⟫_ℝ ^ n ∂(multivariateGaussian μ S) ∧
    (mvMomentRow (multivariateGaussian μ S) n * colKroneckerPow n (vecToCol u)) 0 0 =
      iteratedDeriv n (fun s : ℝ ↦ mvMgf (multivariateGaussian μ S) (s • u)) 0 := by
  let P := multivariateGaussian μ S
  let e := (Matrix.lexMultiIndexEquiv (fun _ : Fin n ↦ d)).trans (finCongr (Fin.prod_const n d))
  have hint : ∀ p : Fin (d ^ n), Integrable (fun x ↦ rowKroneckerPow n (vecToRow x) 0 p) P :=
    fun p ↦ by
      obtain ⟨idx, rfl⟩ := e.surjective p
      rw [show (fun x : Euc d ↦ rowKroneckerPow n (vecToRow x) 0 (e idx)) =
        fun x ↦ ∏ s : Fin n, x (idx s) from funext fun x ↦ rowKroneckerPow_apply_lex _ idx 0]
      exact integrable_prod_coord_of_isGaussian P idx
  have hmom : (mvMomentRow P n * colKroneckerPow n (vecToCol u)) 0 0 = ∫ x, ⟪u, x⟫_ℝ ^ n ∂P := by
    rw [Matrix.mul_apply]; simp only [mvMomentRow_apply, ← integral_mul_const]
    rw [← integral_finsetSum Finset.univ fun p _ ↦ (hint p).mul_const _]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      Matrix.mul_apply.symm.trans (rowKroneckerPow_vecToRow_mul_colKroneckerPow_vecToCol x u))
  refine ⟨hmom, hmom.trans ?_⟩
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet (innerSL ℝ u) P) := by
    rw [integrableExpSet_inner_multivariateGaussian μ hS u]; simp
  rw [funext (mvMgf_smul_eq_mgf P u), iteratedDeriv_mgf_zero h0 n]; rfl

private lemma hasSum_mgf_of_integrableExpSet_univ {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : integrableExpSet X P = Set.univ) :
    HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) * ∫ x, X x ^ n ∂P) (mgf X P 1) := by
  have hdiff : Differentiable ℂ (complexMGF X P) := by
    have hs : ({z : ℂ | z.re ∈ interior (integrableExpSet X P)} : Set ℂ) = .univ := by simp [hX]
    exact differentiableOn_univ.mp
      (by simpa only [hs] using differentiableOn_complexMGF (X := X) (μ := P))
  obtain ⟨p, hfp⟩ : ∃ p, HasFPowerSeriesOnBall (complexMGF X P) p 0 ⊤ :=
    ⟨_, hdiff.hasFPowerSeriesOnBall 0 (R := 1) zero_lt_one⟩
  have hsumC := hfp.hasSum (y := (1 : ℂ)) (by simp)
  have hF1 : complexMGF X P (0 + 1) = ((mgf X P 1 : ℝ) : ℂ) := by
    simpa using complexMGF_ofReal (X := X) (μ := P) 1
  have hp_eq : ∀ n : ℕ, p n (fun _ ↦ (1 : ℂ)) =
      (((n.factorial : ℝ)⁻¹ * ∫ x, X x ^ n ∂P : ℝ) : ℂ) := fun n ↦ by
    have hiter := hfp.iteratedFDeriv_eq_sum_of_completeSpace (n := n) (fun _ : Fin n ↦ (1 : ℂ))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul] at hiter
    have hd : iteratedDeriv n (complexMGF X P) 0 = (n.factorial : ℂ) * p n (fun _ ↦ 1) := by
      rw [iteratedDeriv_eq_iteratedFDeriv, hiter]
    have h0 : (0 : ℂ).re ∈ interior (integrableExpSet X P) := by simp [hX]
    rw [iteratedDeriv_complexMGF h0 n, show (∫ x, (X x : ℂ) ^ n * Complex.exp (0 * X x) ∂P) =
      ((∫ x, X x ^ n ∂P : ℝ) : ℂ) by
      simp only [zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_pow]
      exact integral_complex_ofReal] at hd
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    exact mul_left_cancel₀ hfac (by
      rw [← hd, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, ← mul_assoc,
        mul_inv_cancel₀ hfac, one_mul])
  exact Complex.hasSum_ofReal.mp (congrArg₂ HasSum (funext hp_eq) hF1 ▸ hsumC)

/-- Globally convergent Taylor series expansion of the multivariate Gaussian MGF:
`M_X(t) = \sum_{n = 0}^\infty (n!)^{-1} m_n t^{\otimes n}`. -/
theorem hasSum_mvMgf_multivariateGaussian {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (t : EuclideanSpace ℝ (Fin d)) :
    HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) *
        (mvMomentRow (multivariateGaussian μ S) n * colKroneckerPow n (vecToCol t)) 0 0)
      (mvMgf (multivariateGaussian μ S) t) := by
  let P := multivariateGaussian μ S
  have hfn : (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) * ∫ x, (innerSL ℝ t x) ^ n ∂P) = fun n : ℕ ↦
      ((n.factorial : ℝ)⁻¹) * (mvMomentRow P n * colKroneckerPow n (vecToCol t)) 0 0 :=
    funext fun n ↦ by rw [(mvMomentRow_mul_colKroneckerPow μ hS n t).1]; rfl
  exact congrArg₂ HasSum hfn (by simpa using (mvMgf_smul_eq_mgf P t 1).symm) ▸
    hasSum_mgf_of_integrableExpSet_univ (integrableExpSet_inner_multivariateGaussian μ hS t)

/-! ### Quadratic Exponent Derivatives and Smooth Factorization of the Gaussian MGF -/

/-- Quadratic-linear exponent `g(t) = (t' \mu + \frac{1}{2} t' S t)` of the Gaussian MGF. -/
noncomputable def gaussianQuadArg {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 1) :=
  fun t ↦ WithLp.toLp 2 (fun _ ↦ t.ofLp ⬝ᵥ μ.ofLp + (1 / 2 : ℝ) * (t.ofLp ⬝ᵥ (S *ᵥ t.ofLp)))
theorem gaussianQuadArg_def {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) : gaussianQuadArg μ S = fun t ↦
      WithLp.toLp 2 (fun _ ↦ t.ofLp ⬝ᵥ μ.ofLp + (1 / 2 : ℝ) * (t.ofLp ⬝ᵥ (S *ᵥ t.ofLp))) := rfl
@[simp] theorem gaussianQuadArg_apply {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) (t : EuclideanSpace ℝ (Fin d)) (i : Fin 1) :
    gaussianQuadArg μ S t i = t.ofLp ⬝ᵥ μ.ofLp + (1 / 2 : ℝ) * (t.ofLp ⬝ᵥ (S *ᵥ t.ofLp)) := rfl

/-- Scalar exponential map lifted to `EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def expVec : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun y ↦ WithLp.toLp 2 (fun _ ↦ Real.exp (y 0))
theorem expVec_def : expVec = fun y ↦ WithLp.toLp 2 (fun _ ↦ Real.exp (y 0)) := rfl
@[simp] theorem expVec_apply (y : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    expVec y i = Real.exp (y 0) := rfl

/-- Factorization `mvMgfVec (multivariateGaussian μ S) = expVec ∘ gaussianQuadArg μ S`. -/
theorem mvMgfVec_eq_comp {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    mvMgfVec (multivariateGaussian μ S) = expVec ∘ gaussianQuadArg μ S := by
  funext t; ext i; simp [mvMgf_multivariateGaussian μ hS t]

/-- Smoothness (`C^\infty`) of `gaussianQuadArg μ S`. -/
theorem contDiff_gaussianQuadArg {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) : ContDiff ℝ ∞ (gaussianQuadArg μ S) := by
  let pr : Fin d → Euc d →L[ℝ] ℝ := EuclideanSpace.proj
  rw [show gaussianQuadArg μ S = fun t ↦ ((∑ a : Fin d, pr a t * μ a) +
      (1 / 2 : ℝ) * ∑ a : Fin d, pr a t * ∑ b : Fin d, S a b * pr b t) •
        (EuclideanSpace.single 0 1 : Euc 1) by
    funext t; ext i; rw [Subsingleton.elim i 0]
    simp [gaussianQuadArg_apply, dotProduct, Matrix.mulVec, pr]]
  exact ((ContDiff.sum fun a _ ↦ (pr a).contDiff.mul contDiff_const).add
    (contDiff_const.mul (ContDiff.sum fun a _ ↦ (pr a).contDiff.mul
      (ContDiff.sum fun b _ ↦ contDiff_const.mul (pr b).contDiff)))).smul contDiff_const

/-- Smoothness (`C^\infty`) of `expVec`. -/
theorem contDiff_expVec : ContDiff ℝ ∞ expVec := by
  let p0 : Euc 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  rw [show expVec = fun y ↦ Real.exp (p0 y) • (EuclideanSpace.single 0 1 : Euc 1) by
    funext y; ext i; rw [Subsingleton.elim i 0]; simp [p0]]
  exact p0.contDiff.exp.smul contDiff_const

/-- Exact matrix moment-derivative identity for `multivariateGaussian μ S`:
`derivMatrix n (mvMgfVec P) 0 = mvMomentRow P n`. -/
theorem derivMatrix_mvMgfVec_zero_eq_mvMomentRow {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (n : ℕ) :
    derivMatrix n (mvMgfVec (multivariateGaussian μ S)) 0 =
      mvMomentRow (multivariateGaussian μ S) n := by
  let P := multivariateGaussian μ S; let F := mvMgfVec P
  have hF_n : ContDiff ℝ n F := by
    change ContDiff ℝ n (mvMgfVec P); rw [mvMgfVec_eq_comp μ hS]
    exact (contDiff_expVec.comp (contDiff_gaussianQuadArg μ S)).of_le (by simp)
  refine eq_of_isSymmRight_of_forall_colKroneckerPow_eq
    ((mul_symmetrizerMatrix_eq_self_iff _).mpr
      (derivMatrix_mul_uniformShuffleMatrix hF_n.contDiffAt))
    (mvMomentRow_mul_symmetrizerMatrix P n) fun u ↦ ?_
  ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  obtain ⟨hd1, hd2⟩ := kth_order_differential (x := (0 : Euc d)) hF_n.contDiffAt u
  rw [show (derivMatrix n F 0 * colKroneckerPow n (vecToCol u)) 0 0 =
      (iteratedFDeriv ℝ n F 0 (fun _ ↦ u)) 0 by
    simpa only [vecToCol_apply] using congrFun (congrFun (hd1.symm.trans hd2) 0) 0,
    (mvMomentRow_mul_colKroneckerPow μ hS n u).2]
  let π₀ : Euc 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let γ : ℝ →L[ℝ] Euc d := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) u
  rw [show (fun s : ℝ ↦ mvMgf P (s • u)) = π₀ ∘ (F ∘ γ) from funext fun s ↦ by simp [π₀, γ, F],
    iteratedDeriv_eq_iteratedFDeriv,
    π₀.iteratedFDeriv_comp_left (hF_n.comp γ.contDiff).contDiffAt le_rfl,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    γ.iteratedFDeriv_comp_right hF_n 0 le_rfl]; simp [π₀, γ]

/-- Entrywise evaluation of the `k`-th derivative matrix of `expVec`. -/
@[simp] theorem derivMatrix_expVec_apply (k : ℕ) (y : EuclideanSpace ℝ (Fin 1))
    (i : Fin 1) (p : Fin (1 ^ k)) : derivMatrix k expVec y i p = Real.exp (y 0) := by
  induction k generalizing y with
  | zero => rw [Subsingleton.elim i 0, show p = 0 from Fin.ext (by have := p.isLt; omega)]; simp
  | succ k ih =>
    obtain ⟨⟨q, u⟩, rfl⟩ := finProdFinEquiv.surjective p
    rw [derivMatrix_succ, matrixDeriv_finProdFinEquiv,
      show (fun z ↦ derivMatrix k expVec z i q) =
        fun z ↦ Real.exp (EuclideanSpace.proj (0 : Fin 1) z) from funext fun z ↦ ih z q,
      ((EuclideanSpace.proj (0 : Fin 1)).hasFDerivAt.exp).fderiv, Subsingleton.elim u 0]; simp

/-- At `0`, `derivMatrix k expVec 0` equals `(1 : Matrix (Fin 1) (Fin 1) ℝ)` up to `1 ^ k = 1`. -/
theorem derivMatrix_expVec_zero (k : ℕ) :
    (derivMatrix k expVec 0).submatrix id (finCongr (one_pow k).symm) =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp

/-- Left-multiplying any `1^k × c` matrix by `derivMatrix k expVec 0` casts its single row. -/
theorem derivMatrix_expVec_zero_mul {c : ℕ} (k : ℕ) (M : Matrix (Fin (1 ^ k)) (Fin c) ℝ) :
    derivMatrix k expVec 0 * M = M.submatrix (finCongr (one_pow k).symm) id := by
  ext i q; rw [Subsingleton.elim i 0, Matrix.mul_apply, ← (finCongr (one_pow k).symm).sum_comp,
    Fin.sum_univ_one]; simp

private lemma derivMatrix_one_gaussianQuadArg_apply {d : ℕ} (μ : Euc d)
    (S : Matrix (Fin d) (Fin d) ℝ) (t : Euc d) (i : Fin 1) (p : Fin (d ^ 1)) :
    derivMatrix 1 (gaussianQuadArg μ S) t i p = μ (finCongr (pow_one d) p) +
      (1 / 2 : ℝ) * ∑ b : Fin d, (S (finCongr (pow_one d) p) b + S b (finCongr (pow_one d) p)) *
        t b := by
  let pr : Fin d → Euc d →L[ℝ] ℝ := EuclideanSpace.proj
  let z₀ : Fin (d ^ 0) := ⟨0, by simp⟩; let u : Fin d := finCongr (pow_one d) p
  have hp : p = (finProdFinEquiv (m := d ^ 0) (n := d)) (z₀, u) :=
    Fin.ext (by change p.val = u.val + d * 0; simp [u])
  rw [Subsingleton.elim i 0, show finCongr (pow_one d) p = u from rfl,
    hp, derivMatrix_succ, matrixDeriv_finProdFinEquiv]
  have hfun : (fun z ↦ derivMatrix 0 (gaussianQuadArg μ S) z 0 z₀) = fun z ↦
      (∑ a : Fin d, μ a * pr a z) +
        (1 / 2 : ℝ) * ∑ a : Fin d, ∑ b : Fin d, S a b * (pr a z * pr b z) := by
    funext z; change (∑ a : Fin d, z.ofLp a * μ.ofLp a) +
        (1 / 2 : ℝ) * ∑ a : Fin d, z.ofLp a * ∑ b : Fin d, S a b * z.ofLp b = _
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ ↦ mul_comm _ _)
      (congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun a _ ↦ ?_))
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by
      change z.ofLp a * (S a b * z.ofLp b) = S a b * (z.ofLp a * z.ofLp b); ring
  have hd1 : HasFDerivAt (fun z : Euc d ↦ ∑ a : Fin d, μ a * pr a z) (∑ a, μ a • pr a) t :=
    HasFDerivAt.fun_sum fun a _ ↦ ((pr a).hasFDerivAt (x := t)).const_mul (μ a)
  have hd2 : HasFDerivAt (fun z : Euc d ↦ ∑ a, ∑ b, S a b * (pr a z * pr b z))
      (∑ a, ∑ b, S a b • (pr a t • pr b + pr b t • pr a)) t :=
    HasFDerivAt.fun_sum fun a _ ↦ HasFDerivAt.fun_sum fun b _ ↦
      (((pr a).hasFDerivAt (x := t)).fun_mul ((pr b).hasFDerivAt (x := t))).const_mul (S a b)
  rw [hfun, (hd1.fun_add (hd2.const_mul (1 / 2 : ℝ))).fderiv]
  have he_u : ∀ a : Fin d, pr a (EuclideanSpace.single u (1 : ℝ)) = if a = u then 1 else 0 :=
    fun a ↦ by by_cases h : a = u <;> simp [pr, h]
  simp only [add_apply, smul_apply, sum_apply, smul_eq_mul, he_u, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq' Finset.univ u, Finset.mem_univ, ↓reduceIte]; congr 1; congr 1
  trans ((∑ x : Fin d, ∑ b : Fin d, if b = u then S x b * t x else 0) +
      ∑ x : Fin d, ∑ b : Fin d, if x = u then S x b * t b else 0)
  · simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      split_ifs <;> simp [pr, mul_add]
  · have h1 : (∑ x : Fin d, ∑ b : Fin d, if b = u then S x b * t x else 0) =
        ∑ x : Fin d, S x u * t x :=
      Finset.sum_congr rfl fun x _ ↦ by rw [Finset.sum_ite_eq' Finset.univ u]; simp
    have h2 : (∑ x : Fin d, ∑ b : Fin d, if x = u then S x b * t b else 0) =
        ∑ b : Fin d, S u b * t b := (Finset.sum_comm).trans
      (Finset.sum_congr rfl fun b _ ↦ by rw [Finset.sum_ite_eq' Finset.univ u]; simp)
    rw [h1, h2, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b _ ↦ by ring
private lemma derivMatrix_two_gaussianQuadArg_eq {d : ℕ} (μ : Euc d)
    (S : Matrix (Fin d) (Fin d) ℝ) (t : Euc d) :
    derivMatrix 2 (gaussianQuadArg μ S) t =
      ((1 / 2 : ℝ) • vecRow (S + Sᵀ)).submatrix id (finCongr (sq d)) := by
  let pr : Fin d → Euc d →L[ℝ] ℝ := EuclideanSpace.proj
  ext i q; obtain ⟨⟨p₁, v⟩, rfl⟩ := (finProdFinEquiv (m := d ^ 1) (n := d)).surjective q
  let u : Fin d := finCongr (pow_one d) p₁
  have hsq : finCongr (sq d) (finProdFinEquiv (p₁, v)) = finProdFinEquiv (u, v) := Fin.ext rfl
  rw [Subsingleton.elim i 0, show (((1 / 2 : ℝ) • vecRow (S + Sᵀ)).submatrix id (finCongr (sq d)))
      0 (finProdFinEquiv (p₁, v)) = (1 / 2 : ℝ) * (S v u + S u v) by
    change ((1 / 2 : ℝ) • vecRow (S + Sᵀ)) 0 (finCongr (sq d) (finProdFinEquiv (p₁, v))) = _
    rw [hsq, Matrix.smul_apply, vecRow_apply, finProdFinEquiv.symm_apply_apply, smul_eq_mul,
      Matrix.add_apply, Matrix.transpose_apply], derivMatrix_succ, matrixDeriv_finProdFinEquiv]
  have hfun : (fun z ↦ derivMatrix 1 (gaussianQuadArg μ S) z 0 p₁) =
      fun z ↦ μ u + (1 / 2 : ℝ) * ∑ b : Fin d, (S u b + S b u) * pr b z :=
    funext fun z ↦ derivMatrix_one_gaussianQuadArg_apply μ S z 0 p₁
  have hd : HasFDerivAt (fun z : Euc d ↦ μ u + (1 / 2 : ℝ) * ∑ b, (S u b + S b u) * pr b z)
      ((1 / 2 : ℝ) • ∑ b : Fin d, (S u b + S b u) • pr b) t :=
    (((HasFDerivAt.fun_sum fun b _ ↦ ((pr b).hasFDerivAt (x := t)).const_mul
      (S u b + S b u)).const_mul (1 / 2 : ℝ)).const_add (μ u))
  have he_v : ∀ b : Fin d, pr b (EuclideanSpace.single v (1 : ℝ)) = if b = v then 1 else 0 :=
    fun b ↦ by by_cases h : b = v <;> simp [pr, h]
  rw [hfun, hd.fderiv]; simp only [smul_apply, sum_apply, smul_eq_mul, he_v, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq' Finset.univ v, Finset.mem_univ, ↓reduceIte]; ring

/-- First-order derivative matrix `g_t(0) = \mu'` of `gaussianQuadArg μ S` at `0`. -/
theorem derivMatrix_one_gaussianQuadArg_zero {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) :
    derivMatrix 1 (gaussianQuadArg μ S) 0 = (vecToRow μ).submatrix id (finCongr (pow_one d)) := by
  ext i p; rw [derivMatrix_one_gaussianQuadArg_apply]; simp

/-- Second-order derivative matrix `g_{t^2}(0) = \mathrm{vec}(S)'` for symmetric `S`. -/
theorem derivMatrix_two_gaussianQuadArg_zero {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) :
    derivMatrix 2 (gaussianQuadArg μ S) 0 = (vecRow S).submatrix id (finCongr (sq d)) := by
  rw [derivMatrix_two_gaussianQuadArg_eq, hS.eq]; ext i q; simp [Matrix.add_apply]; ring

/-- Vanishing of all derivative matrices of order `j ≥ 3` of `gaussianQuadArg μ S` at `0`. -/
theorem derivMatrix_ge_three_gaussianQuadArg_zero {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) {j : ℕ} (hj : 3 ≤ j) :
    derivMatrix j (gaussianQuadArg μ S) 0 = 0 := by
  suffices ∀ (m : ℕ) (t : Euc d), derivMatrix (m + 3) (gaussianQuadArg μ S) t = 0 by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj; exact this m 0
  intro m; induction m with
  | zero => intro t; rw [derivMatrix_succ, funext (derivMatrix_two_gaussianQuadArg_eq μ S),
      matrixDeriv_const]; rfl
  | succ m ih => intro t; rw [derivMatrix_succ, funext ih, matrixDeriv_const]; rfl

/-! ### Unsymmetrized Bell-Polynomial Moment Reduction and Bivariate Fourth Moments -/

/-- Unsymmetrized `1 × d^n` Gaussian moment row vector summing `\mathbf{B}^g_{n, k}(0)` of
`g = gaussianQuadArg μ S` over `1 ≤ k ≤ n` (with `1` at `n = 0`). -/
noncomputable def unsymmGaussianMomentRow {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) : (n : ℕ) → Matrix (Fin 1) (Fin (d ^ n)) ℝ
  | 0 => (1 : Matrix (Fin 1) (Fin 1) ℝ)
  | n + 1 => ∑ k ∈ Finset.Icc 1 (n + 1),
      (mvPartialBellPoly (gaussianQuadArg μ S) 0 (n + 1) k).submatrix
        (finCongr (one_pow k).symm) id
@[simp] theorem unsymmGaussianMomentRow_zero {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) :
    unsymmGaussianMomentRow μ S 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) := rfl
@[simp] theorem unsymmGaussianMomentRow_succ {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    unsymmGaussianMomentRow μ S (n + 1) = ∑ k ∈ Finset.Icc 1 (n + 1),
      (mvPartialBellPoly (gaussianQuadArg μ S) 0 (n + 1) k).submatrix
        (finCongr (one_pow k).symm) id := rfl

/-- For `1 ≤ n`, `unsymmGaussianMomentRow μ S n` sums `\mathbf{B}^g_{n, k}(0)`. -/
theorem unsymmGaussianMomentRow_of_one_le {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) {n : ℕ} (hn : 1 ≤ n) :
    unsymmGaussianMomentRow μ S n = ∑ k ∈ Finset.Icc 1 n,
      (mvPartialBellPoly (gaussianQuadArg μ S) 0 n k).submatrix
        (finCongr (one_pow k).symm) id := by obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

private lemma mvPartialBellBase_gaussianQuadArg_eq_zero_of_ge_two {d n k : ℕ} (μ : Euc d)
    (S : Matrix (Fin d) (Fin d) ℝ) {idx : Fin (n + 1 - k) → ℕ} (hidx : idx ∈ bellMultiIndices n k)
    {l : Fin (n + 1 - k)} (hl : 2 ≤ l.val) (hpos : 0 < idx l) :
    mvPartialBellBase (gaussianQuadArg μ S) 0 n k idx hidx = 0 := by
  have hmem : l.val + 1 ∈ bellFactorList idx := by
    rw [bellFactorList_def, List.mem_flatten]
    exact ⟨List.replicate (idx l) (l.val + 1), List.mem_ofFn.mpr ⟨l, rfl⟩,
      List.mem_replicate.mpr ⟨by omega, rfl⟩⟩
  obtain ⟨s_nat, hs_lt, hs_eq⟩ := List.mem_iff_getElem.mp hmem
  have hlen : (bellFactorList idx).length = k := by
    rw [length_bellFactorList, (mem_bellMultiIndices.mp hidx).1]
  let s : Fin k := ⟨s_nat, hlen ▸ hs_lt⟩
  have hord : 3 ≤ bellFactorOrder idx hidx s := by
    rw [bellFactorOrder_def]; change 3 ≤ (bellFactorList idx)[s_nat]; omega
  ext r c; rw [mvPartialBellBase_def, Matrix.submatrix_apply]
  obtain ⟨u, hu⟩ := (Matrix.lexMultiIndexEquiv (fun _ : Fin k ↦ 1)).surjective
    (finCongr (Fin.prod_const k 1).symm r)
  let cF : Fin k → ℕ := fun q ↦ d ^ bellFactorOrder idx hidx q
  obtain ⟨v, hv⟩ := (Matrix.lexMultiIndexEquiv cF).surjective
    (finCongr (prod_pow_bellFactorOrder d idx hidx).symm c)
  rw [← hu, ← hv, Matrix.iteratedLexKronecker_apply_lex, Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ s) (by
    rw [derivMatrix_ge_three_gaussianQuadArg_zero μ S hord, Matrix.zero_apply])
private def quadBellIndex (n j : ℕ) : Fin (n + 1 - (n - j)) → ℕ :=
  fun l ↦ if l.val = 0 then n - 2 * j else if l.val = 1 then j else 0
private lemma quadBellIndex_mem {n j : ℕ} (hn : 1 ≤ n) (hj : 2 * j ≤ n) :
    quadBellIndex n j ∈ bellMultiIndices n (n - j) := by
  let e : Fin (j + 1) ≃ Fin (n + 1 - (n - j)) := finCongr (by omega)
  rw [mem_bellMultiIndices, ← e.sum_comp, ← e.sum_comp]
  rcases j with _ | m
  · rw [Fin.sum_univ_one, Fin.sum_univ_one]; simp [e, quadBellIndex]
  · rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Finset.sum_eq_zero fun i _ ↦ by simp [e, quadBellIndex],
      Finset.sum_eq_zero fun i _ ↦ by simp [e, quadBellIndex]]
    simp only [e, finCongr_apply, Fin.val_cast, Fin.val_zero, Fin.val_succ, quadBellIndex,
      ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, add_zero, zero_add, one_mul]
    omega
private lemma eq_quadBellIndex_of_lt_two {n j : ℕ} (hn : 1 ≤ n) (hj : 2 * j ≤ n)
    {idx : Fin (n + 1 - (n - j)) → ℕ} (hidx : idx ∈ bellMultiIndices n (n - j))
    (hz : ∀ l : Fin (n + 1 - (n - j)), 2 ≤ l.val → idx l = 0) : idx = quadBellIndex n j := by
  obtain ⟨hk, hsum⟩ := mem_bellMultiIndices.mp hidx
  let e : Fin (j + 1) ≃ Fin (n + 1 - (n - j)) := finCongr (by omega)
  rw [← e.sum_comp] at hk hsum
  rcases j with _ | m
  · rw [Fin.sum_univ_one] at hk; ext l
    have hl : l = e 0 := Fin.ext (by have := l.isLt; simp [e]; omega)
    rw [hl, hk]; simp [e, quadBellIndex]
  · rw [Fin.sum_univ_succ, Fin.sum_univ_succ,
      Finset.sum_eq_zero fun i _ ↦ hz (e i.succ.succ) (by simp [e]), add_zero] at hk
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ ↦
      mul_eq_zero_of_right _ (hz (e i.succ.succ) (by simp [e])), add_zero] at hsum
    simp only [e, finCongr_apply, Fin.val_cast, Fin.val_zero, Fin.val_succ, zero_add,
      one_mul] at hk hsum
    ext l; by_cases hl0 : l.val = 0
    · rw [show l = e 0 from Fin.ext (by simp [e, hl0]), quadBellIndex]
      simp only [e, finCongr_apply, Fin.val_cast, Fin.val_zero, ↓reduceIte]; omega
    · by_cases hl1 : l.val = 1
      · rw [show l = e (Fin.succ 0) from Fin.ext (by simp [e, hl1]), quadBellIndex]
        simp only [e, finCongr_apply, Fin.val_cast, Fin.val_succ, Fin.val_zero, zero_add,
          show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; omega
      · rw [hz l (by omega), quadBellIndex]; simp only [hl0, hl1, ↓reduceIte]
private lemma mvPartialBellPoly_gaussianQuadArg_eq_zero_of_two_mul_lt {d n k : ℕ} (μ : Euc d)
    (S : Matrix (Fin d) (Fin d) ℝ) (h2k : 2 * k < n) :
    mvPartialBellPoly (gaussianQuadArg μ S) 0 n k = 0 := by
  rw [mvPartialBellPoly_def]; refine Finset.sum_eq_zero fun ⟨idx, hidx⟩ _ ↦ ?_
  by_cases hex : ∃ l : Fin (n + 1 - k), 2 ≤ l.val ∧ 0 < idx l
  · obtain ⟨l, hl, hpos⟩ := hex
    rw [mvPartialBellBase_gaussianQuadArg_eq_zero_of_ge_two μ S hidx hl hpos, smul_zero]
  · push Not at hex; obtain ⟨hk_sum, hn_sum⟩ := mem_bellMultiIndices.mp hidx
    have hle : ∑ l : Fin (n + 1 - k), (l.val + 1) * idx l ≤
        ∑ l : Fin (n + 1 - k), 2 * idx l := Finset.sum_le_sum fun l _ ↦ by
      by_cases hl : 2 ≤ l.val
      · simp [Nat.eq_zero_of_le_zero (hex l hl)]
      · exact Nat.mul_le_mul_right (idx l) (by omega)
    rw [hn_sum, ← Finset.mul_sum, hk_sum] at hle; omega

/-- Reduction of `unsymmGaussianMomentRow μ S n` (`1 ≤ n`) to `\mathbf{B}^g_{n, n - j}(0)`. -/
theorem unsymmGaussianMomentRow_eq_sum_bell_half {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) {n : ℕ} (hn : 1 ≤ n) :
    unsymmGaussianMomentRow μ S n = ∑ j : Fin (n / 2 + 1),
      (mvPartialBellPoly (gaussianQuadArg μ S) 0 n (n - j.val)).submatrix
        (finCongr (one_pow (n - j.val)).symm) id := by
  rw [unsymmGaussianMomentRow_of_one_le μ S hn,
    ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun k ↦ n ≤ 2 * k),
    Finset.sum_eq_zero (s := (Finset.Icc 1 n).filter (fun k ↦ ¬ n ≤ 2 * k)) fun k hk ↦ by
      simp only [Finset.mem_filter, not_le] at hk
      rw [mvPartialBellPoly_gaussianQuadArg_eq_zero_of_two_mul_lt μ S hk.2]; ext; simp,
    add_zero]
  symm; refine Finset.sum_bij (fun (j : Fin (n / 2 + 1)) _ ↦ n - j.val)
    (fun j _ ↦ by simp only [Finset.mem_filter, Finset.mem_Icc]; have := j.isLt; omega)
    (fun j₁ _ j₂ _ _ ↦ by ext; have := j₁.isLt; have := j₂.isLt; omega)
    (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
  simp only [Finset.mem_filter, Finset.mem_Icc] at hk
  exact ⟨⟨n - k, by omega⟩, Finset.mem_univ _, by simp; omega⟩

private lemma bellAlphaCoeff_quadBellIndex {n j : ℕ} (hn : 1 ≤ n) (hj : 2 * j ≤ n) :
    bellAlphaCoeff n (quadBellIndex n j) =
      (n.factorial : ℝ) / (((n - 2 * j).factorial : ℝ) * (j.factorial : ℝ) * (2 : ℝ) ^ j) := by
  let e : Fin (j + 1) ≃ Fin (n + 1 - (n - j)) := finCongr (by omega)
  rw [bellAlphaCoeff_def, ← e.prod_comp]; congr 1
  rcases j with _ | m
  · rw [Fin.prod_univ_one]; simp [e, quadBellIndex]
  · rw [Fin.prod_univ_succ, Fin.prod_univ_succ,
      Finset.prod_eq_one fun i _ ↦ by simp [e, quadBellIndex], mul_one]
    simp [e, quadBellIndex, show (2 : ℕ).factorial = 2 by decide, mul_assoc]
private lemma bellFactorOrder_quadBellIndex {n j : ℕ} (hn : 1 ≤ n) (hj : 2 * j ≤ n)
    (s : Fin (n - j)) : bellFactorOrder (quadBellIndex n j) (quadBellIndex_mem hn hj) s =
      if s.val < n - 2 * j then 1 else 2 := by
  have hfl : bellFactorList (quadBellIndex n j) =
      List.replicate (n - 2 * j) 1 ++ List.replicate j 2 := by
    have hsplit : ∀ (K : ℕ) (g : Fin K → List ℕ), K = j + 1 →
        (∀ l : Fin K, l.val = 0 → g l = List.replicate (n - 2 * j) 1) →
        (∀ l : Fin K, l.val = 1 → g l = List.replicate j 2) →
        (∀ l : Fin K, 2 ≤ l.val → g l = []) →
        (List.ofFn g).flatten = List.replicate (n - 2 * j) 1 ++ List.replicate j 2 := by
      rintro _ g rfl hg0 hg1 hge; rcases j with _ | m
      · rw [List.ofFn_succ, List.ofFn_zero, hg0 0 rfl]; simp
      · rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons, hg0 0 rfl,
          hg1 (Fin.succ 0) rfl, List.flatten_eq_nil_iff.mpr (by
            rintro _ h; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h; exact hge i.succ.succ (by simp)),
          List.append_nil]
    exact hsplit _ _ (by omega) (fun l hl ↦ by simp [quadBellIndex, hl])
      (fun l hl ↦ by simp [quadBellIndex, hl])
      (fun l hl ↦ by simp [quadBellIndex, show l.val ≠ 0 by omega, show l.val ≠ 1 by omega])
  rw [bellFactorOrder_def]
  have hs_lt : s.val < (List.replicate (n - 2 * j) 1 ++ List.replicate j 2).length := by
    simp; omega
  have hget : (bellFactorList (quadBellIndex n j))[s.val]'(by
      rw [length_bellFactorList, (mem_bellMultiIndices.mp (quadBellIndex_mem hn hj)).1]
      exact s.isLt) = (List.replicate (n - 2 * j) 1 ++ List.replicate j 2)[s.val]'hs_lt := by
    congr 1
  rw [hget]; by_cases hlt : s.val < n - 2 * j
  · simp only [hlt, ↓reduceIte]
    rw [List.getElem_append_left (by simpa using hlt), List.getElem_replicate]
  · simp only [hlt, ↓reduceIte]
    rw [List.getElem_append_right (by simpa using Nat.not_lt.mp hlt), List.getElem_replicate]
private lemma lexStride_const {m : ℕ} (d : ℕ) (r : Fin m) :
    Matrix.lexStride (fun _ : Fin m ↦ d) r = d ^ (m - 1 - r.val) := by
  induction m with
  | zero => exact Fin.elim0 r
  | succ m ih =>
    exact Fin.cases (by simp [Matrix.lexStride_zero])
      (fun s ↦ by simp only [Matrix.lexStride_succ, Fin.val_succ, ih s]; congr 1; omega) r
private lemma derivMatrix_congr_order {d r a b : ℕ} (f : Euc d → Euc r) (x : Euc d) (h : a = b) :
    derivMatrix a f x = (derivMatrix b f x).submatrix id (finCongr (by rw [h])) := by subst h; rfl
private lemma mvPartialBellBase_quadBellIndex {d n j : ℕ} (μ : Euc d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) (hn : 1 ≤ n) (hj : 2 * j ≤ n) :
    (mvPartialBellBase (gaussianQuadArg μ S) 0 n (n - j) (quadBellIndex n j)
        (quadBellIndex_mem hn hj)).submatrix (finCongr (one_pow (n - j)).symm) id =
      (flatKronecker (rowKroneckerPow (n - 2 * j) (vecToRow μ))
        (rowKroneckerPow j (vecRow S))).submatrix id
        (finCongr (by rw [← sq, ← pow_mul, ← pow_add]; exact congrArg (d ^ ·) (by omega))) := by
  let a := n - 2 * j; let idx₀ := quadBellIndex n j; let hidx₀ := quadBellIndex_mem hn hj
  let c : Fin (n - j) → ℕ := fun s ↦ d ^ bellFactorOrder idx₀ hidx₀ s
  let eab : Fin (a + j) ≃ Fin (n - j) := finCongr (by omega)
  let ecol :=
    (Matrix.lexMultiIndexEquiv c).trans (finCongr (prod_pow_bellFactorOrder d idx₀ hidx₀))
  have hord₁ : ∀ i : Fin a, bellFactorOrder idx₀ hidx₀ (eab (Fin.castAdd j i)) = 1 := fun i ↦ by
    rw [bellFactorOrder_quadBellIndex hn hj]; simp [eab, a, i.isLt]
  have hord₂ : ∀ r : Fin j, bellFactorOrder idx₀ hidx₀ (eab (Fin.natAdd a r)) = 2 := fun r ↦ by
    rw [bellFactorOrder_quadBellIndex hn hj]; simp [eab, a]
  have hc₁ : ∀ i : Fin a, c (eab (Fin.castAdd j i)) = d := fun i ↦ by simp [c, hord₁ i]
  have hc₂ : ∀ r : Fin j, c (eab (Fin.natAdd a r)) = d * d := fun r ↦ by simp [c, hord₂ r, sq]
  ext z q; rw [Subsingleton.elim z 0]; obtain ⟨u, rfl⟩ := ecol.surjective q
  let u₁ : Fin a → Fin d := fun i ↦ finCongr (hc₁ i) (u (eab (Fin.castAdd j i)))
  let u₂ : Fin j → Fin (d * d) := fun r ↦ finCongr (hc₂ r) (u (eab (Fin.natAdd a r)))
  let p₁ : Fin (d ^ a) := finCongr (Fin.prod_const a d) (Matrix.lexMultiIndexEquiv _ u₁)
  let p₂ : Fin ((d * d) ^ j) :=
    finCongr (Fin.prod_const j (d * d)) (Matrix.lexMultiIndexEquiv _ u₂)
  rw [Matrix.submatrix_apply, id_eq, mvPartialBellBase_def, Matrix.submatrix_apply,
    show finCongr (Fin.prod_const (n - j) 1).symm (finCongr (one_pow (n - j)).symm 0) =
      Matrix.lexMultiIndexEquiv (fun _ : Fin (n - j) ↦ 1) (fun _ ↦ 0) by
      ext; simp [Matrix.lexMultiIndexEquiv_val],
    show finCongr (prod_pow_bellFactorOrder d idx₀ hidx₀).symm (ecol u) =
      Matrix.lexMultiIndexEquiv c u by ext; simp [ecol],
    Matrix.iteratedLexKronecker_apply_lex, ← eab.prod_comp, Fin.prod_univ_add]
  have hp₁ : (∏ i : Fin a, derivMatrix (bellFactorOrder idx₀ hidx₀ (eab (Fin.castAdd j i)))
      (gaussianQuadArg μ S) 0 0 (u (eab (Fin.castAdd j i)))) =
      rowKroneckerPow a (vecToRow μ) 0 p₁ := by
    rw [rowKroneckerPow_apply_lex]; exact Finset.prod_congr rfl fun i _ ↦ by
      rw [derivMatrix_congr_order _ 0 (hord₁ i), derivMatrix_one_gaussianQuadArg_zero μ S]
      simp [u₁]
  have hp₂ : (∏ r : Fin j, derivMatrix (bellFactorOrder idx₀ hidx₀ (eab (Fin.natAdd a r)))
      (gaussianQuadArg μ S) 0 0 (u (eab (Fin.natAdd a r)))) =
      rowKroneckerPow j (vecRow S) 0 p₂ := by
    rw [rowKroneckerPow_apply_lex]; exact Finset.prod_congr rfl fun r _ ↦ by
      rw [derivMatrix_congr_order _ 0 (hord₂ r), derivMatrix_two_gaussianQuadArg_zero μ hS]
      simp [u₂]
  have hs₁ : ∀ i : Fin a,
      Matrix.lexStride c (eab (Fin.castAdd j i)) = d ^ (a - 1 - i.val) * (d * d) ^ j := fun i ↦ by
    rw [Matrix.lexStride_def, Finset.prod_filter, ← eab.prod_comp, Fin.prod_univ_add]
    congr 1
    · rw [← lexStride_const d i, Matrix.lexStride_def, Finset.prod_filter]
      exact Finset.prod_congr rfl fun i' _ ↦ by
        rw [hc₁ i']; exact if_congr (by rw [Fin.lt_def, Fin.lt_def]; simp [eab]) rfl rfl
    · simp_rw [show ∀ r' : Fin j, (if eab (Fin.castAdd j i) < eab (Fin.natAdd a r')
        then c (eab (Fin.natAdd a r')) else 1) = d * d from fun r' ↦ by
        have hlt : eab (Fin.castAdd j i) < eab (Fin.natAdd a r') :=
          Fin.lt_def.mpr (lt_of_lt_of_le i.isLt (Nat.le_add_right a _))
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, hc₂ r']]
      simp
  have hs₂ : ∀ r : Fin j,
      Matrix.lexStride c (eab (Fin.natAdd a r)) = (d * d) ^ (j - 1 - r.val) := fun r ↦ by
    rw [Matrix.lexStride_def, Finset.prod_filter, ← eab.prod_comp, Fin.prod_univ_add,
      Finset.prod_eq_one fun i' _ ↦ ite_eq_right_iff.mpr fun hlt ↦
        absurd (Fin.lt_def.mp hlt) (not_lt.mpr (le_trans i'.isLt.le (Nat.le_add_right a _))),
      one_mul, ← lexStride_const (d * d) r, Matrix.lexStride_def, Finset.prod_filter]
    exact Finset.prod_congr rfl fun r' _ ↦ by
      rw [hc₂ r']; exact if_congr (by rw [Fin.lt_def, Fin.lt_def]; simp [eab]) rfl rfl
  rw [hp₁, hp₂, Matrix.submatrix_apply, id_eq]
  have hcol : finCongr (by rw [← sq, ← pow_mul, ← pow_add]; exact congrArg (d ^ ·) (by omega))
      (ecol u) = finProdFinEquiv (p₁, p₂) := by
    ext; simp only [ecol, Equiv.trans_apply, p₁, p₂, u₁, u₂, finCongr_apply, Fin.val_cast,
      finProdFinEquiv_apply_val, Matrix.lexMultiIndexEquiv_val, ← eab.sum_comp, Fin.sum_univ_add,
      hs₁, hs₂, lexStride_const]
    rw [mul_comm ((d * d) ^ j), Finset.sum_mul, add_comm]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  change rowKroneckerPow a (vecToRow μ) 0 p₁ * rowKroneckerPow j (vecRow S) 0 p₂ =
    flatKronecker (rowKroneckerPow a (vecToRow μ)) (rowKroneckerPow j (vecRow S))
      (finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))) _
  rw [hcol, flatKronecker_finProdFinEquiv]

/-- Explicit Kronecker-product expansion of `unsymmGaussianMomentRow μ S n` for `1 ≤ n` and
symmetric `S`. -/
theorem unsymmGaussianMomentRow_eq_sum_half {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) {n : ℕ} (hn : 1 ≤ n) :
    unsymmGaussianMomentRow μ S n = ∑ j : Fin (n / 2 + 1),
      ((n.factorial : ℝ) /
          (((n - 2 * j.val).factorial : ℝ) * (j.val.factorial : ℝ) * (2 : ℝ) ^ j.val)) •
        (flatKronecker (rowKroneckerPow (n - 2 * j.val) (vecToRow μ))
          (rowKroneckerPow j.val (vecRow S))).submatrix id
          (finCongr (by
            rw [← sq, ← pow_mul, ← pow_add]
            exact congrArg (d ^ ·) (by have := j.isLt; omega))) := by
  rw [unsymmGaussianMomentRow_eq_sum_bell_half μ S hn]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj2 : 2 * j.val ≤ n := by have := j.isLt; omega
  have hsub : (mvPartialBellPoly (gaussianQuadArg μ S) 0 n (n - j.val)).submatrix
      (finCongr (one_pow (n - j.val)).symm) id = ∑ x ∈ (bellMultiIndices n (n - j.val)).attach,
        bellAlphaCoeff n x.1 • (mvPartialBellBase (gaussianQuadArg μ S) 0 n (n - j.val) x.1
          x.2).submatrix (finCongr (one_pow (n - j.val)).symm) id := by
    rw [mvPartialBellPoly_def]; ext; simp [Matrix.sum_apply]
  rw [hsub, Finset.sum_eq_single ⟨quadBellIndex n j.val, quadBellIndex_mem hn hj2⟩]
  · rw [bellAlphaCoeff_quadBellIndex hn hj2, mvPartialBellBase_quadBellIndex μ hS hn hj2]
  · intro ⟨idx, hidx⟩ _ hne
    obtain ⟨l, hl, hpos⟩ : ∃ l : Fin (n + 1 - (n - j.val)), 2 ≤ l.val ∧ 0 < idx l := by
      by_contra hno; push Not at hno
      exact hne (Subtype.ext (eq_quadBellIndex_of_lt_two hn hj2 hidx
        fun l hl ↦ Nat.eq_zero_of_le_zero (hno l hl)))
    rw [mvPartialBellBase_gaussianQuadArg_eq_zero_of_ge_two μ S hidx hl hpos]; ext; simp
  · exact fun h ↦ absurd (Finset.mem_attach _ _) h

private lemma rowKroneckerPow_zero_apply {d : ℕ} (D : Matrix (Fin 1) (Fin d) ℝ)
    (z : Fin 1) (p : Fin (d ^ 0)) : rowKroneckerPow 0 D z p = 1 := by
  have hp : p = finCongr (Fin.prod_const 0 d) (Matrix.lexMultiIndexEquiv _ Fin.elim0) :=
    Fin.ext (by simp [Nat.lt_one_iff.mp (lt_of_lt_of_eq p.isLt (pow_zero d))])
  rw [hp, rowKroneckerPow_apply_lex]; simp
private lemma flatKronecker_rowKroneckerPow_zero {d c : ℕ} (D : Matrix (Fin 1) (Fin d) ℝ)
    (B : Matrix (Fin 1) (Fin c) ℝ) (c₀ : Fin (d ^ 0 * c)) :
    flatKronecker (rowKroneckerPow 0 D) B 0 c₀ =
      B 0 (finCongr (by rw [pow_zero, one_mul]) c₀) := by
  let z₀ : Fin (d ^ 0) := ⟨0, by simp⟩; let q : Fin c := finCongr (by rw [pow_zero, one_mul]) c₀
  have hc₀ : c₀ = (finProdFinEquiv (m := d ^ 0) (n := c)) (z₀, q) :=
    Fin.ext (Nat.add_zero c₀.val).symm
  have hz : (0 : Fin (1 * 1)) = finProdFinEquiv ((0 : Fin 1), (0 : Fin 1)) := by ext; simp
  change flatKronecker (rowKroneckerPow 0 D) B 0 c₀ = B 0 q; conv_lhs => rw [hc₀, hz]
  rw [flatKronecker_finProdFinEquiv, rowKroneckerPow_zero_apply, one_mul]
private lemma rowKroneckerPow_zero_matrix_of_pos {d k : ℕ} (hk : 1 ≤ k) :
    rowKroneckerPow k (0 : Matrix (Fin 1) (Fin d) ℝ) = 0 := by
  ext z p; obtain ⟨idx, hp⟩ := (Matrix.lexMultiIndexEquiv (fun _ : Fin k ↦ d)).surjective
    (finCongr (Fin.prod_const k d).symm p)
  rw [show p = finCongr (Fin.prod_const k d) (Matrix.lexMultiIndexEquiv _ idx) by
    ext; simpa using (congrArg Fin.val hp).symm, rowKroneckerPow_apply_lex, Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hk⟩) (Matrix.zero_apply _ _)

/-- Centered (`\mu = 0`) even-order Gaussian moment formula:
`m_n = \frac{n!}{(n / 2)! \, 2^{n / 2}} (\mathrm{vec}(S)')^{\otimes (n / 2)}`. -/
theorem unsymmGaussianMomentRow_zero_mean_even {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) {n : ℕ} (hn : Even n) :
    unsymmGaussianMomentRow (0 : EuclideanSpace ℝ (Fin d)) S n =
      ((n.factorial : ℝ) / (((n / 2).factorial : ℝ) * (2 : ℝ) ^ (n / 2))) •
        (rowKroneckerPow (n / 2) (vecRow S)).submatrix id
          (finCongr (by rw [← sq, ← pow_mul, Nat.two_mul_div_two_of_even hn])) := by
  by_cases hn0 : n = 0
  · subst hn0; ext i j; rw [Subsingleton.elim i 0, show j = ⟨0, by simp⟩ from
      Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq j.isLt (pow_zero d)))]
    have hc1 : ((Nat.factorial 0 : ℝ) / (((0 / 2).factorial : ℝ) * (2 : ℝ) ^ (0 / 2))) = 1 := by
      norm_num
    exact ((congrArg₂ (· * ·) hc1 (rowKroneckerPow_zero_apply (vecRow S) 0
      (finCongr (by rw [← sq, ← pow_mul, Nat.two_mul_div_two_of_even hn]) ⟨0, by simp⟩))).trans
      (mul_one 1)).symm
  · rw [unsymmGaussianMomentRow_eq_sum_half 0 hS (Nat.pos_of_ne_zero hn0),
      Finset.sum_eq_single ⟨n / 2, Nat.lt_succ_self _⟩]
    · have hsub : n - 2 * (n / 2) = 0 := by rw [Nat.two_mul_div_two_of_even hn, Nat.sub_self]
      congr 1
      · simp [hsub]
      · ext z c; rw [show z = 0 from Fin.ext (by have := z.isLt; omega)]
        simp only [Matrix.submatrix_apply, id_eq]
        have hzp : ∀ (m : ℕ) (hm : m = 0) (c₀ : Fin (d ^ m * (d * d) ^ (n / 2))),
            flatKronecker (rowKroneckerPow m (vecToRow (0 : Euc d)))
              (rowKroneckerPow (n / 2) (vecRow S)) 0 c₀ = rowKroneckerPow (n / 2) (vecRow S) 0
              (finCongr (by subst hm; rw [pow_zero, one_mul]) c₀) := by
          rintro _ rfl c₀; exact flatKronecker_rowKroneckerPow_zero _ _ c₀
        rw [hzp _ hsub]; exact congrArg (rowKroneckerPow (n / 2) (vecRow S) 0) (by ext; simp)
    · intro j _ hj_ne
      have hj_lt := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (Fin.val_ne_of_ne hj_ne)
      have hpos : 1 ≤ n - 2 * j.val := by have := Nat.two_mul_div_two_of_even hn; omega
      rw [show vecToRow (0 : Euc d) = 0 by ext; simp, rowKroneckerPow_zero_matrix_of_pos hpos]
      ext z c; simp [flatKronecker_apply]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Bivariate (`d = 2`) centered fourth-order unsymmetrized Gaussian moment row vector:
`m_4 = 3 \, (\mathrm{vec}(S)')^{\otimes 2}`. -/
theorem unsymmGaussianMomentRow_two_four {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.IsSymm) :
    unsymmGaussianMomentRow (0 : EuclideanSpace ℝ (Fin 2)) S 4 =
      (3 : ℝ) • rowKroneckerPow 2 (vecRow S) := by
  rw [unsymmGaussianMomentRow_zero_mean_even hS (by decide : Even 4)]
  exact congrArg₂ (· • ·) (by norm_num [Nat.factorial]) rfl

end Papers.arxiv_2312_10491
