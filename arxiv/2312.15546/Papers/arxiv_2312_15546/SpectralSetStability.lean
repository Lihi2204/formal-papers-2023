module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eitan Tadmor, "Runge-Kutta methods are
   stable", arXiv:2312.15546v1, https://arxiv.org/abs/2312.15546. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CrouzeixPalencia.SpectralSet
public import PaperLib.Analysis.Matrix.SpectralSet
public import Papers.arxiv_2312_15546.Defs
public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Basic

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.Normal

/-!
# Spectral-Set Stability of Runge--Kutta Methods and Appendix A

Formalizes Section 4, Section 4.1, and Appendix A of `arXiv:2312.15546v1` (*Runge-Kutta methods
are stable*, Eitan Tadmor, 2023) under standard Lean axioms:

- Weighted $K$-spectral sets (`IsWeightedPolySpectralSet`), weighted polynomial/rational
  Crouzeix--Palencia bounds (`\label{eq:Cr}`), Theorem 4.2 (`stable_rk_schemes`), and
  normal-matrix numerical range (`numericalRange_eq_convexHull_spectrum_of_isStarNormal`).
- Theorem 4.4 (`stable_rk_methods_of_leftSemiDisc`, `stable_rk_methods_of_iic`), Kreiss--Scherer
  semi-disc inscription (`exists_leftSemiDisc_subset_absStabilityRegion_of_iic`), and the
  semi-bounded exponential growth bound (`norm_rkIterate_le_exp_of_semiBounded`).
- Section 4.1 norm CFL (`stable_rk_methods_of_norm_cfl`), Friedland--Tadmor optimality
  (`numericalRadius_le_of_unitarilyInvariant_of_spectrallyDominant` and weighted counterpart),
  repaired Kreiss--Scherer order-$r$ IIC (`imaginaryIntervalCondition_of_exact_strict_ineq`,
  `exact_nonpos_of_imaginaryIntervalCondition`) + counterexamples to literal Eqs. (4.8a)--(4.8b),
  and explicit semi-discs for `rkPoly3` ($\sqrt{3}$) and `rkPoly4` ($2.61$).
- Appendix A Ransford--Schwenninger $(1 + \sqrt{2})$-spectral-set lemma
  (`ransford_schwenninger_spectralSet_bound`, `\label{eq:RS}`).

## Main declarations

- `Papers.«arxiv-2312.15546».IsWeightedPolySpectralSet`,
  `weightedOpNorm_aeval_le_crouzeixPalencia`, `weightedOpNorm_aeval_mul_inv_le_crouzeixPalencia`,
  `stable_rk_schemes`, `numericalRange_eq_convexHull_spectrum_of_isStarNormal`.
- `Papers.«arxiv-2312.15546».weightedNumericalRange_subset_leftSemiDisc`,
  `exists_leftSemiDisc_subset_absStabilityRegion_of_iic`, `stable_rk_methods_of_leftSemiDisc`,
  `stable_rk_methods_of_iic`, `norm_rkIterate_le_exp_of_semiBounded`.
- `Papers.«arxiv-2312.15546».stable_rk_methods_of_norm_cfl`,
  `numericalRadius_le_of_unitarilyInvariant_of_spectrallyDominant`,
  `weightedNumericalRadius_le_of_weightedUnitaryInvariant_of_spectrallyDominant`,
  `kreissSchererIICCoeff`, `imaginaryIntervalCondition_of_exact_strict_ineq`,
  `exact_nonpos_of_imaginaryIntervalCondition`, `literal_iic_missing_factorial_counterexample`,
  `literal_iic_non_strict_counterexample`, `leftSemiDisc_sqrt_three_subset_rkPoly3`,
  `leftSemiDisc_rk4_subset_rkPoly4`, `ransford_schwenninger_spectralSet_bound`.

## Source correspondence

- `Tadmor_RK_is_stable_2023-12-24_.tex`, lines 833--970 (Section 4, Section 4.1) and
  1369--1408 (Appendix A).

## Formalization notes

In Equations (4.8a)--(4.8b) (`\label{eq:RK-IIC}`, `\label{eq:interval-condition}`), the paper omits
the $(k!)^{-1}$ normalization factor relating $a_k$ to the Kreiss--Scherer normalization and uses
strict inequality `$< 0$` for necessity. We prove both the repaired exact theorem (`\le 0`
necessary, `$< 0$` sufficient with $(r+1)!$ and $(r+2)!$ factors) and counterexamples to the
literal text.
-/

public section

noncomputable section

open Matrix Set
open scoped MatrixOrder Matrix.Norms.L2Operator InnerProductSpace ComplexOrder Pointwise
  Polynomial Interval

namespace Papers.arxiv_2312_15546

/-! ### Weighted Crouzeix--Palencia Bounds and Theorem 4.2 -/

section WeightedCrouzeixPalencia

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- $H$-weighted polynomial $K$-spectral-set predicate (`\label{eq:spectral-set}`):
for every $p \in \mathbb{C}[X]$, $\|p(A)\|_H \le K \sup_{z \in \Omega} |p(z)|$. -/
def IsWeightedPolySpectralSet (H A : Matrix n n ℂ) (Ω : Set ℂ) (K : ℝ) : Prop :=
  0 < K ∧ ∀ p : ℂ[X],
    weightedOpNorm H (Polynomial.aeval A p) ≤ K * Complex.uniformNormOn (fun z ↦ p.eval z) Ω

theorem isWeightedPolySpectralSet_def (H A : Matrix n n ℂ) (Ω : Set ℂ) (K : ℝ) :
    IsWeightedPolySpectralSet H A Ω K = (0 < K ∧ ∀ p : ℂ[X],
      weightedOpNorm H (Polynomial.aeval A p) ≤ K * Complex.uniformNormOn (fun z ↦ p.eval z) Ω) :=
  by rfl

@[simp, grind =]
theorem isWeightedPolySpectralSet_iff (H A : Matrix n n ℂ) (Ω : Set ℂ) (K : ℝ) :
    IsWeightedPolySpectralSet H A Ω K ↔ 0 < K ∧ ∀ p : ℂ[X],
      weightedOpNorm H (Polynomial.aeval A p) ≤ K * Complex.uniformNormOn (fun z ↦ p.eval z) Ω :=
  by rfl

private lemma toEuclideanCLM_numericalRange (B : Matrix n n ℂ) :
    (toEuclideanCLM (n := n) (𝕜 := ℂ) B).numericalRange = B.numericalRange := by
  ext z; simp [ContinuousLinearMap.mem_numericalRange_iff, Matrix.mem_numericalRange_iff]

private lemma toEuclideanCLM_aeval (B : Matrix n n ℂ) (p : ℂ[X]) :
    toEuclideanCLM (n := n) (𝕜 := ℂ) (Polynomial.aeval B p) =
      Polynomial.aeval (toEuclideanCLM (n := n) (𝕜 := ℂ) B) p :=
  (Polynomial.aeval_algHom_apply (toEuclideanCLM (n := n) (𝕜 := ℂ)).toAlgEquiv.toAlgHom B p).symm

private lemma cfcSqrt_invs {H : Matrix n n ℂ} (hH : H.PosDef) :
    IsUnit (CFC.sqrt H) ∧ CFC.sqrt H * (CFC.sqrt H)⁻¹ = 1 ∧ (CFC.sqrt H)⁻¹ * CFC.sqrt H = 1 :=
  let hU := hH.isStrictlyPositive.isUnit_cfcSqrt H
  let hD := (Matrix.isUnit_iff_isUnit_det _).mp hU
  ⟨hU, Matrix.mul_nonsing_inv _ hD, Matrix.nonsing_inv_mul _ hD⟩

private lemma conj_inv_eq {S T : Matrix n n ℂ} (hTS : T * S = 1) (X : Matrix n n ℂ) :
    T * (S * X * T) * S = X := by
  rw [Matrix.mul_assoc S X T, ← Matrix.mul_assoc T S (X * T), hTS, Matrix.one_mul,
    Matrix.mul_assoc X T S, hTS, Matrix.mul_one]

private lemma conj_mul_eq {S T : Matrix n n ℂ} (hTS : T * S = 1) (X Y : Matrix n n ℂ) :
    S * (X * Y) * T = (S * X * T) * (S * Y * T) := by
  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc T S, hTS, Matrix.one_mul]

/-- Weighted Crouzeix--Palencia polynomial bound (`\label{eq:Cr}`), complex-coefficient form. -/
theorem weightedOpNorm_aeval_complex_le_crouzeixPalencia {H : Matrix n n ℂ} (hH : H.PosDef)
    (A : Matrix n n ℂ) (p : ℂ[X]) :
    weightedOpNorm H (Polynomial.aeval A p) ≤ (1 + Real.sqrt 2) *
      Complex.uniformNormOn (fun z ↦ p.eval z) (weightedNumericalRange H A) := by
  rcases isEmpty_or_nonempty n with _ | ⟨⟨i⟩⟩
  · have hz : sqrtConj H (Polynomial.aeval A p) = 0 := Subsingleton.elim _ _
    rw [weightedOpNorm_eq_sqrtConj hH, hz, norm_zero]
    exact mul_nonneg (by positivity) (Complex.uniformNormOn_nonneg _ _)
  · have : Nontrivial (EuclideanSpace ℂ n) :=
      ⟨⟨EuclideanSpace.single i 1, 0, fun h ↦ by simpa using congrArg (fun v ↦ v i) h⟩⟩
    let B := sqrtConj H A
    rw [weightedOpNorm_eq_sqrtConj hH, sqrtConj_aeval_complex hH, ← l2_opNorm_toEuclideanCLM,
      toEuclideanCLM_aeval, weightedNumericalRange_eq_sqrtConj hH,
      ← toEuclideanCLM_numericalRange B]
    exact (toEuclideanCLM (n := n) (𝕜 := ℂ) B).norm_aeval_le_crouzeixPalencia p

/-- $W_H(A)$ is a $(1 + \sqrt{2})$-spectral set for $A$ with respect to the $H$-weighted norm. -/
theorem isWeightedPolySpectralSet_crouzeixPalencia {H : Matrix n n ℂ} (hH : H.PosDef)
    (A : Matrix n n ℂ) :
    IsWeightedPolySpectralSet H A (weightedNumericalRange H A) (1 + Real.sqrt 2) :=
  ⟨by positivity, fun p ↦ weightedOpNorm_aeval_complex_le_crouzeixPalencia hH A p⟩

/-- Weighted Crouzeix--Palencia polynomial bound (`\label{eq:Cr}`), real-coefficient form. -/
theorem weightedOpNorm_aeval_le_crouzeixPalencia {H : Matrix n n ℂ} (hH : H.PosDef)
    (A : Matrix n n ℂ) (P : ℝ[X]) :
    weightedOpNorm H (Polynomial.aeval A P) ≤ (1 + Real.sqrt 2) *
      Complex.uniformNormOn (fun z ↦ Polynomial.aeval z P) (weightedNumericalRange H A) := by
  have h1 : Polynomial.aeval A P = Polynomial.aeval A (P.map (algebraMap ℝ ℂ)) :=
    Polynomial.aeval_eq_aeval_map (by ext r; simp [Algebra.algebraMap_eq_smul_one]) P A
  have h2 : (fun z : ℂ ↦ Polynomial.aeval z P) = (fun z ↦ (P.map (algebraMap ℝ ℂ)).eval z) := by
    ext z; simp [Polynomial.aeval_def]
  rw [h1, h2]; exact weightedOpNorm_aeval_complex_le_crouzeixPalencia hH A _

/-- Rational / implicit Runge--Kutta weighted Crouzeix--Palencia bound (Section 4 remark):
if $q$ has no zeros on $W_H(A)$, then $q(A)$ is invertible and $\|p(A) q(A)^{-1}\|_H \le
(1 + \sqrt{2}) \sup_{z \in W_H(A)} |p(z)/q(z)|$. -/
theorem weightedOpNorm_aeval_mul_inv_le_crouzeixPalencia {H : Matrix n n ℂ} (hH : H.PosDef)
    (A : Matrix n n ℂ) (p q : ℂ[X]) (hq : ∀ z ∈ weightedNumericalRange H A, q.eval z ≠ 0) :
    IsUnit (Polynomial.aeval A q) ∧
      weightedOpNorm H (Polynomial.aeval A p * (Polynomial.aeval A q)⁻¹) ≤
        (1 + Real.sqrt 2) * Complex.uniformNormOn (fun z ↦ p.eval z / q.eval z)
          (weightedNumericalRange H A) := by
  let E := toEuclideanCLM (n := n) (𝕜 := ℂ)
  let B := sqrtConj H A; let T := E B
  have hcl : closure T.numericalRange = weightedNumericalRange H A := by
    rw [toEuclideanCLM_numericalRange, ← weightedNumericalRange_eq_sqrtConj hH]
    exact (weightedNumericalRange_eq_sqrtConj hH A ▸
      (Matrix.isCompact_numericalRange B).isClosed).closure_eq
  obtain ⟨uq, huq_val, hbound⟩ :=
    T.norm_aeval_mul_inv_le_crouzeixPalencia p q fun z hz ↦ hq z (hcl ▸ hz)
  have huq_mem :
      (uq : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) = E (Polynomial.aeval B q) := by
    dsimp only [T] at huq_val; rw [huq_val, toEuclideanCLM_aeval]
  let B_inv : Matrix n n ℂ := E.symm (↑uq⁻¹ : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)
  have hB_lr : Polynomial.aeval B q * B_inv = 1 ∧ B_inv * Polynomial.aeval B q = 1 := by
    constructor <;>
    · apply E.injective; rw [map_mul, map_one]; change E _ * E _ = 1; dsimp only [B_inv]
      rw [E.apply_symm_apply, ← huq_mem]; simp
  have hunit_B : IsUnit (Polynomial.aeval B q) :=
    ⟨⟨Polynomial.aeval B q, B_inv, hB_lr.1, hB_lr.2⟩, rfl⟩
  let S := CFC.sqrt H; obtain ⟨_, hS1, hS2⟩ := cfcSqrt_invs hH
  let invA : Matrix n n ℂ := S⁻¹ * B_inv * S
  have hAB : S * Polynomial.aeval A q * S⁻¹ = Polynomial.aeval B q := by
    rw [← sqrtConj_apply, sqrtConj_aeval_complex hH]
  have hSinvA : S * invA * S⁻¹ = B_inv := conj_inv_eq hS1 B_inv
  have hA_lr : Polynomial.aeval A q * invA = 1 ∧ invA * Polynomial.aeval A q = 1 := by
    constructor
    · rw [← conj_inv_eq hS2 (Polynomial.aeval A q * invA), conj_mul_eq hS2, hAB, hSinvA,
        hB_lr.1, Matrix.mul_one, hS2]
    · rw [← conj_inv_eq hS2 (invA * Polynomial.aeval A q), conj_mul_eq hS2, hAB, hSinvA,
        hB_lr.2, Matrix.mul_one, hS2]
  have hunit_A : IsUnit (Polynomial.aeval A q) :=
    ⟨⟨Polynomial.aeval A q, invA, hA_lr.1, hA_lr.2⟩, rfl⟩
  refine ⟨hunit_A, ?_⟩
  have hinvA : (Polynomial.aeval A q)⁻¹ = invA := by
    rw [← Matrix.one_mul invA, ← Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hunit_A),
      Matrix.mul_assoc, hA_lr.1, Matrix.mul_one]
  have hinvB : (Polynomial.aeval B q)⁻¹ = B_inv := by
    rw [← Matrix.one_mul B_inv, ← Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hunit_B),
      Matrix.mul_assoc, hB_lr.1, Matrix.mul_one]
  have hinv_conj : sqrtConj H (Polynomial.aeval A p * (Polynomial.aeval A q)⁻¹) =
      Polynomial.aeval B p * (Polynomial.aeval B q)⁻¹ := by
    rw [sqrtConj_mul hH, sqrtConj_aeval_complex hH, hinvA, hinvB,
      show sqrtConj H invA = B_inv by rw [sqrtConj_apply]; exact hSinvA]
  have hclm_inv : E (Polynomial.aeval B q)⁻¹ =
      (↑uq⁻¹ : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) := by
    rw [hinvB]; exact E.apply_symm_apply _
  rw [weightedOpNorm_eq_sqrtConj hH, hinv_conj, ← l2_opNorm_toEuclideanCLM]
  change ‖E (Polynomial.aeval B p * (Polynomial.aeval B q)⁻¹)‖ ≤ _
  rw [map_mul]; dsimp only [E] at hclm_inv ⊢
  rw [toEuclideanCLM_aeval, hclm_inv]; simpa [hcl] using hbound

/-- **Theorem 4.2** (`\label{thm:stable-RK-schemes}`, operator-norm step):
if $\Delta t W_H(L) \subseteq \mathscr{A}_P$, then $\|P(\Delta t L)^m\|_H \le 1 + \sqrt{2}$
for all $m \in \mathbb{N}$. -/
theorem weightedOpNorm_rkStep_pow_le_of_subset {H : Matrix n n ℂ} (hH : H.PosDef) (P : ℝ[X])
    {Δt : ℝ} {L : Matrix n n ℂ}
    (hsub : ((Δt : ℂ) • ·) '' weightedNumericalRange H L ⊆ absStabilityRegion P) (m : ℕ) :
    weightedOpNorm H ((rkStep P Δt L) ^ m) ≤ 1 + Real.sqrt 2 := by
  rw [rkStep_apply, ← map_pow]
  have huni : Complex.uniformNormOn (fun z ↦ Polynomial.aeval z (P ^ m))
      (weightedNumericalRange H (Δt • L)) ≤ 1 := by
    refine Complex.uniformNormOn_le_of_forall_le zero_le_one fun z hz ↦ ?_
    rw [weightedNumericalRange_real_smul] at hz; rcases hz with ⟨w, hw, rfl⟩
    change ‖Polynomial.aeval ((Δt : ℂ) • w) (P ^ m)‖ ≤ 1; rw [map_pow, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (mem_absStabilityRegion_iff.mp (hsub ⟨w, hw, rfl⟩))
  exact (weightedOpNorm_aeval_le_crouzeixPalencia hH (Δt • L) (P ^ m)).trans
    (by simpa using mul_le_mul_of_nonneg_left huni (by positivity))

/-- **Theorem 4.2** (`\label{thm:stable-RK-schemes}`, `\label{eq:s-stage-stability}`):
if $0 < K_H^{-1} I \le H \le K_H I$ and $\Delta t W_H(L) \subseteq \mathscr{A}_P$, then every
trajectory $u_m = P(\Delta t L)^m u_0$ satisfies
$|u_m|_{\ell^2} \le (1+\sqrt{2}) K_H |u_0|_{\ell^2}$. -/
theorem stable_rk_schemes {H : Matrix n n ℂ} {K_H : ℝ} (hH : H.PosDef) (hK : 0 < K_H)
    (hlo : (K_H⁻¹ : ℝ) • (1 : Matrix n n ℂ) ≤ H) (hhi : H ≤ (K_H : ℝ) • (1 : Matrix n n ℂ))
    (P : ℝ[X]) {Δt : ℝ} {L : Matrix n n ℂ}
    (hsub : ((Δt : ℂ) • ·) '' weightedNumericalRange H L ⊆ absStabilityRegion P)
    (u₀ : EuclideanSpace ℂ n) (m : ℕ) :
    ‖rkIterate P Δt L u₀ m‖ ≤ (1 + Real.sqrt 2) * K_H * ‖u₀‖ := by
  have hop : ‖(rkStep P Δt L) ^ m‖ ≤ (1 + Real.sqrt 2) * K_H :=
    (l2_opNorm_le_mul_weightedOpNorm hH hK hlo hhi _).trans
      ((mul_le_mul_of_nonneg_left
        (weightedOpNorm_rkStep_pow_le_of_subset hH P hsub m) hK.le).trans (by rw [mul_comm]))
  exact (norm_rkIterate_le P Δt L u₀ m).trans (mul_le_mul_of_nonneg_right hop (norm_nonneg u₀))

/-- Normal-matrix observation (Section 4, p. 11): for any star-normal complex matrix $A$,
$W(A) = \mathrm{conv}(\sigma(A))$. -/
theorem numericalRange_eq_convexHull_spectrum_of_isStarNormal (A : Matrix n n ℂ)
    [IsStarNormal A] :
    A.numericalRange = convexHull ℝ (spectrum ℂ A) := by
  refine le_antisymm ?_ ((Matrix.convex_numericalRange A).convexHull_subset_iff.mpr
    A.spectrum_subset_numericalRange)
  obtain ⟨U, hU, d, hdiag⟩ := Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal A
  have hUU : star U * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hUs : IsUnit (star U) :=
    (isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hUU)
  have hU' : IsUnit U := (isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse hUU)
  have hd_spec : ∀ i : n, d i ∈ spectrum ℂ A := fun i ↦ by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]; intro hu
    have hconj : star U * (d i • (1 : Matrix n n ℂ) - A) * U =
        d i • (1 : Matrix n n ℂ) - diagonal d := by
      rw [mul_sub, sub_mul, ← hdiag, mul_smul_comm, smul_mul_assoc, mul_one, hUU]
    have h0 : (d i • (1 : Matrix n n ℂ) - diagonal d) *ᵥ Pi.single i (1 : ℂ) = 0 := by
      ext j; by_cases hj : j = i <;> simp [hj]
    simpa using congrFun (Matrix.eq_zero_of_mulVec_eq_zero
      ((Matrix.isUnit_iff_isUnit_det _).mp (hconj ▸ (hUs.mul hu).mul hU')).ne_zero h0) i
  intro z hz
  have hz_diag : z ∈ (diagonal d).numericalRange := by
    rwa [← hdiag, star_eq_conjTranspose, Matrix.numericalRange_conjTranspose_mul_mul_unitary hU]
  rcases Matrix.mem_numericalRange_iff.mp hz_diag with ⟨x, hx1, rfl⟩
  have hinner : ⟪x, (diagonal d).toEuclideanLin x⟫_ℂ = ∑ i : n, (‖x i‖ ^ 2 : ℝ) • d i := by
    simp only [PiLp.inner_apply, toEuclideanLin, toLpLin_apply, mulVec_diagonal,
      RCLike.inner_apply, Complex.real_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsq : starRingEnd ℂ (x i) * x i = ((‖x i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']; norm_cast
    have hmul : d i * x i * starRingEnd ℂ (x i) = (starRingEnd ℂ (x i) * x i) * d i := by ring
    rw [hmul, hsq]
  have hsum1 : ∑ i : n, ‖x i‖ ^ 2 = 1 := by
    have h2 := congrArg (· ^ 2) hx1; rw [EuclideanSpace.norm_sq_eq, one_pow] at h2; simpa using h2
  rw [hinner]; exact (convex_convexHull ℝ (spectrum ℂ A)).sum_mem (fun _ _ ↦ sq_nonneg _)
    hsum1 fun i _ ↦ subset_convexHull ℝ _ (hd_spec i)

end WeightedCrouzeixPalencia

/-! ### Theorem 4.4, Kreiss--Scherer Semi-Disc Inscription, and Semi-Bounded Operators -/

section SemiDiscStability

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Weighted negativity $L^* H + H L \le 0$ and $\Delta t\, r_H(L) \le C_s$ place
$\Delta t W_H(L)$ inside the left semi-disc $B_{C_s}^-$. -/
theorem weightedNumericalRange_subset_leftSemiDisc {H : Matrix n n ℂ} (hH : H.PosDef)
    {L : Matrix n n ℂ} (hneg : Lᴴ * H + H * L ≤ 0) {Δt C_s : ℝ} (hΔt : 0 ≤ Δt)
    (hcfl : Δt * weightedNumericalRadius H L ≤ C_s) :
    ((Δt : ℂ) • ·) '' weightedNumericalRange H L ⊆ leftSemiDisc C_s := by
  rintro _ ⟨z, hz, rfl⟩; rw [mem_leftSemiDisc_iff]
  have hre : z.re ≤ 0 := (weightedNegative_iff_re_weightedNumericalRange_nonpos hH L).mp hneg z hz
  have hz_norm : ‖z‖ ≤ weightedNumericalRadius H L := by
    rw [weightedNumericalRadius_eq_sqrtConj hH]; rw [weightedNumericalRange_eq_sqrtConj hH] at hz
    exact Matrix.norm_le_numericalRadius_of_mem hz
  refine ⟨by change ((Δt : ℂ) * z).re ≤ 0; simpa [Complex.re_ofReal_mul] using
      mul_nonpos_of_nonneg_of_nonpos hΔt hre, ?_⟩
  change ‖(Δt : ℂ) * z‖ ≤ C_s
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΔt]
  exact (mul_le_mul_of_nonneg_left hz_norm hΔt).trans hcfl

private lemma complex_normSq_sub_on_vertical (P : ℝ[X]) (x y : ℝ) :
    let Pc := P.map (algebraMap ℝ ℂ)
    let Q := ∑ k ∈ Finset.range (Pc.natDegree + 1),
      Pc.coeff k * ∑ j ∈ Finset.range k,
        ((x : ℂ) + Complex.I * y) ^ j * (Complex.I * y) ^ (k - 1 - j)
    Complex.normSq (Pc.eval ((x : ℂ) + Complex.I * y)) -
        Complex.normSq (Pc.eval (Complex.I * y)) =
      x * (2 * (Q * star (Pc.eval (Complex.I * y))).re + x * Complex.normSq Q) := by
  intro Pc Q
  have hdiff : Pc.eval ((x : ℂ) + Complex.I * y) - Pc.eval (Complex.I * y) = (x : ℂ) * Q := by
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h := geom_sum₂_mul ((x : ℂ) + Complex.I * y) (Complex.I * y) k
    rw [show ((x : ℂ) + Complex.I * y) - (Complex.I * y) = (x : ℂ) by ring] at h
    calc Pc.coeff k * ((x : ℂ) + Complex.I * y) ^ k - Pc.coeff k * (Complex.I * y) ^ k
        = Pc.coeff k * (((x : ℂ) + Complex.I * y) ^ k - (Complex.I * y) ^ k) := by ring
      _ = (x : ℂ) * (Pc.coeff k * ∑ j ∈ Finset.range k,
            ((x : ℂ) + Complex.I * y) ^ j * (Complex.I * y) ^ (k - 1 - j)) := by rw [← h]; ring
  set A := Pc.eval ((x : ℂ) + Complex.I * y); set B := Pc.eval (Complex.I * y)
  have hA : A = B + (x : ℂ) * Q := by linear_combination hdiff
  rw [hA, Complex.normSq_add]
  have hre : (B * (starRingEnd ℂ) ((x : ℂ) * Q)).re = x * (Q * star B).re := by
    have h1 : B * (starRingEnd ℂ) ((x : ℂ) * Q) = (star (Q * star B)) * (x : ℂ) := by
      simp only [map_mul, Complex.conj_ofReal, Complex.star_def, starRingEnd_self_apply]; ring
    rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
      Complex.conj_re]; ring
  rw [hre, Complex.normSq_mul, Complex.normSq_ofReal]; ring

/-- **Kreiss--Scherer Semi-Disc Inscription Theorem** (`\cite[Theorem 3.2]{KS1992}`, Eq. (4.6)):
if $P \in \mathbb{R}[X]$ satisfies $P(0) = 1$, $P'(0) = 1$, and the Imaginary Interval Condition
on $[-i R, i R]$, then there exists $0 < C_s \le R$ such that
$B_{C_s}^- \subseteq \mathscr{A}_P$. -/
theorem exists_leftSemiDisc_subset_absStabilityRegion_of_iic {P : ℝ[X]} {R : ℝ}
    (h0 : P.eval 0 = 1) (h1 : P.derivative.eval 0 = 1)
    (hiic : ImaginaryIntervalConditionAt P R) :
    ∃ C_s : ℝ, 0 < C_s ∧ C_s ≤ R ∧ leftSemiDisc C_s ⊆ absStabilityRegion P := by
  let Pc := P.map (algebraMap ℝ ℂ)
  let Q : ℝ → ℝ → ℂ := fun x y ↦ ∑ k ∈ Finset.range (Pc.natDegree + 1),
    Pc.coeff k * ∑ j ∈ Finset.range k,
      ((x : ℂ) + Complex.I * y) ^ j * (Complex.I * y) ^ (k - 1 - j)
  let H : ℂ → ℝ := fun z ↦
    2 * (Q z.re z.im * star (Pc.eval (Complex.I * z.im))).re + z.re * Complex.normSq (Q z.re z.im)
  have hQ_cont : Continuous fun z : ℂ ↦ Q z.re z.im :=
    continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_finsetSum _ fun j _ ↦
      (((Complex.continuous_ofReal.comp Complex.continuous_re).add
        (continuous_const.mul (Complex.continuous_ofReal.comp Complex.continuous_im))).pow j).mul
        ((continuous_const.mul (Complex.continuous_ofReal.comp Complex.continuous_im)).pow _))
  have hH_cont : Continuous H :=
    (continuous_const.mul (Complex.continuous_re.comp (hQ_cont.mul (continuous_star.comp
      (Pc.continuous.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp Complex.continuous_im))))))).add
      ((Complex.continuous_re.comp continuous_id).mul (Complex.continuous_normSq.comp hQ_cont))
  have hQ0 : Q 0 0 = 1 := by
    have hc1 : Pc.coeff 1 = 1 := by
      have hd : P.coeff 1 = 1 := by
        simpa [Polynomial.coeff_zero_eq_eval_zero, h1] using (P.coeff_derivative 0).symm
      simpa [Pc] using congrArg (algebraMap ℝ ℂ) hd
    have hd_pos : 1 ≤ Pc.natDegree := by
      by_contra hlt; rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)] at hc1
      exact zero_ne_one hc1
    dsimp only [Q]; rw [Finset.sum_eq_single 1]
    · simp [hc1]
    · intro k _ hk1; rcases k with _ | k
      · simp
      · have hk0 : k ≠ 0 := by omega
        have hsum0 : ∑ j ∈ Finset.range (k + 1), (0 : ℂ) ^ j * (0 : ℂ) ^ (k + 1 - 1 - j) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by by_cases hj0 : j = 0 <;> simp [hj0, hk0]
        simp only [Complex.ofReal_zero, mul_zero, add_zero]; rw [hsum0, mul_zero]
    · intro habs; exact False.elim (habs (Finset.mem_range.mpr (by omega)))
  have hP0 : Pc.eval 0 = 1 := by
    change (P.map (algebraMap ℝ ℂ)).eval 0 = 1; rw [Polynomial.eval_zero_map, h0, map_one]
  have hH0 : H 0 = 2 := by simp [H, hQ0, hP0]
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (hH_cont.continuousAt.eventually
      (by rw [hH0]; exact Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)))
  rw [imaginaryIntervalConditionAt_iff] at hiic
  refine ⟨min R δ, lt_min hiic.1 hδ_pos, min_le_left _ _, fun z hz ↦ ?_⟩
  rw [mem_leftSemiDisc_iff] at hz
  rw [mem_absStabilityRegion_iff, ← Polynomial.aeval_map_algebraMap ℂ]
  have hHz_gt : 1 < H z :=
    hδ_ball (by rw [Metric.mem_closedBall, dist_zero_right]; exact hz.2.trans (min_le_right _ _))
  have hPi_le : Complex.normSq (Pc.eval (Complex.I * (z.im : ℂ))) ≤ 1 := by
    have hn : ‖Pc.eval (Complex.I * (z.im : ℂ))‖ ≤ 1 := by
      simpa [Pc, Polynomial.aeval_def, Polynomial.eval_map] using hiic.2 z.im
        (abs_le.mp ((Complex.abs_im_le_norm z).trans (hz.2.trans (min_le_left _ _))))
    rw [Complex.normSq_eq_norm_sq]; exact pow_le_one₀ (norm_nonneg _) hn
  have hdiff := complex_normSq_sub_on_vertical P z.re z.im
  have hz_eq : (z.re : ℂ) + Complex.I * z.im = z := by
    rw [mul_comm Complex.I (z.im : ℂ), Complex.re_add_im]
  have hre_mul : z.re * H z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hz.1 (by linarith)
  have hns_le : Complex.normSq (Pc.eval z) ≤ 1 := by
    dsimp only [Pc, H, Q] at hdiff hHz_gt hre_mul ⊢; rw [← hz_eq]; linarith
  have hns_norm : ‖Polynomial.aeval z Pc‖ ^ 2 ≤ 1 := by
    simpa [Polynomial.aeval_def, Complex.normSq_eq_norm_sq] using hns_le
  nlinarith [norm_nonneg (Polynomial.aeval z Pc)]

/-- **Theorem 4.4** (`\label{thm:stable-RK-methods}`, `\label{eq:s-stage-stability-method}`,
given an explicit semi-disc radius $C_s$): if $B_{C_s}^- \subseteq \mathscr{A}_P$,
$L^* H + H L \le 0$, and $\Delta t\, r_H(L) \le C_s$, then
$|u_m|_{\ell^2} \le (1 + \sqrt{2}) K_H |u_0|_{\ell^2}$. -/
theorem stable_rk_methods_of_leftSemiDisc {H : Matrix n n ℂ} {K_H : ℝ} (hH : H.PosDef)
    (hK : 0 < K_H) (hlo : (K_H⁻¹ : ℝ) • (1 : Matrix n n ℂ) ≤ H)
    (hhi : H ≤ (K_H : ℝ) • (1 : Matrix n n ℂ)) (P : ℝ[X]) {C_s : ℝ}
    (hsub : leftSemiDisc C_s ⊆ absStabilityRegion P) {L : Matrix n n ℂ}
    (hneg : Lᴴ * H + H * L ≤ 0) {Δt : ℝ} (hΔt : 0 ≤ Δt)
    (hcfl : Δt * weightedNumericalRadius H L ≤ C_s) (u₀ : EuclideanSpace ℂ n) (m : ℕ) :
    ‖rkIterate P Δt L u₀ m‖ ≤ (1 + Real.sqrt 2) * K_H * ‖u₀‖ :=
  stable_rk_schemes hH hK hlo hhi P
    ((weightedNumericalRange_subset_leftSemiDisc hH hneg hΔt hcfl).trans hsub) u₀ m

/-- **Theorem 4.4** (`\label{thm:stable-RK-methods}`, existential form from the Imaginary Interval
Condition): given $P(0) = P'(0) = 1$ and `ImaginaryIntervalConditionAt P R`, there exists
$0 < C_s \le R$ securing weighted RK stability for all $H$-negative matrices $L$ under
$\Delta t\, r_H(L) \le C_s$. -/
theorem stable_rk_methods_of_iic {P : ℝ[X]} {R : ℝ} (h0 : P.eval 0 = 1)
    (h1 : P.derivative.eval 0 = 1) (hiic : ImaginaryIntervalConditionAt P R) :
    ∃ C_s : ℝ, 0 < C_s ∧ C_s ≤ R ∧
      ∀ {m_dim : Type*} [Fintype m_dim] [DecidableEq m_dim]
        {H : Matrix m_dim m_dim ℂ} {K_H : ℝ},
        H.PosDef → 0 < K_H → (K_H⁻¹ : ℝ) • (1 : Matrix m_dim m_dim ℂ) ≤ H →
        H ≤ (K_H : ℝ) • (1 : Matrix m_dim m_dim ℂ) →
        ∀ {L : Matrix m_dim m_dim ℂ}, Lᴴ * H + H * L ≤ 0 →
        ∀ {Δt : ℝ}, 0 ≤ Δt → Δt * weightedNumericalRadius H L ≤ C_s →
        ∀ (u₀ : EuclideanSpace ℂ m_dim) (m : ℕ),
          ‖rkIterate P Δt L u₀ m‖ ≤ (1 + Real.sqrt 2) * K_H * ‖u₀‖ := by
  obtain ⟨C_s, hCs_pos, hCs_le, hsub⟩ :=
    exists_leftSemiDisc_subset_absStabilityRegion_of_iic h0 h1 hiic
  exact ⟨C_s, hCs_pos, hCs_le, fun hH hK hlo hhi _ hneg _ hΔt hcfl u₀ m ↦
    stable_rk_methods_of_leftSemiDisc hH hK hlo hhi P hsub hneg hΔt hcfl u₀ m⟩

private lemma poly_lip_bound (P : ℝ[X]) (z₀ h : ℂ) {R₀ : ℝ}
    (hz₀ : ‖z₀‖ ≤ R₀) (hz₁ : ‖z₀ + h‖ ≤ R₀) (hR₀ : 0 ≤ R₀) :
    ‖Polynomial.aeval (z₀ + h) P - Polynomial.aeval z₀ P‖ ≤
      ‖h‖ * ∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k| * k * R₀ ^ (k - 1) := by
  let Pc := P.map (algebraMap ℝ ℂ)
  have hev : Polynomial.aeval (z₀ + h) P - Polynomial.aeval z₀ P =
      Pc.eval (z₀ + h) - Pc.eval z₀ := by simp [Pc, Polynomial.aeval_def, Polynomial.eval_map]
  rw [hev, Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∑ k ∈ Finset.range (Pc.natDegree + 1),
      ‖Pc.coeff k * (z₀ + h) ^ k - Pc.coeff k * z₀ ^ k‖ ≤
      ∑ k ∈ Finset.range (Pc.natDegree + 1), ‖h‖ * (|P.coeff k| * k * R₀ ^ (k - 1)) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hcn : ‖Pc.coeff k‖ = |P.coeff k| := by simp [Pc, Complex.norm_real]
    rw [← mul_sub, norm_mul, hcn]
    have hpow : ‖(z₀ + h) ^ k - z₀ ^ k‖ ≤ ‖h‖ * ((k : ℝ) * R₀ ^ (k - 1)) := by
      have hgeom := geom_sum₂_mul (z₀ + h) z₀ k
      rw [show (z₀ + h) - z₀ = h by ring, mul_comm _ h] at hgeom
      rw [← hgeom, norm_mul]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg h)
      refine (norm_sum_le _ _).trans
        ((Finset.sum_le_sum (g := fun _ ↦ R₀ ^ (k - 1)) fun j hj ↦ ?_).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul]))
      have hj_lt : j < k := Finset.mem_range.mp hj
      rw [norm_mul, norm_pow, norm_pow]
      exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz₁ j)
        (pow_le_pow_left₀ (norm_nonneg _) hz₀ _) (by positivity) (by positivity)).trans_eq
        (by rw [← pow_add, show j + (k - 1 - j) = k - 1 by omega])
    exact (mul_le_mul_of_nonneg_left hpow (abs_nonneg _)).trans_eq (by ring)
  have hsub : ∑ k ∈ Finset.range (Pc.natDegree + 1), ‖h‖ * (|P.coeff k| * k * R₀ ^ (k - 1)) ≤
      ∑ k ∈ Finset.range (P.natDegree + 1), ‖h‖ * (|P.coeff k| * k * R₀ ^ (k - 1)) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.add_le_add_right
        (Polynomial.natDegree_map_le (p := P) (f := algebraMap ℝ ℂ)) 1))
      (fun _ _ _ ↦ by positivity)
  exact hterm.trans (hsub.trans_eq (Finset.mul_sum _ _ _).symm)

/-- Exponential stability bound for semi-bounded operators (`Lᴴ * H + H * L ≤ (2 * η : ℝ) • H`):
proves both the exact shifted $H$-weighted stability bound and the finite-time exponential
$\ell^2$ growth bound with constant $(1 + \sqrt{2}) K_H e^{K \eta (m \Delta t)}$. -/
theorem norm_rkIterate_le_exp_of_semiBounded {H : Matrix n n ℂ} {K_H η : ℝ} (hH : H.PosDef)
    (hK : 0 < K_H) (hlo : (K_H⁻¹ : ℝ) • (1 : Matrix n n ℂ) ≤ H)
    (hhi : H ≤ (K_H : ℝ) • (1 : Matrix n n ℂ)) (hη : 0 ≤ η) (P : ℝ[X]) {C_s : ℝ}
    (hCs : 0 ≤ C_s) (hsub : leftSemiDisc C_s ⊆ absStabilityRegion P) {L : Matrix n n ℂ}
    (hsemi : Lᴴ * H + H * L ≤ (2 * η : ℝ) • H) {Δt : ℝ} (hΔt : 0 ≤ Δt)
    (hcfl : Δt * weightedNumericalRadius H (L - (η : ℂ) • 1) ≤ C_s) :
    let K_lip : ℝ := ∑ k ∈ Finset.range (P.natDegree + 1),
      |P.coeff k| * k * (C_s + Δt * η) ^ (k - 1)
    (∀ m : ℕ, weightedOpNorm H ((rkStep P Δt (L - (η : ℂ) • 1)) ^ m) ≤ 1 + Real.sqrt 2) ∧
      (∀ (u₀ : EuclideanSpace ℂ n) (m : ℕ),
        ‖rkIterate P Δt L u₀ m‖ ≤
          (1 + Real.sqrt 2) * K_H * Real.exp (K_lip * η * (m * Δt)) * ‖u₀‖) := by
  intro K_lip; let L₀ : Matrix n n ℂ := L - (η : ℂ) • 1
  have hneg₀ : L₀ᴴ * H + H * L₀ ≤ 0 := by
    have heq : L₀ᴴ * H + H * L₀ = Lᴴ * H + H * L - (2 * η : ℝ) • H := by
      have hreal : ((2 * η : ℝ) : ℂ) • H = (2 * η : ℝ) • H := by ext i j; simp [Complex.real_smul]
      rw [show L₀ᴴ = Lᴴ - (η : ℂ) • 1 by
          simp [L₀, conjTranspose_sub, conjTranspose_smul, conjTranspose_one],
        sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one, ← hreal]
      ext i j; simp; ring
    rw [heq, sub_nonpos]; exact hsemi
  refine ⟨fun m ↦ weightedOpNorm_rkStep_pow_le_of_subset hH P
      ((weightedNumericalRange_subset_leftSemiDisc hH hneg₀ hΔt hcfl).trans hsub) m, ?_⟩
  intro u₀ m
  have huni : Complex.uniformNormOn (fun z ↦ Polynomial.aeval z (P ^ m))
      (weightedNumericalRange H (Δt • L)) ≤ Real.exp (K_lip * η * (m * Δt)) := by
    refine Complex.uniformNormOn_le_of_forall_le (Real.exp_pos _).le fun z hz ↦ ?_
    rw [weightedNumericalRange_real_smul] at hz; rcases hz with ⟨w, hw, rfl⟩
    let w₀ : ℂ := w - (η : ℂ)
    have hw₀ : w₀ ∈ weightedNumericalRange H L₀ := by
      rw [mem_weightedNumericalRange_iff] at hw ⊢; rcases hw with ⟨x, hx1, rfl⟩
      refine ⟨x, hx1, ?_⟩
      have hx_in : weightedInner H x x = 1 := by
        rw [weightedInner_self_eq_sq (Matrix.nonneg_iff_posSemidef.mpr hH.posSemidef), hx1,
          one_pow, Complex.ofReal_one]
      have hL₀ : L₀.toEuclideanLin x = L.toEuclideanLin x - (η : ℂ) • x := by
        simp only [L₀, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
        congr 1; ext i; simp [toEuclideanLin]
      rw [hL₀, weightedInner_apply, map_sub, inner_sub_right, ← weightedInner_apply,
        ← weightedInner_apply, weightedInner_smul_right, hx_in, mul_one]
    have hz₀_mem : (Δt : ℂ) • w₀ ∈ leftSemiDisc C_s :=
      weightedNumericalRange_subset_leftSemiDisc hH hneg₀ hΔt hcfl ⟨w₀, hw₀, rfl⟩
    have hz₀_norm : ‖(Δt : ℂ) • w₀‖ ≤ C_s := (mem_leftSemiDisc_iff.mp hz₀_mem).2
    have hnorm_h : ‖((Δt * η : ℝ) : ℂ)‖ = Δt * η := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hΔt hη)]
    have hlip := poly_lip_bound P ((Δt : ℂ) • w₀) ((Δt * η : ℝ) : ℂ)
      (hz₀_norm.trans (le_add_of_nonneg_right (mul_nonneg hΔt hη)))
      ((norm_add_le _ _).trans (add_le_add hz₀_norm hnorm_h.le))
      (add_nonneg hCs (mul_nonneg hΔt hη))
    have hPz : ‖Polynomial.aeval ((Δt : ℂ) • w) P‖ ≤ 1 + K_lip * (Δt * η) := by
      rw [show (Δt : ℂ) • w = (Δt : ℂ) • w₀ + ((Δt * η : ℝ) : ℂ) by simp [w₀, smul_eq_mul]; ring]
      exact (norm_le_norm_add_norm_sub' _ _).trans
        ((add_le_add (mem_absStabilityRegion_iff.mp (hsub hz₀_mem)) hlip).trans_eq
          (by rw [hnorm_h]; ring))
    have hexp1 : 1 + K_lip * (Δt * η) ≤ Real.exp (K_lip * (Δt * η)) :=
      add_comm (K_lip * (Δt * η)) 1 ▸ Real.add_one_le_exp _
    rw [map_pow, norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hPz.trans hexp1) m).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; ring)
  have hop_w : weightedOpNorm H ((rkStep P Δt L) ^ m) ≤
      (1 + Real.sqrt 2) * Real.exp (K_lip * η * (m * Δt)) := by
    rw [rkStep_apply, ← map_pow]
    exact (weightedOpNorm_aeval_le_crouzeixPalencia hH (Δt • L) (P ^ m)).trans
      (mul_le_mul_of_nonneg_left huni (by positivity))
  have hop : ‖(rkStep P Δt L) ^ m‖ ≤
      (1 + Real.sqrt 2) * K_H * Real.exp (K_lip * η * (m * Δt)) :=
    (l2_opNorm_le_mul_weightedOpNorm hH hK hlo hhi _).trans
      ((mul_le_mul_of_nonneg_left hop_w hK.le).trans_eq (by ring))
  exact (norm_rkIterate_le P Δt L u₀ m).trans (mul_le_mul_of_nonneg_right hop (norm_nonneg u₀))

end SemiDiscStability

/-! ### Section 4.1: Norm CFL, Friedland--Tadmor Optimality, Kreiss--Scherer IIC, and RK3/RK4 -/

section NormCFLAndOptimality

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Norm-based CFL condition** (Section 4.1): $\Delta t \|L\| \le C_s / K_H$ implies
$\Delta t\, r_H(L) \le C_s$, and hence RK stability by Theorem 4.4. -/
theorem stable_rk_methods_of_norm_cfl {H : Matrix n n ℂ} {K_H : ℝ} (hH : H.PosDef)
    (hK : 0 < K_H) (hlo : (K_H⁻¹ : ℝ) • (1 : Matrix n n ℂ) ≤ H)
    (hhi : H ≤ (K_H : ℝ) • (1 : Matrix n n ℂ)) (P : ℝ[X]) {C_s : ℝ}
    (hsub : leftSemiDisc C_s ⊆ absStabilityRegion P) {L : Matrix n n ℂ}
    (hneg : Lᴴ * H + H * L ≤ 0) {Δt : ℝ} (hΔt : 0 ≤ Δt)
    (hcfl : Δt * ‖L‖ ≤ C_s / K_H) (u₀ : EuclideanSpace ℂ n) (m : ℕ) :
    ‖rkIterate P Δt L u₀ m‖ ≤ (1 + Real.sqrt 2) * K_H * ‖u₀‖ := by
  have hr : Δt * weightedNumericalRadius H L ≤ C_s :=
    (mul_le_mul_of_nonneg_left ((weightedNumericalRadius_le_weightedOpNorm hH L).trans
      (weightedOpNorm_le_mul_l2_opNorm hH hK hlo hhi L)) hΔt).trans
      ((by ring : Δt * (K_H * ‖L‖) = K_H * (Δt * ‖L‖)).le.trans
        ((mul_le_mul_of_nonneg_left hcfl hK.le).trans_eq (mul_div_cancel₀ C_s hK.ne')))
  exact stable_rk_methods_of_leftSemiDisc hH hK hlo hhi P hsub hneg hΔt hr u₀ m

private lemma exists_unitary_conj_diag_eq {A : Matrix n n ℂ} {i₀ : n} {x : EuclideanSpace ℂ n}
    (hx : ‖x‖ = 1) :
    ∃ U ∈ unitaryGroup n ℂ, (Uᴴ * A * U) i₀ i₀ = ⟪x, A.toEuclideanLin x⟫_ℂ := by
  have hv : Orthonormal ℂ (({i₀} : Set n).domRestrict fun _ ↦ x) := by
    rw [orthonormal_iff_ite]; rintro ⟨a, ha⟩ ⟨b, hb⟩
    have heq : (⟨a, ha⟩ : ({i₀} : Set n)) = ⟨b, hb⟩ := by ext; exact ha.symm ▸ hb.symm ▸ rfl
    simp [Set.domRestrict_apply, heq, hx]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  obtain ⟨U, hU, hdiag⟩ := Matrix.exists_mem_unitaryGroup_mul_mul_star_apply_self_eq_inner A b
  refine ⟨Uᴴ, Unitary.star_mem hU, ?_⟩
  rw [conjTranspose_conjTranspose, ← star_eq_conjTranspose, hdiag i₀,
    hb i₀ (Set.mem_singleton i₀)]

/-- **Friedland--Tadmor optimality theorem** (`\cite{FT1984}`, Section 4.1):
any unitarily invariant, spectrally dominant seminorm $\nu$ on $M_n(\mathbb{C})$ dominates the
Euclidean numerical radius: $r(A) \le \nu(A)$ for all $A \in M_n(\mathbb{C})$. -/
theorem numericalRadius_le_of_unitarilyInvariant_of_spectrallyDominant
    (ν : Matrix n n ℂ → ℝ)
    (hadd : ∀ A B, ν (A + B) ≤ ν A + ν B)
    (hsmul : ∀ (c : ℝ) A, 0 ≤ c → ν (c • A) = c * ν A)
    (hneg_nu : ∀ A, ν (-A) = ν A)
    (hunit : ∀ U ∈ unitaryGroup n ℂ, ∀ A, ν (U * A * Uᴴ) = ν A)
    (hspec : ∀ A : Matrix n n ℂ, ∀ μ ∈ spectrum ℂ A, ‖μ‖ ≤ ν A)
    (A : Matrix n n ℂ) :
    A.numericalRadius ≤ ν A := by
  have hν_nn : ∀ M : Matrix n n ℂ, 0 ≤ ν M := fun M ↦ by
    have h0 : ν 0 = 0 := by simpa using hsmul 0 (0 : Matrix n n ℂ) le_rfl
    have hle := hadd M (-M); rw [add_neg_cancel, h0, hneg_nu] at hle; linarith
  rcases isEmpty_or_nonempty n with _ | ⟨⟨i₀⟩⟩
  · rw [Matrix.numericalRadius_of_isEmpty]; exact hν_nn A
  · have : Nonempty n := ⟨i₀⟩
    obtain ⟨z, hz_mem, hz_norm⟩ := Matrix.exists_mem_numericalRange_norm_eq_numericalRadius A
    rcases Matrix.mem_numericalRange_iff.mp hz_mem with ⟨x, hx1, rfl⟩
    obtain ⟨U, hU, hU_diag⟩ := exists_unitary_conj_diag_eq (A := A) (i₀ := i₀) hx1
    let B : Matrix n n ℂ := Uᴴ * A * U
    let d_sign : (n → Bool) → n → ℂ := fun s i ↦ if i = i₀ then 1 else if s i then 1 else -1
    let D : (n → Bool) → Matrix n n ℂ := fun s ↦ diagonal (d_sign s)
    have hD_herm : ∀ s, (D s)ᴴ = D s := fun s ↦ by
      ext i j; by_cases hij : i = j
      · subst hij; dsimp only [D, conjTranspose_apply, diagonal_apply, d_sign]; split_ifs <;> simp
      · simp [D, hij, Ne.symm hij]
    have hD_mem : ∀ s, D s ∈ unitaryGroup n ℂ := fun s ↦ by
      rw [mem_unitaryGroup_iff', star_eq_conjTranspose, hD_herm s]
      simp [D, Matrix.diagonal_mul_diagonal, fun i ↦ show d_sign s i * d_sign s i = 1 by
        dsimp only [d_sign]; split_ifs <;> norm_num]
    let N : ℕ := Fintype.card (n → Bool)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
    let C : Matrix n n ℂ := ((N : ℝ)⁻¹) • ∑ s : (n → Bool), D s * B * D s
    have hC_col : C *ᵥ Pi.single i₀ (1 : ℂ) = B i₀ i₀ • Pi.single i₀ (1 : ℂ) := by
      ext i; rw [mulVec_single_one, col_apply]
      have hC_ent : C i i₀ = ((N : ℝ)⁻¹ : ℂ) * ∑ s : (n → Bool), (D s * B * D s) i i₀ := by
        simp [C, Complex.real_smul, Matrix.sum_apply]
      by_cases hi : i = i₀
      · subst hi
        simp_rw [fun s ↦ show (D s * B * D s) i i = B i i by simp [D, d_sign],
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hC_ent
        have hN_cast : ((Fintype.card (n → Bool) : ℕ) : ℂ) = ((N : ℝ) : ℂ) := by simp [N]
        rw [hC_ent, hN_cast, ← mul_assoc,
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hN_pos.ne'), one_mul]
        simp
      · simp_rw [fun s ↦ show (D s * B * D s) i i₀ = B i i₀ * (if s i then (1 : ℂ) else -1) by
            simp [D, d_sign, hi, mul_comm], ← Finset.mul_sum] at hC_ent
        have hinv : ∑ s : (n → Bool), (if s i then (1 : ℂ) else -1) = 0 := by
          let φ : (n → Bool) ≃ (n → Bool) :=
            { toFun := fun s ↦ Function.update s i (!s i)
              invFun := fun s ↦ Function.update s i (!s i)
              left_inv := fun s ↦ by ext j; by_cases hj : j = i <;> simp [hj]
              right_inv := fun s ↦ by ext j; by_cases hj : j = i <;> simp [hj] }
          have hbi := (Equiv.sum_comp φ fun s ↦ if s i then (1 : ℂ) else -1).symm
          have hneg : ∑ s : (n → Bool), (if φ s i then (1 : ℂ) else -1) =
              -∑ s : (n → Bool), (if s i then (1 : ℂ) else -1) := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun s _ ↦ by cases hs : s i <;> simp [φ, hs]
          rw [hneg] at hbi
          exact (mul_eq_zero.mp (by linear_combination hbi :
            (2 : ℂ) * ∑ s : (n → Bool), (if s i then (1 : ℂ) else -1) = 0)).resolve_left
              (by norm_num)
        rw [hC_ent, hinv, mul_zero, mul_zero]; simp [hi]
    have hmem_spec : B i₀ i₀ ∈ spectrum ℂ C := by
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]; intro hu
      have h0 : (B i₀ i₀ • (1 : Matrix n n ℂ) - C) *ᵥ Pi.single i₀ (1 : ℂ) = 0 := by
        rw [sub_mulVec, smul_mulVec, one_mulVec, hC_col, sub_self]
      simpa using congrFun (Matrix.eq_zero_of_mulVec_eq_zero
        ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero h0) i₀
    have hνC : ν C ≤ ν A := by
      have hsum_le : ∀ S : Finset (n → Bool),
          ν (∑ s ∈ S, D s * B * D s) ≤ ∑ s ∈ S, ν (D s * B * D s) := fun S ↦ by
        induction S using Finset.cons_induction with
        | empty => simp [show ν 0 = 0 by simpa using hsmul 0 (0 : Matrix n n ℂ) le_rfl]
        | cons a s _ ih =>
            rw [Finset.sum_cons, Finset.sum_cons]; exact (hadd _ _).trans (add_le_add_right ih _)
      calc ν C = (N : ℝ)⁻¹ * ν (∑ s : (n → Bool), D s * B * D s) :=
            hsmul (N : ℝ)⁻¹ _ (inv_nonneg.mpr hN_pos.le)
        _ ≤ (N : ℝ)⁻¹ * ∑ s : (n → Bool), ν (D s * B * D s) :=
            mul_le_mul_of_nonneg_left (hsum_le Finset.univ) (inv_nonneg.mpr hN_pos.le)
        _ = (N : ℝ)⁻¹ * ∑ _s : (n → Bool), ν B := by
            congr 1; exact Finset.sum_congr rfl fun s _ ↦ by
              have := hunit (D s) (hD_mem s) B; rwa [hD_herm s] at this
        _ = ν A := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
            rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
            simpa [B] using hunit Uᴴ (Unitary.star_mem hU) A
    calc A.numericalRadius = ‖⟪x, A.toEuclideanLin x⟫_ℂ‖ := hz_norm.symm
      _ = ‖B i₀ i₀‖ := by rw [← hU_diag]
      _ ≤ ν C := hspec C (B i₀ i₀) hmem_spec
      _ ≤ ν A := hνC

/-- $H$-weighted Friedland--Tadmor optimality theorem (Section 4.1, lines 931--938):
any $H$-unitarily invariant, spectrally dominant seminorm $\nu$ dominates $r_H(A)$. -/
theorem weightedNumericalRadius_le_of_weightedUnitaryInvariant_of_spectrallyDominant
    {H : Matrix n n ℂ} (hH : H.PosDef) (ν : Matrix n n ℂ → ℝ)
    (hadd : ∀ A B, ν (A + B) ≤ ν A + ν B)
    (hsmul : ∀ (c : ℝ) A, 0 ≤ c → ν (c • A) = c * ν A)
    (hneg_nu : ∀ A, ν (-A) = ν A)
    (hunitH : ∀ U : Matrix n n ℂ, Uᴴ * H * U = H → IsUnit U → ∀ A, ν (U * A * U⁻¹) = ν A)
    (hspec : ∀ A : Matrix n n ℂ, ∀ μ ∈ spectrum ℂ A, ‖μ‖ ≤ ν A)
    (A : Matrix n n ℂ) :
    weightedNumericalRadius H A ≤ ν A := by
  let S := CFC.sqrt H; obtain ⟨hS_unit, hS1, hS2⟩ := cfcSqrt_invs hH
  have hS1' : S * S⁻¹ = 1 := hS1
  have hS2' : S⁻¹ * S = 1 := hS2
  have hS_herm : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian.eq
  have hS_sq : S * S = H :=
    CFC.sqrt_mul_sqrt_self H (Matrix.nonneg_iff_posSemidef.mpr hH.posSemidef)
  have hSinv_unit : IsUnit S⁻¹ :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hS2)
  let ν₀ : Matrix n n ℂ → ℝ := fun B ↦ ν (S⁻¹ * B * S)
  have hν₀_unit : ∀ U ∈ unitaryGroup n ℂ, ∀ B, ν₀ (U * B * Uᴴ) = ν₀ B := by
    intro U hU B; let V : Matrix n n ℂ := S⁻¹ * U * S
    have hUU : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
    have hU'U : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
    have hV_inv : V⁻¹ = S⁻¹ * Uᴴ * S := Matrix.inv_eq_right_inv <| by
      calc V * (S⁻¹ * Uᴴ * S) = S⁻¹ * U * (S * S⁻¹) * Uᴴ * S := by simp only [V, Matrix.mul_assoc]
        _ = S⁻¹ * (U * Uᴴ) * S := by rw [hS1]; simp only [Matrix.mul_assoc, mul_one]
        _ = 1 := by rw [hUU, Matrix.mul_one, hS2]
    have hVH : Vᴴ * H * V = H := by
      have hV_conj : Vᴴ = S * Uᴴ * S⁻¹ := by
        simp only [V, conjTranspose_mul, hS_herm, conjTranspose_nonsing_inv, Matrix.mul_assoc]
      calc Vᴴ * H * V = (S * Uᴴ * S⁻¹) * (S * S) * (S⁻¹ * U * S) := by rw [hV_conj, ← hS_sq]
        _ = S * Uᴴ * (S⁻¹ * S) * ((S * S⁻¹) * U * S) := by simp only [Matrix.mul_assoc]
        _ = S * (Uᴴ * U) * S := by
            rw [hS2, hS1, Matrix.mul_one, Matrix.one_mul]; simp only [Matrix.mul_assoc]
        _ = H := by rw [hU'U, Matrix.mul_one, hS_sq]
    have hU_unit : IsUnit U :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hUU)
    change ν (S⁻¹ * (U * B * Uᴴ) * S) = ν (S⁻¹ * B * S)
    rw [conj_mul_eq hS1, conj_mul_eq hS1, ← hV_inv]
    exact hunitH V hVH ((hSinv_unit.mul hU_unit).mul hS_unit) (S⁻¹ * B * S)
  have hν₀_spec : ∀ B : Matrix n n ℂ, ∀ μ ∈ spectrum ℂ B, ‖μ‖ ≤ ν₀ B := fun B μ hμ ↦ by
    refine hspec (S⁻¹ * B * S) μ ?_
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ ⊢; intro hu; apply hμ
    have hconj : μ • (1 : Matrix n n ℂ) - B = S * (μ • (1 : Matrix n n ℂ) - S⁻¹ * B * S) * S⁻¹ :=
      by rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, Matrix.mul_one, hS1',
          conj_inv_eq hS1' B]
    exact hconj ▸ (hS_unit.mul hu).mul hSinv_unit
  have hle := numericalRadius_le_of_unitarilyInvariant_of_spectrallyDominant ν₀
    (fun X Y ↦ by simpa [ν₀, mul_add, add_mul] using hadd (S⁻¹ * X * S) (S⁻¹ * Y * S))
    (fun c X hc ↦ by simpa [ν₀, mul_smul_comm, smul_mul_assoc] using hsmul c (S⁻¹ * X * S) hc)
    (fun X ↦ by simpa [ν₀] using hneg_nu (S⁻¹ * X * S)) hν₀_unit hν₀_spec (sqrtConj H A)
  have heq_A : S⁻¹ * sqrtConj H A * S = A := by rw [sqrtConj_apply]; exact conj_inv_eq hS2' A
  rw [weightedNumericalRadius_eq_sqrtConj hH]; simpa [ν₀, heq_A] using hle

end NormCFLAndOptimality

/-! ### Repaired Kreiss--Scherer Order-$r$ IIC Criterion and RK3/RK4 Semi-Discs -/

section KreissSchererAndExplicitRK

private lemma sum_neg_one_pow_inv_factorial {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ (m - k) * ((k.factorial : ℝ)⁻¹ * ((m - k).factorial : ℝ)⁻¹) = 0 := by
  have hmul : (m.factorial : ℝ) * ∑ k ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ (m - k) * ((k.factorial : ℝ)⁻¹ * ((m - k).factorial : ℝ)⁻¹) =
      ∑ k ∈ Finset.range (m + 1), (1 : ℝ) ^ k * (-1 : ℝ) ^ (m - k) * (m.choose k : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hch : (m.choose k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) =
        (m.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk_le
    rw [← hch, one_pow, one_mul]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))]
  rw [show ∑ k ∈ Finset.range (m + 1), (1 : ℝ) ^ k * (-1 : ℝ) ^ (m - k) * (m.choose k : ℝ) =
      ((1 : ℝ) + (-1 : ℝ)) ^ m from (add_pow (1 : ℝ) (-1 : ℝ) m).symm,
    add_neg_cancel, zero_pow (by omega)] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))

private lemma normSq_aeval_I_mul_real_eq (P : ℝ[X]) (y : ℝ) :
    let d := P.natDegree
    let c : ℕ → ℝ := fun m ↦
      ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - k) * (P.coeff k * P.coeff (m - k))
    Complex.normSq (Polynomial.aeval (Complex.I * (y : ℂ)) P) =
      ∑ m ∈ Finset.range (d + 1), (-1 : ℝ) ^ m * c (2 * m) * y ^ (2 * m) := by
  intro d c; let Q : ℝ[X] := P * P.comp (-Polynomial.X)
  have hstar : star (Polynomial.aeval (Complex.I * (y : ℂ)) P) =
      Polynomial.aeval (Complex.I * (y : ℂ)) (P.comp (-Polynomial.X)) := by
    change (starRingEnd ℂ) (Polynomial.aeval (Complex.I * (y : ℂ)) P) = _
    rw [← Polynomial.aeval_conj, Polynomial.aeval_comp, map_neg, Polynomial.aeval_X]
    simp [Complex.conj_I, Complex.conj_ofReal]
  have hns : (Complex.normSq (Polynomial.aeval (Complex.I * (y : ℂ)) P) : ℂ) =
      Polynomial.aeval (Complex.I * (y : ℂ)) Q := by
    rw [Complex.normSq_eq_conj_mul_self, mul_comm, ← Complex.star_def, hstar, ← map_mul]
  have hdeg : Q.natDegree ≤ 2 * d :=
    (Polynomial.natDegree_mul_le).trans (by
      have h1 : (P.comp (-Polynomial.X)).natDegree ≤ P.natDegree :=
        (Polynomial.natDegree_comp_le).trans (by simp)
      dsimp only [d]; omega)
  have hcoeff : (Complex.normSq (Polynomial.aeval (Complex.I * (y : ℂ)) P) : ℂ) =
      ∑ m ∈ Finset.range (2 * d + 1), (c m : ℂ) * Complex.I ^ m * (y : ℂ) ^ m := by
    rw [hns, Polynomial.aeval_def,
      Polynomial.eval₂_eq_sum_range' (algebraMap ℝ ℂ) (Nat.lt_succ_of_le hdeg)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hcm : Q.coeff m = c m := by
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (n := m)
        (f := fun k l ↦ P.coeff k * (P.comp (-Polynomial.X)).coeff l)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show (-Polynomial.X : ℝ[X]) = Polynomial.C (-1 : ℝ) * Polynomial.X by simp,
        Polynomial.comp_C_mul_X_coeff]; ring
    rw [hcm, mul_pow]; simp [mul_assoc]
  have hc := congrArg Complex.re hcoeff; rw [Complex.ofReal_re, Complex.re_sum] at hc; rw [hc]
  have hterm : ∀ m : ℕ, (((c m : ℂ) * Complex.I ^ m * (y : ℂ) ^ m)).re =
      if Even m then (-1 : ℝ) ^ (m / 2) * c m * y ^ m else 0 := fun m ↦ by
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩ <;> subst hk
    · have hI : Complex.I ^ (k + k) = ((-1 : ℝ) ^ k : ℂ) := by
        rw [← two_mul, pow_mul, Complex.I_sq]; push_cast; ring
      rw [show (c (k + k) : ℂ) * Complex.I ^ (k + k) * (y : ℂ) ^ (k + k) =
          (((-1 : ℝ) ^ k * c (k + k) * y ^ (k + k) : ℝ) : ℂ) by rw [hI]; push_cast; ring,
        Complex.ofReal_re, ite_eq_left ⟨k, rfl⟩]; simp [show (k + k) / 2 = k by omega]
    · have hI : Complex.I ^ (2 * k + 1) = (((-1 : ℝ) ^ k : ℂ) * Complex.I) := by
        rw [pow_add, pow_one, pow_mul, Complex.I_sq]; push_cast; ring
      rw [show (c (2 * k + 1) : ℂ) * Complex.I ^ (2 * k + 1) * (y : ℂ) ^ (2 * k + 1) =
          (((-1 : ℝ) ^ k * c (2 * k + 1) * y ^ (2 * k + 1) : ℝ) : ℂ) * Complex.I by
            rw [hI]; push_cast; ring,
        Complex.mul_I_re, Complex.ofReal_im, neg_zero, ite_eq_right (fun ⟨q, hq⟩ ↦ by omega)]
  simp_rw [hterm]
  have hrange : (Finset.range (2 * d + 1)).filter Even =
      Finset.image (fun m ↦ 2 * m) (Finset.range (d + 1)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    exact ⟨fun ⟨hx, ⟨m, hm⟩⟩ ↦ ⟨m, by omega, by omega⟩,
      fun ⟨m, hm, hx⟩ ↦ ⟨by omega, ⟨m, by omega⟩⟩⟩
  rw [← Finset.sum_filter, hrange, Finset.sum_image (fun a _ b _ h ↦ by omega)]
  exact Finset.sum_congr rfl fun m _ ↦ by simp

private lemma coeff_normSq_of_order {P : ℝ[X]} {r m : ℕ}
    (hord : ∀ k ≤ r, P.coeff k = (k.factorial : ℝ)⁻¹) (hm1 : 1 ≤ m) (hmr : m ≤ r) :
    (∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - k) * (P.coeff k * P.coeff (m - k))) = 0 :=
  (Finset.sum_congr rfl fun k hk ↦ by
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hord k (hk_le.trans hmr), hord (m - k) ((Nat.sub_le m k).trans hmr)]).trans
      (sum_neg_one_pow_inv_factorial hm1)

private lemma coeff_normSq_even_odd_r {P : ℝ[X]} {r : ℕ} (hr_odd : Odd r)
    (hord : ∀ k ≤ r, P.coeff k = (k.factorial : ℝ)⁻¹) :
    let m := (r + 1) / 2
    (-1 : ℝ) ^ m *
      (∑ k ∈ Finset.range (r + 2), (-1 : ℝ) ^ (r + 1 - k) * (P.coeff k * P.coeff (r + 1 - k))) =
      (2 : ℝ) / ((r + 1).factorial : ℝ) *
        ((-1 : ℝ) ^ m * (((r + 1).factorial : ℝ) * P.coeff (r + 1) - 1)) := by
  intro m; have hc0 : P.coeff 0 = 1 := by simpa using hord 0 (Nat.zero_le r)
  have hdiff : ∑ k ∈ Finset.range (r + 2),
      (-1 : ℝ) ^ (r + 1 - k) * (P.coeff k * P.coeff (r + 1 - k)) -
      ∑ k ∈ Finset.range (r + 2),
        (-1 : ℝ) ^ (r + 1 - k) * ((k.factorial : ℝ)⁻¹ * ((r + 1 - k).factorial : ℝ)⁻¹) =
      2 * (P.coeff (r + 1) - ((r + 1).factorial : ℝ)⁻¹) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_range_succ, Nat.sub_self,
      show Finset.range (r + 1) = insert 0 (Finset.Ico 1 (r + 1)) by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp), Nat.sub_zero]
    have hmid : ∑ k ∈ Finset.Ico 1 (r + 1),
        ((-1 : ℝ) ^ (r + 1 - k) * (P.coeff k * P.coeff (r + 1 - k)) -
          (-1 : ℝ) ^ (r + 1 - k) * ((k.factorial : ℝ)⁻¹ * ((r + 1 - k).factorial : ℝ)⁻¹)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_Ico] at hk; rw [hord k (by omega), hord (r + 1 - k) (by omega), sub_self]
    rw [hmid, add_zero, Even.neg_one_pow hr_odd.add_one, hc0]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, mul_one, pow_zero]; ring
  rw [sum_neg_one_pow_inv_factorial (m := r + 1) (by omega), sub_zero] at hdiff
  rw [hdiff]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r + 1))]

private lemma coeff_normSq_even_even_r {P : ℝ[X]} {r : ℕ} (hr_even : Even r)
    (hord : ∀ k ≤ r, P.coeff k = (k.factorial : ℝ)⁻¹) (hr2 : 2 ≤ r) :
    let m := (r + 2) / 2
    (-1 : ℝ) ^ m *
      (∑ k ∈ Finset.range (r + 3), (-1 : ℝ) ^ (r + 2 - k) * (P.coeff k * P.coeff (r + 2 - k))) =
      (2 : ℝ) / ((r + 2).factorial : ℝ) *
        ((-1 : ℝ) ^ m * (((r + 2).factorial : ℝ) * P.coeff (r + 2) -
          ((r + 2 : ℝ) * ((r + 1).factorial : ℝ) * P.coeff (r + 1) - (r + 1 : ℝ)))) := by
  intro m; have hc0 : P.coeff 0 = 1 := by simpa using hord 0 (by omega)
  have hc1 : P.coeff 1 = 1 := by simpa using hord 1 (by omega)
  have hfac2 : ((r + 2).factorial : ℝ) = (r + 2 : ℝ) * ((r + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfac1 : ((r + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r + 1))
  have hdiff : ∑ k ∈ Finset.range (r + 3),
      (-1 : ℝ) ^ (r + 2 - k) * (P.coeff k * P.coeff (r + 2 - k)) -
      ∑ k ∈ Finset.range (r + 3),
        (-1 : ℝ) ^ (r + 2 - k) * ((k.factorial : ℝ)⁻¹ * ((r + 2 - k).factorial : ℝ)⁻¹) =
      2 * (P.coeff (r + 2) - P.coeff (r + 1) + (r + 1 : ℝ) / ((r + 2).factorial : ℝ)) := by
    rw [← Finset.sum_sub_distrib,
      show Finset.range (r + 3) = insert (r + 2) (insert (r + 1) (Finset.range (r + 1))) by
        ext k; simp only [Finset.mem_range, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      show Finset.range (r + 1) = insert 0 (insert 1 (Finset.Ico 2 (r + 1))) by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hmid : ∑ k ∈ Finset.Ico 2 (r + 1),
        ((-1 : ℝ) ^ (r + 2 - k) * (P.coeff k * P.coeff (r + 2 - k)) -
          (-1 : ℝ) ^ (r + 2 - k) * ((k.factorial : ℝ)⁻¹ * ((r + 2 - k).factorial : ℝ)⁻¹)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_Ico] at hk; rw [hord k (by omega), hord (r + 2 - k) (by omega), sub_self]
    rw [hmid, add_zero, show r + 2 - (r + 2) = 0 by omega, show r + 2 - (r + 1) = 1 by omega,
      show r + 2 - 0 = r + 2 by omega, show r + 2 - 1 = r + 1 by omega,
      Even.neg_one_pow (hr_even.add even_two), (hr_even.add_one).neg_one_pow, hc0, hc1]
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_mul, mul_one,
      pow_zero, pow_one]; rw [hfac2]; field_simp [hfac1]; ring
  rw [sum_neg_one_pow_inv_factorial (m := r + 2) (by omega), sub_zero] at hdiff
  rw [hdiff, hfac2]; field_simp [hfac1]; ring

/-- Normalized Kreiss--Scherer quantity for an order-$r$ Runge--Kutta polynomial $P$ (Eqs.
(4.8a)--(4.8b), corrected with $(r+1)!$ and $(r+2)!$ coefficient normalization):
- odd $r$: $(-1)^{(r+1)/2} ((r+1)!\, a_{r+1} - 1)$,
- even $r$: $(-1)^{(r+2)/2} ((r+2)!\, a_{r+2} - (r+2)(r+1)!\, a_{r+1} + r + 1)$. -/
def kreissSchererIICCoeff (P : ℝ[X]) (r : ℕ) : ℝ :=
  if Odd r then
    (-1 : ℝ) ^ ((r + 1) / 2) * (((r + 1).factorial : ℝ) * P.coeff (r + 1) - 1)
  else
    (-1 : ℝ) ^ ((r + 2) / 2) *
      (((r + 2).factorial : ℝ) * P.coeff (r + 2) -
        ((r + 2 : ℝ) * ((r + 1).factorial : ℝ) * P.coeff (r + 1) - (r + 1 : ℝ)))

theorem kreissSchererIICCoeff_def (P : ℝ[X]) (r : ℕ) :
    kreissSchererIICCoeff P r =
      if Odd r then
        (-1 : ℝ) ^ ((r + 1) / 2) * (((r + 1).factorial : ℝ) * P.coeff (r + 1) - 1)
      else
        (-1 : ℝ) ^ ((r + 2) / 2) *
          (((r + 2).factorial : ℝ) * P.coeff (r + 2) -
            ((r + 2 : ℝ) * ((r + 1).factorial : ℝ) * P.coeff (r + 1) - (r + 1 : ℝ))) := by rfl

private lemma normSq_leading_taylor_poly {P : ℝ[X]} {r : ℕ} (hr : 1 ≤ r)
    (hord : ∀ k ≤ r, P.coeff k = (k.factorial : ℝ)⁻¹) :
    let m0 := if Odd r then (r + 1) / 2 else (r + 2) / 2
    ∃ Q : ℝ → ℝ, Continuous Q ∧ Q 0 = 0 ∧
      ∀ y : ℝ, Complex.normSq (Polynomial.aeval (Complex.I * (y : ℂ)) P) - 1 =
        y ^ (2 * m0) * (2 / ((2 * m0).factorial : ℝ) * kreissSchererIICCoeff P r + Q y) := by
  intro m0; let d := P.natDegree
  let c : ℕ → ℝ := fun m ↦
    ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - k) * (P.coeff k * P.coeff (m - k))
  let R : ℝ → ℝ := fun y ↦ ∑ j ∈ Finset.Ico (m0 + 1) (max (d + 1) (m0 + 1)),
    (-1 : ℝ) ^ j * c (2 * j) * y ^ (2 * (j - m0))
  refine ⟨R, continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_pow _),
    Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_Ico] at hj; simp [zero_pow (by omega : 2 * (j - m0) ≠ 0)], fun y ↦ ?_⟩
  have hns := normSq_aeval_I_mul_real_eq P y; dsimp only at hns; rw [hns]
  have hc0 : (-1 : ℝ) ^ 0 * c 0 * y ^ 0 = 1 := by simp [c, hord 0 (by omega)]
  have hlead : (-1 : ℝ) ^ m0 * c (2 * m0) =
      2 / ((2 * m0).factorial : ℝ) * kreissSchererIICCoeff P r := by
    by_cases hodd : Odd r
    · have hm0_eq : m0 = (r + 1) / 2 := ite_eq_left hodd
      have h2m0_eq : 2 * m0 = r + 1 :=
        hm0_eq ▸ Nat.mul_div_cancel' (even_iff_two_dvd.mp hodd.add_one)
      rw [kreissSchererIICCoeff_def, ite_eq_left hodd, h2m0_eq, hm0_eq]
      simpa [c, hm0_eq, h2m0_eq] using coeff_normSq_even_odd_r hodd hord
    · have hev : Even r := Nat.not_odd_iff_even.mp hodd
      have hr2 : 2 ≤ r := by rcases hev with ⟨t, ht⟩; omega
      have hm0_eq : m0 = (r + 2) / 2 := ite_eq_right hodd
      have h2m0_eq : 2 * m0 = r + 2 :=
        hm0_eq ▸ Nat.mul_div_cancel' (even_iff_two_dvd.mp (hev.add even_two))
      rw [kreissSchererIICCoeff_def, ite_eq_right hodd, h2m0_eq, hm0_eq]
      simpa [c, hm0_eq, h2m0_eq] using coeff_normSq_even_even_r hev hord hr2
  have hpad : ∑ j ∈ Finset.range (d + 1), (-1 : ℝ) ^ j * c (2 * j) * y ^ (2 * j) =
      ∑ j ∈ Finset.range (max (d + 1) (m0 + 1)), (-1 : ℝ) ^ j * c (2 * j) * y ^ (2 * j) := by
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun j hj1 hj2 ↦ ?_
    rw [Finset.mem_range] at hj1 hj2; have hjd : d < j := by omega
    have hc2j : c (2 * j) = 0 := Finset.sum_eq_zero fun k hk ↦ by
      have hk_le : k ≤ 2 * j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hkd : d < k
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt hkd]
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : d < 2 * j - k)]
    simp [hc2j]
  have hhead : ∑ x ∈ Finset.range m0, (-1 : ℝ) ^ x * c (2 * x) * y ^ (2 * x) = 1 := by
    have hm0_pos : 1 ≤ m0 := by dsimp only [m0]; split_ifs <;> omega
    obtain ⟨m0', hm0'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m0 ≠ 0)
    rw [hm0', Finset.sum_range_succ']
    have hz : ∑ x ∈ Finset.range m0',
        (-1 : ℝ) ^ (x + 1) * c (2 * (x + 1)) * y ^ (2 * (x + 1)) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hx_lt : x < m0' := Finset.mem_range.mp hx
        have h2x_le : 2 * (x + 1) ≤ r := by dsimp only [m0] at hm0'; split_ifs at hm0' <;> omega
        dsimp only [c]; rw [coeff_normSq_of_order hord (by omega) h2x_le]; ring
    rw [hz, zero_add, hc0]
  have htail : ∑ j ∈ Finset.Ico (m0 + 1) (max (d + 1) (m0 + 1)),
      (-1 : ℝ) ^ j * c (2 * j) * y ^ (2 * j) = y ^ (2 * m0) * R y := by
    dsimp only [R]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj; rw [show 2 * j = 2 * m0 + 2 * (j - m0) by omega, pow_add]; ring
  rw [hpad, ← Finset.sum_range_add_sum_Ico _ (le_max_right (d + 1) (m0 + 1)),
    Finset.sum_range_succ, hhead, htail, hlead]; ring

/-- **Repaired Kreiss--Scherer IIC Sufficiency Theorem** (`\cite[Theorem 3.1]{KS1992}`, Eqs.
(4.8a)--(4.8b)): if an order-$r$ ($r \ge 1$) polynomial $P \in \mathbb{R}[X]$ satisfies the strict
normalized inequality `kreissSchererIICCoeff P r < 0`, then $P$ satisfies the Imaginary Interval
Condition. -/
theorem imaginaryIntervalCondition_of_exact_strict_ineq {P : ℝ[X]} {r : ℕ} (hr : 1 ≤ r)
    (hord : ∀ k ≤ r, P.coeff k = (k.factorial : ℝ)⁻¹)
    (hneg : kreissSchererIICCoeff P r < 0) :
    ImaginaryIntervalCondition P := by
  let m0 := if Odd r then (r + 1) / 2 else (r + 2) / 2
  obtain ⟨Q, hQcont, hQ0, hQeq⟩ := normSq_leading_taylor_poly hr hord
  let L : ℝ := 2 / ((2 * m0).factorial : ℝ) * kreissSchererIICCoeff P r
  have hL0 : L + Q 0 < 0 := by
    simpa [L, hQ0] using mul_neg_of_pos_of_neg
      (div_pos two_pos (Nat.cast_pos.mpr (Nat.factorial_pos (2 * m0)))) hneg
  obtain ⟨R, hR_pos, hR_ball⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (((continuous_const.add hQcont).continuousAt.eventually
      (Iio_mem_nhds hL0)).mono fun _ hy ↦ hy.le)
  refine imaginaryIntervalCondition_iff.mpr
    ⟨R, imaginaryIntervalConditionAt_iff.mpr ⟨hR_pos, fun y hy ↦ ?_⟩⟩
  have hns : Complex.normSq (Polynomial.aeval (Complex.I * (y : ℂ)) P) - 1 ≤ 0 := by
    rw [hQeq y]; exact mul_nonpos_of_nonneg_of_nonpos (Even.pow_nonneg (even_two_mul m0) y)
      (hR_ball (by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; exact abs_le.mpr hy))
  rw [Complex.normSq_eq_norm_sq] at hns
  nlinarith [norm_nonneg (Polynomial.aeval (Complex.I * (y : ℂ)) P)]

/-- **Repaired Kreiss--Scherer IIC Necessity Theorem** (`\cite[Theorem 3.1]{KS1992}`, Eqs.
(4.8a)--(4.8b)): if an order-$r$ ($r \ge 1$) polynomial $P \in \mathbb{R}[X]$ satisfies the
Imaginary Interval Condition, then `kreissSchererIICCoeff P r ≤ 0`.
(As shown by `literal_iic_non_strict_counterexample`, strict `$< 0$` does not hold in general.) -/
theorem exact_nonpos_of_imaginaryIntervalCondition {P : ℝ[X]} {r : ℕ} (hr : 1 ≤ r)
    (hord : ∀ k ≤ r, P.coeff k = (k.factorial : ℝ)⁻¹)
    (hiic : ImaginaryIntervalCondition P) :
    kreissSchererIICCoeff P r ≤ 0 := by
  let m0 := if Odd r then (r + 1) / 2 else (r + 2) / 2
  obtain ⟨R, hR⟩ := imaginaryIntervalCondition_iff.mp hiic
  obtain ⟨hR_pos, hR_bound⟩ := imaginaryIntervalConditionAt_iff.mp hR
  obtain ⟨Q, hQcont, hQ0, hQeq⟩ := normSq_leading_taylor_poly hr hord
  let L : ℝ := 2 / ((2 * m0).factorial : ℝ) * kreissSchererIICCoeff P r
  have hL_le : L ≤ 0 := by
    by_contra hpos; rw [not_le] at hpos
    have hL0 : 0 < L + Q 0 := by simpa [L, hQ0] using hpos
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
      ((continuous_const.add hQcont).continuousAt.eventually (Ioi_mem_nhds hL0))
    let y₀ : ℝ := min R δ; have hy₀_pos : 0 < y₀ := lt_min hR_pos hδ_pos
    have hns_gt : 1 < Complex.normSq (Polynomial.aeval (Complex.I * (y₀ : ℂ)) P) := by
      have h := hQeq y₀
      have hmul : 0 < y₀ ^ (2 * m0) * (L + Q y₀) := mul_pos (pow_pos hy₀_pos (2 * m0))
        (hδ_ball (by rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
          abs_of_pos hy₀_pos]; exact min_le_right R δ))
      linarith
    have hns_le : Complex.normSq (Polynomial.aeval (Complex.I * (y₀ : ℂ)) P) ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]
      exact pow_le_one₀ (norm_nonneg _)
        (hR_bound y₀ ⟨by linarith [min_le_left R δ], min_le_left R δ⟩)
    linarith
  have hfac_pos : 0 < 2 / ((2 * m0).factorial : ℝ) :=
    div_pos two_pos (Nat.cast_pos.mpr (Nat.factorial_pos (2 * m0)))
  by_contra hgt; rw [not_le] at hgt; have : 0 < L := mul_pos hfac_pos hgt; linarith

/-- **Counterexample to literal Eq. (4.8b)** (missing $(r+1)!$ factor):
for $r = 1$, $P(z) = 1 + z + \frac{2}{3} z^2$ satisfies the Imaginary Interval Condition
(with $R = \sqrt{3}/2$), yet the literal unnormalized formula gives
$(-1)^1(a_2 - 1) = \frac{1}{3} > 0$. -/
theorem literal_iic_missing_factorial_counterexample :
    let P : ℝ[X] := 1 + Polynomial.X + Polynomial.C (2 / 3 : ℝ) * Polynomial.X ^ 2
    (∀ k ≤ 1, P.coeff k = (k.factorial : ℝ)⁻¹) ∧
      ImaginaryIntervalCondition P ∧
      0 < (-1 : ℝ) ^ ((1 + 1) / 2) * (P.coeff 2 - 1) ∧
      kreissSchererIICCoeff P 1 < 0 := by
  dsimp only
  refine ⟨fun k hk ↦ ?_, ?_,
    by simp [Polynomial.coeff_one, Polynomial.coeff_X]; norm_num, ?_⟩
  · rcases k with _ | _ | k <;> simp [Polynomial.coeff_one, Polynomial.coeff_X]; omega
  · refine imaginaryIntervalCondition_iff.mpr
      ⟨Real.sqrt 3 / 2, imaginaryIntervalConditionAt_iff.mpr ⟨by positivity, fun σ hσ ↦ ?_⟩⟩
    have hev : Polynomial.aeval (Complex.I * (σ : ℂ))
        (1 + Polynomial.X + Polynomial.C (2 / 3 : ℝ) * Polynomial.X ^ 2) =
        ((1 - (2 / 3 : ℝ) * σ ^ 2 : ℝ) : ℂ) + (σ : ℂ) * Complex.I := by
      simp only [map_add, map_one, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, map_pow]
      rw [mul_pow, Complex.I_sq]; norm_num; ring
    have hσ_sq : σ ^ 2 ≤ 3 / 4 := by
      have h2 := pow_le_pow_left₀ (abs_nonneg σ) (abs_le.mpr hσ) 2
      rw [sq_abs, div_pow, Real.sq_sqrt (by norm_num)] at h2; linarith
    have hns : Complex.normSq (Polynomial.aeval (Complex.I * (σ : ℂ))
        (1 + Polynomial.X + Polynomial.C (2 / 3 : ℝ) * Polynomial.X ^ 2)) ≤ 1 := by
      rw [hev, Complex.normSq_add_mul_I]; nlinarith [sq_nonneg σ]
    rw [Complex.normSq_eq_norm_sq] at hns
    nlinarith [norm_nonneg (Polynomial.aeval (Complex.I * (σ : ℂ))
      (1 + Polynomial.X + Polynomial.C (2 / 3 : ℝ) * Polynomial.X ^ 2))]
  · rw [kreissSchererIICCoeff_def, ite_eq_left (by decide : Odd 1)]
    simp [Polynomial.coeff_one, Polynomial.coeff_X, Nat.factorial]; norm_num

/-- **Counterexample to strict `$< 0$` necessity in Eq. (4.8b)**:
$P(z) = 1 + z + \frac{1}{2} z^2 + \frac{1}{4} z^3$ ($r = 1$) satisfies the Imaginary Interval
Condition (on $[-2, 2]$), while `kreissSchererIICCoeff P 1 = 0` is not strictly negative. -/
theorem literal_iic_non_strict_counterexample :
    let P : ℝ[X] := 1 + Polynomial.X + Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2 +
      Polynomial.C (1 / 4 : ℝ) * Polynomial.X ^ 3
    (∀ k ≤ 1, P.coeff k = (k.factorial : ℝ)⁻¹) ∧
      ImaginaryIntervalCondition P ∧
      kreissSchererIICCoeff P 1 = 0 := by
  dsimp only; refine ⟨fun k hk ↦ ?_, ?_, ?_⟩
  · rcases k with _ | _ | k <;> simp [Polynomial.coeff_one, Polynomial.coeff_X]; omega
  · refine imaginaryIntervalCondition_iff.mpr
      ⟨2, imaginaryIntervalConditionAt_iff.mpr ⟨by norm_num, fun σ hσ ↦ ?_⟩⟩
    have hev : Polynomial.aeval (Complex.I * (σ : ℂ))
        (1 + Polynomial.X + Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2 +
          Polynomial.C (1 / 4 : ℝ) * Polynomial.X ^ 3) =
        ((1 - (1 / 2 : ℝ) * σ ^ 2 : ℝ) : ℂ) +
          ((σ - (1 / 4 : ℝ) * σ ^ 3 : ℝ) : ℂ) * Complex.I := by
      simp only [map_add, map_one, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, map_pow]
      rw [mul_pow, pow_succ _ 2, mul_pow, Complex.I_sq]; push_cast; norm_num; ring
    have hσ_sq : σ ^ 2 ≤ 4 := by
      have h2 := pow_le_pow_left₀ (abs_nonneg σ) (abs_le.mpr hσ) 2; rw [sq_abs] at h2; linarith
    have hns : Complex.normSq (Polynomial.aeval (Complex.I * (σ : ℂ))
        (1 + Polynomial.X + Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2 +
          Polynomial.C (1 / 4 : ℝ) * Polynomial.X ^ 3)) ≤ 1 := by
      rw [hev, Complex.normSq_add_mul_I]
      have hnn : 0 ≤ (1 / 16 : ℝ) * σ ^ 4 * (4 - σ ^ 2) :=
        mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (by linarith)
      linarith [show 1 - ((1 - (1 / 2 : ℝ) * σ ^ 2) ^ 2 + (σ - (1 / 4 : ℝ) * σ ^ 3) ^ 2) =
        (1 / 16 : ℝ) * σ ^ 4 * (4 - σ ^ 2) by ring]
    rw [Complex.normSq_eq_norm_sq] at hns
    nlinarith [norm_nonneg (Polynomial.aeval (Complex.I * (σ : ℂ))
      (1 + Polynomial.X + Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2 +
        Polynomial.C (1 / 4 : ℝ) * Polynomial.X ^ 3))]
  · rw [kreissSchererIICCoeff_def, ite_eq_left (by decide : Odd 1)]
    simp [Polynomial.coeff_one, Polynomial.coeff_X, Nat.factorial]

/-- **Explicit RK3 semi-disc inscription** (Section 4.1, Figure 1 left):
the closed left semi-disc of radius $\mathcal{C}_3 = \sqrt{3}$ lies inside $\mathscr{A}_3$. -/
theorem leftSemiDisc_sqrt_three_subset_rkPoly3 :
    leftSemiDisc (Real.sqrt 3) ⊆ absStabilityRegion rkPoly3 := by
  intro z hz; rw [mem_leftSemiDisc_iff] at hz; rw [mem_absStabilityRegion_iff, aeval_rkPoly3]
  let u : ℝ := -z.re; let y : ℝ := z.im; let s : ℝ := u ^ 2 + y ^ 2
  have hu : 0 ≤ u := neg_nonneg.mpr hz.1
  have hs_le : s ≤ 3 := by
    have hnorm : s = ‖z‖ ^ 2 := by
      dsimp only [s, u, y]; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hnorm]
    exact (pow_le_pow_left₀ (norm_nonneg _) hz.2 2).trans_eq (Real.sq_sqrt (by norm_num))
  have hz_eq : z = ((-u : ℝ) : ℂ) + (y : ℂ) * Complex.I := by apply Complex.ext <;> simp [u, y]
  have hpoly : 1 + z + (1 / 2 : ℝ) • z ^ 2 + (1 / 6 : ℝ) • z ^ 3 =
      ((1 - u + (u ^ 2 - y ^ 2) / 2 + (-u ^ 3 + 3 * u * y ^ 2) / 6 : ℝ) : ℂ) +
        ((y * (1 - u + (3 * u ^ 2 - y ^ 2) / 6) : ℝ) : ℂ) * Complex.I := by
    rw [hz_eq, Complex.real_smul, Complex.real_smul]; push_cast
    apply Complex.ext <;> simp [pow_succ] <;> ring
  have hns : 36 * (1 - Complex.normSq (1 + z + (1 / 2 : ℝ) • z ^ 2 + (1 / 6 : ℝ) • z ^ 3)) =
      s ^ 2 * (3 - s) + 6 * u * (s - 2 * u) ^ 2 + 24 * u * ((u - 3 / 2) ^ 2 + 3 / 4) := by
    rw [hpoly, Complex.normSq_add_mul_I]
    have hy2 : y ^ 2 = s - u ^ 2 := by dsimp only [s]; ring
    rw [show (y * (1 - u + (3 * u ^ 2 - y ^ 2) / 6)) ^ 2 =
        y ^ 2 * (1 - u + (3 * u ^ 2 - y ^ 2) / 6) ^ 2 by ring, hy2]; ring
  have hrhs_nn : 0 ≤ s ^ 2 * (3 - s) + 6 * u * (s - 2 * u) ^ 2 +
      24 * u * ((u - 3 / 2) ^ 2 + 3 / 4) := by
    have h1 : 0 ≤ 3 - s := by linarith
    positivity
  have hsq : ‖1 + z + (1 / 2 : ℝ) • z ^ 2 + (1 / 6 : ℝ) • z ^ 3‖ ^ 2 ≤ 1 := by
    rw [← Complex.normSq_eq_norm_sq]; linarith
  nlinarith [norm_nonneg (1 + z + (1 / 2 : ℝ) • z ^ 2 + (1 / 6 : ℝ) • z ^ 3)]

private lemma bernstein4_nonneg {a b u c₀ c₁ c₂ c₃ c₄ : ℝ} (hau : a ≤ u) (hub : u ≤ b)
    (hab : a < b) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄)
    {P : ℝ}
    (heq : (b - a) ^ 4 * P = c₀ * (b - u) ^ 4 + c₁ * (b - u) ^ 3 * (u - a) +
      c₂ * (b - u) ^ 2 * (u - a) ^ 2 + c₃ * (b - u) * (u - a) ^ 3 + c₄ * (u - a) ^ 4) : 0 ≤ P :=
  nonneg_of_mul_nonneg_right (heq ▸ by
    have hbu : 0 ≤ b - u := sub_nonneg.mpr hub
    have hua : 0 ≤ u - a := sub_nonneg.mpr hau
    positivity)
    (pow_pos (sub_pos.mpr hab) 4)

private lemma rk4_arc_bound {u : ℝ} (hu0 : 0 ≤ u) (huR : u ≤ 2.61) :
    let y2 : ℝ := (2.61 : ℝ) ^ 2 - u ^ 2
    0 ≤ 576 * (1 - ((1 - u + (u ^ 2 - y2) / 2 + (-u ^ 3 + 3 * u * y2) / 6 +
        (u ^ 4 - 6 * u ^ 2 * y2 + y2 ^ 2) / 24) ^ 2 +
        y2 * (1 - u + (3 * u ^ 2 - y2) / 6 + (-4 * u ^ 3 + 4 * u * y2) / 24) ^ 2)) := by
  intro y2; let Q : ℝ := 375 + 1453 * u - 3380 * u ^ 2 + 2075 * u ^ 3 - 384 * u ^ 4
  have hge_low : Q ≤ 576 * (1 - ((1 - u + (u ^ 2 - y2) / 2 + (-u ^ 3 + 3 * u * y2) / 6 +
        (u ^ 4 - 6 * u ^ 2 * y2 + y2 ^ 2) / 24) ^ 2 +
        y2 * (1 - u + (3 * u ^ 2 - y2) / 6 + (-4 * u ^ 3 + 4 * u * y2) / 24) ^ 2)) := by
    have hdiff : 576 * (1 - ((1 - u + (u ^ 2 - y2) / 2 + (-u ^ 3 + 3 * u * y2) / 6 +
        (u ^ 4 - 6 * u ^ 2 * y2 + y2 ^ 2) / 24) ^ 2 +
        y2 * (1 - u + (3 * u ^ 2 - y2) / 6 + (-4 * u ^ 3 + 4 * u * y2) / 24) ^ 2)) - Q =
        (5112272861929119 / 10000000000000000 : ℝ) + (60262075561 / 125000000000 : ℝ) * u +
          (3588077 / 6250000 : ℝ) * u ^ 2 + (577 / 625 : ℝ) * u ^ 3 := by dsimp only [y2, Q]; ring
    linarith [show 0 ≤ (5112272861929119 / 10000000000000000 : ℝ) +
      (60262075561 / 125000000000 : ℝ) * u +
      (3588077 / 6250000 : ℝ) * u ^ 2 + (577 / 625 : ℝ) * u ^ 3 by positivity]
  have hQ_nn : 0 ≤ Q := by
    rcases le_total u (4 / 3 : ℝ) with hu1 | hu1
    · exact bernstein4_nonneg hu0 hu1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by dsimp only [Q]; ring)
        (c₀ := 375) (c₁ := 10312 / 3) (c₂ := 18478 / 9) (c₃ := 5744 / 27) (c₄ := 25 / 3)
    · rcases le_total u (3 / 2 : ℝ) with hu2 | hu2
      · exact bernstein4_nonneg hu1 hu2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by dsimp only [Q]; ring)
          (c₀ := 25 / 3) (c₁ := 589 / 54) (c₂ := 101 / 18) (c₃ := 287 / 24) (c₄ := 69 / 8)
      · exact bernstein4_nonneg hu2 (show u ≤ (11 / 4 : ℝ) by linarith) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by dsimp only [Q]; ring)
          (c₀ := 69 / 8) (c₁ := 3257 / 16) (c₂ := 56561 / 32) (c₃ := 160743 / 64)
          (c₄ := 97 / 64)
  exact hQ_nn.trans hge_low

/-- **Explicit RK4 semi-disc inscription** (Section 4.1, Figure 1 right):
the closed left semi-disc of radius $\mathcal{C}_4 = 2.61$ lies inside $\mathscr{A}_4$. -/
theorem leftSemiDisc_rk4_subset_rkPoly4 :
    leftSemiDisc (2.61 : ℝ) ⊆ absStabilityRegion rkPoly4 := by
  let U : Set ℂ := {z : ℂ | z.re < 0 ∧ ‖z‖ < (2.61 : ℝ)}
  have hU_open : IsOpen U :=
    (isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt continuous_norm continuous_const)
  have hU_bdd : Bornology.IsBounded U :=
    Metric.isBounded_ball.subset fun z hz ↦ by rw [Metric.mem_ball, dist_zero_right]; exact hz.2
  have hcl_eq : leftSemiDisc (2.61 : ℝ) = closure U := by
    apply le_antisymm
    · intro z hz; rw [mem_leftSemiDisc_iff] at hz; rw [Metric.mem_closure_iff]
      intro ε hε; let δ : ℝ := min (ε / (‖z‖ + 2)) (1 / 2)
      have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
      have hδ_le1 : δ ≤ 1 / 2 := min_le_right _ _
      have hδ_le2 : δ ≤ ε / (‖z‖ + 2) := min_le_left _ _
      let w : ℂ := ((1 - δ : ℝ) • z) - (δ : ℂ)
      refine ⟨w, ⟨?_, ?_⟩, ?_⟩
      · have hre : w.re = (1 - δ) * z.re - δ := by simp [w, Complex.real_smul]
        rw [hre]; nlinarith [hz.1]
      · have htri : ‖w‖ ≤ (1 - δ) * ‖z‖ + δ := (norm_sub_le _ _).trans_eq (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hδ_pos])
        exact htri.trans_lt (by nlinarith [hz.2])
      · rw [dist_comm, dist_eq_norm, show w - z = -(δ : ℂ) * (z + 1) by
            simp only [w, Complex.real_smul]; push_cast; ring,
          norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos]
        have hz1 : ‖z + 1‖ < ‖z‖ + 2 := (norm_add_le z 1).trans_lt (by norm_num)
        calc δ * ‖z + 1‖ < δ * (‖z‖ + 2) := mul_lt_mul_of_pos_left hz1 hδ_pos
          _ ≤ (ε / (‖z‖ + 2)) * (‖z‖ + 2) := mul_le_mul_of_nonneg_right hδ_le2 (by positivity)
          _ = ε := div_mul_cancel₀ ε (by positivity)
    · refine closure_minimal (fun _ hz ↦ mem_leftSemiDisc_iff.mpr ⟨hz.1.le, hz.2.le⟩) ?_
      simpa [leftSemiDisc_def, Set.ofPred_and] using
        (isClosed_le Complex.continuous_re continuous_const).inter
          (isClosed_le continuous_norm continuous_const)
  have hfr_sub : frontier U ⊆ {z : ℂ | z.re ≤ 0 ∧ ‖z‖ ≤ (2.61 : ℝ) ∧
      (z.re = 0 ∨ ‖z‖ = (2.61 : ℝ))} := by
    intro z hz; have hcl : z ∈ leftSemiDisc (2.61 : ℝ) := hcl_eq ▸ frontier_subset_closure hz
    rw [mem_leftSemiDisc_iff] at hcl; have hnot : z ∉ U := (hU_open.frontier_eq ▸ hz).2
    refine ⟨hcl.1, hcl.2, ?_⟩; by_contra hne; push Not at hne
    exact hnot ⟨lt_of_le_of_ne hcl.1 hne.1, lt_of_le_of_ne hcl.2 hne.2⟩
  let f : ℂ → ℂ := fun z ↦ Polynomial.aeval z rkPoly4
  have hf : DiffContOnCl ℂ f U := by
    have hpoly : f = fun z ↦ (rkPoly4.map (algebraMap ℝ ℂ)).eval z := by
      ext z; simp [f, Polynomial.aeval_def, Polynomial.eval_map]
    rw [hpoly]; exact ⟨(rkPoly4.map (algebraMap ℝ ℂ)).differentiable.differentiableOn,
      (rkPoly4.map (algebraMap ℝ ℂ)).continuous.continuousOn⟩
  intro z hz; rw [mem_absStabilityRegion_iff]; change ‖f z‖ ≤ 1
  refine Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hf (fun w hw ↦ ?_) (hcl_eq ▸ hz)
  rcases hfr_sub hw with ⟨hw_re, hw_norm, hw_bdry⟩; dsimp only [f]
  have hsq_le : Complex.normSq (Polynomial.aeval w rkPoly4) ≤ 1 := by
    rcases hw_bdry with hre0 | hnormR
    · have hw_eq : w = Complex.I * (w.im : ℂ) := by apply Complex.ext <;> simp [hre0]
      have hev : Polynomial.aeval w rkPoly4 =
          ((1 - (1 / 2 : ℝ) * w.im ^ 2 + (1 / 24 : ℝ) * w.im ^ 4 : ℝ) : ℂ) +
            ((w.im - (1 / 6 : ℝ) * w.im ^ 3 : ℝ) : ℂ) * Complex.I := by
        rw [hw_eq, aeval_rkPoly4]; simp only [Complex.real_smul]; push_cast
        apply Complex.ext <;> simp [pow_succ] <;> ring
      have hym_sq : w.im ^ 2 ≤ 8 := by
        have h2 := pow_le_pow_left₀ (abs_nonneg w.im) ((Complex.abs_im_le_norm w).trans hw_norm) 2
        rw [sq_abs] at h2; linarith
      rw [hev, Complex.normSq_add_mul_I]
      have hnn : 0 ≤ (1 / 576 : ℝ) * w.im ^ 6 * (8 - w.im ^ 2) :=
        mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (by linarith)
      linarith [show 1 - ((1 - (1 / 2 : ℝ) * w.im ^ 2 + (1 / 24 : ℝ) * w.im ^ 4) ^ 2 +
        (w.im - (1 / 6 : ℝ) * w.im ^ 3) ^ 2) = (1 / 576 : ℝ) * w.im ^ 6 * (8 - w.im ^ 2) by ring]
    · let u : ℝ := -w.re; have hu0 : 0 ≤ u := neg_nonneg.mpr hw_re
      have huR : u ≤ 2.61 := by
        have h1 := Complex.abs_re_le_norm w; rw [hnormR, abs_le] at h1; linarith [h1.1]
      have hy2 : w.im ^ 2 = (2.61 : ℝ) ^ 2 - u ^ 2 := by
        have hsq : u ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
          dsimp only [u]; rw [Complex.sq_norm, Complex.normSq_apply]; ring
        rw [hnormR] at hsq; linarith
      have hw_eq : w = ((-u : ℝ) : ℂ) + (w.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [u]
      have hev : Polynomial.aeval w rkPoly4 =
          ((1 - u + (u ^ 2 - w.im ^ 2) / 2 + (-u ^ 3 + 3 * u * w.im ^ 2) / 6 +
              (u ^ 4 - 6 * u ^ 2 * w.im ^ 2 + w.im ^ 4) / 24 : ℝ) : ℂ) +
            ((w.im * (1 - u + (3 * u ^ 2 - w.im ^ 2) / 6 +
              (-4 * u ^ 3 + 4 * u * w.im ^ 2) / 24) : ℝ) : ℂ) * Complex.I := by
        rw [hw_eq, aeval_rkPoly4]; simp only [Complex.real_smul]; push_cast
        apply Complex.ext <;> simp [pow_succ] <;> ring
      have harc := rk4_arc_bound hu0 huR; dsimp only at harc
      rw [hev, Complex.normSq_add_mul_I, show w.im ^ 4 = (w.im ^ 2) ^ 2 by ring]
      have hrew : (w.im * (1 - u + (3 * u ^ 2 - w.im ^ 2) / 6 +
          (-4 * u ^ 3 + 4 * u * w.im ^ 2) / 24)) ^ 2 =
          w.im ^ 2 * (1 - u + (3 * u ^ 2 - w.im ^ 2) / 6 +
            (-4 * u ^ 3 + 4 * u * w.im ^ 2) / 24) ^ 2 := by ring
      rw [hrew, hy2] at *; linarith
  rw [Complex.normSq_eq_norm_sq] at hsq_le; nlinarith [norm_nonneg (Polynomial.aeval w rkPoly4)]

end KreissSchererAndExplicitRK

/-! ### Appendix A: Ransford--Schwenninger Hilbert-Space `(1 + √2)`-Spectral-Set Lemma -/

section AppendixA

/-- **Ransford--Schwenninger Lemma** (`\cite{RS2018}`, Appendix A, `\label{eq:RS}`):
let $T : E \toL[\mathbb{C}] E$ be a bounded linear operator on a complex Hilbert space $E$
and $\Omega \subseteq \mathbb{C}$ an open set containing $\sigma(T)$ (strictly generalizing
the paper's bounded open set assumption). If for every bounded analytic $f$ on $\Omega$ there
exists bounded analytic $g$ on $\Omega$ with $\|g\|_\Omega \le \|f\|_\Omega$ and
$\|f(T) + g(T)^*\| \le 2 \|f\|_\Omega$, then $\|f(T)\| \le (1 + \sqrt{2}) \|f\|_\Omega$ for all
bounded analytic $f$ on $\Omega$. -/
theorem ransford_schwenninger_spectralSet_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) (Ω : TopologicalSpace.Opens ℂ) (hspec : spectrum ℂ T ⊆ (Ω : Set ℂ))
    (hrs : ∀ f : TauCeti.holomorphicFunctions Ω,
      BddAbove ((fun z ↦ ‖TauCeti.HolomorphicFunctions.extend f z‖) '' (Ω : Set ℂ)) →
      ∃ g : TauCeti.holomorphicFunctions Ω,
        BddAbove ((fun z ↦ ‖TauCeti.HolomorphicFunctions.extend g z‖) '' (Ω : Set ℂ)) ∧
        Complex.uniformNormOn (TauCeti.HolomorphicFunctions.extend g) (Ω : Set ℂ) ≤
          Complex.uniformNormOn (TauCeti.HolomorphicFunctions.extend f) (Ω : Set ℂ) ∧
        ‖TauCeti.holomorphicCalculusOn T Ω hspec f +
            (TauCeti.holomorphicCalculusOn T Ω hspec g).adjoint‖ ≤
          2 * Complex.uniformNormOn (TauCeti.HolomorphicFunctions.extend f) (Ω : Set ℂ))
    (f : TauCeti.holomorphicFunctions Ω)
    (hf_bdd : BddAbove ((fun z ↦ ‖TauCeti.HolomorphicFunctions.extend f z‖) '' (Ω : Set ℂ))) :
    ‖TauCeti.holomorphicCalculusOn T Ω hspec f‖ ≤
      (1 + Real.sqrt 2) *
        Complex.uniformNormOn (TauCeti.HolomorphicFunctions.extend f) (Ω : Set ℂ) := by
  let S_set : Set ℝ := {r : ℝ | ∃ h : TauCeti.holomorphicFunctions Ω,
    BddAbove ((fun z ↦ ‖TauCeti.HolomorphicFunctions.extend h z‖) '' (Ω : Set ℂ)) ∧
    Complex.uniformNormOn (TauCeti.HolomorphicFunctions.extend h) (Ω : Set ℂ) ≤ 1 ∧
      r = ‖TauCeti.holomorphicCalculusOn T Ω hspec h‖}
  have hS_ne : S_set.Nonempty := by
    have hz0 : ∀ z ∈ (Ω : Set ℂ),
        TauCeti.HolomorphicFunctions.extend (0 : TauCeti.holomorphicFunctions Ω) z = 0 :=
      fun z hz ↦ by rw [TauCeti.HolomorphicFunctions.extend_apply _ ⟨z, hz⟩]; rfl
    exact ⟨‖TauCeti.holomorphicCalculusOn T Ω hspec 0‖, 0,
      ⟨0, by rintro _ ⟨z, hz, rfl⟩; simp [hz0 z hz]⟩,
      Complex.uniformNormOn_le_of_forall_le zero_le_one fun z hz ↦ by simp [hz0 z hz], rfl⟩
  have hbdd_calc : BddAbove S_set := by
    obtain ⟨Γ, hΓ, hn, hw⟩ :=
      (spectrum.isCompact T).exists_cycle_windingNumber_eq_one Ω.isOpen hspec
    obtain ⟨R, hR⟩ := (TauCeti.Contour.Cycle.isCompact_trace Γ).exists_bound_of_continuousOn
      (TauCeti.Contour.Cycle.continuousOn_resolvent (TauCeti.Contour.Cycle.isIn_iff.mpr fun _ hz ↦
        spectrum.notMem_iff.mp (TauCeti.Contour.Cycle.isIn_iff.mp hΓ hz).2))
    refine ⟨‖(2 * Real.pi * Complex.I)⁻¹‖ *
      ((∑ γ ∈ FreeAbelianGroup.support Γ, |(FreeAbelianGroup.coeff γ Γ : ℝ)| *
        ∫ t in Ι γ.a γ.b, ‖deriv γ t‖) * (1 * R)), ?_⟩
    rintro _ ⟨h, hh_bdd, hh1, rfl⟩
    exact TauCeti.norm_holomorphicCalculusOn_le T Ω hspec h Γ hΓ hn hw (fun z hz ↦
      (Complex.norm_le_uniformNormOn_of_bddAbove hh_bdd
        (TauCeti.Contour.Cycle.isIn_iff.mp hΓ hz).1).trans hh1) hR
  let K : ℝ := sSup S_set
  have hK_nn : 0 ≤ K := by
    obtain ⟨_, h₀, hb₀, hu₀, rfl⟩ := hS_ne
    exact (norm_nonneg _).trans (le_csSup hbdd_calc ⟨h₀, hb₀, hu₀, rfl⟩)
  have hunit_bound : ∀ h : TauCeti.holomorphicFunctions Ω,
      BddAbove ((fun z ↦ ‖TauCeti.HolomorphicFunctions.extend h z‖) '' (Ω : Set ℂ)) →
      Complex.uniformNormOn (TauCeti.HolomorphicFunctions.extend h) (Ω : Set ℂ) ≤ 1 →
      ‖TauCeti.holomorphicCalculusOn T Ω hspec h‖ ≤ K := fun h hhb hh ↦
    le_csSup hbdd_calc ⟨h, hhb, hh, rfl⟩
  have hstep : ∀ h : TauCeti.holomorphicFunctions Ω,
      BddAbove ((fun z ↦ ‖TauCeti.HolomorphicFunctions.extend h z‖) '' (Ω : Set ℂ)) →
      Complex.uniformNormOn (TauCeti.HolomorphicFunctions.extend h) (Ω : Set ℂ) ≤ 1 →
      ‖TauCeti.holomorphicCalculusOn T Ω hspec h‖ ^ 4 ≤ 2 * K ^ 3 + K ^ 2 := by
    intro h hh_bdd hh1; obtain ⟨g, hg_bdd, hg_norm, hrs_sum⟩ := hrs h hh_bdd
    have hg1 := hg_norm.trans hh1
    let S := TauCeti.holomorphicCalculusOn T Ω hspec h
    let G := TauCeti.holomorphicCalculusOn T Ω hspec g
    have hid : S * S.adjoint * S * S.adjoint =
        S * (S + G.adjoint).adjoint * S * S.adjoint - (S * G * S) * S.adjoint := by
      rw [map_add, ContinuousLinearMap.adjoint_adjoint, mul_add, add_mul, add_mul]; abel
    have hnorm4 : ‖S‖ ^ 4 = ‖S * S.adjoint * S * S.adjoint‖ := by
      have h1 : ‖S * S.adjoint‖ = ‖S‖ * ‖S‖ := by
        rw [← ContinuousLinearMap.star_eq_adjoint]; exact CStarRing.norm_self_mul_star
      have hstar : star (S * S.adjoint) = S * S.adjoint := by
        rw [← ContinuousLinearMap.star_eq_adjoint, star_mul, star_star]
      have h2 : ‖(S * S.adjoint) * (S * S.adjoint)‖ = ‖S * S.adjoint‖ * ‖S * S.adjoint‖ := by
        nth_rw 2 [← hstar]; exact CStarRing.norm_self_mul_star
      rw [show S * S.adjoint * S * S.adjoint = (S * S.adjoint) * (S * S.adjoint) by
        simp only [mul_assoc], h2, h1]; ring
    have hS_le : ‖S‖ ≤ K := hunit_bound h hh_bdd hh1
    have hSadj_le : ‖S.adjoint‖ ≤ K := by rwa [ContinuousLinearMap.adjoint.norm_map]
    have hsum_le : ‖(S + G.adjoint).adjoint‖ ≤ 2 := by
      rw [ContinuousLinearMap.adjoint.norm_map]; exact hrs_sum.trans (by nlinarith)
    have hgh_pt : ∀ z ∈ (Ω : Set ℂ), ‖TauCeti.HolomorphicFunctions.extend (h * g * h) z‖ ≤ 1 := by
      intro z hz; rw [TauCeti.HolomorphicFunctions.extend_apply _ ⟨z, hz⟩]
      have hhz : ‖h.val ⟨z, hz⟩‖ ≤ 1 := by
        rw [← TauCeti.HolomorphicFunctions.extend_apply h ⟨z, hz⟩]
        exact (Complex.norm_le_uniformNormOn_of_bddAbove hh_bdd hz).trans hh1
      have hgz : ‖g.val ⟨z, hz⟩‖ ≤ 1 := by
        rw [← TauCeti.HolomorphicFunctions.extend_apply g ⟨z, hz⟩]
        exact (Complex.norm_le_uniformNormOn_of_bddAbove hg_bdd hz).trans hg1
      change ‖h.val ⟨z, hz⟩ * g.val ⟨z, hz⟩ * h.val ⟨z, hz⟩‖ ≤ 1; rw [norm_mul, norm_mul]
      exact (mul_le_mul (mul_le_mul hhz hgz (norm_nonneg _) (by norm_num)) hhz
        (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have hSGS_le : ‖S * G * S‖ ≤ K := by
      have hSGS_eq : S * G * S = TauCeti.holomorphicCalculusOn T Ω hspec (h * g * h) := by
        simp [S, G, map_mul]
      rw [hSGS_eq]
      exact hunit_bound (h * g * h) ⟨1, by rintro _ ⟨z, hz, rfl⟩; exact hgh_pt z hz⟩
        (Complex.uniformNormOn_le_of_forall_le zero_le_one hgh_pt)
    calc ‖S‖ ^ 4 = ‖S * (S + G.adjoint).adjoint * S * S.adjoint - (S * G * S) * S.adjoint‖ := by
          rw [hnorm4, hid]
      _ ≤ ‖S * (S + G.adjoint).adjoint * S * S.adjoint‖ + ‖(S * G * S) * S.adjoint‖ :=
          norm_sub_le _ _
      _ ≤ ‖S‖ * ‖(S + G.adjoint).adjoint‖ * ‖S‖ * ‖S.adjoint‖ + ‖S * G * S‖ * ‖S.adjoint‖ := by
          refine add_le_add ?_ (norm_mul_le _ _)
          exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
              (norm_nonneg _))) (norm_nonneg _))
      _ ≤ K * 2 * K * K + K * K := add_le_add
          (mul_le_mul (mul_le_mul (mul_le_mul hS_le hsum_le (norm_nonneg _) hK_nn) hS_le
            (norm_nonneg _) (by positivity)) hSadj_le (norm_nonneg _) (by positivity))
          (mul_le_mul hSGS_le hSadj_le (norm_nonneg _) hK_nn)
      _ = 2 * K ^ 3 + K ^ 2 := by ring
  have hK_le : K ≤ 1 + Real.sqrt 2 := by
    rcases hK_nn.eq_or_lt with hK0 | hK_pos
    · rw [← hK0]; positivity
    · have hK_root : K ≤ Real.sqrt (Real.sqrt (2 * K ^ 3 + K ^ 2)) := by
        refine csSup_le hS_ne ?_; rintro _ ⟨h, hh_bdd, hh1, rfl⟩
        have h2 : ‖TauCeti.holomorphicCalculusOn T Ω hspec h‖ ^ 2 ≤
            Real.sqrt (2 * K ^ 3 + K ^ 2) := by
          have hr := Real.sqrt_le_sqrt
            ((by ring : (‖TauCeti.holomorphicCalculusOn T Ω hspec h‖ ^ 2) ^ 2 =
              ‖TauCeti.holomorphicCalculusOn T Ω hspec h‖ ^ 4).le.trans (hstep h hh_bdd hh1))
          rwa [Real.sqrt_sq (sq_nonneg _)] at hr
        have hr' := Real.sqrt_le_sqrt h2; rwa [Real.sqrt_sq (norm_nonneg _)] at hr'
      have hsq1 := pow_le_pow_left₀ hK_nn hK_root 2
      rw [Real.sq_sqrt (Real.sqrt_nonneg _)] at hsq1
      have hsq2 := pow_le_pow_left₀ (sq_nonneg K) hsq1 2
      rw [Real.sq_sqrt (by positivity)] at hsq2
      have hK4 : K ^ 4 ≤ 2 * K ^ 3 + K ^ 2 := (show K ^ 4 = (K ^ 2) ^ 2 by ring) ▸ hsq2
      have hK2 : K ^ 2 ≤ 2 * K + 1 := le_of_mul_le_mul_left (by linarith) (pow_pos hK_pos 2)
      have hsqrt : K - 1 ≤ Real.sqrt 2 := by
        rcases le_or_gt (K - 1) 0 with hle | hgt
        · exact hle.trans (Real.sqrt_nonneg 2)
        · have hs := Real.sqrt_le_sqrt (by linarith : (K - 1) ^ 2 ≤ 2)
          rwa [Real.sqrt_sq hgt.le] at hs
      linarith
  let M : ℝ := Complex.uniformNormOn (TauCeti.HolomorphicFunctions.extend f) (Ω : Set ℂ)
  have hM_nn : 0 ≤ M := Complex.uniformNormOn_nonneg _ _
  rcases hM_nn.eq_or_lt with hM0 | hM_pos
  · have hf0 : f = 0 := by
      apply Subtype.ext; ext ⟨z, hz⟩
      have h0 := norm_le_zero_iff.mp
        ((Complex.norm_le_uniformNormOn_of_bddAbove hf_bdd hz).trans_eq hM0.symm)
      rwa [TauCeti.HolomorphicFunctions.extend_apply f ⟨z, hz⟩] at h0
    change ‖TauCeti.holomorphicCalculusOn T Ω hspec f‖ ≤ (1 + Real.sqrt 2) * M
    rw [hf0, map_zero, norm_zero, ← hM0, mul_zero]
  · let h : TauCeti.holomorphicFunctions Ω := ((M⁻¹ : ℝ) : ℂ) • f
    have hh_pt : ∀ z ∈ (Ω : Set ℂ), ‖TauCeti.HolomorphicFunctions.extend h z‖ ≤ 1 := fun z hz ↦ by
      rw [TauCeti.HolomorphicFunctions.extend_apply h ⟨z, hz⟩]
      change ‖((M⁻¹ : ℝ) : ℂ) * f.val ⟨z, hz⟩‖ ≤ 1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM_pos),
        ← TauCeti.HolomorphicFunctions.extend_apply f ⟨z, hz⟩]
      exact (inv_mul_le_iff₀ hM_pos).mpr
        (by simpa [M] using Complex.norm_le_uniformNormOn_of_bddAbove hf_bdd hz)
    have hnorm_h := (hunit_bound h ⟨1, by rintro _ ⟨z, hz, rfl⟩; exact hh_pt z hz⟩
      (Complex.uniformNormOn_le_of_forall_le zero_le_one hh_pt)).trans hK_le
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hM_pos)] at hnorm_h
    exact ((inv_mul_le_iff₀ hM_pos).mp hnorm_h).trans_eq (mul_comm _ _)

end AppendixA

end Papers.arxiv_2312_15546
