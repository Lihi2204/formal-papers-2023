module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinyi Guan and Velibor V. Mišić, "Randomized Robust Price Optimization", arXiv:2306.09659 (v2),
https://arxiv.org/abs/2306.09659v2. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2306_09659.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Concave Revenue Uncertainty Sets and Randomization-Proofness

This module formalizes the theory and benchmark examples for robust price optimization under
concave revenue function uncertainty sets:

1. **General randomization-proofness under concavity**: via Jensen's inequality on closed convex
   price sets, expected revenue under any integrable price distribution is bounded above by
   deterministic revenue at the expected price vector. This yields exact equality between
   randomized robust and deterministic robust optimal values both in extended reals (`EReal`,
   requiring no boundedness assumptions) and in `ℝ` (on closed convex price sets over integrable
   distributions, and on compact convex price sets over all probability distributions).
2. **Sharpness of concavity and price-set convexity**:
   - On `[1, 4]` with one concave linear-demand revenue $R_1(p) = p(10 - 2p)$ and one strictly
     convex log-log revenue $R_2(p) = p \cdot 10 p^{-2}$, the deterministic robust optimum equals
     $10 p' - 2 (p')^2 < 62/7$ at the unique crossing price $p' \in [1, 4]$ solving
     $10 - 2p' = 10 (p')^{-2}$, whereas a two-point price distribution on `{1, 5/2}` achieves
     worst-case expected revenue $62/7$, making the problem randomization-receptive.
   - On the non-convex finite price set `{5, 10}` with two concave linear-demand revenues
     $R_1(p) = p(10 - p)$ and $R_2(p) = p(4 - p/5)$, the deterministic robust optimum is $15$
     whereas the randomized robust optimum is $50/3$.
3. **Parametric concavity characterizations and demand-model specializations**:
   - Single-product linear demand ($\beta \ge 0$), single-product semi-log demand ($\beta \ge 0$
     and $\beta p \le 2$ on $P$), and single-product log-log demand ($0 \le \beta \le 1$ on
     $P \subseteq (0, \infty)$) yield concave revenue functions and randomization-proof RPO
     problems.
   - Multi-product linear demand with $M_{\beta,\gamma} = -u.\mathrm{linearMatrix}$
     ($R(p) = \alpha^\top p - p^\top M_{\beta,\gamma} p$) is concave on $\mathbb{R}^I$ if and
     only if $M_{\beta,\gamma} + M_{\beta,\gamma}^\top = -(u.\mathrm{linearMatrix} +
     u.\mathrm{linearMatrix}^\top)$ is positive semidefinite. When $\gamma_{i,j} = \gamma_{j,i}$
     so $M_{\beta,\gamma}$ is symmetric, this holds if and only if all eigenvalues of
     $M_{\beta,\gamma}$ are nonnegative ($\lambda_{\min}(M_{\beta,\gamma}) \ge 0$), yielding
     randomization-proofness; a two-product witness also shows asymmetric $M_{\beta,\gamma}$ with
     positive diagonal and eigenvalues can fail concavity when $M_{\beta,\gamma} +
     M_{\beta,\gamma}^\top \not\succeq 0$.

## Main declarations

- `integrableDistSet`, `drpoERealValue`, `rrpoERealValueOver`,
  `rrpoERealValue`, `twoPointProb`, `expectedRev_twoPointProb`.
- `expectedRev_le_eval_integral`,
  `rrpoERealValueOver_eq_drpoERealValue_of_concaveOn`,
  `rrpoERealValue_eq_drpoERealValue_of_concaveOn_compact`,
  `randomizationProof_of_concaveOn_closed`,
  `randomizationProof_of_concaveOn_compact`,
  `randomizationProof_of_concaveOn_compact_of_bddBelow`,
  `randomizationProof_of_concaveOn_compact_of_finite`,
  `randomizationProof_param_of_concaveOn_compact`,
  `randomizationProof_param_of_concaveOn_isCompact`: general concave randomization-proof
  theorems.
- `example1PriceSet`, `example1Rev1`, `example1Rev2`,
  `example1RevSet`, `example1CrossPrice`, `drpoValue_example1_eq`,
  `drpoValue_example1_lt`, `le_rrpoValue_example1`,
  `isRandomizationReceptive_example1`: sharpness of revenue concavity.
- `example2PriceFinset`, `example2Rev1`, `example2Rev2`,
  `example2RevSet`, `drpoValue_example2`, `rrpoDiscreteSetValue_example2`,
  `rrpoValue_example2`, `isRandomizationReceptive_example2`: sharpness of
  price-set convexity.
- `linearRevenue_eq_dotProduct_sub_negLinearMatrix`,
  `isHermitian_negLinearMatrix_iff`, `concaveOn_univ_linearRevenue_iff`,
  `concaveOn_univ_linearRevenue_iff_neg_posSemidef`,
  `concaveOn_univ_linearRevenue_iff_eigenvalues_nonneg`,
  `randomizationProof_singleLinear`, `randomizationProof_multiLinear`,
  `randomizationProof_multiLinear_of_eigenvalues_nonneg`,
  `randomizationProof_multiLinear_of_minEigenvalue_nonneg`,
  `randomizationProof_multiLinear_concrete_witness`,
  `randomizationProof_multiLinear_symm_offdiag_witness`,
  `not_concaveOn_linearRevenue_asymm_pos_diag`: single- and multi-product linear demand
  concavity, symmetric minimum-eigenvalue randomization-proofness, and asymmetric remark.
- `deriv2_singleSemiLog`, `concaveOn_semiLogRevenue_fin_one`,
  `randomizationProof_singleSemiLog_of_nonneg`, `deriv2_singleLogLog`,
  `concaveOn_logLogRevenue_fin_one`, `randomizationProof_singleLogLog`:
  single-product semi-log and log-log concavity and randomization-proofness.

## Source correspondence

Formalizes Section 4.1 (`subsec:benefits_concave`), `theorem:concave_revenue_function_set`,
Section EC.1.1 (`proof_theorem:concave_revenue_function_set`), the first two examples in
`subsec:examples_benefits_concave`, and the four demand-model examples in
`subsec:examples_benefits_concave_applications` of `arXiv:2306.09659v2`
(with `example:concave_strong_duality_fails` in `FinitePriceExtensions`).

## Formalization notes

In the multi-product linear demand example of `subsec:examples_benefits_concave_applications`
(lines 1932–1964 of `arXiv:2306.09659v2`), $M_{\beta,\gamma} = -u.\mathrm{linearMatrix}$ has
$\beta_i$ on the diagonal and $-\gamma_{i,j}$ off the diagonal, so
$R(p, u) = \alpha^\top p - p^\top M_{\beta,\gamma} p$
(`linearRevenue_eq_dotProduct_sub_negLinearMatrix`). Line 1950 defines $\lambda_{\min}(A)$ for
symmetric matrices $A$ ($\gamma_{i,j} = \gamma_{j,i}$, `isHermitian_negLinearMatrix_iff`), under
which $\lambda_{\min}(M_{\beta,\gamma}) \ge 0$ is equivalent to concavity
(`concaveOn_univ_linearRevenue_iff_eigenvalues_nonneg`) and implies randomization-proofness
(`randomizationProof_multiLinear_of_eigenvalues_nonneg`,
`randomizationProof_multiLinear_of_minEigenvalue_nonneg`). For general (possibly asymmetric)
$\gamma$, `concaveOn_univ_linearRevenue_iff` characterizes concavity via positive
semidefiniteness of the symmetric part $M_{\beta,\gamma} + M_{\beta,\gamma}^\top =
-(u.\mathrm{linearMatrix} + u.\mathrm{linearMatrix}^\top)$, and
`not_concaveOn_linearRevenue_asymm_pos_diag` confirms that symmetry cannot be dropped even when
diagonal entries and real eigenvalues are positive.
-/

@[expose] public section

namespace Papers.arxiv_2306_09659

open MeasureTheory
open scoped Matrix

/-- Two-point probability distribution $a \delta_x + b \delta_y$ supported on `P`, for nonnegative
weights `a, b` summing to `1`. -/
noncomputable def twoPointProb {X : Type*} [MeasurableSpace X] {P : Set X}
    (x y : P) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : ProbabilityMeasure P :=
  ⟨ENNReal.ofReal a • Measure.dirac x + ENNReal.ofReal b • Measure.dirac y,
    ⟨by
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
        smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]⟩⟩

/-- Expected revenue under `twoPointProb x y ha hb hab` equals the convex combination
$a g(x) + b g(y)$. -/
theorem expectedRev_twoPointProb {X : Type*} [MeasurableSpace X] {P : Set X}
    [MeasurableSingletonClass P] (x y : P) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (g : X → ℝ) : expectedRev (twoPointProb x y ha hb hab) g = a * g x.1 + b * g y.1 := by
  rw [expectedRev_def, twoPointProb, ProbabilityMeasure.coe_mk]
  have hint1 : Integrable (fun z : P ↦ g z.1) (ENNReal.ofReal a • Measure.dirac x) :=
    (integrable_dirac (eNorm_lt_top)).smul_measure ENNReal.ofReal_ne_top
  have hint2 : Integrable (fun z : P ↦ g z.1) (ENNReal.ofReal b • Measure.dirac y) :=
    (integrable_dirac (eNorm_lt_top)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb,
    smul_eq_mul, smul_eq_mul]

/-! ### Concave revenue uncertainty sets and Jensen's inequality -/

section GeneralBounds

/-- Extended-real deterministic robust optimal value
$\sup_{p \in P} \inf_{R \in \mathcal{R}} R(p) \in [-\infty, +\infty]$. -/
noncomputable def drpoERealValue {X : Type*} (P : Set X) (Rcal : Set (X → ℝ)) : EReal :=
  ⨆ p ∈ P, ⨅ R ∈ Rcal, (R p : EReal)

lemma drpoERealValue_def {X : Type*} (P : Set X) (Rcal : Set (X → ℝ)) :
    drpoERealValue P Rcal = ⨆ p ∈ P, ⨅ R ∈ Rcal, (R p : EReal) := rfl

/-- Extended-real randomized robust optimal value
$\sup_{F \in \mathcal{F}} \inf_{R \in \mathcal{R}} \int_P R(p)\, dF(p)$ over a distribution family
`ℱ`. -/
noncomputable def rrpoERealValueOver {X : Type*} [MeasurableSpace X] {P : Set X}
    (ℱ : Set (ProbabilityMeasure P)) (Rcal : Set (X → ℝ)) : EReal :=
  ⨆ F ∈ ℱ, ⨅ R ∈ Rcal, (expectedRev F R : EReal)

lemma rrpoERealValueOver_def {X : Type*} [MeasurableSpace X] {P : Set X}
    (ℱ : Set (ProbabilityMeasure P)) (Rcal : Set (X → ℝ)) :
    rrpoERealValueOver ℱ Rcal = ⨆ F ∈ ℱ, ⨅ R ∈ Rcal, (expectedRev F R : EReal) := rfl

/-- Extended-real randomized robust optimal value over all probability distributions on `P`. -/
noncomputable def rrpoERealValue {X : Type*} [MeasurableSpace X] (P : Set X)
    (Rcal : Set (X → ℝ)) : EReal :=
  rrpoERealValueOver (P := P) Set.univ Rcal

lemma rrpoERealValue_def {X : Type*} [MeasurableSpace X] (P : Set X) (Rcal : Set (X → ℝ)) :
    rrpoERealValue P Rcal = rrpoERealValueOver (P := P) Set.univ Rcal := rfl

/-- Uniform lower bound on `Rcal` transfers to `BddBelow` of expected revenues under `F`. -/
theorem bddBelow_expectedRev_of_forall_ge {X : Type*} [MeasurableSpace X] {P : Set X}
    {Rcal : Set (X → ℝ)} {m : ℝ} (hm : ∀ R ∈ Rcal, ∀ p ∈ P, m ≤ R p)
    {F : ProbabilityMeasure P} (hInt : ∀ R ∈ Rcal, Integrable (fun x : P ↦ R x.1) (F : Measure P)) :
    BddBelow ((fun R : X → ℝ ↦ expectedRev F R) '' Rcal) := by
  refine ⟨m, ?_⟩
  rintro _ ⟨R, hR, rfl⟩
  dsimp only; rw [expectedRev_def]
  calc
    m = ∫ _ : P, m ∂(F : Measure P) := by rw [integral_const, probReal_univ, one_smul]
    _ ≤ ∫ x : P, R x.1 ∂(F : Measure P) :=
      integral_mono (integrable_const m) (hInt R hR) fun x ↦ hm R hR x.1 x.2

/-- Expected revenue over any finite `Rcal` is bounded below under every probability measure `F`. -/
theorem bddBelow_expectedRev_of_finite {X : Type*} [MeasurableSpace X] {P : Set X}
    {Rcal : Set (X → ℝ)} (hfin : Rcal.Finite) (F : ProbabilityMeasure P) :
    BddBelow ((fun R : X → ℝ ↦ expectedRev F R) '' Rcal) :=
  (hfin.image _).bddBelow

end GeneralBounds

section GeneralConcave

variable {E : Type*} [NormedAddCommGroup E]

/-- The family of probability distributions `F` on `P` under which the price vector `x ↦ x.1` and
every revenue function `R ∈ Rcal` are Bochner integrable. -/
def integrableDistSet [MeasurableSpace E] (P : Set E) (Rcal : Set (E → ℝ)) :
    Set (ProbabilityMeasure P) :=
  {F : ProbabilityMeasure P |
    Integrable (fun x : P ↦ x.1) (F : Measure P) ∧
      ∀ R ∈ Rcal, Integrable (fun x : P ↦ R x.1) (F : Measure P)}

lemma integrableDistSet_def [MeasurableSpace E] (P : Set E) (Rcal : Set (E → ℝ)) :
    integrableDistSet P Rcal =
      {F : ProbabilityMeasure P |
        Integrable (fun x : P ↦ x.1) (F : Measure P) ∧
          ∀ R ∈ Rcal, Integrable (fun x : P ↦ R x.1) (F : Measure P)} := rfl

@[simp, grind =]
lemma mem_integrableDistSet_iff [MeasurableSpace E] {P : Set E} {Rcal : Set (E → ℝ)}
    {F : ProbabilityMeasure P} :
    F ∈ integrableDistSet P Rcal ↔
      Integrable (fun x : P ↦ x.1) (F : Measure P) ∧
        ∀ R ∈ Rcal, Integrable (fun x : P ↦ R x.1) (F : Measure P) := Iff.rfl

section JensenStep

variable [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]

private lemma integral_mem_of_convex {P : Set E} (hPc : IsClosed P) (hP_conv : Convex ℝ P)
    {F : ProbabilityMeasure P} (hInt : Integrable (fun x : P ↦ x.1) (F : Measure P)) :
    (∫ x : P, x.1 ∂(F : Measure P)) ∈ P :=
  hP_conv.integral_mem hPc (ae_of_all _ fun x ↦ x.2) hInt

/-- Jensen's inequality for expected revenue: if `P` is closed and convex and `R` is concave and
continuous on `P`, then expected revenue under `F` does not exceed `R` evaluated at the expected
price vector. -/
theorem expectedRev_le_eval_integral {P : Set E} (hPc : IsClosed P) {R : E → ℝ}
    (hconc : ConcaveOn ℝ P R) (hcont : ContinuousOn R P) {F : ProbabilityMeasure P}
    (hIntP : Integrable (fun x : P ↦ x.1) (F : Measure P))
    (hIntR : Integrable (fun x : P ↦ R x.1) (F : Measure P)) :
    expectedRev F R ≤ R (∫ x : P, x.1 ∂(F : Measure P)) := by
  rw [expectedRev_def]
  exact hconc.le_map_integral hcont hPc (ae_of_all _ fun x ↦ x.2) hIntP hIntR

end JensenStep

section MeasurableSpaceE

variable [MeasurableSpace E] [OpensMeasurableSpace E]

/-- Every Dirac probability distribution on `P` belongs to `integrableDistSet P Rcal`. -/
theorem diracProb_mem_integrableDistSet {P : Set E} {Rcal : Set (E → ℝ)} (p : P) :
    diracProb p ∈ integrableDistSet P Rcal := by
  rw [mem_integrableDistSet_iff, diracProb_def, ProbabilityMeasure.coe_mk]
  exact ⟨integrable_dirac (eNorm_lt_top), fun _ _ ↦ integrable_dirac (eNorm_lt_top)⟩

/-- On a compact price set `P`, if every revenue function `R ∈ Rcal` is continuous on `P`, then
every probability measure on `P` belongs to `integrableDistSet P Rcal`. -/
theorem integrableDistSet_eq_univ_of_isCompact {P : Set E} {Rcal : Set (E → ℝ)}
    (hPc : IsCompact P) (hcont : ∀ R ∈ Rcal, ContinuousOn R P) :
    integrableDistSet P Rcal = Set.univ := by
  have : CompactSpace P := isCompact_iff_compactSpace.mp hPc
  ext F
  simp only [mem_integrableDistSet_iff, Set.mem_univ, iff_true]
  exact ⟨continuous_subtype_val.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _),
    fun R hR ↦ (hcont R hR).domRestrict.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)⟩

end MeasurableSpaceE

section CompleteNormedSpace

variable [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- Extended-real randomization-proofness on any closed convex price set `P`: when every revenue
function in `Rcal` is concave and continuous on `P`, the RRPO optimal value over integrable price
distributions equals the DRPO optimal value without any boundedness hypotheses. -/
theorem rrpoERealValueOver_eq_drpoERealValue_of_concaveOn {P : Set E} (hPc : IsClosed P)
    (hP_conv : Convex ℝ P) {Rcal : Set (E → ℝ)} (hconc : ∀ R ∈ Rcal, ConcaveOn ℝ P R)
    (hcont : ∀ R ∈ Rcal, ContinuousOn R P) :
    rrpoERealValueOver (integrableDistSet P Rcal) Rcal = drpoERealValue P Rcal := by
  rw [rrpoERealValueOver_def, drpoERealValue_def]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun F hF ↦ ?_
    let pBar : E := ∫ x : P, x.1 ∂(F : Measure P)
    refine le_trans ?_ (le_iSup₂ (f := fun p _ ↦ ⨅ R ∈ Rcal, (R p : EReal)) pBar
      (integral_mem_of_convex hPc hP_conv hF.1))
    exact le_iInf₂ fun R hR ↦ iInf₂_le_of_le R hR <| EReal.coe_le_coe_iff.mpr
      (expectedRev_le_eval_integral hPc (hconc R hR) (hcont R hR) hF.1 (hF.2 R hR))
  · refine iSup₂_le fun p hp ↦ ?_
    refine le_trans ?_ (le_iSup₂ (f := fun F _ ↦ ⨅ R ∈ Rcal, (expectedRev F R : EReal))
      (diracProb ⟨p, hp⟩) (diracProb_mem_integrableDistSet ⟨p, hp⟩))
    exact le_iInf₂ fun R hR ↦ iInf₂_le_of_le R hR <| by rw [expectedRev_diracProb]

/-- Extended-real randomization-proofness on any compact convex price set `P` over all probability
distributions on `P`, requiring no lower-boundedness assumptions on `Rcal`. -/
theorem rrpoERealValue_eq_drpoERealValue_of_concaveOn_compact {P : Set E} (hPc : IsCompact P)
    (hP_conv : Convex ℝ P) {Rcal : Set (E → ℝ)} (hconc : ∀ R ∈ Rcal, ConcaveOn ℝ P R)
    (hcont : ∀ R ∈ Rcal, ContinuousOn R P) :
    rrpoERealValue P Rcal = drpoERealValue P Rcal := by
  rw [rrpoERealValue_def, ← integrableDistSet_eq_univ_of_isCompact hPc hcont]
  exact rrpoERealValueOver_eq_drpoERealValue_of_concaveOn hPc.isClosed hP_conv hconc hcont

/-- Randomization-proofness on a nonempty closed convex price set `P` over the integrable
distribution family `integrableDistSet P Rcal`, when every `R ∈ Rcal` is concave and continuous on
`P`, worst-case expected revenues are bounded below, and the deterministic worst-case revenue is
bounded above on `P`. -/
theorem randomizationProof_of_concaveOn_closed {P : Set E} (hP_ne : P.Nonempty)
    (hPc : IsClosed P) (hP_conv : Convex ℝ P) {Rcal : Set (E → ℝ)} (hR_ne : Rcal.Nonempty)
    (hconc : ∀ R ∈ Rcal, ConcaveOn ℝ P R) (hcont : ∀ R ∈ Rcal, ContinuousOn R P)
    (hBddBelow : ∀ F ∈ integrableDistSet P Rcal,
      BddBelow ((fun R : E → ℝ ↦ expectedRev F R) '' Rcal))
    (hBddAbove : BddAbove ((fun p ↦ sInf ((fun R : E → ℝ ↦ R p) '' Rcal)) '' P)) :
    IsRandomizationProof (drpoValue P Rcal)
      (rrpoValueOver P (integrableDistSet P Rcal) Rcal) := by
  rw [isRandomizationProof_iff]
  have hle_drpo : ∀ F ∈ integrableDistSet P Rcal,
      sInf ((fun R : E → ℝ ↦ expectedRev F R) '' Rcal) ≤ drpoValue P Rcal := by
    intro F hF
    let pBar : E := ∫ x : P, x.1 ∂(F : Measure P)
    have hInfLe : sInf ((fun R : E → ℝ ↦ expectedRev F R) '' Rcal) ≤
        sInf ((fun R : E → ℝ ↦ R pBar) '' Rcal) := by
      refine le_csInf (hR_ne.image _) ?_
      rintro _ ⟨R, hR, rfl⟩
      exact (csInf_le (hBddBelow F hF) ⟨R, hR, rfl⟩).trans
        (expectedRev_le_eval_integral hPc (hconc R hR) (hcont R hR) hF.1 (hF.2 R hR))
    rw [drpoValue_def]
    exact hInfLe.trans (le_csSup hBddAbove ⟨pBar, integral_mem_of_convex hPc hP_conv hF.1, rfl⟩)
  have hBddRR : BddAbove ((fun F : ProbabilityMeasure P ↦
      sInf ((fun R : E → ℝ ↦ expectedRev F R) '' Rcal)) '' integrableDistSet P Rcal) :=
    ⟨drpoValue P Rcal, by rintro _ ⟨F, hF, rfl⟩; exact hle_drpo F hF⟩
  refine le_antisymm ?_ (drpoValue_le_rrpoValueOver hP_ne diracProb_mem_integrableDistSet hBddRR)
  rcases hP_ne with ⟨p₀, hp₀⟩
  rw [rrpoValueOver_def]
  refine csSup_le ⟨_, diracProb ⟨p₀, hp₀⟩, diracProb_mem_integrableDistSet ⟨p₀, hp₀⟩, rfl⟩ ?_
  rintro _ ⟨F, hF, rfl⟩; exact hle_drpo F hF

/-- Randomization-proofness on a nonempty compact convex price set `P` over all probability
distributions on `P`, when every `R ∈ Rcal` is concave and continuous on `P` and worst-case
expected revenue is bounded below under each probability distribution. -/
theorem randomizationProof_of_concaveOn_compact {P : Set E} (hP_ne : P.Nonempty)
    (hPc : IsCompact P) (hP_conv : Convex ℝ P) {Rcal : Set (E → ℝ)} (hR_ne : Rcal.Nonempty)
    (hconc : ∀ R ∈ Rcal, ConcaveOn ℝ P R) (hcont : ∀ R ∈ Rcal, ContinuousOn R P)
    (hBddBelow : ∀ F : ProbabilityMeasure P,
      BddBelow ((fun R : E → ℝ ↦ expectedRev F R) '' Rcal)) :
    IsRandomizationProof (drpoValue P Rcal) (rrpoValue P Rcal) := by
  rcases hR_ne with ⟨R₀, hR₀⟩
  rcases (hPc.image_of_continuousOn (hcont R₀ hR₀)).bddAbove with ⟨M, hM⟩
  have hBddAbove : BddAbove ((fun p ↦ sInf ((fun R : E → ℝ ↦ R p) '' Rcal)) '' P) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have hset : ((fun R : E → ℝ ↦ R p) '' Rcal) =
        ((fun R : E → ℝ ↦ expectedRev (diracProb ⟨p, hp⟩) R) '' Rcal) := by
      ext r; simp only [Set.mem_image, expectedRev_diracProb]
    have hBddP : BddBelow ((fun R : E → ℝ ↦ R p) '' Rcal) := hset ▸ hBddBelow (diracProb ⟨p, hp⟩)
    exact (csInf_le hBddP ⟨R₀, hR₀, rfl⟩).trans (hM ⟨p, hp, rfl⟩)
  have hclosed := randomizationProof_of_concaveOn_closed hP_ne hPc.isClosed hP_conv ⟨R₀, hR₀⟩
    hconc hcont (fun F _ ↦ hBddBelow F) hBddAbove
  rwa [integrableDistSet_eq_univ_of_isCompact hPc hcont, ← rrpoValue_def] at hclosed

/-- Randomization-proofness on a nonempty compact convex price set `P` when `Rcal` is uniformly
bounded below on `P` and consists of concave continuous revenue functions. -/
theorem randomizationProof_of_concaveOn_compact_of_bddBelow {P : Set E} (hP_ne : P.Nonempty)
    (hPc : IsCompact P) (hP_conv : Convex ℝ P) {Rcal : Set (E → ℝ)} (hR_ne : Rcal.Nonempty)
    (hconc : ∀ R ∈ Rcal, ConcaveOn ℝ P R) (hcont : ∀ R ∈ Rcal, ContinuousOn R P)
    {m : ℝ} (hm : ∀ R ∈ Rcal, ∀ p ∈ P, m ≤ R p) :
    IsRandomizationProof (drpoValue P Rcal) (rrpoValue P Rcal) := by
  have : CompactSpace P := isCompact_iff_compactSpace.mp hPc
  refine randomizationProof_of_concaveOn_compact hP_ne hPc hP_conv hR_ne hconc hcont fun F ↦
    bddBelow_expectedRev_of_forall_ge hm fun R hR ↦
      (hcont R hR).domRestrict.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

/-- Randomization-proofness on a nonempty compact convex price set `P` for any nonempty finite set
`Rcal` of concave continuous revenue functions. -/
theorem randomizationProof_of_concaveOn_compact_of_finite {P : Set E} (hP_ne : P.Nonempty)
    (hPc : IsCompact P) (hP_conv : Convex ℝ P) {Rcal : Set (E → ℝ)} (hR_ne : Rcal.Nonempty)
    (hfin : Rcal.Finite) (hconc : ∀ R ∈ Rcal, ConcaveOn ℝ P R)
    (hcont : ∀ R ∈ Rcal, ContinuousOn R P) :
    IsRandomizationProof (drpoValue P Rcal) (rrpoValue P Rcal) :=
  randomizationProof_of_concaveOn_compact hP_ne hPc hP_conv hR_ne hconc hcont
    (bddBelow_expectedRev_of_finite hfin)

/-- Parametric randomization-proofness on a nonempty compact convex price set `P` when each
`p ↦ R p u` (`u ∈ U`) is concave and continuous on `P` and expected revenues are bounded below
over `U`. -/
theorem randomizationProof_param_of_concaveOn_compact {Θ : Type*} {P : Set E}
    (hP_ne : P.Nonempty) (hPc : IsCompact P) (hP_conv : Convex ℝ P) {U : Set Θ}
    (hU_ne : U.Nonempty) {R : E → Θ → ℝ} (hconc : ∀ u ∈ U, ConcaveOn ℝ P (fun p ↦ R p u))
    (hcont : ∀ u ∈ U, ContinuousOn (fun p ↦ R p u) P)
    (hBddBelow : ∀ F : ProbabilityMeasure P,
      BddBelow ((fun u ↦ expectedRev F (fun p ↦ R p u)) '' U)) :
    IsRandomizationProof (drpoParamValue P U R) (rrpoParamValue P U R) := by
  rw [drpoParamValue_eq_drpoValue_image, rrpoParamValue_eq_rrpoValue_image]
  refine randomizationProof_of_concaveOn_compact hP_ne hPc hP_conv (hU_ne.image _) ?_ ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩; exact hconc u hu
  · rintro _ ⟨u, hu, rfl⟩; exact hcont u hu
  · intro F; simpa only [Set.image_image] using hBddBelow F

/-- Parametric randomization-proofness on a nonempty compact convex price set `P` and nonempty
compact uncertainty set `U` when `R` is jointly continuous on `P ×ˢ U` and concave in `p` on `P`
for every `u ∈ U`. -/
theorem randomizationProof_param_of_concaveOn_isCompact {Θ : Type*} [TopologicalSpace Θ]
    {P : Set E} (hP_ne : P.Nonempty) (hPc : IsCompact P) (hP_conv : Convex ℝ P) {U : Set Θ}
    (hU_ne : U.Nonempty) (hUc : IsCompact U) {R : E → Θ → ℝ}
    (hconc : ∀ u ∈ U, ConcaveOn ℝ P (fun p ↦ R p u))
    (hcont : ContinuousOn (fun x : E × Θ ↦ R x.1 x.2) (P ×ˢ U)) :
    IsRandomizationProof (drpoParamValue P U R) (rrpoParamValue P U R) := by
  rcases ((hPc.prod hUc).image_of_continuousOn hcont).bddBelow with ⟨m, hm⟩
  rw [drpoParamValue_eq_drpoValue_image, rrpoParamValue_eq_rrpoValue_image]
  refine randomizationProof_of_concaveOn_compact_of_bddBelow hP_ne hPc hP_conv (hU_ne.image _)
    ?_ ?_ (m := m) ?_
  · rintro _ ⟨u, hu, rfl⟩; exact hconc u hu
  · rintro _ ⟨u, hu, rfl⟩
    exact hcont.comp (continuous_id.prodMk continuous_const).continuousOn fun p hp ↦ ⟨hp, hu⟩
  · rintro _ ⟨u, hu, rfl⟩ p hp; exact hm ⟨(p, u), ⟨hp, hu⟩, rfl⟩

end CompleteNormedSpace

end GeneralConcave

/-! ### Sharpness of revenue concavity: mixed linear/log-log counterexample on `[1, 4]` -/

section Example1NonConcave

/-- Candidate price interval `[1, 4]` for the mixed linear/log-log sharpness example. -/
def example1PriceSet : Set ℝ := Set.Icc 1 4
lemma example1PriceSet_def : example1PriceSet = Set.Icc 1 4 := rfl

/-- First revenue function $R_1(p) = p(10 - 2p)$, arising from linear demand $d_1(p) = 10 - 2p$. -/
def example1Rev1 (p : ℝ) : ℝ := p * (10 - 2 * p)
lemma example1Rev1_def (p : ℝ) : example1Rev1 p = p * (10 - 2 * p) := rfl

/-- Second revenue function $R_2(p) = p \cdot (10 p^{-2})$, arising from log-log demand
$d_2(p) = 10 p^{-2}$. -/
noncomputable def example1Rev2 (p : ℝ) : ℝ := p * (10 * p ^ (-2 : ℝ))
lemma example1Rev2_def (p : ℝ) : example1Rev2 p = p * (10 * p ^ (-2 : ℝ)) := rfl

/-- Two-function revenue uncertainty set `{example1Rev1, example1Rev2}`. -/
noncomputable def example1RevSet : Set (ℝ → ℝ) := {example1Rev1, example1Rev2}
lemma example1RevSet_def : example1RevSet = {example1Rev1, example1Rev2} := rfl

/-- `example1Rev1` coincides with single-product `linearRevenue` for `(α, β) = (10, 2)`. -/
theorem example1Rev1_eq_linearRevenue (p : ℝ) :
    example1Rev1 p = linearRevenue (DemandParams.single 10 2) (fun _ ↦ p) := by
  rw [example1Rev1_def, linearRevenue_single]; ring

/-- For nonzero prices `p ≠ 0`, `example1Rev2 p = 10 / p`. -/
theorem example1Rev2_eq_div {p : ℝ} (hp : p ≠ 0) : example1Rev2 p = 10 / p := by
  rw [example1Rev2_def, Real.rpow_neg_eq_inv_rpow]; norm_num; field_simp [hp]

/-- For strictly positive prices `p > 0`, `example1Rev2` coincides with single-product
`logLogRevenue` for `(α, β) = (log 10, 2)`. -/
theorem example1Rev2_eq_logLogRevenue {p : ℝ} (hp : 0 < p) :
    example1Rev2 p = logLogRevenue (DemandParams.single (Real.log 10) 2) (fun _ ↦ p) := by
  have hp0 : (0 : ℝ) < (fun _ : Fin 1 ↦ p) 0 := hp
  rw [logLogRevenue_single_eq_rpow _ _ hp0, Real.exp_log (by positivity), example1Rev2_def,
    sub_eq_add_neg, Real.rpow_add hp, Real.rpow_one]
  ring

/-- The candidate price set `[1, 4]` is convex. -/
theorem convex_example1PriceSet : Convex ℝ example1PriceSet := convex_Icc 1 4

/-- `example1Rev1` is concave on `example1PriceSet`. -/
theorem concaveOn_example1Rev1 : ConcaveOn ℝ example1PriceSet example1Rev1 := by
  refine ⟨convex_example1PriceSet, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [example1Rev1_def, smul_eq_mul]
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  nlinarith [sq_nonneg (x - y), mul_nonneg ha (show 0 ≤ 1 - a by linarith)]

/-- `example1Rev2` is convex on `example1PriceSet`. -/
theorem convexOn_example1Rev2 : ConvexOn ℝ example1PriceSet example1Rev2 := by
  refine ⟨convex_example1PriceSet, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy.1
  have hxy0 : 0 < a * x + b * y := by nlinarith [hx.1, hy.1]
  simp only [smul_eq_mul]
  rw [example1Rev2_eq_div hxy0.ne', example1Rev2_eq_div hx0.ne', example1Rev2_eq_div hy0.ne',
    div_le_iff₀ hxy0]
  have hid : (a * (10 / x) + b * (10 / y)) * (a * x + b * y) - 10 =
      10 * a * b * (x - y) ^ 2 / (x * y) + 10 * ((a + b) ^ 2 - 1) := by
    field_simp [hx0.ne', hy0.ne']; ring
  have hsq : (a + b) ^ 2 - 1 = 0 := by rw [hab]; norm_num
  have hpos : 0 ≤ 10 * a * b * (x - y) ^ 2 / (x * y) := by positivity
  linarith

/-- `example1Rev2` is not concave on `example1PriceSet`. -/
theorem not_concaveOn_example1Rev2 : ¬ ConcaveOn ℝ example1PriceSet example1Rev2 := by
  intro hconc
  have hmid := hconc.2 (⟨le_rfl, by norm_num⟩ : (1 : ℝ) ∈ example1PriceSet)
    (⟨by norm_num, le_rfl⟩ : (4 : ℝ) ∈ example1PriceSet)
    (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  rw [show (1 / 2 : ℝ) * 1 + (1 / 2) * 4 = 5 / 2 by norm_num, example1Rev2_eq_div (by norm_num),
    example1Rev2_eq_div (by norm_num), example1Rev2_eq_div (by norm_num)] at hmid
  norm_num at hmid

private lemma example1_demand_diff_eq (p : ℝ) (hp : p ≠ 0) :
    (10 - 2 * p) - 10 * p ^ (-2 : ℝ) = (10 * p ^ 2 - 2 * p ^ 3 - 10) / p ^ 2 := by
  rw [Real.rpow_neg_eq_inv_rpow]; norm_num; field_simp [hp]

private lemma strictMonoOn_example1_demand_diff :
    StrictMonoOn (fun p : ℝ ↦ (10 - 2 * p) - 10 * p ^ (-2 : ℝ)) (Set.Icc 1 2) := by
  intro x hx y hy hxy; dsimp only
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy.1
  rw [example1_demand_diff_eq x hx0.ne', example1_demand_diff_eq y hy0.ne',
    div_lt_div_iff₀ (sq_pos_of_pos hx0) (sq_pos_of_pos hy0)]
  have hfactor : (10 * y ^ 2 - 2 * y ^ 3 - 10) * x ^ 2 - (10 * x ^ 2 - 2 * x ^ 3 - 10) * y ^ 2 =
      (y - x) * (10 * (x + y) - 2 * x ^ 2 * y ^ 2) := by ring
  have hinner : 0 < 10 * (x + y) - 2 * x ^ 2 * y ^ 2 := by
    have h0 : 0 ≤ x * y := mul_nonneg hx0.le hy0.le
    rcases le_total (x * y) 3 with h3 | h3
    · nlinarith [hx.1, hy.1]
    · rcases le_total (x * y) (7 / 2) with h35 | h35
      · nlinarith [hx.1, hy.2, hy.1, hx.2]
      · have h4 : x * y ≤ 4 := by nlinarith [hx.1, hx.2, hy.1, hy.2]
        have hx175 : 7 / 4 ≤ x := by nlinarith [hx.1, hy.2]
        have hy175 : 7 / 4 ≤ y := by nlinarith [hy.1, hx.2]
        linarith [show x ^ 2 * y ^ 2 ≤ 16 by nlinarith]
  linarith [mul_pos (sub_pos.mpr hxy) hinner]

private lemma le_two_of_mem_example1_of_demand_eq {q : ℝ} (hq : q ∈ example1PriceSet)
    (heq : 10 - 2 * q = 10 * q ^ (-2 : ℝ)) : q ≤ 2 := by
  by_contra hgt; push Not at hgt
  have hq0 : 0 < q := by linarith
  have hpos : 0 < (10 - 2 * q) - 10 * q ^ (-2 : ℝ) := by
    rw [example1_demand_diff_eq q hq0.ne']
    refine div_pos ?_ (sq_pos_of_pos hq0)
    by_cases hq3 : q ≤ 3
    · nlinarith [hq.2, sq_nonneg (q - 2)]
    · push Not at hq3; nlinarith [hq.2, sq_nonneg (q - 3), sq_nonneg (4 - q)]
  linarith [sub_eq_zero.mpr heq]

/-- There exists a unique price `p' ∈ [1, 4]` at which linear demand `10 - 2p'` equals log-log
demand `10 (p')^{-2}`. -/
theorem existsUnique_example1CrossPrice :
    ∃! p : ℝ, p ∈ example1PriceSet ∧ 10 - 2 * p = 10 * p ^ (-2 : ℝ) := by
  let g : ℝ → ℝ := fun p ↦ (10 - 2 * p) - 10 * p ^ (-2 : ℝ)
  have hg_cont : ContinuousOn g (Set.Icc (11378 / 10000 : ℝ) (11379 / 10000)) :=
    (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).sub
      (continuousOn_const.mul
        (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (by linarith [hx.1])))
  have hg_lo : g (11378 / 10000) < 0 := by
    dsimp only [g]; rw [example1_demand_diff_eq _ (by norm_num)]; norm_num
  have hg_hi : 0 < g (11379 / 10000) := by
    dsimp only [g]; rw [example1_demand_diff_eq _ (by norm_num)]; norm_num
  rcases intermediate_value_Icc (by norm_num) hg_cont ⟨hg_lo.le, hg_hi.le⟩ with
    ⟨p₀, hp₀_sub, hp₀_zero⟩
  have hp₀_mem : p₀ ∈ example1PriceSet := ⟨by linarith [hp₀_sub.1], by linarith [hp₀_sub.2]⟩
  refine ⟨p₀, ⟨hp₀_mem, sub_eq_zero.mp hp₀_zero⟩, ?_⟩
  rintro q ⟨hq_mem, hq_eq⟩
  exact strictMonoOn_example1_demand_diff.injOn
    ⟨hq_mem.1, le_two_of_mem_example1_of_demand_eq hq_mem hq_eq⟩
    ⟨hp₀_mem.1, by linarith [hp₀_sub.2]⟩ ((sub_eq_zero.mpr hq_eq).trans hp₀_zero.symm)

/-- The unique demand-crossing price `p' ∈ [1, 4]` satisfying `10 - 2p' = 10 (p')^{-2}`. -/
noncomputable def example1CrossPrice : ℝ := existsUnique_example1CrossPrice.exists.choose

/-- `example1CrossPrice` lies in `[1, 4]` and equates `10 - 2p'` and `10 (p')^{-2}`. -/
theorem example1CrossPrice_spec :
    example1CrossPrice ∈ example1PriceSet ∧
      10 - 2 * example1CrossPrice = 10 * example1CrossPrice ^ (-2 : ℝ) :=
  existsUnique_example1CrossPrice.exists.choose_spec

/-- Uniqueness of `example1CrossPrice` in `[1, 4]`. -/
theorem example1CrossPrice_unique {q : ℝ} (hq : q ∈ example1PriceSet)
    (heq : 10 - 2 * q = 10 * q ^ (-2 : ℝ)) : q = example1CrossPrice :=
  existsUnique_example1CrossPrice.unique ⟨hq, heq⟩ example1CrossPrice_spec

/-- Tight rational enclosure `1.1378 < example1CrossPrice < 1.1379`. -/
theorem example1CrossPrice_bounds :
    11378 / 10000 < example1CrossPrice ∧ example1CrossPrice < 11379 / 10000 := by
  let g : ℝ → ℝ := fun p ↦ (10 - 2 * p) - 10 * p ^ (-2 : ℝ)
  have hg_p : g example1CrossPrice = 0 := sub_eq_zero.mpr example1CrossPrice_spec.2
  have hp_Icc : example1CrossPrice ∈ Set.Icc (1 : ℝ) 2 :=
    ⟨example1CrossPrice_spec.1.1,
      le_two_of_mem_example1_of_demand_eq example1CrossPrice_spec.1 example1CrossPrice_spec.2⟩
  constructor
  · by_contra hle; push Not at hle
    have hlo : g (11378 / 10000) < 0 := by
      dsimp only [g]; rw [example1_demand_diff_eq _ (by norm_num)]; norm_num
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hg_p; linarith
    · linarith [strictMonoOn_example1_demand_diff hp_Icc ⟨by norm_num, by norm_num⟩ hlt]
  · by_contra hge; push Not at hge
    have hhi : 0 < g (11379 / 10000) := by
      dsimp only [g]; rw [example1_demand_diff_eq _ (by norm_num)]; norm_num
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [← heq] at hg_p; linarith
    · linarith [strictMonoOn_example1_demand_diff ⟨by norm_num, by norm_num⟩ hp_Icc hlt]

/-- Exact DRPO optimal value for `example1PriceSet` and `example1RevSet`:
$Z^*_{\mathrm{DR}} = 10 p' - 2 (p')^2$ where $p' = \mathrm{example1CrossPrice}$. -/
theorem drpoValue_example1_eq :
    drpoValue example1PriceSet example1RevSet =
      10 * example1CrossPrice - 2 * example1CrossPrice ^ 2 := by
  have hp' := example1CrossPrice_spec
  have hp'_bounds := example1CrossPrice_bounds
  have hp'_pos : 0 < example1CrossPrice := lt_of_lt_of_le zero_lt_one hp'.1.1
  have hR_eq : example1Rev1 example1CrossPrice = example1Rev2 example1CrossPrice := by
    rw [example1Rev1_def, example1Rev2_def, hp'.2]
  have hval : example1Rev1 example1CrossPrice =
      10 * example1CrossPrice - 2 * example1CrossPrice ^ 2 := by rw [example1Rev1_def]; ring
  have hpair : ∀ p : ℝ, sInf ((fun R : ℝ → ℝ ↦ R p) '' example1RevSet) =
      min (example1Rev1 p) (example1Rev2 p) := fun p ↦ by
    rw [example1RevSet_def, Set.image_pair, csInf_pair]
  have hub : ∀ p ∈ example1PriceSet, sInf ((fun R : ℝ → ℝ ↦ R p) '' example1RevSet) ≤
      10 * example1CrossPrice - 2 * example1CrossPrice ^ 2 := by
    intro p hp; rw [hpair p, ← hval]
    rcases le_total p example1CrossPrice with hle | hge
    · refine (min_le_left _ _).trans ?_
      rw [example1Rev1_def, example1Rev1_def]; nlinarith [hp.1, hp'_bounds.2]
    · refine (min_le_right _ _).trans ?_
      rw [hR_eq, example1Rev2_eq_div (lt_of_lt_of_le zero_lt_one hp.1).ne',
        example1Rev2_eq_div hp'_pos.ne']
      exact div_le_div_of_nonneg_left (by positivity) hp'_pos hge
  rw [drpoValue_def]
  refine le_antisymm (csSup_le ⟨_, 1, ⟨le_rfl, by norm_num⟩, rfl⟩
    fun _ ⟨p, hp, hEq⟩ ↦ hEq ▸ hub p hp) ?_
  refine le_csSup ⟨10 * example1CrossPrice - 2 * example1CrossPrice ^ 2,
    by rintro _ ⟨p, hp, rfl⟩; exact hub p hp⟩ ⟨example1CrossPrice, hp'.1, ?_⟩
  dsimp only; rw [hpair, ← hR_eq, min_self, hval]

/-- In the mixed linear/log-log example, the DRPO optimal value satisfies
$Z^*_{\mathrm{DR}} < 62/7$. -/
theorem drpoValue_example1_lt : drpoValue example1PriceSet example1RevSet < 62 / 7 := by
  rw [drpoValue_example1_eq]
  nlinarith [example1CrossPrice_bounds.1, example1CrossPrice_bounds.2]

/-- Two-point randomized pricing distribution on `[1, 4]` assigning probability `17/21` to price
`1` and `4/21` to price `5/2`. -/
noncomputable def example1Prob : ProbabilityMeasure example1PriceSet :=
  twoPointProb ⟨1, ⟨le_rfl, by norm_num⟩⟩ ⟨5 / 2, ⟨by norm_num, by norm_num⟩⟩
    (by positivity : (0 : ℝ) ≤ 17 / 21) (by positivity : (0 : ℝ) ≤ 4 / 21) (by norm_num)

/-- Expected revenue of `example1Rev1` under `example1Prob` equals `62 / 7`. -/
theorem expectedRev_example1Prob_rev1 : expectedRev example1Prob example1Rev1 = 62 / 7 := by
  rw [example1Prob, expectedRev_twoPointProb]; simp only [example1Rev1_def]; norm_num

/-- Expected revenue of `example1Rev2` under `example1Prob` equals `62 / 7`. -/
theorem expectedRev_example1Prob_rev2 : expectedRev example1Prob example1Rev2 = 62 / 7 := by
  rw [example1Prob, expectedRev_twoPointProb]
  change (17 / 21 : ℝ) * example1Rev2 1 + (4 / 21 : ℝ) * example1Rev2 (5 / 2) = 62 / 7
  rw [example1Rev2_eq_div (by norm_num), example1Rev2_eq_div (by norm_num)]; norm_num

/-- The RRPO optimal value in the mixed linear/log-log example is at least `62 / 7`. -/
theorem le_rrpoValue_example1 : 62 / 7 ≤ rrpoValue example1PriceSet example1RevSet := by
  have hPc : IsCompact example1PriceSet := isCompact_Icc
  have : CompactSpace example1PriceSet := isCompact_iff_compactSpace.mp hPc
  have hc1 : Continuous example1Rev1 :=
    continuous_id.mul (continuous_const.sub (continuous_const.mul continuous_id))
  have hBddRR : BddAbove ((fun F : ProbabilityMeasure example1PriceSet ↦
      sInf ((fun R : ℝ → ℝ ↦ expectedRev F R) '' example1RevSet)) '' Set.univ) := by
    refine ⟨sSup (example1Rev1 '' example1PriceSet), ?_⟩
    rintro _ ⟨F, _, rfl⟩; dsimp only
    rw [example1RevSet_def, Set.image_pair, csInf_pair]
    exact (min_le_left _ _).trans <| expectedRev_le_sSup F (hPc.image hc1).bddAbove
      ((hc1.comp continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  rw [rrpoValue_def, rrpoValueOver_def]
  refine le_trans ?_ (le_csSup hBddRR ⟨example1Prob, Set.mem_univ _, rfl⟩)
  dsimp only
  rw [example1RevSet_def, Set.image_pair, csInf_pair, expectedRev_example1Prob_rev1,
    expectedRev_example1Prob_rev2, min_self]

/-- The mixed linear/log-log RPO problem on `[1, 4]` is randomization-receptive:
$Z^*_{\mathrm{DR}} < 62/7 \le Z^*_{\mathrm{RR}}$. -/
theorem isRandomizationReceptive_example1 :
    IsRandomizationReceptive (drpoValue example1PriceSet example1RevSet)
      (rrpoValue example1PriceSet example1RevSet) :=
  drpoValue_example1_lt.trans_le le_rrpoValue_example1

end Example1NonConcave

/-! ### Sharpness of price-set convexity: discrete two-price counterexample `{5, 10}` -/

section Example2NonConvex

/-- Two-element candidate price set `{5, 10}` for the non-convex price-set example. -/
noncomputable def example2PriceFinset : Finset ℝ := {5, 10}
lemma example2PriceFinset_def : example2PriceFinset = ({5, 10} : Finset ℝ) := rfl

/-- First linear-demand revenue function $R_1(p) = p(10 - p)$. -/
def example2Rev1 (p : ℝ) : ℝ := p * (10 - p)
lemma example2Rev1_def (p : ℝ) : example2Rev1 p = p * (10 - p) := rfl

/-- Second linear-demand revenue function $R_2(p) = p(4 - \frac{1}{5} p)$. -/
noncomputable def example2Rev2 (p : ℝ) : ℝ := p * (4 - (1 / 5) * p)
lemma example2Rev2_def (p : ℝ) : example2Rev2 p = p * (4 - (1 / 5) * p) := rfl

/-- Two-function concave revenue uncertainty set `{example2Rev1, example2Rev2}`. -/
noncomputable def example2RevSet : Set (ℝ → ℝ) := {example2Rev1, example2Rev2}
lemma example2RevSet_def : example2RevSet = {example2Rev1, example2Rev2} := rfl

/-- `example2Rev1` is concave on all of `ℝ`. -/
theorem concaveOn_example2Rev1 : ConcaveOn ℝ Set.univ example2Rev1 := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [example2Rev1_def, smul_eq_mul]
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  nlinarith [sq_nonneg (x - y), mul_nonneg ha (show 0 ≤ 1 - a by linarith)]

/-- `example2Rev2` is concave on all of `ℝ`. -/
theorem concaveOn_example2Rev2 : ConcaveOn ℝ Set.univ example2Rev2 := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [example2Rev2_def, smul_eq_mul]
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  nlinarith [sq_nonneg (x - y), mul_nonneg ha (show 0 ≤ 1 - a by linarith)]

/-- The discrete price set `{5, 10}` is not convex in `ℝ`. -/
theorem not_convex_example2PriceSet : ¬ Convex ℝ (example2PriceFinset : Set ℝ) := by
  intro hconv
  have h5 : (5 : ℝ) ∈ (example2PriceFinset : Set ℝ) := by simp [example2PriceFinset_def]
  have h10 : (10 : ℝ) ∈ (example2PriceFinset : Set ℝ) := by simp [example2PriceFinset_def]
  have hmid := hconv h5 h10 (by positivity : (0 : ℝ) ≤ 1 / 2)
    (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [example2PriceFinset_def, Finset.coe_insert, Finset.coe_singleton, smul_eq_mul,
    Set.mem_insert_iff, Set.mem_singleton_iff] at hmid
  norm_num at hmid

/-- Exact DRPO optimal value $Z^*_{\mathrm{DR}} = 15$ on `{5, 10}` for `example2RevSet`. -/
theorem drpoValue_example2 : drpoValue (example2PriceFinset : Set ℝ) example2RevSet = 15 := by
  rw [drpoValue_def, example2PriceFinset_def, Finset.coe_insert, Finset.coe_singleton,
    Set.image_pair, example2RevSet_def, Set.image_pair, Set.image_pair, csInf_pair, csInf_pair,
    csSup_pair, example2Rev1_def, example2Rev1_def, example2Rev2_def, example2Rev2_def]
  norm_num

/-- Optimal discrete randomized pricing weights `(2/3, 1/3)` on `{5, 10}`. -/
noncomputable def example2OptWeight (p : ℝ) : ℝ :=
  if p = 5 then 2 / 3 else if p = 10 then 1 / 3 else 0
lemma example2OptWeight_def (p : ℝ) :
    example2OptWeight p = if p = 5 then 2 / 3 else if p = 10 then 1 / 3 else 0 := rfl

/-- `example2OptWeight` lies in the unit simplex over `example2PriceFinset`. -/
theorem isSimplexWeightOn_example2OptWeight :
    example2PriceFinset.IsSimplexWeightOn example2OptWeight := by
  refine ⟨fun p _ ↦ ?_, ?_⟩
  · rw [example2OptWeight_def]; split_ifs <;> positivity
  · rw [example2PriceFinset_def, Finset.sum_pair (by norm_num), example2OptWeight_def,
      example2OptWeight_def]; norm_num

/-- Exact discrete RRPO-D optimal value $Z^*_{\mathrm{RR}} = 50 / 3$ on `{5, 10}`. -/
theorem rrpoDiscreteSetValue_example2 :
    rrpoDiscreteSetValue example2PriceFinset example2RevSet = 50 / 3 := by
  have hBdd := bddAbove_rrpoDiscreteSetValue example2PriceFinset example2RevSet
  rw [rrpoDiscreteSetValue_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, example2OptWeight, isSimplexWeightOn_example2OptWeight, rfl⟩ ?_
    rintro _ ⟨π, hπ, rfl⟩; dsimp only
    rw [example2RevSet_def, Set.image_pair, csInf_pair, example2PriceFinset_def,
      Finset.sum_pair (by norm_num), Finset.sum_pair (by norm_num)]
    simp only [example2Rev1_def, example2Rev2_def]
    have hsum : π 5 + π 10 = 1 := by
      have h := hπ.2; rwa [example2PriceFinset_def, Finset.sum_pair (by norm_num)] at h
    linarith [min_le_left (5 * (10 - 5) * π 5 + 10 * (10 - 10) * π 10)
        (5 * (4 - 1 / 5 * 5) * π 5 + 10 * (4 - 1 / 5 * 10) * π 10),
      min_le_right (5 * (10 - 5) * π 5 + 10 * (10 - 10) * π 10)
        (5 * (4 - 1 / 5 * 5) * π 5 + 10 * (4 - 1 / 5 * 10) * π 10)]
  · refine le_trans ?_ (le_csSup hBdd ⟨example2OptWeight, isSimplexWeightOn_example2OptWeight, rfl⟩)
    dsimp only
    rw [example2RevSet_def, Set.image_pair, csInf_pair, example2PriceFinset_def,
      Finset.sum_pair (by norm_num), Finset.sum_pair (by norm_num)]
    simp only [example2OptWeight_def, example2Rev1_def, example2Rev2_def]
    norm_num

/-- Exact measure-valued RRPO optimal value $Z^*_{\mathrm{RR}} = 50 / 3$ on `{5, 10}`. -/
theorem rrpoValue_example2 : rrpoValue (example2PriceFinset : Set ℝ) example2RevSet = 50 / 3 := by
  rw [rrpoValue_finset_eq_rrpoDiscreteSetValue, rrpoDiscreteSetValue_example2]

/-- The two-price linear-demand RPO problem on `{5, 10}` is randomization-receptive:
$Z^*_{\mathrm{DR}} = 15 < 50/3 = Z^*_{\mathrm{RR}}$. -/
theorem isRandomizationReceptive_example2 :
    IsRandomizationReceptive (drpoValue (example2PriceFinset : Set ℝ) example2RevSet)
      (rrpoValue (example2PriceFinset : Set ℝ) example2RevSet) := by
  rw [isRandomizationReceptive_iff, drpoValue_example2, rrpoValue_example2]; norm_num

end Example2NonConvex

/-! ### Linear demand concavity, symmetric eigenvalue theorem, and asymmetric witness -/

private lemma univ_erase_fin_one : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by
  ext j; fin_cases j; simp

private lemma univ_erase_fin_two_zero : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
private lemma univ_erase_fin_two_one : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide

section LinearDemandModels

/-- Exact Jensen gap identity for multi-product linear revenue: for `a + b = 1`,
$R(a p + b q, u) - (a R(p, u) + b R(q, u)) = - a b (p - q)^\top M_{\beta,\gamma} (p - q)$. -/
theorem linearRevenue_combo_sub {I : ℕ} (u : DemandParams I) (p q : Fin I → ℝ)
    {a b : ℝ} (hab : a + b = 1) :
    linearRevenue u (a • p + b • q) - (a * linearRevenue u p + b * linearRevenue u q) =
      -(a * b) * dotProduct (p - q) (u.linearMatrix.mulVec (p - q)) := by
  simp only [linearRevenue_eq_dotProduct_add_quad, dotProduct_add, dotProduct_smul,
    Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, smul_dotProduct, dotProduct_sub,
    Matrix.mulVec_sub, sub_dotProduct, smul_eq_mul]
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq; ring

private lemma quad_symm_eq_two_mul {I : ℕ} (M : Matrix (Fin I) (Fin I) ℝ) (v : Fin I → ℝ) :
    dotProduct v ((-(M + Mᵀ)).mulVec v) = 2 * dotProduct v ((-M).mulVec v) := by
  have htr : dotProduct v (Mᵀ.mulVec v) = dotProduct v (M.mulVec v) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  simp only [Matrix.neg_mulVec, Matrix.add_mulVec, dotProduct_neg, dotProduct_add, htr]; ring

/-- Multi-product linear revenue `linearRevenue u` is concave on `ℝ^I` if and only if the negated
symmetrized interaction matrix `-(u.linearMatrix + u.linearMatrixᵀ)` is positive semidefinite. -/
theorem concaveOn_univ_linearRevenue_iff {I : ℕ} (u : DemandParams I) :
    ConcaveOn ℝ Set.univ (linearRevenue u) ↔
      (-(u.linearMatrix + u.linearMatrixᵀ)).PosSemidef := by
  constructor
  · intro hconc
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (by ext i j; simp [Matrix.transpose_apply, add_comm]) fun v ↦ ?_
    have hmid := hconc.2 (Set.mem_univ v) (Set.mem_univ 0)
      (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hgap := linearRevenue_combo_sub u v 0 (a := 1 / 2) (b := 1 / 2) (by norm_num)
    simp only [smul_zero, add_zero, sub_zero, smul_eq_mul, star_trivial] at hmid hgap ⊢
    rw [quad_symm_eq_two_mul, Matrix.neg_mulVec, dotProduct_neg]
    linarith
  · intro hpsd
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hgap := linearRevenue_combo_sub u x y hab
    have hnonneg := hpsd.dotProduct_mulVec_nonneg (x - y)
    simp only [star_trivial] at hnonneg
    rw [quad_symm_eq_two_mul, Matrix.neg_mulVec, dotProduct_neg] at hnonneg
    simp only [smul_eq_mul] at *
    nlinarith [mul_nonneg ha hb]

/-- When `u.linearMatrix` is symmetric, `linearRevenue u` is concave on `ℝ^I` if and only if
`-u.linearMatrix` is positive semidefinite. -/
theorem concaveOn_univ_linearRevenue_iff_neg_posSemidef {I : ℕ} {u : DemandParams I}
    (hSymm : u.linearMatrix.IsSymm) :
    ConcaveOn ℝ Set.univ (linearRevenue u) ↔ (-u.linearMatrix).PosSemidef := by
  rw [concaveOn_univ_linearRevenue_iff]
  constructor
  · intro h
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hSymm.neg fun v ↦ ?_
    have hv := h.dotProduct_mulVec_nonneg v
    simp only [star_trivial] at hv ⊢
    rw [quad_symm_eq_two_mul] at hv; linarith
  · intro h
    have heq : -(u.linearMatrix + u.linearMatrixᵀ) = (-u.linearMatrix) + (-u.linearMatrix)ᵀ := by
      ext i j; simp [Matrix.transpose_apply, add_comm]
    rw [heq]; exact h.add h.transpose

/-- On any convex price set `P ⊆ ℝ^I`, positive semidefiniteness of
`-(u.linearMatrix + u.linearMatrixᵀ)` implies concavity of `linearRevenue u` on `P`. -/
theorem concaveOn_linearRevenue_of_neg_symm_posSemidef {I : ℕ} {P : Set (Fin I → ℝ)}
    (hP : Convex ℝ P) {u : DemandParams I}
    (hpsd : (-(u.linearMatrix + u.linearMatrixᵀ)).PosSemidef) :
    ConcaveOn ℝ P (linearRevenue u) :=
  ((concaveOn_univ_linearRevenue_iff u).mpr hpsd).subset (Set.subset_univ P) hP

/-- On any convex price set `P ⊆ ℝ^I`, positive semidefiniteness of `-u.linearMatrix` implies
concavity of `linearRevenue u` on `P`. -/
theorem concaveOn_linearRevenue_of_neg_posSemidef {I : ℕ} {P : Set (Fin I → ℝ)}
    (hP : Convex ℝ P) {u : DemandParams I} (hpsd : (-u.linearMatrix).PosSemidef) :
    ConcaveOn ℝ P (linearRevenue u) := by
  refine concaveOn_linearRevenue_of_neg_symm_posSemidef hP ?_
  have heq : -(u.linearMatrix + u.linearMatrixᵀ) = (-u.linearMatrix) + (-u.linearMatrix)ᵀ := by
    ext i j; simp [Matrix.transpose_apply, add_comm]
  rw [heq]; exact hpsd.add hpsd.transpose

/-- Single-product linear revenue formula $R(p, u) = \alpha_0 p_0 - \beta_0 p_0^2$ for any
`u : DemandParams 1`. -/
theorem linearRevenue_fin_one (u : DemandParams 1) (p : Fin 1 → ℝ) :
    linearRevenue u p = u.alpha 0 * p 0 - u.beta 0 * (p 0) ^ 2 := by
  simp only [linearRevenue_eq_sum, Fin.sum_univ_one, univ_erase_fin_one, Finset.sum_empty,
    add_zero]
  ring

/-- Second derivative $R''(p) = -2\beta$ of single-product linear revenue. -/
theorem deriv2_linearRevenue_single (α β p : ℝ) :
    deriv^[2] (fun q : ℝ ↦ linearRevenue (DemandParams.single α β) (fun _ ↦ q)) p = -2 * β := by
  have hfun : (fun q : ℝ ↦ linearRevenue (DemandParams.single α β) (fun _ ↦ q)) =
      fun q : ℝ ↦ α * q - β * q ^ 2 := funext fun q ↦ linearRevenue_single α β (fun _ ↦ q)
  have hd1 : ∀ x : ℝ, HasDerivAt (fun q : ℝ ↦ α * q - β * q ^ 2) (α - 2 * β * x) x := fun x ↦ by
    convert ((hasDerivAt_id' x).const_mul α).sub ((hasDerivAt_pow 2 x).const_mul β) using 1; ring
  have hd1_eq : deriv (fun q : ℝ ↦ α * q - β * q ^ 2) = fun x : ℝ ↦ α - 2 * β * x :=
    funext fun x ↦ (hd1 x).deriv
  have hd2 : HasDerivAt (fun x : ℝ ↦ α - 2 * β * x) (-2 * β) p := by
    convert (hasDerivAt_const p α).sub ((hasDerivAt_id' p).const_mul (2 * β)) using 1; ring
  simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply,
    hfun, hd1_eq, hd2.deriv]

/-- Single-product linear revenue `linearRevenue u` is concave on `ℝ^1` if and only if
`0 ≤ u.beta 0`. -/
theorem concaveOn_univ_linearRevenue_fin_one_iff (u : DemandParams 1) :
    ConcaveOn ℝ Set.univ (linearRevenue u) ↔ 0 ≤ u.beta 0 := by
  have hsymm : u.linearMatrix.IsSymm := by ext i j; fin_cases i; fin_cases j; rfl
  rw [concaveOn_univ_linearRevenue_iff_neg_posSemidef hsymm]
  refine ⟨fun hpsd ↦ by simpa using hpsd.diag_nonneg (i := 0), fun hβ ↦ ?_⟩
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm.neg fun v ↦ ?_
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.neg_apply,
    DemandParams.linearMatrix_apply, ↓reduceIte, neg_neg]
  nlinarith [sq_nonneg (v 0)]

/-- On any convex price set `P : Set (Fin 1 → ℝ)`, `0 ≤ u.beta 0` implies concavity of
`linearRevenue u` on `P`. -/
theorem concaveOn_linearRevenue_fin_one {P : Set (Fin 1 → ℝ)} (hP : Convex ℝ P)
    {u : DemandParams 1} (hβ : 0 ≤ u.beta 0) : ConcaveOn ℝ P (linearRevenue u) :=
  ((concaveOn_univ_linearRevenue_fin_one_iff u).mpr hβ).subset (Set.subset_univ P) hP

/-- Randomization-proofness for single-product linear demand on a nonempty compact convex price
set `P` when every `u ∈ U` satisfies `0 ≤ u.beta 0` and expected revenues are bounded below. -/
theorem randomizationProof_singleLinear {P : Set (Fin 1 → ℝ)} (hP_ne : P.Nonempty)
    (hPc : IsCompact P) (hP_conv : Convex ℝ P) {U : Set (DemandParams 1)} (hU_ne : U.Nonempty)
    (hβ : ∀ u ∈ U, 0 ≤ u.beta 0)
    (hBddBelow : ∀ F : ProbabilityMeasure P,
      BddBelow ((fun u ↦ expectedRev F (linearRevenue u)) '' U)) :
    IsRandomizationProof (drpoParamValue P U (fun p u ↦ linearRevenue u p))
      (rrpoParamValue P U (fun p u ↦ linearRevenue u p)) :=
  randomizationProof_param_of_concaveOn_compact hP_ne hPc hP_conv hU_ne
    (fun u hu ↦ concaveOn_linearRevenue_fin_one hP_conv (hβ u hu))
    (fun _ _ ↦ (continuous_linearRevenue.comp (continuous_id.prodMk continuous_const)).continuousOn)
    hBddBelow

/-- Randomization-proofness for single-product linear demand on nonempty compact `P` and `U`
when every `u ∈ U` satisfies `0 ≤ u.beta 0`. -/
theorem randomizationProof_singleLinear_of_isCompact {P : Set (Fin 1 → ℝ)} (hP_ne : P.Nonempty)
    (hPc : IsCompact P) (hP_conv : Convex ℝ P) {U : Set (DemandParams 1)} (hU_ne : U.Nonempty)
    (hUc : IsCompact U) (hβ : ∀ u ∈ U, 0 ≤ u.beta 0) :
    IsRandomizationProof (drpoParamValue P U (fun p u ↦ linearRevenue u p))
      (rrpoParamValue P U (fun p u ↦ linearRevenue u p)) :=
  randomizationProof_param_of_concaveOn_isCompact hP_ne hPc hP_conv hU_ne hUc
    (fun u hu ↦ concaveOn_linearRevenue_fin_one hP_conv (hβ u hu))
    continuous_linearRevenue.continuousOn

/-- Multi-product linear-demand randomization-proofness on a nonempty compact convex
price set `P` when every `u ∈ U` satisfies `(-(u.linearMatrix + u.linearMatrixᵀ)).PosSemidef` and
expected revenues are bounded below. -/
theorem randomizationProof_multiLinear {I : ℕ} {P : Set (Fin I → ℝ)} (hP_ne : P.Nonempty)
    (hPc : IsCompact P) (hP_conv : Convex ℝ P) {U : Set (DemandParams I)} (hU_ne : U.Nonempty)
    (hpsd : ∀ u ∈ U, (-(u.linearMatrix + u.linearMatrixᵀ)).PosSemidef)
    (hBddBelow : ∀ F : ProbabilityMeasure P,
      BddBelow ((fun u ↦ expectedRev F (linearRevenue u)) '' U)) :
    IsRandomizationProof (drpoParamValue P U (fun p u ↦ linearRevenue u p))
      (rrpoParamValue P U (fun p u ↦ linearRevenue u p)) :=
  randomizationProof_param_of_concaveOn_compact hP_ne hPc hP_conv hU_ne
    (fun u hu ↦ concaveOn_linearRevenue_of_neg_symm_posSemidef hP_conv (hpsd u hu))
    (fun _ _ ↦ (continuous_linearRevenue.comp (continuous_id.prodMk continuous_const)).continuousOn)
    hBddBelow

/-- Multi-product linear-demand randomization-proofness on nonempty compact `P` and `U`
when every `u ∈ U` satisfies `(-(u.linearMatrix + u.linearMatrixᵀ)).PosSemidef` (in particular when
every `-u.linearMatrix` is symmetric positive semidefinite). -/
theorem randomizationProof_multiLinear_of_isCompact {I : ℕ} {P : Set (Fin I → ℝ)}
    (hP_ne : P.Nonempty) (hPc : IsCompact P) (hP_conv : Convex ℝ P) {U : Set (DemandParams I)}
    (hU_ne : U.Nonempty) (hUc : IsCompact U)
    (hpsd : ∀ u ∈ U, (-(u.linearMatrix + u.linearMatrixᵀ)).PosSemidef) :
    IsRandomizationProof (drpoParamValue P U (fun p u ↦ linearRevenue u p))
      (rrpoParamValue P U (fun p u ↦ linearRevenue u p)) :=
  randomizationProof_param_of_concaveOn_isCompact hP_ne hPc hP_conv hU_ne hUc
    (fun u hu ↦ concaveOn_linearRevenue_of_neg_symm_posSemidef hP_conv (hpsd u hu))
    continuous_linearRevenue.continuousOn

/-- Concrete non-degenerate two-product (`I = 2`) positive joint-hypothesis witness for
`randomizationProof_multiLinear_of_isCompact` on the price box `[1, 2]^2` and parameter segment
between `(![10, 12], ![2, 3], 0)` and `(![10, 12], ![3, 2], 0)`. -/
theorem randomizationProof_multiLinear_concrete_witness :
    let P : Set (Fin 2 → ℝ) :=
      Set.Icc (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (2 : ℝ))
    let u₁ : DemandParams 2 := ⟨![10, 12], ![2, 3], 0⟩
    let u₂ : DemandParams 2 := ⟨![10, 12], ![3, 2], 0⟩
    let U : Set (DemandParams 2) := (fun t : ℝ ↦ (1 - t) • u₁ + t • u₂) '' Set.Icc 0 1
    (∃ p₁ ∈ P, ∃ p₂ ∈ P, p₁ ≠ p₂) ∧ (∃ u ∈ U, ∃ v ∈ U, u ≠ v) ∧
      (∀ p ∈ P, ∀ u ∈ U, ∀ i : Fin 2, 0 < linearDemand u p i) ∧
      (∀ u ∈ U, (-(u.linearMatrix + u.linearMatrixᵀ)).PosSemidef) ∧
      IsRandomizationProof (drpoParamValue P U (fun p u ↦ linearRevenue u p))
        (rrpoParamValue P U (fun p u ↦ linearRevenue u p)) := by
  intro P u₁ u₂ U
  have hp1 : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ P := ⟨le_rfl, fun _ ↦ by norm_num⟩
  have hp2 : (fun _ : Fin 2 ↦ (2 : ℝ)) ∈ P := ⟨fun _ ↦ by norm_num, le_rfl⟩
  have hu1 : u₁ ∈ U := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  have hu2 : u₂ ∈ U := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  have hUc : IsCompact U := isCompact_Icc.image
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))
  have hpsd : ∀ u ∈ U, (-(u.linearMatrix + u.linearMatrixᵀ)).PosSemidef := by
    rintro _ ⟨t, ht, rfl⟩
    have hsymm : (-(((1 - t) • u₁ + t • u₂).linearMatrix +
        ((1 - t) • u₁ + t • u₂).linearMatrixᵀ)).IsSymm := by
      ext i j; simp [Matrix.transpose_apply, add_comm]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun v ↦ ?_
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [star_trivial, Fin.sum_univ_two, dotProduct, Matrix.mulVec, Matrix.neg_apply,
      Matrix.add_apply, Matrix.transpose_apply, DemandParams.linearMatrix_apply, ↓reduceIte,
      h01, h01.symm, DemandParams.add_beta, DemandParams.smul_beta, DemandParams.add_gamma,
      DemandParams.smul_gamma, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, u₁, u₂,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hb0 : 0 ≤ 2 * ((1 - t) * 2 + t * 3) := by linarith [ht.1, ht.2]
    have hb1 : 0 ≤ 2 * ((1 - t) * 3 + t * 2) := by linarith [ht.1, ht.2]
    have hq0 : 0 ≤ 2 * ((1 - t) * 2 + t * 3) * (v 0) ^ 2 := by positivity
    have hq1 : 0 ≤ 2 * ((1 - t) * 3 + t * 2) * (v 1) ^ 2 := by positivity
    linarith
  have hdem : ∀ p ∈ P, ∀ u ∈ U, ∀ i : Fin 2, 0 < linearDemand u p i := by
    rintro p hp _ ⟨t, ht, rfl⟩ i
    fin_cases i
    · change 0 < linearDemand ((1 - t) • u₁ + t • u₂) p 0
      simp only [linearDemand_def, univ_erase_fin_two_zero, Finset.sum_singleton,
        DemandParams.add_alpha, DemandParams.smul_alpha, DemandParams.add_beta,
        DemandParams.smul_beta, DemandParams.add_gamma, DemandParams.smul_gamma, Pi.add_apply,
        Pi.smul_apply, Pi.zero_apply, smul_eq_mul, u₁, u₂, Matrix.cons_val_zero]
      nlinarith [hp.1 0, hp.2 0, ht.1, ht.2]
    · change 0 < linearDemand ((1 - t) • u₁ + t • u₂) p 1
      simp only [linearDemand_def, univ_erase_fin_two_one, Finset.sum_singleton,
        DemandParams.add_alpha, DemandParams.smul_alpha, DemandParams.add_beta,
        DemandParams.smul_beta, DemandParams.add_gamma, DemandParams.smul_gamma, Pi.add_apply,
        Pi.smul_apply, Pi.zero_apply, smul_eq_mul, u₁, u₂, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      nlinarith [hp.1 1, hp.2 1, ht.1, ht.2]
  exact ⟨⟨_, hp1, _, hp2, fun h ↦ by simpa using congrFun h 0⟩,
    ⟨u₁, hu1, u₂, hu2, fun h ↦ by have := congrArg (fun u ↦ u.beta 0) h; simp [u₁, u₂] at this⟩,
    hdem, hpsd,
    randomizationProof_multiLinear_of_isCompact ⟨_, hp1⟩ isCompact_Icc (convex_Icc _ _)
      ⟨u₁, hu1⟩ hUc hpsd⟩

/-- Quadratic-form representation $R(p, u) = \alpha^\top p - p^\top M_{\beta,\gamma} p$ matching
Section EC.2.2 (`subsec:examples_benefits_concave_applications`) of `arXiv:2306.09659v2`, where
$M_{\beta,\gamma} = -u.\mathrm{linearMatrix}$ has $\beta_i$ on the diagonal and $-\gamma_{i,j}$
off the diagonal. -/
theorem linearRevenue_eq_dotProduct_sub_negLinearMatrix {I : ℕ} (u : DemandParams I)
    (p : Fin I → ℝ) :
    linearRevenue u p = dotProduct u.alpha p - dotProduct p ((-u.linearMatrix).mulVec p) := by
  rw [linearRevenue_eq_dotProduct_add_quad, Matrix.neg_mulVec, dotProduct_neg, sub_neg_eq_add]

/-- The matrix $M_{\beta,\gamma} = -u.\mathrm{linearMatrix}$ is symmetric (`IsHermitian` over
`ℝ`) if and only if cross-price elasticities are symmetric: `u.gamma i j = u.gamma j i` for all
`i, j`. -/
theorem isHermitian_negLinearMatrix_iff {I : ℕ} (u : DemandParams I) :
    (-u.linearMatrix).IsHermitian ↔ ∀ i j : Fin I, u.gamma i j = u.gamma j i := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]
  constructor
  · intro h i j
    by_cases hij : i = j
    · subst hij; rfl
    · have h' := h i j
      simp only [Matrix.neg_apply, DemandParams.linearMatrix_apply] at h'
      rw [ite_eq_right_iff.mpr fun hji ↦ absurd hji.symm hij,
        ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hij] at h'
      linarith
  · intro h i j
    by_cases hij : i = j
    · subst hij; rfl
    · simp only [Matrix.neg_apply, DemandParams.linearMatrix_apply]
      rw [ite_eq_right_iff.mpr fun hji ↦ absurd hji.symm hij,
        ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hij, h i j]

/-- When $M_{\beta,\gamma} = -u.\mathrm{linearMatrix}$ is symmetric (`IsHermitian`), multi-product
linear revenue `linearRevenue u` is concave on $\mathbb{R}^I$ if and only if all eigenvalues of
$M_{\beta,\gamma}$ are nonnegative. -/
theorem concaveOn_univ_linearRevenue_iff_eigenvalues_nonneg {I : ℕ} {u : DemandParams I}
    (hM : (-u.linearMatrix).IsHermitian) :
    ConcaveOn ℝ Set.univ (linearRevenue u) ↔ ∀ i : Fin I, 0 ≤ hM.eigenvalues i := by
  have hsymm : u.linearMatrix.IsSymm := by
    rw [← Matrix.isSymm_neg_iff, ← Matrix.isHermitian_iff_isSymm]
    exact hM
  rw [concaveOn_univ_linearRevenue_iff_neg_posSemidef hsymm,
    hM.posSemidef_iff_eigenvalues_nonneg, Pi.le_def]
  rfl

/-- Multi-product linear-demand randomization-proofness on a nonempty compact convex price set `P`
when every `u ∈ U` has symmetric $M_{\beta,\gamma} = -u.\mathrm{linearMatrix}$ with nonnegative
eigenvalues and expected revenues are bounded below. -/
theorem randomizationProof_multiLinear_of_eigenvalues_nonneg {I : ℕ} {P : Set (Fin I → ℝ)}
    (hP_ne : P.Nonempty) (hPc : IsCompact P) (hP_conv : Convex ℝ P) {U : Set (DemandParams I)}
    (hU_ne : U.Nonempty) (hM : ∀ u ∈ U, (-u.linearMatrix).IsHermitian)
    (hEig : ∀ u (hu : u ∈ U), ∀ i : Fin I, 0 ≤ (hM u hu).eigenvalues i)
    (hBddBelow : ∀ F : ProbabilityMeasure P,
      BddBelow ((fun u ↦ expectedRev F (linearRevenue u)) '' U)) :
    IsRandomizationProof (drpoParamValue P U (fun p u ↦ linearRevenue u p))
      (rrpoParamValue P U (fun p u ↦ linearRevenue u p)) :=
  randomizationProof_param_of_concaveOn_compact hP_ne hPc hP_conv hU_ne
    (fun u hu ↦ ((concaveOn_univ_linearRevenue_iff_eigenvalues_nonneg (hM u hu)).mpr
      (hEig u hu)).subset (Set.subset_univ P) hP_conv)
    (fun _ _ ↦ (continuous_linearRevenue.comp (continuous_id.prodMk continuous_const)).continuousOn)
    hBddBelow

/-- Multi-product linear-demand randomization-proofness on nonempty compact `P` and `U` when every
`u ∈ U` has symmetric $M_{\beta,\gamma} = -u.\mathrm{linearMatrix}$ with nonnegative
eigenvalues. -/
theorem randomizationProof_multiLinear_of_isCompact_eigenvalues_nonneg {I : ℕ}
    {P : Set (Fin I → ℝ)} (hP_ne : P.Nonempty) (hPc : IsCompact P) (hP_conv : Convex ℝ P)
    {U : Set (DemandParams I)} (hU_ne : U.Nonempty) (hUc : IsCompact U)
    (hM : ∀ u ∈ U, (-u.linearMatrix).IsHermitian)
    (hEig : ∀ u (hu : u ∈ U), ∀ i : Fin I, 0 ≤ (hM u hu).eigenvalues i) :
    IsRandomizationProof (drpoParamValue P U (fun p u ↦ linearRevenue u p))
      (rrpoParamValue P U (fun p u ↦ linearRevenue u p)) :=
  randomizationProof_param_of_concaveOn_isCompact hP_ne hPc hP_conv hU_ne hUc
    (fun u hu ↦ ((concaveOn_univ_linearRevenue_iff_eigenvalues_nonneg (hM u hu)).mpr
      (hEig u hu)).subset (Set.subset_univ P) hP_conv)
    continuous_linearRevenue.continuousOn

/-- Multi-product linear-demand randomization-proofness (`I > 0`) under the symmetric
minimum-eigenvalue condition $0 \le \inf_{u \in U} \lambda_{\min}(-u.\mathrm{linearMatrix})$,
where $\lambda_{\min}$ is realized as `Finset.univ.inf'` of the eigenvalues. -/
theorem randomizationProof_multiLinear_of_minEigenvalue_nonneg {I : ℕ} (hI : 0 < I)
    {P : Set (Fin I → ℝ)} (hP_ne : P.Nonempty) (hPc : IsCompact P) (hP_conv : Convex ℝ P)
    {U : Set (DemandParams I)} (hU_ne : U.Nonempty)
    (hM : ∀ u ∈ U, (-u.linearMatrix).IsHermitian)
    (hBddEig : BddBelow (Set.range fun u : U ↦
      Finset.univ.inf' ⟨⟨0, hI⟩, Finset.mem_univ _⟩ (hM u.1 u.2).eigenvalues))
    (hInfEig : 0 ≤ sInf (Set.range fun u : U ↦
      Finset.univ.inf' ⟨⟨0, hI⟩, Finset.mem_univ _⟩ (hM u.1 u.2).eigenvalues))
    (hBddBelow : ∀ F : ProbabilityMeasure P,
      BddBelow ((fun u ↦ expectedRev F (linearRevenue u)) '' U)) :
    IsRandomizationProof (drpoParamValue P U (fun p u ↦ linearRevenue u p))
      (rrpoParamValue P U (fun p u ↦ linearRevenue u p)) := by
  refine randomizationProof_multiLinear_of_eigenvalues_nonneg hP_ne hPc hP_conv hU_ne hM
    (fun u hu i ↦ ?_) hBddBelow
  have hmin : 0 ≤ Finset.univ.inf' ⟨⟨0, hI⟩, Finset.mem_univ _⟩ (hM u hu).eigenvalues :=
    hInfEig.trans (csInf_le hBddEig ⟨⟨u, hu⟩, rfl⟩)
  exact hmin.trans (Finset.inf'_le (hM u hu).eigenvalues (Finset.mem_univ i))

/-- Non-degenerate two-product (`I = 2`) positive joint-hypothesis witness with nonzero
symmetric cross-price elasticities (`γ 0 1 = γ 1 0 = 1`) instantiating
`randomizationProof_multiLinear_of_isCompact_eigenvalues_nonneg`. -/
theorem randomizationProof_multiLinear_symm_offdiag_witness :
    let P : Set (Fin 2 → ℝ) :=
      Set.Icc (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (2 : ℝ))
    let u₀ : DemandParams 2 := ⟨![10, 10], ![2, 2], ![![0, 1], ![1, 0]]⟩
    let u₁ : DemandParams 2 := ⟨![10, 10], ![3, 3], ![![0, 1], ![1, 0]]⟩
    let U : Set (DemandParams 2) := (fun t : ℝ ↦ (1 - t) • u₀ + t • u₁) '' Set.Icc 0 1
    (∃ p₁ ∈ P, ∃ p₂ ∈ P, p₁ ≠ p₂) ∧ (∃ u ∈ U, ∃ v ∈ U, u ≠ v) ∧
      (∀ p ∈ P, ∀ u ∈ U, ∀ i : Fin 2, 0 < linearDemand u p i) ∧
      (∀ u ∈ U, ∀ i j : Fin 2, u.gamma i j = u.gamma j i) ∧
      (∀ u ∈ U, (-u.linearMatrix).PosSemidef) ∧
      IsRandomizationProof (drpoParamValue P U (fun p u ↦ linearRevenue u p))
        (rrpoParamValue P U (fun p u ↦ linearRevenue u p)) := by
  intro P u₀ u₁ U
  have hp1 : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ P := ⟨le_rfl, fun _ ↦ by norm_num⟩
  have hp2 : (fun _ : Fin 2 ↦ (2 : ℝ)) ∈ P := ⟨fun _ ↦ by norm_num, le_rfl⟩
  have hu0 : u₀ ∈ U := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  have hu1 : u₁ ∈ U := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  have hUc : IsCompact U := isCompact_Icc.image
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))
  have hgamma : ∀ u ∈ U, ∀ i j : Fin 2, u.gamma i j = u.gamma j i := by
    rintro _ ⟨t, _, rfl⟩ i j
    fin_cases i <;> fin_cases j
    · rfl
    · simp [u₀, u₁]
    · simp [u₀, u₁]
    · rfl
  have hM : ∀ u ∈ U, (-u.linearMatrix).IsHermitian :=
    fun u hu ↦ (isHermitian_negLinearMatrix_iff u).mpr (hgamma u hu)
  have hpsd : ∀ u ∈ U, (-u.linearMatrix).PosSemidef := by
    rintro _ ⟨t, ht, rfl⟩
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hM _ ⟨t, ht, rfl⟩) fun v ↦ ?_
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [star_trivial, Fin.sum_univ_two, dotProduct, Matrix.mulVec, Matrix.neg_apply,
      DemandParams.linearMatrix_apply, ↓reduceIte, h01, h01.symm, DemandParams.add_beta,
      DemandParams.smul_beta, DemandParams.add_gamma, DemandParams.smul_gamma, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, u₀, u₁, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    calc
      (0 : ℝ) ≤ (v 0 - v 1) ^ 2 + (v 0) ^ 2 + (v 1) ^ 2 + t * (v 0) ^ 2 + t * (v 1) ^ 2 := by
        have ht0 : 0 ≤ t := ht.1
        positivity
      _ = _ := by ring
  have hdem : ∀ p ∈ P, ∀ u ∈ U, ∀ i : Fin 2, 0 < linearDemand u p i := by
    rintro p hp _ ⟨t, ht, rfl⟩ i
    fin_cases i
    · change 0 < linearDemand ((1 - t) • u₀ + t • u₁) p 0
      simp only [linearDemand_def, univ_erase_fin_two_zero, Finset.sum_singleton,
        DemandParams.add_alpha, DemandParams.smul_alpha, DemandParams.add_beta,
        DemandParams.smul_beta, DemandParams.add_gamma, DemandParams.smul_gamma, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, u₀, u₁, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      nlinarith [hp.1 0, hp.2 0, hp.1 1, ht.1, ht.2]
    · change 0 < linearDemand ((1 - t) • u₀ + t • u₁) p 1
      simp only [linearDemand_def, univ_erase_fin_two_one, Finset.sum_singleton,
        DemandParams.add_alpha, DemandParams.smul_alpha, DemandParams.add_beta,
        DemandParams.smul_beta, DemandParams.add_gamma, DemandParams.smul_gamma, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, u₀, u₁, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      nlinarith [hp.1 1, hp.2 1, hp.1 0, ht.1, ht.2]
  exact ⟨⟨_, hp1, _, hp2, fun h ↦ by simpa using congrFun h 0⟩,
    ⟨u₀, hu0, u₁, hu1, fun h ↦ by have := congrArg (fun u ↦ u.beta 0) h; simp [u₀, u₁] at this⟩,
    hdem, hgamma, hpsd,
    randomizationProof_multiLinear_of_isCompact_eigenvalues_nonneg ⟨_, hp1⟩ isCompact_Icc
      (convex_Icc _ _) ⟨u₀, hu0⟩ hUc hM
      (fun u hu i ↦ (hM u hu).posSemidef_iff_eigenvalues_nonneg.mp (hpsd u hu) i)⟩

/-- Non-symmetric interaction matrices with positive diagonal entries and positive real eigenvalues
can still fail concavity of `linearRevenue` (explaining why the $\lambda_{\min}$ criterion in
`arXiv:2306.09659v2` restricts to symmetric matrices, whereas general concavity requires
`-(u.linearMatrix + u.linearMatrixᵀ)` to be positive semidefinite). -/
theorem not_concaveOn_linearRevenue_asymm_pos_diag :
    let u : DemandParams 2 := ⟨![10, 10], ![1, 1], !![0, 3; 0, 0]⟩
    (∀ i : Fin 2, 0 < (-u.linearMatrix) i i) ∧
      (∀ (μ : ℝ) (v : Fin 2 → ℝ), v ≠ 0 → (-u.linearMatrix).mulVec v = μ • v → 0 < μ) ∧
      ¬ (-u.linearMatrix).IsHermitian ∧
      ¬ ConcaveOn ℝ Set.univ (linearRevenue u) := by
  intro u
  have hdiag : ∀ i : Fin 2, 0 < (-u.linearMatrix) i i := fun i ↦ by
    fin_cases i <;>
      simp only [Matrix.neg_apply, DemandParams.linearMatrix_apply, ↓reduceIte, u] <;> norm_num
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have heig : ∀ (μ : ℝ) (v : Fin 2 → ℝ),
      v ≠ 0 → (-u.linearMatrix).mulVec v = μ • v → 0 < μ := by
    intro μ v hv hmul
    have h0 : v 0 - 3 * v 1 = μ * v 0 := by
      have h' := congrFun hmul 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.neg_apply,
        DemandParams.linearMatrix_apply, ↓reduceIte, h01, Pi.smul_apply, smul_eq_mul, u,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h'
      linarith
    have h1 : v 1 = μ * v 1 := by
      have h' := congrFun hmul 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.neg_apply,
        DemandParams.linearMatrix_apply, ↓reduceIte, h01.symm, Pi.smul_apply, smul_eq_mul, u,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h'
      linarith
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := fun hz ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
      rw [hv1, mul_zero, sub_zero] at h0
      have : μ = 1 := mul_right_cancel₀ hv0 (h0.symm.trans (one_mul (v 0)).symm)
      linarith
    · have : μ = 1 := mul_right_cancel₀ hv1 (h1.symm.trans (one_mul (v 1)).symm)
      linarith
  have hnsymm : ¬ (-u.linearMatrix).IsHermitian := by
    rw [isHermitian_negLinearMatrix_iff]
    intro h
    have h' := h 0 1
    simp only [u, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h'
    norm_num at h'
  have hnconc : ¬ ConcaveOn ℝ Set.univ (linearRevenue u) := by
    intro hconc
    have hmid := hconc.2 (Set.mem_univ 0) (Set.mem_univ ![1, 1])
      (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [linearRevenue_eq_sum, Fin.sum_univ_two, univ_erase_fin_two_zero,
      univ_erase_fin_two_one, Finset.sum_singleton, smul_zero, zero_add, smul_eq_mul,
      Pi.smul_apply, Pi.zero_apply, mul_zero, zero_mul, u, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hmid
    norm_num at hmid
  exact ⟨hdiag, heig, hnsymm, hnconc⟩

end LinearDemandModels

/-! ### Single-product semi-log demand concavity and randomization-proofness -/

section SemiLogModel

/-- Single-product semi-log revenue formula $R(p, u) = p_0 e^{\alpha_0 - \beta_0 p_0}$ for any
`u : DemandParams 1`. -/
theorem semiLogRevenue_fin_one (u : DemandParams 1) (p : Fin 1 → ℝ) :
    semiLogRevenue u p = p 0 * Real.exp (u.alpha 0 - u.beta 0 * p 0) := by
  simp only [semiLogRevenue_def, revenue_def, semiLogDemand_def, Fin.sum_univ_one,
    univ_erase_fin_one, Finset.sum_empty, add_zero]

private lemma hasDerivAt_singleSemiLog (α β p : ℝ) :
    HasDerivAt (fun q : ℝ ↦ q * Real.exp (α - β * q))
      ((1 - β * p) * Real.exp (α - β * p)) p := by
  have hlin : HasDerivAt (fun q : ℝ ↦ α - β * q) (-β) p := by
    convert (hasDerivAt_const p α).sub ((hasDerivAt_id' p).const_mul β) using 1; ring
  convert (hasDerivAt_id' p).mul hlin.exp using 1; ring

private lemma hasDerivAt_singleSemiLog_deriv (α β p : ℝ) :
    HasDerivAt (fun q : ℝ ↦ (1 - β * q) * Real.exp (α - β * q))
      (β * (β * p - 2) * Real.exp (α - β * p)) p := by
  have hlin1 : HasDerivAt (fun q : ℝ ↦ 1 - β * q) (-β) p := by
    convert (hasDerivAt_const p (1 : ℝ)).sub ((hasDerivAt_id' p).const_mul β) using 1; ring
  have hlin2 : HasDerivAt (fun q : ℝ ↦ α - β * q) (-β) p := by
    convert (hasDerivAt_const p α).sub ((hasDerivAt_id' p).const_mul β) using 1; ring
  convert hlin1.mul hlin2.exp using 1; ring

/-- Second derivative formula $R''(p) = \beta (\beta p - 2) e^{\alpha - \beta p}$ for
single-product semi-log revenue. -/
theorem deriv2_singleSemiLog (α β p : ℝ) :
    deriv^[2] (fun q : ℝ ↦ semiLogRevenue (DemandParams.single α β) (fun _ ↦ q)) p =
      β * (β * p - 2) * Real.exp (α - β * p) := by
  have hfun : (fun q : ℝ ↦ semiLogRevenue (DemandParams.single α β) (fun _ ↦ q)) =
      fun q : ℝ ↦ q * Real.exp (α - β * q) :=
    funext fun q ↦ semiLogRevenue_single α β (fun _ ↦ q)
  have hd1 : deriv (fun q : ℝ ↦ q * Real.exp (α - β * q)) =
      fun q : ℝ ↦ (1 - β * q) * Real.exp (α - β * q) :=
    funext fun q ↦ (hasDerivAt_singleSemiLog α β q).deriv
  simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply,
    hfun, hd1, (hasDerivAt_singleSemiLog_deriv α β p).deriv]

private lemma concaveOn_singleSemiLog {P : Set ℝ} (hP : Convex ℝ P) (α : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (hbp : ∀ p ∈ P, β * p ≤ 2) : ConcaveOn ℝ P (fun p : ℝ ↦ p * Real.exp (α - β * p)) := by
  have hcont : Continuous (fun p : ℝ ↦ p * Real.exp (α - β * p)) := by fun_prop
  refine concaveOn_of_hasDerivWithinAt2_nonpos hP hcont.continuousOn
    (fun x _ ↦ (hasDerivAt_singleSemiLog α β x).hasDerivWithinAt)
    (fun x _ ↦ (hasDerivAt_singleSemiLog_deriv α β x).hasDerivWithinAt) fun x hx ↦ ?_
  have hsub : β * x - 2 ≤ 0 := by linarith [hbp x (interior_subset hx)]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hβ hsub) (Real.exp_pos _).le

/-- Single-product `semiLogRevenue u` is concave on any convex price set `P : Set (Fin 1 → ℝ)`
whenever `0 ≤ u.beta 0` and `u.beta 0 * p 0 ≤ 2` for all `p ∈ P`. -/
theorem concaveOn_semiLogRevenue_fin_one {P : Set (Fin 1 → ℝ)} (hP : Convex ℝ P)
    {u : DemandParams 1} (hβ : 0 ≤ u.beta 0) (hbp : ∀ p ∈ P, u.beta 0 * p 0 ≤ 2) :
    ConcaveOn ℝ P (semiLogRevenue u) := by
  have hscalar := concaveOn_singleSemiLog (hP.linear_image (LinearMap.proj 0)) (u.alpha 0) hβ
    (by rintro _ ⟨p, hp, rfl⟩; exact hbp p hp)
  refine ⟨hP, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [semiLogRevenue_fin_one, semiLogRevenue_fin_one, semiLogRevenue_fin_one]
  exact hscalar.2 ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ha hb hab

/-- Randomization-proofness for single-product semi-log demand on a nonempty compact convex price
set `P` when `0 ≤ u.beta 0`, `u.beta 0 * p 0 ≤ 2`, and expected revenues are bounded below. -/
theorem randomizationProof_singleSemiLog {P : Set (Fin 1 → ℝ)} (hP_ne : P.Nonempty)
    (hPc : IsCompact P) (hP_conv : Convex ℝ P) {U : Set (DemandParams 1)} (hU_ne : U.Nonempty)
    (hβ : ∀ u ∈ U, 0 ≤ u.beta 0) (hbp : ∀ p ∈ P, ∀ u ∈ U, u.beta 0 * p 0 ≤ 2)
    (hBddBelow : ∀ F : ProbabilityMeasure P,
      BddBelow ((fun u ↦ expectedRev F (semiLogRevenue u)) '' U)) :
    IsRandomizationProof (drpoParamValue P U (fun p u ↦ semiLogRevenue u p))
      (rrpoParamValue P U (fun p u ↦ semiLogRevenue u p)) :=
  randomizationProof_param_of_concaveOn_compact hP_ne hPc hP_conv hU_ne
    (fun u hu ↦ concaveOn_semiLogRevenue_fin_one hP_conv (hβ u hu) fun p hp ↦ hbp p hp u hu)
    (fun _ _ ↦
      (continuous_semiLogRevenue.comp (continuous_id.prodMk continuous_const)).continuousOn)
    hBddBelow

/-- Randomization-proofness for single-product semi-log demand on any nonempty compact convex
nonnegative price set `P ⊆ ℝ_+` and any nonempty parameter uncertainty set `U` satisfying
`0 ≤ u.beta 0` and `u.beta 0 * p 0 ≤ 2` (with nonnegativity of revenue automatically discharging
lower-boundedness for arbitrary `U`). -/
theorem randomizationProof_singleSemiLog_of_nonneg {P : Set (Fin 1 → ℝ)} (hP_ne : P.Nonempty)
    (hPc : IsCompact P) (hP_conv : Convex ℝ P) (hP_nonneg : ∀ p ∈ P, 0 ≤ p 0)
    {U : Set (DemandParams 1)} (hU_ne : U.Nonempty) (hβ : ∀ u ∈ U, 0 ≤ u.beta 0)
    (hbp : ∀ p ∈ P, ∀ u ∈ U, u.beta 0 * p 0 ≤ 2) :
    IsRandomizationProof (drpoParamValue P U (fun p u ↦ semiLogRevenue u p))
      (rrpoParamValue P U (fun p u ↦ semiLogRevenue u p)) := by
  rw [drpoParamValue_eq_drpoValue_image, rrpoParamValue_eq_rrpoValue_image]
  refine randomizationProof_of_concaveOn_compact_of_bddBelow hP_ne hPc hP_conv (hU_ne.image _)
    ?_ ?_ (m := 0) ?_
  · rintro _ ⟨u, hu, rfl⟩
    exact concaveOn_semiLogRevenue_fin_one hP_conv (hβ u hu) fun p hp ↦ hbp p hp u hu
  · rintro _ ⟨u, _, rfl⟩
    exact (continuous_semiLogRevenue.comp (continuous_id.prodMk continuous_const)).continuousOn
  · rintro _ ⟨u, _, rfl⟩ p hp
    exact semiLogRevenue_nonneg u fun i ↦ by fin_cases i; exact hP_nonneg p hp

end SemiLogModel

/-! ### Single-product log-log demand concavity and randomization-proofness -/

section LogLogModel

/-- Single-product log-log revenue power-law formula $R(p, u) = e^{\alpha_0} p_0^{1 - \beta_0}$
for any `u : DemandParams 1` and strictly positive price `0 < p 0`. -/
theorem logLogRevenue_fin_one_eq_rpow (u : DemandParams 1) {p : Fin 1 → ℝ} (hp : 0 < p 0) :
    logLogRevenue u p = Real.exp (u.alpha 0) * (p 0) ^ (1 - u.beta 0) := by
  have hp' : ∀ i : Fin 1, 0 < p i := fun i ↦ by fin_cases i; exact hp
  rw [logLogRevenue_eq_rpow u hp']; simp

private lemma hasDerivAt_singleLogLog (α β : ℝ) {p : ℝ} (hp : 0 < p) :
    HasDerivAt (fun q : ℝ ↦ Real.exp α * q ^ (1 - β))
      (Real.exp α * (1 - β) * p ^ (-β)) p := by
  convert (Real.hasDerivAt_rpow_const (p := 1 - β) (Or.inl hp.ne')).const_mul (Real.exp α) using 1
  rw [show 1 - β - 1 = -β by ring]; ring

private lemma hasDerivAt_singleLogLog_deriv (α β : ℝ) {p : ℝ} (hp : 0 < p) :
    HasDerivAt (fun q : ℝ ↦ Real.exp α * (1 - β) * q ^ (-β))
      (Real.exp α * (β - 1) * β * p ^ (-β - 1)) p := by
  convert (Real.hasDerivAt_rpow_const (p := -β) (Or.inl hp.ne')).const_mul
    (Real.exp α * (1 - β)) using 1
  ring

/-- Second derivative formula $R''(p) = e^\alpha (\beta - 1) \beta p^{-\beta - 1}$ for
single-product log-log revenue at any strictly positive price `p > 0`. -/
theorem deriv2_singleLogLog (α β : ℝ) {p : ℝ} (hp : 0 < p) :
    deriv^[2] (fun q : ℝ ↦ logLogRevenue (DemandParams.single α β) (fun _ ↦ q)) p =
      Real.exp α * (β - 1) * β * p ^ (-β - 1) := by
  have heq : (fun q : ℝ ↦ logLogRevenue (DemandParams.single α β) (fun _ ↦ q)) =ᶠ[nhds p]
      fun q : ℝ ↦ Real.exp α * q ^ (1 - β) := by
    filter_upwards [Ioi_mem_nhds hp] with q hq
    exact logLogRevenue_single_eq_rpow α β (p := fun _ ↦ q) hq
  have hd1_eq : deriv (fun q : ℝ ↦ Real.exp α * q ^ (1 - β)) =ᶠ[nhds p]
      fun q : ℝ ↦ Real.exp α * (1 - β) * q ^ (-β) := by
    filter_upwards [Ioi_mem_nhds hp] with q hq
    exact (hasDerivAt_singleLogLog α β hq).deriv
  simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply]
  rw [heq.deriv.deriv_eq, hd1_eq.deriv_eq, (hasDerivAt_singleLogLog_deriv α β hp).deriv]

private lemma concaveOn_singleLogLog {P : Set ℝ} (hP : Convex ℝ P) (hP_pos : P ⊆ Set.Ioi 0)
    (α : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    ConcaveOn ℝ P (fun p : ℝ ↦ p * Real.exp (α - β * Real.log p)) := by
  have hcont : ContinuousOn (fun p : ℝ ↦ Real.exp α * p ^ (1 - β)) P :=
    continuousOn_const.mul
      (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (hP_pos hx).ne')
  refine (concaveOn_of_hasDerivWithinAt2_nonpos hP hcont
    (fun x hx ↦ (hasDerivAt_singleLogLog α β (hP_pos (interior_subset hx))).hasDerivWithinAt)
    (fun x hx ↦
      (hasDerivAt_singleLogLog_deriv α β (hP_pos (interior_subset hx))).hasDerivWithinAt)
    fun x hx ↦ mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos α).le (sub_nonpos.mpr hβ1)) hβ0)
      (Real.rpow_pos_of_pos (hP_pos (interior_subset hx)) _).le).congr fun p hp ↦ ?_
  exact (logLogRevenue_single_eq_rpow α β (p := fun _ ↦ p) (hP_pos hp)).symm.trans
    (logLogRevenue_single α β (fun _ ↦ p))

/-- Single-product `logLogRevenue u` is concave on any convex price set `P : Set (Fin 1 → ℝ)`
with strictly positive prices `∀ p ∈ P, 0 < p 0` whenever `0 ≤ u.beta 0` and `u.beta 0 ≤ 1`. -/
theorem concaveOn_logLogRevenue_fin_one {P : Set (Fin 1 → ℝ)} (hP : Convex ℝ P)
    (hP_pos : ∀ p ∈ P, 0 < p 0) {u : DemandParams 1} (hβ0 : 0 ≤ u.beta 0)
    (hβ1 : u.beta 0 ≤ 1) : ConcaveOn ℝ P (logLogRevenue u) := by
  have hscalar := concaveOn_singleLogLog (hP.linear_image (LinearMap.proj 0))
    (by rintro _ ⟨p, hp, rfl⟩; exact hP_pos p hp) (u.alpha 0) hβ0 hβ1
  have hval : ∀ q ∈ P,
      logLogRevenue u q = q 0 * Real.exp (u.alpha 0 - u.beta 0 * Real.log (q 0)) := fun q hq ↦ by
    rw [logLogRevenue_fin_one_eq_rpow u (hP_pos q hq),
      ← logLogRevenue_single_eq_rpow (u.alpha 0) (u.beta 0) (p := fun _ ↦ q 0) (hP_pos q hq),
      logLogRevenue_single]
  refine ⟨hP, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [hval x hx, hval y hy, hval (a • x + b • y) (hP hx hy ha hb hab)]
  exact hscalar.2 ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ha hb hab

/-- Randomization-proofness for single-product log-log demand on any nonempty compact convex
strictly positive price set `P` and any nonempty parameter uncertainty set `U` satisfying
`0 ≤ u.beta 0 ≤ 1` (with nonnegativity of revenue automatically discharging lower-boundedness for
arbitrary `U`). -/
theorem randomizationProof_singleLogLog {P : Set (Fin 1 → ℝ)} (hP_ne : P.Nonempty)
    (hPc : IsCompact P) (hP_conv : Convex ℝ P) (hP_pos : ∀ p ∈ P, 0 < p 0)
    {U : Set (DemandParams 1)} (hU_ne : U.Nonempty)
    (hβ : ∀ u ∈ U, 0 ≤ u.beta 0 ∧ u.beta 0 ≤ 1) :
    IsRandomizationProof (drpoParamValue P U (fun p u ↦ logLogRevenue u p))
      (rrpoParamValue P U (fun p u ↦ logLogRevenue u p)) := by
  rw [drpoParamValue_eq_drpoValue_image, rrpoParamValue_eq_rrpoValue_image]
  refine randomizationProof_of_concaveOn_compact_of_bddBelow hP_ne hPc hP_conv (hU_ne.image _)
    ?_ ?_ (m := 0) ?_
  · rintro _ ⟨u, hu, rfl⟩
    exact concaveOn_logLogRevenue_fin_one hP_conv hP_pos (hβ u hu).1 (hβ u hu).2
  · rintro _ ⟨u, _, rfl⟩
    exact continuousOn_logLogRevenue.comp (continuous_id.prodMk continuous_const).continuousOn
      fun p hp ↦ ⟨fun i ↦ by fin_cases i; exact hP_pos p hp, Set.mem_univ u⟩
  · rintro _ ⟨u, _, rfl⟩ p hp
    exact logLogRevenue_nonneg u fun i ↦ by fin_cases i; exact (hP_pos p hp).le

end LogLogModel

end Papers.arxiv_2306_09659
