module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harvey Klyne, Rajen D. Shah, "Average
   partial effect estimation using double machine learning", arXiv:2308.09207,
   https://arxiv.org/abs/2308.09207, DOI: https://doi.org/10.1214/25-aos2563. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.OrliczCondExp
public import PaperLib.Probability.CentralLimitTheorem.MultivariatePolya
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Papers.arxiv_2308_09207.StochasticOrder
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Analysis.Normed.NeumannExpansion
import TauCeti.Analysis.InnerProductSpace.Sylvester
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Uniform Limit Theorems, Uniform Markov, and Matrix Square-Root Perturbation (`arxiv-2308.09207`)

Uniform orthant standard-normal convergence and Appendix A limit theorems from Harvey Klyne and
Rajen D. Shah, *Average partial effect estimation using double machine learning*
(`main_aos.tex`):

- **Uniform orthant convergence & Uniform CLT**:
  `TendstoUniformStdNormalCdf` and `tendstoUniformStdNormalCdf_inv_sqrt_smul_sum`.
- **Uniform Weak Law of Large Numbers**:
  `isLittleOUniform_inv_mul_sum`.
- **Uniform Slutsky Theorem**:
  `isUnit_of_opNorm_sub_one_lt_one`, `opNorm_inv_sub_one_le`,
  `TendstoUniformStdNormalCdf.add_isLittleOUniform`,
  `eventually_measureReal_not_isUnit_lt_of_isLittleOUniform`,
  `isLittleOUniform_inv_sub_one_of_isLittleOUniform`, and
  `TendstoUniformStdNormalCdf.inv_matrix_mul_of_isLittleOUniform`.
- **Uniform Markov**:
  `isLittleOUniform_of_condExpENNReal_norm_rpow`,
  `isBigOUniform_of_condExpENNReal_norm_rpow`,
  `isLittleOUniform_of_condExpENNReal_comap_norm_rpow`,
  `isBigOUniform_of_condExpENNReal_comap_norm_rpow`,
  `isLittleOUniform_of_condExpENNReal_toReal_norm_rpow`,
  `isBigOUniform_of_condExpENNReal_toReal_norm_rpow`,
  `isLittleOUniform_of_condExpENNReal_toReal_norm_rpow_of_eventually_lt_top`,
  `isBigOUniform_of_condExpENNReal_toReal_norm_rpow_of_eventually_lt_top`,
  `isLittleOUniform_prod_of_lintegral_norm_rpow_isLittleOUniformENNReal`, and
  `isBigOUniform_prod_of_lintegral_norm_rpow_isBigOUniformENNReal`.
- **Horn–Johnson (7.2.13) matrix square-root perturbation**:
  `opNorm_inv_cfc_sqrt_le` and `opNorm_cfc_sqrt_sub_le`.
- **`[Nontrivial]` non-vacuity witnesses**:
  `exists_tendstoUniformStdNormalCdf_and_not_witness`.

## Source correspondence

- `main_aos.tex`:
  - Section 5 (`\label{sect:theory}`, lines 1231–1236): `opNorm_inv_cfc_sqrt_le`,
    `opNorm_cfc_sqrt_sub_le`.
  - Appendix A: all uniform limit and Markov theorems listed above.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_09207

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Set WithLp
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

/-! ### 1. Uniform Orthant Normal Convergence and Uniform CLT (`lem:uniformCLT`) -/

section UniformCLT

/-- Uniform convergence of lower-orthant probabilities `(P p).real {ω | ∀ j, V p n ω j ≤ t j}` to
the standard multivariate normal CDF `multivariateStdNormalCdf t` over `p : κ` and `t : ι → ℝ`. -/
def TendstoUniformStdNormalCdf {κ Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : κ → Measure Ω) (V : κ → ℕ → Ω → EuclideanSpace ℝ ι) : Prop :=
  ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ p : κ, ∀ t : ι → ℝ,
    |(P p).real {ω | ∀ j, V p n ω j ≤ t j} - multivariateStdNormalCdf t| < ε

/-- Definitional unfolding of `ProbabilityTheory.TendstoUniformStdNormalCdf`. -/
theorem tendstoUniformStdNormalCdf_def {κ Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : κ → Measure Ω) (V : κ → ℕ → Ω → EuclideanSpace ℝ ι) :
    TendstoUniformStdNormalCdf P V =
      (∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ p : κ, ∀ t : ι → ℝ,
        |(P p).real {ω | ∀ j, V p n ω j ≤ t j} - multivariateStdNormalCdf t| < ε) := by rfl

@[simp, grind =]
theorem tendstoUniformStdNormalCdf_iff {κ Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : κ → Measure Ω) (V : κ → ℕ → Ω → EuclideanSpace ℝ ι) :
    TendstoUniformStdNormalCdf P V ↔
      ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ p : κ, ∀ t : ι → ℝ,
        |(P p).real {ω | ∀ j, V p n ω j ≤ t j} - multivariateStdNormalCdf t| < ε := by rfl

private lemma nullMeasurableSet_orthant_of_aemeasurable {Ω ι : Type*} [MeasurableSpace Ω]
    [Finite ι] {μ : Measure Ω} {V : Ω → EuclideanSpace ℝ ι} (hV : AEMeasurable V μ)
    (t : ι → ℝ) : NullMeasurableSet {ω | ∀ j, V ω j ≤ t j} μ := by
  have heq : {ω | ∀ j, V ω j ≤ t j} = V ⁻¹' {x : EuclideanSpace ℝ ι | ∀ j, x j ≤ t j} := rfl
  have hclosed : IsClosed {x : EuclideanSpace ℝ ι | ∀ j, x j ≤ t j} := by
    have hset : {x : EuclideanSpace ℝ ι | ∀ j, x j ≤ t j} = ⋂ j : ι, {x | x j ≤ t j} := by
      ext x; simp
    rw [hset]
    exact isClosed_iInter fun j ↦
      isClosed_le ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)) continuous_const
  rw [heq]
  exact hV.nullMeasurable hclosed.measurableSet

/-- Any `AEMeasurable` sequence satisfying `TendstoUniformStdNormalCdf` is `O_𝒫(1)`. -/
theorem TendstoUniformStdNormalCdf.isBigOUniform {κ Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : κ → Measure Ω} [∀ p, IsProbabilityMeasure (P p)]
    {V : κ → ℕ → Ω → EuclideanSpace ℝ ι} (hV_meas : ∀ p n, AEMeasurable (V p n) (P p))
    (hV : TendstoUniformStdNormalCdf P V) :
    IsBigOUniform P V := by
  classical
  rw [isBigOUniform_iff]
  intro ε hε
  by_cases hι : IsEmpty ι
  · refine ⟨1, one_pos, 0, fun n _ p ↦ ?_⟩
    have h0 (ω : Ω) : ‖V p n ω‖ = 0 := by rw [norm_eq_zero]; ext j; exact (hι.false j).elim
    have hempty : {ω | 1 < ‖V p n ω‖} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, h0, Set.mem_empty_iff_false, iff_false, not_lt]
      exact zero_le_one
    simpa only [hempty, measureReal_empty] using hε
  · have _ : Nonempty ι := not_isEmpty_iff.mp hι
    let d : ℝ := (Fintype.card ι : ℝ)
    have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
    let η : ℝ := ε / (4 * (d + 1))
    have hη_pos : 0 < η := by positivity
    have htop : Tendsto (fun K : ℝ ↦ 1 - multivariateStdNormalCdf (fun _ : ι ↦ K)) atTop (𝓝 0) := by
      have hprod : Tendsto (fun K : ℝ ↦ ∏ _ : ι, cdf (gaussianReal 0 1) K) atTop (𝓝 1) := by
        simpa only [Finset.prod_const_one] using
          tendsto_finsetProd Finset.univ fun (_ : ι) _ ↦ tendsto_cdf_atTop (gaussianReal 0 1)
      have hsub := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hprod
      simpa only [sub_self, multivariateStdNormalCdf_apply] using hsub
    have hbot : Tendsto (fun K : ℝ ↦ cdf (gaussianReal 0 1) (-K)) atTop (𝓝 0) :=
      (tendsto_cdf_atBot (gaussianReal 0 1)).comp tendsto_neg_atTop_atBot
    obtain ⟨K, hK_pos, hK_top, hK_bot⟩ :=
      ((eventually_gt_atTop (0 : ℝ)).and
        (((tendsto_order.mp htop).2 η hη_pos).and ((tendsto_order.mp hbot).2 η hη_pos))).exists
    obtain ⟨N, hN⟩ := hV η hη_pos
    let M : ℝ := Real.sqrt d * K + 1
    refine ⟨M, by positivity, N, fun n hn p ↦ ?_⟩
    have hcompl : (P p).real {ω | ∃ j, K < V p n ω j} < 2 * η := by
      have heq : {ω | ∃ j, K < V p n ω j} = ({ω | ∀ j, V p n ω j ≤ K} : Set Ω)ᶜ := by
        ext ω; simp [not_forall, not_le]
      rw [heq, measureReal_compl₀
        (nullMeasurableSet_orthant_of_aemeasurable (hV_meas p n) (fun _ ↦ K)), probReal_univ]
      linarith [(abs_lt.mp (hN n hn p (fun _ ↦ K))).1]
    have hlow (j₀ : ι) : (P p).real {ω | V p n ω j₀ ≤ -K} < 4 * η := by
      let t₀ : ι → ℝ := fun j ↦ if j = j₀ then -K else K
      have hsub : {ω | V p n ω j₀ ≤ -K} ⊆
          {ω | ∀ j, V p n ω j ≤ t₀ j} ∪ {ω | ∃ j, K < V p n ω j} := by
        intro ω (hω : V p n ω j₀ ≤ -K)
        by_cases hall : ∀ j, V p n ω j ≤ K
        · refine Or.inl fun j ↦ ?_
          by_cases hj : j = j₀
          · simpa only [t₀, hj, ↓reduceIte] using hω
          · simpa only [t₀, hj, ↓reduceIte] using hall j
        · push Not at hall; exact Or.inr hall
      have hcdf_le : multivariateStdNormalCdf t₀ ≤ cdf (gaussianReal 0 1) (-K) := by
        rw [multivariateStdNormalCdf_apply]
        calc ∏ j : ι, cdf (gaussianReal 0 1) (t₀ j)
            ≤ ∏ j : ι, (if j = j₀ then cdf (gaussianReal 0 1) (-K) else (1 : ℝ)) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ cdf_nonneg _ _) fun j _ ↦ by
                by_cases hj : j = j₀
                · simp [t₀, hj]
                · simp [t₀, hj, cdf_le_one]
          _ = cdf (gaussianReal 0 1) (-K) := by simp [Finset.prod_ite_eq']
      have h_orth : (P p).real {ω | ∀ j, V p n ω j ≤ t₀ j} < 2 * η := by
        linarith [(abs_lt.mp (hN n hn p t₀)).2, hcdf_le, hK_bot]
      exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_lt (by linarith)
    have hsub_norm : {ω | M < ‖V p n ω‖} ⊆
        {ω | ∃ j, K < V p n ω j} ∪ ⋃ j₀ : ι, {ω | V p n ω j₀ ≤ -K} := by
      intro ω (hω : M < ‖V p n ω‖)
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_exists,
        not_le, not_lt] at hnot
      have hsq : ‖V p n ω‖ ^ 2 < M ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ j : ι, ‖V p n ω j‖ ^ 2 ≤ ∑ _ : ι, K ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ by
                rw [Real.norm_eq_abs, sq_abs]
                exact (sq_le_sq.mpr (by
                  rw [abs_of_nonneg hK_pos.le]
                  exact abs_le.mpr ⟨(hnot.2 j).le, hnot.1 j⟩))
          _ = d * K ^ 2 := by simp [d, nsmul_eq_mul]
          _ = (Real.sqrt d * K) ^ 2 := by rw [mul_pow, Real.sq_sqrt hd_pos.le]
          _ < M ^ 2 := by dsimp only [M]; nlinarith [mul_nonneg (Real.sqrt_nonneg d) hK_pos.le]
      exact not_le_of_gt hω (le_of_sq_le_sq hsq.le (by positivity))
    have hunion : (P p).real (⋃ j₀ : ι, {ω | V p n ω j₀ ≤ -K}) ≤
        ∑ j₀ : ι, (P p).real {ω | V p n ω j₀ ≤ -K} := measureReal_iUnion_fintype_le _
    have hsum_low : ∑ j₀ : ι, (P p).real {ω | V p n ω j₀ ≤ -K} < d * (4 * η) := by
      calc ∑ j₀ : ι, (P p).real {ω | V p n ω j₀ ≤ -K}
          < ∑ _ : ι, 4 * η := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hlow j
        _ = d * (4 * η) := by simp [d, nsmul_eq_mul]
    have h4d : (4 * d + 2) * η < ε := by
      dsimp only [η]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    exact ((measureReal_mono hsub_norm).trans (measureReal_union_le _ _)).trans_lt (by linarith)

private lemma memLp_two_of_integrable_norm_rpow_two_add {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup E] {Z : Ω → E} {δ : ℝ} (hδ : 0 < δ)
    (hZ : AEStronglyMeasurable Z μ) (hint : Integrable (fun ω ↦ ‖Z ω‖ ^ (2 + δ)) μ) :
    MemLp Z 2 μ := by
  refine (memLp_two_iff_integrable_sq_norm hZ).mpr <|
    ((integrable_const (1 : ℝ)).add hint).mono' (hZ.norm.pow 2) (.of_forall fun ω ↦ ?_)
  simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg ‖Z ω‖)]
  have hnonneg : 0 ≤ ‖Z ω‖ ^ (2 + δ) := Real.rpow_nonneg (norm_nonneg _) _
  rcases le_or_gt ‖Z ω‖ 1 with hle | hgt
  · have hsq : ‖Z ω‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (Z ω)]
    linarith
  · have hsq : ‖Z ω‖ ^ 2 ≤ ‖Z ω‖ ^ (2 + δ) := by
      rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith)
    linarith

/-- **Appendix A Uniform CLT**: for a family `P : κ → Measure Ω` of
probability measures and i.i.d. centered `EuclideanSpace ℝ ι`-valued random vectors `ζ p i` with
identity covariance and a uniform `2 + η` moment bound (`c, η > 0`), the standardized partial sums
`(Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, ζ p i ω` converge uniformly in orthant CDF to
`multivariateStdNormalCdf`. -/
theorem tendstoUniformStdNormalCdf_inv_sqrt_smul_sum {κ Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : κ → Measure Ω} [∀ p, IsProbabilityMeasure (P p)]
    {ζ : κ → ℕ → Ω → EuclideanSpace ℝ ι} {c η : ℝ} (_hc : 0 < c) (hη : 0 < η)
    (hindep : ∀ p, iIndepFun (ζ p) (P p))
    (hident : ∀ p i, IdentDistrib (ζ p i) (ζ p 0) (P p) (P p))
    (hmean : ∀ p, ∫ ω, ζ p 0 ω ∂P p = 0)
    (hcov : ∀ p, ∀ a b : ι, ∫ ω, ζ p 0 ω a * ζ p 0 ω b ∂P p = (1 : Matrix ι ι ℝ) a b)
    (hmom_int : ∀ p, Integrable (fun ω ↦ ‖ζ p 0 ω‖ ^ (2 + η)) (P p))
    (hmom_le : ∀ p, ∫ ω, ‖ζ p 0 ω‖ ^ (2 + η) ∂P p ≤ c) :
    TendstoUniformStdNormalCdf P
      (fun p n ω ↦ (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, ζ p i ω) := by
  by_contra hnot
  simp only [tendstoUniformStdNormalCdf_iff, not_forall, not_exists, not_lt] at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  choose n hn_ge p t h_bad using hbad
  let X : ℕ → ℕ → Ω → EuclideanSpace ℝ ι := fun k i ω ↦ (Real.sqrt (n k : ℝ))⁻¹ • ζ (p k) i ω
  have hLp (k i : ℕ) (_ : i < n k) : MemLp (X k i) 2 (P (p k)) := by
    have h0 : MemLp (ζ (p k) 0) 2 (P (p k)) :=
      memLp_two_of_integrable_norm_rpow_two_add hη
        (hident (p k) 0).aemeasurable_fst.aestronglyMeasurable (hmom_int (p k))
    exact ((hident (p k) i).memLp_iff.mpr h0).const_smul (Real.sqrt (n k : ℝ))⁻¹
  have hindep_X (k : ℕ) : iIndepFun ((Finset.range (n k)).restrict (X k)) (P (p k)) :=
    ((hindep (p k)).restrict (Finset.range (n k))).comp
      (fun _ v ↦ (Real.sqrt (n k : ℝ))⁻¹ • v) (fun _ ↦ (continuous_const_smul _).measurable)
  have hmean_X (k i : ℕ) (_ : i < n k) : ∫ ω, X k i ω ∂P (p k) = 0 := by
    dsimp only [X]; rw [integral_smul, (hident (p k) i).integral_eq, hmean (p k), smul_zero]
  have hcov_X (a b : ι) :
      Tendsto (fun k ↦ ∑ i ∈ Finset.range (n k), ∫ ω, X k i ω a * X k i ω b ∂P (p k))
        atTop (𝓝 ((1 : Matrix ι ι ℝ) a b)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hnk_pos : (0 : ℝ) < n k := by exact_mod_cast hk.trans (hn_ge k)
    have hterm (i : ℕ) : ∫ ω, X k i ω a * X k i ω b ∂P (p k) =
        (n k : ℝ)⁻¹ * (1 : Matrix ι ι ℝ) a b := by
      have hid_ab : IdentDistrib (fun ω ↦ ζ (p k) i ω a * ζ (p k) i ω b)
          (fun ω ↦ ζ (p k) 0 ω a * ζ (p k) 0 ω b) (P (p k)) (P (p k)) :=
        (hident (p k) i).comp (u := fun v : EuclideanSpace ℝ ι ↦ v a * v b)
          ((((continuous_apply a).comp (PiLp.continuous_ofLp 2 _)).mul
            ((continuous_apply b).comp (PiLp.continuous_ofLp 2 _))).measurable)
      have hrew : (fun ω ↦ X k i ω a * X k i ω b) =
          fun ω ↦ (n k : ℝ)⁻¹ * (ζ (p k) i ω a * ζ (p k) i ω b) := by
        ext ω; simp only [X, PiLp.smul_apply, smul_eq_mul]
        rw [show (Real.sqrt (n k : ℝ))⁻¹ * ζ (p k) i ω a *
              ((Real.sqrt (n k : ℝ))⁻¹ * ζ (p k) i ω b) =
            ((Real.sqrt (n k : ℝ)) ^ 2)⁻¹ * (ζ (p k) i ω a * ζ (p k) i ω b) by ring,
          Real.sq_sqrt hnk_pos.le]
      rw [hrew, integral_const_mul, hid_ab.integral_eq, hcov (p k) a b]
    simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hnk_pos.ne', one_mul]
  have hlind_X (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun k ↦ ∑ i ∈ Finset.range (n k),
        ∫ ω in {ω | δ < ‖X k i ω‖}, ‖X k i ω‖ ^ 2 ∂P (p k)) atTop (𝓝 0) := by
    have ht_pow : Tendsto (fun k : ℕ ↦ c * δ ^ (-η) * (n k : ℝ) ^ (-η / 2)) atTop (𝓝 0) := by
      have hn_top : Tendsto (fun k : ℕ ↦ (n k : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono hn_ge tendsto_id)
      simpa only [mul_zero, Function.comp_apply, ← neg_div] using
        ((tendsto_rpow_neg_atTop (by positivity : 0 < η / 2)).comp hn_top).const_mul
          (c * δ ^ (-η))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_pow
      (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hnk_pos : (0 : ℝ) < n k := by exact_mod_cast hk.trans (hn_ge k)
    have hsqrt_pos : 0 < Real.sqrt (n k : ℝ) := Real.sqrt_pos.mpr hnk_pos
    have hterm (i : ℕ) (hi : i ∈ Finset.range (n k)) :
        ∫ ω in {ω | δ < ‖X k i ω‖}, ‖X k i ω‖ ^ 2 ∂P (p k) ≤
          (n k : ℝ)⁻¹ * (Real.sqrt (n k : ℝ) * δ) ^ (-η) * c := by
      have hhi : i < n k := Finset.mem_range.mp hi
      have hnorm_sq : Integrable (fun ω ↦ ‖X k i ω‖ ^ 2) (P (p k)) :=
        (memLp_two_iff_integrable_sq_norm (hLp k i hhi).aestronglyMeasurable).mp (hLp k i hhi)
      have hid_mom : IdentDistrib (fun ω ↦ ‖ζ (p k) i ω‖ ^ (2 + η))
          (fun ω ↦ ‖ζ (p k) 0 ω‖ ^ (2 + η)) (P (p k)) (P (p k)) :=
        (hident (p k) i).comp (u := fun v : EuclideanSpace ℝ ι ↦ ‖v‖ ^ (2 + η))
          (continuous_norm.rpow_const (fun _ ↦ Or.inr (by positivity))).measurable
      have hint_mom : Integrable (fun ω ↦ ‖ζ (p k) i ω‖ ^ (2 + η)) (P (p k)) :=
        hid_mom.integrable_iff.mpr (hmom_int (p k))
      have hs_meas : NullMeasurableSet {ω | δ < ‖X k i ω‖} (P (p k)) :=
        (continuous_norm.measurable.comp_aemeasurable (hLp k i hhi).aemeasurable).nullMeasurable
          measurableSet_Ioi
      have hmono : ∫ ω in {ω | δ < ‖X k i ω‖}, ‖X k i ω‖ ^ 2 ∂P (p k) ≤
          ∫ ω in {ω | δ < ‖X k i ω‖},
            (n k : ℝ)⁻¹ * (Real.sqrt (n k : ℝ) * δ) ^ (-η) * ‖ζ (p k) i ω‖ ^ (2 + η) ∂P (p k) := by
        refine setIntegral_mono_ae_restrict hnorm_sq.integrableOn
          (hint_mom.const_mul _).integrableOn ?_
        filter_upwards [ae_restrict_mem₀ hs_meas] with ω (hω : δ < ‖X k i ω‖)
        have hX_norm : ‖X k i ω‖ = (Real.sqrt (n k : ℝ))⁻¹ * ‖ζ (p k) i ω‖ := by
          dsimp only [X]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]
        have hgt : Real.sqrt (n k : ℝ) * δ < ‖ζ (p k) i ω‖ := by
          rw [hX_norm] at hω
          calc Real.sqrt (n k : ℝ) * δ
              < Real.sqrt (n k : ℝ) * ((Real.sqrt (n k : ℝ))⁻¹ * ‖ζ (p k) i ω‖) :=
                mul_lt_mul_of_pos_left hω hsqrt_pos
            _ = ‖ζ (p k) i ω‖ := by rw [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul]
        have hrpow : (Real.sqrt (n k : ℝ) * δ) ^ η ≤ ‖ζ (p k) i ω‖ ^ η :=
          Real.rpow_le_rpow (by positivity) hgt.le hη.le
        have hpos_t : 0 < Real.sqrt (n k : ℝ) * δ := mul_pos hsqrt_pos hδ
        have h2 : ‖ζ (p k) i ω‖ ^ 2 ≤
            (Real.sqrt (n k : ℝ) * δ) ^ (-η) * ‖ζ (p k) i ω‖ ^ (2 + η) := by
          calc ‖ζ (p k) i ω‖ ^ 2
              = (Real.sqrt (n k : ℝ) * δ) ^ (-η) *
                  ((Real.sqrt (n k : ℝ) * δ) ^ η * ‖ζ (p k) i ω‖ ^ 2) := by
                rw [← mul_assoc, ← Real.rpow_add hpos_t, neg_add_cancel, Real.rpow_zero, one_mul]
            _ ≤ (Real.sqrt (n k : ℝ) * δ) ^ (-η) * (‖ζ (p k) i ω‖ ^ η * ‖ζ (p k) i ω‖ ^ 2) := by
                gcongr
            _ = (Real.sqrt (n k : ℝ) * δ) ^ (-η) * ‖ζ (p k) i ω‖ ^ (2 + η) := by
                congr 1; rw [← Real.rpow_two, ← Real.rpow_add (hpos_t.trans hgt), add_comm 2 η]
        rw [hX_norm, mul_pow, inv_pow, Real.sq_sqrt hnk_pos.le, mul_assoc]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      refine hmono.trans ?_
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (setIntegral_le_integral hint_mom
        (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)).trans <| by
          rw [hid_mom.integral_eq]; exact hmom_le (p k)
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hpow : (Real.sqrt (n k : ℝ) * δ) ^ (-η) = (n k : ℝ) ^ (-η / 2) * δ ^ (-η) := by
      rw [Real.mul_rpow hsqrt_pos.le hδ.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hnk_pos.le]
      congr 2; ring
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hnk_pos.ne', one_mul, hpow]; ring
  let μ_std : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 (1 : Matrix ι ι ℝ)
  have hclt := tendstoInDistribution_sum_multivariateGaussian_of_lindeberg
    (P := fun k ↦ P (p k)) (P' := μ_std) (Z := id)
    Matrix.PosDef.one.posSemidef hLp hindep_X hmean_X hlind_X hcov_X HasLaw.id
  have hsum_eq : (fun k ω ↦ ∑ i ∈ Finset.range (n k), X k i ω) =
      fun k ω ↦ (Real.sqrt (n k : ℝ))⁻¹ • ∑ i ∈ Finset.range (n k), ζ (p k) i ω := by
    ext k ω j; simp [X, Finset.smul_sum]
  rw [hsum_eq] at hclt
  have hsup := (tendstoInDistribution_multivariateGaussian_zero_one_iff_sSup_orthant
    hclt.forall_aemeasurable HasLaw.id).mp hclt
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hsup) ε hε)
  have hdist := hK K le_rfl
  have hbdd := bddAbove_range_abs_orthant_sub (P (p K))
    (fun ω ↦ (Real.sqrt (n K : ℝ))⁻¹ • ∑ i ∈ Finset.range (n K), ζ (p K) i ω)
    multivariateStdNormalCdf_nonneg multivariateStdNormalCdf_le_one
  have hle_sup := (h_bad K).trans (le_csSup hbdd ⟨t K, rfl⟩)
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (Real.sSup_nonneg fun _ hy ↦ by rcases hy with ⟨_, rfl⟩; exact abs_nonneg _)]
    at hdist
  exact not_lt_of_ge hle_sup hdist

end UniformCLT

/-! ### 2. Appendix A Uniform Weak Law of Large Numbers (`lem:uniformWLLN`) -/

section UniformWLLN

/-- **Appendix A Uniform WLLN**: for a family `P : κ → Measure Ω` of
probability measures and i.i.d. centered real random variables `ζ p i` with a uniform `1 + η`
moment bound (`c, η > 0`), the sample averages `(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ζ p i ω` are
`o_𝒫(1)`. -/
theorem isLittleOUniform_inv_mul_sum {κ Ω : Type*} [MeasurableSpace Ω]
    {P : κ → Measure Ω} [∀ p, IsProbabilityMeasure (P p)]
    {ζ : κ → ℕ → Ω → ℝ} {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    (hindep : ∀ p, iIndepFun (ζ p) (P p))
    (hident : ∀ p i, IdentDistrib (ζ p i) (ζ p 0) (P p) (P p))
    (hmean : ∀ p, ∫ ω, ζ p 0 ω ∂P p = 0)
    (hmom_int : ∀ p, Integrable (fun ω ↦ |ζ p 0 ω| ^ (1 + η)) (P p))
    (hmom_le : ∀ p, ∫ ω, |ζ p 0 ω| ^ (1 + η) ∂P p ≤ c) :
    IsLittleOUniform P (fun p n ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ζ p i ω) := by
  classical
  let η₀ : ℝ := min η 1
  have hη₀_pos : 0 < η₀ := lt_min hη zero_lt_one
  have hη₀_le1 : η₀ ≤ 1 := min_le_right η 1
  have hη₀_le : η₀ ≤ η := min_le_left η 1
  have hpt_le (x : ℝ) : |x| ^ (1 + η₀) ≤ 1 + |x| ^ (1 + η) := by
    rcases le_or_gt |x| 1 with hle | hgt
    · exact (Real.rpow_le_one (abs_nonneg _) hle (by positivity)).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
    · exact (Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith)).trans
        (le_add_of_nonneg_left zero_le_one)
  have hmom₀_int (p : κ) : Integrable (fun ω ↦ |ζ p 0 ω| ^ (1 + η₀)) (P p) := by
    refine ((integrable_const (1 : ℝ)).add (hmom_int p)).mono'
      ((continuous_abs.rpow_const (fun _ ↦ Or.inr (by positivity))).measurable.comp_aemeasurable
        (hident p 0).aemeasurable_fst).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hpt_le (ζ p 0 ω)
  have hmom₀_le (p : κ) : ∫ ω, |ζ p 0 ω| ^ (1 + η₀) ∂P p ≤ 1 + c := by
    calc ∫ ω, |ζ p 0 ω| ^ (1 + η₀) ∂P p
        ≤ ∫ ω, (1 + |ζ p 0 ω| ^ (1 + η)) ∂P p :=
          integral_mono (hmom₀_int p) ((integrable_const 1).add (hmom_int p))
            (fun ω ↦ hpt_le (ζ p 0 ω))
      _ = 1 + ∫ ω, |ζ p 0 ω| ^ (1 + η) ∂P p := by
          rw [integral_add (integrable_const 1) (hmom_int p), integral_const, probReal_univ,
            smul_eq_mul, mul_one]
      _ ≤ 1 + c := add_le_add le_rfl (hmom_le p)
  have hζ_int (p : κ) (i : ℕ) : Integrable (ζ p i) (P p) := by
    refine ((integrable_const (1 : ℝ)).add
      (((hident p i).comp (u := fun x : ℝ ↦ |x| ^ (1 + η))
        (continuous_abs.rpow_const (fun _ ↦ Or.inr (by positivity))).measurable).integrable_iff.mpr
        (hmom_int p))).mono' (hident p i).aemeasurable_fst.aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    rcases le_or_gt |ζ p i ω| 1 with hle | hgt
    · exact hle.trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
    · exact ((Real.rpow_one |ζ p i ω|).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith))).trans
        (le_add_of_nonneg_left zero_le_one)
  rw [isLittleOUniform_iff]
  intro ε hε δ hδ
  have hlim_pow : Tendsto (fun n : ℕ ↦ (1 + c) * (n : ℝ) ^ (-η₀)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      ((tendsto_rpow_neg_atTop hη₀_pos).comp tendsto_natCast_atTop_atTop).const_mul (1 + c)
  have hlim_var : Tendsto (fun n : ℕ ↦ (9 / ε ^ 2) * (1 + c) * (n : ℝ) ^ (-η₀)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      ((tendsto_rpow_neg_atTop hη₀_pos).comp tendsto_natCast_atTop_atTop).const_mul
        ((9 / ε ^ 2) * (1 + c))
  obtain ⟨N, hN_pos, hN_pow1, hN_pow2, hN_var⟩ :=
    ((eventually_ge_atTop 1).and
      (((tendsto_order.mp hlim_pow).2 (ε / 3) (by positivity)).and
        (((tendsto_order.mp hlim_pow).2 (δ / 3) (by positivity)).and
          ((tendsto_order.mp hlim_var).2 (δ / 3) (by positivity))))).exists
  refine ⟨N, fun n hn p ↦ ?_⟩
  have hn1 : 1 ≤ n := hN_pos.trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hpow_le : (n : ℝ) ^ (-η₀) ≤ (N : ℝ) ^ (-η₀) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hn) (neg_nonpos.mpr hη₀_pos.le)
  have hn_pow1 : (1 + c) * (n : ℝ) ^ (-η₀) < ε / 3 := by
    nlinarith [mul_le_mul_of_nonneg_left hpow_le (by positivity : 0 ≤ 1 + c)]
  have hn_pow2 : (1 + c) * (n : ℝ) ^ (-η₀) < δ / 3 := by
    nlinarith [mul_le_mul_of_nonneg_left hpow_le (by positivity : 0 ≤ 1 + c)]
  have hn_var : (9 / ε ^ 2) * (1 + c) * (n : ℝ) ^ (-η₀) < δ / 3 := by
    nlinarith [mul_le_mul_of_nonneg_left hpow_le (by positivity : 0 ≤ (9 / ε ^ 2) * (1 + c))]
  let trunc : ℝ → ℝ := fun x ↦ if |x| ≤ (n : ℝ) then x else 0
  let tail : ℝ → ℝ := fun x ↦ if (n : ℝ) < |x| then x else 0
  have htrunc_meas : Measurable trunc :=
    Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_id measurable_const
  let U : ℕ → Ω → ℝ := fun i ω ↦ trunc (ζ p i ω)
  let V : ℕ → Ω → ℝ := fun i ω ↦ tail (ζ p i ω)
  have hdecomp (i : ℕ) (ω : Ω) : ζ p i ω = U i ω + V i ω := by
    dsimp only [U, V, trunc, tail]
    split_ifs with h1 h2
    · linarith
    · ring
    · ring
    · exact absurd (lt_of_not_ge h1) ‹_›
  have hU_mem (i : ℕ) : MemLp (U i) 2 (P p) := by
    refine memLp_of_bounded (a := -(n : ℝ)) (b := (n : ℝ)) (ae_of_all _ fun ω ↦ ?_)
      (htrunc_meas.comp_aemeasurable (hident p i).aemeasurable_fst).aestronglyMeasurable 2
    change trunc (ζ p i ω) ∈ Set.Icc (-(n : ℝ)) (n : ℝ)
    dsimp only [trunc]
    split_ifs with h
    · exact abs_le.mp h
    · exact ⟨by linarith, by positivity⟩
  have hU_int (i : ℕ) : Integrable (U i) (P p) := (hU_mem i).integrable one_le_two
  have hV_int (i : ℕ) : Integrable (V i) (P p) := by
    have hV_eq : V i = fun ω ↦ ζ p i ω - U i ω := funext fun ω ↦ by linarith [hdecomp i ω]
    rw [hV_eq]; exact (hζ_int p i).sub (hU_int i)
  have hEU_bound : |∫ ω, U 0 ω ∂P p| ≤ (1 + c) * (n : ℝ) ^ (-η₀) := by
    have hsum0 : ∫ ω, U 0 ω ∂P p + ∫ ω, V 0 ω ∂P p = 0 := by
      rw [← integral_add (hU_int 0) (hV_int 0)]
      simpa only [← hdecomp 0] using hmean p
    have hEU_eq : |∫ ω, U 0 ω ∂P p| = |∫ ω, V 0 ω ∂P p| := by
      rw [show ∫ ω, U 0 ω ∂P p = -(∫ ω, V 0 ω ∂P p) by linarith, abs_neg]
    rw [hEU_eq]
    refine (abs_integral_le_integral_abs).trans ?_
    have hpt (ω : Ω) : |V 0 ω| ≤ (n : ℝ) ^ (-η₀) * |ζ p 0 ω| ^ (1 + η₀) := by
      dsimp only [V, tail]
      split_ifs with h
      · calc |ζ p 0 ω| = (n : ℝ) ^ (-η₀) * ((n : ℝ) ^ η₀ * |ζ p 0 ω|) := by
              rw [← mul_assoc, ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, one_mul]
          _ ≤ (n : ℝ) ^ (-η₀) * (|ζ p 0 ω| ^ η₀ * |ζ p 0 ω|) := by
              refine mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hn_pos.le h.le hη₀_pos.le)
                  (abs_nonneg _)) (by positivity)
          _ = (n : ℝ) ^ (-η₀) * |ζ p 0 ω| ^ (1 + η₀) := by
              have hζ_pos : 0 < |ζ p 0 ω| := hn_pos.trans h
              have hpow_eq : |ζ p 0 ω| ^ η₀ * |ζ p 0 ω| = |ζ p 0 ω| ^ (1 + η₀) := by
                rw [mul_comm, add_comm]
                calc |ζ p 0 ω| * |ζ p 0 ω| ^ η₀
                    = |ζ p 0 ω| ^ (1 : ℝ) * |ζ p 0 ω| ^ η₀ := by rw [Real.rpow_one]
                  _ = |ζ p 0 ω| ^ (1 + η₀) := (Real.rpow_add hζ_pos 1 η₀).symm
                  _ = |ζ p 0 ω| ^ (η₀ + 1) := by rw [add_comm]
              rw [hpow_eq]
      · simp only [abs_zero]
        exact mul_nonneg (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg (abs_nonneg _) _)
    calc ∫ ω, |V 0 ω| ∂P p
        ≤ ∫ ω, (n : ℝ) ^ (-η₀) * |ζ p 0 ω| ^ (1 + η₀) ∂P p :=
          integral_mono (hV_int 0).abs ((hmom₀_int p).const_mul _) hpt
      _ = (n : ℝ) ^ (-η₀) * ∫ ω, |ζ p 0 ω| ^ (1 + η₀) ∂P p := integral_const_mul _ _
      _ ≤ (n : ℝ) ^ (-η₀) * (1 + c) := mul_le_mul_of_nonneg_left (hmom₀_le p) (by positivity)
      _ = (1 + c) * (n : ℝ) ^ (-η₀) := mul_comm _ _
  have hEU_same (i : ℕ) : ∫ ω, U i ω ∂P p = ∫ ω, U 0 ω ∂P p :=
    ((hident p i).comp htrunc_meas).integral_eq
  have hU2_bound : ∫ ω, U 0 ω ^ 2 ∂P p ≤ (n : ℝ) ^ (1 - η₀) * (1 + c) := by
    have hpt (ω : Ω) : U 0 ω ^ 2 ≤ (n : ℝ) ^ (1 - η₀) * |ζ p 0 ω| ^ (1 + η₀) := by
      dsimp only [U, trunc]
      split_ifs with h
      · have h1m : 0 ≤ 1 - η₀ := sub_nonneg.mpr hη₀_le1
        calc ζ p 0 ω ^ 2 = |ζ p 0 ω| ^ ((1 - η₀) + (1 + η₀)) := by
              rw [← sq_abs, show (1 - η₀) + (1 + η₀) = (2 : ℝ) by ring, Real.rpow_two]
          _ = |ζ p 0 ω| ^ (1 - η₀) * |ζ p 0 ω| ^ (1 + η₀) := by
              rcases eq_or_lt_of_le (abs_nonneg (ζ p 0 ω)) with h0 | hpos
              · rw [← h0, show (1 - η₀) + (1 + η₀) = (2 : ℝ) by ring, Real.rpow_two, sq, zero_mul,
                  Real.zero_rpow (by linarith : 1 + η₀ ≠ 0), mul_zero]
              · exact Real.rpow_add hpos _ _
          _ ≤ (n : ℝ) ^ (1 - η₀) * |ζ p 0 ω| ^ (1 + η₀) :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) h h1m)
                (Real.rpow_nonneg (abs_nonneg _) _)
      · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact mul_nonneg (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg (abs_nonneg _) _)
    calc ∫ ω, U 0 ω ^ 2 ∂P p
        ≤ ∫ ω, (n : ℝ) ^ (1 - η₀) * |ζ p 0 ω| ^ (1 + η₀) ∂P p :=
          integral_mono (hU_mem 0).integrable_sq ((hmom₀_int p).const_mul _) hpt
      _ = (n : ℝ) ^ (1 - η₀) * ∫ ω, |ζ p 0 ω| ^ (1 + η₀) ∂P p := integral_const_mul _ _
      _ ≤ (n : ℝ) ^ (1 - η₀) * (1 + c) := mul_le_mul_of_nonneg_left (hmom₀_le p) (by positivity)
  have htail_prob : (P p).real {ω | ∃ i ∈ Finset.range n, (n : ℝ) < |ζ p i ω|} < δ / 3 := by
    have hsub : {ω | ∃ i ∈ Finset.range n, (n : ℝ) < |ζ p i ω|} =
        ⋃ i ∈ Finset.range n, {ω | (n : ℝ) < |ζ p i ω|} := by ext ω; simp
    rw [hsub]
    have h_union : (P p).real (⋃ i ∈ Finset.range n, {ω | (n : ℝ) < |ζ p i ω|}) ≤
        ∑ i ∈ Finset.range n, (P p).real {ω | (n : ℝ) < |ζ p i ω|} :=
      measureReal_biUnion_finset_le _ _
    have h_each (i : ℕ) :
        (P p).real {ω | (n : ℝ) < |ζ p i ω|} ≤ (1 + c) * (n : ℝ) ^ (-(1 + η₀)) := by
      have hid_rpow : IdentDistrib (fun ω ↦ |ζ p i ω| ^ (1 + η₀))
          (fun ω ↦ |ζ p 0 ω| ^ (1 + η₀)) (P p) (P p) :=
        (hident p i).comp (u := fun x : ℝ ↦ |x| ^ (1 + η₀))
          (continuous_abs.rpow_const (fun _ ↦ Or.inr (by positivity))).measurable
      have hint_i : Integrable (fun ω ↦ |ζ p i ω| ^ (1 + η₀)) (P p) :=
        hid_rpow.integrable_iff.mpr (hmom₀_int p)
      have hsub_i : {ω | (n : ℝ) < |ζ p i ω|} ⊆
          {ω | (n : ℝ) ^ (1 + η₀) ≤ |ζ p i ω| ^ (1 + η₀)} := fun ω (hω : (n : ℝ) < |ζ p i ω|) ↦
        Real.rpow_le_rpow hn_pos.le hω.le (by positivity)
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hint_i ((n : ℝ) ^ (1 + η₀))
      have hpow_pos : 0 < (n : ℝ) ^ (1 + η₀) := Real.rpow_pos_of_pos hn_pos _
      calc (P p).real {ω | (n : ℝ) < |ζ p i ω|}
          ≤ (P p).real {ω | (n : ℝ) ^ (1 + η₀) ≤ |ζ p i ω| ^ (1 + η₀)} :=
            measureReal_mono hsub_i
        _ ≤ ((n : ℝ) ^ (1 + η₀))⁻¹ * ∫ ω, |ζ p i ω| ^ (1 + η₀) ∂P p :=
            (le_inv_mul_iff₀ hpow_pos).mpr hmarkov
        _ = (n : ℝ) ^ (-(1 + η₀)) * ∫ ω, |ζ p 0 ω| ^ (1 + η₀) ∂P p := by
            rw [Real.rpow_neg hn_pos.le, hid_rpow.integral_eq]
        _ ≤ (n : ℝ) ^ (-(1 + η₀)) * (1 + c) :=
            mul_le_mul_of_nonneg_left (hmom₀_le p) (by positivity)
        _ = (1 + c) * (n : ℝ) ^ (-(1 + η₀)) := mul_comm _ _
    calc (P p).real (⋃ i ∈ Finset.range n, {ω | (n : ℝ) < |ζ p i ω|})
        ≤ ∑ _ ∈ Finset.range n, (1 + c) * (n : ℝ) ^ (-(1 + η₀)) :=
          h_union.trans (Finset.sum_le_sum fun i _ ↦ h_each i)
      _ = (1 + c) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 + η₀))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Real.rpow_one]; ring
      _ = (1 + c) * (n : ℝ) ^ (-η₀) := by rw [← Real.rpow_add hn_pos]; congr 2; ring
      _ < δ / 3 := hn_pow2
  have hcheb : (P p).real
      {ω | ε / 3 < |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (U i ω - ∫ ω', U 0 ω' ∂P p)|} < δ / 3 := by
    let S_U : Ω → ℝ := fun ω ↦ ∑ i ∈ Finset.range n, U i ω
    have hS_U_mem : MemLp S_U 2 (P p) := memLp_finsetSum (Finset.range n) fun i _ ↦ hU_mem i
    have hS_mean : ∫ ω, S_U ω ∂P p = (n : ℝ) * ∫ ω, U 0 ω ∂P p := by
      dsimp only [S_U]
      rw [integral_finsetSum _ fun i _ ↦ hU_int i]
      simp_rw [hEU_same, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsub_c : {ω | ε / 3 < |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (U i ω - ∫ ω', U 0 ω' ∂P p)|} ⊆
        {ω | (n : ℝ) * (ε / 3) ≤ |S_U ω - ∫ ω', S_U ω' ∂P p|} := by
      intro ω (hω : ε / 3 < |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (U i ω - ∫ ω', U 0 ω' ∂P p)|)
      have heq_sum : ∑ i ∈ Finset.range n, (U i ω - ∫ ω', U 0 ω' ∂P p) =
          S_U ω - ∫ ω', S_U ω' ∂P p := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hS_mean]
      rw [heq_sum, abs_mul, abs_inv, abs_of_pos hn_pos] at hω
      exact ((lt_inv_mul_iff₀' hn_pos).mp hω).le.trans_eq' (mul_comm _ _)
    have hcheb_enn := meas_ge_le_variance_div_sq hS_U_mem (by positivity : 0 < (n : ℝ) * (ε / 3))
    have hcheb_real : (P p).real {ω | (n : ℝ) * (ε / 3) ≤ |S_U ω - ∫ ω', S_U ω' ∂P p|} ≤
        Var[S_U; P p] / ((n : ℝ) * (ε / 3)) ^ 2 := by
      rw [Measure.real]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb_enn).trans_eq
        (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)))
    have hvar_sum : Var[S_U; P p] = ∑ i ∈ Finset.range n, Var[U i; P p] := by
      have hpwise : Set.Pairwise ↑(Finset.range n) fun i j ↦ U i ⟂ᵢ[P p] U j := fun i _ j _ hij ↦
        ((hindep p).indepFun hij).comp htrunc_meas htrunc_meas
      have hsum_eq : S_U = ∑ i ∈ Finset.range n, U i := funext fun ω ↦ by simp [S_U]
      simpa only [← hsum_eq] using IndepFun.variance_sum (fun i _ ↦ hU_mem i) hpwise
    have hvar_each (i : ℕ) : Var[U i; P p] ≤ (n : ℝ) ^ (1 - η₀) * (1 + c) := by
      have hid_U : IdentDistrib (U i) (U 0) (P p) (P p) := (hident p i).comp htrunc_meas
      have hvar_eq : Var[U i; P p] = Var[U 0; P p] := by
        rw [← variance_id_map (hU_mem i).aemeasurable, hid_U.map_eq,
          variance_id_map (hU_mem 0).aemeasurable]
      rw [hvar_eq]
      exact (variance_le_expectation_sq (hU_mem 0).aestronglyMeasurable).trans hU2_bound
    calc (P p).real {ω | ε / 3 < |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (U i ω - ∫ ω', U 0 ω' ∂P p)|}
        ≤ Var[S_U; P p] / ((n : ℝ) * (ε / 3)) ^ 2 := (measureReal_mono hsub_c).trans hcheb_real
      _ ≤ (∑ _ ∈ Finset.range n, (n : ℝ) ^ (1 - η₀) * (1 + c)) / ((n : ℝ) * (ε / 3)) ^ 2 := by
          gcongr; rw [hvar_sum]; exact Finset.sum_le_sum fun i _ ↦ hvar_each i
      _ = (9 / ε ^ 2) * (1 + c) * ((n : ℝ) ^ (1 - η₀) * (n : ℝ)⁻¹) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hn_pos.ne', hε.ne']; ring
      _ = (9 / ε ^ 2) * (1 + c) * (n : ℝ) ^ (-η₀) := by
          congr 1; rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; congr 1; ring
      _ < δ / 3 := hn_var
  have hsub_final : {ω | ε < ‖(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ζ p i ω‖} ⊆
      {ω | ∃ i ∈ Finset.range n, (n : ℝ) < |ζ p i ω|} ∪
        {ω | ε / 3 < |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (U i ω - ∫ ω', U 0 ω' ∂P p)|} := by
    intro ω (hω : ε < ‖(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ζ p i ω‖)
    rw [Real.norm_eq_abs] at hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hnot
    have hV0 (i : ℕ) (hi : i ∈ Finset.range n) : V i ω = 0 := by
      dsimp only [V, tail]
      split_ifs with hlt
      · exact absurd hlt (not_lt.mpr (hnot.1 i hi))
      · rfl
    have hsum_eq : ∑ i ∈ Finset.range n, ζ p i ω = ∑ i ∈ Finset.range n, U i ω :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hdecomp i ω, hV0 i hi, add_zero]
    have hsplit : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ζ p i ω =
        ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (U i ω - ∫ ω', U 0 ω' ∂P p)) + ∫ ω', U 0 ω' ∂P p := by
      rw [hsum_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_sub, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul, sub_add_cancel]
    have habs_le : |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ζ p i ω| < ε := by
      rw [hsplit]
      exact (abs_add_le _ _).trans_lt (by linarith [hnot.2, hEU_bound, hn_pow1])
    exact not_lt_of_ge habs_le.le hω
  exact ((measureReal_mono hsub_final).trans (measureReal_union_le _ _)).trans_lt
    (by linarith [htail_prob, hcheb])

end UniformWLLN

/-! ### 3. Matrix Neumann Perturbation and Horn–Johnson (7.2.13) Square-Root Perturbation -/

section NeumannAndSqrtPerturbation

/-- If `‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (M - 1)‖ < 1`, then `M` is invertible
(`IsUnit M`). -/
theorem isUnit_of_opNorm_sub_one_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (M - 1)‖ < 1) :
    IsUnit M := by
  by_cases hι : IsEmpty ι
  · have hM1 : M = 1 := by ext i j; exact (hι.false i).elim
    rw [hM1]; exact isUnit_one
  · have heq : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M =
        1 + Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (M - 1) := by
      rw [← map_one (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)), ← map_add, add_sub_cancel]
    have hunit_clm : IsUnit (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M) := by
      rw [heq]; exact NormedRing.isUnit_one_add_of_norm_lt_one hM
    simpa using hunit_clm.map ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm.toRingHom)

/-- Neumann perturbation bound: if `‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (M - 1)‖ < 1`, then
`‖toEuclideanCLM (M⁻¹ - 1)‖ ≤ ‖toEuclideanCLM (M - 1)‖ / (1 - ‖toEuclideanCLM (M - 1)‖)`. -/
theorem opNorm_inv_sub_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (M - 1)‖ < 1) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (M⁻¹ - 1)‖ ≤
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (M - 1)‖ /
        (1 - ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (M - 1)‖) := by
  by_cases hι : IsEmpty ι
  · have h0 : M⁻¹ - 1 = 0 := by ext i j; exact (hι.false i).elim
    rw [h0, map_zero, norm_zero]
    exact div_nonneg (norm_nonneg _) (sub_nonneg.mpr hM.le)
  · have _ : Nonempty ι := not_isEmpty_iff.mp hι
    have _ : Nontrivial (EuclideanSpace ℝ ι) :=
      let ⟨i₀⟩ := ‹Nonempty ι›
      ⟨⟨(0 : EuclideanSpace ℝ ι), (WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ)) : EuclideanSpace ℝ ι),
        fun h ↦ (zero_ne_one (α := ℝ)) (by
          have hv := congrArg (fun v : EuclideanSpace ℝ ι ↦ v i₀) h
          simp at hv)⟩⟩
    have hunit : IsUnit M := isUnit_of_opNorm_sub_one_lt_one hM
    let T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (M - 1)
    let clmM := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M
    let clmMinv := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M⁻¹
    have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hunit
    have hmul₁ : clmM * clmMinv = 1 := by
      dsimp only [clmM, clmMinv]
      rw [← map_mul, Matrix.mul_nonsing_inv M hdet, map_one]
    have hmul₂ : clmMinv * clmM = 1 := by
      dsimp only [clmM, clmMinv]
      rw [← map_mul, Matrix.nonsing_inv_mul M hdet, map_one]
    let u : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)ˣ := ⟨clmM, clmMinv, hmul₁, hmul₂⟩
    have hinv_eq : clmMinv = Ring.inverse (1 + T) := by
      have heq : 1 + T = (u : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) := by
        dsimp only [u, clmM, T]
        rw [← map_one (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)), ← map_add, add_sub_cancel]
      rw [heq, Ring.inverse_unit u]
      rfl
    have hdiff : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (M⁻¹ - 1) = Ring.inverse (1 + T) - 1 := by
      rw [map_sub, map_one]
      exact congrArg (· - 1) hinv_eq
    rw [hdiff]
    exact NormedRing.norm_inverse_one_add_sub_one_le hM

private lemma inner_toEuclideanCLM_cfc_sqrt_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.PosDef) {c₁ : ℝ} (_hc₁ : 0 < c₁)
    (hB_lo : ∀ x : EuclideanSpace ℝ ι, c₁ * ‖x‖ ^ 2 ≤ ⟪x, B.toEuclideanLin x⟫)
    (y : EuclideanSpace ℝ ι) :
    Real.sqrt c₁ * ‖y‖ ^ 2 ≤ ⟪Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt B) y, y⟫ := by
  classical
  let S : Matrix ι ι ℝ := CFC.sqrt B
  have hS : S.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg B)
  have hSS : S * S = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  let b := hS.isHermitian.eigenvectorBasis
  let μ := hS.isHermitian.eigenvalues
  have hS_eig (j : ι) : S.toEuclideanLin (b j) = (μ j) • b j := by
    apply WithLp.ofLp_injective 2
    simpa only [toLpLin_apply, WithLp.ofLp_smul] using hS.isHermitian.mulVec_eigenvectorBasis j
  have hB_eig (j : ι) : B.toEuclideanLin (b j) = (μ j ^ 2) • b j := by
    calc B.toEuclideanLin (b j) = Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B (b j) := rfl
      _ = (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) S *
            Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) S) (b j) := by
          rw [← hSS, map_mul]
      _ = S.toEuclideanLin (S.toEuclideanLin (b j)) := rfl
      _ = S.toEuclideanLin ((μ j) • b j) := by rw [hS_eig]
      _ = (μ j ^ 2) • b j := by rw [map_smul, hS_eig, smul_smul, sq]
  have hsqrt_le (j : ι) : Real.sqrt c₁ ≤ μ j := by
    have hlo := hB_lo (b j)
    have hnorm : ‖b j‖ = 1 := b.orthonormal.1 j
    rw [hB_eig j, inner_smul_right, real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one] at hlo
    exact Real.sqrt_le_iff.mpr ⟨hS.eigenvalues_nonneg j, by linarith⟩
  have hy_repr : y = ∑ j : ι, ⟪b j, y⟫ • b j := (b.sum_repr' y).symm
  have hSy : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) S y = ∑ j : ι, (⟪b j, y⟫ * μ j) • b j := by
    conv_lhs => rw [hy_repr]
    simp only [map_sum, map_smul, toEuclideanCLM_apply, hS_eig, smul_smul]
  have hinner : ⟪Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) S y, y⟫ =
      ∑ j : ι, μ j * ⟪b j, y⟫ ^ 2 := by
    rw [hSy, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_comm y (b j)]
    ring
  rw [hinner]
  calc Real.sqrt c₁ * ‖y‖ ^ 2
      = Real.sqrt c₁ * ∑ j : ι, ⟪b j, y⟫ ^ 2 := by rw [b.sum_sq_inner_right y]
    _ = ∑ j : ι, Real.sqrt c₁ * ⟪b j, y⟫ ^ 2 := Finset.mul_sum _ _ _
    _ ≤ ∑ j : ι, μ j * ⟪b j, y⟫ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hsqrt_le j) (sq_nonneg _)

/-- Operator-norm bound on `(CFC.sqrt B)⁻¹` under uniform lower ellipticity `c₁ • 1 ≤ B`. -/
theorem opNorm_inv_cfc_sqrt_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.PosDef) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hB_lo : ∀ x : EuclideanSpace ℝ ι, c₁ * ‖x‖ ^ 2 ≤ ⟪x, B.toEuclideanLin x⟫) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt B)⁻¹‖ ≤ (Real.sqrt c₁)⁻¹ := by
  have hsqrt_pos : 0 < Real.sqrt c₁ := Real.sqrt_pos.mpr hc₁
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  let y : EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt B)⁻¹ x
  have hSy : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt B) y = x := by
    dsimp only [y]
    rw [← mul_apply_eq_comp, ← map_mul, hB.cfc_sqrt_mul_inv_cfc_sqrt, map_one,
      one_apply_eq_self]
  have hge := inner_toEuclideanCLM_cfc_sqrt_ge hB hc₁ hB_lo y
  rw [hSy] at hge
  have hcs : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  by_cases hy0 : ‖y‖ = 0
  · change ‖y‖ ≤ (Real.sqrt c₁)⁻¹ * ‖x‖
    rw [hy0]; positivity
  · have hy_pos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy0)
    have hmul : Real.sqrt c₁ * ‖y‖ ≤ ‖x‖ := by
      have h1 : Real.sqrt c₁ * ‖y‖ * ‖y‖ ≤ ‖x‖ * ‖y‖ := by
        calc Real.sqrt c₁ * ‖y‖ * ‖y‖ = Real.sqrt c₁ * ‖y‖ ^ 2 := by ring
          _ ≤ ‖x‖ * ‖y‖ := hge.trans hcs
      exact le_of_mul_le_mul_right h1 hy_pos
    exact (le_inv_mul_iff₀ hsqrt_pos).mpr hmul

/-- **Horn–Johnson (7.2.13) matrix square-root perturbation bound**: for `A.PosSemidef`,
`B.PosDef`, and `c₁ > 0` with `∀ x, c₁ * ‖x‖ ^ 2 ≤ ⟪x, B.toEuclideanLin x⟫`,
`‖toEuclideanCLM (CFC.sqrt A - CFC.sqrt B)‖ ≤ (√c₁)⁻¹ * ‖toEuclideanCLM (A - B)‖`. -/
theorem opNorm_cfc_sqrt_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosDef) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hB_lo : ∀ x : EuclideanSpace ℝ ι, c₁ * ‖x‖ ^ 2 ≤ ⟪x, B.toEuclideanLin x⟫) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt A - CFC.sqrt B)‖ ≤
      (Real.sqrt c₁)⁻¹ * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (A - B)‖ := by
  let TA : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt A)
  let TB : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt B)
  let X : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt A - CFC.sqrt B)
  have hTA_nn (x : EuclideanSpace ℝ ι) : 0 * ‖x‖ ^ 2 ≤ RCLike.re ⟪TA x, x⟫ := by
    rw [zero_mul, RCLike.re_to_real, real_inner_comm]
    have hnn := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).dotProduct_mulVec_nonneg x.ofLp
    simpa only [star_trivial, TA, Matrix.inner_toEuclideanCLM] using hnn
  have hTB_lo (y : EuclideanSpace ℝ ι) : Real.sqrt c₁ * ‖y‖ ^ 2 ≤ RCLike.re ⟪TB y, y⟫ := by
    rw [RCLike.re_to_real]
    exact inner_toEuclideanCLM_cfc_sqrt_ge hB hc₁ hB_lo y
  have hsylv := ContinuousLinearMap.add_mul_norm_le_norm_comp_add_comp hTA_nn hTB_lo X
  have heq : TA ∘L X + X ∘L TB = Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (A - B) := by
    have hX : X = TA - TB :=
      map_sub (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)) (CFC.sqrt A) (CFC.sqrt B)
    have hTAA : TA * TA = Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A := by
      dsimp only [TA]
      rw [← map_mul, CFC.sqrt_mul_sqrt_self A hA.nonneg]
    have hTBB : TB * TB = Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B := by
      dsimp only [TB]
      rw [← map_mul, CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg]
    calc TA ∘L X + X ∘L TB = TA * (TA - TB) + (TA - TB) * TB := by rw [hX]; rfl
      _ = TA * TA - TB * TB := by
          rw [mul_sub, sub_mul, sub_add_sub_cancel]
      _ = Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A -
            Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B := by
          rw [hTAA, hTBB]
      _ = Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (A - B) :=
          (map_sub (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)) A B).symm
  rw [zero_add, heq] at hsylv
  exact (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hc₁)).mpr hsylv

end NeumannAndSqrtPerturbation

/-! ### 4. Appendix A Uniform Slutsky Theorem (`lem:uniformSlutsky`) -/

section UniformSlutsky

/-- **Appendix A Uniform Slutsky, Part (a)**: if `V` converges
uniformly in orthant CDF to `multivariateStdNormalCdf` and `W = o_𝒫(1)`, then `V + W` also
converges uniformly in orthant CDF to `multivariateStdNormalCdf`. -/
theorem TendstoUniformStdNormalCdf.add_isLittleOUniform {κ Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : κ → Measure Ω} [∀ p, IsProbabilityMeasure (P p)]
    {V W : κ → ℕ → Ω → EuclideanSpace ℝ ι}
    (hV : TendstoUniformStdNormalCdf P V) (hW : IsLittleOUniform P W) :
    TendstoUniformStdNormalCdf P (fun p n ω ↦ V p n ω + W p n ω) := by
  rw [isLittleOUniform_iff] at hW
  intro ε hε
  let d : ℝ := (Fintype.card ι : ℝ)
  let δ : ℝ := ε / (3 * (d + 1))
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  have hL_lt : d * (√(2 * π))⁻¹ * δ < ε / 3 := by
    have hinv_le : (√(2 * π))⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (Real.sqrt_pos.mpr (by positivity)), Real.le_sqrt zero_le_one (by positivity)]
      linarith [Real.two_le_pi]
    calc d * (√(2 * π))⁻¹ * δ ≤ d * 1 * δ := by gcongr
      _ < ε / 3 := by
        dsimp only [δ]
        rw [mul_one, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
        linarith
  obtain ⟨N₁, hN₁⟩ := hV (ε / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hW δ hδ_pos (ε / (3 * (d + 1))) (by positivity)
  refine ⟨max N₁ N₂, fun n hn p t ↦ ?_⟩
  have hV_sup : sSup (Set.range fun u : ι → ℝ ↦
      |(P p).real {ω | ∀ j, V p n ω j ≤ u j} - multivariateStdNormalCdf u|) ≤ ε / 3 :=
    csSup_le (Set.range_nonempty _) (by
      rintro _ ⟨u, rfl⟩
      exact (hN₁ n (le_trans (le_max_left _ _) hn) p u).le)
  have hsum_tail : ∑ j : ι, (P p).real {ω | δ < |(V p n ω + W p n ω) j - V p n ω j|} < ε / 3 := by
    have hterm (j : ι) : (P p).real {ω | δ < |(V p n ω + W p n ω) j - V p n ω j|} ≤
        (P p).real {ω | δ < ‖W p n ω‖} := by
      refine measureReal_mono fun ω (hω : δ < |(V p n ω + W p n ω) j - V p n ω j|) ↦ ?_
      have hj_eq : (V p n ω + W p n ω) j - V p n ω j = W p n ω j := by simp
      rw [hj_eq] at hω
      exact hω.trans_le (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (W p n ω) j)
    calc ∑ j : ι, (P p).real {ω | δ < |(V p n ω + W p n ω) j - V p n ω j|}
        ≤ ∑ _ : ι, (P p).real {ω | δ < ‖W p n ω‖} := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = d * (P p).real {ω | δ < ‖W p n ω‖} := by simp [d, nsmul_eq_mul]
      _ ≤ d * (ε / (3 * (d + 1))) :=
          mul_le_mul_of_nonneg_left (hN₂ n (le_trans (le_max_right _ _) hn) p).le (by positivity)
      _ < ε / 3 := by
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
          linarith
  have hbdd := bddAbove_range_abs_orthant_sub (P p) (fun ω ↦ V p n ω + W p n ω)
    multivariateStdNormalCdf_nonneg multivariateStdNormalCdf_le_one
  have hpt := le_csSup hbdd ⟨t, rfl⟩
  have hsand := sSup_orthant_sub_multivariateStdNormalCdf_le (P p) (V p n)
    (fun ω ↦ V p n ω + W p n ω) hδ_pos.le
  linarith

/-- If `M - 1 = o_𝒫(1)`, then `M` is invertible (`IsUnit (M p n ω)`) with probability tending
uniformly to `1`. -/
theorem eventually_measureReal_not_isUnit_lt_of_isLittleOUniform {κ Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] {P : κ → Measure Ω}
    [∀ p, IsFiniteMeasure (P p)] {M : κ → ℕ → Ω → Matrix ι ι ℝ}
    (hM : IsLittleOUniform P (fun p n ω ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (M p n ω - 1))) :
    ∀ δ > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ p : κ, (P p).real {ω | ¬ IsUnit (M p n ω)} < δ := by
  rw [isLittleOUniform_iff] at hM
  intro δ hδ
  obtain ⟨N, hN⟩ := hM (1 / 2) (by norm_num) δ hδ
  refine ⟨N, fun n hn p ↦ (measureReal_mono ?_).trans_lt (hN n hn p)⟩
  intro ω (hω : ¬ IsUnit (M p n ω))
  change 1 / 2 < ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (M p n ω - 1)‖
  by_contra! hle
  exact hω (isUnit_of_opNorm_sub_one_lt_one (hle.trans_lt (by norm_num)))

/-- If `M - 1 = o_𝒫(1)`, then `M⁻¹ - 1 = o_𝒫(1)`. -/
theorem isLittleOUniform_inv_sub_one_of_isLittleOUniform {κ Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] {P : κ → Measure Ω}
    [∀ p, IsFiniteMeasure (P p)] {M : κ → ℕ → Ω → Matrix ι ι ℝ}
    (hM : IsLittleOUniform P (fun p n ω ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (M p n ω - 1))) :
    IsLittleOUniform P (fun p n ω ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) ((M p n ω)⁻¹ - 1)) := by
  rw [isLittleOUniform_iff] at hM ⊢
  intro ε hε δ hδ
  let η : ℝ := ε / (1 + ε)
  have hη_pos : 0 < η := div_pos hε (by positivity)
  have hη_lt : η < 1 := (div_lt_one (by positivity)).mpr (lt_one_add ε)
  obtain ⟨N, hN⟩ := hM η hη_pos δ hδ
  refine ⟨N, fun n hn p ↦ (measureReal_mono ?_).trans_lt (hN n hn p)⟩
  intro ω (hω : ε < ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) ((M p n ω)⁻¹ - 1)‖)
  by_contra hle
  simp only [Set.mem_ofPred_eq, not_lt] at hle
  have hlt1 : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (M p n ω - 1)‖ < 1 := hle.trans_lt hη_lt
  have hbound := opNorm_inv_sub_one_le hlt1
  have hsub_pos : 0 < 1 - η := sub_pos.mpr hη_lt
  have hle_ε : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (M p n ω - 1)‖ /
      (1 - ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (M p n ω - 1)‖) ≤ ε := by
    calc ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (M p n ω - 1)‖ /
          (1 - ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (M p n ω - 1)‖)
        ≤ η / (1 - η) := div_le_div₀ hη_pos.le hle hsub_pos (sub_le_sub_left hle 1)
      _ = ε := by
          dsimp only [η]
          have h1 : 1 + ε ≠ 0 := by positivity
          field_simp
          ring
  exact not_lt_of_ge (hbound.trans hle_ε) hω

/-- **Appendix A Uniform Slutsky, Part (b)**: if `V` converges
uniformly in orthant CDF to `multivariateStdNormalCdf` (`hV_meas`) and `M - 1 = o_𝒫(1)`, then
`Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (M p n ω)⁻¹ (V p n ω)` converges uniformly in orthant CDF
to `multivariateStdNormalCdf`. -/
theorem TendstoUniformStdNormalCdf.inv_matrix_mul_of_isLittleOUniform {κ Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] {P : κ → Measure Ω}
    [∀ p, IsProbabilityMeasure (P p)] {V : κ → ℕ → Ω → EuclideanSpace ℝ ι}
    {M : κ → ℕ → Ω → Matrix ι ι ℝ} (hV_meas : ∀ p n, AEMeasurable (V p n) (P p))
    (hV : TendstoUniformStdNormalCdf P V)
    (hM : IsLittleOUniform P (fun p n ω ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (M p n ω - 1))) :
    TendstoUniformStdNormalCdf P
      (fun p n ω ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (M p n ω)⁻¹ (V p n ω)) := by
  have hV_O : IsBigOUniform P V := hV.isBigOUniform hV_meas
  have hMinv_o : IsLittleOUniform P
      (fun p n ω ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) ((M p n ω)⁻¹ - 1)) :=
    isLittleOUniform_inv_sub_one_of_isLittleOUniform hM
  have hdiff_o : IsLittleOUniform P
      (fun p n ω ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) ((M p n ω)⁻¹ - 1) (V p n ω)) :=
    hMinv_o.clm_apply_isBigOUniform hV_O
  have heq : (fun p n ω ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (M p n ω)⁻¹ (V p n ω)) =
      fun p n ω ↦
        V p n ω + Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) ((M p n ω)⁻¹ - 1) (V p n ω) := by
    ext p n ω j; simp [map_sub, sub_apply]
  rw [heq]
  exact hV.add_isLittleOUniform hdiff_o

end UniformSlutsky

/-! ### 5. `[Nontrivial]` Positive and Negative Witnesses for `TendstoUniformStdNormalCdf` -/

section Witnesses

/-- **Active positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)`**: exhibits a
probability measure `P`, a genuinely `n`-varying sequence `V₁` satisfying
`TendstoUniformStdNormalCdf P V₁`, and a shifted sequence `V₂` failing
`TendstoUniformStdNormalCdf P V₂`. -/
theorem exists_tendstoUniformStdNormalCdf_and_not_witness :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ (P : Bool → Measure (EuclideanSpace ℝ (Fin 2)))
        (V₁ V₂ : Bool → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
        (∀ p, IsProbabilityMeasure (P p)) ∧
        (∀ p n ω, V₁ p n ω ≠ ω) ∧
        TendstoUniformStdNormalCdf P V₁ ∧
        ¬ TendstoUniformStdNormalCdf P V₂ := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    ⟨0, toLp 2 ![1, 0], fun h ↦ zero_ne_one (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h)⟩
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let P : Bool → Measure (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ μ
  let e₀ : EuclideanSpace ℝ (Fin 2) := toLp 2 ![1, 0]
  let V₀ : Bool → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ _ ω ↦ ω
  let W : Bool → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ n _ ↦ ((n : ℝ) + 1)⁻¹ • e₀
  let V₁ : Bool → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p n ω ↦ V₀ p n ω + W p n ω
  let V₂ : Bool → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ _ ω ↦ ω + e₀
  have hV₁_ne (p : Bool) (n : ℕ) (ω : EuclideanSpace ℝ (Fin 2)) : V₁ p n ω ≠ ω := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp only [V₁, V₀, W, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e₀,
      Matrix.cons_val_zero, mul_one] at h0
    linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]
  have hV₀ : TendstoUniformStdNormalCdf P V₀ := by
    intro ε hε
    refine ⟨0, fun n _ p t ↦ ?_⟩
    simpa only [P, V₀, μ, multivariateGaussian_zero_one_real_orthant t, sub_self, abs_zero] using hε
  have hW_o : IsLittleOUniform P W := by
    refine isLittleOUniform_of_tendsto_zero P fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    refine ⟨N, fun n hn _ ↦ ?_⟩
    have he0 : ‖e₀‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
      simp [e₀, Fin.sum_univ_two]
    rw [norm_smul, he0, mul_one, Real.norm_of_nonneg (by positivity)]
    exact (inv_lt_comm₀ hε (by positivity)).mp
      (hN.trans_le ((by exact_mod_cast hn : (N : ℝ) ≤ (n : ℝ)).trans (by linarith)))
  have hV₁ : TendstoUniformStdNormalCdf P V₁ := hV₀.add_isLittleOUniform hW_o
  have hV₂ : ¬ TendstoUniformStdNormalCdf P V₂ := by
    intro h
    let δ₀ : ℝ := (1 / 2 - cdf (gaussianReal 0 1) (-1)) * (1 / 2)
    have hlt_half : cdf (gaussianReal 0 1) (-1) < 1 / 2 := by
      rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
      exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
        (by norm_num : (-1 : ℝ) < 0)
    have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; nlinarith
    obtain ⟨N, hN⟩ := h δ₀ hδ₀_pos
    have hbad := hN N le_rfl false 0
    have heq_set : {ω : EuclideanSpace ℝ (Fin 2) | ∀ j, V₂ false N ω j ≤ (0 : Fin 2 → ℝ) j} =
        {ω : EuclideanSpace ℝ (Fin 2) | ∀ j, ω j ≤ (-e₀) j} := by
      ext ω
      refine forall_congr' fun j ↦ ?_
      simp only [V₂, PiLp.add_apply, PiLp.neg_apply, Pi.zero_apply]
      exact ⟨fun hj ↦ by linarith, fun hj ↦ by linarith⟩
    rw [heq_set] at hbad
    change |μ.real {ω | ∀ j, ω j ≤ (-e₀) j} - multivariateStdNormalCdf 0| < δ₀ at hbad
    rw [multivariateGaussian_zero_one_real_orthant (-e₀), multivariateStdNormalCdf_apply,
      multivariateStdNormalCdf_apply, Fin.prod_univ_two, Fin.prod_univ_two] at hbad
    have hc0 : (-e₀ : EuclideanSpace ℝ (Fin 2)) 0 = -1 := by simp [e₀]
    have hc1 : (-e₀ : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by simp [e₀]
    rw [hc0, hc1] at hbad
    simp_rw [Pi.zero_apply, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hbad
    have hdiff_eq :
        |(1 / 2 - cdf (gaussianReal 0 1) (-1)) * (1 / 2)| = δ₀ := by
      rw [abs_of_pos (by nlinarith)]
    rw [show cdf (gaussianReal 0 1) (-1) * (1 / 2 : ℝ) - 1 / 2 * (1 / 2) =
        -((1 / 2 - cdf (gaussianReal 0 1) (-1)) * (1 / 2)) by ring, abs_neg, hdiff_eq] at hbad
    exact lt_irrefl δ₀ hbad
  exact ⟨hnt, P, V₁, V₂, fun _ ↦ inferInstance, hV₁_ne, hV₁, hV₂⟩

end Witnesses

/-! ### 6. Appendix A Uniform Markov Lemmas (`lem:uniformMarkov`) -/

section UniformMarkov

private lemma condExpENNReal_markov_bound {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Type*} [SeminormedAddCommGroup E]
    (X : Ω → E) {q : ℝ} (hq : 0 < q) (hX : AEMeasurable (fun ω ↦ ‖X ω‖) μ)
    {M η : ℝ} (hM : 0 < M) (hη : 0 ≤ η) :
    μ.real {ω | M < ‖X ω‖} ≤
      (M ^ q)⁻¹ * η +
        μ.real {ω | ENNReal.ofReal η <
          condExpENNReal μ hm (fun ω' ↦ ENNReal.ofReal (‖X ω'‖ ^ q)) ω} := by
  let U : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (‖X ω‖ ^ q)
  let W : Ω → ℝ≥0∞ := condExpENNReal μ hm U
  let C : ℝ≥0∞ := ENNReal.ofReal (M ^ q)
  let A : Set Ω := {ω | W ω ≤ C}
  have hU_meas : AEMeasurable U μ :=
    (ENNReal.measurable_ofReal.comp
      (Real.continuous_rpow_const hq.le).measurable).comp_aemeasurable hX
  have hW_meas_m : Measurable[m] W := measurable_condExpENNReal μ hm U
  have hA_m : MeasurableSet[m] A := hW_meas_m measurableSet_Iic
  have hA_m₀ : MeasurableSet[m₀] A := hm A hA_m
  let f : Ω → ℝ≥0∞ := fun ω ↦ min (U ω) C
  have hf_meas : AEMeasurable f μ := hU_meas.min aemeasurable_const
  have hsub : {ω | M < ‖X ω‖} ⊆ {ω | C ≤ f ω} := fun ω (hω : M < ‖X ω‖) ↦
    le_min (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hM.le hω.le hq.le)) le_rfl
  have hmarkov : C * μ {ω | M < ‖X ω‖} ≤ ∫⁻ ω, f ω ∂μ :=
    (mul_le_mul_right (measure_mono hsub) C).trans (mul_meas_ge_le_lintegral₀ hf_meas C)
  have hcond_le : ∫⁻ ω, f ω ∂μ ≤ ∫⁻ ω, min (W ω) C ∂μ := by
    rw [← lintegral_add_compl f hA_m₀, ← lintegral_add_compl (fun ω ↦ min (W ω) C) hA_m₀]
    refine add_le_add ?_ ?_
    · calc ∫⁻ ω in A, f ω ∂μ
          ≤ ∫⁻ ω in A, U ω ∂μ := setLIntegral_mono' hA_m₀ fun _ _ ↦ min_le_left _ _
        _ = ∫⁻ ω in A, W ω ∂μ := (setLIntegral_condExpENNReal μ hm hU_meas hA_m).symm
        _ = ∫⁻ ω in A, min (W ω) C ∂μ :=
            setLIntegral_congr_fun hA_m₀ fun _ hω ↦ (min_eq_left hω).symm
    · calc ∫⁻ ω in Aᶜ, f ω ∂μ
          ≤ ∫⁻ _ in Aᶜ, C ∂μ := setLIntegral_mono' hA_m₀.compl fun _ _ ↦ min_le_right _ _
        _ = ∫⁻ ω in Aᶜ, min (W ω) C ∂μ :=
            setLIntegral_congr_fun hA_m₀.compl fun _ hω ↦ (min_eq_right (le_of_not_ge hω)).symm
  let S : Set Ω := {ω | ENNReal.ofReal η < W ω}
  have hsplit : ∫⁻ ω, min (W ω) C ∂μ ≤ ENNReal.ofReal η + C * μ S := by
    have hpt (ω : Ω) : min (W ω) C ≤ ENNReal.ofReal η + S.indicator (fun _ ↦ C) ω := by
      by_cases hω : ω ∈ S
      · rw [Set.indicator_of_mem hω]; exact (min_le_right _ _).trans le_add_self
      · rw [Set.indicator_of_notMem hω, add_zero]; exact (min_le_left _ _).trans (not_lt.mp hω)
    calc ∫⁻ ω, min (W ω) C ∂μ
        ≤ ∫⁻ ω, (ENNReal.ofReal η + S.indicator (fun _ ↦ C) ω) ∂μ := lintegral_mono hpt
      _ = (∫⁻ _ : Ω, ENNReal.ofReal η ∂μ) + ∫⁻ ω, S.indicator (fun _ ↦ C) ω ∂μ :=
          lintegral_add_left measurable_const _
      _ ≤ ENNReal.ofReal η + C * μ S := by
          simp only [lintegral_const, measure_univ, mul_one]
          gcongr
          exact lintegral_indicator_const_le S C
  have hMq_pos : 0 < M ^ q := Real.rpow_pos_of_pos hM q
  have henn : C * μ {ω | M < ‖X ω‖} ≤ ENNReal.ofReal η + C * μ S :=
    hmarkov.trans (hcond_le.trans hsplit)
  have hreal := ENNReal.toReal_mono (by finiteness) henn
  rw [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.ofReal_ne_top (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hMq_pos.le, ENNReal.toReal_ofReal hη] at hreal
  change M ^ q * μ.real {ω | M < ‖X ω‖} ≤ η + M ^ q * μ.real S at hreal
  calc μ.real {ω | M < ‖X ω‖}
      = (M ^ q)⁻¹ * (M ^ q * μ.real {ω | M < ‖X ω‖}) := by
        rw [← mul_assoc, inv_mul_cancel₀ hMq_pos.ne', one_mul]
    _ ≤ (M ^ q)⁻¹ * (η + M ^ q * μ.real S) := mul_le_mul_of_nonneg_left hreal (by positivity)
    _ = (M ^ q)⁻¹ * η + μ.real S := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hMq_pos.ne', one_mul]

/-- **Appendix A Uniform Markov, Part (a) (`condExpENNReal` version)**:
for `q ≥ 1` and `AEMeasurable` norms `‖X p n ·‖`, if `E[‖X p n‖^q | m p n] = o_𝒫(1)` in
`ℝ≥0∞` (with no global `Integrable` hypothesis), then `X = o_𝒫(1)`. -/
theorem isLittleOUniform_of_condExpENNReal_norm_rpow {κ Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup E] {P : κ → Measure Ω}
    [∀ p, IsProbabilityMeasure (P p)] {m : κ → ℕ → MeasurableSpace Ω}
    (hm : ∀ p n, m p n ≤ mΩ) {X : κ → ℕ → Ω → E} {q : ℝ} (hq : 1 ≤ q)
    (hX : ∀ p n, AEMeasurable (fun ω ↦ ‖X p n ω‖) (P p))
    (hcond : IsLittleOUniformENNReal P
      (fun p n ω ↦ condExpENNReal (P p) (hm p n)
        (fun ω' ↦ ENNReal.ofReal (‖X p n ω'‖ ^ q)) ω)) :
    IsLittleOUniform P X := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  rw [isLittleOUniformENNReal_iff] at hcond
  rw [isLittleOUniform_iff]
  intro ε hε δ hδ
  let η : ℝ := δ * ε ^ q / 2
  have hη_pos : 0 < η := by positivity
  obtain ⟨N, hN⟩ := hcond η hη_pos (δ / 2) (half_pos hδ)
  refine ⟨N, fun n hn p ↦ ?_⟩
  have hεq_pos : 0 < ε ^ q := Real.rpow_pos_of_pos hε q
  have hbound := condExpENNReal_markov_bound (hm p n) (X p n) hq_pos (hX p n) hε hη_pos.le
  have hlt := hN n hn p
  have hhalf : (ε ^ q)⁻¹ * η = δ / 2 := by dsimp only [η]; field_simp [hεq_pos.ne']
  linarith [hbound, hlt, hhalf]

/-- **Appendix A Uniform Markov, Part (b) (`condExpENNReal` version)**:
for `q ≥ 1` and `AEMeasurable` norms `‖X p n ·‖`, if `E[‖X p n‖^q | m p n] = O_𝒫(1)` in
`ℝ≥0∞` (with no global `Integrable` hypothesis), then `X = O_𝒫(1)`. -/
theorem isBigOUniform_of_condExpENNReal_norm_rpow {κ Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup E] {P : κ → Measure Ω}
    [∀ p, IsProbabilityMeasure (P p)] {m : κ → ℕ → MeasurableSpace Ω}
    (hm : ∀ p n, m p n ≤ mΩ) {X : κ → ℕ → Ω → E} {q : ℝ} (hq : 1 ≤ q)
    (hX : ∀ p n, AEMeasurable (fun ω ↦ ‖X p n ω‖) (P p))
    (hcond : IsBigOUniformENNReal P
      (fun p n ω ↦ condExpENNReal (P p) (hm p n)
        (fun ω' ↦ ENNReal.ofReal (‖X p n ω'‖ ^ q)) ω)) :
    IsBigOUniform P X := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  rw [isBigOUniformENNReal_iff] at hcond
  rw [isBigOUniform_iff]
  intro ε hε
  obtain ⟨M₁, hM₁, N, hN⟩ := hcond (ε / 2) (half_pos hε)
  let M : ℝ := (2 * M₁ / ε) ^ (1 / q) + 1
  have hM_pos : 0 < M := by positivity
  have hMq_gt : 2 * M₁ / ε < M ^ q := by
    have hlt : (2 * M₁ / ε) ^ (1 / q) < M := by dsimp only [M]; linarith
    have hr := Real.rpow_lt_rpow (by positivity) hlt hq_pos
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hq_pos.ne', Real.rpow_one] at hr
  have hMq_pos : 0 < M ^ q := Real.rpow_pos_of_pos hM_pos q
  have hinv_lt : (M ^ q)⁻¹ * M₁ < ε / 2 := by
    have h1 : 2 * M₁ < M ^ q * ε := (div_lt_iff₀ hε).mp hMq_gt
    rw [inv_mul_lt_iff₀ hMq_pos]; linarith
  refine ⟨M, hM_pos, N, fun n hn p ↦ ?_⟩
  have hbound := condExpENNReal_markov_bound (hm p n) (X p n) hq_pos (hX p n) hM_pos hM₁.le
  have hlt := hN n hn p
  linarith [hbound, hlt, hinv_lt]

/-- **Appendix A Uniform Markov, Part (a) (conditioning-vector `comap` version)**: for `q ≥ 1`
and conditioning vectors `Y p n : Ω → Υ p n`, if
`E_P(‖X p n‖^q | Y p n) = o_𝒫(1)` in `ℝ≥0∞` (with no global `Integrable` hypothesis), then
`X = o_𝒫(1)`. -/
theorem isLittleOUniform_of_condExpENNReal_comap_norm_rpow {κ Ω E : Type*}
    {Υ : κ → ℕ → Type*} [MeasurableSpace Ω] [∀ p n, MeasurableSpace (Υ p n)]
    [SeminormedAddCommGroup E] {P : κ → Measure Ω} [∀ p, IsProbabilityMeasure (P p)]
    {X : κ → ℕ → Ω → E} {Y : ∀ p n, Ω → Υ p n} (hY : ∀ p n, Measurable (Y p n))
    {q : ℝ} (hq : 1 ≤ q) (hX : ∀ p n, AEMeasurable (fun ω ↦ ‖X p n ω‖) (P p))
    (hcond : IsLittleOUniformENNReal P
      (fun p n ω ↦ condExpENNReal (P p) (hY p n).comap_le
        (fun ω' ↦ ENNReal.ofReal (‖X p n ω'‖ ^ q)) ω)) :
    IsLittleOUniform P X :=
  isLittleOUniform_of_condExpENNReal_norm_rpow (fun p n ↦ (hY p n).comap_le) hq hX hcond

/-- **Appendix A Uniform Markov, Part (b) (conditioning-vector `comap` version)**: for `q ≥ 1`
and conditioning vectors `Y p n : Ω → Υ p n`, if
`E_P(‖X p n‖^q | Y p n) = O_𝒫(1)` in `ℝ≥0∞` (with no global `Integrable` hypothesis), then
`X = O_𝒫(1)`. -/
theorem isBigOUniform_of_condExpENNReal_comap_norm_rpow {κ Ω E : Type*}
    {Υ : κ → ℕ → Type*} [MeasurableSpace Ω] [∀ p n, MeasurableSpace (Υ p n)]
    [SeminormedAddCommGroup E] {P : κ → Measure Ω} [∀ p, IsProbabilityMeasure (P p)]
    {X : κ → ℕ → Ω → E} {Y : ∀ p n, Ω → Υ p n} (hY : ∀ p n, Measurable (Y p n))
    {q : ℝ} (hq : 1 ≤ q) (hX : ∀ p n, AEMeasurable (fun ω ↦ ‖X p n ω‖) (P p))
    (hcond : IsBigOUniformENNReal P
      (fun p n ω ↦ condExpENNReal (P p) (hY p n).comap_le
        (fun ω' ↦ ENNReal.ofReal (‖X p n ω'‖ ^ q)) ω)) :
    IsBigOUniform P X :=
  isBigOUniform_of_condExpENNReal_norm_rpow (fun p n ↦ (hY p n).comap_le) hq hX hcond

/-- **Appendix A Uniform Markov, Part (a) (real-valued `.toReal` version under uniformly
vanishing `{= ⊤}`)**: with no global `Integrable` hypothesis. -/
theorem isLittleOUniform_of_condExpENNReal_toReal_norm_rpow_of_eventually_lt_top {κ Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup E] {P : κ → Measure Ω}
    [∀ p, IsProbabilityMeasure (P p)] {m : κ → ℕ → MeasurableSpace Ω}
    (hm : ∀ p n, m p n ≤ mΩ) {X : κ → ℕ → Ω → E} {q : ℝ} (hq : 1 ≤ q)
    (hX : ∀ p n, AEMeasurable (fun ω ↦ ‖X p n ω‖) (P p))
    (htop : ∀ δ > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ p : κ,
      (P p).real {ω | condExpENNReal (P p) (hm p n)
        (fun ω' ↦ ENNReal.ofReal (‖X p n ω'‖ ^ q)) ω = ⊤} < δ)
    (hcond : IsLittleOUniform P
      (fun p n ω ↦ (condExpENNReal (P p) (hm p n)
        (fun ω' ↦ ENNReal.ofReal (‖X p n ω'‖ ^ q)) ω).toReal)) :
    IsLittleOUniform P X :=
  isLittleOUniform_of_condExpENNReal_norm_rpow hm hq hX
    (isLittleOUniformENNReal_of_toReal_of_eventually_lt_top htop hcond)

/-- **Appendix A Uniform Markov, Part (b) (real-valued `.toReal` version under uniformly
vanishing `{= ⊤}`)**: with no global `Integrable` hypothesis. -/
theorem isBigOUniform_of_condExpENNReal_toReal_norm_rpow_of_eventually_lt_top {κ Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup E] {P : κ → Measure Ω}
    [∀ p, IsProbabilityMeasure (P p)] {m : κ → ℕ → MeasurableSpace Ω}
    (hm : ∀ p n, m p n ≤ mΩ) {X : κ → ℕ → Ω → E} {q : ℝ} (hq : 1 ≤ q)
    (hX : ∀ p n, AEMeasurable (fun ω ↦ ‖X p n ω‖) (P p))
    (htop : ∀ δ > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ p : κ,
      (P p).real {ω | condExpENNReal (P p) (hm p n)
        (fun ω' ↦ ENNReal.ofReal (‖X p n ω'‖ ^ q)) ω = ⊤} < δ)
    (hcond : IsBigOUniform P
      (fun p n ω ↦ (condExpENNReal (P p) (hm p n)
        (fun ω' ↦ ENNReal.ofReal (‖X p n ω'‖ ^ q)) ω).toReal)) :
    IsBigOUniform P X :=
  isBigOUniform_of_condExpENNReal_norm_rpow hm hq hX
    (isBigOUniformENNReal_of_toReal_of_eventually_lt_top htop hcond)

/-- **Appendix A Uniform Markov, Part (a) (finite-a.e. real-valued `.toReal` version)**: for `q
≥ 1` with `condExpENNReal ... < ⊤` almost surely and
`(condExpENNReal ...).toReal = o_𝒫(1)` (with no global `Integrable` hypothesis), `X = o_𝒫(1)`. -/
theorem isLittleOUniform_of_condExpENNReal_toReal_norm_rpow {κ Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup E] {P : κ → Measure Ω}
    [∀ p, IsProbabilityMeasure (P p)] {m : κ → ℕ → MeasurableSpace Ω}
    (hm : ∀ p n, m p n ≤ mΩ) {X : κ → ℕ → Ω → E} {q : ℝ} (hq : 1 ≤ q)
    (hX : ∀ p n, AEMeasurable (fun ω ↦ ‖X p n ω‖) (P p))
    (htop : ∀ p n, ∀ᵐ ω ∂(P p), condExpENNReal (P p) (hm p n)
      (fun ω' ↦ ENNReal.ofReal (‖X p n ω'‖ ^ q)) ω < ⊤)
    (hcond : IsLittleOUniform P
      (fun p n ω ↦ (condExpENNReal (P p) (hm p n)
        (fun ω' ↦ ENNReal.ofReal (‖X p n ω'‖ ^ q)) ω).toReal)) :
    IsLittleOUniform P X :=
  isLittleOUniform_of_condExpENNReal_norm_rpow hm hq hX
    (isLittleOUniformENNReal_of_toReal_of_ae_lt_top htop hcond)

/-- **Appendix A Uniform Markov, Part (b) (finite-a.e. real-valued `.toReal` version)**: for `q
≥ 1` with `condExpENNReal ... < ⊤` almost surely and
`(condExpENNReal ...).toReal = O_𝒫(1)` (with no global `Integrable` hypothesis), `X = O_𝒫(1)`. -/
theorem isBigOUniform_of_condExpENNReal_toReal_norm_rpow {κ Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup E] {P : κ → Measure Ω}
    [∀ p, IsProbabilityMeasure (P p)] {m : κ → ℕ → MeasurableSpace Ω}
    (hm : ∀ p n, m p n ≤ mΩ) {X : κ → ℕ → Ω → E} {q : ℝ} (hq : 1 ≤ q)
    (hX : ∀ p n, AEMeasurable (fun ω ↦ ‖X p n ω‖) (P p))
    (htop : ∀ p n, ∀ᵐ ω ∂(P p), condExpENNReal (P p) (hm p n)
      (fun ω' ↦ ENNReal.ofReal (‖X p n ω'‖ ^ q)) ω < ⊤)
    (hcond : IsBigOUniform P
      (fun p n ω ↦ (condExpENNReal (P p) (hm p n)
        (fun ω' ↦ ENNReal.ofReal (‖X p n ω'‖ ^ q)) ω).toReal)) :
    IsBigOUniform P X := by
  refine isBigOUniform_of_condExpENNReal_toReal_norm_rpow_of_eventually_lt_top hm hq hX
    (fun δ hδ ↦ ⟨0, fun n _ p ↦ ?_⟩) hcond
  have hsub : {ω | condExpENNReal (P p) (hm p n)
        (fun ω' ↦ ENNReal.ofReal (‖X p n ω'‖ ^ q)) ω = ⊤} ⊆
      {ω | ¬ condExpENNReal (P p) (hm p n)
        (fun ω' ↦ ENNReal.ofReal (‖X p n ω'‖ ^ q)) ω < ⊤} :=
    fun _ h hlt ↦ hlt.ne h
  rw [Measure.real, measure_mono_null hsub (ae_iff.mp (htop p n)), ENNReal.toReal_zero]
  exact hδ

private lemma prod_markov_lintegral_bound {Ω_D Ω_eval E : Type*}
    [MeasurableSpace Ω_D] [MeasurableSpace Ω_eval] [SeminormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    (P_D : Measure Ω_D) (P_eval : Measure Ω_eval) [IsProbabilityMeasure P_D]
    [IsProbabilityMeasure P_eval] (X : Ω_D × Ω_eval → E) (hX : AEMeasurable X (P_D.prod P_eval))
    {q M η : ℝ} (hq : 0 < q) (hM : 0 < M) (hη : 0 < η) :
    (P_D.prod P_eval).real {z | M < ‖X z‖} ≤
      (M ^ q)⁻¹ * η + P_D.real
        {ω_D | ENNReal.ofReal η < ∫⁻ ω_e, ENNReal.ofReal (‖X (ω_D, ω_e)‖ ^ q) ∂P_eval} := by
  let C : ℝ≥0∞ := ENNReal.ofReal (M ^ q)
  have hMq_pos : 0 < M ^ q := Real.rpow_pos_of_pos hM q
  let f : Ω_D × Ω_eval → ℝ≥0∞ := fun z ↦ min (ENNReal.ofReal (‖X z‖ ^ q)) C
  have hf_meas : AEMeasurable f (P_D.prod P_eval) :=
    ((ENNReal.measurable_ofReal.comp
      ((continuous_norm.rpow_const (fun _ ↦ Or.inr hq.le)).measurable)).comp_aemeasurable hX).min
      aemeasurable_const
  have hsub : {z | M < ‖X z‖} ⊆ {z | C ≤ f z} := fun z (hz : M < ‖X z‖) ↦
    le_min (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hM.le hz.le hq.le)) le_rfl
  have hmarkov : C * (P_D.prod P_eval) {z | M < ‖X z‖} ≤ ∫⁻ z, f z ∂(P_D.prod P_eval) :=
    (mul_le_mul_right (measure_mono hsub) C).trans (mul_meas_ge_le_lintegral₀ hf_meas C)
  have htonelli : ∫⁻ z, f z ∂(P_D.prod P_eval) =
      ∫⁻ ω_D, (∫⁻ ω_e, f (ω_D, ω_e) ∂P_eval) ∂P_D :=
    lintegral_prod f hf_meas
  let L : Ω_D → ℝ≥0∞ := fun ω_D ↦ ∫⁻ ω_e, ENNReal.ofReal (‖X (ω_D, ω_e)‖ ^ q) ∂P_eval
  have hinner (ω_D : Ω_D) : ∫⁻ ω_e, f (ω_D, ω_e) ∂P_eval ≤ min (L ω_D) C :=
    le_min (lintegral_mono fun _ ↦ min_le_left _ _)
      ((lintegral_mono fun _ ↦ min_le_right _ _).trans_eq (by simp))
  let S : Set Ω_D := {ω_D | ENNReal.ofReal η < L ω_D}
  have hsplit : ∫⁻ ω_D, min (L ω_D) C ∂P_D ≤ ENNReal.ofReal η + C * P_D S := by
    have hpt (ω_D : Ω_D) : min (L ω_D) C ≤ ENNReal.ofReal η + S.indicator (fun _ ↦ C) ω_D := by
      by_cases hω : ω_D ∈ S
      · rw [Set.indicator_of_mem hω]; exact (min_le_right _ _).trans le_add_self
      · rw [Set.indicator_of_notMem hω, add_zero]; exact (min_le_left _ _).trans (not_lt.mp hω)
    calc ∫⁻ ω_D, min (L ω_D) C ∂P_D
        ≤ ∫⁻ ω_D, (ENNReal.ofReal η + S.indicator (fun _ ↦ C) ω_D) ∂P_D := lintegral_mono hpt
      _ = (∫⁻ _ : Ω_D, ENNReal.ofReal η ∂P_D) + ∫⁻ ω_D, S.indicator (fun _ ↦ C) ω_D ∂P_D :=
          lintegral_add_left measurable_const _
      _ ≤ ENNReal.ofReal η + C * P_D S := by
          simp only [lintegral_const, measure_univ, mul_one]
          gcongr
          exact lintegral_indicator_const_le S C
  have henn : C * (P_D.prod P_eval) {z | M < ‖X z‖} ≤ ENNReal.ofReal η + C * P_D S :=
    hmarkov.trans (htonelli ▸ (lintegral_mono hinner).trans hsplit)
  have hreal := ENNReal.toReal_mono (by finiteness) henn
  rw [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.ofReal_ne_top (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hMq_pos.le, ENNReal.toReal_ofReal hη.le] at hreal
  change M ^ q * (P_D.prod P_eval).real {z | M < ‖X z‖} ≤ η + M ^ q * P_D.real S at hreal
  calc (P_D.prod P_eval).real {z | M < ‖X z‖}
      = (M ^ q)⁻¹ * (M ^ q * (P_D.prod P_eval).real {z | M < ‖X z‖}) := by
        rw [← mul_assoc, inv_mul_cancel₀ hMq_pos.ne', one_mul]
    _ ≤ (M ^ q)⁻¹ * (η + M ^ q * P_D.real S) := mul_le_mul_of_nonneg_left hreal (by positivity)
    _ = (M ^ q)⁻¹ * η + P_D.real S := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hMq_pos.ne', one_mul]

/-- **Appendix A Uniform Markov, Part (a) (product-measure `lintegral` version)**: on `Ω_D ×
Ω_eval` under `(P_D p).prod (P_eval p)` with NO global
integrability hypothesis on `X`. -/
theorem isLittleOUniform_prod_of_lintegral_norm_rpow_isLittleOUniformENNReal
    {κ Ω_D Ω_eval E : Type*} [MeasurableSpace Ω_D] [MeasurableSpace Ω_eval]
    [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {P_D : κ → Measure Ω_D} {P_eval : κ → Measure Ω_eval}
    [∀ p, IsProbabilityMeasure (P_D p)] [∀ p, IsProbabilityMeasure (P_eval p)]
    {X : κ → ℕ → Ω_D × Ω_eval → E} {q : ℝ} (hq : 0 < q)
    (hX : ∀ p n, AEMeasurable (X p n) ((P_D p).prod (P_eval p)))
    (hL : IsLittleOUniformENNReal P_D
      (fun p n ω_D ↦ ∫⁻ ω_e, ENNReal.ofReal (‖X p n (ω_D, ω_e)‖ ^ q) ∂(P_eval p))) :
    IsLittleOUniform (fun p ↦ (P_D p).prod (P_eval p)) X := by
  rw [isLittleOUniformENNReal_iff] at hL
  rw [isLittleOUniform_iff]
  intro ε hε δ hδ
  let η : ℝ := δ * ε ^ q / 2
  have hη_pos : 0 < η := by positivity
  obtain ⟨N, hN⟩ := hL η hη_pos (δ / 2) (half_pos hδ)
  refine ⟨N, fun n hn p ↦ ?_⟩
  have hεq_pos : 0 < ε ^ q := Real.rpow_pos_of_pos hε q
  have hbound := prod_markov_lintegral_bound (P_D p) (P_eval p) (X p n) (hX p n) hq hε hη_pos
  have hlt := hN n hn p
  have hhalf : (ε ^ q)⁻¹ * η = δ / 2 := by dsimp only [η]; field_simp [hεq_pos.ne']
  linarith

/-- **Appendix A Uniform Markov, Part (b) (product-measure `lintegral` version)**: on `Ω_D ×
Ω_eval` under `(P_D p).prod (P_eval p)` with NO global
integrability hypothesis on `X`. -/
theorem isBigOUniform_prod_of_lintegral_norm_rpow_isBigOUniformENNReal
    {κ Ω_D Ω_eval E : Type*} [MeasurableSpace Ω_D] [MeasurableSpace Ω_eval]
    [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {P_D : κ → Measure Ω_D} {P_eval : κ → Measure Ω_eval}
    [∀ p, IsProbabilityMeasure (P_D p)] [∀ p, IsProbabilityMeasure (P_eval p)]
    {X : κ → ℕ → Ω_D × Ω_eval → E} {q : ℝ} (hq : 0 < q)
    (hX : ∀ p n, AEMeasurable (X p n) ((P_D p).prod (P_eval p)))
    (hL : IsBigOUniformENNReal P_D
      (fun p n ω_D ↦ ∫⁻ ω_e, ENNReal.ofReal (‖X p n (ω_D, ω_e)‖ ^ q) ∂(P_eval p))) :
    IsBigOUniform (fun p ↦ (P_D p).prod (P_eval p)) X := by
  rw [isBigOUniformENNReal_iff] at hL
  rw [isBigOUniform_iff]
  intro ε hε
  obtain ⟨M₁, hM₁, N, hN⟩ := hL (ε / 2) (half_pos hε)
  let M : ℝ := (2 * M₁ / ε) ^ (1 / q) + 1
  have hM_pos : 0 < M := by positivity
  have hMq_gt : 2 * M₁ / ε < M ^ q := by
    have hlt : (2 * M₁ / ε) ^ (1 / q) < M := by dsimp only [M]; linarith
    have hr := Real.rpow_lt_rpow (by positivity) hlt hq
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hq.ne', Real.rpow_one] at hr
  have hMq_pos : 0 < M ^ q := Real.rpow_pos_of_pos hM_pos q
  have hinv_lt : (M ^ q)⁻¹ * M₁ < ε / 2 := by
    have h1 : 2 * M₁ < M ^ q * ε := (div_lt_iff₀ hε).mp hMq_gt
    rw [inv_mul_lt_iff₀ hMq_pos]; linarith
  refine ⟨M, hM_pos, N, fun n hn p ↦ ?_⟩
  have hbound := prod_markov_lintegral_bound (P_D p) (P_eval p) (X p n) (hX p n) hq hM_pos hM₁
  have hlt := hN n hn p
  linarith

-- Non-vacuity witness for `lem:uniformMarkov` without global integrability: under
-- `gaussianReal 0 1`, `X _ n y = ((n : ℝ) + 1)⁻¹ * Real.exp (y ^ 2)` has `∫ ‖X‖ ^ 1 = ∞`, while
-- `condExpENNReal` is a.e. finite and `o_𝒫(1)` (yielding `X = o_𝒫(1)`).
private example :
    let P : Unit → Measure ℝ := fun _ ↦ gaussianReal 0 1
    ∃ X : Unit → ℕ → ℝ → ℝ,
      (∀ p n, ¬ Integrable (fun ω ↦ ‖X p n ω‖ ^ (1 : ℝ)) (P p)) ∧
      (∀ p n, ∀ᵐ ω ∂(P p),
        condExpENNReal (P p) le_rfl
          (fun ω' ↦ ENNReal.ofReal (‖X p n ω'‖ ^ (1 : ℝ))) ω < ⊤) ∧
      IsLittleOUniformENNReal P
        (fun p n ω ↦ condExpENNReal (P p) le_rfl
          (fun ω' ↦ ENNReal.ofReal (‖X p n ω'‖ ^ (1 : ℝ))) ω) ∧
      IsLittleOUniform P X := by
  intro P
  let X : Unit → ℕ → ℝ → ℝ := fun _ n y ↦ ((n : ℝ) + 1)⁻¹ * Real.exp (y ^ 2)
  have hXc (p : Unit) (n : ℕ) : Continuous (X p n) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_pow 2))
  have hXm (p : Unit) (n : ℕ) : AEMeasurable (fun y ↦ ‖X p n y‖) (P p) :=
    (continuous_norm.comp (hXc p n)).measurable.aemeasurable
  have hgm (p : Unit) (n : ℕ) : Measurable (fun y ↦ ENNReal.ofReal (‖X p n y‖ ^ (1 : ℝ))) :=
    ENNReal.measurable_ofReal.comp
      ((Real.continuous_rpow_const zero_le_one).comp (continuous_norm.comp (hXc p n))).measurable
  have hce (p : Unit) (n : ℕ) :
      condExpENNReal (P p) le_rfl (fun y' ↦ ENNReal.ofReal (‖X p n y'‖ ^ (1 : ℝ))) =ᵐ[P p]
        fun y ↦ ENNReal.ofReal (‖X p n y‖ ^ (1 : ℝ)) :=
    condExpENNReal_ae_eq_self (P p) (hgm p n)
  have htop (p : Unit) (n : ℕ) : ∀ᵐ ω ∂(P p),
      condExpENNReal (P p) le_rfl (fun ω' ↦ ENNReal.ofReal (‖X p n ω'‖ ^ (1 : ℝ))) ω < ⊤ :=
    (hce p n).mono fun _ hy ↦ by rw [hy]; exact ENNReal.ofReal_lt_top
  have hnot_int (p : Unit) (n : ℕ) : ¬ Integrable (fun ω ↦ ‖X p n ω‖ ^ (1 : ℝ)) (P p) := by
    intro hint
    have hfin := (hasFiniteIntegral_iff_norm _).mp hint.hasFiniteIntegral
    let c : ℝ := (√(2 * π))⁻¹ * ((n : ℝ) + 1)⁻¹
    have hc : 0 < c := by positivity
    have hm_norm : Measurable (fun y ↦ ENNReal.ofReal ‖‖X p n y‖ ^ (1 : ℝ)‖) :=
      ENNReal.measurable_ofReal.comp (continuous_norm.comp
        ((Real.continuous_rpow_const zero_le_one).comp
          (continuous_norm.comp (hXc p n)))).measurable
    have hle : ⊤ ≤ ∫⁻ y, ENNReal.ofReal ‖‖X p n y‖ ^ (1 : ℝ)‖ ∂(P p) := by
      calc ⊤ = ENNReal.ofReal c * volume (Set.univ : Set ℝ) := by
            rw [Real.volume_univ, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
        _ = ∫⁻ _ : ℝ, ENNReal.ofReal c ∂volume := (lintegral_const _).symm
        _ ≤ ∫⁻ y, gaussianPDF 0 1 y * ENNReal.ofReal ‖‖X p n y‖ ^ (1 : ℝ)‖ ∂volume := by
            refine lintegral_mono fun y ↦ ?_
            rw [gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 y)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hexp : 1 ≤ Real.exp (-y ^ 2 / 2) * Real.exp (y ^ 2) := by
              rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [sq_nonneg y])
            have hneq : ‖‖X p n y‖ ^ (1 : ℝ)‖ = ((n : ℝ) + 1)⁻¹ * Real.exp (y ^ 2) := by
              rw [Real.rpow_one, Real.norm_of_nonneg (norm_nonneg _),
                Real.norm_of_nonneg (by dsimp [X]; positivity)]
            have hgp : gaussianPDFReal 0 1 y = (√(2 * π))⁻¹ * Real.exp (-y ^ 2 / 2) := by
              simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
            rw [hneq, hgp]
            calc c = c * 1 := (mul_one c).symm
              _ ≤ c * (Real.exp (-y ^ 2 / 2) * Real.exp (y ^ 2)) :=
                  mul_le_mul_of_nonneg_left hexp hc.le
              _ = (√(2 * π))⁻¹ * Real.exp (-y ^ 2 / 2) *
                    (((n : ℝ) + 1)⁻¹ * Real.exp (y ^ 2)) := by
                  dsimp only [c]; ring
        _ = ∫⁻ y, ENNReal.ofReal ‖‖X p n y‖ ^ (1 : ℝ)‖ ∂(P p) := by
            rw [show P p = volume.withDensity (gaussianPDF 0 1) from
              gaussianReal_of_var_ne_zero 0 one_ne_zero]
            exact (lintegral_withDensity_eq_lintegral_mul volume
              (measurable_gaussianPDF 0 1) hm_norm).symm
    exact not_lt_of_ge hle hfin
  have hcond : IsLittleOUniformENNReal P (fun p n ω ↦
      condExpENNReal (P p) le_rfl (fun ω' ↦ ENNReal.ofReal (‖X p n ω'‖ ^ (1 : ℝ))) ω) := by
    rw [isLittleOUniformENNReal_iff]
    intro ε hε δ hδ
    have htop_lim : Tendsto (fun K : ℝ ↦ 1 - cdf (gaussianReal 0 1) K) atTop (𝓝 0) := by
      simpa only [sub_self] using
        tendsto_const_nhds (x := (1 : ℝ)) |>.sub (tendsto_cdf_atTop (gaussianReal 0 1))
    obtain ⟨K, _, hKt, hKb⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      (((tendsto_order.mp htop_lim).2 (δ / 2) (half_pos hδ)).and
        ((tendsto_order.mp ((tendsto_cdf_atBot (gaussianReal 0 1)).comp
          tendsto_neg_atTop_atBot)).2 (δ / 2) (half_pos hδ)))).exists
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (K ^ 2) / ε)
    refine ⟨N, fun n hn p ↦ ?_⟩
    have hN_lt : ((n : ℝ) + 1)⁻¹ * Real.exp (K ^ 2) < ε := by
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hgt : Real.exp (K ^ 2) / ε < (n : ℝ) + 1 :=
        hN.trans_le ((by exact_mod_cast hn : (N : ℝ) ≤ (n : ℝ)).trans (by linarith))
      rw [inv_mul_eq_div, div_lt_iff₀ hn_pos]
      exact ((div_lt_iff₀ hε).mp hgt).trans_eq (mul_comm _ _)
    have hcongr : (P p).real {ω | ENNReal.ofReal ε < condExpENNReal (P p) le_rfl
        (fun ω' ↦ ENNReal.ofReal (‖X p n ω'‖ ^ (1 : ℝ))) ω} =
        (P p).real {ω | ε < ‖X p n ω‖ ^ (1 : ℝ)} := by
      refine measureReal_congr ?_
      filter_upwards [hce p n] with y hy
      rw [hy, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε.le]
    have hsub : {y : ℝ | ε < ‖X p n y‖ ^ (1 : ℝ)} ⊆ Set.Iic (-K) ∪ (Set.Iic K)ᶜ := by
      intro y (hy : ε < ‖X p n y‖ ^ (1 : ℝ))
      by_contra hnot
      simp only [Set.mem_union, Set.mem_Iic, Set.mem_compl_iff, not_or, not_le, not_lt] at hnot
      have hysq : y ^ 2 ≤ K ^ 2 := by
        rw [← sq_abs y]
        exact pow_le_pow_left₀ (abs_nonneg y) (abs_le.mpr ⟨hnot.1.le, hnot.2⟩) 2
      have hle : ‖X p n y‖ ^ (1 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ * Real.exp (K ^ 2) := by
        rw [Real.rpow_one, Real.norm_of_nonneg (by dsimp [X]; positivity)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hysq) (by positivity)
      exact not_lt_of_ge (hle.trans hN_lt.le) hy
    rw [hcongr]
    exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_lt (by
      rw [measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real, ← cdf_eq_real]
      dsimp only [Function.comp_apply, P] at hKb ⊢
      linarith [hKt, hKb])
  exact ⟨X, hnot_int, htop, hcond,
    isLittleOUniform_of_condExpENNReal_toReal_norm_rpow (fun _ _ ↦ le_rfl) le_rfl
      hXm htop hcond.toReal⟩

end UniformMarkov

end Papers.arxiv_2308_09207
