module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Giri, Aleksandra Grzesiek,
   Wojciech Żuławiński, S. Sundar, Agnieszka Wyłomańska, "The modified Yule-Walker method for
   multidimensional infinite-variance periodic autoregressive model of order 1",
   arXiv:2308.11293 (v2), https://arxiv.org/abs/2308.11293, DOI:
   https://doi.org/10.1007/s42952-022-00191-3. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11293.Model
public import PaperLib.Probability.Distributions.MultivariateStable.CovariationProperties

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Distributions.Stable.Operations
import TauCeti.Probability.Distributions.Stable.PDF

/-!
# Cross-Covariation of Multivariate $\alpha$-Stable PAR(1) Processes

This module formalizes Section 3 Lemma 1 (`\label{covariation_general}`, Appendix A) and Lemma 2
(`\label{lemma3}` and the subsequent periodicity remark) of Giri, Grzesiek, Żuławiński, Sundar,
and Wyłomańska (`arXiv:2308.11293v2`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_11293.parRowVec`, `Papers.arxiv_2308_11293.par1CoordScalePow`,
  `Papers.arxiv_2308_11293.hasLaw_par1CausalSolution_coord`,
  `Papers.arxiv_2308_11293.stableScalePow_par1CausalSolution_coord`,
  `Papers.arxiv_2308_11293.prob_par1CausalSolution_coord_eq_zero`: row-vector extraction,
  coordinate scale exponent series, symmetric $\alpha$-stable marginal law of coordinates of the
  causal solution, and a.s. nonvanishing under positive scale.
- `Papers.arxiv_2308_11293.covariation_finset_sum_inner`: bilinear/signed-power decomposition
  of cross-covariation for finite linear combinations of independent $S\alpha S$ innovations.
- `Papers.arxiv_2308_11293.covariation_par1CausalSolution_coord_ge`,
  `Papers.arxiv_2308_11293.covariation_par1CausalSolution_coord_le`,
  `Papers.arxiv_2308_11293.covariation_par1CausalSolution_coord_add_period`: general
  cross-covariation series formulas for $s \ge t$ and $s \le t$ and joint $T$-period shift
  invariance.
- `Papers.arxiv_2308_11293.covariation_par1CausalSolution_diagonal_ge`,
  `Papers.arxiv_2308_11293.covariation_par1CausalSolution_diagonal_le`,
  `Papers.arxiv_2308_11293.covariation_par1CausalSolution_diagonal_add_period`: closed-form
  geometric cross-covariation formulas in the diagonal coefficient regime and periodicity.

## Source correspondence

- `main.tex` (`arXiv:2308.11293v2`), Section 3 (lines 276–321)
  and Appendix A (lines 688–705): Lemma 1 (`\label{covariation_general}`, Eqs. `(\ref{CV1})`
  and `(285)`), Lemma 2 (`\label{lemma3}`, Eqs. `(\ref{CV_1})` and `(313)`), and periodicity
  (line 321).

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology
open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2308_11293

/-! ### 1. Row-Vector Extraction and Coordinate Marginal Law -/

section CoordinateLaw

variable {m : ℕ}

/-- The $r$-th row of an $m \times m$ real matrix as a vector in `EuclideanSpace ℝ (Fin m)`. -/
@[expose] def parRowVec (G : Matrix (Fin m) (Fin m) ℝ) (r : Fin m) :
    EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun c ↦ G r c)

/-- Definitional unfolding of `parRowVec`. -/
lemma parRowVec_def (G : Matrix (Fin m) (Fin m) ℝ) (r : Fin m) :
    parRowVec G r = WithLp.toLp 2 (fun c ↦ G r c) := rfl

/-- Coordinate access for `parRowVec`. -/
@[simp, grind =] lemma parRowVec_apply (G : Matrix (Fin m) (Fin m) ℝ) (r c : Fin m) :
    parRowVec G r c = G r c := rfl

/-- Inner product with `parRowVec G r` on the left extracts `(applyMatrix G v) r`. -/
@[simp, grind =] lemma inner_parRowVec_left (G : Matrix (Fin m) (Fin m) ℝ) (r : Fin m)
    (v : EuclideanSpace ℝ (Fin m)) : ⟪parRowVec G r, v⟫ = (applyMatrix G v) r := by
  simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, applyMatrix_apply, mul_comm]

/-- Inner product with `parRowVec G r` on the right extracts `(applyMatrix G v) r`. -/
@[simp, grind =] lemma inner_parRowVec_right (v : EuclideanSpace ℝ (Fin m))
    (G : Matrix (Fin m) (Fin m) ℝ) (r : Fin m) : ⟪v, parRowVec G r⟫ = (applyMatrix G v) r := by
  rw [real_inner_comm, inner_parRowVec_left]

/-- Every row of the zero matrix is the zero vector. -/
@[simp] lemma parRowVec_zero (r : Fin m) : parRowVec (0 : Matrix (Fin m) (Fin m) ℝ) r = 0 := by
  ext c; simp

/-- The $r$-th row of the identity matrix is `EuclideanSpace.single r 1`. -/
@[simp] lemma parRowVec_one (r : Fin m) :
    parRowVec (1 : Matrix (Fin m) (Fin m) ℝ) r = EuclideanSpace.single r (1 : ℝ) := by
  ext c; simp [Matrix.one_apply, eq_comm]

private lemma norm_parRowVec_le_sum_abs (G : Matrix (Fin m) (Fin m) ℝ) (r : Fin m) :
    ‖parRowVec G r‖ ≤ ∑ c : Fin m, |G r c| := by
  have hdec : parRowVec G r = ∑ c : Fin m, (G r c) • EuclideanSpace.single c (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  refine hdec ▸ (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun c _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]

/-- Summability of the per-lag spectral scale exponents along row `l` of `parTransition Θ t j`
when `1 ≤ α`, `Γ` is a symmetric spectral measure, and `Θ` has absolutely summable transitions. -/
theorem summable_spectralScaleExponent_parRowVec {α : ℝ} (hα : 1 ≤ α)
    {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    (hΓ : IsSymmetricSpectralMeasure Γ) {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ}
    (habs : IsAbsSummableTransition Θ) (t : ℤ) (l : Fin m) :
    Summable (fun j : ℕ ↦ spectralScaleExponent α Γ (parRowVec (parTransition Θ t j) l)) := by
  let _ := hΓ.isFiniteMeasure
  have hα0 : 0 < α := zero_lt_one.trans_le hα
  let a : ℕ → ℝ := fun j ↦ ∑ c : Fin m, |(parTransition Θ t j) l c|
  have ha_nn : ∀ j : ℕ, 0 ≤ a j := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have ha_sum : Summable a := summable_sum fun c _ ↦ habs t l c
  refine Summable.of_nonneg_of_le (fun _ ↦ spectralScaleExponent_nonneg α Γ _) (fun j ↦ ?_)
    (ha_sum.mul_left (Γ.real Set.univ * (∑' k : ℕ, a k) ^ (α - 1)))
  let row := parRowVec (parTransition Θ t j) l
  have hpt : ∀ s : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      |⟪row, s.1⟫| ^ α ≤ ‖row‖ ^ α := fun s ↦ Real.rpow_le_rpow (abs_nonneg _)
    (by simpa [mem_sphere_zero_iff_norm.mp s.2] using abs_real_inner_le_norm row s.1) hα0.le
  have hint : Integrable (fun s : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦
      |⟪row, s.1⟫| ^ α) Γ := (integrable_const (‖row‖ ^ α)).mono'
    (((continuous_const.inner continuous_subtype_val).abs).rpow_const
      (fun _ ↦ Or.inr hα0.le)).aestronglyMeasurable
    (ae_of_all Γ fun s ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hpt s)
  have ha_pow : (a j) ^ α ≤ (∑' k : ℕ, a k) ^ (α - 1) * a j := by
    rcases (ha_nn j).eq_or_lt with h0 | hpos
    · simp [← h0, Real.zero_rpow hα0.ne']
    · have hadd : (a j) ^ α = (a j) ^ (α - 1) * a j := by
        simpa [Real.rpow_one, sub_add_cancel] using Real.rpow_add hpos (α - 1) 1
      exact hadd ▸ mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hpos.le
        (ha_sum.le_tsum j (fun k _ ↦ ha_nn k)) (sub_nonneg.mpr hα)) hpos.le
  calc
    spectralScaleExponent α Γ row ≤ Γ.real Set.univ * ‖row‖ ^ α := by
      rw [spectralScaleExponent_def]
      exact (integral_mono hint (integrable_const _) hpt).trans_eq (by simp [Measure.real])
    _ ≤ Γ.real Set.univ * ((∑' k : ℕ, a k) ^ (α - 1) * a j) :=
      mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (norm_nonneg _)
        (norm_parRowVec_le_sum_abs _ _) hα0.le).trans ha_pow) measureReal_nonneg
    _ = (Γ.real Set.univ * (∑' k : ℕ, a k) ^ (α - 1)) * a j := by ring

/-- Total spectral scale exponent $\sum_{j=0}^{\infty} \int_{S_m} |\langle g_{l\cdot}(t, t-j+1),
s \rangle|^\alpha \, \Gamma(ds)$ of the $l$-th coordinate of `par1CausalSolution Θ Z t`. -/
@[expose] def par1CoordScalePow (α : ℝ)
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1))
    (Θ : ℤ → Matrix (Fin m) (Fin m) ℝ) (t : ℤ) (l : Fin m) : ℝ :=
  ∑' j : ℕ, spectralScaleExponent α Γ (parRowVec (parTransition Θ t j) l)

/-- Definitional unfolding of `par1CoordScalePow`. -/
lemma par1CoordScalePow_def (α : ℝ) (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1))
    (Θ : ℤ → Matrix (Fin m) (Fin m) ℝ) (t : ℤ) (l : Fin m) :
    par1CoordScalePow α Γ Θ t l =
      ∑' j : ℕ, spectralScaleExponent α Γ (parRowVec (parTransition Θ t j) l) := rfl

/-- Nonnegativity of `par1CoordScalePow`. -/
theorem par1CoordScalePow_nonneg (α : ℝ)
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1))
    (Θ : ℤ → Matrix (Fin m) (Fin m) ℝ) (t : ℤ) (l : Fin m) :
    0 ≤ par1CoordScalePow α Γ Θ t l := tsum_nonneg fun _ ↦ spectralScaleExponent_nonneg α Γ _

/-- Periodicity of `par1CoordScalePow α Γ Θ t l` under integer multiples of the period `T`. -/
theorem par1CoordScalePow_add_int_mul {T : ℕ} (α : ℝ)
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1))
    {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ} (hΘ : IsPeriodicFn T Θ) (t n : ℤ) (l : Fin m) :
    par1CoordScalePow α Γ Θ (t + n * (T : ℤ)) l = par1CoordScalePow α Γ Θ t l := by
  simp only [par1CoordScalePow_def, parTransition_add_int_mul hΘ]

/-- Periodicity of `par1CoordScalePow α Γ Θ t l` under a single period shift `t ↦ t + T`. -/
theorem par1CoordScalePow_add_period {T : ℕ} (α : ℝ)
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1))
    {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ} (hΘ : IsPeriodicFn T Θ) (t : ℤ) (l : Fin m) :
    par1CoordScalePow α Γ Θ (t + (T : ℤ)) l = par1CoordScalePow α Γ Θ t l := by
  simpa only [one_mul] using par1CoordScalePow_add_int_mul α Γ hΘ t 1 l

section StochasticLaw

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma aemeasurable_par1CausalSolution_coord (P : Measure Ω)
    {α : ℝ} {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)} (hZ : IsMultivariatePARNoise P α Γ Z) (hα : 1 < α)
    {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ} (habs : IsAbsSummableTransition Θ)
    (t : ℤ) (l : Fin m) : AEMeasurable (fun ω ↦ par1CausalSolution Θ Z t ω l) P :=
  (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) l).measurable.comp_aemeasurable
    (aemeasurable_par1CausalSolution P hZ hα habs t)

private lemma integrable_par1CausalSolution_partialSum (P : Measure Ω)
    {α : ℝ} {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)} (hZ : IsMultivariatePARNoise P α Γ Z) (hα : 1 < α)
    (Θ : ℤ → Matrix (Fin m) (Fin m) ℝ) (t : ℤ) (N : ℕ) :
    Integrable (fun ω ↦
      ∑ j ∈ Finset.range N, applyMatrix (parTransition Θ t j) (Z (t - (j : ℤ)) ω)) P :=
  integrable_finsetSum (Finset.range N) fun j _ ↦
    ((hZ.isMultivariateSAS (t - (j : ℤ))).integrable_norm hα |>.const_mul
      ‖parTransition Θ t j‖).mono' ((measurable_applyMatrix _).comp_aemeasurable
        (hZ.isMultivariateSAS (t - (j : ℤ))).aemeasurable).aestronglyMeasurable
      (ae_of_all P fun _ ↦ norm_applyMatrix_le _ _)

private lemma charFun_par1CausalSolution_partialSum_coord (P : Measure Ω)
    {α : ℝ} {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)} (hZ : IsMultivariatePARNoise P α Γ Z)
    (Θ : ℤ → Matrix (Fin m) (Fin m) ℝ) (t : ℤ) (l : Fin m) (N : ℕ) (u : ℝ) :
    charFun (P.map fun ω ↦ ∑ j ∈ Finset.range N,
        ⟪parRowVec (parTransition Θ t j) l, Z (t - (j : ℤ)) ω⟫) u =
      ((Real.exp (-(|u| ^ α * ∑ j ∈ Finset.range N,
        spectralScaleExponent α Γ (parRowVec (parTransition Θ t j) l))) : ℝ) : ℂ) := by
  let Y : ℕ → Ω → ℝ := fun j ω ↦ ⟪parRowVec (parTransition Θ t j) l, Z (t - (j : ℤ)) ω⟫
  have hinj : Function.Injective (fun j : ℕ ↦ t - (j : ℤ)) := fun a b hab ↦
    Nat.cast_inj.mp (show (a : ℤ) = (b : ℤ) by dsimp only at hab; linarith)
  have hIndepY : iIndepFun Y P := (hZ.iIndepFun.precomp hinj).comp
    (fun j v ↦ ⟪parRowVec (parTransition Θ t j) l, v⟫)
    (fun _ ↦ (continuous_const.inner continuous_id).measurable)
  have hmY : ∀ j ∈ Finset.range N, AEMeasurable (Y j) P := fun j _ ↦
    (continuous_const.inner continuous_id).measurable.comp_aemeasurable
      (hZ.isMultivariateSAS (t - (j : ℤ))).aemeasurable
  have hcf := congrFun (iIndepFun.charFun_map_fun_sum_eq_prod
    (fun j : (Finset.range N) ↦ hmY j.1 j.2) (hIndepY.precomp Subtype.val_injective)) u
  rw [show (fun ω ↦ ∑ j ∈ Finset.range N,
    ⟪parRowVec (parTransition Θ t j) l, Z (t - (j : ℤ)) ω⟫) =
    fun ω ↦ ∑ j : (Finset.range N), Y j.1 ω from
      funext fun ω ↦ (Finset.sum_coe_sort (Finset.range N) (Y · ω)).symm,
    hcf, Finset.prod_apply, Finset.prod_coe_sort (Finset.range N) (fun j ↦ charFun (P.map (Y j)) u)]
  have hterm : ∀ j ∈ Finset.range N, charFun (P.map (Y j)) u = ((Real.exp (-(|u| ^ α *
      spectralScaleExponent α Γ (parRowVec (parTransition Θ t j) l))) : ℝ) : ℂ) :=
    fun j _ ↦ (hZ.isMultivariateSAS (t - (j : ℤ))).charFun_inner _ u
  rw [Finset.prod_congr rfl hterm, ← Complex.ofReal_prod, ← Real.exp_sum]
  congr 2; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]

/-- Each coordinate `ω ↦ par1CausalSolution Θ Z t ω l` of the causal `PAR(1)` solution has a
centered symmetric $\alpha$-stable law with scale `(par1CoordScalePow α Γ Θ t l) ^ α⁻¹`. -/
theorem hasLaw_par1CausalSolution_coord {T : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    {α : ℝ} {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)} (hZ : IsMultivariatePARNoise P α Γ Z) (hα : 1 < α)
    {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ} (_hΘ : IsPeriodicFn T Θ)
    (habs : IsAbsSummableTransition Θ) (t : ℤ) (l : Fin m) :
    HasLaw (fun ω ↦ par1CausalSolution Θ Z t ω l) (TauCeti.Probability.stableMeasure α 0
      ((par1CoordScalePow α Γ Θ t l) ^ α⁻¹).toNNReal 0) P := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hαIoc : α ∈ Set.Ioc 0 2 := ⟨hα0, hZ.alpha_le_two⟩
  let Xl : Ω → ℝ := fun ω ↦ par1CausalSolution Θ Z t ω l
  have hXl_meas : AEMeasurable Xl P := aemeasurable_par1CausalSolution_coord P hZ hα habs t l
  let σ : ℝ≥0 := ((par1CoordScalePow α Γ Θ t l) ^ α⁻¹).toNNReal
  have hσ_nonneg : 0 ≤ (par1CoordScalePow α Γ Θ t l) ^ α⁻¹ :=
    Real.rpow_nonneg (par1CoordScalePow_nonneg α Γ Θ t l) _
  let _ := TauCeti.Probability.isProbabilityMeasure_stableMeasure (β := 0) hαIoc (by simp) σ 0
  refine ⟨hXl_meas, Measure.ext_of_charFun (funext fun u ↦ ?_)⟩
  let SN : ℕ → Ω → ℝ := fun N ω ↦
    ∑ j ∈ Finset.range N, ⟪parRowVec (parTransition Θ t j) l, Z (t - (j : ℤ)) ω⟫
  let VN : ℕ → Ω → EuclideanSpace ℝ (Fin m) := fun N ω ↦
    ∑ j ∈ Finset.range N, applyMatrix (parTransition Θ t j) (Z (t - (j : ℤ)) ω)
  have hcf_lhs : Tendsto (fun N : ℕ ↦ charFun (P.map (SN N)) u) atTop (𝓝 (charFun (P.map Xl) u)) :=
    Metric.tendsto_atTop.mpr fun ε hε ↦ by
      rcases eq_or_ne u 0 with rfl | hu
      · exact ⟨0, fun N _ ↦ by simp [charFun_zero, hε]⟩
      have hu_pos : 0 < |u| := abs_pos.mpr hu
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
        (tendsto_L1_par1CausalSolution_partialSum P hZ hα habs t) (ε / |u|) (div_pos hε hu_pos)
      refine ⟨N₀, fun N hN ↦ ?_⟩
      have hSN_meas : AEMeasurable (SN N) P :=
        (Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun j _ ↦
          ((continuous_const.inner continuous_id).measurable.comp_aemeasurable
            (hZ.isMultivariateSAS (t - (j : ℤ))).aemeasurable).aestronglyMeasurable).aemeasurable
      have hcf_eq : ∀ (W : Ω → ℝ), AEMeasurable W P →
          charFun (P.map W) u = ∫ ω, Complex.exp (Complex.I * ((u * W ω : ℝ) : ℂ)) ∂P :=
        fun W hW ↦ by
          rw [charFun_apply_real, integral_map hW (by fun_prop)]
          exact integral_congr_ae (ae_of_all P fun ω ↦ by push_cast; ring_nf)
      have hint_exp : ∀ (W : Ω → ℝ), AEMeasurable W P →
          Integrable (fun ω ↦ Complex.exp (Complex.I * ((u * W ω : ℝ) : ℂ))) P := fun W hW ↦
        (integrable_const (1 : ℝ)).mono' ((by fun_prop : Continuous
          (fun x : ℝ ↦ Complex.exp (Complex.I * ((u * x : ℝ) : ℂ)))).measurable.comp_aemeasurable
            hW).aestronglyMeasurable (ae_of_all P fun _ ↦ by rw [Complex.norm_exp_I_mul_ofReal])
      have hpt_le : ∀ ω : Ω, ‖Complex.exp (Complex.I * ((u * SN N ω : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((u * Xl ω : ℝ) : ℂ))‖ ≤
          |u| * ‖VN N ω - par1CausalSolution Θ Z t ω‖ := fun ω ↦ by
        have hfac : Complex.exp (Complex.I * ((u * SN N ω : ℝ) : ℂ)) -
            Complex.exp (Complex.I * ((u * Xl ω : ℝ) : ℂ)) =
            Complex.exp (Complex.I * ((u * Xl ω : ℝ) : ℂ)) *
              (Complex.exp (Complex.I * ((u * (SN N ω - Xl ω) : ℝ) : ℂ)) - 1) := by
          rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
        have hcoord : SN N ω = VN N ω l := by simp [SN, VN, Finset.sum_apply]
        have hpi : |SN N ω - Xl ω| ≤ ‖VN N ω - par1CausalSolution Θ Z t ω‖ := by
          simpa [Xl, hcoord, PiLp.sub_apply, Real.norm_eq_abs] using
            PiLp.norm_apply_le (VN N ω - par1CausalSolution Θ Z t ω) l
        rw [hfac, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
        exact (((Real.norm_exp_I_mul_ofReal_sub_one_le :
            ‖Complex.exp (Complex.I * ((u * (SN N ω - Xl ω) : ℝ) : ℂ)) - 1‖ ≤
              ‖u * (SN N ω - Xl ω)‖).trans_eq (by rw [Real.norm_eq_abs, abs_mul])).trans
          (mul_le_mul_of_nonneg_left hpi (abs_nonneg u)))
      have hN_lt := hN₀ N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hN_lt
      rw [dist_eq_norm, hcf_eq (SN N) hSN_meas, hcf_eq Xl hXl_meas,
        ← integral_sub (hint_exp (SN N) hSN_meas) (hint_exp Xl hXl_meas)]
      exact ((norm_integral_le_integral_norm _).trans ((integral_mono
        ((hint_exp (SN N) hSN_meas).sub (hint_exp Xl hXl_meas)).norm
        (((integrable_par1CausalSolution_partialSum P hZ hα Θ t N).sub
          (integrable_par1CausalSolution P hZ hα habs t)).norm.const_mul |u|)
        hpt_le).trans_eq (integral_const_mul _ _))).trans_lt
        ((mul_lt_mul_of_pos_left hN_lt hu_pos).trans_eq (mul_div_cancel₀ ε hu_pos.ne'))
  have hcf_rhs : Tendsto (fun N : ℕ ↦ charFun (P.map (SN N)) u) atTop
      (𝓝 (((Real.exp (-(|u| ^ α * par1CoordScalePow α Γ Θ t l)) : ℝ) : ℂ))) := by
    simp_rw [SN, charFun_par1CausalSolution_partialSum_coord P hZ Θ t l _ u]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_exp.continuousAt.tendsto.comp ((tendsto_const_nhds.mul
        ((summable_spectralScaleExponent_parRowVec hα.le
          hZ.isSymmetricSpectralMeasure habs t l).hasSum.tendsto_sum_nat)).neg))
  rw [tendsto_nhds_unique hcf_lhs hcf_rhs,
    charFun_stableMeasure_zero_zero hαIoc σ u]
  congr 2; rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg σ), Real.coe_toNNReal _ hσ_nonneg]
  rcases eq_or_ne (par1CoordScalePow α Γ Θ t l) 0 with h0 | h0
  · simp [h0, Real.zero_rpow (inv_ne_zero hα0.ne'), Real.zero_rpow hα0.ne']
  · rcases eq_or_ne u 0 with rfl | hu
    · simp [Real.zero_rpow hα0.ne']
    · rw [Real.mul_rpow hσ_nonneg (abs_nonneg u),
        ← Real.rpow_mul (par1CoordScalePow_nonneg α Γ Θ t l),
        inv_mul_cancel₀ hα0.ne', Real.rpow_one, mul_comm]

/-- The stable scale power `stableScalePow` of the $l$-th coordinate of `par1CausalSolution Θ Z t`
equals `par1CoordScalePow α Γ Θ t l`. -/
theorem stableScalePow_par1CausalSolution_coord {T : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    {α : ℝ} {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)} (hZ : IsMultivariatePARNoise P α Γ Z) (hα : 1 < α)
    {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ} (hΘ : IsPeriodicFn T Θ)
    (habs : IsAbsSummableTransition Θ) (t : ℤ) (l : Fin m) :
    stableScalePow P (fun ω ↦ par1CausalSolution Θ Z t ω l) = par1CoordScalePow α Γ Θ t l := by
  rw [stableScalePow_def, (hasLaw_par1CausalSolution_coord P hZ hα hΘ habs t l).map_eq,
    charFun_stableMeasure_zero_zero ⟨zero_lt_one.trans hα, hZ.alpha_le_two⟩ _ 1]
  simp only [mul_one, Complex.ofReal_re, Real.log_exp, neg_neg]
  rw [abs_of_nonneg (NNReal.coe_nonneg _), Real.coe_toNNReal _ (Real.rpow_nonneg
    (par1CoordScalePow_nonneg α Γ Θ t l) _), ← Real.rpow_mul (par1CoordScalePow_nonneg α Γ Θ t l),
    inv_mul_cancel₀ (zero_lt_one.trans hα).ne', Real.rpow_one]

/-- Whenever `0 < par1CoordScalePow α Γ Θ t l`, the coordinate `par1CausalSolution Θ Z t ω l` is
nonzero $P$-almost surely. -/
theorem prob_par1CausalSolution_coord_eq_zero {T : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    {α : ℝ} {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)} (hZ : IsMultivariatePARNoise P α Γ Z) (hα : 1 < α)
    {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ} (hΘ : IsPeriodicFn T Θ) (habs : IsAbsSummableTransition Θ)
    (t : ℤ) (l : Fin m) (hpos : 0 < par1CoordScalePow α Γ Θ t l) :
    P {ω : Ω | par1CausalSolution Θ Z t ω l = 0} = 0 := by
  have hlaw := hasLaw_par1CausalSolution_coord P hZ hα hΘ habs t l
  have hmap : (P.map fun ω ↦ par1CausalSolution Θ Z t ω l) {0} =
      P {ω : Ω | par1CausalSolution Θ Z t ω l = 0} := by
    rw [Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton 0)]; rfl
  rw [← hmap, hlaw.map_eq, TauCeti.Probability.stableMeasure_singleton
    (Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos hpos _)) 0]

end StochasticLaw
end CoordinateLaw

/-! ### 2. Finite-Sum Cross-Covariation Identity (Appendix A) -/

section FiniteSumCovariation

variable {m : ℕ}

private def blockEmbed {K : Finset ℤ} (i : K) (v : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (K × Fin m) := WithLp.toLp 2 (fun p : K × Fin m ↦ if p.1 = i then v p.2 else 0)

private def blockSlice {K : Finset ℤ} (θ : EuclideanSpace ℝ (K × Fin m)) (i : K) :
    EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun c : Fin m ↦ θ (i, c))

private lemma inner_blockEmbed_left {K : Finset ℤ} (i : K) (v : EuclideanSpace ℝ (Fin m))
    (θ : EuclideanSpace ℝ (K × Fin m)) : ⟪blockEmbed i v, θ⟫ = ⟪v, blockSlice θ i⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [blockEmbed, hji])
    (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
  simp [blockEmbed, blockSlice]

private def sphereBlockEmbed {K : Finset ℤ} (i : K)
    (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (K × Fin m)) 1 := ⟨blockEmbed i s.1, by
  rw [mem_sphere_zero_iff_norm]
  have hsq : ‖blockEmbed i s.1‖ ^ 2 = ‖s.1‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    simp [blockEmbed]
  nlinarith [norm_nonneg (blockEmbed i s.1), mem_sphere_zero_iff_norm.mp s.2]⟩

private lemma measurable_sphereBlockEmbed {K : Finset ℤ} (i : K) :
    Measurable (sphereBlockEmbed (m := m) i) :=
  Measurable.subtype_mk (((PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : K × Fin m ↦ ℝ)).symm.continuous.comp (continuous_pi fun p : K × Fin m ↦ by
      by_cases hp : p.1 = i <;> simp only [hp, ↓reduceIte]
      · exact (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) p.2).comp continuous_subtype_val
      · exact continuous_const)) : Continuous fun s : Metric.sphere
        (0 : EuclideanSpace ℝ (Fin m)) 1 ↦ blockEmbed i s.1).measurable

private def blockSpectralMeasure {K : Finset ℤ}
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (K × Fin m)) 1) :=
  ∑ i : K, Γ.map (sphereBlockEmbed i)

private lemma isSymmetricSpectralMeasure_block {K : Finset ℤ}
    {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    (hΓ : IsSymmetricSpectralMeasure Γ) :
    IsSymmetricSpectralMeasure (blockSpectralMeasure (K := K) Γ) := by
  classical
  let _ := hΓ.isFiniteMeasure
  let _ : ∀ i : K, IsFiniteMeasure (Γ.map (sphereBlockEmbed i)) :=
    fun i ↦ Measure.isFiniteMeasure_map Γ _
  rw [isSymmetricSpectralMeasure_iff]
  refine ⟨⟨by simp [blockSpectralMeasure, measure_lt_top]⟩, ?_⟩
  rw [blockSpectralMeasure, Measure.map_finset_sum' measurable_unitSphereNeg.aemeasurable]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcomp : unitSphereNeg ∘ sphereBlockEmbed (m := m) i =
      sphereBlockEmbed (m := m) i ∘ unitSphereNeg := funext fun s ↦ by
    ext p; by_cases hp : p.1 = i <;> simp [unitSphereNeg_coe, sphereBlockEmbed, blockEmbed, hp]
  rw [Measure.map_map measurable_unitSphereNeg (measurable_sphereBlockEmbed (m := m) i), hcomp,
    ← Measure.map_map (measurable_sphereBlockEmbed (m := m) i) measurable_unitSphereNeg, hΓ.map_neg]

private lemma spectralScaleExponent_block {K : Finset ℤ} {α : ℝ} (hα : 0 < α)
    {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    (hΓ : IsSymmetricSpectralMeasure Γ) (θ : EuclideanSpace ℝ (K × Fin m)) :
    spectralScaleExponent α (blockSpectralMeasure Γ) θ =
      ∑ i : K, spectralScaleExponent α Γ (blockSlice θ i) := by
  let _ := hΓ.isFiniteMeasure
  let f : Metric.sphere (0 : EuclideanSpace ℝ (K × Fin m)) 1 → ℝ := fun s ↦ |⟪θ, s.1⟫| ^ α
  have hf_meas : ∀ i : K, AEStronglyMeasurable f (Γ.map (sphereBlockEmbed (m := m) i)) :=
    fun _ ↦ (((continuous_const.inner continuous_subtype_val).abs).rpow_const
      (fun _ ↦ Or.inr hα.le)).aestronglyMeasurable
  have hint_i : ∀ i : K, Integrable f (Γ.map (sphereBlockEmbed i)) := fun i ↦ by
    let _ := Measure.isFiniteMeasure_map Γ (sphereBlockEmbed i)
    refine (integrable_const (‖θ‖ ^ α)).mono' (hf_meas i) (ae_of_all _ fun s ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have hs1 : |⟪θ, s.1⟫| ≤ ‖θ‖ := by
      simpa [mem_sphere_zero_iff_norm.mp s.2] using abs_real_inner_le_norm θ s.1
    exact Real.rpow_le_rpow (abs_nonneg _) hs1 hα.le
  rw [spectralScaleExponent_def, blockSpectralMeasure,
    integral_finsetSum_measure (fun i _ ↦ hint_i i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_map (measurable_sphereBlockEmbed i).aemeasurable (hf_meas i),
    spectralScaleExponent_def]
  exact integral_congr_ae (ae_of_all Γ fun s ↦ by
    dsimp only [f, sphereBlockEmbed]; rw [real_inner_comm, inner_blockEmbed_left, real_inner_comm])

private def blockNoiseVec {Ω : Type*} {K : Finset ℤ}
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)) (ω : Ω) : EuclideanSpace ℝ (K × Fin m) :=
  WithLp.toLp 2 (fun p : K × Fin m ↦ Z p.1.1 ω p.2)

section StochasticFiniteSum

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma isMultivariateSAS_blockNoiseVec (P : Measure Ω) [IsProbabilityMeasure P]
    {α : ℝ} {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)} (hZ : IsMultivariatePARNoise P α Γ Z) (K : Finset ℤ) :
    IsMultivariateSAS P α (blockSpectralMeasure (K := K) Γ) (blockNoiseVec (K := K) Z) := by
  have hmW : AEMeasurable (blockNoiseVec (K := K) Z) P :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : K × Fin m ↦ ℝ)).symm.continuous.measurable
      |>.comp_aemeasurable (aemeasurable_pi_iff.mpr fun p ↦
        (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) p.2).measurable.comp_aemeasurable
          (hZ.isMultivariateSAS p.1.1).aemeasurable)
  rw [isMultivariateSAS_iff]
  refine ⟨inferInstance, hZ.alpha_pos, hZ.alpha_le_two,
    isSymmetricSpectralMeasure_block hZ.isSymmetricSpectralMeasure, hmW, fun θ ↦ ?_⟩
  let Y : K → Ω → ℝ := fun i ω ↦ ⟪blockSlice θ i, Z i.1 ω⟫
  have hIndepY : iIndepFun Y P := (hZ.iIndepFun.precomp Subtype.val_injective).comp
    (fun i v ↦ ⟪blockSlice θ i, v⟫) (fun _ ↦ (continuous_const.inner continuous_id).measurable)
  have hmY : ∀ i : K, AEMeasurable (Y i) P := fun i ↦
    (continuous_const.inner continuous_id).measurable.comp_aemeasurable
      (hZ.isMultivariateSAS i.1).aemeasurable
  have hcf_eq : charFun (P.map (blockNoiseVec (K := K) Z)) θ =
      charFun (P.map fun ω ↦ ∑ i : K, Y i ω) 1 := by
    rw [charFun_apply, charFun_apply_real, integral_map hmW (by fun_prop),
      integral_map (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        (hmY i).aestronglyMeasurable).aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    have hs : ⟪θ, blockNoiseVec (K := K) Z ω⟫ = ∑ i : K, Y i ω := by
      simp [Y, blockNoiseVec, blockSlice, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fintype.sum_prod_type]
    dsimp only; rw [real_inner_comm, hs]; simp [mul_comm]
  rw [hcf_eq, congrFun (iIndepFun.charFun_map_fun_sum_eq_prod hmY hIndepY) 1, Finset.prod_apply,
    Finset.prod_congr rfl fun i _ ↦ (by
      simpa [Y, abs_one, Real.one_rpow, one_mul] using
        (hZ.isMultivariateSAS i.1).charFun_inner (blockSlice θ i) 1 :
      charFun (P.map (Y i)) 1 = ((Real.exp (-spectralScaleExponent α Γ (blockSlice θ i)) : ℝ) : ℂ)),
    ← Complex.ofReal_prod, ← Real.exp_sum,
    spectralScaleExponent_block hZ.alpha_pos hZ.isSymmetricSpectralMeasure θ]
  simp [Finset.sum_neg_distrib]

private lemma covariation_inner_finset_sum_inner (P : Measure Ω) [IsProbabilityMeasure P]
    {α : ℝ} {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)} (hZ : IsMultivariatePARNoise P α Γ Z) (hα : 1 < α)
    (k : ℤ) (a : EuclideanSpace ℝ (Fin m)) (S : Finset ℤ) (b : ℤ → EuclideanSpace ℝ (Fin m)) :
    covariation P (fun ω ↦ ⟪a, Z k ω⟫) (fun ω ↦ ∑ l ∈ S, ⟪b l, Z l ω⟫) =
      if k ∈ S then spectralCovariation α Γ a (b k) else 0 := by
  classical
  have ha_int : Integrable (fun ω ↦ ⟪a, Z k ω⟫) P := (hZ.isMultivariateSAS k).integrable_inner hα a
  have ha_zero : ∫ ω, ⟪a, Z k ω⟫ ∂P = 0 := (hZ.isMultivariateSAS k).integral_inner_eq_zero hα a
  have hmY : ∀ l : ℤ, AEMeasurable (fun ω ↦ ⟪b l, Z l ω⟫) P := fun l ↦
    (continuous_const.inner continuous_id).measurable.comp_aemeasurable
      (hZ.isMultivariateSAS l).aemeasurable
  have hIndepY : iIndepFun (fun l : ℤ ↦ fun ω ↦ ⟪b l, Z l ω⟫) P := hZ.iIndepFun.comp
    (fun l v ↦ ⟪b l, v⟫) (fun _ ↦ (continuous_const.inner continuous_id).measurable)
  induction S using Finset.induction_on with
  | empty => simp [covariation_def]
  | @insert j S' hj ih =>
    simp only [Finset.sum_insert hj]
    let K : Finset ℤ := insert j (insert k S')
    let u₁ : EuclideanSpace ℝ (K × Fin m) :=
      blockEmbed ⟨k, Finset.mem_insert_of_mem (Finset.mem_insert_self k S')⟩ a
    let u₂ : EuclideanSpace ℝ (K × Fin m) := blockEmbed ⟨j, Finset.mem_insert_self j _⟩ (b j)
    let u₃ : EuclideanSpace ℝ (K × Fin m) := ∑ l ∈ S'.attach,
      blockEmbed ⟨l.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem l.2)⟩ (b l.1)
    have hu₁ : ∀ ω : Ω, ⟪u₁, blockNoiseVec (K := K) Z ω⟫ = ⟪a, Z k ω⟫ := fun _ ↦ by
      rw [inner_blockEmbed_left]; rfl
    have hu₂ : ∀ ω : Ω, ⟪u₂, blockNoiseVec (K := K) Z ω⟫ = ⟪b j, Z j ω⟫ := fun _ ↦ by
      rw [inner_blockEmbed_left]; rfl
    have hu₃ : ∀ ω : Ω, ⟪u₃, blockNoiseVec (K := K) Z ω⟫ = ∑ l ∈ S', ⟪b l, Z l ω⟫ := fun ω ↦ by
      simp only [u₃, sum_inner, inner_blockEmbed_left]
      exact Finset.sum_attach S' (fun l ↦ ⟪b l, Z l ω⟫)
    have hindep23 : IndepFun (fun ω ↦ ⟪u₂, blockNoiseVec (K := K) Z ω⟫)
        (fun ω ↦ ⟪u₃, blockNoiseVec (K := K) Z ω⟫) P := by
      have h0 := (hIndepY.indepFun_finsetSum_of_notMem₀ hmY hj).symm.congr
        (ae_of_all P fun _ ↦ rfl) (ae_of_all P fun ω ↦ Finset.sum_apply ω S' _)
      simpa only [hu₂, hu₃] using h0
    have hsplit := covariation_add_right_of_indepFun (isMultivariateSAS_blockNoiseVec P hZ K)
      hα u₁ u₂ u₃ hindep23
    simp_rw [hu₁, hu₂, hu₃] at hsplit; rw [hsplit, ih]
    by_cases hkj : k = j
    · subst hkj; simp only [Finset.mem_insert_self, ↓reduceIte, hj, add_zero]
      exact covariation_eq_spectralCovariation (hZ.isMultivariateSAS k) hα a (b k)
    · simp [hkj, covariation_eq_zero_of_indepFun ha_int (hmY j).aestronglyMeasurable ha_zero
        ((hZ.iIndepFun.indepFun hkj).comp (continuous_const.inner continuous_id).measurable
          (continuous_const.inner continuous_id).measurable)]

/-- **Appendix A finite-sum cross-covariation identity**: for any finite index set `F : Finset ℤ`
and vectors `a b : ℤ → EuclideanSpace ℝ (Fin m)`, the cross-covariation of
$\sum_{k \in F} \langle a_k, \mathbf{Z}(k) \rangle$ and
$\sum_{k \in F} \langle b_k, \mathbf{Z}(k) \rangle$ equals
$\sum_{k \in F} \int_{S_m} \langle a_k, s \rangle
\langle b_k, s \rangle^{\langle \alpha - 1 \rangle} \, \Gamma(ds)$. -/
theorem covariation_finset_sum_inner (P : Measure Ω) [IsProbabilityMeasure P]
    {α : ℝ} {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)} (hZ : IsMultivariatePARNoise P α Γ Z) (hα : 1 < α)
    (F : Finset ℤ) (a b : ℤ → EuclideanSpace ℝ (Fin m)) :
    covariation P (fun ω ↦ ∑ k ∈ F, ⟪a k, Z k ω⟫) (fun ω ↦ ∑ k ∈ F, ⟪b k, Z k ω⟫) =
      ∑ k ∈ F, spectralCovariation α Γ (a k) (b k) := by
  have hint_a : ∀ k ∈ F, Integrable (fun ω ↦ ⟪a k, Z k ω⟫) P := fun k _ ↦
    (hZ.isMultivariateSAS k).integrable_inner hα (a k)
  have hmeas_b : AEStronglyMeasurable (fun ω ↦ ∑ k ∈ F, ⟪b k, Z k ω⟫) P :=
    Finset.aestronglyMeasurable_fun_sum F fun k _ ↦
      ((continuous_const.inner continuous_id).measurable.comp_aemeasurable
        (hZ.isMultivariateSAS k).aemeasurable).aestronglyMeasurable
  rw [covariation_sum_left F hint_a hmeas_b]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [covariation_inner_finset_sum_inner P hZ hα k (a k) F b,
    ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]

end StochasticFiniteSum
end FiniteSumCovariation

/-! ### 3. General Cross-Covariation Formula (Lemma 1) -/

section GeneralCrossCovariation

variable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}

private lemma tendsto_covariation_of_L1_ae {P : Measure Ω}
    {X Y : Ω → ℝ} {XN YN : ℕ → Ω → ℝ} (hX_int : Integrable X P) (hY_int : Integrable Y P)
    (hXN_int : ∀ N : ℕ, Integrable (XN N) P) (hYN_int : ∀ N : ℕ, Integrable (YN N) P)
    (hXL1 : Tendsto (fun N : ℕ ↦ ∫ ω, |XN N ω - X ω| ∂P) atTop (𝓝 0))
    (hYL1 : Tendsto (fun N : ℕ ↦ ∫ ω, |YN N ω - Y ω| ∂P) atTop (𝓝 0))
    (hYae : ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ YN N ω) atTop (𝓝 (Y ω)))
    (hY_ne : ∀ᵐ ω ∂P, Y ω ≠ 0) (hY_abs_pos : 0 < ∫ ω, |Y ω| ∂P)
    (hscale : Tendsto (fun N : ℕ ↦ stableScalePow P (YN N)) atTop (𝓝 (stableScalePow P Y))) :
    Tendsto (fun N : ℕ ↦ covariation P (XN N) (YN N)) atTop (𝓝 (covariation P X Y)) := by
  have hm_sign : ∀ {W : Ω → ℝ}, Integrable W P →
      AEStronglyMeasurable (fun ω ↦ Real.sign (W ω)) P := fun hW ↦
    ((by simpa [signedPower_zero_right] using measurable_signedPower 0 :
      Measurable Real.sign).comp_aemeasurable hW.aemeasurable).aestronglyMeasurable
  have hsign1 : ∀ (x : ℝ), ‖Real.sign x‖ ≤ 1 := fun x ↦ by
    rw [Real.norm_eq_abs]; rcases Real.sign_apply_eq x with h | h | h <;> simp [h]
  have hsign_diff : ∀ a b : ℝ, ‖Real.sign a - Real.sign b‖ ≤ 2 := fun a b ↦ by
    linarith [norm_sub_le (Real.sign a) (Real.sign b), hsign1 a, hsign1 b]
  have hi1 : ∀ N : ℕ, Integrable (fun ω ↦ (XN N ω - X ω) * Real.sign (YN N ω)) P := fun N ↦
    ((hXN_int N).sub hX_int).mul_bdd (hm_sign (hYN_int N)) (ae_of_all P fun _ ↦ hsign1 _)
  have hi2 : ∀ N : ℕ, Integrable (fun ω ↦ X ω * (Real.sign (YN N ω) - Real.sign (Y ω))) P :=
    fun N ↦ hX_int.mul_bdd ((hm_sign (hYN_int N)).sub (hm_sign hY_int))
      (ae_of_all P fun _ ↦ hsign_diff _ _)
  have hi3 : Integrable (fun ω ↦ X ω * Real.sign (Y ω)) P :=
    hX_int.mul_bdd (hm_sign hY_int) (ae_of_all P fun _ ↦ hsign1 _)
  have hnum1 : Tendsto (fun N : ℕ ↦ ∫ ω, (XN N ω - X ω) * Real.sign (YN N ω) ∂P) atTop (𝓝 0) :=
    squeeze_zero_norm (fun N ↦ (norm_integral_le_integral_norm _).trans (integral_mono
      (hi1 N).norm ((hXN_int N).sub hX_int).abs fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hsign1 _)))
      hXL1
  have hnum2 : Tendsto (fun N : ℕ ↦ ∫ ω, X ω * (Real.sign (YN N ω) - Real.sign (Y ω)) ∂P)
      atTop (𝓝 0) := by
    have hlim : ∀ᵐ ω ∂P,
        Tendsto (fun N : ℕ ↦ X ω * (Real.sign (YN N ω) - Real.sign (Y ω))) atTop (𝓝 0) := by
      filter_upwards [hYae, hY_ne] with ω hω_tend hω_ne
      rcases lt_or_gt_of_ne hω_ne with hneg | hpos
      · exact tendsto_const_nhds.congr' ((hω_tend.eventually (Iio_mem_nhds hneg)).mono fun N hN ↦
          by simp [Real.sign_of_neg hN, Real.sign_of_neg hneg])
      · exact tendsto_const_nhds.congr' ((hω_tend.eventually (Ioi_mem_nhds hpos)).mono fun N hN ↦
          by simp [Real.sign_of_pos hN, Real.sign_of_pos hpos])
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun ω ↦ 2 * |X ω|) (fun N ↦ (hi2 N).aestronglyMeasurable) (hX_int.abs.const_mul 2)
      (fun N ↦ ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm (2 : ℝ)]
        exact mul_le_mul_of_nonneg_left (hsign_diff _ _) (abs_nonneg _)) hlim
  have hnum : Tendsto (fun N : ℕ ↦ ∫ ω, XN N ω * Real.sign (YN N ω) ∂P)
      atTop (𝓝 (∫ ω, X ω * Real.sign (Y ω) ∂P)) := by
    have hsum := (hnum1.add hnum2).add (tendsto_const_nhds (x := ∫ ω, X ω * Real.sign (Y ω) ∂P))
    rw [zero_add, zero_add] at hsum
    refine hsum.congr fun N ↦ ?_
    rw [← integral_add (hi1 N) (hi2 N), ← integral_add (Integrable.fun_add (hi1 N) (hi2 N)) hi3]
    exact integral_congr_ae (ae_of_all P fun _ ↦ by ring)
  have hden : Tendsto (fun N : ℕ ↦ ∫ ω, |YN N ω| ∂P) atTop (𝓝 (∫ ω, |Y ω| ∂P)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun N ↦ ?_) hYL1)
    rw [← integral_sub (hYN_int N).abs hY_int.abs]
    exact (norm_integral_le_integral_norm _).trans (integral_mono
      ((hYN_int N).abs.sub hY_int.abs).norm ((hYN_int N).sub hY_int).abs fun _ ↦ by
        dsimp only [Pi.sub_apply]; rw [Real.norm_eq_abs]; exact abs_abs_sub_abs_le_abs_sub _ _)
  simp_rw [covariation_def]; exact (hnum.mul hscale).div hden hY_abs_pos.ne'

private lemma summable_general_crossCovariation_term {α : ℝ} (hα : 1 < α)
    {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    (hΓ : IsSymmetricSpectralMeasure Γ) {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ}
    (habs : IsAbsSummableTransition Θ) (s t : ℤ) (r l : Fin m) (d₁ d₂ : ℕ) :
    Summable (fun j : ℕ ↦ ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      signedPower (∑ c : Fin m, (parTransition Θ t (d₁ + j)) l c * u.1 c) (α - 1) *
        (∑ c : Fin m, (parTransition Θ s (d₂ + j)) r c * u.1 c) ∂Γ) := by
  let _ := hΓ.isFiniteMeasure
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  let A : ℕ → ℝ := fun j ↦ ∑ c : Fin m, |(parTransition Θ t (d₁ + j)) l c|
  let B : ℕ → ℝ := fun j ↦ ∑ c : Fin m, |(parTransition Θ s (d₂ + j)) r c|
  have hA_nn : ∀ j, 0 ≤ A j := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hB_nn : ∀ j, 0 ≤ B j := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hA_sum : Summable A :=
    (summable_sum fun c _ ↦ habs t l c).comp_injective (fun _ _ h ↦ by omega)
  have hB_sum : Summable B :=
    (summable_sum fun c _ ↦ habs s r c).comp_injective (fun _ _ h ↦ by omega)
  refine Summable.congr (f := fun j ↦ ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      signedPower ⟪parRowVec (parTransition Θ t (d₁ + j)) l, u.1⟫ (α - 1) *
        ⟪parRowVec (parTransition Θ s (d₂ + j)) r, u.1⟫ ∂Γ) ?_ (fun j ↦
    integral_congr_ae (ae_of_all Γ fun u ↦ by
      simp only [inner_parRowVec_left, applyMatrix_apply]))
  refine Summable.of_norm_bounded
    (hB_sum.mul_left (Γ.real Set.univ * (∑' k : ℕ, A k) ^ (α - 1))) fun j ↦ ?_
  let v := parRowVec (parTransition Θ t (d₁ + j)) l
  let w := parRowVec (parTransition Θ s (d₂ + j)) r
  have hmeas : AEStronglyMeasurable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦
      signedPower ⟪v, u.1⟫ (α - 1) * ⟪w, u.1⟫) Γ := (((measurable_signedPower (α - 1)).comp
    (continuous_const.inner continuous_subtype_val).measurable).mul
    (continuous_const.inner continuous_subtype_val).measurable).aestronglyMeasurable
  have hpt : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      ‖signedPower ⟪v, u.1⟫ (α - 1) * ⟪w, u.1⟫‖ ≤ (A j) ^ (α - 1) * B j := fun u ↦ by
    have hs1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    rw [Real.norm_eq_abs, abs_mul, abs_signedPower_of_pos hα1]
    exact mul_le_mul (Real.rpow_le_rpow (abs_nonneg _)
        ((by simpa [hs1] using abs_real_inner_le_norm v u.1 : |⟪v, u.1⟫| ≤ ‖v‖).trans
          (norm_parRowVec_le_sum_abs _ _)) hα1.le)
      ((by simpa [hs1] using abs_real_inner_le_norm w u.1 : |⟪w, u.1⟫| ≤ ‖w‖).trans
        (norm_parRowVec_le_sum_abs _ _)) (abs_nonneg _) (Real.rpow_nonneg (hA_nn j) _)
  have hint : Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦
      signedPower ⟪v, u.1⟫ (α - 1) * ⟪w, u.1⟫) Γ :=
    (integrable_const ((A j) ^ (α - 1) * B j)).mono' hmeas (ae_of_all Γ hpt)
  calc
    ‖∫ u, signedPower ⟪v, u.1⟫ (α - 1) * ⟪w, u.1⟫ ∂Γ‖
        ≤ Γ.real Set.univ * ((A j) ^ (α - 1) * B j) := (norm_integral_le_integral_norm _).trans
          ((integral_mono hint.norm (integrable_const _) hpt).trans_eq (by simp [Measure.real]))
    _ ≤ (Γ.real Set.univ * (∑' k : ℕ, A k) ^ (α - 1)) * B j := by
          rw [mul_assoc]; refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (hB_nn j))
            measureReal_nonneg
          exact Real.rpow_le_rpow (hA_nn j) (hA_sum.le_tsum j (fun k _ ↦ hA_nn k)) hα1.le

private lemma coord_par1CausalSolution_properties (P : Measure Ω)
    {α : ℝ} {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)} (hZ : IsMultivariatePARNoise P α Γ Z) (hα : 1 < α)
    {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ} (habs : IsAbsSummableTransition Θ)
    (t : ℤ) (l : Fin m) (shift : ℕ) :
    Integrable (fun ω ↦ par1CausalSolution Θ Z t ω l) P ∧
      (∀ N : ℕ, Integrable (fun ω ↦ ∑ j ∈ Finset.range (shift + N),
        ⟪parRowVec (parTransition Θ t j) l, Z (t - (j : ℤ)) ω⟫) P) ∧
      Tendsto (fun N : ℕ ↦ ∫ ω, |(∑ j ∈ Finset.range (shift + N),
        ⟪parRowVec (parTransition Θ t j) l, Z (t - (j : ℤ)) ω⟫) -
          par1CausalSolution Θ Z t ω l| ∂P) atTop (𝓝 0) ∧
      (∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range (shift + N),
        ⟪parRowVec (parTransition Θ t j) l, Z (t - (j : ℤ)) ω⟫) atTop
          (𝓝 (par1CausalSolution Θ Z t ω l))) := by
  let Y : Ω → ℝ := fun ω ↦ par1CausalSolution Θ Z t ω l
  let YN : ℕ → Ω → ℝ := fun N ω ↦ ∑ j ∈ Finset.range (shift + N),
    ⟪parRowVec (parTransition Θ t j) l, Z (t - (j : ℤ)) ω⟫
  let VN : ℕ → Ω → EuclideanSpace ℝ (Fin m) := fun N ω ↦
    ∑ j ∈ Finset.range (shift + N), applyMatrix (parTransition Θ t j) (Z (t - (j : ℤ)) ω)
  have hY_int : Integrable Y P := (integrable_par1CausalSolution_norm P hZ hα habs t).mono'
    (aemeasurable_par1CausalSolution_coord P hZ hα habs t l).aestronglyMeasurable
    (ae_of_all P fun ω ↦ by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (par1CausalSolution Θ Z t ω) l)
  have hYN_int : ∀ N : ℕ, Integrable (YN N) P := fun N ↦
    integrable_finsetSum (Finset.range (shift + N)) fun j _ ↦
      (hZ.isMultivariateSAS (t - (j : ℤ))).integrable_inner hα (parRowVec (parTransition Θ t j) l)
  have hshift : Tendsto (fun N : ℕ ↦ shift + N) atTop atTop :=
    Tendsto.congr (fun n ↦ Nat.add_comm n shift) (tendsto_add_atTop_nat shift)
  have hYL1 : Tendsto (fun N : ℕ ↦ ∫ ω, |YN N ω - Y ω| ∂P) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun N ↦ ?_)
      ((tendsto_L1_par1CausalSolution_partialSum P hZ hα habs t).comp hshift)
    refine integral_mono ((hYN_int N).sub hY_int).abs
      ((integrable_par1CausalSolution_partialSum P hZ hα Θ t (shift + N)).sub
        (integrable_par1CausalSolution P hZ hα habs t)).norm fun ω ↦ ?_
    have hcoord : YN N ω = VN N ω l := by simp [YN, VN, Finset.sum_apply]
    dsimp only [Pi.sub_apply]
    simpa only [Y, hcoord, PiLp.sub_apply, Real.norm_eq_abs] using
      PiLp.norm_apply_le (VN N ω - par1CausalSolution Θ Z t ω) l
  refine ⟨hY_int, hYN_int, hYL1, ?_⟩
  filter_upwards [ae_summable_par1CausalSolution P hZ hα habs t] with ω hω
  exact ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) l).continuousAt.tendsto.comp
    ((hω.of_norm.hasSum.tendsto_sum_nat).comp hshift)).congr fun N ↦ by simp [Finset.sum_apply]

private lemma covariation_par1CausalSolution_coord_aligned {T : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] {α : ℝ}
    {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)} (hZ : IsMultivariatePARNoise P α Γ Z) (hα : 1 < α)
    {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ} (hΘ : IsPeriodicFn T Θ)
    (habs : IsAbsSummableTransition Θ) {s t : ℤ} {d₁ d₂ : ℕ} (hzero : d₁ = 0 ∨ d₂ = 0)
    (halign : s - (d₁ : ℤ) = t - (d₂ : ℤ)) (r l : Fin m)
    (hpos : 0 < par1CoordScalePow α Γ Θ t l) :
    covariation P (fun ω ↦ par1CausalSolution Θ Z s ω r)
      (fun ω ↦ par1CausalSolution Θ Z t ω l) =
      ∑' j : ℕ, ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
        signedPower (∑ c : Fin m, (parTransition Θ t (d₂ + j)) l c * u.1 c) (α - 1) *
          (∑ c : Fin m, (parTransition Θ s (d₁ + j)) r c * u.1 c) ∂Γ := by
  obtain ⟨hX_int, hXN_int, hXL1, _⟩ := coord_par1CausalSolution_properties P hZ hα habs s r d₁
  obtain ⟨hY_int, hYN_int, hYL1, hYae⟩ := coord_par1CausalSolution_properties P hZ hα habs t l d₂
  have hY_ne : ∀ᵐ ω ∂P, par1CausalSolution Θ Z t ω l ≠ 0 := by
    rw [ae_iff]; simp only [ne_eq, Decidable.not_not]
    exact prob_par1CausalSolution_coord_eq_zero P hZ hα hΘ habs t l hpos
  have hY_abs_pos : 0 < ∫ ω, |par1CausalSolution Θ Z t ω l| ∂P := by
    rcases (integral_nonneg (μ := P) fun ω ↦ abs_nonneg
        (par1CausalSolution Θ Z t ω l)).eq_or_lt with h0 | hgt
    · exfalso
      have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hY_int.abs).mp h0.symm
      have hfalse : ∀ᵐ ω ∂P, False := by
        filter_upwards [hae0, hY_ne] with ω h1 h2; exact h2 (abs_eq_zero.mp h1)
      exact absurd (ae_iff.mp hfalse) (by simp)
    · exact hgt
  have hscale : Tendsto (fun N : ℕ ↦ stableScalePow P (fun ω ↦ ∑ j ∈ Finset.range (d₂ + N),
        ⟪parRowVec (parTransition Θ t j) l, Z (t - (j : ℤ)) ω⟫)) atTop
      (𝓝 (stableScalePow P (fun ω ↦ par1CausalSolution Θ Z t ω l))) := by
    rw [stableScalePow_par1CausalSolution_coord P hZ hα hΘ habs t l, par1CoordScalePow_def]
    refine (((summable_spectralScaleExponent_parRowVec hα.le
      hZ.isSymmetricSpectralMeasure habs t l).hasSum.tendsto_sum_nat).comp
      (Tendsto.congr (fun n ↦ Nat.add_comm n d₂) (tendsto_add_atTop_nat d₂))).congr fun N ↦ ?_
    rw [Function.comp_apply, stableScalePow_def,
      charFun_par1CausalSolution_partialSum_coord P hZ Θ t l (d₂ + N) 1,
      abs_one, Real.one_rpow, one_mul, Complex.ofReal_re, Real.log_exp, neg_neg]
  refine tendsto_nhds_unique (tendsto_covariation_of_L1_ae hX_int hY_int hXN_int hYN_int hXL1
    hYL1 hYae hY_ne hY_abs_pos hscale) ((summable_general_crossCovariation_term hα
      hZ.isSymmetricSpectralMeasure habs s t r l d₂ d₁).hasSum.tendsto_sum_nat.congr fun N ↦ ?_)
  let m₀ : ℤ := max s t
  let M : ℕ := d₁ + d₂
  have hm₀ : m₀ - (d₂ : ℤ) = s ∧ m₀ - (d₁ : ℤ) = t := by
    rcases hzero with rfl | rfl <;> simp only [m₀, Nat.cast_zero, sub_zero] at halign ⊢ <;> omega
  let F : Finset ℤ := (Finset.range (M + N)).image (fun i : ℕ ↦ m₀ - (i : ℤ))
  let a : ℤ → EuclideanSpace ℝ (Fin m) := fun k ↦
    if k ≤ s then parRowVec (parTransition Θ s (s - k).toNat) r else 0
  let b : ℤ → EuclideanSpace ℝ (Fin m) := fun k ↦
    if k ≤ t then parRowVec (parTransition Θ t (t - k).toNat) l else 0
  have hinj : ∀ i ∈ Finset.range (M + N), ∀ j ∈ Finset.range (M + N),
      (fun n : ℕ ↦ m₀ - (n : ℤ)) i = (fun n : ℕ ↦ m₀ - (n : ℤ)) j → i = j :=
    fun i _ j _ hij ↦ Nat.cast_inj.mp (show (i : ℤ) = (j : ℤ) by dsimp only at hij; linarith)
  have hsum_shift : ∀ (u : ℤ) (w : Fin m) (du dv : ℕ), M = du + dv → m₀ - (dv : ℤ) = u →
      (fun ω ↦ ∑ j ∈ Finset.range (du + N),
        ⟪parRowVec (parTransition Θ u j) w, Z (u - (j : ℤ)) ω⟫) =
      fun ω ↦ ∑ k ∈ F,
        ⟪if k ≤ u then parRowVec (parTransition Θ u (u - k).toNat) w else 0, Z k ω⟫ := by
    intro u w du dv hM_eq hmu; ext ω; dsimp only [F]
    rw [Finset.sum_image hinj, show M + N = dv + (du + N) by rw [hM_eq]; omega]
    conv_rhs =>
      rw [Finset.sum_range_add, Finset.sum_eq_zero (fun i hi ↦ by
        have := Finset.mem_range.mp hi; simp [show ¬ (m₀ - (i : ℤ) ≤ u) by omega]), zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have htime : m₀ - ((dv + j : ℕ) : ℤ) = u - (j : ℤ) := by push_cast; omega
    rw [htime, ite_eq_left_iff.mpr (fun h ↦ absurd (show u - (j : ℤ) ≤ u by omega) h),
      show (u - (u - (j : ℤ))).toNat = j by
        rw [show u - (u - (j : ℤ)) = (j : ℤ) by ring, Int.toNat_natCast]]
  rw [hsum_shift s r d₁ d₂ rfl hm₀.1, hsum_shift t l d₂ d₁ (Nat.add_comm d₁ d₂) hm₀.2,
    covariation_finset_sum_inner P hZ hα F a b]
  dsimp only [F]
  conv_rhs =>
    rw [Finset.sum_image hinj, Finset.sum_range_add, Finset.sum_eq_zero (fun i hi ↦ by
      have := Finset.mem_range.mp hi
      rcases hzero with h1 | h2
      · simp [a, show ¬ (m₀ - (i : ℤ) ≤ s) by omega, spectralCovariation_zero_left]
      · simp [b, show ¬ (m₀ - (i : ℤ) ≤ t) by omega, spectralCovariation_zero_right]), zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hts : m₀ - ((M + j : ℕ) : ℤ) = s - ((d₁ + j : ℕ) : ℤ) := by omega
  have htt : m₀ - ((M + j : ℕ) : ℤ) = t - ((d₂ + j : ℕ) : ℤ) := by omega
  dsimp only [a, b]
  rw [hts, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : s - _ ≤ s) h),
    show (s - (s - ((d₁ + j : ℕ) : ℤ))).toNat = d₁ + j by
      rw [show s - (s - ((d₁ + j : ℕ) : ℤ)) = ((d₁ + j : ℕ) : ℤ) by ring, Int.toNat_natCast],
    ← hts, htt, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : t - _ ≤ t) h),
    show (t - (t - ((d₂ + j : ℕ) : ℤ))).toNat = d₂ + j by
      rw [show t - (t - ((d₂ + j : ℕ) : ℤ)) = ((d₂ + j : ℕ) : ℤ) by ring, Int.toNat_natCast],
    spectralCovariation_def]
  exact integral_congr_ae (ae_of_all Γ fun u ↦ by
    simp only [inner_parRowVec_left, applyMatrix_apply]; ring)

/-- **Lemma 1, part (a)** (`\label{covariation_general}`, Eq. `(\ref{CV1})`): for $s \ge t$ with
$d = (s - t).\mathrm{toNat}$, the cross-covariation of $X_r(s)$ and $X_l(t)$ expands as
$\sum_{j=0}^{\infty} \int_{S_m} \langle g_{l\cdot}(t, t-j+1), u \rangle^{\langle \alpha - 1 \rangle}
\langle g_{r\cdot}(s, t-j+1), u \rangle \, \Gamma(du)$. -/
theorem covariation_par1CausalSolution_coord_ge {T : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    {α : ℝ} {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)} (hZ : IsMultivariatePARNoise P α Γ Z) (hα : 1 < α)
    {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ} (hΘ : IsPeriodicFn T Θ) (habs : IsAbsSummableTransition Θ)
    {s t : ℤ} (hst : t ≤ s) (r l : Fin m) (hpos : 0 < par1CoordScalePow α Γ Θ t l) :
    covariation P (fun ω ↦ par1CausalSolution Θ Z s ω r)
      (fun ω ↦ par1CausalSolution Θ Z t ω l) =
      ∑' j : ℕ, ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
        signedPower (∑ c : Fin m, (parTransition Θ t j) l c * u.1 c) (α - 1) *
          (∑ c : Fin m, (parTransition Θ s ((s - t).toNat + j)) r c * u.1 c) ∂Γ := by
  have hd : ((s - t).toNat : ℤ) = s - t := Int.toNat_of_nonneg (sub_nonneg.mpr hst)
  simpa only [zero_add] using covariation_par1CausalSolution_coord_aligned P hZ hα hΘ habs
    (Or.inr rfl) (by simp [hd]) r l hpos

/-- **Lemma 1, part (b)** (`\label{covariation_general}`, Eq. `(285)`): for $s \le t$ with
$d = (t - s).\mathrm{toNat}$, the cross-covariation of $X_r(s)$ and $X_l(t)$ expands as
$\sum_{j=0}^{\infty} \int_{S_m} \langle g_{l\cdot}(t, s-j+1), u \rangle^{\langle \alpha - 1 \rangle}
\langle g_{r\cdot}(s, s-j+1), u \rangle \, \Gamma(du)$. -/
theorem covariation_par1CausalSolution_coord_le {T : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    {α : ℝ} {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)} (hZ : IsMultivariatePARNoise P α Γ Z) (hα : 1 < α)
    {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ} (hΘ : IsPeriodicFn T Θ) (habs : IsAbsSummableTransition Θ)
    {s t : ℤ} (hst : s ≤ t) (r l : Fin m) (hpos : 0 < par1CoordScalePow α Γ Θ t l) :
    covariation P (fun ω ↦ par1CausalSolution Θ Z s ω r)
      (fun ω ↦ par1CausalSolution Θ Z t ω l) =
      ∑' j : ℕ, ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
        signedPower (∑ c : Fin m, (parTransition Θ t ((t - s).toNat + j)) l c * u.1 c) (α - 1) *
          (∑ c : Fin m, (parTransition Θ s j) r c * u.1 c) ∂Γ := by
  have hd : ((t - s).toNat : ℤ) = t - s := Int.toNat_of_nonneg (sub_nonneg.mpr hst)
  simpa only [zero_add] using covariation_par1CausalSolution_coord_aligned P hZ hα hΘ habs
    (Or.inl rfl) (by simp [hd]) r l hpos

/-- Simultaneous $T$-period shift invariance of cross-covariation for the causal `PAR(1)`
solution: shifting both `s` and `t` by `+ T` leaves the cross-covariation unchanged. -/
theorem covariation_par1CausalSolution_coord_add_period {T : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] {α : ℝ}
    {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)} (hZ : IsMultivariatePARNoise P α Γ Z) (hα : 1 < α)
    {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ} (hΘ : IsPeriodicFn T Θ) (habs : IsAbsSummableTransition Θ)
    (s t : ℤ) (r l : Fin m) :
    covariation P (fun ω ↦ par1CausalSolution Θ Z (s + (T : ℤ)) ω r)
      (fun ω ↦ par1CausalSolution Θ Z (t + (T : ℤ)) ω l) =
    covariation P (fun ω ↦ par1CausalSolution Θ Z s ω r)
      (fun ω ↦ par1CausalSolution Θ Z t ω l) := by
  rcases (par1CoordScalePow_nonneg α Γ Θ t l).eq_or_lt with h0 | hpos
  · rw [covariation_def, covariation_def,
      stableScalePow_par1CausalSolution_coord P hZ hα hΘ habs (t + (T : ℤ)) l,
      stableScalePow_par1CausalSolution_coord P hZ hα hΘ habs t l,
      par1CoordScalePow_add_period α Γ hΘ t l, ← h0]; simp
  · have hposT : 0 < par1CoordScalePow α Γ Θ (t + (T : ℤ)) l := by
      rwa [par1CoordScalePow_add_period α Γ hΘ t l]
    have hper : ∀ (u : ℤ) (k : ℕ), parTransition Θ (u + (T : ℤ)) k = parTransition Θ u k :=
      fun u k ↦ by simpa only [one_mul] using parTransition_add_int_mul hΘ u 1 k
    rcases le_total t s with hst | hts
    · rw [covariation_par1CausalSolution_coord_ge P hZ hα hΘ habs (by omega) r l hposT,
        covariation_par1CausalSolution_coord_ge P hZ hα hΘ habs hst r l hpos]
      refine tsum_congr fun j ↦ ?_
      rw [show (s + (T : ℤ) - (t + (T : ℤ))).toNat = (s - t).toNat by congr 1; ring]
      simp only [hper]
    · rw [covariation_par1CausalSolution_coord_le P hZ hα hΘ habs (by omega) r l hposT,
        covariation_par1CausalSolution_coord_le P hZ hα hΘ habs hts r l hpos]
      refine tsum_congr fun j ↦ ?_
      rw [show (t + (T : ℤ) - (s + (T : ℤ))).toNat = (t - s).toNat by congr 1; ring]
      simp only [hper]

end GeneralCrossCovariation

/-! ### 4. Diagonal Simplification and Periodicity (Lemma 2) -/

section DiagonalCrossCovariation

variable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}

private def periodBlockEquiv {T : ℕ} (hT : 0 < T) : Fin T × ℕ ≃ ℕ where
  toFun p := p.2 * T + p.1.1
  invFun n := (⟨n % T, Nat.mod_lt n hT⟩, n / T)
  left_inv p := by
    ext
    · simp only [Nat.mul_add_mod_of_lt p.1.2]
    · dsimp only; rw [Nat.mul_comm p.2 T, Nat.mul_add_div hT, Nat.div_eq_of_lt p.1.2, add_zero]
  right_inv n := Nat.div_add_mod' n T

private lemma tsum_diagonal_signedPower_mul {T : ℕ} {α : ℝ} (hα : 1 < α)
    {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ} (hΘ : IsPeriodicFn T Θ)
    (hdiag : ∀ s : ℤ, ∀ r l : Fin m, r ≠ l → Θ s r l = 0)
    (hP : ∀ r : Fin m, |diagPeriodProd Θ T r| < 1) (t₀ : ℤ) (r l : Fin m) :
    (∑' j : ℕ, signedPower ((parTransition Θ t₀ j) l l) (α - 1) * (parTransition Θ t₀ j) r r) =
      (1 - signedPower (diagPeriodProd Θ T l) (α - 1) * diagPeriodProd Θ T r)⁻¹ *
        ∑ k ∈ Finset.range T,
          signedPower ((parTransition Θ t₀ k) l l) (α - 1) * (parTransition Θ t₀ k) r r := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  let q : ℝ := signedPower (diagPeriodProd Θ T l) (α - 1) * diagPeriodProd Θ T r
  have hq_norm : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_mul, abs_signedPower_of_pos hα1]
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_one (abs_nonneg _) (hP l).le hα1.le)
      (abs_nonneg _)).trans_lt (by simpa using hP r)
  have hgeom : Summable (fun N : ℕ ↦ q ^ N) := summable_geometric_of_norm_lt_one hq_norm
  rw [← (periodBlockEquiv hΘ.pos).tsum_eq]
  let c : Fin T → ℝ := fun k ↦
    signedPower ((parTransition Θ t₀ k.1) l l) (α - 1) * (parTransition Θ t₀ k.1) r r
  have hfactor : ∀ p : Fin T × ℕ,
      signedPower ((parTransition Θ t₀ (periodBlockEquiv hΘ.pos p)) l l) (α - 1) *
        (parTransition Θ t₀ (periodBlockEquiv hΘ.pos p)) r r = q ^ p.2 * c p.1 := fun p ↦ by
    dsimp only [periodBlockEquiv, Equiv.coe_fn_mk, c]
    rw [parTransition_diagonal_period hΘ hdiag t₀ p.2 p.1.1 l,
      parTransition_diagonal_period hΘ hdiag t₀ p.2 p.1.1 r, signedPower_mul, signedPower_pow]
    dsimp only [q]; rw [mul_pow]; ring
  simp_rw [hfactor]
  have hsum_norm : Summable (fun p : Fin T × ℕ ↦ ‖q ^ p.2 * c p.1‖) :=
    (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
      ⟨fun k ↦ (hgeom.norm.mul_right ‖c k‖).congr fun N ↦ (norm_mul (q ^ N) (c k)).symm,
        Summable.of_finite⟩
  rw [hsum_norm.of_norm.tsum_prod' (fun k ↦ hgeom.mul_right (c k)), tsum_fintype]
  simp_rw [tsum_mul_right, tsum_geometric_of_norm_lt_one hq_norm, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ signedPower ((parTransition Θ t₀ k) l l) (α - 1) * (parTransition Θ t₀ k) r r) T]

private lemma integral_sphere_diagonal_pair {α : ℝ}
    {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ} (hdiag : ∀ s : ℤ, ∀ r l : Fin m, r ≠ l → Θ s r l = 0)
    (t₁ t₂ : ℤ) (k₁ k₂ : ℕ) (r l : Fin m) :
    (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      signedPower (∑ c : Fin m, (parTransition Θ t₁ k₁) l c * u.1 c) (α - 1) *
        (∑ c : Fin m, (parTransition Θ t₂ k₂) r c * u.1 c) ∂Γ) =
      (signedPower ((parTransition Θ t₁ k₁) l l) (α - 1) * (parTransition Θ t₂ k₂) r r) *
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
          signedPower (u.1 l) (α - 1) * u.1 r ∂Γ := by
  have hs : ∀ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) (t₀ : ℤ) (k : ℕ) (i : Fin m),
      ∑ c : Fin m, (parTransition Θ t₀ k) i c * u.1 c = (parTransition Θ t₀ k) i i * u.1 i :=
    fun u t₀ k i ↦ Finset.sum_eq_single i
      (fun c _ hci ↦ by rw [parTransition_diagonal_ne hdiag t₀ k hci.symm, zero_mul])
      (fun hi ↦ False.elim (hi (Finset.mem_univ i)))
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all Γ fun u ↦ by simp only [hs, signedPower_mul]; ring)

private lemma parTransition_diagonal_add_entry {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ}
    (hdiag : ∀ s : ℤ, ∀ r l : Fin m, r ≠ l → Θ s r l = 0) (t : ℤ) (a b : ℕ) (i : Fin m) :
    (parTransition Θ t (a + b)) i i =
      (parTransition Θ t a) i i * (parTransition Θ (t - (a : ℤ)) b) i i := by
  rw [parTransition_add, Matrix.mul_apply, Finset.sum_eq_single i]
  · intro c _ hci; rw [parTransition_diagonal_ne hdiag t a hci.symm, zero_mul]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- **Lemma 2, part (a)** (`\label{lemma3}`, Eq. `(\ref{CV_1})`): when every coefficient matrix
$\Theta(s)$ is diagonal and $|P_r| < 1$ for all $r$, the cross-covariation for $s \ge t$ with
$d = (s - t).\mathrm{toNat}$ simplifies to
$\frac{g_{rr}(s, t+1) \int_{S_m} u_l^{\langle \alpha - 1 \rangle} u_r \, \Gamma(du)}
{1 - P_l^{\langle \alpha - 1 \rangle} P_r}
\sum_{k=0}^{T-1} g_{ll}(t, t-k+1)^{\langle \alpha - 1 \rangle} g_{rr}(t, t-k+1)$. -/
theorem covariation_par1CausalSolution_diagonal_ge {T : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    {α : ℝ} {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)} (hZ : IsMultivariatePARNoise P α Γ Z) (hα : 1 < α)
    {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ} (hΘ : IsPeriodicFn T Θ)
    (hdiag : ∀ s : ℤ, ∀ r l : Fin m, r ≠ l → Θ s r l = 0)
    (hP : ∀ r : Fin m, |diagPeriodProd Θ T r| < 1) {s t : ℤ} (hst : t ≤ s) (r l : Fin m)
    (hpos : 0 < par1CoordScalePow α Γ Θ t l) :
    covariation P (fun ω ↦ par1CausalSolution Θ Z s ω r)
      (fun ω ↦ par1CausalSolution Θ Z t ω l) =
      ((parTransition Θ s (s - t).toNat) r r *
        (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
          signedPower (u.1 l) (α - 1) * u.1 r ∂Γ) /
        (1 - signedPower (diagPeriodProd Θ T l) (α - 1) * diagPeriodProd Θ T r)) *
        ∑ k ∈ Finset.range T,
          signedPower ((parTransition Θ t k) l l) (α - 1) * (parTransition Θ t k) r r := by
  let d : ℕ := (s - t).toNat
  have hd_eq : (d : ℤ) = s - t := Int.toNat_of_nonneg (sub_nonneg.mpr hst)
  have hterm : ∀ j : ℕ, (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
        signedPower (∑ c : Fin m, (parTransition Θ t j) l c * u.1 c) (α - 1) *
          (∑ c : Fin m, (parTransition Θ s (d + j)) r c * u.1 c) ∂Γ) =
      ((parTransition Θ s d) r r * ∫ u, signedPower (u.1 l) (α - 1) * u.1 r ∂Γ) *
        (signedPower ((parTransition Θ t j) l l) (α - 1) * (parTransition Θ t j) r r) := fun j ↦ by
    rw [integral_sphere_diagonal_pair hdiag t s j (d + j) r l,
      parTransition_diagonal_add_entry hdiag s d j r, show s - (d : ℤ) = t by omega]; ring
  rw [covariation_par1CausalSolution_coord_ge P hZ hα hΘ
    ((isAbsSummableTransition_diagonal_iff hΘ hdiag).mpr hP) hst r l hpos,
    tsum_congr hterm, tsum_mul_left, tsum_diagonal_signedPower_mul hα hΘ hdiag hP t r l,
    div_eq_mul_inv]; ring

/-- **Lemma 2, part (b)** (`\label{lemma3}`, Eq. `(313)`): when every coefficient matrix
$\Theta(s)$ is diagonal and $|P_r| < 1$ for all $r$, the cross-covariation for $s \le t$ with
$d = (t - s).\mathrm{toNat}$ simplifies to
$\frac{g_{ll}(t, s+1)^{\langle \alpha - 1 \rangle}
\int_{S_m} u_l^{\langle \alpha - 1 \rangle} u_r \, \Gamma(du)}
{1 - P_l^{\langle \alpha - 1 \rangle} P_r}
\sum_{k=0}^{T-1} g_{ll}(s, s-k+1)^{\langle \alpha - 1 \rangle} g_{rr}(s, s-k+1)$. -/
theorem covariation_par1CausalSolution_diagonal_le {T : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    {α : ℝ} {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)} (hZ : IsMultivariatePARNoise P α Γ Z) (hα : 1 < α)
    {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ} (hΘ : IsPeriodicFn T Θ)
    (hdiag : ∀ s : ℤ, ∀ r l : Fin m, r ≠ l → Θ s r l = 0)
    (hP : ∀ r : Fin m, |diagPeriodProd Θ T r| < 1) {s t : ℤ} (hst : s ≤ t) (r l : Fin m)
    (hpos : 0 < par1CoordScalePow α Γ Θ t l) :
    covariation P (fun ω ↦ par1CausalSolution Θ Z s ω r)
      (fun ω ↦ par1CausalSolution Θ Z t ω l) =
      (signedPower ((parTransition Θ t (t - s).toNat) l l) (α - 1) *
        (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
          signedPower (u.1 l) (α - 1) * u.1 r ∂Γ) /
        (1 - signedPower (diagPeriodProd Θ T l) (α - 1) * diagPeriodProd Θ T r)) *
        ∑ k ∈ Finset.range T,
          signedPower ((parTransition Θ s k) l l) (α - 1) * (parTransition Θ s k) r r := by
  let d : ℕ := (t - s).toNat
  have hd_eq : (d : ℤ) = t - s := Int.toNat_of_nonneg (sub_nonneg.mpr hst)
  have hterm : ∀ j : ℕ, (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
        signedPower (∑ c : Fin m, (parTransition Θ t (d + j)) l c * u.1 c) (α - 1) *
          (∑ c : Fin m, (parTransition Θ s j) r c * u.1 c) ∂Γ) =
      (signedPower ((parTransition Θ t d) l l) (α - 1) *
        ∫ u, signedPower (u.1 l) (α - 1) * u.1 r ∂Γ) *
        (signedPower ((parTransition Θ s j) l l) (α - 1) * (parTransition Θ s j) r r) := fun j ↦ by
    rw [integral_sphere_diagonal_pair hdiag t s (d + j) j r l,
      parTransition_diagonal_add_entry hdiag t d j l, show t - (d : ℤ) = s by omega,
      signedPower_mul]; ring
  rw [covariation_par1CausalSolution_coord_le P hZ hα hΘ
    ((isAbsSummableTransition_diagonal_iff hΘ hdiag).mpr hP) hst r l hpos,
    tsum_congr hterm, tsum_mul_left, tsum_diagonal_signedPower_mul hα hΘ hdiag hP s r l,
    div_eq_mul_inv]; ring

/-- **Periodicity remark (Section 3, line 321)**: in the diagonal $T$-periodic regime, the
cross-covariation $\mathrm{CV}(X_r(s), X_l(t))$ is $T$-periodic in $s$ for any fixed lag $s - t$,
i.e., invariant under $(s, t) \mapsto (s + T, t + T)$. -/
theorem covariation_par1CausalSolution_diagonal_add_period {T : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] {α : ℝ}
    {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin m)} (hZ : IsMultivariatePARNoise P α Γ Z) (hα : 1 < α)
    {Θ : ℤ → Matrix (Fin m) (Fin m) ℝ} (hΘ : IsPeriodicFn T Θ)
    (hdiag : ∀ s : ℤ, ∀ r l : Fin m, r ≠ l → Θ s r l = 0)
    (hP : ∀ r : Fin m, |diagPeriodProd Θ T r| < 1) (s t : ℤ) (r l : Fin m) :
    covariation P (fun ω ↦ par1CausalSolution Θ Z (s + (T : ℤ)) ω r)
      (fun ω ↦ par1CausalSolution Θ Z (t + (T : ℤ)) ω l) =
    covariation P (fun ω ↦ par1CausalSolution Θ Z s ω r)
      (fun ω ↦ par1CausalSolution Θ Z t ω l) :=
  covariation_par1CausalSolution_coord_add_period P hZ hα hΘ
    ((isAbsSummableTransition_diagonal_iff hΘ hdiag).mpr hP) s t r l

end DiagonalCrossCovariation
end Papers.arxiv_2308_11293
