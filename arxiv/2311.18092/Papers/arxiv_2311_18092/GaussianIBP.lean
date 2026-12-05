module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Fully lifted
   interpolating comparisons of bilinearly indexed random processes", arXiv:2311.18092,
   https://arxiv.org/abs/2311.18092. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18092.GibbsContinuity
public import Papers.arxiv_2311_18092.ParametricDeriv

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

/-!
# Coordinatewise Gaussian Integration by Parts and Master Leibniz-Cascade Derivatives

Coordinatewise Gaussian integration by parts on `fullGaussianMeasure` along coupling-matrix entries
and auxiliary lifting-level components, together with Leibniz differentiation and replica-measure
integration of the cascade-weighted Boltzmann factor from `arXiv:2311.18092v1` (`nflgscompxy.tex`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_18092.integral_full_matrixEntry_mul_eq_deriv`,
  `Papers.arxiv_2311_18092.integral_full_levelFst_mul_eq_deriv`,
  `Papers.arxiv_2311_18092.integral_full_levelU2_mul_eq_deriv`,
  `Papers.arxiv_2311_18092.integral_full_levelH_mul_eq_deriv`: coordinatewise Gaussian
  integration by parts on `fullGaussianMeasure` along coupling-matrix entries and auxiliary level
  components.
- `Papers.arxiv_2311_18092.cascadeBoltzmannDeriv`,
  `Papers.arxiv_2311_18092.hasTailExpBound_cascadePowerProd_boltzmann`,
  `Papers.arxiv_2311_18092.hasTailExpBound_cascadeBoltzmannDeriv`,
  `Papers.arxiv_2311_18092.hasDerivAt_cascadePowerProd_boltzmann_matrix`,
  `Papers.arxiv_2311_18092.integral_cascadeBoltzmannDeriv_cutoff`,
  `Papers.arxiv_2311_18092.integral_cascadeBoltzmannDeriv_matrix`,
  `Papers.arxiv_2311_18092.hasDerivAt_cascadePowerProd_boltzmann_update`,
  `Papers.arxiv_2311_18092.integral_cascadeBoltzmannDeriv_update`: directional derivatives of
  `cascadePowerProd * (C^{(i₁)})^(s - 1) * A^{(i₁, i₂)}` and their replica-Gibbs expectations.

## Source correspondence

- `arXiv:2311.18092v1` (`nflgscompxy.tex`):
  - `\label{sec:scaledcanout}`, `\label{eq:rthlev2genanal11}`–`\label{eq:rthlev2genanal26}`:
    coordinatewise Gaussian integration by parts and Leibniz cascade differentiation.
  - `\label{sec:rthTG}`, `\label{eq:rthlev2genanal30}`–`\label{eq:rthlev2genanal38}`:
    coupling-matrix entrywise Gaussian integration by parts.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_18092

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

local notation "Mat" m:max n:max => Matrix (Fin m) (Fin n) ℝ
local notation "Lev" m:max n:max r:max => Fin (r + 1) → LevelSample m n
local notation "CFn" m:max n:max r:max =>
  Matrix (Fin m) (Fin n) ℝ → (Fin (r + 1) → LevelSample m n) → ℝ

private lemma integral_finset_sum_eq {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  suffices Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ from this.2
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨hint, hi⟩ := ih fun i hi' ↦ hf i (Finset.mem_insert_of_mem hi')
    have ha_int := hf a (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert ha]
    exact ⟨ha_int.add hint, by rw [integral_add ha_int hint, hi]⟩

/-! ### 1. Coordinatewise Gaussian integration by parts on `fullGaussianMeasure` -/

section CoordinateIBP
variable {m n r : ℕ}

private lemma continuous_shift_pair (G₀ ΔG : Mat m n) (U₀ ΔU : Lev m n r) :
    Continuous (fun z : ℝ ↦ (G₀ + z • ΔG, U₀ + z • ΔU)) := by
  refine Continuous.prodMk ?_ ?_
  · refine continuous_pi fun j ↦ continuous_pi fun a ↦ ?_
    have hfn : (fun z : ℝ ↦ (G₀ + z • ΔG) j a) = fun z : ℝ ↦ G₀ j a + z * ΔG j a := by
      ext z; simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hfn]
    fun_prop
  · exact continuous_const.add (continuous_id.smul continuous_const)

private lemma integrable_shift_gaussianReal {F : CFn m n r} (hFB : HasTailExpBound 0 F)
    (G₀ ΔG : Mat m n) (U₀ ΔU : Lev m n r) (v : ℝ≥0) :
    Integrable (fun z : ℝ ↦ F (G₀ + z • ΔG) (U₀ + z • ΔU)) (gaussianReal 0 v) ∧
      Integrable (fun z : ℝ ↦ (z - 0) * F (G₀ + z • ΔG) (U₀ + z • ΔU)) (gaussianReal 0 v) := by
  obtain ⟨hc, K, B, hK, hB, hb⟩ := (hasTailExpBound_def 0 F).mp hFB
  have hcont : Continuous (fun z : ℝ ↦ F (G₀ + z • ΔG) (U₀ + z • ΔU)) :=
    hc.comp (continuous_shift_pair G₀ ΔG U₀ ΔU)
  let L₀ : ℝ := tailL1Norm 0 G₀ U₀
  let LΔ : ℝ := tailL1Norm 0 ΔG ΔU
  have hpt (z : ℝ) :
      |F (G₀ + z • ΔG) (U₀ + z • ΔU)| ≤
        (K * Real.exp (B * L₀)) * Real.exp ((B * LΔ) * |z|) := by
    have hL := tailL1Norm_add_smul_le 0 G₀ ΔG U₀ ΔU z
    exact (hb _ _).trans <| (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hL hB)) hK).trans_eq
      (by dsimp only [L₀, LΔ]; rw [mul_add, Real.exp_add]; ring)
  refine ⟨((integrable_exp_abs_gaussianReal (B * LΔ) v).const_mul (K * Real.exp (B * L₀))).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hpt z), ?_⟩
  refine ((integrable_exp_abs_gaussianReal (B * LΔ + 1) v).const_mul
    (K * Real.exp (B * L₀))).mono'
    (((continuous_id.sub continuous_const).mul hcont).aestronglyMeasurable)
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, sub_zero, abs_mul]
  have hz : |z| ≤ Real.exp |z| := by linarith [Real.add_one_le_exp |z|]
  exact (mul_le_mul hz (hpt z) (abs_nonneg _) (Real.exp_pos _).le).trans_eq
    (by rw [add_mul, one_mul, Real.exp_add]; ring)

private lemma integral_mul_shift_gaussianReal {H D : CFn m n r}
    (hHB : HasTailExpBound 0 H) (hDB : HasTailExpBound 0 D)
    (G₀ ΔG : Mat m n) (U₀ ΔU : Lev m n r)
    (hderiv : ∀ ε₀ : ℝ, HasDerivAt (fun ε : ℝ ↦ H (G₀ + ε • ΔG) (U₀ + ε • ΔU))
      (D (G₀ + ε₀ • ΔG) (U₀ + ε₀ • ΔU)) ε₀)
    (v : ℝ≥0) :
    ∫ z, z * H (G₀ + z • ΔG) (U₀ + z • ΔU) ∂gaussianReal 0 v =
      (v : ℝ) * ∫ z, D (G₀ + z • ΔG) (U₀ + z • ΔU) ∂gaussianReal 0 v := by
  let f : ℝ → ℝ := fun z ↦ H (G₀ + z • ΔG) (U₀ + z • ΔU)
  let f' : ℝ → ℝ := fun z ↦ D (G₀ + z • ΔG) (U₀ + z • ΔU)
  have hder : deriv f = f' := funext fun z ↦ (hderiv z).deriv
  have hxf := (integrable_shift_gaussianReal hHB G₀ ΔG U₀ ΔU v).2
  have hdf : Integrable (deriv f) (gaussianReal 0 v) := by
    rw [hder]; exact (integrable_shift_gaussianReal hDB G₀ ΔG U₀ ΔU v).1
  have hibp := TauCeti.Probability.integral_sub_mul_eq_mul_integral_deriv_gaussianReal 0 v f
    (fun z ↦ (hderiv z).differentiableAt) hxf hdf
  simpa only [sub_zero, hder, f, f'] using hibp

private lemma integrable_matrix_of_tailExpBound {F : CFn m n r} (hFB : HasTailExpBound 0 F)
    (U : Lev m n r) : Integrable (fun G ↦ F G U) (matrixStdGaussian m n) := by
  obtain ⟨hc, K, B, _, _, hb⟩ := (hasTailExpBound_def 0 F).mp hFB
  let C : ℝ := K * Real.exp (B * ∑ c : Fin (r + 1), levelL1Norm (U c))
  refine ((integrable_exp_matrixL1Norm m n B).const_mul C).mono'
    (hc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable (ae_of_all _ fun G ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (hb G U).trans_eq (by dsimp only [C]; rw [tailL1Norm_zero, mul_add, Real.exp_add]; ring)

private lemma integrable_exp_vecL1 (d : ℕ) (v B : ℝ) :
    Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.exp (B * ∑ i : Fin d, |w.ofLp i|))
      (isoVecGaussian d v) := by
  have hmp := measurePreserving_toLp_isoVecGaussian d v
  rw [← hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  have heq : ((fun w : EuclideanSpace ℝ (Fin d) ↦ Real.exp (B * ∑ i : Fin d, |w.ofLp i|)) ∘
      MeasurableEquiv.toLp 2 (Fin d → ℝ)) =
      fun w : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (B * |w i|) := by
    ext w; simp [Finset.mul_sum, Real.exp_sum]
  rw [heq]; exact Integrable.fintype_prod fun _ ↦ integrable_exp_abs_gaussianReal B v.toNNReal

private lemma tailL1Norm_zero_update_le_parts (k₀ : Fin (r + 1)) (G : Mat m n) (U : Lev m n r)
    (u4 : ℝ) (u2 : EuclideanSpace ℝ (Fin m)) (h : EuclideanSpace ℝ (Fin n)) :
    tailL1Norm 0 G (Function.update U k₀ (u4, u2, h)) ≤
      (tailL1Norm 0 G U + |u4|) + (∑ j : Fin m, |u2.ofLp j|) + (∑ a : Fin n, |h.ofLp a|) := by
  rw [tailL1Norm_zero, tailL1Norm_zero]
  have hsum : (∑ c : Fin (r + 1), levelL1Norm (Function.update U k₀ (u4, u2, h) c)) ≤
      (∑ c : Fin (r + 1), levelL1Norm (U c)) + levelL1Norm (u4, u2, h) := by
    have hle : (∑ c : Fin (r + 1), levelL1Norm (Function.update U k₀ (u4, u2, h) c)) ≤
        ∑ c : Fin (r + 1), (levelL1Norm (U c) + if c = k₀ then levelL1Norm (u4, u2, h) else 0) :=
      Finset.sum_le_sum fun c _ ↦ by by_cases hc : c = k₀ <;> simp [hc, levelL1Norm_nonneg]
    simpa [Finset.sum_add_distrib, Fintype.sum_ite_eq'] using hle
  rw [levelL1Norm_def] at hsum; linarith

private lemma integrable_level_vecProd {F : CFn m n r} (hFB : HasTailExpBound 0 F)
    (k₀ : Fin (r + 1)) (v₂ v₃ : ℝ) (G : Mat m n) (U : Lev m n r) (u4 : ℝ) :
    Integrable (fun q' : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
      F G (Function.update U k₀ (u4, q'))) ((isoVecGaussian m v₂).prod (isoVecGaussian n v₃)) := by
  obtain ⟨_, K, B, hK, hB, hb⟩ := (hasTailExpBound_def 0 F).mp hFB
  have hcont : Continuous (fun q' : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
      F G (Function.update U k₀ (u4, q'))) :=
    (hFB.continuous_update G U k₀).comp (continuous_const.prodMk continuous_id)
  let C : ℝ := K * Real.exp (B * (tailL1Norm 0 G U + |u4|))
  refine ((Integrable.mul_prod (integrable_exp_vecL1 m v₂ B)
    (integrable_exp_vecL1 n v₃ B)).const_mul C).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun q' ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (hb G _).trans <| (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (tailL1Norm_zero_update_le_parts k₀ G U u4 q'.1 q'.2) hB))
    hK).trans_eq (by dsimp only [C]; simp only [mul_add, Real.exp_add]; ring)

private lemma integrable_level_u2 {F : CFn m n r} (hFB : HasTailExpBound 0 F)
    (k₀ : Fin (r + 1)) (v₂ : ℝ) (G : Mat m n) (U : Lev m n r) (u4 : ℝ)
    (h : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun u2 : EuclideanSpace ℝ (Fin m) ↦ F G (Function.update U k₀ (u4, u2, h)))
      (isoVecGaussian m v₂) := by
  obtain ⟨_, K, B, hK, hB, hb⟩ := (hasTailExpBound_def 0 F).mp hFB
  have hcont : Continuous (fun u2 : EuclideanSpace ℝ (Fin m) ↦
      F G (Function.update U k₀ (u4, u2, h))) :=
    (hFB.continuous_update G U k₀).comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  let C : ℝ := K * Real.exp (B * (tailL1Norm 0 G U + |u4| + ∑ a : Fin n, |h.ofLp a|))
  refine ((integrable_exp_vecL1 m v₂ B).const_mul C).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun u2 ↦ ?_)
  rw [Real.norm_eq_abs]
  have hle : tailL1Norm 0 G (Function.update U k₀ (u4, u2, h)) ≤
      (tailL1Norm 0 G U + |u4| + ∑ a : Fin n, |h.ofLp a|) + ∑ j : Fin m, |u2.ofLp j| := by
    linarith [tailL1Norm_zero_update_le_parts k₀ G U u4 u2 h]
  exact (hb G _).trans <| (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hle hB)) hK).trans_eq
    (by dsimp only [C]; simp only [mul_add, Real.exp_add]; ring)

private lemma integrable_level_h {F : CFn m n r} (hFB : HasTailExpBound 0 F)
    (k₀ : Fin (r + 1)) (v₃ : ℝ) (G : Mat m n) (U : Lev m n r) (u4 : ℝ)
    (u2 : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun h : EuclideanSpace ℝ (Fin n) ↦ F G (Function.update U k₀ (u4, u2, h)))
      (isoVecGaussian n v₃) := by
  obtain ⟨_, K, B, hK, hB, hb⟩ := (hasTailExpBound_def 0 F).mp hFB
  have hcont : Continuous (fun h : EuclideanSpace ℝ (Fin n) ↦
      F G (Function.update U k₀ (u4, u2, h))) :=
    (hFB.continuous_update G U k₀).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  let C : ℝ := K * Real.exp (B * (tailL1Norm 0 G U + |u4| + ∑ j : Fin m, |u2.ofLp j|))
  refine ((integrable_exp_vecL1 n v₃ B).const_mul C).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun h ↦ ?_)
  rw [Real.norm_eq_abs]
  have hle : tailL1Norm 0 G (Function.update U k₀ (u4, u2, h)) ≤
      (tailL1Norm 0 G U + |u4| + ∑ j : Fin m, |u2.ofLp j|) + ∑ a : Fin n, |h.ofLp a| := by
    linarith [tailL1Norm_zero_update_le_parts k₀ G U u4 u2 h]
  exact (hb G _).trans <| (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hle hB)) hK).trans_eq
    (by dsimp only [C]; simp only [mul_add, Real.exp_add]; ring)

private lemma toLp_update_eq_add_single {d : ℕ} (w : Fin d → ℝ) (i : Fin d) (z : ℝ) :
    MeasurableEquiv.toLp 2 (Fin d → ℝ) (Function.update w i z) =
      MeasurableEquiv.toLp 2 (Fin d → ℝ) (Function.update w i 0) +
        z • EuclideanSpace.single i (1 : ℝ) := by
  ext i'
  simp only [MeasurableEquiv.toLp_apply, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_toLp,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, PiLp.ofLp_single]
  by_cases hi : i' = i
  · subst hi; simp
  · simp [Function.update_of_ne hi, Pi.single_eq_of_ne hi]

private lemma piToMatrix_update_eq_add_single (g : Fin n × Fin m → ℝ) (j : Fin m) (a : Fin n)
    (z : ℝ) :
    piToMatrixMeasurableEquiv m n (Function.update g (a, j) z) =
      piToMatrixMeasurableEquiv m n (Function.update g (a, j) 0) +
        z • Matrix.single j a (1 : ℝ) := by
  ext j' a'
  rw [piToMatrixMeasurableEquiv_apply, Matrix.add_apply, Matrix.smul_apply,
    piToMatrixMeasurableEquiv_apply, smul_eq_mul, Matrix.single_apply]
  by_cases hja : (a', j') = (a, j)
  · rcases Prod.mk.inj hja with ⟨rfl, rfl⟩; simp
  · have hne : ¬(j = j' ∧ a = a') := fun ⟨hj, ha⟩ ↦ hja (Prod.ext ha.symm hj.symm)
    simp [Function.update_of_ne hja, hne]

/-- Coordinatewise Gaussian integration by parts on `fullGaussianMeasure` with respect to entry
`(j, a)` of the standard normal coupling matrix `G`. -/
theorem integral_full_matrixEntry_mul_eq_deriv (p q : Fin (r + 2) → ℝ) (j : Fin m) (a : Fin n)
    {H D : CFn m n r} (hHB : HasTailExpBound 0 H) (hDB : HasTailExpBound 0 D)
    (hderiv : ∀ G U (ε₀ : ℝ), HasDerivAt (fun ε : ℝ ↦ H (G + ε • Matrix.single j a (1 : ℝ)) U)
      (D (G + ε₀ • Matrix.single j a (1 : ℝ)) U) ε₀) :
    ∫ ω, ω.1 j a * H ω.1 ω.2 ∂fullGaussianMeasure m n p q =
      ∫ ω, D ω.1 ω.2 ∂fullGaussianMeasure m n p q := by
  have hLB : HasTailExpBound 0 (fun G U ↦ G j a * H G U) :=
    (hasTailExpBound_matrixEntry j a).mul hHB
  rw [fullGaussianMeasure_def, integral_prod_symm _ (hLB.integrable_full p q),
    integral_prod_symm _ (hDB.integrable_full p q)]
  refine integral_congr_ae (ae_of_all _ fun U ↦ ?_); dsimp only
  have hmp := measurePreserving_piToMatrix m n
  let μG := Measure.pi fun _ : Fin n × Fin m ↦ gaussianReal 0 1
  have hintL : Integrable (fun g ↦ piToMatrixMeasurableEquiv m n g j a *
      H (piToMatrixMeasurableEquiv m n g) U) μG :=
    (hmp.integrable_comp_emb (piToMatrixMeasurableEquiv m n).measurableEmbedding).mpr
      (integrable_matrix_of_tailExpBound hLB U)
  have hintR : Integrable (fun g ↦ D (piToMatrixMeasurableEquiv m n g) U) μG :=
    (hmp.integrable_comp_emb (piToMatrixMeasurableEquiv m n).measurableEmbedding).mpr
      (integrable_matrix_of_tailExpBound hDB U)
  have hpiL := TauCeti.integral_integral_update_pi (fun _ : Fin n × Fin m ↦ gaussianReal 0 1)
    (a, j) hintL
  have hpiR := TauCeti.integral_integral_update_pi (fun _ : Fin n × Fin m ↦ gaussianReal 0 1)
    (a, j) hintR
  rw [← hmp.integral_comp' (fun G ↦ G j a * H G U), ← hmp.integral_comp' (fun G ↦ D G U),
    ← hpiL, ← hpiR]
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_); dsimp only [Function.comp_def]
  let G₀ : Mat m n := piToMatrixMeasurableEquiv m n (Function.update g (a, j) 0)
  have h1 := integral_mul_shift_gaussianReal hHB hDB G₀ (Matrix.single j a (1 : ℝ)) U 0
    (fun ε₀ ↦ by simpa only [smul_zero, add_zero] using hderiv G₀ U ε₀) 1
  simp only [NNReal.coe_one, one_mul, smul_zero, add_zero] at h1
  have hL_eq : (∫ y, piToMatrixMeasurableEquiv m n (Function.update g (a, j) y) j a *
      H (piToMatrixMeasurableEquiv m n (Function.update g (a, j) y)) U ∂gaussianReal 0 1) =
      ∫ z, z * H (G₀ + z • Matrix.single j a (1 : ℝ)) U ∂gaussianReal 0 1 := by
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only
    rw [piToMatrixMeasurableEquiv_apply, Function.update_self,
      piToMatrix_update_eq_add_single g j a z]
  have hR_eq : (∫ y, D (piToMatrixMeasurableEquiv m n (Function.update g (a, j) y)) U
      ∂gaussianReal 0 1) =
      ∫ z, D (G₀ + z • Matrix.single j a (1 : ℝ)) U ∂gaussianReal 0 1 := by
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only
    rw [piToMatrix_update_eq_add_single g j a z]
  rw [hL_eq, hR_eq]
  exact h1

private lemma integral_full_level_reduce (p q : Fin (r + 2) → ℝ) (k₀ : Fin (r + 1)) (c : ℝ)
    {L D : CFn m n r} (hLB : HasTailExpBound 0 L) (hDB : HasTailExpBound 0 D)
    (hslice : ∀ G U,
      ∫ uk, L G (Function.update U k₀ uk) ∂levelMeasure m n p q k₀ =
        c * ∫ uk, D G (Function.update U k₀ uk) ∂levelMeasure m n p q k₀) :
    ∫ ω, L ω.1 ω.2 ∂fullGaussianMeasure m n p q =
      c * ∫ ω, D ω.1 ω.2 ∂fullGaussianMeasure m n p q := by
  rw [fullGaussianMeasure_def, integral_prod _ (hLB.integrable_full p q),
    integral_prod _ (hDB.integrable_full p q), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun G ↦ ?_); dsimp only
  have hpiL := TauCeti.integral_integral_update_pi (levelMeasure m n p q) k₀
    (by simpa only [allLevelsMeasure_def] using hLB.integrable_allLevels p q G)
  have hpiR := TauCeti.integral_integral_update_pi (levelMeasure m n p q) k₀
    (by simpa only [allLevelsMeasure_def] using hDB.integrable_allLevels p q G)
  rw [allLevelsMeasure_def, ← hpiL, ← hpiR, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun U ↦ hslice G U)

/-- Coordinatewise Gaussian integration by parts on `fullGaussianMeasure` with respect to the
scalar component `(U k₀).1` ($u^{(4, k_0 + 1)}$) of level `k₀`. -/
theorem integral_full_levelFst_mul_eq_deriv (p q : Fin (r + 2) → ℝ) (k₀ : Fin (r + 1))
    (hv : 0 ≤ p k₀.castSucc * q k₀.castSucc - p k₀.succ * q k₀.succ)
    {H D : CFn m n r} (hHB : HasTailExpBound 0 H) (hDB : HasTailExpBound 0 D)
    (hderiv : ∀ G U (ε₀ : ℝ), HasDerivAt
      (fun ε : ℝ ↦ H G (U + ε • Function.update (0 : Lev m n r) k₀ ((1 : ℝ),
        (0 : EuclideanSpace ℝ (Fin m)), (0 : EuclideanSpace ℝ (Fin n)))))
      (D G (U + ε₀ • Function.update (0 : Lev m n r) k₀ ((1 : ℝ),
        (0 : EuclideanSpace ℝ (Fin m)), (0 : EuclideanSpace ℝ (Fin n))))) ε₀) :
    ∫ ω, (ω.2 k₀).1 * H ω.1 ω.2 ∂fullGaussianMeasure m n p q =
      (p k₀.castSucc * q k₀.castSucc - p k₀.succ * q k₀.succ) *
        ∫ ω, D ω.1 ω.2 ∂fullGaussianMeasure m n p q := by
  let v₄ : ℝ := p k₀.castSucc * q k₀.castSucc - p k₀.succ * q k₀.succ
  let ΔU : Lev m n r := Function.update (0 : Lev m n r) k₀ ((1 : ℝ), 0, 0)
  have hLB : HasTailExpBound 0 (fun G U ↦ (U k₀).1 * H G U) :=
    (hasTailExpBound_levelFst k₀).mul hHB
  refine integral_full_level_reduce p q k₀ v₄ hLB hDB fun G U ↦ ?_
  have hintL := hLB.integrable_level p q k₀ G U
  have hintR := hDB.integrable_level p q k₀ G U
  rw [levelMeasure_def, levelGaussian_def] at hintL hintR ⊢
  rw [integral_prod_symm _ hintL, integral_prod_symm _ hintR, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun rest ↦ ?_); dsimp only
  let U₀ : Lev m n r := Function.update U k₀ (0, rest)
  have hupd (z : ℝ) : Function.update U k₀ (z, rest) = U₀ + z • ΔU := by
    funext c; by_cases hc : c = k₀
    · subst hc; ext <;> simp [U₀, ΔU]
    · simp [U₀, ΔU, Function.update_of_ne hc]
  have h1 := integral_mul_shift_gaussianReal hHB hDB G 0 U₀ ΔU
    (fun ε₀ ↦ by simpa only [smul_zero, add_zero] using hderiv G U₀ ε₀) v₄.toNNReal
  rw [Real.coe_toNNReal v₄ hv] at h1
  simpa only [Function.update_self, hupd, smul_zero, add_zero, v₄] using h1

/-- Coordinatewise Gaussian integration by parts on `fullGaussianMeasure` with respect to entry
`j` of the vector component `(U k₀).2.1` ($u_j^{(2, k_0 + 1)}$) of level `k₀`. -/
theorem integral_full_levelU2_mul_eq_deriv (p q : Fin (r + 2) → ℝ) (k₀ : Fin (r + 1)) (j : Fin m)
    (hv : 0 ≤ p k₀.castSucc - p k₀.succ)
    {H D : CFn m n r} (hHB : HasTailExpBound 0 H) (hDB : HasTailExpBound 0 D)
    (hderiv : ∀ G U (ε₀ : ℝ), HasDerivAt
      (fun ε : ℝ ↦ H G (U + ε • Function.update (0 : Lev m n r) k₀
        (0, EuclideanSpace.single j (1 : ℝ), 0)))
      (D G (U + ε₀ • Function.update (0 : Lev m n r) k₀
        (0, EuclideanSpace.single j (1 : ℝ), 0))) ε₀) :
    ∫ ω, (ω.2 k₀).2.1.ofLp j * H ω.1 ω.2 ∂fullGaussianMeasure m n p q =
      (p k₀.castSucc - p k₀.succ) * ∫ ω, D ω.1 ω.2 ∂fullGaussianMeasure m n p q := by
  let v₂ : ℝ := p k₀.castSucc - p k₀.succ
  let v₃ : ℝ := q k₀.castSucc - q k₀.succ
  let ΔU : Lev m n r := Function.update (0 : Lev m n r) k₀ (0, EuclideanSpace.single j (1 : ℝ), 0)
  have hLB : HasTailExpBound 0 (fun G U ↦ (U k₀).2.1.ofLp j * H G U) :=
    (hasTailExpBound_levelU2 k₀ j).mul hHB
  refine integral_full_level_reduce p q k₀ v₂ hLB hDB fun G U ↦ ?_
  have hintL := hLB.integrable_level p q k₀ G U
  have hintR := hDB.integrable_level p q k₀ G U
  rw [levelMeasure_def, levelGaussian_def] at hintL hintR ⊢
  rw [integral_prod _ hintL, integral_prod _ hintR, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u4 ↦ ?_); dsimp only
  rw [integral_prod_symm _ (integrable_level_vecProd hLB k₀ v₂ v₃ G U u4),
    integral_prod_symm _ (integrable_level_vecProd hDB k₀ v₂ v₃ G U u4), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun h ↦ ?_); dsimp only
  have hmp := measurePreserving_toLp_isoVecGaussian m v₂
  let e := MeasurableEquiv.toLp 2 (Fin m → ℝ)
  have hint_piL := (hmp.integrable_comp_emb e.measurableEmbedding).mpr
    (integrable_level_u2 hLB k₀ v₂ G U u4 h)
  have hint_piR := (hmp.integrable_comp_emb e.measurableEmbedding).mpr
    (integrable_level_u2 hDB k₀ v₂ G U u4 h)
  have hpiL := TauCeti.integral_integral_update_pi
    (fun _ : Fin m ↦ gaussianReal 0 v₂.toNNReal) j hint_piL
  have hpiR := TauCeti.integral_integral_update_pi
    (fun _ : Fin m ↦ gaussianReal 0 v₂.toNNReal) j hint_piR
  dsimp only [Function.comp_def] at hpiL hpiR
  rw [← hmp.integral_comp' (fun u2 ↦ (Function.update U k₀ (u4, u2, h) k₀).2.1.ofLp j *
      H G (Function.update U k₀ (u4, u2, h))),
    ← hmp.integral_comp' (fun u2 ↦ D G (Function.update U k₀ (u4, u2, h))),
    ← hpiL, ← hpiR, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_); dsimp only
  let U₀ : Lev m n r := Function.update U k₀ (u4, e (Function.update w j 0), h)
  have hupd (z : ℝ) : Function.update U k₀ (u4, e (Function.update w j z), h) = U₀ + z • ΔU := by
    funext c; by_cases hc : c = k₀
    · subst hc; simp [U₀, ΔU, e, toLp_update_eq_add_single w j z]
    · simp [U₀, ΔU, Function.update_of_ne hc]
  have h1 := integral_mul_shift_gaussianReal hHB hDB G 0 U₀ ΔU
    (fun ε₀ ↦ by simpa only [smul_zero, add_zero] using hderiv G U₀ ε₀) v₂.toNNReal
  rw [Real.coe_toNNReal v₂ hv] at h1
  have hL_eq : (∫ y, (Function.update U k₀ (u4, e (Function.update w j y), h) k₀).2.1.ofLp j *
      H G (Function.update U k₀ (u4, e (Function.update w j y), h)) ∂gaussianReal 0 v₂.toNNReal) =
      ∫ z, z * H G (U₀ + z • ΔU) ∂gaussianReal 0 v₂.toNNReal := by
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only
    have hz : (Function.update U k₀ (u4, e (Function.update w j z), h) k₀).2.1.ofLp j = z := by
      simp [e]
    rw [hz, hupd z]
  have hR_eq : (∫ y, D G (Function.update U k₀ (u4, e (Function.update w j y), h))
      ∂gaussianReal 0 v₂.toNNReal) =
      ∫ z, D G (U₀ + z • ΔU) ∂gaussianReal 0 v₂.toNNReal := by
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only; rw [hupd z]
  rw [hL_eq, hR_eq]
  simpa only [smul_zero, add_zero, v₂] using h1

/-- Coordinatewise Gaussian integration by parts on `fullGaussianMeasure` with respect to entry
`a` of the vector component `(U k₀).2.2` ($h_a^{(k_0 + 1)}$) of level `k₀`. -/
theorem integral_full_levelH_mul_eq_deriv (p q : Fin (r + 2) → ℝ) (k₀ : Fin (r + 1)) (a : Fin n)
    (hv : 0 ≤ q k₀.castSucc - q k₀.succ)
    {H D : CFn m n r} (hHB : HasTailExpBound 0 H) (hDB : HasTailExpBound 0 D)
    (hderiv : ∀ G U (ε₀ : ℝ), HasDerivAt
      (fun ε : ℝ ↦ H G (U + ε • Function.update (0 : Lev m n r) k₀
        (0, 0, EuclideanSpace.single a (1 : ℝ))))
      (D G (U + ε₀ • Function.update (0 : Lev m n r) k₀
        (0, 0, EuclideanSpace.single a (1 : ℝ)))) ε₀) :
    ∫ ω, (ω.2 k₀).2.2.ofLp a * H ω.1 ω.2 ∂fullGaussianMeasure m n p q =
      (q k₀.castSucc - q k₀.succ) * ∫ ω, D ω.1 ω.2 ∂fullGaussianMeasure m n p q := by
  let v₂ : ℝ := p k₀.castSucc - p k₀.succ
  let v₃ : ℝ := q k₀.castSucc - q k₀.succ
  let ΔU : Lev m n r := Function.update (0 : Lev m n r) k₀ (0, 0, EuclideanSpace.single a (1 : ℝ))
  have hLB : HasTailExpBound 0 (fun G U ↦ (U k₀).2.2.ofLp a * H G U) :=
    (hasTailExpBound_levelH k₀ a).mul hHB
  refine integral_full_level_reduce p q k₀ v₃ hLB hDB fun G U ↦ ?_
  have hintL := hLB.integrable_level p q k₀ G U
  have hintR := hDB.integrable_level p q k₀ G U
  rw [levelMeasure_def, levelGaussian_def] at hintL hintR ⊢
  rw [integral_prod _ hintL, integral_prod _ hintR, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u4 ↦ ?_); dsimp only
  rw [integral_prod _ (integrable_level_vecProd hLB k₀ v₂ v₃ G U u4),
    integral_prod _ (integrable_level_vecProd hDB k₀ v₂ v₃ G U u4), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u2 ↦ ?_); dsimp only
  have hmp := measurePreserving_toLp_isoVecGaussian n v₃
  let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have hint_piL := (hmp.integrable_comp_emb e.measurableEmbedding).mpr
    (integrable_level_h hLB k₀ v₃ G U u4 u2)
  have hint_piR := (hmp.integrable_comp_emb e.measurableEmbedding).mpr
    (integrable_level_h hDB k₀ v₃ G U u4 u2)
  have hpiL := TauCeti.integral_integral_update_pi
    (fun _ : Fin n ↦ gaussianReal 0 v₃.toNNReal) a hint_piL
  have hpiR := TauCeti.integral_integral_update_pi
    (fun _ : Fin n ↦ gaussianReal 0 v₃.toNNReal) a hint_piR
  dsimp only [Function.comp_def] at hpiL hpiR
  rw [← hmp.integral_comp' (fun h ↦ (Function.update U k₀ (u4, u2, h) k₀).2.2.ofLp a *
      H G (Function.update U k₀ (u4, u2, h))),
    ← hmp.integral_comp' (fun h ↦ D G (Function.update U k₀ (u4, u2, h))),
    ← hpiL, ← hpiR, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_); dsimp only
  let U₀ : Lev m n r := Function.update U k₀ (u4, u2, e (Function.update w a 0))
  have hupd (z : ℝ) : Function.update U k₀ (u4, u2, e (Function.update w a z)) = U₀ + z • ΔU := by
    funext c; by_cases hc : c = k₀
    · subst hc; simp [U₀, ΔU, e, toLp_update_eq_add_single w a z]
    · simp [U₀, ΔU, Function.update_of_ne hc]
  have h1 := integral_mul_shift_gaussianReal hHB hDB G 0 U₀ ΔU
    (fun ε₀ ↦ by simpa only [smul_zero, add_zero] using hderiv G U₀ ε₀) v₃.toNNReal
  rw [Real.coe_toNNReal v₃ hv] at h1
  have hL_eq : (∫ y, (Function.update U k₀ (u4, u2, e (Function.update w a y)) k₀).2.2.ofLp a *
      H G (Function.update U k₀ (u4, u2, e (Function.update w a y))) ∂gaussianReal 0 v₃.toNNReal) =
      ∫ z, z * H G (U₀ + z • ΔU) ∂gaussianReal 0 v₃.toNNReal := by
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only
    have hz : (Function.update U k₀ (u4, u2, e (Function.update w a z)) k₀).2.2.ofLp a = z := by
      simp [e]
    rw [hz, hupd z]
  have hR_eq : (∫ y, D G (Function.update U k₀ (u4, u2, e (Function.update w a y)))
      ∂gaussianReal 0 v₃.toNNReal) =
      ∫ z, D G (U₀ + z • ΔU) ∂gaussianReal 0 v₃.toNNReal := by
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only; rw [hupd z]
  rw [hL_eq, hR_eq]
  simpa only [smul_zero, add_zero, v₃] using h1

end CoordinateIBP

/-! ### 2. Master directional derivative and full-product expectation of `cascadePowerProd * W₀` -/

/-- Directional derivative functional of `cascadePowerProd * ((C^{(i₁)})^(s - 1) * A^{(i₁, i₂)})`
along `(ΔG, ΔU)` with active cascade-level cutoff `N` (`c.1 < N`). -/
noncomputable def cascadeBoltzmannDeriv {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ) (N : ℕ)
    (ΔG : Mat m n) (ΔU : Lev m n r) (i₁ : I₁) (i₂ : I₂) (G : Mat m n) (U : Lev m n r) : ℝ :=
  β * bilinearProcess x y t ΔG ΔU i₁ i₂ *
      (cascadePowerProd x y p q mVec β s t G U *
        ((innerPartition x y β t G U i₁) ^ (s - 1) * boltzmannWeight x y β t G U i₁ i₂)) +
    β * (s - 1) * (∑ p₂ : I₂, bilinearProcess x y t ΔG ΔU i₁ p₂ *
      (cascadePowerProd x y p q mVec β s t G U *
        ((innerPartition x y β t G U i₁) ^ (s - 2) * boltzmannWeight x y β t G U i₁ i₂ *
          boltzmannWeight x y β t G U i₁ p₂))) -
    β * s * ∑ c : Fin (r + 1), if c.1 < N then
      (mVec c.castSucc - mVec c.succ) * ∑ p₁ : I₁, ∑ p₂ : I₂,
        bilinearProcess x y t ΔG ΔU p₁ p₂ *
          (cascadePowerProd x y p q mVec β s t G U *
            ((innerPartition x y β t G U i₁) ^ (s - 1) * boltzmannWeight x y β t G U i₁ i₂) *
            (rawChain x y p q mVec β s t 0 c.1 (Nat.le_of_lt_succ c.2)
                (fun G' U' ↦ (innerPartition x y β t G' U' p₁) ^ (s - 1) *
                  boltzmannWeight x y β t G' U' p₁ p₂) G U /
              zetaCascade x y p q mVec β s t c.1 (Nat.le_of_lt_succ c.2) G U))
    else 0

lemma cascadeBoltzmannDeriv_def {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ) (N : ℕ)
    (ΔG : Mat m n) (ΔU : Lev m n r) (i₁ : I₁) (i₂ : I₂) (G : Mat m n) (U : Lev m n r) :
    cascadeBoltzmannDeriv x y p q mVec β s t N ΔG ΔU i₁ i₂ G U =
      β * bilinearProcess x y t ΔG ΔU i₁ i₂ *
          (cascadePowerProd x y p q mVec β s t G U *
            ((innerPartition x y β t G U i₁) ^ (s - 1) * boltzmannWeight x y β t G U i₁ i₂)) +
        β * (s - 1) * (∑ p₂ : I₂, bilinearProcess x y t ΔG ΔU i₁ p₂ *
          (cascadePowerProd x y p q mVec β s t G U *
            ((innerPartition x y β t G U i₁) ^ (s - 2) * boltzmannWeight x y β t G U i₁ i₂ *
              boltzmannWeight x y β t G U i₁ p₂))) -
        β * s * ∑ c : Fin (r + 1), if c.1 < N then
          (mVec c.castSucc - mVec c.succ) * ∑ p₁ : I₁, ∑ p₂ : I₂,
            bilinearProcess x y t ΔG ΔU p₁ p₂ *
              (cascadePowerProd x y p q mVec β s t G U *
                ((innerPartition x y β t G U i₁) ^ (s - 1) * boltzmannWeight x y β t G U i₁ i₂) *
                (rawChain x y p q mVec β s t 0 c.1 (Nat.le_of_lt_succ c.2)
                    (fun G' U' ↦ (innerPartition x y β t G' U' p₁) ^ (s - 1) *
                      boltzmannWeight x y β t G' U' p₁ p₂) G U /
                  zetaCascade x y p q mVec β s t c.1 (Nat.le_of_lt_succ c.2) G U))
        else 0 := by rfl

section MasterCascadeDeriv
variable {I₁ I₂ : Type*} [Fintype I₁] [Nonempty I₁] [Fintype I₂] [Nonempty I₂] {n m r : ℕ}
  (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
  (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ)

local notation "CPP" => cascadePowerProd x y p q mVec β s t
local notation "ζC" => zetaCascade x y p q mVec β s t
local notation "RCh" => rawChain x y p q mVec β s t
local notation "ΦCh" => phiChain x y p q mVec β s t
local notation "IP" => innerPartition x y β t
local notation "BW" => boltzmannWeight x y β t
local notation "BP" => bilinearProcess x y t

omit [Nonempty I₁] in
private lemma boltzmann_div_zetaZero_eq_gamma0 (G : Mat m n) (U : Lev m n r) (p₁ : I₁) (p₂ : I₂) :
    (IP G U p₁) ^ (s - 1) * BW G U p₁ p₂ / ζC 0 (Nat.zero_le r) G U =
      gamma0 x y β s t G U p₁ p₂ := by
  have hC : IP G U p₁ ≠ 0 := (innerPartition_pos x y β t G U p₁).ne'
  rw [zetaCascade_zero, gamma0_def, Real.rpow_sub_one hC s]; field_simp [hC]

private lemma rawChain_boltzmann_div_eq_phiChain (c : Fin (r + 1)) (p₁ : I₁) (p₂ : I₂)
    (G : Mat m n) (U : Lev m n r) :
    RCh 0 c.1 (Nat.le_of_lt_succ c.2) (fun G' U' ↦ (IP G' U' p₁) ^ (s - 1) * BW G' U' p₁ p₂) G U /
        ζC c.1 (Nat.le_of_lt_succ c.2) G U =
      ΦCh 0 c.1 (Nat.le_of_lt_succ c.2) (fun G' U' ↦ gamma0 x y β s t G' U' p₁ p₂) G U := by
  rw [rawChain_div_zetaCascade x y p q mVec β s t (Nat.zero_le c.1) (Nat.le_of_lt_succ c.2)]
  congr 1; ext G' U'; exact boltzmann_div_zetaZero_eq_gamma0 x y p q mVec β s t G' U' p₁ p₂

private lemma rawChain_sum_boltzmann_div_eq (c : Fin (r + 1)) (δ : I₁ → I₂ → ℝ)
    (G : Mat m n) (U : Lev m n r) :
    RCh 0 c.1 (Nat.le_of_lt_succ c.2)
        (fun G' U' ↦ ∑ p₁ : I₁, ∑ p₂ : I₂, (IP G' U' p₁) ^ (s - 1) * BW G' U' p₁ p₂ * δ p₁ p₂)
        G U / ζC c.1 (Nat.le_of_lt_succ c.2) G U =
      ∑ p₁ : I₁, ∑ p₂ : I₂, δ p₁ p₂ *
        (RCh 0 c.1 (Nat.le_of_lt_succ c.2)
          (fun G' U' ↦ (IP G' U' p₁) ^ (s - 1) * BW G' U' p₁ p₂) G U /
            ζC c.1 (Nat.le_of_lt_succ c.2) G U) := by
  let hc : c.1 ≤ r := Nat.le_of_lt_succ c.2
  rw [rawChain_div_zetaCascade x y p q mVec β s t (Nat.zero_le c.1) hc]
  have hfn : (fun (G' : Mat m n) (U' : Lev m n r) ↦
      (∑ p₁ : I₁, ∑ p₂ : I₂, (IP G' U' p₁) ^ (s - 1) * BW G' U' p₁ p₂ * δ p₁ p₂) /
        ζC 0 (Nat.zero_le r) G' U') =
      fun G' U' ↦ ∑ q' : I₁ × I₂, δ q'.1 q'.2 * gamma0 x y β s t G' U' q'.1 q'.2 := by
    ext G' U'; rw [Fintype.sum_prod_type, Finset.sum_div]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
    rw [mul_div_right_comm, boltzmann_div_zetaZero_eq_gamma0]; ring
  rw [hfn, phiChain_finset_sum x y p q mVec β s t 0 c.1 hc Finset.univ
    (fun q' _ ↦ (hasTailExpBound_gamma0 x y β s t q'.1 q'.2).const_mul (δ q'.1 q'.2)),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
  rw [phiChain_const_mul, rawChain_boltzmann_div_eq_phiChain]

/-- `HasTailExpBound 0` regularity of `cascadePowerProd * ((C^{(i₁)})^(s - 1) * A^{(i₁, i₂)})`. -/
lemma hasTailExpBound_cascadePowerProd_boltzmann (i₁ : I₁) (i₂ : I₂) :
    HasTailExpBound 0 (fun G U ↦ CPP G U * ((IP G U i₁) ^ (s - 1) * BW G U i₁ i₂)) :=
  (hasTailExpBound_cascadePowerProd x y p q mVec β s t).mul
    ((hasTailExpBound_innerPartition_rpow x y β t i₁ (s - 1)).mul
      (hasTailExpBound_boltzmannWeight x y β t i₁ i₂))

private lemma hasTailExpBound_twoReplica_term (c : Fin (r + 1)) (i₁ p₁ : I₁) (i₂ p₂ : I₂) :
    HasTailExpBound 0 (fun G U ↦ CPP G U * ((IP G U i₁) ^ (s - 1) * BW G U i₁ i₂) *
      (RCh 0 c.1 (Nat.le_of_lt_succ c.2)
          (fun G' U' ↦ (IP G' U' p₁) ^ (s - 1) * BW G' U' p₁ p₂) G U /
        ζC c.1 (Nat.le_of_lt_succ c.2) G U)) := by
  have h1 := hasTailExpBound_cascadePowerProd_boltzmann x y p q mVec β s t i₁ i₂
  have h2 := (hasTailExpBound_gamma0 (r := r) x y β s t p₁ p₂).phiChain_zero x y p q mVec β s t
    0 c.1 (Nat.le_of_lt_succ c.2)
  convert h1.mul h2 using 1; ext G U; rw [rawChain_boltzmann_div_eq_phiChain]

/-- `HasTailExpBound 0` regularity of `cascadeBoltzmannDeriv`. -/
lemma hasTailExpBound_cascadeBoltzmannDeriv (N : ℕ) (ΔG : Mat m n) (ΔU : Lev m n r)
    (i₁ : I₁) (i₂ : I₂) :
    HasTailExpBound 0 (cascadeBoltzmannDeriv x y p q mVec β s t N ΔG ΔU i₁ i₂) := by
  have h1 := (hasTailExpBound_cascadePowerProd_boltzmann x y p q mVec β s t i₁ i₂).const_mul
    (β * BP ΔG ΔU i₁ i₂)
  have h2 : HasTailExpBound 0 (fun G U ↦ ∑ p₂ : I₂, BP ΔG ΔU i₁ p₂ *
      (CPP G U * ((IP G U i₁) ^ (s - 2) * BW G U i₁ i₂ * BW G U i₁ p₂))) :=
    HasTailExpBound.finset_sum Finset.univ fun p₂ _ ↦
      ((hasTailExpBound_cascadePowerProd x y p q mVec β s t).mul
        (((hasTailExpBound_innerPartition_rpow x y β t i₁ (s - 2)).mul
          (hasTailExpBound_boltzmannWeight x y β t i₁ i₂)).mul
          (hasTailExpBound_boltzmannWeight x y β t i₁ p₂))).const_mul (BP ΔG ΔU i₁ p₂)
  have h3 : HasTailExpBound 0 (fun G U ↦ ∑ c : Fin (r + 1), if c.1 < N then
      (mVec c.castSucc - mVec c.succ) * ∑ p₁ : I₁, ∑ p₂ : I₂, BP ΔG ΔU p₁ p₂ *
        (CPP G U * ((IP G U i₁) ^ (s - 1) * BW G U i₁ i₂) *
          (RCh 0 c.1 (Nat.le_of_lt_succ c.2)
              (fun G' U' ↦ (IP G' U' p₁) ^ (s - 1) * BW G' U' p₁ p₂) G U /
            ζC c.1 (Nat.le_of_lt_succ c.2) G U)) else 0) :=
    HasTailExpBound.finset_sum Finset.univ fun c _ ↦ by
      by_cases hcN : c.1 < N
      · simp only [hcN, ↓reduceIte]
        exact (HasTailExpBound.finset_sum Finset.univ fun p₁ _ ↦
          HasTailExpBound.finset_sum Finset.univ fun p₂ _ ↦
            (hasTailExpBound_twoReplica_term x y p q mVec β s t c i₁ p₁ i₂ p₂).const_mul
              (BP ΔG ΔU p₁ p₂)).const_mul (mVec c.castSucc - mVec c.succ)
      · simp only [hcN, ↓reduceIte]; exact HasTailExpBound.const 0 0
  convert (h1.add (h2.const_mul (β * (s - 1)))).sub (h3.const_mul (β * s)) using 1
  ext G U; rw [cascadeBoltzmannDeriv_def]

private lemma hasDerivAt_cascadePowerProd_boltzmann_cutoff
    (hm0 : mVec 0 = 1) (hm_last : mVec (Fin.last (r + 1)) = 0)
    (hm_ne : ∀ j : Fin (r + 1), mVec j.castSucc ≠ 0) (N : ℕ)
    (G ΔG : Mat m n) (U ΔU : Lev m n r)
    (hact : ∀ c : Fin (r + 1), c.1 < N → ∀ idx : Fin (r + 1), idx.1 < c.1 → ΔU idx = 0)
    (hinact : ∀ c : Fin (r + 1), ¬ c.1 < N → ∀ ε₀ : ℝ, HasDerivAt
      (fun ε : ℝ ↦ (ζC c.1 (Nat.le_of_lt_succ c.2) (G + ε • ΔG) (U + ε • ΔU)) ^
        (mVec c.succ / mVec c.castSucc - 1)) 0 ε₀)
    (i₁ : I₁) (i₂ : I₂) (ε₀ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ CPP (G + ε • ΔG) (U + ε • ΔU) *
        ((IP (G + ε • ΔG) (U + ε • ΔU) i₁) ^ (s - 1) * BW (G + ε • ΔG) (U + ε • ΔU) i₁ i₂))
      (cascadeBoltzmannDeriv x y p q mVec β s t N ΔG ΔU i₁ i₂ (G + ε₀ • ΔG) (U + ε₀ • ΔU)) ε₀ := by
  let G' : Mat m n := G + ε₀ • ΔG; let U' : Lev m n r := U + ε₀ • ΔU
  let α (c : Fin (r + 1)) : ℝ := mVec c.succ / mVec c.castSucc - 1
  let f (c : Fin (r + 1)) (ε : ℝ) : ℝ :=
    (ζC c.1 (Nat.le_of_lt_succ c.2) (G + ε • ΔG) (U + ε • ΔU)) ^ α c
  let f' (c : Fin (r + 1)) : ℝ := if c.1 < N then
      α c * (ζC c.1 (Nat.le_of_lt_succ c.2) G' U') ^ (α c - 1) *
        ((∏ v : Fin c.1, (mVec ⟨v.1 + 1, by omega⟩ / mVec ⟨v.1, by omega⟩)) * s * β *
          RCh 0 c.1 (Nat.le_of_lt_succ c.2) (fun G'' U'' ↦ ∑ p₁ : I₁, ∑ p₂ : I₂,
            (IP G'' U'' p₁) ^ (s - 1) * BW G'' U'' p₁ p₂ * BP ΔG ΔU p₁ p₂) G' U')
    else 0
  have hf (c : Fin (r + 1)) : HasDerivAt (f c) (f' c) ε₀ := by
    by_cases hcN : c.1 < N
    · simp only [f, f', hcN, ↓reduceIte]
      exact hasDerivAt_zetaCascade_rpow_dir x y p q mVec β s t c.1 (Nat.le_of_lt_succ c.2)
        G ΔG U ΔU (hact c hcN) (α c) ε₀
    · simp only [f, f', hcN, ↓reduceIte]; exact hinact c hcN ε₀
  have hcpp : HasDerivAt (fun ε ↦ CPP (G + ε • ΔG) (U + ε • ΔU))
      (∑ c : Fin (r + 1), (∏ c' ∈ Finset.univ.erase c, f c' ε₀) • f' c) ε₀ := by
    simp_rw [cascadePowerProd_eq_prod_fin_succ x y p q mVec β s t hm_last]
    exact HasDerivAt.fun_finsetProd fun c _ ↦ hf c
  have hW : HasDerivAt (fun ε ↦ (IP (G + ε • ΔG) (U + ε • ΔU) i₁) ^ (s - 1) *
      BW (G + ε • ΔG) (U + ε • ΔU) i₁ i₂)
      (((s - 1) * (IP G' U' i₁) ^ (s - 1 - 1) *
          ∑ p₂ : I₂, BW G' U' i₁ p₂ * (β * BP ΔG ΔU i₁ p₂)) * BW G' U' i₁ i₂ +
        (IP G' U' i₁) ^ (s - 1) * (BW G' U' i₁ i₂ * (β * BP ΔG ΔU i₁ i₂))) ε₀ :=
    (hasDerivAt_innerPartition_rpow_dir x y β t G ΔG U ΔU i₁ (s - 1) ε₀).mul
      (hasDerivAt_boltzmannWeight_dir x y β t G ΔG U ΔU i₁ i₂ ε₀)
  refine (hcpp.mul hW).congr_deriv ?_
  have hterm (c : Fin (r + 1)) :
      ((∏ c' ∈ Finset.univ.erase c, f c' ε₀) • f' c) * ((IP G' U' i₁) ^ (s - 1) * BW G' U' i₁ i₂) =
        -(β * s * if c.1 < N then
          (mVec c.castSucc - mVec c.succ) * ∑ p₁ : I₁, ∑ p₂ : I₂, BP ΔG ΔU p₁ p₂ *
            (CPP G' U' * ((IP G' U' i₁) ^ (s - 1) * BW G' U' i₁ i₂) *
              (RCh 0 c.1 (Nat.le_of_lt_succ c.2)
                  (fun G'' U'' ↦ (IP G'' U'' p₁) ^ (s - 1) * BW G'' U'' p₁ p₂) G' U' /
                ζC c.1 (Nat.le_of_lt_succ c.2) G' U')) else 0) := by
    by_cases hcN : c.1 < N
    · simp only [f', hcN, ↓reduceIte, smul_eq_mul]
      have hPr : (∏ v : Fin c.1, (mVec ⟨v.1 + 1, by omega⟩ / mVec ⟨v.1, by omega⟩)) =
          mVec c.castSucc := by
        rw [prod_ratio_mVec mVec hm_ne c.1 (Nat.le_of_lt c.2), hm0, div_one]; rfl
      have hαm : α c * mVec c.castSucc = -(mVec c.castSucc - mVec c.succ) := by
        dsimp only [α]; have hne := hm_ne c; field_simp [hne]; ring
      have hz_ne := (zetaCascade_pos x y p q mVec β s t c.1 (Nat.le_of_lt_succ c.2) G' U').ne'
      have hprod : (∏ c' ∈ Finset.univ.erase c, f c' ε₀) *
          (ζC c.1 (Nat.le_of_lt_succ c.2) G' U') ^ (α c - 1) =
          CPP G' U' / ζC c.1 (Nat.le_of_lt_succ c.2) G' U' := by
        rw [Real.rpow_sub_one hz_ne, ← mul_div_assoc, mul_comm _ (f c ε₀),
          Finset.mul_prod_erase Finset.univ (fun c' ↦ f c' ε₀) (Finset.mem_univ c),
          ← cascadePowerProd_eq_prod_fin_succ x y p q mVec β s t hm_last G' U']
      have hsum_rc := rawChain_sum_boltzmann_div_eq x y p q mVec β s t c (BP ΔG ΔU) G' U'
      calc (∏ c' ∈ Finset.univ.erase c, f c' ε₀) *
            (α c * (ζC c.1 (Nat.le_of_lt_succ c.2) G' U') ^ (α c - 1) *
              ((∏ v : Fin c.1, (mVec ⟨v.1 + 1, by omega⟩ / mVec ⟨v.1, by omega⟩)) * s * β *
                RCh 0 c.1 (Nat.le_of_lt_succ c.2) (fun G'' U'' ↦ ∑ p₁ : I₁, ∑ p₂ : I₂,
                  (IP G'' U'' p₁) ^ (s - 1) * BW G'' U'' p₁ p₂ * BP ΔG ΔU p₁ p₂) G' U')) *
            ((IP G' U' i₁) ^ (s - 1) * BW G' U' i₁ i₂)
          = (α c * mVec c.castSucc) * s * β *
              ((∏ c' ∈ Finset.univ.erase c, f c' ε₀) *
                (ζC c.1 (Nat.le_of_lt_succ c.2) G' U') ^ (α c - 1)) *
              RCh 0 c.1 (Nat.le_of_lt_succ c.2) (fun G'' U'' ↦ ∑ p₁ : I₁, ∑ p₂ : I₂,
                (IP G'' U'' p₁) ^ (s - 1) * BW G'' U'' p₁ p₂ * BP ΔG ΔU p₁ p₂) G' U' *
              ((IP G' U' i₁) ^ (s - 1) * BW G' U' i₁ i₂) := by rw [hPr]; ring
        _ = -(β * s * ((mVec c.castSucc - mVec c.succ) *
              ((CPP G' U' * ((IP G' U' i₁) ^ (s - 1) * BW G' U' i₁ i₂)) *
              (RCh 0 c.1 (Nat.le_of_lt_succ c.2) (fun G'' U'' ↦ ∑ p₁ : I₁, ∑ p₂ : I₂,
                (IP G'' U'' p₁) ^ (s - 1) * BW G'' U'' p₁ p₂ * BP ΔG ΔU p₁ p₂) G' U' /
                ζC c.1 (Nat.le_of_lt_succ c.2) G' U')))) := by
            rw [hαm, hprod]; field_simp [hz_ne]
        _ = _ := by
            rw [hsum_rc, Finset.mul_sum]; congr 3
            refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p₂ _ ↦ by ring
    · simp [f', hcN]
  have hmiddle : CPP G' U' * (((s - 1) * (IP G' U' i₁) ^ (s - 1 - 1) *
        ∑ p₂ : I₂, BW G' U' i₁ p₂ * (β * BP ΔG ΔU i₁ p₂)) * BW G' U' i₁ i₂ +
      (IP G' U' i₁) ^ (s - 1) * (BW G' U' i₁ i₂ * (β * BP ΔG ΔU i₁ i₂))) =
      β * BP ΔG ΔU i₁ i₂ * (CPP G' U' * ((IP G' U' i₁) ^ (s - 1) * BW G' U' i₁ i₂)) +
        β * (s - 1) * ∑ p₂ : I₂, BP ΔG ΔU i₁ p₂ *
          (CPP G' U' * ((IP G' U' i₁) ^ (s - 2) * BW G' U' i₁ i₂ * BW G' U' i₁ p₂)) := by
    rw [show s - 1 - 1 = s - 2 by ring, mul_add, add_comm]
    congr 1
    · ring
    · simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p₂ _ ↦ by ring
  rw [Finset.sum_mul, Finset.sum_congr rfl fun c _ ↦ hterm c, Finset.sum_neg_distrib,
    ← Finset.mul_sum, cascadeBoltzmannDeriv_def]
  change -_ + _ = _
  rw [hmiddle]; ring

/-- Full-product Gaussian expectation of `cascadeBoltzmannDeriv` with level cutoff `N`. -/
theorem integral_cascadeBoltzmannDeriv_cutoff (N : ℕ) (ΔG : Mat m n) (ΔU : Lev m n r)
    (i₁ : I₁) (i₂ : I₂) :
    ∫ ω, cascadeBoltzmannDeriv x y p q mVec β s t N ΔG ΔU i₁ i₂ ω.1 ω.2
        ∂fullGaussianMeasure m n p q =
      β * BP ΔG ΔU i₁ i₂ * expectOuter p q (fun G U ↦ gamma01 x y p q mVec β s t G U i₁ i₂) +
        β * (s - 1) * (∑ p₂ : I₂, BP ΔG ΔU i₁ p₂ *
          expectOuter p q (fun G U ↦ gamma02 x y p q mVec β s t G U i₁ i₂ p₂)) -
        β * s * ∑ c : Fin (r + 1), if c.1 < N then
          (mVec c.castSucc - mVec c.succ) * ∑ p₁ : I₁, ∑ p₂ : I₂, BP ΔG ΔU p₁ p₂ *
            expectOuter p q (fun G U ↦ gammaPair x y p q mVec β s t c G U i₁ p₁ i₂ p₂)
        else 0 := by
  have h1B := (hasTailExpBound_cascadePowerProd_boltzmann x y p q mVec β s t i₁ i₂).const_mul
    (β * BP ΔG ΔU i₁ i₂)
  have h2p (p₂ : I₂) : HasTailExpBound 0 (fun G U ↦ BP ΔG ΔU i₁ p₂ *
      (CPP G U * ((IP G U i₁) ^ (s - 2) * BW G U i₁ i₂ * BW G U i₁ p₂))) :=
    ((hasTailExpBound_cascadePowerProd x y p q mVec β s t).mul
      (((hasTailExpBound_innerPartition_rpow x y β t i₁ (s - 2)).mul
        (hasTailExpBound_boltzmannWeight x y β t i₁ i₂)).mul
        (hasTailExpBound_boltzmannWeight x y β t i₁ p₂))).const_mul (BP ΔG ΔU i₁ p₂)
  have h2B := (HasTailExpBound.finset_sum Finset.univ fun p₂ _ ↦ h2p p₂).const_mul (β * (s - 1))
  have h3c (c : Fin (r + 1)) : HasTailExpBound 0 (fun G U ↦ if c.1 < N then
      (mVec c.castSucc - mVec c.succ) * ∑ p₁ : I₁, ∑ p₂ : I₂, BP ΔG ΔU p₁ p₂ *
        (CPP G U * ((IP G U i₁) ^ (s - 1) * BW G U i₁ i₂) *
          (RCh 0 c.1 (Nat.le_of_lt_succ c.2)
              (fun G' U' ↦ (IP G' U' p₁) ^ (s - 1) * BW G' U' p₁ p₂) G U /
            ζC c.1 (Nat.le_of_lt_succ c.2) G U)) else 0) := by
    by_cases hcN : c.1 < N
    · simp only [hcN, ↓reduceIte]
      exact (HasTailExpBound.finset_sum Finset.univ fun p₁ _ ↦
        HasTailExpBound.finset_sum Finset.univ fun p₂ _ ↦
          (hasTailExpBound_twoReplica_term x y p q mVec β s t c i₁ p₁ i₂ p₂).const_mul
            (BP ΔG ΔU p₁ p₂)).const_mul (mVec c.castSucc - mVec c.succ)
    · simp only [hcN, ↓reduceIte]; exact HasTailExpBound.const 0 0
  have h3B := (HasTailExpBound.finset_sum Finset.univ fun c _ ↦ h3c c).const_mul (β * s)
  simp_rw [cascadeBoltzmannDeriv_def]
  rw [integral_sub ((h1B.add h2B).integrable_full p q) (h3B.integrable_full p q),
    integral_add (h1B.add h2B |>.integrable_full p q |> fun _ ↦ h1B.integrable_full p q)
      (h2B.integrable_full p q),
    integral_const_mul, integral_cascadePowerProd_boltzmann,
    integral_const_mul, integral_finset_sum_eq _ Finset.univ
      (fun p₂ _ ↦ (h2p p₂).integrable_full p q),
    integral_const_mul, integral_finset_sum_eq _ Finset.univ
      (fun c _ ↦ (h3c c).integrable_full p q)]
  congr 2
  · congr 1; refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
    rw [integral_const_mul, integral_cascadePowerProd_sameRow]
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hcN : c.1 < N
    · simp only [hcN, ↓reduceIte]; rw [integral_const_mul, integral_finset_sum_eq _ Finset.univ
        fun p₁ _ ↦ (HasTailExpBound.finset_sum Finset.univ fun p₂ _ ↦
          (hasTailExpBound_twoReplica_term x y p q mVec β s t c i₁ p₁ i₂ p₂).const_mul
            (BP ΔG ΔU p₁ p₂)).integrable_full p q]
      congr 1; refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
      rw [integral_finset_sum_eq _ Finset.univ fun p₂ _ ↦
        ((hasTailExpBound_twoReplica_term x y p q mVec β s t c i₁ p₁ i₂ p₂).const_mul
          (BP ΔG ΔU p₁ p₂)).integrable_full p q]
      refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
      rw [integral_const_mul, integral_cascadePowerProd_twoReplica]
    · simp [hcN]

/-- Directional derivative of `cascadePowerProd * ((C^{(i₁)})^(s - 1) * A^{(i₁, i₂)})` along a
coupling-matrix perturbation `(G + ε • ΔG, U)` (active across all levels `c : Fin (r + 1)`). -/
theorem hasDerivAt_cascadePowerProd_boltzmann_matrix
    (hm0 : mVec 0 = 1) (hm_last : mVec (Fin.last (r + 1)) = 0)
    (hm_ne : ∀ j : Fin (r + 1), mVec j.castSucc ≠ 0)
    (G ΔG : Mat m n) (U : Lev m n r) (i₁ : I₁) (i₂ : I₂) (ε₀ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ CPP (G + ε • ΔG) U *
        ((IP (G + ε • ΔG) U i₁) ^ (s - 1) * BW (G + ε • ΔG) U i₁ i₂))
      (cascadeBoltzmannDeriv x y p q mVec β s t (r + 1) ΔG (0 : Lev m n r) i₁ i₂
        (G + ε₀ • ΔG) U) ε₀ := by
  have hU0 (ε : ℝ) : U + ε • (0 : Lev m n r) = U := by simp
  simpa only [hU0] using
    hasDerivAt_cascadePowerProd_boltzmann_cutoff x y p q mVec β s t hm0 hm_last hm_ne (r + 1)
      G ΔG U (0 : Lev m n r) (fun _ _ _ _ ↦ rfl) (fun c hc ↦ absurd c.2 hc) i₁ i₂ ε₀

/-- Full-product Gaussian expectation of `cascadeBoltzmannDeriv` for a coupling-matrix perturbation
`(ΔG, 0)`. -/
theorem integral_cascadeBoltzmannDeriv_matrix (ΔG : Mat m n) (i₁ : I₁) (i₂ : I₂) :
    ∫ ω, cascadeBoltzmannDeriv x y p q mVec β s t (r + 1) ΔG (0 : Lev m n r) i₁ i₂ ω.1 ω.2
        ∂fullGaussianMeasure m n p q =
      β * BP ΔG (0 : Lev m n r) i₁ i₂ *
          expectOuter p q (fun G U ↦ gamma01 x y p q mVec β s t G U i₁ i₂) +
        β * (s - 1) * (∑ p₂ : I₂, BP ΔG (0 : Lev m n r) i₁ p₂ *
          expectOuter p q (fun G U ↦ gamma02 x y p q mVec β s t G U i₁ i₂ p₂)) -
        β * s * ∑ c : Fin (r + 1), (mVec c.castSucc - mVec c.succ) *
          ∑ p₁ : I₁, ∑ p₂ : I₂, BP ΔG (0 : Lev m n r) p₁ p₂ *
            expectOuter p q (fun G U ↦ gammaPair x y p q mVec β s t c G U i₁ p₁ i₂ p₂) := by
  rw [integral_cascadeBoltzmannDeriv_cutoff]
  simp only [Fin.is_lt, ↓reduceIte]

/-- Directional derivative of `cascadePowerProd * ((C^{(i₁)})^(s - 1) * A^{(i₁, i₂)})` along a
single-level perturbation `(G, U + ε • Function.update 0 k₀ δu)` (active on levels `c ≤ k₀`). -/
theorem hasDerivAt_cascadePowerProd_boltzmann_update
    (hm0 : mVec 0 = 1) (hm_last : mVec (Fin.last (r + 1)) = 0)
    (hm_ne : ∀ j : Fin (r + 1), mVec j.castSucc ≠ 0)
    (k₀ : Fin (r + 1)) (G : Mat m n) (U : Lev m n r) (δu : LevelSample m n)
    (i₁ : I₁) (i₂ : I₂) (ε₀ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦
        CPP G (U + ε • Function.update (0 : Lev m n r) k₀ δu) *
          ((IP G (U + ε • Function.update (0 : Lev m n r) k₀ δu) i₁) ^ (s - 1) *
            BW G (U + ε • Function.update (0 : Lev m n r) k₀ δu) i₁ i₂))
      (cascadeBoltzmannDeriv x y p q mVec β s t (k₀.1 + 1) (0 : Mat m n)
        (Function.update (0 : Lev m n r) k₀ δu) i₁ i₂
        G (U + ε₀ • Function.update (0 : Lev m n r) k₀ δu)) ε₀ := by
  have hG0 (ε : ℝ) : G + ε • (0 : Mat m n) = G := by simp
  have hact (c : Fin (r + 1)) (hc : c.1 < k₀.1 + 1) (idx : Fin (r + 1)) (hidx : idx.1 < c.1) :
      Function.update (0 : Lev m n r) k₀ δu idx = 0 :=
    Function.update_of_ne (fun hEq ↦ by subst hEq; omega) _ _
  have hinact (c : Fin (r + 1)) (hc : ¬ c.1 < k₀.1 + 1) (ε₁ : ℝ) :
      HasDerivAt (fun ε : ℝ ↦ (ζC c.1 (Nat.le_of_lt_succ c.2) (G + ε • (0 : Mat m n))
        (U + ε • Function.update (0 : Lev m n r) k₀ δu)) ^
          (mVec c.succ / mVec c.castSucc - 1)) 0 ε₁ := by
    have hupd (ε : ℝ) : U + ε • Function.update (0 : Lev m n r) k₀ δu =
        Function.update U k₀ (U k₀ + ε • δu) := by
      funext j; by_cases hj : j = k₀
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    simp_rw [hG0, hupd]
    exact hasDerivAt_zetaCascade_rpow_update_of_lt x y p q mVec β s t (Nat.le_of_lt_succ c.2)
      (by omega : k₀.1 < c.1) G U δu _ ε₁
  simpa only [hG0] using
    hasDerivAt_cascadePowerProd_boltzmann_cutoff x y p q mVec β s t hm0 hm_last hm_ne (k₀.1 + 1)
      G (0 : Mat m n) U (Function.update (0 : Lev m n r) k₀ δu) hact hinact i₁ i₂ ε₀

/-- Full-product Gaussian expectation of `cascadeBoltzmannDeriv` for a single-level perturbation
`(0, Function.update 0 k₀ δu)`, restricting the two-replica sum to `c ≤ k₀`. -/
theorem integral_cascadeBoltzmannDeriv_update (k₀ : Fin (r + 1)) (δu : LevelSample m n)
    (i₁ : I₁) (i₂ : I₂) :
    ∫ ω, cascadeBoltzmannDeriv x y p q mVec β s t (k₀.1 + 1) (0 : Mat m n)
        (Function.update (0 : Lev m n r) k₀ δu) i₁ i₂
        ω.1 ω.2 ∂fullGaussianMeasure m n p q =
      β * BP (0 : Mat m n) (Function.update (0 : Lev m n r) k₀ δu) i₁ i₂ *
          expectOuter p q (fun G U ↦ gamma01 x y p q mVec β s t G U i₁ i₂) +
        β * (s - 1) * (∑ p₂ : I₂, BP (0 : Mat m n) (Function.update (0 : Lev m n r) k₀ δu) i₁ p₂ *
          expectOuter p q (fun G U ↦ gamma02 x y p q mVec β s t G U i₁ i₂ p₂)) -
        β * s * ∑ c : Fin (r + 1), if c ≤ k₀ then
          (mVec c.castSucc - mVec c.succ) *
            ∑ p₁ : I₁, ∑ p₂ : I₂, BP (0 : Mat m n) (Function.update (0 : Lev m n r) k₀ δu) p₁ p₂ *
              expectOuter p q (fun G U ↦ gammaPair x y p q mVec β s t c G U i₁ p₁ i₂ p₂)
        else 0 := by
  rw [integral_cascadeBoltzmannDeriv_cutoff]
  congr 2; refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [show (c.1 < k₀.1 + 1) ↔ c ≤ k₀ from ⟨fun h ↦ Fin.le_def.mpr (by omega),
    fun h ↦ Nat.lt_succ_of_le (Fin.le_def.mp h)⟩]

end MasterCascadeDeriv

end Papers.arxiv_2311_18092
