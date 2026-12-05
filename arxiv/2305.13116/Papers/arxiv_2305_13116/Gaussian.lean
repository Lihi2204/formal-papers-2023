module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine Hamdi, Deniz Gündüz, "The
   Rate-Distortion-Perception Trade-off with Side Information", arXiv:2305.13116 (v1),
   https://arxiv.org/abs/2305.13116. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13116.AchievabilityCode
public import Papers.arxiv_2305_13116.Converse
public import Papers.arxiv_2305_13116.RealismEquivalence
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.InformationTheory.KullbackLeibler.BlockGaussian
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.InformationTheory.KullbackLeibler.SoftCovering
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Bivariate Standard Gaussian Source and Squared-Error Distortion

This module formalizes the foundational objects and identities for the bivariate standard Gaussian
source (`\label{sec:gaussian}`, `\label{theorem:gaussian}`) of `arXiv:2305.13116v1`:

1. **Squared-error distortion and uniform integrability**: `sqDist`, `isDistortionMeasure_sqDist`,
   and `isUniformlyIntegrable_sqDist_gaussianReal` for `gaussianReal 0 1`.
2. **Bivariate standard Gaussian source**: `bivariateGaussianLaw`, its standard Gaussian
   marginals (`fst_bivariateGaussianLaw`, `snd_bivariateGaussianLaw`), mutual information
   `-2⁻¹ * log (1 - η ^ 2)` (`mutualInfoRV_bivariateGaussianLaw`), and expected squared-error
   distortion identities (`integral_sqDist_bivariateGaussianLaw`,
   `integral_sqDist_bivariateGaussianLaw_map_mul`,
   `integral_sqDist_bivariateGaussianLaw_map_sign`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set TauCeti.Probability
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2305_13116

section DistortionAndUI

/-- Squared-error distortion $d(x, y) = (x - y)^2$ on `ℝ`. -/
def sqDist (x y : ℝ) : ℝ := (x - y) ^ 2

theorem sqDist_def : sqDist = fun x y ↦ (x - y) ^ 2 := (rfl)

@[simp] theorem sqDist_apply (x y : ℝ) : sqDist x y = (x - y) ^ 2 := (rfl)

/-- Squared-error distortion is a valid distortion measure on `ℝ`. -/
theorem isDistortionMeasure_sqDist : IsDistortionMeasure sqDist :=
  (isDistortionMeasure_iff sqDist).mpr
    ⟨fun x y ↦ sq_nonneg (x - y), by rw [sqDist_def]; fun_prop⟩

private lemma integrable_pow_four_gaussianReal :
    Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 1) := by
  have h4 : Integrable (fun x : ℝ ↦ ‖(id : ℝ → ℝ) x‖ ^ 4) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 4).integrable_norm_pow (by norm_num)
  refine h4.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
  rfl

private lemma setLIntegral_sq_le_of_map_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {X : Ω → ℝ} (hX : Measurable X)
    (hPX : P.map X = gaussianReal 0 1) {B : Set Ω} (hB : MeasurableSet B)
    {M : ℝ} (hM : 0 < M) :
    ∫⁻ ω in B, ENNReal.ofReal (X ω ^ 2) ∂P ≤ ENNReal.ofReal M * P B + ENNReal.ofReal (3 / M) := by
  have hpt : ∀ ω : Ω, B.indicator (fun ω ↦ ENNReal.ofReal (X ω ^ 2)) ω ≤
      B.indicator (fun _ ↦ ENNReal.ofReal M) ω + ENNReal.ofReal (X ω ^ 4 / M) := by
    intro ω
    by_cases hω : ω ∈ B
    · simp only [Set.indicator_of_mem hω]
      by_cases hle : X ω ^ 2 ≤ M
      · exact le_add_of_le_of_nonneg (ENNReal.ofReal_le_ofReal hle) zero_le
      · push Not at hle
        have hq : X ω ^ 2 ≤ X ω ^ 4 / M := by
          rw [le_div_iff₀ hM]
          nlinarith [sq_nonneg (X ω)]
        exact le_add_of_nonneg_of_le zero_le (ENNReal.ofReal_le_ofReal hq)
    · simp [Set.indicator_of_notMem hω]
  have hfour : ∫⁻ ω, ENNReal.ofReal (X ω ^ 4 / M) ∂P = ENNReal.ofReal (3 / M) := by
    have hmap : ∫⁻ ω, ENNReal.ofReal (X ω ^ 4 / M) ∂P =
        ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 4 / M) ∂(gaussianReal 0 1) := by
      rw [← hPX, lintegral_map (by fun_prop) hX]
    have hint : Integrable (fun x : ℝ ↦ x ^ 4 / M) (gaussianReal 0 1) :=
      integrable_pow_four_gaussianReal.div_const M
    rw [hmap, ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x ↦ div_nonneg (by positivity) hM.le),
      integral_div]
    have hm4 := integral_sub_pow_four_gaussianReal 0 1
    simp only [sub_zero, NNReal.coe_one, one_pow, mul_one] at hm4
    rw [hm4]
  calc ∫⁻ ω in B, ENNReal.ofReal (X ω ^ 2) ∂P
      = ∫⁻ ω, B.indicator (fun ω ↦ ENNReal.ofReal (X ω ^ 2)) ω ∂P :=
        (lintegral_indicator hB _).symm
    _ ≤ ∫⁻ ω, (B.indicator (fun _ ↦ ENNReal.ofReal M) ω + ENNReal.ofReal (X ω ^ 4 / M)) ∂P :=
        lintegral_mono hpt
    _ = ∫⁻ ω, B.indicator (fun _ ↦ ENNReal.ofReal M) ω ∂P +
          ∫⁻ ω, ENNReal.ofReal (X ω ^ 4 / M) ∂P :=
        lintegral_add_right _ (by fun_prop)
    _ = ENNReal.ofReal M * P B + ENNReal.ofReal (3 / M) := by
        rw [lintegral_indicator hB, setLIntegral_const, hfour]

/-- Squared-error distortion is uniformly integrable under the standard normal law
`gaussianReal 0 1`. -/
theorem isUniformlyIntegrable_sqDist_gaussianReal :
    IsUniformlyIntegrable sqDist (gaussianReal 0 1) := by
  rw [isUniformlyIntegrable_iff]
  intro ε hε
  let M : ℝ := 24 / ε
  have hM : 0 < M := div_pos (by norm_num) hε
  refine ⟨ε / (8 * M), div_pos hε (by positivity), fun Ω _ P _ X Y hX hY hPX hPY B hB hPB ↦ ?_⟩
  have hpt : ∀ ω : Ω, ENNReal.ofReal (sqDist (X ω) (Y ω)) ≤
      ENNReal.ofReal 2 * ENNReal.ofReal (X ω ^ 2) +
        ENNReal.ofReal 2 * ENNReal.ofReal (Y ω ^ 2) := fun ω ↦ by
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by dsimp [sqDist]; nlinarith [sq_nonneg (X ω + Y ω)])
  have hX_le := setLIntegral_sq_le_of_map_gaussianReal P hX hPX hB hM
  have hY_le := setLIntegral_sq_le_of_map_gaussianReal P hY hPY hB hM
  have hMPB : ENNReal.ofReal M * P B ≤ ENNReal.ofReal (ε / 8) := by
    calc ENNReal.ofReal M * P B
        ≤ ENNReal.ofReal M * ENNReal.ofReal (ε / (8 * M)) :=
          mul_le_mul_of_nonneg_left hPB zero_le
      _ = ENNReal.ofReal (M * (ε / (8 * M))) := (ENNReal.ofReal_mul hM.le).symm
      _ = ENNReal.ofReal (ε / 8) := by congr 1; field_simp [hM.ne']
  have h3M : ENNReal.ofReal (3 / M) = ENNReal.ofReal (ε / 8) := by
    congr 1; dsimp [M]; field_simp [hε.ne']; ring
  have hX_le' : ∫⁻ ω in B, ENNReal.ofReal (X ω ^ 2) ∂P ≤
      ENNReal.ofReal (ε / 8) + ENNReal.ofReal (ε / 8) :=
    hX_le.trans (add_le_add hMPB h3M.le)
  have hY_le' : ∫⁻ ω in B, ENNReal.ofReal (Y ω ^ 2) ∂P ≤
      ENNReal.ofReal (ε / 8) + ENNReal.ofReal (ε / 8) :=
    hY_le.trans (add_le_add hMPB h3M.le)
  have hhalf : ENNReal.ofReal 2 * (ENNReal.ofReal (ε / 8) + ENNReal.ofReal (ε / 8)) ≤
      ENNReal.ofReal (ε / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc ∫⁻ ω in B, ENNReal.ofReal (sqDist (X ω) (Y ω)) ∂P
      ≤ ∫⁻ ω in B, (ENNReal.ofReal 2 * ENNReal.ofReal (X ω ^ 2) +
          ENNReal.ofReal 2 * ENNReal.ofReal (Y ω ^ 2)) ∂P :=
        setLIntegral_mono' hB fun ω _ ↦ hpt ω
    _ = ENNReal.ofReal 2 * ∫⁻ ω in B, ENNReal.ofReal (X ω ^ 2) ∂P +
          ENNReal.ofReal 2 * ∫⁻ ω in B, ENNReal.ofReal (Y ω ^ 2) ∂P := by
        rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
          lintegral_const_mul _ (by fun_prop)]
    _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal (ε / 8) + ENNReal.ofReal (ε / 8)) +
          ENNReal.ofReal 2 * (ENNReal.ofReal (ε / 8) + ENNReal.ofReal (ε / 8)) :=
        add_le_add (mul_le_mul_of_nonneg_left hX_le' zero_le)
          (mul_le_mul_of_nonneg_left hY_le' zero_le)
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hhalf hhalf
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

end DistortionAndUI

section BivariateGaussian

/-- Bivariate standard Gaussian source law $\mathcal{N}(0, \begin{pmatrix} 1 & \eta \\
\eta & 1 \end{pmatrix})$ on `ℝ × ℝ`. -/
def bivariateGaussianLaw (η : ℝ) : Measure (ℝ × ℝ) :=
  (multivariateGaussian 0 (Matrix.equicorr (Fin 2) η)).map
    fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)

theorem bivariateGaussianLaw_def (η : ℝ) :
    bivariateGaussianLaw η =
      (multivariateGaussian 0 (Matrix.equicorr (Fin 2) η)).map
        fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1) := (rfl)

instance instIsProbabilityMeasure_bivariateGaussianLaw (η : ℝ) :
    IsProbabilityMeasure (bivariateGaussianLaw η) := by
  rw [bivariateGaussianLaw_def]
  exact ⟨by rw [Measure.map_apply (by fun_prop) .univ, preimage_univ, measure_univ]⟩

private lemma posDef_equicorr_fin_two {η : ℝ} (hη : η ∈ Set.Ioo (-1) 1) :
    (Matrix.equicorr (Fin 2) η).PosDef := by
  refine Matrix.posDef_equicorr_of_mem_Ioo (by simp) ?_
  rw [Fintype.card_fin]
  norm_num
  exact hη

private def fin2MeasEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ where
  toFun x := (x 0, x 1)
  invFun p := WithLp.toLp 2 ![p.1, p.2]
  left_inv x := by
    ext i
    fin_cases i <;> rfl
  right_inv p := Prod.ext rfl rfl
  measurable_toFun :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.prodMk
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
  measurable_invFun := by
    have heq : (fun p : ℝ × ℝ ↦ WithLp.toLp 2 ![p.1, p.2]) =
        fun p ↦ p.1 • EuclideanSpace.single 0 1 + p.2 • EuclideanSpace.single 1 1 := by
      funext p
      ext i
      fin_cases i <;> simp
    change Measurable (fun p : ℝ × ℝ ↦ WithLp.toLp 2 ![p.1, p.2])
    rw [heq]
    fun_prop

private lemma bivariateGaussianLaw_map_linear {η : ℝ} (hη : η ∈ Set.Ioo (-1) 1) (a b : ℝ) :
    (bivariateGaussianLaw η).map (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) =
      gaussianReal 0 (a ^ 2 + 2 * η * a * b + b ^ 2).toNNReal := by
  have hS := (posDef_equicorr_fin_two hη).posSemidef
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]
  have hinner : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪q, x⟫) =
      fun x ↦ a * x 0 + b * x 1 := by
    ext x
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [q, mul_comm]
  have hquad : ⟪q, (Matrix.equicorr (Fin 2) η).toEuclideanLin q⟫ =
      a ^ 2 + 2 * η * a * b + b ^ 2 := by
    have hmul : ((Matrix.equicorr (Fin 2) η).toEuclideanLin q).ofLp =
        (Matrix.equicorr (Fin 2) η).mulVec q.ofLp := by
      simpa only [Matrix.toLin'_apply] using
        Matrix.ofLp_toLpLin (p := 2) (q := 2) (Matrix.equicorr (Fin 2) η) q
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]
    change ((Matrix.equicorr (Fin 2) η).toEuclideanLin q).ofLp 0 * q.ofLp 0 +
      ((Matrix.equicorr (Fin 2) η).toEuclideanLin q).ofLp 1 * q.ofLp 1 = _
    rw [hmul]
    simp [q, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.equicorr_apply]
    ring
  rw [bivariateGaussianLaw_def, Measure.map_map (by fun_prop) (by fun_prop),
    Function.comp_def, ← hinner, map_inner_multivariateGaussian 0 q hS, inner_zero_right, hquad]

/-- First marginal of `bivariateGaussianLaw η` is standard normal `gaussianReal 0 1`. -/
theorem fst_bivariateGaussianLaw {η : ℝ} (hη : η ∈ Set.Ioo (-1) 1) :
    (bivariateGaussianLaw η).fst = gaussianReal 0 1 := by
  rw [Measure.fst]
  have h1 : (Prod.fst : ℝ × ℝ → ℝ) = fun p ↦ 1 * p.1 + 0 * p.2 := by ext p; ring
  rw [h1, bivariateGaussianLaw_map_linear hη 1 0]
  simp

/-- Second marginal of `bivariateGaussianLaw η` is standard normal `gaussianReal 0 1`. -/
theorem snd_bivariateGaussianLaw {η : ℝ} (hη : η ∈ Set.Ioo (-1) 1) :
    (bivariateGaussianLaw η).snd = gaussianReal 0 1 := by
  rw [Measure.snd]
  have h1 : (Prod.snd : ℝ × ℝ → ℝ) = fun p ↦ 0 * p.1 + 1 * p.2 := by ext p; ring
  rw [h1, bivariateGaussianLaw_map_linear hη 0 1]
  simp

/-- Mutual information $I(X; Z) = -\frac{1}{2} \log(1 - \eta^2)$ of `bivariateGaussianLaw η`. -/
theorem mutualInfoRV_bivariateGaussianLaw {η : ℝ} (hη : η ∈ Set.Ioo (-1) 1) :
    mutualInfoRV Prod.fst Prod.snd (bivariateGaussianLaw η) =
      ENNReal.ofReal (-2⁻¹ * Real.log (1 - η ^ 2)) := by
  let U : Finset (Fin 2) := Finset.univ
  let eU : ↥U ≃ Fin 2 :=
    ⟨fun x ↦ x.1, fun i ↦ ⟨i, Finset.mem_univ i⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  let S : Matrix ↥U ↥U ℝ := (Matrix.equicorr (Fin 2) η).submatrix eU eU
  have hS : S.PosDef := (posDef_equicorr_fin_two hη).submatrix eU.injective
  let μ : Measure (EuclideanSpace ℝ ↥U) := multivariateGaussian 0 S
  let s : Finset (Fin 2) := {0}
  let φ : EuclideanSpace ℝ ↥U → ℝ × ℝ :=
    fun x ↦ (x ⟨0, Finset.mem_univ 0⟩, x ⟨1, Finset.mem_univ 1⟩)
  have hmap : μ.map φ = bivariateGaussianLaw η := by
    have hcomp := map_comp_multivariateGaussian (0 : EuclideanSpace ℝ ↥U) hS.posSemidef eU.symm
    have hsub : S.submatrix eU.symm eU.symm = Matrix.equicorr (Fin 2) η := by
      ext i j; simp [S, eU]
    have hm0 : (WithLp.toLp 2 fun k : Fin 2 ↦ (0 : EuclideanSpace ℝ ↥U) (eU.symm k)) = 0 := by
      ext k; rfl
    rw [hsub, hm0] at hcomp
    rw [bivariateGaussianLaw_def, ← hcomp, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
  let e₁ : EuclideanSpace ℝ ↥s ≃ᵐ ℝ :=
    { toFun := fun u ↦ u ⟨0, Finset.mem_singleton_self 0⟩
      invFun := fun r ↦ WithLp.toLp 2 fun _ ↦ r
      left_inv := fun u ↦ by
        ext ⟨i, hi⟩
        obtain rfl : i = 0 := Finset.mem_singleton.mp hi
        rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun :=
        (PiLp.continuous_apply 2 (fun _ : ↥s ↦ ℝ) ⟨0, Finset.mem_singleton_self 0⟩).measurable
      measurable_invFun := by
        have heq : (fun r : ℝ ↦ WithLp.toLp 2 (fun _ : ↥s ↦ r)) =
            fun r ↦ r • WithLp.toLp 2 (fun _ : ↥s ↦ (1 : ℝ)) := by
          funext r; ext i; simp
        change Measurable (fun r : ℝ ↦ WithLp.toLp 2 (fun _ : ↥s ↦ r))
        rw [heq]; fun_prop }
  have h1mem : (1 : Fin 2) ∈ sᶜ := by decide
  let e₂ : EuclideanSpace ℝ ↥sᶜ ≃ᵐ ℝ :=
    { toFun := fun v ↦ v ⟨1, h1mem⟩
      invFun := fun r ↦ WithLp.toLp 2 fun _ ↦ r
      left_inv := fun v ↦ by
        ext ⟨i, hi⟩
        have hi1 : i = 1 := by
          fin_cases i
          · exact absurd (Finset.mem_singleton_self 0) (Finset.mem_compl.mp hi)
          · rfl
        subst hi1; rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := (PiLp.continuous_apply 2 (fun _ : ↥sᶜ ↦ ℝ) ⟨1, h1mem⟩).measurable
      measurable_invFun := by
        have heq : (fun r : ℝ ↦ WithLp.toLp 2 (fun _ : ↥sᶜ ↦ r)) =
            fun r ↦ r • WithLp.toLp 2 (fun _ : ↥sᶜ ↦ (1 : ℝ)) := by
          funext r; ext i; simp
        change Measurable (fun r : ℝ ↦ WithLp.toLp 2 (fun _ : ↥sᶜ ↦ r))
        rw [heq]; fun_prop }
  let X_s : EuclideanSpace ℝ ↥U → EuclideanSpace ℝ ↥s :=
    EuclideanSpace.restrict₂ (Finset.subset_univ s)
  let X_sc : EuclideanSpace ℝ ↥U → EuclideanSpace ℝ ↥sᶜ :=
    EuclideanSpace.restrict₂ (Finset.subset_univ sᶜ)
  have hmi_eq : mutualInfoRV Prod.fst Prod.snd (bivariateGaussianLaw η) =
      mutualInfoRV X_s X_sc μ := by
    rw [← hmap, mutualInfoRV_def,
      Measure.map_map (measurable_fst.prodMk measurable_snd) (by fun_prop)]
    have hcomp_eq : (fun a : ℝ × ℝ ↦ (a.1, a.2)) ∘ φ =
        fun x ↦ (e₁ (X_s x), e₂ (X_sc x)) := by
      funext x
      ext <;> simp [φ, e₁, e₂, X_s, X_sc, EuclideanSpace.restrict₂_apply]
    rw [hcomp_eq, ← mutualInfoRV_def]
    refine le_antisymm
      (mutualInfoRV_comp_le (by fun_prop) (by fun_prop) e₁.measurable e₂.measurable) ?_
    have hinv := mutualInfoRV_comp_le (P := μ) (X := e₁ ∘ X_s) (Y := e₂ ∘ X_sc)
      (f := e₁.symm) (g := e₂.symm)
      (e₁.measurable.comp (by fun_prop)).aemeasurable
      (e₂.measurable.comp (by fun_prop)).aemeasurable
      e₁.symm.measurable e₂.symm.measurable
    simpa [Function.comp_def] using hinv
  have hblk_det : (Matrix.blockDiagOfPartition
      (fun i : ↥U ↦ decide (i.1 ∈ s)) S).det = 1 := by
    have h1 : Matrix.blockDiagOfPartition (fun i : ↥U ↦ decide (i.1 ∈ s)) S = 1 := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.blockDiagOfPartition_apply, S, eU, s, Matrix.equicorr_apply]
    rw [h1, Matrix.det_one]
  have hS_det : S.det = 1 - η ^ 2 := by
    rw [Matrix.det_submatrix_equiv_self eU (Matrix.equicorr (Fin 2) η), Matrix.det_equicorr]
    simp only [Fintype.card_fin]
    ring
  have hne_top : mutualInfoRV X_s X_sc μ ≠ ∞ := by
    rw [mutualInfoRV_block_multivariateGaussian 0 hS.posSemidef s]
    exact klDiv_multivariateGaussian_ne_top hS (hS.blockDiagOfPartition _)
  rw [hmi_eq, ← ENNReal.ofReal_toReal hne_top,
    toReal_mutualInfoRV_block_multivariateGaussian 0 hS s, hblk_det, hS_det, one_div,
    Real.log_inv]
  ring_nf

private lemma integrable_sqDist_mul_bivariateGaussianLaw {η : ℝ} (hη : η ∈ Set.Ioo (-1) 1)
    (s : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ sqDist p.1 (s * p.2)) (bivariateGaussianLaw η) := by
  let f : ℝ × ℝ → ℝ := fun p ↦ 1 * p.1 + (-s) * p.2
  have hf : Measurable f := by fun_prop
  have hcomp : (fun p : ℝ × ℝ ↦ sqDist p.1 (s * p.2)) = (fun x : ℝ ↦ x ^ 2) ∘ f := by
    ext p; dsimp [f, sqDist]; ring
  rw [hcomp]
  refine (integrable_map_measure (μ := bivariateGaussianLaw η) (f := f) (g := fun x : ℝ ↦ x ^ 2)
    (continuous_pow 2).aestronglyMeasurable hf.aemeasurable).mp ?_
  dsimp only [f]
  rw [bivariateGaussianLaw_map_linear hη 1 (-s)]
  simpa only [id_eq] using (memLp_id_gaussianReal 2).integrable_sq

private lemma integral_sqDist_mul_bivariateGaussianLaw {η s : ℝ} (hη : η ∈ Set.Ioo (-1) 1)
    (hs : s = 1 ∨ s = -1) :
    ∫ p : ℝ × ℝ, sqDist p.1 (s * p.2) ∂(bivariateGaussianLaw η) = 2 - 2 * s * η := by
  let f : ℝ × ℝ → ℝ := fun p ↦ 1 * p.1 + (-s) * p.2
  have hcomp : (fun p : ℝ × ℝ ↦ sqDist p.1 (s * p.2)) = fun p ↦ (f p) ^ 2 := by
    ext p; dsimp [f, sqDist]; ring
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hval : 1 ^ 2 + 2 * η * 1 * (-s) + (-s) ^ 2 = 2 - 2 * s * η := by
    linear_combination hs2
  have hnonneg : 0 ≤ 2 - 2 * s * η := by
    rcases hη with ⟨h1, h2⟩
    rcases hs with rfl | rfl <;> linarith
  rw [hcomp, ← integral_map (by fun_prop) (continuous_pow 2).aestronglyMeasurable,
    bivariateGaussianLaw_map_linear hη 1 (-s), integral_sq_gaussianReal, hval,
    Real.coe_toNNReal _ hnonneg]
  ring

/-- Expected squared-error distortion $\mathbb{E}[(X - Z)^2] = 2 - 2\eta$ under
`bivariateGaussianLaw η`. -/
theorem integral_sqDist_bivariateGaussianLaw {η : ℝ} (hη : η ∈ Set.Ioo (-1) 1) :
    ∫ p : ℝ × ℝ, sqDist p.1 p.2 ∂(bivariateGaussianLaw η) = 2 - 2 * η := by
  simpa using integral_sqDist_mul_bivariateGaussianLaw hη (Or.inl rfl)

/-- Expected squared-error distortion under `Y = s * Z` (`s ∈ {-1, 1}`) is `2 - 2 * s * η`. -/
theorem integral_sqDist_bivariateGaussianLaw_map_mul {η s : ℝ} (hη : η ∈ Set.Ioo (-1) 1)
    (hs : s = 1 ∨ s = -1) :
    ∫ p : ℝ × ℝ, sqDist p.1 p.2
        ∂((bivariateGaussianLaw η).map (fun p : ℝ × ℝ ↦ (p.1, s * p.2))) =
      2 - 2 * s * η := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ sqDist p.1 p.2) := isDistortionMeasure_sqDist.measurable
  rw [integral_map (by fun_prop) hm.aestronglyMeasurable]
  exact integral_sqDist_mul_bivariateGaussianLaw hη hs

/-- Expected squared-error distortion under `Y = sgn(η) * Z` is `2 - 2 * |η|`. -/
theorem integral_sqDist_bivariateGaussianLaw_map_sign {η : ℝ} (hη : η ∈ Set.Ioo (-1) 1) :
    let s : ℝ := if 0 ≤ η then 1 else -1
    ∫ p : ℝ × ℝ, sqDist p.1 p.2
        ∂((bivariateGaussianLaw η).map (fun p : ℝ × ℝ ↦ (p.1, s * p.2))) =
      2 - 2 * |η| := by
  intro s
  have hs : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> simp
  rw [integral_sqDist_bivariateGaussianLaw_map_mul hη hs]
  dsimp [s]
  split_ifs with h
  · rw [abs_of_nonneg h]; ring
  · rw [abs_of_neg (not_le.mp h)]; ring

end BivariateGaussian

end Papers.arxiv_2305_13116
