module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi,
   "Data-Dependent Generalization Bounds via Variable-Size Compressibility", arXiv:2303.05369,
   https://arxiv.org/abs/2303.05369, DOI: https://doi.org/10.1109/tit.2024.3414266. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05369.ApplicationsPAC

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Section 4.2 Gaussian PAC-Bayes Example and Lipschitz Distortion Criteria

Formalization of the continuous-parameter Gaussian toy example (`main.tex`, ll. 381–386) and
sufficient Lipschitz/bounded distortion criteria (`main.tex`, l. 392) from Section 4.2 of
*Data-dependent Generalization Bounds via Variable-Size Compressibility*
(`main.tex`).

## Main declarations

* `Papers.«arxiv-2303.05369».erratum_global_quadratic_lipschitz_const`: proof that global
  quadratic smoothness $|\ell(z, w) - \ell(z, \hat{w})| \le \mathfrak{L} \|w - \hat{w}\|^2$ on a
  normed space forces $\ell(z, \cdot)$ to be constant.
* `Papers.«arxiv-2303.05369».prob_genError_gaussian_toy_pacLossy`: fixed-$(\epsilon, \lambda)$
  Gaussian PAC-Bayes generalization bound derived from `prop_PAClossy_part1_on` under
  $2\mathfrak{L}$-Taylor smoothness.
* `Papers.«arxiv-2303.05369».prob_genError_gaussian_toy_bound`: closed-form `(1 / 3)`-power
  optimized Gaussian PAC-Bayes bound on bounded hypothesis norm `{s | ‖W s‖ ≤ R}`.
* `Papers.«arxiv-2303.05369».tailDistortionSet_of_lipschitz_bounded`,
  `Papers.«arxiv-2303.05369».tailExpDistortionSet_of_lipschitz_bounded`: repaired sufficient
  distortion criteria `∫ ρ ≤ ε / (4 * B * 𝔏 * lam)` for `tailDistortionSet` and
  `tailExpDistortionSet`.
* `Papers.«arxiv-2303.05369».exists_nontrivial_applicationsPACExamples_witness`: non-vacuity
  witness exercising all five Section 4.2 results on `EuclideanSpace ℝ (Fin 1)` and `Bool`.

## Source correspondence

* Gaussian toy example (`main.tex`, ll. 381–386):
  `erratum_global_quadratic_lipschitz_const`, `prob_genError_gaussian_toy_pacLossy`,
  `prob_genError_gaussian_toy_bound`.
* Lipschitz/bounded distortion criterion (`main.tex`, l. 392):
  `tailDistortionSet_of_lipschitz_bounded`, `tailExpDistortionSet_of_lipschitz_bounded`.
-/

public section

namespace Papers.arxiv_2303_05369

open MeasureTheory InformationTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

section Helpers

private lemma measurable_popRisk {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure Z) [SFinite μ] {ℓ : Z → W → ℝ} (hℓ : Measurable (Function.uncurry ℓ)) :
    Measurable (fun w : W ↦ popRisk μ ℓ w) := by
  simpa only [popRisk_def] using (hℓ.stronglyMeasurable.integral_prod_left (μ := μ)).measurable

private lemma measurable_empRisk_uncurry {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    {n : ℕ} {ℓ : Z → W → ℝ} (hℓ : Measurable (Function.uncurry ℓ)) :
    Measurable (Function.uncurry (empRisk (n := n) ℓ)) := by
  have heq : Function.uncurry (empRisk (n := n) ℓ) =
      fun p : (Fin n → Z) × W ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (p.1 i) p.2 := by
    ext ⟨s, w⟩; exact empRisk_def ℓ s w
  rw [heq]
  have hcoord : ∀ i : Fin n, Measurable (fun p : (Fin n → Z) × W ↦ (p.1 i, p.2)) :=
    fun i ↦ ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
  exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ hℓ.comp (hcoord i))

private lemma measurable_genError_uncurry {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    {n : ℕ} (μ : Measure Z) [SFinite μ] {ℓ : Z → W → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) :
    Measurable (Function.uncurry (genError (n := n) μ ℓ)) := by
  have heq : Function.uncurry (genError (n := n) μ ℓ) =
      fun p : (Fin n → Z) × W ↦ popRisk μ ℓ p.2 - empRisk ℓ p.1 p.2 := by
    ext ⟨s, w⟩; exact genError_def μ ℓ s w
  rw [heq]
  exact ((measurable_popRisk μ hℓ).comp measurable_snd).sub (measurable_empRisk_uncurry hℓ)

private lemma integrable_genError_of_hasSubgaussianMGF {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W] {n : ℕ} (hn : 1 ≤ n)
    {μ : Measure Z} [IsProbabilityMeasure μ] {ℓ : Z → W → ℝ} {σ : ℝ≥0}
    (hℓ : Measurable (Function.uncurry ℓ))
    (hsubG : ∀ w, HasSubgaussianMGF (fun z ↦ ℓ z w - popRisk μ ℓ w) (σ ^ 2) μ)
    (P : Measure (Fin n → Z)) [IsProbabilityMeasure P]
    (hPfst : P = Measure.pi fun _ : Fin n ↦ μ)
    (Q : Measure W) [IsProbabilityMeasure Q] (lam : ℝ) :
    Integrable (fun p : (Fin n → Z) × W ↦ Real.exp (lam * genError μ ℓ p.1 p.2)) (P.prod Q) := by
  have hmeas : StronglyMeasurable
      (fun p : (Fin n → Z) × W ↦ Real.exp (lam * genError μ ℓ p.1 p.2)) :=
    (measurable_const.mul (measurable_genError_uncurry μ hℓ)).exp.stronglyMeasurable
  rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun w ↦ ?_, ?_⟩
  · rw [hPfst]; exact (genError_hasSubgaussianMGF hn (hsubG w)).integrable_exp_mul lam
  · refine Integrable.mono' (integrable_const (Real.exp ((σ : ℝ) ^ 2 / n * lam ^ 2 / 2)))
      (hmeas.norm.prod_swap.integral_prod_right' (ν := P)).aestronglyMeasurable
      (ae_of_all _ fun w ↦ ?_)
    have heq_pos : ∫ s : Fin n → Z, ‖Real.exp (lam * genError μ ℓ s w)‖ ∂P =
        mgf (fun s : Fin n → Z ↦ genError μ ℓ s w) P lam := by
      rw [mgf]; refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      dsimp only; rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), heq_pos, hPfst]
    have hmgf := (genError_hasSubgaussianMGF hn (hsubG w)).mgf_le lam
    simpa [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast] using hmgf

private lemma lintegral_exp_genError_compProd_le {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W] {n : ℕ} (hn : 1 ≤ n)
    {μ : Measure Z} [IsProbabilityMeasure μ] {ℓ : Z → W → ℝ} {σ : ℝ≥0}
    (hℓ : Measurable (Function.uncurry ℓ))
    (hsubG : ∀ w, HasSubgaussianMGF (fun z ↦ ℓ z w - popRisk μ ℓ w) (σ ^ 2) μ)
    (P : Measure (Fin n → Z)) [IsProbabilityMeasure P]
    (hPfst : P = Measure.pi fun _ : Fin n ↦ μ)
    (Q : Measure W) [IsProbabilityMeasure Q] (lam : ℝ) :
    ENNReal.log (∫⁻ p : (Fin n → Z) × W,
        EReal.exp ((lam * genError μ ℓ p.1 p.2 : ℝ) : EReal) ∂(P ⊗ₘ Kernel.const _ Q)) ≤
      ((lam ^ 2 * (σ : ℝ) ^ 2 / (2 * n) : ℝ) : EReal) := by
  have hint := integrable_genError_of_hasSubgaussianMGF hn hℓ hsubG P hPfst Q lam
  have hexp_eq :
      (fun p : (Fin n → Z) × W ↦ EReal.exp ((lam * genError μ ℓ p.1 p.2 : ℝ) : EReal)) =
      fun p ↦ ENNReal.ofReal (Real.exp (lam * genError μ ℓ p.1 p.2)) := by
    ext p; rw [EReal.exp_coe]
  rw [Measure.compProd_const, hexp_eq,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    ENNReal.log_ofReal_of_pos (integral_exp_pos hint), EReal.coe_le_coe_iff]
  have hswap : ∫ p : (Fin n → Z) × W, Real.exp (lam * genError μ ℓ p.1 p.2) ∂(P.prod Q) =
      ∫ w : W, ∫ s : Fin n → Z, Real.exp (lam * genError μ ℓ s w) ∂P ∂Q :=
    integral_prod_symm _ hint
  have hpt : ∀ w : W, ∫ s : Fin n → Z, Real.exp (lam * genError μ ℓ s w) ∂P ≤
      Real.exp (lam ^ 2 * (σ : ℝ) ^ 2 / (2 * n)) := fun w ↦ by
    rw [hPfst]
    have hmgf := (genError_hasSubgaussianMGF hn (hsubG w)).mgf_le lam
    rw [mgf] at hmgf
    have hpar : (((σ ^ 2 / (n : ℝ≥0) : ℝ≥0) : ℝ) * lam ^ 2 / 2) =
        lam ^ 2 * (σ : ℝ) ^ 2 / (2 * n) := by
      rw [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast]; ring
    rwa [hpar] at hmgf
  have hInt_bound : ∫ w : W, ∫ s : Fin n → Z, Real.exp (lam * genError μ ℓ s w) ∂P ∂Q ≤
      Real.exp (lam ^ 2 * (σ : ℝ) ^ 2 / (2 * n)) := by
    simpa [integral_const, probReal_univ] using
      integral_mono_ae hint.integral_prod_right (integrable_const _) (ae_of_all _ hpt)
  rw [hswap]
  exact (Real.log_le_log (hswap ▸ integral_exp_pos hint) hInt_bound).trans (by rw [Real.log_exp])

private lemma map_compProd_comap_fst_proj' {S W Wh : Type*}
    [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace Wh]
    (ν : Measure (S × W)) [IsFiniteMeasure ν] (p : Kernel S Wh) [IsMarkovKernel p] :
    (ν ⊗ₘ p.comap Prod.fst measurable_fst).map (fun z : (S × W) × Wh ↦ (z.1.1, z.2)) =
      ν.fst ⊗ₘ p := by
  have hproj : Measurable (fun z : (S × W) × Wh ↦ (z.1.1, z.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  ext A hA
  rw [Measure.map_apply hproj hA, Measure.compProd_apply (hproj hA), Measure.compProd_apply hA,
    Measure.fst, lintegral_map (Kernel.measurable_kernel_prodMk_left hA) measurable_fst]
  exact lintegral_congr fun _ ↦ by rw [Kernel.comap_apply]; rfl

private lemma integrable_compProd_fst {S W Wh : Type*}
    [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace Wh]
    {μ3 : Measure ((S × W) × Wh)} {ν : Measure (S × W)}
    (hfst : μ3.map Prod.fst = ν) {h : S → W → ℝ} (hh : Integrable (Function.uncurry h) ν) :
    Integrable (fun z : (S × W) × Wh ↦ h z.1.1 z.1.2) μ3 := by
  have hm : Integrable (Function.uncurry h) (μ3.map Prod.fst) := by rwa [hfst]
  exact (integrable_map_measure hm.aestronglyMeasurable measurable_fst.aemeasurable).mp hm

private lemma integrable_compProd_proj13 {S W Wh : Type*}
    [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace Wh]
    {μ3 : Measure ((S × W) × Wh)} {ν' : Measure (S × Wh)}
    (h13 : μ3.map (fun z : (S × W) × Wh ↦ (z.1.1, z.2)) = ν')
    {g : S → Wh → ℝ} (hg : Integrable (Function.uncurry g) ν') :
    Integrable (fun z : (S × W) × Wh ↦ g z.1.1 z.2) μ3 := by
  have hproj : Measurable (fun z : (S × W) × Wh ↦ (z.1.1, z.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  have hm : Integrable (Function.uncurry g)
      (μ3.map fun z : (S × W) × Wh ↦ (z.1.1, z.2)) := by rwa [h13]
  exact (integrable_map_measure hm.aestronglyMeasurable hproj.aemeasurable).mp hm

end Helpers

section ErratumAndGaussian

/-- Global quadratic smoothness $|\ell(z, w) - \ell(z, \hat{w})| \le \mathfrak{L}\|w - \hat{w}\|^2$
on a normed vector space forces $\ell(z, \cdot)$ to be constant (`main.tex`, l. 382). -/
theorem erratum_global_quadratic_lipschitz_const {Z W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {ℓ : Z → W → ℝ} {𝔏 : ℝ}
    (hquad : ∀ z (w wh : W), |ℓ z w - ℓ z wh| ≤ 𝔏 * ‖w - wh‖ ^ 2)
    (z : Z) (w : W) : ℓ z w = ℓ z 0 := by
  have hle_eps : ∀ ε : ℝ, 0 < ε → |ℓ z w - ℓ z 0| ≤ ε := by
    intro ε hε
    obtain ⟨m, hm1, hm⟩ : ∃ m : ℕ, 1 ≤ m ∧ 𝔏 * ‖w‖ ^ 2 / (m : ℝ) < ε := by
      rcases le_or_gt (𝔏 * ‖w‖ ^ 2) 0 with h0 | hpos
      · exact ⟨1, le_rfl, (div_nonpos_of_nonpos_of_nonneg h0 (by positivity)).trans_lt hε⟩
      · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (div_pos hε hpos)
        refine ⟨m + 1, Nat.succ_pos _, ?_⟩
        rw [Nat.cast_add, Nat.cast_one]
        have hmul := mul_lt_mul_of_pos_left hm hpos
        rwa [mul_one_div, mul_div_cancel₀ _ hpos.ne'] at hmul
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    let x : ℕ → W := fun k ↦ ((k : ℝ) / m) • w
    have hx0 : x 0 = 0 := by simp [x]
    have hxm : x m = w := by simp [x, div_self hm_pos.ne']
    have htele : ℓ z w - ℓ z 0 = ∑ k ∈ Finset.range m, (ℓ z (x (k + 1)) - ℓ z (x k)) := by
      rw [← hxm, ← hx0, Finset.sum_range_sub (fun k ↦ ℓ z (x k))]
    have hsum : |ℓ z w - ℓ z 0| ≤
        ∑ k ∈ Finset.range m, |ℓ z (x (k + 1)) - ℓ z (x k)| := by
      rw [htele]; exact Finset.abs_sum_le_sum_abs _ _
    have hstep : ∀ k ∈ Finset.range m,
        |ℓ z (x (k + 1)) - ℓ z (x k)| ≤ 𝔏 * ‖w‖ ^ 2 / (m : ℝ) ^ 2 := fun k _ ↦ by
      refine (hquad z (x (k + 1)) (x k)).trans_eq ?_
      have hdiff : x (k + 1) - x k = ((1 : ℝ) / m) • w := by
        dsimp [x]; rw [← sub_smul]; congr 1; push_cast; ring
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
      ring
    have hbound : |ℓ z w - ℓ z 0| ≤ 𝔏 * ‖w‖ ^ 2 / m := by
      refine hsum.trans ((Finset.sum_le_sum hstep).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hm_pos.ne']
    exact hbound.trans hm.le
  have hle0 : |ℓ z w - ℓ z 0| ≤ 0 := le_of_forall_pos_le_add fun ε hε ↦ by
    simpa using hle_eps ε hε
  exact sub_eq_zero.1 (abs_nonpos_iff.1 hle0)

private lemma isPosDef_smul_one {d : ℕ} {v : ℝ} (hv : 0 < v) :
    (v • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
  Matrix.PosDef.one.smul hv

private lemma inner_smul_one_inv {d : ℕ} {v : ℝ} (hv : 0 < v) (m : EuclideanSpace ℝ (Fin d)) :
    ⟪m, ((v • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹).toEuclideanLin m⟫ = v⁻¹ * ‖m‖ ^ 2 := by
  have hinv : (v • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = v⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) :=
    Matrix.inv_eq_left_inv (by simp [hv.ne'])
  rw [hinv, map_smul, LinearMap.smul_apply,
    show (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin = LinearMap.id by simp,
    LinearMap.id_apply, inner_smul_right, real_inner_self_eq_norm_sq]

private lemma integral_norm_sq_multivariateGaussian_zero_smul_one {d : ℕ} {v : ℝ} (hv : 0 < v) :
    ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ^ 2 ∂(multivariateGaussian 0 (v • 1)) = v * d := by
  let G₀ : Measure (EuclideanSpace ℝ (Fin d)) := multivariateGaussian 0 (v • 1)
  have hLp2 : MemLp id 2 G₀ := IsGaussian.memLp_two_id
  have hpos : (v • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    (isPosDef_smul_one hv).posSemidef
  have hfun : (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ 2) =
      fun u ↦ ⟪u - 0, (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (u - 0)⟫ := by
    ext u
    rw [sub_zero, show (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin = LinearMap.id by simp,
      LinearMap.id_apply, real_inner_self_eq_norm_sq]
  have hint := InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add
    hLp2 Matrix.PosDef.one.isHermitian 0
  rw [← hfun] at hint
  rw [hint, ProbabilityTheory.integral_id_multivariateGaussian, sub_zero, map_zero,
    inner_zero_right, add_zero, Matrix.one_mul,
    TauCeti.Probability.covMatrix_multivariateGaussian 0 hpos, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, smul_eq_mul]

private lemma smooth_multivariateGaussian_expectation_bound {Z : Type*} [MeasurableSpace Z]
    {μ : Measure Z} [IsProbabilityMeasure μ]
    {d : ℕ} {ℓ : Z → EuclideanSpace ℝ (Fin d) → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) {σ : ℝ≥0}
    (hsubG : ∀ w, HasSubgaussianMGF (fun z ↦ ℓ z w - popRisk μ ℓ w) (σ ^ 2) μ)
    {𝔏 v : ℝ} (hv : 0 < v)
    (grad : Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hsmooth : ∀ z w u, |ℓ z (w + u) - ℓ z w - ⟪grad z w, u⟫| ≤ 𝔏 * ‖u‖ ^ 2)
    (hgrad_int : ∀ w, Integrable (fun z ↦ ‖grad z w‖) μ)
    {n : ℕ} (hn : 1 ≤ n) (s : Fin n → Z) (w : EuclideanSpace ℝ (Fin d)) :
    Integrable (genError μ ℓ s) (multivariateGaussian w (v • 1)) ∧
      |genError μ ℓ s w -
        ∫ wh, genError μ ℓ s wh ∂(multivariateGaussian w (v • 1))| ≤ 2 * 𝔏 * d * v := by
  let G₀ : Measure (EuclideanSpace ℝ (Fin d)) := multivariateGaussian 0 (v • 1)
  let Gw : Measure (EuclideanSpace ℝ (Fin d)) := multivariateGaussian w (v • 1)
  have hpos : (v • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    (isPosDef_smul_one hv).posSemidef
  have hGw_map : Gw = G₀.map (fun u ↦ w + u) := by
    have h := TauCeti.Probability.map_add_smul_multivariateGaussian 0 hpos w 1
    simpa [G₀, Gw] using h.symm
  have hG₀_Lp2 : MemLp id 2 G₀ := IsGaussian.memLp_two_id
  have hnorm2_int : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ 2) G₀ :=
    hG₀_Lp2.integrable_norm_pow (by norm_num)
  have hid_int : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ u) G₀ :=
    IsGaussian.integrable_id
  have hnorm1_int : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖) G₀ := hid_int.norm
  have hℓ_μ : ∀ w', Integrable (fun z ↦ ℓ z w') μ := fun w' ↦ by
    have h := (hsubG w').integrable.add (integrable_const (popRisk μ ℓ w'))
    refine h.congr (ae_of_all _ fun z ↦ ?_); dsimp only [Pi.add_apply]; ring
  have hpt_bound : ∀ z u, ‖ℓ z (w + u)‖ ≤ 𝔏 * ‖u‖ ^ 2 + |ℓ z w| + ‖grad z w‖ * ‖u‖ := by
    intro z u
    rw [Real.norm_eq_abs]
    have h1 := hsmooth z w u
    have h2 : |ℓ z w + ⟪grad z w, u⟫| ≤ |ℓ z w| + ‖grad z w‖ * ‖u‖ :=
      (abs_add_le _ _).trans (add_le_add le_rfl (abs_real_inner_le_norm _ _))
    have htri : |ℓ z (w + u)| ≤
        |ℓ z (w + u) - ℓ z w - ⟪grad z w, u⟫| + |ℓ z w + ⟪grad z w, u⟫| := by
      have heq : ℓ z (w + u) =
          (ℓ z (w + u) - ℓ z w - ⟪grad z w, u⟫) + (ℓ z w + ⟪grad z w, u⟫) := by ring
      conv_lhs => rw [heq]
      exact abs_add_le _ _
    linarith
  have hℓ_G₀ : ∀ z, Integrable (fun u ↦ ℓ z (w + u)) G₀ := fun z ↦ by
    have hm : AEStronglyMeasurable (fun u ↦ ℓ z (w + u)) G₀ :=
      (hℓ.comp (measurable_const.prodMk (measurable_const_add w))).aestronglyMeasurable
    have hdom := (hnorm2_int.const_mul 𝔏).add
      ((integrable_const |ℓ z w|).add (hnorm1_int.const_mul ‖grad z w‖))
    exact Integrable.mono' hdom hm (ae_of_all _ fun u ↦ by
      simpa only [Pi.add_apply] using (hpt_bound z u).trans_eq (add_assoc _ _ _))
  have hslice_bound : ∀ z, |ℓ z w - ∫ u, ℓ z (w + u) ∂G₀| ≤ 𝔏 * d * v := fun z ↦ by
    have hlin_int : Integrable (fun u ↦ ⟪grad z w, u⟫) G₀ :=
      (innerSL ℝ (grad z w)).integrable_comp hid_int
    have hlin_zero : ∫ u, ⟪grad z w, u⟫ ∂G₀ = 0 := by
      have hcomp : (fun u ↦ ⟪grad z w, u⟫) = fun u ↦ (innerSL ℝ (grad z w)) u := rfl
      rw [hcomp, (innerSL ℝ (grad z w)).integral_comp_comm hid_int,
        ProbabilityTheory.integral_id_multivariateGaussian, map_zero]
    have hsub1 : ∫ u, (ℓ z (w + u) - ℓ z w) ∂G₀ = ∫ u, ℓ z (w + u) ∂G₀ - ℓ z w := by
      rw [integral_sub (hℓ_G₀ z) (integrable_const _), integral_const, probReal_univ,
        smul_eq_mul, one_mul]
    have hsub2 : ∫ u, (ℓ z (w + u) - ℓ z w - ⟪grad z w, u⟫) ∂G₀ =
        ∫ u, (ℓ z (w + u) - ℓ z w) ∂G₀ - ∫ u, ⟪grad z w, u⟫ ∂G₀ :=
      integral_sub ((hℓ_G₀ z).sub (integrable_const _)) hlin_int
    have hdiff_eq : ∫ u, ℓ z (w + u) ∂G₀ - ℓ z w =
        ∫ u, (ℓ z (w + u) - ℓ z w - ⟪grad z w, u⟫) ∂G₀ := by
      rw [hsub2, hlin_zero, sub_zero, hsub1]
    rw [abs_sub_comm, hdiff_eq]
    refine abs_integral_le_integral_abs.trans ?_
    have hint_abs : Integrable (fun u ↦ |ℓ z (w + u) - ℓ z w - ⟪grad z w, u⟫|) G₀ :=
      (((hℓ_G₀ z).sub (integrable_const _)).sub hlin_int).abs
    have hmono := integral_mono hint_abs (hnorm2_int.const_mul 𝔏) (hsmooth z w)
    rw [integral_const_mul, integral_norm_sq_multivariateGaussian_zero_smul_one hv] at hmono
    exact hmono.trans_eq (by ring)
  have hprod_int :
      Integrable (fun p : Z × EuclideanSpace ℝ (Fin d) ↦ ℓ p.1 (w + p.2)) (μ.prod G₀) := by
    have hm : AEStronglyMeasurable
        (fun p : Z × EuclideanSpace ℝ (Fin d) ↦ ℓ p.1 (w + p.2)) (μ.prod G₀) :=
      (hℓ.comp
        (measurable_fst.prodMk ((measurable_const_add w).comp measurable_snd))).aestronglyMeasurable
    have hdom := ((hnorm2_int.const_mul 𝔏).comp_snd μ).add
      (((hℓ_μ w).abs.comp_fst G₀).add ((hgrad_int w).mul_prod hnorm1_int))
    exact Integrable.mono' hdom hm (ae_of_all _ fun p ↦ by
      simpa only [Pi.add_apply] using (hpt_bound p.1 p.2).trans_eq (add_assoc _ _ _))
  have hpop_G₀ : Integrable (fun u ↦ popRisk μ ℓ (w + u)) G₀ := by
    simpa only [popRisk_def] using hprod_int.integral_prod_right
  have hpop_bound : |popRisk μ ℓ w - ∫ u, popRisk μ ℓ (w + u) ∂G₀| ≤ 𝔏 * d * v := by
    have hswap : ∫ u, popRisk μ ℓ (w + u) ∂G₀ = ∫ z, (∫ u, ℓ z (w + u) ∂G₀) ∂μ := by
      simpa only [popRisk_def, Function.uncurry] using
        (integral_integral_swap (f := fun z u ↦ ℓ z (w + u)) hprod_int).symm
    have hslice_int : Integrable (fun z ↦ ∫ u, ℓ z (w + u) ∂G₀) μ :=
      hprod_int.integral_prod_left
    rw [hswap, popRisk_def, ← integral_sub (hℓ_μ w) hslice_int]
    refine abs_integral_le_integral_abs.trans ?_
    have hmono := integral_mono ((hℓ_μ w).sub hslice_int).abs (integrable_const (𝔏 * d * v))
      hslice_bound
    simpa [integral_const, probReal_univ] using hmono
  have hemp_G₀ : Integrable (fun u ↦ empRisk ℓ s (w + u)) G₀ := by
    have heq : (fun u ↦ empRisk ℓ s (w + u)) =
        fun u ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (s i) (w + u) := by
      ext u; exact empRisk_def ℓ s (w + u)
    rw [heq]
    exact (integrable_finsetSum Finset.univ fun i _ ↦ hℓ_G₀ (s i)).const_mul _
  have hemp_bound : |empRisk ℓ s w - ∫ u, empRisk ℓ s (w + u) ∂G₀| ≤ 𝔏 * d * v := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have heq_int : ∫ u, empRisk ℓ s (w + u) ∂G₀ =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ u, ℓ (s i) (w + u) ∂G₀ := by
      simp_rw [empRisk_def, integral_const_mul]
      rw [integral_finsetSum Finset.univ fun i _ ↦ hℓ_G₀ (s i)]
    rw [empRisk_def, heq_int, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    have hsum_le : |∑ i : Fin n, (ℓ (s i) w - ∫ u, ℓ (s i) (w + u) ∂G₀)| ≤
        ∑ _i : Fin n, (𝔏 * d * v) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hslice_bound (s i))
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hmul
    rwa [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at hmul
  have hgen_G₀ : Integrable (fun u ↦ genError μ ℓ s (w + u)) G₀ :=
    (hpop_G₀.sub hemp_G₀).congr (ae_of_all _ fun u ↦ (genError_def μ ℓ s (w + u)).symm)
  have hgen_meas : Measurable (genError μ ℓ s) :=
    (measurable_genError_uncurry μ hℓ).comp (measurable_const.prodMk measurable_id)
  have hgen_Gw : Integrable (genError μ ℓ s) Gw := by
    rw [hGw_map, integrable_map_measure hgen_meas.aestronglyMeasurable
      (measurable_const_add w).aemeasurable]
    exact hgen_G₀
  have hint_Gw : ∫ wh, genError μ ℓ s wh ∂Gw =
      ∫ u, popRisk μ ℓ (w + u) ∂G₀ - ∫ u, empRisk ℓ s (w + u) ∂G₀ := by
    rw [hGw_map, integral_map (measurable_const_add w).aemeasurable
      hgen_meas.aestronglyMeasurable]
    simpa only [Function.comp_apply, genError_def] using integral_sub hpop_G₀ hemp_G₀
  refine ⟨hgen_Gw, ?_⟩
  rw [hint_Gw, genError_def]
  have heq : (popRisk μ ℓ w - empRisk ℓ s w) -
      (∫ u, popRisk μ ℓ (w + u) ∂G₀ - ∫ u, empRisk ℓ s (w + u) ∂G₀) =
      (popRisk μ ℓ w - ∫ u, popRisk μ ℓ (w + u) ∂G₀) -
        (empRisk ℓ s w - ∫ u, empRisk ℓ s (w + u) ∂G₀) := by ring
  rw [heq]
  exact (abs_sub _ _).trans (by linarith [hpop_bound, hemp_bound])

/-- **Continuous-parameter Gaussian PAC-Bayes bound** (`main.tex`, ll. 381–386): for a
measurable deterministic algorithm `W : (Fin n → Z) → EuclideanSpace ℝ (Fin d)` (`1 ≤ d`), a
`σ`-sub-Gaussian loss `ℓ` satisfying $2\mathfrak{L}$-quadratic Taylor smoothness with integrable
gradient norm, and any fixed `0 < ε`, `0 < lam`, `0 < δ`, applying `prop_PAClossy_part1_on` with
posterior smoothing `p(s, π) = 𝓝(W s, v • I_d)` and prior `q = 𝓝(0, v • I_d)` at
`v = ε / (2 * 𝔏 * d * lam)` yields a non-vacuous generalization tail bound. -/
theorem prob_genError_gaussian_toy_pacLossy {Z : Type*} [MeasurableSpace Z]
    {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {μ : Measure Z} [IsProbabilityMeasure μ] {ℓ : Z → EuclideanSpace ℝ (Fin d) → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) {σ : ℝ≥0}
    (hsubG : ∀ w, HasSubgaussianMGF (fun z ↦ ℓ z w - popRisk μ ℓ w) (σ ^ 2) μ)
    {𝔏 : ℝ} (hL : 0 < 𝔏)
    (hsmooth : ∃ grad : Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      (∀ z w u, |ℓ z (w + u) - ℓ z w - (⟪grad z w, u⟫)| ≤ 𝔏 * ‖u‖ ^ 2) ∧
      (∀ w, Integrable (fun z ↦ ‖grad z w‖) μ))
    (W : (Fin n → Z) → EuclideanSpace ℝ (Fin d)) (hW : Measurable W)
    {δ ε lam : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hlam : 0 < lam) :
    (Measure.pi fun _ : Fin n ↦ μ)
        {s : Fin n → Z |
          𝔏 * d * ‖W s‖ ^ 2 / ε + lam * (σ : ℝ) ^ 2 / (2 * n) +
            (Real.log (1 / δ) + ε) / lam < genError μ ℓ s (W s)} ≤
      ENNReal.ofReal δ := by
  obtain ⟨grad, hsmooth_bd, hgrad_int⟩ := hsmooth
  let Wsp := EuclideanSpace ℝ (Fin d)
  let P : Measure (Fin n → Z) := Measure.pi fun _ : Fin n ↦ μ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let v : ℝ := ε / (2 * 𝔏 * d * lam)
  have hv : 0 < v := by positivity
  have hS : (v • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := isPosDef_smul_one hv
  let p : Kernel ((Fin n → Z) × ProbabilityMeasure Wsp) Wsp :=
    ⟨fun z ↦ multivariateGaussian (W z.1) (v • 1),
      measurable_multivariateGaussian.comp ((hW.comp measurable_fst).prodMk measurable_const)⟩
  have hp_markov : IsMarkovKernel p :=
    ⟨fun z ↦ inferInstanceAs (IsProbabilityMeasure (multivariateGaussian (W z.1) (v • 1)))⟩
  let q : Kernel (Fin n → Z) Wsp := Kernel.const _ (multivariateGaussian 0 (v • 1))
  let f : (Fin n → Z) → Wsp → ℝ := fun s w ↦ lam * genError μ ℓ s w
  have hf : Measurable (Function.uncurry f) :=
    measurable_const.mul (measurable_genError_uncurry μ hℓ)
  have hexp_le := lintegral_exp_genError_compProd_le hn hℓ hsubG P rfl
    (multivariateGaussian 0 (v • 1)) lam
  have hexp_ne_top :
      ∫⁻ x : (Fin n → Z) × Wsp, EReal.exp (f x.1 x.2 : EReal) ∂(P ⊗ₘ q) ≠ ⊤ := by
    intro htop
    have hle := hexp_le
    change ENNReal.log (∫⁻ x : (Fin n → Z) × Wsp, EReal.exp (f x.1 x.2 : EReal) ∂(P ⊗ₘ q)) ≤ _
      at hle
    rw [htop, ENNReal.log_top] at hle
    exact EReal.coe_ne_top _ (top_le_iff.1 hle)
  have hpac := prop_PAClossy_part1_on P hf hf p q hexp_ne_top (ε := ε) hδ
  refine (measure_mono ?_).trans hpac
  intro s hs
  dsimp only [Set.mem_ofPred_eq] at hs ⊢
  let π : ProbabilityMeasure Wsp := ⟨Measure.dirac (W s), inferInstance⟩
  have hgen_bd := smooth_multivariateGaussian_expectation_bound hℓ hsubG hv grad
    hsmooth_bd hgrad_int hn s (W s)
  have hint_f : Integrable (f s) (π : Measure Wsp) := by
    dsimp [π]; exact integrable_dirac eNorm_lt_top
  have hint_g : Integrable (f s) (p (s, π)) := hgen_bd.1.const_mul lam
  have hdist : ∫ w, f s w ∂(π : Measure Wsp) - ∫ wh, f s wh ∂(p (s, π)) ≤ ε := by
    change ∫ w, lam * genError μ ℓ s w ∂(Measure.dirac (W s)) -
        ∫ wh, lam * genError μ ℓ s wh ∂(multivariateGaussian (W s) (v • 1)) ≤ ε
    rw [integral_dirac, integral_const_mul, ← mul_sub]
    have h1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hgen_bd.2) hlam.le
    refine h1.trans_eq ?_
    dsimp [v]; field_simp [hL.ne', hd_pos.ne', hlam.ne']
  have hkl_ne_top : klDiv (p (s, π)) (q s) ≠ ⊤ :=
    InformationTheory.klDiv_multivariateGaussian_ne_top hS hS
  have hkl_val : (klDiv (p (s, π)) (q s)).toReal = lam * 𝔏 * d * ‖W s‖ ^ 2 / ε := by
    change (klDiv (multivariateGaussian (W s) (v • 1))
      (multivariateGaussian 0 (v • 1))).toReal = _
    rw [InformationTheory.toReal_klDiv_multivariateGaussian_same_cov (W s) 0 hS, zero_sub,
      map_neg, inner_neg_left, inner_neg_right, neg_neg, inner_smul_one_inv hv (W s)]
    dsimp [v]; field_simp [hL.ne', hd_pos.ne', hlam.ne', hε.ne']
  have hlogZ_le :
      (ENNReal.log
        (∫⁻ x : (Fin n → Z) × Wsp, EReal.exp (f x.1 x.2 : EReal) ∂(P ⊗ₘ q))).toReal ≤
        lam ^ 2 * (σ : ℝ) ^ 2 / (2 * n) := by
    have hle := hexp_le
    change ENNReal.log (∫⁻ x : (Fin n → Z) × Wsp, EReal.exp (f x.1 x.2 : EReal) ∂(P ⊗ₘ q)) ≤ _
      at hle
    have hpos_int :
        0 < ∫⁻ x : (Fin n → Z) × Wsp, EReal.exp (f x.1 x.2 : EReal) ∂(P ⊗ₘ q) := by
      by_contra! h0
      obtain ⟨x, hx⟩ := ((lintegral_eq_zero_iff hf.coe_real_ereal.ereal_exp).1
        (nonpos_iff_eq_zero.1 h0)).exists
      simp only [Pi.zero_apply, EReal.exp_coe, ENNReal.ofReal_eq_zero] at hx
      exact (Real.exp_pos _).not_ge hx
    rw [ENNReal.log_pos_real hpos_int.ne' hexp_ne_top, EReal.toReal_coe] at ⊢
    rw [ENNReal.log_pos_real hpos_int.ne' hexp_ne_top, EReal.coe_le_coe_iff] at hle
    exact hle
  refine ⟨π, hint_f, hint_g, hdist, hkl_ne_top, ?_⟩
  have hf_dirac : f s (W s) = lam * genError μ ℓ s (W s) := rfl
  change (klDiv (p (s, π)) (q s)).toReal +
    (ENNReal.log
      (∫⁻ x : (Fin n → Z) × Wsp, EReal.exp (f x.1 x.2 : EReal) ∂(P ⊗ₘ q))).toReal +
    Real.log (1 / δ) + ε < ∫ w, f s w ∂(Measure.dirac (W s))
  rw [hkl_val, integral_dirac, hf_dirac]
  have hmul_lt := mul_lt_mul_of_pos_left hs hlam
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrhs : lam * (𝔏 * d * ‖W s‖ ^ 2 / ε + lam * (σ : ℝ) ^ 2 / (2 * n) +
      (Real.log (1 / δ) + ε) / lam) =
      lam * 𝔏 * d * ‖W s‖ ^ 2 / ε + lam ^ 2 * (σ : ℝ) ^ 2 / (2 * n) +
        Real.log (1 / δ) + ε := by
    field_simp [hlam.ne', hε.ne', hn_pos.ne']; ring
  linarith

/-- **Optimized closed-form Gaussian PAC-Bayes bound on bounded norm** (`main.tex`, ll. 381–386):
on `{s | ‖W s‖ ≤ R}` for any deterministic radius `R > 0`, optimizing `ε = √(𝔏 d lam R²)` and
`lam = (𝔏 d R² / (σ² / (2n))²) ^ (1 / 3)` in `prob_genError_gaussian_toy_pacLossy` gives a
closed-form `(1 / 3)`-power generalization bound (repairing `main.tex` ll. 384–386). -/
theorem prob_genError_gaussian_toy_bound {Z : Type*} [MeasurableSpace Z]
    {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {μ : Measure Z} [IsProbabilityMeasure μ] {ℓ : Z → EuclideanSpace ℝ (Fin d) → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) {σ : ℝ≥0} (hσ : 0 < σ)
    (hsubG : ∀ w, HasSubgaussianMGF (fun z ↦ ℓ z w - popRisk μ ℓ w) (σ ^ 2) μ)
    {𝔏 : ℝ} (hL : 0 < 𝔏)
    (hsmooth : ∃ grad : Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      (∀ z w u, |ℓ z (w + u) - ℓ z w - (⟪grad z w, u⟫)| ≤ 𝔏 * ‖u‖ ^ 2) ∧
      (∀ w, Integrable (fun z ↦ ‖grad z w‖) μ))
    (W : (Fin n → Z) → EuclideanSpace ℝ (Fin d)) (hW : Measurable W)
    {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n ↦ μ)
        {s : Fin n → Z |
          ‖W s‖ ≤ R ∧
          3 * (𝔏 * d * R ^ 2 * (σ : ℝ) ^ 2 / (2 * n)) ^ (1 / 3 : ℝ) +
            Real.log (1 / δ) *
              (((σ : ℝ) ^ 2 / (2 * n)) ^ 2 / (𝔏 * d * R ^ 2)) ^ (1 / 3 : ℝ) <
            genError μ ℓ s (W s)} ≤
      ENNReal.ofReal δ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hσ_pos : (0 : ℝ) < σ := NNReal.coe_pos.mpr hσ
  let A : ℝ := 𝔏 * d * R ^ 2
  let B : ℝ := (σ : ℝ) ^ 2 / (2 * n)
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  let lam : ℝ := (A / B ^ 2) ^ (1 / 3 : ℝ)
  have hlam : 0 < lam := Real.rpow_pos_of_pos (div_pos hA (sq_pos_of_pos hB)) _
  let ε : ℝ := Real.sqrt (A * lam)
  have hε : 0 < ε := Real.sqrt_pos.2 (mul_pos hA hlam)
  have hpac := prob_genError_gaussian_toy_pacLossy hn hd hℓ hsubG hL hsmooth W hW hδ hε hlam
  refine (measure_mono ?_).trans hpac
  intro s ⟨hWR, hlt⟩
  dsimp only [Set.mem_ofPred_eq] at hlt ⊢
  have hsq : ‖W s‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hWR 2
  have hfirst : 𝔏 * d * ‖W s‖ ^ 2 / ε ≤ A / ε :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) hε.le
  have hterm12 : A / ε + ε / lam = 2 * (A * B) ^ (1 / 3 : ℝ) := by
    have h12 : A / ε + ε / lam = 2 * Real.sqrt (A / lam) := by
      have hε_eq : ε = Real.sqrt (A / lam) * lam := by
        calc ε = Real.sqrt (A * lam) := rfl
          _ = Real.sqrt ((A / lam) * lam ^ 2) := by
            congr 1; field_simp [hlam.ne']
          _ = Real.sqrt (A / lam) * Real.sqrt (lam ^ 2) :=
            Real.sqrt_mul (div_nonneg hA.le hlam.le) _
          _ = Real.sqrt (A / lam) * lam := by rw [Real.sqrt_sq hlam.le]
      rw [hε_eq, mul_div_cancel_right₀ _ hlam.ne']
      have hspos : 0 < Real.sqrt (A / lam) := Real.sqrt_pos.2 (div_pos hA hlam)
      have hdiv : A / (Real.sqrt (A / lam) * lam) = Real.sqrt (A / lam) := by
        rw [div_eq_iff (mul_pos hspos hlam).ne']
        calc A = (A / lam) * lam := (div_mul_cancel₀ A hlam.ne').symm
          _ = (Real.sqrt (A / lam) * Real.sqrt (A / lam)) * lam := by
            rw [Real.mul_self_sqrt (div_nonneg hA.le hlam.le)]
          _ = Real.sqrt (A / lam) * (Real.sqrt (A / lam) * lam) := by ring
      rw [hdiv]; ring
    rw [h12, Real.sqrt_eq_rpow]
    have hlam_eq : lam = A ^ (1 / 3 : ℝ) / B ^ (2 / 3 : ℝ) := by
      dsimp [lam]
      rw [Real.div_rpow hA.le (sq_nonneg B), ← Real.rpow_natCast B 2, ← Real.rpow_mul hB.le]
      norm_num
    have hpow : (A / lam) ^ (1 / 2 : ℝ) = (A * B) ^ (1 / 3 : ℝ) := by
      rw [Real.div_rpow hA.le hlam.le, hlam_eq,
        Real.div_rpow (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg hB.le _),
        ← Real.rpow_mul hA.le, ← Real.rpow_mul hB.le, div_div_eq_mul_div,
        mul_div_right_comm, ← Real.rpow_sub hA, Real.mul_rpow hA.le hB.le]
      norm_num
    rw [hpow]
  have hterm3 : lam * B = (A * B) ^ (1 / 3 : ℝ) := by
    dsimp [lam]
    rw [Real.div_rpow hA.le (sq_nonneg B), ← Real.rpow_natCast B 2, ← Real.rpow_mul hB.le,
      div_mul_eq_mul_div, mul_div_assoc, Real.mul_rpow hA.le hB.le]
    congr 1
    calc B / B ^ ((2 : ℕ) * (1 / 3 : ℝ))
        = B ^ (1 : ℝ) / B ^ ((2 : ℕ) * (1 / 3 : ℝ)) := by rw [Real.rpow_one]
      _ = B ^ (1 - (2 : ℕ) * (1 / 3 : ℝ)) := (Real.rpow_sub hB _ _).symm
      _ = B ^ (1 / 3 : ℝ) := by norm_num
  have hterm4 : Real.log (1 / δ) / lam = Real.log (1 / δ) * (B ^ 2 / A) ^ (1 / 3 : ℝ) := by
    rw [div_eq_mul_inv]; congr 1
    dsimp [lam]
    rw [Real.div_rpow hA.le (sq_nonneg B), Real.div_rpow (sq_nonneg B) hA.le, inv_div]
  have hrhs_eq : A / ε + lam * B + (Real.log (1 / δ) + ε) / lam =
      3 * (𝔏 * d * R ^ 2 * (σ : ℝ) ^ 2 / (2 * n)) ^ (1 / 3 : ℝ) +
        Real.log (1 / δ) *
          (((σ : ℝ) ^ 2 / (2 * n)) ^ 2 / (𝔏 * d * R ^ 2)) ^ (1 / 3 : ℝ) := by
    have heq1 : A / ε + lam * B + (Real.log (1 / δ) + ε) / lam =
        (A / ε + ε / lam) + lam * B + Real.log (1 / δ) / lam := by ring
    rw [heq1, hterm12, hterm3, hterm4]
    have hAB : A * B = 𝔏 * d * R ^ 2 * (σ : ℝ) ^ 2 / (2 * n) := by dsimp [A, B]; ring
    rw [hAB]; ring
  have hlamB : lam * B = lam * (σ : ℝ) ^ 2 / (2 * n) := by dsimp [B]; ring
  linarith [hfirst, hlt, hrhs_eq, hlamB]

end ErratumAndGaussian

section LipschitzDistortion

private lemma genError_sq_sub_le_of_lipschitz_bounded {Z W Wh : Type*}
    [MeasurableSpace Z] [MeasurableSpace W]
    {n : ℕ} (hn : 1 ≤ n) {μ : Measure Z} [IsProbabilityMeasure μ]
    {ℓ : Z → W → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    {B 𝔏 lam : ℝ} (hB : 0 < B) (hlam : 0 < lam)
    (hℓ_bound : ∀ z w, ℓ z w ∈ Set.Icc 0 B)
    (toW : Wh → W) {ρ : W → Wh → ℝ}
    (hLip : ∀ z w wh, |ℓ z w - ℓ z (toW wh)| ≤ 𝔏 * ρ w wh)
    (s : Fin n → Z) (w : W) (wh : Wh) :
    lam * genError μ ℓ s w ^ 2 - lam * genError μ ℓ s (toW wh) ^ 2 ≤
      4 * B * 𝔏 * lam * ρ w wh := by
  have ha_bd : |genError μ ℓ s w| ≤ B := by
    have h := abs_genError_le_of_mem_Icc (μ := μ) hn
      (hℓ.comp measurable_prodMk_right).aemeasurable
      (ae_of_all _ fun z ↦ hℓ_bound z w) (fun i ↦ hℓ_bound (s i) w)
    simpa only [sub_zero] using h
  have hb_bd : |genError μ ℓ s (toW wh)| ≤ B := by
    have h := abs_genError_le_of_mem_Icc (μ := μ) hn
      (hℓ.comp measurable_prodMk_right).aemeasurable
      (ae_of_all _ fun z ↦ hℓ_bound z (toW wh)) (fun i ↦ hℓ_bound (s i) (toW wh))
    simpa only [sub_zero] using h
  have hℓ_int : ∀ w', Integrable (fun z ↦ ℓ z w') μ := fun w' ↦
    Integrable.of_mem_Icc 0 B (hℓ.comp measurable_prodMk_right).aemeasurable
      (ae_of_all _ fun z ↦ hℓ_bound z w')
  have hpop_diff : |popRisk μ ℓ w - popRisk μ ℓ (toW wh)| ≤ 𝔏 * ρ w wh := by
    rw [popRisk_def, popRisk_def, ← integral_sub (hℓ_int w) (hℓ_int (toW wh))]
    refine abs_integral_le_integral_abs.trans ?_
    have hmono := integral_mono ((hℓ_int w).sub (hℓ_int (toW wh))).abs
      (integrable_const (𝔏 * ρ w wh)) (fun z ↦ hLip z w wh)
    simpa [integral_const, probReal_univ] using hmono
  have hemp_diff : |empRisk ℓ s w - empRisk ℓ s (toW wh)| ≤ 𝔏 * ρ w wh := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [empRisk_def, empRisk_def, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    have hsum : |∑ i : Fin n, (ℓ (s i) w - ℓ (s i) (toW wh))| ≤ ∑ _i : Fin n, (𝔏 * ρ w wh) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hLip (s i) w wh)
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hmul
    rwa [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at hmul
  have hgen_diff : |genError μ ℓ s w - genError μ ℓ s (toW wh)| ≤ 2 * 𝔏 * ρ w wh := by
    have heq : genError μ ℓ s w - genError μ ℓ s (toW wh) =
        (popRisk μ ℓ w - popRisk μ ℓ (toW wh)) - (empRisk ℓ s w - empRisk ℓ s (toW wh)) := by
      simp only [genError_def]; ring
    rw [heq]
    exact (abs_sub _ _).trans (by linarith [hpop_diff, hemp_diff])
  have hsum_bd : |genError μ ℓ s w + genError μ ℓ s (toW wh)| ≤ 2 * B :=
    (abs_add_le _ _).trans (by linarith [ha_bd, hb_bd])
  have hsq : |genError μ ℓ s w ^ 2 - genError μ ℓ s (toW wh) ^ 2| ≤ 4 * B * 𝔏 * ρ w wh := by
    rw [sq_sub_sq, abs_mul]
    exact (mul_le_mul hsum_bd hgen_diff (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [← mul_sub]
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hsq) hlam.le).trans_eq (by ring)

/-- **Sufficient distortion criterion for `tailDistortionSet`** (`main.tex`, l. 392, repaired):
for `[0, B]`-bounded `𝔏`-Lipschitz losses, `f(s, w) = lam * gen(s, w)²`, and `ν ∈ fDeltaSet`,
an expected distortion `∫ ρ ≤ ε / (4 B 𝔏 lam)` implies `p ∈ tailDistortionSet ν Δ g ε`. -/
theorem tailDistortionSet_of_lipschitz_bounded {Z W Wh : Type*}
    [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace Wh]
    {n : ℕ} (hn : 1 ≤ n)
    {μ : Measure Z} [IsProbabilityMeasure μ] {ℓ : Z → W → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ))
    {B 𝔏 lam ε : ℝ} (hB : 0 < B) (hL : 0 < 𝔏) (hlam : 0 < lam)
    (hℓ_bound : ∀ z w, ℓ z w ∈ Set.Icc 0 B)
    (toW : Wh → W) (htoW : Measurable toW) {ρ : W → Wh → ℝ}
    (hLip : ∀ z w wh, |ℓ z w - ℓ z (toW wh)| ≤ 𝔏 * ρ w wh)
    {P ν : Measure ((Fin n → Z) × W)} {Δ : (Fin n → Z) → W → ℝ} {δ : ℝ}
    (hν : ν ∈ fDeltaSet P δ (fun s w ↦ lam * genError μ ℓ s w ^ 2) Δ)
    (hΔ_int : Integrable (Function.uncurry Δ) ν)
    (p : Kernel (Fin n → Z) Wh) [IsMarkovKernel p]
    (hρ_int : Integrable (fun z : ((Fin n → Z) × W) × Wh ↦ ρ z.1.2 z.2)
      (ν ⊗ₘ p.comap Prod.fst measurable_fst))
    (hρ_le : ∫ z : ((Fin n → Z) × W) × Wh, ρ z.1.2 z.2
        ∂(ν ⊗ₘ p.comap Prod.fst measurable_fst) ≤ ε / (4 * B * 𝔏 * lam)) :
    p ∈ tailDistortionSet ν Δ (fun s wh ↦ lam * genError μ ℓ s (toW wh) ^ 2) ε := by
  have : IsProbabilityMeasure ν := (mem_fDeltaSet_iff.1 hν).1
  let μ3 : Measure (((Fin n → Z) × W) × Wh) := ν ⊗ₘ p.comap Prod.fst measurable_fst
  have hgen_meas : Measurable (Function.uncurry (genError (n := n) μ ℓ)) :=
    measurable_genError_uncurry μ hℓ
  have hg_meas : Measurable (fun z : (Fin n → Z) × Wh ↦ lam * genError μ ℓ z.1 (toW z.2) ^ 2) :=
    measurable_const.mul
      ((hgen_meas.comp (measurable_fst.prodMk (htoW.comp measurable_snd))).pow_const 2)
  have hg_bd : ∀ s wh, ‖lam * genError μ ℓ s (toW wh) ^ 2‖ ≤ lam * B ^ 2 := fun s wh ↦ by
    have h := abs_genError_le_of_mem_Icc (μ := μ) hn
      (hℓ.comp measurable_prodMk_right).aemeasurable
      (ae_of_all _ fun z ↦ hℓ_bound z (toW wh)) (fun i ↦ hℓ_bound (s i) (toW wh))
    rw [sub_zero] at h
    rw [Real.norm_of_nonneg (mul_nonneg hlam.le (sq_nonneg _)), ← sq_abs (genError μ ℓ s (toW wh))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h 2) hlam.le
  have hg_int_fst : Integrable (Function.uncurry fun s wh ↦ lam * genError μ ℓ s (toW wh) ^ 2)
      (ν.fst ⊗ₘ p) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable (lam * B ^ 2)
      (ae_of_all _ fun z ↦ hg_bd z.1 z.2)
  have hfst : μ3.map Prod.fst = ν := Measure.fst_compProd ν _
  have hΔ_int3 := integrable_compProd_fst hfst hΔ_int
  have h13 : μ3.map (fun z : ((Fin n → Z) × W) × Wh ↦ (z.1.1, z.2)) = ν.fst ⊗ₘ p :=
    map_compProd_comap_fst_proj' ν p
  have hg_int3 := integrable_compProd_proj13 h13 hg_int_fst
  have hsub_int3 : Integrable (fun z : ((Fin n → Z) × W) × Wh ↦
      Δ z.1.1 z.1.2 - lam * genError μ ℓ z.1.1 (toW z.2) ^ 2) μ3 :=
    hΔ_int3.sub hg_int3
  refine mem_tailDistortionSet_iff.mpr ⟨inferInstance, hsub_int3, hΔ_int, hg_int_fst, ?_⟩
  have hΔ_ae_ν : ∀ᵐ q ∂ν, Δ q.1 q.2 < lam * genError μ ℓ q.1 q.2 ^ 2 :=
    (mem_fDeltaSet_iff.1 hν).2.2
  have hΔ_ae_μ3 : ∀ᵐ z ∂μ3, Δ z.1.1 z.1.2 < lam * genError μ ℓ z.1.1 z.1.2 ^ 2 :=
    ae_of_ae_map measurable_fst.aemeasurable (hfst.symm ▸ hΔ_ae_ν)
  have hpt_ae : ∀ᵐ z ∂μ3,
      Δ z.1.1 z.1.2 - lam * genError μ ℓ z.1.1 (toW z.2) ^ 2 ≤
        4 * B * 𝔏 * lam * ρ z.1.2 z.2 := by
    refine hΔ_ae_μ3.mono fun z hz ↦ ?_
    have hdiff := genError_sq_sub_le_of_lipschitz_bounded (μ := μ) (ρ := ρ) hn hℓ hB hlam
      hℓ_bound toW hLip z.1.1 z.1.2 z.2
    linarith
  have hmono := integral_mono_ae hsub_int3 (hρ_int.const_mul (4 * B * 𝔏 * lam)) hpt_ae
  rw [integral_const_mul] at hmono
  have hmul := mul_le_mul_of_nonneg_left hρ_le (by positivity : 0 ≤ 4 * B * 𝔏 * lam)
  refine hmono.trans (hmul.trans_eq ?_)
  field_simp [hB.ne', hL.ne', hlam.ne']

/-- **Sufficient distortion criterion for `tailExpDistortionSet`** (`main.tex`, l. 392,
repaired): in the `prop:PAClossy` Part i setup with `f(s, w) = lam * gen(s, w)²` and
`ν ∈ fSupportSet`, any coupling `γ` with `(S × W)`-marginal `ν ⊗ₘ probMeasureKernel π hπ` and
`(S × Wh)`-marginal `ν ⊗ₘ p` satisfying `∫ ρ dγ ≤ ε / (4 B 𝔏 lam)` yields
`p ∈ tailExpDistortionSet ν π Δ g ε`. -/
theorem tailExpDistortionSet_of_lipschitz_bounded {Z W Wh : Type*}
    [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace Wh]
    {n : ℕ} (hn : 1 ≤ n)
    {μ : Measure Z} [IsProbabilityMeasure μ] {ℓ : Z → W → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ))
    {B 𝔏 lam ε : ℝ} (hB : 0 < B) (hL : 0 < 𝔏) (hlam : 0 < lam)
    (hℓ_bound : ∀ z w, ℓ z w ∈ Set.Icc 0 B)
    (toW : Wh → W) (htoW : Measurable toW) {ρ : W → Wh → ℝ}
    (hLip : ∀ z w wh, |ℓ z w - ℓ z (toW wh)| ≤ 𝔏 * ρ w wh)
    {ν : Measure (Fin n → Z)} {π : (Fin n → Z) → ProbabilityMeasure W} (hπ : Measurable π)
    {Δ : (Fin n → Z) → ProbabilityMeasure W → ℝ}
    (hν : ν ∈ fSupportSet (fun s ↦
      ∫ w, lam * genError μ ℓ s w ^ 2 ∂(π s : Measure W) - Δ s (π s)))
    (hΔ_int : Integrable (fun s ↦ Δ s (π s)) ν)
    (p : Kernel (Fin n → Z) Wh) [IsMarkovKernel p]
    {γ : Measure (((Fin n → Z) × W) × Wh)}
    (hfst : γ.map Prod.fst = ν ⊗ₘ probMeasureKernel π hπ)
    (hsnd : γ.map (fun z : ((Fin n → Z) × W) × Wh ↦ (z.1.1, z.2)) = ν ⊗ₘ p)
    (hρ_int : Integrable (fun z : ((Fin n → Z) × W) × Wh ↦ ρ z.1.2 z.2) γ)
    (hρ_le : ∫ z : ((Fin n → Z) × W) × Wh, ρ z.1.2 z.2 ∂γ ≤ ε / (4 * B * 𝔏 * lam)) :
    p ∈ tailExpDistortionSet ν π Δ (fun s wh ↦ lam * genError μ ℓ s (toW wh) ^ 2) ε := by
  have : IsProbabilityMeasure ν := (mem_fSupportSet_iff.1 hν).1
  let f : (Fin n → Z) → W → ℝ := fun s w ↦ lam * genError μ ℓ s w ^ 2
  let g : (Fin n → Z) → Wh → ℝ := fun s wh ↦ lam * genError μ ℓ s (toW wh) ^ 2
  have hgen_meas : Measurable (Function.uncurry (genError (n := n) μ ℓ)) :=
    measurable_genError_uncurry μ hℓ
  have hf_meas : Measurable (Function.uncurry f) :=
    measurable_const.mul (hgen_meas.pow_const 2)
  have hg_meas : Measurable (Function.uncurry g) :=
    measurable_const.mul
      ((hgen_meas.comp (measurable_fst.prodMk (htoW.comp measurable_snd))).pow_const 2)
  have hgen_bd : ∀ s w, |genError μ ℓ s w| ≤ B := fun s w ↦ by
    have h := abs_genError_le_of_mem_Icc (μ := μ) hn
      (hℓ.comp measurable_prodMk_right).aemeasurable
      (ae_of_all _ fun z ↦ hℓ_bound z w) (fun i ↦ hℓ_bound (s i) w)
    simpa only [sub_zero] using h
  have hf_bd : ∀ s w, ‖f s w‖ ≤ lam * B ^ 2 := fun s w ↦ by
    dsimp [f]
    rw [abs_mul, abs_of_nonneg hlam.le, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hgen_bd s w) 2) hlam.le
  have hg_bd : ∀ s wh, ‖g s wh‖ ≤ lam * B ^ 2 := fun s wh ↦ hf_bd s (toW wh)
  have hf_int_sw : Integrable (Function.uncurry f) (ν ⊗ₘ probMeasureKernel π hπ) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable (lam * B ^ 2)
      (ae_of_all _ fun z ↦ hf_bd z.1 z.2)
  have hg_int_swh : Integrable (Function.uncurry g) (ν ⊗ₘ p) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable (lam * B ^ 2)
      (ae_of_all _ fun z ↦ hg_bd z.1 z.2)
  have hfst_swh : (ν ⊗ₘ p).map Prod.fst = ν := Measure.fst_compProd ν p
  have hΔ_m : Integrable (fun s ↦ Δ s (π s)) ((ν ⊗ₘ p).map Prod.fst) := by
    rw [hfst_swh]; exact hΔ_int
  have hΔ_swh : Integrable (fun z : (Fin n → Z) × Wh ↦ Δ z.1 (π z.1)) (ν ⊗ₘ p) :=
    (integrable_map_measure hΔ_m.aestronglyMeasurable measurable_fst.aemeasurable).mp hΔ_m
  refine mem_tailExpDistortionSet_iff.mpr
    ⟨inferInstance, hΔ_swh.sub hg_int_swh, hΔ_int, hg_int_swh, ?_⟩
  have hΔ_eq_swh : ∫ z : (Fin n → Z) × Wh, Δ z.1 (π z.1) ∂(ν ⊗ₘ p) =
      ∫ s : Fin n → Z, Δ s (π s) ∂ν := by
    calc ∫ z : (Fin n → Z) × Wh, (fun s ↦ Δ s (π s)) (Prod.fst z) ∂(ν ⊗ₘ p)
        = ∫ s, Δ s (π s) ∂((ν ⊗ₘ p).map Prod.fst) :=
          (integral_map measurable_fst.aemeasurable hΔ_m.aestronglyMeasurable).symm
      _ = ∫ s, Δ s (π s) ∂ν := by rw [hfst_swh]
  have hg_int_swh' : Integrable (fun z : (Fin n → Z) × Wh ↦ g z.1 z.2) (ν ⊗ₘ p) := hg_int_swh
  change ∫ z : (Fin n → Z) × Wh, (Δ z.1 (π z.1) - g z.1 z.2) ∂(ν ⊗ₘ p) ≤ ε
  rw [integral_sub hΔ_swh hg_int_swh', hΔ_eq_swh]
  have hf_int_ν : Integrable (fun s ↦ ∫ w, f s w ∂(π s : Measure W)) ν := by
    simpa only [Kernel.prodMkLeft_apply, Kernel.const_apply, probMeasureKernel_apply,
      Function.uncurry] using hf_int_sw.integral_compProd
  have hf_eq_ν : ∫ s, (∫ w, f s w ∂(π s : Measure W)) ∂ν =
      ∫ z : (Fin n → Z) × W, f z.1 z.2 ∂(ν ⊗ₘ probMeasureKernel π hπ) := by
    simpa only [probMeasureKernel_apply, Function.uncurry] using
      (Measure.integral_compProd hf_int_sw).symm
  have hΔ_le_f : ∫ s, Δ s (π s) ∂ν ≤
      ∫ z : (Fin n → Z) × W, f z.1 z.2 ∂(ν ⊗ₘ probMeasureKernel π hπ) := by
    rw [← hf_eq_ν]
    exact integral_mono_ae hΔ_int hf_int_ν
      ((mem_fSupportSet_iff.1 hν).2.mono fun s hs ↦ (sub_pos.1 hs).le)
  have hf_γ_m : Integrable (Function.uncurry f) (γ.map Prod.fst) := by rwa [hfst]
  have hf_γ : Integrable (fun z : ((Fin n → Z) × W) × Wh ↦ f z.1.1 z.1.2) γ :=
    (integrable_map_measure hf_γ_m.aestronglyMeasurable measurable_fst.aemeasurable).mp hf_γ_m
  have hf_eq_γ : ∫ z : ((Fin n → Z) × W) × Wh, f z.1.1 z.1.2 ∂γ =
      ∫ z : (Fin n → Z) × W, f z.1 z.2 ∂(ν ⊗ₘ probMeasureKernel π hπ) := by
    calc ∫ z : ((Fin n → Z) × W) × Wh, Function.uncurry f (Prod.fst z) ∂γ
        = ∫ z : (Fin n → Z) × W, Function.uncurry f z ∂(γ.map Prod.fst) :=
          (integral_map measurable_fst.aemeasurable hf_γ_m.aestronglyMeasurable).symm
      _ = ∫ z : (Fin n → Z) × W, f z.1 z.2 ∂(ν ⊗ₘ probMeasureKernel π hπ) := by rw [hfst]; rfl
  have hproj_meas : Measurable (fun z : ((Fin n → Z) × W) × Wh ↦ (z.1.1, z.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  have hg_γ_m : Integrable (Function.uncurry g)
      (γ.map fun z : ((Fin n → Z) × W) × Wh ↦ (z.1.1, z.2)) := by rwa [hsnd]
  have hg_γ : Integrable (fun z : ((Fin n → Z) × W) × Wh ↦ g z.1.1 z.2) γ :=
    (integrable_map_measure hg_γ_m.aestronglyMeasurable hproj_meas.aemeasurable).mp hg_γ_m
  have hg_eq_γ : ∫ z : ((Fin n → Z) × W) × Wh, g z.1.1 z.2 ∂γ =
      ∫ z : (Fin n → Z) × Wh, g z.1 z.2 ∂(ν ⊗ₘ p) := by
    calc ∫ z : ((Fin n → Z) × W) × Wh,
          Function.uncurry g ((fun q : ((Fin n → Z) × W) × Wh ↦ (q.1.1, q.2)) z) ∂γ
        = ∫ z : (Fin n → Z) × Wh, Function.uncurry g z
            ∂(γ.map fun q : ((Fin n → Z) × W) × Wh ↦ (q.1.1, q.2)) :=
          (integral_map hproj_meas.aemeasurable hg_γ_m.aestronglyMeasurable).symm
      _ = ∫ z : (Fin n → Z) × Wh, g z.1 z.2 ∂(ν ⊗ₘ p) := by rw [hsnd]; rfl
  have hdiff_le : ∫ s, Δ s (π s) ∂ν - ∫ z : (Fin n → Z) × Wh, g z.1 z.2 ∂(ν ⊗ₘ p) ≤
      ∫ z : ((Fin n → Z) × W) × Wh, (f z.1.1 z.1.2 - g z.1.1 z.2) ∂γ := by
    rw [integral_sub hf_γ hg_γ, hf_eq_γ, hg_eq_γ]
    exact sub_le_sub_right hΔ_le_f _
  have hpt : ∀ z : ((Fin n → Z) × W) × Wh,
      f z.1.1 z.1.2 - g z.1.1 z.2 ≤ 4 * B * 𝔏 * lam * ρ z.1.2 z.2 := fun z ↦
    genError_sq_sub_le_of_lipschitz_bounded (μ := μ) (ρ := ρ) hn hℓ hB hlam hℓ_bound toW
      hLip z.1.1 z.1.2 z.2
  have hmono := integral_mono (hf_γ.sub hg_γ) (hρ_int.const_mul (4 * B * 𝔏 * lam)) hpt
  rw [integral_const_mul] at hmono
  have hmul := mul_le_mul_of_nonneg_left hρ_le (by positivity : 0 ≤ 4 * B * 𝔏 * lam)
  refine hdiff_le.trans (hmono.trans (hmul.trans_eq ?_))
  field_simp [hB.ne', hL.ne', hlam.ne']

end LipschitzDistortion

section Witness

private lemma abs_sub_taylor_le_sq_of_lipschitz {φ φ' : ℝ → ℝ}
    (hderiv : ∀ t, HasDerivAt φ (φ' t) t) (hLip : LipschitzWith 1 φ') (x u : ℝ) :
    |φ (x + u) - φ x - φ' x * u| ≤ u ^ 2 := by
  let ψ : ℝ → ℝ := fun t ↦ φ (x + t) - φ x - φ' x * t
  have hψ_deriv : ∀ t, HasDerivAt ψ (φ' (x + t) - φ' x) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ φ (x + s)) (φ' (x + t)) t := by
      simpa only [Function.comp_def, mul_one] using
        (hderiv (x + t)).comp t ((hasDerivAt_id t).const_add x)
    exact (h1.sub_const _).sub ((hasDerivAt_id t).const_mul _ |>.congr_deriv (by simp))
  have hφ_cont : Continuous φ :=
    continuous_iff_continuousAt.2 fun t ↦ (hderiv t).continuousAt
  have hψ_cont : Continuous ψ :=
    ((hφ_cont.comp (continuous_const.add continuous_id)).sub continuous_const).sub
      (continuous_const.mul continuous_id)
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  rcases lt_trichotomy u 0 with hu_neg | hu_zero | hu_pos
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ (fun t ↦ φ' (x + t) - φ' x) hu_neg
      hψ_cont.continuousOn (fun t _ ↦ hψ_deriv t)
    rw [hψ0, zero_sub, eq_div_iff (sub_ne_zero.2 hu_neg.ne')] at hslope
    have hdist : |φ' (x + c) - φ' x| ≤ |c| := by
      simpa [Real.dist_eq, add_sub_cancel_left] using hLip.dist_le_mul (x + c) x
    have hψu : |ψ u| = |φ' (x + c) - φ' x| * |u| := by
      have : ψ u = -(0 - u) * (φ' (x + c) - φ' x) := by linarith
      rw [this, abs_mul, abs_neg, zero_sub, abs_neg, mul_comm]
    have hc_le : |c| ≤ |u| := by
      rw [abs_of_neg hc.2, abs_of_neg hu_neg]; linarith [hc.1]
    rw [show φ (x + u) - φ x - φ' x * u = ψ u from rfl, hψu, ← sq_abs u, sq]
    exact mul_le_mul_of_nonneg_right (hdist.trans hc_le) (abs_nonneg u)
  · simp [hu_zero]
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ (fun t ↦ φ' (x + t) - φ' x) hu_pos
      hψ_cont.continuousOn (fun t _ ↦ hψ_deriv t)
    rw [hψ0, sub_zero, sub_zero, eq_div_iff hu_pos.ne'] at hslope
    have hdist : |φ' (x + c) - φ' x| ≤ |c| := by
      simpa [Real.dist_eq, add_sub_cancel_left] using hLip.dist_le_mul (x + c) x
    have hψu : |ψ u| = |φ' (x + c) - φ' x| * |u| := by
      rw [← hslope, abs_mul]
    have hc_le : |c| ≤ |u| := by
      rw [abs_of_pos hc.1, abs_of_pos hu_pos]; exact hc.2.le
    rw [show φ (x + u) - φ x - φ' x * u = ψ u from rfl, hψu, ← sq_abs u, sq]
    exact mul_le_mul_of_nonneg_right (hdist.trans hc_le) (abs_nonneg u)

/-- Non-vacuity witness exercising all Section 4.2 Gaussian PAC-Bayes and Lipschitz/bounded
distortion theorems on `Bool` and `EuclideanSpace ℝ (Fin 1)`. -/
theorem exists_nontrivial_applicationsPACExamples_witness :
    Nontrivial Bool ∧ Nontrivial (EuclideanSpace ℝ (Fin 1)) ∧
      (let ℓ : Bool → EuclideanSpace ℝ (Fin 1) → ℝ :=
         fun z w ↦ if z then Real.cos (w 0) else Real.sin (w 0)
       let W : (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 1) :=
         fun s ↦ EuclideanSpace.single 0 (if s 0 then (1 : ℝ) else 0)
       let P : Measure (Fin 2 → Bool) := Measure.pi fun _ : Fin 2 ↦ uniformBoolMeasure
       (¬ ∃ 𝔏 : ℝ, ∀ z (w wh : EuclideanSpace ℝ (Fin 1)),
           |ℓ z w - ℓ z wh| ≤ 𝔏 * ‖w - wh‖ ^ 2) ∧
         P {s : Fin 2 → Bool |
           1 * (1 : ℕ) * ‖W s‖ ^ 2 / 1 + 1 * (1 : ℝ≥0) ^ 2 / (2 * (2 : ℕ)) +
             (Real.log (1 / (1 / 2)) + 1) / 1 <
             genError uniformBoolMeasure ℓ s (W s)} ≤ ENNReal.ofReal (1 / 2) ∧
         P {s : Fin 2 → Bool | ‖W s‖ ≤ 1 ∧
           3 * (1 * (1 : ℕ) * 1 ^ 2 * ((1 : ℝ≥0) : ℝ) ^ 2 / (2 * (2 : ℕ))) ^ (1 / 3 : ℝ) +
             Real.log (1 / (1 / 2)) *
               ((((1 : ℝ≥0) : ℝ) ^ 2 / (2 * (2 : ℕ))) ^ 2 / (1 * (1 : ℕ) * 1 ^ 2)) ^ (1 / 3 : ℝ) <
             genError uniformBoolMeasure ℓ s (W s)} ≤ ENNReal.ofReal (1 / 2)) ∧
      (let ℓ : Bool → Bool → ℝ := fun z w ↦ if z = w then 1 else 0
       let P_pair : Measure ((Fin 1 → Bool) × Bool) :=
         (uniformBoolMeasure.prod uniformBoolMeasure).map
           (Prod.map (fun b (_ : Fin 1) ↦ b) id)
       let ν : Measure (Fin 1 → Bool) := Measure.pi fun _ : Fin 1 ↦ uniformBoolMeasure
       let π : (Fin 1 → Bool) → ProbabilityMeasure Bool :=
         fun _ ↦ ⟨uniformBoolMeasure, inferInstance⟩
       let p : Kernel (Fin 1 → Bool) Bool := Kernel.const (Fin 1 → Bool) uniformBoolMeasure
       p ∈ tailDistortionSet P_pair (fun _ _ ↦ (1 / 8 : ℝ))
         (fun s wh ↦ 1 * genError uniformBoolMeasure ℓ s wh ^ 2) 4 ∧
       p ∈ tailExpDistortionSet ν π (fun _ _ ↦ (1 / 8 : ℝ))
         (fun s wh ↦ 1 * genError uniformBoolMeasure ℓ s wh ^ 2) 4) := by
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · intro ℓ W P
    have hnot_quad : ¬ ∃ 𝔏 : ℝ, ∀ z (w wh : EuclideanSpace ℝ (Fin 1)),
        |ℓ z w - ℓ z wh| ≤ 𝔏 * ‖w - wh‖ ^ 2 := by
      rintro ⟨𝔏, h𝔏⟩
      have heq := erratum_global_quadratic_lipschitz_const h𝔏 false
        (EuclideanSpace.single 0 (Real.pi / 2))
      simp [ℓ, Real.sin_pi_div_two] at heq
    have hℓ_meas : Measurable (Function.uncurry ℓ) := by
      have hcoord : Measurable (fun q : Bool × EuclideanSpace ℝ (Fin 1) ↦ q.2 0) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp measurable_snd
      exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
        (Real.continuous_cos.measurable.comp hcoord)
        (Real.continuous_sin.measurable.comp hcoord)
    have hsubG : ∀ w, HasSubgaussianMGF
        (fun z ↦ ℓ z w - popRisk uniformBoolMeasure ℓ w) ((1 : ℝ≥0) ^ 2) uniformBoolMeasure := by
      intro w
      have hb : ∀ᵐ z ∂uniformBoolMeasure, ℓ z w ∈ Set.Icc (-1 : ℝ) 1 :=
        ae_of_all _ fun z ↦ by
          cases z <;> simp [ℓ, Real.neg_one_le_cos, Real.cos_le_one, Real.neg_one_le_sin,
            Real.sin_le_one]
      have hsub := hasSubgaussianMGF_of_mem_Icc (a := -1) (b := 1)
        Measurable.of_discrete.aemeasurable hb
      have hc : (‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2 = (1 : ℝ≥0) ^ 2 := by
        ext; norm_num
      simpa only [popRisk_def, hc] using hsub
    have hsmooth : ∃ grad : Bool → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
        (∀ z w u, |ℓ z (w + u) - ℓ z w - (⟪grad z w, u⟫)| ≤ 1 * ‖u‖ ^ 2) ∧
        (∀ w, Integrable (fun z ↦ ‖grad z w‖) uniformBoolMeasure) := by
      refine ⟨fun z w ↦ if z then EuclideanSpace.single 0 (-Real.sin (w 0)) else
          EuclideanSpace.single 0 (Real.cos (w 0)), fun z w u ↦ ?_, fun w ↦ Integrable.of_finite⟩
      have hu0 : u 0 ^ 2 ≤ ‖u‖ ^ 2 := by
        simpa only [Real.norm_eq_abs, sq_abs] using
          pow_le_pow_left₀ (norm_nonneg (u 0)) (PiLp.norm_apply_le u 0) 2
      rw [one_mul]
      cases z
      · simp only [Bool.false_eq_true, ↓reduceIte, ℓ, PiLp.add_apply,
          EuclideanSpace.inner_single_left]
        simpa [mul_comm] using (abs_sub_taylor_le_sq_of_lipschitz Real.hasDerivAt_sin
          Real.lipschitzWith_cos (w 0) (u 0)).trans hu0
      · simp only [↓reduceIte, ℓ, PiLp.add_apply, EuclideanSpace.inner_single_left]
        have hlip_neg : LipschitzWith 1 (fun x : ℝ ↦ -Real.sin x) := Real.lipschitzWith_sin.neg
        simpa [mul_comm] using (abs_sub_taylor_le_sq_of_lipschitz Real.hasDerivAt_cos
          hlip_neg (w 0) (u 0)).trans hu0
    have hW : Measurable W := Measurable.of_discrete
    exact ⟨hnot_quad,
      prob_genError_gaussian_toy_pacLossy (by decide) (by decide) hℓ_meas hsubG one_pos
        hsmooth W hW (by norm_num) (by norm_num) (by norm_num),
      prob_genError_gaussian_toy_bound (by decide) (by decide) hℓ_meas one_pos hsubG one_pos
        hsmooth W hW (by norm_num) (by norm_num)⟩
  · intro ℓ P_pair ν π p
    let ρ : Bool → Bool → ℝ := fun w wh ↦ if w = wh then 0 else 1
    have : IsProbabilityMeasure P_pair := ⟨by
      dsimp [P_pair]
      rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
    have hℓ_bd : ∀ z w : Bool, ℓ z w ∈ Set.Icc (0 : ℝ) 1 := fun z w ↦ by
      cases z <;> cases w <;> simp [ℓ]
    have hLip : ∀ z w wh : Bool, |ℓ z w - ℓ z wh| ≤ 1 * ρ w wh := fun z w wh ↦ by
      cases z <;> cases w <;> cases wh <;> norm_num [ℓ, ρ]
    have hgen_sq : ∀ s : Fin 1 → Bool, ∀ w : Bool,
        genError uniformBoolMeasure ℓ s w ^ 2 = (1 / 4 : ℝ) := fun s w ↦ by
      have hpop : popRisk uniformBoolMeasure ℓ w = 1 / 2 := by
        rw [popRisk_def, integral_fintype Integrable.of_finite, Fintype.sum_bool]
        cases w <;> simp [ℓ, Measure.real, smul_eq_mul]
      rw [genError_def, hpop, empRisk_def, Fin.sum_univ_one]
      cases s 0 <;> cases w <;> simp [ℓ] <;> norm_num
    have hmem_fDelta : P_pair ∈
        fDeltaSet P_pair (1 / 2) (fun s w ↦ 1 * genError uniformBoolMeasure ℓ s w ^ 2)
          (fun _ _ ↦ (1 / 8 : ℝ)) := by
      rw [mem_fDeltaSet_iff]
      refine ⟨inferInstance, ?_, ae_of_all _ fun ⟨s, w⟩ ↦ ?_⟩
      · rw [klDiv_self, EReal.coe_ennreal_zero]
        exact EReal.coe_nonneg.2 (Real.log_nonneg (by norm_num))
      · simp only [hgen_sq s w]; norm_num
    have hρ_le1 : ∫ z : ((Fin 1 → Bool) × Bool) × Bool, ρ z.1.2 z.2
        ∂(P_pair ⊗ₘ p.comap Prod.fst measurable_fst) ≤ 4 / (4 * 1 * 1 * 1) := by
      have hbd : ∫ z : ((Fin 1 → Bool) × Bool) × Bool, ρ z.1.2 z.2
          ∂(P_pair ⊗ₘ p.comap Prod.fst measurable_fst) ≤ 1 := by
        have hm := integral_mono_ae (μ := P_pair ⊗ₘ p.comap Prod.fst measurable_fst)
          (f := fun z : ((Fin 1 → Bool) × Bool) × Bool ↦ ρ z.1.2 z.2)
          Integrable.of_finite (integrable_const (1 : ℝ))
          (ae_of_all _ fun z ↦ by dsimp [ρ]; split_ifs <;> norm_num)
        simpa [integral_const, probReal_univ] using hm
      linarith
    have htd := tailDistortionSet_of_lipschitz_bounded (n := 1) (hn := le_rfl)
      (μ := uniformBoolMeasure) Measurable.of_discrete (B := 1) (𝔏 := 1) (lam := 1) (ε := 4)
      one_pos one_pos one_pos hℓ_bd id measurable_id hLip hmem_fDelta Integrable.of_finite p
      Integrable.of_finite hρ_le1
    have hπ : Measurable π := measurable_const
    have hmem_fSupp : ν ∈ fSupportSet (fun s ↦
        ∫ w, 1 * genError uniformBoolMeasure ℓ s w ^ 2 ∂(π s : Measure Bool) - (1 / 8 : ℝ)) := by
      refine mem_fSupportSet_iff.mpr ⟨inferInstance, ae_of_all _ fun s ↦ ?_⟩
      simp only [π, ProbabilityMeasure.coe_mk, one_mul, hgen_sq, integral_const,
        probReal_univ, smul_eq_mul]
      norm_num
    let γ : Measure (((Fin 1 → Bool) × Bool) × Bool) :=
      (ν ⊗ₘ probMeasureKernel π hπ).prod uniformBoolMeasure
    have hfst_γ : γ.map Prod.fst = ν ⊗ₘ probMeasureKernel π hπ := by
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    have hsnd_γ : γ.map (fun z : ((Fin 1 → Bool) × Bool) × Bool ↦ (z.1.1, z.2)) = ν ⊗ₘ p := by
      have heq : (fun z : ((Fin 1 → Bool) × Bool) × Bool ↦ (z.1.1, z.2)) =
          Prod.map Prod.fst id := rfl
      rw [heq, show γ = (ν ⊗ₘ probMeasureKernel π hπ).prod uniformBoolMeasure from rfl,
        ← Measure.map_prod_map _ _ measurable_fst measurable_id,
        show Measure.map Prod.fst (ν ⊗ₘ probMeasureKernel π hπ) = ν from
          Measure.fst_compProd ν (probMeasureKernel π hπ),
        Measure.map_id,
        show p = Kernel.const (Fin 1 → Bool) uniformBoolMeasure from rfl, Measure.compProd_const]
    have hρ_le2 : ∫ z : ((Fin 1 → Bool) × Bool) × Bool, ρ z.1.2 z.2 ∂γ ≤ 4 / (4 * 1 * 1 * 1) := by
      have hbd : ∫ z : ((Fin 1 → Bool) × Bool) × Bool, ρ z.1.2 z.2 ∂γ ≤ 1 := by
        have hm := integral_mono_ae (μ := γ)
          (f := fun z : ((Fin 1 → Bool) × Bool) × Bool ↦ ρ z.1.2 z.2)
          Integrable.of_finite (integrable_const (1 : ℝ))
          (ae_of_all _ fun z ↦ by dsimp [ρ]; split_ifs <;> norm_num)
        simpa [integral_const, probReal_univ] using hm
      linarith
    have hte := tailExpDistortionSet_of_lipschitz_bounded (n := 1) (hn := le_rfl)
      (μ := uniformBoolMeasure) Measurable.of_discrete (B := 1) (𝔏 := 1) (lam := 1) (ε := 4)
      one_pos one_pos one_pos hℓ_bd id measurable_id hLip hπ
      (Δ := fun _ _ ↦ (1 / 8 : ℝ)) hmem_fSupp Integrable.of_finite p
      hfst_γ hsnd_γ Integrable.of_finite hρ_le2
    exact ⟨htd, hte⟩

end Witness

end Papers.arxiv_2303_05369
