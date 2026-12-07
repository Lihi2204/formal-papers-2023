module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Radbord, Italo Atzeni, Antti Tölli,
   "Enhanced Uplink Data Detection for Massive MIMO with 1-Bit ADCs: Analysis and Joint
   Detection", arXiv:2312.04183 (v3), https://arxiv.org/abs/2312.04183. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2312_04183.DataDetection
public import Papers.arxiv_2312_04183.MrcExpectation

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Function.Sign
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# SER Analysis and Error Probability Bounds (Section V-D, Appendices E-B and E-C)

This module formalizes Section V-D (SER Analysis, Eqs. (40)–
(46)) and Appendices E-B and E-C (Eqs. (95)–
(102)) of Amin Radbord, Italo Atzeni, and Antti Tölli, *"Enhanced Uplink
Data Detection for Massive MIMO with 1-Bit ADCs: Analysis and Joint Detection"*
(`arXiv:2312.04183v3`). The companion module `Papers.arxiv_2312_04183.SlsCltAnalysis` formalizes
the SLS channel estimator simplification (Appendix E, Eq. (86)), the SLS MRC
expectation formula (Eq. (93)), and the univariate/multivariate CLT arguments
(Appendix E-A, Eqs. (87)–(92)).

## Main declarations & source correspondence

* Section V-D:
  `errorSymbolGrid`, `card_errorSymbolGrid`, `card_errorSymbolGrid_qam16`,
  `jdErrorVec`, `jdDiffVec`, `jdErrorVec_eq_affine`,
  `jdMeanVec`, `jdRealCrossCov`, `jdCovQuadTerm`, `jdCovEntry`, `jdCovMat`,
  `integral_jdErrorVec_eq_jdMeanVec`, `cov_jdErrorVec_eq_jdCovEntry`, `jdCovQuadTerm_eq_traces`,
  `posSemidef_jdCovMat`, `det_jdCovMat_eq_zero_of_card_gt`,
  `jdErrorProbGaussian`, `jdErrorProbGaussian_eq_integral`, `jdSerUpper`, `hsudSer`,
  `jdSer_le_jdSerUpper`.
* Appendix E-B (Eqs. (95)–
  (101)):
  `jdErrorEvent`, `jdErrorUpperEvent`, `jdErrorProb`, `jdErrorProbUpper`,
  `jdErrorEvent_iff_inf'_le_inf'`, `jdErrorProb_le_jdErrorProbUpper`,
  `jdErrorProbUpper_eq_one_sub_posOrthant`.
* Appendix E-C (Eq. (102)):
  `hsudErrorVec`, `hsudErrorEvent`, `hsudErrorProb`, `hsudErrorProb_eq_one_sub_posOrthant`.
* Non-vacuity witness: `serAnalysis_nonvacuity_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_04183

open scoped Matrix ComplexConjugate Real ENNReal NNReal RealInnerProductSpace Topology
open Matrix Complex Real MeasureTheory ProbabilityTheory Filter

/-! ### Section V-D: Error Candidate Grid $\mathcal{T}$ and Detection Error Vector -/

section ErrorGrid

/-- Error-symbol candidate grid $\mathcal{T} = \{\mathbf{t} \in \mathcal{S}^K : t_k \neq x_k\}$
comprising all data symbol combinations leading to a detection error for UE $k$ (Section V-D). -/
def errorSymbolGrid (K_idx : Type*) [Fintype K_idx] [DecidableEq K_idx]
    (S : Finset ℂ) (k : K_idx) (s_true : ℂ) : Finset (K_idx → ℂ) :=
  Fintype.piFinset fun i ↦ if i = k then S.erase s_true else S

variable {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]

theorem errorSymbolGrid_def (S : Finset ℂ) (k : K_idx) (s_true : ℂ) :
    errorSymbolGrid K_idx S k s_true =
      Fintype.piFinset fun i ↦ if i = k then S.erase s_true else S := (rfl)

theorem mem_errorSymbolGrid {S : Finset ℂ} {k : K_idx} {s_true : ℂ} {t : K_idx → ℂ} :
    t ∈ errorSymbolGrid K_idx S k s_true ↔ (∀ i, t i ∈ S) ∧ t k ≠ s_true := by
  rw [errorSymbolGrid_def, Fintype.mem_piFinset]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, ?_⟩
    · specialize h i
      split_ifs at h with hik
      · exact Finset.mem_of_mem_erase h
      · exact h
    · have hk := h k
      simp only [ite_true] at hk
      exact Finset.ne_of_mem_erase hk
  · rintro ⟨htS, htk⟩ i
    split_ifs with hik
    · subst hik; exact Finset.mem_erase.mpr ⟨htk, htS i⟩
    · exact htS i

/-- Every vector in `errorSymbolGrid K_idx S k s_true` lies in `constellationGrid K_idx S`. -/
theorem errorSymbolGrid_subset_constellationGrid (S : Finset ℂ) (k : K_idx) (s_true : ℂ) :
    errorSymbolGrid K_idx S k s_true ⊆ constellationGrid K_idx S := fun _ ht ↦
  mem_constellationGrid.mpr (mem_errorSymbolGrid.mp ht).1

/-- Cardinality $|\mathcal{T}| = (L - 1) L^{K - 1}$ when $s_{\mathrm{true}} \in \mathcal{S}$ and
$K \ge 1$ (Section V-D). -/
theorem card_errorSymbolGrid {S : Finset ℂ} {k : K_idx} {s_true : ℂ}
    (hs : s_true ∈ S) :
    (errorSymbolGrid K_idx S k s_true).card = (S.card - 1) * S.card ^ (Fintype.card K_idx - 1) := by
  rw [errorSymbolGrid_def, Fintype.card_piFinset]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [ite_true, Finset.card_erase_of_mem hs]
  have hprod : ∏ i ∈ Finset.univ.erase k, (if i = k then S.erase s_true else S).card =
      S.card ^ (Fintype.card K_idx - 1) := by
    calc ∏ i ∈ Finset.univ.erase k, (if i = k then S.erase s_true else S).card
        = ∏ _i ∈ Finset.univ.erase k, S.card := by
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            simp [(Finset.mem_erase.mp hi).1]
      _ = S.card ^ (Finset.univ.erase k).card := Finset.prod_const _
      _ = S.card ^ (Fintype.card K_idx - 1) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ]
  rw [hprod]

/-- For 16-QAM and $K \ge 1$, $|\mathcal{T}| = 15 \cdot 16^{K-1}$. -/
theorem card_errorSymbolGrid_qam16 {k : K_idx} {s_true : ℂ}
    (hs : s_true ∈ qam16Constellation) :
    (errorSymbolGrid K_idx qam16Constellation k s_true).card =
      15 * 16 ^ (Fintype.card K_idx - 1) := by
  rw [card_errorSymbolGrid hs, card_qam16Constellation]

/-- `errorSymbolGrid` is nonempty when $|\mathcal{S}| \ge 2$ and $s_{\mathrm{true}} \in
\mathcal{S}$. -/
theorem errorSymbolGrid_nonempty {S : Finset ℂ} {k : K_idx} {s_true : ℂ}
    (hs : s_true ∈ S) (hcard : 2 ≤ S.card) :
    (errorSymbolGrid K_idx S k s_true).Nonempty := by
  have hne : (S.erase s_true).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hs]
    omega
  obtain ⟨s', hs'⟩ := hne
  refine ⟨fun i ↦ if i = k then s' else s_true,
    mem_errorSymbolGrid.mpr ⟨fun i ↦ ?_, by simp [Finset.ne_of_mem_erase hs']⟩⟩
  split_ifs
  · exact Finset.mem_of_mem_erase hs'
  · exact hs

/-- $\mathcal{L}$ (`interferingSliceGrid`) and $\mathcal{T}$ (`errorSymbolGrid`) are disjoint. -/
theorem disjoint_interferingSliceGrid_errorSymbolGrid (S : Finset ℂ) (k : K_idx) (s_true : ℂ) :
    Disjoint (interferingSliceGrid S k s_true) (errorSymbolGrid K_idx S k s_true) := by
  rw [Finset.disjoint_left]
  intro t htL htT
  rw [interferingSliceGrid_def, Fintype.mem_piFinset] at htL
  have htk := htL k
  simp only [ite_true, Finset.mem_singleton] at htk
  exact (mem_errorSymbolGrid.mp htT).2 htk

/-- When $s_{\mathrm{true}} \in \mathcal{S}$, $\mathcal{S}^K = \mathcal{L} \cup \mathcal{T}$. -/
theorem interferingSliceGrid_union_errorSymbolGrid {S : Finset ℂ} {k : K_idx} {s_true : ℂ}
    (hs : s_true ∈ S) :
    interferingSliceGrid S k s_true ∪ errorSymbolGrid K_idx S k s_true =
      constellationGrid K_idx S := by
  ext t
  simp only [Finset.mem_union, mem_constellationGrid, mem_errorSymbolGrid,
    interferingSliceGrid_def, Fintype.mem_piFinset]
  constructor
  · rintro (htL | ⟨htS, _⟩)
    · intro i
      have hi := htL i
      split_ifs at hi with hik
      · subst hik; rw [Finset.mem_singleton.mp hi]; exact hs
      · exact hi
    · exact htS
  · intro htS
    by_cases htk : t k = s_true
    · left
      intro i
      split_ifs with hik
      · subst hik; exact Finset.mem_singleton.mpr htk
      · exact htS i
    · right; exact ⟨htS, htk⟩

end ErrorGrid

/-! ### Section V-D: JD Detection Error Vector, Mean, Covariance, and Trace Identity -/

section JdMoments

/-- JD detection error entry $[\boldsymbol{\xi}^{(\mathrm{JD})}]_t =
\|\hat{\mathbf{x}} - \boldsymbol{\mathsf{e}}_t\|^2 -
\|\hat{\mathbf{x}} - \boldsymbol{\mathsf{e}}_{\mathbf{x}}\|^2$
(Section V-D, Eq. (40)). -/
def jdErrorVec {K_idx : Type*} [Fintype K_idx]
    (x_hat : K_idx → ℂ) (E : (K_idx → ℂ) → K_idx → ℂ) (x t : K_idx → ℂ) : ℝ :=
  jdDistSq x_hat E t - jdDistSq x_hat E x

theorem jdErrorVec_def {K_idx : Type*} [Fintype K_idx]
    (x_hat : K_idx → ℂ) (E : (K_idx → ℂ) → K_idx → ℂ) (x t : K_idx → ℂ) :
    jdErrorVec x_hat E x t = jdDistSq x_hat E t - jdDistSq x_hat E x := (rfl)

/-- Difference vector $\mathbf{f}_t(\mathbf{x}) = \boldsymbol{\mathsf{e}}_t -
\boldsymbol{\mathsf{e}}_{\mathbf{x}}$ (Section V-D). -/
def jdDiffVec {K_idx : Type*} (E : (K_idx → ℂ) → K_idx → ℂ) (x t : K_idx → ℂ) : K_idx → ℂ :=
  E t - E x

theorem jdDiffVec_def {K_idx : Type*} (E : (K_idx → ℂ) → K_idx → ℂ) (x t : K_idx → ℂ) :
    jdDiffVec E x t = E t - E x := (rfl)

/-- Affine identity (Appendix E-A, Eq. (94)):
$[\boldsymbol{\xi}^{(\mathrm{JD})}]_t = -2\Re[\hat{\mathbf{x}}^{\mathrm{H}}\mathbf{f}_t(\mathbf{x})]
+ \|\boldsymbol{\mathsf{e}}_t\|^2 - \|\boldsymbol{\mathsf{e}}_{\mathbf{x}}\|^2$. -/
theorem jdErrorVec_eq_affine {K_idx : Type*} [Fintype K_idx]
    (x_hat : K_idx → ℂ) (E : (K_idx → ℂ) → K_idx → ℂ) (x t : K_idx → ℂ) :
    jdErrorVec x_hat E x t =
      -2 * (star x_hat ⬝ᵥ jdDiffVec E x t).re +
        (∑ k : K_idx, ‖E t k‖ ^ 2) - (∑ k : K_idx, ‖E x k‖ ^ 2) := by
  have hdiff : ∀ a b c : ℂ,
      ‖a - b‖ ^ 2 - ‖a - c‖ ^ 2 = -2 * (star a * (b - c)).re + ‖b‖ ^ 2 - ‖c‖ ^ 2 := by
    intro a b c
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_sub, Complex.normSq_sub]
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re,
      Complex.sub_im]
    ring
  rw [jdErrorVec_def, jdDistSq_def, jdDistSq_def, ← Finset.sum_sub_distrib]
  simp_rw [hdiff]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [jdDiffVec_def, dotProduct, Pi.sub_apply, Pi.star_apply, Complex.re_sum,
    Finset.mul_sum]

/-- Mean entry $[\boldsymbol{\mu}^{(\mathrm{JD})}(\mathbf{x})]_t =
-2\Re[\boldsymbol{\mathsf{e}}_{\mathbf{x}}^{\mathrm{H}}\mathbf{f}_t(\mathbf{x})] +
\|\boldsymbol{\mathsf{e}}_t\|^2 - \|\boldsymbol{\mathsf{e}}_{\mathbf{x}}\|^2$
(Section V-D, Eq. (41)). -/
def jdMeanVec {K_idx : Type*} [Fintype K_idx]
    (E : (K_idx → ℂ) → K_idx → ℂ) (x t : K_idx → ℂ) : ℝ :=
  -2 * (star (E x) ⬝ᵥ jdDiffVec E x t).re +
    (∑ k : K_idx, ‖E t k‖ ^ 2) - (∑ k : K_idx, ‖E x k‖ ^ 2)

theorem jdMeanVec_def {K_idx : Type*} [Fintype K_idx]
    (E : (K_idx → ℂ) → K_idx → ℂ) (x t : K_idx → ℂ) :
    jdMeanVec E x t = -2 * (star (E x) ⬝ᵥ jdDiffVec E x t).re +
      (∑ k : K_idx, ‖E t k‖ ^ 2) - (∑ k : K_idx, ‖E x k‖ ^ 2) := (rfl)

/-- Real/imaginary second-moment matrix $\mathbf{C}_{\hat{\mathbf{x}}}^{(\mathrm{A},\mathrm{B})}
= \mathbb{E}[\mathrm{A}[\hat{\mathbf{x}}]\mathrm{B}[\hat{\mathbf{x}}]^{\mathrm{T}} \mid
\mathbf{x}] \in \mathbb{R}^{K \times K}$ (Section V-D). -/
def jdRealCrossCov {Ω K_idx : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (x_hat : Ω → K_idx → ℂ) (A B : ℂ → ℝ) : Matrix K_idx K_idx ℝ :=
  Matrix.of fun i j ↦ ∫ ω, A (x_hat ω i) * B (x_hat ω j) ∂μ

theorem jdRealCrossCov_apply {Ω K_idx : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (x_hat : Ω → K_idx → ℂ) (A B : ℂ → ℝ) (i j : K_idx) :
    jdRealCrossCov μ x_hat A B i j = ∫ ω, A (x_hat ω i) * B (x_hat ω j) ∂μ := (rfl)

/-- Quadratic cross-moment $\mathbb{E}[\Re[\hat{\mathbf{x}}^{\mathrm{H}}\mathbf{f}_t]\,
\Re[\hat{\mathbf{x}}^{\mathrm{H}}\mathbf{f}_{t'}]]$. -/
def jdCovQuadTerm {Ω K_idx : Type*} [MeasurableSpace Ω] [Fintype K_idx]
    (μ : Measure Ω) (x_hat : Ω → K_idx → ℂ) (f₁ f₂ : K_idx → ℂ) : ℝ :=
  ∫ ω, (star (x_hat ω) ⬝ᵥ f₁).re * (star (x_hat ω) ⬝ᵥ f₂).re ∂μ

theorem jdCovQuadTerm_def {Ω K_idx : Type*} [MeasurableSpace Ω] [Fintype K_idx]
    (μ : Measure Ω) (x_hat : Ω → K_idx → ℂ) (f₁ f₂ : K_idx → ℂ) :
    jdCovQuadTerm μ x_hat f₁ f₂ =
      ∫ ω, (star (x_hat ω) ⬝ᵥ f₁).re * (star (x_hat ω) ⬝ᵥ f₂).re ∂μ := (rfl)

/-- Covariance entry $[\boldsymbol{\Sigma}^{(\mathrm{JD})}(\mathbf{x})]_{t,t'}$
(Section V-D, Eq. (42)). -/
def jdCovEntry {Ω K_idx : Type*} [MeasurableSpace Ω] [Fintype K_idx]
    (μ : Measure Ω) (x_hat : Ω → K_idx → ℂ) (E : (K_idx → ℂ) → K_idx → ℂ)
    (x t₁ t₂ : K_idx → ℂ) : ℝ :=
  4 * (jdCovQuadTerm μ x_hat (jdDiffVec E x t₁) (jdDiffVec E x t₂) -
    (star (E x) ⬝ᵥ jdDiffVec E x t₁).re * (star (E x) ⬝ᵥ jdDiffVec E x t₂).re)

theorem jdCovEntry_def {Ω K_idx : Type*} [MeasurableSpace Ω] [Fintype K_idx]
    (μ : Measure Ω) (x_hat : Ω → K_idx → ℂ) (E : (K_idx → ℂ) → K_idx → ℂ)
    (x t₁ t₂ : K_idx → ℂ) :
    jdCovEntry μ x_hat E x t₁ t₂ =
      4 * (jdCovQuadTerm μ x_hat (jdDiffVec E x t₁) (jdDiffVec E x t₂) -
        (star (E x) ⬝ᵥ jdDiffVec E x t₁).re * (star (E x) ⬝ᵥ jdDiffVec E x t₂).re) := (rfl)

/-- Covariance matrix $\boldsymbol{\Sigma}^{(\mathrm{JD})}(\mathbf{x})$ indexed by a finite
candidate grid $T \subseteq \mathcal{S}^K$. -/
def jdCovMat {Ω K_idx : Type*} [MeasurableSpace Ω] [Fintype K_idx]
    (μ : Measure Ω) (x_hat : Ω → K_idx → ℂ) (E : (K_idx → ℂ) → K_idx → ℂ)
    (x : K_idx → ℂ) (T : Finset (K_idx → ℂ)) : Matrix T T ℝ :=
  Matrix.of fun t₁ t₂ ↦ jdCovEntry μ x_hat E x t₁.1 t₂.1

theorem jdCovMat_def {Ω K_idx : Type*} [MeasurableSpace Ω] [Fintype K_idx]
    (μ : Measure Ω) (x_hat : Ω → K_idx → ℂ) (E : (K_idx → ℂ) → K_idx → ℂ)
    (x : K_idx → ℂ) (T : Finset (K_idx → ℂ)) :
    jdCovMat μ x_hat E x T = Matrix.of fun t₁ t₂ ↦ jdCovEntry μ x_hat E x t₁.1 t₂.1 := (rfl)

@[simp]
theorem jdCovMat_apply {Ω K_idx : Type*} [MeasurableSpace Ω] [Fintype K_idx]
    (μ : Measure Ω) (x_hat : Ω → K_idx → ℂ) (E : (K_idx → ℂ) → K_idx → ℂ)
    (x : K_idx → ℂ) (T : Finset (K_idx → ℂ)) (t₁ t₂ : T) :
    jdCovMat μ x_hat E x T t₁ t₂ = jdCovEntry μ x_hat E x t₁.1 t₂.1 := (rfl)

private lemma memLp_finsetSum {Ω ι E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {p : ℝ≥0∞} (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, MemLp (f i) p μ) : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have ha : MemLp (f a) p μ := hf a (Finset.mem_insert_self a s)
    have hs : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μ :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert has] using
      (by simpa [Pi.add_def] using ha.add hs : MemLp (fun ω ↦ f a ω + ∑ i ∈ s, f i ω) p μ)

private lemma re_star_dotProduct {K_idx : Type*} [Fintype K_idx] (v f : K_idx → ℂ) :
    (star v ⬝ᵥ f).re =
      ∑ k : K_idx, ((v k).re * (f k).re + (v k).im * (f k).im) := by
  simp only [dotProduct, Complex.re_sum, Complex.mul_re, Pi.star_apply, Complex.star_def,
    Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]

private lemma integrable_re_star_dotProduct {Ω K_idx : Type*} [MeasurableSpace Ω] [Fintype K_idx]
    {μ : Measure Ω} {x_hat : Ω → K_idx → ℂ} (hint : ∀ k, Integrable (fun ω ↦ x_hat ω k) μ)
    (f : K_idx → ℂ) :
    Integrable (fun ω ↦ (star (x_hat ω) ⬝ᵥ f).re) μ := by
  have hre : ∀ ω, (star (x_hat ω) ⬝ᵥ f).re =
      ∑ k : K_idx, ((x_hat ω k).re * (f k).re + (x_hat ω k).im * (f k).im) :=
    fun ω ↦ re_star_dotProduct (x_hat ω) f
  simp_rw [hre]
  refine integrable_finsetSum _ fun k _ ↦ ?_
  exact ((Complex.reCLM.integrable_comp (hint k)).mul_const _).add
    ((Complex.imCLM.integrable_comp (hint k)).mul_const _)

private lemma integral_re_star_dotProduct {Ω K_idx : Type*} [MeasurableSpace Ω] [Fintype K_idx]
    {μ : Measure Ω} {x_hat : Ω → K_idx → ℂ} {m : K_idx → ℂ}
    (hint : ∀ k, Integrable (fun ω ↦ x_hat ω k) μ)
    (hmean : ∀ k, ∫ ω, x_hat ω k ∂μ = m k) (f : K_idx → ℂ) :
    ∫ ω, (star (x_hat ω) ⬝ᵥ f).re ∂μ = (star m ⬝ᵥ f).re := by
  have hre : ∀ v : K_idx → ℂ, (star v ⬝ᵥ f).re =
      ∑ k : K_idx, ((v k).re * (f k).re + (v k).im * (f k).im) :=
    fun v ↦ re_star_dotProduct v f
  simp_rw [hre]
  rw [integral_finsetSum Finset.univ (f := fun k ω ↦
      (x_hat ω k).re * (f k).re + (x_hat ω k).im * (f k).im)]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_re : Integrable (fun ω ↦ (x_hat ω k).re * (f k).re) μ :=
      (Complex.reCLM.integrable_comp (hint k)).mul_const _
    have hk_im : Integrable (fun ω ↦ (x_hat ω k).im * (f k).im) μ :=
      (Complex.imCLM.integrable_comp (hint k)).mul_const _
    rw [integral_add hk_re hk_im, integral_mul_const, integral_mul_const]
    have hre_k : ∫ ω, (x_hat ω k).re ∂μ = (m k).re := by
      simpa [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm (hint k)).trans
        (congrArg Complex.re (hmean k))
    have him_k : ∫ ω, (x_hat ω k).im ∂μ = (m k).im := by
      simpa [Complex.imCLM_apply] using (Complex.imCLM.integral_comp_comm (hint k)).trans
        (congrArg Complex.im (hmean k))
    rw [hre_k, him_k]
  · intro k _
    exact ((Complex.reCLM.integrable_comp (hint k)).mul_const _).add
      ((Complex.imCLM.integrable_comp (hint k)).mul_const _)

private lemma memLp_two_re_star_dotProduct {Ω K_idx : Type*} [MeasurableSpace Ω] [Fintype K_idx]
    {μ : Measure Ω} {x_hat : Ω → K_idx → ℂ}
    (hmem : ∀ k, MemLp (fun ω ↦ x_hat ω k) 2 μ) (f : K_idx → ℂ) :
    MemLp (fun ω ↦ (star (x_hat ω) ⬝ᵥ f).re) 2 μ := by
  have hre : ∀ ω, (star (x_hat ω) ⬝ᵥ f).re =
      ∑ k : K_idx, ((x_hat ω k).re * (f k).re + (x_hat ω k).im * (f k).im) :=
    fun ω ↦ re_star_dotProduct (x_hat ω) f
  simp_rw [hre]
  refine memLp_finsetSum _ fun k _ ↦ ?_
  have hk_re : MemLp (fun ω ↦ (x_hat ω k).re) 2 μ :=
    Complex.reCLM.comp_memLp' (hmem k)
  have hk_im : MemLp (fun ω ↦ (x_hat ω k).im) 2 μ :=
    Complex.imCLM.comp_memLp' (hmem k)
  exact (hk_re.mul_const _).add (hk_im.mul_const _)

/-- **Eq. (41)**: under $\mathbb{E}[\hat{\mathbf{x}} \mid \mathbf{x}] =
\boldsymbol{\mathsf{e}}_{\mathbf{x}}$, $\mathbb{E}[[\boldsymbol{\xi}^{(\mathrm{JD})}]_t \mid
\mathbf{x}] = [\boldsymbol{\mu}^{(\mathrm{JD})}(\mathbf{x})]_t$. -/
theorem integral_jdErrorVec_eq_jdMeanVec {Ω K_idx : Type*} [MeasurableSpace Ω] [Fintype K_idx]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {x_hat : Ω → K_idx → ℂ}
    {E : (K_idx → ℂ) → K_idx → ℂ} {x : K_idx → ℂ}
    (hint : ∀ k, Integrable (fun ω ↦ x_hat ω k) μ)
    (hmean : ∀ k, ∫ ω, x_hat ω k ∂μ = E x k) (t : K_idx → ℂ) :
    ∫ ω, jdErrorVec (x_hat ω) E x t ∂μ = jdMeanVec E x t := by
  have hexp : (fun ω ↦ jdErrorVec (x_hat ω) E x t) =
      (fun ω ↦ -2 * (star (x_hat ω) ⬝ᵥ jdDiffVec E x t).re +
        ((∑ k : K_idx, ‖E t k‖ ^ 2) - (∑ k : K_idx, ‖E x k‖ ^ 2))) := by
    ext ω; rw [jdErrorVec_eq_affine]; ring
  have hf : Integrable (fun ω ↦ -2 * (star (x_hat ω) ⬝ᵥ jdDiffVec E x t).re) μ :=
    (integrable_re_star_dotProduct hint _).const_mul _
  rw [hexp, integral_add hf (integrable_const _), integral_const_mul,
    integral_re_star_dotProduct hint hmean, integral_const]
  simp [jdMeanVec_def, sub_eq_add_neg, add_assoc]

/-- **Eq. (42)**: under $\hat{\mathbf{x}} \in L^2(\mu)$ and
$\mathbb{E}[\hat{\mathbf{x}} \mid \mathbf{x}] = \boldsymbol{\mathsf{e}}_{\mathbf{x}}$,
$\mathbb{E}[[\boldsymbol{\xi}^{(\mathrm{JD})}]_t [\boldsymbol{\xi}^{(\mathrm{JD})}]_{t'} \mid
\mathbf{x}] - [\boldsymbol{\mu}^{(\mathrm{JD})}(\mathbf{x})]_t
[\boldsymbol{\mu}^{(\mathrm{JD})}(\mathbf{x})]_{t'} =
[\boldsymbol{\Sigma}^{(\mathrm{JD})}(\mathbf{x})]_{t,t'}$. -/
theorem cov_jdErrorVec_eq_jdCovEntry {Ω K_idx : Type*} [MeasurableSpace Ω] [Fintype K_idx]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {x_hat : Ω → K_idx → ℂ}
    {E : (K_idx → ℂ) → K_idx → ℂ} {x : K_idx → ℂ}
    (hmem : ∀ k, MemLp (fun ω ↦ x_hat ω k) 2 μ)
    (hmean : ∀ k, ∫ ω, x_hat ω k ∂μ = E x k) (t₁ t₂ : K_idx → ℂ) :
    ∫ ω, jdErrorVec (x_hat ω) E x t₁ * jdErrorVec (x_hat ω) E x t₂ ∂μ -
        jdMeanVec E x t₁ * jdMeanVec E x t₂ =
      jdCovEntry μ x_hat E x t₁ t₂ := by
  have hint : ∀ k, Integrable (fun ω ↦ x_hat ω k) μ := fun k ↦
    (hmem k).integrable one_le_two
  set f₁ := jdDiffVec E x t₁
  set f₂ := jdDiffVec E x t₂
  set c₁ := (∑ k : K_idx, ‖E t₁ k‖ ^ 2) - (∑ k : K_idx, ‖E x k‖ ^ 2)
  set c₂ := (∑ k : K_idx, ‖E t₂ k‖ ^ 2) - (∑ k : K_idx, ‖E x k‖ ^ 2)
  set X₁ : Ω → ℝ := fun ω ↦ (star (x_hat ω) ⬝ᵥ f₁).re
  set X₂ : Ω → ℝ := fun ω ↦ (star (x_hat ω) ⬝ᵥ f₂).re
  set m₁ := (star (E x) ⬝ᵥ f₁).re
  set m₂ := (star (E x) ⬝ᵥ f₂).re
  have hX₁_lp : MemLp X₁ 2 μ := memLp_two_re_star_dotProduct hmem f₁
  have hX₂_lp : MemLp X₂ 2 μ := memLp_two_re_star_dotProduct hmem f₂
  have hX₁_int : Integrable X₁ μ := hX₁_lp.integrable one_le_two
  have hX₂_int : Integrable X₂ μ := hX₂_lp.integrable one_le_two
  have hX₁₂_int : Integrable (fun ω ↦ X₁ ω * X₂ ω) μ := hX₁_lp.integrable_mul hX₂_lp
  have hm₁ : ∫ ω, X₁ ω ∂μ = m₁ := integral_re_star_dotProduct hint hmean f₁
  have hm₂ : ∫ ω, X₂ ω ∂μ = m₂ := integral_re_star_dotProduct hint hmean f₂
  have hexp : (fun ω ↦ jdErrorVec (x_hat ω) E x t₁ * jdErrorVec (x_hat ω) E x t₂) =
      (fun ω ↦ (4 * (X₁ ω * X₂ ω) + (-2 * c₂) * X₁ ω + (-2 * c₁) * X₂ ω) + c₁ * c₂) := by
    ext ω
    simp only [jdErrorVec_eq_affine, X₁, X₂, f₁, f₂, c₁, c₂]
    ring
  rw [hexp, integral_add (f := fun ω ↦ 4 * (X₁ ω * X₂ ω) + -2 * c₂ * X₁ ω + -2 * c₁ * X₂ ω)
      (g := fun _ ↦ c₁ * c₂)]
  · rw [integral_add (f := fun ω ↦ 4 * (X₁ ω * X₂ ω) + -2 * c₂ * X₁ ω)
      (g := fun ω ↦ -2 * c₁ * X₂ ω)]
    · rw [integral_add (f := fun ω ↦ 4 * (X₁ ω * X₂ ω)) (g := fun ω ↦ -2 * c₂ * X₁ ω)]
      · rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const, hm₁, hm₂]
        simp only [probReal_univ, one_smul, jdMeanVec_def, jdCovEntry_def, jdCovQuadTerm, f₁, f₂,
          m₁, m₂, c₁, c₂, X₁, X₂]
        ring
      · exact hX₁₂_int.const_mul 4
      · exact hX₁_int.const_mul _
    · exact (hX₁₂_int.const_mul 4).add (hX₁_int.const_mul _)
    · exact hX₂_int.const_mul _
  · exact ((hX₁₂_int.const_mul 4).add (hX₁_int.const_mul _)).add (hX₂_int.const_mul _)
  · exact integrable_const _

private lemma memLp_two_jdErrorVec {Ω K_idx : Type*} [MeasurableSpace Ω] [Fintype K_idx]
    {μ : Measure Ω} [IsFiniteMeasure μ] {x_hat : Ω → K_idx → ℂ}
    (hmem : ∀ k, MemLp (fun ω ↦ x_hat ω k) 2 μ)
    (E : (K_idx → ℂ) → K_idx → ℂ) (x t : K_idx → ℂ) :
    MemLp (fun ω ↦ jdErrorVec (x_hat ω) E x t) 2 μ := by
  have h1 := memLp_two_re_star_dotProduct hmem (jdDiffVec E x t)
  have heq : (fun ω ↦ jdErrorVec (x_hat ω) E x t) =
      (fun ω ↦ -2 * (star (x_hat ω) ⬝ᵥ jdDiffVec E x t).re +
        ((∑ k, ‖E t k‖ ^ 2) - (∑ k, ‖E x k‖ ^ 2))) := by
    ext ω; rw [jdErrorVec_eq_affine]; ring
  rw [heq]
  exact (h1.const_mul _).add (memLp_const _)

private lemma integral_jdErrorVec_centered_mul {Ω K_idx : Type*} [MeasurableSpace Ω]
    [Fintype K_idx] {μ : Measure Ω} [IsProbabilityMeasure μ] {x_hat : Ω → K_idx → ℂ}
    {E : (K_idx → ℂ) → K_idx → ℂ} {x : K_idx → ℂ}
    (hmem : ∀ k, MemLp (fun ω ↦ x_hat ω k) 2 μ)
    (hmean : ∀ k, ∫ ω, x_hat ω k ∂μ = E x k) (t₁ t₂ : K_idx → ℂ) :
    ∫ ω, (jdErrorVec (x_hat ω) E x t₁ - jdMeanVec E x t₁) *
        (jdErrorVec (x_hat ω) E x t₂ - jdMeanVec E x t₂) ∂μ =
      jdCovEntry μ x_hat E x t₁ t₂ := by
  have hint : ∀ k, Integrable (fun ω ↦ x_hat ω k) μ := fun k ↦ (hmem k).integrable one_le_two
  have hx1 : MemLp (fun ω ↦ jdErrorVec (x_hat ω) E x t₁) 2 μ :=
    memLp_two_jdErrorVec hmem E x t₁
  have hx2 : MemLp (fun ω ↦ jdErrorVec (x_hat ω) E x t₂) 2 μ :=
    memLp_two_jdErrorVec hmem E x t₂
  have h1 : Integrable (fun ω ↦ jdErrorVec (x_hat ω) E x t₁) μ := hx1.integrable one_le_two
  have h2 : Integrable (fun ω ↦ jdErrorVec (x_hat ω) E x t₂) μ := hx2.integrable one_le_two
  have h12 : Integrable (fun ω ↦ jdErrorVec (x_hat ω) E x t₁ *
      jdErrorVec (x_hat ω) E x t₂) μ := hx1.integrable_mul hx2
  have heq : (fun ω ↦ (jdErrorVec (x_hat ω) E x t₁ - jdMeanVec E x t₁) *
      (jdErrorVec (x_hat ω) E x t₂ - jdMeanVec E x t₂)) =
      (fun ω ↦ jdErrorVec (x_hat ω) E x t₁ * jdErrorVec (x_hat ω) E x t₂ -
        jdMeanVec E x t₂ * jdErrorVec (x_hat ω) E x t₁ -
        jdMeanVec E x t₁ * jdErrorVec (x_hat ω) E x t₂ +
        jdMeanVec E x t₁ * jdMeanVec E x t₂) := by ext ω; ring
  rw [heq,
    integral_add (f := fun ω ↦ jdErrorVec (x_hat ω) E x t₁ * jdErrorVec (x_hat ω) E x t₂ -
        jdMeanVec E x t₂ * jdErrorVec (x_hat ω) E x t₁ -
        jdMeanVec E x t₁ * jdErrorVec (x_hat ω) E x t₂)
      (g := fun _ ↦ jdMeanVec E x t₁ * jdMeanVec E x t₂),
    integral_sub (f := fun ω ↦ jdErrorVec (x_hat ω) E x t₁ * jdErrorVec (x_hat ω) E x t₂ -
        jdMeanVec E x t₂ * jdErrorVec (x_hat ω) E x t₁)
      (g := fun ω ↦ jdMeanVec E x t₁ * jdErrorVec (x_hat ω) E x t₂),
    integral_sub (f := fun ω ↦ jdErrorVec (x_hat ω) E x t₁ * jdErrorVec (x_hat ω) E x t₂)
      (g := fun ω ↦ jdMeanVec E x t₂ * jdErrorVec (x_hat ω) E x t₁),
    integral_const_mul, integral_const_mul,
    integral_jdErrorVec_eq_jdMeanVec hint hmean t₁,
    integral_jdErrorVec_eq_jdMeanVec hint hmean t₂,
    integral_const]
  · simp only [probReal_univ, one_smul]
    rw [← cov_jdErrorVec_eq_jdCovEntry hmem hmean t₁ t₂]
    ring
  · exact h12
  · exact h1.const_mul _
  · exact h12.sub (h1.const_mul _)
  · exact h2.const_mul _
  · exact (h12.sub (h1.const_mul _)).sub (h2.const_mul _)
  · exact integrable_const _

/-- **Eq. (43)**: trace decomposition of
$\mathbb{E}[\Re[\hat{\mathbf{x}}^{\mathrm{H}}\mathbf{f}_t]\,
\Re[\mathbf{f}_{t'}^{\mathrm{H}}\hat{\mathbf{x}}]]$ into the four real/imaginary second-moment
matrices $\mathbf{C}_{\hat{\mathbf{x}}}^{(\Re,\Re)},
\mathbf{C}_{\hat{\mathbf{x}}}^{(\Im,\Re)},
\mathbf{C}_{\hat{\mathbf{x}}}^{(\Re,\Im)},
\mathbf{C}_{\hat{\mathbf{x}}}^{(\Im,\Im)}$. -/
theorem jdCovQuadTerm_eq_traces {Ω K_idx : Type*} [MeasurableSpace Ω] [Fintype K_idx]
    {μ : Measure Ω} {x_hat : Ω → K_idx → ℂ} (hmem : ∀ k, MemLp (fun ω ↦ x_hat ω k) 2 μ)
    (f₁ f₂ : K_idx → ℂ) :
    ∫ ω, (star (x_hat ω) ⬝ᵥ f₁).re * (star f₂ ⬝ᵥ x_hat ω).re ∂μ =
      (Matrix.vecMulVec (fun i ↦ (f₁ i).re) (fun j ↦ (f₂ j).re) *
          jdRealCrossCov μ x_hat Complex.re Complex.re).trace +
        (Matrix.vecMulVec (fun i ↦ (f₁ i).re) (fun j ↦ (f₂ j).im) *
          jdRealCrossCov μ x_hat Complex.im Complex.re).trace +
        (Matrix.vecMulVec (fun i ↦ (f₁ i).im) (fun j ↦ (f₂ j).re) *
          jdRealCrossCov μ x_hat Complex.re Complex.im).trace +
        (Matrix.vecMulVec (fun i ↦ (f₁ i).im) (fun j ↦ (f₂ j).im) *
          jdRealCrossCov μ x_hat Complex.im Complex.im).trace := by
  have hre₂ : ∀ ω, (star f₂ ⬝ᵥ x_hat ω).re = (star (x_hat ω) ⬝ᵥ f₂).re := by
    intro ω
    have hconj : star (star (x_hat ω) ⬝ᵥ f₂) = star f₂ ⬝ᵥ x_hat ω := by
      simp [dotProduct, mul_comm]
    rw [← hconj, Complex.star_def, Complex.conj_re]
  have hint_pair : ∀ (A B : ℂ → ℝ) (hA : ∀ k, MemLp (fun ω ↦ A (x_hat ω k)) 2 μ)
      (hB : ∀ k, MemLp (fun ω ↦ B (x_hat ω k)) 2 μ) (i j : K_idx),
      Integrable (fun ω ↦ A (x_hat ω i) * B (x_hat ω j)) μ :=
    fun _ _ hA hB i j ↦ (hA i).integrable_mul (hB j)
  have hre_lp : ∀ k, MemLp (fun ω ↦ (x_hat ω k).re) 2 μ :=
    fun k ↦ Complex.reCLM.comp_memLp' (hmem k)
  have him_lp : ∀ k, MemLp (fun ω ↦ (x_hat ω k).im) 2 μ :=
    fun k ↦ Complex.imCLM.comp_memLp' (hmem k)
  have htr : ∀ (u v : K_idx → ℝ) (A B : ℂ → ℝ),
      (Matrix.vecMulVec u v * jdRealCrossCov μ x_hat A B).trace =
        ∑ i : K_idx, ∑ j : K_idx, u i * v j * ∫ ω, A (x_hat ω j) * B (x_hat ω i) ∂μ := by
    intro u v A B
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      jdRealCrossCov_apply, mul_assoc]
  rw [htr, htr, htr, htr]
  have hexpand : ∀ ω, (star (x_hat ω) ⬝ᵥ f₁).re * (star f₂ ⬝ᵥ x_hat ω).re =
      ∑ i : K_idx, ∑ j : K_idx,
        ((f₁ i).re * (f₂ j).re * ((x_hat ω j).re * (x_hat ω i).re) +
         (f₁ i).re * (f₂ j).im * ((x_hat ω j).im * (x_hat ω i).re) +
         (f₁ i).im * (f₂ j).re * ((x_hat ω j).re * (x_hat ω i).im) +
         (f₁ i).im * (f₂ j).im * ((x_hat ω j).im * (x_hat ω i).im)) := by
    intro ω
    rw [hre₂ ω, re_star_dotProduct, re_star_dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexpand]
  have hint_term : ∀ i j : K_idx, Integrable (fun ω ↦
      (f₁ i).re * (f₂ j).re * ((x_hat ω j).re * (x_hat ω i).re) +
      (f₁ i).re * (f₂ j).im * ((x_hat ω j).im * (x_hat ω i).re) +
      (f₁ i).im * (f₂ j).re * ((x_hat ω j).re * (x_hat ω i).im) +
      (f₁ i).im * (f₂ j).im * ((x_hat ω j).im * (x_hat ω i).im)) μ := fun i j ↦
    ((hint_pair Complex.re Complex.re hre_lp hre_lp j i).const_mul _ |>.add
      ((hint_pair Complex.im Complex.re him_lp hre_lp j i).const_mul _)).add
      ((hint_pair Complex.re Complex.im hre_lp him_lp j i).const_mul _) |>.add
      ((hint_pair Complex.im Complex.im him_lp him_lp j i).const_mul _)
  rw [integral_finsetSum Finset.univ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_term i j)]
  have hsplit : ∀ i : K_idx,
      ∫ ω, ∑ j : K_idx,
        ((f₁ i).re * (f₂ j).re * ((x_hat ω j).re * (x_hat ω i).re) +
         (f₁ i).re * (f₂ j).im * ((x_hat ω j).im * (x_hat ω i).re) +
         (f₁ i).im * (f₂ j).re * ((x_hat ω j).re * (x_hat ω i).im) +
         (f₁ i).im * (f₂ j).im * ((x_hat ω j).im * (x_hat ω i).im)) ∂μ =
      (∑ j : K_idx, (f₁ i).re * (f₂ j).re * ∫ ω, (x_hat ω j).re * (x_hat ω i).re ∂μ) +
        (∑ j : K_idx, (f₁ i).re * (f₂ j).im * ∫ ω, (x_hat ω j).im * (x_hat ω i).re ∂μ) +
        (∑ j : K_idx, (f₁ i).im * (f₂ j).re * ∫ ω, (x_hat ω j).re * (x_hat ω i).im ∂μ) +
        (∑ j : K_idx, (f₁ i).im * (f₂ j).im * ∫ ω, (x_hat ω j).im * (x_hat ω i).im ∂μ) := by
    intro i
    rw [integral_finsetSum Finset.univ (fun j _ ↦ hint_term i j)]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 := (hint_pair Complex.re Complex.re hre_lp hre_lp j i).const_mul ((f₁ i).re * (f₂ j).re)
    have h2 := (hint_pair Complex.im Complex.re him_lp hre_lp j i).const_mul ((f₁ i).re * (f₂ j).im)
    have h3 := (hint_pair Complex.re Complex.im hre_lp him_lp j i).const_mul ((f₁ i).im * (f₂ j).re)
    have h4 := (hint_pair Complex.im Complex.im him_lp him_lp j i).const_mul ((f₁ i).im * (f₂ j).im)
    rw [integral_add
        (f := fun ω ↦ (f₁ i).re * (f₂ j).re * ((x_hat ω j).re * (x_hat ω i).re) +
          (f₁ i).re * (f₂ j).im * ((x_hat ω j).im * (x_hat ω i).re) +
          (f₁ i).im * (f₂ j).re * ((x_hat ω j).re * (x_hat ω i).im))
        (g := fun ω ↦ (f₁ i).im * (f₂ j).im * ((x_hat ω j).im * (x_hat ω i).im)),
      integral_add
        (f := fun ω ↦ (f₁ i).re * (f₂ j).re * ((x_hat ω j).re * (x_hat ω i).re) +
          (f₁ i).re * (f₂ j).im * ((x_hat ω j).im * (x_hat ω i).re))
        (g := fun ω ↦ (f₁ i).im * (f₂ j).re * ((x_hat ω j).re * (x_hat ω i).im)),
      integral_add
        (f := fun ω ↦ (f₁ i).re * (f₂ j).re * ((x_hat ω j).re * (x_hat ω i).re))
        (g := fun ω ↦ (f₁ i).re * (f₂ j).im * ((x_hat ω j).im * (x_hat ω i).re)),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    · exact h1
    · exact h2
    · exact h1.add h2
    · exact h3
    · exact (h1.add h2).add h3
    · exact h4
  simp_rw [hsplit, Finset.sum_add_distrib]

/-- The JD covariance matrix $\boldsymbol{\Sigma}^{(\mathrm{JD})}(\mathbf{x})$ is positive
semidefinite whenever $\hat{\mathbf{x}} \in L^2(\mu)$ and $\mathbb{E}[\hat{\mathbf{x}} \mid
\mathbf{x}] = \boldsymbol{\mathsf{e}}_{\mathbf{x}}$. -/
theorem posSemidef_jdCovMat {Ω K_idx : Type*} [MeasurableSpace Ω] [Fintype K_idx]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {x_hat : Ω → K_idx → ℂ}
    {E : (K_idx → ℂ) → K_idx → ℂ} {x : K_idx → ℂ} (T : Finset (K_idx → ℂ))
    (hmem : ∀ k, MemLp (fun ω ↦ x_hat ω k) 2 μ)
    (hmean : ∀ k, ∫ ω, x_hat ω k ∂μ = E x k) :
    (jdCovMat μ x_hat E x T).PosSemidef := by
  have hxi_lp : ∀ t : T, MemLp (fun ω ↦ jdErrorVec (x_hat ω) E x t.1 - jdMeanVec E x t.1) 2 μ :=
    fun t ↦ (memLp_two_jdErrorVec hmem E x t.1).sub (memLp_const _)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext t₁ t₂
    simp only [Matrix.conjTranspose_apply, star_trivial, jdCovMat, Matrix.of_apply,
      jdCovEntry_def, jdCovQuadTerm]
    congr 2
    · congr 1; ext ω; exact mul_comm _ _
    · exact mul_comm _ _
  · intro c
    have hsq_nonneg : 0 ≤ ∫ ω, (∑ t : T, c t *
        (jdErrorVec (x_hat ω) E x t.1 - jdMeanVec E x t.1)) ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hquad : ∫ ω, (∑ t : T, c t *
        (jdErrorVec (x_hat ω) E x t.1 - jdMeanVec E x t.1)) ^ 2 ∂μ =
        c ⬝ᵥ (jdCovMat μ x_hat E x T) *ᵥ c := by
      have hexp : ∀ ω, (∑ t : T, c t *
          (jdErrorVec (x_hat ω) E x t.1 - jdMeanVec E x t.1)) ^ 2 =
          ∑ t₁ : T, ∑ t₂ : T, c t₁ * c t₂ *
            ((jdErrorVec (x_hat ω) E x t₁.1 - jdMeanVec E x t₁.1) *
             (jdErrorVec (x_hat ω) E x t₂.1 - jdMeanVec E x t₂.1)) := by
        intro ω; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t₂ _ ↦ by ring
      simp_rw [hexp]
      rw [integral_finsetSum Finset.univ (f := fun t₁ ω ↦ ∑ t₂ : T, c t₁ * c t₂ *
          ((jdErrorVec (x_hat ω) E x t₁.1 - jdMeanVec E x t₁.1) *
           (jdErrorVec (x_hat ω) E x t₂.1 - jdMeanVec E x t₂.1)))]
      · simp only [dotProduct, Matrix.mulVec, jdCovMat, Matrix.of_apply]
        refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
        rw [integral_finsetSum Finset.univ (f := fun t₂ ω ↦ c t₁ * c t₂ *
            ((jdErrorVec (x_hat ω) E x t₁.1 - jdMeanVec E x t₁.1) *
             (jdErrorVec (x_hat ω) E x t₂.1 - jdMeanVec E x t₂.1))), Finset.mul_sum]
        · refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
          rw [integral_const_mul, integral_jdErrorVec_centered_mul hmem hmean t₁.1 t₂.1]
          ring
        · intro t₂ _; exact ((hxi_lp t₁).integrable_mul (hxi_lp t₂)).const_mul _
      · intro t₁ _; exact integrable_finsetSum _ fun t₂ _ ↦
          ((hxi_lp t₁).integrable_mul (hxi_lp t₂)).const_mul _
    simpa only [star_trivial] using hquad ▸ hsq_nonneg

/-- **Rank deficiency of $\boldsymbol{\Sigma}^{(\mathrm{JD})}(\mathbf{x})$ when
$|\mathcal{T}| > 2K$** (e.g., 16-QAM where $(L-1)L^{K-1} = 15 \cdot 16^{K-1} > 2K$ for all
$K \ge 1$): because $\boldsymbol{\xi}^{(\mathrm{JD})}$ is an affine image of
$(\Re[\hat{\mathbf{x}}], \Im[\hat{\mathbf{x}}]) \in \mathbb{R}^{2K}$,
$\det \boldsymbol{\Sigma}^{(\mathrm{JD})}(\mathbf{x}) = 0$ whenever $2K < |T|$. -/
theorem det_jdCovMat_eq_zero_of_card_gt {Ω K_idx : Type*} [MeasurableSpace Ω] [Fintype K_idx]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {x_hat : Ω → K_idx → ℂ}
    {E : (K_idx → ℂ) → K_idx → ℂ} {x : K_idx → ℂ} {T : Finset (K_idx → ℂ)}
    (hmem : ∀ k, MemLp (fun ω ↦ x_hat ω k) 2 μ)
    (hmean : ∀ k, ∫ ω, x_hat ω k ∂μ = E x k)
    (hcard : 2 * Fintype.card K_idx < T.card) :
    (jdCovMat μ x_hat E x T).det = 0 := by
  classical
  let Y : Ω → K_idx ⊕ K_idx → ℝ := fun ω s ↦ match s with
    | Sum.inl k => (x_hat ω k).re - (E x k).re
    | Sum.inr k => (x_hat ω k).im - (E x k).im
  let A : Matrix T (K_idx ⊕ K_idx) ℝ := Matrix.of fun t s ↦ match s with
    | Sum.inl k => -2 * (jdDiffVec E x t.1 k).re
    | Sum.inr k => -2 * (jdDiffVec E x t.1 k).im
  have hY_lp : ∀ s, MemLp (fun ω ↦ Y ω s) 2 μ := by
    rintro (k | k)
    · exact (Complex.reCLM.comp_memLp' (hmem k)).sub (memLp_const _)
    · exact (Complex.imCLM.comp_memLp' (hmem k)).sub (memLp_const _)
  let SigmaY : Matrix (K_idx ⊕ K_idx) (K_idx ⊕ K_idx) ℝ :=
    Matrix.of fun s₁ s₂ ↦ ∫ ω, Y ω s₁ * Y ω s₂ ∂μ
  have hfactor : jdCovMat μ x_hat E x T = A * SigmaY * Aᵀ := by
    ext t₁ t₂
    have hξ : ∀ (t : T) ω,
        jdErrorVec (x_hat ω) E x t.1 - jdMeanVec E x t.1 =
          ∑ s : K_idx ⊕ K_idx, A t s * Y ω s := by
      intro t ω
      rw [jdErrorVec_eq_affine, jdMeanVec_def]
      simp only [Fintype.sum_sum_type, A, Y, Matrix.of_apply, re_star_dotProduct,
        jdDiffVec_def, Pi.sub_apply]
      have hre_sum :
          -2 * ∑ k : K_idx, ((x_hat ω k).re * (E t.1 k - E x k).re +
              (x_hat ω k).im * (E t.1 k - E x k).im) +
            (2 * ∑ k : K_idx, ((E x k).re * (E t.1 k - E x k).re +
              (E x k).im * (E t.1 k - E x k).im)) =
          ∑ k : K_idx, (-2 * (E t.1 k - E x k).re * ((x_hat ω k).re - (E x k).re)) +
            ∑ k : K_idx, (-2 * (E t.1 k - E x k).im * ((x_hat ω k).im - (E x k).im)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      linarith
    simp only [jdCovMat, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [← integral_jdErrorVec_centered_mul hmem hmean t₁.1 t₂.1]
    have hprod_eq : ∀ ω, (jdErrorVec (x_hat ω) E x t₁.1 - jdMeanVec E x t₁.1) *
        (jdErrorVec (x_hat ω) E x t₂.1 - jdMeanVec E x t₂.1) =
        ∑ s₁ : K_idx ⊕ K_idx, ∑ s₂ : K_idx ⊕ K_idx,
          (A t₁ s₁ * A t₂ s₂) * (Y ω s₁ * Y ω s₂) := by
      intro ω; rw [hξ t₁ ω, hξ t₂ ω, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s₂ _ ↦ by ring
    simp_rw [hprod_eq]
    rw [integral_finsetSum Finset.univ (f := fun s₁ ω ↦ ∑ s₂ : K_idx ⊕ K_idx,
        (A t₁ s₁ * A t₂ s₂) * (Y ω s₁ * Y ω s₂))]
    · have hswap : ∑ s₂ : K_idx ⊕ K_idx,
          (∑ s₁ : K_idx ⊕ K_idx, A t₁ s₁ * SigmaY s₁ s₂) * A t₂ s₂ =
          ∑ s₁ : K_idx ⊕ K_idx, ∑ s₂ : K_idx ⊕ K_idx,
            (A t₁ s₁ * A t₂ s₂) * SigmaY s₁ s₂ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s₂ _ ↦ by ring
      rw [hswap]
      refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      rw [integral_finsetSum Finset.univ (f := fun s₂ ω ↦
          (A t₁ s₁ * A t₂ s₂) * (Y ω s₁ * Y ω s₂))]
      · refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
        rw [integral_const_mul]
        simp [SigmaY]
      · intro s₂ _; exact ((hY_lp s₁).integrable_mul (hY_lp s₂)).const_mul _
    · intro s₁ _; exact integrable_finsetSum _ fun s₂ _ ↦
        ((hY_lp s₁).integrable_mul (hY_lp s₂)).const_mul _
  rw [hfactor]
  have hfin : Module.finrank ℝ (T → ℝ) > Module.finrank ℝ (K_idx ⊕ K_idx → ℝ) := by
    simp only [Module.finrank_pi, Fintype.card_sum, Fintype.card_coe]
    omega
  have hnot_inj : ¬ Function.Injective (Matrix.toLin' Aᵀ) :=
    fun hinj ↦ absurd (LinearMap.finrank_le_finrank_of_injective hinj) (not_le_of_gt hfin)
  have hex : ∃ v : T → ℝ, Matrix.toLin' Aᵀ v = 0 ∧ v ≠ 0 := by
    rw [injective_iff_map_eq_zero] at hnot_inj
    push Not at hnot_inj
    exact hnot_inj
  obtain ⟨v, hv_ker, hv_ne⟩ := hex
  have hv_mul : (A * SigmaY * Aᵀ) *ᵥ v = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have h1 : Aᵀ *ᵥ v = 0 := by simpa [Matrix.toLin'_apply] using hv_ker
    rw [h1, Matrix.mulVec_zero, Matrix.mulVec_zero]
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hv_mul⟩

end JdMoments

/-! ### Section V-D & Appendix E-B/E-C: Gaussian Orthant Formula and Error Probability Bounds -/

section SerBounds

/-- Multivariate Gaussian orthant error probability
$1 - \mathbb{P}_{\mathbf{u} \sim \mathcal{N}(\boldsymbol{\mu}, \boldsymbol{\Sigma})}
[\mathbf{u} \ge \mathbf{0}]$ (Section V-D, Eq. (44)). -/
def jdErrorProbGaussian {T_idx : Type*} [Fintype T_idx] [DecidableEq T_idx]
    (μ_vec : EuclideanSpace ℝ T_idx) (SigmaMat : Matrix T_idx T_idx ℝ) : ℝ :=
  1 - (multivariateGaussian μ_vec SigmaMat).real {u : EuclideanSpace ℝ T_idx | ∀ t, 0 ≤ u t}

theorem jdErrorProbGaussian_def {T_idx : Type*} [Fintype T_idx] [DecidableEq T_idx]
    (μ_vec : EuclideanSpace ℝ T_idx) (SigmaMat : Matrix T_idx T_idx ℝ) :
    jdErrorProbGaussian μ_vec SigmaMat =
      1 - (multivariateGaussian μ_vec SigmaMat).real
        {u : EuclideanSpace ℝ T_idx | ∀ t, 0 ≤ u t} := (rfl)

/-- **Eq. (44)**: when $\boldsymbol{\Sigma}$ is positive definite,
`jdErrorProbGaussian` equals
$1 - (2\pi)^{-|T|/2} |\boldsymbol{\Sigma}|^{-1/2} \int_{\mathbb{R}_+^{|T|}}
\exp\!\big(-\frac{1}{2}(\mathbf{u} - \boldsymbol{\mu})^{\mathrm{T}} \boldsymbol{\Sigma}^{-1}
(\mathbf{u} - \boldsymbol{\mu})\big)\,\mathrm{d}\mathbf{u}$. -/
theorem jdErrorProbGaussian_eq_integral {T_idx : Type*} [Fintype T_idx] [DecidableEq T_idx]
    (μ_vec : EuclideanSpace ℝ T_idx) {SigmaMat : Matrix T_idx T_idx ℝ}
    (hSigma : SigmaMat.PosDef) :
    jdErrorProbGaussian μ_vec SigmaMat =
      1 - (2 * π) ^ (-(Fintype.card T_idx : ℝ) / 2) * SigmaMat.det ^ (-(1 : ℝ) / 2) *
        ∫ u in {u : EuclideanSpace ℝ T_idx | ∀ t, 0 ≤ u t},
          Real.exp (-⟪u - μ_vec, SigmaMat⁻¹.toEuclideanLin (u - μ_vec)⟫ / 2) := by
  have hS_meas : MeasurableSet {u : EuclideanSpace ℝ T_idx | ∀ t, 0 ≤ u t} := by
    have : {u : EuclideanSpace ℝ T_idx | ∀ t, 0 ≤ u t} =
        ⋂ t : T_idx, {u : EuclideanSpace ℝ T_idx | 0 ≤ u t} := by ext u; simp
    rw [this]
    exact MeasurableSet.iInter fun t ↦ measurableSet_le measurable_const
      ((EuclideanSpace.proj t).continuous.measurable)
  rw [jdErrorProbGaussian_def, TauCeti.Probability.multivariateGaussian_eq_withDensity hSigma μ_vec,
    MeasureTheory.measureReal_def, withDensity_apply _ hS_meas]
  have hreal : (∫⁻ u in {u : EuclideanSpace ℝ T_idx | ∀ t, 0 ≤ u t},
      TauCeti.Probability.multivariateGaussianPDF μ_vec SigmaMat u).toReal =
      ∫ u in {u : EuclideanSpace ℝ T_idx | ∀ t, 0 ≤ u t},
        TauCeti.Probability.multivariateGaussianPDFReal μ_vec SigmaMat u := by
    rw [← integral_toReal]
    · simp_rw [TauCeti.Probability.toReal_multivariateGaussianPDF]
    · exact (TauCeti.Probability.measurable_multivariateGaussianPDF μ_vec
        SigmaMat).aemeasurable.restrict
    · exact ae_of_all _ fun u ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top _ _ _
  rw [hreal]
  simp_rw [TauCeti.Probability.multivariateGaussianPDFReal_def, mul_assoc,
    integral_const_mul]

/-- Exact JD error event for UE $k$ at transmitted symbol vector $\mathbf{x}$
(Appendix E-B, Eq. (95)). -/
def jdErrorEvent {Ω K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    (S : Finset ℂ) (E : (K_idx → ℂ) → K_idx → ℂ) (x_hat : Ω → K_idx → ℂ)
    (k : K_idx) (x_true : K_idx → ℂ) : Set Ω :=
  {ω | ∃ t ∈ errorSymbolGrid K_idx S k (x_true k),
    ∀ l ∈ interferingSliceGrid S k (x_true k), jdDistSq (x_hat ω) E t ≤ jdDistSq (x_hat ω) E l}

/-- Unfolding lemma for `jdErrorEvent`. -/
lemma jdErrorEvent_def {Ω K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    (S : Finset ℂ) (E : (K_idx → ℂ) → K_idx → ℂ) (x_hat : Ω → K_idx → ℂ)
    (k : K_idx) (x_true : K_idx → ℂ) :
    jdErrorEvent S E x_hat k x_true =
      {ω | ∃ t ∈ errorSymbolGrid K_idx S k (x_true k),
        ∀ l ∈ interferingSliceGrid S k (x_true k),
          jdDistSq (x_hat ω) E t ≤ jdDistSq (x_hat ω) E l} := (rfl)

/-- Upper-bound JD error event $\{\omega : \min_{t \in \mathcal{T}}
[\boldsymbol{\xi}^{(\mathrm{JD})}]_t \le 0\}$
(Appendix E-B, Eqs. (98)–(99)). -/
def jdErrorUpperEvent {Ω K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    (S : Finset ℂ) (E : (K_idx → ℂ) → K_idx → ℂ) (x_hat : Ω → K_idx → ℂ)
    (k : K_idx) (x_true : K_idx → ℂ) : Set Ω :=
  {ω | ∃ t ∈ errorSymbolGrid K_idx S k (x_true k),
    jdDistSq (x_hat ω) E t ≤ jdDistSq (x_hat ω) E x_true}

/-- Unfolding lemma for `jdErrorUpperEvent`. -/
lemma jdErrorUpperEvent_def {Ω K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    (S : Finset ℂ) (E : (K_idx → ℂ) → K_idx → ℂ) (x_hat : Ω → K_idx → ℂ)
    (k : K_idx) (x_true : K_idx → ℂ) :
    jdErrorUpperEvent S E x_hat k x_true =
      {ω | ∃ t ∈ errorSymbolGrid K_idx S k (x_true k),
        jdDistSq (x_hat ω) E t ≤ jdDistSq (x_hat ω) E x_true} := (rfl)

/-- Exact JD error probability $\mathsf{P}_k^{(\mathrm{JD})}(\mathbf{x})$
(Eq. (95)). -/
def jdErrorProb {Ω K_idx : Type*} [MeasurableSpace Ω] [Fintype K_idx] [DecidableEq K_idx]
    (μ : Measure Ω) (S : Finset ℂ) (E : (K_idx → ℂ) → K_idx → ℂ) (x_hat : Ω → K_idx → ℂ)
    (k : K_idx) (x_true : K_idx → ℂ) : ℝ :=
  μ.real (jdErrorEvent S E x_hat k x_true)

/-- Unfolding lemma for `jdErrorProb`. -/
lemma jdErrorProb_def {Ω K_idx : Type*} [MeasurableSpace Ω] [Fintype K_idx] [DecidableEq K_idx]
    (μ : Measure Ω) (S : Finset ℂ) (E : (K_idx → ℂ) → K_idx → ℂ) (x_hat : Ω → K_idx → ℂ)
    (k : K_idx) (x_true : K_idx → ℂ) :
    jdErrorProb μ S E x_hat k x_true = μ.real (jdErrorEvent S E x_hat k x_true) := (rfl)

/-- Upper-bound JD error probability $\overline{\mathsf{P}}_k^{(\mathrm{JD})}(\mathbf{x})$
(Eq. (98)). -/
def jdErrorProbUpper {Ω K_idx : Type*} [MeasurableSpace Ω] [Fintype K_idx] [DecidableEq K_idx]
    (μ : Measure Ω) (S : Finset ℂ) (E : (K_idx → ℂ) → K_idx → ℂ) (x_hat : Ω → K_idx → ℂ)
    (k : K_idx) (x_true : K_idx → ℂ) : ℝ :=
  μ.real (jdErrorUpperEvent S E x_hat k x_true)

/-- Unfolding lemma for `jdErrorProbUpper`. -/
lemma jdErrorProbUpper_def {Ω K_idx : Type*} [MeasurableSpace Ω] [Fintype K_idx] [DecidableEq K_idx]
    (μ : Measure Ω) (S : Finset ℂ) (E : (K_idx → ℂ) → K_idx → ℂ) (x_hat : Ω → K_idx → ℂ)
    (k : K_idx) (x_true : K_idx → ℂ) :
    jdErrorProbUpper μ S E x_hat k x_true = μ.real (jdErrorUpperEvent S E x_hat k x_true) := (rfl)

/-- Equivalence of `jdErrorEvent` with the minimum-over-$\mathcal{T}$ vs.
minimum-over-$\mathcal{L}$ inequality in Eq. (95). -/
theorem jdErrorEvent_iff_inf'_le_inf' {Ω K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    {S : Finset ℂ} {E : (K_idx → ℂ) → K_idx → ℂ} {x_hat : Ω → K_idx → ℂ}
    {k : K_idx} {x_true : K_idx → ℂ} (htrue : x_true ∈ constellationGrid K_idx S)
    (hcard : 2 ≤ S.card) (ω : Ω) :
    ω ∈ jdErrorEvent S E x_hat k x_true ↔
      (errorSymbolGrid K_idx S k (x_true k)).inf'
          (errorSymbolGrid_nonempty (mem_constellationGrid.mp htrue k) hcard)
          (fun t ↦ jdDistSq (x_hat ω) E t) ≤
        (interferingSliceGrid S k (x_true k)).inf'
          ⟨x_true, by
            rw [interferingSliceGrid_def, Fintype.mem_piFinset]
            intro i
            split_ifs with hik
            · subst hik; exact Finset.mem_singleton_self _
            · exact mem_constellationGrid.mp htrue i⟩
          (fun l ↦ jdDistSq (x_hat ω) E l) := by
  have hT : (errorSymbolGrid K_idx S k (x_true k)).Nonempty :=
    errorSymbolGrid_nonempty (mem_constellationGrid.mp htrue k) hcard
  have hxL : x_true ∈ interferingSliceGrid S k (x_true k) := by
    rw [interferingSliceGrid_def, Fintype.mem_piFinset]
    intro i
    split_ifs with hik
    · subst hik; exact Finset.mem_singleton_self _
    · exact mem_constellationGrid.mp htrue i
  have hL : (interferingSliceGrid S k (x_true k)).Nonempty := ⟨x_true, hxL⟩
  constructor
  · rintro ⟨t, htT, htle⟩
    exact (Finset.inf'_le (fun u ↦ jdDistSq (x_hat ω) E u) htT).trans
      (Finset.le_inf' hL _ htle)
  · intro hinf
    obtain ⟨t, htT, hteq⟩ := Finset.exists_mem_eq_inf' hT (fun u ↦ jdDistSq (x_hat ω) E u)
    refine ⟨t, htT, fun l hlL ↦ ?_⟩
    rw [← hteq]
    exact hinf.trans (Finset.inf'_le _ hlL)

/-- **Appendix E-B (Eqs. (95)–(98))**:
$\mathsf{P}_k^{(\mathrm{JD})}(\mathbf{x}) \le
\overline{\mathsf{P}}_k^{(\mathrm{JD})}(\mathbf{x})$ for any $\mathbf{x} \in \mathcal{S}^K$. -/
theorem jdErrorProb_le_jdErrorProbUpper {Ω K_idx : Type*} [MeasurableSpace Ω] [Fintype K_idx]
    [DecidableEq K_idx] {μ : Measure Ω} [IsFiniteMeasure μ] {S : Finset ℂ}
    {E : (K_idx → ℂ) → K_idx → ℂ} {x_hat : Ω → K_idx → ℂ} {k : K_idx}
    {x_true : K_idx → ℂ} (htrue : x_true ∈ constellationGrid K_idx S)
    (_hmeas : MeasurableSet (jdErrorUpperEvent S E x_hat k x_true)) :
    jdErrorProb μ S E x_hat k x_true ≤ jdErrorProbUpper μ S E x_hat k x_true := by
  have hxL : x_true ∈ interferingSliceGrid S k (x_true k) := by
    rw [interferingSliceGrid_def, Fintype.mem_piFinset]
    intro i
    split_ifs with hik
    · subst hik; exact Finset.mem_singleton_self _
    · exact mem_constellationGrid.mp htrue i
  refine MeasureTheory.measureReal_mono ?_ (measure_ne_top μ _)
  rintro ω ⟨t, htT, htle⟩
  exact ⟨t, htT, htle x_true hxL⟩

/-- **Appendix E-B (Eqs. (99)–(101))**:
$\overline{\mathsf{P}}_k^{(\mathrm{JD})}(\mathbf{x}) = 1 - \mathbb{P}[\forall t \in \mathcal{T},\;
0 < [\boldsymbol{\xi}^{(\mathrm{JD})}]_t]$. -/
theorem jdErrorProbUpper_eq_one_sub_posOrthant {Ω K_idx : Type*} [MeasurableSpace Ω]
    [Fintype K_idx] [DecidableEq K_idx] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Finset ℂ} {E : (K_idx → ℂ) → K_idx → ℂ} {x_hat : Ω → K_idx → ℂ}
    (k : K_idx) (x_true : K_idx → ℂ)
    (hmeas : MeasurableSet
      {ω | ∀ t ∈ errorSymbolGrid K_idx S k (x_true k), 0 < jdErrorVec (x_hat ω) E x_true t}) :
    jdErrorProbUpper μ S E x_hat k x_true =
      1 - μ.real {ω | ∀ t ∈ errorSymbolGrid K_idx S k (x_true k),
        0 < jdErrorVec (x_hat ω) E x_true t} := by
  have hcomp : jdErrorUpperEvent S E x_hat k x_true =
      ({ω | ∀ t ∈ errorSymbolGrid K_idx S k (x_true k),
        0 < jdErrorVec (x_hat ω) E x_true t})ᶜ := by
    ext ω
    simp only [jdErrorUpperEvent, Set.mem_ofPred_eq, Set.mem_compl_iff, not_forall,
      not_lt, exists_prop, jdErrorVec_def, sub_nonpos]
  rw [jdErrorProbUpper, hcomp, measureReal_compl hmeas, probReal_univ]

/-- **Section V-D, Eq. (45)**: constellation-averaged JD SER upper bound
$\overline{\mathrm{SER}}_k^{(\mathrm{JD})} = \frac{1}{L^K}\sum_{\mathbf{x} \in \mathcal{S}^K}
\overline{\mathsf{P}}_k^{(\mathrm{JD})}(\mathbf{x})$. -/
def jdSerUpper {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    (S : Finset ℂ) (P_bar : (K_idx → ℂ) → ℝ) : ℝ :=
  (1 / (S.card : ℝ) ^ Fintype.card K_idx) * ∑ x ∈ constellationGrid K_idx S, P_bar x

/-- Unfolding lemma for `jdSerUpper`. -/
lemma jdSerUpper_def {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    (S : Finset ℂ) (P_bar : (K_idx → ℂ) → ℝ) :
    jdSerUpper S P_bar =
      (1 / (S.card : ℝ) ^ Fintype.card K_idx) * ∑ x ∈ constellationGrid K_idx S, P_bar x := (rfl)

/-- **Section V-D, Eq. (46)**: constellation-averaged H-USD SER
$\mathrm{SER}_k^{(\mathrm{H-USD})} = \frac{1}{L^K}\sum_{\mathbf{x} \in \mathcal{S}^K}
\mathsf{P}_k^{(\mathrm{H-USD})}(\mathbf{x})$. -/
def hsudSer {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    (S : Finset ℂ) (P_hsud : (K_idx → ℂ) → ℝ) : ℝ :=
  (1 / (S.card : ℝ) ^ Fintype.card K_idx) * ∑ x ∈ constellationGrid K_idx S, P_hsud x

/-- Unfolding lemma for `hsudSer`. -/
lemma hsudSer_def {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    (S : Finset ℂ) (P_hsud : (K_idx → ℂ) → ℝ) :
    hsudSer S P_hsud =
      (1 / (S.card : ℝ) ^ Fintype.card K_idx) * ∑ x ∈ constellationGrid K_idx S, P_hsud x := (rfl)

/-- Monotonicity of constellation-averaged SER under pointwise error-probability bounds. -/
theorem jdSer_le_jdSerUpper {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    (S : Finset ℂ) {P_jd P_bar : (K_idx → ℂ) → ℝ}
    (hle : ∀ x ∈ constellationGrid K_idx S, P_jd x ≤ P_bar x) :
    jdSerUpper S P_jd ≤ jdSerUpper S P_bar := by
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum hle) (by positivity)

/-- H-USD detection error vector entry $[\boldsymbol{\xi}^{(\mathrm{H-USD})}]_s =
|\hat{x}_k - \bar{\mathsf{e}}_k(s)|^2 - |\hat{x}_k - \bar{\mathsf{e}}_k(s_{\mathrm{true}})|^2$
(Appendix E-C). -/
def hsudErrorVec (x_hat_k : ℂ) (E_bar : ℂ → ℂ) (s_true s : ℂ) : ℝ :=
  ‖x_hat_k - E_bar s‖ ^ 2 - ‖x_hat_k - E_bar s_true‖ ^ 2

/-- Unfolding lemma for `hsudErrorVec`. -/
lemma hsudErrorVec_def (x_hat_k : ℂ) (E_bar : ℂ → ℂ) (s_true s : ℂ) :
    hsudErrorVec x_hat_k E_bar s_true s =
      ‖x_hat_k - E_bar s‖ ^ 2 - ‖x_hat_k - E_bar s_true‖ ^ 2 := (rfl)

/-- H-USD error event $\{\omega : \min_{s \in \mathcal{S} \setminus \{s_{\mathrm{true}}\}}
|\hat{x}_k - \bar{\mathsf{e}}_k(s)|^2 \le |\hat{x}_k - \bar{\mathsf{e}}_k(s_{\mathrm{true}})|^2\}$
(Appendix E-C, Eq. (102)). -/
def hsudErrorEvent {Ω : Type*} (S : Finset ℂ) (E_bar : ℂ → ℂ) (x_hat_k : Ω → ℂ)
    (s_true : ℂ) : Set Ω :=
  {ω | ∃ s ∈ S.erase s_true, ‖x_hat_k ω - E_bar s‖ ^ 2 ≤ ‖x_hat_k ω - E_bar s_true‖ ^ 2}

/-- Unfolding lemma for `hsudErrorEvent`. -/
lemma hsudErrorEvent_def {Ω : Type*} (S : Finset ℂ) (E_bar : ℂ → ℂ) (x_hat_k : Ω → ℂ)
    (s_true : ℂ) :
    hsudErrorEvent S E_bar x_hat_k s_true =
      {ω | ∃ s ∈ S.erase s_true, ‖x_hat_k ω - E_bar s‖ ^ 2 ≤ ‖x_hat_k ω - E_bar s_true‖ ^ 2} :=
  (rfl)

/-- Exact H-USD error probability $\mathsf{P}_k^{(\mathrm{H-USD})}(\mathbf{x})$
(Appendix E-C, Eq. (102)). -/
def hsudErrorProb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (S : Finset ℂ)
    (E_bar : ℂ → ℂ) (x_hat_k : Ω → ℂ) (s_true : ℂ) : ℝ :=
  μ.real (hsudErrorEvent S E_bar x_hat_k s_true)

/-- Unfolding lemma for `hsudErrorProb`. -/
lemma hsudErrorProb_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (S : Finset ℂ)
    (E_bar : ℂ → ℂ) (x_hat_k : Ω → ℂ) (s_true : ℂ) :
    hsudErrorProb μ S E_bar x_hat_k s_true = μ.real (hsudErrorEvent S E_bar x_hat_k s_true) := (rfl)

/-- **Appendix E-C (Eq. (102))**: positive-orthant complement form
of the H-USD error probability. -/
theorem hsudErrorProb_eq_one_sub_posOrthant {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (S : Finset ℂ) (E_bar : ℂ → ℂ)
    (x_hat_k : Ω → ℂ) (s_true : ℂ)
    (hmeas : MeasurableSet
      {ω | ∀ s ∈ S.erase s_true, 0 < hsudErrorVec (x_hat_k ω) E_bar s_true s}) :
    hsudErrorProb μ S E_bar x_hat_k s_true =
      1 - μ.real {ω | ∀ s ∈ S.erase s_true, 0 < hsudErrorVec (x_hat_k ω) E_bar s_true s} := by
  have hcomp : hsudErrorEvent S E_bar x_hat_k s_true =
      ({ω | ∀ s ∈ S.erase s_true, 0 < hsudErrorVec (x_hat_k ω) E_bar s_true s})ᶜ := by
    ext ω
    simp only [hsudErrorEvent, Set.mem_ofPred_eq, Set.mem_compl_iff, not_forall,
      not_lt, exists_prop, hsudErrorVec, sub_nonpos]
  rw [hsudErrorProb, hcomp, measureReal_compl hmeas, probReal_univ]

end SerBounds

/-! ### Non-Vacuity Witness (Section V-D, Appendices E-B & E-C) -/

/-- Intended-domain non-vacuity witness for Section V-D and Appendices E-B / E-C on
$K = M = \tau = 2$, $\rho = 1$, `witnessChannelCov`, `witnessPilotMat`, `witnessTransmitVec`, and
16-QAM `qam16Constellation`:
1. $|\mathcal{T}| = 240 > 4 = 2K$, so `jdCovMat` is positive semidefinite and rank-deficient
   (`det = 0`) over `channelNoiseLaw witnessChannelCov` with exact MRC expectation `E` from
   Theorem 1 (`expectedSoftSymbolMRC_canonical_eq_formula`).
2. Every error-probability bound `jdErrorProb ≤ jdErrorProbUpper`, positive-orthant complement
   identity (`jdErrorProbUpper_eq_one_sub_posOrthant`, `hsudErrorProb_eq_one_sub_posOrthant`),
   and constellation-averaged monotonicity `jdSer_le_jdSerUpper` hold on measurable sets. -/
theorem serAnalysis_nonvacuity_witness :
    let A_p := pilotBussgangGain 1 2 witnessChannelCov witnessPilotMat
    let C_rp := quantizedPilotCovClosedForm 1 2 witnessChannelCov witnessPilotMat
    let μ := channelNoiseLaw witnessChannelCov
    let x_hat :
        ((Fin 2 × Fin 2 → ℂ) × (Fin 2 × Fin 2 → ℂ) × (Fin 2 → ℂ)) → Fin 2 → ℂ :=
      fun ω k ↦ softEstimatedUE
        (mrcReceiver (blmmseChannelEstMat 1 witnessChannelCov witnessPilotMat A_p C_rp
          (quantizedPilotVec 1 2 (receivedPilotVec 1 witnessPilotMat ω.1 ω.2.1))))
        (quantizedDataVec 1 2 (receivedDataVec 1 (vecInv ω.1) witnessTransmitVec ω.2.2)) k
    let E : (Fin 2 → ℂ) → Fin 2 → ℂ := fun x k ↦
      expectedSoftSymbolMRC 1 2 witnessChannelCov witnessPilotMat A_p C_rp x k
    let T := errorSymbolGrid (Fin 2) qam16Constellation 0 (witnessTransmitVec 0)
    T.card = 240 ∧
      (jdCovMat μ x_hat E witnessTransmitVec T).PosSemidef ∧
      (jdCovMat μ x_hat E witnessTransmitVec T).det = 0 ∧
      jdErrorProb μ qam16Constellation E x_hat 0 witnessTransmitVec ≤
        jdErrorProbUpper μ qam16Constellation E x_hat 0 witnessTransmitVec ∧
      jdErrorProbUpper μ qam16Constellation E x_hat 0 witnessTransmitVec =
        1 - μ.real {ω | ∀ t ∈ T, 0 < jdErrorVec (x_hat ω) E witnessTransmitVec t} := by
  intro A_p C_rp μ x_hat E T
  have hT_card : T.card = 240 := by
    dsimp [T]
    rw [card_errorSymbolGrid_qam16 (witnessTransmitVec_mem_qam16Constellation 0)]
    norm_num
  have hmeas_q : ∀ f : ((Fin 2 × Fin 2 → ℂ) × (Fin 2 × Fin 2 → ℂ) × (Fin 2 → ℂ)) → ℂ,
      Measurable f → Measurable fun ω ↦ oneBitQuantizeScalar 1 2 (f ω) := by
    intro f hf
    have hsign_re : Measurable fun ω ↦ Real.sign (f ω).re :=
      TauCeti.measurable_real_sign.comp (Complex.continuous_re.measurable.comp hf)
    have hsign_im : Measurable fun ω ↦ Real.sign (f ω).im :=
      TauCeti.measurable_real_sign.comp (Complex.continuous_im.measurable.comp hf)
    have heq : (fun ω ↦ oneBitQuantizeScalar 1 2 (f ω)) =
        (fun ω ↦ (oneBitScale 1 2 : ℂ) * ((Real.sign (f ω).re : ℂ) +
          (Real.sign (f ω).im : ℂ) * Complex.I)) := by
      ext ω; apply Complex.ext <;> simp [oneBitQuantizeScalar_def]
    rw [heq]
    exact measurable_const.mul ((Complex.continuous_ofReal.measurable.comp hsign_re).add
      ((Complex.continuous_ofReal.measurable.comp hsign_im).mul_const Complex.I))
  have hxhat_eq : ∀ k : Fin 2, (fun ω ↦ x_hat ω k) = (fun ω ↦ ∑ m : Fin 2,
      star ((√(1 : ℝ) : ℂ) * ∑ p : Fin 2 × Fin 2,
        (witnessChannelCov k * (kroneckerPilotUE (Fin 2) witnessPilotMat k)ᵀ * A_p * C_rp⁻¹)
          m p * quantizedPilotVec 1 2 (receivedPilotVec 1 witnessPilotMat ω.1 ω.2.1) p) *
      quantizedDataVec 1 2 (receivedDataVec 1 (vecInv ω.1) witnessTransmitVec ω.2.2) m) := by
    intro k; ext ω
    dsimp [x_hat]
    rw [softEstimatedUE_mrcReceiver, dotProduct]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Pi.star_apply, blmmseChannelEstMat_apply, blmmseChannelEstUE_def,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Complex.star_def]
  have hmeas_xhat : ∀ k : Fin 2, Measurable (fun ω ↦ x_hat ω k) := by
    intro k
    rw [hxhat_eq k]
    refine Finset.measurable_sum _ fun m _ ↦ ?_
    have hm_r : Measurable fun ω : (Fin 2 × Fin 2 → ℂ) × (Fin 2 × Fin 2 → ℂ) × (Fin 2 → ℂ) ↦
        quantizedDataVec 1 2 (receivedDataVec 1 (vecInv ω.1) witnessTransmitVec ω.2.2) m := by
      simp only [quantizedDataVec_apply]
      refine hmeas_q _ ?_
      simp only [receivedDataVec_apply, Matrix.mulVec, dotProduct, vecInv_apply]
      exact (measurable_const.mul (Finset.measurable_sum _ fun k' _ ↦
        ((measurable_pi_apply (k', m)).comp measurable_fst).mul measurable_const)).add
        ((measurable_pi_apply m).comp (measurable_snd.comp measurable_snd))
    have hm_est : Measurable fun ω : (Fin 2 × Fin 2 → ℂ) × (Fin 2 × Fin 2 → ℂ) × (Fin 2 → ℂ) ↦
        (√(1 : ℝ) : ℂ) * ∑ p : Fin 2 × Fin 2,
          (witnessChannelCov k * (kroneckerPilotUE (Fin 2) witnessPilotMat k)ᵀ * A_p * C_rp⁻¹)
            m p * quantizedPilotVec 1 2 (receivedPilotVec 1 witnessPilotMat ω.1 ω.2.1) p := by
      refine measurable_const.mul (Finset.measurable_sum _ fun p _ ↦ measurable_const.mul ?_)
      simp only [quantizedPilotVec_apply]
      refine hmeas_q _ ?_
      simp only [receivedPilotVec_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct]
      exact (measurable_const.mul (Finset.measurable_sum _ fun k' _ ↦
        measurable_const.mul ((measurable_pi_apply k').comp measurable_fst))).add
        ((measurable_pi_apply p).comp (measurable_fst.comp measurable_snd))
    exact (continuous_star.measurable.comp hm_est).mul hm_r
  have hbound_q : ∀ (z : ℂ), ‖oneBitQuantizeScalar 1 2 z‖ ≤ √6 := by
    intro z
    rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply,
      oneBitQuantizeScalar_re, oneBitQuantizeScalar_im, oneBitScale_def]
    refine Real.sqrt_le_sqrt ?_
    have hre_sq : Real.sign z.re * Real.sign z.re ≤ 1 := by
      rcases lt_trichotomy z.re 0 with h | h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]
    have him_sq : Real.sign z.im * Real.sign z.im ≤ 1 := by
      rcases lt_trichotomy z.im 0 with h | h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]
    have hsc : √((1 * (2 : ℝ) + 1) / 2) * √((1 * (2 : ℝ) + 1) / 2) = 3 / 2 := by
      rw [← Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by positivity)]; norm_num
    nlinarith
  have hmem : ∀ k : Fin 2, MemLp (fun ω ↦ x_hat ω k) 2 μ := by
    intro k
    let M0 := ‖(√(1 : ℝ) : ℂ)‖ *
      (∑ m : Fin 2, ∑ p : Fin 2 × Fin 2,
        ‖(witnessChannelCov k * (kroneckerPilotUE (Fin 2) witnessPilotMat k)ᵀ * A_p * C_rp⁻¹)
          m p‖ * √6) * √6
    refine MemLp.of_bound (hmeas_xhat k).aestronglyMeasurable M0 (ae_of_all _ fun ω ↦ ?_)
    have hx := congrFun (hxhat_eq k) ω
    rw [hx]
    calc ‖∑ m : Fin 2, star ((√(1 : ℝ) : ℂ) * ∑ p : Fin 2 × Fin 2,
          (witnessChannelCov k * (kroneckerPilotUE (Fin 2) witnessPilotMat k)ᵀ * A_p * C_rp⁻¹)
            m p * quantizedPilotVec 1 2 (receivedPilotVec 1 witnessPilotMat ω.1 ω.2.1) p) *
          quantizedDataVec 1 2 (receivedDataVec 1 (vecInv ω.1) witnessTransmitVec ω.2.2) m‖
        ≤ ∑ m : Fin 2, ‖(√(1 : ℝ) : ℂ)‖ * (∑ p : Fin 2 × Fin 2,
          ‖(witnessChannelCov k * (kroneckerPilotUE (Fin 2) witnessPilotMat k)ᵀ * A_p * C_rp⁻¹)
            m p‖ * √6) * √6 := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
          rw [norm_mul, norm_star, norm_mul]
          refine mul_le_mul ?_ (by rw [quantizedDataVec_apply]; exact hbound_q _)
            (norm_nonneg _) (by positivity)
          refine mul_le_mul_of_nonneg_left
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)) (norm_nonneg _)
          rw [norm_mul, quantizedPilotVec_apply]
          exact mul_le_mul_of_nonneg_left (hbound_q _) (norm_nonneg _)
      _ = M0 := by
          simp only [M0, ← Finset.mul_sum, ← Finset.sum_mul]
  have hmean : ∀ k : Fin 2, ∫ ω, x_hat ω k ∂μ = E witnessTransmitVec k := fun k ↦ by
    dsimp [x_hat, E, μ]
    rw [expectedSoftSymbolMRC_def]
  have hmeas_xi : ∀ t : Fin 2 → ℂ,
      Measurable (fun ω ↦ jdErrorVec (x_hat ω) E witnessTransmitVec t) := by
    intro t
    simp only [jdErrorVec_def, jdDistSq_def]
    refine (Finset.measurable_sum _ fun i _ ↦ ?_).sub (Finset.measurable_sum _ fun i _ ↦ ?_)
    · exact ((hmeas_xhat i).sub measurable_const).norm.pow_const 2
    · exact ((hmeas_xhat i).sub measurable_const).norm.pow_const 2
  have hmeas_upper :
      MeasurableSet (jdErrorUpperEvent qam16Constellation E x_hat 0 witnessTransmitVec) := by
    have heq : jdErrorUpperEvent qam16Constellation E x_hat 0 witnessTransmitVec =
        ⋃ t ∈ T, {ω | jdDistSq (x_hat ω) E t ≤ jdDistSq (x_hat ω) E witnessTransmitVec} := by
      ext ω; simp [jdErrorUpperEvent, T]
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun t _ ↦ ?_
    simp only [jdDistSq_def]
    exact measurableSet_le
      (Finset.measurable_sum _ fun i _ ↦ ((hmeas_xhat i).sub measurable_const).norm.pow_const 2)
      (Finset.measurable_sum _ fun i _ ↦ ((hmeas_xhat i).sub measurable_const).norm.pow_const 2)
  have hmeas_pos : MeasurableSet
      {ω | ∀ t ∈ T, 0 < jdErrorVec (x_hat ω) E witnessTransmitVec t} := by
    have heq : {ω | ∀ t ∈ T, 0 < jdErrorVec (x_hat ω) E witnessTransmitVec t} =
        ⋂ t ∈ T, {ω | 0 < jdErrorVec (x_hat ω) E witnessTransmitVec t} := by
      ext ω; simp
    rw [heq]
    exact Finset.measurableSet_biInter _ fun t _ ↦ measurableSet_lt measurable_const (hmeas_xi t)
  refine ⟨hT_card, posSemidef_jdCovMat T hmem hmean,
    det_jdCovMat_eq_zero_of_card_gt hmem hmean (by simp [hT_card]),
    jdErrorProb_le_jdErrorProbUpper
      (mem_constellationGrid.mpr witnessTransmitVec_mem_qam16Constellation) hmeas_upper,
    jdErrorProbUpper_eq_one_sub_posOrthant 0 witnessTransmitVec hmeas_pos⟩

end Papers.arxiv_2312_04183
end

