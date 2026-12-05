module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Rajat Subhra Hazra, Nandan
   Malhotra, "Limiting Spectra of inhomogeneous random graphs", arXiv:2312.02805 (v1),
   https://arxiv.org/abs/2312.02805. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02805.ConstKhorunzhyOp

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# All-`ℂ⁺` Khorunzhy Recursion Residuals in `WeightedContSpace`

Establishes vanishing Banach-space recursion residuals in `WeightedContSpace` for `E[g_N]` and
`E[G_N]` against `khorunzhyOp` and `constKhorunzhyOp` across the entire upper half-plane
`{z : ℂ | 0 < z.im}` (`arXiv:2312.02805v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.02805».tendsto_norm_meanWeightedResolventElem_sub_khorunzhyOp`:
  `‖E[g_N] - khorunzhyOp f μ_w λ z (E[g_N])‖ → 0` for every `z ∈ ℂ⁺`.
* `Papers.«arxiv-2312.02805».tendsto_norm_meanConstResolventElem_sub_constKhorunzhyOp`:
  `‖E[G_N] - constKhorunzhyOp f μ_w λ z (E[g_N])‖ → 0` for every `z ∈ ℂ⁺`.

## Source correspondence

`main.tex` (`arXiv:2312.02805v1`), Section 4.4:
* Eq. (4.24) (`\label{pap1-recursionafterconcentration}`), Proposition 4.7
  (`\label{pap1-Banachconcentration}`), and Eq. (4.31) (Theorem 2.7 intermediate step).
-/

public section

noncomputable section

open Complex Filter Matrix MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Real

namespace Papers.arxiv_2312_02805

private lemma prob_ier_approx {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ} {ε : ℕ → ℝ}
    {f : ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ} (hM : IsIERAdjacencyEnsemble P M ε f w) (N : ℕ) :
    IsProbabilityMeasure (P N) :=
  (isSymmetricBernoulliMatrix_def (P N) (M N) _ ▸ hM.symmBernoulli N).1

private lemma continuous_finset_sum_approx {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {F : ι → α → ℂ} (hF : ∀ k ∈ s, Continuous (F k)) :
    Continuous (fun x ↦ ∑ k ∈ s, F k x) := by
  classical
  have h := Finset.sum_induction (s := s) F Continuous
    (fun _ _ hf hg ↦ hf.add hg) continuous_const fun k hk ↦ hF k hk
  have hfn : (fun x ↦ ∑ k ∈ s, F k x) = ∑ k ∈ s, F k := by ext x; simp
  rwa [hfn]

private lemma abs_exp_neg_sub_exp_neg_le_approx {a b c : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : |Real.exp (-c * a) - Real.exp (-c * b)| ≤ c * |a - b| := by
  have h := norm_exp_sub_exp_le_of_re_nonpos (w₁ := ((-c * a : ℝ) : ℂ))
    (w₂ := ((-c * b : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; nlinarith)
    (by rw [Complex.ofReal_re]; nlinarith)
  rw [← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  refine h.trans_eq ?_
  rw [show -c * a - -c * b = -c * (a - b) by ring, abs_mul, abs_neg, abs_of_nonneg hc]

private lemma continuousOn_of_lip_Ici {E : Type*} [PseudoMetricSpace E] {G : ℝ → E} {L : ℝ}
    (hL : 0 ≤ L) (hG : ∀ ⦃y₁ y₂ : ℝ⦄, 0 ≤ y₁ → 0 ≤ y₂ → dist (G y₁) (G y₂) ≤ L * |y₁ - y₂|) :
    ContinuousOn G (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]; intro y₀ hy₀ ε hε
  refine ⟨ε / (L + 1), by positivity, fun y hy hdist ↦ (hG hy hy₀).trans_lt ?_⟩
  rw [Real.dist_eq] at hdist
  have hpos : 0 < ε / (L + 1) := by positivity
  calc L * |y - y₀| ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hdist.le hL
    _ < (L + 1) * (ε / (L + 1)) := by nlinarith
    _ = ε := mul_div_cancel₀ _ (by linarith)

private lemma integrable_of_bdd_lip_Ici {μ_w : ProbabilityMeasure ℝ}
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) {G : ℝ → ℂ} {M L : ℝ} (hL : 0 ≤ L)
    (hG_bnd : ∀ ⦃y : ℝ⦄, 0 ≤ y → ‖G y‖ ≤ M)
    (hG_lip : ∀ ⦃y₁ y₂ : ℝ⦄, 0 ≤ y₁ → 0 ≤ y₂ → ‖G y₁ - G y₂‖ ≤ L * |y₁ - y₂|) :
    Integrable G (μ_w : Measure ℝ) := by
  have hae : ∀ᵐ y ∂(μ_w : Measure ℝ), 0 ≤ y := ae_iff.mpr (by convert hμ using 2; ext y; simp)
  have hc := continuousOn_of_lip_Ici (E := ℂ) hL fun y₁ y₂ hy₁ hy₂ ↦ by
    rw [dist_eq_norm]; exact hG_lip hy₁ hy₂
  exact Integrable.mono' (integrable_const M)
    ((hc.comp_continuous (continuous_const.max continuous_id)
      fun y ↦ le_max_left 0 y).aestronglyMeasurable.congr
      (hae.mono fun y hy ↦ by simp [max_eq_right hy]))
    (hae.mono fun y hy ↦ hG_bnd hy)

private lemma continuous_expectedExp_approx {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {M : Ω → Matrix (Fin N) (Fin N) ℝ} {p : Fin N → Fin N → ℝ}
    (hM : IsSymmetricBernoulliMatrix P M p) (lam : ℝ) (f : ℝ → ℝ → ℝ) (w : ℕ → ℕ → ℝ)
    (z : ℂ) (y : ℝ) :
    Continuous fun v : ℝ ↦ ∫ ω, Complex.exp ((lam : ℂ) *
      weightedResolventFunctional f w (sparseScaledAdj lam (M ω)) z y (v / lam)) ∂P := by
  let μ := canonicalBernoulliMeasure p
  have hP := (isSymmetricBernoulliMatrix_def P M p ▸ hM).1
  have heq (v : ℝ) : ∫ ω, Complex.exp ((lam : ℂ) *
      weightedResolventFunctional f w (sparseScaledAdj lam (M ω)) z y (v / lam)) ∂P =
      ∑ σ : canonicalBernoulliSpace N, μ.real {σ} • Complex.exp ((lam : ℂ) *
        weightedResolventFunctional f w (sparseScaledAdj lam (canonicalBernoulliMatrix N σ))
          z y (v / lam)) := by
    rw [integral_eq_canonicalBernoulli hM fun B ↦ Complex.exp ((lam : ℂ) *
      weightedResolventFunctional f w (sparseScaledAdj lam B.1) z y (v / lam)),
      integral_fintype (integrable_of_fintype_discrete μ _)]
  simp_rw [heq]; exact continuous_finset_sum_approx Finset.univ fun σ _ ↦ by
    simp only [weightedResolventFunctional_apply]; fun_prop

private lemma norm_empirical_sub_integral_complex_le {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hw : HasLimitingWeightLaw w μ_w) (N : ℕ) {G : ℝ → ℂ} {M L : ℝ}
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hG_bnd : ∀ ⦃y : ℝ⦄, 0 ≤ y → ‖G y‖ ≤ M)
    (hG_lip : ∀ ⦃y₁ y₂ : ℝ⦄, 0 ≤ y₁ → 0 ≤ y₂ → ‖G y₁ - G y₂‖ ≤ L * |y₁ - y₂|) :
    ‖(((N + 1 : ℕ) : ℂ))⁻¹ * ∑ j : Fin (N + 1), G (w (N + 1) j) -
        ∫ y, G y ∂(μ_w : Measure ℝ)‖ ≤
      2 * max M L * blDiscrepancy (empiricalWeightMeasure w (N + 1)) μ_w := by
  have hint := integrable_of_bdd_lip_Ici (hasLimitingWeightLaw_def w μ_w ▸ hw).2.1 hL hG_bnd hG_lip
  have hre_int : (∫ y, G y ∂(μ_w : Measure ℝ)).re = ∫ y, (G y).re ∂(μ_w : Measure ℝ) :=
    (Complex.reCLM.integral_comp_comm hint).symm
  have him_int : (∫ y, G y ∂(μ_w : Measure ℝ)).im = ∫ y, (G y).im ∂(μ_w : Measure ℝ) :=
    (Complex.imCLM.integral_comp_comm hint).symm
  have hre_le := hw.abs_empirical_sub_integral_le_blDiscrepancy N hM
    (fun y hy ↦ (Complex.abs_re_le_norm (G y)).trans (hG_bnd hy))
    (fun y₁ y₂ hy₁ hy₂ ↦ (Complex.abs_re_le_norm (G y₁ - G y₂)).trans (hG_lip hy₁ hy₂))
  have him_le := hw.abs_empirical_sub_integral_le_blDiscrepancy N hM
    (fun y hy ↦ (Complex.abs_im_le_norm (G y)).trans (hG_bnd hy))
    (fun y₁ y₂ hy₁ hy₂ ↦ (Complex.abs_im_le_norm (G y₁ - G y₂)).trans (hG_lip hy₁ hy₂))
  have hemp_re : ((((N + 1 : ℕ) : ℂ))⁻¹ * ∑ j : Fin (N + 1), G (w (N + 1) j)).re =
      (((N + 1 : ℕ) : ℝ))⁻¹ * ∑ j : Fin (N + 1), (G (w (N + 1) j)).re := by
    have heq : ((((N + 1 : ℕ) : ℂ))⁻¹ : ℂ) = ((((N + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [heq, Complex.re_ofReal_mul, Complex.re_sum]
  have hemp_im : ((((N + 1 : ℕ) : ℂ))⁻¹ * ∑ j : Fin (N + 1), G (w (N + 1) j)).im =
      (((N + 1 : ℕ) : ℝ))⁻¹ * ∑ j : Fin (N + 1), (G (w (N + 1) j)).im := by
    have heq : ((((N + 1 : ℕ) : ℂ))⁻¹ : ℂ) = ((((N + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [heq, Complex.im_ofReal_mul, Complex.im_sum]
  have hnorm_split (z₀ : ℂ) : ‖z₀‖ ≤ |z₀.re| + |z₀.im| := by
    calc ‖z₀‖ = ‖(z₀.re : ℂ) + (z₀.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
      _ ≤ ‖(z₀.re : ℂ)‖ + ‖(z₀.im : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |z₀.re| + |z₀.im| := by simp
  refine (hnorm_split _).trans ?_
  rw [Complex.sub_re, Complex.sub_im, hemp_re, hemp_im, hre_int, him_int]
  linarith

private lemma integral_norm_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {φ : Ω → ℝ} (h1 : Integrable φ P)
    (h2 : Integrable (fun ω ↦ φ ω ^ 2) P) :
    ∫ ω, φ ω ∂P ≤ Real.sqrt (∫ ω, φ ω ^ 2 ∂P) := by
  set S : ℝ := ∫ ω, φ ω ^ 2 ∂P
  have hS_nn : 0 ≤ S := integral_nonneg fun _ ↦ sq_nonneg _
  have hle_t (t : ℝ) (ht : 0 < t) : ∫ ω, φ ω ∂P ≤ (t ^ 2 + S) / (2 * t) := by
    have hi := integral_mono (h1.const_mul (2 * t))
      (show Integrable (fun ω ↦ t ^ 2 + φ ω ^ 2) P from (integrable_const (t ^ 2)).add h2)
      fun ω ↦ by nlinarith [sq_nonneg (t - φ ω)]
    rw [integral_const_mul, integral_add (integrable_const _) h2, integral_const, smul_eq_mul,
      probReal_univ, one_mul] at hi
    exact (le_div_iff₀' (by positivity)).mpr hi
  rcases hS_nn.eq_or_lt with h0 | hpos
  · rw [← h0, Real.sqrt_zero]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    simpa [← h0] using (hle_t (2 * ε) (by positivity)).trans_eq (by
      rw [← h0, add_zero]; field_simp [hε.ne'])
  · have hne : Real.sqrt S ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    exact (hle_t (Real.sqrt S) (Real.sqrt_pos.mpr hpos)).trans_eq (by
      field_simp [hne]; rw [Real.sq_sqrt hS_nn]; ring)

private lemma sqrt_one_add_div_le_sum {lam v : ℝ} (hlam : 0 < lam) (hv : 0 ≤ v) :
    Real.sqrt (1 + v / lam) ≤ 1 + Real.sqrt v / Real.sqrt lam := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, div_pow, Real.sq_sqrt hv, Real.sq_sqrt hlam.le]
  nlinarith [div_nonneg (Real.sqrt_nonneg v) (Real.sqrt_nonneg lam)]

private lemma norm_bessel_expectedExp_sub_mean_le {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {lam C_f : ℝ} {f : ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ}
    (hlam : 0 < lam) {z : ℂ} (hz : 0 < z.im) (hf : IsIERKernel f) (hCf : 0 ≤ C_f)
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f)
    (hw : ∀ N : ℕ, ∀ i : Fin N, 0 ≤ w N i) (hM : IsIERAdjacencyEnsemble P M ε f w)
    (N : ℕ) {y : ℝ} (hy : 0 ≤ y) (u : ℝ≥0) :
    let mG := meanWeightedResolventElem P M lam f hf w hw
      (fun n ω ↦ (hM.symmBernoulli n).isSymm ω) N hz
    let Δ := fun ω : Ω (N + 1) ↦ weightedResolventElem f hf w (hw (N + 1))
      (sparseScaledAdj lam (M (N + 1) ω))
      (isSymm_sparseScaledAdj lam ((hM.symmBernoulli (N + 1)).isSymm ω)) hz - mG
    ‖besselTransform z (fun v ↦ ∫ ω, Complex.exp ((lam : ℂ) * weightedResolventFunctional f w
        (sparseScaledAdj lam (M (N + 1) ω)) z y (v / lam)) ∂(P (N + 1))) (u : ℝ) -
      besselTransform z (fun v ↦ Complex.exp ((lam : ℂ) *
        mG (Real.toNNReal y, Real.toNNReal (v / lam)))) (u : ℝ)‖ ≤
      lam * Real.exp (2 * lam * C_f) * (3 / Real.sqrt z.im + (Real.sqrt lam)⁻¹ * z.im⁻¹) *
        Real.sqrt (∫ ω, ‖Δ ω‖ ^ 2 ∂(P (N + 1))) * Real.sqrt (1 + (u : ℝ)) := by
  intro mG Δ
  have hP := prob_ier_approx hM (N + 1)
  have hmG_bdd (p : ℝ≥0 × ℝ≥0) : ‖mG p‖ ≤ C_f :=
    norm_meanWeightedResolventElem_apply_le hf hCf hf_bdd hw hM N hz p
  have hΔ_int1 : Integrable (fun ω ↦ ‖Δ ω‖) (P (N + 1)) :=
    (integrable_of_symmBernoulli (hM.symmBernoulli (N + 1)) fun B ↦
      weightedResolventElem f hf w (hw (N + 1)) (sparseScaledAdj lam B.1)
        (isSymm_sparseScaledAdj lam B.2) hz - mG).norm
  have hΔ_int2 : Integrable (fun ω ↦ ‖Δ ω‖ ^ 2) (P (N + 1)) :=
    integrable_of_symmBernoulli (hM.symmBernoulli (N + 1)) fun B ↦
      ‖weightedResolventElem f hf w (hw (N + 1)) (sparseScaledAdj lam B.1)
        (isSymm_sparseScaledAdj lam B.2) hz - mG‖ ^ 2
  have hL2 := integral_norm_le_sqrt_integral_sq hΔ_int1 hΔ_int2
  have hdiff_v : ∀ᵐ v ∂(volume.restrict (Set.Ioi 0)),
      ‖(∫ ω, Complex.exp ((lam : ℂ) * weightedResolventFunctional f w
          (sparseScaledAdj lam (M (N + 1) ω)) z y (v / lam)) ∂(P (N + 1))) -
        Complex.exp ((lam : ℂ) * mG (Real.toNNReal y, Real.toNNReal (v / lam)))‖ ≤
        lam * Real.exp (2 * lam * C_f) * (1 + Real.sqrt v / Real.sqrt lam) *
          Real.sqrt (∫ ω, ‖Δ ω‖ ^ 2 ∂(P (N + 1))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv0 : 0 ≤ v := hv.le
    have hint_exp : Integrable (fun ω ↦ Complex.exp ((lam : ℂ) * weightedResolventFunctional f w
        (sparseScaledAdj lam (M (N + 1) ω)) z y (v / lam))) (P (N + 1)) :=
      integrable_of_symmBernoulli (hM.symmBernoulli (N + 1)) fun B ↦ Complex.exp ((lam : ℂ) *
        weightedResolventFunctional f w (sparseScaledAdj lam B.1) z y (v / lam))
    rw [show Complex.exp ((lam : ℂ) * mG (Real.toNNReal y, Real.toNNReal (v / lam))) =
        ∫ _ : Ω (N + 1), Complex.exp ((lam : ℂ) *
          mG (Real.toNNReal y, Real.toNNReal (v / lam))) ∂(P (N + 1)) by simp,
      ← integral_sub hint_exp (integrable_const _)]
    have hpt (ω : Ω (N + 1)) :
        ‖Complex.exp ((lam : ℂ) * weightedResolventFunctional f w
            (sparseScaledAdj lam (M (N + 1) ω)) z y (v / lam)) -
          Complex.exp ((lam : ℂ) * mG (Real.toNNReal y, Real.toNNReal (v / lam)))‖ ≤
          lam * Real.exp (2 * lam * C_f) * (1 + Real.sqrt v / Real.sqrt lam) * ‖Δ ω‖ := by
      have h1 : ‖(lam : ℂ) * weightedResolventFunctional f w
          (sparseScaledAdj lam (M (N + 1) ω)) z y (v / lam)‖ ≤ lam * C_f := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
        exact mul_le_mul_of_nonneg_left (norm_weightedResolventFunctional_le hf hCf hf_bdd
          (hw (N + 1)) (isSymm_sparseScaledAdj lam ((hM.symmBernoulli (N + 1)).isSymm ω)) hz hy
          (div_nonneg hv0 hlam.le)) hlam.le
      have h2 : ‖(lam : ℂ) * mG (Real.toNNReal y, Real.toNNReal (v / lam))‖ ≤ lam * C_f := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
        exact mul_le_mul_of_nonneg_left (hmG_bdd _) hlam.le
      refine (norm_exp_sub_exp_le _ _).trans ?_
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
      have heq_Δ : weightedResolventFunctional f w (sparseScaledAdj lam (M (N + 1) ω)) z y
          (v / lam) - mG (Real.toNNReal y, Real.toNNReal (v / lam)) =
          Δ ω (Real.toNNReal y, Real.toNNReal (v / lam)) := by
        dsimp [Δ]; rw [WeightedContSpace.sub_apply, weightedResolventElem_apply,
          Real.coe_toNNReal y hy, Real.coe_toNNReal _ (div_nonneg hv0 hlam.le)]
      rw [heq_Δ]
      have hnorm_ap := (Δ ω).norm_apply_le (Real.toNNReal y) (Real.toNNReal (v / lam))
      rw [Real.coe_toNNReal _ (div_nonneg hv0 hlam.le)] at hnorm_ap
      have hrt := sqrt_one_add_div_le_sum hlam hv0
      calc _ ≤ (lam * (‖Δ ω‖ * (1 + Real.sqrt v / Real.sqrt lam))) * Real.exp (2 * lam * C_f) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hnorm_ap.trans (mul_le_mul_of_nonneg_left hrt
              (norm_nonneg _))) hlam.le)
              (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
    refine (norm_integral_le_of_norm_le (hΔ_int1.const_mul _)
      (Filter.Eventually.of_forall hpt)).trans ?_
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hL2 (by positivity)
  have hmG_cont : Continuous fun v : ℝ ↦
      Complex.exp ((lam : ℂ) * mG (Real.toNNReal y, Real.toNNReal (v / lam))) :=
    Complex.continuous_exp.comp (continuous_const.mul (mG.continuous_toFun.comp
      (continuous_const.prodMk (continuous_real_toNNReal.comp (continuous_id.div_const lam)))))
  exact norm_besselTransform_exp_sub_le hlam hz (Real.sqrt_nonneg _)
    (continuous_expectedExp_approx (hM.symmBernoulli (N + 1)) lam f w z y).aestronglyMeasurable
    hmG_cont.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦
      norm_expectedExp_le (hM.symmBernoulli (N + 1)) hlam hCf hf hf_bdd (hw (N + 1)) hz hy hv.le)
    (Filter.Eventually.of_forall fun _ ↦ by
      rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
        exact mul_le_mul_of_nonneg_left (hmG_bdd _) hlam.le)))
    hdiff_v u

private lemma tendsto_err_diag_and_sqrt_conc {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {lam : ℝ} {f : ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hf : IsLipschitzIERKernel f) (hε : IsSparseScaling ε lam)
    (hw : HasLimitingWeightLaw w μ_w) (hM : IsIERAdjacencyEnsemble P M ε f w) {z : ℂ}
    (hz : 0 < z.im) :
    Tendsto (fun N : ℕ ↦
      (((N + 1 : ℕ) : ℝ))⁻¹.sqrt + |((N + 1 : ℕ) : ℝ) * ε (N + 1) - lam|) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ ↦ Real.sqrt (∫ ω, ‖weightedResolventElem f hf.isIERKernel w
        ((hasLimitingWeightLaw_def w μ_w ▸ hw).1 (N + 1))
        (sparseScaledAdj lam (M (N + 1) ω))
        (isSymm_sparseScaledAdj lam ((hM.symmBernoulli (N + 1)).isSymm ω)) hz -
      meanWeightedResolventElem P M lam f hf.isIERKernel w
        (hasLimitingWeightLaw_def w μ_w ▸ hw).1 (fun n ω ↦ (hM.symmBernoulli n).isSymm ω)
        N hz‖ ^ 2 ∂(P (N + 1)))) atTop (𝓝 0) := by
  refine ⟨?_, ?_⟩
  · have h1 : Tendsto (fun N : ℕ ↦ (((N + 1 : ℕ) : ℝ))⁻¹.sqrt) atTop (𝓝 0) := by
      have hinv : Tendsto (fun N : ℕ ↦ (((N + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).comp
          (tendsto_add_atTop_nat 1)
      have hsq := (Real.continuous_sqrt.tendsto 0).comp hinv
      rw [Real.sqrt_zero] at hsq
      exact hsq
    have h2 : Tendsto (fun N : ℕ ↦ |((N + 1 : ℕ) : ℝ) * ε (N + 1) - lam|) atTop (𝓝 0) := by
      have hprod := (isSparseScaling_def ε lam ▸ hε).2.2.comp (tendsto_add_atTop_nat 1)
      simpa using (hprod.sub_const lam).abs
    simpa using h1.add h2
  · have hconc := tendsto_sq_norm_weightedResolventElem_sub_expectation hf hε hw hM hz
    have hsq := (Real.continuous_sqrt.tendsto 0).comp hconc
    rw [Real.sqrt_zero] at hsq
    simp only [meanWeightedResolventElem_def]
    exact hsq

private lemma norm_empiricalSum_sub_khorunzhyIntegral_le {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ} {ε : ℕ → ℝ} {lam C_f C_L M_g L_g : ℝ}
    {f : ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hlam : 0 < lam) {z : ℂ} (hz : 0 < z.im) (hf : IsIERKernel f) (hCf : 0 ≤ C_f)
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f) (hCL : 0 ≤ C_L)
    (hf_lip : ∀ ⦃x₁ x₂ y : ℝ⦄, 0 ≤ x₁ → 0 ≤ x₂ → 0 ≤ y → |f x₁ y - f x₂ y| ≤ C_L * |x₁ - x₂|)
    (hw : HasLimitingWeightLaw w μ_w) (hM : IsIERAdjacencyEnsemble P M ε f w)
    {g : ℝ → ℝ} (hMg : 0 ≤ M_g) (hLg : 0 ≤ L_g)
    (hg_bdd : ∀ ⦃y : ℝ⦄, 0 ≤ y → 0 ≤ g y ∧ g y ≤ M_g)
    (hg_lip : ∀ ⦃y₁ y₂ : ℝ⦄, 0 ≤ y₁ → 0 ≤ y₂ → |g y₁ - g y₂| ≤ L_g * |y₁ - y₂|)
    (N : ℕ) (u : ℝ≥0) :
    let hw_nn := (hasLimitingWeightLaw_def w μ_w ▸ hw).1
    let mG := meanWeightedResolventElem P M lam f hf w hw_nn
      (fun n ω ↦ (hM.symmBernoulli n).isSymm ω) N hz
    let B_N := fun y : ℝ ↦ besselTransform z (fun v ↦ ∫ ω, Complex.exp ((lam : ℂ) *
      weightedResolventFunctional f w (sparseScaledAdj lam (M (N + 1) ω)) z y (v / lam))
        ∂(P (N + 1))) (u : ℝ)
    let K₀ := 3 * Real.exp (lam * C_f) / Real.sqrt z.im
    let K₁ := 3 * lam * C_L * (Real.exp (lam * C_f) + Real.exp (2 * lam * C_f)) / Real.sqrt z.im
    let A_emp := M_g * lam * max C_f C_L * K₀
    let A_conc := M_g * lam * Real.exp (2 * lam * C_f) *
      (3 / Real.sqrt z.im + (Real.sqrt lam)⁻¹ * z.im⁻¹)
    ‖(((N + 1 : ℕ) : ℂ))⁻¹ * ∑ j : Fin (N + 1), (g (w (N + 1) j) : ℂ) *
          (Real.exp (-lam * empiricalDegree f w (N + 1) j) : ℂ) * B_N (w (N + 1) j) -
        ∫ y, ((g y * Real.exp (-lam * degreeFn f μ_w y) : ℝ) : ℂ) * besselTransform z (fun v ↦
          Complex.exp ((lam : ℂ) * mG (Real.toNNReal y, Real.toNNReal (v / lam)))) (u : ℝ)
          ∂(μ_w : Measure ℝ)‖ ≤
      ((A_emp + 2 * max (M_g * K₀) (L_g * K₀ + M_g * K₁)) *
          blDiscrepancy (empiricalWeightMeasure w (N + 1)) μ_w +
        A_conc * Real.sqrt (∫ ω, ‖weightedResolventElem f hf w (hw_nn (N + 1))
          (sparseScaledAdj lam (M (N + 1) ω))
          (isSymm_sparseScaledAdj lam ((hM.symmBernoulli (N + 1)).isSymm ω)) hz - mG‖ ^ 2
          ∂(P (N + 1)))) * Real.sqrt (1 + (u : ℝ)) := by
  intro hw_nn mG B_N K₀ K₁ A_emp A_conc
  have hP := prob_ier_approx hM (N + 1)
  have hμ := (hasLimitingWeightLaw_def w μ_w ▸ hw).2.1
  have hbl0 : 0 ≤ blDiscrepancy (empiricalWeightMeasure w (N + 1)) μ_w :=
    blDiscrepancy_nonneg _ _
  have hrt : Real.sqrt (u : ℝ) ≤ Real.sqrt (1 + (u : ℝ)) :=
    Real.sqrt_le_sqrt (by linarith [u.coe_nonneg])
  let G_y : ℝ → ℂ := fun y ↦ ((g y * Real.exp (-lam * degreeFn f μ_w y) : ℝ) : ℂ) * B_N y
  let S₁ : ℂ := (((N + 1 : ℕ) : ℂ))⁻¹ * ∑ j : Fin (N + 1), (g (w (N + 1) j) : ℂ) *
    (Real.exp (-lam * empiricalDegree f w (N + 1) j) : ℂ) * B_N (w (N + 1) j)
  let S₂ : ℂ := (((N + 1 : ℕ) : ℂ))⁻¹ * ∑ j : Fin (N + 1), G_y (w (N + 1) j)
  let S₃ : ℂ := ∫ y, G_y y ∂(μ_w : Measure ℝ)
  let S₄ : ℂ := ∫ y, ((g y * Real.exp (-lam * degreeFn f μ_w y) : ℝ) : ℂ) * besselTransform z
    (fun v ↦ Complex.exp ((lam : ℂ) * mG (Real.toNNReal y, Real.toNNReal (v / lam)))) (u : ℝ)
    ∂(μ_w : Measure ℝ)
  have hB_bnd (y : ℝ) (hy : 0 ≤ y) :
      ‖(Real.exp (-lam * degreeFn f μ_w y) : ℂ) * B_N y‖ ≤ K₀ * Real.sqrt (u : ℝ) :=
    norm_expectedExpBessel_le hlam hz hμ hf hCf hf_bdd hw_nn hM N hy
  have hB_lip (y₁ y₂ : ℝ) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) :
      ‖(Real.exp (-lam * degreeFn f μ_w y₁) : ℂ) * B_N y₁ -
        (Real.exp (-lam * degreeFn f μ_w y₂) : ℂ) * B_N y₂‖ ≤
        K₁ * Real.sqrt (u : ℝ) * |y₁ - y₂| :=
    norm_expectedExpBessel_sub_le hlam hz hμ hf hCf hf_bdd hCL hf_lip hw_nn hM N hy₁ hy₂
  have hG_bnd (y : ℝ) (hy : 0 ≤ y) : ‖G_y y‖ ≤ M_g * K₀ * Real.sqrt (1 + (u : ℝ)) := by
    dsimp [G_y]; rw [Complex.ofReal_mul, mul_assoc, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hg_bdd hy).1]
    exact (mul_le_mul ((hg_bdd hy).2) ((hB_bnd y hy).trans (mul_le_mul_of_nonneg_left hrt
      (by positivity))) (norm_nonneg _) hMg).trans_eq (by ring)
  have hG_lip (y₁ y₂ : ℝ) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) :
      ‖G_y y₁ - G_y y₂‖ ≤ (L_g * K₀ + M_g * K₁) * Real.sqrt (1 + (u : ℝ)) * |y₁ - y₂| := by
    dsimp only [G_y]
    set E₁ := (Real.exp (-lam * degreeFn f μ_w y₁) : ℂ) * B_N y₁
    set E₂ := (Real.exp (-lam * degreeFn f μ_w y₂) : ℂ) * B_N y₂
    rw [show ((g y₁ * Real.exp (-lam * degreeFn f μ_w y₁) : ℝ) : ℂ) * B_N y₁ -
        ((g y₂ * Real.exp (-lam * degreeFn f μ_w y₂) : ℝ) : ℂ) * B_N y₂ =
        ((g y₁ - g y₂ : ℝ) : ℂ) * E₁ + (g y₂ : ℂ) * (E₁ - E₂) by
        dsimp [E₁, E₂]; push_cast; ring]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg_bdd hy₂).1]
    calc _ ≤ (L_g * |y₁ - y₂|) * (K₀ * Real.sqrt (u : ℝ)) +
          M_g * (K₁ * Real.sqrt (u : ℝ) * |y₁ - y₂|) :=
        add_le_add (mul_le_mul (hg_lip hy₁ hy₂) (hB_bnd y₁ hy₁) (norm_nonneg _) (by positivity))
          (mul_le_mul (hg_bdd hy₂).2 (hB_lip y₁ y₂ hy₁ hy₂) (norm_nonneg _) hMg)
      _ = (L_g * K₀ + M_g * K₁) * Real.sqrt (u : ℝ) * |y₁ - y₂| := by ring
      _ ≤ (L_g * K₀ + M_g * K₁) * Real.sqrt (1 + (u : ℝ)) * |y₁ - y₂| := by
        have hsum0 : 0 ≤ L_g * K₀ + M_g * K₁ := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrt hsum0) (abs_nonneg _)
  have h12 : ‖S₁ - S₂‖ ≤ A_emp * blDiscrepancy (empiricalWeightMeasure w (N + 1)) μ_w *
      Real.sqrt (1 + (u : ℝ)) := by
    dsimp [S₁, S₂, G_y]; rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast,
      ← Finset.sum_sub_distrib]
    have hn_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hterm (j : Fin (N + 1)) : ‖(g (w (N + 1) j) : ℂ) *
        (Real.exp (-lam * empiricalDegree f w (N + 1) j) : ℂ) * B_N (w (N + 1) j) -
        ((g (w (N + 1) j) * Real.exp (-lam * degreeFn f μ_w (w (N + 1) j)) : ℝ) : ℂ) *
          B_N (w (N + 1) j)‖ ≤
        A_emp * blDiscrepancy (empiricalWeightMeasure w (N + 1)) μ_w * Real.sqrt (1 + (u : ℝ)) := by
      rw [show (g (w (N + 1) j) : ℂ) * (Real.exp (-lam * empiricalDegree f w (N + 1) j) : ℂ) *
          B_N (w (N + 1) j) -
          ((g (w (N + 1) j) * Real.exp (-lam * degreeFn f μ_w (w (N + 1) j)) : ℝ) : ℂ) *
            B_N (w (N + 1) j) = (g (w (N + 1) j) : ℂ) *
          (((Real.exp (-lam * empiricalDegree f w (N + 1) j) : ℂ) -
            (Real.exp (-lam * degreeFn f μ_w (w (N + 1) j)) : ℂ)) * B_N (w (N + 1) j)) by
          push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (hg_bdd (hw_nn (N + 1) j)).1]
      have hd_emp : 0 ≤ empiricalDegree f w (N + 1) j := by
        rw [empiricalDegree_apply]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦
          hf.nonneg (hw_nn (N + 1) j) (hw_nn (N + 1) k))
      have hd_fn : 0 ≤ degreeFn f μ_w (w (N + 1) j) :=
        degreeFn_nonneg hμ (fun _ _ hx hy ↦ hf.nonneg hx hy) (hw_nn (N + 1) j)
      have hdeg_diff : |empiricalDegree f w (N + 1) j - degreeFn f μ_w (w (N + 1) j)| ≤
          max C_f C_L * blDiscrepancy (empiricalWeightMeasure w (N + 1)) μ_w := by
        rw [empiricalDegree_apply, degreeFn_def, Finset.sum_congr rfl fun k _ ↦
          hf.symm (hw_nn (N + 1) j) (hw_nn (N + 1) k)]
        exact hw.abs_empirical_sub_integral_le_blDiscrepancy N hCf
          (fun y hy ↦ (abs_of_nonneg (hf.nonneg hy (hw_nn (N + 1) j))).symm ▸
            hf_bdd hy (hw_nn (N + 1) j))
          (fun y₁ y₂ hy₁ hy₂ ↦ hf_lip hy₁ hy₂ (hw_nn (N + 1) j))
      have hed : ‖(Real.exp (-lam * empiricalDegree f w (N + 1) j) : ℂ) -
          (Real.exp (-lam * degreeFn f μ_w (w (N + 1) j)) : ℂ)‖ ≤
          lam * max C_f C_L * blDiscrepancy (empiricalWeightMeasure w (N + 1)) μ_w := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact (abs_exp_neg_sub_exp_neg_le_approx hlam.le hd_emp hd_fn).trans
          ((mul_le_mul_of_nonneg_left hdeg_diff hlam.le).trans_eq (by ring))
      have hB_j := norm_besselTransform_le_sqrt hz (Real.exp_pos (lam * C_f)).le
        ((ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦
          norm_expectedExp_le (hM.symmBernoulli (N + 1)) hlam hCf hf hf_bdd (hw_nn (N + 1)) hz
            (hw_nn (N + 1) j) hv.le) (u : ℝ)
      rw [norm_mul]
      calc _ ≤ M_g * ((lam * max C_f C_L * blDiscrepancy (empiricalWeightMeasure w (N + 1)) μ_w) *
            ((3 * Real.exp (lam * C_f) / Real.sqrt z.im) * Real.sqrt (u : ℝ))) :=
          mul_le_mul (hg_bdd (hw_nn (N + 1) j)).2 (mul_le_mul hed hB_j (norm_nonneg _)
            (by positivity)) (by positivity) hMg
        _ ≤ _ := by dsimp [A_emp, K₀]; exact (mul_le_mul_of_nonneg_left hrt
            (by positivity)).trans_eq' (by ring)
    exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦
      hterm j).trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]))) (inv_nonneg.mpr hn_pos.le)).trans_eq (by field_simp [hn_pos.ne'])
  have h23 : ‖S₂ - S₃‖ ≤ 2 * max (M_g * K₀) (L_g * K₀ + M_g * K₁) *
      blDiscrepancy (empiricalWeightMeasure w (N + 1)) μ_w * Real.sqrt (1 + (u : ℝ)) := by
    have h := norm_empirical_sub_integral_complex_le hw N
      (M := M_g * K₀ * Real.sqrt (1 + (u : ℝ)))
      (L := (L_g * K₀ + M_g * K₁) * Real.sqrt (1 + (u : ℝ)))
      (by positivity) (by positivity) hG_bnd hG_lip
    rw [← max_mul_of_nonneg _ _ (Real.sqrt_nonneg _)] at h
    exact h.trans_eq (by ring)
  have hae : ∀ᵐ y ∂(μ_w : Measure ℝ), 0 ≤ y := ae_iff.mpr (by convert hμ using 2; ext y; simp)
  have hint_G := integrable_of_bdd_lip_Ici hμ (by positivity) hG_bnd hG_lip
  have hint_S4 : Integrable (fun y ↦ ((g y * Real.exp (-lam * degreeFn f μ_w y) : ℝ) : ℂ) *
      besselTransform z (fun v ↦ Complex.exp ((lam : ℂ) *
        mG (Real.toNNReal y, Real.toNNReal (v / lam)))) (u : ℝ)) (μ_w : Measure ℝ) := by
    have hbase := integrable_constKhorunzhy_integrand hlam hz hμ hf.continuousOn hCf
      (fun _ _ hx hy ↦ ⟨hf.nonneg hx hy, hf_bdd hx hy⟩) mG u
    have hc_g : ContinuousOn g (Set.Ici 0) := continuousOn_of_lip_Ici (E := ℝ) hLg
      fun y₁ y₂ hy₁ hy₂ ↦ by rw [Real.dist_eq]; exact hg_lip hy₁ hy₂
    have hmeas_g : AEStronglyMeasurable (fun y : ℝ ↦ (g y : ℂ)) (μ_w : Measure ℝ) :=
      (Complex.continuous_ofReal.comp (hc_g.comp_continuous (continuous_const.max continuous_id)
        fun y ↦ le_max_left 0 y)).aestronglyMeasurable.congr
        (hae.mono fun y hy ↦ by simp [max_eq_right hy])
    have hfn_eq : (fun y : ℝ ↦ ((g y * Real.exp (-lam * degreeFn f μ_w y) : ℝ) : ℂ) *
        besselTransform z (fun v ↦ Complex.exp ((lam : ℂ) *
          mG (Real.toNNReal y, Real.toNNReal (v / lam)))) (u : ℝ)) =
        fun y ↦ (g y : ℂ) * ((Real.exp (-lam * degreeFn f μ_w y) : ℂ) * besselTransform z
          (fun v ↦ Complex.exp ((lam : ℂ) *
            mG (Real.toNNReal y, Real.toNNReal (v / lam)))) (u : ℝ)) := by
      ext y; push_cast; ring
    rw [hfn_eq]
    refine Integrable.mono' (hbase.norm.const_mul M_g) (hmeas_g.mul hbase.aestronglyMeasurable) ?_
    filter_upwards [hae] with y hy
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hg_bdd hy).1]
    exact mul_le_mul_of_nonneg_right (hg_bdd hy).2 (norm_nonneg _)
  have h34 : ‖S₃ - S₄‖ ≤ A_conc * Real.sqrt (∫ ω, ‖weightedResolventElem f hf w (hw_nn (N + 1))
      (sparseScaledAdj lam (M (N + 1) ω))
      (isSymm_sparseScaledAdj lam ((hM.symmBernoulli (N + 1)).isSymm ω)) hz - mG‖ ^ 2
      ∂(P (N + 1))) * Real.sqrt (1 + (u : ℝ)) := by
    dsimp [S₃, S₄]; rw [← integral_sub hint_G hint_S4]
    refine (norm_integral_le_of_norm_le (integrable_const (A_conc * Real.sqrt
      (∫ ω, ‖weightedResolventElem f hf w (hw_nn (N + 1)) (sparseScaledAdj lam (M (N + 1) ω))
        (isSymm_sparseScaledAdj lam ((hM.symmBernoulli (N + 1)).isSymm ω)) hz - mG‖ ^ 2
        ∂(P (N + 1))) * Real.sqrt (1 + (u : ℝ)))) (hae.mono fun y hy ↦ ?_)).trans_eq (by simp)
    dsimp [G_y]; rw [← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (hg_bdd hy).1 (Real.exp_pos _).le)]
    have hge : g y * Real.exp (-lam * degreeFn f μ_w y) ≤ M_g :=
      (mul_le_of_le_one_right (hg_bdd hy).1 (Real.exp_le_one_iff.mpr (by
        nlinarith [degreeFn_nonneg hμ (fun _ _ hx' hy' ↦ hf.nonneg hx' hy') hy]))).trans
        (hg_bdd hy).2
    exact (mul_le_mul hge
      (norm_bessel_expectedExp_sub_mean_le hlam hz hf hCf hf_bdd hw_nn hM N hy u)
      (norm_nonneg _) hMg).trans_eq (by dsimp [A_conc]; ring)
  exact (norm_sub_le_norm_sub_add_norm_sub S₁ S₂ S₄).trans ((add_le_add h12
    ((norm_sub_le_norm_sub_add_norm_sub S₂ S₃ S₄).trans (add_le_add h23 h34))).trans_eq (by ring))

/-- All-`ℂ⁺` vanishing Khorunzhy fixed-point residual for `meanWeightedResolventElem`. -/
theorem tendsto_norm_meanWeightedResolventElem_sub_khorunzhyOp {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ} {ε : ℕ → ℝ} {lam : ℝ}
    {f : ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hf : IsLipschitzIERKernel f) (hε : IsSparseScaling ε lam)
    (hw : HasLimitingWeightLaw w μ_w) (hM : IsIERAdjacencyEnsemble P M ε f w)
    {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun N : ℕ ↦ ‖meanWeightedResolventElem P M lam f hf.isIERKernel w
        ((hasLimitingWeightLaw_def w μ_w ▸ hw).1) (fun n ω ↦ (hM.symmBernoulli n).isSymm ω) N hz -
      khorunzhyOp f μ_w lam z (meanWeightedResolventElem P M lam f hf.isIERKernel w
        ((hasLimitingWeightLaw_def w μ_w ▸ hw).1) (fun n ω ↦ (hM.symmBernoulli n).isSymm ω)
        N hz)‖) atTop (𝓝 0) := by
  have hlam : 0 < lam := (isSparseScaling_def ε lam ▸ hε).1
  have hw_nn := (hasLimitingWeightLaw_def w μ_w ▸ hw).1
  have hμ := (hasLimitingWeightLaw_def w μ_w ▸ hw).2.1
  obtain ⟨C_f, hCf, hf_bdd⟩ := hf.isIERKernel.exists_pos_bound
  obtain ⟨C_L, hCL, hf_lip⟩ := hf.exists_lipschitz
  obtain ⟨C₀, hC₀, hprop⟩ :=
    expected_weightedResolventFunctional_approx hε hf.isIERKernel hw_nn hM hz
  obtain ⟨herr_diag, hconc_lim⟩ := tendsto_err_diag_and_sqrt_conc hf hε hw hM hz
  let K₀ := 3 * Real.exp (lam * C_f) / Real.sqrt z.im
  let K₁ := 3 * lam * C_L * (Real.exp (lam * C_f) + Real.exp (2 * lam * C_f)) / Real.sqrt z.im
  let A_bl := max C_f C_L + C_f * lam * max C_f C_L * K₀ +
    2 * max (C_f * K₀) (C_L * K₀ + C_f * K₁)
  let A_conc := C_f * lam * Real.exp (2 * lam * C_f) *
    (3 / Real.sqrt z.im + (Real.sqrt lam)⁻¹ * z.im⁻¹)
  let rhs : ℕ → ℝ := fun N ↦
    C₀ * ((((N + 1 : ℕ) : ℝ))⁻¹.sqrt + |((N + 1 : ℕ) : ℝ) * ε (N + 1) - lam|) +
    A_bl * blDiscrepancy (empiricalWeightMeasure w (N + 1)) μ_w +
    A_conc * Real.sqrt (∫ ω, ‖weightedResolventElem f hf.isIERKernel w (hw_nn (N + 1))
      (sparseScaledAdj lam (M (N + 1) ω))
      (isSymm_sparseScaledAdj lam ((hM.symmBernoulli (N + 1)).isSymm ω)) hz -
      meanWeightedResolventElem P M lam f hf.isIERKernel w hw_nn
        (fun n ω ↦ (hM.symmBernoulli n).isSymm ω) N hz‖ ^ 2 ∂(P (N + 1)))
  have hrhs_lim : Tendsto rhs atTop (𝓝 0) := by
    simpa [rhs] using ((herr_diag.const_mul C₀).add
      ((tendsto_blDiscrepancy_zero_of_hasLimitingWeightLaw hw).const_mul A_bl)).add
      (hconc_lim.const_mul A_conc)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hrhs_lim
  have hrhs_nn : 0 ≤ rhs N := by
    dsimp [rhs]; have hbl0 := blDiscrepancy_nonneg (empiricalWeightMeasure w (N + 1)) μ_w
    have : 0 ≤ K₀ := by positivity
    have : 0 ≤ K₁ := by positivity
    have : 0 ≤ A_bl := by dsimp [A_bl]; positivity
    have : 0 ≤ A_conc := by positivity
    positivity
  rw [WeightedContSpace.norm_le_iff hrhs_nn]; rintro ⟨x, u⟩
  set mG := meanWeightedResolventElem P M lam f hf.isIERKernel w hw_nn
    (fun n ω ↦ (hM.symmBernoulli n).isSymm ω) N hz
  have hrt : Real.sqrt (u : ℝ) ≤ Real.sqrt (1 + (u : ℝ)) :=
    Real.sqrt_le_sqrt (by linarith [u.coe_nonneg])
  have h01 : ‖mG (x, u) - (((N + 1 : ℕ) : ℂ))⁻¹ * ∑ j : Fin (N + 1), (f (x : ℝ) (w (N + 1) j) : ℂ) *
      (1 - (Real.exp (-lam * empiricalDegree f w (N + 1) j) : ℂ) * besselTransform z
        (fun v ↦ ∫ ω, Complex.exp ((lam : ℂ) * weightedResolventFunctional f w
          (sparseScaledAdj lam (M (N + 1) ω)) z (w (N + 1) j) (v / lam)) ∂(P (N + 1)))
        (u : ℝ))‖ ≤ C₀ * ((((N + 1 : ℕ) : ℝ))⁻¹.sqrt +
      |((N + 1 : ℕ) : ℝ) * ε (N + 1) - lam|) * Real.sqrt (1 + (u : ℝ)) := by
    dsimp [mG]; rw [meanWeightedResolventElem_apply hf.isIERKernel hw_nn hM]
    exact (hprop N x.coe_nonneg u.coe_nonneg).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrt hC₀.le)
        (by positivity)).trans_eq (by ring))
  have hf_emp := hw.abs_empirical_sub_integral_le_blDiscrepancy N hCf.le
    (fun y hy ↦ (abs_of_nonneg (hf.isIERKernel.nonneg x.coe_nonneg hy)).symm ▸
      hf_bdd x.coe_nonneg hy)
    (fun y₁ y₂ hy₁ hy₂ ↦ by rw [hf.isIERKernel.symm x.coe_nonneg hy₁,
      hf.isIERKernel.symm x.coe_nonneg hy₂]; exact hf_lip hy₁ hy₂ x.coe_nonneg)
  have hbl0 := blDiscrepancy_nonneg (empiricalWeightMeasure w (N + 1)) μ_w
  have hlead : ‖((((N + 1 : ℕ) : ℝ))⁻¹ * ∑ j : Fin (N + 1), f (x : ℝ) (w (N + 1) j) : ℂ) -
      (degreeFn f μ_w (x : ℝ) : ℂ)‖ ≤
      max C_f C_L * blDiscrepancy (empiricalWeightMeasure w (N + 1)) μ_w *
        Real.sqrt (1 + (u : ℝ)) := by
    have hcast : ((((N + 1 : ℕ) : ℝ))⁻¹ * ∑ j : Fin (N + 1), f (x : ℝ) (w (N + 1) j) : ℂ) -
        (degreeFn f μ_w (x : ℝ) : ℂ) =
        (((((N + 1 : ℕ) : ℝ))⁻¹ * ∑ j : Fin (N + 1), f (x : ℝ) (w (N + 1) j) -
          degreeFn f μ_w (x : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    have hint_symm : degreeFn f μ_w (x : ℝ) = ∫ y : ℝ, f (x : ℝ) y ∂(μ_w : Measure ℝ) := by
      rw [degreeFn_def]
      refine integral_congr_ae ((ae_iff.mpr (by convert hμ using 2; ext y; simp)).mono
        fun y hy ↦ hf.isIERKernel.symm hy x.coe_nonneg)
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, hint_symm]
    refine hf_emp.trans (le_mul_of_one_le_right
      (mul_nonneg (le_trans hCf.le (le_max_left _ _)) hbl0) ?_)
    exact Real.one_le_sqrt.mpr (by linarith [u.coe_nonneg])
  set S_conc : ℝ := Real.sqrt (∫ ω, ‖weightedResolventElem f hf.isIERKernel w (hw_nn (N + 1))
    (sparseScaledAdj lam (M (N + 1) ω))
    (isSymm_sparseScaledAdj lam ((hM.symmBernoulli (N + 1)).isSymm ω)) hz - mG‖ ^ 2
    ∂(P (N + 1)))
  have htail := norm_empiricalSum_sub_khorunzhyIntegral_le hlam hz hf.isIERKernel hCf.le hf_bdd
    hCL hf_lip hw hM (g := fun y ↦ f (x : ℝ) y) hCf.le hCL
    (fun y hy ↦ ⟨hf.isIERKernel.nonneg x.coe_nonneg hy, hf_bdd x.coe_nonneg hy⟩)
    (fun y₁ y₂ hy₁ hy₂ ↦ by rw [hf.isIERKernel.symm x.coe_nonneg hy₁,
      hf.isIERKernel.symm x.coe_nonneg hy₂]; exact hf_lip hy₁ hy₂ x.coe_nonneg) N u
  dsimp only at htail
  change ‖_ - ∫ y, ((f (x : ℝ) y * Real.exp (-lam * degreeFn f μ_w y) : ℝ) : ℂ) *
      besselTransform z (fun v ↦ Complex.exp ((lam : ℂ) *
        mG (Real.toNNReal y, Real.toNNReal (v / lam)))) (u : ℝ) ∂(μ_w : Measure ℝ)‖ ≤
    ((C_f * lam * max C_f C_L * K₀ + 2 * max (C_f * K₀) (C_L * K₀ + C_f * K₁)) *
      blDiscrepancy (empiricalWeightMeasure w (N + 1)) μ_w + A_conc * S_conc) *
        Real.sqrt (1 + (u : ℝ)) at htail
  have hsum_eq : (((N + 1 : ℕ) : ℂ))⁻¹ * ∑ j : Fin (N + 1), (f (x : ℝ) (w (N + 1) j) : ℂ) *
      (1 - (Real.exp (-lam * empiricalDegree f w (N + 1) j) : ℂ) * besselTransform z
        (fun v ↦ ∫ ω, Complex.exp ((lam : ℂ) * weightedResolventFunctional f w
          (sparseScaledAdj lam (M (N + 1) ω)) z (w (N + 1) j) (v / lam)) ∂(P (N + 1)))
        (u : ℝ)) =
      ((((N + 1 : ℕ) : ℝ))⁻¹ * ∑ j : Fin (N + 1), f (x : ℝ) (w (N + 1) j) : ℂ) -
      (((N + 1 : ℕ) : ℂ))⁻¹ * ∑ j : Fin (N + 1), (f (x : ℝ) (w (N + 1) j) : ℂ) *
        (Real.exp (-lam * empiricalDegree f w (N + 1) j) : ℂ) * besselTransform z
        (fun v ↦ ∫ ω, Complex.exp ((lam : ℂ) * weightedResolventFunctional f w
          (sparseScaledAdj lam (M (N + 1) ω)) z (w (N + 1) j) (v / lam)) ∂(P (N + 1)))
        (u : ℝ) := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, Complex.ofReal_natCast,
      Complex.ofReal_inv, Complex.ofReal_sum, mul_assoc]
  rw [WeightedContSpace.sub_apply, khorunzhyOp_apply hlam hz hμ hf.isIERKernel.continuousOn hCf.le
    (fun _ _ hx hy ↦ ⟨hf.isIERKernel.nonneg hx hy, hf_bdd hx hy⟩) mG x u]
  let mid_sum : ℂ := (((N + 1 : ℕ) : ℂ))⁻¹ * ∑ j : Fin (N + 1), (f (x : ℝ) (w (N + 1) j) : ℂ) *
    (1 - (Real.exp (-lam * empiricalDegree f w (N + 1) j) : ℂ) * besselTransform z
      (fun v ↦ ∫ ω, Complex.exp ((lam : ℂ) * weightedResolventFunctional f w
        (sparseScaledAdj lam (M (N + 1) ω)) z (w (N + 1) j) (v / lam)) ∂(P (N + 1)))
      (u : ℝ))
  let lim_sub : ℂ := (degreeFn f μ_w (x : ℝ) : ℂ) - ∫ y, ((f (x : ℝ) y *
    Real.exp (-lam * degreeFn f μ_w y) : ℝ) : ℂ) * besselTransform z (fun v ↦
      Complex.exp ((lam : ℂ) * mG (Real.toNNReal y, Real.toNNReal (v / lam)))) (u : ℝ)
    ∂(μ_w : Measure ℝ)
  change ‖mG (x, u) - lim_sub‖ ≤ rhs N * Real.sqrt (1 + (u : ℝ))
  refine (norm_sub_le_norm_sub_add_norm_sub (mG (x, u)) mid_sum lim_sub).trans ?_
  have hdiff_mid : ‖mid_sum - lim_sub‖ ≤
      ((max C_f C_L + C_f * lam * max C_f C_L * K₀ +
          2 * max (C_f * K₀) (C_L * K₀ + C_f * K₁)) *
        blDiscrepancy (empiricalWeightMeasure w (N + 1)) μ_w + A_conc * S_conc) *
        Real.sqrt (1 + (u : ℝ)) := by
    dsimp only [mid_sum, lim_sub]
    rw [hsum_eq, sub_sub_sub_comm]
    refine (norm_sub_le _ _).trans ((add_le_add hlead htail).trans_eq ?_)
    ring
  refine (add_le_add h01 hdiff_mid).trans_eq ?_
  change _ = (C₀ * ((((N + 1 : ℕ) : ℝ))⁻¹.sqrt + |((N + 1 : ℕ) : ℝ) * ε (N + 1) - lam|) +
    A_bl * blDiscrepancy (empiricalWeightMeasure w (N + 1)) μ_w + A_conc * S_conc) *
    Real.sqrt (1 + (u : ℝ))
  dsimp [A_bl, A_conc, K₀, K₁]; ring

/-- All-`ℂ⁺` vanishing Khorunzhy residual for `meanConstResolventElem` evaluated at
`meanWeightedResolventElem`. -/
theorem tendsto_norm_meanConstResolventElem_sub_constKhorunzhyOp {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ} {ε : ℕ → ℝ} {lam : ℝ}
    {f : ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hf : IsLipschitzIERKernel f) (hε : IsSparseScaling ε lam)
    (hw : HasLimitingWeightLaw w μ_w) (hM : IsIERAdjacencyEnsemble P M ε f w)
    {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun N : ℕ ↦ ‖meanConstResolventElem P M lam
        (fun n ω ↦ (hM.symmBernoulli n).isSymm ω) N hz -
      constKhorunzhyOp f μ_w lam z (meanWeightedResolventElem P M lam f hf.isIERKernel w
        ((hasLimitingWeightLaw_def w μ_w ▸ hw).1) (fun n ω ↦ (hM.symmBernoulli n).isSymm ω)
        N hz)‖) atTop (𝓝 0) := by
  have hlam : 0 < lam := (isSparseScaling_def ε lam ▸ hε).1
  have hw_nn := (hasLimitingWeightLaw_def w μ_w ▸ hw).1
  have hμ := (hasLimitingWeightLaw_def w μ_w ▸ hw).2.1
  obtain ⟨C_f, hCf, hf_bdd⟩ := hf.isIERKernel.exists_pos_bound
  obtain ⟨C_L, hCL, hf_lip⟩ := hf.exists_lipschitz
  obtain ⟨C₀, hC₀, hprop⟩ := expected_resolventFunctionalG_approx hε hf.isIERKernel hw_nn hM hz
  obtain ⟨herr_diag, hconc_lim⟩ := tendsto_err_diag_and_sqrt_conc hf hε hw hM hz
  let K₀ := 3 * Real.exp (lam * C_f) / Real.sqrt z.im
  let K₁ := 3 * lam * C_L * (Real.exp (lam * C_f) + Real.exp (2 * lam * C_f)) / Real.sqrt z.im
  let A_bl := lam * max C_f C_L * K₀ + 2 * max K₀ K₁
  let A_conc := lam * Real.exp (2 * lam * C_f) *
    (3 / Real.sqrt z.im + (Real.sqrt lam)⁻¹ * z.im⁻¹)
  let rhs : ℕ → ℝ := fun N ↦
    C₀ * ((((N + 1 : ℕ) : ℝ))⁻¹.sqrt + |((N + 1 : ℕ) : ℝ) * ε (N + 1) - lam|) +
    A_bl * blDiscrepancy (empiricalWeightMeasure w (N + 1)) μ_w +
    A_conc * Real.sqrt (∫ ω, ‖weightedResolventElem f hf.isIERKernel w (hw_nn (N + 1))
      (sparseScaledAdj lam (M (N + 1) ω))
      (isSymm_sparseScaledAdj lam ((hM.symmBernoulli (N + 1)).isSymm ω)) hz -
      meanWeightedResolventElem P M lam f hf.isIERKernel w hw_nn
        (fun n ω ↦ (hM.symmBernoulli n).isSymm ω) N hz‖ ^ 2 ∂(P (N + 1)))
  have hrhs_lim : Tendsto rhs atTop (𝓝 0) := by
    simpa [rhs] using ((herr_diag.const_mul C₀).add
      ((tendsto_blDiscrepancy_zero_of_hasLimitingWeightLaw hw).const_mul A_bl)).add
      (hconc_lim.const_mul A_conc)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hrhs_lim
  have hrhs_nn : 0 ≤ rhs N := by
    dsimp [rhs]; have hbl0 := blDiscrepancy_nonneg (empiricalWeightMeasure w (N + 1)) μ_w
    have : 0 ≤ K₀ := by positivity
    have : 0 ≤ K₁ := by positivity
    have : 0 ≤ A_bl := by dsimp [A_bl]; positivity
    have : 0 ≤ A_conc := by positivity
    positivity
  rw [WeightedContSpace.norm_le_iff hrhs_nn]; rintro ⟨x, u⟩
  set mG := meanWeightedResolventElem P M lam f hf.isIERKernel w hw_nn
    (fun n ω ↦ (hM.symmBernoulli n).isSymm ω) N hz
  set mC := meanConstResolventElem P M lam (fun n ω ↦ (hM.symmBernoulli n).isSymm ω) N hz
  set S_conc : ℝ := Real.sqrt (∫ ω, ‖weightedResolventElem f hf.isIERKernel w (hw_nn (N + 1))
    (sparseScaledAdj lam (M (N + 1) ω))
    (isSymm_sparseScaledAdj lam ((hM.symmBernoulli (N + 1)).isSymm ω)) hz - mG‖ ^ 2
    ∂(P (N + 1)))
  have hrt : Real.sqrt (u : ℝ) ≤ Real.sqrt (1 + (u : ℝ)) :=
    Real.sqrt_le_sqrt (by linarith [u.coe_nonneg])
  have h01 : ‖mC (x, u) - (1 - (((N + 1 : ℕ) : ℂ))⁻¹ * ∑ j : Fin (N + 1),
      (Real.exp (-lam * empiricalDegree f w (N + 1) j) : ℂ) * besselTransform z
        (fun v ↦ ∫ ω, Complex.exp ((lam : ℂ) * weightedResolventFunctional f w
          (sparseScaledAdj lam (M (N + 1) ω)) z (w (N + 1) j) (v / lam)) ∂(P (N + 1)))
        (u : ℝ))‖ ≤ C₀ * ((((N + 1 : ℕ) : ℝ))⁻¹.sqrt +
      |((N + 1 : ℕ) : ℝ) * ε (N + 1) - lam|) * Real.sqrt (1 + (u : ℝ)) := by
    dsimp [mC]; rw [meanConstResolventElem_apply hM]
    exact (hprop N u.coe_nonneg).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrt hC₀.le)
        (by positivity)).trans_eq (by ring))
  have htail := norm_empiricalSum_sub_khorunzhyIntegral_le hlam hz hf.isIERKernel hCf.le hf_bdd
    hCL hf_lip hw hM (g := fun _ ↦ (1 : ℝ)) zero_le_one le_rfl
    (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) (fun _ _ _ _ ↦ by simp) N u
  dsimp only at htail
  simp only [Complex.ofReal_one, one_mul, zero_mul, zero_add] at htail
  rw [WeightedContSpace.sub_apply, constKhorunzhyOp_apply hlam hz hμ hf.isIERKernel.continuousOn
    hCf.le (fun _ _ hx hy ↦ ⟨hf.isIERKernel.nonneg hx hy, hf_bdd hx hy⟩) mG x u]
  set mid : ℂ := (((N + 1 : ℕ) : ℂ))⁻¹ * ∑ j : Fin (N + 1),
    (Real.exp (-lam * empiricalDegree f w (N + 1) j) : ℂ) * besselTransform z
      (fun v ↦ ∫ ω, Complex.exp ((lam : ℂ) * weightedResolventFunctional f w
        (sparseScaledAdj lam (M (N + 1) ω)) z (w (N + 1) j) (v / lam)) ∂(P (N + 1))) (u : ℝ)
  set limI : ℂ := ∫ y, (Real.exp (-lam * degreeFn f μ_w y) : ℂ) * besselTransform z (fun v ↦
    Complex.exp ((lam : ℂ) * mG (Real.toNNReal y, Real.toNNReal (v / lam)))) (u : ℝ)
    ∂(μ_w : Measure ℝ)
  change ‖mid - limI‖ ≤ ((lam * max C_f C_L * K₀ + 2 * max K₀ K₁) *
      blDiscrepancy (empiricalWeightMeasure w (N + 1)) μ_w + A_conc * S_conc) *
    Real.sqrt (1 + (u : ℝ)) at htail
  rw [norm_sub_rev] at htail
  change ‖mC (x, u) - (1 - limI)‖ ≤ rhs N * Real.sqrt (1 + (u : ℝ))
  refine (norm_sub_le_norm_sub_add_norm_sub (mC (x, u)) (1 - mid) (1 - limI)).trans ?_
  rw [sub_sub_sub_cancel_left]
  refine (add_le_add h01 htail).trans_eq ?_
  change _ = (C₀ * ((((N + 1 : ℕ) : ℝ))⁻¹.sqrt + |((N + 1 : ℕ) : ℝ) * ε (N + 1) - lam|) +
    A_bl * blDiscrepancy (empiricalWeightMeasure w (N + 1)) μ_w + A_conc * S_conc) *
    Real.sqrt (1 + (u : ℝ))
  dsimp [A_bl, A_conc, K₀, K₁]; ring

end Papers.arxiv_2312_02805

end
