module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Doyon, Friedrich Hübner, Takato
   Yoshimura, "Generalised $T\bar{T}$-deformations of classical free particles",
   arXiv:2312.14855 (v1), https://arxiv.org/abs/2312.14855. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14855.FiniteVolumeTBA

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Scaled Finite-Volume Deviation, Uniform Spatial Equicontinuity, and Cauchy Limit

This module formalizes the finite-volume to infinite-volume scaling reduction in Section 5.3
(`Theorem \ref{theoTBA2}`, `\eqref{eq:uniformcontinuity}`–`\eqref{eq:proofTBA}`) of
Doyon–Hübner–Yoshimura (`arXiv:2312.14855v1`) under standard Lean axioms:

1. Scaled finite-volume pseudo-energy deviation `scaledDelta` (always finite on $\mathbb{R}^2$),
   multiplicative factorization $Y_L(Lx, \theta) = e^{-\beta(x, \theta)} e^{-\Delta_L(x, \theta)}$,
   uniform Lambert-$W_0$ bounds $-u \le \Delta_L(x, \theta) \le 0$ for all $0 \le A < 1$, and
   uniform spatial equicontinuity (`\eqref{eq:Deltavarepproof1}`).
2. Asymptotic integral operator `scaledDeltaInf`, uniform-in-$\theta$ convergence
   $|\Delta_L(x, \theta) - \Delta_L^\infty(x, \theta)| \to 0$, uniform-in-$\theta$ Cauchy
   estimates across scales $L_1, L_2 > 0$, and the limiting local pseudo-energy
   `localTBAPseudoEnergy`.

## Main declarations

- `scaledDelta`, `scaledDelta_def`, `finiteVolPseudoEnergy_scaled_eq`,
  `exp_neg_finiteVolPseudoEnergy_scaled`, `scaledDelta_bounds`, `measurable_scaledDelta`,
  `scaledDelta_sub_shift_le`
- `scaledDeltaInf`, `scaledDeltaInf_def`, `scaledDelta_sub_scaledDeltaInf_tendsto`,
  `scaledDelta_cauchy_le_of_bounds`, `scaledDelta_cauchy_le`, `scaledDeltaLimit`,
  `localTBAPseudoEnergy`

## Source correspondence

- `main.tex`, Section 5.3 (`Theorem \ref{theoTBA2}`,
  `\eqref{eq:beta0}`–`\eqref{eq:proofTBA}`, lines 1326–1467).

## Formalization notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2312_14855

open Filter Function MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Topology

/-! ### 1. Scaled Finite-Volume Deviation `scaledDelta` and Equicontinuity -/

/-- Scaled finite-volume pseudo-energy deviation
$\Delta_L(x, \theta) = -(2\pi)^{-1} \int L \psi_{x\theta}(L(x - q_1), \theta - q_2)
Y_L(L q_1, q_2)\,\mathrm{d}q$, always finite on $\mathbb{R}^2$. -/
def scaledDelta (P : BethePotential) (β : ℝ × ℝ → EReal) (L x θ : ℝ) : ℝ :=
  -(2 * Real.pi)⁻¹ * ∫ q : ℝ × ℝ, L * mixedDeriv P (L * (x - q.1)) (θ - q.2) *
    (treeGeneratingFun (boltzmannWeight β L) (betheEdgeKernel P) (betheEdgeKernel_symm P)
      (L * q.1, q.2)).toReal

lemma scaledDelta_def (P : BethePotential) (β : ℝ × ℝ → EReal) (L x θ : ℝ) :
    scaledDelta P β L x θ =
      -(2 * Real.pi)⁻¹ * ∫ q : ℝ × ℝ, L * mixedDeriv P (L * (x - q.1)) (θ - q.2) *
        (treeGeneratingFun (boltzmannWeight β L) (betheEdgeKernel P) (betheEdgeKernel_symm P)
          (L * q.1, q.2)).toReal := by rfl

lemma abs_exp_sub_exp_le {a b M : ℝ} (ha : a ≤ M) (hb : b ≤ M) :
    |Real.exp a - Real.exp b| ≤ Real.exp M * |a - b| := by
  have haux : ∀ u v : ℝ, u ≤ v → v ≤ M → Real.exp v - Real.exp u ≤ Real.exp M * (v - u) := by
    intro u v huv hvM
    have h1 : 1 - Real.exp (-(v - u)) ≤ v - u := by
      linarith [Real.add_one_le_exp (-(v - u))]
    have hfact : Real.exp v - Real.exp u = Real.exp v * (1 - Real.exp (-(v - u))) := by
      rw [mul_sub, mul_one, ← Real.exp_add, show v + -(v - u) = u by ring]
    have hnn : 0 ≤ 1 - Real.exp (-(v - u)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr huv)))
    rw [hfact]
    exact mul_le_mul (Real.exp_le_exp.mpr hvM) h1 hnn (Real.exp_pos M).le
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hab)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact haux a b hab hb
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact haux b a hba ha

private lemma integrable_scaledMixedDeriv (P : BethePotential)
    (hφ : Integrable (scatteringShift P)) {L : ℝ} (hL : 0 < L) (x θ : ℝ) :
    Integrable (fun q : ℝ × ℝ ↦ L * mixedDeriv P (L * (x - q.1)) (θ - q.2)) ∧
      (∫ q : ℝ × ℝ, L * mixedDeriv P (L * (x - q.1)) (θ - q.2)) = totalScatteringShift P := by
  let f : ℝ × ℝ → ℝ := fun q ↦ L * mixedDeriv P (L * (x - q.1)) (θ - q.2)
  have hf_nn : ∀ q, 0 ≤ f q := fun q ↦ mul_nonneg hL.le (mixedDeriv_nonneg P _ _)
  have hf_cont : Continuous f := continuous_const.mul ((continuous_mixedDeriv P).comp
    (((continuous_const.sub continuous_fst).const_mul L).prodMk (continuous_const.sub
      continuous_snd)))
  have hf_enn : (∫⁻ q : ℝ × ℝ, ENNReal.ofReal (f q)) = ENNReal.ofReal (totalScatteringShift P) := by
    rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ)]
    rw [MeasureTheory.lintegral_prod_symm (fun q : ℝ × ℝ ↦ ENNReal.ofReal (f q))
      (ENNReal.measurable_ofReal.comp hf_cont.measurable).aemeasurable]
    have hinner : ∀ θ' : ℝ,
        (∫⁻ x' : ℝ, ENNReal.ofReal (f (x', θ'))) = ENNReal.ofReal (scatteringShift P (θ - θ')) :=
      fun θ' ↦ by
        dsimp only [f]
        have hm1 : Measurable fun y : ℝ ↦ ENNReal.ofReal (mixedDeriv P y (θ - θ')) :=
          ENNReal.measurable_ofReal.comp (continuous_mixedDeriv_left P (θ - θ')).measurable
        have hm2 : Measurable fun u : ℝ ↦ ENNReal.ofReal (mixedDeriv P (L * u) (θ - θ')) :=
          hm1.comp (measurable_const_mul L)
        calc (∫⁻ x' : ℝ, ENNReal.ofReal (L * mixedDeriv P (L * (x - x')) (θ - θ')))
          _ = ENNReal.ofReal L *
                ∫⁻ x' : ℝ, ENNReal.ofReal (mixedDeriv P (L * (x - x')) (θ - θ')) := by
              simp_rw [ENNReal.ofReal_mul hL.le]
              exact lintegral_const_mul _ (hm2.comp (measurable_const.sub measurable_id))
          _ = ENNReal.ofReal L * ∫⁻ u : ℝ, ENNReal.ofReal (mixedDeriv P (L * u) (θ - θ')) := by
              congr 1
              exact MeasureTheory.lintegral_sub_left_eq_self
                (fun u ↦ ENNReal.ofReal (mixedDeriv P (L * u) (θ - θ'))) x
          _ = ∫⁻ y : ℝ, ENNReal.ofReal (mixedDeriv P y (θ - θ')) := by
              have hmap := lintegral_map hm1 (measurable_const_mul L) (μ := (volume : Measure ℝ))
              rw [Real.map_volume_mul_left hL.ne', abs_inv, abs_of_pos hL, lintegral_smul_measure,
                smul_eq_mul] at hmap
              change ENNReal.ofReal L *
                (∫⁻ u : ℝ, ENNReal.ofReal (mixedDeriv P (L * u) (θ - θ'))) = _
              rw [← hmap, ← mul_assoc, ENNReal.ofReal_inv_of_pos hL,
                ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hL).ne' ENNReal.ofReal_ne_top,
                one_mul]
          _ = ENNReal.ofReal (scatteringShift P (θ - θ')) := by
              rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (integrable_mixedDeriv P _)
                (Eventually.of_forall fun y ↦ mixedDeriv_nonneg P y _),
                ← scatteringShift_eq_integral]
    rw [show (fun θ' : ℝ ↦ ∫⁻ x' : ℝ, ENNReal.ofReal (f (x', θ'))) =
        fun θ' : ℝ ↦ ENNReal.ofReal (scatteringShift P (θ - θ')) from funext hinner]
    have hsub : (∫⁻ θ' : ℝ, ENNReal.ofReal (scatteringShift P (θ - θ'))) =
        ∫⁻ t : ℝ, ENNReal.ofReal (scatteringShift P t) :=
      MeasureTheory.lintegral_sub_left_eq_self
        (fun t ↦ ENNReal.ofReal (scatteringShift P t)) θ
    rw [hsub, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hφ
      (Eventually.of_forall fun t ↦ scatteringShift_nonneg P t), totalScatteringShift_apply]
  have hf_int : Integrable f := by
    refine integrable_toReal_of_lintegral_ne_top (ENNReal.measurable_ofReal.comp
      hf_cont.measurable).aemeasurable (hf_enn ▸ ENNReal.ofReal_ne_top) |>.congr
      (Eventually.of_forall fun q ↦ ENNReal.toReal_ofReal (hf_nn q))
  have hf_eq : (∫ q : ℝ × ℝ, f q) = totalScatteringShift P := by
    have h1 : ENNReal.ofReal (∫ q : ℝ × ℝ, f q) = ENNReal.ofReal (totalScatteringShift P) := by
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall hf_nn),
        hf_enn]
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hf_nn)
      (totalScatteringShift_nonneg P)).mp h1
  exact ⟨hf_int, hf_eq⟩

lemma beta_ne_bot {β : ℝ × ℝ → EReal} (hsup : boltzmannSup β < ⊤) (q : ℝ × ℝ) :
    β q ≠ ⊥ := fun hb ↦ hsup.ne <| top_le_iff.mp <| by
  rw [boltzmannSup_apply]
  exact (by simp [hb] : (⊤ : ℝ≥0∞) = EReal.exp (-β q)).trans_le
    (le_iSup (fun z : ℝ × ℝ ↦ EReal.exp (-β z)) q)

lemma boltzmannWeight_toReal_le_sup {β : ℝ × ℝ → EReal} (hsup : boltzmannSup β < ⊤)
    (q : ℝ × ℝ) : (EReal.exp (-β q)).toReal ≤ (boltzmannSup β).toReal := by
  have hne := hsup.ne
  rw [boltzmannSup_apply] at hne ⊢
  exact ENNReal.toReal_mono hne (le_iSup (fun z : ℝ × ℝ ↦ EReal.exp (-β z)) q)

private lemma integrable_treeGen_scaled_prod (P : BethePotential) {β : ℝ × ℝ → EReal}
    (hβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q)) (hφ : Integrable (scatteringShift P))
    (hsup : boltzmannSup β < ⊤) (hA : tbaCoupling P β < 1) {L : ℝ} (hL : 0 < L) (x θ : ℝ) :
    Integrable (fun q : ℝ × ℝ ↦ L * mixedDeriv P (L * (x - q.1)) (θ - q.2) *
      (treeGeneratingFun (boltzmannWeight β L) (betheEdgeKernel P) (betheEdgeKernel_symm P)
        (L * q.1, q.2)).toReal) := by
  obtain ⟨u, _, _, _, _, _, _, hY_bdd⟩ := exists_lambert_bound_of_lt_one P hβ hφ hsup hA
  have hmY := (measurable_treeGeneratingFun (betheEdgeKernel_symm P)
    (measurable_boltzmannWeight hβ L) (measurable_uncurry_betheEdgeKernel P)).comp
      ((continuous_fst.const_mul L).prodMk continuous_snd).measurable
  have hm_prod : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ L * mixedDeriv P (L * (x - q.1)) (θ - q.2) *
      (treeGeneratingFun (boltzmannWeight β L) (betheEdgeKernel P) (betheEdgeKernel_symm P)
        (L * q.1, q.2)).toReal) volume :=
    (((continuous_const.mul ((continuous_mixedDeriv P).comp
      (((continuous_const.sub continuous_fst).const_mul L).prodMk
        (continuous_const.sub continuous_snd)))).measurable).mul
      (ENNReal.measurable_toReal.comp hmY)).aestronglyMeasurable
  refine ((integrable_scaledMixedDeriv P hφ hL x θ).1.mul_const
    ((boltzmannSup β).toReal * Real.exp u)).mono' hm_prod (Eventually.of_forall fun q ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hL.le (mixedDeriv_nonneg P _ _)),
    abs_of_nonneg ENNReal.toReal_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hL.le (mixedDeriv_nonneg P _ _))
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hY_bdd L (L * q.1, q.2))
  rwa [ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos u).le)] at hle

/-- Exact decomposition $\varepsilon_L(L x, \theta) = \beta(x, \theta) + \Delta_L(x, \theta)$ in
`EReal`, valid even where $\beta(x, \theta) = +\infty$. -/
theorem finiteVolPseudoEnergy_scaled_eq (P : BethePotential) {β : ℝ × ℝ → EReal}
    (hβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q)) (hφ : Integrable (scatteringShift P))
    (hsup : boltzmannSup β < ⊤) (hA : tbaCoupling P β < 1) {L : ℝ} (hL : 0 < L)
    (x θ : ℝ) :
    finiteVolPseudoEnergy P β L (L * x, θ) = β (x, θ) + (scaledDelta P β L x θ : EReal) := by
  have htba := finiteVolPseudoEnergy_eq_tba P hβ hφ hsup hA L (L * x, θ)
  rw [mul_div_cancel_left₀ x hL.ne'] at htba
  rw [htba]; congr 2
  have hint_q := integrable_finiteVolTBAConv P hβ hφ hsup hA L (L * x, θ)
  have hint_s := integrable_treeGen_scaled_prod P hβ hφ hsup hA hL x θ
  have h1 : (∫ q : ℝ × ℝ, (2 * Real.pi)⁻¹ * mixedDeriv P (L * x - q.1) (θ - q.2) *
      mbFreeEnergy (finiteVolPseudoEnergy P β L q)) =
      ∫ q₂ : ℝ, ∫ q₁ : ℝ, (2 * Real.pi)⁻¹ * mixedDeriv P (L * x - q₁) (θ - q₂) *
        mbFreeEnergy (finiteVolPseudoEnergy P β L (q₁, q₂)) := by
    rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ)]
    exact MeasureTheory.integral_prod_symm _ (Measure.volume_eq_prod (α := ℝ) (β := ℝ) ▸ hint_q)
  have h2 : ∀ q₂ : ℝ, (∫ q₁ : ℝ, (2 * Real.pi)⁻¹ * mixedDeriv P (L * x - q₁) (θ - q₂) *
      mbFreeEnergy (finiteVolPseudoEnergy P β L (q₁, q₂))) =
      ∫ u₁ : ℝ, L * ((2 * Real.pi)⁻¹ * mixedDeriv P (L * (x - u₁)) (θ - q₂) *
        mbFreeEnergy (finiteVolPseudoEnergy P β L (L * u₁, q₂))) := fun q₂ ↦ by
    have hcomp := MeasureTheory.Measure.integral_comp_mul_left (fun q₁ : ℝ ↦
      (2 * Real.pi)⁻¹ * mixedDeriv P (L * x - q₁) (θ - q₂) *
        mbFreeEnergy (finiteVolPseudoEnergy P β L (q₁, q₂))) L
    rw [abs_inv, abs_of_pos hL, smul_eq_mul] at hcomp
    have hmul := congrArg (L * ·) hcomp
    rw [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul] at hmul
    rw [← hmul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u₁ ↦ ?_)
    dsimp only; rw [show L * x - L * u₁ = L * (x - u₁) by ring]
  have hint_mb : Integrable (fun q : ℝ × ℝ ↦ L * ((2 * Real.pi)⁻¹ *
      mixedDeriv P (L * (x - q.1)) (θ - q.2) *
        mbFreeEnergy (finiteVolPseudoEnergy P β L (L * q.1, q.2)))) :=
    (hint_s.const_mul (-(2 * Real.pi)⁻¹)).congr (Eventually.of_forall fun q ↦ by
      dsimp only; rw [mbFreeEnergy_finiteVolPseudoEnergy]; ring)
  have h3 : (∫ q₂ : ℝ, ∫ u₁ : ℝ, L * ((2 * Real.pi)⁻¹ * mixedDeriv P (L * (x - u₁)) (θ - q₂) *
      mbFreeEnergy (finiteVolPseudoEnergy P β L (L * u₁, q₂)))) =
      ∫ q : ℝ × ℝ, L * ((2 * Real.pi)⁻¹ * mixedDeriv P (L * (x - q.1)) (θ - q.2) *
        mbFreeEnergy (finiteVolPseudoEnergy P β L (L * q.1, q.2))) := by
    rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ)]
    exact (MeasureTheory.integral_prod_symm _
      (Measure.volume_eq_prod (α := ℝ) (β := ℝ) ▸ hint_mb)).symm
  rw [h1]; simp_rw [h2]; rw [h3, scaledDelta_def, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
  dsimp only; rw [mbFreeEnergy_finiteVolPseudoEnergy]; ring

/-- Exact multiplicative factorization
$Y_L(Lx, \theta) = e^{-\beta(x, \theta)} e^{-\Delta_L(x, \theta)}$. -/
theorem exp_neg_finiteVolPseudoEnergy_scaled (P : BethePotential) {β : ℝ × ℝ → EReal}
    (hβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q)) (hφ : Integrable (scatteringShift P))
    (hsup : boltzmannSup β < ⊤) (hA : tbaCoupling P β < 1) {L : ℝ} (hL : 0 < L)
    (x θ : ℝ) :
    (treeGeneratingFun (boltzmannWeight β L) (betheEdgeKernel P) (betheEdgeKernel_symm P)
      (L * x, θ)).toReal =
      (EReal.exp (-β (x, θ))).toReal * Real.exp (-scaledDelta P β L x θ) := by
  rw [← exp_neg_finiteVolPseudoEnergy, finiteVolPseudoEnergy_scaled_eq P hβ hφ hsup hA hL x θ]
  cases hv : β (x, θ) using EReal.rec with
  | bot => exact (beta_ne_bot hsup (x, θ) hv).elim
  | top => simp
  | coe r =>
    rw [← EReal.coe_add, ← EReal.coe_neg, EReal.exp_coe, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ← EReal.coe_neg, EReal.exp_coe, ENNReal.toReal_ofReal (Real.exp_pos _).le, neg_add,
      Real.exp_add]

/-- Uniform Lambert-$W_0$ bounds on `scaledDelta`: $-u \le \Delta_L(x, \theta) \le 0$ for all
$L > 0$ and $(x, \theta) \in \mathbb{R}^2$, where $u \in [0, 1)$ is the fixed point from
`exists_lambert_bound_of_lt_one`. -/
theorem scaledDelta_bounds (P : BethePotential) {β : ℝ × ℝ → EReal}
    (hβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q)) (hφ : Integrable (scatteringShift P))
    (hsup : boltzmannSup β < ⊤) (hA : tbaCoupling P β < 1) :
    ∃ u ∈ Ico (0 : ℝ) 1,
      ((boltzmannSup β).toReal * Real.exp u) * totalScatteringShift P / (2 * Real.pi) = u ∧
      Real.exp u ≤ (1 - tbaCoupling P β)⁻¹ ∧
      ∀ {L : ℝ}, 0 < L → ∀ x θ : ℝ,
        -u ≤ scaledDelta P β L x θ ∧ scaledDelta P β L x θ ≤ 0 := by
  obtain ⟨u, huIco, _, hu_D, hu_inv, _, _, hY_bdd⟩ :=
    exists_lambert_bound_of_lt_one P hβ hφ hsup hA
  refine ⟨u, huIco, hu_D, hu_inv, fun {L} hL x θ ↦ ?_⟩
  have hle_0 : scaledDelta P β L x θ ≤ 0 := by
    rw [scaledDelta_def, neg_mul, neg_nonpos]
    refine mul_nonneg (by positivity) (integral_nonneg fun q ↦ ?_)
    exact mul_nonneg (mul_nonneg hL.le (mixedDeriv_nonneg P _ _)) ENNReal.toReal_nonneg
  have hge_u : -u ≤ scaledDelta P β L x θ := by
    rw [scaledDelta_def]
    have hint_le : (∫ q : ℝ × ℝ, L * mixedDeriv P (L * (x - q.1)) (θ - q.2) *
        (treeGeneratingFun (boltzmannWeight β L) (betheEdgeKernel P) (betheEdgeKernel_symm P)
          (L * q.1, q.2)).toReal) ≤
        ∫ q : ℝ × ℝ, L * mixedDeriv P (L * (x - q.1)) (θ - q.2) *
          ((boltzmannSup β).toReal * Real.exp u) := by
      refine integral_mono (integrable_treeGen_scaled_prod P hβ hφ hsup hA hL x θ)
        ((integrable_scaledMixedDeriv P hφ hL x θ).1.mul_const _) fun q ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hL.le (mixedDeriv_nonneg P _ _))
      have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hY_bdd L (L * q.1, q.2))
      rwa [ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos u).le)] at hle
    rw [integral_mul_const, (integrable_scaledMixedDeriv P hφ hL x θ).2] at hint_le
    have hmul := mul_le_mul_of_nonneg_left hint_le (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹)
    have heq_u : (2 * Real.pi)⁻¹ * (totalScatteringShift P *
        ((boltzmannSup β).toReal * Real.exp u)) = u := by
      calc (2 * Real.pi)⁻¹ * (totalScatteringShift P * ((boltzmannSup β).toReal * Real.exp u))
        _ = ((boltzmannSup β).toReal * Real.exp u) * totalScatteringShift P / (2 * Real.pi) := by
            ring
        _ = u := hu_D
    rw [heq_u] at hmul
    linarith
  exact ⟨hge_u, hle_0⟩

/-- Joint measurability of $(x, \theta) \mapsto \Delta_L(x, \theta)$ on $\mathbb{R}^2$. -/
theorem measurable_scaledDelta (P : BethePotential) {β : ℝ × ℝ → EReal}
    (hβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q)) (L : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ scaledDelta P β L p.1 p.2) := by
  let K : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun pq ↦ L * mixedDeriv P (L * (pq.1.1 - pq.2.1))
    (pq.1.2 - pq.2.2) * (treeGeneratingFun (boltzmannWeight β L) (betheEdgeKernel P)
      (betheEdgeKernel_symm P) (L * pq.2.1, pq.2.2)).toReal
  have hm_mix : Measurable fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦
      L * mixedDeriv P (L * (pq.1.1 - pq.2.1)) (pq.1.2 - pq.2.2) :=
    (continuous_const.mul ((continuous_mixedDeriv P).comp
      ((((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)).const_mul
        L).prodMk ((continuous_snd.comp continuous_fst).sub
          (continuous_snd.comp continuous_snd))))).measurable
  have hm_Y : Measurable fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (treeGeneratingFun (boltzmannWeight β L) (betheEdgeKernel P) (betheEdgeKernel_symm P)
        (L * pq.2.1, pq.2.2)).toReal :=
    ENNReal.measurable_toReal.comp ((measurable_treeGeneratingFun (betheEdgeKernel_symm P)
      (measurable_boltzmannWeight hβ L) (measurable_uncurry_betheEdgeKernel P)).comp
        ((((continuous_fst.comp continuous_snd).const_mul L).prodMk
          (continuous_snd.comp continuous_snd)).measurable))
  have hm_K : StronglyMeasurable K := (hm_mix.mul hm_Y).stronglyMeasurable
  exact measurable_const.mul (hm_K.integral_prod_right').measurable

private lemma R_nonneg_of_null {β : ℝ × ℝ → EReal} {S : Set (ℝ × ℝ)} (hS : volume S = 0)
    {R : ℝ → ℝ} (hR : ∀ q ∉ S, ∀ u₀ : ℝ,
      |(EReal.exp (-β (q.1 + u₀, q.2))).toReal - (EReal.exp (-β q)).toReal| ≤ R u₀)
    (u₀ : ℝ) : 0 ≤ R u₀ := by
  have hne : (Sᶜ : Set (ℝ × ℝ)).Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hem
    have hv : (volume : Measure (ℝ × ℝ)) univ = ⊤ := by
      rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ), ← univ_prod_univ, Measure.prod_prod,
        Real.volume_univ, ENNReal.top_mul ENNReal.top_ne_zero]
    rw [← hem, hS] at hv; exact ENNReal.zero_ne_top hv
  obtain ⟨q₀, hq₀⟩ := hne
  exact (abs_nonneg _).trans (hR q₀ hq₀ u₀)

private lemma scaledDelta_sub_shift_le_aux (P : BethePotential) {β : ℝ × ℝ → EReal}
    (hβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q)) (hφ : Integrable (scatteringShift P))
    (hsup : boltzmannSup β < ⊤) (hA : tbaCoupling P β < 1) {u : ℝ} (huIco : u ∈ Ico (0 : ℝ) 1)
    (hu_D : ((boltzmannSup β).toReal * Real.exp u) * totalScatteringShift P / (2 * Real.pi) = u)
    (hΔ_bdd : ∀ {L : ℝ}, 0 < L → ∀ x θ : ℝ, -u ≤ scaledDelta P β L x θ ∧ scaledDelta P β L x θ ≤ 0)
    {S : Set (ℝ × ℝ)} (hS : volume S = 0) {R : ℝ → ℝ} (hR : ∀ q ∉ S, ∀ u₀ : ℝ,
      |(EReal.exp (-β (q.1 + u₀, q.2))).toReal - (EReal.exp (-β q)).toReal| ≤ R u₀)
    {L : ℝ} (hL : 0 < L) (x θ u₀ : ℝ) :
    |scaledDelta P β L (x + u₀) θ - scaledDelta P β L x θ| ≤
      (1 - u)⁻¹ * (Real.exp u * totalScatteringShift P / (2 * Real.pi)) * R u₀ := by
  let M : ℝ := ⨆ p : ℝ × ℝ, |scaledDelta P β L (p.1 + u₀) p.2 - scaledDelta P β L p.1 p.2|
  have hM_bdd : BddAbove (range fun p : ℝ × ℝ ↦
      |scaledDelta P β L (p.1 + u₀) p.2 - scaledDelta P β L p.1 p.2|) :=
    ⟨2 * u, by rintro _ ⟨p, rfl⟩
               have hp := hΔ_bdd hL (p.1 + u₀) p.2; have hq := hΔ_bdd hL p.1 p.2
               rw [abs_le]; constructor <;> linarith⟩
  have hM_le : ∀ p : ℝ × ℝ,
      |scaledDelta P β L (p.1 + u₀) p.2 - scaledDelta P β L p.1 p.2| ≤ M :=
    fun p ↦ le_ciSup hM_bdd p
  have hpt : ∀ x' θ' : ℝ,
      |scaledDelta P β L (x' + u₀) θ' - scaledDelta P β L x' θ'| ≤
        (Real.exp u * totalScatteringShift P / (2 * Real.pi)) * R u₀ + u * M := fun x' θ' ↦ by
    let F (p : ℝ × ℝ) : ℝ := L * mixedDeriv P (L * (x' - p.1)) (θ' - p.2) *
      (treeGeneratingFun (boltzmannWeight β L) (betheEdgeKernel P) (betheEdgeKernel_symm P)
        (L * p.1, p.2)).toReal
    let F_shift (p : ℝ × ℝ) : ℝ := L * mixedDeriv P (L * (x' - p.1)) (θ' - p.2) *
      (treeGeneratingFun (boltzmannWeight β L) (betheEdgeKernel P) (betheEdgeKernel_symm P)
        (L * (p.1 + u₀), p.2)).toReal
    have hint_Fs : Integrable F_shift := by
      have hm_Fs : AEStronglyMeasurable F_shift volume :=
        (((continuous_const.mul ((continuous_mixedDeriv P).comp
          (((continuous_const.sub continuous_fst).const_mul L).prodMk
            (continuous_const.sub continuous_snd)))).measurable).mul
          (ENNReal.measurable_toReal.comp ((measurable_treeGeneratingFun
            (betheEdgeKernel_symm P) (measurable_boltzmannWeight hβ L)
            (measurable_uncurry_betheEdgeKernel P)).comp
            (((continuous_fst.add continuous_const).const_mul L).prodMk
              continuous_snd).measurable))).aestronglyMeasurable
      refine ((integrable_scaledMixedDeriv P hφ hL x' θ').1.mul_const
        ((boltzmannSup β).toReal * Real.exp u)).mono' hm_Fs (Eventually.of_forall fun q ↦ ?_)
      dsimp only [F_shift]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hL.le (mixedDeriv_nonneg P _ _)),
        abs_of_nonneg ENNReal.toReal_nonneg,
        exp_neg_finiteVolPseudoEnergy_scaled P hβ hφ hsup hA hL (q.1 + u₀) q.2]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (boltzmannWeight_toReal_le_sup hsup _)
        (Real.exp_le_exp.mpr (by linarith [(hΔ_bdd hL (q.1 + u₀) q.2).1]))
        (Real.exp_pos _).le ENNReal.toReal_nonneg) (mul_nonneg hL.le (mixedDeriv_nonneg P _ _))
    have hshift_eq : scaledDelta P β L (x' + u₀) θ' =
        -(2 * Real.pi)⁻¹ * ∫ q : ℝ × ℝ, F_shift q := by
      rw [scaledDelta_def]; congr 1
      have hint_s := integrable_treeGen_scaled_prod P hβ hφ hsup hA hL (x' + u₀) θ'
      rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ), MeasureTheory.integral_prod_symm _
        (Measure.volume_eq_prod (α := ℝ) (β := ℝ) ▸ hint_s)]
      have htran : ∀ q₂ : ℝ, (∫ q₁ : ℝ, L * mixedDeriv P (L * (x' + u₀ - q₁)) (θ' - q₂) *
          (treeGeneratingFun (boltzmannWeight β L) (betheEdgeKernel P) (betheEdgeKernel_symm P)
            (L * q₁, q₂)).toReal) =
          ∫ q₁ : ℝ, L * mixedDeriv P (L * (x' - q₁)) (θ' - q₂) *
            (treeGeneratingFun (boltzmannWeight β L) (betheEdgeKernel P) (betheEdgeKernel_symm P)
              (L * (q₁ + u₀), q₂)).toReal := fun q₂ ↦ by
        simpa [show ∀ q₁ : ℝ, x' + u₀ - (q₁ + u₀) = x' - q₁ by intro; ring] using
          (MeasureTheory.integral_add_right_eq_self (fun q₁ : ℝ ↦
            L * mixedDeriv P (L * (x' + u₀ - q₁)) (θ' - q₂) *
              (treeGeneratingFun (boltzmannWeight β L) (betheEdgeKernel P) (betheEdgeKernel_symm P)
                (L * q₁, q₂)).toReal) u₀).symm
      simp_rw [htran]
      exact (MeasureTheory.integral_prod_symm _
        (Measure.volume_eq_prod (α := ℝ) (β := ℝ) ▸ hint_Fs)).symm
    have hint_F : Integrable F := integrable_treeGen_scaled_prod P hβ hφ hsup hA hL x' θ'
    let C₀ : ℝ := Real.exp u * R u₀ + (boltzmannSup β).toReal * Real.exp u * M
    have hC₀_nn : 0 ≤ C₀ := by
      have hRn := R_nonneg_of_null hS hR u₀
      have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM_le (0, 0))
      positivity
    have hae_diff : ∀ᵐ q : ℝ × ℝ, ‖F_shift q - F q‖ ≤
        (L * mixedDeriv P (L * (x' - q.1)) (θ' - q.2)) * C₀ := by
      filter_upwards [compl_mem_ae_iff.mpr hS] with q hq
      have hmx : 0 ≤ L * mixedDeriv P (L * (x' - q.1)) (θ' - q.2) :=
        mul_nonneg hL.le (mixedDeriv_nonneg P _ _)
      rw [Real.norm_eq_abs]; dsimp only [F_shift, F]; rw [← mul_sub, abs_mul, abs_of_nonneg hmx]
      refine mul_le_mul_of_nonneg_left ?_ hmx
      rw [exp_neg_finiteVolPseudoEnergy_scaled P hβ hφ hsup hA hL (q.1 + u₀) q.2,
        exp_neg_finiteVolPseudoEnergy_scaled P hβ hφ hsup hA hL q.1 q.2]
      let w₁ := (EReal.exp (-β (q.1 + u₀, q.2))).toReal
      let w₀ := (EReal.exp (-β q)).toReal
      let e₁ := Real.exp (-scaledDelta P β L (q.1 + u₀) q.2)
      let e₀ := Real.exp (-scaledDelta P β L q.1 q.2)
      have htri : |w₁ * e₁ - w₀ * e₀| ≤ |w₁ - w₀| * e₁ + w₀ * |e₁ - e₀| := by
        rw [show w₁ * e₁ - w₀ * e₀ = (w₁ - w₀) * e₁ + w₀ * (e₁ - e₀) by ring]
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.exp_pos _).le,
          abs_of_nonneg ENNReal.toReal_nonneg]
      have h1 : |w₁ - w₀| * e₁ ≤ R u₀ * Real.exp u :=
        mul_le_mul (hR q hq u₀)
          (Real.exp_le_exp.mpr (by linarith [(hΔ_bdd hL (q.1 + u₀) q.2).1]))
          (Real.exp_pos _).le (R_nonneg_of_null hS hR u₀)
      have h2 : w₀ * |e₁ - e₀| ≤ (boltzmannSup β).toReal * (Real.exp u * M) := by
        refine mul_le_mul (boltzmannWeight_toReal_le_sup hsup q) ?_ (abs_nonneg _)
          ENNReal.toReal_nonneg
        have hex := abs_exp_sub_exp_le (a := -scaledDelta P β L (q.1 + u₀) q.2)
          (b := -scaledDelta P β L q.1 q.2) (M := u)
          (by linarith [(hΔ_bdd hL (q.1 + u₀) q.2).1]) (by linarith [(hΔ_bdd hL q.1 q.2).1])
        rw [show |-scaledDelta P β L (q.1 + u₀) q.2 - -scaledDelta P β L q.1 q.2| =
          |scaledDelta P β L (q.1 + u₀) q.2 - scaledDelta P β L q.1 q.2| by
            rw [← abs_neg]; congr 1; ring] at hex
        exact hex.trans (mul_le_mul_of_nonneg_left (hM_le q) (Real.exp_pos u).le)
      dsimp only [C₀]; linarith
    have hint_diff : |∫ q : ℝ × ℝ, (F_shift q - F q)| ≤ totalScatteringShift P * C₀ := by
      refine (abs_integral_le_integral_abs).trans ?_
      have hmono := integral_mono_ae (hint_Fs.sub hint_F).norm
        ((integrable_scaledMixedDeriv P hφ hL x' θ').1.mul_const C₀) hae_diff
      rwa [integral_mul_const, (integrable_scaledMixedDeriv P hφ hL x' θ').2] at hmono
    rw [hshift_eq, scaledDelta_def, show (∫ q : ℝ × ℝ, L * mixedDeriv P (L * (x' - q.1))
        (θ' - q.2) * (treeGeneratingFun (boltzmannWeight β L) (betheEdgeKernel P)
          (betheEdgeKernel_symm P) (L * q.1, q.2)).toReal) = ∫ q : ℝ × ℝ, F q from rfl,
      ← mul_sub, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹),
      ← integral_sub hint_Fs hint_F]
    calc (2 * Real.pi)⁻¹ * |∫ q : ℝ × ℝ, (F_shift q - F q)|
      _ ≤ (2 * Real.pi)⁻¹ * (totalScatteringShift P * C₀) :=
          mul_le_mul_of_nonneg_left hint_diff (by positivity)
      _ = (Real.exp u * totalScatteringShift P / (2 * Real.pi)) * R u₀ +
            (((boltzmannSup β).toReal * Real.exp u) * totalScatteringShift P /
              (2 * Real.pi)) * M := by dsimp only [C₀]; ring
      _ = (Real.exp u * totalScatteringShift P / (2 * Real.pi)) * R u₀ + u * M := by rw [hu_D]
  have hM_bound : M ≤ (Real.exp u * totalScatteringShift P / (2 * Real.pi)) * R u₀ + u * M :=
    ciSup_le fun p ↦ hpt p.1 p.2
  have h1u : 0 < 1 - u := sub_pos.mpr huIco.2
  have hM_final : M ≤ (1 - u)⁻¹ * (Real.exp u * totalScatteringShift P / (2 * Real.pi)) * R u₀ := by
    rw [inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ h1u]; linarith
  exact (hM_le (x, θ)).trans hM_final

/-- Uniform spatial equicontinuity of `scaledDelta` under a.e. uniform spatial continuity of
$e^{-\beta}$ (`\eqref{eq:Deltavarepproof1}`). -/
theorem scaledDelta_sub_shift_le (P : BethePotential) {β : ℝ × ℝ → EReal}
    (hβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q)) (hφ : Integrable (scatteringShift P))
    (hsup : boltzmannSup β < ⊤) (hA : tbaCoupling P β < 1) {S : Set (ℝ × ℝ)}
    (hS : volume S = 0) {R : ℝ → ℝ} (hR : ∀ q ∉ S, ∀ u₀ : ℝ,
      |(EReal.exp (-β (q.1 + u₀, q.2))).toReal - (EReal.exp (-β q)).toReal| ≤ R u₀) :
    ∃ u ∈ Ico (0 : ℝ) 1,
      ((boltzmannSup β).toReal * Real.exp u) * totalScatteringShift P / (2 * Real.pi) = u ∧
      ∀ {L : ℝ}, 0 < L → ∀ x θ u₀ : ℝ,
        |scaledDelta P β L (x + u₀) θ - scaledDelta P β L x θ| ≤
          (1 - u)⁻¹ * (Real.exp u * totalScatteringShift P / (2 * Real.pi)) * R u₀ := by
  obtain ⟨u, huIco, hu_D, _, hΔ_bdd⟩ := scaledDelta_bounds P hβ hφ hsup hA
  exact ⟨u, huIco, hu_D, fun {L} hL x θ u₀ ↦
    scaledDelta_sub_shift_le_aux P hβ hφ hsup hA huIco hu_D hΔ_bdd hS hR hL x θ u₀⟩

/-! ### 2. Asymptotic Operator, Cauchy Limit, and Local TBA Pseudo-Energy -/

/-- Asymptotic local TBA integral operator evaluated at finite-volume deviation $\Delta_L$. -/
def scaledDeltaInf (P : BethePotential) (β : ℝ × ℝ → EReal) (L x θ : ℝ) : ℝ :=
  -(2 * Real.pi)⁻¹ * ∫ θ' : ℝ, scatteringShift P (θ - θ') *
    (EReal.exp (-β (x, θ'))).toReal * Real.exp (-scaledDelta P β L x θ')

lemma scaledDeltaInf_def (P : BethePotential) (β : ℝ × ℝ → EReal) (L x θ : ℝ) :
    scaledDeltaInf P β L x θ = -(2 * Real.pi)⁻¹ * ∫ θ' : ℝ, scatteringShift P (θ - θ') *
      (EReal.exp (-β (x, θ'))).toReal * Real.exp (-scaledDelta P β L x θ') := by rfl

private lemma integrable_scaledDeltaInf_prod (P : BethePotential) {β : ℝ × ℝ → EReal}
    (hβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q)) (hφ : Integrable (scatteringShift P))
    (hsup : boltzmannSup β < ⊤) (hA : tbaCoupling P β < 1) {L : ℝ} (hL : 0 < L) (x θ : ℝ) :
    Integrable (fun q : ℝ × ℝ ↦ L * mixedDeriv P (L * (x - q.1)) (θ - q.2) *
      ((EReal.exp (-β (x, q.2))).toReal * Real.exp (-scaledDelta P β L x q.2))) := by
  obtain ⟨u, _, _, _, hΔ_bdd⟩ := scaledDelta_bounds P hβ hφ hsup hA
  have hmβ_x : Measurable fun θ' : ℝ ↦ (EReal.exp (-β (x, θ'))).toReal :=
    ENNReal.measurable_toReal.comp (hβ.comp (measurable_const.prodMk measurable_id))
  have hmΔ_x : Measurable fun θ' : ℝ ↦ scaledDelta P β L x θ' :=
    (measurable_scaledDelta P hβ L).comp (measurable_const.prodMk measurable_id)
  have hm_prod : AEStronglyMeasurable (fun q : ℝ × ℝ ↦
      L * mixedDeriv P (L * (x - q.1)) (θ - q.2) *
        ((EReal.exp (-β (x, q.2))).toReal * Real.exp (-scaledDelta P β L x q.2))) volume :=
    (((continuous_const.mul ((continuous_mixedDeriv P).comp
      (((continuous_const.sub continuous_fst).const_mul L).prodMk
        (continuous_const.sub continuous_snd)))).measurable).mul
      ((hmβ_x.comp measurable_snd).mul
        ((Real.continuous_exp.measurable.comp hmΔ_x.neg).comp measurable_snd))).aestronglyMeasurable
  refine ((integrable_scaledMixedDeriv P hφ hL x θ).1.mul_const
    ((boltzmannSup β).toReal * Real.exp u)).mono' hm_prod (Eventually.of_forall fun q ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hL.le (mixedDeriv_nonneg P _ _)),
    abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (boltzmannWeight_toReal_le_sup hsup _)
    (Real.exp_le_exp.mpr (by linarith [(hΔ_bdd hL x q.2).1])) (Real.exp_pos _).le
    ENNReal.toReal_nonneg) (mul_nonneg hL.le (mixedDeriv_nonneg P _ _))

private lemma scaledDeltaInf_eq_prod_integral (P : BethePotential) {β : ℝ × ℝ → EReal}
    (hβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q)) (hφ : Integrable (scatteringShift P))
    (hsup : boltzmannSup β < ⊤) (hA : tbaCoupling P β < 1) {L : ℝ} (hL : 0 < L) (x θ : ℝ) :
    scaledDeltaInf P β L x θ = -(2 * Real.pi)⁻¹ * ∫ q : ℝ × ℝ,
      L * mixedDeriv P (L * (x - q.1)) (θ - q.2) *
        ((EReal.exp (-β (x, q.2))).toReal * Real.exp (-scaledDelta P β L x q.2)) := by
  have hint := integrable_scaledDeltaInf_prod P hβ hφ hsup hA hL x θ
  rw [scaledDeltaInf_def]; congr 1; symm
  rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ), MeasureTheory.integral_prod_symm _
    (Measure.volume_eq_prod (α := ℝ) (β := ℝ) ▸ hint)]
  refine integral_congr_ae (Eventually.of_forall fun θ' ↦ ?_)
  dsimp only
  rw [integral_mul_const]
  have h1 : (∫ q₁ : ℝ, L * mixedDeriv P (L * (x - q₁)) (θ - θ')) =
      scatteringShift P (θ - θ') := by
    have hcomp := MeasureTheory.Measure.integral_comp_mul_left
      (fun u ↦ mixedDeriv P u (θ - θ')) L
    rw [abs_inv, abs_of_pos hL, smul_eq_mul] at hcomp
    have hmul := congrArg (L * ·) hcomp
    rw [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul] at hmul
    rw [MeasureTheory.integral_sub_left_eq_self
      (fun u ↦ L * mixedDeriv P (L * u) (θ - θ')) volume x, integral_const_mul, hmul,
      scatteringShift_eq_integral]
  rw [h1, mul_assoc]

/-- Uniform convergence in $(x, \theta)$ of $|\Delta_L(x, \theta) - \Delta^\infty_L(x, \theta)| \to
0$ as $L \to \infty$ across all $x$ outside a null slice of $S$. -/
theorem scaledDelta_sub_scaledDeltaInf_tendsto (P : BethePotential) {β : ℝ × ℝ → EReal}
    (hβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q)) (hφ : Integrable (scatteringShift P))
    (hsup : boltzmannSup β < ⊤) (hA : tbaCoupling P β < 1) {S : Set (ℝ × ℝ)}
    (hS : volume S = 0) {R : ℝ → ℝ} (hR_lim : Tendsto R (𝓝 0) (𝓝 0)) (hR : ∀ q ∉ S, ∀ u₀ : ℝ,
      |(EReal.exp (-β (q.1 + u₀, q.2))).toReal - (EReal.exp (-β q)).toReal| ≤ R u₀) :
    ∀ ε₀ > 0, ∃ L₀ > 0, ∀ {x : ℝ}, (∀ᵐ θ' : ℝ, (x, θ') ∉ S) → ∀ {L : ℝ}, L₀ ≤ L → ∀ θ : ℝ,
      |scaledDelta P β L x θ - scaledDeltaInf P β L x θ| ≤ ε₀ := by
  obtain ⟨u, huIco, hu_D, _, hΔ_bdd⟩ := scaledDelta_bounds P hβ hφ hsup hA
  let C₁ : ℝ := Real.exp u + (boltzmannSup β).toReal * Real.exp u *
    ((1 - u)⁻¹ * (Real.exp u * totalScatteringShift P / (2 * Real.pi)))
  have h1u : 0 < 1 - u := sub_pos.mpr huIco.2
  have htot_nn : 0 ≤ totalScatteringShift P := totalScatteringShift_nonneg P
  have hC₁_nn : 0 ≤ C₁ := by positivity
  intro ε₀ hε₀
  let δ : ℝ := ε₀ / ((totalScatteringShift P / (2 * Real.pi) + 1) * (C₁ + 1))
  have hδ_pos : 0 < δ := div_pos hε₀ (mul_pos (by positivity) (by positivity))
  obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhds_nhds.mp hR_lim δ hδ_pos
  refine ⟨P.ε / η + 1, by positivity [P.ε_pos], fun {x} hxS {L} hL_ge θ ↦ ?_⟩
  have hL : 0 < L := lt_of_lt_of_le (by positivity [P.ε_pos]) hL_ge
  have hεL : P.ε / L < η := by
    rw [div_lt_iff₀ hL]
    have h1 : P.ε < η * (P.ε / η + 1) := by field_simp [hη_pos.ne']; linarith [P.ε_pos]
    exact h1.trans_le (mul_le_mul_of_nonneg_left hL_ge hη_pos.le)
  have hint1 := integrable_treeGen_scaled_prod P hβ hφ hsup hA hL x θ
  have hint2 := integrable_scaledDeltaInf_prod P hβ hφ hsup hA hL x θ
  rw [scaledDelta_def, scaledDeltaInf_eq_prod_integral P hβ hφ hsup hA hL x θ, ← mul_sub, abs_mul,
    abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹), ← integral_sub hint1 hint2]
  have hae_q : ∀ᵐ q : ℝ × ℝ, (x, q.2) ∉ S := by
    rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ)]
    exact Measure.quasiMeasurePreserving_snd.ae hxS
  have hae_bd : ∀ᵐ q : ℝ × ℝ, ‖L * mixedDeriv P (L * (x - q.1)) (θ - q.2) *
      (treeGeneratingFun (boltzmannWeight β L) (betheEdgeKernel P) (betheEdgeKernel_symm P)
        (L * q.1, q.2)).toReal -
      L * mixedDeriv P (L * (x - q.1)) (θ - q.2) *
        ((EReal.exp (-β (x, q.2))).toReal * Real.exp (-scaledDelta P β L x q.2))‖ ≤
      (L * mixedDeriv P (L * (x - q.1)) (θ - q.2)) * (C₁ * δ) := by
    filter_upwards [hae_q] with q hqS
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul,
      abs_of_nonneg (mul_nonneg hL.le (mixedDeriv_nonneg P _ _))]
    by_cases hsup_x : P.ε ≤ |L * (x - q.1)|
    · simp [mixedDeriv_eq_zero_of_abs_ge P _ hsup_x]
    · push Not at hsup_x
      have hqx : |q.1 - x| < η := by
        rw [abs_mul, abs_of_pos hL, abs_sub_comm] at hsup_x
        exact ((lt_div_iff₀' hL).mpr hsup_x).trans hεL
      have hR_le : R (q.1 - x) ≤ δ := by
        have hmem := hη (by simpa [Real.dist_eq, sub_zero] using hqx)
        rw [Real.dist_eq, sub_zero] at hmem
        exact (le_abs_self _).trans hmem.le
      rw [exp_neg_finiteVolPseudoEnergy_scaled P hβ hφ hsup hA hL q.1 q.2]
      let wq := (EReal.exp (-β q)).toReal
      let wx := (EReal.exp (-β (x, q.2))).toReal
      let eq := Real.exp (-scaledDelta P β L q.1 q.2)
      let ex := Real.exp (-scaledDelta P β L x q.2)
      have htri : |wq * eq - wx * ex| ≤ |wq - wx| * eq + wx * |eq - ex| := by
        rw [show wq * eq - wx * ex = (wq - wx) * eq + wx * (eq - ex) by ring]
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.exp_pos _).le,
          abs_of_nonneg ENNReal.toReal_nonneg]
      have hw : |wq - wx| ≤ R (q.1 - x) := by
        simpa [wq, wx, add_sub_cancel] using hR (x, q.2) hqS (q.1 - x)
      have heq_le : eq ≤ Real.exp u :=
        Real.exp_le_exp.mpr (by linarith [(hΔ_bdd hL q.1 q.2).1])
      have hex_diff : |eq - ex| ≤ Real.exp u *
          ((1 - u)⁻¹ * (Real.exp u * totalScatteringShift P / (2 * Real.pi)) * R (q.1 - x)) := by
        have h1 := abs_exp_sub_exp_le (a := -scaledDelta P β L q.1 q.2)
          (b := -scaledDelta P β L x q.2) (M := u)
          (by linarith [(hΔ_bdd hL q.1 q.2).1]) (by linarith [(hΔ_bdd hL x q.2).1])
        have h2 := scaledDelta_sub_shift_le_aux P hβ hφ hsup hA huIco hu_D hΔ_bdd hS hR hL
          x q.2 (q.1 - x)
        rw [add_sub_cancel] at h2
        rw [show |-scaledDelta P β L q.1 q.2 - -scaledDelta P β L x q.2| =
          |scaledDelta P β L q.1 q.2 - scaledDelta P β L x q.2| by
            rw [← abs_neg]; congr 1; ring] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos u).le)
      have hdiff_le : |wq * eq - wx * ex| ≤ C₁ * R (q.1 - x) := by
        have ht1 : |wq - wx| * eq ≤ R (q.1 - x) * Real.exp u :=
          mul_le_mul hw heq_le (Real.exp_pos _).le (R_nonneg_of_null hS hR (q.1 - x))
        have ht2 : wx * |eq - ex| ≤ (boltzmannSup β).toReal * (Real.exp u *
            ((1 - u)⁻¹ * (Real.exp u * totalScatteringShift P / (2 * Real.pi)) *
              R (q.1 - x))) :=
          mul_le_mul (boltzmannWeight_toReal_le_sup hsup _) hex_diff (abs_nonneg _)
            ENNReal.toReal_nonneg
        dsimp only [C₁]; linarith
      exact mul_le_mul_of_nonneg_left
        (hdiff_le.trans (mul_le_mul_of_nonneg_left hR_le hC₁_nn))
        (mul_nonneg hL.le (mixedDeriv_nonneg P _ _))
  have hint_le : |∫ q : ℝ × ℝ, (L * mixedDeriv P (L * (x - q.1)) (θ - q.2) *
      (treeGeneratingFun (boltzmannWeight β L) (betheEdgeKernel P) (betheEdgeKernel_symm P)
        (L * q.1, q.2)).toReal -
      L * mixedDeriv P (L * (x - q.1)) (θ - q.2) *
        ((EReal.exp (-β (x, q.2))).toReal * Real.exp (-scaledDelta P β L x q.2)))| ≤
      totalScatteringShift P * (C₁ * δ) := by
    refine (abs_integral_le_integral_abs).trans ?_
    have hm := integral_mono_ae (hint1.sub hint2).norm
      ((integrable_scaledMixedDeriv P hφ hL x θ).1.mul_const (C₁ * δ)) hae_bd
    rwa [integral_mul_const, (integrable_scaledMixedDeriv P hφ hL x θ).2] at hm
  calc (2 * Real.pi)⁻¹ * _
    _ ≤ (2 * Real.pi)⁻¹ * (totalScatteringShift P * (C₁ * δ)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (totalScatteringShift P / (2 * Real.pi) * C₁) /
          ((totalScatteringShift P / (2 * Real.pi) + 1) * (C₁ + 1)) * ε₀ := by
        dsimp only [δ]; ring
    _ ≤ 1 * ε₀ := by
        refine mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr ?_) hε₀.le
        have htot_le :
            totalScatteringShift P / (2 * Real.pi) ≤ totalScatteringShift P / (2 * Real.pi) + 1 :=
          by linarith
        nlinarith [div_nonneg htot_nn (by positivity : (0 : ℝ) ≤ 2 * Real.pi), hC₁_nn]
    _ = ε₀ := one_mul ε₀

/-- Uniform-in-$\theta$ contraction comparison between scales $L_1, L_2 > 0$ at any fixed $x$ for a
given Lambert-$W_0$ fixed point $u$. -/
lemma scaledDelta_cauchy_le_of_bounds (P : BethePotential) {β : ℝ × ℝ → EReal}
    (hβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q)) (hφ : Integrable (scatteringShift P))
    (hsup : boltzmannSup β < ⊤) {u : ℝ} (huIco : u ∈ Ico (0 : ℝ) 1)
    (hu_D : ((boltzmannSup β).toReal * Real.exp u) * totalScatteringShift P / (2 * Real.pi) = u)
    (hΔ_bdd : ∀ {L : ℝ}, 0 < L → ∀ x θ : ℝ, -u ≤ scaledDelta P β L x θ ∧ scaledDelta P β L x θ ≤ 0)
    {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) {x : ℝ} {e₁ e₂ : ℝ}
    (he₁ : ∀ θ : ℝ, |scaledDelta P β L₁ x θ - scaledDeltaInf P β L₁ x θ| ≤ e₁)
    (he₂ : ∀ θ : ℝ, |scaledDelta P β L₂ x θ - scaledDeltaInf P β L₂ x θ| ≤ e₂) (θ : ℝ) :
    |scaledDelta P β L₁ x θ - scaledDelta P β L₂ x θ| ≤ (1 - u)⁻¹ * (e₁ + e₂) := by
  let D : ℝ := ⨆ θ' : ℝ, |scaledDelta P β L₁ x θ' - scaledDelta P β L₂ x θ'|
  have hD_bdd : BddAbove (range fun θ' : ℝ ↦ |scaledDelta P β L₁ x θ' - scaledDelta P β L₂ x θ'|) :=
    ⟨2 * u, by rintro _ ⟨θ', rfl⟩
               have h1 := hΔ_bdd hL₁ x θ'; have h2 := hΔ_bdd hL₂ x θ'
               rw [abs_le]; constructor <;> linarith⟩
  have hD_le : ∀ θ' : ℝ, |scaledDelta P β L₁ x θ' - scaledDelta P β L₂ x θ'| ≤ D :=
    fun θ' ↦ le_ciSup hD_bdd θ'
  have hinf_le : ∀ θ' : ℝ,
      |scaledDeltaInf P β L₁ x θ' - scaledDeltaInf P β L₂ x θ'| ≤ u * D := fun θ' ↦ by
    let F (L : ℝ) (α : ℝ) : ℝ := scatteringShift P (θ' - α) *
      (EReal.exp (-β (x, α))).toReal * Real.exp (-scaledDelta P β L x α)
    have hint_F : ∀ {L : ℝ}, 0 < L → Integrable (F L) := fun {L} hL ↦ by
      have hmβ_x : Measurable fun α : ℝ ↦ (EReal.exp (-β (x, α))).toReal :=
        ENNReal.measurable_toReal.comp (hβ.comp (measurable_const.prodMk measurable_id))
      have hmΔ_x : Measurable fun α : ℝ ↦ scaledDelta P β L x α :=
        (measurable_scaledDelta P hβ L).comp (measurable_const.prodMk measurable_id)
      have hm : AEStronglyMeasurable (F L) volume :=
        (((contDiff_scatteringShift P).continuous.comp (continuous_const.sub
          continuous_id)).measurable.mul hmβ_x |>.mul
          (Real.continuous_exp.measurable.comp hmΔ_x.neg)).aestronglyMeasurable
      have hφ_sub : Integrable (fun α : ℝ ↦ scatteringShift P (θ' - α)) := by
        simpa [sub_eq_add_neg] using hφ.comp_sub_left θ'
      refine (hφ_sub.mul_const ((boltzmannSup β).toReal * Real.exp u)).mono' hm
        (Eventually.of_forall fun α ↦ ?_)
      dsimp only [F]; rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (scatteringShift_nonneg P _), abs_of_nonneg ENNReal.toReal_nonneg,
        abs_of_nonneg (Real.exp_pos _).le, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (boltzmannWeight_toReal_le_sup hsup _)
        (Real.exp_le_exp.mpr (by linarith [(hΔ_bdd hL x α).1])) (Real.exp_pos _).le
        ENNReal.toReal_nonneg) (scatteringShift_nonneg P _)
    rw [scaledDeltaInf_def, scaledDeltaInf_def, ← mul_sub, abs_mul, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹),
      ← integral_sub (hint_F hL₁) (hint_F hL₂)]
    have hφ_sub : Integrable (fun α : ℝ ↦ scatteringShift P (θ' - α)) := by
      simpa [sub_eq_add_neg] using hφ.comp_sub_left θ'
    have hmono := (abs_integral_le_integral_abs).trans <|
      integral_mono (hint_F hL₁ |>.sub (hint_F hL₂)).norm
        (hφ_sub.mul_const ((boltzmannSup β).toReal * Real.exp u * D)) fun α ↦ by
      dsimp only [Pi.sub_apply, F]
      rw [show scatteringShift P (θ' - α) * (EReal.exp (-β (x, α))).toReal *
          Real.exp (-scaledDelta P β L₁ x α) -
          scatteringShift P (θ' - α) * (EReal.exp (-β (x, α))).toReal *
            Real.exp (-scaledDelta P β L₂ x α) =
          scatteringShift P (θ' - α) * ((EReal.exp (-β (x, α))).toReal *
            (Real.exp (-scaledDelta P β L₁ x α) - Real.exp (-scaledDelta P β L₂ x α))) by ring,
        abs_mul, abs_mul, abs_of_nonneg (scatteringShift_nonneg P _),
        abs_of_nonneg ENNReal.toReal_nonneg]
      have hex := abs_exp_sub_exp_le (a := -scaledDelta P β L₁ x α)
        (b := -scaledDelta P β L₂ x α) (M := u)
        (by linarith [(hΔ_bdd hL₁ x α).1]) (by linarith [(hΔ_bdd hL₂ x α).1])
      rw [show |-scaledDelta P β L₁ x α - -scaledDelta P β L₂ x α| =
        |scaledDelta P β L₁ x α - scaledDelta P β L₂ x α| by rw [← abs_neg]; congr 1; ring] at hex
      have h1 := mul_le_mul (boltzmannWeight_toReal_le_sup hsup (x, α))
        (hex.trans (mul_le_mul_of_nonneg_left (hD_le α) (Real.exp_pos u).le))
        (abs_nonneg _) ENNReal.toReal_nonneg
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left h1 (scatteringShift_nonneg P _)).trans_eq (by ring)
    rw [integral_mul_const, MeasureTheory.integral_sub_left_eq_self (scatteringShift P) volume θ',
      ← totalScatteringShift_apply] at hmono
    calc (2 * Real.pi)⁻¹ * _
      _ ≤ (2 * Real.pi)⁻¹ * (totalScatteringShift P * ((boltzmannSup β).toReal * Real.exp u * D)) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = (((boltzmannSup β).toReal * Real.exp u) * totalScatteringShift P / (2 * Real.pi)) * D :=
          by ring
      _ = u * D := by rw [hu_D]
  have hpt : ∀ θ' : ℝ, |scaledDelta P β L₁ x θ' - scaledDelta P β L₂ x θ'| ≤ u * D + (e₁ + e₂) :=
    fun θ' ↦ by
      have htri1 := abs_sub_le (scaledDelta P β L₁ x θ') (scaledDeltaInf P β L₁ x θ')
        (scaledDelta P β L₂ x θ')
      have htri2 := abs_sub_le (scaledDeltaInf P β L₁ x θ') (scaledDeltaInf P β L₂ x θ')
        (scaledDelta P β L₂ x θ')
      rw [abs_sub_comm (scaledDeltaInf P β L₂ x θ') (scaledDelta P β L₂ x θ')] at htri2
      linarith [he₁ θ', he₂ θ', hinf_le θ']
  have hD_fin : D ≤ u * D + (e₁ + e₂) := ciSup_le hpt
  have h1u : 0 < 1 - u := sub_pos.mpr huIco.2
  have hD_bound : D ≤ (1 - u)⁻¹ * (e₁ + e₂) := by
    rw [inv_mul_eq_div, le_div_iff₀ h1u]; linarith
  exact (hD_le θ).trans hD_bound

/-- Uniform-in-$\theta$ contraction comparison between scales $L_1, L_2 > 0$ at any fixed $x$. -/
theorem scaledDelta_cauchy_le (P : BethePotential) {β : ℝ × ℝ → EReal}
    (hβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q)) (hφ : Integrable (scatteringShift P))
    (hsup : boltzmannSup β < ⊤) (hA : tbaCoupling P β < 1) {L₁ L₂ : ℝ} (hL₁ : 0 < L₁)
    (hL₂ : 0 < L₂) {x : ℝ} {e₁ e₂ : ℝ}
    (he₁ : ∀ θ : ℝ, |scaledDelta P β L₁ x θ - scaledDeltaInf P β L₁ x θ| ≤ e₁)
    (he₂ : ∀ θ : ℝ, |scaledDelta P β L₂ x θ - scaledDeltaInf P β L₂ x θ| ≤ e₂) :
    ∃ u ∈ Ico (0 : ℝ) 1, ∀ θ : ℝ,
      |scaledDelta P β L₁ x θ - scaledDelta P β L₂ x θ| ≤ (1 - u)⁻¹ * (e₁ + e₂) := by
  obtain ⟨u, huIco, hu_D, _, hΔ_bdd⟩ := scaledDelta_bounds P hβ hφ hsup hA
  exact ⟨u, huIco, fun θ ↦
    scaledDelta_cauchy_le_of_bounds P hβ hφ hsup huIco hu_D hΔ_bdd hL₁ hL₂ he₁ he₂ θ⟩

/-- Infinite-volume limit of the scaled finite-volume deviation $\Delta_*(x, \theta) =
\lim_{n \to \infty} \Delta_{n+1}(x, \theta)$ (defaulting to $0$ off the convergence locus). -/
def scaledDeltaLimit (P : BethePotential) (β : ℝ × ℝ → EReal) (x θ : ℝ) : ℝ := by
  classical
  exact if ∃ y, Tendsto (fun n : ℕ ↦ scaledDelta P β ((n : ℝ) + 1) x θ) atTop (𝓝 y) then
    limUnder atTop (fun n : ℕ ↦ scaledDelta P β ((n : ℝ) + 1) x θ)
  else 0

lemma scaledDeltaLimit_def (P : BethePotential) (β : ℝ × ℝ → EReal) (x θ : ℝ) :
    scaledDeltaLimit P β x θ = by
      classical
      exact if ∃ y, Tendsto (fun n : ℕ ↦ scaledDelta P β ((n : ℝ) + 1) x θ) atTop (𝓝 y) then
        limUnder atTop (fun n : ℕ ↦ scaledDelta P β ((n : ℝ) + 1) x θ)
      else 0 := by rfl

lemma scaledDeltaLimit_eq_limUnder {P : BethePotential} {β : ℝ × ℝ → EReal} {x θ : ℝ}
    (h : ∃ y, Tendsto (fun n : ℕ ↦ scaledDelta P β ((n : ℝ) + 1) x θ) atTop (𝓝 y)) :
    scaledDeltaLimit P β x θ = limUnder atTop (fun n : ℕ ↦ scaledDelta P β ((n : ℝ) + 1) x θ) := by
  classical
  rw [scaledDeltaLimit_def]
  exact ite_eq_left h

lemma scaledDeltaLimit_eq_zero_of_not_exists {P : BethePotential} {β : ℝ × ℝ → EReal} {x θ : ℝ}
    (h : ¬ ∃ y, Tendsto (fun n : ℕ ↦ scaledDelta P β ((n : ℝ) + 1) x θ) atTop (𝓝 y)) :
    scaledDeltaLimit P β x θ = 0 := by
  classical
  rw [scaledDeltaLimit_def]
  exact ite_eq_right h

/-- Infinite-volume local TBA pseudo-energy $\varepsilon(x, \theta) = \beta(x, \theta) +
\Delta_*(x, \theta)$. -/
def localTBAPseudoEnergy (P : BethePotential) (β : ℝ × ℝ → EReal) (p : ℝ × ℝ) : EReal :=
  β p + (scaledDeltaLimit P β p.1 p.2 : EReal)

lemma localTBAPseudoEnergy_def (P : BethePotential) (β : ℝ × ℝ → EReal) (p : ℝ × ℝ) :
    localTBAPseudoEnergy P β p = β p + (scaledDeltaLimit P β p.1 p.2 : EReal) := by rfl

lemma exp_neg_localTBAPseudoEnergy_toReal {P : BethePotential} {β : ℝ × ℝ → EReal}
    (hsup : boltzmannSup β < ⊤) (x θ : ℝ) :
    (EReal.exp (-localTBAPseudoEnergy P β (x, θ))).toReal =
      (EReal.exp (-β (x, θ))).toReal * Real.exp (-scaledDeltaLimit P β x θ) := by
  rw [localTBAPseudoEnergy_def]
  cases hv : β (x, θ) using EReal.rec with
  | bot => exact (beta_ne_bot hsup (x, θ) hv).elim
  | top => simp
  | coe r =>
    rw [← EReal.coe_add, ← EReal.coe_neg, EReal.exp_coe, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ← EReal.coe_neg, EReal.exp_coe, ENNReal.toReal_ofReal (Real.exp_pos _).le, neg_add,
      Real.exp_add]

lemma integrable_boltzmann_toReal {β : ℝ × ℝ → EReal}
    (hβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q)) (hF : boltzmannLIntegral β < ⊤) :
    Integrable (fun q : ℝ × ℝ ↦ (EReal.exp (-β q)).toReal) :=
  integrable_toReal_of_lintegral_ne_top hβ.aemeasurable (boltzmannLIntegral_apply β ▸ hF.ne)

end Papers.arxiv_2312_14855
