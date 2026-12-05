module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shilun Li, "Dynamics and Probability in the
   Toss of a Coin with Symmetric Inhomogeneous Density", arXiv:2310.02662,
   https://arxiv.org/abs/2310.02662. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02662.NutationQuadrature

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Order.OrderClosed

/-!
# Affine Arcsine Nutation Law, Nutation Density, and Section 4 Counterexamples

Formalization of Lemma `\label{lem::limit distribution theta}`, Eqs. (35) and (41), fair-region
density symmetry Eq. (45), and explicit open-locus counterexamples to Lemmas
`\label{lem::limit distribution phi psi}` and `\label{lem::limit distribution theta}` in Section 4
(`\label{sec::probability}`) of Shilun Li, *"Dynamics and Probability in the Toss of a Coin with
Symmetric Inhomogeneous Density"* (`arXiv:2310.02662v1`), under standard Lean axioms.

## Main declarations

- `arcsineIntervalMeasure`, `clampBCF`, `integral_clamp_arcsineIntervalMeasure`: location-scale
  pushforward $\mathrm{Arcsine}(a, b)$ of `TauCeti.Probability.arcsineMeasure` on $[a, b]$.
- `paperThetaPDF`, `paperThetaPDF_eq_eq35`, `paperThetaPDF_symm_of_nutationC1_neg`: paper nutation
  density formulas Eqs. (35) and (41) and reflection symmetry $f_\theta(\pi - y) = f_\theta(y)$
  in the fair region $c_1 < 0$.
- `acuteNonUniformRegion_isOpen_and_volume_pos`,
  `not_tendstoInDistribution_coinPsi_coinPhi_acute`, `literal_lemma_limit_phi_psi_false`,
  `not_tendstoInDistribution_csc_sq_coinTheta_arcsine_acute`, `literal_lemma_limit_theta_false`:
  refutations of Lemmas 4.2 and 4.3 across the open acute non-uniform region of positive 5D
  Lebesgue measure under `schwartzGaussianPDF`.

## Source correspondence

- Section 4 (`\label{sec::probability}`):
  - Lemma `\label{lem::limit distribution phi psi}` (line 395):
    `acuteNonUniformRegion_isOpen_and_volume_pos`,
    `not_tendstoInDistribution_coinPsi_coinPhi_acute`, `literal_lemma_limit_phi_psi_false`.
  - Lemma `\label{lem::limit distribution theta}` (line 470), Eqs. (35) & (41):
    `arcsineIntervalMeasure`, `paperThetaPDF`, `paperThetaPDF_eq_eq35`,
    `not_tendstoInDistribution_csc_sq_coinTheta_arcsine_acute`, `literal_lemma_limit_theta_false`.
  - Eq. (45) (`\label{odd function equation}`): `paperThetaPDF_symm_of_nutationC1_neg`.

## Formalization notes

- **Section 4, Lemma `\label{lem::limit distribution phi psi}` (line 395)**: for non-uniform coins
  ($I_x < I_y < I_z$) in the acute/obtuse regimes ($c_1 > 0$), $\varphi_1(t)$ is strictly
  increasing with $\varphi_1(t + T_1) = \varphi_1(t) + 2\pi$ ($h(T_1) = 2\pi \neq 0$), so
  $\varphi_1(t) \bmod 2\pi$ is $T_1$-periodic with a non-uniform time-average pushforward, and
  $(\psi_t \bmod 2\pi, \varphi_t \bmod 2\pi)$ does not converge in distribution to
  $\mathcal{U}[0, 2\pi]^2$ across an open parameter locus of positive 5D Lebesgue measure
  (`literal_lemma_limit_phi_psi_false`).
- **Section 4, Lemma `\label{lem::limit distribution theta}` (line 470)**: because
  $\varphi_1(t) \bmod 2\pi$ and $\cos(2\varphi_1(t))$ are $T_1$-periodic with
  $\int_0^{T_1} \cos(2\varphi_1(t))\,dt < 0$, $\csc^2\theta_t$ converges to the orbit time
  average rather than $\mathrm{Arcsine}(\csc^2\theta_M, \csc^2\theta_m)$ across the same open
  acute non-uniform locus (`literal_lemma_limit_theta_false`).
-/

@[expose] public section

namespace Papers.arxiv_2310_02662

open BoundedContinuousFunction Filter Function MeasureTheory ProbabilityTheory Set
open TauCeti.Probability
open scoped ENNReal NNReal Real SchwartzMap Topology

/-! ### 1. Affine Arcsine Law, `paperThetaPDF`, and Counterexamples to Lemmas 4.2 & 4.3 -/

section ArcsineAndCounterexamples

/-- Location-scale pushforward $\mathrm{Arcsine}(a, b)$ of `TauCeti.Probability.arcsineMeasure`
under $x \mapsto a + (b - a) x$. -/
noncomputable def arcsineIntervalMeasure (a b : ℝ) : Measure ℝ :=
  TauCeti.Probability.arcsineMeasure.map (fun x ↦ a + (b - a) * x)

theorem arcsineIntervalMeasure_def (a b : ℝ) :
    arcsineIntervalMeasure a b =
      TauCeti.Probability.arcsineMeasure.map (fun x ↦ a + (b - a) * x) := rfl

instance isProbabilityMeasure_arcsineIntervalMeasure (a b : ℝ) :
    IsProbabilityMeasure (arcsineIntervalMeasure a b) where
  measure_univ := by
    rw [arcsineIntervalMeasure_def, Measure.map_apply (by fun_prop) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]

/-- Bounded continuous clamping map $y \mapsto \max(a, \min(b, y))$ on $[a, b]$. -/
noncomputable def clampBCF (a b : ℝ) (hab : a ≤ b) : ℝ →ᵇ ℝ where
  toFun y := max a (min b y)
  continuous_toFun := continuous_const.max (continuous_const.min continuous_id)
  map_bounded' := ⟨b - a, fun x y ↦ by
    have hx : a ≤ max a (min b x) ∧ max a (min b x) ≤ b :=
      ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
    have hy : a ≤ max a (min b y) ∧ max a (min b y) ≤ b :=
      ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith, by linarith⟩⟩

@[simp, grind =]
theorem clampBCF_apply (a b : ℝ) (hab : a ≤ b) (y : ℝ) :
    clampBCF a b hab y = max a (min b y) := rfl

/-- Expectation of `clampBCF a b` under `arcsineIntervalMeasure a b` ($a \le b$) equals the
midpoint $(a + b) / 2$. -/
theorem integral_clamp_arcsineIntervalMeasure {a b : ℝ} (hab : a ≤ b) :
    (∫ y, clampBCF a b hab y ∂arcsineIntervalMeasure a b) = (a + b) / 2 := by
  rw [arcsineIntervalMeasure_def, integral_map (by fun_prop)
    (clampBCF a b hab).continuous.aestronglyMeasurable]
  have hae : (fun x ↦ clampBCF a b hab (a + (b - a) * x)) =ᵐ[TauCeti.Probability.arcsineMeasure]
      fun x ↦ a + (b - a) * x := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_arcsineMeasure] with x hx
    rw [clampBCF_apply]
    have hge : a ≤ a + (b - a) * x := by nlinarith [hx.1]
    have hle : a + (b - a) * x ≤ b := by nlinarith [hx.2]
    rw [min_eq_right hle, max_eq_right hge]
  rw [integral_congr_ae hae, integral_add (integrable_const a)
    ((TauCeti.Probability.integrable_pow_arcsineMeasure 1).const_mul (b - a) |>.congr
      (ae_of_all _ fun x ↦ by simp)),
    integral_const, probReal_univ, one_smul, integral_const_mul]
  have hid := TauCeti.Probability.integral_id_arcsineMeasure
  change (∫ x : ℝ, x ∂TauCeti.Probability.arcsineMeasure) = 1 / 2 at hid
  rw [hid]
  ring

/-- Paper's stated nutation density $f_\theta(y)$ on $(\theta_m, \theta_M)$ (Eq. (35), line 475,
with indicator on $(\theta_m, \theta_M)$). -/
noncomputable def paperThetaPDF (c : CoinInertia) (φ₀ θ₀ y : ℝ) : ℝ :=
  if y ∈ Set.Ioo (thetaMin c φ₀ θ₀) (thetaMax c φ₀ θ₀) then
    2 * |Real.cos y / Real.sin y| /
      (Real.pi * Real.sqrt
        |(1 - (Real.sin (thetaMax c φ₀ θ₀) ^ 2)⁻¹ * Real.sin y ^ 2) *
          ((Real.sin (thetaMin c φ₀ θ₀) ^ 2)⁻¹ * Real.sin y ^ 2 - 1)|)
  else 0

theorem paperThetaPDF_def (c : CoinInertia) (φ₀ θ₀ y : ℝ) :
    paperThetaPDF c φ₀ θ₀ y =
      if y ∈ Set.Ioo (thetaMin c φ₀ θ₀) (thetaMax c φ₀ θ₀) then
        2 * |Real.cos y / Real.sin y| /
          (Real.pi * Real.sqrt
            |(1 - (Real.sin (thetaMax c φ₀ θ₀) ^ 2)⁻¹ * Real.sin y ^ 2) *
              ((Real.sin (thetaMin c φ₀ θ₀) ^ 2)⁻¹ * Real.sin y ^ 2 - 1)|)
      else 0 := rfl

/-- Pointwise agreement of the acute expression Eq. (35) (line 475) and the obtuse expression
Eq. (41) (line 502) due to the absolute value inside the square root. -/
theorem paperThetaPDF_eq_eq35 (c : CoinInertia) (φ₀ θ₀ y : ℝ) :
    paperThetaPDF c φ₀ θ₀ y =
      if y ∈ Set.Ioo (thetaMin c φ₀ θ₀) (thetaMax c φ₀ θ₀) then
        2 * |Real.cos y / Real.sin y| /
          (Real.pi * Real.sqrt
            |((Real.sin (thetaMax c φ₀ θ₀) ^ 2)⁻¹ * Real.sin y ^ 2 - 1) *
              (1 - (Real.sin (thetaMin c φ₀ θ₀) ^ 2)⁻¹ * Real.sin y ^ 2)|)
      else 0 := by
  rw [paperThetaPDF_def]
  split_ifs with hy
  · congr 3
    have heq : ((Real.sin (thetaMax c φ₀ θ₀) ^ 2)⁻¹ * Real.sin y ^ 2 - 1) *
        (1 - (Real.sin (thetaMin c φ₀ θ₀) ^ 2)⁻¹ * Real.sin y ^ 2) =
      (1 - (Real.sin (thetaMax c φ₀ θ₀) ^ 2)⁻¹ * Real.sin y ^ 2) *
        ((Real.sin (thetaMin c φ₀ θ₀) ^ 2)⁻¹ * Real.sin y ^ 2 - 1) := by ring
    rw [heq]
  · rfl

/-- Reflection symmetry $f_\theta(\pi - y) = f_\theta(y)$ in the fair region $c_1 < 0$
(used in Eq. (45) of the paper). -/
theorem paperThetaPDF_symm_of_nutationC1_neg {c : CoinInertia} (φ₀ θ₀ : ℝ)
    (hc1 : nutationC1 c φ₀ θ₀ < 0) (y : ℝ) :
    paperThetaPDF c φ₀ θ₀ (Real.pi - y) = paperThetaPDF c φ₀ θ₀ y := by
  have hsum : thetaMin c φ₀ θ₀ + thetaMax c φ₀ θ₀ = Real.pi := by
    rw [thetaMin_def, thetaMax_def]
    simp [hc1]
  have hmem : Real.pi - y ∈ Set.Ioo (thetaMin c φ₀ θ₀) (thetaMax c φ₀ θ₀) ↔
      y ∈ Set.Ioo (thetaMin c φ₀ θ₀) (thetaMax c φ₀ θ₀) := by
    simp only [Set.mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith
  rw [paperThetaPDF_def, paperThetaPDF_def]
  by_cases hy : y ∈ Set.Ioo (thetaMin c φ₀ θ₀) (thetaMax c φ₀ θ₀)
  · have hy' : Real.pi - y ∈ Set.Ioo (thetaMin c φ₀ θ₀) (thetaMax c φ₀ θ₀) := hmem.mpr hy
    simp only [hy, hy', ↓reduceIte, Real.cos_pi_sub, Real.sin_pi_sub, neg_div, abs_neg]
  · have hy' : Real.pi - y ∉ Set.Ioo (thetaMin c φ₀ θ₀) (thetaMax c φ₀ θ₀) :=
      mt hmem.mp hy
    simp [hy, hy']

/-- Openness and positive 5D Lebesgue measure of the acute non-uniform parameter region. -/
theorem acuteNonUniformRegion_isOpen_and_volume_pos :
    let U : Set ((ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
      {p | (CoinInertia.mk p.2.1 p.2.2.1 p.2.2.2).IsNonUniform ∧
        p.1.2 ∈ Set.Ioo 0 (Real.pi / 2) ∧
        0 < nutationC1 ⟨p.2.1, p.2.2.1, p.2.2.2⟩ p.1.1 p.1.2}
    IsOpen U ∧ U.Nonempty ∧ 0 < (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ × ℝ))) U := by
  intro U
  have hopen : IsOpen U := by
    let U₀ : Set ((ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
      {p | 0 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.2.2.2 ∧
        0 < p.1.2 ∧ p.1.2 < Real.pi / 2}
    have hU₀_open : IsOpen U₀ :=
      (isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter <|
      (isOpen_lt (continuous_fst.comp continuous_snd)
        (continuous_fst.comp (continuous_snd.comp continuous_snd))).inter <|
      (isOpen_lt (continuous_fst.comp (continuous_snd.comp continuous_snd))
        (continuous_snd.comp (continuous_snd.comp continuous_snd))).inter <|
      (isOpen_lt continuous_const (continuous_snd.comp continuous_fst)).inter
        (isOpen_lt (continuous_snd.comp continuous_fst) continuous_const)
    let g : ((ℝ × ℝ) × (ℝ × ℝ × ℝ)) → ℝ := fun p ↦
      (p.2.2.1⁻¹ - p.2.2.2⁻¹) * Real.cos p.1.2 ^ 2 -
        (p.2.1⁻¹ - p.2.2.1⁻¹) * Real.cos p.1.1 ^ 2 * Real.sin p.1.2 ^ 2
    have hg_cont : ContinuousOn g U₀ := by
      refine ContinuousOn.sub ?_ ?_
      · refine ContinuousOn.mul (ContinuousOn.sub ?_ ?_) ?_
        · exact ContinuousOn.inv₀ (continuous_fst.comp
            (continuous_snd.comp continuous_snd)).continuousOn
            fun p hp ↦ (hp.1.trans hp.2.1).ne'
        · exact ContinuousOn.inv₀ (continuous_snd.comp
            (continuous_snd.comp continuous_snd)).continuousOn
            fun p hp ↦ ((hp.1.trans hp.2.1).trans hp.2.2.1).ne'
        · exact ((Real.continuous_cos.comp (continuous_snd.comp continuous_fst)).pow 2).continuousOn
      · refine ContinuousOn.mul (ContinuousOn.mul (ContinuousOn.sub ?_ ?_) ?_) ?_
        · exact ContinuousOn.inv₀ (continuous_fst.comp continuous_snd).continuousOn
            fun p hp ↦ hp.1.ne'
        · exact ContinuousOn.inv₀ (continuous_fst.comp
            (continuous_snd.comp continuous_snd)).continuousOn
            fun p hp ↦ (hp.1.trans hp.2.1).ne'
        · exact ((Real.continuous_cos.comp (continuous_fst.comp continuous_fst)).pow 2).continuousOn
        · exact ((Real.continuous_sin.comp (continuous_snd.comp continuous_fst)).pow 2).continuousOn
    have hU_eq : U = U₀ ∩ {p | 0 < g p} := by
      ext p
      simp only [U, U₀, g, Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · intro hp
        obtain ⟨hc_nu, ⟨hθ1, hθ2⟩, hc1⟩ := hp
        rw [CoinInertia.isNonUniform_iff] at hc_nu
        obtain ⟨hx, hxy, hyz⟩ := hc_nu
        have hyz_pos : 0 < p.2.2.1⁻¹ - p.2.2.2⁻¹ :=
          sub_pos.mpr (inv_strictAnti₀ (hx.trans hxy) hyz)
        refine ⟨⟨hx, hxy, hyz, hθ1, hθ2⟩, ?_⟩
        rw [nutationC1_def] at hc1
        have hm := mul_pos hyz_pos hc1
        have heq : (p.2.2.1⁻¹ - p.2.2.2⁻¹) *
            (Real.cos p.1.2 ^ 2 - (p.2.1⁻¹ - p.2.2.1⁻¹) / (p.2.2.1⁻¹ - p.2.2.2⁻¹) *
              Real.cos p.1.1 ^ 2 * Real.sin p.1.2 ^ 2) =
            (p.2.2.1⁻¹ - p.2.2.2⁻¹) * Real.cos p.1.2 ^ 2 -
              (p.2.1⁻¹ - p.2.2.1⁻¹) * Real.cos p.1.1 ^ 2 * Real.sin p.1.2 ^ 2 := by
          field_simp [hyz_pos.ne']
        linarith
      · rintro ⟨⟨hx, hxy, hyz, hθ1, hθ2⟩, hg_pos⟩
        have hy : 0 < p.2.2.1 := hx.trans hxy
        have hz : 0 < p.2.2.2 := hy.trans hyz
        have hyz_pos : 0 < p.2.2.1⁻¹ - p.2.2.2⁻¹ := sub_pos.mpr (inv_strictAnti₀ hy hyz)
        have hc_nu : (CoinInertia.mk p.2.1 p.2.2.1 p.2.2.2).IsNonUniform := by
          rw [CoinInertia.isNonUniform_iff]
          exact ⟨hx, hxy, hyz⟩
        refine ⟨hc_nu, ⟨hθ1, hθ2⟩, ?_⟩
        rw [nutationC1_def]
        have heq : Real.cos p.1.2 ^ 2 - (p.2.1⁻¹ - p.2.2.1⁻¹) / (p.2.2.1⁻¹ - p.2.2.2⁻¹) *
            Real.cos p.1.1 ^ 2 * Real.sin p.1.2 ^ 2 =
            ((p.2.2.1⁻¹ - p.2.2.2⁻¹) * Real.cos p.1.2 ^ 2 -
              (p.2.1⁻¹ - p.2.2.1⁻¹) * Real.cos p.1.1 ^ 2 * Real.sin p.1.2 ^ 2) /
                (p.2.2.1⁻¹ - p.2.2.2⁻¹) := by
          field_simp [hyz_pos.ne', hx.ne', hy.ne', hz.ne']
        rw [heq]
        exact div_pos hg_pos hyz_pos
    rw [hU_eq]
    exact hg_cont.isOpen_inter_preimage hU₀_open isOpen_Ioi
  have hne : U.Nonempty := by
    refine ⟨((Real.pi / 2, Real.pi / 4), (1, 2, 3)), ?_⟩
    have hc_nu : (CoinInertia.mk 1 2 3).IsNonUniform := by
      rw [CoinInertia.isNonUniform_iff]; norm_num
    refine ⟨hc_nu, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
    rw [nutationC1_def, Real.cos_pi_div_two, Real.cos_pi_div_four, div_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  exact ⟨hopen, hne, hopen.measure_pos volume hne⟩

/-- **Pointwise refutation of Lemma `\label{lem::limit distribution phi psi}` across the entire
acute non-uniform regime**: for every non-uniform coin $c$, every acute initial state
$(\varphi_0, \theta_0)$ with $\theta_0 \in (0, \pi/2)$ and $0 < c_1$, every $\psi_0$, and every
random angular-momentum magnitude $L$ whose characteristic function vanishes at infinity,
$(\psi_t \bmod 2\pi, \varphi_t \bmod 2\pi)$ does **not** converge in distribution to
$\mathcal{U}[0, 2\pi]^2$. -/
theorem not_tendstoInDistribution_coinPsi_coinPhi_acute {c : CoinInertia} (hc : c.IsNonUniform)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Ω → ℝ} (hL : AEMeasurable L P)
    (hchar : Tendsto (charFun (P.map L)) (cocompact ℝ) (𝓝 0))
    (φ₀ : ℝ) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 (Real.pi / 2))
    (hc1 : 0 < nutationC1 c φ₀ θ₀) (ψ₀ : ℝ) :
    ¬ TendstoInDistribution (fun (t : ℝ) ω (i : Fin 2) ↦
      Real.modPos (2 * Real.pi) (if i = 0 then coinPsi c (L ω) φ₀ θ₀ ψ₀ t
        else coinPhi c (L ω) φ₀ θ₀ t))
      atTop id (fun _ ↦ P)
      (uniformBoxProbabilityMeasure (Fin 2) Real.two_pi_pos : Measure (Fin 2 → ℝ)) := by
  intro hdist
  have hθ_pi : θ₀ ∈ Set.Ioo 0 Real.pi := ⟨hθ₀.1, by linarith [hθ₀.2, Real.pi_pos]⟩
  have hc2 : 0 < nutationC2 c φ₀ θ₀ :=
    hc1.trans_le ((nutationC1_le_nutationC2 hc φ₀ θ₀).1.trans
      (nutationC1_le_nutationC2 hc φ₀ θ₀).2.1)
  have hT_pos := coinPeriod_pos hc φ₀ hθ_pi hc1.ne' hc2
  have hper := (coinTheta_and_trigPhi_periodic hc φ₀ hθ_pi hc1.ne' hc2).2.2.2.1
  have hcont_φ : Continuous (coinPhi c 1 φ₀ θ₀) :=
    continuous_iff_continuousAt.mpr fun s ↦
      ((isEulerAngleSolution_coinAngles (Or.inr hc) 1 φ₀ hθ_pi 0).1.2.1 s).continuousAt
  have hcont_cos2 : Continuous (fun u ↦ Real.cos (2 * coinPhi c 1 φ₀ θ₀ u)) :=
    Real.continuous_cos.comp (continuous_const.mul hcont_φ)
  have havg := tendsto_integral_periodic_mul_of_tendsto_charFun_zero hL hchar hT_pos
    hcont_cos2 hper
  let F_bcf : (Fin 2 → ℝ) →ᵇ ℝ :=
    { toFun := fun v ↦ Real.cos (2 * v 1)
      continuous_toFun := Real.continuous_cos.comp (continuous_const.mul (continuous_apply 1))
      map_bounded' := ⟨2, fun x y ↦ by
        rw [Real.dist_eq]
        have hx := Real.abs_cos_le_one (2 * x 1)
        have hy := Real.abs_cos_le_one (2 * y 1)
        exact (abs_sub _ _).trans (by linarith)⟩ }
  have hweak := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hdist.tendsto) F_bcf
  have hlim_zero : (∫ v : Fin 2 → ℝ, F_bcf v
      ∂(((⟨(uniformBoxProbabilityMeasure (Fin 2) Real.two_pi_pos : Measure (Fin 2 → ℝ)).map id,
        inferInstance⟩ : ProbabilityMeasure (Fin 2 → ℝ)) : Measure (Fin 2 → ℝ)))) = 0 := by
    change (∫ v : Fin 2 → ℝ, Real.cos (2 * v 1)
      ∂((uniformBoxProbabilityMeasure (Fin 2) Real.two_pi_pos : Measure (Fin 2 → ℝ)).map id)) = 0
    rw [Measure.map_id]
    have : IsProbabilityMeasure (uniformMeasure 0 (2 * Real.pi)) :=
      isProbabilityMeasure_uniformMeasure Real.two_pi_pos
    have hmap1 : (uniformBoxProbabilityMeasure (Fin 2) Real.two_pi_pos : Measure (Fin 2 → ℝ)).map
        (fun v : Fin 2 → ℝ ↦ v 1) = uniformMeasure 0 (2 * Real.pi) := by
      rw [coe_uniformBoxProbabilityMeasure]
      exact (measurePreserving_eval (fun _ : Fin 2 ↦ uniformMeasure 0 (2 * Real.pi)) 1).map_eq
    have heq_u : (∫ v : Fin 2 → ℝ, Real.cos (2 * v 1)
        ∂(uniformBoxProbabilityMeasure (Fin 2) Real.two_pi_pos : Measure (Fin 2 → ℝ))) =
        ∫ u : ℝ, Real.cos (2 * u) ∂uniformMeasure 0 (2 * Real.pi) := by
      rw [← hmap1]
      symm
      exact integral_map (φ := fun v : Fin 2 → ℝ ↦ v 1) (f := fun u : ℝ ↦ Real.cos (2 * u))
        (continuous_apply 1).aemeasurable (by fun_prop)
    rw [heq_u, integral_uniformMeasure Real.two_pi_pos.le]
    have hprim : ∀ u, HasDerivAt (fun x ↦ Real.sin (2 * x) / 2) (Real.cos (2 * u)) u := fun u ↦ by
      have hd := ((Real.hasDerivAt_sin (2 * u)).comp u
        ((hasDerivAt_id u).const_mul 2)).div_const 2
      exact hd.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hprim u)
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    have hs4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
      rw [show 2 * (2 * Real.pi) = (4 : ℕ) * Real.pi by push_cast; ring,
        Real.sin_nat_mul_pi]
    simp [hs4]
  have hweak0 : Tendsto (fun i : ℝ ↦ ∫ ω : Fin 2 → ℝ, F_bcf ω
      ∂(((⟨P.map (fun ω (i_1 : Fin 2) ↦ Real.modPos (2 * Real.pi)
        (if i_1 = 0 then coinPsi c (L ω) φ₀ θ₀ ψ₀ i else coinPhi c (L ω) φ₀ θ₀ i)),
        inferInstance⟩ : ProbabilityMeasure (Fin 2 → ℝ)) : Measure (Fin 2 → ℝ))))
      atTop (𝓝 0) := by
    convert hweak using 1
    · rfl
    · exact congrArg 𝓝 hlim_zero.symm
  have heq_seq : (fun t : ℝ ↦ ∫ v : Fin 2 → ℝ, F_bcf v
      ∂(((⟨P.map (fun ω (i : Fin 2) ↦ Real.modPos (2 * Real.pi)
        (if i = 0 then coinPsi c (L ω) φ₀ θ₀ ψ₀ t else coinPhi c (L ω) φ₀ θ₀ t)),
        inferInstance⟩ : ProbabilityMeasure (Fin 2 → ℝ)) : Measure (Fin 2 → ℝ)))) =
      fun t : ℝ ↦ ∫ ω, Real.cos (2 * coinPhi c 1 φ₀ θ₀ (t * L ω)) ∂P := by
    ext t
    change (∫ v, F_bcf v ∂P.map _) = _
    rw [integral_map (hdist.forall_aemeasurable t) F_bcf.continuous.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only [F_bcf, BoundedContinuousFunction.coe_mk, ContinuousMap.coe_mk]
    simp only [(by decide : (1 : Fin 2) ≠ 0), ↓reduceIte]
    have hmod_cos : ∀ x, Real.cos (2 * Real.modPos (2 * Real.pi) x) = Real.cos (2 * x) :=
      fun x ↦ by
        have hsplit : 2 * x = 2 * Real.modPos (2 * Real.pi) x +
            ((2 * ⌊x / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi) := by
          rw [Real.modPos_def, Int.fract]
          push_cast
          field_simp [Real.two_pi_pos.ne']; ring
        rw [hsplit, Real.cos_add_int_mul_two_pi]
    rw [hmod_cos, coinPhi_eq_one_mul (Or.inr hc) (L ω) φ₀ hθ_pi t, mul_comm (L ω) t]
  rw [heq_seq] at hweak0
  have heq_lim := tendsto_nhds_unique havg hweak0
  have hneg : (coinPeriod c φ₀ θ₀)⁻¹ *
      ∫ u in (0 : ℝ)..coinPeriod c φ₀ θ₀, Real.cos (2 * coinPhi c 1 φ₀ θ₀ u) < 0 :=
    mul_neg_of_pos_of_neg (inv_pos.mpr hT_pos)
      (cos_two_coinPhi_period_integral_neg hc φ₀ hθ₀ hc1)
  linarith

/-- **Compiled-source counterexample to Lemma `\label{lem::limit distribution phi psi}`
(`main.tex` line 395)**: even after excluding any measure-zero set $N \subseteq \mathbb{R}^5$, there
exist genuine acute non-uniform parameters $((\varphi_0, \theta_0), (I_x, I_y, I_z)) \notin N$ (with
$\theta_t < \pi/2$ for all $t$) and `schwartzGaussianPDF` on $\|\bm{L}\|$ for which
$(\psi_t \bmod 2\pi, \varphi_t \bmod 2\pi)$ fails to converge in distribution to
$\mathcal{U}[0, 2\pi]^2$. -/
theorem literal_lemma_limit_phi_psi_false :
    let μG := volume.withDensity fun x ↦ ENNReal.ofReal (schwartzGaussianPDF x)
    have : IsProbabilityMeasure μG :=
      isProbabilityMeasure_withDensity_schwartz schwartzGaussianPDF
        schwartzGaussianPDF_nonneg integral_schwartzGaussianPDF_eq_one
    ¬ ∃ N : Set ((ℝ × ℝ) × (ℝ × ℝ × ℝ)),
      (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ × ℝ))) N = 0 ∧
      ∀ p : (ℝ × ℝ) × (ℝ × ℝ × ℝ), p ∉ N →
        let c : CoinInertia := ⟨p.2.1, p.2.2.1, p.2.2.2⟩
        c.IsNonUniform → p.1.2 ∈ Set.Ioo 0 Real.pi →
        (∀ t, coinTheta c 1 p.1.1 p.1.2 t < Real.pi / 2) →
        TendstoInDistribution (fun (t : ℝ) x (i : Fin 2) ↦
          Real.modPos (2 * Real.pi) (if i = 0 then coinPsi c x p.1.1 p.1.2 0 t
            else coinPhi c x p.1.1 p.1.2 t))
          atTop id (fun _ ↦ μG)
          (uniformBoxProbabilityMeasure (Fin 2) Real.two_pi_pos : Measure (Fin 2 → ℝ)) := by
  intro μG hμG ⟨N, hN_null, hall⟩
  obtain ⟨_, _, hU_pos⟩ := acuteNonUniformRegion_isOpen_and_volume_pos
  let U : Set ((ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
    {p | (CoinInertia.mk p.2.1 p.2.2.1 p.2.2.2).IsNonUniform ∧
      p.1.2 ∈ Set.Ioo 0 (Real.pi / 2) ∧
      0 < nutationC1 ⟨p.2.1, p.2.2.1, p.2.2.2⟩ p.1.1 p.1.2}
  have hdiff_ne : (U \ N).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    exact hU_pos.ne' (measure_mono_null hempty hN_null)
  obtain ⟨p, ⟨hc, hθ₀, hc1⟩, hpN⟩ := hdiff_ne
  let c : CoinInertia := ⟨p.2.1, p.2.2.1, p.2.2.2⟩
  have hθ_pi : p.1.2 ∈ Set.Ioo 0 Real.pi := ⟨hθ₀.1, by linarith [hθ₀.2, Real.pi_pos]⟩
  have hacute_all : ∀ t, coinTheta c 1 p.1.1 p.1.2 t < Real.pi / 2 := fun t ↦ by
    have hbds := (coinTheta_mem_Icc hc 1 p.1.1 hθ_pi t).1
    have hmax_lt : thetaMax c p.1.1 p.1.2 < Real.pi / 2 := by
      rw [thetaMax_def]
      have hnn : ¬ nutationC1 c p.1.1 p.1.2 < 0 := not_lt.mpr hc1.le
      simp only [hnn, ↓reduceIte, hθ₀.2.le]
      exact Real.arccos_lt_pi_div_two.mpr (Real.sqrt_pos.mpr hc1)
    exact hbds.2.trans_lt hmax_lt
  have hchar : Tendsto (charFun (μG.map id)) (cocompact ℝ) (𝓝 0) := by
    rw [Measure.map_id]
    exact tendsto_charFun_withDensity_schwartz_cocompact schwartzGaussianPDF
      schwartzGaussianPDF_nonneg
  exact not_tendstoInDistribution_coinPsi_coinPhi_acute hc measurable_id.aemeasurable hchar
    p.1.1 hθ₀ hc1 0 (hall p hpN hc hθ_pi hacute_all)

/-- **Pointwise refutation of Lemma `\label{lem::limit distribution theta}` across the entire acute
non-uniform regime**: for every non-uniform coin $c$, every acute initial state
$(\varphi_0, \theta_0)$ with $\theta_0 \in (0, \pi/2)$ and $0 < c_1$, and every $L$ with
`charFun (P.map L) → 0`, $\csc^2\theta_t$ does **not** converge in distribution to
$\mathrm{Arcsine}(\csc^2\theta_M, \csc^2\theta_m)$. -/
theorem not_tendstoInDistribution_csc_sq_coinTheta_arcsine_acute {c : CoinInertia}
    (hc : c.IsNonUniform) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L : Ω → ℝ} (hL : AEMeasurable L P)
    (hchar : Tendsto (charFun (P.map L)) (cocompact ℝ) (𝓝 0))
    (φ₀ : ℝ) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 (Real.pi / 2))
    (hc1 : 0 < nutationC1 c φ₀ θ₀) :
    ¬ TendstoInDistribution
      (fun (t : ℝ) ω ↦ (Real.sin (coinTheta c (L ω) φ₀ θ₀ t) ^ 2)⁻¹)
      atTop id (fun _ ↦ P)
      (arcsineIntervalMeasure ((Real.sin (thetaMax c φ₀ θ₀) ^ 2)⁻¹)
        ((Real.sin (thetaMin c φ₀ θ₀) ^ 2)⁻¹)) := by
  intro hdist
  have hθ_pi : θ₀ ∈ Set.Ioo 0 Real.pi := ⟨hθ₀.1, by linarith [hθ₀.2, Real.pi_pos]⟩
  have hc2 : 0 < nutationC2 c φ₀ θ₀ :=
    hc1.trans_le ((nutationC1_le_nutationC2 hc φ₀ θ₀).1.trans
      (nutationC1_le_nutationC2 hc φ₀ θ₀).2.1)
  have hT_pos := coinPeriod_pos hc φ₀ hθ_pi hc1.ne' hc2
  obtain ⟨_, hend_acute⟩ := cscK_endpoints_eq_of_nutationC1_pos hc φ₀ hθ_pi hc1
  obtain ⟨ha_eq, hb_eq⟩ := hend_acute hθ₀.2.le
  set a := (Real.sin (thetaMax c φ₀ θ₀) ^ 2)⁻¹
  set b := (Real.sin (thetaMin c φ₀ θ₀) ^ 2)⁻¹
  have hk1_pos := cscK1_pos hc φ₀ hθ_pi
  have hab : a ≤ b := by linarith [ha_eq, hb_eq]
  have hweak := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hdist.tendsto)
    (clampBCF a b hab)
  have hlim_rhs : (∫ y : ℝ, clampBCF a b hab y
      ∂(((⟨(arcsineIntervalMeasure a b).map id, inferInstance⟩ : ProbabilityMeasure ℝ) :
        Measure ℝ))) = cscK2 c φ₀ θ₀ := by
    change (∫ y, clampBCF a b hab y ∂(arcsineIntervalMeasure a b).map id) = _
    rw [Measure.map_id, integral_clamp_arcsineIntervalMeasure hab]
    linarith [ha_eq, hb_eq]
  have hweak_rhs : Tendsto (fun i : ℝ ↦ ∫ ω : ℝ, clampBCF a b hab ω
      ∂(((⟨P.map (fun ω ↦ (Real.sin (coinTheta c (L ω) φ₀ θ₀ i) ^ 2)⁻¹), inferInstance⟩ :
        ProbabilityMeasure ℝ) : Measure ℝ))) atTop (𝓝 (cscK2 c φ₀ θ₀)) := by
    convert hweak using 1
    · rfl
    · exact congrArg 𝓝 hlim_rhs.symm
  have heq_seq : (fun t : ℝ ↦ ∫ y : ℝ, clampBCF a b hab y
      ∂(((⟨P.map (fun ω ↦ (Real.sin (coinTheta c (L ω) φ₀ θ₀ t) ^ 2)⁻¹), inferInstance⟩ :
        ProbabilityMeasure ℝ) : Measure ℝ))) =
      fun t : ℝ ↦ cscK1 c φ₀ θ₀ *
        (∫ ω, Real.cos (2 * coinPhi c 1 φ₀ θ₀ (t * L ω)) ∂P) + cscK2 c φ₀ θ₀ := by
    ext t
    change (∫ y, clampBCF a b hab y ∂P.map _) = _
    rw [integral_map (hdist.forall_aemeasurable t)
      (clampBCF a b hab).continuous.aestronglyMeasurable]
    have hcont_φ : Continuous (coinPhi c 1 φ₀ θ₀) :=
      continuous_iff_continuousAt.mpr fun s ↦
        ((isEulerAngleSolution_coinAngles (Or.inr hc) 1 φ₀ hθ_pi 0).1.2.1 s).continuousAt
    have hint_cos : Integrable (fun ω ↦ Real.cos (2 * coinPhi c 1 φ₀ θ₀ (t * L ω))) P :=
      Integrable.of_bound
        (((Real.continuous_cos.comp (continuous_const.mul hcont_φ)).measurable.comp_aemeasurable
          (aemeasurable_const.mul hL)).aestronglyMeasurable)
        1 (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    have hcongr : (∫ ω, clampBCF a b hab ((Real.sin (coinTheta c (L ω) φ₀ θ₀ t) ^ 2)⁻¹) ∂P) =
        ∫ ω, (cscK1 c φ₀ θ₀ * Real.cos (2 * coinPhi c 1 φ₀ θ₀ (t * L ω)) +
          cscK2 c φ₀ θ₀) ∂P := by
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only
      rw [csc_sq_coinTheta_eq hc (L ω) φ₀ hθ_pi t,
        coinPhi_eq_one_mul (Or.inr hc) (L ω) φ₀ hθ_pi t, mul_comm (L ω) t, clampBCF_apply]
      have hcos_bds := Real.cos_mem_Icc (2 * coinPhi c 1 φ₀ θ₀ (t * L ω))
      have hge : a ≤
          cscK1 c φ₀ θ₀ * Real.cos (2 * coinPhi c 1 φ₀ θ₀ (t * L ω)) + cscK2 c φ₀ θ₀ := by
        nlinarith [ha_eq, hcos_bds.1, hk1_pos]
      have hle :
          cscK1 c φ₀ θ₀ * Real.cos (2 * coinPhi c 1 φ₀ θ₀ (t * L ω)) + cscK2 c φ₀ θ₀ ≤ b := by
        nlinarith [hb_eq, hcos_bds.2, hk1_pos]
      rw [min_eq_right hle, max_eq_right hge]
    rw [hcongr, integral_add (hint_cos.const_mul _) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
  rw [heq_seq] at hweak_rhs
  have hper := (coinTheta_and_trigPhi_periodic hc φ₀ hθ_pi hc1.ne' hc2).2.2.2.1
  have hcont_φ : Continuous (coinPhi c 1 φ₀ θ₀) :=
    continuous_iff_continuousAt.mpr fun s ↦
      ((isEulerAngleSolution_coinAngles (Or.inr hc) 1 φ₀ hθ_pi 0).1.2.1 s).continuousAt
  have havg := tendsto_integral_periodic_mul_of_tendsto_charFun_zero hL hchar hT_pos
    (Real.continuous_cos.comp (continuous_const.mul hcont_φ)) hper
  have hlhs_lim := (havg.const_mul (cscK1 c φ₀ θ₀)).add_const (cscK2 c φ₀ θ₀)
  have heq_lim := tendsto_nhds_unique hlhs_lim hweak_rhs
  dsimp only [Function.comp_def, Pi.mul_apply] at heq_lim
  have hneg : cscK1 c φ₀ θ₀ * ((coinPeriod c φ₀ θ₀)⁻¹ *
      ∫ u in (0 : ℝ)..coinPeriod c φ₀ θ₀, Real.cos (2 * coinPhi c 1 φ₀ θ₀ u)) < 0 :=
    mul_neg_of_pos_of_neg hk1_pos (mul_neg_of_pos_of_neg (inv_pos.mpr hT_pos)
      (cos_two_coinPhi_period_integral_neg hc φ₀ hθ₀ hc1))
  linarith

/-- **Compiled-source counterexample to Lemma `\label{lem::limit distribution theta}`
(`main.tex` line 470)**: even outside any measure-zero exception set $N \subseteq \mathbb{R}^5$,
there exist genuine acute non-uniform parameters $((\varphi_0, \theta_0), (I_x, I_y, I_z)) \notin N$
for which $\csc^2\theta_t$ under `schwartzGaussianPDF` does **not** converge in distribution to
$\mathrm{Arcsine}(\csc^2\theta_M, \csc^2\theta_m)$. -/
theorem literal_lemma_limit_theta_false :
    let μG := volume.withDensity fun x ↦ ENNReal.ofReal (schwartzGaussianPDF x)
    have : IsProbabilityMeasure μG :=
      isProbabilityMeasure_withDensity_schwartz schwartzGaussianPDF
        schwartzGaussianPDF_nonneg integral_schwartzGaussianPDF_eq_one
    ¬ ∃ N : Set ((ℝ × ℝ) × (ℝ × ℝ × ℝ)),
      (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ × ℝ))) N = 0 ∧
      ∀ p : (ℝ × ℝ) × (ℝ × ℝ × ℝ), p ∉ N →
        let c : CoinInertia := ⟨p.2.1, p.2.2.1, p.2.2.2⟩
        c.IsNonUniform → p.1.2 ∈ Set.Ioo 0 (Real.pi / 2) →
        (∀ t, coinTheta c 1 p.1.1 p.1.2 t < Real.pi / 2) →
        TendstoInDistribution
          (fun (t : ℝ) x ↦ (Real.sin (coinTheta c x p.1.1 p.1.2 t) ^ 2)⁻¹)
          atTop id (fun _ ↦ μG)
          (arcsineIntervalMeasure ((Real.sin (thetaMax c p.1.1 p.1.2) ^ 2)⁻¹)
            ((Real.sin (thetaMin c p.1.1 p.1.2) ^ 2)⁻¹)) := by
  intro μG hμG ⟨N, hN_null, hall⟩
  obtain ⟨_, _, hU_pos⟩ := acuteNonUniformRegion_isOpen_and_volume_pos
  let U : Set ((ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
    {p | (CoinInertia.mk p.2.1 p.2.2.1 p.2.2.2).IsNonUniform ∧
      p.1.2 ∈ Set.Ioo 0 (Real.pi / 2) ∧
      0 < nutationC1 ⟨p.2.1, p.2.2.1, p.2.2.2⟩ p.1.1 p.1.2}
  have hdiff_ne : (U \ N).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    exact hU_pos.ne' (measure_mono_null hempty hN_null)
  obtain ⟨p, ⟨hc, hθ₀, hc1⟩, hpN⟩ := hdiff_ne
  let c : CoinInertia := ⟨p.2.1, p.2.2.1, p.2.2.2⟩
  have hθ_pi : p.1.2 ∈ Set.Ioo 0 Real.pi := ⟨hθ₀.1, by linarith [hθ₀.2, Real.pi_pos]⟩
  have hacute_all : ∀ t, coinTheta c 1 p.1.1 p.1.2 t < Real.pi / 2 := fun t ↦ by
    have hbds := (coinTheta_mem_Icc hc 1 p.1.1 hθ_pi t).1
    have hmax_lt : thetaMax c p.1.1 p.1.2 < Real.pi / 2 := by
      rw [thetaMax_def]
      have hnn : ¬ nutationC1 c p.1.1 p.1.2 < 0 := not_lt.mpr hc1.le
      simp only [hnn, ↓reduceIte, hθ₀.2.le]
      exact Real.arccos_lt_pi_div_two.mpr (Real.sqrt_pos.mpr hc1)
    exact hbds.2.trans_lt hmax_lt
  have hchar : Tendsto (charFun (μG.map id)) (cocompact ℝ) (𝓝 0) := by
    rw [Measure.map_id]
    exact tendsto_charFun_withDensity_schwartz_cocompact schwartzGaussianPDF
      schwartzGaussianPDF_nonneg
  exact not_tendstoInDistribution_csc_sq_coinTheta_arcsine_acute hc measurable_id.aemeasurable
    hchar p.1.1 hθ₀ hc1 (hall p hpN hc hθ₀ hacute_all)

end ArcsineAndCounterexamples

end Papers.arxiv_2310_02662
