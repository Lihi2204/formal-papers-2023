module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dionysis Kalogerias, Spyridon Pougkakiotis,
   "Strong Duality Relations in Nonconvex Risk-Constrained Learning", arXiv:2312.01110 (v1),
   https://arxiv.org/abs/2312.01110. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.RiskMeasure
public import Papers.arxiv_2312_01110.DualRiskRepresentation

import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Canonical Risk Measures: Expectation, CVaR (Rockafellar–Uryasev), and MAD

This module instantiates the concrete outer risk measures cited in Sections I–III of Dionysis
Kalogerias and Spyridon Pougkakiotis, *"Strong Duality Relations in Nonconvex Risk-Constrained
Learning"* (`arXiv:2312.01110v1`, `article.tex:146, 216, 312–314, 384`):

1. **Expectation (`expectationEnvelope`, `expectationRisk`)**: singleton risk envelope
   $\mathbb{A} = \{\mathbf{1}\}$, unconditionally $L^1(\mathrm{P})$-precompact
   (`hasL1PrecompactDualEnvelope_expectationRisk`).
2. **Conditional Value-at-Risk (`cvarEnvelope`, `cvarRisk`)**: level $\alpha \in (0, 1]$ with dual
   uncertainty set $\mathbb{A}^{\mathrm{CVaR}}_\alpha = \{\zeta \in \mathcal{L}_\infty(\mathrm{P})
   \mid 0 \le \zeta \le \alpha^{-1},\; \int \zeta\,d\mathrm{P} = 1\}$, proving the exact
   Rockafellar–Uryasev variational equality (`cvarRisk_eval_eq_cvarVariational`) and linking
   `cvarRisk` directly to `ProbabilityTheory.rvExpectedShortfall` and
   `ProbabilityTheory.IsCoherentRiskMeasure` from `PaperLib.Probability.Decision.RiskMeasure`.
3. **Mean-Absolute Deviation (`madEnvelope`, `madRisk`)**: weight $c \ge 0$ with dual uncertainty
   set $\mathbb{A}^{\mathrm{MAD}}_c = \{1 + c(\theta - \mathbb{E}[\theta]) \mid |\theta| \le 1\}$,
   proving the exact formula $\mathbb{E}[Z] + c\,\mathbb{E}[|Z - \mathbb{E}[Z]|]$
   (`madRisk_eval_eq`).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2312_01110

section CanonicalRiskMeasures

variable {α : Type*} [MeasurableSpace α] (P : Measure α)

/-- **Risk-neutral expectation** $\rho(Z) = \int Z(h)\,d\mathrm{P}(h)$ realized as a
`RiskEnvelopeMeasure` with $\gamma = 1$ and singleton envelope $\mathbb{A} = \{\mathbf{1}\}$
(`article.tex:216, 384`). -/
noncomputable def expectationEnvelope : RiskEnvelopeMeasure P where
  bound := 1
  bound_pos := zero_lt_one
  envelope := {fun _ ↦ 1}
  envelope_nonempty := ⟨fun _ ↦ 1, rfl⟩
  measurable_of_mem := by rintro _ rfl; exact measurable_const
  ae_abs_le_of_mem := by rintro _ rfl; exact Eventually.of_forall fun _ ↦ by norm_num

@[simp]
theorem expectationEnvelope_envelope :
    (expectationEnvelope P).envelope = {fun _ ↦ 1} := by rfl

@[simp]
theorem expectationEnvelope_bound :
    (expectationEnvelope P).bound = 1 := by rfl

@[simp]
theorem expectationEnvelope_risk (Z : α → ℝ) :
    (expectationEnvelope P).risk Z = ∫ h, Z h ∂P := by
  rw [(expectationEnvelope P).risk_eq_integral_of_singleton rfl]
  simp

theorem isL1Precompact_expectationEnvelope :
    (expectationEnvelope P).IsL1Precompact :=
  (expectationEnvelope P).isL1Precompact_of_singleton rfl

/-- **Expectation risk measure** $\rho(Z) = \int Z\,d\mathrm{P}$ packaged as a
`ConvexLscPosHomRisk P` (`article.tex:216, 384`). -/
noncomputable def expectationRisk : ConvexLscPosHomRisk P :=
  (expectationEnvelope P).toConvexLscPosHomRisk

@[simp]
theorem expectationRisk_eval {Z : α → ℝ} (hZ : Integrable Z P) :
    (expectationRisk P).eval Z = ∫ h, Z h ∂P := by
  rw [expectationRisk, RiskEnvelopeMeasure.toConvexLscPosHomRisk_eval _ hZ,
    expectationEnvelope_risk]

theorem hasL1PrecompactDualEnvelope_expectationRisk :
    (expectationRisk P).HasL1PrecompactDualEnvelope :=
  ConvexLscPosHomRisk.hasL1PrecompactDualEnvelope_of_envelope
    (isL1Precompact_expectationEnvelope P)

theorem hasSingletonDualEnvelope_expectationRisk :
    (expectationRisk P).HasSingletonDualEnvelope :=
  (ConvexLscPosHomRisk.hasSingletonDualEnvelope_iff _).mpr
    ⟨expectationEnvelope P, fun _ hZ ↦ by rw [expectationRisk_eval P hZ, expectationEnvelope_risk],
      ⟨fun _ ↦ 1, rfl⟩⟩

theorem isCoherentRiskMeasure_expectationRisk [IsProbabilityMeasure P] :
    ProbabilityTheory.IsCoherentRiskMeasure (Lp.const 1 P (1 : ℝ)) (expectationRisk P).toFun := by
  rw [ProbabilityTheory.isCoherentRiskMeasure_iff, ProbabilityTheory.isMonetaryRiskMeasure_iff]
  refine ⟨⟨fun Z₁ Z₂ hle ↦ ?_, fun Z c ↦ ?_⟩,
    fun c hc Z ↦ (expectationRisk P).posHom hc Z,
    fun Z₁ Z₂ ↦ (expectationRisk P).map_add_le Z₁ Z₂⟩
  · have h1 := expectationRisk_eval P (L1.integrable_coeFn Z₁)
    have h2 := expectationRisk_eval P (L1.integrable_coeFn Z₂)
    rw [ConvexLscPosHomRisk.eval_coeFn] at h1 h2
    rw [h1, h2]
    exact integral_mono_ae (L1.integrable_coeFn Z₁) (L1.integrable_coeFn Z₂)
      ((Lp.coeFn_le Z₁ Z₂).mpr hle)
  · have hZ := L1.integrable_coeFn Z
    have hcZ := L1.integrable_coeFn (Z + c • Lp.const 1 P (1 : ℝ))
    have h1 := expectationRisk_eval P hZ
    have h2 := expectationRisk_eval P hcZ
    rw [ConvexLscPosHomRisk.eval_coeFn] at h1 h2
    have hae : ((Z + c • Lp.const 1 P (1 : ℝ) : Lp ℝ 1 P) : α → ℝ) =ᵐ[P] fun x ↦ Z x + c := by
      filter_upwards [Lp.coeFn_add Z (c • Lp.const 1 P (1 : ℝ)),
        Lp.coeFn_smul c (Lp.const 1 P (1 : ℝ)), Lp.coeFn_const 1 P (1 : ℝ)]
        with x hadd hsmul hconst
      simp only [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hconst, Function.const_apply,
        smul_eq_mul, mul_one]
    rw [h2, integral_congr_ae hae, integral_add hZ (integrable_const c), integral_const,
      probReal_univ, one_smul, ← h1]

/-- **Conditional Value-at-Risk (CVaR)** risk envelope at level $a \in (0, 1]$:
$\mathbb{A}^{\mathrm{CVaR}}_a = \{ \zeta \mid \text{Measurable }\zeta,\; 0 \le \zeta(h) \le
a^{-1}\;\forall h,\; \int \zeta\,d\mathrm{P} = 1 \}$ (`article.tex:146, 312–314`). -/
def cvarUncertaintySet (a : ℝ) : Set (α → ℝ) :=
  { ζ | Measurable ζ ∧ (∀ h, 0 ≤ ζ h ∧ ζ h ≤ a⁻¹) ∧ ∫ h, ζ h ∂P = 1 }

@[simp]
theorem mem_cvarUncertaintySet_iff {a : ℝ} {ζ : α → ℝ} :
    ζ ∈ cvarUncertaintySet P a ↔
      Measurable ζ ∧ (∀ h, 0 ≤ ζ h ∧ ζ h ≤ a⁻¹) ∧ ∫ h, ζ h ∂P = 1 :=
  Iff.rfl

/-- The constant density $\zeta \equiv 1$ belongs to `cvarUncertaintySet P a` for any probability
measure $\mathrm{P}$ and $a \in (0, 1]$. -/
theorem one_mem_cvarUncertaintySet [IsProbabilityMeasure P] {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    (fun _ ↦ (1 : ℝ)) ∈ cvarUncertaintySet P a := by
  refine ⟨measurable_const, fun _ ↦ ⟨zero_le_one, ?_⟩, by simp⟩
  have : (1 : ℝ) = 1⁻¹ := by norm_num
  rw [this]
  exact inv_anti₀ ha0 ha1

/-- **Conditional Value-at-Risk (`cvarEnvelope`)** at level $a \in (0, 1]$ realized via its
bounded risk envelope `cvarUncertaintySet P a` with bound $\gamma = a^{-1} > 0$. -/
noncomputable def cvarEnvelope [IsProbabilityMeasure P] {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    RiskEnvelopeMeasure P where
  bound := a⁻¹
  bound_pos := inv_pos.mpr ha0
  envelope := cvarUncertaintySet P a
  envelope_nonempty := ⟨fun _ ↦ 1, one_mem_cvarUncertaintySet P ha0 ha1⟩
  measurable_of_mem := fun {_} hζ ↦ hζ.1
  ae_abs_le_of_mem := fun {_} hζ ↦ Eventually.of_forall fun h ↦ by
    rw [abs_of_nonneg (hζ.2.1 h).1]
    exact (hζ.2.1 h).2

@[simp]
theorem cvarEnvelope_envelope [IsProbabilityMeasure P] {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    (cvarEnvelope P ha0 ha1).envelope = cvarUncertaintySet P a := by rfl

@[simp]
theorem cvarEnvelope_bound [IsProbabilityMeasure P] {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    (cvarEnvelope P ha0 ha1).bound = a⁻¹ := by rfl

/-- **Conditional Value-at-Risk (`cvarRisk`)** at level $a \in (0, 1]$ packaged as a
`ConvexLscPosHomRisk P` (`article.tex:146`). -/
noncomputable def cvarRisk [IsProbabilityMeasure P] {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ConvexLscPosHomRisk P :=
  (cvarEnvelope P ha0 ha1).toConvexLscPosHomRisk

/-- Rockafellar–Uryasev variational formula for Conditional Value-at-Risk:
$\mathrm{CVaR}_a(Z) = \inf_{w \in \mathbb{R}} \{ w + a^{-1} \mathbb{E}[(Z - w)_+] \}$
(`article.tex:313`). -/
noncomputable def cvarVariational (a : ℝ) (Z : α → ℝ) : ℝ :=
  sInf (range fun w : ℝ ↦ w + a⁻¹ * ∫ h, max (Z h - w) 0 ∂P)

theorem cvarVariational_def (a : ℝ) (Z : α → ℝ) :
    cvarVariational P a Z = sInf (range fun w : ℝ ↦ w + a⁻¹ * ∫ h, max (Z h - w) 0 ∂P) := by rfl

/-- Duality inequality connecting the dual risk-envelope representation of $\mathrm{CVaR}_a$
and its Rockafellar–Uryasev variational infimum. -/
theorem cvarEnvelope_risk_le_cvarVariational [IsProbabilityMeasure P] {a : ℝ} (ha0 : 0 < a)
    (ha1 : a ≤ 1) {Z : α → ℝ} (hZ : Integrable Z P) :
    (cvarEnvelope P ha0 ha1).risk Z ≤ cvarVariational P a Z := by
  have hle : ∀ ⦃ζ⦄, ζ ∈ cvarUncertaintySet P a → ∀ w : ℝ,
      ∫ h, ζ h * Z h ∂P ≤ w + a⁻¹ * ∫ h, max (Z h - w) 0 ∂P := by
    intro ζ hζ w
    rcases hζ with ⟨hζm, hζb, hζ1⟩
    have hζZ : Integrable (fun h ↦ ζ h * Z h) P :=
      (cvarEnvelope P ha0 ha1).integrable_mul_of_mem ⟨hζm, hζb, hζ1⟩ hZ
    have hζ_int : Integrable ζ P := by
      refine Integrable.of_bound hζm.aestronglyMeasurable a⁻¹ (Eventually.of_forall fun h ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hζb h).1]
      exact (hζb h).2
    have hpos_int : Integrable (fun h ↦ max (Z h - w) 0) P :=
      (hZ.sub (integrable_const w)).pos_part
    have hsub_int : Integrable (fun h ↦ ζ h * (Z h - w)) P :=
      (hζZ.sub (hζ_int.mul_const w)).congr (Eventually.of_forall fun h ↦ by simp [mul_sub])
    have hpt : ∀ h, ζ h * (Z h - w) ≤ a⁻¹ * max (Z h - w) 0 := fun h ↦ by
      calc ζ h * (Z h - w)
          ≤ ζ h * max (Z h - w) 0 :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (hζb h).1
        _ ≤ a⁻¹ * max (Z h - w) 0 :=
            mul_le_mul_of_nonneg_right (hζb h).2 (le_max_right _ _)
    have hint_le : ∫ h, ζ h * (Z h - w) ∂P ≤ a⁻¹ * ∫ h, max (Z h - w) 0 ∂P := by
      calc ∫ h, ζ h * (Z h - w) ∂P
          ≤ ∫ h, a⁻¹ * max (Z h - w) 0 ∂P :=
            integral_mono hsub_int (hpos_int.const_mul a⁻¹) hpt
        _ = a⁻¹ * ∫ h, max (Z h - w) 0 ∂P := integral_const_mul _ _
    have hsplit : ∫ h, ζ h * (Z h - w) ∂P = (∫ h, ζ h * Z h ∂P) - w := by
      have heq : (fun h ↦ ζ h * (Z h - w)) = (fun h ↦ ζ h * Z h - ζ h * w) := by ext h; ring
      rw [heq, integral_sub hζZ (hζ_int.mul_const w), integral_mul_const, hζ1, one_mul]
    linarith
  refine le_csInf ⟨0 + a⁻¹ * ∫ h, max (Z h - 0) 0 ∂P, ⟨0, rfl⟩⟩ ?_
  rintro _ ⟨w, rfl⟩
  rw [RiskEnvelopeMeasure.risk_def, cvarEnvelope_envelope]
  refine csSup_le ⟨∫ h, (1 : ℝ) * Z h ∂P, ⟨fun _ ↦ 1, one_mem_cvarUncertaintySet P ha0 ha1, rfl⟩⟩ ?_
  rintro _ ⟨ζ, hζ, rfl⟩
  exact hle hζ w

/-- **Exact Rockafellar–Uryasev Equality for $\mathrm{CVaR}_a$**:
for any $a \in (0, 1]$ and any integrable $Z \in \mathcal{L}_1(\mathrm{P}, \mathbb{R})$,
`(cvarEnvelope P ha0 ha1).risk Z = cvarVariational P a Z`. -/
theorem cvarEnvelope_risk_eq_cvarVariational [IsProbabilityMeasure P] {a : ℝ} (ha0 : 0 < a)
    (ha1 : a ≤ 1) {Z : α → ℝ} (hZ : Integrable Z P) :
    (cvarEnvelope P ha0 ha1).risk Z = cvarVariational P a Z := by
  apply le_antisymm (cvarEnvelope_risk_le_cvarVariational P ha0 ha1 hZ)
  rcases eq_or_lt_of_le ha1 with rfl | ha_lt
  · have h1_le : ∫ h, Z h ∂P ≤ (cvarEnvelope P ha0 ha1).risk Z := by
      simpa using (cvarEnvelope P ha0 ha1).integral_mul_le_risk hZ
        (one_mem_cvarUncertaintySet P ha0 ha1)
    have hlim : Tendsto (fun n : ℕ ↦ (-(n : ℝ)) + 1⁻¹ * ∫ h, max (Z h - (-(n : ℝ))) 0 ∂P)
        atTop (𝓝 (∫ h, Z h ∂P)) := by
      have hsub_lim : Tendsto (fun n : ℕ ↦ ∫ h, max ((n : ℝ) * (-1) - Z h) 0 ∂P)
          atTop (𝓝 (∫ _, (0 : ℝ) ∂P)) := by
        refine tendsto_integral_of_dominated_convergence (fun h ↦ |Z h|)
          (fun n ↦ (integrable_const ((n : ℝ) * (-1)) |>.sub hZ).pos_part.aestronglyMeasurable)
          hZ.abs (fun n ↦ Eventually.of_forall fun h ↦ ?_) (Eventually.of_forall fun h ↦ ?_)
        · rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
          apply max_le _ (abs_nonneg _)
          have hn : (n : ℝ) * (-1) ≤ 0 := by nlinarith
          linarith [neg_le_abs (Z h)]
        · rw [tendsto_atTop_nhds]
          intro U h0U _
          obtain ⟨N, hN⟩ := exists_nat_gt |Z h|
          refine ⟨N, fun k hk ↦ ?_⟩
          have hnot : (k : ℝ) * (-1) - Z h ≤ 0 := by
            have hk1 : |Z h| < (k : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hk)
            linarith [neg_le_abs (Z h)]
          rw [max_eq_right hnot]
          exact h0U
      have hid : ∀ n : ℕ, (-(n : ℝ)) + 1⁻¹ * ∫ h, max (Z h - (-(n : ℝ))) 0 ∂P =
          (∫ h, Z h ∂P) + ∫ h, max ((n : ℝ) * (-1) - Z h) 0 ∂P := fun n ↦ by
        have hpt : ∀ h, max (Z h - (-(n : ℝ))) 0 =
            (Z h + (n : ℝ)) + max ((n : ℝ) * (-1) - Z h) 0 := fun h ↦ by
          rcases le_total (Z h + (n : ℝ)) 0 with hle | hge
          · rw [show Z h - (-(n : ℝ)) = Z h + (n : ℝ) by ring, max_eq_right hle,
              show (n : ℝ) * (-1) - Z h = -(Z h + (n : ℝ)) by ring, max_eq_left (by linarith)]
            ring
          · rw [show Z h - (-(n : ℝ)) = Z h + (n : ℝ) by ring, max_eq_left hge,
              show (n : ℝ) * (-1) - Z h = -(Z h + (n : ℝ)) by ring, max_eq_right (by linarith)]
            ring
        have hint_eq : ∫ h, max (Z h - -(n : ℝ)) 0 ∂P =
            (∫ h, (Z h + (n : ℝ)) ∂P) + ∫ h, max ((n : ℝ) * (-1) - Z h) 0 ∂P := by
          rw [show (fun h ↦ max (Z h - -(n : ℝ)) 0) =
              fun h ↦ (Z h + (n : ℝ)) + max ((n : ℝ) * (-1) - Z h) 0 from funext hpt]
          exact integral_add (hZ.add (integrable_const (n : ℝ)))
            ((integrable_const ((n : ℝ) * (-1)) |>.sub hZ).pos_part)
        rw [inv_one, one_mul, hint_eq, integral_add hZ (integrable_const (n : ℝ)),
          integral_const, probReal_univ, one_smul]
        ring
      simp_rw [hid]
      simpa using (tendsto_const_nhds (x := ∫ h, Z h ∂P)).add hsub_lim
    refine le_trans ?_ h1_le
    refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    rw [cvarVariational_def]
    refine csInf_le ⟨∫ h, Z h ∂P, ?_⟩ ⟨-(n : ℝ), rfl⟩
    rintro _ ⟨w, rfl⟩
    have hpt : ∀ h, Z h ≤ w + 1⁻¹ * max (Z h - w) 0 := fun h ↦ by
      rw [inv_one, one_mul]
      linarith [le_max_left (Z h - w) 0]
    have hpos : Integrable (fun h ↦ max (Z h - w) 0) P :=
      (hZ.sub (integrable_const w)).pos_part
    have hint : ∫ h, Z h ∂P ≤ ∫ h, (w + max (Z h - w) 0) ∂P :=
      integral_mono hZ ((integrable_const w).add hpos) fun h ↦ by simpa using hpt h
    rw [integral_add (integrable_const w) hpos, integral_const, probReal_univ, one_smul] at hint
    dsimp only
    rw [inv_one, one_mul]
    exact hint
  · let Zm : α → ℝ := hZ.aemeasurable.mk Z
    have hZm_meas : Measurable Zm := hZ.aemeasurable.measurable_mk
    have hZm_ae : Z =ᵐ[P] Zm := hZ.aemeasurable.ae_eq_mk
    have hZm_int : Integrable Zm P := hZ.congr hZm_ae
    let tail : ℝ → ℝ := fun t ↦ (P { h | t < Zm h }).toReal
    have htail_anti : Antitone tail := fun t₁ t₂ hle ↦ by
      dsimp [tail]
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun h hh ↦ ?_)
      exact lt_of_le_of_lt hle hh
    let S : Set ℝ := { t : ℝ | tail t ≤ a }
    have hS_ne : S.Nonempty := by
      have htend : Tendsto (fun n : ℕ ↦ P { h | (n : ℝ) < Zm h }) atTop (𝓝 0) := by
        have hinter : (⋂ n : ℕ, { h | (n : ℝ) < Zm h }) = ∅ := by
          ext h
          simp only [mem_iInter, mem_ofPred, mem_empty_iff_false, iff_false, not_forall, not_lt]
          exact exists_nat_ge (Zm h)
        have hanti : Antitone fun n : ℕ ↦ { h | (n : ℝ) < Zm h } :=
          fun m n hmn h (hh : (n : ℝ) < Zm h) ↦ lt_of_le_of_lt (Nat.cast_le.mpr hmn) hh
        rw [← measure_empty (μ := P), ← hinter]
        exact tendsto_measure_iInter_atTop
          (fun n ↦ (measurableSet_lt measurable_const hZm_meas).nullMeasurableSet) hanti
          ⟨0, measure_ne_top _ _⟩
      have hreal : Tendsto (fun n : ℕ ↦ tail (n : ℝ)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, tail, ENNReal.toReal_zero] using
          (ENNReal.continuousAt_toReal (by simp)).tendsto.comp htend
      obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp hreal a ha0).exists
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hN
      exact ⟨N, hN.le⟩
    have hS_bdd : BddBelow S := by
      have htend : Tendsto (fun n : ℕ ↦ P { h | -(n : ℝ) < Zm h }) atTop (𝓝 1) := by
        have hunion : (⋃ n : ℕ, { h | -(n : ℝ) < Zm h }) = univ := by
          ext h
          simp only [mem_iUnion, mem_ofPred, mem_univ, iff_true]
          obtain ⟨N, hN⟩ := exists_nat_gt (-Zm h)
          exact ⟨N, by linarith⟩
        have hmono : Monotone fun n : ℕ ↦ { h | -(n : ℝ) < Zm h } :=
          fun m n hmn h (hh : -(m : ℝ) < Zm h) ↦
            lt_of_le_of_lt (neg_le_neg (Nat.cast_le.mpr hmn)) hh
        rw [← measure_univ (μ := P), ← hunion]
        exact tendsto_measure_iUnion_atTop hmono
      have hreal : Tendsto (fun n : ℕ ↦ tail (-(n : ℝ))) atTop (𝓝 1) := by
        simpa only [Function.comp_def, tail, ENNReal.toReal_one] using
          (ENNReal.continuousAt_toReal (by simp)).tendsto.comp htend
      have h1a : 0 < 1 - a := sub_pos.mpr ha_lt
      obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp hreal (1 - a) h1a).exists
      rw [Real.dist_eq, abs_sub_lt_iff] at hN
      refine ⟨-(N : ℝ), fun t ht ↦ ?_⟩
      by_contra hlt
      push Not at hlt
      have := (htail_anti hlt.le).trans ht
      linarith [hN.2]
    let wstar : ℝ := sInf S
    have hp1 : tail wstar ≤ a := by
      have hmono : Monotone fun n : ℕ ↦ { h | wstar + 1 / ((n : ℝ) + 1) < Zm h } :=
        fun m n hmn h (hh : wstar + 1 / ((m : ℝ) + 1) < Zm h) ↦ by
          have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity)
              (by linarith [show (m : ℝ) ≤ n from Nat.cast_le.mpr hmn])
          change wstar + 1 / ((n : ℝ) + 1) < Zm h
          linarith
      have hunion :
          (⋃ n : ℕ, { h | wstar + 1 / ((n : ℝ) + 1) < Zm h }) = { h | wstar < Zm h } := by
        ext h
        simp only [mem_iUnion, mem_ofPred]
        constructor
        · rintro ⟨n, hn⟩
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith
        · intro hw
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hw)
          exact ⟨n, by linarith⟩
      have htend : Tendsto (fun n : ℕ ↦ P { h | wstar + 1 / ((n : ℝ) + 1) < Zm h })
          atTop (𝓝 (P { h | wstar < Zm h })) := by
        rw [← hunion]
        exact tendsto_measure_iUnion_atTop hmono
      have hreal :
          Tendsto (fun n : ℕ ↦ tail (wstar + 1 / ((n : ℝ) + 1))) atTop (𝓝 (tail wstar)) :=
        (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp htend
      refine le_of_tendsto hreal (Eventually.of_forall fun n ↦ ?_)
      have hpos_eps : wstar < wstar + 1 / ((n : ℝ) + 1) :=
        lt_add_of_pos_right _ (by positivity)
      obtain ⟨t, htS, ht_lt⟩ := exists_lt_of_csInf_lt hS_ne hpos_eps
      exact (htail_anti ht_lt.le).trans htS
    have hp2 : a ≤ (P { h | wstar ≤ Zm h }).toReal := by
      have hanti : Antitone fun n : ℕ ↦ { h | wstar - 1 / ((n : ℝ) + 1) < Zm h } :=
        fun m n hmn h (hh : wstar - 1 / ((n : ℝ) + 1) < Zm h) ↦ by
          have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity)
              (by linarith [show (m : ℝ) ≤ n from Nat.cast_le.mpr hmn])
          change wstar - 1 / ((m : ℝ) + 1) < Zm h
          linarith
      have hinter :
          (⋂ n : ℕ, { h | wstar - 1 / ((n : ℝ) + 1) < Zm h }) = { h | wstar ≤ Zm h } := by
        ext h
        simp only [mem_iInter, mem_ofPred]
        constructor
        · intro hlt
          by_contra hw
          push Not at hw
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hw)
          linarith [hlt n]
        · intro hw n
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith
      have htend : Tendsto (fun n : ℕ ↦ P { h | wstar - 1 / ((n : ℝ) + 1) < Zm h })
          atTop (𝓝 (P { h | wstar ≤ Zm h })) := by
        rw [← hinter]
        exact tendsto_measure_iInter_atTop
          (fun n ↦ (measurableSet_lt measurable_const hZm_meas).nullMeasurableSet) hanti
          ⟨0, measure_ne_top _ _⟩
      have hreal : Tendsto (fun n : ℕ ↦ tail (wstar - 1 / ((n : ℝ) + 1)))
          atTop (𝓝 (P { h | wstar ≤ Zm h }).toReal) :=
        (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp htend
      refine ge_of_tendsto hreal (Eventually.of_forall fun n ↦ ?_)
      by_contra hlt
      push Not at hlt
      have hmem : wstar - 1 / ((n : ℝ) + 1) ∈ S := hlt.le
      have hle_inf := csInf_le hS_bdd hmem
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    let E₁ : Set α := { h | wstar < Zm h }
    let E₂ : Set α := { h | Zm h = wstar }
    have hE₁ : MeasurableSet E₁ := measurableSet_lt measurable_const hZm_meas
    have hE₂ : MeasurableSet E₂ := measurableSet_eq_fun hZm_meas measurable_const
    have hdisj : Disjoint E₁ E₂ :=
      Set.disjoint_left.mpr fun h (h1 : wstar < Zm h) (h2 : Zm h = wstar) ↦ by linarith
    have hunion : E₁ ∪ E₂ = { h | wstar ≤ Zm h } := by
      ext h
      simp only [E₁, E₂, mem_union, mem_ofPred]
      simpa only [eq_comm] using (le_iff_lt_or_eq (a := wstar) (b := Zm h)).symm
    have hmeas_sum : (P E₁).toReal + (P E₂).toReal = (P { h | wstar ≤ Zm h }).toReal := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ← measure_union hdisj hE₂, hunion]
    let θ : ℝ := if (P E₂).toReal = 0 then 0 else (a - (P E₁).toReal) / (P E₂).toReal
    have hθ0 : 0 ≤ θ := by
      dsimp [θ]
      split_ifs with h0
      · exact le_rfl
      · exact div_nonneg (sub_nonneg.mpr hp1) ENNReal.toReal_nonneg
    have hθ1 : θ ≤ 1 := by
      dsimp [θ]
      split_ifs with h0
      · exact zero_le_one
      · have hpos : 0 < (P E₂).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
        rw [div_le_one hpos]
        linarith
    let ζ : α → ℝ := fun h ↦
      if Zm h > wstar then a⁻¹ else if Zm h = wstar then θ * a⁻¹ else 0
    have hζ_meas : Measurable ζ :=
      Measurable.ite hE₁ measurable_const
        (Measurable.ite hE₂ measurable_const measurable_const)
    have hζ_int_val : ∫ h, ζ h ∂P = 1 := by
      have hζ_eq :
          ζ = fun h ↦ E₁.indicator (fun _ ↦ a⁻¹) h + E₂.indicator (fun _ ↦ θ * a⁻¹) h := by
        ext h
        dsimp [ζ]
        by_cases h1 : wstar < Zm h
        · have h1E : h ∈ E₁ := h1
          have h2E : h ∉ E₂ := Set.disjoint_left.mp hdisj h1E
          simp [h1, h1E, h2E]
        · have h1E : h ∉ E₁ := h1
          by_cases h2 : Zm h = wstar
          · have h2E : h ∈ E₂ := h2
            simp [h1E, h2, h2E]
          · have h2E : h ∉ E₂ := h2
            simp [h1, h1E, h2, h2E]
      rw [hζ_eq, integral_add ((integrable_const _).indicator hE₁)
        ((integrable_const _).indicator hE₂),
        integral_indicator_const _ hE₁, integral_indicator_const _ hE₂,
        Measure.real_def, Measure.real_def, smul_eq_mul, smul_eq_mul]
      by_cases hE20 : (P E₂).toReal = 0
      · have hp1_eq : (P E₁).toReal = a := by linarith
        rw [hE20, zero_mul, add_zero, hp1_eq, mul_inv_cancel₀ ha0.ne']
      · have hθ_mul : (P E₂).toReal * (θ * a⁻¹) = (a - (P E₁).toReal) * a⁻¹ := by
          dsimp [θ]
          simp only [hE20, ↓reduceIte]
          rw [← mul_assoc, mul_div_cancel₀ _ hE20]
        rw [hθ_mul]
        calc (P E₁).toReal * a⁻¹ + (a - (P E₁).toReal) * a⁻¹
            = a * a⁻¹ := by ring
          _ = 1 := mul_inv_cancel₀ ha0.ne'
    have hζ_mem : ζ ∈ cvarUncertaintySet P a := by
      refine ⟨hζ_meas, fun h ↦ ?_, hζ_int_val⟩
      dsimp [ζ]
      split_ifs
      · exact ⟨(inv_pos.mpr ha0).le, le_rfl⟩
      · exact ⟨mul_nonneg hθ0 (inv_pos.mpr ha0).le,
          mul_le_of_le_one_left (inv_pos.mpr ha0).le hθ1⟩
      · exact ⟨le_rfl, (inv_pos.mpr ha0).le⟩
    have hζ_int : Integrable ζ P :=
      (cvarEnvelope P ha0 ha1).integrable_mul_of_mem hζ_mem (integrable_const 1) |>.congr
        (Eventually.of_forall fun h ↦ by simp)
    have hζZm : Integrable (fun h ↦ ζ h * Zm h) P :=
      (cvarEnvelope P ha0 ha1).integrable_mul_of_mem hζ_mem hZm_int
    have hζ_sub : (fun h ↦ ζ h * (Zm h - wstar)) = fun h ↦ a⁻¹ * max (Zm h - wstar) 0 := by
      ext h
      dsimp [ζ]
      by_cases h1 : wstar < Zm h
      · simp [h1, max_eq_left (sub_pos.mpr h1).le]
      · by_cases h2 : Zm h = wstar
        · simp [h2]
        · have hlt : Zm h < wstar := lt_of_le_of_ne (not_lt.mp h1) h2
          simp [h1, h2, max_eq_right (sub_nonpos.mpr hlt.le)]
    have hint_eq : ∫ h, ζ h * Zm h ∂P = wstar + a⁻¹ * ∫ h, max (Zm h - wstar) 0 ∂P := by
      have hsplit : ∫ h, ζ h * (Zm h - wstar) ∂P = (∫ h, ζ h * Zm h ∂P) - wstar := by
        have heq : (fun h ↦ ζ h * (Zm h - wstar)) = fun h ↦ ζ h * Zm h - ζ h * wstar := by
          ext h; ring
        rw [heq, integral_sub hζZm (hζ_int.mul_const wstar), integral_mul_const,
          hζ_int_val, one_mul]
      have hint_sub : ∫ h, ζ h * (Zm h - wstar) ∂P = a⁻¹ * ∫ h, max (Zm h - wstar) 0 ∂P := by
        rw [hζ_sub, integral_const_mul]
      linarith
    have hZ_eq : ∫ h, ζ h * Z h ∂P = ∫ h, ζ h * Zm h ∂P :=
      integral_congr_ae (hZm_ae.mono fun h (hh : Z h = Zm h) ↦ by dsimp only; rw [hh])
    have hmax_eq : ∫ h, max (Z h - wstar) 0 ∂P = ∫ h, max (Zm h - wstar) 0 ∂P :=
      integral_congr_ae (hZm_ae.mono fun h (hh : Z h = Zm h) ↦ by dsimp only; rw [hh])
    have hcvar_le : cvarVariational P a Z ≤ ∫ h, ζ h * Z h ∂P := by
      rw [hZ_eq, hint_eq, ← hmax_eq, cvarVariational_def]
      refine csInf_le ⟨∫ h, Z h ∂P, ?_⟩ ⟨wstar, rfl⟩
      rintro _ ⟨w, rfl⟩
      have hpt : ∀ h, Z h ≤ w + a⁻¹ * max (Z h - w) 0 := fun h ↦ by
        rcases le_total (Z h) w with hle | hge
        · rw [max_eq_right (sub_nonpos.mpr hle), mul_zero, add_zero]
          exact hle
        · rw [max_eq_left (sub_nonneg.mpr hge)]
          have h1a : 1 ≤ a⁻¹ := by simpa using inv_anti₀ ha0 ha1
          nlinarith [sub_nonneg.mpr hge]
      have hpos : Integrable (fun h ↦ max (Z h - w) 0) P :=
        (hZ.sub (integrable_const w)).pos_part
      have hint : ∫ h, Z h ∂P ≤ ∫ h, (w + a⁻¹ * max (Z h - w) 0) ∂P :=
        integral_mono hZ ((integrable_const w).add (hpos.const_mul a⁻¹)) hpt
      have hint_rhs : ∫ h, (w + a⁻¹ * max (Z h - w) 0) ∂P =
          w + a⁻¹ * ∫ h, max (Z h - w) 0 ∂P := by
        rw [integral_add (integrable_const w) (hpos.const_mul a⁻¹),
          integral_const, probReal_univ, one_smul, integral_const_mul]
      linarith
    exact hcvar_le.trans ((cvarEnvelope P ha0 ha1).integral_mul_le_risk hZ hζ_mem)

/-- Exact Rockafellar–Uryasev equality for `cvarRisk`. -/
theorem cvarRisk_eval_eq_cvarVariational [IsProbabilityMeasure P] {a : ℝ} (ha0 : 0 < a)
    (ha1 : a ≤ 1) {Z : α → ℝ} (hZ : Integrable Z P) :
    (cvarRisk P ha0 ha1).eval Z = cvarVariational P a Z := by
  rw [cvarRisk, RiskEnvelopeMeasure.toConvexLscPosHomRisk_eval _ hZ]
  exact cvarEnvelope_risk_eq_cvarVariational P ha0 ha1 hZ

/-- Bridge to `PaperLib.Probability.Decision.RiskMeasure`: for $a \in (0, 1)$,
`cvarVariational P a Z` agrees with `ProbabilityTheory.rvExpectedShortfall P (1 - a) Z`. -/
theorem cvarVariational_eq_rvExpectedShortfall [IsProbabilityMeasure P] {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) {Z : α → ℝ} (hZ : Integrable Z P) :
    cvarVariational P a Z = ProbabilityTheory.rvExpectedShortfall P (1 - a) Z := by
  have hβ : (1 - a) ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ha1, sub_lt_self 1 ha0⟩
  have hProb : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr ‹_›
  have hid : Integrable id (P.map Z) :=
    (integrable_map_measure aestronglyMeasurable_id hZ.aemeasurable).mpr hZ
  have hleast := ProbabilityTheory.isLeast_range_rockafellarUryasevObj hid hβ
  have hrange : Set.range (ProbabilityTheory.rockafellarUryasevObj (P.map Z) (1 - a)) =
      Set.range (fun w : ℝ ↦ w + a⁻¹ * ∫ h, max (Z h - w) 0 ∂P) := by
    ext v
    simp only [Set.mem_range]
    refine exists_congr fun w ↦ ?_
    rw [ProbabilityTheory.rockafellarUryasevObj_apply, sub_sub_cancel,
      integral_map hZ.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  rw [cvarVariational_def, ← hrange, ProbabilityTheory.rvExpectedShortfall_apply]
  exact hleast.csInf_eq

/-- Bridge to `PaperLib.Probability.Decision.RiskMeasure`: `(cvarRisk P ha0 ha1.le).eval Z`
equals `ProbabilityTheory.rvExpectedShortfall P (1 - a) Z` for $a \in (0, 1)$. -/
theorem cvarRisk_eval_eq_rvExpectedShortfall [IsProbabilityMeasure P] {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) {Z : α → ℝ} (hZ : Integrable Z P) :
    (cvarRisk P ha0 ha1.le).eval Z = ProbabilityTheory.rvExpectedShortfall P (1 - a) Z :=
  (cvarRisk_eval_eq_cvarVariational P ha0 ha1.le hZ).trans
    (cvarVariational_eq_rvExpectedShortfall P ha0 ha1 hZ)

/-- Bridge to `PaperLib.Probability.Decision.RiskMeasure`: `(cvarRisk P ha0 ha1.le).toFun`
equals `ProbabilityTheory.l1ExpectedShortfall P (1 - a)` on $L^1(\mathrm{P})$. -/
theorem cvarRisk_toFun_eq_l1ExpectedShortfall [IsProbabilityMeasure P] {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (Z : Lp ℝ 1 P) :
    (cvarRisk P ha0 ha1.le).toFun Z = ProbabilityTheory.l1ExpectedShortfall P (1 - a) Z := by
  rw [← (cvarRisk P ha0 ha1.le).eval_coeFn Z,
    cvarRisk_eval_eq_rvExpectedShortfall P ha0 ha1 (L1.integrable_coeFn Z),
    ProbabilityTheory.l1ExpectedShortfall_apply]

/-- `cvarRisk` is a coherent risk measure on $L^1(\mathrm{P})$ in the sense of
`PaperLib.Probability.Decision.RiskMeasure`. -/
theorem isCoherentRiskMeasure_cvarRisk [IsProbabilityMeasure P] {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) :
    ProbabilityTheory.IsCoherentRiskMeasure (Lp.const 1 P (1 : ℝ))
      (cvarRisk P ha0 ha1.le).toFun := by
  have hβ : (1 - a) ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ha1, sub_lt_self 1 ha0⟩
  have hcoh := ProbabilityTheory.isCoherentRiskMeasure_l1ExpectedShortfall (P := P) hβ
  have heq : (cvarRisk P ha0 ha1.le).toFun = ProbabilityTheory.l1ExpectedShortfall P (1 - a) :=
    funext (cvarRisk_toFun_eq_l1ExpectedShortfall P ha0 ha1)
  rwa [heq]

/-- **Mean-Absolute Deviation (MAD)** uncertainty set at weight $c \ge 0$:
$\mathbb{A}^{\mathrm{MAD}}_c = \{ \zeta \mid \text{Measurable }\zeta,\; \exists \theta :
\alpha \to [-1, 1]\text{ measurable},\; \zeta(h) = 1 + c(\theta(h) - \mathbb{E}[\theta]) \}$
(`article.tex:146`). -/
def madUncertaintySet (c : ℝ) : Set (α → ℝ) :=
  { ζ | Measurable ζ ∧ ∃ θ : α → ℝ, Measurable θ ∧ (∀ h, |θ h| ≤ 1) ∧
      ∀ h, ζ h = 1 + c * (θ h - ∫ h', θ h' ∂P) }

/-- **Mean-Absolute Deviation (`madEnvelope`)** at weight $c \ge 0$ realized as a
`RiskEnvelopeMeasure` with bound $1 + 2 c > 0$. -/
noncomputable def madEnvelope [IsProbabilityMeasure P] {c : ℝ} (hc : 0 ≤ c) :
    RiskEnvelopeMeasure P where
  bound := 1 + 2 * c
  bound_pos := by linarith
  envelope := madUncertaintySet P c
  envelope_nonempty := ⟨fun _ ↦ 1, measurable_const, fun _ ↦ 0, measurable_const,
    fun _ ↦ by norm_num, fun _ ↦ by simp⟩
  measurable_of_mem := fun {_} hζ ↦ hζ.1
  ae_abs_le_of_mem := fun {_} hζ ↦ Eventually.of_forall fun h ↦ by
    rcases hζ with ⟨_, θ, hθm, hθb, hζeq⟩
    have hθ_int : Integrable θ P :=
      Integrable.of_bound hθm.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact hθb x)
    have hmean : |∫ h', θ h' ∂P| ≤ 1 := by
      calc |∫ h', θ h' ∂P|
          ≤ ∫ h', |θ h'| ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ _, (1 : ℝ) ∂P := integral_mono hθ_int.abs (integrable_const 1) hθb
        _ = 1 := by simp
    rw [hζeq h]
    calc |1 + c * (θ h - ∫ h', θ h' ∂P)|
        ≤ |1| + |c * (θ h - ∫ h', θ h' ∂P)| := abs_add_le _ _
      _ = 1 + c * |θ h - ∫ h', θ h' ∂P| := by rw [abs_one, abs_mul, abs_of_nonneg hc]
      _ ≤ 1 + c * (|θ h| + |∫ h', θ h' ∂P|) := by gcongr; exact abs_sub _ _
      _ ≤ 1 + c * (1 + 1) := by gcongr; exact hθb h
      _ = 1 + 2 * c := by ring

/-- **Mean-Absolute Deviation (`madRisk`)** at weight $c \ge 0$ packaged as a
`ConvexLscPosHomRisk P` (`article.tex:146`). -/
noncomputable def madRisk [IsProbabilityMeasure P] {c : ℝ} (hc : 0 ≤ c) :
    ConvexLscPosHomRisk P :=
  (madEnvelope P hc).toConvexLscPosHomRisk

/-- **Exact Formula for Mean-Absolute Deviation (`madEnvelope.risk`)**:
for any $c \ge 0$ and any integrable $Z \in \mathcal{L}_1(\mathrm{P}, \mathbb{R})$,
$(\mathrm{madEnvelope}\,P\,hc).\mathrm{risk}\,Z =
  \mathbb{E}[Z] + c\,\mathbb{E}[|Z - \mathbb{E}[Z]|]$. -/
theorem madEnvelope_risk_eq [IsProbabilityMeasure P] {c : ℝ} (hc : 0 ≤ c)
    {Z : α → ℝ} (hZ : Integrable Z P) :
    (madEnvelope P hc).risk Z =
      (∫ h, Z h ∂P) + c * ∫ h, |Z h - ∫ h', Z h' ∂P| ∂P := by
  let μZ : ℝ := ∫ h', Z h' ∂P
  have hdev_int : Integrable (fun h ↦ Z h - μZ) P := hZ.sub (integrable_const μZ)
  have hidentity : ∀ ⦃θ : α → ℝ⦄, Measurable θ → (∀ h, |θ h| ≤ 1) →
      ∫ h, (1 + c * (θ h - ∫ h', θ h' ∂P)) * Z h ∂P =
        μZ + c * ∫ h, θ h * (Z h - μZ) ∂P := by
    intro θ hθm hθb
    let mθ : ℝ := ∫ h', θ h' ∂P
    have hθ_int : Integrable θ P :=
      Integrable.of_bound hθm.aestronglyMeasurable 1 (Eventually.of_forall fun h ↦ by
        rw [Real.norm_eq_abs]; exact hθb h)
    have hθZ : Integrable (fun h ↦ θ h * Z h) P := by
      refine Integrable.mono' hZ.norm (hθm.aestronglyMeasurable.mul hZ.aestronglyMeasurable)
        (Eventually.of_forall fun h ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hθb h)
    have hsub1 : Integrable (fun h ↦ θ h * Z h - mθ * Z h) P :=
      (hθZ.sub (hZ.const_mul mθ)).congr (Eventually.of_forall fun _ ↦ rfl)
    have hsub2 : Integrable (fun h ↦ θ h * Z h - θ h * μZ) P :=
      (hθZ.sub (hθ_int.mul_const μZ)).congr (Eventually.of_forall fun _ ↦ rfl)
    have hconst1 : Integrable (fun h ↦ mθ * Z h) P := hZ.const_mul mθ
    have hconst2 : Integrable (fun h ↦ θ h * μZ) P := hθ_int.mul_const μZ
    have heq1 : (fun h ↦ (1 + c * (θ h - mθ)) * Z h) =
        fun h ↦ Z h + c * (θ h * Z h - mθ * Z h) := by ext h; ring
    have heq2 : (fun h ↦ θ h * (Z h - μZ)) = fun h ↦ θ h * Z h - θ h * μZ := by ext h; ring
    rw [heq1, heq2, integral_add hZ (hsub1.const_mul c), integral_const_mul,
      integral_sub hθZ hconst1, integral_const_mul,
      integral_sub hθZ hconst2, integral_mul_const]
  apply le_antisymm
  · rw [RiskEnvelopeMeasure.risk_def]
    obtain ⟨ζ₀, hζ₀⟩ := (madEnvelope P hc).envelope_nonempty
    refine csSup_le ⟨∫ h, ζ₀ h * Z h ∂P, ζ₀, hζ₀, rfl⟩ ?_
    rintro _ ⟨ζ, hζ, rfl⟩
    rcases hζ with ⟨_, θ, hθm, hθb, hζeq⟩
    have hζ_congr : (fun h ↦ ζ h * Z h) = fun h ↦ (1 + c * (θ h - ∫ h', θ h' ∂P)) * Z h := by
      ext h; rw [hζeq h]
    change ∫ h, ζ h * Z h ∂P ≤ μZ + c * ∫ h, |Z h - μZ| ∂P
    rw [hζ_congr, hidentity hθm hθb]
    have hθ_int : Integrable θ P :=
      Integrable.of_bound hθm.aestronglyMeasurable 1 (Eventually.of_forall fun h ↦ by
        rw [Real.norm_eq_abs]; exact hθb h)
    have hθZ : Integrable (fun h ↦ θ h * Z h) P := by
      refine Integrable.mono' hZ.norm (hθm.aestronglyMeasurable.mul hZ.aestronglyMeasurable)
        (Eventually.of_forall fun h ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hθb h)
    have hθdev_int : Integrable (fun h ↦ θ h * (Z h - μZ)) P :=
      (hθZ.sub (hθ_int.mul_const μZ)).congr
        (Eventually.of_forall fun h ↦ by dsimp only [Pi.sub_apply]; ring)
    have hint_le : ∫ h, θ h * (Z h - μZ) ∂P ≤ ∫ h, |Z h - μZ| ∂P := by
      refine integral_mono hθdev_int hdev_int.abs fun h ↦ ?_
      calc θ h * (Z h - μZ) ≤ |θ h * (Z h - μZ)| := le_abs_self _
        _ = |θ h| * |Z h - μZ| := abs_mul _ _
        _ ≤ 1 * |Z h - μZ| := mul_le_mul_of_nonneg_right (hθb h) (abs_nonneg _)
        _ = |Z h - μZ| := one_mul _
    gcongr
  · let Zm : α → ℝ := hZ.aemeasurable.mk Z
    have hZm_meas : Measurable Zm := hZ.aemeasurable.measurable_mk
    have hZm_ae : Z =ᵐ[P] Zm := hZ.aemeasurable.ae_eq_mk
    let θstar : α → ℝ := fun h ↦ if 0 ≤ Zm h - μZ then 1 else -1
    have hθstar_m : Measurable θstar :=
      Measurable.ite (measurableSet_le measurable_const (hZm_meas.sub measurable_const))
        measurable_const measurable_const
    have hθstar_b : ∀ h, |θstar h| ≤ 1 := fun h ↦ by
      dsimp [θstar]; split_ifs <;> norm_num
    let ζstar : α → ℝ := fun h ↦ 1 + c * (θstar h - ∫ h', θstar h' ∂P)
    have hζstar_m : Measurable ζstar :=
      measurable_const.add (measurable_const.mul (hθstar_m.sub measurable_const))
    have hζstar_mem : ζstar ∈ (madEnvelope P hc).envelope :=
      ⟨hζstar_m, θstar, hθstar_m, hθstar_b, fun _ ↦ rfl⟩
    have hpt_ae : (fun h ↦ θstar h * (Z h - μZ)) =ᵐ[P] fun h ↦ |Z h - μZ| := by
      filter_upwards [hZm_ae] with h hh
      dsimp [θstar]
      rw [← hh]
      split_ifs with hge
      · rw [one_mul, abs_of_nonneg hge]
      · rw [neg_one_mul, abs_of_neg (not_le.mp hge)]
    have hval : ∫ h, ζstar h * Z h ∂P = μZ + c * ∫ h, |Z h - μZ| ∂P := by
      dsimp [ζstar]
      rw [hidentity hθstar_m hθstar_b, integral_congr_ae hpt_ae]
    simpa [hval] using (madEnvelope P hc).integral_mul_le_risk hZ hζstar_mem

/-- Exact formula for `madRisk`. -/
theorem madRisk_eval_eq [IsProbabilityMeasure P] {c : ℝ} (hc : 0 ≤ c)
    {Z : α → ℝ} (hZ : Integrable Z P) :
    (madRisk P hc).eval Z =
      (∫ h, Z h ∂P) + c * ∫ h, |Z h - ∫ h', Z h' ∂P| ∂P := by
  rw [madRisk, RiskEnvelopeMeasure.toConvexLscPosHomRisk_eval _ hZ]
  exact madEnvelope_risk_eq P hc hZ

end CanonicalRiskMeasures

end Papers.arxiv_2312_01110
