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

public import Papers.arxiv_2312_01110.RiskNeutralLearning

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Counterexamples to Unrestricted Theorems 1 and 3 Without $L^1$-Precompact Envelopes

This module formalizes the sharpness counterexamples documented in `README.md#formalization-notes`
for the literal
statements of Theorem 1 (`\label{thm:Main}`, `article.tex:235–240`) and Theorem 3
(`\label{thm: final result}`, `article.tex:376–382`) of Dionysis Kalogerias and Spyridon
Pougkakiotis, *"Strong Duality Relations in Nonconvex Risk-Constrained Learning"*
(`arXiv:2312.01110v1`):

- On the atomless unit-interval probability space $(\mathbb{R}^1, \mathrm{P}_{[0,1]})$, we take
  the coherent Conditional Value-at-Risk measure $\rho = \mathrm{CVaR}_{1/2}$ (`cvarHalfRisk`),
  whose dual risk envelope (`cvarHalfEnvelope`)
  $$\mathbb{A}_{\mathrm{CVaR}_{1/2}} = \left\{ \zeta \in \mathcal{L}_\infty(\mathrm{P}_{[0,1]})
    \;\middle|\; 0 \le \zeta \le 2,\; \int \zeta\,d\mathrm{P}_{[0,1]} = 1 \right\}$$
  is weak*-compact in $L^\infty$ but **not** $L^1(\mathrm{P}_{[0,1]})$-precompact
  (`cvarHalfRisk_not_hasL1PrecompactDualEnvelope`), and the decomposable binary policy set
  $$\mathcal{F}_{\mathrm{bin}} = \left\{ f : \mathbb{R}^1 \to \mathbb{R}^1 \text{ measurable}
    \;\middle|\; \forall x,\; f(x)_0 \in \{0, 1\} \right\}.$$
- For any policy $f = \mathbf{1}_E \in \mathcal{F}_{\mathrm{bin}}$, either
  $\mathrm{P}_{[0,1]}(E) \ge 1/2$ or $\mathrm{P}_{[0,1]}(E^c) \ge 1/2$, which yields the dichotomy
  $\mathrm{CVaR}_{1/2}(f) = 1$ or $\mathrm{CVaR}_{1/2}(1 - f) = 1$
  (`cvarHalfRisk_binaryPolicy_dichotomy`).
- Consequently, for the risk-constrained learning problem `counterexampleRCL` with nonnegative
  losses $\ell_0(z, y) = \max(z_0, 0)$ and $\ell_1(z, y) = \max(1 - z_0, 0)$ (`article.tex:272`),
  threshold $c_1 = 1/2$, and outer risk measures $\rho_0 = \rho_1 = \mathrm{CVaR}_{1/2}$:
  1. All hypotheses of Theorem 3 (`Assumption2`, `Assumption3`, and `SlaterRCL`) hold, yet
     $\mathsf{P}^*_{\mathrm{RCL}} = 1 > 1/2 = \mathsf{D}^*_{\mathrm{RCL}}$
     (`counterexample_thm3_unrepaired`);
  2. The embedded functional program `counterexampleRCL.toRCP` satisfies `Assumption1` with
     $\mathsf{P}^*_{\mathrm{toRCP}} = -1$ and admits no zero-gap nonnegative dual multipliers
     (`counterexample_thm1_unrepaired`);
  3. Combining `counterexample_thm3_unrepaired` with `thm_final_result_repaired` proves that
     $\mathrm{CVaR}_{1/2}$ fails `HasL1PrecompactDualEnvelope`
     (`cvarHalfRisk_not_hasL1PrecompactDualEnvelope`).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2312_01110

section CVaRHalfBinaryPolicies

/-- Coherent Conditional Value-at-Risk $\mathrm{CVaR}_{1/2}$ at level $a = 1/2$ on the
atomless probability space $(\mathbb{R}^1, \mathrm{P}_{[0,1]})$ (`article.tex:146, 312–314`). -/
noncomputable def cvarHalfRisk : ConvexLscPosHomRisk unitCubeProbMeasure :=
  cvarRisk unitCubeProbMeasure (a := 1 / 2) (by norm_num) (by norm_num)

theorem cvarHalfRisk_def :
    cvarHalfRisk = cvarRisk unitCubeProbMeasure (a := 1 / 2) (by norm_num) (by norm_num) := by
  rfl

/-- Dual risk envelope for $\mathrm{CVaR}_{1/2}$ on $(\mathbb{R}^1, \mathrm{P}_{[0,1]})$. -/
noncomputable def cvarHalfEnvelope : RiskEnvelopeMeasure unitCubeProbMeasure :=
  cvarEnvelope unitCubeProbMeasure (a := 1 / 2) (by norm_num) (by norm_num)

theorem cvarHalfEnvelope_def :
    cvarHalfEnvelope =
      cvarEnvelope unitCubeProbMeasure (a := 1 / 2) (by norm_num) (by norm_num) := by rfl

@[simp]
theorem cvarHalfEnvelope_envelope :
    cvarHalfEnvelope.envelope = cvarUncertaintySet unitCubeProbMeasure (1 / 2) := by
  rw [cvarHalfEnvelope_def, cvarEnvelope_envelope]

/-- Equality between `cvarHalfRisk.eval` and `cvarHalfEnvelope.risk` on integrable functions,
via the Rockafellar–Uryasev variational formula. -/
theorem cvarHalfRisk_eval_eq_risk {Z : (Fin 1 → ℝ) → ℝ}
    (hZ : Integrable Z unitCubeProbMeasure) :
    cvarHalfRisk.eval Z = cvarHalfEnvelope.risk Z := by
  rw [cvarHalfRisk_def, cvarHalfEnvelope_def,
    cvarRisk_eval_eq_cvarVariational unitCubeProbMeasure (by norm_num) (by norm_num) hZ,
    cvarEnvelope_risk_eq_cvarVariational unitCubeProbMeasure (by norm_num) (by norm_num) hZ]

/-- Decomposable binary policy set
$\mathcal{F}_{\mathrm{bin}} = \{ f : \mathbb{R}^1 \to \mathbb{R}^1 \mid
  \text{Measurable } f \wedge \forall x,\; f(x)_0 = 0 \vee f(x)_0 = 1 \}$. -/
def binaryPolicySet : Set ((Fin 1 → ℝ) → (Fin 1 → ℝ)) :=
  { f : (Fin 1 → ℝ) → (Fin 1 → ℝ) | Measurable f ∧ ∀ x, f x 0 = 0 ∨ f x 0 = 1 }

theorem binaryPolicySet_def :
    binaryPolicySet =
      { f : (Fin 1 → ℝ) → (Fin 1 → ℝ) | Measurable f ∧ ∀ x, f x 0 = 0 ∨ f x 0 = 1 } := by
  rfl

@[simp]
theorem mem_binaryPolicySet_iff {f : (Fin 1 → ℝ) → (Fin 1 → ℝ)} :
    f ∈ binaryPolicySet ↔ Measurable f ∧ ∀ x, f x 0 = 0 ∨ f x 0 = 1 := by rfl

/-- Constant zero policy $f_0(x) = 0$. -/
def zeroBinPolicy : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ ↦ 0

@[simp]
theorem zeroBinPolicy_apply (x : Fin 1 → ℝ) : zeroBinPolicy x = 0 := by rfl

/-- Constant one policy $f_1(x) = 1$. -/
def oneBinPolicy : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ ↦ 1

@[simp]
theorem oneBinPolicy_apply (x : Fin 1 → ℝ) (i : Fin 1) : oneBinPolicy x i = 1 := by rfl

theorem zeroBinPolicy_mem_binaryPolicySet : zeroBinPolicy ∈ binaryPolicySet :=
  mem_binaryPolicySet_iff.mpr ⟨measurable_const, fun _ ↦ Or.inl rfl⟩

theorem oneBinPolicy_mem_binaryPolicySet : oneBinPolicy ∈ binaryPolicySet :=
  mem_binaryPolicySet_iff.mpr ⟨measurable_const, fun _ ↦ Or.inr rfl⟩

theorem isDecomposablePolicySet_binaryPolicySet : IsDecomposablePolicySet binaryPolicySet := by
  rw [isDecomposablePolicySet_iff]
  intro f₁ hf₁ f₂ hf₂ E hE
  obtain ⟨hm₁, hv₁⟩ := mem_binaryPolicySet_iff.mp hf₁
  obtain ⟨hm₂, hv₂⟩ := mem_binaryPolicySet_iff.mp hf₂
  refine mem_binaryPolicySet_iff.mpr ⟨Measurable.switchPolicy hE hm₁ hm₂, fun x ↦ ?_⟩
  by_cases hx : x ∈ E
  · rw [switchPolicy_of_mem _ _ hx]; exact hv₁ x
  · rw [switchPolicy_of_notMem _ _ hx]; exact hv₂ x

theorem integrable_binaryPolicy {f : (Fin 1 → ℝ) → (Fin 1 → ℝ)} (hf : f ∈ binaryPolicySet) :
    Integrable (fun x : Fin 1 → ℝ ↦ f x 0) unitCubeProbMeasure := by
  obtain ⟨hmf, hvf⟩ := mem_binaryPolicySet_iff.mp hf
  have hm : Measurable (fun x : Fin 1 → ℝ ↦ f x 0) := (measurable_pi_apply 0).comp hmf
  refine Integrable.mono' (integrable_const (1 : ℝ)) hm.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  rcases hvf x with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num

theorem integrable_one_sub_binaryPolicy {f : (Fin 1 → ℝ) → (Fin 1 → ℝ)}
    (hf : f ∈ binaryPolicySet) :
    Integrable (fun x : Fin 1 → ℝ ↦ 1 - f x 0) unitCubeProbMeasure := by
  obtain ⟨hmf, hvf⟩ := mem_binaryPolicySet_iff.mp hf
  have hm : Measurable (fun x : Fin 1 → ℝ ↦ 1 - f x 0) :=
    measurable_const.sub ((measurable_pi_apply 0).comp hmf)
  refine Integrable.mono' (integrable_const (1 : ℝ)) hm.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  rcases hvf x with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num

/-- $\mathrm{CVaR}_{1/2}(0) = 0$. -/
theorem cvarHalfRisk_eval_zero : cvarHalfRisk.eval (fun _ ↦ 0) = 0 :=
  cvarHalfRisk.eval_zero

/-- $\mathrm{CVaR}_{1/2}(1) = 1$. -/
theorem cvarHalfRisk_eval_one : cvarHalfRisk.eval (fun _ ↦ 1) = 1 := by
  rw [cvarHalfRisk_eval_eq_risk (integrable_const 1), RiskEnvelopeMeasure.risk_def]
  have h1_mem : (fun _ : Fin 1 → ℝ ↦ (1 : ℝ)) ∈ cvarHalfEnvelope.envelope := by
    rw [cvarHalfEnvelope_envelope]
    exact one_mem_cvarUncertaintySet unitCubeProbMeasure (a := 1 / 2) (by norm_num) (by norm_num)
  apply le_antisymm
  · refine csSup_le ⟨_, (fun _ ↦ 1), h1_mem, rfl⟩ ?_
    rintro _ ⟨ζ, hζ, rfl⟩
    rw [cvarHalfEnvelope_envelope, mem_cvarUncertaintySet_iff] at hζ
    simp [hζ.2.2]
  · refine le_csSup (cvarHalfEnvelope.bddAbove_pairing_image (integrable_const 1)) ?_
    exact ⟨fun _ ↦ 1, h1_mem, by simp⟩

/-- For any integrable function $Z : \mathbb{R}^1 \to \mathbb{R}$ with $0 \le Z(x)$ everywhere,
$0 \le \mathrm{CVaR}_{1/2}(Z)$. -/
theorem cvarHalfRisk_eval_nonneg {Z : (Fin 1 → ℝ) → ℝ}
    (hZ_int : Integrable Z unitCubeProbMeasure) (hZ_nonneg : ∀ x, 0 ≤ Z x) :
    0 ≤ cvarHalfRisk.eval Z := by
  rw [cvarHalfRisk_eval_eq_risk hZ_int]
  have h1_mem : (fun _ : Fin 1 → ℝ ↦ (1 : ℝ)) ∈ cvarHalfEnvelope.envelope := by
    rw [cvarHalfEnvelope_envelope]
    exact one_mem_cvarUncertaintySet unitCubeProbMeasure (a := 1 / 2) (by norm_num) (by norm_num)
  have hle := cvarHalfEnvelope.integral_mul_le_risk hZ_int h1_mem
  have hint_nonneg : 0 ≤ ∫ x, (1 : ℝ) * Z x ∂unitCubeProbMeasure :=
    integral_nonneg fun x ↦ mul_nonneg zero_le_one (hZ_nonneg x)
  linarith

/-- For any measurable set $E \subseteq \mathbb{R}^1$ with
$1/2 \le (\mathrm{P}_{[0,1]}(E)).\mathrm{toReal}$, the indicator function
$\mathbf{1}_E = E.\mathrm{indicator}\,(\mathrm{fun}\,_ \mapsto (1 : \mathbb{R}))$ satisfies
$\mathrm{CVaR}_{1/2}(\mathbf{1}_E) = 1$. -/
theorem cvarHalfRisk_eval_indicator_eq_one {E : Set (Fin 1 → ℝ)}
    (hE : MeasurableSet E) (hPE : (1 / 2 : ℝ) ≤ (unitCubeProbMeasure E).toReal) :
    cvarHalfRisk.eval (E.indicator (fun _ ↦ (1 : ℝ))) = 1 := by
  have hInd_int : Integrable (E.indicator (fun _ ↦ (1 : ℝ))) unitCubeProbMeasure :=
    (integrable_const (1 : ℝ)).indicator hE
  rw [cvarHalfRisk_eval_eq_risk hInd_int]
  have hPE_pos : 0 < (unitCubeProbMeasure E).toReal := by linarith
  let w : ℝ := ((unitCubeProbMeasure E).toReal)⁻¹
  have hw_nonneg : 0 ≤ w := inv_nonneg.mpr hPE_pos.le
  have hw_le_two : w ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hPE
  let ζE : (Fin 1 → ℝ) → ℝ := E.indicator (fun _ ↦ w)
  have hζE_mem : ζE ∈ cvarHalfEnvelope.envelope := by
    rw [cvarHalfEnvelope_envelope, mem_cvarUncertaintySet_iff]
    refine ⟨measurable_const.indicator hE, fun x ↦ ?_, ?_⟩
    · dsimp [ζE]
      by_cases hx : x ∈ E
      · rw [indicator_of_mem hx]; exact ⟨hw_nonneg, hw_le_two⟩
      · rw [indicator_of_notMem hx]; exact ⟨le_rfl, by norm_num⟩
    · dsimp [ζE]
      rw [integral_indicator_const _ hE, Measure.real_def, smul_eq_mul,
        mul_inv_cancel₀ hPE_pos.ne']
  apply le_antisymm
  · rw [RiskEnvelopeMeasure.risk_def]
    refine csSup_le ⟨_, ζE, hζE_mem, rfl⟩ ?_
    rintro _ ⟨ζ, hζ, rfl⟩
    have hζ_mem := hζ
    rw [cvarHalfEnvelope_envelope, mem_cvarUncertaintySet_iff] at hζ_mem
    rcases hζ_mem with ⟨_, hζ_bounds, hζ_int_eq⟩
    have hζ_int : Integrable ζ unitCubeProbMeasure := by
      simpa using cvarHalfEnvelope.integrable_mul_of_mem hζ (integrable_const (1 : ℝ))
    have hle : ∫ x, ζ x * E.indicator (fun _ ↦ (1 : ℝ)) x ∂unitCubeProbMeasure ≤
        ∫ x, ζ x ∂unitCubeProbMeasure := by
      refine integral_mono (cvarHalfEnvelope.integrable_mul_of_mem hζ hInd_int) hζ_int fun x ↦ ?_
      by_cases hxE : x ∈ E
      · rw [indicator_of_mem hxE, mul_one]
      · rw [indicator_of_notMem hxE, mul_zero]; exact (hζ_bounds x).1
    linarith
  · have hle := cvarHalfEnvelope.integral_mul_le_risk hInd_int hζE_mem
    have hprod : (fun x ↦ ζE x * E.indicator (fun _ ↦ (1 : ℝ)) x) = ζE := by
      ext x; dsimp [ζE]
      by_cases hx : x ∈ E
      · rw [indicator_of_mem hx, indicator_of_mem hx, mul_one]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
    rw [hprod] at hle
    have hζE_int_eq : ∫ x, ζE x ∂unitCubeProbMeasure = 1 := by
      dsimp [ζE]
      rw [integral_indicator_const _ hE, Measure.real_def, smul_eq_mul,
        mul_inv_cancel₀ hPE_pos.ne']
    linarith

/-- **Dichotomy for Binary Policies under $\mathrm{CVaR}_{1/2}$**:
for every binary policy $f \in \mathcal{F}_{\mathrm{bin}}$, either
$\mathrm{CVaR}_{1/2}(x \mapsto f(x)_0) = 1$ or $\mathrm{CVaR}_{1/2}(x \mapsto 1 - f(x)_0) = 1$. -/
theorem cvarHalfRisk_binaryPolicy_dichotomy {f : (Fin 1 → ℝ) → (Fin 1 → ℝ)}
    (hf : f ∈ binaryPolicySet) :
    cvarHalfRisk.eval (fun x ↦ f x 0) = 1 ∨
      cvarHalfRisk.eval (fun x ↦ 1 - f x 0) = 1 := by
  obtain ⟨hmf, hvf⟩ := mem_binaryPolicySet_iff.mp hf
  let E : Set (Fin 1 → ℝ) := {x | f x 0 = 1}
  have hEm : MeasurableSet E :=
    measurableSet_eq_fun ((measurable_pi_apply 0).comp hmf) measurable_const
  have hf_eq : (fun x ↦ f x 0) = E.indicator (fun _ ↦ (1 : ℝ)) := by
    ext x
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx]; exact hx
    · rw [indicator_of_notMem hx]
      rcases hvf x with h0 | h1
      · exact h0
      · exact (hx h1).elim
  have h1f_eq : (fun x ↦ 1 - f x 0) = Eᶜ.indicator (fun _ ↦ (1 : ℝ)) := by
    ext x
    by_cases hx : x ∈ E
    · have hnot : x ∉ Eᶜ := not_not_intro hx
      rw [indicator_of_notMem hnot]
      have hx1 : f x 0 = 1 := hx
      linarith
    · have hmem : x ∈ Eᶜ := hx
      rw [indicator_of_mem hmem]
      rcases hvf x with h0 | h1
      · linarith
      · exact (hx h1).elim
  have hsum : (unitCubeProbMeasure E).toReal + (unitCubeProbMeasure Eᶜ).toReal = 1 := by
    have hadd := measure_add_measure_compl (μ := unitCubeProbMeasure) hEm
    have h1 : (unitCubeProbMeasure E + unitCubeProbMeasure Eᶜ).toReal =
        (unitCubeProbMeasure univ).toReal := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), measure_univ,
      ENNReal.toReal_one] at h1
    exact h1
  by_cases hPE : (1 / 2 : ℝ) ≤ (unitCubeProbMeasure E).toReal
  · left; rw [hf_eq]; exact cvarHalfRisk_eval_indicator_eq_one hEm hPE
  · right; rw [h1f_eq]
    have hPEc : (1 / 2 : ℝ) ≤ (unitCubeProbMeasure Eᶜ).toReal := by linarith
    exact cvarHalfRisk_eval_indicator_eq_one hEm.compl hPEc

end CVaRHalfBinaryPolicies

section CounterexampleToUnrestrictedTheorems1And3

private theorem isProb_unitCubeProbMeasure_map_id :
    IsProbabilityMeasure (unitCubeProbMeasure.map id) := by
  rw [Measure.map_id]
  infer_instance

private theorem transport_cvarRisk_eval {α : Type*} [MeasurableSpace α]
    {P₁ P₂ : Measure α} (h : P₁ = P₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (Z : α → ℝ) :
    (cvarRisk P₁ ha0 ha1).eval Z = (cvarRisk P₂ ha0 ha1).eval Z := by
  subst h; rfl

private theorem transport_cvarRisk_hasL1Precompact {α : Type*} [MeasurableSpace α]
    {P₁ P₂ : Measure α} (h : P₁ = P₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    (cvarRisk P₁ ha0 ha1).HasL1PrecompactDualEnvelope ↔
      (cvarRisk P₂ ha0 ha1).HasL1PrecompactDualEnvelope := by
  subst h; rfl

private theorem transport_env_risk {α : Type*} [MeasurableSpace α]
    {P₁ P₂ : Measure α} (h : P₁ = P₂) (env : RiskEnvelopeMeasure P₁) (Z : α → ℝ) :
    (h ▸ env).risk Z = env.risk Z := by
  subst h; rfl

private theorem transport_env_envelope {α : Type*} [MeasurableSpace α]
    {P₁ P₂ : Measure α} (h : P₁ = P₂) (env : RiskEnvelopeMeasure P₁) :
    (h ▸ env).envelope = env.envelope := by
  subst h; rfl

/-- **Counterexample Learning Instance `counterexampleRCL` (`README.md#formalization-notes`)**:
risk-constrained learning problem `(RCL)` on $(\mathbb{R}^1, \mathrm{P}_{[0,1]})$ with outer risk
measures $\rho_0 = \rho_1 = \mathrm{CVaR}_{1/2}$, inner conditional expectations, decomposable
binary policy space $\mathcal{F}_{\mathrm{bin}}$, nonnegative losses
$\ell_0(z, y) = \max(z_0, 0)$ and $\ell_1(z, y) = \max(1 - z_0, 0)$ (`article.tex:272`), and
constraint threshold $c_1 = 1/2$. -/
noncomputable def counterexampleRCL : RiskConstrainedLearning (Fin 1 → ℝ) 1 1 1 where
  μ := unitCubeProbMeasure
  isProb_μ := inferInstance
  X0 := id
  Y0 := fun _ ↦ 0
  X := fun _ ↦ id
  Y := fun _ _ ↦ 0
  measurable_X0 := measurable_id
  measurable_Y0 := measurable_const
  measurable_X := fun _ ↦ measurable_id
  measurable_Y := fun _ ↦ measurable_const
  p := 1
  p' := 1
  one_le_p := le_rfl
  one_le_p' := le_rfl
  policySet := binaryPolicySet
  ℓ0 := fun zy ↦ max (zy.1 0) 0
  ℓ := fun _ zy ↦ max (1 - zy.1 0) 0
  ℓ0_nonneg := fun _ ↦ le_max_right _ _
  ℓ_nonneg := fun _ _ ↦ le_max_right _ _
  ρ0 := @cvarRisk (Fin 1 → ℝ) _ (unitCubeProbMeasure.map id)
    isProb_unitCubeProbMeasure_map_id (1 / 2) (by norm_num) (by norm_num)
  ρ := fun _ ↦ @cvarRisk (Fin 1 → ℝ) _ (unitCubeProbMeasure.map id)
    isProb_unitCubeProbMeasure_map_id (1 / 2) (by norm_num) (by norm_num)
  ρHat0 := condExpectationMapping (condDistrib (fun _ ↦ (0 : ℝ)) id unitCubeProbMeasure)
  ρHat := fun _ ↦ condExpectationMapping (condDistrib (fun _ ↦ (0 : ℝ)) id unitCubeProbMeasure)
  ρHat0_maps := (mapsZ2ToZ1_condExpectationMapping measurable_id measurable_const le_rfl
    le_rfl).mapsZ2ToZ1On _
  ρHat_maps := fun _ ↦ (mapsZ2ToZ1_condExpectationMapping measurable_id measurable_const le_rfl
    le_rfl).mapsZ2ToZ1On _
  ρHat0_aem := fun f hf _ ↦ by
    rw [ConditionalRiskMapping.evalLoss_def]
    exact (measurable_condExpectationMapping_eval _
      (((measurable_pi_apply 0).comp
        ((mem_binaryPolicySet_iff.mp hf).1.comp measurable_fst)).max
          measurable_const)).aestronglyMeasurable
  ρHat_aem := fun _ f hf _ ↦ by
    rw [ConditionalRiskMapping.evalLoss_def]
    exact (measurable_condExpectationMapping_eval _
      ((measurable_const.sub ((measurable_pi_apply 0).comp
        ((mem_binaryPolicySet_iff.mp hf).1.comp measurable_fst))).max
          measurable_const)).aestronglyMeasurable
  c := fun _ ↦ 1 / 2

@[simp]
theorem counterexampleRCL_policySet : counterexampleRCL.policySet = binaryPolicySet := by rfl

@[simp]
theorem counterexampleRCL_c (i : Fin 1) : counterexampleRCL.c i = 1 / 2 := by rfl

private theorem counterexampleRCL_ρ0_hasL1Precompact :
    counterexampleRCL.ρ0.HasL1PrecompactDualEnvelope ↔
      cvarHalfRisk.HasL1PrecompactDualEnvelope := by
  dsimp [counterexampleRCL]
  have _ := isProb_unitCubeProbMeasure_map_id
  rw [transport_cvarRisk_hasL1Precompact Measure.map_id (by norm_num) (by norm_num),
    ← cvarHalfRisk_def]

private theorem counterexampleRCL_ρ_eval (i : Fin 1) (Z : (Fin 1 → ℝ) → ℝ) :
    (counterexampleRCL.ρ i).eval Z = cvarHalfRisk.eval Z := by
  dsimp [counterexampleRCL]
  have _ := isProb_unitCubeProbMeasure_map_id
  rw [transport_cvarRisk_eval Measure.map_id (by norm_num) (by norm_num) Z, ← cvarHalfRisk_def]

private theorem condExpectation_const_zero_evalLoss (ℓ : (Fin 1 → ℝ) × ℝ → ℝ)
    (f : (Fin 1 → ℝ) → (Fin 1 → ℝ)) :
    (fun x : Fin 1 → ℝ ↦
      (condExpectationMapping
        (condDistrib (fun _ : Fin 1 → ℝ ↦ (0 : ℝ)) id unitCubeProbMeasure)).evalLoss ℓ f x)
      =ᵐ[unitCubeProbMeasure.map id] (fun x : Fin 1 → ℝ ↦ ℓ (f x, 0)) := by
  filter_upwards [condDistrib_const measurable_id.aemeasurable (0 : ℝ)] with x hx
  rw [condExpectationMapping_evalLoss, hx, Kernel.deterministic_apply, integral_dirac]

theorem counterexampleRCL_objectiveRCL {f : (Fin 1 → ℝ) → (Fin 1 → ℝ)}
    (hf : f ∈ binaryPolicySet) :
    counterexampleRCL.objectiveRCL f = cvarHalfRisk.eval (fun x ↦ f x 0) := by
  have hae := (condExpectation_const_zero_evalLoss counterexampleRCL.ℓ0 f).trans
    (Eventually.of_forall fun x ↦ show counterexampleRCL.ℓ0 (f x, 0) = f x 0 from by
      change max (f x 0) 0 = f x 0
      rcases (mem_binaryPolicySet_iff.mp hf).2 x with h0 | h1
      · rw [h0, max_eq_left le_rfl]
      · rw [h1, max_eq_left zero_le_one])
  rw [counterexampleRCL.objectiveRCL_def]
  dsimp [counterexampleRCL] at hae ⊢
  rw [ConvexLscPosHomRisk.eval_congr_ae _ hae]
  have _ := isProb_unitCubeProbMeasure_map_id
  rw [transport_cvarRisk_eval Measure.map_id (by norm_num) (by norm_num) (fun x ↦ f x 0),
    ← cvarHalfRisk_def]

theorem counterexampleRCL_constraintRCL {f : (Fin 1 → ℝ) → (Fin 1 → ℝ)}
    (hf : f ∈ binaryPolicySet) (i : Fin 1) :
    counterexampleRCL.constraintRCL f i = cvarHalfRisk.eval (fun x ↦ 1 - f x 0) := by
  have hae := (condExpectation_const_zero_evalLoss (counterexampleRCL.ℓ i) f).trans
    (Eventually.of_forall fun x ↦ show counterexampleRCL.ℓ i (f x, 0) = 1 - f x 0 from by
      change max (1 - f x 0) 0 = 1 - f x 0
      rcases (mem_binaryPolicySet_iff.mp hf).2 x with h0 | h1
      · rw [h0, sub_zero, max_eq_left zero_le_one]
      · rw [h1, sub_self, max_eq_left le_rfl])
  rw [counterexampleRCL.constraintRCL_def]
  dsimp [counterexampleRCL] at hae ⊢
  rw [ConvexLscPosHomRisk.eval_congr_ae _ hae]
  have _ := isProb_unitCubeProbMeasure_map_id
  rw [transport_cvarRisk_eval Measure.map_id (by norm_num) (by norm_num) (fun x ↦ 1 - f x 0),
    ← cvarHalfRisk_def]

/-- `counterexampleRCL` satisfies `Assumption2`. -/
theorem counterexampleRCL_assumption2 : counterexampleRCL.Assumption2 := by
  refine ⟨?_, fun _ ↦ ?_⟩
  · rw [RiskConstrainedLearning.DX0_def]
    dsimp [counterexampleRCL]
    rw [Measure.map_id]
    exact isAtomless_unitCubeProbMeasure
  · rw [RiskConstrainedLearning.DX_def, RiskConstrainedLearning.DX0_def]
    exact Measure.AbsolutelyContinuous.rfl

/-- `counterexampleRCL` satisfies `Assumption3`. -/
theorem counterexampleRCL_assumption3 : counterexampleRCL.Assumption3 := by
  refine ⟨isDecomposablePolicySet_binaryPolicySet, ?_, ?_⟩
  · intro f hf
    rw [counterexampleRCL_policySet] at hf
    obtain ⟨hmf, hvf⟩ := mem_binaryPolicySet_iff.mp hf
    have hm : Measurable (fun xy : (Fin 1 → ℝ) × ℝ ↦ counterexampleRCL.ℓ0 (f xy.1, xy.2)) :=
      ((measurable_pi_apply 0).comp (hmf.comp measurable_fst)).max measurable_const
    refine mem_Z2Space_iff.mpr ⟨hm, memLp_one_iff_integrable.mpr (Integrable.mono'
      (integrable_const (1 : ℝ)) hm.aestronglyMeasurable (Eventually.of_forall fun xy ↦ ?_))⟩
    rw [Real.norm_eq_abs]
    dsimp [counterexampleRCL]
    rcases hvf xy.1 with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num
  · intro f hf i
    rw [counterexampleRCL_policySet] at hf
    obtain ⟨hmf, hvf⟩ := mem_binaryPolicySet_iff.mp hf
    have hm : Measurable (fun xy : (Fin 1 → ℝ) × ℝ ↦ counterexampleRCL.ℓ i (f xy.1, xy.2)) :=
      (measurable_const.sub ((measurable_pi_apply 0).comp (hmf.comp measurable_fst))).max
        measurable_const
    refine mem_Z2Space_iff.mpr ⟨hm, memLp_one_iff_integrable.mpr (Integrable.mono'
      (integrable_const (1 : ℝ)) hm.aestronglyMeasurable (Eventually.of_forall fun xy ↦ ?_))⟩
    rw [Real.norm_eq_abs]
    dsimp [counterexampleRCL]
    rcases hvf xy.1 with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num

/-- Strict Slater feasibility of the constant policy
$f_1 \equiv 1 \in \mathcal{F}_{\mathrm{bin}}$:
$\mathrm{constraintRCL}(f_1, i) = \mathrm{CVaR}_{1/2}(0) = 0 < 1/2 = c_i$. -/
theorem counterexampleRCL_oneBinPolicy_strict_feasible (i : Fin 1) :
    counterexampleRCL.constraintRCL oneBinPolicy i < counterexampleRCL.c i := by
  rw [counterexampleRCL_constraintRCL oneBinPolicy_mem_binaryPolicySet i]
  have h0 : (fun x : Fin 1 → ℝ ↦ 1 - oneBinPolicy x 0) = (fun _ ↦ 0) := by
    ext x; simp
  rw [h0, cvarHalfRisk_eval_zero, counterexampleRCL_c]
  norm_num

/-- `counterexampleRCL` satisfies Slater's constraint qualification (`SlaterRCL`). -/
theorem counterexampleRCL_slater : counterexampleRCL.SlaterRCL := by
  rw [counterexampleRCL.slaterRCL_iff]
  exact ⟨oneBinPolicy, oneBinPolicy_mem_binaryPolicySet,
    counterexampleRCL_oneBinPolicy_strict_feasible⟩

/-- Every primal-feasible policy $f$ in `counterexampleRCL` has objective value
$\mathrm{objectiveRCL}(f) = 1$. -/
theorem counterexampleRCL_objective_eq_one_of_feasible {f : (Fin 1 → ℝ) → (Fin 1 → ℝ)}
    (hfeas : counterexampleRCL.IsFeasibleRCL f) :
    counterexampleRCL.objectiveRCL f = 1 := by
  have hf := counterexampleRCL.isFeasibleRCL_iff.mp hfeas
  have hf_bin : f ∈ binaryPolicySet := by simpa only [counterexampleRCL_policySet] using hf.1
  have hconstr := hf.2 0
  rw [counterexampleRCL_constraintRCL hf_bin 0, counterexampleRCL_c] at hconstr
  rcases cvarHalfRisk_binaryPolicy_dichotomy hf_bin with hobj | hcon
  · rw [counterexampleRCL_objectiveRCL hf_bin, hobj]
  · linarith

/-- The primal optimal value of `counterexampleRCL` is $\mathsf{P}^*_{\mathrm{RCL}} = 1$. -/
theorem counterexampleRCL_primalOptValRCL :
    counterexampleRCL.primalOptValRCL = 1 := by
  rw [counterexampleRCL.primalOptValRCL_def]
  have hfeas1 : counterexampleRCL.IsFeasibleRCL oneBinPolicy :=
    (counterexampleRCL.isFeasibleRCL_iff).mpr
      ⟨oneBinPolicy_mem_binaryPolicySet,
        fun i ↦ (counterexampleRCL_oneBinPolicy_strict_feasible i).le⟩
  have hset :
      counterexampleRCL.objectiveRCL '' {f | counterexampleRCL.IsFeasibleRCL f} = {1} := by
    ext v
    simp only [mem_image, Set.mem_ofPred, mem_singleton_iff]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact counterexampleRCL_objective_eq_one_of_feasible hf
    · rintro rfl
      exact ⟨oneBinPolicy, hfeas1, counterexampleRCL_objective_eq_one_of_feasible hfeas1⟩
  rw [hset, csInf_singleton]

private theorem counterexampleRCL_bddBelow :
    BddBelow (counterexampleRCL.objectiveRCL '' {f | counterexampleRCL.IsFeasibleRCL f}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  rw [counterexampleRCL_objective_eq_one_of_feasible hf]
  norm_num

private theorem cvarHalfRisk_eval_binaryPolicy_nonneg {f : (Fin 1 → ℝ) → (Fin 1 → ℝ)}
    (hf : f ∈ binaryPolicySet) :
    0 ≤ cvarHalfRisk.eval (fun x ↦ f x 0) := by
  refine cvarHalfRisk_eval_nonneg (integrable_binaryPolicy hf) fun x ↦ ?_
  rcases (mem_binaryPolicySet_iff.mp hf).2 x with h0 | h1 <;> linarith

private theorem cvarHalfRisk_eval_one_sub_binaryPolicy_nonneg {f : (Fin 1 → ℝ) → (Fin 1 → ℝ)}
    (hf : f ∈ binaryPolicySet) :
    0 ≤ cvarHalfRisk.eval (fun x ↦ 1 - f x 0) := by
  refine cvarHalfRisk_eval_nonneg (integrable_one_sub_binaryPolicy hf) fun x ↦ ?_
  rcases (mem_binaryPolicySet_iff.mp hf).2 x with h0 | h1 <;> linarith

/-- For every nonnegative dual multiplier vector $\lambda : \mathrm{Fin}\,1 \to \mathbb{R}$,
$d_{\mathrm{RCL}}(\lambda) \le 1/2$. -/
theorem counterexampleRCL_dualFunRCL_le_half (lam : Fin 1 → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) :
    counterexampleRCL.dualFunRCL lam ≤ 1 / 2 := by
  have hBdd : BddBelow
      ((fun f ↦ counterexampleRCL.lagrangianRCL f lam) '' counterexampleRCL.policySet) := by
    refine ⟨-(lam 0 / 2), ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    have hf_bin : f ∈ binaryPolicySet := by simpa only [counterexampleRCL_policySet] using hf
    change -(lam 0 / 2) ≤ counterexampleRCL.lagrangianRCL f lam
    rw [counterexampleRCL.lagrangianRCL_def, Fin.sum_univ_one,
      counterexampleRCL_objectiveRCL hf_bin, counterexampleRCL_constraintRCL hf_bin 0,
      counterexampleRCL_c]
    have hnonneg0 := cvarHalfRisk_eval_binaryPolicy_nonneg hf_bin
    have hnonneg1 := cvarHalfRisk_eval_one_sub_binaryPolicy_nonneg hf_bin
    have hlam0 := hlam 0
    nlinarith
  have hle0 : counterexampleRCL.dualFunRCL lam ≤
      counterexampleRCL.lagrangianRCL zeroBinPolicy lam := by
    rw [counterexampleRCL.dualFunRCL_def]
    exact csInf_le hBdd ⟨zeroBinPolicy, zeroBinPolicy_mem_binaryPolicySet, rfl⟩
  have hle1 : counterexampleRCL.dualFunRCL lam ≤
      counterexampleRCL.lagrangianRCL oneBinPolicy lam := by
    rw [counterexampleRCL.dualFunRCL_def]
    exact csInf_le hBdd ⟨oneBinPolicy, oneBinPolicy_mem_binaryPolicySet, rfl⟩
  have hval0 : counterexampleRCL.lagrangianRCL zeroBinPolicy lam = lam 0 / 2 := by
    rw [counterexampleRCL.lagrangianRCL_def, Fin.sum_univ_one,
      counterexampleRCL_objectiveRCL zeroBinPolicy_mem_binaryPolicySet,
      counterexampleRCL_constraintRCL zeroBinPolicy_mem_binaryPolicySet 0, counterexampleRCL_c]
    have hz0 : (fun x : Fin 1 → ℝ ↦ zeroBinPolicy x 0) = (fun _ ↦ 0) := rfl
    have hz1 : (fun x : Fin 1 → ℝ ↦ 1 - zeroBinPolicy x 0) = (fun _ ↦ 1) := by
      ext x; simp
    rw [hz0, hz1, cvarHalfRisk_eval_zero, cvarHalfRisk_eval_one]
    ring
  have hval1 : counterexampleRCL.lagrangianRCL oneBinPolicy lam = 1 - lam 0 / 2 := by
    rw [counterexampleRCL.lagrangianRCL_def, Fin.sum_univ_one,
      counterexampleRCL_objectiveRCL oneBinPolicy_mem_binaryPolicySet,
      counterexampleRCL_constraintRCL oneBinPolicy_mem_binaryPolicySet 0, counterexampleRCL_c]
    have ho0 : (fun x : Fin 1 → ℝ ↦ oneBinPolicy x 0) = (fun _ ↦ 1) := rfl
    have ho1 : (fun x : Fin 1 → ℝ ↦ 1 - oneBinPolicy x 0) = (fun _ ↦ 0) := by
      ext x; simp
    rw [ho0, ho1, cvarHalfRisk_eval_one, cvarHalfRisk_eval_zero]
    ring
  linarith

/-- At $\lambda_1 = 1$, every policy $f \in \mathcal{F}_{\mathrm{bin}}$ satisfies
$1/2 \le L_{\mathrm{RCL}}(f, \mathbf{1})$. -/
theorem half_le_counterexampleRCL_lagrangian_one {f : (Fin 1 → ℝ) → (Fin 1 → ℝ)}
    (hf : f ∈ counterexampleRCL.policySet) :
    (1 / 2 : ℝ) ≤ counterexampleRCL.lagrangianRCL f (fun _ ↦ 1) := by
  have hf_bin : f ∈ binaryPolicySet := by simpa only [counterexampleRCL_policySet] using hf
  rw [counterexampleRCL.lagrangianRCL_def, Fin.sum_univ_one,
    counterexampleRCL_objectiveRCL hf_bin, counterexampleRCL_constraintRCL hf_bin 0,
    counterexampleRCL_c]
  have hnonneg0 := cvarHalfRisk_eval_binaryPolicy_nonneg hf_bin
  have hnonneg1 := cvarHalfRisk_eval_one_sub_binaryPolicy_nonneg hf_bin
  rcases cvarHalfRisk_binaryPolicy_dichotomy hf_bin with hobj | hcon <;> linarith

/-- At $\lambda_1 = 1$, the dual function of `counterexampleRCL` attains $1/2$. -/
theorem counterexampleRCL_dualFunRCL_one :
    counterexampleRCL.dualFunRCL (fun _ ↦ 1) = 1 / 2 := by
  apply le_antisymm
  · exact counterexampleRCL_dualFunRCL_le_half (fun _ ↦ 1) (fun _ ↦ zero_le_one)
  · exact counterexampleRCL.le_dualFunRCL_of_forall_le_lagrangian
      ⟨zeroBinPolicy, zeroBinPolicy_mem_binaryPolicySet⟩
      fun _ hf ↦ half_le_counterexampleRCL_lagrangian_one hf

/-- The dual optimal value of `counterexampleRCL` is $\mathsf{D}^*_{\mathrm{RCL}} = 1/2$. -/
theorem counterexampleRCL_dualOptValRCL :
    counterexampleRCL.dualOptValRCL = 1 / 2 := by
  rw [counterexampleRCL.dualOptValRCL_def]
  have hBdd1 : BddBelow ((fun f ↦ counterexampleRCL.lagrangianRCL f (fun _ ↦ 1)) ''
      counterexampleRCL.policySet) := by
    refine ⟨1 / 2, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    exact half_le_counterexampleRCL_lagrangian_one hf
  have hmem1 : (1 / 2 : ℝ) ∈ counterexampleRCL.dualFunRCL '' {lam : Fin 1 → ℝ |
      (∀ i, 0 ≤ lam i) ∧
      BddBelow ((fun f ↦ counterexampleRCL.lagrangianRCL f lam) ''
        counterexampleRCL.policySet)} :=
    ⟨fun _ ↦ 1, ⟨fun _ ↦ zero_le_one, hBdd1⟩, counterexampleRCL_dualFunRCL_one⟩
  apply le_antisymm
  · refine csSup_le ⟨1 / 2, hmem1⟩ ?_
    rintro _ ⟨lam, ⟨hlam, _⟩, rfl⟩
    exact counterexampleRCL_dualFunRCL_le_half lam hlam
  · refine le_csSup ⟨1 / 2, ?_⟩ hmem1
    rintro _ ⟨lam, ⟨hlam, _⟩, rfl⟩
    exact counterexampleRCL_dualFunRCL_le_half lam hlam

/-- **Disproof of Unrestricted Theorem 3 (`\label{thm: final result}`, `article.tex:376–382`;
see `README.md#formalization-notes`)**:
Without $L^1(\mathcal{D}_{\boldsymbol{X}_0})$-precompactness of the outer risk envelopes
(`OuterRiskEnvelopesL1Compact`), `counterexampleRCL` satisfies `Assumption2`, `Assumption3`, and
Slater's constraint qualification (`SlaterRCL`), yet exhibits a strict duality gap
$\mathsf{P}^*_{\mathrm{RCL}} = 1 > 1/2 = \mathsf{D}^*_{\mathrm{RCL}}$. -/
theorem counterexample_thm3_unrepaired :
    counterexampleRCL.Assumption2 ∧
    counterexampleRCL.Assumption3 ∧
    counterexampleRCL.SlaterRCL ∧
    counterexampleRCL.primalOptValRCL = 1 ∧
    counterexampleRCL.dualOptValRCL = 1 / 2 ∧
    counterexampleRCL.primalOptValRCL ≠ counterexampleRCL.dualOptValRCL := by
  refine ⟨counterexampleRCL_assumption2, counterexampleRCL_assumption3,
    counterexampleRCL_slater, counterexampleRCL_primalOptValRCL,
    counterexampleRCL_dualOptValRCL, ?_⟩
  rw [counterexampleRCL_primalOptValRCL, counterexampleRCL_dualOptValRCL]
  norm_num

/-- **Disproof of Unrestricted Theorem 1 (`\label{thm:Main}`, `article.tex:235–240`;
see `README.md#formalization-notes`)**:
The embedded functional program `counterexampleRCL.toRCP` satisfies all standing assumptions of
Theorem 1 (`Assumption1`), yet without $L^1$-precompact risk envelopes (`RiskEnvelopesL1Compact`),
there is no nonnegative dual multiplier pair $(\boldsymbol{\lambda}, \boldsymbol{\mu})$ achieving
zero duality gap. -/
theorem counterexample_thm1_unrepaired :
    counterexampleRCL.toRCP.Assumption1 ∧
    counterexampleRCL.toRCP.primalOptVal = -1 ∧
    ¬∃ (lam : Fin 2 → ℝ) (mu : Fin 0 → ℝ),
      (∀ i, 0 ≤ lam i) ∧ (∀ j, 0 ≤ mu j) ∧
      (∀ x ∈ counterexampleRCL.toRCP.serviceSet, ∀ p ∈ counterexampleRCL.toRCP.policySet,
        counterexampleRCL.toRCP.lagrangian x p lam mu ≤
          counterexampleRCL.toRCP.primalOptVal) := by
  have href := counterexampleRCL.thm_problem_reformulation
    counterexampleRCL_assumption2 counterexampleRCL_assumption3
  rcases href with ⟨_, _, _, hLag, _, hPrimalOpt, _⟩
  have hassu1 : counterexampleRCL.toRCP.Assumption1 :=
    counterexampleRCL.toRCP_assumption1 counterexampleRCL_assumption2
      counterexampleRCL_assumption3 counterexampleRCL_slater counterexampleRCL_bddBelow
  have hOptRCP : counterexampleRCL.toRCP.primalOptVal = -1 := by
    rw [counterexampleRCL.toRCP_primalOptVal_eq_neg_primalOptValRCL0, hPrimalOpt,
      counterexampleRCL_primalOptValRCL]
  refine ⟨hassu1, hOptRCP, ?_⟩
  rintro ⟨lamRCP, muRCP, hlamRCP, _, hLag_le⟩
  have hone_pol : oneBinPolicy ∈ counterexampleRCL.toRCP.policySet := by
    rw [counterexampleRCL.toRCP_policySet]
    exact oneBinPolicy_mem_binaryPolicySet
  have hlam0_eq_one : lamRCP 0 = 1 := by
    by_contra hne
    have h1_ne : 1 - lamRCP 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    let C := lamRCP 0 * counterexampleRCL.objectiveRCL0 oneBinPolicy +
      ∑ i : Fin 1, lamRCP i.succ *
        (counterexampleRCL.constraintRCL0 oneBinPolicy i - counterexampleRCL.c i)
    let t := (counterexampleRCL.toRCP.primalOptVal + C + 1) / (1 - lamRCP 0)
    have hle := hLag_le (counterexampleRCL.toRCPServiceVec t)
      (counterexampleRCL.toRCPServiceVec_mem_serviceSet t)
      oneBinPolicy hone_pol
    rw [counterexampleRCL.toRCP_lagrangian_toRCPServiceVec t oneBinPolicy lamRCP muRCP] at hle
    have hmul : (1 - lamRCP 0) * t = counterexampleRCL.toRCP.primalOptVal + C + 1 :=
      mul_div_cancel₀ _ h1_ne
    have hC_def : C = lamRCP 0 * counterexampleRCL.objectiveRCL0 oneBinPolicy +
        ∑ i : Fin 1, lamRCP i.succ *
          (counterexampleRCL.constraintRCL0 oneBinPolicy i - counterexampleRCL.c i) := rfl
    linarith
  let lam : Fin 1 → ℝ := fun i ↦ lamRCP i.succ
  have hlam_nonneg : ∀ i : Fin 1, 0 ≤ lam i := fun i ↦ hlamRCP i.succ
  have hLag_ge : ∀ f ∈ counterexampleRCL.policySet,
      (1 : ℝ) ≤ counterexampleRCL.lagrangianRCL f lam := by
    intro f hf
    have hf_pol : f ∈ counterexampleRCL.toRCP.policySet := by
      rwa [counterexampleRCL.toRCP_policySet]
    have hle := hLag_le (counterexampleRCL.toRCPServiceVec 0)
      (counterexampleRCL.toRCPServiceVec_mem_serviceSet 0) f hf_pol
    rw [counterexampleRCL.toRCP_lagrangian_toRCPServiceVec 0 f lamRCP muRCP,
      hlam0_eq_one, hOptRCP] at hle
    have hle0 : (1 : ℝ) ≤ counterexampleRCL.lagrangianRCL0 f lam := by
      rw [counterexampleRCL.lagrangianRCL0_def]
      dsimp [lam]
      linarith
    rwa [hLag f hf lam] at hle0
  have hDual_ge : (1 : ℝ) ≤ counterexampleRCL.dualFunRCL lam :=
    counterexampleRCL.le_dualFunRCL_of_forall_le_lagrangian
      ⟨oneBinPolicy, oneBinPolicy_mem_binaryPolicySet⟩ hLag_ge
  have hDual_le : counterexampleRCL.dualFunRCL lam ≤ 1 / 2 :=
    counterexampleRCL_dualFunRCL_le_half lam hlam_nonneg
  linarith

/-- **Non-$L^1$-precompactness of $\mathrm{CVaR}_{1/2}$ on $(\mathbb{R}^1, \mathrm{P}_{[0,1]})$
(`README.md#formalization-notes`)**: if `cvarHalfRisk` admitted an
$L^1(\mathrm{P}_{[0,1]})$-precompact dual risk
envelope, then `counterexampleRCL` would satisfy `OuterRiskEnvelopesL1Compact` and hence strong
duality by `thm_final_result_repaired`, contradicting `counterexample_thm3_unrepaired`. -/
theorem cvarHalfRisk_not_hasL1PrecompactDualEnvelope :
    ¬ cvarHalfRisk.HasL1PrecompactDualEnvelope := by
  intro hpre
  rcases (ConvexLscPosHomRisk.hasL1PrecompactDualEnvelope_iff _).mp hpre with
    ⟨env, hrep, hcomp⟩
  have hl0 : counterexampleRCL.ρ0.HasL1PrecompactDualEnvelope :=
    counterexampleRCL_ρ0_hasL1Precompact.mpr hpre
  have hDX_eq : ∀ i : Fin 1, unitCubeProbMeasure = counterexampleRCL.DX i := fun i ↦
    Measure.map_id.symm.trans (counterexampleRCL.DX_def i).symm
  have hDX0_eq : counterexampleRCL.DX0 = unitCubeProbMeasure :=
    (counterexampleRCL.DX0_def).trans Measure.map_id
  let envDX : ∀ i : Fin 1, RiskEnvelopeMeasure (counterexampleRCL.DX i) :=
    fun i ↦ (hDX_eq i) ▸ env
  have hrep_i : ∀ (i : Fin 1) (Z : (Fin 1 → ℝ) → ℝ),
      Integrable Z (counterexampleRCL.DX i) →
      (envDX i).risk Z = (counterexampleRCL.ρ i).eval Z := by
    intro i Z hZ
    have hZ' : Integrable Z unitCubeProbMeasure := by rw [hDX_eq i]; exact hZ
    dsimp only [envDX]
    rw [transport_env_risk (hDX_eq i) env Z, hrep Z hZ', counterexampleRCL_ρ_eval i Z]
  have hnet : ∀ (i : Fin 1), ∀ ⦃δ : ℝ⦄, 0 < δ →
      ∃ (M : ℕ) (lam : Fin M → (Fin 1 → ℝ) → ℝ),
        (∀ k, lam k ∈ (envDX i).envelope) ∧
        ∀ ⦃ζ⦄, ζ ∈ (envDX i).envelope →
          ∃ k : Fin M, Integrable (fun x ↦ |ζ x - lam k x|) counterexampleRCL.DX0 ∧
            ∫ x, |ζ x - lam k x| ∂counterexampleRCL.DX0 < δ := by
    intro i δ hδ
    obtain ⟨M, lam, hlam_mem, hlam_net⟩ :=
      (RiskEnvelopeMeasure.isL1Precompact_iff _).mp hcomp hδ
    refine ⟨M, lam, fun k ↦ ?_, fun ζ hζ ↦ ?_⟩
    · dsimp only [envDX]
      rw [transport_env_envelope (hDX_eq i) env]
      exact hlam_mem k
    · dsimp only [envDX] at hζ
      rw [transport_env_envelope (hDX_eq i) env] at hζ
      obtain ⟨k, hk_lt⟩ := hlam_net hζ
      refine ⟨k, ?_⟩
      have hsub_int : Integrable (fun x ↦ |ζ x - lam k x|) unitCubeProbMeasure := by
        refine Integrable.mono' (integrable_const (2 * env.bound))
          (((env.measurable_of_mem hζ).sub
            (env.measurable_of_mem (hlam_mem k))).norm.aestronglyMeasurable) ?_
        filter_upwards [env.ae_abs_le_of_mem hζ, env.ae_abs_le_of_mem (hlam_mem k)]
          with x hx1 hx2
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans (by linarith)
      rw [hDX0_eq]
      exact ⟨hsub_int, hk_lt⟩
  have hl1 : counterexampleRCL.OuterRiskEnvelopesL1Compact :=
    RiskConstrainedLearning.OuterRiskEnvelopesL1Compact.of_l1Precompact_DX0
      counterexampleRCL counterexampleRCL_assumption2 hl0 envDX hrep_i hnet
  obtain ⟨_, _, _, _, hGap, _, _⟩ := counterexampleRCL.thm_final_result_repaired
    counterexampleRCL_assumption2 counterexampleRCL_assumption3 counterexampleRCL_slater
    counterexampleRCL_bddBelow hl1
  exact counterexample_thm3_unrepaired.2.2.2.2.2 hGap

end CounterexampleToUnrestrictedTheorems1And3

end Papers.arxiv_2312_01110
