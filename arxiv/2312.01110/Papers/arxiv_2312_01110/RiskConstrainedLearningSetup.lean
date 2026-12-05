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

public import PaperLib.MeasureTheory.Measure.Atomless
public import Mathlib.Probability.Density
public import Papers.arxiv_2312_01110.ConditionalRiskMappings
public import Papers.arxiv_2312_01110.RiskMeasuresAndProgram

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Risk-Constrained Learning Setup and Problem Reformulation (Theorem 2)

This module formalizes Section III of Dionysis Kalogerias and Spyridon Pougkakiotis,
*"Strong Duality Relations in Nonconvex Risk-Constrained Learning"* (`arXiv:2312.01110v1`,
`article.tex:255–372`), up to the reformulation theorem:

1. **Box projection (`clipEnvelopeBound`)**: pointwise projection onto $[-\gamma, \gamma]$ and its
   $1$-Lipschitz property.
2. **Ambient learning problem (`RiskConstrainedLearning`, `\eqref{eq:RCLearning}`)**: ambient
   probability space $(\Omega, \mathscr{F}, \mu)$, random pairs $(\boldsymbol{X}_0, Y_0)$ and
   $(\boldsymbol{X}_i, Y_i)$, exponents $p, p' \in [1, \infty]$, nonnegative losses
   $\ell_0, \ell_i$, convex l.s.c. positively homogeneous outer risk measures $\rho_0, \rho_i$,
   and conditional risk mappings $\widehat{\rho}_0, \widehat{\rho}_i$.
3. **Assumptions 2 & 3 and Remark 1 (`Assumption2`, `isAtomless_volume_fin`,
   `Assumption2.of_lebesgueDensities`, `Assumption3`)**: marginal nonatomicity and absolute
   continuity (including derivation from Lebesgue densities via `HasPDF`), Radon–Nikodym weights
   `rnWeight`, decomposability and $\mathcal{Z}_2^i$-membership, and derived $\mathcal{L}_1$
   integrability of $\ell_0, \ell_i, F_0, F_i, G_i$.
4. **Pulled-back risk measures and Theorem 2 (`rhoTilde`, `clipMaskedEnvelope_risk_eq`,
   `thm_problem_reformulation`)**: construction of $\widetilde{\rho}_i$ on
   $\mathcal{L}_1(\mathcal{D}_{\boldsymbol{X}_0})$ via Radon–Nikodym masking and box clipping,
   universal envelope equivalence, and equivalence of `(RCL)` and `(RCL0)`.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2312_01110.clipEnvelopeBound`
- `Papers.arxiv_2312_01110.RiskConstrainedLearning`
- `Papers.arxiv_2312_01110.isAtomless_volume_fin`
- `Papers.arxiv_2312_01110.RiskConstrainedLearning.Assumption2`
- `Papers.arxiv_2312_01110.RiskConstrainedLearning.Assumption2.of_lebesgueDensities`
- `Papers.arxiv_2312_01110.RiskConstrainedLearning.Assumption3`
- `Papers.arxiv_2312_01110.RiskConstrainedLearning.rhoTilde`
- `Papers.arxiv_2312_01110.RiskConstrainedLearning.clipMaskedEnvelope_risk_eq`
- `Papers.arxiv_2312_01110.RiskConstrainedLearning.thm_problem_reformulation`
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2312_01110

section BoxProjection

/-- Pointwise box projection $x \mapsto \max(-\gamma, \min(\gamma, x))$ onto $[-\gamma, \gamma]$
used to clip Radon–Nikodym dual envelopes (`article.tex:368–371`). -/
def clipEnvelopeBound (γ x : ℝ) : ℝ := max (-γ) (min γ x)

theorem clipEnvelopeBound_def (γ x : ℝ) :
    clipEnvelopeBound γ x = max (-γ) (min γ x) := by rfl

/-- Continuity of the box projection `clipEnvelopeBound γ`. -/
theorem continuous_clipEnvelopeBound (γ : ℝ) : Continuous (clipEnvelopeBound γ) := by
  have heq : clipEnvelopeBound γ = fun x ↦ max (-γ) (min γ x) :=
    funext (clipEnvelopeBound_def γ)
  rw [heq]
  exact continuous_const.max (continuous_const.min continuous_id)

/-- For $\gamma \ge 0$, $|\mathrm{clip}_\gamma(x)| \le \gamma$ for every $x \in \mathbb{R}$. -/
theorem abs_clipEnvelopeBound_le {γ : ℝ} (hγ : 0 ≤ γ) (x : ℝ) :
    |clipEnvelopeBound γ x| ≤ γ := by
  rw [clipEnvelopeBound_def, abs_le]
  exact ⟨le_max_left _ _, max_le (neg_le_self hγ) (min_le_left _ _)⟩

/-- The box projection acts as the identity on $[-\gamma, \gamma]$. -/
theorem clipEnvelopeBound_eq_self {γ x : ℝ} (hx : |x| ≤ γ) :
    clipEnvelopeBound γ x = x := by
  rcases abs_le.mp hx with ⟨hx1, hx2⟩
  rw [clipEnvelopeBound_def, min_eq_right hx2, max_eq_right hx1]

/-- $1$-Lipschitz property of `clipEnvelopeBound B` on $\mathbb{R}$. -/
theorem abs_clipEnvelopeBound_sub_le (B y₁ y₂ : ℝ) :
    |clipEnvelopeBound B y₁ - clipEnvelopeBound B y₂| ≤ |y₁ - y₂| := by
  rw [clipEnvelopeBound_def, clipEnvelopeBound_def]
  calc |max (-B) (min B y₁) - max (-B) (min B y₂)|
      ≤ max |-B - -B| |min B y₁ - min B y₂| := abs_max_sub_max_le_max _ _ _ _
    _ = |min B y₁ - min B y₂| := by simp
    _ ≤ max |B - B| |y₁ - y₂| := abs_min_sub_min_le_max _ _ _ _
    _ = |y₁ - y₂| := by simp

end BoxProjection

/-- Lebesgue measure on $\mathbb{R}^d$ is atomless whenever $d > 0$ (`article.tex:265`). -/
theorem isAtomless_volume_fin {d : ℕ} (hd : 0 < d) :
    IsAtomless (volume : Measure (Fin d → ℝ)) := by
  refine isAtomless_iff_nullSingletonClass.mpr ⟨fun x ↦ ?_⟩
  rw [volume_pi, Measure.pi_singleton]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hd⟩ : Fin d)) Real.volume_singleton

section LearningProblemSetup

/-- **Risk-Constrained Supervised Learning Problem `(RCL)` (`\eqref{eq:RCLearning}`,
`article.tex:255–280`)**. -/
structure RiskConstrainedLearning (Ω : Type*) [MeasurableSpace Ω] (d k m : ℕ) where
  /-- Ambient probability measure $\mu$ on $\Omega$ (`article.tex:255`). -/
  μ : Measure Ω
  /-- $\mu$ is a probability measure (`article.tex:255`). -/
  isProb_μ : IsProbabilityMeasure μ
  /-- Objective feature vector $\boldsymbol{X}_0 : \Omega \to \mathbb{R}^d$. -/
  X0 : Ω → Fin d → ℝ
  /-- Objective response $Y_0 : \Omega \to \mathbb{R}$. -/
  Y0 : Ω → ℝ
  /-- Constraint feature vectors $\boldsymbol{X}_i : \Omega \to \mathbb{R}^d$. -/
  X : Fin m → Ω → Fin d → ℝ
  /-- Constraint responses $Y_i : \Omega \to \mathbb{R}$. -/
  Y : Fin m → Ω → ℝ
  /-- Measurability of $\boldsymbol{X}_0$. -/
  measurable_X0 : Measurable X0
  /-- Measurability of $Y_0$. -/
  measurable_Y0 : Measurable Y0
  /-- Measurability of $\boldsymbol{X}_i$. -/
  measurable_X : ∀ i, Measurable (X i)
  /-- Measurability of $Y_i$. -/
  measurable_Y : ∀ i, Measurable (Y i)
  /-- Feature-space integrability exponent $p \in [1, \infty]$ (`article.tex:267`). -/
  p : ℝ≥0∞
  /-- Joint data-space integrability exponent $p' \in [1, \infty]$ (`article.tex:267`). -/
  p' : ℝ≥0∞
  /-- Lower bound $1 \le p$ (`article.tex:267`). -/
  one_le_p : 1 ≤ p
  /-- Lower bound $1 \le p'$ (`article.tex:267`). -/
  one_le_p' : 1 ≤ p'
  /-- Policy space $\mathcal{F}$ (`article.tex:275, 279`). -/
  policySet : Set ((Fin d → ℝ) → (Fin k → ℝ))
  /-- Nonnegative objective loss function $\ell_0$ (`article.tex:272, 275`). -/
  ℓ0 : (Fin k → ℝ) × ℝ → ℝ
  /-- Nonnegative constraint loss functions $\ell_i$ (`article.tex:272, 276`). -/
  ℓ : Fin m → (Fin k → ℝ) × ℝ → ℝ
  /-- Nonnegativity $\ell_0 \ge 0$ (`article.tex:272`). -/
  ℓ0_nonneg : ∀ zy, 0 ≤ ℓ0 zy
  /-- Nonnegativity $\ell_i \ge 0$ (`article.tex:272`). -/
  ℓ_nonneg : ∀ i zy, 0 ≤ ℓ i zy
  /-- Outer objective risk measure $\rho_0$ (`article.tex:275, 279`). -/
  ρ0 : ConvexLscPosHomRisk (μ.map X0)
  /-- Outer constraint risk measures $\rho_i$ (`article.tex:276, 279`). -/
  ρ : ∀ i : Fin m, ConvexLscPosHomRisk (μ.map (X i))
  /-- Inner objective conditional risk mapping $\widehat{\rho}_0$ (`article.tex:275, 279`). -/
  ρHat0 : ConditionalRiskMapping d
  /-- Inner constraint conditional risk mappings $\widehat{\rho}_i$ (`article.tex:276, 279`). -/
  ρHat : Fin m → ConditionalRiskMapping d
  /-- $\widehat{\rho}_0$ maps qualifying losses from $\mathcal{Z}_2^0$ into $\mathcal{Z}_1^0$. -/
  ρHat0_maps : MapsZ2ToZ1On ρHat0 μ X0 Y0 p p'
    { Z | ∃ f ∈ policySet, Z = fun xy ↦ ℓ0 (f xy.1, xy.2) }
  /-- $\widehat{\rho}_i$ maps qualifying losses from $\mathcal{Z}_2^i$ into $\mathcal{Z}_1^i$. -/
  ρHat_maps : ∀ i : Fin m, MapsZ2ToZ1On (ρHat i) μ (X i) (Y i) p p'
    { Z | ∃ f ∈ policySet, Z = fun xy ↦ ℓ i (f xy.1, xy.2) }
  /-- $\mathcal{D}_{\boldsymbol{X}_0}$-a.e. strong measurability of objective posterior risk. -/
  ρHat0_aem : ∀ ⦃f⦄, f ∈ policySet →
    (fun xy : (Fin d → ℝ) × ℝ ↦ ℓ0 (f xy.1, xy.2)) ∈
      Z2Space (μ.map fun ω ↦ (X0 ω, Y0 ω)) p' →
    AEStronglyMeasurable (fun x ↦ ρHat0.evalLoss ℓ0 f x) (μ.map X0)
  /-- $\mathcal{D}_{\boldsymbol{X}_i}$-a.e. strong measurability of constraint posterior risks. -/
  ρHat_aem : ∀ i : Fin m, ∀ ⦃f⦄, f ∈ policySet →
    (fun xy : (Fin d → ℝ) × ℝ ↦ ℓ i (f xy.1, xy.2)) ∈
      Z2Space (μ.map fun ω ↦ (X i ω, Y i ω)) p' →
    AEStronglyMeasurable (fun x ↦ (ρHat i).evalLoss (ℓ i) f x) (μ.map (X i))
  /-- Risk constraint thresholds $c_i \in \mathbb{R}$ (`article.tex:276, 279`). -/
  c : Fin m → ℝ

attribute [local instance] RiskConstrainedLearning.isProb_μ

namespace RiskConstrainedLearning

section DerivedDistributions

variable {Ω : Type*} [MeasurableSpace Ω] {d k m : ℕ}

/-- Marginal distribution $\mathcal{D}_{\boldsymbol{X}_0} = \mu.\mathrm{map}\,\boldsymbol{X}_0$
(`article.tex:257`). -/
noncomputable def DX0 (rcl : RiskConstrainedLearning Ω d k m) : Measure (Fin d → ℝ) :=
  rcl.μ.map rcl.X0

theorem DX0_def (rcl : RiskConstrainedLearning Ω d k m) : rcl.DX0 = rcl.μ.map rcl.X0 := by rfl

instance isProb_DX0 {rcl : RiskConstrainedLearning Ω d k m} : IsProbabilityMeasure rcl.DX0 := by
  rw [DX0_def]
  exact (Measure.isProbabilityMeasure_map_iff rcl.measurable_X0.aemeasurable).mpr rcl.isProb_μ

/-- Marginal distribution $\mathcal{D}_{\boldsymbol{X}_i} = \mu.\mathrm{map}\,\boldsymbol{X}_i$
(`article.tex:257`). -/
noncomputable def DX (rcl : RiskConstrainedLearning Ω d k m) (i : Fin m) : Measure (Fin d → ℝ) :=
  rcl.μ.map (rcl.X i)

theorem DX_def (rcl : RiskConstrainedLearning Ω d k m) (i : Fin m) :
    rcl.DX i = rcl.μ.map (rcl.X i) := by rfl

instance isProb_DX {rcl : RiskConstrainedLearning Ω d k m} (i : Fin m) :
    IsProbabilityMeasure (rcl.DX i) := by
  rw [DX_def]
  exact (Measure.isProbabilityMeasure_map_iff (rcl.measurable_X i).aemeasurable).mpr rcl.isProb_μ

/-- Joint Borel distribution $\mathcal{D}_0 = \mu.\mathrm{map}\,(\boldsymbol{X}_0, Y_0)$
(`article.tex:255`). -/
noncomputable def D0 (rcl : RiskConstrainedLearning Ω d k m) : Measure ((Fin d → ℝ) × ℝ) :=
  rcl.μ.map fun ω ↦ (rcl.X0 ω, rcl.Y0 ω)

theorem D0_def (rcl : RiskConstrainedLearning Ω d k m) :
    rcl.D0 = rcl.μ.map fun ω ↦ (rcl.X0 ω, rcl.Y0 ω) := by rfl

instance isProb_D0 {rcl : RiskConstrainedLearning Ω d k m} : IsProbabilityMeasure rcl.D0 := by
  rw [D0_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (rcl.measurable_X0.prodMk rcl.measurable_Y0).aemeasurable).mpr rcl.isProb_μ

/-- Joint Borel distribution $\mathcal{D}_i = \mu.\mathrm{map}\,(\boldsymbol{X}_i, Y_i)$
(`article.tex:255`). -/
noncomputable def D (rcl : RiskConstrainedLearning Ω d k m) (i : Fin m) :
    Measure ((Fin d → ℝ) × ℝ) :=
  rcl.μ.map fun ω ↦ (rcl.X i ω, rcl.Y i ω)

theorem D_def (rcl : RiskConstrainedLearning Ω d k m) (i : Fin m) :
    rcl.D i = rcl.μ.map fun ω ↦ (rcl.X i ω, rcl.Y i ω) := by rfl

instance isProb_D {rcl : RiskConstrainedLearning Ω d k m} (i : Fin m) :
    IsProbabilityMeasure (rcl.D i) := by
  rw [D_def]
  exact (Measure.isProbabilityMeasure_map_iff
    ((rcl.measurable_X i).prodMk (rcl.measurable_Y i)).aemeasurable).mpr rcl.isProb_μ

/-- Conditional distribution $\mathcal{D}_{Y_0 \mid \boldsymbol{X}_0}$ (`article.tex:257`). -/
noncomputable def DY0 (rcl : RiskConstrainedLearning Ω d k m) : Kernel (Fin d → ℝ) ℝ :=
  condDistrib rcl.Y0 rcl.X0 rcl.μ

theorem DY0_def (rcl : RiskConstrainedLearning Ω d k m) :
    rcl.DY0 = condDistrib rcl.Y0 rcl.X0 rcl.μ := by rfl

instance isMarkov_DY0 {rcl : RiskConstrainedLearning Ω d k m} : IsMarkovKernel rcl.DY0 := by
  rw [DY0_def]
  infer_instance

/-- Conditional distribution $\mathcal{D}_{Y_i \mid \boldsymbol{X}_i}$ (`article.tex:257`). -/
noncomputable def DY (rcl : RiskConstrainedLearning Ω d k m) (i : Fin m) :
    Kernel (Fin d → ℝ) ℝ :=
  condDistrib (rcl.Y i) (rcl.X i) rcl.μ

theorem DY_def (rcl : RiskConstrainedLearning Ω d k m) (i : Fin m) :
    rcl.DY i = condDistrib (rcl.Y i) (rcl.X i) rcl.μ := by rfl

instance isMarkov_DY {rcl : RiskConstrainedLearning Ω d k m} (i : Fin m) :
    IsMarkovKernel (rcl.DY i) := by
  rw [DY_def]
  infer_instance

/-- Disintegration $\mathcal{D}_{\boldsymbol{X}_0} \otimes \mathcal{D}_{Y_0 \mid \boldsymbol{X}_0}
= \mathcal{D}_0$ (`article.tex:255–257`). -/
theorem DX0_compProd_DY0 (rcl : RiskConstrainedLearning Ω d k m) :
    rcl.DX0 ⊗ₘ rcl.DY0 = rcl.D0 := by
  rw [DX0_def, DY0_def, D0_def]
  exact compProd_map_condDistrib rcl.measurable_X0.aemeasurable rcl.measurable_Y0.aemeasurable

/-- Disintegration $\mathcal{D}_{\boldsymbol{X}_i} \otimes \mathcal{D}_{Y_i \mid \boldsymbol{X}_i}
= \mathcal{D}_i$ (`article.tex:255–257`). -/
theorem DX_compProd_DY (rcl : RiskConstrainedLearning Ω d k m) (i : Fin m) :
    (rcl.DX i) ⊗ₘ (rcl.DY i) = rcl.D i := by
  rw [DX_def, DY_def, D_def]
  exact compProd_map_condDistrib
    (rcl.measurable_X i).aemeasurable (rcl.measurable_Y i).aemeasurable

end DerivedDistributions

variable {Ω : Type*} [MeasurableSpace Ω] {d k m : ℕ} (rcl : RiskConstrainedLearning Ω d k m)

section AssumptionsAndDensities

/-- **Assumption 2 (`\label{assumption: nonatomicity}`, `article.tex:260–262`)**:
The marginal distributions $\mathcal{D}_{\boldsymbol{X}_i}$ ($i \in \mathbb{N}_m^+$) are
absolutely continuous with respect to $\mathcal{D}_{\boldsymbol{X}_0}$, which is nonatomic. -/
structure Assumption2 : Prop where
  /-- Common denominator $\mathcal{D}_{\boldsymbol{X}_0}$ is nonatomic (`article.tex:261`). -/
  atomless_DX0 : IsAtomless rcl.DX0
  /-- Absolute continuity $\mathcal{D}_{\boldsymbol{X}_i} \ll \mathcal{D}_{\boldsymbol{X}_0}$
  (`article.tex:261`). -/
  ac_DX : ∀ i : Fin m, rcl.DX i ≪ rcl.DX0

/-- **Remark 1 (`article.tex:264–266`)**: if $d > 0$, $\boldsymbol{X}_0$ has an a.e.-positive
Lebesgue density, and each $\boldsymbol{X}_i$ has a Lebesgue density, then `Assumption2` holds. -/
theorem Assumption2.of_lebesgueDensities (hd : 0 < d)
    (h0 : HasPDF rcl.X0 rcl.μ volume)
    (h0_pos : ∀ᵐ x ∂volume, 0 < pdf rcl.X0 rcl.μ volume x)
    (hi : ∀ i : Fin m, HasPDF (rcl.X i) rcl.μ volume) :
    rcl.Assumption2 := by
  have _ : IsAtomless (volume : Measure (Fin d → ℝ)) := isAtomless_volume_fin hd
  have hDX0_wd : rcl.DX0 = volume.withDensity (pdf rcl.X0 rcl.μ volume) := by
    rw [DX0_def]; exact map_eq_withDensity_pdf rcl.X0 rcl.μ volume
  have hDX0_ac : rcl.DX0 ≪ volume := by
    rw [hDX0_wd]; exact withDensity_absolutelyContinuous _ _
  have hvol_ac : volume ≪ rcl.DX0 := by
    rw [hDX0_wd]
    exact withDensity_absolutelyContinuous' (measurable_pdf rcl.X0 rcl.μ volume).aemeasurable
      (h0_pos.mono fun _ hx ↦ hx.ne')
  refine ⟨IsAtomless.of_absolutelyContinuous hDX0_ac, fun i ↦ ?_⟩
  have hDXi_wd : rcl.DX i = volume.withDensity (pdf (rcl.X i) rcl.μ volume) := by
    rw [DX_def]; exact map_eq_withDensity_pdf (rcl.X i) rcl.μ volume
  exact (hDXi_wd ▸ withDensity_absolutelyContinuous _ _).trans hvol_ac

/-- **Remark 1 (`article.tex:264–266`)**: Radon–Nikodym density weights
$w_i(\boldsymbol{x}) \triangleq
\frac{d\mathcal{D}_{\boldsymbol{X}_i}}{d\mathcal{D}_{\boldsymbol{X}_0}}(\boldsymbol{x}) \ge 0$. -/
noncomputable def rnWeight (i : Fin m) (x : Fin d → ℝ) : ℝ :=
  ((rcl.DX i).rnDeriv rcl.DX0 x).toReal

theorem rnWeight_def (i : Fin m) (x : Fin d → ℝ) :
    rcl.rnWeight i x = ((rcl.DX i).rnDeriv rcl.DX0 x).toReal := by rfl

/-- Remark 1 (`article.tex:265`): $w_i(\boldsymbol{x}) \ge 0$ everywhere. -/
theorem rnWeight_nonneg (i : Fin m) (x : Fin d → ℝ) : 0 ≤ rcl.rnWeight i x :=
  ENNReal.toReal_nonneg

/-- Remark 1 (`article.tex:265`): $w_i : \mathbb{R}^d \to \mathbb{R}$ is Borel measurable. -/
theorem measurable_rnWeight (i : Fin m) : Measurable (rcl.rnWeight i) :=
  ((rcl.DX i).measurable_rnDeriv rcl.DX0).ennreal_toReal

/-- Under `Assumption2`, $0 < w_i(\boldsymbol{x})$ holds $\mathcal{D}_{\boldsymbol{X}_i}$-a.e. -/
theorem ae_rnWeight_pos (hassu2 : rcl.Assumption2) (i : Fin m) :
    ∀ᵐ x ∂(rcl.DX i), 0 < rcl.rnWeight i x := by
  have : (rcl.DX i).HaveLebesgueDecomposition rcl.DX0 :=
    Measure.haveLebesgueDecomposition_of_finiteMeasure
  have hpos := Measure.rnDeriv_pos (hassu2.ac_DX i)
  have hlt : ∀ᵐ x ∂(rcl.DX i), (rcl.DX i).rnDeriv rcl.DX0 x < ∞ :=
    hassu2.ac_DX i ((rcl.DX i).rnDeriv_lt_top rcl.DX0)
  filter_upwards [hpos, hlt] with x hx_pos hx_lt
  rw [rnWeight_def]
  exact ENNReal.toReal_pos hx_pos.ne' hx_lt.ne

/-- Under `Assumption2`, $Z \in \mathcal{L}_1(\mathcal{D}_{\boldsymbol{X}_i})$ iff
$Z \cdot w_i \in \mathcal{L}_1(\mathcal{D}_{\boldsymbol{X}_0})$ (`article.tex:361`). -/
theorem integrable_mul_rnWeight_iff (hassu2 : rcl.Assumption2) (i : Fin m)
    (Z : (Fin d → ℝ) → ℝ) :
    Integrable (fun x ↦ Z x * rcl.rnWeight i x) rcl.DX0 ↔ Integrable Z (rcl.DX i) := by
  have : (rcl.DX i).HaveLebesgueDecomposition rcl.DX0 :=
    Measure.haveLebesgueDecomposition_of_finiteMeasure
  have hwd : rcl.DX0.withDensity ((rcl.DX i).rnDeriv rcl.DX0) = rcl.DX i :=
    Measure.withDensity_rnDeriv_eq (rcl.DX i) rcl.DX0 (hassu2.ac_DX i)
  rw [← hwd, integrable_withDensity_iff_integrable_smul'
    ((rcl.DX i).measurable_rnDeriv rcl.DX0) ((rcl.DX i).rnDeriv_lt_top rcl.DX0)]
  refine integrable_congr (Eventually.of_forall fun x ↦ ?_)
  simp [rnWeight_def, smul_eq_mul, mul_comm]

/-- Under `Assumption2`, $\int Z w_i\,d\mathcal{D}_{\boldsymbol{X}_0} =
\int Z\,d\mathcal{D}_{\boldsymbol{X}_i}$ (`article.tex:364`). -/
theorem integral_mul_rnWeight (hassu2 : rcl.Assumption2) (i : Fin m)
    (Z : (Fin d → ℝ) → ℝ) :
    ∫ x, Z x * rcl.rnWeight i x ∂rcl.DX0 = ∫ x, Z x ∂(rcl.DX i) := by
  have : (rcl.DX i).HaveLebesgueDecomposition rcl.DX0 :=
    Measure.haveLebesgueDecomposition_of_finiteMeasure
  have hwd : rcl.DX0.withDensity ((rcl.DX i).rnDeriv rcl.DX0) = rcl.DX i :=
    Measure.withDensity_rnDeriv_eq (rcl.DX i) rcl.DX0 (hassu2.ac_DX i)
  rw [← hwd, integral_withDensity_eq_integral_toReal_smul
    ((rcl.DX i).measurable_rnDeriv rcl.DX0) ((rcl.DX i).rnDeriv_lt_top rcl.DX0)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [rnWeight_def, smul_eq_mul, mul_comm]

/-- Parameterized objective posterior risk $F_0(\boldsymbol{z}, \boldsymbol{x})$
(`article.tex:304, 353`). -/
def F0 (z : Fin k → ℝ) (x : Fin d → ℝ) : ℝ := rcl.ρHat0.paramLoss rcl.ℓ0 z x

@[simp]
theorem F0_apply (z : Fin k → ℝ) (x : Fin d → ℝ) :
    rcl.F0 z x = rcl.ρHat0.paramLoss rcl.ℓ0 z x := by rfl

/-- Parameterized constraint posterior risk $F_i(\boldsymbol{z}, \boldsymbol{x})$
(`article.tex:304`). -/
def Fi (i : Fin m) (z : Fin k → ℝ) (x : Fin d → ℝ) : ℝ := (rcl.ρHat i).paramLoss (rcl.ℓ i) z x

@[simp]
theorem Fi_apply (i : Fin m) (z : Fin k → ℝ) (x : Fin d → ℝ) :
    rcl.Fi i z x = (rcl.ρHat i).paramLoss (rcl.ℓ i) z x := by rfl

/-- Radon–Nikodym reweighted constraint posterior risk $G_i(\boldsymbol{z}, \boldsymbol{x})
\triangleq F_i(\boldsymbol{z}, \boldsymbol{x}) w_i(\boldsymbol{x})$ (`article.tex:361`). -/
noncomputable def Gi (i : Fin m) (z : Fin k → ℝ) (x : Fin d → ℝ) : ℝ :=
  rcl.Fi i z x * rcl.rnWeight i x

@[simp]
theorem Gi_apply (i : Fin m) (z : Fin k → ℝ) (x : Fin d → ℝ) :
    rcl.Gi i z x = rcl.Fi i z x * rcl.rnWeight i x := by rfl

/-- **Assumption 3 (`\label{assumption: conditional risk measure}`, `article.tex:282–284`)**:
The policy space $\mathcal{F}$ is decomposable, and for every $\boldsymbol{f} \in \mathcal{F}$
and $i \in \mathbb{N}_m$, $\ell_i(\boldsymbol{f}(\bullet), \cdot) \in \mathcal{Z}_2^i$. -/
structure Assumption3 : Prop where
  /-- Decomposability of the policy space $\mathcal{F}$ (`article.tex:283`). -/
  decomposable_policySet : IsDecomposablePolicySet rcl.policySet
  /-- Joint data-space membership $\ell_0(\boldsymbol{f}(\bullet), \cdot) \in \mathcal{Z}_2^0$. -/
  mem_Z2_loss0 : ∀ ⦃f⦄, f ∈ rcl.policySet →
    (fun xy : (Fin d → ℝ) × ℝ ↦ rcl.ℓ0 (f xy.1, xy.2)) ∈ Z2Space rcl.D0 rcl.p'
  /-- Joint data-space membership $\ell_i(\boldsymbol{f}(\bullet), \cdot) \in \mathcal{Z}_2^i$. -/
  mem_Z2_loss : ∀ ⦃f⦄, f ∈ rcl.policySet → ∀ i : Fin m,
    (fun xy : (Fin d → ℝ) × ℝ ↦ rcl.ℓ i (f xy.1, xy.2)) ∈ Z2Space (rcl.D i) rcl.p'

/-- Under `Assumption3`, $\ell_0(\boldsymbol{f}(\bullet), \cdot) \in
\mathcal{L}_1(\mathcal{D}_0, \mathbb{R})$ for all $\boldsymbol{f} \in \mathcal{F}$. -/
theorem integrable_loss0 (hassu3 : rcl.Assumption3)
    {f : (Fin d → ℝ) → (Fin k → ℝ)} (hf : f ∈ rcl.policySet) :
    Integrable (fun xy : (Fin d → ℝ) × ℝ ↦ rcl.ℓ0 (f xy.1, xy.2)) rcl.D0 :=
  memLp_one_iff_integrable.mp
    ((mem_Z2Space_iff.mp (hassu3.mem_Z2_loss0 hf)).2.mono_exponent rcl.one_le_p')

/-- Under `Assumption3`, $\ell_i(\boldsymbol{f}(\bullet), \cdot) \in
\mathcal{L}_1(\mathcal{D}_i, \mathbb{R})$ for all $\boldsymbol{f} \in \mathcal{F}$. -/
theorem integrable_loss (hassu3 : rcl.Assumption3)
    {f : (Fin d → ℝ) → (Fin k → ℝ)} (hf : f ∈ rcl.policySet) (i : Fin m) :
    Integrable (fun xy : (Fin d → ℝ) × ℝ ↦ rcl.ℓ i (f xy.1, xy.2)) (rcl.D i) :=
  memLp_one_iff_integrable.mp
    ((mem_Z2Space_iff.mp (hassu3.mem_Z2_loss hf i)).2.mono_exponent rcl.one_le_p')

/-- Under `Assumption3`, $F_0(\boldsymbol{f}(\cdot), \cdot) \in
\mathcal{L}_1(\mathcal{D}_{\boldsymbol{X}_0}, \mathbb{R})$ (`article.tex:307, 361`). -/
theorem integrable_F0 (hassu3 : rcl.Assumption3)
    {f : (Fin d → ℝ) → (Fin k → ℝ)} (hf : f ∈ rcl.policySet) :
    Integrable (fun x ↦ rcl.F0 (f x) x) rcl.DX0 := by
  have hz2 := hassu3.mem_Z2_loss0 hf
  rw [D0_def] at hz2
  have hint := integrable_evalLoss_of_mapsZ2ToZ1On rcl.ρHat0_maps rcl.measurable_X0
    rcl.one_le_p ⟨f, hf, rfl⟩ hz2 (rcl.ρHat0_aem hf hz2)
  rw [← DX0_def] at hint
  simpa only [ConditionalRiskMapping.evalLoss_eq_paramLoss, F0_apply] using hint

/-- Under `Assumption3`, $F_i(\boldsymbol{f}(\cdot), \cdot) \in
\mathcal{L}_1(\mathcal{D}_{\boldsymbol{X}_i}, \mathbb{R})$ (`article.tex:307, 361`). -/
theorem integrable_Fi (hassu3 : rcl.Assumption3)
    {f : (Fin d → ℝ) → (Fin k → ℝ)} (hf : f ∈ rcl.policySet) (i : Fin m) :
    Integrable (fun x ↦ rcl.Fi i (f x) x) (rcl.DX i) := by
  have hz2 := hassu3.mem_Z2_loss hf i
  rw [D_def] at hz2
  have hint := integrable_evalLoss_of_mapsZ2ToZ1On (rcl.ρHat_maps i) (rcl.measurable_X i)
    rcl.one_le_p ⟨f, hf, rfl⟩ hz2 (rcl.ρHat_aem i hf hz2)
  rw [← DX_def] at hint
  simpa only [ConditionalRiskMapping.evalLoss_eq_paramLoss, Fi_apply] using hint

/-- Under `Assumption2` and `Assumption3`, $G_i(\boldsymbol{f}(\cdot), \cdot) \in
\mathcal{L}_1(\mathcal{D}_{\boldsymbol{X}_0}, \mathbb{R})$ (`article.tex:350, 361`). -/
theorem integrable_Gi (hassu2 : rcl.Assumption2) (hassu3 : rcl.Assumption3)
    {f : (Fin d → ℝ) → (Fin k → ℝ)} (hf : f ∈ rcl.policySet) (i : Fin m) :
    Integrable (fun x ↦ rcl.Gi i (f x) x) rcl.DX0 := by
  simpa only [Gi_apply] using
    (rcl.integrable_mul_rnWeight_iff hassu2 i (fun x ↦ rcl.Fi i (f x) x)).mpr
      (rcl.integrable_Fi hassu3 hf i)

end AssumptionsAndDensities

section ProblemReformulation

/-- Normalized quotient $Z(\boldsymbol{x}) / w_i(\boldsymbol{x})$ on $\{w_i > 0\}$ and $0$
elsewhere, transporting $Z \in \mathcal{L}_1(\mathcal{D}_{\boldsymbol{X}_0})$ to
$\mathcal{L}_1(\mathcal{D}_{\boldsymbol{X}_i})$. -/
noncomputable def divRnWeight (i : Fin m) (Z : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  if 0 < rcl.rnWeight i x then Z x / rcl.rnWeight i x else 0

theorem divRnWeight_def (i : Fin m) (Z : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    rcl.divRnWeight i Z x = if 0 < rcl.rnWeight i x then Z x / rcl.rnWeight i x else 0 := by rfl

/-- Pull back a dual risk envelope `env : RiskEnvelopeMeasure (rcl.DX i)` to
`RiskEnvelopeMeasure rcl.DX0` by clipping each $\zeta \in \mathbb{A}_i$ to $[-\gamma, \gamma]$
and masking to $\{w_i > 0\}$ (`article.tex:368–371`). -/
noncomputable def clipMaskedEnvelope (i : Fin m) (env : RiskEnvelopeMeasure (rcl.DX i)) :
    RiskEnvelopeMeasure rcl.DX0 where
  bound := env.bound
  bound_pos := env.bound_pos
  envelope := (fun ζ x ↦ if 0 < rcl.rnWeight i x then
    clipEnvelopeBound env.bound (ζ x) else 0) '' env.envelope
  envelope_nonempty := by
    obtain ⟨ζ₀, hζ₀⟩ := env.envelope_nonempty
    exact ⟨_, ζ₀, hζ₀, rfl⟩
  measurable_of_mem := by
    rintro _ ⟨ζ, hζ, rfl⟩
    exact ((continuous_clipEnvelopeBound env.bound).measurable.comp
      (env.measurable_of_mem hζ)).ite
      (measurableSet_lt measurable_const (rcl.measurable_rnWeight i)) measurable_const
  ae_abs_le_of_mem := by
    rintro _ ⟨ζ, _, rfl⟩
    refine Eventually.of_forall fun x ↦ ?_
    dsimp only; split_ifs
    · exact abs_clipEnvelopeBound_le env.bound_pos.le (ζ x)
    · simpa using env.bound_pos.le

@[simp]
theorem clipMaskedEnvelope_bound (i : Fin m) (env : RiskEnvelopeMeasure (rcl.DX i)) :
    (rcl.clipMaskedEnvelope i env).bound = env.bound := by rfl

@[simp]
theorem clipMaskedEnvelope_envelope (i : Fin m) (env : RiskEnvelopeMeasure (rcl.DX i)) :
    (rcl.clipMaskedEnvelope i env).envelope =
      (fun ζ x ↦ if 0 < rcl.rnWeight i x then
        clipEnvelopeBound env.bound (ζ x) else 0) '' env.envelope := by rfl

/-- Canonical clipped-masked dual risk envelope for $\widetilde{\rho}_i$. -/
noncomputable def rhoTildeEnvelopeMeas (i : Fin m) : RiskEnvelopeMeasure rcl.DX0 :=
  rcl.clipMaskedEnvelope i (rcl.ρ i).toRiskEnvelopeMeasure

/-- Pulled-back outer risk measure
$\widetilde{\rho}_i : \mathcal{L}_1(\mathcal{D}_{\boldsymbol{X}_0}, \mathbb{R}) \to \mathbb{R}$
(`article.tex:350, 361–371`), convex, lower semicontinuous, and positively homogeneous. -/
noncomputable def rhoTilde (i : Fin m) : ConvexLscPosHomRisk rcl.DX0 :=
  (rcl.rhoTildeEnvelopeMeas i).toConvexLscPosHomRisk

theorem rhoTilde_eval_eq_risk (i : Fin m) {Z : (Fin d → ℝ) → ℝ} (hZ : Integrable Z rcl.DX0) :
    (rcl.rhoTilde i).eval Z = (rcl.rhoTildeEnvelopeMeas i).risk Z :=
  (rcl.rhoTildeEnvelopeMeas i).toConvexLscPosHomRisk_eval hZ

/-- For $Z \in \mathcal{L}_1(\mathcal{D}_{\boldsymbol{X}_0})$, `rcl.divRnWeight i Z` belongs to
$\mathcal{L}_1(\mathcal{D}_{\boldsymbol{X}_i})$ under `Assumption2`. -/
theorem integrable_divRnWeight (hassu2 : rcl.Assumption2) (i : Fin m)
    {Z : (Fin d → ℝ) → ℝ} (hZ : Integrable Z rcl.DX0) :
    Integrable (rcl.divRnWeight i Z) (rcl.DX i) := by
  refine (rcl.integrable_mul_rnWeight_iff hassu2 i (rcl.divRnWeight i Z)).mp ?_
  have hS : MeasurableSet {x : Fin d → ℝ | 0 < rcl.rnWeight i x} :=
    measurableSet_lt measurable_const (rcl.measurable_rnWeight i)
  have heq : (fun x ↦ rcl.divRnWeight i Z x * rcl.rnWeight i x) =
      {x : Fin d → ℝ | 0 < rcl.rnWeight i x}.indicator Z := by
    ext x; rw [divRnWeight_def]
    by_cases hx : 0 < rcl.rnWeight i x
    · simp [hx, Set.indicator_of_mem, div_mul_cancel₀ _ hx.ne']
    · simp [hx, Set.indicator_of_notMem]
  rw [heq]; exact hZ.indicator hS

private theorem clipMaskedEnvelope_risk_eq_aux (hassu2 : rcl.Assumption2) (i : Fin m)
    (env : RiskEnvelopeMeasure (rcl.DX i))
    (hrep : ∀ W, Integrable W (rcl.DX i) → env.risk W = (rcl.ρ i).eval W)
    {Z : (Fin d → ℝ) → ℝ} (hZ : Integrable Z rcl.DX0) :
    (rcl.clipMaskedEnvelope i env).risk Z = (rcl.ρ i).eval (rcl.divRnWeight i Z) := by
  have hdiv := rcl.integrable_divRnWeight hassu2 i hZ
  rw [← hrep (rcl.divRnWeight i Z) hdiv, RiskEnvelopeMeasure.risk_def, RiskEnvelopeMeasure.risk_def]
  congr 1; ext v; simp only [mem_image, clipMaskedEnvelope_envelope]
  have hstep : ∀ ζ ∈ env.envelope,
      ∫ x, (if 0 < rcl.rnWeight i x then clipEnvelopeBound env.bound (ζ x) else 0) * Z x
        ∂rcl.DX0 =
      ∫ x, ζ x * rcl.divRnWeight i Z x ∂(rcl.DX i) := fun ζ hζ ↦ by
    have hpt : ∀ x, (if 0 < rcl.rnWeight i x then clipEnvelopeBound env.bound (ζ x) else 0) * Z x =
        (clipEnvelopeBound env.bound (ζ x) * rcl.divRnWeight i Z x) * rcl.rnWeight i x := by
      intro x; rw [divRnWeight_def]
      by_cases hx : 0 < rcl.rnWeight i x
      · simp [hx, mul_assoc, div_mul_cancel₀ _ hx.ne']
      · simp [hx]
    have hclip_eq : ∀ᵐ x ∂(rcl.DX i),
        clipEnvelopeBound env.bound (ζ x) * rcl.divRnWeight i Z x =
          ζ x * rcl.divRnWeight i Z x := by
      filter_upwards [env.ae_abs_le_of_mem hζ] with x hx
      rw [clipEnvelopeBound_eq_self hx]
    simp_rw [hpt]
    rw [rcl.integral_mul_rnWeight hassu2 i, integral_congr_ae hclip_eq]
  exact ⟨fun ⟨_, ⟨ζ, hζ, rfl⟩, hy⟩ ↦ ⟨ζ, hζ, (hstep ζ hζ).symm.trans hy⟩,
    fun ⟨ζ, hζ, hy⟩ ↦ ⟨_, ⟨ζ, hζ, rfl⟩, (hstep ζ hζ).trans hy⟩⟩

/-- **Universal envelope representation for $\widetilde{\rho}_i$ (`article.tex:361–371`)**:
under `Assumption2`, for *any* `env : RiskEnvelopeMeasure (rcl.DX i)` representing `rcl.ρ i`
and *any* $Z \in \mathcal{L}_1(\mathcal{D}_{\boldsymbol{X}_0}, \mathbb{R})$,
`(rcl.clipMaskedEnvelope i env).risk Z = (rcl.ρ i).eval (rcl.divRnWeight i Z) =
(rcl.rhoTilde i).eval Z`. -/
theorem clipMaskedEnvelope_risk_eq (hassu2 : rcl.Assumption2) (i : Fin m)
    (env : RiskEnvelopeMeasure (rcl.DX i))
    (hrep : ∀ W, Integrable W (rcl.DX i) → env.risk W = (rcl.ρ i).eval W)
    {Z : (Fin d → ℝ) → ℝ} (hZ : Integrable Z rcl.DX0) :
    Integrable (rcl.divRnWeight i Z) (rcl.DX i) ∧
      (rcl.clipMaskedEnvelope i env).risk Z = (rcl.ρ i).eval (rcl.divRnWeight i Z) ∧
      (rcl.clipMaskedEnvelope i env).risk Z = (rcl.rhoTilde i).eval Z := by
  have hdiv := rcl.integrable_divRnWeight hassu2 i hZ
  have heq := rcl.clipMaskedEnvelope_risk_eq_aux hassu2 i env hrep hZ
  have heq0 := rcl.clipMaskedEnvelope_risk_eq_aux hassu2 i (rcl.ρ i).toRiskEnvelopeMeasure
    (fun _ hW ↦ (rcl.ρ i).toRiskEnvelopeMeasure_risk hW) hZ
  change (rcl.rhoTildeEnvelopeMeas i).risk Z = (rcl.ρ i).eval (rcl.divRnWeight i Z) at heq0
  rw [← rcl.rhoTilde_eval_eq_risk i hZ] at heq0
  exact ⟨hdiv, heq, heq.trans heq0.symm⟩

/-- **Key Theorem 2 identity (`article.tex:361–371`)**: under `Assumption2`, for every
$Z \in \mathcal{L}_1(\mathcal{D}_{\boldsymbol{X}_i}, \mathbb{R})$,
$\widetilde{\rho}_i(Z w_i) = \rho_i(Z)$. -/
theorem rhoTilde_eval_mul_rnWeight (hassu2 : rcl.Assumption2) (i : Fin m)
    {Z : (Fin d → ℝ) → ℝ} (hZ : Integrable Z (rcl.DX i)) :
    (rcl.rhoTilde i).eval (fun x ↦ Z x * rcl.rnWeight i x) = (rcl.ρ i).eval Z := by
  have hZw : Integrable (fun x ↦ Z x * rcl.rnWeight i x) rcl.DX0 :=
    (rcl.integrable_mul_rnWeight_iff hassu2 i Z).mpr hZ
  have hrep := rcl.clipMaskedEnvelope_risk_eq hassu2 i (rcl.ρ i).toRiskEnvelopeMeasure
    (fun _ hW ↦ (rcl.ρ i).toRiskEnvelopeMeasure_risk hW) hZw
  rw [hrep.2.2.symm.trans hrep.2.1]
  have hae : rcl.divRnWeight i (fun x ↦ Z x * rcl.rnWeight i x) =ᵐ[rcl.μ.map (rcl.X i)] Z := by
    rw [← DX_def]
    filter_upwards [rcl.ae_rnWeight_pos hassu2 i] with x hx
    rw [divRnWeight_def]; simp [hx, mul_div_cancel_right₀ _ hx.ne']
  exact (rcl.ρ i).eval_congr_ae hae

/-- **Equation (`article.tex:363–367`)**: under `Assumption2` and `Assumption3`,
$\widetilde{\rho}_i(G_i(\boldsymbol{f}(\boldsymbol{X}_0), \boldsymbol{X}_0)) =
\rho_i(F_i(\boldsymbol{f}(\boldsymbol{X}_i), \boldsymbol{X}_i))$. -/
theorem rhoTilde_Gi_eq_rho_Fi (hassu2 : rcl.Assumption2) (hassu3 : rcl.Assumption3)
    {f : (Fin d → ℝ) → (Fin k → ℝ)} (hf : f ∈ rcl.policySet) (i : Fin m) :
    (rcl.rhoTilde i).eval (fun x ↦ rcl.Gi i (f x) x) =
      (rcl.ρ i).eval (fun x ↦ rcl.Fi i (f x) x) := by
  simpa only [Gi_apply] using
    rcl.rhoTilde_eval_mul_rnWeight hassu2 i (rcl.integrable_Fi hassu3 hf i)

/-- Objective functional of `(RCL)` (`\eqref{eq:RCLearning}`, `article.tex:275`). -/
noncomputable def objectiveRCL (f : (Fin d → ℝ) → (Fin k → ℝ)) : ℝ :=
  rcl.ρ0.eval (fun x ↦ rcl.ρHat0.evalLoss rcl.ℓ0 f x)

theorem objectiveRCL_def (f : (Fin d → ℝ) → (Fin k → ℝ)) :
    rcl.objectiveRCL f = rcl.ρ0.eval (fun x ↦ rcl.ρHat0.evalLoss rcl.ℓ0 f x) := by rfl

/-- Constraint functional of `(RCL)` (`\eqref{eq:RCLearning}`, `article.tex:276`). -/
noncomputable def constraintRCL (f : (Fin d → ℝ) → (Fin k → ℝ)) (i : Fin m) : ℝ :=
  (rcl.ρ i).eval (fun x ↦ (rcl.ρHat i).evalLoss (rcl.ℓ i) f x)

theorem constraintRCL_def (f : (Fin d → ℝ) → (Fin k → ℝ)) (i : Fin m) :
    rcl.constraintRCL f i = (rcl.ρ i).eval (fun x ↦ (rcl.ρHat i).evalLoss (rcl.ℓ i) f x) := by rfl

/-- Objective functional of `(RCL0)` (`\eqref{eq:RCLearning0}`, `article.tex:353`). -/
noncomputable def objectiveRCL0 (f : (Fin d → ℝ) → (Fin k → ℝ)) : ℝ :=
  rcl.ρ0.eval (fun x ↦ rcl.F0 (f x) x)

theorem objectiveRCL0_def (f : (Fin d → ℝ) → (Fin k → ℝ)) :
    rcl.objectiveRCL0 f = rcl.ρ0.eval (fun x ↦ rcl.F0 (f x) x) := by rfl

/-- Constraint functional of `(RCL0)` (`\eqref{eq:RCLearning0}`, `article.tex:354`). -/
noncomputable def constraintRCL0 (f : (Fin d → ℝ) → (Fin k → ℝ)) (i : Fin m) : ℝ :=
  (rcl.rhoTilde i).eval (fun x ↦ rcl.Gi i (f x) x)

theorem constraintRCL0_def (f : (Fin d → ℝ) → (Fin k → ℝ)) (i : Fin m) :
    rcl.constraintRCL0 f i = (rcl.rhoTilde i).eval (fun x ↦ rcl.Gi i (f x) x) := by rfl

/-- Primal feasibility in `(RCL)` (`\eqref{eq:RCLearning}`, `article.tex:275–277`). -/
def IsFeasibleRCL (f : (Fin d → ℝ) → (Fin k → ℝ)) : Prop :=
  f ∈ rcl.policySet ∧ ∀ i : Fin m, rcl.constraintRCL f i ≤ rcl.c i

theorem isFeasibleRCL_def (f : (Fin d → ℝ) → (Fin k → ℝ)) :
    rcl.IsFeasibleRCL f =
      (f ∈ rcl.policySet ∧ ∀ i : Fin m, rcl.constraintRCL f i ≤ rcl.c i) := by rfl

@[simp]
theorem isFeasibleRCL_iff {f : (Fin d → ℝ) → (Fin k → ℝ)} :
    rcl.IsFeasibleRCL f ↔
      f ∈ rcl.policySet ∧ ∀ i : Fin m, rcl.constraintRCL f i ≤ rcl.c i := by rfl

/-- Primal feasibility in `(RCL0)` (`\eqref{eq:RCLearning0}`, `article.tex:353–355`). -/
def IsFeasibleRCL0 (f : (Fin d → ℝ) → (Fin k → ℝ)) : Prop :=
  f ∈ rcl.policySet ∧ ∀ i : Fin m, rcl.constraintRCL0 f i ≤ rcl.c i

theorem isFeasibleRCL0_def (f : (Fin d → ℝ) → (Fin k → ℝ)) :
    rcl.IsFeasibleRCL0 f =
      (f ∈ rcl.policySet ∧ ∀ i : Fin m, rcl.constraintRCL0 f i ≤ rcl.c i) := by rfl

@[simp]
theorem isFeasibleRCL0_iff {f : (Fin d → ℝ) → (Fin k → ℝ)} :
    rcl.IsFeasibleRCL0 f ↔
      f ∈ rcl.policySet ∧ ∀ i : Fin m, rcl.constraintRCL0 f i ≤ rcl.c i := by rfl

/-- Primal optimal value $\mathsf{P}^*_{\mathrm{RCL}}$ of `(RCL)` (`\eqref{eq:RCLearning}`). -/
noncomputable def primalOptValRCL : ℝ := sInf (rcl.objectiveRCL '' {f | rcl.IsFeasibleRCL f})

theorem primalOptValRCL_def :
    rcl.primalOptValRCL = sInf (rcl.objectiveRCL '' {f | rcl.IsFeasibleRCL f}) := by rfl

/-- Primal optimal value $\mathsf{P}^*_{\mathrm{RCL0}}$ of `(RCL0)` (`\eqref{eq:RCLearning0}`). -/
noncomputable def primalOptValRCL0 : ℝ := sInf (rcl.objectiveRCL0 '' {f | rcl.IsFeasibleRCL0 f})

theorem primalOptValRCL0_def :
    rcl.primalOptValRCL0 = sInf (rcl.objectiveRCL0 '' {f | rcl.IsFeasibleRCL0 f}) := by rfl

/-- Lagrangian of `(RCL)` (`\eqref{eq:RCLearning}`) for minimization. -/
noncomputable def lagrangianRCL (f : (Fin d → ℝ) → (Fin k → ℝ)) (lam : Fin m → ℝ) : ℝ :=
  rcl.objectiveRCL f + ∑ i : Fin m, lam i * (rcl.constraintRCL f i - rcl.c i)

theorem lagrangianRCL_def (f : (Fin d → ℝ) → (Fin k → ℝ)) (lam : Fin m → ℝ) :
    rcl.lagrangianRCL f lam =
      rcl.objectiveRCL f + ∑ i : Fin m, lam i * (rcl.constraintRCL f i - rcl.c i) := by rfl

/-- Lagrangian of `(RCL0)` (`\eqref{eq:RCLearning0}`) for minimization. -/
noncomputable def lagrangianRCL0 (f : (Fin d → ℝ) → (Fin k → ℝ)) (lam : Fin m → ℝ) : ℝ :=
  rcl.objectiveRCL0 f + ∑ i : Fin m, lam i * (rcl.constraintRCL0 f i - rcl.c i)

theorem lagrangianRCL0_def (f : (Fin d → ℝ) → (Fin k → ℝ)) (lam : Fin m → ℝ) :
    rcl.lagrangianRCL0 f lam =
      rcl.objectiveRCL0 f + ∑ i : Fin m, lam i * (rcl.constraintRCL0 f i - rcl.c i) := by rfl

/-- Dual function $d_{\mathrm{RCL}}(\boldsymbol{\lambda}) =
\inf_{\boldsymbol{f} \in \mathcal{F}} L_{\mathrm{RCL}}(\boldsymbol{f}, \boldsymbol{\lambda})$. -/
noncomputable def dualFunRCL (lam : Fin m → ℝ) : ℝ :=
  sInf ((fun f ↦ rcl.lagrangianRCL f lam) '' rcl.policySet)

theorem dualFunRCL_def (lam : Fin m → ℝ) :
    rcl.dualFunRCL lam = sInf ((fun f ↦ rcl.lagrangianRCL f lam) '' rcl.policySet) := by rfl

/-- Dual function $d_{\mathrm{RCL0}}(\boldsymbol{\lambda}) =
\inf_{\boldsymbol{f} \in \mathcal{F}} L_{\mathrm{RCL0}}(\boldsymbol{f}, \boldsymbol{\lambda})$. -/
noncomputable def dualFunRCL0 (lam : Fin m → ℝ) : ℝ :=
  sInf ((fun f ↦ rcl.lagrangianRCL0 f lam) '' rcl.policySet)

theorem dualFunRCL0_def (lam : Fin m → ℝ) :
    rcl.dualFunRCL0 lam = sInf ((fun f ↦ rcl.lagrangianRCL0 f lam) '' rcl.policySet) := by rfl

/-- Dual optimal value $\mathsf{D}^*_{\mathrm{RCL}}$ over $\boldsymbol{\lambda} \ge \mathbf{0}$. -/
noncomputable def dualOptValRCL : ℝ :=
  sSup (rcl.dualFunRCL '' {lam : Fin m → ℝ |
    (∀ i, 0 ≤ lam i) ∧ BddBelow ((fun f ↦ rcl.lagrangianRCL f lam) '' rcl.policySet)})

theorem dualOptValRCL_def :
    rcl.dualOptValRCL = sSup (rcl.dualFunRCL '' {lam : Fin m → ℝ |
      (∀ i, 0 ≤ lam i) ∧ BddBelow ((fun f ↦ rcl.lagrangianRCL f lam) '' rcl.policySet)}) := by rfl

/-- Dual optimal value $\mathsf{D}^*_{\mathrm{RCL0}}$ over $\boldsymbol{\lambda} \ge \mathbf{0}$. -/
noncomputable def dualOptValRCL0 : ℝ :=
  sSup (rcl.dualFunRCL0 '' {lam : Fin m → ℝ |
    (∀ i, 0 ≤ lam i) ∧ BddBelow ((fun f ↦ rcl.lagrangianRCL0 f lam) '' rcl.policySet)})

theorem dualOptValRCL0_def :
    rcl.dualOptValRCL0 = sSup (rcl.dualFunRCL0 '' {lam : Fin m → ℝ |
      (∀ i, 0 ≤ lam i) ∧ BddBelow ((fun f ↦ rcl.lagrangianRCL0 f lam) '' rcl.policySet)}) := by
  rfl

/-- By the substitution rule (`article.tex:303–306`), the objectives of `(RCL)` and `(RCL0)`
coincide for every policy $\boldsymbol{f}$. -/
@[simp]
theorem objectiveRCL0_eq_objectiveRCL (f : (Fin d → ℝ) → (Fin k → ℝ)) :
    rcl.objectiveRCL0 f = rcl.objectiveRCL f := by
  rw [objectiveRCL0_def, objectiveRCL_def]
  simp only [F0_apply, ConditionalRiskMapping.evalLoss_eq_paramLoss]

/-- **Theorem 2 (`\label{thm: problem reformulation}`, `article.tex:349–372`)**:
Under `Assumption2` and `Assumption3`, `rcl.rhoTilde i` and `rcl.Gi i` reformulate `(RCL)`
(`\eqref{eq:RCLearning}`) into `(RCL0)` (`\eqref{eq:RCLearning0}`) with identical feasible sets,
Lagrangians, dual functions, primal optima, and dual optima. -/
theorem thm_problem_reformulation (hassu2 : rcl.Assumption2) (hassu3 : rcl.Assumption3) :
    (∀ f ∈ rcl.policySet, ∀ i : Fin m, Integrable (fun x ↦ rcl.Gi i (f x) x) rcl.DX0) ∧
    (∀ f ∈ rcl.policySet, ∀ i : Fin m, rcl.constraintRCL0 f i = rcl.constraintRCL f i) ∧
    (∀ f, rcl.IsFeasibleRCL0 f ↔ rcl.IsFeasibleRCL f) ∧
    (∀ f ∈ rcl.policySet, ∀ lam : Fin m → ℝ,
      rcl.lagrangianRCL0 f lam = rcl.lagrangianRCL f lam) ∧
    (∀ lam : Fin m → ℝ, rcl.dualFunRCL0 lam = rcl.dualFunRCL lam) ∧
    rcl.primalOptValRCL0 = rcl.primalOptValRCL ∧
    rcl.dualOptValRCL0 = rcl.dualOptValRCL := by
  have hGi : ∀ f ∈ rcl.policySet, ∀ i : Fin m,
      Integrable (fun x ↦ rcl.Gi i (f x) x) rcl.DX0 :=
    fun f hf i ↦ rcl.integrable_Gi hassu2 hassu3 hf i
  have hConstr : ∀ f ∈ rcl.policySet, ∀ i : Fin m,
      rcl.constraintRCL0 f i = rcl.constraintRCL f i := fun f hf i ↦ by
    rw [constraintRCL0_def, constraintRCL_def, rcl.rhoTilde_Gi_eq_rho_Fi hassu2 hassu3 hf i]
    simp only [Fi_apply, ConditionalRiskMapping.evalLoss_eq_paramLoss]
  have hFeas : ∀ f, rcl.IsFeasibleRCL0 f ↔ rcl.IsFeasibleRCL f := fun f ↦ by
    rw [isFeasibleRCL0_iff, isFeasibleRCL_iff]
    exact and_congr_right fun hf ↦ forall_congr' fun i ↦ by rw [hConstr f hf i]
  have hLag : ∀ f ∈ rcl.policySet, ∀ lam : Fin m → ℝ,
      rcl.lagrangianRCL0 f lam = rcl.lagrangianRCL f lam := fun f hf lam ↦ by
    rw [lagrangianRCL0_def, lagrangianRCL_def, rcl.objectiveRCL0_eq_objectiveRCL f]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [hConstr f hf i]
  have hLagImg : ∀ lam : Fin m → ℝ,
      (fun f ↦ rcl.lagrangianRCL0 f lam) '' rcl.policySet =
        (fun f ↦ rcl.lagrangianRCL f lam) '' rcl.policySet :=
    fun lam ↦ image_congr (fun f hf ↦ hLag f hf lam)
  have hDualFun : ∀ lam : Fin m → ℝ, rcl.dualFunRCL0 lam = rcl.dualFunRCL lam := fun lam ↦ by
    rw [dualFunRCL0_def, dualFunRCL_def, hLagImg lam]
  have hPrimalOpt : rcl.primalOptValRCL0 = rcl.primalOptValRCL := by
    rw [primalOptValRCL0_def, primalOptValRCL_def]; congr 1; ext v
    simp only [mem_image, Set.mem_ofPred, objectiveRCL0_eq_objectiveRCL, hFeas]
  have hDualOpt : rcl.dualOptValRCL0 = rcl.dualOptValRCL := by
    rw [dualOptValRCL0_def, dualOptValRCL_def]; congr 1; ext v
    simp only [mem_image, Set.mem_ofPred, hDualFun, hLagImg]
  exact ⟨hGi, hConstr, hFeas, hLag, hDualFun, hPrimalOpt, hDualOpt⟩

end ProblemReformulation

end RiskConstrainedLearning

end LearningProblemSetup

end Papers.arxiv_2312_01110
