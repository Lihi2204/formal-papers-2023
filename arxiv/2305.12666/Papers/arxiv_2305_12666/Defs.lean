module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyan Li, Ryo Ikehata, "Fast energy decay
   for wave equation with a monotone potential and an effective damping", arXiv:2305.12666,
   https://arxiv.org/abs/2305.12666. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiaoyan Li and Ryo Ikehata,
"Fast energy decay for wave equation with a monotone potential and an effective damping",
arXiv:2305.12666 (v1), https://arxiv.org/abs/2305.12666.
Original paper copyright (c) 2023 Xiaoyan Li and Ryo Ikehata, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2305_12666/README.md.
-/

public import PaperLib.Analysis.Sobolev.RealLineH2
public import Mathlib.Analysis.Distribution.TestFunction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Definitions and Standing Hypotheses for 1D Damped Wave Equations with Monotone Potential

Canonical Sobolev carriers, standing hypotheses `(A.1)` and `(A.2)`, benchmark potential and
damping examples, compact initial-support condition `(1.2)`, distributional weak-solution
formulation of the Cauchy problem `(1.1)`, and total energy functional `(1.3)` for the
one-dimensional damped wave equation with potential
`u_{tt} - u_{xx} + V(x) u + a(x) u_t = 0` on `(0, ∞) × ℝ`.

## Main declarations

* `Papers.arxiv_2305_12666.h1ToBCFL`: continuous linear Morrey embedding `H¹(ℝ) →L[ℝ] (ℝ →ᵇ ℝ)`
  giving the unique bounded continuous representative of each `u ∈ H¹(ℝ)`.
* `Papers.arxiv_2305_12666.IsEffectiveDamping`: hypothesis `(A.1)` on the space-dependent damping
  `a : ℝ → ℝ` with decay exponent `0 ≤ α ≤ 1` and lower constant `0 < a₁`.
* `Papers.arxiv_2305_12666.IsMonotonePotential`: hypothesis `(A.2)` on the bounded `C¹(ℝ)`
  potential `V : ℝ → ℝ` satisfying `V(x) > 0` and `x V'(x) ≤ 0` on `ℝ`.
* `Papers.arxiv_2305_12666.isMonotonePotential_gaussian`,
  `Papers.arxiv_2305_12666.isMonotonePotential_algebraic`,
  `Papers.arxiv_2305_12666.isMonotonePotential_const`: verification of `(A.2)` on the three
  Section 1 benchmark potentials `V₀ exp(-x²)`, `V₀ (1 + x²)^{-μ/2}`, and `V₀`.
* `Papers.arxiv_2305_12666.isEffectiveDamping_invOneAddAbsPow`: verification of `(A.1)` on
  `a₁ / (1 + |x|)^α`.
* `Papers.arxiv_2305_12666.HasInitialSupportInBall`: compact initial-support hypothesis `(1.2)`
  on `[u₀, u₁]`.
* `Papers.arxiv_2305_12666.spacetimeHalfPlane`: open spacetime half-plane `(0, ∞) × ℝ`.
* `Papers.arxiv_2305_12666.waveTimeDeriv`: right-hand `L²(ℝ)` time derivative on `[0, ∞)`.
* `Papers.arxiv_2305_12666.IsWeakDampedWaveSol`: weak solution in
  `C([0, ∞); H¹(ℝ)) ∩ C¹([0, ∞); L²(ℝ))` of the Cauchy problem `(1.1)`.
* `Papers.arxiv_2305_12666.dampedWaveEnergy`: total energy functional `E(t)` `(1.3)`.

## Source correspondence

* `main.tex` (`arXiv:2305.12666v1`, Section 1):
  - Cauchy problem `(1.1)`: `IsWeakDampedWaveSol`, `waveTimeDeriv`,
    `spacetimeHalfPlane`.
  - Initial-support condition `(1.2)`: `HasInitialSupportInBall`.
  - Total energy `(1.3)`: `dampedWaveEnergy`, `dampedWaveEnergy_eq_norm_sqrt_sq`.
  - Model damping `(1.5)` and Hypothesis `(A.1)`: `IsEffectiveDamping`,
    `isEffectiveDamping_invOneAddAbsPow`.
  - Hypothesis `(A.2)` and Section 1 Examples (line 222): `IsMonotonePotential`,
    `isMonotonePotential_gaussian`, `isMonotonePotential_algebraic`,
    `isMonotonePotential_const`.

## Formalization Notes

None in Section 1 definitions or hypotheses.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal InnerProductSpace NNReal
  Topology

namespace Papers.arxiv_2305_12666

open TauCeti

local instance instFactOneLeTwo : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

private lemma restrict_top_volume_real :
    (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = (volume : Measure ℝ) := by
  rw [Opens.coe_top, Measure.restrict_univ]

/-! ### Continuous representative on `H¹(ℝ)` and support characterizations -/

/-- Canonical continuous linear Morrey embedding `H¹(ℝ) →L[ℝ] (ℝ →ᵇ ℝ)` sending each Sobolev
class `u ∈ H¹(ℝ)` to its unique bounded continuous representative on `ℝ`. -/
def h1ToBCFL : W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] (ℝ →ᵇ ℝ) :=
  HolderSpace.toBoundedContinuousFunctionCLM.comp
    (W1p.morreyEmbedding (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0))
      (by simp : (Module.finrank ℝ ℝ : ℝ≥0) < (2 : ℝ≥0)))

theorem h1ToBCFL_def :
    h1ToBCFL = HolderSpace.toBoundedContinuousFunctionCLM.comp
      (W1p.morreyEmbedding (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0))
        (by simp : (Module.finrank ℝ ℝ : ℝ≥0) < (2 : ℝ≥0))) := (rfl)

/-- `h1ToLInftyL` factors through `h1ToBCFL` followed by `BoundedContinuousFunction.toLpTop`. -/
theorem h1ToLInftyL_eq_toLpTop_h1ToBCFL (u : W1p (volume : Measure ℝ) ⊤ 2) :
    h1ToLInftyL u = BoundedContinuousFunction.toLpTop (volume : Measure ℝ) ℝ (h1ToBCFL u) := by
  let u' : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞) := u
  have h1 : h1ToLInftyL u = (BoundedContinuousFunction.toLpTop (volume : Measure ℝ) ℝ).comp
      (HolderSpace.toBoundedContinuousFunctionCLM.comp
        (W1p.morreyEmbedding (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0))
          (by simp : (Module.finrank ℝ ℝ : ℝ≥0) < (2 : ℝ≥0)))) u' := by
    rw [h1ToLInftyL_def]; rfl
  rw [h1, h1ToBCFL_def]; rfl

/-- The continuous representative `h1ToBCFL u` agrees almost everywhere with `h1ValueL u`. -/
theorem h1ToBCFL_ae_eq (u : W1p (volume : Measure ℝ) ⊤ 2) :
    (h1ToBCFL u : ℝ → ℝ) =ᵐ[volume] h1ValueL u := by
  have h1 := BoundedContinuousFunction.coeFn_toLpTop (volume : Measure ℝ) (𝕜 := ℝ) (h1ToBCFL u)
  rw [← h1ToLInftyL_eq_toLpTop_h1ToBCFL u] at h1
  exact h1.symm.trans (h1ToLInftyL_ae_eq u)

/-- `h1ToBCFL` is injective: the continuous representative uniquely determines `u ∈ H¹(ℝ)`. -/
theorem h1ToBCFL_injective : Function.Injective h1ToBCFL := fun u v h ↦
  h1ToLInftyL_injective <| by
    rw [h1ToLInftyL_eq_toLpTop_h1ToBCFL, h1ToLInftyL_eq_toLpTop_h1ToBCFL, h]

/-- Pointwise evaluation of `h1ToBCFL` as a continuous linear functional `H¹(ℝ) →L[ℝ] ℝ`. -/
def h1EvalCLM (x : ℝ) : W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] ℝ :=
  (BoundedContinuousFunction.evalCLM ℝ x).comp h1ToBCFL

theorem h1EvalCLM_def (x : ℝ) :
    h1EvalCLM x = (BoundedContinuousFunction.evalCLM ℝ x).comp h1ToBCFL := (rfl)

@[grind =] theorem h1EvalCLM_apply (x : ℝ) (u : W1p (volume : Measure ℝ) ⊤ 2) :
    h1EvalCLM x u = h1ToBCFL u x := (rfl)

/-- On any open set `U ⊆ ℝ`, almost-everywhere vanishing of `h1ValueL u` is equivalent to
everywhere pointwise vanishing of the continuous representative `h1ToBCFL u`. -/
theorem ae_h1ValueL_eq_zero_on_open_iff {U : Set ℝ} (hU : IsOpen U)
    (u : W1p (volume : Measure ℝ) ⊤ 2) :
    (∀ᵐ x ∂(volume : Measure ℝ), x ∈ U → h1ValueL u x = 0) ↔
      ∀ x ∈ U, h1ToBCFL u x = 0 := by
  constructor
  · intro hae x hx
    have hae_bcf : ∀ᵐ y ∂(volume : Measure ℝ), y ∈ U → h1ToBCFL u y = 0 := by
      filter_upwards [h1ToBCFL_ae_eq u, hae] with y hy1 hy2 hyU
      exact hy1.trans (hy2 hyU)
    by_contra hne
    have hopen : IsOpen (U ∩ {y : ℝ | h1ToBCFL u y ≠ 0}) :=
      hU.inter (isOpen_ne_fun (h1ToBCFL u).continuous continuous_const)
    have hpos : 0 < volume (U ∩ {y : ℝ | h1ToBCFL u y ≠ 0}) :=
      hopen.measure_pos volume ⟨x, hx, hne⟩
    have hzero : volume (U ∩ {y : ℝ | h1ToBCFL u y ≠ 0}) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae_bcf] with y hy ⟨hyU, hyne⟩
      exact hyne (hy hyU)
    exact hpos.ne' hzero
  · intro hpt
    filter_upwards [h1ToBCFL_ae_eq u] with x hx hxU
    exact hx.symm.trans (hpt x hxU)

/-- Pointwise vanishing of `h1ToBCFL u` outside `[-R, R]` forces almost-everywhere vanishing of
both `h1ValueL u` and the weak derivative `h1DerivL u` outside `[-R, R]`. -/
theorem ae_h1DerivL_eq_zero_of_forall_h1ToBCFL_eq_zero {R : ℝ}
    {u : W1p (volume : Measure ℝ) ⊤ 2} (hu : ∀ x : ℝ, R < |x| → h1ToBCFL u x = 0) :
    ∀ᵐ x ∂(volume : Measure ℝ), R < |x| → h1DerivL u x = 0 := by
  have hclosed : IsClosed {x : ℝ | |x| ≤ R} :=
    isClosed_le continuous_abs continuous_const
  have hval : ∀ᵐ x ∂(volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ),
      x ∉ {x : ℝ | |x| ≤ R} → W1p.value u x = 0 := by
    filter_upwards [(h1ToBCFL_ae_eq u).filter_mono (ae_mono restrict_top_volume_real.le)]
      with x hx hxnot
    have hgt : R < |x| := not_le.mp hxnot
    rw [← coeFn_h1ValueL, ← hx, hu x hgt]
  have hgrad := (W1p.gradient_ae_eq_zero_of_value_ae_eq_zero_of_isClosed hclosed hval).filter_mono
    (ae_mono restrict_top_volume_real.ge)
  filter_upwards [hgrad] with x hx hgt
  rw [coeFn_h1DerivL]
  exact hx (not_le.mpr hgt)

/-! ### Standing hypotheses `(A.1)` and `(A.2)` -/

/-- Hypothesis `(A.1)`: `a ∈ C(ℝ)`, `0 ≤ α ≤ 1`, `0 < a₁`, and there exists `a₂ > 0` such that
`a₁ / (1 + |x|) ^ α ≤ a x ≤ a₂ / (1 + |x|) ^ α` for all `x ∈ ℝ`. -/
def IsEffectiveDamping (a : ℝ → ℝ) (α a₁ : ℝ) : Prop :=
  Continuous a ∧ 0 ≤ α ∧ α ≤ 1 ∧ 0 < a₁ ∧
    ∃ a₂ : ℝ, 0 < a₂ ∧ ∀ x : ℝ,
      a₁ / (1 + |x|) ^ α ≤ a x ∧ a x ≤ a₂ / (1 + |x|) ^ α

theorem isEffectiveDamping_def (a : ℝ → ℝ) (α a₁ : ℝ) :
    IsEffectiveDamping a α a₁ =
      (Continuous a ∧ 0 ≤ α ∧ α ≤ 1 ∧ 0 < a₁ ∧
        ∃ a₂ : ℝ, 0 < a₂ ∧ ∀ x : ℝ,
          a₁ / (1 + |x|) ^ α ≤ a x ∧ a x ≤ a₂ / (1 + |x|) ^ α) := (rfl)

@[simp, grind =] theorem isEffectiveDamping_iff {a : ℝ → ℝ} {α a₁ : ℝ} :
    IsEffectiveDamping a α a₁ ↔
      Continuous a ∧ 0 ≤ α ∧ α ≤ 1 ∧ 0 < a₁ ∧
        ∃ a₂ : ℝ, 0 < a₂ ∧ ∀ x : ℝ,
          a₁ / (1 + |x|) ^ α ≤ a x ∧ a x ≤ a₂ / (1 + |x|) ^ α := Iff.rfl

/-- Continuity of `a` under `(A.1)`. -/
theorem IsEffectiveDamping.continuous {a : ℝ → ℝ} {α a₁ : ℝ}
    (ha : IsEffectiveDamping a α a₁) : Continuous a := ha.1

/-- Nonnegativity `0 ≤ α` under `(A.1)`. -/
theorem IsEffectiveDamping.alpha_nonneg {a : ℝ → ℝ} {α a₁ : ℝ}
    (ha : IsEffectiveDamping a α a₁) : 0 ≤ α := ha.2.1

/-- Upper exponent bound `α ≤ 1` under `(A.1)`. -/
theorem IsEffectiveDamping.alpha_le_one {a : ℝ → ℝ} {α a₁ : ℝ}
    (ha : IsEffectiveDamping a α a₁) : α ≤ 1 := ha.2.2.1

/-- Positivity `0 < a₁` under `(A.1)`. -/
theorem IsEffectiveDamping.a1_pos {a : ℝ → ℝ} {α a₁ : ℝ}
    (ha : IsEffectiveDamping a α a₁) : 0 < a₁ := ha.2.2.2.1

/-- Lower bound `a₁ / (1 + |x|) ^ α ≤ a x` under `(A.1)`. -/
theorem IsEffectiveDamping.lower_bound {a : ℝ → ℝ} {α a₁ : ℝ}
    (ha : IsEffectiveDamping a α a₁) (x : ℝ) :
    a₁ / (1 + |x|) ^ α ≤ a x :=
  (ha.2.2.2.2.choose_spec.2 x).1

/-- Strict positivity `0 < a x` on `ℝ` under `(A.1)`. -/
theorem IsEffectiveDamping.pos {a : ℝ → ℝ} {α a₁ : ℝ}
    (ha : IsEffectiveDamping a α a₁) (x : ℝ) : 0 < a x := by
  have hbase : 0 < (1 + |x|) ^ α := Real.rpow_pos_of_pos (by positivity) α
  exact (div_pos ha.a1_pos hbase).trans_le (ha.lower_bound x)

/-- Nonnegativity `0 ≤ a x` on `ℝ` under `(A.1)`. -/
theorem IsEffectiveDamping.nonneg {a : ℝ → ℝ} {α a₁ : ℝ}
    (ha : IsEffectiveDamping a α a₁) (x : ℝ) : 0 ≤ a x :=
  (ha.pos x).le

/-- Global uniform upper bound on `a` under `(A.1)`. -/
theorem IsEffectiveDamping.exists_uniform_bound {a : ℝ → ℝ} {α a₁ : ℝ}
    (ha : IsEffectiveDamping a α a₁) : ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, |a x| ≤ M := by
  obtain ⟨a₂, ha₂, hbd⟩ := ha.2.2.2.2
  refine ⟨a₂, ha₂, fun x ↦ ?_⟩
  rw [abs_of_nonneg (ha.nonneg x)]
  have h1 : (1 : ℝ) ≤ (1 + |x|) ^ α :=
    Real.one_le_rpow (by linarith [abs_nonneg x]) ha.alpha_nonneg
  exact (hbd x).2.trans (div_le_self ha₂.le h1)

/-- Bundled bounded continuous damping `a ∈ (ℝ →ᵇ ℝ)` under `(A.1)`. -/
def dampingBCF (a : ℝ → ℝ) {α a₁ : ℝ} (ha : IsEffectiveDamping a α a₁) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup a ha.continuous
    ha.exists_uniform_bound.choose (fun x ↦ ha.exists_uniform_bound.choose_spec.2 x)

@[simp, grind =] theorem dampingBCF_apply (a : ℝ → ℝ) {α a₁ : ℝ}
    (ha : IsEffectiveDamping a α a₁) (x : ℝ) : dampingBCF a ha x = a x := (rfl)

/-- Bundled `L^∞(ℝ)` representative of `a` under `(A.1)`. -/
def dampingLpTop (a : ℝ → ℝ) {α a₁ : ℝ} (ha : IsEffectiveDamping a α a₁) :
    Lp ℝ ⊤ (volume : Measure ℝ) :=
  BoundedContinuousFunction.toLpTop (volume : Measure ℝ) ℝ (dampingBCF a ha)

theorem dampingLpTop_def (a : ℝ → ℝ) {α a₁ : ℝ} (ha : IsEffectiveDamping a α a₁) :
    dampingLpTop a ha =
      BoundedContinuousFunction.toLpTop (volume : Measure ℝ) ℝ (dampingBCF a ha) := (rfl)

/-- Almost-everywhere evaluation of `dampingLpTop`. -/
theorem dampingLpTop_ae (a : ℝ → ℝ) {α a₁ : ℝ} (ha : IsEffectiveDamping a α a₁) :
    (dampingLpTop a ha : ℝ → ℝ) =ᵐ[volume] a :=
  BoundedContinuousFunction.coeFn_toLpTop (volume : Measure ℝ) (𝕜 := ℝ) (dampingBCF a ha)

/-- Pointwise bound `a x ≤ ‖dampingBCF a ha‖` (`a(x) ≤ ‖a‖_∞`) under `(A.1)`. -/
theorem apply_le_norm_dampingBCF {a : ℝ → ℝ} {α a₁ : ℝ} (ha : IsEffectiveDamping a α a₁)
    (x : ℝ) : a x ≤ ‖dampingBCF a ha‖ :=
  (le_abs_self _).trans (BoundedContinuousFunction.norm_coe_le_norm (dampingBCF a ha) x)

/-- Strict positivity `0 < ‖dampingBCF a ha‖` (`0 < ‖a‖_∞`) under `(A.1)`. -/
theorem norm_dampingBCF_pos {a : ℝ → ℝ} {α a₁ : ℝ} (ha : IsEffectiveDamping a α a₁) :
    0 < ‖dampingBCF a ha‖ :=
  (ha.pos 0).trans_le (apply_le_norm_dampingBCF ha 0)

/-- Canonical model damping `a(x) = a₁ / (1 + |x|) ^ α` from `(1.5)` satisfies `(A.1)`. -/
theorem isEffectiveDamping_invOneAddAbsPow {α a₁ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (ha₁ : 0 < a₁) :
    IsEffectiveDamping (fun x ↦ a₁ / (1 + |x|) ^ α) α a₁ := by
  refine ⟨?_, hα0, hα1, ha₁, a₁, ha₁, fun x ↦ ⟨le_rfl, le_rfl⟩⟩
  refine continuous_const.div ?_ (fun x ↦ (Real.rpow_pos_of_pos (by positivity) α).ne')
  exact (continuous_const.add continuous_abs).rpow_const (fun x ↦ Or.inr hα0)

/-- Hypothesis `(A.2)`: `V ∈ C¹(ℝ)` is bounded on `ℝ` and satisfies `0 < V x` and
`x * deriv V x ≤ 0` for all `x ∈ ℝ`. -/
def IsMonotonePotential (V : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 V ∧ Bornology.IsBounded (Set.range V) ∧
    (∀ x : ℝ, 0 < V x) ∧ ∀ x : ℝ, x * deriv V x ≤ 0

theorem isMonotonePotential_def (V : ℝ → ℝ) :
    IsMonotonePotential V =
      (ContDiff ℝ 1 V ∧ Bornology.IsBounded (Set.range V) ∧
        (∀ x : ℝ, 0 < V x) ∧ ∀ x : ℝ, x * deriv V x ≤ 0) := (rfl)

@[simp, grind =] theorem isMonotonePotential_iff {V : ℝ → ℝ} :
    IsMonotonePotential V ↔
      ContDiff ℝ 1 V ∧ Bornology.IsBounded (Set.range V) ∧
        (∀ x : ℝ, 0 < V x) ∧ ∀ x : ℝ, x * deriv V x ≤ 0 := Iff.rfl

/-- `C¹(ℝ)` regularity of `V` under `(A.2)`. -/
theorem IsMonotonePotential.contDiff {V : ℝ → ℝ} (hV : IsMonotonePotential V) :
    ContDiff ℝ 1 V := hV.1

/-- Continuity of `V` under `(A.2)`. -/
theorem IsMonotonePotential.continuous {V : ℝ → ℝ} (hV : IsMonotonePotential V) :
    Continuous V := hV.contDiff.continuous

/-- Everywhere differentiability of `V` under `(A.2)`, guarding `deriv V`. -/
theorem IsMonotonePotential.differentiable {V : ℝ → ℝ} (hV : IsMonotonePotential V) :
    Differentiable ℝ V := hV.contDiff.differentiable one_ne_zero

/-- Strict positivity `0 < V x` under `(A.2)`. -/
theorem IsMonotonePotential.pos {V : ℝ → ℝ} (hV : IsMonotonePotential V) (x : ℝ) :
    0 < V x := hV.2.2.1 x

/-- Nonnegativity `0 ≤ V x` under `(A.2)`. -/
theorem IsMonotonePotential.nonneg {V : ℝ → ℝ} (hV : IsMonotonePotential V) (x : ℝ) :
    0 ≤ V x := (hV.pos x).le

/-- Radial monotonicity `x * deriv V x ≤ 0` under `(A.2)`. -/
theorem IsMonotonePotential.mul_deriv_nonpos {V : ℝ → ℝ} (hV : IsMonotonePotential V)
    (x : ℝ) : x * deriv V x ≤ 0 := hV.2.2.2 x

/-- Uniform bound on `V` extracted from `Bornology.IsBounded (Set.range V)`. -/
theorem IsMonotonePotential.exists_uniform_bound {V : ℝ → ℝ} (hV : IsMonotonePotential V) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, |V x| ≤ M := by
  obtain ⟨C, hC⟩ := hV.2.1.subset_closedBall 0
  refine ⟨max C 1, by positivity, fun x ↦ ?_⟩
  have hx : V x ∈ Metric.closedBall (0 : ℝ) C := hC ⟨x, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx
  exact hx.trans (le_max_left C 1)

/-- Strict positive uniform lower bound on `V` over any compact interval `[-R, R]`. -/
theorem IsMonotonePotential.exists_pos_lower_bound_on_closedBall {V : ℝ → ℝ}
    (hV : IsMonotonePotential V) (R : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, |x| ≤ R → c ≤ V x := by
  rcases lt_or_ge R 0 with hR | hR
  · exact ⟨1, one_pos, fun x hx ↦ absurd (abs_nonneg x) (not_le.mpr (hx.trans_lt hR))⟩
  · have hK : IsCompact (Icc (-R) R) := isCompact_Icc
    have hne : (Icc (-R) R).Nonempty := ⟨0, by linarith, by linarith⟩
    obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hV.continuous.continuousOn
    refine ⟨V x₀, hV.pos x₀, fun x hx ↦ hmin (abs_le.mp hx)⟩

/-- Bundled bounded continuous potential `V ∈ (ℝ →ᵇ ℝ)` under `(A.2)`. -/
def potentialBCF (V : ℝ → ℝ) (hV : IsMonotonePotential V) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup V hV.continuous
    hV.exists_uniform_bound.choose (fun x ↦ hV.exists_uniform_bound.choose_spec.2 x)

@[simp, grind =] theorem potentialBCF_apply (V : ℝ → ℝ) (hV : IsMonotonePotential V) (x : ℝ) :
    potentialBCF V hV x = V x := (rfl)

/-- Bundled `L^∞(ℝ)` representative of `V` under `(A.2)`. -/
def potentialLpTop (V : ℝ → ℝ) (hV : IsMonotonePotential V) : Lp ℝ ⊤ (volume : Measure ℝ) :=
  BoundedContinuousFunction.toLpTop (volume : Measure ℝ) ℝ (potentialBCF V hV)

theorem potentialLpTop_def (V : ℝ → ℝ) (hV : IsMonotonePotential V) :
    potentialLpTop V hV =
      BoundedContinuousFunction.toLpTop (volume : Measure ℝ) ℝ (potentialBCF V hV) := (rfl)

/-- Almost-everywhere evaluation of `potentialLpTop`. -/
theorem potentialLpTop_ae (V : ℝ → ℝ) (hV : IsMonotonePotential V) :
    (potentialLpTop V hV : ℝ → ℝ) =ᵐ[volume] V :=
  BoundedContinuousFunction.coeFn_toLpTop (volume : Measure ℝ) (𝕜 := ℝ) (potentialBCF V hV)

/-- Bundled bounded continuous square-root `√V ∈ (ℝ →ᵇ ℝ)` under `(A.2)`. -/
def sqrtPotentialBCF (V : ℝ → ℝ) (hV : IsMonotonePotential V) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ Real.sqrt (V x))
    (Real.continuous_sqrt.comp hV.continuous)
    (Real.sqrt hV.exists_uniform_bound.choose)
    (fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hV.exists_uniform_bound.choose_spec.2 x)))

@[simp, grind =] theorem sqrtPotentialBCF_apply (V : ℝ → ℝ) (hV : IsMonotonePotential V)
    (x : ℝ) : sqrtPotentialBCF V hV x = Real.sqrt (V x) := (rfl)

/-- Bundled `L^∞(ℝ)` representative of `√V` under `(A.2)`. -/
def sqrtPotentialLpTop (V : ℝ → ℝ) (hV : IsMonotonePotential V) :
    Lp ℝ ⊤ (volume : Measure ℝ) :=
  BoundedContinuousFunction.toLpTop (volume : Measure ℝ) ℝ (sqrtPotentialBCF V hV)

theorem sqrtPotentialLpTop_def (V : ℝ → ℝ) (hV : IsMonotonePotential V) :
    sqrtPotentialLpTop V hV =
      BoundedContinuousFunction.toLpTop (volume : Measure ℝ) ℝ (sqrtPotentialBCF V hV) := (rfl)

/-- Almost-everywhere evaluation of `sqrtPotentialLpTop`. -/
theorem sqrtPotentialLpTop_ae (V : ℝ → ℝ) (hV : IsMonotonePotential V) :
    (sqrtPotentialLpTop V hV : ℝ → ℝ) =ᵐ[volume] fun x ↦ Real.sqrt (V x) :=
  BoundedContinuousFunction.coeFn_toLpTop (volume : Measure ℝ) (𝕜 := ℝ) (sqrtPotentialBCF V hV)

/-! ### Section 1 benchmark potentials -/

/-- First Section 1 benchmark potential: `V(x) = V₀ exp(-x²)` (`V₀ > 0`) satisfies `(A.2)`. -/
theorem isMonotonePotential_gaussian {V₀ : ℝ} (hV₀ : 0 < V₀) :
    IsMonotonePotential (fun x ↦ V₀ * Real.exp (-(x ^ 2))) := by
  refine ⟨?_, ?_, fun x ↦ mul_pos hV₀ (Real.exp_pos _), fun x ↦ ?_⟩
  · exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_id.pow 2).neg)
  · refine isBounded_iff_forall_norm_le.mpr ⟨V₀, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos hV₀ (Real.exp_pos _))]
    have hexp : Real.exp (-(x ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    nlinarith
  · have hd : HasDerivAt (fun y : ℝ ↦ V₀ * Real.exp (-(y ^ 2)))
        (V₀ * (Real.exp (-(x ^ 2)) * (-(2 * x)))) x := by
      have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have hneg : HasDerivAt (fun y : ℝ ↦ -(y ^ 2)) (-(2 * x)) x :=
        HasDerivAt.neg (f := fun y : ℝ ↦ y ^ 2) hsq
      simpa only [mul_comm, mul_left_comm, mul_assoc] using hneg.exp.const_mul V₀
    rw [hd.deriv]
    have hexp : 0 < Real.exp (-(x ^ 2)) := Real.exp_pos _
    have hrew : x * (V₀ * (Real.exp (-(x ^ 2)) * -(2 * x))) =
        -(2 * V₀ * Real.exp (-(x ^ 2)) * x ^ 2) := by ring
    rw [hrew]
    nlinarith [sq_nonneg x, mul_pos hV₀ hexp]

/-- Second Section 1 benchmark potential: `V(x) = V₀ (1 + x²)^{-μ/2}` (`V₀ > 0`, `μ > 0`)
satisfies `(A.2)`. -/
theorem isMonotonePotential_algebraic {V₀ μ : ℝ} (hV₀ : 0 < V₀) (hμ : 0 < μ) :
    IsMonotonePotential (fun x ↦ V₀ * (1 + x ^ 2) ^ (-μ / 2)) := by
  have hbase_pos : ∀ x : ℝ, 0 < 1 + x ^ 2 := fun x ↦ by positivity
  refine ⟨?_, ?_, fun x ↦ mul_pos hV₀ (Real.rpow_pos_of_pos (hbase_pos x) _), fun x ↦ ?_⟩
  · exact contDiff_const.mul
      ((contDiff_const.add (contDiff_id.pow 2)).rpow_const_of_ne fun x ↦ (hbase_pos x).ne')
  · refine isBounded_iff_forall_norm_le.mpr ⟨V₀, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos hV₀ (Real.rpow_pos_of_pos (hbase_pos x) _))]
    have hrpow : (1 + x ^ 2) ^ (-μ / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg x]) (by linarith)
    nlinarith
  · have hd : HasDerivAt (fun y : ℝ ↦ V₀ * (1 + y ^ 2) ^ (-μ / 2))
        (V₀ * ((2 * x) * ((-μ / 2) * (1 + x ^ 2) ^ (-μ / 2 - 1)))) x := by
      have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := hsq.const_add (1 : ℝ)
      have h2 := h1.rpow_const (Or.inl (hbase_pos x).ne') (p := -μ / 2)
      simpa only [mul_comm, mul_left_comm, mul_assoc] using h2.const_mul V₀
    rw [hd.deriv]
    have hrpow : 0 < (1 + x ^ 2) ^ (-μ / 2 - 1) := Real.rpow_pos_of_pos (hbase_pos x) _
    have hrew : x * (V₀ * (2 * x * (-μ / 2 * (1 + x ^ 2) ^ (-μ / 2 - 1)))) =
        -(V₀ * μ * (1 + x ^ 2) ^ (-μ / 2 - 1) * x ^ 2) := by ring
    rw [hrew]
    have hcoef : 0 < V₀ * μ * (1 + x ^ 2) ^ (-μ / 2 - 1) := mul_pos (mul_pos hV₀ hμ) hrpow
    nlinarith [sq_nonneg x]

/-- Third Section 1 benchmark potential (Klein–Gordon case): constant `V(x) = V₀` (`V₀ > 0`)
satisfies `(A.2)`. -/
theorem isMonotonePotential_const {V₀ : ℝ} (hV₀ : 0 < V₀) :
    IsMonotonePotential (fun _ : ℝ ↦ V₀) := by
  refine ⟨contDiff_const, isBounded_iff_forall_norm_le.mpr ⟨V₀, ?_⟩, fun _ ↦ hV₀, fun x ↦ by simp⟩
  rintro _ ⟨_, rfl⟩
  simp [abs_of_pos hV₀]

/-! ### Initial support `(1.2)`, weak solutions `(1.1)`, and total energy `(1.3)` -/

/-- Compact initial-support condition `(1.2)`: `supp u₀ ∪ supp u₁ ⊆ B_R = {x : ℝ | |x| ≤ R}`,
formulated via the continuous representative `h1ToBCFL u₀` of `u₀ ∈ H¹(ℝ)` and essential vanishing
of `u₁ ∈ L²(ℝ)` on the open exterior `{x : ℝ | R < |x|}`. -/
def HasInitialSupportInBall (R : ℝ) (u₀ : W1p (volume : Measure ℝ) ⊤ 2)
    (u₁ : Lp ℝ 2 (volume : Measure ℝ)) : Prop :=
  (∀ x : ℝ, R < |x| → h1ToBCFL u₀ x = 0) ∧
    (∀ᵐ x ∂(volume : Measure ℝ), R < |x| → u₁ x = 0)

theorem hasInitialSupportInBall_def (R : ℝ) (u₀ : W1p (volume : Measure ℝ) ⊤ 2)
    (u₁ : Lp ℝ 2 (volume : Measure ℝ)) :
    HasInitialSupportInBall R u₀ u₁ =
      ((∀ x : ℝ, R < |x| → h1ToBCFL u₀ x = 0) ∧
        (∀ᵐ x ∂(volume : Measure ℝ), R < |x| → u₁ x = 0)) := (rfl)

@[simp, grind =] theorem hasInitialSupportInBall_iff {R : ℝ} {u₀ : W1p (volume : Measure ℝ) ⊤ 2}
    {u₁ : Lp ℝ 2 (volume : Measure ℝ)} :
    HasInitialSupportInBall R u₀ u₁ ↔
      (∀ x : ℝ, R < |x| → h1ToBCFL u₀ x = 0) ∧
        (∀ᵐ x ∂(volume : Measure ℝ), R < |x| → u₁ x = 0) := Iff.rfl

/-- Equivalence of `HasInitialSupportInBall` with almost-everywhere vanishing of both `h1ValueL u₀`
and `u₁` outside `[-R, R]`. -/
theorem hasInitialSupportInBall_iff_ae {R : ℝ} {u₀ : W1p (volume : Measure ℝ) ⊤ 2}
    {u₁ : Lp ℝ 2 (volume : Measure ℝ)} :
    HasInitialSupportInBall R u₀ u₁ ↔
      (∀ᵐ x ∂(volume : Measure ℝ), R < |x| → h1ValueL u₀ x = 0) ∧
        (∀ᵐ x ∂(volume : Measure ℝ), R < |x| → u₁ x = 0) := by
  rw [hasInitialSupportInBall_iff]
  exact and_congr_left' <|
    (ae_h1ValueL_eq_zero_on_open_iff (U := {x : ℝ | R < |x|})
      (isOpen_lt continuous_const continuous_abs) u₀).symm

/-- Equivalence of the `u₀` support clause in `(1.2)` with `tsupport (h1ToBCFL u₀) ⊆ B_R`. -/
theorem tsupport_h1ToBCFL_subset_closedBall_iff {R : ℝ} (u₀ : W1p (volume : Measure ℝ) ⊤ 2) :
    tsupport (h1ToBCFL u₀ : ℝ → ℝ) ⊆ {x : ℝ | |x| ≤ R} ↔
      ∀ x : ℝ, R < |x| → h1ToBCFL u₀ x = 0 := by
  have hclosed : IsClosed {x : ℝ | |x| ≤ R} := isClosed_le continuous_abs continuous_const
  rw [tsupport, hclosed.closure_subset_iff]
  constructor
  · intro hsub x hx
    by_contra hne
    exact not_le.mpr hx (hsub hne)
  · intro hzero x hne
    by_contra hnotle
    exact hne (hzero x (not_le.mp hnotle))

/-- Under `(1.2)`, `h1ValueL u₀` vanishes almost everywhere on `{x : ℝ | R < |x|}`. -/
theorem HasInitialSupportInBall.ae_h1ValueL_eq_zero {R : ℝ} {u₀ : W1p (volume : Measure ℝ) ⊤ 2}
    {u₁ : Lp ℝ 2 (volume : Measure ℝ)} (h : HasInitialSupportInBall R u₀ u₁) :
    ∀ᵐ x ∂(volume : Measure ℝ), R < |x| → h1ValueL u₀ x = 0 :=
  (hasInitialSupportInBall_iff_ae.mp h).1

/-- Under `(1.2)`, `h1DerivL u₀` vanishes almost everywhere on `{x : ℝ | R < |x|}`. -/
theorem HasInitialSupportInBall.ae_h1DerivL_eq_zero {R : ℝ} {u₀ : W1p (volume : Measure ℝ) ⊤ 2}
    {u₁ : Lp ℝ 2 (volume : Measure ℝ)} (h : HasInitialSupportInBall R u₀ u₁) :
    ∀ᵐ x ∂(volume : Measure ℝ), R < |x| → h1DerivL u₀ x = 0 :=
  ae_h1DerivL_eq_zero_of_forall_h1ToBCFL_eq_zero h.1

/-- Open spacetime half-plane `(0, ∞) × ℝ` supporting test functions for `(1.1)`. -/
def spacetimeHalfPlane : Opens (ℝ × ℝ) :=
  ⟨Set.Ioi (0 : ℝ) ×ˢ Set.univ, isOpen_Ioi.prod isOpen_univ⟩

theorem spacetimeHalfPlane_def :
    spacetimeHalfPlane = ⟨Set.Ioi (0 : ℝ) ×ˢ Set.univ, isOpen_Ioi.prod isOpen_univ⟩ := (rfl)

@[simp, grind =] theorem coe_spacetimeHalfPlane :
    (spacetimeHalfPlane : Set (ℝ × ℝ)) = Set.Ioi (0 : ℝ) ×ˢ Set.univ := (rfl)

/-- Time derivative `u_t(t) ∈ L²(ℝ)` of a trajectory `u : ℝ≥0 → H¹(ℝ)` within `[0, ∞)`. -/
def waveTimeDeriv (u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2) (t : ℝ≥0) :
    Lp ℝ 2 (volume : Measure ℝ) :=
  derivWithin (fun s : ℝ ↦ h1ValueL (u s.toNNReal)) (Set.Ici 0) (t : ℝ)

theorem waveTimeDeriv_def (u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2) (t : ℝ≥0) :
    waveTimeDeriv u t =
      derivWithin (fun s : ℝ ↦ h1ValueL (u s.toNNReal)) (Set.Ici 0) (t : ℝ) := (rfl)

/-- Distributional weak solution `u ∈ C([0, ∞); H¹(ℝ)) ∩ C¹([0, ∞); L²(ℝ))` of the damped wave
Cauchy problem `(1.1)`: `u` is continuous into `H¹(ℝ)`, `t ↦ u(t) ∈ L²(ℝ)` has a continuous
derivative `u_t : [0, ∞) → L²(ℝ)` within `[0, ∞)` satisfying `(u(0), u_t(0)) = (u₀, u₁)`, and
`u_{tt} - u_{xx} + V(x) u + a(x) u_t = 0` holds in the sense of distributions against every
smooth compactly supported test function `φ ∈ 𝓓((0, ∞) × ℝ, ℝ)`. -/
def IsWeakDampedWaveSol (V a : ℝ → ℝ) (u₀ : W1p (volume : Measure ℝ) ⊤ 2)
    (u₁ : Lp ℝ 2 (volume : Measure ℝ))
    (u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2) : Prop :=
  Continuous u ∧
  ∃ ut : ℝ≥0 → Lp ℝ 2 (volume : Measure ℝ),
    Continuous ut ∧
    (∀ t : ℝ≥0,
      HasDerivWithinAt (fun s : ℝ ↦ h1ValueL (u s.toNNReal)) (ut t) (Set.Ici 0) (t : ℝ)) ∧
    u 0 = u₀ ∧
    ut 0 = u₁ ∧
    ∀ φ : 𝓓(spacetimeHalfPlane, ℝ),
      ∫ t in Set.Ioi (0 : ℝ),
        (∫ x : ℝ,
          (-ut t.toNNReal x * deriv (fun s ↦ (φ : ℝ × ℝ → ℝ) (s, x)) t +
            h1DerivL (u t.toNNReal) x * deriv (fun y ↦ (φ : ℝ × ℝ → ℝ) (t, y)) x +
            V x * h1ValueL (u t.toNNReal) x * (φ : ℝ × ℝ → ℝ) (t, x) +
            a x * ut t.toNNReal x * (φ : ℝ × ℝ → ℝ) (t, x))) = 0

theorem isWeakDampedWaveSol_def (V a : ℝ → ℝ) (u₀ : W1p (volume : Measure ℝ) ⊤ 2)
    (u₁ : Lp ℝ 2 (volume : Measure ℝ)) (u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2) :
    IsWeakDampedWaveSol V a u₀ u₁ u =
      (Continuous u ∧
      ∃ ut : ℝ≥0 → Lp ℝ 2 (volume : Measure ℝ),
        Continuous ut ∧
        (∀ t : ℝ≥0,
          HasDerivWithinAt (fun s : ℝ ↦ h1ValueL (u s.toNNReal)) (ut t) (Set.Ici 0) (t : ℝ)) ∧
        u 0 = u₀ ∧
        ut 0 = u₁ ∧
        ∀ φ : 𝓓(spacetimeHalfPlane, ℝ),
          ∫ t in Set.Ioi (0 : ℝ),
            (∫ x : ℝ,
              (-ut t.toNNReal x * deriv (fun s ↦ (φ : ℝ × ℝ → ℝ) (s, x)) t +
                h1DerivL (u t.toNNReal) x * deriv (fun y ↦ (φ : ℝ × ℝ → ℝ) (t, y)) x +
                V x * h1ValueL (u t.toNNReal) x * (φ : ℝ × ℝ → ℝ) (t, x) +
                a x * ut t.toNNReal x * (φ : ℝ × ℝ → ℝ) (t, x))) = 0) := (rfl)

@[simp, grind =] theorem isWeakDampedWaveSol_iff {V a : ℝ → ℝ}
    {u₀ : W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    {u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2} :
    IsWeakDampedWaveSol V a u₀ u₁ u ↔
      Continuous u ∧
      ∃ ut : ℝ≥0 → Lp ℝ 2 (volume : Measure ℝ),
        Continuous ut ∧
        (∀ t : ℝ≥0,
          HasDerivWithinAt (fun s : ℝ ↦ h1ValueL (u s.toNNReal)) (ut t) (Set.Ici 0) (t : ℝ)) ∧
        u 0 = u₀ ∧
        ut 0 = u₁ ∧
        ∀ φ : 𝓓(spacetimeHalfPlane, ℝ),
          ∫ t in Set.Ioi (0 : ℝ),
            (∫ x : ℝ,
              (-ut t.toNNReal x * deriv (fun s ↦ (φ : ℝ × ℝ → ℝ) (s, x)) t +
                h1DerivL (u t.toNNReal) x * deriv (fun y ↦ (φ : ℝ × ℝ → ℝ) (t, y)) x +
                V x * h1ValueL (u t.toNNReal) x * (φ : ℝ × ℝ → ℝ) (t, x) +
                a x * ut t.toNNReal x * (φ : ℝ × ℝ → ℝ) (t, x))) = 0 := Iff.rfl

/-- `C([0, ∞); H¹(ℝ))` regularity of a weak solution. -/
theorem IsWeakDampedWaveSol.continuous {V a : ℝ → ℝ} {u₀ : W1p (volume : Measure ℝ) ⊤ 2}
    {u₁ : Lp ℝ 2 (volume : Measure ℝ)} {u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2}
    (hu : IsWeakDampedWaveSol V a u₀ u₁ u) : Continuous u := hu.1

/-- For any weak solution, `waveTimeDeriv u` agrees everywhere with the `C([0, ∞); L²(ℝ))`
derivative witness `ut` by unique differentiability of `[0, ∞)`. -/
theorem IsWeakDampedWaveSol.hasDerivWithinAt_waveTimeDeriv {V a : ℝ → ℝ}
    {u₀ : W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    {u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2}
    (hu : IsWeakDampedWaveSol V a u₀ u₁ u) (t : ℝ≥0) :
    HasDerivWithinAt (fun s : ℝ ↦ h1ValueL (u s.toNNReal)) (waveTimeDeriv u t) (Set.Ici 0)
      (t : ℝ) := by
  obtain ⟨ut, _, hd, _, _, _⟩ := hu.2
  have heq : waveTimeDeriv u t = ut t :=
    (hd t).derivWithin (uniqueDiffOn_Ici 0 (t : ℝ) t.2)
  rw [heq]
  exact hd t

/-- Continuity of `waveTimeDeriv u : ℝ≥0 → L²(ℝ)` (`u ∈ C¹([0, ∞); L²(ℝ))`). -/
theorem IsWeakDampedWaveSol.continuous_waveTimeDeriv {V a : ℝ → ℝ}
    {u₀ : W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    {u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2}
    (hu : IsWeakDampedWaveSol V a u₀ u₁ u) : Continuous (waveTimeDeriv u) := by
  obtain ⟨ut, hut_cont, hd, _, _, _⟩ := hu.2
  refine hut_cont.congr fun t ↦ ?_
  exact ((hd t).derivWithin (uniqueDiffOn_Ici 0 (t : ℝ) t.2)).symm

/-- Initial displacement `u(0) = u₀`. -/
theorem IsWeakDampedWaveSol.apply_zero {V a : ℝ → ℝ} {u₀ : W1p (volume : Measure ℝ) ⊤ 2}
    {u₁ : Lp ℝ 2 (volume : Measure ℝ)} {u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2}
    (hu : IsWeakDampedWaveSol V a u₀ u₁ u) : u 0 = u₀ :=
  hu.2.choose_spec.2.2.1

/-- Initial velocity `u_t(0) = u₁` in `L²(ℝ)`. -/
theorem IsWeakDampedWaveSol.waveTimeDeriv_zero {V a : ℝ → ℝ} {u₀ : W1p (volume : Measure ℝ) ⊤ 2}
    {u₁ : Lp ℝ 2 (volume : Measure ℝ)} {u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2}
    (hu : IsWeakDampedWaveSol V a u₀ u₁ u) : waveTimeDeriv u 0 = u₁ := by
  obtain ⟨ut, _, hd, _, hut0, _⟩ := hu.2
  exact ((hd 0).derivWithin (uniqueDiffOn_Ici 0 (0 : ℝ) (le_refl 0))).trans hut0

/-- Distributional PDE identity against `φ ∈ 𝓓((0, ∞) × ℝ, ℝ)` expressed via `waveTimeDeriv u`. -/
theorem IsWeakDampedWaveSol.distributional_eq {V a : ℝ → ℝ}
    {u₀ : W1p (volume : Measure ℝ) ⊤ 2} {u₁ : Lp ℝ 2 (volume : Measure ℝ)}
    {u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2}
    (hu : IsWeakDampedWaveSol V a u₀ u₁ u) (φ : 𝓓(spacetimeHalfPlane, ℝ)) :
    ∫ t in Set.Ioi (0 : ℝ),
      (∫ x : ℝ,
        (-waveTimeDeriv u t.toNNReal x * deriv (fun s ↦ (φ : ℝ × ℝ → ℝ) (s, x)) t +
          h1DerivL (u t.toNNReal) x * deriv (fun y ↦ (φ : ℝ × ℝ → ℝ) (t, y)) x +
          V x * h1ValueL (u t.toNNReal) x * (φ : ℝ × ℝ → ℝ) (t, x) +
          a x * waveTimeDeriv u t.toNNReal x * (φ : ℝ × ℝ → ℝ) (t, x))) = 0 := by
  obtain ⟨ut, _, hd, _, _, hpde⟩ := hu.2
  have heq : ∀ s : ℝ≥0, waveTimeDeriv u s = ut s := fun s ↦
    (hd s).derivWithin (uniqueDiffOn_Ici 0 (s : ℝ) s.2)
  simpa only [heq] using hpde φ

/-- Total energy `E(t)` `(1.3)` of a trajectory `u : ℝ≥0 → H¹(ℝ)`:
`E(t) = (1/2) (‖u_t(t)‖² + ‖u_x(t)‖² + ∫ V(x) |u(t, x)|² dx)`. -/
def dampedWaveEnergy (V : ℝ → ℝ) (u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2) (t : ℝ≥0) : ℝ :=
  (1 / 2 : ℝ) * (‖waveTimeDeriv u t‖ ^ 2 + ‖h1DerivL (u t)‖ ^ 2 +
    ∫ x : ℝ, V x * (h1ValueL (u t) x) ^ 2)

theorem dampedWaveEnergy_def (V : ℝ → ℝ) (u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2) :
    dampedWaveEnergy V u = fun t ↦
      (1 / 2 : ℝ) * (‖waveTimeDeriv u t‖ ^ 2 + ‖h1DerivL (u t)‖ ^ 2 +
        ∫ x : ℝ, V x * (h1ValueL (u t) x) ^ 2) := (rfl)

@[simp, grind =] theorem dampedWaveEnergy_apply (V : ℝ → ℝ)
    (u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2) (t : ℝ≥0) :
    dampedWaveEnergy V u t =
      (1 / 2 : ℝ) * (‖waveTimeDeriv u t‖ ^ 2 + ‖h1DerivL (u t)‖ ^ 2 +
        ∫ x : ℝ, V x * (h1ValueL (u t) x) ^ 2) := (rfl)

/-- Bochner integrability of `x ↦ V x * (f x) ^ 2` for any `f ∈ L²(ℝ)` under `(A.2)`. -/
theorem integrable_potential_mul_sq {V : ℝ → ℝ} (hV : IsMonotonePotential V)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    Integrable (fun x : ℝ ↦ V x * (f x) ^ 2) (volume : Measure ℝ) := by
  obtain ⟨M, _, hM⟩ := hV.exists_uniform_bound
  have hf2 : Integrable (fun x : ℝ ↦ (f x) ^ 2) (volume : Measure ℝ) :=
    (Lp.memLp f).integrable_sq
  refine (hf2.const_mul M).mono'
    (hV.continuous.aestronglyMeasurable.mul (hf2.aestronglyMeasurable)) ?_
  exact Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (f x))]
    exact mul_le_mul_of_nonneg_right (hM x) (sq_nonneg _)

/-- Bochner integrability of `x ↦ a x * (f x) ^ 2` for any `f ∈ L²(ℝ)` under `(A.1)`. -/
theorem integrable_damping_mul_sq {a : ℝ → ℝ} {α a₁ : ℝ} (ha : IsEffectiveDamping a α a₁)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    Integrable (fun x : ℝ ↦ a x * (f x) ^ 2) (volume : Measure ℝ) := by
  obtain ⟨M, _, hM⟩ := ha.exists_uniform_bound
  have hf2 : Integrable (fun x : ℝ ↦ (f x) ^ 2) (volume : Measure ℝ) :=
    (Lp.memLp f).integrable_sq
  refine (hf2.const_mul M).mono'
    (ha.continuous.aestronglyMeasurable.mul (hf2.aestronglyMeasurable)) ?_
  exact Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (f x))]
    exact mul_le_mul_of_nonneg_right (hM x) (sq_nonneg _)

/-- Equivalence of the potential energy integral with `‖√V · u(t)‖_{L²(ℝ)}²` matching `(1.3)`. -/
theorem dampedWaveEnergy_eq_norm_sqrt_sq {V : ℝ → ℝ} (hV : IsMonotonePotential V)
    (u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2) (t : ℝ≥0) :
    dampedWaveEnergy V u t =
      (1 / 2 : ℝ) * (‖waveTimeDeriv u t‖ ^ 2 + ‖h1DerivL (u t)‖ ^ 2 +
        ‖lpInftyMulL2 (sqrtPotentialLpTop V hV) (h1ValueL (u t))‖ ^ 2) := by
  rw [dampedWaveEnergy_apply]
  congr 2
  set g := lpInftyMulL2 (sqrtPotentialLpTop V hV) (h1ValueL (u t))
  have hnorm : ‖g‖ ^ 2 = ∫ x : ℝ, (g x) ^ 2 := by
    simpa only [RCLike.inner_apply, conj_trivial, sq] using
      (real_inner_self_eq_norm_sq g).symm.trans (L2.inner_def (𝕜 := ℝ) g g)
  rw [hnorm]
  refine integral_congr_ae ?_
  filter_upwards [lpInftyMulL2_ae (sqrtPotentialLpTop V hV) (h1ValueL (u t)),
    sqrtPotentialLpTop_ae V hV] with x hx1 hx2
  rw [hx1, hx2, mul_pow, Real.sq_sqrt (hV.nonneg x)]

/-- Nonnegativity of `E(t)` under `(A.2)`. -/
theorem dampedWaveEnergy_nonneg {V : ℝ → ℝ} (hV : IsMonotonePotential V)
    (u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2) (t : ℝ≥0) :
    0 ≤ dampedWaveEnergy V u t := by
  rw [dampedWaveEnergy_eq_norm_sqrt_sq hV]
  positivity

end Papers.arxiv_2305_12666

end
