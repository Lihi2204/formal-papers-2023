module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Johan Ulander, "Boundary-preserving Lamperti-splitting schemes for some stochastic differential
equations", arXiv:2308.04075 (v2), https://arxiv.org/abs/2308.04075. Original paper copyright
(c) 2023 Johan Ulander, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Probability.Diffusion.LampertiTransform

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Scalar SDE Setting, Open-Interval Lamperti Transform, and Modified Drift Bounds

This module formalizes Section 2.1 of Johan Ulander, *Boundary-preserving Lamperti-splitting schemes
for some stochastic differential equations* (`arXiv:2308.04075v2`), developing the analytical
setting for scalar Itô SDEs on a bounded open state space $D^\circ = (l, r)$:

1. **Standing assumptions** (`IsLampertiDrift`, `IsLampertiDiffusion`,
   `IsLampertiBoundaryDecay`, `IsLampertiCoeffs`, `isLampertiDiffusion_of_one_anchor`):
   $C^2([l, r])$ drift, $C^3([l, r])$ diffusion strictly positive on $(l, r)$ with non-integrable
   $1/g$ at $l$ and $r$ (invariant under interior anchor shifts), and finite limits of $f/g$ at $l$
   and $r$.
2. **Open-interval Lamperti transform and inverse** (`lampertiInvOn`, `lampertiOrderIsoOn`,
   `strictMonoOn_lampertiTransform`, `contDiffOn_lampertiTransform`, `bijOn_lampertiInvOn`,
   `tendsto_lampertiInvOn_atBot`, `tendsto_lampertiInvOn_atTop`, `hasDerivAt_lampertiInvOn`,
   `contDiff_lampertiInvOn_four`, `lampertiInvLipConst`, `lipschitzWith_lampertiInvOn`,
   `bddRange_lampertiInvOn`): properties of $\Phi(x) = \int_{w_0}^x g(u)^{-1}\,\mathrm{d}u$ on
   $(l, r)$ and its $C^4$, bounded, globally Lipschitz inverse $\Phi^{-1} : \mathbb{R} \to (l, r)$.
3. **Modified drift and uniform bounds** (`lampertiTildeH`, `lampertiH`, `hasDerivAt_lampertiH`,
   `hasDerivAt_deriv_lampertiH`, `contDiff_lampertiH`, `lampertiHConst`, `abs_lampertiH_le`,
   `abs_deriv_lampertiH_le`, `abs_deriv_deriv_lampertiH_le`, `lipschitzWith_lampertiH`,
   `lipschitzWith_deriv_lampertiH`): explicit formulas for $H'$ and $H''$, $C^2(\mathbb{R})$
   regularity of $H(y) = \tilde{H}(y) - \mu$, and $\mu$-independent uniform bounds and Lipschitz
   constants.
4. **Polynomial coefficient class and examples** (`isLampertiCoeffs_of_poly_factors`,
   `isLampertiCoeffs_sis`, `isLampertiCoeffs_allenCahn`): boundary-multiplicity criterion and
   concrete instances for the SIS epidemic SDE on $(0, 1)$ and Allen–Cahn type SDE on $(-1, 1)$.

## Main declarations

* `Papers.arxiv_2308_04075.IsLampertiDrift`, `IsLampertiDiffusion`,
  `IsLampertiBoundaryDecay`, `IsLampertiCoeffs`: standing coefficient assumptions.
* `Papers.arxiv_2308_04075.lampertiInvOn`, `lampertiOrderIsoOn`,
  `lampertiInvLipConst`, `lipschitzWith_lampertiInvOn`: open-interval inverse Lamperti
  diffeomorphism and global Lipschitz bound.
* `Papers.arxiv_2308_04075.lampertiTildeH`, `lampertiH`, `lampertiHConst`,
  `contDiff_lampertiH`, `lipschitzWith_lampertiH`: modified drift and $\mu$-independent bounds.
* `Papers.arxiv_2308_04075.isLampertiCoeffs_of_poly_factors`, `isLampertiCoeffs_sis`,
  `isLampertiCoeffs_allenCahn`: polynomial-factor class and SIS / Allen–Cahn specializations.

## Source correspondence

Section 2.1 of `arXiv:2308.04075`
`Boundary-preserving_Lamperti-Splitting_for_some_Stochastic_Differential_Equations.tex`:
* `\label{eq:LampTrans}`: `ProbabilityTheory.lampertiTransform`.
* `\label{eq:Hdef}`: `lampertiTildeH`, `lampertiH`.
* `\label{ass:f}`, `\label{ass:fg}`: `IsLampertiDrift`, `IsLampertiDiffusion`,
  `isLampertiDiffusion_of_one_anchor`, `IsLampertiBoundaryDecay`, `IsLampertiCoeffs`.
* `\label{prop:phiinv}`: `strictMonoOn_lampertiTransform`, `hasDerivAt_lampertiTransform_on`,
  `contDiffOn_lampertiTransform`, `lampertiInvOn`, `lampertiOrderIsoOn`, `bijOn_lampertiInvOn`,
  `tendsto_lampertiInvOn_atBot`, `tendsto_lampertiInvOn_atTop`, `hasDerivAt_lampertiInvOn`,
  `deriv_lampertiInvOn`, `contDiff_lampertiInvOn_one`, `contDiff_lampertiInvOn_four`,
  `lampertiInvLipConst`, `abs_deriv_lampertiInvOn_le`, `lipschitzWith_lampertiInvOn`,
  `bddRange_lampertiInvOn`.
* `\label{prop:H}`, `\label{eq:Hprimprim}`: `hasDerivAt_lampertiH`,
  `deriv_lampertiH`, `hasDerivAt_deriv_lampertiH`, `deriv_deriv_lampertiH`, `contDiff_lampertiH`,
  `lampertiHConst`, `abs_lampertiTildeH_le_lampertiHConst`,
  `abs_lampertiH_add_mu_le_lampertiHConst`, `abs_lampertiH_le`, `abs_deriv_lampertiH_le`,
  `abs_deriv_deriv_lampertiH_le`, `lipschitzWith_lampertiH`, `lipschitzWith_deriv_lampertiH`.
* Polynomial class and Section 5.1 / 5.3 instances: `isLampertiCoeffs_of_poly_factors`,
  `isLampertiCoeffs_sis`, `isLampertiCoeffs_allenCahn`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology ContDiff

namespace Papers.arxiv_2308_04075

section Assumptions

/-- Assumption 1 on the drift coefficient: $l < r$ and $f \in C^2([l, r])$. -/
def IsLampertiDrift (l r : ℝ) (f : ℝ → ℝ) : Prop :=
  l < r ∧ ContDiffOn ℝ 2 f (Icc l r)

/-- Definitional unfolding for `IsLampertiDrift`. -/
lemma isLampertiDrift_def (l r : ℝ) (f : ℝ → ℝ) :
    IsLampertiDrift l r f = (l < r ∧ ContDiffOn ℝ 2 f (Icc l r)) := rfl

/-- Logical characterization of `IsLampertiDrift`. -/
@[simp, grind =]
lemma isLampertiDrift_iff {l r : ℝ} {f : ℝ → ℝ} :
    IsLampertiDrift l r f ↔ l < r ∧ ContDiffOn ℝ 2 f (Icc l r) := Iff.rfl

namespace IsLampertiDrift

variable {l r : ℝ} {f : ℝ → ℝ}

/-- Strict ordering $l < r$ of the domain endpoints. -/
protected lemma lt (hf : IsLampertiDrift l r f) : l < r := hf.1

/-- $C^2$ regularity of $f$ on $[l, r]$. -/
protected lemma contDiffOn (hf : IsLampertiDrift l r f) : ContDiffOn ℝ 2 f (Icc l r) := hf.2

/-- Continuity of $f$ on $[l, r]$. -/
protected lemma continuousOn (hf : IsLampertiDrift l r f) : ContinuousOn f (Icc l r) :=
  hf.2.continuousOn

end IsLampertiDrift

/-- Assumption 2 on the diffusion coefficient: $l < r$, $g \in C^3([l, r])$, $g > 0$ on $(l, r)$,
and for every $w_0 \in (l, r)$, $\Phi(x) = \int_{w_0}^x g(u)^{-1}\,\mathrm{d}u$ diverges to
$-\infty$ as $x \searrow l$ and to $+\infty$ as $x \nearrow r$. -/
def IsLampertiDiffusion (l r : ℝ) (g : ℝ → ℝ) : Prop :=
  l < r ∧ ContDiffOn ℝ 3 g (Icc l r) ∧ (∀ x ∈ Ioo l r, 0 < g x) ∧
    ∀ w₀ ∈ Ioo l r,
      Tendsto (lampertiTransform g w₀) (𝓝[>] l) atBot ∧
        Tendsto (lampertiTransform g w₀) (𝓝[<] r) atTop

/-- Definitional unfolding for `IsLampertiDiffusion`. -/
lemma isLampertiDiffusion_def (l r : ℝ) (g : ℝ → ℝ) :
    IsLampertiDiffusion l r g = (l < r ∧ ContDiffOn ℝ 3 g (Icc l r) ∧
      (∀ x ∈ Ioo l r, 0 < g x) ∧
      ∀ w₀ ∈ Ioo l r,
        Tendsto (lampertiTransform g w₀) (𝓝[>] l) atBot ∧
          Tendsto (lampertiTransform g w₀) (𝓝[<] r) atTop) := rfl

/-- Logical characterization of `IsLampertiDiffusion`. -/
@[simp, grind =]
lemma isLampertiDiffusion_iff {l r : ℝ} {g : ℝ → ℝ} :
    IsLampertiDiffusion l r g ↔
      l < r ∧ ContDiffOn ℝ 3 g (Icc l r) ∧ (∀ x ∈ Ioo l r, 0 < g x) ∧
        ∀ w₀ ∈ Ioo l r,
          Tendsto (lampertiTransform g w₀) (𝓝[>] l) atBot ∧
            Tendsto (lampertiTransform g w₀) (𝓝[<] r) atTop := Iff.rfl

namespace IsLampertiDiffusion

variable {l r : ℝ} {g : ℝ → ℝ}

/-- Strict ordering $l < r$ of the domain endpoints. -/
protected lemma lt (hg : IsLampertiDiffusion l r g) : l < r := hg.1

/-- $C^3$ regularity of $g$ on $[l, r]$. -/
protected lemma contDiffOn (hg : IsLampertiDiffusion l r g) : ContDiffOn ℝ 3 g (Icc l r) := hg.2.1

/-- Continuity of $g$ on $[l, r]$. -/
protected lemma continuousOn (hg : IsLampertiDiffusion l r g) : ContinuousOn g (Icc l r) :=
  hg.2.1.continuousOn

/-- Strict interior positivity of $g$ on $(l, r)$. -/
protected lemma pos_of_mem_Ioo (hg : IsLampertiDiffusion l r g) {x : ℝ} (hx : x ∈ Ioo l r) :
    0 < g x := hg.2.2.1 x hx

/-- Non-vanishing of $g$ on $(l, r)$. -/
protected lemma ne_zero_of_mem_Ioo (hg : IsLampertiDiffusion l r g) {x : ℝ} (hx : x ∈ Ioo l r) :
    g x ≠ 0 := (hg.pos_of_mem_Ioo hx).ne'

/-- Divergence of the Lamperti transform to $-\infty$ at the left endpoint $l$. -/
protected lemma tendsto_atBot (hg : IsLampertiDiffusion l r g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) :
    Tendsto (lampertiTransform g w₀) (𝓝[>] l) atBot := (hg.2.2.2 w₀ hw₀).1

/-- Divergence of the Lamperti transform to $+\infty$ at the right endpoint $r$. -/
protected lemma tendsto_atTop (hg : IsLampertiDiffusion l r g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) :
    Tendsto (lampertiTransform g w₀) (𝓝[<] r) atTop := (hg.2.2.2 w₀ hw₀).2

end IsLampertiDiffusion

private lemma intervalIntegrable_inv_of_continuousOn {l r : ℝ} {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc l r)) (hg_pos : ∀ x ∈ Ioo l r, 0 < g x)
    {a b : ℝ} (ha : a ∈ Ioo l r) (hb : b ∈ Ioo l r) :
    IntervalIntegrable (fun u ↦ (g u)⁻¹) volume a b := by
  have hsub : uIcc a b ⊆ Ioo l r := fun _ hu ↦
    ⟨lt_of_lt_of_le (lt_min ha.1 hb.1) hu.1, lt_of_le_of_lt hu.2 (max_lt ha.2 hb.2)⟩
  exact ((hg_cont.mono (hsub.trans Ioo_subset_Icc_self)).inv₀
    fun u hu ↦ (hg_pos u (hsub hu)).ne').intervalIntegrable

/-- Basepoint shift identity for `lampertiTransform` on $(l, r)$: changing the interior anchor
from $w_0$ to $w_1$ subtracts $\int_{w_0}^{w_1} g(u)^{-1}\,\mathrm{d}u$. -/
theorem lampertiTransform_anchor_shift {l r : ℝ} {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc l r)) (hg_pos : ∀ x ∈ Ioo l r, 0 < g x)
    {w₀ w₁ x : ℝ} (hw₀ : w₀ ∈ Ioo l r) (hw₁ : w₁ ∈ Ioo l r) (hx : x ∈ Ioo l r) :
    lampertiTransform g w₁ x = lampertiTransform g w₀ x - lampertiTransform g w₀ w₁ := by
  have h1 := intervalIntegrable_inv_of_continuousOn hg_cont hg_pos hw₀ hw₁
  have h2 := intervalIntegrable_inv_of_continuousOn hg_cont hg_pos hw₁ hx
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
  simp only [lampertiTransform_apply] at *
  linarith

/-- If $l < r$, $g \in C^3([l, r])$, $g > 0$ on $(l, r)$, and the endpoint non-integrability limits
hold for a single interior anchor $w_0 \in (l, r)$, then `IsLampertiDiffusion l r g` holds. -/
theorem isLampertiDiffusion_of_one_anchor {l r : ℝ} {g : ℝ → ℝ} (hlr : l < r)
    (hg_c3 : ContDiffOn ℝ 3 g (Icc l r)) (hg_pos : ∀ x ∈ Ioo l r, 0 < g x)
    {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r)
    (hbot : Tendsto (lampertiTransform g w₀) (𝓝[>] l) atBot)
    (htop : Tendsto (lampertiTransform g w₀) (𝓝[<] r) atTop) :
    IsLampertiDiffusion l r g := by
  refine ⟨hlr, hg_c3, hg_pos, fun w₁ hw₁ ↦ ?_⟩
  have hIoo_l : Ioo l r ∈ 𝓝[>] l :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hlr))
  have hIoo_r : Ioo l r ∈ 𝓝[<] r :=
    inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hlr)) self_mem_nhdsWithin
  have hev : ∀ x ∈ Ioo l r,
      lampertiTransform g w₁ x = lampertiTransform g w₀ x + (-lampertiTransform g w₀ w₁) :=
    fun x hx ↦ by
      rw [lampertiTransform_anchor_shift hg_c3.continuousOn hg_pos hw₀ hw₁ hx, sub_eq_add_neg]
  exact ⟨(tendsto_atBot_add_const_right (𝓝[>] l) (-lampertiTransform g w₀ w₁) hbot).congr'
      (Eventually.mono hIoo_l fun x hx ↦ (hev x hx).symm),
    (tendsto_atTop_add_const_right (𝓝[<] r) (-lampertiTransform g w₀ w₁) htop).congr'
      (Eventually.mono hIoo_r fun x hx ↦ (hev x hx).symm)⟩

/-- Assumption 3 on the boundary decay ratio: the finite one-sided limits
$\lim_{x \searrow l} f(x)/g(x)$ and $\lim_{x \nearrow r} f(x)/g(x)$ exist. -/
def IsLampertiBoundaryDecay (l r : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∃ L_l L_r : ℝ,
    Tendsto (fun x ↦ f x / g x) (𝓝[>] l) (𝓝 L_l) ∧
      Tendsto (fun x ↦ f x / g x) (𝓝[<] r) (𝓝 L_r)

/-- Definitional unfolding for `IsLampertiBoundaryDecay`. -/
lemma isLampertiBoundaryDecay_def (l r : ℝ) (f g : ℝ → ℝ) :
    IsLampertiBoundaryDecay l r f g =
      (∃ L_l L_r : ℝ,
        Tendsto (fun x ↦ f x / g x) (𝓝[>] l) (𝓝 L_l) ∧
          Tendsto (fun x ↦ f x / g x) (𝓝[<] r) (𝓝 L_r)) := rfl

/-- Logical characterization of `IsLampertiBoundaryDecay`. -/
@[simp, grind =]
lemma isLampertiBoundaryDecay_iff {l r : ℝ} {f g : ℝ → ℝ} :
    IsLampertiBoundaryDecay l r f g ↔
      ∃ L_l L_r : ℝ,
        Tendsto (fun x ↦ f x / g x) (𝓝[>] l) (𝓝 L_l) ∧
          Tendsto (fun x ↦ f x / g x) (𝓝[<] r) (𝓝 L_r) := Iff.rfl

/-- Combined Assumptions 1–3 on the SDE coefficients $(f, g)$ over $(l, r)$. -/
def IsLampertiCoeffs (l r : ℝ) (f g : ℝ → ℝ) : Prop :=
  IsLampertiDrift l r f ∧ IsLampertiDiffusion l r g ∧ IsLampertiBoundaryDecay l r f g

/-- Definitional unfolding for `IsLampertiCoeffs`. -/
lemma isLampertiCoeffs_def (l r : ℝ) (f g : ℝ → ℝ) :
    IsLampertiCoeffs l r f g =
      (IsLampertiDrift l r f ∧ IsLampertiDiffusion l r g ∧ IsLampertiBoundaryDecay l r f g) :=
  rfl

/-- Logical characterization of `IsLampertiCoeffs`. -/
@[simp, grind =]
lemma isLampertiCoeffs_iff {l r : ℝ} {f g : ℝ → ℝ} :
    IsLampertiCoeffs l r f g ↔
      IsLampertiDrift l r f ∧ IsLampertiDiffusion l r g ∧ IsLampertiBoundaryDecay l r f g :=
  Iff.rfl

namespace IsLampertiCoeffs

variable {l r : ℝ} {f g : ℝ → ℝ}

/-- Extraction of `IsLampertiDrift` from `IsLampertiCoeffs`. -/
protected lemma drift (h : IsLampertiCoeffs l r f g) : IsLampertiDrift l r f := h.1

/-- Extraction of `IsLampertiDiffusion` from `IsLampertiCoeffs`. -/
protected lemma diffusion (h : IsLampertiCoeffs l r f g) : IsLampertiDiffusion l r g := h.2.1

/-- Extraction of `IsLampertiBoundaryDecay` from `IsLampertiCoeffs`. -/
protected lemma boundaryDecay (h : IsLampertiCoeffs l r f g) :
    IsLampertiBoundaryDecay l r f g := h.2.2

/-- Strict ordering $l < r$ of the domain endpoints. -/
protected lemma lt (h : IsLampertiCoeffs l r f g) : l < r := h.1.1

end IsLampertiCoeffs

end Assumptions

section InverseAndProp1

/-- Strict derivative $\Phi'(x) = g(x)^{-1}$ of the Lamperti transform at every $x \in (l, r)$. -/
theorem hasStrictDerivAt_lampertiTransform_on {l r : ℝ} {g : ℝ → ℝ}
    (hg : IsLampertiDiffusion l r g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) {x : ℝ} (hx : x ∈ Ioo l r) :
    HasStrictDerivAt (lampertiTransform g w₀) (g x)⁻¹ x := by
  have hint := intervalIntegrable_inv_of_continuousOn hg.continuousOn
    (fun _ ↦ hg.pos_of_mem_Ioo) hw₀ hx
  have hcont : ContinuousOn (fun u ↦ (g u)⁻¹) (Ioo l r) :=
    (hg.continuousOn.mono Ioo_subset_Icc_self).inv₀ fun u hu ↦ hg.ne_zero_of_mem_Ioo hu
  simpa [lampertiTransform_def] using intervalIntegral.integral_hasStrictDerivAt_right hint
    (hcont.stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (hcont.continuousAt (isOpen_Ioo.mem_nhds hx))

/-- Pointwise derivative $\Phi'(x) = g(x)^{-1}$ of the Lamperti transform on $(l, r)$. -/
theorem hasDerivAt_lampertiTransform_on {l r : ℝ} {g : ℝ → ℝ}
    (hg : IsLampertiDiffusion l r g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) {x : ℝ} (hx : x ∈ Ioo l r) :
    HasDerivAt (lampertiTransform g w₀) (g x)⁻¹ x :=
  (hasStrictDerivAt_lampertiTransform_on hg hw₀ hx).hasDerivAt

/-- Derivative value $\Phi'(x) = g(x)^{-1}$ on $(l, r)$. -/
theorem deriv_lampertiTransform_on {l r : ℝ} {g : ℝ → ℝ}
    (hg : IsLampertiDiffusion l r g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) {x : ℝ} (hx : x ∈ Ioo l r) :
    deriv (lampertiTransform g w₀) x = (g x)⁻¹ :=
  (hasDerivAt_lampertiTransform_on hg hw₀ hx).deriv

/-- Continuity of the Lamperti transform on $(l, r)$. -/
theorem continuousOn_lampertiTransform {l r : ℝ} {g : ℝ → ℝ}
    (hg : IsLampertiDiffusion l r g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) :
    ContinuousOn (lampertiTransform g w₀) (Ioo l r) := fun _ hx ↦
  (hasDerivAt_lampertiTransform_on hg hw₀ hx).continuousAt.continuousWithinAt

/-- Strict monotonicity of the Lamperti transform on $(l, r)$. -/
theorem strictMonoOn_lampertiTransform {l r : ℝ} {g : ℝ → ℝ}
    (hg : IsLampertiDiffusion l r g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) :
    StrictMonoOn (lampertiTransform g w₀) (Ioo l r) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo l r) (continuousOn_lampertiTransform hg hw₀)
    fun x hx ↦ ?_
  rw [interior_Ioo] at hx
  rw [deriv_lampertiTransform_on hg hw₀ hx]
  exact inv_pos.mpr (hg.pos_of_mem_Ioo hx)

/-- $C^4$ smoothness of the Lamperti transform on the open interval $(l, r)$. -/
theorem contDiffOn_lampertiTransform {l r : ℝ} {g : ℝ → ℝ}
    (hg : IsLampertiDiffusion l r g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) :
    ContDiffOn ℝ 4 (lampertiTransform g w₀) (Ioo l r) := by
  have hdiff : DifferentiableOn ℝ (lampertiTransform g w₀) (Ioo l r) := fun _ hx ↦
    (hasDerivAt_lampertiTransform_on hg hw₀ hx).differentiableAt.differentiableWithinAt
  have hinv_c3 : ContDiffOn ℝ 3 (fun x ↦ (g x)⁻¹) (Ioo l r) :=
    (hg.contDiffOn.mono Ioo_subset_Icc_self).inv fun _ hx ↦ hg.ne_zero_of_mem_Ioo hx
  rw [show (4 : ℕ∞ω) = (3 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  exact ⟨hdiff, by simp, hinv_c3.congr fun x hx ↦ deriv_lampertiTransform_on hg hw₀ hx⟩

/-- Surjectivity of $\Phi : (l, r) \to \mathbb{R}$ onto all of $\mathbb{R}$. -/
theorem surjectiveOn_lampertiTransform {l r : ℝ} {g : ℝ → ℝ}
    (hg : IsLampertiDiffusion l r g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (y : ℝ) :
    ∃ x ∈ Ioo l r, lampertiTransform g w₀ x = y := by
  obtain ⟨a, ha_le, ha_mem⟩ := (((hg.tendsto_atBot hw₀).eventually_le_atBot y).and
    (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hw₀.1)))).exists
  obtain ⟨b, hb_ge, hb_mem⟩ := (((hg.tendsto_atTop hw₀).eventually_ge_atTop y).and
    (inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hw₀.2)) self_mem_nhdsWithin)).exists
  have hsub : Icc a b ⊆ Ioo l r := Icc_subset_Ioo ha_mem.1 hb_mem.2
  obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc (ha_mem.2.trans hb_mem.1).le
    ((continuousOn_lampertiTransform hg hw₀).mono hsub) ⟨ha_le, hb_ge⟩
  exact ⟨x, hsub hx_mem, hx_eq⟩

/-- Open-interval inverse $\Phi^{-1} : \mathbb{R} \to (l, r)$ of the Lamperti transform anchored
at $w_0$. -/
noncomputable def lampertiInvOn (l r : ℝ) (g : ℝ → ℝ) (w₀ y : ℝ) : ℝ :=
  Function.invFunOn (lampertiTransform g w₀) (Ioo l r) y

/-- Definitional function equality for `lampertiInvOn`. -/
lemma lampertiInvOn_def (l r : ℝ) (g : ℝ → ℝ) (w₀ : ℝ) :
    lampertiInvOn l r g w₀ = Function.invFunOn (lampertiTransform g w₀) (Ioo l r) := rfl

/-- Pointwise evaluation of `lampertiInvOn`. -/
@[grind =]
lemma lampertiInvOn_apply (l r : ℝ) (g : ℝ → ℝ) (w₀ y : ℝ) :
    lampertiInvOn l r g w₀ y = Function.invFunOn (lampertiTransform g w₀) (Ioo l r) y := rfl

/-- Range confinement $\Phi^{-1}(y) \in (l, r)$ for all $y \in \mathbb{R}$. -/
theorem lampertiInvOn_mem_Ioo {l r : ℝ} {g : ℝ → ℝ}
    (hg : IsLampertiDiffusion l r g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (y : ℝ) :
    lampertiInvOn l r g w₀ y ∈ Ioo l r :=
  Function.invFunOn_mem (surjectiveOn_lampertiTransform hg hw₀ y)

/-- Right-inverse cancellation $\Phi(\Phi^{-1}(y)) = y$ for all $y \in \mathbb{R}$. -/
theorem lampertiTransform_lampertiInvOn {l r : ℝ} {g : ℝ → ℝ}
    (hg : IsLampertiDiffusion l r g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (y : ℝ) :
    lampertiTransform g w₀ (lampertiInvOn l r g w₀ y) = y :=
  Function.invFunOn_eq (surjectiveOn_lampertiTransform hg hw₀ y)

/-- Left-inverse cancellation $\Phi^{-1}(\Phi(x)) = x$ for all $x \in (l, r)$. -/
theorem lampertiInvOn_lampertiTransform {l r : ℝ} {g : ℝ → ℝ}
    (hg : IsLampertiDiffusion l r g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) {x : ℝ} (hx : x ∈ Ioo l r) :
    lampertiInvOn l r g w₀ (lampertiTransform g w₀ x) = x :=
  (strictMonoOn_lampertiTransform hg hw₀).injOn.leftInvOn_invFunOn hx

/-- Bundled order isomorphism $(l, r) \simeq_o \mathbb{R}$ induced by `lampertiTransform` and
`lampertiInvOn`. -/
noncomputable def lampertiOrderIsoOn {l r : ℝ} {g : ℝ → ℝ}
    (hg : IsLampertiDiffusion l r g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) : Ioo l r ≃o ℝ where
  toFun x := lampertiTransform g w₀ x.1
  invFun y := ⟨lampertiInvOn l r g w₀ y, lampertiInvOn_mem_Ioo hg hw₀ y⟩
  left_inv x := Subtype.ext (lampertiInvOn_lampertiTransform hg hw₀ x.2)
  right_inv y := lampertiTransform_lampertiInvOn hg hw₀ y
  map_rel_iff' {x y} := (strictMonoOn_lampertiTransform hg hw₀).le_iff_le x.2 y.2

/-- Pointwise forward evaluation of `lampertiOrderIsoOn`. -/
@[simp, grind =]
lemma lampertiOrderIsoOn_apply {l r : ℝ} {g : ℝ → ℝ}
    (hg : IsLampertiDiffusion l r g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (x : Ioo l r) :
    lampertiOrderIsoOn hg hw₀ x = lampertiTransform g w₀ x.1 := rfl

/-- Coercion of `(lampertiOrderIsoOn ...).symm y` equals `lampertiInvOn`. -/
@[simp, grind =]
lemma coe_lampertiOrderIsoOn_symm {l r : ℝ} {g : ℝ → ℝ}
    (hg : IsLampertiDiffusion l r g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (y : ℝ) :
    ((lampertiOrderIsoOn hg hw₀).symm y : ℝ) = lampertiInvOn l r g w₀ y := rfl

/-- Strict monotonicity of $\Phi^{-1} : \mathbb{R} \to \mathbb{R}$. -/
theorem strictMono_lampertiInvOn {l r : ℝ} {g : ℝ → ℝ}
    (hg : IsLampertiDiffusion l r g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) :
    StrictMono (lampertiInvOn l r g w₀) :=
  fun _ _ hab ↦ (lampertiOrderIsoOn hg hw₀).symm.strictMono hab

/-- Bijectivity of $\Phi^{-1}$ from $\mathbb{R}$ onto $(l, r)$. -/
theorem bijOn_lampertiInvOn {l r : ℝ} {g : ℝ → ℝ}
    (hg : IsLampertiDiffusion l r g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) :
    Set.BijOn (lampertiInvOn l r g w₀) Set.univ (Ioo l r) :=
  ⟨fun y _ ↦ lampertiInvOn_mem_Ioo hg hw₀ y,
    (strictMono_lampertiInvOn hg hw₀).injective.injOn,
    fun x hx ↦ ⟨lampertiTransform g w₀ x, mem_univ _, lampertiInvOn_lampertiTransform hg hw₀ hx⟩⟩

/-- Continuity of $\Phi^{-1} : \mathbb{R} \to \mathbb{R}$. -/
theorem continuous_lampertiInvOn {l r : ℝ} {g : ℝ → ℝ}
    (hg : IsLampertiDiffusion l r g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) :
    Continuous (lampertiInvOn l r g w₀) :=
  continuous_subtype_val.comp (lampertiOrderIsoOn hg hw₀).symm.continuous

/-- Boundary convergence $\Phi^{-1}(y) \searrow l$ as $y \to -\infty$. -/
theorem tendsto_lampertiInvOn_atBot {l r : ℝ} {g : ℝ → ℝ}
    (hg : IsLampertiDiffusion l r g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) :
    Tendsto (lampertiInvOn l r g w₀) atBot (𝓝[>] l) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨(nhds_basis_Ioo l).tendsto_right_iff.mpr fun ⟨a, b⟩ ⟨ha, hb⟩ ↦ ?_,
    Eventually.of_forall fun y ↦ (lampertiInvOn_mem_Ioo hg hw₀ y).1⟩
  let x : ℝ := (l + min b r) / 2
  have hmin : l < min b r := lt_min hb hg.lt
  have hx_mem : x ∈ Ioo l r :=
    ⟨by dsimp only [x]; linarith, by dsimp only [x]; linarith [min_le_right b r]⟩
  have hx_lt_b : x < b := by dsimp only [x]; linarith [min_le_left b r]
  refine (eventually_le_atBot (lampertiTransform g w₀ x)).mono fun y hy ↦ ?_
  have hy_le : lampertiInvOn l r g w₀ y ≤ x := by
    calc lampertiInvOn l r g w₀ y
      _ ≤ lampertiInvOn l r g w₀ (lampertiTransform g w₀ x) :=
          (strictMono_lampertiInvOn hg hw₀).monotone hy
      _ = x := lampertiInvOn_lampertiTransform hg hw₀ hx_mem
  exact ⟨ha.trans (lampertiInvOn_mem_Ioo hg hw₀ y).1, hy_le.trans_lt hx_lt_b⟩

/-- Boundary convergence $\Phi^{-1}(y) \nearrow r$ as $y \to +\infty$. -/
theorem tendsto_lampertiInvOn_atTop {l r : ℝ} {g : ℝ → ℝ}
    (hg : IsLampertiDiffusion l r g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) :
    Tendsto (lampertiInvOn l r g w₀) atTop (𝓝[<] r) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨(nhds_basis_Ioo r).tendsto_right_iff.mpr fun ⟨a, b⟩ ⟨ha, hb⟩ ↦ ?_,
    Eventually.of_forall fun y ↦ (lampertiInvOn_mem_Ioo hg hw₀ y).2⟩
  let x : ℝ := (max a l + r) / 2
  have hmax : max a l < r := max_lt ha hg.lt
  have hx_mem : x ∈ Ioo l r :=
    ⟨by dsimp only [x]; linarith [le_max_right a l], by dsimp only [x]; linarith⟩
  have ha_lt_x : a < x := by dsimp only [x]; linarith [le_max_left a l]
  refine (eventually_ge_atTop (lampertiTransform g w₀ x)).mono fun y hy ↦ ?_
  have hx_le : x ≤ lampertiInvOn l r g w₀ y := by
    calc x
      _ = lampertiInvOn l r g w₀ (lampertiTransform g w₀ x) :=
          (lampertiInvOn_lampertiTransform hg hw₀ hx_mem).symm
      _ ≤ lampertiInvOn l r g w₀ y := (strictMono_lampertiInvOn hg hw₀).monotone hy
  exact ⟨ha_lt_x.trans_le hx_le, (lampertiInvOn_mem_Ioo hg hw₀ y).2.trans hb⟩

/-- Pointwise derivative $(\Phi^{-1})'(y) = g(\Phi^{-1}(y))$ at every $y \in \mathbb{R}$. -/
theorem hasDerivAt_lampertiInvOn {l r : ℝ} {g : ℝ → ℝ}
    (hg : IsLampertiDiffusion l r g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (y : ℝ) :
    HasDerivAt (lampertiInvOn l r g w₀) (g (lampertiInvOn l r g w₀ y)) y := by
  let Ψ := lampertiInvOn l r g w₀
  have hx : Ψ y ∈ Ioo l r := lampertiInvOn_mem_Ioo hg hw₀ y
  have hd := hasDerivAt_lampertiTransform_on hg hw₀ hx
  simpa using hd.of_local_left_inverse (continuous_lampertiInvOn hg hw₀).continuousAt
    (inv_ne_zero (hg.ne_zero_of_mem_Ioo hx))
    (Eventually.of_forall (lampertiTransform_lampertiInvOn hg hw₀))

/-- Derivative formula $(\Phi^{-1})'(y) = g(\Phi^{-1}(y))$ for all $y \in \mathbb{R}$. -/
theorem deriv_lampertiInvOn {l r : ℝ} {g : ℝ → ℝ}
    (hg : IsLampertiDiffusion l r g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (y : ℝ) :
    deriv (lampertiInvOn l r g w₀) y = g (lampertiInvOn l r g w₀ y) :=
  (hasDerivAt_lampertiInvOn hg hw₀ y).deriv

private lemma contDiff_lampertiInvOn_le_four {l r : ℝ} {g : ℝ → ℝ}
    (hg : IsLampertiDiffusion l r g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) :
    ∀ k : ℕ, k ≤ 4 → ContDiff ℝ k (lampertiInvOn l r g w₀) := by
  intro k hk
  induction k with
  | zero => exact contDiff_zero.mpr (continuous_lampertiInvOn hg hw₀)
  | succ k ih =>
    have hk3 : k ≤ 3 := Nat.le_of_lt_succ hk
    have hcomp : ContDiff ℝ k (g ∘ lampertiInvOn l r g w₀) :=
      (hg.contDiffOn.of_le (by exact_mod_cast hk3)).comp_contDiff
        (ih (Nat.le_trans hk3 (by norm_num)))
        fun y ↦ Ioo_subset_Icc_self (lampertiInvOn_mem_Ioo hg hw₀ y)
    rw [show ((k + 1 : ℕ) : ℕ∞ω) = (k : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨fun y ↦ (hasDerivAt_lampertiInvOn hg hw₀ y).differentiableAt, by simp,
      (funext (deriv_lampertiInvOn hg hw₀)) ▸ hcomp⟩

/-- Global $C^1(\mathbb{R})$ regularity of $\Phi^{-1}$. -/
theorem contDiff_lampertiInvOn_one {l r : ℝ} {g : ℝ → ℝ}
    (hg : IsLampertiDiffusion l r g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) :
    ContDiff ℝ 1 (lampertiInvOn l r g w₀) :=
  contDiff_lampertiInvOn_le_four hg hw₀ 1 (by norm_num)

/-- Global $C^4(\mathbb{R})$ regularity of $\Phi^{-1}$. -/
theorem contDiff_lampertiInvOn_four {l r : ℝ} {g : ℝ → ℝ}
    (hg : IsLampertiDiffusion l r g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) :
    ContDiff ℝ 4 (lampertiInvOn l r g w₀) :=
  contDiff_lampertiInvOn_le_four hg hw₀ 4 le_rfl

/-- Lipschitz constant $L_{\Phi^{-1}} = \sup_{x \in [l, r]} |g(x)| \in \mathbb{R}_{\ge 0}$
associated with the inverse Lamperti transform. -/
noncomputable def lampertiInvLipConst (l r : ℝ) (g : ℝ → ℝ) : ℝ≥0 :=
  Real.toNNReal (sSup ((fun x ↦ |g x|) '' Icc l r))

/-- Definitional unfolding for `lampertiInvLipConst`. -/
lemma lampertiInvLipConst_def (l r : ℝ) (g : ℝ → ℝ) :
    lampertiInvLipConst l r g = Real.toNNReal (sSup ((fun x ↦ |g x|) '' Icc l r)) := rfl

/-- Uniform derivative bound $|(\Phi^{-1})'(y)| \le L_{\Phi^{-1}}$ for all $y \in \mathbb{R}$. -/
theorem abs_deriv_lampertiInvOn_le {l r : ℝ} {g : ℝ → ℝ}
    (hg : IsLampertiDiffusion l r g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (y : ℝ) :
    |deriv (lampertiInvOn l r g w₀) y| ≤ lampertiInvLipConst l r g := by
  rw [deriv_lampertiInvOn hg hw₀ y]
  have hle := hg.continuousOn.abs.le_sSup_image_Icc
    (Ioo_subset_Icc_self (lampertiInvOn_mem_Ioo hg hw₀ y))
  simpa [lampertiInvLipConst_def, Real.coe_toNNReal _ ((abs_nonneg _).trans hle)] using hle

/-- Global Lipschitz continuity of $\Phi^{-1}$ with constant $L_{\Phi^{-1}}$. -/
theorem lipschitzWith_lampertiInvOn {l r : ℝ} {g : ℝ → ℝ}
    (hg : IsLampertiDiffusion l r g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) :
    LipschitzWith (lampertiInvLipConst l r g) (lampertiInvOn l r g w₀) := by
  refine lipschitzWith_of_nnNorm_deriv_le
    ((contDiff_lampertiInvOn_one hg hw₀).differentiable one_ne_zero) fun y ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  exact abs_deriv_lampertiInvOn_le hg hw₀ y

/-- Uniform range boundedness of $\Phi^{-1}$: there exists $C$ such that $|\Phi^{-1}(y)| \le C$
for all $y \in \mathbb{R}$. -/
theorem bddRange_lampertiInvOn {l r : ℝ} {g : ℝ → ℝ}
    (hg : IsLampertiDiffusion l r g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) :
    ∃ C : ℝ, ∀ y : ℝ, |lampertiInvOn l r g w₀ y| ≤ C := by
  refine ⟨max |l| |r|, fun y ↦ ?_⟩
  have hy := lampertiInvOn_mem_Ioo hg hw₀ y
  exact abs_le.mpr ⟨by linarith [hy.1, neg_abs_le l, le_max_left |l| |r|],
    by linarith [hy.2, le_abs_self r, le_max_right |l| |r|]⟩

end InverseAndProp1

section ModifiedDriftAndProp2

/-- Unshifted reduced drift $\tilde{H}(y) = f(\Phi^{-1}(y))/g(\Phi^{-1}(y)) -
\frac{1}{2} g'(\Phi^{-1}(y))$. -/
noncomputable def lampertiTildeH (l r : ℝ) (f g : ℝ → ℝ) (w₀ y : ℝ) : ℝ :=
  f (lampertiInvOn l r g w₀ y) / g (lampertiInvOn l r g w₀ y) -
    (1 / 2 : ℝ) * deriv g (lampertiInvOn l r g w₀ y)

/-- Definitional function equality for `lampertiTildeH`. -/
lemma lampertiTildeH_def (l r : ℝ) (f g : ℝ → ℝ) (w₀ : ℝ) :
    lampertiTildeH l r f g w₀ = fun y ↦
      f (lampertiInvOn l r g w₀ y) / g (lampertiInvOn l r g w₀ y) -
        (1 / 2 : ℝ) * deriv g (lampertiInvOn l r g w₀ y) := rfl

/-- Pointwise evaluation of `lampertiTildeH`. -/
@[simp, grind =]
lemma lampertiTildeH_apply (l r : ℝ) (f g : ℝ → ℝ) (w₀ y : ℝ) :
    lampertiTildeH l r f g w₀ y =
      f (lampertiInvOn l r g w₀ y) / g (lampertiInvOn l r g w₀ y) -
        (1 / 2 : ℝ) * deriv g (lampertiInvOn l r g w₀ y) := rfl

/-- Shifted reduced drift $H(y) = \tilde{H}(y) - \mu$ used in the Lie–Trotter splitting. -/
noncomputable def lampertiH (l r : ℝ) (f g : ℝ → ℝ) (w₀ μ y : ℝ) : ℝ :=
  lampertiTildeH l r f g w₀ y - μ

/-- Definitional function equality for `lampertiH`. -/
lemma lampertiH_def (l r : ℝ) (f g : ℝ → ℝ) (w₀ μ : ℝ) :
    lampertiH l r f g w₀ μ = fun y ↦ lampertiTildeH l r f g w₀ y - μ := rfl

/-- Pointwise evaluation of `lampertiH`. -/
@[simp, grind =]
lemma lampertiH_apply (l r : ℝ) (f g : ℝ → ℝ) (w₀ μ y : ℝ) :
    lampertiH l r f g w₀ μ y = lampertiTildeH l r f g w₀ y - μ := rfl

/-- Evaluating $\tilde{H}$ at $\Phi(x)$ for $x \in (l, r)$ recovers
$f(x)/g(x) - \frac{1}{2} g'(x)$. -/
theorem lampertiTildeH_lampertiTransform {l r : ℝ} (f : ℝ → ℝ) {g : ℝ → ℝ}
    (hg : IsLampertiDiffusion l r g) {w₀ x : ℝ} (hw₀ : w₀ ∈ Ioo l r) (hx : x ∈ Ioo l r) :
    lampertiTildeH l r f g w₀ (lampertiTransform g w₀ x) =
      f x / g x - (1 / 2 : ℝ) * deriv g x := by
  rw [lampertiTildeH_apply, lampertiInvOn_lampertiTransform hg hw₀ hx]

/-- The derivative of $H(y) = \tilde{H}(y) - \mu$ is independent of $\mu$. -/
lemma deriv_lampertiH_eq_deriv_lampertiTildeH (l r : ℝ) (f g : ℝ → ℝ) (w₀ μ : ℝ) :
    deriv (lampertiH l r f g w₀ μ) = deriv (lampertiTildeH l r f g w₀) := by
  ext y
  rw [lampertiH_def]
  exact deriv_sub_const μ

private lemma bddAbove_deriv_Ioo {l r : ℝ} (hlr : l < r) {k : ℕ} {n : ℕ∞ω} (hkn : (k : ℕ∞ω) ≤ n)
    {h : ℝ → ℝ} (hh : ContDiffOn ℝ n h (Icc l r)) :
    ∃ C : ℝ, ∀ x ∈ Ioo l r, |deriv^[k] h x| ≤ C := by
  have hc := (hh.continuousOn_iteratedDerivWithin hkn (uniqueDiffOn_Icc hlr)).abs
  obtain ⟨C, hC⟩ := bddAbove_def.mp (isCompact_Icc.bddAbove_image hc)
  refine ⟨C, fun x hx ↦ ?_⟩
  have hcat := (hh.mono Ioo_subset_Icc_self).contDiffAt (isOpen_Ioo.mem_nhds hx)
  rw [← iteratedDeriv_eq_iterate, ← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hlr)
    (hcat.of_le hkn) (Ioo_subset_Icc_self hx)]
  exact hC _ (mem_image_of_mem _ (Ioo_subset_Icc_self hx))

private lemma hasDerivAt_deriv_Ioo {l r : ℝ} {k : ℕ} {n : ℕ∞ω} (hkn : ((k + 1 : ℕ) : ℕ∞ω) ≤ n)
    {h : ℝ → ℝ} (hh : ContDiffOn ℝ n h (Icc l r)) {x : ℝ} (hx : x ∈ Ioo l r) :
    HasDerivAt (deriv^[k] h) (deriv^[k + 1] h x) x := by
  have hcd : ContDiffOn ℝ (k + 1 : ℕ) h (Ioo l r) := (hh.mono Ioo_subset_Icc_self).of_le hkn
  have hstep : ∀ m : ℕ, (m + 1 : ℕ) ≤ k + 1 →
      ContDiffOn ℝ ((k + 1 - m : ℕ) : ℕ∞ω) (deriv^[m] h) (Ioo l r) := by
    intro m
    induction m with
    | zero => intro _; simpa using hcd
    | succ m ih =>
      intro hm
      have hsucc : ((k + 1 - (m + 1) : ℕ) : ℕ∞ω) + 1 ≤ ((k + 1 - m : ℕ) : ℕ∞ω) := by
        norm_cast; omega
      rw [Function.iterate_succ']
      exact (ih (Nat.le_of_succ_le hm)).deriv_of_isOpen isOpen_Ioo hsucc
  have hdiff : DifferentiableAt ℝ (deriv^[k] h) x :=
    ((hstep k le_rfl).differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hx)
  simpa [Function.iterate_succ_apply'] using hdiff.hasDerivAt

/-- First derivative formula for the modified drift $H$:
$H'(y) = f'(\Phi^{-1}(y)) - \frac{f(\Phi^{-1}(y)) g'(\Phi^{-1}(y))}{g(\Phi^{-1}(y))}
- \frac{1}{2} g''(\Phi^{-1}(y)) g(\Phi^{-1}(y))$. -/
theorem hasDerivAt_lampertiH {l r : ℝ} {f g : ℝ → ℝ}
    (hfg : IsLampertiCoeffs l r f g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (μ y : ℝ) :
    HasDerivAt (lampertiH l r f g w₀ μ)
      (deriv f (lampertiInvOn l r g w₀ y) -
        f (lampertiInvOn l r g w₀ y) * deriv g (lampertiInvOn l r g w₀ y) /
          g (lampertiInvOn l r g w₀ y) -
        (1 / 2 : ℝ) * deriv (deriv g) (lampertiInvOn l r g w₀ y) *
          g (lampertiInvOn l r g w₀ y)) y := by
  let Ψ := lampertiInvOn l r g w₀
  have hx : Ψ y ∈ Ioo l r := lampertiInvOn_mem_Ioo hfg.diffusion hw₀ y
  have hΨ := hasDerivAt_lampertiInvOn hfg.diffusion hw₀ y
  have hf0 := hasDerivAt_deriv_Ioo (k := 0) (by norm_num) hfg.drift.contDiffOn hx
  have hg0 := hasDerivAt_deriv_Ioo (k := 0) (by norm_num) hfg.diffusion.contDiffOn hx
  have hg1 := hasDerivAt_deriv_Ioo (k := 1) (by norm_num) hfg.diffusion.contDiffOn hx
  have hne : g (Ψ y) ≠ 0 := hfg.diffusion.ne_zero_of_mem_Ioo hx
  refine ((((hf0.comp y hΨ).div (hg0.comp y hΨ) hne).sub
    ((hg1.comp y hΨ).const_mul (1 / 2 : ℝ))).sub_const μ).congr_deriv ?_
  dsimp only [Function.comp_apply, Ψ] at hne ⊢
  simp only [Function.iterate_zero, Function.iterate_succ, Function.comp_apply, id_eq]
  field_simp [hne]

/-- Value of $H'(y)$ at every $y \in \mathbb{R}$. -/
theorem deriv_lampertiH {l r : ℝ} {f g : ℝ → ℝ}
    (hfg : IsLampertiCoeffs l r f g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (μ y : ℝ) :
    deriv (lampertiH l r f g w₀ μ) y =
      deriv f (lampertiInvOn l r g w₀ y) -
        f (lampertiInvOn l r g w₀ y) * deriv g (lampertiInvOn l r g w₀ y) /
          g (lampertiInvOn l r g w₀ y) -
        (1 / 2 : ℝ) * deriv (deriv g) (lampertiInvOn l r g w₀ y) *
          g (lampertiInvOn l r g w₀ y) :=
  (hasDerivAt_lampertiH hfg hw₀ μ y).deriv

/-- Second derivative formula for the modified drift $H$. -/
theorem hasDerivAt_deriv_lampertiH {l r : ℝ} {f g : ℝ → ℝ}
    (hfg : IsLampertiCoeffs l r f g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (μ y : ℝ) :
    HasDerivAt (deriv (lampertiH l r f g w₀ μ))
      (deriv (deriv f) (lampertiInvOn l r g w₀ y) * g (lampertiInvOn l r g w₀ y) -
        deriv f (lampertiInvOn l r g w₀ y) * deriv g (lampertiInvOn l r g w₀ y) -
        f (lampertiInvOn l r g w₀ y) * deriv (deriv g) (lampertiInvOn l r g w₀ y) +
        f (lampertiInvOn l r g w₀ y) * (deriv g (lampertiInvOn l r g w₀ y)) ^ 2 /
          g (lampertiInvOn l r g w₀ y) -
        (1 / 2 : ℝ) * deriv (deriv (deriv g)) (lampertiInvOn l r g w₀ y) *
          (g (lampertiInvOn l r g w₀ y)) ^ 2 -
        (1 / 2 : ℝ) * deriv (deriv g) (lampertiInvOn l r g w₀ y) *
          deriv g (lampertiInvOn l r g w₀ y) * g (lampertiInvOn l r g w₀ y)) y := by
  let Ψ := lampertiInvOn l r g w₀
  rw [show deriv (lampertiH l r f g w₀ μ) = fun z ↦
      deriv f (Ψ z) - f (Ψ z) * deriv g (Ψ z) / g (Ψ z) -
        (1 / 2 : ℝ) * deriv (deriv g) (Ψ z) * g (Ψ z) from funext (deriv_lampertiH hfg hw₀ μ)]
  have hx : Ψ y ∈ Ioo l r := lampertiInvOn_mem_Ioo hfg.diffusion hw₀ y
  have hΨ := hasDerivAt_lampertiInvOn hfg.diffusion hw₀ y
  have hf0 := hasDerivAt_deriv_Ioo (k := 0) (by norm_num) hfg.drift.contDiffOn hx
  have hf1 := hasDerivAt_deriv_Ioo (k := 1) (by norm_num) hfg.drift.contDiffOn hx
  have hg0 := hasDerivAt_deriv_Ioo (k := 0) (by norm_num) hfg.diffusion.contDiffOn hx
  have hg1 := hasDerivAt_deriv_Ioo (k := 1) (by norm_num) hfg.diffusion.contDiffOn hx
  have hg2 := hasDerivAt_deriv_Ioo (k := 2) (by norm_num) hfg.diffusion.contDiffOn hx
  have hne : g (Ψ y) ≠ 0 := hfg.diffusion.ne_zero_of_mem_Ioo hx
  have ht1 := hf1.comp y hΨ
  have ht2 := ((hf0.comp y hΨ).mul (hg1.comp y hΨ)).div (hg0.comp y hΨ) hne
  have ht3 := ((hg2.comp y hΨ).const_mul (1 / 2 : ℝ)).mul (hg0.comp y hΨ)
  refine ((ht1.sub ht2).sub ht3).congr_deriv ?_
  dsimp only [Function.comp_apply, Pi.mul_apply, Pi.div_apply, Ψ] at hne ⊢
  simp only [Function.iterate_zero, Function.iterate_succ, Function.comp_apply, id_eq]
  field_simp [hne]
  ring

/-- Value of $H''(y)$ at every $y \in \mathbb{R}$. -/
theorem deriv_deriv_lampertiH {l r : ℝ} {f g : ℝ → ℝ}
    (hfg : IsLampertiCoeffs l r f g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (μ y : ℝ) :
    deriv (deriv (lampertiH l r f g w₀ μ)) y =
      deriv (deriv f) (lampertiInvOn l r g w₀ y) * g (lampertiInvOn l r g w₀ y) -
        deriv f (lampertiInvOn l r g w₀ y) * deriv g (lampertiInvOn l r g w₀ y) -
        f (lampertiInvOn l r g w₀ y) * deriv (deriv g) (lampertiInvOn l r g w₀ y) +
        f (lampertiInvOn l r g w₀ y) * (deriv g (lampertiInvOn l r g w₀ y)) ^ 2 /
          g (lampertiInvOn l r g w₀ y) -
        (1 / 2 : ℝ) * deriv (deriv (deriv g)) (lampertiInvOn l r g w₀ y) *
          (g (lampertiInvOn l r g w₀ y)) ^ 2 -
        (1 / 2 : ℝ) * deriv (deriv g) (lampertiInvOn l r g w₀ y) *
          deriv g (lampertiInvOn l r g w₀ y) * g (lampertiInvOn l r g w₀ y) :=
  (hasDerivAt_deriv_lampertiH hfg hw₀ μ y).deriv

/-- Global $C^2(\mathbb{R})$ smoothness of the modified drift $H$. -/
theorem contDiff_lampertiH {l r : ℝ} {f g : ℝ → ℝ}
    (hfg : IsLampertiCoeffs l r f g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (μ : ℝ) :
    ContDiff ℝ 2 (lampertiH l r f g w₀ μ) := by
  have hf_oo : ContDiffOn ℝ 2 f (Ioo l r) := hfg.drift.contDiffOn.mono Ioo_subset_Icc_self
  have hg_oo : ContDiffOn ℝ 3 g (Ioo l r) := hfg.diffusion.contDiffOn.mono Ioo_subset_Icc_self
  have hdg_oo : ContDiffOn ℝ 2 (deriv g) (Ioo l r) :=
    hg_oo.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have h_base : ContDiffOn ℝ 2 (fun x ↦ f x / g x - (1 / 2 : ℝ) * deriv g x - μ) (Ioo l r) :=
    ((hf_oo.div (hg_oo.of_le (by norm_num)) fun x hx ↦ hfg.diffusion.ne_zero_of_mem_Ioo hx).sub
      (contDiffOn_const.mul hdg_oo)).sub contDiffOn_const
  exact h_base.comp_contDiff ((contDiff_lampertiInvOn_four hfg.diffusion hw₀).of_le (by norm_num))
    (lampertiInvOn_mem_Ioo hfg.diffusion hw₀)

/-- Uniform $C^2_b$-norm constant $L_H = \sup |\tilde{H}| + \sup |\tilde{H}'| + \sup |\tilde{H}''|$,
independent of $\mu$. -/
noncomputable def lampertiHConst (l r : ℝ) (f g : ℝ → ℝ) (w₀ : ℝ) : ℝ :=
  sSup ((fun y ↦ |lampertiTildeH l r f g w₀ y|) '' univ) +
    sSup ((fun y ↦ |deriv (lampertiTildeH l r f g w₀) y|) '' univ) +
    sSup ((fun y ↦ |deriv (deriv (lampertiTildeH l r f g w₀)) y|) '' univ)

/-- Definitional unfolding for `lampertiHConst`. -/
lemma lampertiHConst_def (l r : ℝ) (f g : ℝ → ℝ) (w₀ : ℝ) :
    lampertiHConst l r f g w₀ =
      sSup ((fun y ↦ |lampertiTildeH l r f g w₀ y|) '' univ) +
        sSup ((fun y ↦ |deriv (lampertiTildeH l r f g w₀) y|) '' univ) +
        sSup ((fun y ↦ |deriv (deriv (lampertiTildeH l r f g w₀)) y|) '' univ) := rfl

private lemma sSup_abs_image_nonneg (φ : ℝ → ℝ) :
    0 ≤ sSup ((fun y ↦ |φ y|) '' univ) :=
  Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _

/-- Nonnegativity of `lampertiHConst` for arbitrary coefficients. -/
theorem lampertiHConst_nonneg (l r : ℝ) (f g : ℝ → ℝ) (w₀ : ℝ) :
    0 ≤ lampertiHConst l r f g w₀ :=
  add_nonneg (add_nonneg (sSup_abs_image_nonneg _) (sSup_abs_image_nonneg _))
    (sSup_abs_image_nonneg _)

private lemma bddAbove_abs_div_Ioo {l r : ℝ} {f g : ℝ → ℝ} (hfg : IsLampertiCoeffs l r f g) :
    ∃ C : ℝ, ∀ x ∈ Ioo l r, |f x / g x| ≤ C := by
  obtain ⟨Ll, Lr, hLl, hLr⟩ := hfg.boundaryDecay
  let q : ℝ → ℝ := fun x ↦ if x = l then Ll else if x = r then Lr else f x / g x
  have hql : q l = Ll := by simp [q]
  have hqr : q r = Lr := by simp [q, hfg.lt.ne']
  have hq_Ioo : ∀ x ∈ Ioo l r, q x = f x / g x := fun x hx ↦ by simp [q, hx.1.ne', hx.2.ne]
  have hq_cont : ContinuousOn q (Icc l r) := by
    intro x hx
    by_cases hxl : x = l
    · subst x
      have hIco : Ico l r ∈ 𝓝[Icc l r] l := mem_of_superset
        (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hfg.lt)))
        fun _ hy ↦ ⟨hy.1.1, hy.2⟩
      refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hIco
      rw [ContinuousWithinAt, hql, ← insert_left_Ioo hfg.lt, nhdsWithin_insert, tendsto_sup]
      exact ⟨hql ▸ tendsto_pure_nhds q l,
        (hLl.mono_left (nhdsWithin_mono l Ioo_subset_Ioi_self)).congr'
          (Eventually.mono self_mem_nhdsWithin fun y hy ↦ (hq_Ioo y hy).symm)⟩
    · by_cases hxr : x = r
      · subst x
        have hIoc : Ioc l r ∈ 𝓝[Icc l r] r := mem_of_superset
          (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds hfg.lt)))
          fun _ hy ↦ ⟨hy.2, hy.1.2⟩
        refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hIoc
        rw [ContinuousWithinAt, hqr, ← insert_right_Ioo hfg.lt, nhdsWithin_insert, tendsto_sup]
        exact ⟨hqr ▸ tendsto_pure_nhds q r,
          (hLr.mono_left (nhdsWithin_mono r Ioo_subset_Iio_self)).congr'
            (Eventually.mono self_mem_nhdsWithin fun y hy ↦ (hq_Ioo y hy).symm)⟩
      · have hcont_div : ContinuousOn (fun y ↦ f y / g y) (Ioo l r) :=
          (hfg.drift.continuousOn.mono Ioo_subset_Icc_self).div
            (hfg.diffusion.continuousOn.mono Ioo_subset_Icc_self)
            fun y hy ↦ hfg.diffusion.ne_zero_of_mem_Ioo hy
        have hnhds : Ioo l r ∈ 𝓝 x :=
          isOpen_Ioo.mem_nhds ⟨lt_of_le_of_ne hx.1 (Ne.symm hxl), lt_of_le_of_ne hx.2 hxr⟩
        exact ((hcont_div.continuousAt hnhds).congr
          (Eventually.mono hnhds fun y hy ↦ (hq_Ioo y hy).symm)).continuousWithinAt
  obtain ⟨C, hC⟩ := bddAbove_def.mp (isCompact_Icc.bddAbove_image hq_cont.abs)
  exact ⟨C, fun x hx ↦ hq_Ioo x hx ▸ hC _ (mem_image_of_mem _ (Ioo_subset_Icc_self hx))⟩

/-- Uniform boundedness of $\{|\tilde{H}(y)| : y \in \mathbb{R}\}$. -/
theorem bddAbove_image_abs_lampertiTildeH {l r : ℝ} {f g : ℝ → ℝ}
    (hfg : IsLampertiCoeffs l r f g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) :
    BddAbove ((fun y ↦ |lampertiTildeH l r f g w₀ y|) '' univ) := by
  obtain ⟨Cq, hCq⟩ := bddAbove_abs_div_Ioo hfg
  obtain ⟨Cg1, hCg1⟩ := bddAbove_deriv_Ioo hfg.lt (k := 1) (by norm_num) hfg.diffusion.contDiffOn
  refine ⟨Cq + (1 / 2 : ℝ) * Cg1, ?_⟩
  rintro _ ⟨y, _, rfl⟩
  dsimp only
  have hx := lampertiInvOn_mem_Ioo hfg.diffusion hw₀ y
  rw [lampertiTildeH_apply]
  have h2 : |(1 / 2 : ℝ) * deriv g (lampertiInvOn l r g w₀ y)| ≤ (1 / 2 : ℝ) * Cg1 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left (by simpa using hCg1 _ hx) (by norm_num)
  exact (abs_sub _ _).trans (add_le_add (hCq _ hx) h2)

/-- Uniform boundedness of $\{|\tilde{H}'(y)| : y \in \mathbb{R}\}$. -/
theorem bddAbove_image_abs_deriv_lampertiTildeH {l r : ℝ} {f g : ℝ → ℝ}
    (hfg : IsLampertiCoeffs l r f g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) :
    BddAbove ((fun y ↦ |deriv (lampertiTildeH l r f g w₀) y|) '' univ) := by
  obtain ⟨Cq, hCq⟩ := bddAbove_abs_div_Ioo hfg
  obtain ⟨Cf1, hCf1⟩ := bddAbove_deriv_Ioo hfg.lt (k := 1) (by norm_num) hfg.drift.contDiffOn
  obtain ⟨Cg0, hCg0⟩ := bddAbove_deriv_Ioo hfg.lt (k := 0) (by norm_num) hfg.diffusion.contDiffOn
  obtain ⟨Cg1, hCg1⟩ := bddAbove_deriv_Ioo hfg.lt (k := 1) (by norm_num) hfg.diffusion.contDiffOn
  obtain ⟨Cg2, hCg2⟩ := bddAbove_deriv_Ioo hfg.lt (k := 2) (by norm_num) hfg.diffusion.contDiffOn
  have hCq_nn : 0 ≤ Cq := (abs_nonneg _).trans (hCq w₀ hw₀)
  have hCg2_nn : 0 ≤ Cg2 := (abs_nonneg _).trans (hCg2 w₀ hw₀)
  refine ⟨Cf1 + Cq * Cg1 + (1 / 2 : ℝ) * (Cg2 * Cg0), ?_⟩
  rintro _ ⟨y, _, rfl⟩
  dsimp only
  have hx := lampertiInvOn_mem_Ioo hfg.diffusion hw₀ y
  rw [← deriv_lampertiH_eq_deriv_lampertiTildeH l r f g w₀ 0, deriv_lampertiH hfg hw₀ 0 y]
  set x := lampertiInvOn l r g w₀ y
  have h2 : |f x * deriv g x / g x| ≤ Cq * Cg1 := by
    rw [mul_div_right_comm, abs_mul]
    exact mul_le_mul (hCq x hx) (by simpa using hCg1 x hx) (abs_nonneg _) hCq_nn
  have h3 : |(1 / 2 : ℝ) * deriv (deriv g) x * g x| ≤ (1 / 2 : ℝ) * (Cg2 * Cg0) := by
    rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (by simpa using hCg2 x hx) (by simpa using hCg0 x hx) (abs_nonneg _) hCg2_nn)
      (by norm_num)
  exact (abs_sub _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add (by simpa using hCf1 x hx) h2)) h3)

private lemma abs_six_combo_le (a b c d e f : ℝ) :
    |a - b - c + d - e - f| ≤ |a| + |b| + |c| + |d| + |e| + |f| := by
  linarith [abs_sub (a - b - c + d - e) f, abs_sub (a - b - c + d) e,
    abs_add_le (a - b - c) d, abs_sub (a - b) c, abs_sub a b]

/-- Uniform boundedness of $\{|\tilde{H}''(y)| : y \in \mathbb{R}\}$. -/
theorem bddAbove_image_abs_deriv_deriv_lampertiTildeH {l r : ℝ} {f g : ℝ → ℝ}
    (hfg : IsLampertiCoeffs l r f g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) :
    BddAbove ((fun y ↦ |deriv (deriv (lampertiTildeH l r f g w₀)) y|) '' univ) := by
  obtain ⟨Cq, hCq⟩ := bddAbove_abs_div_Ioo hfg
  obtain ⟨Cf0, hCf0⟩ := bddAbove_deriv_Ioo hfg.lt (k := 0) (by norm_num) hfg.drift.contDiffOn
  obtain ⟨Cf1, hCf1⟩ := bddAbove_deriv_Ioo hfg.lt (k := 1) (by norm_num) hfg.drift.contDiffOn
  obtain ⟨Cf2, hCf2⟩ := bddAbove_deriv_Ioo hfg.lt (k := 2) (by norm_num) hfg.drift.contDiffOn
  obtain ⟨Cg0, hCg0⟩ := bddAbove_deriv_Ioo hfg.lt (k := 0) (by norm_num) hfg.diffusion.contDiffOn
  obtain ⟨Cg1, hCg1⟩ := bddAbove_deriv_Ioo hfg.lt (k := 1) (by norm_num) hfg.diffusion.contDiffOn
  obtain ⟨Cg2, hCg2⟩ := bddAbove_deriv_Ioo hfg.lt (k := 2) (by norm_num) hfg.diffusion.contDiffOn
  obtain ⟨Cg3, hCg3⟩ := bddAbove_deriv_Ioo hfg.lt (k := 3) (by norm_num) hfg.diffusion.contDiffOn
  have hCq_nn : 0 ≤ Cq := (abs_nonneg _).trans (hCq w₀ hw₀)
  have hCf0_nn : 0 ≤ Cf0 := (abs_nonneg _).trans (hCf0 w₀ hw₀)
  have hCf1_nn : 0 ≤ Cf1 := (abs_nonneg _).trans (hCf1 w₀ hw₀)
  have hCf2_nn : 0 ≤ Cf2 := (abs_nonneg _).trans (hCf2 w₀ hw₀)
  have hCg3_nn : 0 ≤ Cg3 := (abs_nonneg _).trans (hCg3 w₀ hw₀)
  refine ⟨Cf2 * Cg0 + Cf1 * Cg1 + Cf0 * Cg2 + Cq * Cg1 ^ 2 +
    (1 / 2 : ℝ) * (Cg3 * Cg0 ^ 2) + (1 / 2 : ℝ) * (Cg2 * Cg1 * Cg0), ?_⟩
  rintro _ ⟨y, _, rfl⟩
  dsimp only
  have hx := lampertiInvOn_mem_Ioo hfg.diffusion hw₀ y
  rw [← deriv_lampertiH_eq_deriv_lampertiTildeH l r f g w₀ 0, deriv_deriv_lampertiH hfg hw₀ 0 y]
  set x := lampertiInvOn l r g w₀ y
  have hf0 : |f x| ≤ Cf0 := by simpa using hCf0 x hx
  have hf1 : |deriv f x| ≤ Cf1 := by simpa using hCf1 x hx
  have hf2 : |deriv (deriv f) x| ≤ Cf2 := by simpa using hCf2 x hx
  have hg0 : |g x| ≤ Cg0 := by simpa using hCg0 x hx
  have hg1 : |deriv g x| ≤ Cg1 := by simpa using hCg1 x hx
  have hg2 : |deriv (deriv g) x| ≤ Cg2 := by simpa using hCg2 x hx
  have hg3 : |deriv (deriv (deriv g)) x| ≤ Cg3 := by simpa using hCg3 x hx
  have ha : |deriv (deriv f) x * g x| ≤ Cf2 * Cg0 := by
    rw [abs_mul]; exact mul_le_mul hf2 hg0 (abs_nonneg _) hCf2_nn
  have hb : |deriv f x * deriv g x| ≤ Cf1 * Cg1 := by
    rw [abs_mul]; exact mul_le_mul hf1 hg1 (abs_nonneg _) hCf1_nn
  have hc : |f x * deriv (deriv g) x| ≤ Cf0 * Cg2 := by
    rw [abs_mul]; exact mul_le_mul hf0 hg2 (abs_nonneg _) hCf0_nn
  have hd : |f x * (deriv g x) ^ 2 / g x| ≤ Cq * Cg1 ^ 2 := by
    rw [mul_div_right_comm, abs_mul, abs_pow]
    exact mul_le_mul (hCq x hx) (pow_le_pow_left₀ (abs_nonneg _) hg1 2) (sq_nonneg _) hCq_nn
  have he : |(1 / 2 : ℝ) * deriv (deriv (deriv g)) x * (g x) ^ 2| ≤
      (1 / 2 : ℝ) * (Cg3 * Cg0 ^ 2) := by
    rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hg3 (pow_le_pow_left₀ (abs_nonneg _) hg0 2) (sq_nonneg _) hCg3_nn) (by norm_num)
  have hf' : |(1 / 2 : ℝ) * deriv (deriv g) x * deriv g x * g x| ≤
      (1 / 2 : ℝ) * (Cg2 * Cg1 * Cg0) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hCg2_nn : 0 ≤ Cg2 := (abs_nonneg _).trans hg2
    have hCg1_nn : 0 ≤ Cg1 := (abs_nonneg _).trans hg1
    have h1 : (1 / 2 : ℝ) * |deriv (deriv g) x| ≤ (1 / 2 : ℝ) * Cg2 :=
      mul_le_mul_of_nonneg_left hg2 (by norm_num)
    have h2 : (1 / 2 : ℝ) * |deriv (deriv g) x| * |deriv g x| ≤ (1 / 2 : ℝ) * Cg2 * Cg1 :=
      mul_le_mul h1 hg1 (abs_nonneg _) (by positivity)
    have h3 : (1 / 2 : ℝ) * |deriv (deriv g) x| * |deriv g x| * |g x| ≤
        (1 / 2 : ℝ) * Cg2 * Cg1 * Cg0 :=
      mul_le_mul h2 hg0 (abs_nonneg _) (by positivity)
    linarith
  linarith [abs_six_combo_le (deriv (deriv f) x * g x) (deriv f x * deriv g x)
    (f x * deriv (deriv g) x) (f x * (deriv g x) ^ 2 / g x)
    ((1 / 2 : ℝ) * deriv (deriv (deriv g)) x * (g x) ^ 2)
    ((1 / 2 : ℝ) * deriv (deriv g) x * deriv g x * g x)]

/-- Uniform bound $|\tilde{H}(y)| \le L_H$ for all $y \in \mathbb{R}$. -/
theorem abs_lampertiTildeH_le_lampertiHConst {l r : ℝ} {f g : ℝ → ℝ}
    (hfg : IsLampertiCoeffs l r f g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (y : ℝ) :
    |lampertiTildeH l r f g w₀ y| ≤ lampertiHConst l r f g w₀ := by
  have hle := le_csSup (bddAbove_image_abs_lampertiTildeH hfg hw₀) (mem_image_of_mem _ (mem_univ y))
  rw [lampertiHConst_def]
  linarith [sSup_abs_image_nonneg (deriv (lampertiTildeH l r f g w₀)),
    sSup_abs_image_nonneg (deriv (deriv (lampertiTildeH l r f g w₀)))]

/-- Uniform $\mu$-independent bound $|H(y) + \mu| \le L_H$ for all $y \in \mathbb{R}$. -/
theorem abs_lampertiH_add_mu_le_lampertiHConst {l r : ℝ} {f g : ℝ → ℝ}
    (hfg : IsLampertiCoeffs l r f g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (μ y : ℝ) :
    |lampertiH l r f g w₀ μ y + μ| ≤ lampertiHConst l r f g w₀ := by
  simpa [lampertiH_apply] using abs_lampertiTildeH_le_lampertiHConst hfg hw₀ y

/-- Uniform bound $|H(y)| \le L_H + |\mu|$ for all $y \in \mathbb{R}$. -/
theorem abs_lampertiH_le {l r : ℝ} {f g : ℝ → ℝ}
    (hfg : IsLampertiCoeffs l r f g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (μ y : ℝ) :
    |lampertiH l r f g w₀ μ y| ≤ lampertiHConst l r f g w₀ + |μ| := by
  have h := abs_lampertiTildeH_le_lampertiHConst hfg hw₀ y
  rw [lampertiH_apply]
  exact (abs_sub _ _).trans (add_le_add h le_rfl)

/-- Uniform bound $|H'(y)| \le L_H$ for all $y \in \mathbb{R}$. -/
theorem abs_deriv_lampertiH_le {l r : ℝ} {f g : ℝ → ℝ}
    (hfg : IsLampertiCoeffs l r f g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (μ y : ℝ) :
    |deriv (lampertiH l r f g w₀ μ) y| ≤ lampertiHConst l r f g w₀ := by
  rw [deriv_lampertiH_eq_deriv_lampertiTildeH]
  have hle := le_csSup (bddAbove_image_abs_deriv_lampertiTildeH hfg hw₀)
    (mem_image_of_mem _ (mem_univ y))
  rw [lampertiHConst_def]
  linarith [sSup_abs_image_nonneg (lampertiTildeH l r f g w₀),
    sSup_abs_image_nonneg (deriv (deriv (lampertiTildeH l r f g w₀)))]

/-- Uniform bound $|H''(y)| \le L_H$ for all $y \in \mathbb{R}$. -/
theorem abs_deriv_deriv_lampertiH_le {l r : ℝ} {f g : ℝ → ℝ}
    (hfg : IsLampertiCoeffs l r f g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (μ y : ℝ) :
    |deriv (deriv (lampertiH l r f g w₀ μ)) y| ≤ lampertiHConst l r f g w₀ := by
  rw [deriv_lampertiH_eq_deriv_lampertiTildeH]
  have hle := le_csSup (bddAbove_image_abs_deriv_deriv_lampertiTildeH hfg hw₀)
    (mem_image_of_mem _ (mem_univ y))
  rw [lampertiHConst_def]
  linarith [sSup_abs_image_nonneg (lampertiTildeH l r f g w₀),
    sSup_abs_image_nonneg (deriv (lampertiTildeH l r f g w₀))]

/-- Global Lipschitz continuity of $H$ with $\mu$-independent constant $L_H$. -/
theorem lipschitzWith_lampertiH {l r : ℝ} {f g : ℝ → ℝ}
    (hfg : IsLampertiCoeffs l r f g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (μ : ℝ) :
    LipschitzWith (Real.toNNReal (lampertiHConst l r f g w₀)) (lampertiH l r f g w₀ μ) := by
  refine lipschitzWith_of_nnNorm_deriv_le
    ((contDiff_lampertiH hfg hw₀ μ).differentiable (by norm_num)) fun y ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
    Real.coe_toNNReal _ (lampertiHConst_nonneg l r f g w₀)]
  exact abs_deriv_lampertiH_le hfg hw₀ μ y

/-- Global Lipschitz continuity of $H'$ with $\mu$-independent constant $L_H$. -/
theorem lipschitzWith_deriv_lampertiH {l r : ℝ} {f g : ℝ → ℝ}
    (hfg : IsLampertiCoeffs l r f g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (μ : ℝ) :
    LipschitzWith (Real.toNNReal (lampertiHConst l r f g w₀))
      (deriv (lampertiH l r f g w₀ μ)) := by
  have hd_diff : Differentiable ℝ (deriv (lampertiH l r f g w₀ μ)) :=
    ((contDiff_succ_iff_deriv.mp (contDiff_lampertiH hfg hw₀ μ)).2.2.differentiable one_ne_zero)
  refine lipschitzWith_of_nnNorm_deriv_le hd_diff fun y ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
    Real.coe_toNNReal _ (lampertiHConst_nonneg l r f g w₀)]
  exact abs_deriv_deriv_lampertiH_le hfg hw₀ μ y

end ModifiedDriftAndProp2

section PolynomialClassAndExamples

/-- Sufficiency of the polynomial-factor class: if `f(x) = (x - l)^β_l (x - r)^β_r ft(x)` and
`g(x) = (x - l)^α_l (x - r)^α_r gt(x)` with `1 ≤ α_l ≤ β_l`, `1 ≤ α_r ≤ β_r`, `ft ∈ C²([l, r])`,
`gt ∈ C³([l, r])`, `gt ≠ 0` on `[l, r]`, and `g > 0` on `(l, r)`, then `(f, g)` satisfies
`IsLampertiCoeffs`. -/
theorem isLampertiCoeffs_of_poly_factors {l r : ℝ} {αl αr βl βr : ℕ}
    {ft gt : ℝ → ℝ} (hlr : l < r)
    (hαl : 1 ≤ αl) (hαr : 1 ≤ αr) (hβαl : αl ≤ βl) (hβαr : αr ≤ βr)
    (hgt : ContDiffOn ℝ 3 gt (Icc l r)) (hgt_ne : ∀ x ∈ Icc l r, gt x ≠ 0)
    (hg_pos : ∀ x ∈ Ioo l r, 0 < (x - l) ^ αl * (x - r) ^ αr * gt x)
    (hft : ContDiffOn ℝ 2 ft (Icc l r)) :
    IsLampertiCoeffs l r
      (fun x ↦ (x - l) ^ βl * (x - r) ^ βr * ft x)
      (fun x ↦ (x - l) ^ αl * (x - r) ^ αr * gt x) := by
  let f : ℝ → ℝ := fun x ↦ (x - l) ^ βl * (x - r) ^ βr * ft x
  let g : ℝ → ℝ := fun x ↦ (x - l) ^ αl * (x - r) ^ αr * gt x
  have hf_c2 : ContDiffOn ℝ 2 f (Icc l r) :=
    (((contDiffOn_id.sub contDiffOn_const).pow βl).mul
      ((contDiffOn_id.sub contDiffOn_const).pow βr)).mul hft
  have hg_c3 : ContDiffOn ℝ 3 g (Icc l r) :=
    (((contDiffOn_id.sub contDiffOn_const).pow αl).mul
      ((contDiffOn_id.sub contDiffOn_const).pow αr)).mul hgt
  let w₀ : ℝ := (l + r) / 2
  have hw₀ : w₀ ∈ Ioo l r := ⟨by dsimp only [w₀]; linarith, by dsimp only [w₀]; linarith⟩
  obtain ⟨M, hM⟩ := bddAbove_def.mp (isCompact_Icc.bddAbove_image hgt.continuousOn.abs)
  have hM_pos : 0 < M :=
    (abs_pos.mpr (hgt_ne w₀ (Ioo_subset_Icc_self hw₀))).trans_le
      (hM _ (mem_image_of_mem _ (Ioo_subset_Icc_self hw₀)))
  have hrl_pos : 0 < r - l := sub_pos.mpr hlr
  let Cl : ℝ := (r - l) ^ (αl - 1) * (r - l) ^ αr * M
  let Cr : ℝ := (r - l) ^ αl * (r - l) ^ (αr - 1) * M
  have hCl_pos : 0 < Cl := by positivity
  have hCr_pos : 0 < Cr := by positivity
  have hg_bound_l : ∀ u ∈ Ioo l r, g u ≤ Cl * (u - l) := fun u hu ↦ by
    have hu_l : 0 < u - l := sub_pos.mpr hu.1
    have hpow_l : (u - l) ^ αl ≤ (r - l) ^ (αl - 1) * (u - l) := by
      rw [show αl = (αl - 1) + 1 from (Nat.sub_add_cancel hαl).symm, pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu_l.le (sub_le_sub_right hu.2.le l) _)
        hu_l.le
    have hpow_r : |u - r| ^ αr ≤ (r - l) ^ αr := by
      rw [abs_of_neg (sub_neg.mpr hu.2), neg_sub]
      exact pow_le_pow_left₀ (sub_nonneg.mpr hu.2.le) (sub_le_sub_left hu.1.le r) αr
    calc g u = (u - l) ^ αl * |u - r| ^ αr * |gt u| := by
          dsimp only [g]
          rw [← abs_of_pos (hg_pos u hu), abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hu_l]
      _ ≤ ((r - l) ^ (αl - 1) * (u - l)) * (r - l) ^ αr * M :=
          mul_le_mul (mul_le_mul hpow_l hpow_r (by positivity) (by positivity))
            (hM _ (mem_image_of_mem _ (Ioo_subset_Icc_self hu))) (abs_nonneg _) (by positivity)
      _ = Cl * (u - l) := by simp only [Cl]; ring
  have hg_bound_r : ∀ u ∈ Ioo l r, g u ≤ Cr * (r - u) := fun u hu ↦ by
    have hr_u : 0 < r - u := sub_pos.mpr hu.2
    have hpow_l : |u - l| ^ αl ≤ (r - l) ^ αl := by
      rw [abs_of_pos (sub_pos.mpr hu.1)]
      exact pow_le_pow_left₀ (sub_nonneg.mpr hu.1.le) (sub_le_sub_right hu.2.le l) αl
    have hpow_r : |u - r| ^ αr ≤ (r - l) ^ (αr - 1) * (r - u) := by
      rw [abs_of_neg (sub_neg.mpr hu.2), neg_sub,
        show αr = (αr - 1) + 1 from (Nat.sub_add_cancel hαr).symm, pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr_u.le (sub_le_sub_left hu.1.le r) _)
        hr_u.le
    calc g u = |u - l| ^ αl * |u - r| ^ αr * |gt u| := by
          dsimp only [g]
          rw [← abs_of_pos (hg_pos u hu), abs_mul, abs_mul, abs_pow, abs_pow]
      _ ≤ (r - l) ^ αl * ((r - l) ^ (αr - 1) * (r - u)) * M :=
          mul_le_mul (mul_le_mul hpow_l hpow_r (by positivity) (by positivity))
            (hM _ (mem_image_of_mem _ (Ioo_subset_Icc_self hu))) (abs_nonneg _) (by positivity)
      _ = Cr * (r - u) := by simp only [Cr]; ring
  have hbot : Tendsto (lampertiTransform g w₀) (𝓝[>] l) atBot := by
    have hlow : ∀ x ∈ Ioo l w₀,
        lampertiTransform g w₀ x ≤ Cl⁻¹ * Real.log (x - l) - Cl⁻¹ * Real.log (w₀ - l) := by
      intro x hx
      have hsub : Icc x w₀ ⊆ Ioo l r := Icc_subset_Ioo hx.1 hw₀.2
      have hcont_l : ContinuousOn (fun u ↦ Cl⁻¹ * (u - l)⁻¹) (Icc x w₀) :=
        continuousOn_const.mul
          ((continuousOn_id.sub continuousOn_const).inv₀ fun u hu ↦ (sub_pos.mpr (hsub hu).1).ne')
      have hmono := intervalIntegral.integral_mono_on hx.2.le
        (hcont_l.intervalIntegrable_of_Icc hx.2.le)
        (intervalIntegrable_inv_of_continuousOn hg_c3.continuousOn hg_pos
          (Ioo_subset_Ioo_right hw₀.2.le hx) hw₀) fun u hu ↦ by
          rw [← mul_inv]; exact inv_anti₀ (hg_pos u (hsub hu)) (hg_bound_l u (hsub hu))
      have hcalc : (∫ u in x..w₀, Cl⁻¹ * (u - l)⁻¹) =
          Cl⁻¹ * (Real.log (w₀ - l) - Real.log (x - l)) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_right (fun t ↦ t⁻¹) l,
          integral_inv (notMem_uIcc_of_lt (sub_pos.mpr hx.1) (sub_pos.mpr hw₀.1)),
          Real.log_div (sub_pos.mpr hw₀.1).ne' (sub_pos.mpr hx.1).ne']
      rw [lampertiTransform_apply, intervalIntegral.integral_symm x w₀]
      linarith
    have ht_sub : Tendsto (fun x ↦ x - l) (𝓝[>] l) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨((continuous_sub_right l).tendsto' l 0 (sub_self l)).mono_left nhdsWithin_le_nhds,
          Eventually.mono self_mem_nhdsWithin fun x hx ↦ sub_pos.mpr hx⟩
    have ht_log := tendsto_atBot_add_const_right (𝓝[>] l) (-(Cl⁻¹ * Real.log (w₀ - l)))
      ((Real.tendsto_log_nhdsGT_zero.comp ht_sub).const_mul_atBot (inv_pos.mpr hCl_pos))
    refine tendsto_atBot_mono' (𝓝[>] l) (Eventually.mono
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hw₀.1))) hlow) ?_
    simpa [sub_eq_add_neg] using ht_log
  have htop : Tendsto (lampertiTransform g w₀) (𝓝[<] r) atTop := by
    have hupp : ∀ x ∈ Ioo w₀ r,
        Cr⁻¹ * Real.log (r - w₀) - Cr⁻¹ * Real.log (r - x) ≤ lampertiTransform g w₀ x := by
      intro x hx
      have hsub : Icc w₀ x ⊆ Ioo l r := Icc_subset_Ioo hw₀.1 hx.2
      have hcont_r : ContinuousOn (fun u ↦ Cr⁻¹ * (r - u)⁻¹) (Icc w₀ x) :=
        continuousOn_const.mul
          ((continuousOn_const.sub continuousOn_id).inv₀ fun u hu ↦ (sub_pos.mpr (hsub hu).2).ne')
      have hmono := intervalIntegral.integral_mono_on hx.1.le
        (hcont_r.intervalIntegrable_of_Icc hx.1.le)
        (intervalIntegrable_inv_of_continuousOn hg_c3.continuousOn hg_pos hw₀
          (Ioo_subset_Ioo_left hw₀.1.le hx)) fun u hu ↦ by
          rw [← mul_inv]; exact inv_anti₀ (hg_pos u (hsub hu)) (hg_bound_r u (hsub hu))
      have hcalc : (∫ u in w₀..x, Cr⁻¹ * (r - u)⁻¹) =
          Cr⁻¹ * (Real.log (r - w₀) - Real.log (r - x)) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_left (fun t ↦ t⁻¹) r,
          integral_inv (notMem_uIcc_of_lt (sub_pos.mpr hx.2) (sub_pos.mpr hw₀.2)),
          Real.log_div (sub_pos.mpr hw₀.2).ne' (sub_pos.mpr hx.2).ne']
      rw [lampertiTransform_apply]
      linarith
    have ht_sub : Tendsto (fun x ↦ r - x) (𝓝[<] r) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨((continuous_sub_left r).tendsto' r 0 (sub_self r)).mono_left nhdsWithin_le_nhds,
          Eventually.mono self_mem_nhdsWithin fun x hx ↦ sub_pos.mpr hx⟩
    have ht_log := tendsto_atTop_add_const_left (𝓝[<] r) (Cr⁻¹ * Real.log (r - w₀))
      (tendsto_neg_atTop_iff.mpr
        ((Real.tendsto_log_nhdsGT_zero.comp ht_sub).const_mul_atBot (inv_pos.mpr hCr_pos)))
    refine tendsto_atTop_mono' (𝓝[<] r) (Eventually.mono
      (inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hw₀.2)) self_mem_nhdsWithin) hupp) ?_
    simpa [sub_eq_add_neg] using ht_log
  let q : ℝ → ℝ := fun x ↦ (x - l) ^ (βl - αl) * (x - r) ^ (βr - αr) * (ft x / gt x)
  have hq_cont : ContinuousOn q (Icc l r) :=
    (((continuousOn_id.sub continuousOn_const).pow (βl - αl)).mul
      ((continuousOn_id.sub continuousOn_const).pow (βr - αr))).mul
      (hft.continuousOn.div hgt.continuousOn hgt_ne)
  have hfg_eq : ∀ x ∈ Ioo l r, f x / g x = q x := fun x hx ↦ by
    have hbl : (x - l) ^ βl = (x - l) ^ (βl - αl) * (x - l) ^ αl := by
      rw [← pow_add, Nat.sub_add_cancel hβαl]
    have hbr : (x - r) ^ βr = (x - r) ^ (βr - αr) * (x - r) ^ αr := by
      rw [← pow_add, Nat.sub_add_cancel hβαr]
    simp only [f, g, q]; rw [hbl, hbr]
    field_simp [(sub_pos.mpr hx.1).ne', (sub_neg.mpr hx.2).ne, hgt_ne x (Ioo_subset_Icc_self hx)]
  have hIoo_l : Ioo l r ∈ 𝓝[>] l :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hlr))
  have hIoo_r : Ioo l r ∈ 𝓝[<] r :=
    inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hlr)) self_mem_nhdsWithin
  exact ⟨⟨hlr, hf_c2⟩, isLampertiDiffusion_of_one_anchor hlr hg_c3 hg_pos hw₀ hbot htop, ⟨q l, q r,
    ((hq_cont l (left_mem_Icc.mpr hlr.le)).mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (mem_of_superset hIoo_l
        Ioo_subset_Icc_self)))).congr' (Eventually.mono hIoo_l fun x hx ↦ (hfg_eq x hx).symm),
    ((hq_cont r (right_mem_Icc.mpr hlr.le)).mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (mem_of_superset hIoo_r
        Ioo_subset_Icc_self)))).congr' (Eventually.mono hIoo_r fun x hx ↦ (hfg_eq x hx).symm)⟩⟩

/-- Concrete specialization to the SIS epidemic SDE on $(0, 1)$:
$f(x) = x(1 - x)$, $g(x) = \lambda x(1 - x)$ with $\lambda > 0$. -/
theorem isLampertiCoeffs_sis {lam : ℝ} (hlam : 0 < lam) :
    IsLampertiCoeffs 0 1 (fun x ↦ x * (1 - x)) (fun x ↦ lam * x * (1 - x)) := by
  have hf_eq : (fun x : ℝ ↦ x * (1 - x)) = fun x ↦ (x - 0) ^ 1 * (x - 1) ^ 1 * (-1) := by
    ext x; ring
  have hg_eq : (fun x : ℝ ↦ lam * x * (1 - x)) = fun x ↦ (x - 0) ^ 1 * (x - 1) ^ 1 * (-lam) := by
    ext x; ring
  rw [hf_eq, hg_eq]
  refine isLampertiCoeffs_of_poly_factors zero_lt_one le_rfl le_rfl le_rfl le_rfl
    contDiffOn_const (fun _ _ ↦ neg_ne_zero.mpr hlam.ne') (fun x hx ↦ ?_) contDiffOn_const
  calc 0 < lam * x * (1 - x) := mul_pos (mul_pos hlam hx.1) (sub_pos.mpr hx.2)
    _ = (x - 0) ^ 1 * (x - 1) ^ 1 * (-lam) := by ring

/-- Concrete specialization to the Allen–Cahn type SDE on $(-1, 1)$:
$f(x) = x - x^3$, $g(x) = \lambda (1 - x^2)$ with $\lambda > 0$. -/
theorem isLampertiCoeffs_allenCahn {lam : ℝ} (hlam : 0 < lam) :
    IsLampertiCoeffs (-1) 1 (fun x ↦ x - x ^ 3) (fun x ↦ lam * (1 - x ^ 2)) := by
  have hf_eq : (fun x : ℝ ↦ x - x ^ 3) = fun x ↦ (x - (-1)) ^ 1 * (x - 1) ^ 1 * (-x) := by
    ext x; ring
  have hg_eq : (fun x : ℝ ↦ lam * (1 - x ^ 2)) =
      fun x ↦ (x - (-1)) ^ 1 * (x - 1) ^ 1 * (-lam) := by
    ext x; ring
  rw [hf_eq, hg_eq]
  refine isLampertiCoeffs_of_poly_factors (by norm_num) le_rfl le_rfl le_rfl le_rfl
    contDiffOn_const (fun _ _ ↦ neg_ne_zero.mpr hlam.ne') (fun x hx ↦ ?_) contDiffOn_id.neg
  calc 0 < lam * ((1 + x) * (1 - x)) :=
      mul_pos hlam (mul_pos (by linarith [hx.1]) (by linarith [hx.2]))
    _ = (x - (-1)) ^ 1 * (x - 1) ^ 1 * (-lam) := by ring

end PolynomialClassAndExamples

end Papers.arxiv_2308_04075
