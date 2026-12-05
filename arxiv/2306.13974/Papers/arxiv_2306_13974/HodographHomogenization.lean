module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, T. Raja Sekhar, "On a
   degenerate boundary value problem to relativistic magnetohydrodynamics with a general
   pressure law", arXiv:2306.13974, https://arxiv.org/abs/2306.13974. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2306_13974.BernoulliBranch
public import Papers.arxiv_2306_13974.HodographReduction
public import Papers.arxiv_2306_13974.HodographRegularity
public import Papers.arxiv_2306_13974.HodographSolution
public import Papers.arxiv_2306_13974.PicardIteration
public import Papers.arxiv_2306_13974.RelativisticMHD

import PaperLib.Analysis.PDE.NonlinearGoursat.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.Compact

/-!
# Linearization, Characteristic Rectification, and Homogenization Equivalence

Linearization `(W, Z) ↦ (1 / W, -1 / Z)`, characteristic coordinate rectification
`(t, r) ↔ (t, χ) = (t, r̄(t) - r)`, and boundary homogenization `(W̃, Z̃) ↔ (U, V)` connecting
classical `C¹` solutions of the semi-linear hodograph boundary value problem `(4.5)` + `(4.11)`
with classical `C¹` solutions of the homogenized singular linear system `(4.19)`–`(4.20)`
(`arXiv:2306.13974v1`).

## Main declarations

* Domains & boundary data: `hodographDomain`, `hodographDomainOpen`, `isOpen_hodographDomainOpen`,
  `homogA0`, `homogA1`, `homogB0`, `homogB1`, `homogForcingE1`, `homogForcingE2`,
  `homogB1_zero`, `hasDerivWithinAt_homogB1_zero`, `contDiffOn_homogA0`, `contDiffOn_homogA1`.
* Variable transformations: `linearizeW`, `linearizeZ`, `homogenizeW`, `homogenizeZ`,
  `unlinearizeW`, `unlinearizeZ`, `unhomogenizeW`, `unhomogenizeZ`, and mutual-inverse identities.
* Classical `(W, Z)` solution predicate & algebraic equivalences: `IsHodographWZSol`,
  `IsHodographWZSol.contDiffOn_W`, `IsHodographWZSol.contDiffOn_Z`, `hodograph_45_iff_linear_414`,
  `linear_414_iff_rect_415`, `rect_415_iff_homog_420`.
* Bidirectional `C¹` equivalence, uniqueness, and positivity:
  `hasFDerivWithinAt_of_continuousOn_slices`, `isHodographWZSol_of_isHomogenizedC1Sol`,
  `IsHodographWZSol.toHomogenizedC1Sol`, `isHodographWZSol_unique`,
  `exists_pos_lower_bound_homogA0`, `pos_linearized_of_quad_bound`, `exists_delta_pos_linearized`.

## Source correspondence & errata

Formalizes Section 4.2, equations `(4.13)`–`(4.20)` of Barthwal and Raja Sekhar
(`arXiv:2306.13974v1`, `main.tex`, lines 593–676). Two minor
intermediate algebraic typos appear in `main.tex`: line 634 reverses the signs in
`W̃_υ(0, χ) = -a₁(χ)` and `Z̃_υ(0, χ) = a₁(χ)` relative to `(4.11)` and `(4.18)`, and line 671
omits `1 / F(υ)` on the first term of `E₂` (exact substitution yields
`E₂(υ, χ) = -c₂(υ) a₀(χ) + a₁(χ) υ³ / F(υ)`). Both exact forms are established below and match
`homE₁` and `homE₂` in the homogenized solver.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_13974

open Filter MeasureTheory Set Topology

/-! ### 1. Hodograph Domains, Homogenized Boundary Data, and Variable Maps -/

/-- Closed hodograph domain `Ω' = {(t, r) | 0 ≤ t ≤ δ, r̄(t) - δ ≤ r ≤ r̄(t)}`. -/
def hodographDomain (barR : ℝ → ℝ) (δ : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc 0 δ ∧ p.2 ∈ Icc (barR p.1 - δ) (barR p.1)}

/-- Open hodograph domain `Ω'° = {(t, r) | 0 < t < δ, r̄(t) - δ < r < r̄(t)}`. -/
def hodographDomainOpen (barR : ℝ → ℝ) (δ : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo 0 δ ∧ p.2 ∈ Ioo (barR p.1 - δ) (barR p.1)}

/-- Rectified zeroth-order sonic datum `a₀(χ) = -1 / â₀(r₂ - χ)` (eq. `4.17`). -/
def homogA0 (aHat0 : ℝ → ℝ) (r₂ χ : ℝ) : ℝ := -(aHat0 (r₂ - χ))⁻¹

/-- Rectified first-order sonic datum `a₁(χ) = â₁(r₂ - χ) / â₀(r₂ - χ)²` (eq. `4.17`). -/
def homogA1 (aHat0 aHat1 : ℝ → ℝ) (r₂ χ : ℝ) : ℝ := aHat1 (r₂ - χ) / aHat0 (r₂ - χ) ^ 2

/-- Linearized characteristic boundary datum `b₀(t) = 1 / b̄₀(t)` (eq. `4.17`). -/
def homogB0 (bBar0 : ℝ → ℝ) (t : ℝ) : ℝ := (bBar0 t)⁻¹

/-- Homogenized characteristic boundary datum `b₁(t) = b₀(t) - a₀(0) + a₁(0) t` (eq. `4.19`). -/
def homogB1 (aHat0 aHat1 bBar0 : ℝ → ℝ) (r₂ t : ℝ) : ℝ :=
  homogB0 bBar0 t - homogA0 aHat0 r₂ 0 + homogA1 aHat0 aHat1 r₂ 0 * t

/-- Inhomogeneous forcing `E₁(t, χ)` of the homogenized `U`-equation (eq. `4.20`). -/
def homogForcingE1 (eos : EquationOfState) (ρOfT aHat0 aHat1 : ℝ → ℝ) (r₂ : ℝ)
    (p : ℝ × ℝ) : ℝ :=
  -hodographCoeffC2 eos ρOfT p.1 * homogA0 aHat0 r₂ p.2 -
    (2 * p.1 * Real.sqrt (1 - p.1 ^ 2) / eosHodographF eos (ρOfT p.1) p.1) *
      (deriv (homogA0 aHat0 r₂) p.2 - deriv (homogA1 aHat0 aHat1 r₂) p.2 * p.1) -
    homogA1 aHat0 aHat1 r₂ p.2 * p.1 ^ 3 / eosHodographF eos (ρOfT p.1) p.1

/-- Inhomogeneous forcing `E₂(t, χ)` of the homogenized `V`-equation (eq. `4.20`). -/
def homogForcingE2 (eos : EquationOfState) (ρOfT aHat0 aHat1 : ℝ → ℝ) (r₂ : ℝ)
    (p : ℝ × ℝ) : ℝ :=
  -hodographCoeffC2 eos ρOfT p.1 * homogA0 aHat0 r₂ p.2 +
    homogA1 aHat0 aHat1 r₂ p.2 * p.1 ^ 3 / eosHodographF eos (ρOfT p.1) p.1

/-- Linearized and rectified field `W̃(t, χ) = 1 / W(t, r̄(t) - χ)` (eqs. `4.13`, `4.15`). -/
def linearizeW (W : ℝ × ℝ → ℝ) (barR : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (W (p.1, barR p.1 - p.2))⁻¹

/-- Linearized and rectified field `Z̃(t, χ) = -1 / Z(t, r̄(t) - χ)` (eqs. `4.13`, `4.15`). -/
def linearizeZ (Z : ℝ × ℝ → ℝ) (barR : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(Z (p.1, barR p.1 - p.2))⁻¹

/-- Homogenized field `U(t, χ) = W̃(t, χ) - a₀(χ) + a₁(χ) t` (eq. `4.18`). -/
def homogenizeW (W : ℝ × ℝ → ℝ) (barR a₀ a₁ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  linearizeW W barR p - a₀ p.2 + a₁ p.2 * p.1

/-- Homogenized field `V(t, χ) = Z̃(t, χ) - a₀(χ) - a₁(χ) t` (eq. `4.18`). -/
def homogenizeZ (Z : ℝ × ℝ → ℝ) (barR a₀ a₁ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  linearizeZ Z barR p - a₀ p.2 - a₁ p.2 * p.1

/-- Inverse linearization `W(t, r) = 1 / W̃(t, r̄(t) - r)`. -/
def unlinearizeW (Wt : ℝ × ℝ → ℝ) (barR : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (Wt (q.1, barR q.1 - q.2))⁻¹

/-- Inverse linearization `Z(t, r) = -1 / Z̃(t, r̄(t) - r)`. -/
def unlinearizeZ (Zt : ℝ × ℝ → ℝ) (barR : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  -(Zt (q.1, barR q.1 - q.2))⁻¹

/-- Inverse homogenization `W(t, r) = (U(t, r̄(t) - r) + a₀(r̄(t) - r) - a₁(r̄(t) - r) t)⁻¹`. -/
def unhomogenizeW (U : ℝ × ℝ → ℝ) (barR a₀ a₁ : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (U (q.1, barR q.1 - q.2) + a₀ (barR q.1 - q.2) - a₁ (barR q.1 - q.2) * q.1)⁻¹

/-- Inverse homogenization `Z(t, r) = -(V(t, r̄(t) - r) + a₀(r̄(t) - r) + a₁(r̄(t) - r) t)⁻¹`. -/
def unhomogenizeZ (V : ℝ × ℝ → ℝ) (barR a₀ a₁ : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  -(V (q.1, barR q.1 - q.2) + a₀ (barR q.1 - q.2) + a₁ (barR q.1 - q.2) * q.1)⁻¹

theorem hodographDomain_def (barR : ℝ → ℝ) (δ : ℝ) :
    hodographDomain barR δ = {p | p.1 ∈ Icc 0 δ ∧ p.2 ∈ Icc (barR p.1 - δ) (barR p.1)} := by rfl

theorem hodographDomainOpen_def (barR : ℝ → ℝ) (δ : ℝ) :
    hodographDomainOpen barR δ =
      {p | p.1 ∈ Ioo 0 δ ∧ p.2 ∈ Ioo (barR p.1 - δ) (barR p.1)} := by rfl

@[simp] theorem mem_hodographDomain {barR : ℝ → ℝ} {δ : ℝ} {p : ℝ × ℝ} :
    p ∈ hodographDomain barR δ ↔
      p.1 ∈ Icc 0 δ ∧ p.2 ∈ Icc (barR p.1 - δ) (barR p.1) := by rfl

@[simp] theorem mem_hodographDomainOpen {barR : ℝ → ℝ} {δ : ℝ} {p : ℝ × ℝ} :
    p ∈ hodographDomainOpen barR δ ↔
      p.1 ∈ Ioo 0 δ ∧ p.2 ∈ Ioo (barR p.1 - δ) (barR p.1) := by rfl

theorem homogA0_def (aHat0 : ℝ → ℝ) (r₂ χ : ℝ) :
    homogA0 aHat0 r₂ χ = -(aHat0 (r₂ - χ))⁻¹ := by rfl

theorem homogA1_def (aHat0 aHat1 : ℝ → ℝ) (r₂ χ : ℝ) :
    homogA1 aHat0 aHat1 r₂ χ = aHat1 (r₂ - χ) / aHat0 (r₂ - χ) ^ 2 := by rfl

theorem homogB0_def (bBar0 : ℝ → ℝ) (t : ℝ) : homogB0 bBar0 t = (bBar0 t)⁻¹ := by rfl

theorem homogB1_def (aHat0 aHat1 bBar0 : ℝ → ℝ) (r₂ t : ℝ) :
    homogB1 aHat0 aHat1 bBar0 r₂ t =
      homogB0 bBar0 t - homogA0 aHat0 r₂ 0 + homogA1 aHat0 aHat1 r₂ 0 * t := by rfl

theorem homogForcingE1_def (eos : EquationOfState) (ρOfT aHat0 aHat1 : ℝ → ℝ) (r₂ : ℝ)
    (p : ℝ × ℝ) :
    homogForcingE1 eos ρOfT aHat0 aHat1 r₂ p =
      -hodographCoeffC2 eos ρOfT p.1 * homogA0 aHat0 r₂ p.2 -
        (2 * p.1 * Real.sqrt (1 - p.1 ^ 2) / eosHodographF eos (ρOfT p.1) p.1) *
          (deriv (homogA0 aHat0 r₂) p.2 - deriv (homogA1 aHat0 aHat1 r₂) p.2 * p.1) -
        homogA1 aHat0 aHat1 r₂ p.2 * p.1 ^ 3 / eosHodographF eos (ρOfT p.1) p.1 := by rfl

theorem homogForcingE2_def (eos : EquationOfState) (ρOfT aHat0 aHat1 : ℝ → ℝ) (r₂ : ℝ)
    (p : ℝ × ℝ) :
    homogForcingE2 eos ρOfT aHat0 aHat1 r₂ p =
      -hodographCoeffC2 eos ρOfT p.1 * homogA0 aHat0 r₂ p.2 +
        homogA1 aHat0 aHat1 r₂ p.2 * p.1 ^ 3 / eosHodographF eos (ρOfT p.1) p.1 := by rfl

theorem linearizeW_def (W : ℝ × ℝ → ℝ) (barR : ℝ → ℝ) (p : ℝ × ℝ) :
    linearizeW W barR p = (W (p.1, barR p.1 - p.2))⁻¹ := by rfl

theorem linearizeZ_def (Z : ℝ × ℝ → ℝ) (barR : ℝ → ℝ) (p : ℝ × ℝ) :
    linearizeZ Z barR p = -(Z (p.1, barR p.1 - p.2))⁻¹ := by rfl

theorem homogenizeW_def (W : ℝ × ℝ → ℝ) (barR a₀ a₁ : ℝ → ℝ) (p : ℝ × ℝ) :
    homogenizeW W barR a₀ a₁ p = linearizeW W barR p - a₀ p.2 + a₁ p.2 * p.1 := by rfl

theorem homogenizeZ_def (Z : ℝ × ℝ → ℝ) (barR a₀ a₁ : ℝ → ℝ) (p : ℝ × ℝ) :
    homogenizeZ Z barR a₀ a₁ p = linearizeZ Z barR p - a₀ p.2 - a₁ p.2 * p.1 := by rfl

theorem unlinearizeW_def (Wt : ℝ × ℝ → ℝ) (barR : ℝ → ℝ) (q : ℝ × ℝ) :
    unlinearizeW Wt barR q = (Wt (q.1, barR q.1 - q.2))⁻¹ := by rfl

theorem unlinearizeZ_def (Zt : ℝ × ℝ → ℝ) (barR : ℝ → ℝ) (q : ℝ × ℝ) :
    unlinearizeZ Zt barR q = -(Zt (q.1, barR q.1 - q.2))⁻¹ := by rfl

theorem unhomogenizeW_def (U : ℝ × ℝ → ℝ) (barR a₀ a₁ : ℝ → ℝ) (q : ℝ × ℝ) :
    unhomogenizeW U barR a₀ a₁ q =
      (U (q.1, barR q.1 - q.2) + a₀ (barR q.1 - q.2) - a₁ (barR q.1 - q.2) * q.1)⁻¹ := by rfl

theorem unhomogenizeZ_def (V : ℝ × ℝ → ℝ) (barR a₀ a₁ : ℝ → ℝ) (q : ℝ × ℝ) :
    unhomogenizeZ V barR a₀ a₁ q =
      -(V (q.1, barR q.1 - q.2) + a₀ (barR q.1 - q.2) + a₁ (barR q.1 - q.2) * q.1)⁻¹ := by rfl

/-- The open hodograph domain is contained in the closed hodograph domain. -/
theorem hodographDomainOpen_subset_hodographDomain (barR : ℝ → ℝ) (δ : ℝ) :
    hodographDomainOpen barR δ ⊆ hodographDomain barR δ := fun _ hq ↦
  ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩

/-- The coordinate change `(t, r) ↦ (t, r̄(t) - r)` maps `hodographDomain` into `[0, δ]²`. -/
theorem mapsTo_hodograph_to_sq (barR : ℝ → ℝ) (δ : ℝ) :
    MapsTo (fun q : ℝ × ℝ ↦ (q.1, barR q.1 - q.2)) (hodographDomain barR δ)
      (Icc 0 δ ×ˢ Icc 0 δ) := fun _ hq ↦
  ⟨hq.1, ⟨sub_nonneg.mpr hq.2.2, by linarith [hq.2.1]⟩⟩

/-- The inverse coordinate change `(t, χ) ↦ (t, r̄(t) - χ)` maps `[0, δ]²` into
`hodographDomain`. -/
theorem mapsTo_sq_to_hodograph (barR : ℝ → ℝ) (δ : ℝ) :
    MapsTo (fun p : ℝ × ℝ ↦ (p.1, barR p.1 - p.2)) (Icc 0 δ ×ˢ Icc 0 δ)
      (hodographDomain barR δ) := fun _ hp ↦
  ⟨hp.1, ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩

/-- The open coordinate change maps `hodographDomainOpen` into `(0, δ)²`. -/
theorem mapsTo_hodographOpen_to_sqOpen (barR : ℝ → ℝ) (δ : ℝ) :
    MapsTo (fun q : ℝ × ℝ ↦ (q.1, barR q.1 - q.2)) (hodographDomainOpen barR δ)
      (Ioo 0 δ ×ˢ Ioo 0 δ) := fun _ hq ↦
  ⟨hq.1, ⟨sub_pos.mpr hq.2.2, by linarith [hq.2.1]⟩⟩

/-- The inverse open coordinate change maps `(0, δ)²` into `hodographDomainOpen`. -/
theorem mapsTo_sqOpen_to_hodographOpen (barR : ℝ → ℝ) (δ : ℝ) :
    MapsTo (fun p : ℝ × ℝ ↦ (p.1, barR p.1 - p.2)) (Ioo 0 δ ×ˢ Ioo 0 δ)
      (hodographDomainOpen barR δ) := fun _ hp ↦
  ⟨hp.1, ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩

/-- Openness of `hodographDomainOpen barR δ` when `barR` is continuous on `(0, δ)`. -/
theorem isOpen_hodographDomainOpen {barR : ℝ → ℝ} {δ : ℝ} (hbarR : ContinuousOn barR (Ioo 0 δ)) :
    IsOpen (hodographDomainOpen barR δ) := by
  have hcont : ContinuousOn (fun q : ℝ × ℝ ↦ (q.1, barR q.1 - q.2)) (Ioo 0 δ ×ˢ univ) :=
    continuousOn_fst.prodMk
      ((hbarR.comp continuousOn_fst fun _ (hq : _ ∈ Ioo 0 δ ×ˢ univ) ↦ hq.1).sub continuousOn_snd)
  have heq : hodographDomainOpen barR δ =
      (Ioo 0 δ ×ˢ univ) ∩ (fun q : ℝ × ℝ ↦ (q.1, barR q.1 - q.2)) ⁻¹' (Ioo 0 δ ×ˢ Ioo 0 δ) := by
    ext ⟨t, r⟩; simp only [mem_hodographDomainOpen, mem_inter_iff, mem_prod, mem_univ, and_true,
      mem_preimage, mem_Ioo]
    constructor
    · rintro ⟨ht, hr1, hr2⟩; exact ⟨ht, ht, by linarith, by linarith⟩
    · rintro ⟨ht, _, h1, h2⟩; exact ⟨ht, by linarith, by linarith⟩
  rw [heq]
  exact hcont.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_univ) (isOpen_Ioo.prod isOpen_Ioo)

/-- Left-inverse identity `unhomogenizeW (homogenizeW W) = W`. -/
theorem unhomogenizeW_homogenizeW {W : ℝ × ℝ → ℝ} {barR a₀ a₁ : ℝ → ℝ} {q : ℝ × ℝ} :
    unhomogenizeW (homogenizeW W barR a₀ a₁) barR a₀ a₁ q = W q := by
  simp only [unhomogenizeW_def, homogenizeW_def, linearizeW_def, sub_sub_cancel]
  ring_nf; simp

/-- Left-inverse identity `unhomogenizeZ (homogenizeZ Z) = Z`. -/
theorem unhomogenizeZ_homogenizeZ {Z : ℝ × ℝ → ℝ} {barR a₀ a₁ : ℝ → ℝ} {q : ℝ × ℝ} :
    unhomogenizeZ (homogenizeZ Z barR a₀ a₁) barR a₀ a₁ q = Z q := by
  simp only [unhomogenizeZ_def, homogenizeZ_def, linearizeZ_def, sub_sub_cancel]
  ring_nf; simp

/-- Right-inverse identity `homogenizeW (unhomogenizeW U) = U`. -/
theorem homogenizeW_unhomogenizeW {U : ℝ × ℝ → ℝ} {barR a₀ a₁ : ℝ → ℝ} {p : ℝ × ℝ} :
    homogenizeW (unhomogenizeW U barR a₀ a₁) barR a₀ a₁ p = U p := by
  simp only [homogenizeW_def, linearizeW_def, unhomogenizeW_def, sub_sub_cancel, inv_inv]
  ring

/-- Right-inverse identity `homogenizeZ (unhomogenizeZ V) = V`. -/
theorem homogenizeZ_unhomogenizeZ {V : ℝ × ℝ → ℝ} {barR a₀ a₁ : ℝ → ℝ} {p : ℝ × ℝ} :
    homogenizeZ (unhomogenizeZ V barR a₀ a₁) barR a₀ a₁ p = V p := by
  simp only [homogenizeZ_def, linearizeZ_def, unhomogenizeZ_def, sub_sub_cancel, inv_neg, neg_neg,
    inv_inv]
  ring

/-- Zeroth-order corner compatibility: `b̄₀(0) = -â₀(r₂)` implies `b₁(0) = 0`. -/
theorem homogB1_zero {aHat0 aHat1 bBar0 : ℝ → ℝ} {r₂ : ℝ} (h0 : bBar0 0 = -aHat0 r₂) :
    homogB1 aHat0 aHat1 bBar0 r₂ 0 = 0 := by
  simp [homogB1_def, homogB0_def, homogA0_def, h0]

/-- First-order corner compatibility: `b̄₀(0) = -â₀(r₂)` and `b̄₀'(0) = â₁(r₂)`
imply `b₁'(0) = 0`. -/
theorem hasDerivWithinAt_homogB1_zero {aHat0 aHat1 bBar0 : ℝ → ℝ} {r₂ : ℝ} {s : Set ℝ}
    (h0 : bBar0 0 = -aHat0 r₂) (ha0 : aHat0 r₂ ≠ 0)
    (hd : HasDerivWithinAt bBar0 (aHat1 r₂) s 0) :
    HasDerivWithinAt (homogB1 aHat0 aHat1 bBar0 r₂) 0 s 0 := by
  have hb0_ne : bBar0 0 ≠ 0 := by rw [h0]; exact neg_ne_zero.mpr ha0
  have hinv : HasDerivWithinAt (homogB0 bBar0) (-aHat1 r₂ / aHat0 r₂ ^ 2) s 0 := by
    have := hd.inv hb0_ne; rw [h0, neg_sq] at this; exact this
  have hlin : HasDerivWithinAt (fun t : ℝ ↦ homogA1 aHat0 aHat1 r₂ 0 * t)
      (homogA1 aHat0 aHat1 r₂ 0) s 0 := by
    simpa using (hasDerivWithinAt_id (0 : ℝ) s).const_mul (homogA1 aHat0 aHat1 r₂ 0)
  rw [show homogB1 aHat0 aHat1 bBar0 r₂ = fun t ↦
      homogB0 bBar0 t - homogA0 aHat0 r₂ 0 + homogA1 aHat0 aHat1 r₂ 0 * t by
    ext t; exact homogB1_def ..]
  exact ((hinv.sub_const (homogA0 aHat0 r₂ 0)).fun_add hlin).congr_deriv (by
    simp only [homogA1_def, sub_zero]; ring)

/-- Smoothness transfer: `ContDiffOn ℝ n` of `aHat0` on `Ur` with `aHat0 ≠ 0` implies
`ContDiffOn ℝ n` of `homogA0 aHat0 r₂` on `(fun χ ↦ r₂ - χ) ⁻¹' Ur`. -/
theorem contDiffOn_homogA0 {n : WithTop ℕ∞} {aHat0 : ℝ → ℝ} {Ur : Set ℝ} {r₂ : ℝ}
    (ha0 : ContDiffOn ℝ n aHat0 Ur) (hne : ∀ r ∈ Ur, aHat0 r ≠ 0) :
    ContDiffOn ℝ n (homogA0 aHat0 r₂) ((fun χ ↦ r₂ - χ) ⁻¹' Ur) := by
  have hcomp : ContDiffOn ℝ n (fun χ ↦ aHat0 (r₂ - χ)) ((fun χ ↦ r₂ - χ) ⁻¹' Ur) :=
    ha0.comp (contDiffOn_const.sub contDiffOn_id) fun _ h ↦ h
  exact (hcomp.inv fun _ h ↦ hne _ h).neg

/-- Smoothness transfer: `ContDiffOn ℝ n` of `aHat0, aHat1` on `Ur` with `aHat0 ≠ 0` implies
`ContDiffOn ℝ n` of `homogA1 aHat0 aHat1 r₂` on `(fun χ ↦ r₂ - χ) ⁻¹' Ur`. -/
theorem contDiffOn_homogA1 {n : WithTop ℕ∞} {aHat0 aHat1 : ℝ → ℝ} {Ur : Set ℝ} {r₂ : ℝ}
    (ha0 : ContDiffOn ℝ n aHat0 Ur) (ha1 : ContDiffOn ℝ n aHat1 Ur)
    (hne : ∀ r ∈ Ur, aHat0 r ≠ 0) :
    ContDiffOn ℝ n (homogA1 aHat0 aHat1 r₂) ((fun χ ↦ r₂ - χ) ⁻¹' Ur) := by
  have h0 : ContDiffOn ℝ n (fun χ ↦ aHat0 (r₂ - χ)) ((fun χ ↦ r₂ - χ) ⁻¹' Ur) :=
    ha0.comp (contDiffOn_const.sub contDiffOn_id) fun _ h ↦ h
  have h1 : ContDiffOn ℝ n (fun χ ↦ aHat1 (r₂ - χ)) ((fun χ ↦ r₂ - χ) ⁻¹' Ur) :=
    ha1.comp (contDiffOn_const.sub contDiffOn_id) fun _ h ↦ h
  exact h1.div (h0.pow 2) fun _ h ↦ pow_ne_zero 2 (hne _ h)

/-! ### 2. Classical `C¹` Solution Predicate for the Semi-Linear Hodograph System `(4.5)` -/

/-- A pair `(W, Z)` on `ℝ × ℝ` is a classical `C¹` solution of the semi-linear hodograph system
`(4.5)` with boundary conditions `(4.11)` on `Ω' = hodographDomain (hodographBarR eos ρOfT r₂) δ`
if `W > 0`, `Z < 0`, `W, Z` are continuously Fréchet differentiable on `Ω'` up to the boundary
with `W_t(0, r) = Z_t(0, r) = â₁(r)`, satisfy the sonic and characteristic traces `(4.11)`, and
satisfy `(4.5)` pointwise on the open interior `Ω'°`. -/
structure IsHodographWZSol (eos : EquationOfState) (ρOfT aHat0 aHat1 bBar0 : ℝ → ℝ)
    (r₂ δ : ℝ) (W Z : ℝ × ℝ → ℝ) : Prop where
  /-- Strict positivity `W > 0` on `Ω'`. -/
  pos_W : ∀ q ∈ hodographDomain (hodographBarR eos ρOfT r₂) δ, 0 < W q
  /-- Strict negativity `Z < 0` on `Ω'`. -/
  neg_Z : ∀ q ∈ hodographDomain (hodographBarR eos ρOfT r₂) δ, Z q < 0
  /-- Continuity of `W` on `Ω'`. -/
  cont_W : ContinuousOn W (hodographDomain (hodographBarR eos ρOfT r₂) δ)
  /-- Continuity of `Z` on `Ω'`. -/
  cont_Z : ContinuousOn Z (hodographDomain (hodographBarR eos ρOfT r₂) δ)
  /-- Continuous first partial derivatives of `W` on `Ω'` with `W_t(0, r) = â₁(r)`. -/
  deriv_W : ∃ Wt Wr : ℝ × ℝ → ℝ,
    ContinuousOn Wt (hodographDomain (hodographBarR eos ρOfT r₂) δ) ∧
    ContinuousOn Wr (hodographDomain (hodographBarR eos ρOfT r₂) δ) ∧
    (∀ q ∈ hodographDomain (hodographBarR eos ρOfT r₂) δ,
      HasFDerivWithinAt W
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Wt q) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Wr q))
        (hodographDomain (hodographBarR eos ρOfT r₂) δ) q) ∧
    (∀ r ∈ Icc (r₂ - δ) r₂, Wt (0, r) = aHat1 r)
  /-- Continuous first partial derivatives of `Z` on `Ω'` with `Z_t(0, r) = â₁(r)`. -/
  deriv_Z : ∃ Zt Zr : ℝ × ℝ → ℝ,
    ContinuousOn Zt (hodographDomain (hodographBarR eos ρOfT r₂) δ) ∧
    ContinuousOn Zr (hodographDomain (hodographBarR eos ρOfT r₂) δ) ∧
    (∀ q ∈ hodographDomain (hodographBarR eos ρOfT r₂) δ,
      HasFDerivWithinAt Z
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Zt q) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Zr q))
        (hodographDomain (hodographBarR eos ρOfT r₂) δ) q) ∧
    (∀ r ∈ Icc (r₂ - δ) r₂, Zt (0, r) = aHat1 r)
  /-- Sonic-line boundary conditions `W(0, r) = -â₀(r)` and `Z(0, r) = â₀(r)`. -/
  bc_sonic : ∀ r ∈ Icc (r₂ - δ) r₂, W (0, r) = -aHat0 r ∧ Z (0, r) = aHat0 r
  /-- Positive-characteristic boundary condition `W(t, r̄(t)) = b̄₀(t)`. -/
  bc_char : ∀ t ∈ Icc 0 δ, W (t, hodographBarR eos ρOfT r₂ t) = bBar0 t
  /-- Pointwise semi-linear hodograph PDE `(4.5)` on the interior `Ω'°`. -/
  pde_45 : ∀ q ∈ hodographDomainOpen (hodographBarR eos ρOfT r₂) δ,
    let F := eosHodographF eos (ρOfT q.1) q.1; let B := eosCoeffB eos (ρOfT q.1)
    partialFst W q - (q.1 ^ 2 * Real.sqrt (1 - q.1 ^ 2) / F) * partialSnd W q =
        -(1 + B) * W q / (2 * Z q * F) * ((W q + Z q) / q.1) +
          (B + 2 * (1 - q.1 ^ 2)) * W q * q.1 / F ∧
      partialFst Z q + (q.1 ^ 2 * Real.sqrt (1 - q.1 ^ 2) / F) * partialSnd Z q =
        -(1 + B) * Z q / (2 * W q * F) * ((W q + Z q) / q.1) +
          (B + 2 * (1 - q.1 ^ 2)) * Z q * q.1 / F

private lemma contDiffOn_of_hasFDerivWithinAt_open {D U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hsub : U ⊆ D) {F Ft Fr : ℝ × ℝ → ℝ} (hFt : ContinuousOn Ft D) (hFr : ContinuousOn Fr D)
    (hd : ∀ q ∈ D, HasFDerivWithinAt F
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Ft q) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Fr q)) D q) :
    ContDiffOn ℝ 1 F U := by
  simpa using TauCeti.PDE.contDiffOn_succ_of_hasDerivAt_slices_banach (k := 0) hU
    (contDiffOn_zero.mpr (hFt.mono hsub)) (contDiffOn_zero.mpr (hFr.mono hsub))
    (fun q hq ↦ by
      simpa using ((hd q (hsub hq)).hasFDerivAt
        (Filter.mem_of_superset (hU.mem_nhds hq) hsub)).hasDerivAt_fst)
    (fun q hq ↦ by
      simpa using ((hd q (hsub hq)).hasFDerivAt
        (Filter.mem_of_superset (hU.mem_nhds hq) hsub)).hasDerivAt_snd)

/-- Interior `C¹` regularity of `W` for an `IsHodographWZSol`. -/
theorem IsHodographWZSol.contDiffOn_W {eos : EquationOfState} {ρOfT aHat0 aHat1 bBar0 : ℝ → ℝ}
    {r₂ δ : ℝ} {W Z : ℝ × ℝ → ℝ} (hsol : IsHodographWZSol eos ρOfT aHat0 aHat1 bBar0 r₂ δ W Z)
    (hδ1 : δ < 1) (hρ_cont : ContinuousOn ρOfT (Icc 0 δ))
    (hρ_mem : ∀ s ∈ Icc 0 δ, ρOfT s ∈ Ioo 0 eos.ρMax) :
    ContDiffOn ℝ 1 W (hodographDomainOpen (hodographBarR eos ρOfT r₂) δ) := by
  obtain ⟨_, _, hWt, hWr, hd, _⟩ := hsol.deriv_W
  exact contDiffOn_of_hasFDerivWithinAt_open
    (isOpen_hodographDomainOpen
      ((continuousOn_hodographBarR (r₂ := r₂) hδ1 hρ_cont hρ_mem).mono Ioo_subset_Icc_self))
    (hodographDomainOpen_subset_hodographDomain _ _) hWt hWr hd

/-- Interior `C¹` regularity of `Z` for an `IsHodographWZSol`. -/
theorem IsHodographWZSol.contDiffOn_Z {eos : EquationOfState} {ρOfT aHat0 aHat1 bBar0 : ℝ → ℝ}
    {r₂ δ : ℝ} {W Z : ℝ × ℝ → ℝ} (hsol : IsHodographWZSol eos ρOfT aHat0 aHat1 bBar0 r₂ δ W Z)
    (hδ1 : δ < 1) (hρ_cont : ContinuousOn ρOfT (Icc 0 δ))
    (hρ_mem : ∀ s ∈ Icc 0 δ, ρOfT s ∈ Ioo 0 eos.ρMax) :
    ContDiffOn ℝ 1 Z (hodographDomainOpen (hodographBarR eos ρOfT r₂) δ) := by
  obtain ⟨_, _, hZt, hZr, hd, _⟩ := hsol.deriv_Z
  exact contDiffOn_of_hasFDerivWithinAt_open
    (isOpen_hodographDomainOpen
      ((continuousOn_hodographBarR (r₂ := r₂) hδ1 hρ_cont hρ_mem).mono Ioo_subset_Icc_self))
    (hodographDomainOpen_subset_hodographDomain _ _) hZt hZr hd

/-! ### 3. Exact Pointwise Algebraic Equivalences `(4.5) ↔ (4.14) ↔ (4.15) ↔ (4.20)` -/

/-- Exact pointwise algebraic equivalence between the semi-linear hodograph system `(4.5)` for
`(W, Z)` and the linearized system `(4.14)` for `(W̄, Z̄) = (1 / W, -1 / Z)`. -/
theorem hodograph_45_iff_linear_414 (eos : EquationOfState) (ρOfT : ℝ → ℝ)
    {t W Z Wt Wr Zt Zr : ℝ} (ht : t ≠ 0) (hF : eosHodographF eos (ρOfT t) t ≠ 0)
    (hW : W ≠ 0) (hZ : Z ≠ 0) :
    let F := eosHodographF eos (ρOfT t) t; let B := eosCoeffB eos (ρOfT t)
    let c₁ := hodographCoeffC1 eos ρOfT t; let c₂ := hodographCoeffC2 eos ρOfT t
    let Wb := W⁻¹; let Zb := -Z⁻¹
    let Wbt := -Wt / W ^ 2; let Wbr := -Wr / W ^ 2
    let Zbt := Zt / Z ^ 2; let Zbr := Zr / Z ^ 2
    (Wt - (t ^ 2 * Real.sqrt (1 - t ^ 2) / F) * Wr =
        -(1 + B) * W / (2 * Z * F) * ((W + Z) / t) + (B + 2 * (1 - t ^ 2)) * W * t / F ∧
      Zt + (t ^ 2 * Real.sqrt (1 - t ^ 2) / F) * Zr =
        -(1 + B) * Z / (2 * W * F) * ((W + Z) / t) + (B + 2 * (1 - t ^ 2)) * Z * t / F) ↔
    (Wbt - (t ^ 2 * Real.sqrt (1 - t ^ 2) / F) * Wbr =
        (Wb - Zb) / (2 * t) + c₁ * (Wb - Zb) * t - c₂ * Wb * t ∧
      Zbt + (t ^ 2 * Real.sqrt (1 - t ^ 2) / F) * Zbr =
        (Zb - Wb) / (2 * t) + c₁ * (Zb - Wb) * t - c₂ * Zb * t) := by
  intro F B c₁ c₂ Wb Zb Wbt Wbr Zbt Zbr
  have hid := hodograph_inv_two_t_add_c1 eos ρOfT ht hF
  have hc2 : c₂ = (B + 2 * (1 - t ^ 2)) / F := hodographCoeffC2_def eos ρOfT t
  have h1 : (Wt - (t ^ 2 * Real.sqrt (1 - t ^ 2) / F) * Wr =
      -(1 + B) * W / (2 * Z * F) * ((W + Z) / t) + (B + 2 * (1 - t ^ 2)) * W * t / F) ↔
      (Wbt - (t ^ 2 * Real.sqrt (1 - t ^ 2) / F) * Wbr =
      (Wb - Zb) / (2 * t) + c₁ * (Wb - Zb) * t - c₂ * Wb * t) := by
    have hmul : (Wb - Zb) / (2 * t) + c₁ * (Wb - Zb) * t =
        (B + 1) / (2 * F * t) * (Wb - Zb) := by rw [← hid]; ring
    rw [hmul, hc2]; dsimp only [Wb, Zb, Wbt, Wbr]
    constructor <;> intro h <;> (field_simp [ht, hF, hW, hZ] at h ⊢; linear_combination -h)
  have h2 : (Zt + (t ^ 2 * Real.sqrt (1 - t ^ 2) / F) * Zr =
      -(1 + B) * Z / (2 * W * F) * ((W + Z) / t) + (B + 2 * (1 - t ^ 2)) * Z * t / F) ↔
      (Zbt + (t ^ 2 * Real.sqrt (1 - t ^ 2) / F) * Zbr =
      (Zb - Wb) / (2 * t) + c₁ * (Zb - Wb) * t - c₂ * Zb * t) := by
    have hmul : (Zb - Wb) / (2 * t) + c₁ * (Zb - Wb) * t =
        (B + 1) / (2 * F * t) * (Zb - Wb) := by rw [← hid]; ring
    rw [hmul, hc2]; dsimp only [Wb, Zb, Zbt, Zbr]
    constructor <;> intro h <;> (field_simp [ht, hF, hW, hZ] at h ⊢; linear_combination h)
  exact ⟨fun ⟨a, b⟩ ↦ ⟨h1.mp a, h2.mp b⟩, fun ⟨a, b⟩ ↦ ⟨h1.mpr a, h2.mpr b⟩⟩

/-- Exact pointwise algebraic equivalence between the `(t, r)` linear system `(4.14)` and the
rectified `(t, χ)` linear system `(4.15)`. -/
theorem linear_414_iff_rect_415 (eos : EquationOfState) (ρOfT : ℝ → ℝ)
    {t Wb Zb Wbt Wbr Zbt Zbr : ℝ} :
    let F := eosHodographF eos (ρOfT t) t; let r' := t ^ 2 * Real.sqrt (1 - t ^ 2) / F
    let c₁ := hodographCoeffC1 eos ρOfT t; let c₂ := hodographCoeffC2 eos ρOfT t
    let lam := hodographLam eos ρOfT t
    let Wtt := Wbt + r' * Wbr; let Wtχ := -Wbr; let Ztt := Zbt + r' * Zbr
    (Wbt - r' * Wbr = (Wb - Zb) / (2 * t) + c₁ * (Wb - Zb) * t - c₂ * Wb * t ∧
      Zbt + r' * Zbr = (Zb - Wb) / (2 * t) + c₁ * (Zb - Wb) * t - c₂ * Zb * t) ↔
    (Wtt + lam * Wtχ = (Wb - Zb) / (2 * t) + c₁ * (Wb - Zb) * t - c₂ * Wb * t ∧
      Ztt = (Zb - Wb) / (2 * t) + c₁ * (Zb - Wb) * t - c₂ * Zb * t) := by
  intro F r' c₁ c₂ lam Wtt Wtχ Ztt
  have hlam : lam = 2 * r' := by dsimp only [lam, r', F]; rw [hodographLam_def]; ring
  rw [show Wtt + lam * Wtχ = Wbt - r' * Wbr by dsimp only [Wtt, Wtχ]; rw [hlam]; ring]

/-- Exact pointwise algebraic equivalence between the rectified linear system `(4.15)` for
`(W̃, Z̃)` and the homogenized singular linear system `(4.20)` for
`(U, V) = (W̃ - a₀ + a₁ t, Z̃ - a₀ - a₁ t)`. -/
theorem rect_415_iff_homog_420 (eos : EquationOfState) (ρOfT : ℝ → ℝ)
    {t a₀ a₁ a₀' a₁' Wb Zb Wtt Wtχ Ztt : ℝ} (ht : t ≠ 0)
    (hF : eosHodographF eos (ρOfT t) t ≠ 0) :
    let F := eosHodographF eos (ρOfT t) t
    let c₁ := hodographCoeffC1 eos ρOfT t; let c₂ := hodographCoeffC2 eos ρOfT t
    let lam := hodographLam eos ρOfT t
    let U := Wb - a₀ + a₁ * t; let V := Zb - a₀ - a₁ * t
    let Ut := Wtt + a₁; let Uχ := Wtχ - a₀' + a₁' * t; let Vt := Ztt - a₁
    let E₁ := -c₂ * a₀ - (2 * t * Real.sqrt (1 - t ^ 2) / F) * (a₀' - a₁' * t) - a₁ * t ^ 3 / F
    let E₂ := -c₂ * a₀ + a₁ * t ^ 3 / F
    (Wtt + lam * Wtχ = (Wb - Zb) / (2 * t) + c₁ * (Wb - Zb) * t - c₂ * Wb * t ∧
      Ztt = (Zb - Wb) / (2 * t) + c₁ * (Zb - Wb) * t - c₂ * Zb * t) ↔
    (Ut + lam * Uχ = (U - V) / (2 * t) + c₁ * (U - V) * t - c₂ * U * t + E₁ * t ∧
      Vt = (V - U) / (2 * t) + c₁ * (V - U) * t - c₂ * V * t + E₂ * t) := by
  intro F c₁ c₂ lam U V Ut Uχ Vt E₁ E₂
  have hc21 : c₂ - 2 * c₁ = -t ^ 2 / F := hodograph_c2_sub_two_c1 eos ρOfT hF
  have hlam : lam = 2 * t ^ 2 * Real.sqrt (1 - t ^ 2) / F := hodographLam_def eos ρOfT t
  have h1 : (Wtt + lam * Wtχ = (Wb - Zb) / (2 * t) + c₁ * (Wb - Zb) * t - c₂ * Wb * t) ↔
      (Ut + lam * Uχ = (U - V) / (2 * t) + c₁ * (U - V) * t - c₂ * U * t + E₁ * t) := by
    dsimp only [U, V, Ut, Uχ, E₁]; rw [hlam]
    have hdiff : (Wtt + 2 * t ^ 2 * Real.sqrt (1 - t ^ 2) / F * Wtχ) -
        ((Wb - Zb) / (2 * t) + c₁ * (Wb - Zb) * t - c₂ * Wb * t) =
        (Wtt + a₁ + 2 * t ^ 2 * Real.sqrt (1 - t ^ 2) / F * (Wtχ - a₀' + a₁' * t)) -
        ((Wb - a₀ + a₁ * t - (Zb - a₀ - a₁ * t)) / (2 * t) +
          c₁ * (Wb - a₀ + a₁ * t - (Zb - a₀ - a₁ * t)) * t - c₂ * (Wb - a₀ + a₁ * t) * t +
          (-c₂ * a₀ - 2 * t * Real.sqrt (1 - t ^ 2) / F * (a₀' - a₁' * t) - a₁ * t ^ 3 / F) *
            t) := by
      have h1' : (Wb - a₀ + a₁ * t - (Zb - a₀ - a₁ * t)) / (2 * t) =
          (Wb - Zb) / (2 * t) + a₁ := by field_simp [ht]; ring
      rw [h1']; linear_combination -(a₁ * t ^ 2) * hc21
    constructor <;> intro h <;> linarith
  have h2 : (Ztt = (Zb - Wb) / (2 * t) + c₁ * (Zb - Wb) * t - c₂ * Zb * t) ↔
      (Vt = (V - U) / (2 * t) + c₁ * (V - U) * t - c₂ * V * t + E₂ * t) := by
    dsimp only [U, V, Vt, E₂]
    have hdiff : Ztt - ((Zb - Wb) / (2 * t) + c₁ * (Zb - Wb) * t - c₂ * Zb * t) =
        (Ztt - a₁) - ((Zb - a₀ - a₁ * t - (Wb - a₀ + a₁ * t)) / (2 * t) +
          c₁ * (Zb - a₀ - a₁ * t - (Wb - a₀ + a₁ * t)) * t - c₂ * (Zb - a₀ - a₁ * t) * t +
          (-c₂ * a₀ + a₁ * t ^ 3 / F) * t) := by
      have h2' : (Zb - a₀ - a₁ * t - (Wb - a₀ + a₁ * t)) / (2 * t) =
          (Zb - Wb) / (2 * t) - a₁ := by field_simp [ht]; ring
      rw [h2']; linear_combination a₁ * t ^ 2 * hc21
    constructor <;> intro h <;> linarith
  exact ⟨fun ⟨a, b⟩ ↦ ⟨h1.mp a, h2.mp b⟩, fun ⟨a, b⟩ ↦ ⟨h1.mpr a, h2.mpr b⟩⟩

/-! ### 4. Boundary-Inclusive Fréchet Differentiability on `[0, δ]²` and Coordinate Chain Rules -/

private lemma clm_eq_smulRight_add {L : ℝ × ℝ →L[ℝ] ℝ} {a b : ℝ}
    (h1 : L (1, 0) = a) (h2 : L (0, 1) = b) :
    L = (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b := by
  ext <;> simp [h1, h2]

private lemma continuousOn_barR_deriv {eos : EquationOfState} {ρOfT : ℝ → ℝ} {δ : ℝ}
    (hδ1 : δ < 1) (hρ_cont : ContinuousOn ρOfT (Icc 0 δ))
    (hρ_mem : ∀ s ∈ Icc 0 δ, ρOfT s ∈ Ioo 0 eos.ρMax) :
    ContinuousOn (fun s ↦ s ^ 2 * Real.sqrt (1 - s ^ 2) / eosHodographF eos (ρOfT s) s)
      (Icc 0 δ) := by
  have hF_c : ContinuousOn (fun s ↦ eosHodographF eos (ρOfT s) s) (Icc 0 δ) := by
    rw [show (fun s ↦ eosHodographF eos (ρOfT s) s) = fun s ↦ (1 - s ^ 2) *
        (eosCoeffB eos (ρOfT s) + (1 - s ^ 2)) by ext s; exact eosHodographF_def ..]
    exact (continuousOn_const.sub (continuousOn_id.pow 2)).mul
      (((contDiffOn_eosCoeffB eos).continuousOn.comp hρ_cont hρ_mem).add
        (continuousOn_const.sub (continuousOn_id.pow 2)))
  exact ((continuousOn_id.pow 2).mul
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousOn).div hF_c
    fun s hs ↦ (eosHodographF_pos eos (hρ_mem s hs) (by nlinarith [hs.1, hs.2, hδ1])).ne'

private lemma hasFDerivWithinAt_snd_comp {a : ℝ → ℝ} {a' : ℝ} {S : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (ha : HasDerivAt a a' p.2) :
    HasFDerivWithinAt (fun q : ℝ × ℝ ↦ a q.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight a') S p := by
  have hc := ha.comp_hasFDerivWithinAt p (hasFDerivWithinAt_snd (𝕜 := ℝ) (s := S) (p := p))
  convert hc using 1
  · rfl
  · ext <;> simp

private lemma hasFDerivWithinAt_snd_mul_fst {a : ℝ → ℝ} {a' : ℝ} {S : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (ha : HasDerivAt a a' p.2) :
    HasFDerivWithinAt (fun q : ℝ × ℝ ↦ a q.2 * q.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (a p.2) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (a' * p.1)) S p := by
  have hmul := (hasFDerivWithinAt_snd_comp (S := S) ha).mul
    (hasFDerivWithinAt_fst (𝕜 := ℝ) (s := S) (p := p))
  convert hmul using 1
  exact (clm_eq_smulRight_add (by simp) (by simp [mul_comm])).symm

/-- On the closed square `[0, δ]²`, continuous slice derivatives `(Ft, Fχ)` imply joint boundary-
inclusive Fréchet differentiability `HasFDerivWithinAt F (fst·Ft + snd·Fχ) ([0, δ]²)` at every
point (including edges and corners). -/
theorem hasFDerivWithinAt_of_continuousOn_slices {δ : ℝ} {F Ft Fχ : ℝ × ℝ → ℝ}
    (hFt_c : ContinuousOn Ft (Icc 0 δ ×ˢ Icc 0 δ))
    (hFχ_c : ContinuousOn Fχ (Icc 0 δ ×ˢ Icc 0 δ))
    (hFt : ∀ p ∈ Icc 0 δ ×ˢ Icc 0 δ, HasDerivWithinAt (fun t ↦ F (t, p.2)) (Ft p) (Icc 0 δ) p.1)
    (hFχ : ∀ p ∈ Icc 0 δ ×ˢ Icc 0 δ, HasDerivWithinAt (fun χ ↦ F (p.1, χ)) (Fχ p) (Icc 0 δ) p.2)
    {p : ℝ × ℝ} (hp : p ∈ Icc 0 δ ×ˢ Icc 0 δ) :
    HasFDerivWithinAt F
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Ft p) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Fχ p))
      (Icc 0 δ ×ˢ Icc 0 δ) p := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨η₁, hη₁, h1⟩ := Metric.continuousWithinAt_iff.mp (hFt_c p hp) (c / 2) (half_pos hc)
  obtain ⟨η₂, hη₂, h2⟩ := Metric.continuousWithinAt_iff.mp (hFχ_c p hp) (c / 2) (half_pos hc)
  refine Filter.eventually_of_mem (inter_mem_nhdsWithin (Icc 0 δ ×ˢ Icc 0 δ)
    (Metric.ball_mem_nhds p (lt_min hη₁ hη₂))) ?_
  rintro q ⟨hq, hq_ball⟩
  rw [Metric.mem_ball] at hq_ball
  have hq_lt1 : dist q p < η₁ := lt_of_lt_of_le hq_ball (min_le_left _ _)
  have hq_lt2 : dist q p < η₂ := lt_of_lt_of_le hq_ball (min_le_right _ _)
  have hsub1 : uIcc p.1 q.1 ⊆ Icc 0 δ := (convex_Icc 0 δ).ordConnected.uIcc_subset hp.1 hq.1
  have hsub2 : uIcc p.2 q.2 ⊆ Icc 0 δ := (convex_Icc 0 δ).ordConnected.uIcc_subset hp.2 hq.2
  have hdist_uIcc : ∀ {a b x : ℝ}, x ∈ uIcc a b → |x - a| ≤ |b - a| := fun {a b x} hx ↦ by
    rcases le_total a b with hle | hle
    · rw [uIcc_of_le hle] at hx
      rw [abs_of_nonneg (sub_nonneg.mpr hx.1), abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith [hx.2]
    · rw [uIcc_of_ge hle] at hx
      rw [abs_of_nonpos (sub_nonpos.mpr hx.2), abs_of_nonpos (sub_nonpos.mpr hle)]
      linarith [hx.1]
  have hmvt1 : |F (q.1, q.2) - F (p.1, q.2) - Ft p * (q.1 - p.1)| ≤ (c / 2) * |q.1 - p.1| := by
    let g₁ : ℝ → ℝ := fun t ↦ F (t, q.2) - Ft p * t
    have hg₁ : ∀ t ∈ uIcc p.1 q.1,
        HasDerivWithinAt g₁ (Ft (t, q.2) - Ft p) (uIcc p.1 q.1) t := fun t ht ↦ by
      have hl : HasDerivWithinAt (fun u : ℝ ↦ Ft p * u) (Ft p) (uIcc p.1 q.1) t := by
        simpa using (hasDerivWithinAt_id t (uIcc p.1 q.1)).const_mul (Ft p)
      exact ((hFt (t, q.2) ⟨hsub1 ht, hq.2⟩).mono hsub1).sub hl
    have hbd1 : ∀ t ∈ uIcc p.1 q.1, ‖Ft (t, q.2) - Ft p‖ ≤ c / 2 := fun t ht ↦ by
      have hd : dist (t, q.2) p ≤ dist q p := by
        simp only [Prod.dist_eq, Real.dist_eq]
        exact max_le_max (hdist_uIcc ht) le_rfl
      have hlt := h1 (x := (t, q.2)) ⟨hsub1 ht, hq.2⟩ (lt_of_le_of_lt hd hq_lt1)
      rw [Real.dist_eq] at hlt; rw [Real.norm_eq_abs]; exact hlt.le
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg₁ hbd1 (convex_uIcc p.1 q.1)
      left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hm
    simpa [g₁, show F (q.1, q.2) - Ft p * q.1 - (F (p.1, q.2) - Ft p * p.1) =
      F (q.1, q.2) - F (p.1, q.2) - Ft p * (q.1 - p.1) by ring] using hm
  have hmvt2 : |F (p.1, q.2) - F (p.1, p.2) - Fχ p * (q.2 - p.2)| ≤ (c / 2) * |q.2 - p.2| := by
    let g₂ : ℝ → ℝ := fun χ ↦ F (p.1, χ) - Fχ p * χ
    have hg₂ : ∀ χ ∈ uIcc p.2 q.2,
        HasDerivWithinAt g₂ (Fχ (p.1, χ) - Fχ p) (uIcc p.2 q.2) χ := fun χ hχ ↦ by
      have hl : HasDerivWithinAt (fun u : ℝ ↦ Fχ p * u) (Fχ p) (uIcc p.2 q.2) χ := by
        simpa using (hasDerivWithinAt_id χ (uIcc p.2 q.2)).const_mul (Fχ p)
      exact ((hFχ (p.1, χ) ⟨hp.1, hsub2 hχ⟩).mono hsub2).sub hl
    have hbd2 : ∀ χ ∈ uIcc p.2 q.2, ‖Fχ (p.1, χ) - Fχ p‖ ≤ c / 2 := fun χ hχ ↦ by
      have hd : dist (p.1, χ) p ≤ dist q p := by
        simp only [Prod.dist_eq, Real.dist_eq]
        exact max_le_max (by simp) (hdist_uIcc hχ)
      have hlt := h2 (x := (p.1, χ)) ⟨hp.1, hsub2 hχ⟩ (lt_of_le_of_lt hd hq_lt2)
      rw [Real.dist_eq] at hlt; rw [Real.norm_eq_abs]; exact hlt.le
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg₂ hbd2 (convex_uIcc p.2 q.2)
      left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hm
    simpa [g₂, show F (p.1, q.2) - Fχ p * q.2 - (F (p.1, p.2) - Fχ p * p.2) =
      F (p.1, q.2) - F (p.1, p.2) - Fχ p * (q.2 - p.2) by ring] using hm
  have hnorm1 : |q.1 - p.1| ≤ ‖q - p‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_left _ _
  have hnorm2 : |q.2 - p.2| ≤ ‖q - p‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_right _ _
  have hsplit : F q - F p -
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Ft p) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Fχ p)) (q - p)) =
      (F (q.1, q.2) - F (p.1, q.2) - Ft p * (q.1 - p.1)) +
        (F (p.1, q.2) - F (p.1, p.2) - Fχ p * (q.2 - p.2)) := by
    simp; ring
  rw [Real.norm_eq_abs, hsplit]
  have htri := abs_add_le (F (q.1, q.2) - F (p.1, q.2) - Ft p * (q.1 - p.1))
    (F (p.1, q.2) - F (p.1, p.2) - Fχ p * (q.2 - p.2))
  nlinarith

private lemma hasFDerivWithinAt_hodographCoord {barR : ℝ → ℝ} {δ barR' : ℝ}
    {S : Set (ℝ × ℝ)} {q : ℝ × ℝ} (hS : MapsTo Prod.fst S (Icc 0 δ))
    (hbarR : HasDerivWithinAt barR barR' (Icc 0 δ) q.1) :
    HasFDerivWithinAt (fun p : ℝ × ℝ ↦ (p.1, barR p.1 - p.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight barR' -
          ContinuousLinearMap.snd ℝ ℝ ℝ)) S q := by
  have h1 : HasFDerivWithinAt (fun p : ℝ × ℝ ↦ barR p.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight barR') S q := by
    have hc := hbarR.comp_hasFDerivWithinAt q
      (hasFDerivWithinAt_fst (𝕜 := ℝ) (s := S) (p := q)) hS
    convert hc using 1
    · rfl
    · ext <;> simp
  exact (hasFDerivWithinAt_fst (𝕜 := ℝ) (s := S) (p := q)).prodMk
    (h1.sub (hasFDerivWithinAt_snd (𝕜 := ℝ) (s := S) (p := q)))

private lemma hasDerivWithinAt_fst_of_hasFDerivWithinAt_sq {δ : ℝ} {F : ℝ × ℝ → ℝ}
    {Ft Fχ : ℝ} {p : ℝ × ℝ} (hp : p ∈ Icc 0 δ ×ˢ Icc 0 δ)
    (hF : HasFDerivWithinAt F
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight Ft +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Fχ) (Icc 0 δ ×ˢ Icc 0 δ) p) :
    HasDerivWithinAt (fun t ↦ F (t, p.2)) Ft (Icc 0 δ) p.1 := by
  have hcurve : HasDerivWithinAt (fun t : ℝ ↦ (t, p.2)) ((1 : ℝ), (0 : ℝ)) (Icc 0 δ) p.1 :=
    (hasDerivWithinAt_id p.1 (Icc 0 δ)).prodMk (hasDerivWithinAt_const p.1 (Icc 0 δ) p.2)
  have hmaps : MapsTo (fun t : ℝ ↦ (t, p.2)) (Icc 0 δ) (Icc 0 δ ×ˢ Icc 0 δ) :=
    fun _ ht ↦ ⟨ht, hp.2⟩
  have hc := hF.comp_hasDerivWithinAt p.1 hcurve hmaps
  simpa [Function.comp_def] using hc

private lemma hasDerivWithinAt_snd_of_hasFDerivWithinAt_sq {δ : ℝ} {F : ℝ × ℝ → ℝ}
    {Ft Fχ : ℝ} {p : ℝ × ℝ} (hp : p ∈ Icc 0 δ ×ˢ Icc 0 δ)
    (hF : HasFDerivWithinAt F
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight Ft +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Fχ) (Icc 0 δ ×ˢ Icc 0 δ) p) :
    HasDerivWithinAt (fun χ ↦ F (p.1, χ)) Fχ (Icc 0 δ) p.2 := by
  have hcurve : HasDerivWithinAt (fun χ : ℝ ↦ (p.1, χ)) ((0 : ℝ), (1 : ℝ)) (Icc 0 δ) p.2 :=
    (hasDerivWithinAt_const p.2 (Icc 0 δ) p.1).prodMk (hasDerivWithinAt_id p.2 (Icc 0 δ))
  have hmaps : MapsTo (fun χ : ℝ ↦ (p.1, χ)) (Icc 0 δ) (Icc 0 δ ×ˢ Icc 0 δ) :=
    fun _ hχ ↦ ⟨hp.1, hχ⟩
  have hc := hF.comp_hasDerivWithinAt p.2 hcurve hmaps
  simpa [Function.comp_def] using hc

/-! ### 5. Bidirectional Equivalence Between `IsHomogenizedC1Sol` and `IsHodographWZSol` -/

/-- Forward construction: any classical `C¹` solution `(U, V)` of the homogenized singular linear
system `(4.19)`–`(4.20)` with strictly positive linearized fields `W̃ = U + a₀ - a₁ t > 0` and
`Z̃ = V + a₀ + a₁ t > 0` maps via `(unhomogenizeW, unhomogenizeZ)` to a classical `C¹` solution
`(W, Z)` of the semi-linear hodograph boundary value problem `(4.5)` + `(4.11)`. -/
theorem isHodographWZSol_of_isHomogenizedC1Sol {eos : EquationOfState}
    {ρOfT aHat0 aHat1 bBar0 : ℝ → ℝ} {r₂ : ℝ} {ker : SingularHyperbolicKernel}
    {frc : SingularIntegralForcing ker} {U V : ℝ × ℝ → ℝ}
    (hsol : IsHomogenizedC1Sol ker frc U V)
    (hδ1 : ker.δ < 1) (hρ_cont : ContinuousOn ρOfT (Icc 0 ker.δ))
    (hρ_mem : ∀ s ∈ Icc 0 ker.δ, ρOfT s ∈ Ioo 0 eos.ρMax)
    (hc₁ : ∀ t ∈ Ioo 0 ker.δ, ker.c₁ t = hodographCoeffC1 eos ρOfT t)
    (hc₂ : ∀ t ∈ Ioo 0 ker.δ, ker.c₂ t = hodographCoeffC2 eos ρOfT t)
    (hlam : ∀ t ∈ Ioo 0 ker.δ, ker.lam t = hodographLam eos ρOfT t)
    (hb : ∀ t ∈ Icc 0 ker.δ, frc.b t = homogB1 aHat0 aHat1 bBar0 r₂ t)
    (hE₁ : ∀ p ∈ Ioo 0 ker.δ ×ˢ Ioo 0 ker.δ,
      frc.E₁ p = homogForcingE1 eos ρOfT aHat0 aHat1 r₂ p)
    (hE₂ : ∀ p ∈ Ioo 0 ker.δ ×ˢ Ioo 0 ker.δ,
      frc.E₂ p = homogForcingE2 eos ρOfT aHat0 aHat1 r₂ p)
    (ha₀_d : ∀ χ ∈ Icc 0 ker.δ,
      HasDerivAt (homogA0 aHat0 r₂) (deriv (homogA0 aHat0 r₂) χ) χ)
    (ha₀'_c : ContinuousOn (deriv (homogA0 aHat0 r₂)) (Icc 0 ker.δ))
    (ha₁_d : ∀ χ ∈ Icc 0 ker.δ,
      HasDerivAt (homogA1 aHat0 aHat1 r₂) (deriv (homogA1 aHat0 aHat1 r₂) χ) χ)
    (ha₁'_c : ContinuousOn (deriv (homogA1 aHat0 aHat1 r₂)) (Icc 0 ker.δ))
    (hW_pos : ∀ p ∈ ker.omegaSq,
      0 < U p + homogA0 aHat0 r₂ p.2 - homogA1 aHat0 aHat1 r₂ p.2 * p.1)
    (hZ_pos : ∀ p ∈ ker.omegaSq,
      0 < V p + homogA0 aHat0 r₂ p.2 + homogA1 aHat0 aHat1 r₂ p.2 * p.1) :
    IsHodographWZSol eos ρOfT aHat0 aHat1 bBar0 r₂ ker.δ
      (unhomogenizeW U (hodographBarR eos ρOfT r₂) (homogA0 aHat0 r₂) (homogA1 aHat0 aHat1 r₂))
      (unhomogenizeZ V (hodographBarR eos ρOfT r₂) (homogA0 aHat0 r₂)
        (homogA1 aHat0 aHat1 r₂)) := by
  set barR := hodographBarR eos ρOfT r₂
  set a₀ := homogA0 aHat0 r₂
  set a₁ := homogA1 aHat0 aHat1 r₂
  set W := unhomogenizeW U barR a₀ a₁
  set Z := unhomogenizeZ V barR a₀ a₁
  set D := hodographDomain barR ker.δ
  set Φ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, barR q.1 - q.2)
  set barR' : ℝ → ℝ := fun t ↦ t ^ 2 * Real.sqrt (1 - t ^ 2) / eosHodographF eos (ρOfT t) t
  have hbarR_d : ∀ t ∈ Icc 0 ker.δ, HasDerivWithinAt barR (barR' t) (Icc 0 ker.δ) t :=
    fun _ ht ↦ hasDerivWithinAt_hodographBarR hδ1 hρ_cont hρ_mem ht
  have hbarR_c : ContinuousOn barR (Icc 0 ker.δ) :=
    continuousOn_hodographBarR hδ1 hρ_cont hρ_mem
  have hbarR'_c : ContinuousOn barR' (Icc 0 ker.δ) := continuousOn_barR_deriv hδ1 hρ_cont hρ_mem
  have hΦ_maps : MapsTo Φ D ker.omegaSq := mapsTo_hodograph_to_sq barR ker.δ
  have hΦ_c : ContinuousOn Φ D :=
    continuousOn_fst.prodMk
      ((hbarR_c.comp continuousOn_fst fun _ (hq : _ ∈ D) ↦ hq.1).sub continuousOn_snd)
  have hΦ1_c : ContinuousOn (fun q ↦ (Φ q).1) D := continuous_fst.comp_continuousOn hΦ_c
  have hΦ2_c : ContinuousOn (fun q ↦ (Φ q).2) D := continuous_snd.comp_continuousOn hΦ_c
  have ha₀_c : ContinuousOn a₀ (Icc 0 ker.δ) := fun χ hχ ↦
    (ha₀_d χ hχ).continuousAt.continuousWithinAt
  have ha₁_c : ContinuousOn a₁ (Icc 0 ker.δ) := fun χ hχ ↦
    (ha₁_d χ hχ).continuousAt.continuousWithinAt
  set WtFn : ℝ × ℝ → ℝ := fun p ↦ U p + a₀ p.2 - a₁ p.2 * p.1
  set ZtFn : ℝ × ℝ → ℝ := fun p ↦ V p + a₀ p.2 + a₁ p.2 * p.1
  have hWtFn_c : ContinuousOn WtFn ker.omegaSq :=
    (hsol.cont_U.add (ha₀_c.comp continuousOn_snd fun _ (hp : _ ∈ ker.omegaSq) ↦ hp.2)).sub
      ((ha₁_c.comp continuousOn_snd fun _ (hp : _ ∈ ker.omegaSq) ↦ hp.2).mul continuousOn_fst)
  have hZtFn_c : ContinuousOn ZtFn ker.omegaSq :=
    (hsol.cont_V.add (ha₀_c.comp continuousOn_snd fun _ (hp : _ ∈ ker.omegaSq) ↦ hp.2)).add
      ((ha₁_c.comp continuousOn_snd fun _ (hp : _ ∈ ker.omegaSq) ↦ hp.2).mul continuousOn_fst)
  obtain ⟨Ut, hUt_c, hUt_d, hUt_0⟩ := hsol.deriv_t_U
  obtain ⟨Uχ, hUχ_c, hUχ_d⟩ := hsol.deriv_χ_U
  obtain ⟨Vt, hVt_c, hVt_d, hVt_0⟩ := hsol.deriv_t_V
  obtain ⟨Vχ, hVχ_c, hVχ_d⟩ := hsol.deriv_χ_V
  have hWt_fd : ∀ p ∈ ker.omegaSq, HasFDerivWithinAt WtFn
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Ut p - a₁ p.2) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Uχ p + deriv a₀ p.2 - deriv a₁ p.2 * p.1))
      ker.omegaSq p := fun p hp ↦ by
    have hUfd : HasFDerivWithinAt U
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Ut p) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Uχ p)) ker.omegaSq p :=
      hasFDerivWithinAt_of_continuousOn_slices hUt_c hUχ_c hUt_d hUχ_d hp
    have hcomb := (hUfd.add (hasFDerivWithinAt_snd_comp (S := ker.omegaSq) (ha₀_d p.2 hp.2))).sub
      (hasFDerivWithinAt_snd_mul_fst (S := ker.omegaSq) (ha₁_d p.2 hp.2))
    convert hcomb using 1
    exact (clm_eq_smulRight_add (by simp) (by simp)).symm
  have hZt_fd : ∀ p ∈ ker.omegaSq, HasFDerivWithinAt ZtFn
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Vt p + a₁ p.2) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Vχ p + deriv a₀ p.2 + deriv a₁ p.2 * p.1))
      ker.omegaSq p := fun p hp ↦ by
    have hVfd : HasFDerivWithinAt V
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Vt p) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Vχ p)) ker.omegaSq p :=
      hasFDerivWithinAt_of_continuousOn_slices hVt_c hVχ_c hVt_d hVχ_d hp
    have hcomb := (hVfd.add (hasFDerivWithinAt_snd_comp (S := ker.omegaSq) (ha₀_d p.2 hp.2))).add
      (hasFDerivWithinAt_snd_mul_fst (S := ker.omegaSq) (ha₁_d p.2 hp.2))
    convert hcomb using 1
    exact (clm_eq_smulRight_add (by simp) (by simp)).symm
  have hW_fd_all : ∀ q ∈ D,
      let p := Φ q
      let Wtt := Ut p - a₁ p.2; let Wtχ := Uχ p + deriv a₀ p.2 - deriv a₁ p.2 * p.1
      HasFDerivWithinAt W
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (-(Wtt + barR' q.1 * Wtχ) / WtFn p ^ 2) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Wtχ / WtFn p ^ 2)) D q := fun q hq ↦ by
    intro p Wtt Wtχ
    have hΦd := hasFDerivWithinAt_hodographCoord (fun _ (h : _ ∈ D) ↦ h.1) (hbarR_d q.1 hq.1)
    have hcomp := (hWt_fd p (hΦ_maps hq)).comp q hΦd hΦ_maps
    have hinv := (hasDerivAt_inv (hW_pos p (hΦ_maps hq)).ne').comp_hasFDerivWithinAt q hcomp
    convert hinv using 1
    · ext x; simp [W, unhomogenizeW_def, WtFn]
    · exact (clm_eq_smulRight_add (by simp [Wtt, Wtχ, WtFn, div_eq_mul_inv]; ring)
        (by simp [Wtχ, WtFn, div_eq_mul_inv]; ring)).symm
  have hZ_fd_all : ∀ q ∈ D,
      let p := Φ q
      let Ztt := Vt p + a₁ p.2; let Ztχ := Vχ p + deriv a₀ p.2 + deriv a₁ p.2 * p.1
      HasFDerivWithinAt Z
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((Ztt + barR' q.1 * Ztχ) / ZtFn p ^ 2) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (-Ztχ / ZtFn p ^ 2)) D q := fun q hq ↦ by
    intro p Ztt Ztχ
    have hΦd := hasFDerivWithinAt_hodographCoord (fun _ (h : _ ∈ D) ↦ h.1) (hbarR_d q.1 hq.1)
    have hcomp := (hZt_fd p (hΦ_maps hq)).comp q hΦd hΦ_maps
    have hinv := ((hasDerivAt_inv (hZ_pos p (hΦ_maps hq)).ne').comp_hasFDerivWithinAt q hcomp).neg
    convert hinv using 1
    · ext x; simp [Z, unhomogenizeZ_def, ZtFn]
    · exact (clm_eq_smulRight_add (by simp [Ztt, Ztχ, ZtFn, div_eq_mul_inv]; ring)
        (by simp [Ztχ, ZtFn, div_eq_mul_inv]; ring)).symm
  have hW_pos_D : ∀ q ∈ D, 0 < W q := fun q hq ↦ inv_pos.mpr (hW_pos (Φ q) (hΦ_maps hq))
  have hZ_neg_D : ∀ q ∈ D, Z q < 0 := fun q hq ↦
    neg_lt_zero.mpr (inv_pos.mpr (hZ_pos (Φ q) (hΦ_maps hq)))
  have hcont_W : ContinuousOn W D :=
    (hWtFn_c.comp hΦ_c hΦ_maps).inv₀ fun q hq ↦ (hW_pos (Φ q) (hΦ_maps hq)).ne'
  have hcont_Z : ContinuousOn Z D :=
    ((hZtFn_c.comp hΦ_c hΦ_maps).inv₀ fun q hq ↦ (hZ_pos (Φ q) (hΦ_maps hq)).ne').neg
  have hD_open : IsOpen (hodographDomainOpen barR ker.δ) :=
    isOpen_hodographDomainOpen (hbarR_c.mono Ioo_subset_Icc_self)
  have haHat0_ne : ∀ r ∈ Icc (r₂ - ker.δ) r₂, aHat0 r ≠ 0 := fun r hr ↦ by
    have hχ : r₂ - r ∈ Icc 0 ker.δ := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hp := hW_pos (0, r₂ - r) ⟨⟨le_rfl, ker.hδ_pos.le⟩, hχ⟩
    rw [hsol.bc_U_zero (r₂ - r) hχ] at hp
    simp only [a₀, homogA0_def, zero_add, mul_zero, sub_zero, sub_sub_cancel] at hp
    intro h0; rw [h0, inv_zero, neg_zero] at hp; exact lt_irrefl 0 hp
  have hWtχ_c : ContinuousOn (fun q ↦ Uχ (Φ q) + deriv a₀ (Φ q).2 - deriv a₁ (Φ q).2 * (Φ q).1)
      D := ((hUχ_c.comp hΦ_c hΦ_maps).add (ha₀'_c.comp hΦ2_c fun _ h ↦ (hΦ_maps h).2)).sub
        ((ha₁'_c.comp hΦ2_c fun _ h ↦ (hΦ_maps h).2).mul hΦ1_c)
  have hZtχ_c : ContinuousOn (fun q ↦ Vχ (Φ q) + deriv a₀ (Φ q).2 + deriv a₁ (Φ q).2 * (Φ q).1)
      D := ((hVχ_c.comp hΦ_c hΦ_maps).add (ha₀'_c.comp hΦ2_c fun _ h ↦ (hΦ_maps h).2)).add
        ((ha₁'_c.comp hΦ2_c fun _ h ↦ (hΦ_maps h).2).mul hΦ1_c)
  refine ⟨hW_pos_D, hZ_neg_D, hcont_W, hcont_Z, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun q ↦ -(Ut (Φ q) - a₁ (Φ q).2 + barR' q.1 *
        (Uχ (Φ q) + deriv a₀ (Φ q).2 - deriv a₁ (Φ q).2 * (Φ q).1)) / WtFn (Φ q) ^ 2,
      fun q ↦ (Uχ (Φ q) + deriv a₀ (Φ q).2 - deriv a₁ (Φ q).2 * (Φ q).1) / WtFn (Φ q) ^ 2,
      ?_, ?_, hW_fd_all, fun r hr ↦ ?_⟩
    · exact ((((hUt_c.comp hΦ_c hΦ_maps).sub (ha₁_c.comp hΦ2_c fun _ h ↦ (hΦ_maps h).2)).add
        ((hbarR'_c.comp continuousOn_fst fun _ (h : _ ∈ D) ↦ h.1).mul hWtχ_c)).neg).div
        ((hWtFn_c.comp hΦ_c hΦ_maps).pow 2)
        fun q hq ↦ pow_ne_zero 2 (hW_pos (Φ q) (hΦ_maps hq)).ne'
    · exact hWtχ_c.div ((hWtFn_c.comp hΦ_c hΦ_maps).pow 2)
        fun q hq ↦ pow_ne_zero 2 (hW_pos (Φ q) (hΦ_maps hq)).ne'
    · dsimp only
      have hχ : r₂ - r ∈ Icc 0 ker.δ := ⟨by linarith [hr.2], by linarith [hr.1]⟩
      have hΦ0 : Φ (0, r) = (0, r₂ - r) := by simp [Φ, barR, hodographBarR_zero]
      have hbar0 : barR' 0 = 0 := by simp [barR']
      rw [hΦ0, hbar0, hUt_0 (r₂ - r) hχ]
      simp only [WtFn, hsol.bc_U_zero (r₂ - r) hχ, a₀, a₁, homogA0_def, homogA1_def,
        sub_sub_cancel, zero_mul, add_zero, zero_add, sub_zero, mul_zero]
      field_simp [haHat0_ne r hr]; ring
  · refine ⟨fun q ↦ (Vt (Φ q) + a₁ (Φ q).2 + barR' q.1 *
        (Vχ (Φ q) + deriv a₀ (Φ q).2 + deriv a₁ (Φ q).2 * (Φ q).1)) / ZtFn (Φ q) ^ 2,
      fun q ↦ -(Vχ (Φ q) + deriv a₀ (Φ q).2 + deriv a₁ (Φ q).2 * (Φ q).1) / ZtFn (Φ q) ^ 2,
      ?_, ?_, hZ_fd_all, fun r hr ↦ ?_⟩
    · exact (((hVt_c.comp hΦ_c hΦ_maps).add (ha₁_c.comp hΦ2_c fun _ h ↦ (hΦ_maps h).2)).add
        ((hbarR'_c.comp continuousOn_fst fun _ (h : _ ∈ D) ↦ h.1).mul hZtχ_c)).div
        ((hZtFn_c.comp hΦ_c hΦ_maps).pow 2)
        fun q hq ↦ pow_ne_zero 2 (hZ_pos (Φ q) (hΦ_maps hq)).ne'
    · exact hZtχ_c.neg.div ((hZtFn_c.comp hΦ_c hΦ_maps).pow 2)
        fun q hq ↦ pow_ne_zero 2 (hZ_pos (Φ q) (hΦ_maps hq)).ne'
    · dsimp only
      have hχ : r₂ - r ∈ Icc 0 ker.δ := ⟨by linarith [hr.2], by linarith [hr.1]⟩
      have hΦ0 : Φ (0, r) = (0, r₂ - r) := by simp [Φ, barR, hodographBarR_zero]
      have hbar0 : barR' 0 = 0 := by simp [barR']
      rw [hΦ0, hbar0, hVt_0 (r₂ - r) hχ]
      simp only [ZtFn, hsol.bc_V_zero (r₂ - r) hχ, a₀, a₁, homogA0_def, homogA1_def,
        sub_sub_cancel, zero_mul, add_zero, zero_add, mul_zero]
      field_simp [haHat0_ne r hr]
  · intro r hr
    have hχ : r₂ - r ∈ Icc 0 ker.δ := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    simp [W, Z, unhomogenizeW_def, unhomogenizeZ_def, barR, hodographBarR_zero,
      hsol.bc_U_zero (r₂ - r) hχ, hsol.bc_V_zero (r₂ - r) hχ, a₀, homogA0_def]
  · intro t ht
    change unhomogenizeW U barR a₀ a₁ (t, barR t) = bBar0 t
    rw [unhomogenizeW_def, sub_self, hsol.bc_U_char t ht, hb t ht, homogB1_def, homogB0_def]
    dsimp only [a₀, a₁]; ring_nf; simp
  · intro q hq
    have hqD : q ∈ D := hodographDomainOpen_subset_hodographDomain barR ker.δ hq
    have hpOpen : Φ q ∈ Ioo 0 ker.δ ×ˢ Ioo 0 ker.δ := mapsTo_hodographOpen_to_sqOpen barR ker.δ hq
    have hpSq : Φ q ∈ ker.omegaSq := hΦ_maps hqD
    have hD_nhds : D ∈ 𝓝 q :=
      Filter.mem_of_superset (hD_open.mem_nhds hq) (hodographDomainOpen_subset_hodographDomain _ _)
    have hWfda := (hW_fd_all q hqD).hasFDerivAt hD_nhds
    have hZfda := (hZ_fd_all q hqD).hasFDerivAt hD_nhds
    have hWfst : partialFst W q = -(Ut (Φ q) - a₁ (Φ q).2 + barR' q.1 *
        (Uχ (Φ q) + deriv a₀ (Φ q).2 - deriv a₁ (Φ q).2 * (Φ q).1)) / WtFn (Φ q) ^ 2 := by
      simpa using hWfda.partialFst_eq
    have hWsnd : partialSnd W q =
        (Uχ (Φ q) + deriv a₀ (Φ q).2 - deriv a₁ (Φ q).2 * (Φ q).1) / WtFn (Φ q) ^ 2 := by
      simpa using hWfda.partialSnd_eq
    have hZfst : partialFst Z q = (Vt (Φ q) + a₁ (Φ q).2 + barR' q.1 *
        (Vχ (Φ q) + deriv a₀ (Φ q).2 + deriv a₁ (Φ q).2 * (Φ q).1)) / ZtFn (Φ q) ^ 2 := by
      simpa using hZfda.partialFst_eq
    have hZsnd : partialSnd Z q =
        -(Vχ (Φ q) + deriv a₀ (Φ q).2 + deriv a₁ (Φ q).2 * (Φ q).1) / ZtFn (Φ q) ^ 2 := by
      simpa using hZfda.partialSnd_eq
    have hUt_eq : Ut (Φ q) = partialFst U (Φ q) :=
      ((hUt_d (Φ q) hpSq).hasDerivAt (Icc_mem_nhds hpOpen.1.1 hpOpen.1.2)).deriv.symm
    have hUχ_eq : Uχ (Φ q) = partialSnd U (Φ q) :=
      ((hUχ_d (Φ q) hpSq).hasDerivAt (Icc_mem_nhds hpOpen.2.1 hpOpen.2.2)).deriv.symm
    have hVt_eq : Vt (Φ q) = partialFst V (Φ q) :=
      ((hVt_d (Φ q) hpSq).hasDerivAt (Icc_mem_nhds hpOpen.1.1 hpOpen.1.2)).deriv.symm
    have hF_ne : eosHodographF eos (ρOfT q.1) q.1 ≠ 0 :=
      (eosHodographF_pos eos (hρ_mem q.1 hqD.1) (by nlinarith [hq.1.1, hq.1.2, hδ1])).ne'
    have hWt_ne : WtFn (Φ q) ≠ 0 := (hW_pos (Φ q) hpSq).ne'
    have hZt_ne : ZtFn (Φ q) ≠ 0 := (hZ_pos (Φ q) hpSq).ne'
    have hpdeU := hsol.pde_U (Φ q) hpOpen
    have hpdeV := hsol.pde_V (Φ q) hpOpen
    rw [integrandU_def, hc₁ q.1 hq.1, hc₂ q.1 hq.1, hlam q.1 hq.1, hE₁ (Φ q) hpOpen,
      homogForcingE1_def] at hpdeU
    rw [integrandV_def, hc₁ q.1 hq.1, hc₂ q.1 hq.1, hE₂ (Φ q) hpOpen, homogForcingE2_def] at hpdeV
    have h415 := (rect_415_iff_homog_420 eos ρOfT (t := q.1) (a₀ := a₀ (Φ q).2)
      (a₁ := a₁ (Φ q).2) (a₀' := deriv a₀ (Φ q).2) (a₁' := deriv a₁ (Φ q).2)
      (Wb := WtFn (Φ q)) (Zb := ZtFn (Φ q)) (Wtt := Ut (Φ q) - a₁ (Φ q).2)
      (Wtχ := Uχ (Φ q) + deriv a₀ (Φ q).2 - deriv a₁ (Φ q).2 * q.1)
      (Ztt := Vt (Φ q) + a₁ (Φ q).2) hq.1.1.ne' hF_ne).mpr ⟨?_, ?_⟩
    · have h414 := (linear_414_iff_rect_415 eos ρOfT (t := q.1) (Wb := WtFn (Φ q))
        (Zb := ZtFn (Φ q))
        (Wbt := -(partialFst W q) / W q ^ 2) (Wbr := -(partialSnd W q) / W q ^ 2)
        (Zbt := partialFst Z q / Z q ^ 2) (Zbr := partialSnd Z q / Z q ^ 2)).mpr ?_
      · exact (hodograph_45_iff_linear_414 eos ρOfT hq.1.1.ne' hF_ne
          (hW_pos_D q hqD).ne' (hZ_neg_D q hqD).ne).mpr (by
          have hW_inv : (W q)⁻¹ = WtFn (Φ q) := by simp [W, unhomogenizeW_def, WtFn, Φ]
          have hZ_inv : -(Z q)⁻¹ = ZtFn (Φ q) := by simp [Z, unhomogenizeZ_def, ZtFn, Φ]
          simpa [hW_inv, hZ_inv] using h414)
      · have hWbt : -partialFst W q / W q ^ 2 + barR' q.1 * (-partialSnd W q / W q ^ 2) =
            Ut (Φ q) - a₁ (Φ q).2 := by
          rw [hWfst, hWsnd, show W q = (WtFn (Φ q))⁻¹ from rfl]; field_simp [hWt_ne]; ring
        have hWbr : -(-partialSnd W q / W q ^ 2) =
            Uχ (Φ q) + deriv a₀ (Φ q).2 - deriv a₁ (Φ q).2 * q.1 := by
          rw [hWsnd, show W q = (WtFn (Φ q))⁻¹ from rfl]
          have hΦ1 : (Φ q).1 = q.1 := rfl
          rw [hΦ1]; field_simp [hWt_ne]
        have hZbt : partialFst Z q / Z q ^ 2 + barR' q.1 * (partialSnd Z q / Z q ^ 2) =
            Vt (Φ q) + a₁ (Φ q).2 := by
          rw [hZfst, hZsnd, show Z q = -(ZtFn (Φ q))⁻¹ from rfl]; field_simp [hZt_ne]; ring
        simpa [barR', hWbt, hWbr, hZbt] using h415
    · dsimp only [WtFn, ZtFn, Φ] at hpdeU ⊢
      rw [← hUt_eq, ← hUχ_eq] at hpdeU; convert hpdeU using 1 <;> ring
    · dsimp only [WtFn, ZtFn, Φ] at hpdeV ⊢
      rw [← hVt_eq] at hpdeV; convert hpdeV using 1 <;> ring

/-- Reverse direction: any classical `C¹` solution `(W, Z)` of the semi-linear hodograph BVP
`(4.5)` + `(4.11)` maps via `(homogenizeW, homogenizeZ)` to a classical `C¹` solution `(U, V)`
of the homogenized singular linear system `(4.19)`–`(4.20)`. -/
theorem IsHodographWZSol.toHomogenizedC1Sol {eos : EquationOfState}
    {ρOfT aHat0 aHat1 bBar0 : ℝ → ℝ} {r₂ : ℝ} {ker : SingularHyperbolicKernel}
    {frc : SingularIntegralForcing ker} {W Z : ℝ × ℝ → ℝ}
    (hsol : IsHodographWZSol eos ρOfT aHat0 aHat1 bBar0 r₂ ker.δ W Z)
    (hδ1 : ker.δ < 1) (hρ_cont : ContinuousOn ρOfT (Icc 0 ker.δ))
    (hρ_mem : ∀ s ∈ Icc 0 ker.δ, ρOfT s ∈ Ioo 0 eos.ρMax)
    (hc₁ : ∀ t ∈ Ioo 0 ker.δ, ker.c₁ t = hodographCoeffC1 eos ρOfT t)
    (hc₂ : ∀ t ∈ Ioo 0 ker.δ, ker.c₂ t = hodographCoeffC2 eos ρOfT t)
    (hlam : ∀ t ∈ Ioo 0 ker.δ, ker.lam t = hodographLam eos ρOfT t)
    (hb : ∀ t ∈ Icc 0 ker.δ, frc.b t = homogB1 aHat0 aHat1 bBar0 r₂ t)
    (hE₁ : ∀ p ∈ Ioo 0 ker.δ ×ˢ Ioo 0 ker.δ,
      frc.E₁ p = homogForcingE1 eos ρOfT aHat0 aHat1 r₂ p)
    (hE₂ : ∀ p ∈ Ioo 0 ker.δ ×ˢ Ioo 0 ker.δ,
      frc.E₂ p = homogForcingE2 eos ρOfT aHat0 aHat1 r₂ p)
    (ha₀_d : ∀ χ ∈ Icc 0 ker.δ,
      HasDerivAt (homogA0 aHat0 r₂) (deriv (homogA0 aHat0 r₂) χ) χ)
    (ha₀'_c : ContinuousOn (deriv (homogA0 aHat0 r₂)) (Icc 0 ker.δ))
    (ha₁_d : ∀ χ ∈ Icc 0 ker.δ,
      HasDerivAt (homogA1 aHat0 aHat1 r₂) (deriv (homogA1 aHat0 aHat1 r₂) χ) χ)
    (ha₁'_c : ContinuousOn (deriv (homogA1 aHat0 aHat1 r₂)) (Icc 0 ker.δ)) :
    IsHomogenizedC1Sol ker frc
      (homogenizeW W (hodographBarR eos ρOfT r₂) (homogA0 aHat0 r₂) (homogA1 aHat0 aHat1 r₂))
      (homogenizeZ Z (hodographBarR eos ρOfT r₂) (homogA0 aHat0 r₂)
        (homogA1 aHat0 aHat1 r₂)) := by
  set barR := hodographBarR eos ρOfT r₂
  set a₀ := homogA0 aHat0 r₂
  set a₁ := homogA1 aHat0 aHat1 r₂
  set U := homogenizeW W barR a₀ a₁
  set V := homogenizeZ Z barR a₀ a₁
  set D := hodographDomain barR ker.δ
  set Ψ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, barR p.1 - p.2)
  set barR' : ℝ → ℝ := fun t ↦ t ^ 2 * Real.sqrt (1 - t ^ 2) / eosHodographF eos (ρOfT t) t
  have hbarR_d : ∀ t ∈ Icc 0 ker.δ, HasDerivWithinAt barR (barR' t) (Icc 0 ker.δ) t :=
    fun _ ht ↦ hasDerivWithinAt_hodographBarR hδ1 hρ_cont hρ_mem ht
  have hbarR_c : ContinuousOn barR (Icc 0 ker.δ) :=
    continuousOn_hodographBarR hδ1 hρ_cont hρ_mem
  have hbarR'_c : ContinuousOn barR' (Icc 0 ker.δ) := continuousOn_barR_deriv hδ1 hρ_cont hρ_mem
  have hΨ_maps : MapsTo Ψ ker.omegaSq D := mapsTo_sq_to_hodograph barR ker.δ
  have hΨ_c : ContinuousOn Ψ ker.omegaSq :=
    continuousOn_fst.prodMk
      ((hbarR_c.comp continuousOn_fst fun _ (hp : _ ∈ ker.omegaSq) ↦ hp.1).sub continuousOn_snd)
  have ha₀_c : ContinuousOn a₀ (Icc 0 ker.δ) := fun χ hχ ↦
    (ha₀_d χ hχ).continuousAt.continuousWithinAt
  have ha₁_c : ContinuousOn a₁ (Icc 0 ker.δ) := fun χ hχ ↦
    (ha₁_d χ hχ).continuousAt.continuousWithinAt
  obtain ⟨Wt, Wr, hWt_c, hWr_c, hW_fd, hWt_0⟩ := hsol.deriv_W
  obtain ⟨Zt, Zr, hZt_c, hZr_c, hZ_fd, hZt_0⟩ := hsol.deriv_Z
  have hU_fd : ∀ p ∈ ker.omegaSq,
      let q := Ψ p
      let Ut := -(Wt q + barR' p.1 * Wr q) / W q ^ 2 + a₁ p.2
      let Uχ := Wr q / W q ^ 2 - deriv a₀ p.2 + deriv a₁ p.2 * p.1
      HasFDerivWithinAt U
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight Ut +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Uχ) ker.omegaSq p := fun p hp ↦ by
    intro q Ut Uχ
    have hΨd :=
      hasFDerivWithinAt_hodographCoord (fun _ (h : _ ∈ ker.omegaSq) ↦ h.1) (hbarR_d p.1 hp.1)
    have hcomp := (hW_fd q (hΨ_maps hp)).comp p hΨd hΨ_maps
    have hlin := (hasDerivAt_inv (hsol.pos_W q (hΨ_maps hp)).ne').comp_hasFDerivWithinAt p hcomp
    have hcomb := (hlin.sub (hasFDerivWithinAt_snd_comp (S := ker.omegaSq) (ha₀_d p.2 hp.2))).add
      (hasFDerivWithinAt_snd_mul_fst (S := ker.omegaSq) (ha₁_d p.2 hp.2))
    convert hcomb using 1
    · ext x; simp [U, homogenizeW_def, linearizeW_def]
    · exact (clm_eq_smulRight_add (by simp [Ut, div_eq_mul_inv]; ring)
        (by simp [Uχ, div_eq_mul_inv]; ring)).symm
  have hV_fd : ∀ p ∈ ker.omegaSq,
      let q := Ψ p
      let Vt := (Zt q + barR' p.1 * Zr q) / Z q ^ 2 - a₁ p.2
      let Vχ := -Zr q / Z q ^ 2 - deriv a₀ p.2 - deriv a₁ p.2 * p.1
      HasFDerivWithinAt V
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight Vt +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Vχ) ker.omegaSq p := fun p hp ↦ by
    intro q Vt Vχ
    have hΨd :=
      hasFDerivWithinAt_hodographCoord (fun _ (h : _ ∈ ker.omegaSq) ↦ h.1) (hbarR_d p.1 hp.1)
    have hcomp := (hZ_fd q (hΨ_maps hp)).comp p hΨd hΨ_maps
    have hlin :=
      ((hasDerivAt_inv (hsol.neg_Z q (hΨ_maps hp)).ne).comp_hasFDerivWithinAt p hcomp).neg
    have hcomb := (hlin.sub (hasFDerivWithinAt_snd_comp (S := ker.omegaSq) (ha₀_d p.2 hp.2))).sub
      (hasFDerivWithinAt_snd_mul_fst (S := ker.omegaSq) (ha₁_d p.2 hp.2))
    convert hcomb using 1
    · ext x; simp [V, homogenizeZ_def, linearizeZ_def]
    · exact (clm_eq_smulRight_add (by simp [Vt, div_eq_mul_inv]; ring)
        (by simp [Vχ, div_eq_mul_inv]; ring)).symm
  have hcont_U : ContinuousOn U ker.omegaSq :=
    (((hsol.cont_W.comp hΨ_c hΨ_maps).inv₀ fun p hp ↦ (hsol.pos_W (Ψ p) (hΨ_maps hp)).ne').sub
      (ha₀_c.comp continuousOn_snd fun _ (hp : _ ∈ ker.omegaSq) ↦ hp.2)).add
      ((ha₁_c.comp continuousOn_snd fun _ (hp : _ ∈ ker.omegaSq) ↦ hp.2).mul continuousOn_fst)
  have hcont_V : ContinuousOn V ker.omegaSq :=
    ((((hsol.cont_Z.comp hΨ_c hΨ_maps).inv₀ fun p hp ↦ (hsol.neg_Z (Ψ p) (hΨ_maps hp)).ne).neg).sub
      (ha₀_c.comp continuousOn_snd fun _ (hp : _ ∈ ker.omegaSq) ↦ hp.2)).sub
      ((ha₁_c.comp continuousOn_snd fun _ (hp : _ ∈ ker.omegaSq) ↦ hp.2).mul continuousOn_fst)
  have hD_open : IsOpen (hodographDomainOpen barR ker.δ) :=
    isOpen_hodographDomainOpen (hbarR_c.mono Ioo_subset_Icc_self)
  have hSq_nhds : ∀ p ∈ Ioo 0 ker.δ ×ˢ Ioo 0 ker.δ, ker.omegaSq ∈ 𝓝 p := fun _ hp ↦
    Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp)
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have h420_all : ∀ p ∈ Ioo 0 ker.δ ×ˢ Ioo 0 ker.δ,
      let q := Ψ p
      let Ut := -(Wt q + barR' p.1 * Wr q) / W q ^ 2 + a₁ p.2
      let Uχ := Wr q / W q ^ 2 - deriv a₀ p.2 + deriv a₁ p.2 * p.1
      let Vt := (Zt q + barR' p.1 * Zr q) / Z q ^ 2 - a₁ p.2
      Ut + ker.lam p.1 * Uχ = integrandU ker frc U V p.1 p.2 ∧
        Vt = integrandV ker frc U V p.1 p.2 := fun p hp ↦ by
    intro q Ut Uχ Vt
    have hpSq : p ∈ ker.omegaSq := ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
    have hqOpen : q ∈ hodographDomainOpen barR ker.δ :=
      mapsTo_sqOpen_to_hodographOpen barR ker.δ hp
    have hqD : q ∈ D := hΨ_maps hpSq
    have hD_nhds : D ∈ 𝓝 q :=
      Filter.mem_of_superset (hD_open.mem_nhds hqOpen)
        (hodographDomainOpen_subset_hodographDomain _ _)
    have hWfda := (hW_fd q hqD).hasFDerivAt hD_nhds
    have hZfda := (hZ_fd q hqD).hasFDerivAt hD_nhds
    have hWfst : partialFst W q = Wt q := by simpa using hWfda.partialFst_eq
    have hWsnd : partialSnd W q = Wr q := by simpa using hWfda.partialSnd_eq
    have hZfst : partialFst Z q = Zt q := by simpa using hZfda.partialFst_eq
    have hZsnd : partialSnd Z q = Zr q := by simpa using hZfda.partialSnd_eq
    have hF_ne : eosHodographF eos (ρOfT p.1) p.1 ≠ 0 :=
      (eosHodographF_pos eos (hρ_mem p.1 hpSq.1) (by nlinarith [hp.1.1, hp.1.2, hδ1])).ne'
    have h45 := hsol.pde_45 q hqOpen
    rw [hWfst, hWsnd, hZfst, hZsnd] at h45
    have h414 := (hodograph_45_iff_linear_414 eos ρOfT hp.1.1.ne' hF_ne
      (hsol.pos_W q hqD).ne' (hsol.neg_Z q hqD).ne).mp h45
    have h415 := (linear_414_iff_rect_415 eos ρOfT).mp h414
    have h420 := (rect_415_iff_homog_420 eos ρOfT (a₀ := a₀ p.2) (a₁ := a₁ p.2)
      (a₀' := deriv a₀ p.2) (a₁' := deriv a₁ p.2) hp.1.1.ne' hF_ne).mp h415
    have hUeq : U p = (W q)⁻¹ - a₀ p.2 + a₁ p.2 * p.1 := rfl
    have hVeq : V p = -(Z q)⁻¹ - a₀ p.2 - a₁ p.2 * p.1 := rfl
    refine ⟨?_, ?_⟩
    · rw [integrandU_def, hc₁ p.1 hp.1, hc₂ p.1 hp.1, hlam p.1 hp.1, hE₁ p hp, homogForcingE1_def,
        hUeq, hVeq]
      convert h420.1 using 1; dsimp only [Ut, Uχ, barR', a₀, a₁]; ring
    · rw [integrandV_def, hc₁ p.1 hp.1, hc₂ p.1 hp.1, hE₂ p hp, homogForcingE2_def, hUeq, hVeq]
      convert h420.2 using 1; dsimp only [Vt, barR', a₀, a₁]; ring
  refine ⟨hcont_U, hcont_V, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun p ↦ -(Wt (Ψ p) + barR' p.1 * Wr (Ψ p)) / W (Ψ p) ^ 2 + a₁ p.2, ?_,
      fun p hp ↦ hasDerivWithinAt_fst_of_hasFDerivWithinAt_sq hp (hU_fd p hp), fun χ hχ ↦ ?_⟩
    · exact (((((hWt_c.comp hΨ_c hΨ_maps).add
        ((hbarR'_c.comp continuousOn_fst fun _ (hp : _ ∈ ker.omegaSq) ↦ hp.1).mul
          (hWr_c.comp hΨ_c hΨ_maps))).neg).div
        ((hsol.cont_W.comp hΨ_c hΨ_maps).pow 2)
        fun p hp ↦ pow_ne_zero 2 (hsol.pos_W (Ψ p) (hΨ_maps hp)).ne')).add
        (ha₁_c.comp continuousOn_snd fun _ (hp : _ ∈ ker.omegaSq) ↦ hp.2)
    · dsimp only
      have hr : r₂ - χ ∈ Icc (r₂ - ker.δ) r₂ := ⟨by linarith [hχ.2], by linarith [hχ.1]⟩
      have hΨ0 : Ψ (0, χ) = (0, r₂ - χ) := by simp [Ψ, barR, hodographBarR_zero]
      have hbar0 : barR' 0 = 0 := by simp [barR']
      rw [hΨ0, hbar0, hWt_0 (r₂ - χ) hr, (hsol.bc_sonic (r₂ - χ) hr).1]
      simp only [a₁, homogA1_def, zero_mul, add_zero, neg_sq]; ring
  · refine ⟨fun p ↦ Wr (Ψ p) / W (Ψ p) ^ 2 - deriv a₀ p.2 + deriv a₁ p.2 * p.1, ?_,
      fun p hp ↦ hasDerivWithinAt_snd_of_hasFDerivWithinAt_sq hp (hU_fd p hp)⟩
    exact (((hWr_c.comp hΨ_c hΨ_maps).div ((hsol.cont_W.comp hΨ_c hΨ_maps).pow 2)
      fun p hp ↦ pow_ne_zero 2 (hsol.pos_W (Ψ p) (hΨ_maps hp)).ne').sub
      (ha₀'_c.comp continuousOn_snd fun _ (hp : _ ∈ ker.omegaSq) ↦ hp.2)).add
      ((ha₁'_c.comp continuousOn_snd fun _ (hp : _ ∈ ker.omegaSq) ↦ hp.2).mul continuousOn_fst)
  · refine ⟨fun p ↦ (Zt (Ψ p) + barR' p.1 * Zr (Ψ p)) / Z (Ψ p) ^ 2 - a₁ p.2, ?_,
      fun p hp ↦ hasDerivWithinAt_fst_of_hasFDerivWithinAt_sq hp (hV_fd p hp), fun χ hχ ↦ ?_⟩
    · exact ((((hZt_c.comp hΨ_c hΨ_maps).add
        ((hbarR'_c.comp continuousOn_fst fun _ (hp : _ ∈ ker.omegaSq) ↦ hp.1).mul
          (hZr_c.comp hΨ_c hΨ_maps))).div
        ((hsol.cont_Z.comp hΨ_c hΨ_maps).pow 2)
        fun p hp ↦ pow_ne_zero 2 (hsol.neg_Z (Ψ p) (hΨ_maps hp)).ne)).sub
        (ha₁_c.comp continuousOn_snd fun _ (hp : _ ∈ ker.omegaSq) ↦ hp.2)
    · dsimp only
      have hr : r₂ - χ ∈ Icc (r₂ - ker.δ) r₂ := ⟨by linarith [hχ.2], by linarith [hχ.1]⟩
      have hΨ0 : Ψ (0, χ) = (0, r₂ - χ) := by simp [Ψ, barR, hodographBarR_zero]
      have hbar0 : barR' 0 = 0 := by simp [barR']
      rw [hΨ0, hbar0, hZt_0 (r₂ - χ) hr, (hsol.bc_sonic (r₂ - χ) hr).2]
      simp only [a₁, homogA1_def, zero_mul, add_zero]; ring
  · refine ⟨fun p ↦ -Zr (Ψ p) / Z (Ψ p) ^ 2 - deriv a₀ p.2 - deriv a₁ p.2 * p.1, ?_,
      fun p hp ↦ hasDerivWithinAt_snd_of_hasFDerivWithinAt_sq hp (hV_fd p hp)⟩
    exact ((((hZr_c.comp hΨ_c hΨ_maps).neg).div ((hsol.cont_Z.comp hΨ_c hΨ_maps).pow 2)
      fun p hp ↦ pow_ne_zero 2 (hsol.neg_Z (Ψ p) (hΨ_maps hp)).ne).sub
      (ha₀'_c.comp continuousOn_snd fun _ (hp : _ ∈ ker.omegaSq) ↦ hp.2)).sub
      ((ha₁'_c.comp continuousOn_snd fun _ (hp : _ ∈ ker.omegaSq) ↦ hp.2).mul continuousOn_fst)
  · intro χ hχ
    have hr : r₂ - χ ∈ Icc (r₂ - ker.δ) r₂ := ⟨by linarith [hχ.2], by linarith [hχ.1]⟩
    simp only [U, homogenizeW_def, linearizeW_def, barR, hodographBarR_zero,
      (hsol.bc_sonic (r₂ - χ) hr).1, a₀, homogA0_def, inv_neg, mul_zero, add_zero, sub_self]
  · intro χ hχ
    have hr : r₂ - χ ∈ Icc (r₂ - ker.δ) r₂ := ⟨by linarith [hχ.2], by linarith [hχ.1]⟩
    simp only [V, homogenizeZ_def, linearizeZ_def, barR, hodographBarR_zero,
      (hsol.bc_sonic (r₂ - χ) hr).2, a₀, homogA0_def, mul_zero, sub_self]
  · intro τ hτ
    rw [hb τ hτ, homogB1_def, homogB0_def]
    simp only [U, homogenizeW_def, linearizeW_def, sub_zero, a₀, a₁]
    rw [show W (τ, barR τ) = bBar0 τ from hsol.bc_char τ hτ]
  · intro p hp
    have hUfda := (hU_fd p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩).hasFDerivAt
      (hSq_nhds p hp)
    rw [hUfda.partialFst_eq, hUfda.partialSnd_eq]
    simpa using (h420_all p hp).1
  · intro p hp
    have hVfda := (hV_fd p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩).hasFDerivAt
      (hSq_nhds p hp)
    rw [hVfda.partialFst_eq]
    simpa using (h420_all p hp).2

/-- Unconditional uniqueness of classical `C¹` solutions to the semi-linear hodograph BVP
`(4.5)` + `(4.11)` on `hodographDomain (hodographBarR eos ρOfT r₂) ker.δ`, deduced from
`IsHodographWZSol.toHomogenizedC1Sol` and Gronwall uniqueness `isHomogenizedC1Sol_unique`. -/
theorem isHodographWZSol_unique {eos : EquationOfState} {ρOfT aHat0 aHat1 bBar0 : ℝ → ℝ}
    {r₂ : ℝ} {ker : SingularHyperbolicKernel} {frc : SingularIntegralForcing ker}
    {W₁ Z₁ W₂ Z₂ : ℝ × ℝ → ℝ}
    (hsol₁ : IsHodographWZSol eos ρOfT aHat0 aHat1 bBar0 r₂ ker.δ W₁ Z₁)
    (hsol₂ : IsHodographWZSol eos ρOfT aHat0 aHat1 bBar0 r₂ ker.δ W₂ Z₂)
    (hδ1 : ker.δ < 1) (hρ_cont : ContinuousOn ρOfT (Icc 0 ker.δ))
    (hρ_mem : ∀ s ∈ Icc 0 ker.δ, ρOfT s ∈ Ioo 0 eos.ρMax)
    (hc₁ : ∀ t ∈ Ioo 0 ker.δ, ker.c₁ t = hodographCoeffC1 eos ρOfT t)
    (hc₂ : ∀ t ∈ Ioo 0 ker.δ, ker.c₂ t = hodographCoeffC2 eos ρOfT t)
    (hlam : ∀ t ∈ Ioo 0 ker.δ, ker.lam t = hodographLam eos ρOfT t)
    (hb : ∀ t ∈ Icc 0 ker.δ, frc.b t = homogB1 aHat0 aHat1 bBar0 r₂ t)
    (hE₁ : ∀ p ∈ Ioo 0 ker.δ ×ˢ Ioo 0 ker.δ,
      frc.E₁ p = homogForcingE1 eos ρOfT aHat0 aHat1 r₂ p)
    (hE₂ : ∀ p ∈ Ioo 0 ker.δ ×ˢ Ioo 0 ker.δ,
      frc.E₂ p = homogForcingE2 eos ρOfT aHat0 aHat1 r₂ p)
    (ha₀_d : ∀ χ ∈ Icc 0 ker.δ,
      HasDerivAt (homogA0 aHat0 r₂) (deriv (homogA0 aHat0 r₂) χ) χ)
    (ha₀'_c : ContinuousOn (deriv (homogA0 aHat0 r₂)) (Icc 0 ker.δ))
    (ha₁_d : ∀ χ ∈ Icc 0 ker.δ,
      HasDerivAt (homogA1 aHat0 aHat1 r₂) (deriv (homogA1 aHat0 aHat1 r₂) χ) χ)
    (ha₁'_c : ContinuousOn (deriv (homogA1 aHat0 aHat1 r₂)) (Icc 0 ker.δ)) :
    ∀ q ∈ hodographDomain (hodographBarR eos ρOfT r₂) ker.δ, W₁ q = W₂ q ∧ Z₁ q = Z₂ q := by
  have h1 := hsol₁.toHomogenizedC1Sol hδ1 hρ_cont hρ_mem hc₁ hc₂ hlam hb hE₁ hE₂
    ha₀_d ha₀'_c ha₁_d ha₁'_c
  have h2 := hsol₂.toHomogenizedC1Sol hδ1 hρ_cont hρ_mem hc₁ hc₂ hlam hb hE₁ hE₂
    ha₀_d ha₀'_c ha₁_d ha₁'_c
  have hu := isHomogenizedC1Sol_unique h1 h2
  intro q hq
  obtain ⟨hU, hV⟩ := hu (q.1, hodographBarR eos ρOfT r₂ q.1 - q.2)
    (mapsTo_hodograph_to_sq _ _ hq)
  refine ⟨?_, ?_⟩
  · have hW := congrArg (fun x ↦ (x + homogA0 aHat0 r₂ (hodographBarR eos ρOfT r₂ q.1 - q.2) -
      homogA1 aHat0 aHat1 r₂ (hodographBarR eos ρOfT r₂ q.1 - q.2) * q.1)⁻¹) hU
    simpa only [← unhomogenizeW_def, unhomogenizeW_homogenizeW] using hW
  · have hZ := congrArg (fun x ↦ -(x + homogA0 aHat0 r₂ (hodographBarR eos ρOfT r₂ q.1 - q.2) +
      homogA1 aHat0 aHat1 r₂ (hodographBarR eos ρOfT r₂ q.1 - q.2) * q.1)⁻¹) hV
    simpa only [← unhomogenizeZ_def, unhomogenizeZ_homogenizeZ] using hZ

/-! ### 6. Uniform Positivity of Linearized Fields `(W̃, Z̃)` on Small Squares -/

/-- A continuous strictly negative sonic datum `â₀` on `[r₂ - δ, r₂]` induces a uniform positive
lower bound `c₀ > 0` for `a₀(χ) = -1 / â₀(r₂ - χ)` on `[0, δ]`. -/
theorem exists_pos_lower_bound_homogA0 {aHat0 : ℝ → ℝ} {r₂ δ : ℝ} (hδ : 0 < δ)
    (hc : ContinuousOn aHat0 (Icc (r₂ - δ) r₂))
    (hneg : ∀ r ∈ Icc (r₂ - δ) r₂, aHat0 r < 0) :
    ∃ c₀ > 0, ∀ χ ∈ Icc 0 δ, c₀ ≤ homogA0 aHat0 r₂ χ := by
  have hcomp : ContinuousOn (homogA0 aHat0 r₂) (Icc 0 δ) := by
    have hsub : ContinuousOn (fun χ ↦ r₂ - χ) (Icc 0 δ) := continuousOn_const.sub continuousOn_id
    have hmaps : MapsTo (fun χ ↦ r₂ - χ) (Icc 0 δ) (Icc (r₂ - δ) r₂) := fun χ hχ ↦
      ⟨by linarith [hχ.2], by linarith [hχ.1]⟩
    exact ((hc.comp hsub hmaps).inv₀ fun χ hχ ↦ (hneg (r₂ - χ) (hmaps hχ)).ne).neg
  obtain ⟨χ₀, hχ₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hδ.le) hcomp
  refine ⟨homogA0 aHat0 r₂ χ₀, ?_, fun χ hχ ↦ hmin hχ⟩
  rw [homogA0_def]
  exact neg_pos.mpr (inv_neg''.mpr (hneg (r₂ - χ₀) ⟨by linarith [hχ₀.2], by linarith [hχ₀.1]⟩))

/-- Quantitative positivity of the linearized fields `W̃ = U + a₀ - a₁ t` and
`Z̃ = V + a₀ + a₁ t` on `[0, δ₁]²` from `a₀ ≥ c₀ > 0`, `|a₁| ≤ A₁`, and the quadratic `3 M t²`
bounds on `(U, V)`. -/
theorem pos_linearized_of_quad_bound {a₀ a₁ : ℝ → ℝ} {U V : ℝ × ℝ → ℝ}
    {δ₁ c₀ A₁ M : ℝ} (hM : 0 ≤ M) (hA₁ : 0 ≤ A₁)
    (ha₀ : ∀ χ ∈ Icc 0 δ₁, c₀ ≤ a₀ χ) (ha₁ : ∀ χ ∈ Icc 0 δ₁, |a₁ χ| ≤ A₁)
    (hUV : ∀ p ∈ Icc 0 δ₁ ×ˢ Icc 0 δ₁,
      |U p| ≤ 3 * M * p.1 ^ 2 ∧ |V p| ≤ 3 * M * p.1 ^ 2)
    (hsmall : 3 * M * δ₁ ^ 2 + A₁ * δ₁ < c₀) :
    ∀ p ∈ Icc 0 δ₁ ×ˢ Icc 0 δ₁,
      0 < U p + a₀ p.2 - a₁ p.2 * p.1 ∧ 0 < V p + a₀ p.2 + a₁ p.2 * p.1 := by
  intro p hp
  have ht_sq : p.1 ^ 2 ≤ δ₁ ^ 2 := sq_le_sq' (by linarith [hp.1.1, hp.1.2]) hp.1.2
  have hU_bd : |U p| ≤ 3 * M * δ₁ ^ 2 :=
    (hUV p hp).1.trans (mul_le_mul_of_nonneg_left ht_sq (by linarith))
  have hV_bd : |V p| ≤ 3 * M * δ₁ ^ 2 :=
    (hUV p hp).2.trans (mul_le_mul_of_nonneg_left ht_sq (by linarith))
  have ha1_t : |a₁ p.2 * p.1| ≤ A₁ * δ₁ := by
    rw [abs_mul, abs_of_nonneg hp.1.1]
    exact mul_le_mul (ha₁ p.2 hp.2) hp.1.2 hp.1.1 hA₁
  have hU_ge := (abs_le.mp hU_bd).1
  have hV_ge := (abs_le.mp hV_bd).1
  have ha1_ge := (abs_le.mp ha1_t).1
  have ha1_le := (abs_le.mp ha1_t).2
  have ha0_ge := ha₀ p.2 hp.2
  exact ⟨by linarith, by linarith⟩

/-- Existence of a reduced side length `δ₁ ∈ (0, δ]` on which `W̃ = U + a₀ - a₁ t > 0` and
`Z̃ = V + a₀ + a₁ t > 0` whenever `a₀ ≥ c₀ > 0`, `a₁` is continuous on `[0, δ]`, and `(U, V)`
satisfy the quadratic `3 M t²` bounds on `[0, δ]²`. -/
theorem exists_delta_pos_linearized {a₀ a₁ : ℝ → ℝ} {U V : ℝ × ℝ → ℝ}
    {δ c₀ M : ℝ} (hδ : 0 < δ) (hc₀ : 0 < c₀) (hM : 0 ≤ M)
    (ha₀ : ∀ χ ∈ Icc 0 δ, c₀ ≤ a₀ χ) (ha₁_c : ContinuousOn a₁ (Icc 0 δ))
    (hUV : ∀ p ∈ Icc 0 δ ×ˢ Icc 0 δ,
      |U p| ≤ 3 * M * p.1 ^ 2 ∧ |V p| ≤ 3 * M * p.1 ^ 2) :
    ∃ δ₁ ∈ Ioc 0 δ, ∀ p ∈ Icc 0 δ₁ ×ˢ Icc 0 δ₁,
      0 < U p + a₀ p.2 - a₁ p.2 * p.1 ∧ 0 < V p + a₀ p.2 + a₁ p.2 * p.1 := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn ha₁_c
  set A₁ := max B 0
  have hA₁ : 0 ≤ A₁ := le_max_right B 0
  have ha₁_bd : ∀ χ ∈ Icc 0 δ, |a₁ χ| ≤ A₁ := fun χ hχ ↦
    ((by simpa [Real.norm_eq_abs] using hB χ hχ) : |a₁ χ| ≤ B).trans (le_max_left B 0)
  set δ₁ := min δ (min 1 (c₀ / (2 * (3 * M + A₁ + 1))))
  have hden : 0 < 2 * (3 * M + A₁ + 1) := by linarith
  have hδ₁_pos : 0 < δ₁ := lt_min hδ (lt_min one_pos (div_pos hc₀ hden))
  have hδ₁_le : δ₁ ≤ δ := min_le_left _ _
  have hδ₁_one : δ₁ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₁_c : δ₁ ≤ c₀ / (2 * (3 * M + A₁ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hsub : Icc 0 δ₁ ⊆ Icc 0 δ := Icc_subset_Icc_right hδ₁_le
  have hsmall : 3 * M * δ₁ ^ 2 + A₁ * δ₁ < c₀ := by
    have hsq : δ₁ ^ 2 ≤ δ₁ := by nlinarith
    have h1 : 3 * M * δ₁ ^ 2 + A₁ * δ₁ ≤ (3 * M + A₁) * δ₁ := by nlinarith
    have h2 : (3 * M + A₁ + 1) * δ₁ ≤ c₀ / 2 := by
      have hm := mul_le_mul_of_nonneg_left hδ₁_c (by linarith : 0 ≤ 3 * M + A₁ + 1)
      have heq : (3 * M + A₁ + 1) * (c₀ / (2 * (3 * M + A₁ + 1))) = c₀ / 2 := by
        field_simp [show 3 * M + A₁ + 1 ≠ 0 by linarith]
      linarith
    linarith
  exact ⟨δ₁, ⟨hδ₁_pos, hδ₁_le⟩, pos_linearized_of_quad_bound hM hA₁
    (fun χ hχ ↦ ha₀ χ (hsub hχ)) (fun χ hχ ↦ ha₁_bd χ (hsub hχ))
    (fun p hp ↦ hUV p ⟨hsub hp.1, hsub hp.2⟩) hsmall⟩

end Papers.arxiv_2306_13974
