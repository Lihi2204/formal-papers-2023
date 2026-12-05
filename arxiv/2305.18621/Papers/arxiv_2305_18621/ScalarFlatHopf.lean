/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yekun Yang, Xiao Zhang, "Geodesics on
   metrics of Eguchi-Hanson type", arXiv:2305.18621 (v1), https://arxiv.org/abs/2305.18621v1, DOI:
   https://doi.org/10.1140/epjc/s10052-023-11762-x. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_18621/README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.EllipticIntegralReduction
public import Papers.arxiv_2305_18621.Christoffel

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Scalar-Flat Hopf Fiber Geodesic Reductions (Subsection 3.3)

This module formalizes Subsection 3.3 of `arXiv:2305.18621v1` for scalar-flat metrics of
Eguchi-Hanson type with constant polar and azimuthal angles `(θ, φ)` and varying radial and Hopf
fiber coordinates `(r, ψ)`:

1. **Reduced geodesic ODEs** (`\ref{eq01}`, `\ref{eq02}`):
   `scalarFlat_geodesicODE_const_theta_phi` characterizes `IsGeodesicCurveOn` in terms of `C²`
   regularity of `(r, ψ)` and the coupled second-order system for `r''` and `ψ''`.
2. **Turning radius `r₊`** (`\ref{lemma_r+}`): `scalarFlatTurningRadius` together with
   `scalarFlatTurningRadius_ge` (`r₊ ≥ r₀`) and
   `scalarFlatTurningRadius_eq_iff` (`r₊ = r₀ ↔ ψ₀ = 0`).
3. **General nonvanishing Hopf momentum** (`\ref{thm3-3-1}`):
   `scalarFlat_geodesic_const_theta_phi` integrates the radial and Hopf coordinates for `ψ₀ ≠ 0`
   in terms of `legendreE`, `legendreF`, and `legendrePi` starting from `r₊ > r₀`.
4. **Geodesics passing through `r₀`** (`\ref{thm3-3-2}`):
   `scalarFlat_geodesic_const_theta_phi_through_r0` proves that approaching `r → r₀` with finite
   `(r')² / f` forces vanishing Hopf angular momentum (`ψ = ψ₁` constant) and recovers the
   radial formula in terms of `legendreE` and `legendreF`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2305_18621.scalarFlat_geodesicODE_const_theta_phi`: reduced geodesic ODE system
  for constant `(θ, φ)`.
* `Papers.arxiv_2305_18621.scalarFlatTurningRadius`: turning radius `r₊`, with
  `scalarFlatTurningRadius_def`, `scalarFlatTurningRadius_sq`, `scalarFlatTurningRadius_ge`, and
  `scalarFlatTurningRadius_eq_iff`.
* `Papers.arxiv_2305_18621.scalarFlat_geodesic_const_theta_phi`: closed-form solution for
  constant `(θ, φ)` geodesics with `ψ₀ ≠ 0`.
* `Papers.arxiv_2305_18621.scalarFlat_geodesic_const_theta_phi_through_r0`: closed-form
  solution for constant `(θ, φ)` geodesics passing through `r₀`.

## Source correspondence

* Subsection 3.3 of `arXiv:2305.18621v1`: `\ref{eq01}`, `\ref{eq02}`, Lemma 3.1 (`\ref{lemma_r+}`),
  Theorem 3.3.1 (`\ref{thm3-3-1}`), and Theorem 3.3.2 (`\ref{thm3-3-2}`).

## Formalization Notes

* In equation `\ref{a1}` (`arXiv:2305.18621v1`, line 405), the printed conserved Hopf angular
  momentum formula `dψ/dt = ε ψ₀ / (r² f)` includes an extraneous `ε` sign when `ε = -1` under
  the boundary condition `r² f dψ/dt → ψ₀` (without `ε`, `dψ/dt = ψ₀ / (r² f)`, while the
  resulting closed-form `t(r)` and `ψ(r)` formulas of `\ref{thm3-3-1}` remain exact).
-/

public section

noncomputable section

open Filter Function Manifold Real Set TauCeti TauCeti.Real TopologicalSpace
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2305_18621

/-! ### Internal Calculus and Potential Helpers -/

private lemma contDiffOn_coord_proj {c : ℝ → CoordSpace} {s : Set ℝ}
    (hc : ContDiffOn ℝ 2 c s) (i : Fin 4) :
    ContDiffOn ℝ 2 (fun t ↦ c t i) s := by
  change ContDiffOn ℝ 2 (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) i ∘ c) s
  exact (EuclideanSpace.proj i).contDiff.comp_contDiffOn hc

private lemma contDiffOn_coordCurveOf_of_components {f : ℝ → ℝ}
    {hf : ContDiffOn ℝ ∞ f (Ioi 0)} {γ : ℝ → EguchiHansonSpace f hf} {s : Set ℝ}
    (h0 : ContDiffOn ℝ 2 (fun t ↦ coordCurveOf γ t 0) s)
    (h1 : ContDiffOn ℝ 2 (fun t ↦ coordCurveOf γ t 1) s)
    (h2 : ContDiffOn ℝ 2 (fun t ↦ coordCurveOf γ t 2) s)
    (h3 : ContDiffOn ℝ 2 (fun t ↦ coordCurveOf γ t 3) s) :
    ContDiffOn ℝ 2 (coordCurveOf γ) s := by
  have hsum : coordCurveOf γ = fun t ↦
      coordCurveOf γ t 0 • coordBasis 0 + coordCurveOf γ t 1 • coordBasis 1 +
        coordCurveOf γ t 2 • coordBasis 2 + coordCurveOf γ t 3 • coordBasis 3 := by
    funext t
    ext i
    fin_cases i <;> simp [coordBasis_apply]
  rw [hsum]
  exact (((h0.smul contDiffOn_const).add (h1.smul contDiffOn_const)).add
    (h2.smul contDiffOn_const)).add (h3.smul contDiffOn_const)

private lemma deriv_eq_zero_of_eq_const_Ioo {u : ℝ → ℝ} {a b c₀ t : ℝ}
    (hu : ∀ τ ∈ Ioo a b, u τ = c₀) (ht : t ∈ Ioo a b) :
    deriv u t = 0 := by
  have hev : u =ᶠ[𝓝 t] fun _ ↦ c₀ :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun τ hτ ↦ hu τ hτ
  rw [hev.deriv_eq, deriv_const]

private lemma deriv_deriv_eq_zero_of_eq_const_Ioo {u : ℝ → ℝ} {a b c₀ t : ℝ}
    (hu : ∀ τ ∈ Ioo a b, u τ = c₀) (ht : t ∈ Ioo a b) :
    deriv (deriv u) t = 0 :=
  deriv_eq_zero_of_eq_const_Ioo (fun _ hτ ↦ deriv_eq_zero_of_eq_const_Ioo hu hτ) ht

private lemma eq_const_of_hasDerivAt_zero_Ioo {g : ℝ → ℝ} {a b : ℝ}
    (hg : ∀ t ∈ Ioo a b, HasDerivAt g 0 t) {t t' : ℝ}
    (ht : t ∈ Ioo a b) (ht' : t' ∈ Ioo a b) :
    g t = g t' :=
  isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun τ hτ ↦ (hg τ hτ).differentiableAt.differentiableWithinAt)
    (fun τ hτ ↦ (hg τ hτ).deriv) ht ht'

private lemma differentiableAt_of_contDiffOn_two_Ioo {u : ℝ → ℝ} {a b t : ℝ}
    (hu : ContDiffOn ℝ 2 u (Ioo a b)) (ht : t ∈ Ioo a b) :
    DifferentiableAt ℝ u t :=
  (hu.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by norm_num)

private lemma differentiableAt_deriv_of_contDiffOn_two_Ioo {u : ℝ → ℝ} {a b t : ℝ}
    (hu : ContDiffOn ℝ 2 u (Ioo a b)) (ht : t ∈ Ioo a b) :
    DifferentiableAt ℝ (deriv u) t :=
  ((hu.deriv_of_isOpen isOpen_Ioo (m := 1) le_rfl).contDiffAt
    (isOpen_Ioo.mem_nhds ht)).differentiableAt one_ne_zero

private lemma nhdsWithin_Ioo_neBot {a b t₁ : ℝ} (hab : a < b) (ht₁ : t₁ ∈ Icc a b) :
    (𝓝[Ioo a b] t₁).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hab.ne]
  exact ht₁

private lemma scalarFlatRadius_lt_of_pos_of_potential_pos {n : ℕ} (hn : 2 ≤ n) {B r : ℝ}
    (hB : 0 < B) (hr : 0 < r) (hf : 0 < scalarFlatPotential n B r) :
    scalarFlatRadius n B < r := by
  rw [scalarFlatPotential_eq_factorized hn hB.le hr.ne'] at hf
  have hden : 0 < r ^ 4 := pow_pos hr 4
  have hfac2 : 0 < r ^ 2 + √(((n : ℝ) - 1) * B) := by positivity
  have hnum : 0 < (r ^ 2 - scalarFlatRadius n B ^ 2) * (r ^ 2 + √(((n : ℝ) - 1) * B)) :=
    (div_pos_iff_of_pos_right hden).mp hf
  have hsq : scalarFlatRadius n B ^ 2 < r ^ 2 :=
    sub_pos.mp (pos_of_mul_pos_left hnum hfac2.le)
  have hr0 := scalarFlatRadius_pos hn hB
  nlinarith

private lemma sqrt_mul_pred_eq_mul_scalarFlatRadius_sq {n : ℕ} (hn : 2 ≤ n) {B : ℝ}
    (hB : 0 ≤ B) :
    √(((n : ℝ) - 1) * B) = ((n : ℝ) - 1) * scalarFlatRadius n B ^ 2 := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  rw [scalarFlatRadius_sq hn hB]
  have heq : ((n : ℝ) - 1) * B = ((n : ℝ) - 1) ^ 2 * (B / ((n : ℝ) - 1)) := by
    field_simp [hn1.ne']
  rw [heq, sqrt_mul (sq_nonneg _), sqrt_sq hn1.le]

private lemma scalarFlat_quartic_eq_expanded {n : ℕ} (hn : 2 ≤ n) {B : ℝ} (hB : 0 ≤ B)
    (r : ℝ) :
    (r ^ 2 - scalarFlatRadius n B ^ 2) *
        (r ^ 2 + ((n : ℝ) - 1) * scalarFlatRadius n B ^ 2) =
      r ^ 4 + ((n : ℝ) - 2) * scalarFlatRadius n B ^ 2 * r ^ 2 - B := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have hB_eq : ((n : ℝ) - 1) * scalarFlatRadius n B ^ 4 = B := by
    rw [scalarFlatRadius_pow_four hn hB]
    field_simp [hn1.ne']
  calc
    (r ^ 2 - scalarFlatRadius n B ^ 2) *
        (r ^ 2 + ((n : ℝ) - 1) * scalarFlatRadius n B ^ 2)
      = r ^ 4 + ((n : ℝ) - 2) * scalarFlatRadius n B ^ 2 * r ^ 2 -
          ((n : ℝ) - 1) * scalarFlatRadius n B ^ 4 := by ring
    _ = r ^ 4 + ((n : ℝ) - 2) * scalarFlatRadius n B ^ 2 * r ^ 2 - B := by rw [hB_eq]

private lemma hopf_const_of_ode {n : ℕ} {B a b : ℝ} {r ψ : ℝ → ℝ}
    (hr_c2 : ContDiffOn ℝ 2 r (Ioo a b)) (hψ_c2 : ContDiffOn ℝ 2 ψ (Ioo a b))
    (hr_pos : ∀ t ∈ Ioo a b, 0 < r t)
    (hf_pos : ∀ t ∈ Ioo a b, 0 < scalarFlatPotential n B (r t))
    (heq_psi : ∀ t ∈ Ioo a b,
      deriv (deriv ψ) t +
        ((2 * r t * scalarFlatPotential n B (r t) +
            r t ^ 2 * deriv (scalarFlatPotential n B) (r t)) /
          (r t ^ 2 * scalarFlatPotential n B (r t))) *
          deriv r t * deriv ψ t = 0)
    {t t' : ℝ} (ht : t ∈ Ioo a b) (ht' : t' ∈ Ioo a b) :
    r t ^ 2 * scalarFlatPotential n B (r t) * deriv ψ t =
      r t' ^ 2 * scalarFlatPotential n B (r t') * deriv ψ t' := by
  let f := scalarFlatPotential n B
  refine eq_const_of_hasDerivAt_zero_Ioo
    (g := fun s ↦ r s ^ 2 * scalarFlatPotential n B (r s) * deriv ψ s)
    (fun τ hτ ↦ ?_) ht ht'
  have hrp := hr_pos τ hτ
  have hfp := hf_pos τ hτ
  have hdr_at := (differentiableAt_of_contDiffOn_two_Ioo hr_c2 hτ).hasDerivAt
  have hddψ_at := (differentiableAt_deriv_of_contDiffOn_two_Ioo hψ_c2 hτ).hasDerivAt
  have hdf_at : HasDerivAt f (deriv f (r τ)) (r τ) :=
    (hasDerivAt_scalarFlatPotential n B hrp.ne').congr_deriv
      (deriv_scalarFlatPotential n B hrp.ne').symm
  have hr2_at : HasDerivAt (fun s ↦ r s ^ 2) (2 * r τ * deriv r τ) τ :=
    (hdr_at.fun_pow 2).congr_deriv (by ring)
  have hr2f_at : HasDerivAt (fun s ↦ r s ^ 2 * f (r s))
      ((2 * r τ * f (r τ) + r τ ^ 2 * deriv f (r τ)) * deriv r τ) τ :=
    (hr2_at.mul (hdf_at.comp τ hdr_at)).congr_deriv (by dsimp only [Function.comp_def]; ring)
  refine (hr2f_at.mul hddψ_at).congr_deriv ?_
  have h3 := heq_psi τ hτ
  have hr_ne : r τ ≠ 0 := hrp.ne'
  have hf_ne : f (r τ) ≠ 0 := hfp.ne'
  have hmul := congrArg (r τ ^ 2 * f (r τ) * ·) h3
  field_simp [hr_ne, hf_ne] at hmul
  nlinarith

private lemma energy_const_of_ode {n : ℕ} {B a b C : ℝ} {r ψ : ℝ → ℝ}
    (hr_c2 : ContDiffOn ℝ 2 r (Ioo a b))
    (hr_pos : ∀ t ∈ Ioo a b, 0 < r t)
    (hf_pos : ∀ t ∈ Ioo a b, 0 < scalarFlatPotential n B (r t))
    (hψ_first : ∀ t ∈ Ioo a b, r t ^ 2 * scalarFlatPotential n B (r t) * deriv ψ t = C)
    (heq_r : ∀ t ∈ Ioo a b,
      deriv (deriv r) t -
        (deriv (scalarFlatPotential n B) (r t) / (2 * scalarFlatPotential n B (r t))) *
          deriv r t ^ 2 -
        (scalarFlatPotential n B (r t) *
            (2 * r t * scalarFlatPotential n B (r t) +
              r t ^ 2 * deriv (scalarFlatPotential n B) (r t)) / 8) *
          deriv ψ t ^ 2 = 0)
    {t t' : ℝ} (ht : t ∈ Ioo a b) (ht' : t' ∈ Ioo a b) :
    deriv r t ^ 2 / scalarFlatPotential n B (r t) +
        C ^ 2 / (4 * r t ^ 2 * scalarFlatPotential n B (r t)) =
      deriv r t' ^ 2 / scalarFlatPotential n B (r t') +
        C ^ 2 / (4 * r t' ^ 2 * scalarFlatPotential n B (r t')) := by
  let f := scalarFlatPotential n B
  refine eq_const_of_hasDerivAt_zero_Ioo
    (g := fun s ↦ deriv r s ^ 2 / scalarFlatPotential n B (r s) +
      C ^ 2 / (4 * r s ^ 2 * scalarFlatPotential n B (r s)))
    (fun τ hτ ↦ ?_) ht ht'
  have hrp := hr_pos τ hτ
  have hfp := hf_pos τ hτ
  have hdr_at := (differentiableAt_of_contDiffOn_two_Ioo hr_c2 hτ).hasDerivAt
  have hddr_at := (differentiableAt_deriv_of_contDiffOn_two_Ioo hr_c2 hτ).hasDerivAt
  have hdf_at : HasDerivAt f (deriv f (r τ)) (r τ) :=
    (hasDerivAt_scalarFlatPotential n B hrp.ne').congr_deriv
      (deriv_scalarFlatPotential n B hrp.ne').symm
  have hdf_comp : HasDerivAt (fun s ↦ f (r s)) (deriv f (r τ) * deriv r τ) τ :=
    hdf_at.comp τ hdr_at
  have hnum1 : HasDerivAt (fun s ↦ deriv r s ^ 2) (2 * deriv r τ * deriv (deriv r) τ) τ :=
    (hddr_at.fun_pow 2).congr_deriv (by ring)
  have hterm1 := hnum1.div hdf_comp hfp.ne'
  have hr2_at : HasDerivAt (fun s ↦ r s ^ 2) (2 * r τ * deriv r τ) τ :=
    (hdr_at.fun_pow 2).congr_deriv (by ring)
  have hden2 : HasDerivAt (fun s ↦ 4 * r s ^ 2 * f (r s))
      (4 * (2 * r τ * f (r τ) + r τ ^ 2 * deriv f (r τ)) * deriv r τ) τ := by
    refine ((hr2_at.const_mul 4).mul hdf_comp).congr_deriv ?_
    ring
  have hden2_ne : 4 * r τ ^ 2 * f (r τ) ≠ 0 := by positivity
  have hterm2 := (hasDerivAt_const τ (C ^ 2)).div hden2 hden2_ne
  refine (hterm1.add hterm2).congr_deriv ?_
  have hr_ne : r τ ≠ 0 := hrp.ne'
  have hf_ne : f (r τ) ≠ 0 := hfp.ne'
  have hdψ_eq : deriv ψ τ = C / (r τ ^ 2 * f (r τ)) := by
    rw [eq_div_iff (by positivity)]
    linarith [hψ_first τ hτ]
  have hr_ode := heq_r τ hτ
  rw [hdψ_eq] at hr_ode
  have hddr_eq : deriv (deriv r) τ =
      (deriv f (r τ) / (2 * f (r τ))) * deriv r τ ^ 2 +
        (f (r τ) * (2 * r τ * f (r τ) + r τ ^ 2 * deriv f (r τ)) / 8) *
          (C / (r τ ^ 2 * f (r τ))) ^ 2 := by
    linarith
  rw [hddr_eq]
  field_simp [hr_ne, hf_ne]
  ring

/-! ### Subsection 3.3: Reduced Geodesic Equations for Constant `θ` and `φ` -/

/-- For a curve `γ : ℝ → scalarFlatSpace n B` on `(a, b)` with constant polar angle `θ(t) = θ₁`
and constant azimuthal angle `φ(t) = φ₁`, `γ` is a geodesic on `(a, b)` if and only if `r` and `ψ`
are `C²` on `(a, b)` and satisfy the reduced second-order system:
`r'' - (f'(r) / (2 f(r))) (r')² - (f(r) (2 r f(r) + r² f'(r)) / 8) (ψ')² = 0` and
`ψ'' + ((2 r f(r) + r² f'(r)) / (r² f(r))) r' ψ' = 0`. -/
theorem scalarFlat_geodesicODE_const_theta_phi (n : ℕ) (B : ℝ) {a b θ₁ φ₁ : ℝ}
    {γ : ℝ → scalarFlatSpace n B}
    (hθ : ∀ t ∈ Ioo a b, coordCurveOf γ t 1 = θ₁)
    (hφ : ∀ t ∈ Ioo a b, coordCurveOf γ t 2 = φ₁) :
    TauCeti.Manifold.IsGeodesicCurveOn coordModel γ (Ioo a b) ↔
      ContDiffOn ℝ 2 (fun t ↦ coordCurveOf γ t 0) (Ioo a b) ∧
      ContDiffOn ℝ 2 (fun t ↦ coordCurveOf γ t 3) (Ioo a b) ∧
      (∀ t ∈ Ioo a b,
        let r := fun τ ↦ coordCurveOf γ τ 0
        let ψ := fun τ ↦ coordCurveOf γ τ 3
        let f := scalarFlatPotential n B
        deriv (deriv r) t - (deriv f (r t) / (2 * f (r t))) * deriv r t ^ 2 -
          (f (r t) * (2 * r t * f (r t) + r t ^ 2 * deriv f (r t)) / 8) *
            deriv ψ t ^ 2 = 0) ∧
      (∀ t ∈ Ioo a b,
        let r := fun τ ↦ coordCurveOf γ τ 0
        let ψ := fun τ ↦ coordCurveOf γ τ 3
        let f := scalarFlatPotential n B
        deriv (deriv ψ) t +
          ((2 * r t * f (r t) + r t ^ 2 * deriv f (r t)) / (r t ^ 2 * f (r t))) *
            deriv r t * deriv ψ t = 0) := by
  rw [isGeodesicCurveOn_eguchiHansonSpace_iff (contDiffOn_scalarFlatPotential n B) isOpen_Ioo]
  have hdθ (t : ℝ) (ht : t ∈ Ioo a b) : deriv (fun τ ↦ coordCurveOf γ τ 1) t = 0 :=
    deriv_eq_zero_of_eq_const_Ioo hθ ht
  have hddθ (t : ℝ) (ht : t ∈ Ioo a b) : deriv (deriv fun τ ↦ coordCurveOf γ τ 1) t = 0 :=
    deriv_deriv_eq_zero_of_eq_const_Ioo hθ ht
  have hdφ (t : ℝ) (ht : t ∈ Ioo a b) : deriv (fun τ ↦ coordCurveOf γ τ 2) t = 0 :=
    deriv_eq_zero_of_eq_const_Ioo hφ ht
  have hddφ (t : ℝ) (ht : t ∈ Ioo a b) : deriv (deriv fun τ ↦ coordCurveOf γ τ 2) t = 0 :=
    deriv_deriv_eq_zero_of_eq_const_Ioo hφ ht
  constructor
  · rintro ⟨hc, hode⟩
    refine ⟨contDiffOn_coord_proj hc 0, contDiffOn_coord_proj hc 3, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have h0 := hode.eq_r t ht
      dsimp only at h0 ⊢
      rw [hdθ t ht, hdφ t ht] at h0
      linarith
    · have h3 := hode.eq_psi t ht
      dsimp only at h3 ⊢
      rw [hdθ t ht, hdφ t ht] at h3
      linarith
  · rintro ⟨hr_c2, hψ_c2, heq_r, heq_psi⟩
    have hθ_c2 : ContDiffOn ℝ 2 (fun t ↦ coordCurveOf γ t 1) (Ioo a b) :=
      contDiffOn_const.congr fun t ht ↦ hθ t ht
    have hφ_c2 : ContDiffOn ℝ 2 (fun t ↦ coordCurveOf γ t 2) (Ioo a b) :=
      contDiffOn_const.congr fun t ht ↦ hφ t ht
    refine ⟨contDiffOn_coordCurveOf_of_components hr_c2 hθ_c2 hφ_c2 hψ_c2,
      fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have h0 := heq_r t ht
      dsimp only at h0 ⊢
      rw [hdθ t ht, hdφ t ht]
      linarith
    · rw [hddθ t ht, hdθ t ht, hdφ t ht]
      ring
    · rw [hddφ t ht, hdθ t ht, hdφ t ht]
      ring
    · have h3 := heq_psi t ht
      dsimp only at h3 ⊢
      rw [hdθ t ht, hdφ t ht]
      linarith

/-! ### Turning Radius `r₊` and Lemma 3.1 -/

/-- Turning radius `r₊` for scalar-flat Eguchi-Hanson-type geodesics with constant `θ` and `φ`. -/
def scalarFlatTurningRadius (n : ℕ) (B r₁ ψ₀ : ℝ) : ℝ :=
  (1 / (2 * √2)) *
    √(4 * (2 - (n : ℝ)) * scalarFlatRadius n B ^ 2 + ψ₀ ^ 2 / r₁ ^ 2 +
      √((4 * (2 - (n : ℝ)) * scalarFlatRadius n B ^ 2 + ψ₀ ^ 2 / r₁ ^ 2) ^ 2 + 64 * B))

/-- Unfolding lemma for `scalarFlatTurningRadius`. -/
theorem scalarFlatTurningRadius_def (n : ℕ) (B r₁ ψ₀ : ℝ) :
    scalarFlatTurningRadius n B r₁ ψ₀ =
      (1 / (2 * √2)) *
        √(4 * (2 - (n : ℝ)) * scalarFlatRadius n B ^ 2 + ψ₀ ^ 2 / r₁ ^ 2 +
          √((4 * (2 - (n : ℝ)) * scalarFlatRadius n B ^ 2 + ψ₀ ^ 2 / r₁ ^ 2) ^ 2 + 64 * B)) :=
  (rfl)

/-- Squared turning radius `r₊²` expressed in cleared-denominator form for `B ≥ 0` and `r₁ ≠ 0`. -/
theorem scalarFlatTurningRadius_sq (n : ℕ) {B r₁ : ℝ} (hB : 0 ≤ B) (hr₁ : r₁ ≠ 0) (ψ₀ : ℝ) :
    scalarFlatTurningRadius n B r₁ ψ₀ ^ 2 =
      (4 * (2 - (n : ℝ)) * scalarFlatRadius n B ^ 2 * r₁ ^ 2 + ψ₀ ^ 2 +
        √((4 * (2 - (n : ℝ)) * scalarFlatRadius n B ^ 2 * r₁ ^ 2 + ψ₀ ^ 2) ^ 2 +
          64 * B * r₁ ^ 4)) / (8 * r₁ ^ 2) := by
  let Y := 4 * (2 - (n : ℝ)) * scalarFlatRadius n B ^ 2 + ψ₀ ^ 2 / r₁ ^ 2
  let X := 4 * (2 - (n : ℝ)) * scalarFlatRadius n B ^ 2 * r₁ ^ 2 + ψ₀ ^ 2
  have hY_sq : Y ^ 2 ≤ Y ^ 2 + 64 * B := by linarith
  have hinner_nn : 0 ≤ Y + √(Y ^ 2 + 64 * B) := by
    have h1 : -Y ≤ |Y| := neg_le_abs Y
    have h2 : |Y| = √(Y ^ 2) := (sqrt_sq_eq_abs Y).symm
    have h3 : √(Y ^ 2) ≤ √(Y ^ 2 + 64 * B) := sqrt_le_sqrt hY_sq
    linarith
  have hr1_sq : (0 : ℝ) < r₁ ^ 2 := sq_pos_of_ne_zero hr₁
  have hX_eq : X = Y * r₁ ^ 2 := by
    dsimp only [X, Y]
    field_simp [hr₁]
  have hrad_eq : X ^ 2 + 64 * B * r₁ ^ 4 = (r₁ ^ 2) ^ 2 * (Y ^ 2 + 64 * B) := by
    rw [hX_eq]
    ring
  have hS_eq : √(X ^ 2 + 64 * B * r₁ ^ 4) = r₁ ^ 2 * √(Y ^ 2 + 64 * B) := by
    rw [hrad_eq, sqrt_mul (sq_nonneg (r₁ ^ 2)), sqrt_sq hr1_sq.le]
  rw [scalarFlatTurningRadius_def]
  change ((1 / (2 * √2)) * √(Y + √(Y ^ 2 + 64 * B))) ^ 2 =
    (X + √(X ^ 2 + 64 * B * r₁ ^ 4)) / (8 * r₁ ^ 2)
  rw [mul_pow, div_pow, one_pow, mul_pow, sq_sqrt hinner_nn, sq_sqrt (by norm_num),
    hS_eq, hX_eq]
  field_simp [hr₁]
  ring

private lemma scalarFlatTurningRadius_discriminant_id {n : ℕ} (hn : 2 ≤ n) {B : ℝ}
    (hB : 0 ≤ B) (r₁ ψ₀ : ℝ) :
    let r₀ := scalarFlatRadius n B
    let Y := 4 * (2 - (n : ℝ)) * r₀ ^ 2 + ψ₀ ^ 2 / r₁ ^ 2
    Y ^ 2 + 64 * B = (8 * r₀ ^ 2 - Y) ^ 2 + 16 * r₀ ^ 2 * (ψ₀ ^ 2 / r₁ ^ 2) := by
  intro r₀ Y
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have hB_eq : B = ((n : ℝ) - 1) * r₀ ^ 4 := by
    dsimp only [r₀]
    rw [scalarFlatRadius_pow_four hn hB]
    field_simp [hn1.ne']
  rw [hB_eq]
  dsimp only [Y]
  ring

/-- Turning-radius lower bound: `r₊ ≥ r₀` for all `n ≥ 2`, `B > 0`, `r₁ ≠ 0`, and `ψ₀ : ℝ`. -/
theorem scalarFlatTurningRadius_ge {n : ℕ} (hn : 2 ≤ n) {B r₁ : ℝ} (hB : 0 < B)
    (hr₁ : r₁ ≠ 0) (ψ₀ : ℝ) :
    scalarFlatRadius n B ≤ scalarFlatTurningRadius n B r₁ ψ₀ := by
  let r₀ := scalarFlatRadius n B
  let Y := 4 * (2 - (n : ℝ)) * r₀ ^ 2 + ψ₀ ^ 2 / r₁ ^ 2
  have hid := scalarFlatTurningRadius_discriminant_id hn hB.le r₁ ψ₀
  dsimp only at hid
  have hsq_le : (8 * r₀ ^ 2 - Y) ^ 2 ≤ Y ^ 2 + 64 * B := by
    have hnn : 0 ≤ 16 * r₀ ^ 2 * (ψ₀ ^ 2 / r₁ ^ 2) := by positivity
    linarith
  have hle_sqrt : 8 * r₀ ^ 2 - Y ≤ √(Y ^ 2 + 64 * B) := by
    have h1 : 8 * r₀ ^ 2 - Y ≤ |8 * r₀ ^ 2 - Y| := le_abs_self _
    have h2 : |8 * r₀ ^ 2 - Y| = √((8 * r₀ ^ 2 - Y) ^ 2) := (sqrt_sq_eq_abs _).symm
    exact h1.trans (h2 ▸ sqrt_le_sqrt hsq_le)
  have h8_le : 8 * r₀ ^ 2 ≤ Y + √(Y ^ 2 + 64 * B) := by linarith
  have hr₀_pos : 0 < r₀ := scalarFlatRadius_pos hn hB
  have hrp_nn : 0 ≤ scalarFlatTurningRadius n B r₁ ψ₀ := by
    rw [scalarFlatTurningRadius_def]; positivity
  have hrp_sq : scalarFlatTurningRadius n B r₁ ψ₀ ^ 2 = (Y + √(Y ^ 2 + 64 * B)) / 8 := by
    rw [scalarFlatTurningRadius_sq n hB.le hr₁ ψ₀]
    have hX : 4 * (2 - (n : ℝ)) * r₀ ^ 2 * r₁ ^ 2 + ψ₀ ^ 2 = Y * r₁ ^ 2 := by
      dsimp only [Y]; field_simp [hr₁]
    have hrad : (Y * r₁ ^ 2) ^ 2 + 64 * B * r₁ ^ 4 = (r₁ ^ 2) ^ 2 * (Y ^ 2 + 64 * B) := by ring
    change (4 * (2 - (n : ℝ)) * r₀ ^ 2 * r₁ ^ 2 + ψ₀ ^ 2 +
        √((4 * (2 - (n : ℝ)) * r₀ ^ 2 * r₁ ^ 2 + ψ₀ ^ 2) ^ 2 + 64 * B * r₁ ^ 4)) /
      (8 * r₁ ^ 2) = _
    rw [hX, hrad, sqrt_mul (sq_nonneg (r₁ ^ 2)), sqrt_sq (sq_nonneg r₁)]
    field_simp [hr₁]
  have hr_sq_le : r₀ ^ 2 ≤ scalarFlatTurningRadius n B r₁ ψ₀ ^ 2 := by
    rw [hrp_sq]
    linarith
  nlinarith

/-- Turning-radius equality characterization: `r₊ = r₀` if and only if `ψ₀ = 0`. -/
theorem scalarFlatTurningRadius_eq_iff {n : ℕ} (hn : 2 ≤ n) {B r₁ : ℝ} (hB : 0 < B)
    (hr₁ : r₁ ≠ 0) (ψ₀ : ℝ) :
    scalarFlatTurningRadius n B r₁ ψ₀ = scalarFlatRadius n B ↔ ψ₀ = 0 := by
  let r₀ := scalarFlatRadius n B
  let Y := 4 * (2 - (n : ℝ)) * r₀ ^ 2 + ψ₀ ^ 2 / r₁ ^ 2
  have hid := scalarFlatTurningRadius_discriminant_id hn hB.le r₁ ψ₀
  dsimp only at hid
  have hr₀_pos : 0 < r₀ := scalarFlatRadius_pos hn hB
  have hrp_nn : 0 ≤ scalarFlatTurningRadius n B r₁ ψ₀ := by
    rw [scalarFlatTurningRadius_def]; positivity
  have hrp_sq : scalarFlatTurningRadius n B r₁ ψ₀ ^ 2 = (Y + √(Y ^ 2 + 64 * B)) / 8 := by
    rw [scalarFlatTurningRadius_sq n hB.le hr₁ ψ₀]
    have hX : 4 * (2 - (n : ℝ)) * r₀ ^ 2 * r₁ ^ 2 + ψ₀ ^ 2 = Y * r₁ ^ 2 := by
      dsimp only [Y]; field_simp [hr₁]
    have hrad : (Y * r₁ ^ 2) ^ 2 + 64 * B * r₁ ^ 4 = (r₁ ^ 2) ^ 2 * (Y ^ 2 + 64 * B) := by ring
    change (4 * (2 - (n : ℝ)) * r₀ ^ 2 * r₁ ^ 2 + ψ₀ ^ 2 +
        √((4 * (2 - (n : ℝ)) * r₀ ^ 2 * r₁ ^ 2 + ψ₀ ^ 2) ^ 2 + 64 * B * r₁ ^ 4)) /
      (8 * r₁ ^ 2) = _
    rw [hX, hrad, sqrt_mul (sq_nonneg (r₁ ^ 2)), sqrt_sq (sq_nonneg r₁)]
    field_simp [hr₁]
  constructor
  · intro heq
    have hsq_eq : (Y + √(Y ^ 2 + 64 * B)) / 8 = r₀ ^ 2 := by
      rw [← hrp_sq, heq]
    have hsqrt_eq : √(Y ^ 2 + 64 * B) = 8 * r₀ ^ 2 - Y := by linarith
    have hsq_both : Y ^ 2 + 64 * B = (8 * r₀ ^ 2 - Y) ^ 2 := by
      have hnn : 0 ≤ Y ^ 2 + 64 * B := by positivity
      calc
        Y ^ 2 + 64 * B = √(Y ^ 2 + 64 * B) ^ 2 := (sq_sqrt hnn).symm
        _ = (8 * r₀ ^ 2 - Y) ^ 2 := by rw [hsqrt_eq]
    have hzero : 16 * r₀ ^ 2 * (ψ₀ ^ 2 / r₁ ^ 2) = 0 := by linarith
    have hψsq : ψ₀ ^ 2 / r₁ ^ 2 = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (by positivity)
    exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hψsq).resolve_right (pow_ne_zero 2 hr₁))
  · rintro rfl
    have hY_eq : Y = 4 * (2 - (n : ℝ)) * r₀ ^ 2 := by
      dsimp only [Y]; simp
    have hdiff : 8 * r₀ ^ 2 - Y = 4 * (n : ℝ) * r₀ ^ 2 := by
      rw [hY_eq]; ring
    have hdiff_nn : 0 ≤ 8 * r₀ ^ 2 - Y := by
      rw [hdiff]; positivity
    have hsq_eq : Y ^ 2 + 64 * B = (8 * r₀ ^ 2 - Y) ^ 2 := by
      rw [hid]; ring
    have hrp_sq' : scalarFlatTurningRadius n B r₁ 0 ^ 2 = r₀ ^ 2 := by
      rw [hrp_sq, hsq_eq, sqrt_sq hdiff_nn]
      ring
    nlinarith

/-! ### Theorem 3.3.1: Constant `(θ, φ)` Geodesics with Nonzero `ψ₀` -/

private lemma scalarFlatHopf_prim2_eval {n : ℕ} {B r₁ ψ₀ ε rt : ℝ}
    (hr₁ : 0 < r₁) (hB : 0 < B) (hε : ε = 1 ∨ ε = -1) (hrt : 0 < rt) :
    let r₀ := scalarFlatRadius n B
    let r_plus := scalarFlatTurningRadius n B r₁ ψ₀
    let X := 4 * (2 - (n : ℝ)) * r₀ ^ 2 * r₁ ^ 2 + ψ₀ ^ 2
    let S := √(X ^ 2 + 64 * B * r₁ ^ 4)
    let S4 := (X ^ 2 + 64 * B * r₁ ^ 4) ^ ((1 : ℝ) / 4)
    let u₀ := (X + S) / (8 * r₁ ^ 2)
    let u₁ := (X - S) / (8 * r₁ ^ 2)
    let α := arcsin √(1 - (X + S) / (8 * r₁ ^ 2 * rt ^ 2))
    let k := √((1 / 2 : ℝ) * (1 - X / S))
    (ε / (2 * r₁)) * ellipticCubicPrim2 u₀ 0 u₁ k (rt ^ 2) =
      √(rt ^ 4 - (ψ₀ ^ 2 / (4 * r₁ ^ 2) + (2 - (n : ℝ)) * r₀ ^ 2) * rt ^ 2 - B) /
          (ε * r₁ * rt) -
        S4 / (2 * ε * r₁ ^ 2) * TauCeti.Real.legendreE α k +
        (2 * ε * r_plus ^ 2 / S4) * TauCeti.Real.legendreF α k := by
  intro r₀ r_plus X S S4 u₀ u₁ α k
  have hD_pos : 0 < X ^ 2 + 64 * B * r₁ ^ 4 := by positivity
  have hS_pos : 0 < S := sqrt_pos.mpr hD_pos
  have hS4_pos : 0 < S4 := rpow_pos_of_pos hD_pos _
  have hsqrtS_eq : √S = S4 := by
    dsimp only [S, S4]
    rw [sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_mul hD_pos.le]
    norm_num
  have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hr_plus_sq : r_plus ^ 2 = u₀ := scalarFlatTurningRadius_sq n hB.le hr₁.ne' ψ₀
  have hamp_eq : ellipticAmplitude (rt ^ 2) u₀ 0 = α := by
    rw [ellipticAmplitude_def, sub_zero]
    dsimp only [α, u₀]
    congr 2
    field_simp [hr₁.ne', hrt.ne']
  have hroots_sum : u₀ + u₁ = ψ₀ ^ 2 / (4 * r₁ ^ 2) + (2 - (n : ℝ)) * r₀ ^ 2 := by
    dsimp only [u₀, u₁, X]
    field_simp [hr₁.ne']
    ring
  have hroots_prod : u₀ * u₁ = -B := by
    have hS_sq : S ^ 2 = X ^ 2 + 64 * B * r₁ ^ 4 := sq_sqrt hD_pos.le
    dsimp only [u₀, u₁]
    calc
      (X + S) / (8 * r₁ ^ 2) * ((X - S) / (8 * r₁ ^ 2))
        = (X ^ 2 - S ^ 2) / (64 * r₁ ^ 4) := by ring
      _ = (X ^ 2 - (X ^ 2 + 64 * B * r₁ ^ 4)) / (64 * r₁ ^ 4) := by rw [hS_sq]
      _ = -B := by field_simp [hr₁.ne']; ring
  have hrad_num : (rt ^ 2 - u₀) * (rt ^ 2 - u₁) =
      rt ^ 4 - (ψ₀ ^ 2 / (4 * r₁ ^ 2) + (2 - (n : ℝ)) * r₀ ^ 2) * rt ^ 2 - B := by
    calc
      (rt ^ 2 - u₀) * (rt ^ 2 - u₁) = rt ^ 4 - (u₀ + u₁) * rt ^ 2 + u₀ * u₁ := by ring
      _ = rt ^ 4 - (ψ₀ ^ 2 / (4 * r₁ ^ 2) + (2 - (n : ℝ)) * r₀ ^ 2) * rt ^ 2 - B := by
          rw [hroots_sum, hroots_prod]; ring
  have hrad_den : √(rt ^ 2 - 0) = rt := by rw [sub_zero, sqrt_sq hrt.le]
  have hsqrt_diff : √(u₀ - u₁) = S4 / (2 * r₁) := by
    have hu_diff : u₀ - u₁ = S / (4 * r₁ ^ 2) := by dsimp only [u₀, u₁]; ring
    rw [hu_diff, sqrt_div hS_pos.le, hsqrtS_eq,
      show (4 * r₁ ^ 2 : ℝ) = (2 * r₁) ^ 2 by ring, sqrt_sq (by positivity)]
  rw [ellipticCubicPrim2_def, hamp_eq, hrad_num, hrad_den, hsqrt_diff, ← hr_plus_sq]
  field_simp [hε_ne, hr₁.ne', hrt.ne', hS4_pos.ne']
  rw [show ε ^ 2 = 1 from hε_sq]
  ring

private lemma scalarFlatHopf_primSqBilinear_eval {n : ℕ} (hn : 2 ≤ n) {B r₁ ψ₀ ε rt : ℝ}
    (hr₁ : 0 < r₁) (hB : 0 < B) (hψ₀ : ψ₀ ≠ 0) (hrt : 0 < rt) :
    let r₀ := scalarFlatRadius n B
    let r_plus := scalarFlatTurningRadius n B r₁ ψ₀
    let X := 4 * (2 - (n : ℝ)) * r₀ ^ 2 * r₁ ^ 2 + ψ₀ ^ 2
    let S := √(X ^ 2 + 64 * B * r₁ ^ 4)
    let S4 := (X ^ 2 + 64 * B * r₁ ^ 4) ^ ((1 : ℝ) / 4)
    let u₀ := (X + S) / (8 * r₁ ^ 2)
    let u₁ := (X - S) / (8 * r₁ ^ 2)
    let a₄ := r₀ ^ 2
    let a₅ := -√(((n : ℝ) - 1) * B)
    let α := arcsin √(1 - (X + S) / (8 * r₁ ^ 2 * rt ^ 2))
    let k := √((1 / 2 : ℝ) * (1 - X / S))
    let h₁ := -8 * r₀ ^ 2 * r₁ ^ 2 / (ψ₀ ^ 2 - 4 * (n : ℝ) * r₀ ^ 2 * r₁ ^ 2 + S)
    let h₂ := 8 * √(((n : ℝ) - 1) * B) * r₁ ^ 2 /
      (ψ₀ ^ 2 + 4 * (n : ℝ) * r₀ ^ 2 * r₁ ^ 2 + S)
    (ε * ψ₀ / (2 * r₁)) * ellipticCubicPrimSqBilinear u₀ 0 u₁ a₄ a₅ k (rt ^ 2) =
      2 * ε * ψ₀ * r_plus ^ 2 * TauCeti.Real.legendrePi α k h₁ /
          ((n : ℝ) * (r_plus ^ 2 - r₀ ^ 2) * S4) +
        2 * ε * ((n : ℝ) - 1) * ψ₀ * r_plus ^ 2 * TauCeti.Real.legendrePi α k h₂ /
          ((n : ℝ) * (r_plus ^ 2 + √(((n : ℝ) - 1) * B)) * S4) := by
  intro r₀ r_plus X S S4 u₀ u₁ a₄ a₅ α k h₁ h₂
  have hr₀_pos : 0 < r₀ := scalarFlatRadius_pos hn hB
  have hr_plus_gt : r₀ < r_plus := lt_of_le_of_ne
    (scalarFlatTurningRadius_ge hn hB hr₁.ne' ψ₀)
    (Ne.symm (mt (scalarFlatTurningRadius_eq_iff hn hB hr₁.ne' ψ₀).mp hψ₀))
  have hD_pos : 0 < X ^ 2 + 64 * B * r₁ ^ 4 := by positivity
  have hS_pos : 0 < S := sqrt_pos.mpr hD_pos
  have hS4_pos : 0 < S4 := rpow_pos_of_pos hD_pos _
  have hsqrtS_eq : √S = S4 := by
    dsimp only [S, S4]
    rw [sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_mul hD_pos.le]
    norm_num
  have hr_plus_sq : r_plus ^ 2 = u₀ := scalarFlatTurningRadius_sq n hB.le hr₁.ne' ψ₀
  have hsqrt_diff : √(u₀ - u₁) = S4 / (2 * r₁) := by
    have hu_diff : u₀ - u₁ = S / (4 * r₁ ^ 2) := by dsimp only [u₀, u₁]; ring
    rw [hu_diff, sqrt_div hS_pos.le, hsqrtS_eq,
      show (4 * r₁ ^ 2 : ℝ) = (2 * r₁) ^ 2 by ring, sqrt_sq (by positivity)]
  have ha₄₅_eq : a₄ - a₅ = (n : ℝ) * r₀ ^ 2 := by
    dsimp only [a₄, a₅, r₀]
    rw [sub_neg_eq_add, sqrt_mul_pred_eq_mul_scalarFlatRadius_sq hn hB.le]
    ring
  have hh₁_eq : (0 - a₄) / (u₀ - a₄) = h₁ := by
    dsimp only [a₄, u₀, X, h₁]
    field_simp [hr₁.ne']
    ring
  have hn_pos : (0 : ℝ) < n := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have hh₂_eq : (0 - a₅) / (u₀ - a₅) = h₂ := by
    have hden1 : u₀ - a₅ ≠ 0 := by
      have ha₅_neg : a₅ < 0 := neg_lt_zero.mpr (sqrt_pos.mpr (mul_pos hn1_pos hB))
      have hu₀_pos : 0 < u₀ := by
        rw [← hr_plus_sq]; exact sq_pos_of_pos (hr₀_pos.trans hr_plus_gt)
      linarith
    have hden2 : ψ₀ ^ 2 + 4 * (n : ℝ) * r₀ ^ 2 * r₁ ^ 2 + S ≠ 0 := by positivity
    rw [div_eq_div_iff hden1 hden2]
    dsimp only [a₅, u₀, X]
    rw [sqrt_mul_pred_eq_mul_scalarFlatRadius_sq hn hB.le]
    dsimp only [r₀]
    field_simp [hr₁.ne']
    ring
  have hdiff_r_pos : 0 < r_plus ^ 2 - r₀ ^ 2 := by
    rw [sub_pos]
    exact sq_lt_sq.mpr (by
      rw [abs_of_pos hr₀_pos, abs_of_pos (hr₀_pos.trans hr_plus_gt)]; exact hr_plus_gt)
  have hsum_r_pos : 0 < r_plus ^ 2 + √(((n : ℝ) - 1) * B) := by positivity
  have hamp_eq : ellipticAmplitude (rt ^ 2) u₀ 0 = α := by
    rw [ellipticAmplitude_def, sub_zero]
    dsimp only [α, u₀]
    congr 2
    field_simp [hr₁.ne', hrt.ne']
  have ha₅_sq : a₅ ^ 2 = ((n : ℝ) - 1) ^ 2 * r₀ ^ 4 := by
    dsimp only [a₅]
    rw [neg_sq, sqrt_mul_pred_eq_mul_scalarFlatRadius_sq hn hB.le]
    ring
  have hzero_a₅ : 0 - a₅ = ((n : ℝ) - 1) * r₀ ^ 2 := by
    dsimp only [a₅, r₀]
    rw [sub_neg_eq_add, sqrt_mul_pred_eq_mul_scalarFlatRadius_sq hn hB.le]
    ring
  have hu₀_a₄ : u₀ - a₄ = r_plus ^ 2 - r₀ ^ 2 := by dsimp only [a₄]; rw [hr_plus_sq]
  have hu₀_a₅ : u₀ - a₅ = r_plus ^ 2 + √(((n : ℝ) - 1) * B) := by
    dsimp only [a₅]; rw [sub_neg_eq_add, hr_plus_sq]
  rw [ellipticCubicPrimSqBilinear_def, hamp_eq, hh₁_eq, hh₂_eq, hsqrt_diff, ha₄₅_eq,
    hu₀_a₄, hu₀_a₅, hzero_a₅, ha₅_sq, ← hr_plus_sq]
  change (ε * ψ₀ / (2 * r₁)) *
      (2 * 0 ^ 2 / ((0 - r₀ ^ 2) * (((n : ℝ) - 1) * r₀ ^ 2) * (S4 / (2 * r₁))) *
          legendreF α k -
        2 * (r₀ ^ 2) ^ 2 * (r_plus ^ 2 - 0) /
            (((n : ℝ) * r₀ ^ 2) * (r_plus ^ 2 - r₀ ^ 2) * (0 - r₀ ^ 2) * (S4 / (2 * r₁))) *
          legendrePi α k h₁ +
        2 * (((n : ℝ) - 1) ^ 2 * r₀ ^ 4) * (r_plus ^ 2 - 0) /
            (((n : ℝ) * r₀ ^ 2) * (r_plus ^ 2 + √(((n : ℝ) - 1) * B)) *
              (((n : ℝ) - 1) * r₀ ^ 2) * (S4 / (2 * r₁))) *
          legendrePi α k h₂) = _
  field_simp [hr₁.ne', hr₀_pos.ne', hS4_pos.ne', hn_pos.ne', hn1_pos.ne',
    hdiff_r_pos.ne', hsum_r_pos.ne']
  ring

/-- Closed-form trajectory solution for scalar-flat Eguchi-Hanson-type geodesics on `(a, b)` with
constant polar angle `θ(t) = θ₁`, constant azimuthal angle `φ(t) = φ₁`, nonzero conserved Hopf
momentum `ψ₀ ≠ 0`, `r₁ > 0`, radial monotonicity sign `ε ∈ {1, -1}`, and boundary limits as
`τ → t₁` along `(a, b)` where `r → r₊ > r₀`. Every point on the geodesic satisfies `r(t) > r₊`,
and `t(r)` and `ψ(r)` are given explicitly in terms of `legendreE`, `legendreF`, and
`legendrePi`. -/
theorem scalarFlat_geodesic_const_theta_phi {n : ℕ} (hn : 2 ≤ n) {B : ℝ} (hB : 0 < B)
    {r₁ ψ₀ ε a b t₁ θ₁ φ₁ ψ₁ : ℝ}
    (hr₁ : 0 < r₁) (hψ₀ : ψ₀ ≠ 0)
    (hε : ε = 1 ∨ ε = -1) (hab : a < b) (ht₁ : t₁ ∈ Icc a b)
    {γ : ℝ → scalarFlatSpace n B}
    (hγ : TauCeti.Manifold.IsGeodesicCurveOn coordModel γ (Ioo a b))
    (hθ : ∀ t ∈ Ioo a b, coordCurveOf γ t 1 = θ₁)
    (hφ : ∀ t ∈ Ioo a b, coordCurveOf γ t 2 = φ₁)
    (hε_dr : ∀ t ∈ Ioo a b, 0 < ε * deriv (fun τ ↦ coordCurveOf γ τ 0) t)
    (hr_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 0) (𝓝[Ioo a b] t₁)
      (𝓝 (scalarFlatTurningRadius n B r₁ ψ₀)))
    (hψ_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 3) (𝓝[Ioo a b] t₁) (𝓝 ψ₁))
    (hdψ_lim : Tendsto
      (fun τ ↦ coordCurveOf γ τ 0 ^ 2 * scalarFlatPotential n B (coordCurveOf γ τ 0) *
        deriv (fun s ↦ coordCurveOf γ s 3) τ)
      (𝓝[Ioo a b] t₁) (𝓝 ψ₀))
    (hdr_lim : Tendsto
      (fun τ ↦ deriv (fun s ↦ coordCurveOf γ s 0) τ ^ 2 /
          scalarFlatPotential n B (coordCurveOf γ τ 0) +
        ψ₀ ^ 2 /
          (4 * coordCurveOf γ τ 0 ^ 2 * scalarFlatPotential n B (coordCurveOf γ τ 0)))
      (𝓝[Ioo a b] t₁) (𝓝 (r₁ ^ 2))) :
    ∀ t ∈ Ioo a b,
      let r₀ := scalarFlatRadius n B
      let r_plus := scalarFlatTurningRadius n B r₁ ψ₀
      let rt := coordCurveOf γ t 0
      let X := 4 * (2 - (n : ℝ)) * r₀ ^ 2 * r₁ ^ 2 + ψ₀ ^ 2
      let S := √(X ^ 2 + 64 * B * r₁ ^ 4)
      let S4 := (X ^ 2 + 64 * B * r₁ ^ 4) ^ ((1 : ℝ) / 4)
      let α := arcsin √(1 - (X + S) / (8 * r₁ ^ 2 * rt ^ 2))
      let k := √((1 / 2 : ℝ) * (1 - X / S))
      let h₁ := -8 * r₀ ^ 2 * r₁ ^ 2 / (ψ₀ ^ 2 - 4 * (n : ℝ) * r₀ ^ 2 * r₁ ^ 2 + S)
      let h₂ := 8 * √(((n : ℝ) - 1) * B) * r₁ ^ 2 /
        (ψ₀ ^ 2 + 4 * (n : ℝ) * r₀ ^ 2 * r₁ ^ 2 + S)
      r_plus < rt ∧
        t = t₁ +
          √(rt ^ 4 - (ψ₀ ^ 2 / (4 * r₁ ^ 2) + (2 - (n : ℝ)) * r₀ ^ 2) * rt ^ 2 - B) /
            (ε * r₁ * rt) -
          S4 / (2 * ε * r₁ ^ 2) * TauCeti.Real.legendreE α k +
          (2 * ε * r_plus ^ 2 / S4) * TauCeti.Real.legendreF α k ∧
        coordCurveOf γ t 3 = ψ₁ +
          2 * ε * ψ₀ * r_plus ^ 2 * TauCeti.Real.legendrePi α k h₁ /
            ((n : ℝ) * (r_plus ^ 2 - r₀ ^ 2) * S4) +
          2 * ε * ((n : ℝ) - 1) * ψ₀ * r_plus ^ 2 * TauCeti.Real.legendrePi α k h₂ /
            ((n : ℝ) * (r_plus ^ 2 + √(((n : ℝ) - 1) * B)) * S4) := by
  have : (𝓝[Ioo a b] t₁).NeBot := nhdsWithin_Ioo_neBot hab ht₁
  let r₀ := scalarFlatRadius n B
  let r_plus := scalarFlatTurningRadius n B r₁ ψ₀
  let r : ℝ → ℝ := fun τ ↦ coordCurveOf γ τ 0
  let ψ : ℝ → ℝ := fun τ ↦ coordCurveOf γ τ 3
  let f : ℝ → ℝ := scalarFlatPotential n B
  have hr₀_pos : 0 < r₀ := scalarFlatRadius_pos hn hB
  have hr_plus_gt : r₀ < r_plus := lt_of_le_of_ne
    (scalarFlatTurningRadius_ge hn hB hr₁.ne' ψ₀)
    (Ne.symm (mt (scalarFlatTurningRadius_eq_iff hn hB hr₁.ne' ψ₀).mp hψ₀))
  have hr_plus_pos : 0 < r_plus := hr₀_pos.trans hr_plus_gt
  have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨hr_c2, hψ_c2, heq_r, heq_psi⟩ :=
    (scalarFlat_geodesicODE_const_theta_phi n B hθ hφ).mp hγ
  have hdom (τ : ℝ) (hτ : τ ∈ Ioo a b) : 0 < r τ ∧ 0 < f (r τ) ∧ r₀ < r τ := by
    rcases (mem_eguchiHansonDomain_iff (contDiffOn_scalarFlatPotential n B).continuousOn).mp
      (γ τ).ofWithMetric.2 with ⟨hrp, _, _, hfp⟩
    have hrp' : 0 < r τ := by simpa only [r, coordCurveOf_apply] using hrp
    have hfp' : 0 < f (r τ) := by simpa only [r, f, coordCurveOf_apply] using hfp
    exact ⟨hrp', hfp', scalarFlatRadius_lt_of_pos_of_potential_pos hn hB hrp' hfp'⟩
  -- Step 1: First integral `r(τ)² * f(r(τ)) * ψ'(τ) = ψ₀`.
  have hψ_first : ∀ τ ∈ Ioo a b, r τ ^ 2 * f (r τ) * deriv ψ τ = ψ₀ := by
    intro τ hτ
    have hconst : ∀ s ∈ Ioo a b,
        r s ^ 2 * f (r s) * deriv ψ s = r τ ^ 2 * f (r τ) * deriv ψ τ := fun s hs ↦
      hopf_const_of_ode hr_c2 hψ_c2 (fun u hu ↦ (hdom u hu).1) (fun u hu ↦ (hdom u hu).2.1)
        heq_psi hs hτ
    have hlim_const : Tendsto (fun s ↦ r s ^ 2 * f (r s) * deriv ψ s) (𝓝[Ioo a b] t₁)
        (𝓝 (r τ ^ 2 * f (r τ) * deriv ψ τ)) :=
      tendsto_const_nhds.congr'
        (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦ (hconst s hs).symm))
    exact tendsto_nhds_unique hlim_const hdψ_lim
  -- Step 2: Energy first integral `(r')² / f + ψ₀² / (4 r² f) = r₁²`.
  have hE_eq : ∀ τ ∈ Ioo a b,
      deriv r τ ^ 2 / f (r τ) + ψ₀ ^ 2 / (4 * r τ ^ 2 * f (r τ)) = r₁ ^ 2 := by
    intro τ hτ
    have hconst : ∀ s ∈ Ioo a b,
        deriv r s ^ 2 / f (r s) + ψ₀ ^ 2 / (4 * r s ^ 2 * f (r s)) =
          deriv r τ ^ 2 / f (r τ) + ψ₀ ^ 2 / (4 * r τ ^ 2 * f (r τ)) := fun s hs ↦
      energy_const_of_ode hr_c2 (fun u hu ↦ (hdom u hu).1) (fun u hu ↦ (hdom u hu).2.1)
        hψ_first heq_r hs hτ
    have hlim_const :
        Tendsto (fun s ↦ deriv r s ^ 2 / f (r s) + ψ₀ ^ 2 / (4 * r s ^ 2 * f (r s)))
          (𝓝[Ioo a b] t₁)
          (𝓝 (deriv r τ ^ 2 / f (r τ) + ψ₀ ^ 2 / (4 * r τ ^ 2 * f (r τ)))) :=
      tendsto_const_nhds.congr'
        (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦ (hconst s hs).symm))
    exact tendsto_nhds_unique hlim_const hdr_lim
  -- Step 3: Cubic root parameters `u₀ > 0 > u₁`, poles `a₄ > a₅`, and `r(t) > r₊`.
  let X : ℝ := 4 * (2 - (n : ℝ)) * r₀ ^ 2 * r₁ ^ 2 + ψ₀ ^ 2
  let D : ℝ := X ^ 2 + 64 * B * r₁ ^ 4
  let S : ℝ := √D
  let u₀ : ℝ := (X + S) / (8 * r₁ ^ 2)
  let u₁ : ℝ := (X - S) / (8 * r₁ ^ 2)
  let k : ℝ := √((1 / 2 : ℝ) * (1 - X / S))
  let a₄ : ℝ := r₀ ^ 2
  let a₅ : ℝ := -√(((n : ℝ) - 1) * B)
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hS_pos : 0 < S := sqrt_pos.mpr hD_pos
  have hS_sq : S ^ 2 = D := sq_sqrt hD_pos.le
  have hr_plus_sq : r_plus ^ 2 = u₀ := scalarFlatTurningRadius_sq n hB.le hr₁.ne' ψ₀
  have hX2_lt : X ^ 2 < D := lt_add_of_pos_right (X ^ 2) (by positivity)
  have hX_lt_S : X < S :=
    (le_abs_self X).trans_lt ((sqrt_sq_eq_abs X).symm ▸ sqrt_lt_sqrt (sq_nonneg X) hX2_lt)
  have hnegX_lt_S : -X < S :=
    (neg_le_abs X).trans_lt ((sqrt_sq_eq_abs X).symm ▸ sqrt_lt_sqrt (sq_nonneg X) hX2_lt)
  have hu₀_pos : 0 < u₀ := div_pos (by linarith) (by positivity)
  have hu₁_neg : u₁ < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  have ha₄_lt_u₀ : a₄ < u₀ := by
    rw [← hr_plus_sq]
    exact sq_lt_sq.mpr (by rwa [abs_of_pos hr₀_pos, abs_of_pos hr_plus_pos])
  have ha₅_neg : a₅ < 0 := by
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
      linarith
    dsimp only [a₅]
    exact neg_lt_zero.mpr (sqrt_pos.mpr (mul_pos hn1 hB))
  have ha₅_lt_a₄ : a₅ < a₄ := ha₅_neg.trans (sq_pos_of_pos hr₀_pos)
  have ha₄_ne_zero : a₄ ≠ 0 := (sq_pos_of_pos hr₀_pos).ne'
  have ha₅_ne_zero : a₅ ≠ 0 := ha₅_neg.ne
  have hk_arg_pos : 0 < (1 / 2 : ℝ) * (1 - X / S) := by
    have h1 : X / S < 1 := (div_lt_one hS_pos).mpr hX_lt_S
    linarith
  have hk_arg_lt_one : (1 / 2 : ℝ) * (1 - X / S) < 1 := by
    have h1 : -1 < X / S := (lt_div_iff₀ hS_pos).mpr (by linarith)
    linarith
  have hk_sq_eq : k ^ 2 = (0 - u₁) / (u₀ - u₁) := by
    dsimp only [k, u₀, u₁]
    rw [sq_sqrt hk_arg_pos.le]
    field_simp [hS_pos.ne', hr₁.ne']
    ring
  have hk_lt_one : k ^ 2 < 1 := by
    dsimp only [k]
    rwa [sq_sqrt hk_arg_pos.le]
  have hroots_sum : u₀ + u₁ = ψ₀ ^ 2 / (4 * r₁ ^ 2) + (2 - (n : ℝ)) * r₀ ^ 2 := by
    dsimp only [u₀, u₁, X]
    field_simp [hr₁.ne']
    ring
  have hroots_prod : u₀ * u₁ = -B := by
    dsimp only [u₀, u₁]
    calc
      (X + S) / (8 * r₁ ^ 2) * ((X - S) / (8 * r₁ ^ 2))
        = (X ^ 2 - S ^ 2) / (64 * r₁ ^ 4) := by ring
      _ = (X ^ 2 - D) / (64 * r₁ ^ 4) := by rw [hS_sq]
      _ = -B := by dsimp only [D]; field_simp [hr₁.ne']; ring
  have hquad_roots (z : ℝ) :
      (z - u₀) * (z - u₁) =
        z ^ 2 - (ψ₀ ^ 2 / (4 * r₁ ^ 2) + (2 - (n : ℝ)) * r₀ ^ 2) * z - B := by
    calc
      (z - u₀) * (z - u₁) = z ^ 2 - (u₀ + u₁) * z + u₀ * u₁ := by ring
      _ = z ^ 2 - (ψ₀ ^ 2 / (4 * r₁ ^ 2) + (2 - (n : ℝ)) * r₀ ^ 2) * z - B := by
          rw [hroots_sum, hroots_prod]; ring
  have hcubic_sq (τ : ℝ) (hτ : τ ∈ Ioo a b) :
      (r τ ^ 2 - u₀) * (r τ ^ 2 - 0) * (r τ ^ 2 - u₁) =
        (r τ ^ 3 * (ε * deriv r τ) / r₁) ^ 2 := by
    rcases hdom τ hτ with ⟨hrp, hfp, _⟩
    have hf_fac : (r τ ^ 2 - a₄) * (r τ ^ 2 - a₅) = r τ ^ 4 * f (r τ) := by
      have hf_eq := scalarFlatPotential_eq_factorized hn hB.le hrp.ne' (r := r τ)
      dsimp only [a₄, a₅, r₀, f]
      rw [hf_eq]
      field_simp [hrp.ne']
      ring
    have hr4f : r τ ^ 4 * f (r τ) =
        r τ ^ 4 - (2 - (n : ℝ)) * r₀ ^ 2 * r τ ^ 2 - B := by
      rw [← hf_fac]
      dsimp only [a₄, a₅, r₀]
      rw [sub_neg_eq_add, sqrt_mul_pred_eq_mul_scalarFlatRadius_sq hn hB.le]
      have hsq := scalarFlat_quartic_eq_expanded hn hB.le (r τ)
      linarith
    have hE := hE_eq τ hτ
    have hmul : r τ ^ 4 * f (r τ) * (deriv r τ ^ 2 / f (r τ) +
        ψ₀ ^ 2 / (4 * r τ ^ 2 * f (r τ))) = r τ ^ 4 * f (r τ) * r₁ ^ 2 :=
      congrArg (r τ ^ 4 * f (r τ) * ·) hE
    have hleft : r τ ^ 4 * f (r τ) * (deriv r τ ^ 2 / f (r τ) +
        ψ₀ ^ 2 / (4 * r τ ^ 2 * f (r τ))) =
        r τ ^ 4 * deriv r τ ^ 2 + ψ₀ ^ 2 * r τ ^ 2 / 4 := by
      field_simp [hrp.ne', hfp.ne']
    rw [hleft, hr4f] at hmul
    have hquad_val : (r τ ^ 2 - u₀) * (r τ ^ 2 - u₁) =
        r τ ^ 4 * deriv r τ ^ 2 / r₁ ^ 2 := by
      rw [hquad_roots, eq_div_iff (pow_ne_zero 2 hr₁.ne')]
      calc
        ((r τ ^ 2) ^ 2 - (ψ₀ ^ 2 / (4 * r₁ ^ 2) + (2 - (n : ℝ)) * r₀ ^ 2) * r τ ^ 2 - B) *
            r₁ ^ 2
          = (r τ ^ 4 - (2 - (n : ℝ)) * r₀ ^ 2 * r τ ^ 2 - B) * r₁ ^ 2 -
              ψ₀ ^ 2 * r τ ^ 2 / 4 := by field_simp [hr₁.ne']; ring
        _ = r τ ^ 4 * deriv r τ ^ 2 := by linarith [hmul]
    calc
      (r τ ^ 2 - u₀) * (r τ ^ 2 - 0) * (r τ ^ 2 - u₁)
        = ((r τ ^ 2 - u₀) * (r τ ^ 2 - u₁)) * r τ ^ 2 := by ring
      _ = (r τ ^ 4 * deriv r τ ^ 2 / r₁ ^ 2) * r τ ^ 2 := by rw [hquad_val]
      _ = (r τ ^ 3 * (ε * deriv r τ) / r₁) ^ 2 := by
          have h2 : (ε * deriv r τ) ^ 2 = deriv r τ ^ 2 := by rw [mul_pow, hε_sq, one_mul]
          rw [div_pow, mul_pow, h2]
          ring
  have hr_gt_plus : ∀ τ ∈ Ioo a b, r_plus < r τ := by
    intro τ hτ
    rcases hdom τ hτ with ⟨hrp, _, _⟩
    have hrhs_pos : 0 < (r τ ^ 3 * (ε * deriv r τ) / r₁) ^ 2 :=
      sq_pos_of_pos (div_pos (mul_pos (pow_pos hrp 3) (hε_dr τ hτ)) hr₁)
    have hprod_pos : 0 < (r τ ^ 2 - u₀) * (r τ ^ 2 - 0) * (r τ ^ 2 - u₁) := by
      rwa [hcubic_sq τ hτ]
    have hfac2 : 0 < (r τ ^ 2 - 0) * (r τ ^ 2 - u₁) :=
      mul_pos (by linarith [sq_pos_of_pos hrp]) (by linarith [sq_pos_of_pos hrp])
    have hu₀_lt : u₀ < r τ ^ 2 := by
      have hre : (r τ ^ 2 - u₀) * ((r τ ^ 2 - 0) * (r τ ^ 2 - u₁)) =
          (r τ ^ 2 - u₀) * (r τ ^ 2 - 0) * (r τ ^ 2 - u₁) := by ring
      rw [← hre] at hprod_pos
      exact sub_pos.mp (pos_of_mul_pos_left hprod_pos hfac2.le)
    rw [← hr_plus_sq] at hu₀_lt
    nlinarith [hr_plus_pos, hrp]
  have hcubic_sqrt (τ : ℝ) (hτ : τ ∈ Ioo a b) :
      √((r τ ^ 2 - u₀) * (r τ ^ 2 - 0) * (r τ ^ 2 - u₁)) =
        r τ ^ 3 * (ε * deriv r τ) / r₁ := by
    have hrp := (hdom τ hτ).1
    have hrhs_pos : 0 < r τ ^ 3 * (ε * deriv r τ) / r₁ :=
      div_pos (mul_pos (pow_pos hrp 3) (hε_dr τ hτ)) hr₁
    rw [hcubic_sq τ hτ, sqrt_sq hrhs_pos.le]
  -- Step 4: Differentiate primitives along `u(τ) = r(τ)²`.
  let G : ℝ → ℝ := fun τ ↦
    τ - (ε / (2 * r₁)) * ellipticCubicPrim2 u₀ 0 u₁ k (r τ ^ 2)
  let H : ℝ → ℝ := fun τ ↦
    ψ τ - (ε * ψ₀ / (2 * r₁)) * ellipticCubicPrimSqBilinear u₀ 0 u₁ a₄ a₅ k (r τ ^ 2)
  have hG_deriv : ∀ τ ∈ Ioo a b, HasDerivAt G 0 τ := by
    intro τ hτ
    have hrp := (hdom τ hτ).1
    have hu_gt : u₀ < r τ ^ 2 := by
      rw [← hr_plus_sq]
      exact sq_lt_sq.mpr (by
        rw [abs_of_pos hr_plus_pos, abs_of_pos hrp]; exact hr_gt_plus τ hτ)
    have hdr_at := (differentiableAt_of_contDiffOn_two_Ioo hr_c2 hτ).hasDerivAt
    have hu_at : HasDerivAt (fun s ↦ r s ^ 2) (2 * r τ * deriv r τ) τ :=
      (hdr_at.fun_pow 2).congr_deriv (by ring)
    have hp2 := (hasDerivAt_ellipticCubicPrim2 hu_gt hu₀_pos hu₁_neg hk_sq_eq).comp τ hu_at
    refine ((hasDerivAt_id τ).sub (hp2.const_mul (ε / (2 * r₁)))).congr_deriv ?_
    rw [hcubic_sqrt τ hτ]
    have hdr_ne : deriv r τ ≠ 0 := fun h0 ↦ (hε_dr τ hτ).ne' (by rw [h0, mul_zero])
    field_simp [hdr_ne, hε_ne, hrp.ne', hr₁.ne']
    linarith [hε_sq]
  have hH_deriv : ∀ τ ∈ Ioo a b, HasDerivAt H 0 τ := by
    intro τ hτ
    rcases hdom τ hτ with ⟨hrp, hfp, _⟩
    have hu_gt : u₀ < r τ ^ 2 := by
      rw [← hr_plus_sq]
      exact sq_lt_sq.mpr (by
        rw [abs_of_pos hr_plus_pos, abs_of_pos hrp]; exact hr_gt_plus τ hτ)
    have hdr_at := (differentiableAt_of_contDiffOn_two_Ioo hr_c2 hτ).hasDerivAt
    have hdψ_at := (differentiableAt_of_contDiffOn_two_Ioo hψ_c2 hτ).hasDerivAt
    have hu_at : HasDerivAt (fun s ↦ r s ^ 2) (2 * r τ * deriv r τ) τ :=
      (hdr_at.fun_pow 2).congr_deriv (by ring)
    have hp := (hasDerivAt_ellipticCubicPrimSqBilinear hu_gt hu₀_pos hu₁_neg ha₄_lt_u₀
      ha₅_lt_a₄ ha₄_ne_zero ha₅_ne_zero hk_sq_eq).comp τ hu_at
    refine (hdψ_at.sub (hp.const_mul (ε * ψ₀ / (2 * r₁)))).congr_deriv ?_
    have hf_fac : (r τ ^ 2 - a₄) * (r τ ^ 2 - a₅) = r τ ^ 4 * f (r τ) := by
      have hf_eq := scalarFlatPotential_eq_factorized hn hB.le hrp.ne' (r := r τ)
      dsimp only [a₄, a₅, r₀, f]
      rw [hf_eq]
      field_simp [hrp.ne']
      ring
    have hdψ_eq : deriv ψ τ = ψ₀ * r τ ^ 2 / ((r τ ^ 2 - a₄) * (r τ ^ 2 - a₅)) := by
      rw [hf_fac]
      have h1 := hψ_first τ hτ
      have hr4f_ne : r τ ^ 4 * f (r τ) ≠ 0 := by positivity
      rw [eq_div_iff hr4f_ne]
      calc
        deriv ψ τ * (r τ ^ 4 * f (r τ)) = r τ ^ 2 * (r τ ^ 2 * f (r τ) * deriv ψ τ) := by ring
        _ = r τ ^ 2 * ψ₀ := by rw [h1]
        _ = ψ₀ * r τ ^ 2 := by ring
    rw [hcubic_sqrt τ hτ, hdψ_eq]
    have hdr_ne : deriv r τ ≠ 0 := fun h0 ↦ (hε_dr τ hτ).ne' (by rw [h0, mul_zero])
    have h4ne : r τ ^ 2 - a₄ ≠ 0 := sub_ne_zero.mpr (ha₄_lt_u₀.trans hu_gt).ne'
    have h5ne : r τ ^ 2 - a₅ ≠ 0 := sub_ne_zero.mpr (ha₅_lt_a₄.trans (ha₄_lt_u₀.trans hu_gt)).ne'
    field_simp [hdr_ne, hε_ne, hrp.ne', hr₁.ne', h4ne, h5ne]
    ring
  -- Step 5: Evaluate boundary constants at `t₁`.
  have hr2_lim : Tendsto (fun τ ↦ r τ ^ 2) (𝓝[Ioo a b] t₁) (𝓝 u₀) := by
    rw [← hr_plus_sq]
    exact hr_lim.pow 2
  have hu_tendsto : Tendsto (fun τ ↦ r τ ^ 2) (𝓝[Ioo a b] t₁) (𝓝[Ici u₀] u₀) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr2_lim ?_
    refine eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun τ hτ ↦ ?_)
    rw [mem_Ici, ← hr_plus_sq]
    exact pow_le_pow_left₀ hr_plus_pos.le (hr_gt_plus τ hτ).le 2
  have hp2_lim : Tendsto (fun τ ↦ ellipticCubicPrim2 u₀ 0 u₁ k (r τ ^ 2))
      (𝓝[Ioo a b] t₁) (𝓝 0) := by
    have hcont := (continuousOn_ellipticCubicPrim2 hu₀_pos u₁ hk_lt_one).continuousWithinAt
      Set.self_mem_Ici
    have ht := hcont.tendsto.comp hu_tendsto
    rwa [ellipticCubicPrim2_self] at ht
  have hp_lim : Tendsto (fun τ ↦ ellipticCubicPrimSqBilinear u₀ 0 u₁ a₄ a₅ k (r τ ^ 2))
      (𝓝[Ioo a b] t₁) (𝓝 0) := by
    have hcont := (continuousOn_ellipticCubicPrimSqBilinear hu₀_pos (hu₁_neg.trans hu₀_pos)
      ha₄_lt_u₀ ha₅_lt_a₄ ha₄_ne_zero ha₅_ne_zero hk_lt_one).continuousWithinAt Set.self_mem_Ici
    have ht := hcont.tendsto.comp hu_tendsto
    rwa [ellipticCubicPrimSqBilinear_self] at ht
  intro t ht
  have hG_eq : G t = t₁ := by
    have hconst : ∀ s ∈ Ioo a b, G s = G t := fun s hs ↦
      eq_const_of_hasDerivAt_zero_Ioo hG_deriv hs ht
    have hlim1 : Tendsto G (𝓝[Ioo a b] t₁) (𝓝 t₁) := by
      have hsub := (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioo a b) tendsto_id).sub
        (hp2_lim.const_mul (ε / (2 * r₁)))
      rwa [mul_zero, sub_zero] at hsub
    have hlim2 : Tendsto G (𝓝[Ioo a b] t₁) (𝓝 (G t)) :=
      tendsto_const_nhds.congr'
        (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦ (hconst s hs).symm))
    exact tendsto_nhds_unique hlim2 hlim1
  have hH_eq : H t = ψ₁ := by
    have hconst : ∀ s ∈ Ioo a b, H s = H t := fun s hs ↦
      eq_const_of_hasDerivAt_zero_Ioo hH_deriv hs ht
    have hlim1 : Tendsto H (𝓝[Ioo a b] t₁) (𝓝 ψ₁) := by
      have hsub := hψ_lim.sub (hp_lim.const_mul (ε * ψ₀ / (2 * r₁)))
      rw [mul_zero, sub_zero] at hsub
      exact hsub
    have hlim2 : Tendsto H (𝓝[Ioo a b] t₁) (𝓝 (H t)) :=
      tendsto_const_nhds.congr'
        (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦ (hconst s hs).symm))
    exact tendsto_nhds_unique hlim2 hlim1
  have hrt_gt : r_plus < r t := hr_gt_plus t ht
  have hrt_pos : 0 < r t := hr_plus_pos.trans hrt_gt
  refine ⟨hrt_gt, ?_, ?_⟩
  · have ht_expr : t = t₁ + (ε / (2 * r₁)) * ellipticCubicPrim2 u₀ 0 u₁ k (r t ^ 2) := by
      dsimp only [G] at hG_eq; linarith
    have hval := scalarFlatHopf_prim2_eval hr₁ hB hε hrt_pos (n := n) (ψ₀ := ψ₀)
    refine ht_expr.trans ?_
    rw [hval, ← add_assoc, ← add_sub_assoc]
  · have hψ_expr : ψ t =
        ψ₁ + (ε * ψ₀ / (2 * r₁)) * ellipticCubicPrimSqBilinear u₀ 0 u₁ a₄ a₅ k (r t ^ 2) := by
      dsimp only [H] at hH_eq; linarith
    have hval := scalarFlatHopf_primSqBilinear_eval hn hr₁ hB hψ₀ hrt_pos (ε := ε)
    change ψ t = _
    refine hψ_expr.trans ?_
    rw [hval, ← add_assoc]

/-! ### Constant `(θ, φ)` Geodesics Passing Through `r₀` -/

/-- Scalar-flat Eguchi-Hanson-type geodesics on `(a, b)` with constant polar and azimuthal angles
`(θ, φ)` approaching the removable singularity `r₀` with finite limiting speed `|r'| / √f → r₁ > 0`
necessarily have vanishing Hopf angular momentum (`ψ(t) = ψ₁` constant on `(a, b)`), and their
radial trajectory `t(r)` reduces to the closed-form `legendreE`/`legendreF` expression. -/
theorem scalarFlat_geodesic_const_theta_phi_through_r0 {n : ℕ} (hn : 2 ≤ n)
    {B : ℝ} (hB : 0 < B) {r₁ ε a b t₁ θ₁ φ₁ ψ₁ : ℝ}
    (hr₁ : 0 < r₁) (hε : ε = 1 ∨ ε = -1) (hab : a < b) (ht₁ : t₁ ∈ Icc a b)
    {γ : ℝ → scalarFlatSpace n B}
    (hγ : TauCeti.Manifold.IsGeodesicCurveOn coordModel γ (Ioo a b))
    (hθ : ∀ t ∈ Ioo a b, coordCurveOf γ t 1 = θ₁)
    (hφ : ∀ t ∈ Ioo a b, coordCurveOf γ t 2 = φ₁)
    (hε_dr : ∀ t ∈ Ioo a b, 0 < ε * deriv (fun τ ↦ coordCurveOf γ τ 0) t)
    (hr_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 0) (𝓝[Ioo a b] t₁)
      (𝓝 (scalarFlatRadius n B)))
    (hψ_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 3) (𝓝[Ioo a b] t₁) (𝓝 ψ₁))
    (hdr_lim : Tendsto
      (fun τ ↦ |deriv (fun s ↦ coordCurveOf γ s 0) τ| /
        √(scalarFlatPotential n B (coordCurveOf γ τ 0)))
      (𝓝[Ioo a b] t₁) (𝓝 r₁)) :
    (∀ t ∈ Ioo a b, coordCurveOf γ t 3 = ψ₁) ∧
      ∀ t ∈ Ioo a b,
        let r₀ := scalarFlatRadius n B
        let rt := coordCurveOf γ t 0
        let α := arcsin √(1 - r₀ ^ 2 / rt ^ 2)
        let k := √(1 - 1 / (n : ℝ))
        t = t₁ + (ε / r₁) *
          (√(rt ^ 4 + ((n : ℝ) - 2) * r₀ ^ 2 * rt ^ 2 - B) / rt -
            √(n : ℝ) * r₀ * TauCeti.Real.legendreE α k +
            (r₀ / √(n : ℝ)) * TauCeti.Real.legendreF α k) := by
  have : (𝓝[Ioo a b] t₁).NeBot := nhdsWithin_Ioo_neBot hab ht₁
  let r₀ := scalarFlatRadius n B
  let r : ℝ → ℝ := fun τ ↦ coordCurveOf γ τ 0
  let ψ : ℝ → ℝ := fun τ ↦ coordCurveOf γ τ 3
  let f : ℝ → ℝ := scalarFlatPotential n B
  have hr₀_pos : 0 < r₀ := scalarFlatRadius_pos hn hB
  have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨hr_c2, hψ_c2, heq_r, heq_psi⟩ :=
    (scalarFlat_geodesicODE_const_theta_phi n B hθ hφ).mp hγ
  have hdom (τ : ℝ) (hτ : τ ∈ Ioo a b) : 0 < r τ ∧ 0 < f (r τ) ∧ r₀ < r τ := by
    rcases (mem_eguchiHansonDomain_iff (contDiffOn_scalarFlatPotential n B).continuousOn).mp
      (γ τ).ofWithMetric.2 with ⟨hrp, _, _, hfp⟩
    have hrp' : 0 < r τ := by simpa only [r, coordCurveOf_apply] using hrp
    have hfp' : 0 < f (r τ) := by simpa only [r, f, coordCurveOf_apply] using hfp
    exact ⟨hrp', hfp', scalarFlatRadius_lt_of_pos_of_potential_pos hn hB hrp' hfp'⟩
  -- Step 1: Conserved Hopf angular momentum `C = r² f ψ'` and conserved energy `E₀`.
  have ht₀ : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  let C : ℝ := r ((a + b) / 2) ^ 2 * f (r ((a + b) / 2)) * deriv ψ ((a + b) / 2)
  have hψ_first : ∀ τ ∈ Ioo a b, r τ ^ 2 * f (r τ) * deriv ψ τ = C := fun τ hτ ↦
    hopf_const_of_ode hr_c2 hψ_c2 (fun u hu ↦ (hdom u hu).1) (fun u hu ↦ (hdom u hu).2.1)
      heq_psi hτ ht₀
  let E₀ : ℝ :=
    deriv r ((a + b) / 2) ^ 2 / f (r ((a + b) / 2)) +
      C ^ 2 / (4 * r ((a + b) / 2) ^ 2 * f (r ((a + b) / 2)))
  have hE_eq : ∀ τ ∈ Ioo a b,
      deriv r τ ^ 2 / f (r τ) + C ^ 2 / (4 * r τ ^ 2 * f (r τ)) = E₀ := fun τ hτ ↦
    energy_const_of_ode hr_c2 (fun u hu ↦ (hdom u hu).1) (fun u hu ↦ (hdom u hu).2.1)
      hψ_first heq_r hτ ht₀
  -- Step 2: `r → r₀` with finite `(r')² / f → r₁²` forces `C = 0` and `E₀ = r₁²`.
  have hdr_sq_lim : Tendsto (fun τ ↦ deriv r τ ^ 2 / f (r τ)) (𝓝[Ioo a b] t₁) (𝓝 (r₁ ^ 2)) := by
    have h1 := hdr_lim.pow 2
    refine h1.congr' (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun τ hτ ↦ ?_))
    dsimp only
    rw [div_pow, sq_abs, sq_sqrt (hdom τ hτ).2.1.le]
  have hf_lim : Tendsto (fun τ ↦ f (r τ)) (𝓝[Ioo a b] t₁) (𝓝 0) := by
    have hcont : ContinuousAt f r₀ :=
      (contDiffOn_scalarFlatPotential n B).continuousOn.continuousAt (isOpen_Ioi.mem_nhds hr₀_pos)
    have ht := hcont.tendsto.comp hr_lim
    rwa [show f r₀ = 0 from scalarFlatPotential_self_eq_zero hn hB] at ht
  have hden_lim : Tendsto (fun τ ↦ 4 * r τ ^ 2 * f (r τ)) (𝓝[Ioo a b] t₁) (𝓝 0) := by
    simpa only [mul_zero] using ((hr_lim.pow 2).const_mul 4).mul hf_lim
  have hrem_lim : Tendsto (fun τ ↦ C ^ 2 / (4 * r τ ^ 2 * f (r τ)))
      (𝓝[Ioo a b] t₁) (𝓝 (E₀ - r₁ ^ 2)) := by
    have hsub := (tendsto_const_nhds (x := E₀)).sub hdr_sq_lim
    refine hsub.congr' (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun τ hτ ↦ ?_))
    linarith [hE_eq τ hτ]
  have hC_sq_zero : C ^ 2 = 0 := by
    have hprod := hden_lim.mul hrem_lim
    rw [zero_mul] at hprod
    have hconst : Tendsto (fun τ ↦ (4 * r τ ^ 2 * f (r τ)) * (C ^ 2 / (4 * r τ ^ 2 * f (r τ))))
        (𝓝[Ioo a b] t₁) (𝓝 (C ^ 2)) := by
      refine tendsto_const_nhds.congr'
        (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun τ hτ ↦ ?_))
      field_simp [(hdom τ hτ).1.ne', (hdom τ hτ).2.1.ne']
    exact tendsto_nhds_unique hconst hprod
  have hC_zero : C = 0 := sq_eq_zero_iff.mp hC_sq_zero
  have hdψ_zero : ∀ τ ∈ Ioo a b, deriv ψ τ = 0 := by
    intro τ hτ
    have h1 := hψ_first τ hτ
    rw [hC_zero] at h1
    have hpos : 0 < r τ ^ 2 * f (r τ) :=
      mul_pos (sq_pos_of_pos (hdom τ hτ).1) (hdom τ hτ).2.1
    exact (mul_eq_zero.mp h1).resolve_left hpos.ne'
  have hψ_const : ∀ t ∈ Ioo a b, ψ t = ψ₁ := by
    intro t ht
    have hconst : ∀ s ∈ Ioo a b, ψ s = ψ t := fun s hs ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun τ hτ ↦ (differentiableAt_of_contDiffOn_two_Ioo hψ_c2 hτ).differentiableWithinAt)
        hdψ_zero hs ht
    have hlim_const : Tendsto ψ (𝓝[Ioo a b] t₁) (𝓝 (ψ t)) :=
      tendsto_const_nhds.congr'
        (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦ (hconst s hs).symm))
    exact tendsto_nhds_unique hlim_const hψ_lim
  refine ⟨hψ_const, ?_⟩
  -- Step 3: Integrate the radial equation with `C = 0` via `ellipticCubicPrim2`.
  have hE₀_eq : E₀ = r₁ ^ 2 := by
    have hlim0 : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[Ioo a b] t₁) (𝓝 (E₀ - r₁ ^ 2)) :=
      hrem_lim.congr' (eventuallyEq_nhdsWithin_iff.mpr
        (Eventually.of_forall fun τ _ ↦ by simp [hC_zero]))
    linarith [tendsto_nhds_unique tendsto_const_nhds hlim0]
  have hdr_sq_eq : ∀ τ ∈ Ioo a b, deriv r τ ^ 2 / f (r τ) = r₁ ^ 2 := by
    intro τ hτ
    have h := hE_eq τ hτ
    rw [hC_zero, hE₀_eq] at h
    simpa using h
  let a_u : ℝ := r₀ ^ 2
  let c_u : ℝ := -(((n : ℝ) - 1) * r₀ ^ 2)
  let k : ℝ := √(1 - 1 / (n : ℝ))
  have hn_pos : (0 : ℝ) < n := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have ha_u_pos : 0 < a_u := sq_pos_of_pos hr₀_pos
  have hc_u_neg : c_u < 0 := neg_lt_zero.mpr (mul_pos hn1_pos (sq_pos_of_pos hr₀_pos))
  have hac_eq : a_u - c_u = (n : ℝ) * r₀ ^ 2 := by dsimp only [a_u, c_u]; ring
  have hsac_eq : √(a_u - c_u) = √(n : ℝ) * r₀ := by
    rw [hac_eq, sqrt_mul hn_pos.le, sqrt_sq hr₀_pos.le]
  have hk_arg_nn : 0 ≤ 1 - 1 / (n : ℝ) := by
    have h1 : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hn_pos.le
    linarith
  have hk_sq : k ^ 2 = (0 - c_u) / (a_u - c_u) := by
    dsimp only [k, a_u, c_u]
    rw [sq_sqrt hk_arg_nn]
    field_simp [hn_pos.ne', hr₀_pos.ne']
    ring
  have hk_lt_one : k ^ 2 < 1 := by
    rw [hk_sq, div_lt_one (sub_pos.mpr (hc_u_neg.trans ha_u_pos))]
    linarith
  have hcubic_sqrt : ∀ τ ∈ Ioo a b,
      √((r τ ^ 2 - a_u) * (r τ ^ 2 - 0) * (r τ ^ 2 - c_u)) =
        r τ ^ 3 * (ε * deriv r τ) / r₁ := by
    intro τ hτ
    rcases hdom τ hτ with ⟨hrp, hfp, _⟩
    have hf_fac := scalarFlatPotential_eq_factorized hn hB.le hrp.ne' (r := r τ)
    rw [sqrt_mul_pred_eq_mul_scalarFlatRadius_sq hn hB.le] at hf_fac
    have hac_prod : (r τ ^ 2 - a_u) * (r τ ^ 2 - c_u) = r τ ^ 4 * f (r τ) := by
      dsimp only [a_u, c_u, r₀, f]
      rw [hf_fac]
      field_simp [hrp.ne']
      ring
    have hdr2 : deriv r τ ^ 2 = r₁ ^ 2 * f (r τ) := (div_eq_iff hfp.ne').mp (hdr_sq_eq τ hτ)
    have hprod_eq : (r τ ^ 2 - a_u) * (r τ ^ 2 - 0) * (r τ ^ 2 - c_u) =
        (r τ ^ 3 * (ε * deriv r τ) / r₁) ^ 2 := by
      calc
        (r τ ^ 2 - a_u) * (r τ ^ 2 - 0) * (r τ ^ 2 - c_u)
          = ((r τ ^ 2 - a_u) * (r τ ^ 2 - c_u)) * r τ ^ 2 := by ring
        _ = r τ ^ 4 * f (r τ) * r τ ^ 2 := by rw [hac_prod]
        _ = r τ ^ 6 * (deriv r τ ^ 2 / r₁ ^ 2) := by
            rw [hdr2]; field_simp [hr₁.ne']
        _ = (r τ ^ 3 * (ε * deriv r τ) / r₁) ^ 2 := by
            have h2 : (ε * deriv r τ) ^ 2 = deriv r τ ^ 2 := by rw [mul_pow, hε_sq, one_mul]
            rw [div_pow, mul_pow, h2]
            ring
    have hrhs_pos : 0 < r τ ^ 3 * (ε * deriv r τ) / r₁ :=
      div_pos (mul_pos (pow_pos hrp 3) (hε_dr τ hτ)) hr₁
    rw [hprod_eq, sqrt_sq hrhs_pos.le]
  let G : ℝ → ℝ := fun τ ↦ τ - (ε / (2 * r₁)) * ellipticCubicPrim2 a_u 0 c_u k (r τ ^ 2)
  have hG_deriv : ∀ τ ∈ Ioo a b, HasDerivAt G 0 τ := by
    intro τ hτ
    rcases hdom τ hτ with ⟨hrp, _, hr_gt⟩
    have hu_gt : a_u < r τ ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hr₀_pos, abs_of_pos hrp])
    have hdr_at := (differentiableAt_of_contDiffOn_two_Ioo hr_c2 hτ).hasDerivAt
    have hu_at : HasDerivAt (fun s ↦ r s ^ 2) (2 * r τ * deriv r τ) τ :=
      (hdr_at.fun_pow 2).congr_deriv (by ring)
    have hp2 := (hasDerivAt_ellipticCubicPrim2 hu_gt ha_u_pos hc_u_neg hk_sq).comp τ hu_at
    refine ((hasDerivAt_id τ).sub (hp2.const_mul (ε / (2 * r₁)))).congr_deriv ?_
    rw [hcubic_sqrt τ hτ]
    have hdr_ne : deriv r τ ≠ 0 := fun h0 ↦ (hε_dr τ hτ).ne' (by rw [h0, mul_zero])
    field_simp [hdr_ne, hε_ne, hrp.ne', hr₁.ne']
    linarith [hε_sq]
  have hu_tendsto : Tendsto (fun τ ↦ r τ ^ 2) (𝓝[Ioo a b] t₁) (𝓝[Ici a_u] a_u) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hr_lim.pow 2) ?_
    refine eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun τ hτ ↦ ?_)
    exact mem_Ici.mpr (pow_le_pow_left₀ hr₀_pos.le (hdom τ hτ).2.2.le 2)
  have hp2_lim : Tendsto (fun τ ↦ ellipticCubicPrim2 a_u 0 c_u k (r τ ^ 2))
      (𝓝[Ioo a b] t₁) (𝓝 0) := by
    have hcont := (continuousOn_ellipticCubicPrim2 ha_u_pos c_u hk_lt_one).continuousWithinAt
      Set.self_mem_Ici
    have ht := hcont.tendsto.comp hu_tendsto
    rwa [ellipticCubicPrim2_self] at ht
  intro t ht
  have hG_eq : G t = t₁ := by
    have hconst : ∀ s ∈ Ioo a b, G s = G t := fun s hs ↦
      eq_const_of_hasDerivAt_zero_Ioo hG_deriv hs ht
    have hlim1 : Tendsto G (𝓝[Ioo a b] t₁) (𝓝 t₁) := by
      have hsub := (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioo a b) tendsto_id).sub
        (hp2_lim.const_mul (ε / (2 * r₁)))
      rwa [mul_zero, sub_zero] at hsub
    have hlim2 : Tendsto G (𝓝[Ioo a b] t₁) (𝓝 (G t)) :=
      tendsto_const_nhds.congr'
        (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦ (hconst s hs).symm))
    exact tendsto_nhds_unique hlim2 hlim1
  rcases hdom t ht with ⟨hrt_pos, _, _⟩
  have hamp_eq : ellipticAmplitude (r t ^ 2) a_u 0 = arcsin √(1 - r₀ ^ 2 / r t ^ 2) := by
    rw [ellipticAmplitude_def, sub_zero]
    congr 2
    dsimp only [a_u]
    field_simp [hrt_pos.ne']
  have hrad_num : (r t ^ 2 - a_u) * (r t ^ 2 - c_u) =
      r t ^ 4 + ((n : ℝ) - 2) * r₀ ^ 2 * r t ^ 2 - B := by
    dsimp only [a_u, c_u, r₀]
    rw [sub_neg_eq_add]
    exact scalarFlat_quartic_eq_expanded hn hB.le (r t)
  have hrad_den : √(r t ^ 2 - 0) = r t := by rw [sub_zero, sqrt_sq hrt_pos.le]
  have hsn_ne : √(n : ℝ) ≠ 0 := (sqrt_pos.mpr hn_pos).ne'
  dsimp only
  have ht_expr : t = t₁ + (ε / (2 * r₁)) * ellipticCubicPrim2 a_u 0 c_u k (r t ^ 2) := by
    dsimp only [G] at hG_eq; linarith
  refine ht_expr.trans ?_
  rw [ellipticCubicPrim2_def, hamp_eq, hrad_num, hrad_den, hsac_eq]
  dsimp only [a_u, r₀, r, k]
  field_simp [hr₁.ne', hr₀_pos.ne', hsn_ne, hrt_pos.ne']

end Papers.arxiv_2305_18621
