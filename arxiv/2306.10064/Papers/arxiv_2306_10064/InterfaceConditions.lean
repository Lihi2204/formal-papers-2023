module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripides Georgiades, Michael J. S. Lowe,
   Richard V. Craster, "Computing leaky Lamb waves for waveguides between elastic half-spaces
   using spectral collocation", arXiv:2306.10064 (v2), https://arxiv.org/abs/2306.10064v2, DOI:
   https://doi.org/10.1121/10.0024467. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10064.EquationsOfMotion

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Interface Traction and Displacement Continuity for Sandwiched Waveguides

Algebraic and differential interface continuity operators for normal Cauchy stress, shear Cauchy
stress, tangential displacement, and normal displacement across horizontal waveguide–half-space
interfaces, coupled sandwiched boundary-value problem formulation, exact derivation from planar
Cauchy stress tensors, and potential curl-sign convention equivalence and counterexample from
Section 2 of `arXiv:2306.10064v2` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_10064.normalStressJumpExpr`,
  `Papers.arxiv_2306_10064.shearStressJumpExpr`,
  `Papers.arxiv_2306_10064.tangentialDispJumpExpr`,
  `Papers.arxiv_2306_10064.normalDispJumpExpr`: algebraic interface jump expressions.
- `Papers.arxiv_2306_10064.IsInterfaceContinuity`,
  `Papers.arxiv_2306_10064.IsSandwichedBVP`: continuous interface continuity and full sandwiched
  waveguide boundary-value problem predicates.
- `Papers.arxiv_2306_10064.cauchyStress_and_disp_jumps_eq`,
  `Papers.arxiv_2306_10064.physical_interface_continuity_iff`: exact planar Cauchy stress and
  displacement jump identities and equivalence under `halfSpaceHarmonicDisp`.
- `Papers.arxiv_2306_10064.physical_interface_continuity_curlPlus_iff`,
  `Papers.arxiv_2306_10064.epoxyAluminium_curlPlus_interface_counterexample`,
  `Papers.arxiv_2306_10064.epoxyAluminium_sandwichedBVP_witness`: curl-sign convention
  transfer for `halfSpaceCurlPlusDisp`, smooth closed-form counterexample at `y = d`, and
  unconditional two-interface non-vacuity witness for `IsSandwichedBVP` on
  `epoxyAluminiumWaveguide`.

## Source correspondence

Corresponds to `ManuscriptArxiv.tex` (`arXiv:2306.10064v2`):
- Section 2 (, lines 191–212, ,
  , ,
  ): `normalStressJumpExpr`, `shearStressJumpExpr`,
  `tangentialDispJumpExpr`, `normalDispJumpExpr`, `IsInterfaceContinuity`, `IsSandwichedBVP`,
  `cauchyStress_and_disp_jumps_eq`, `physical_interface_continuity_iff`.

## Formalization notes

- Equation  (Section 2, line 159 of
  `arXiv:2306.10064v2`) writes `\bar{\boldsymbol{u}}_j = \nabla \bar{\phi}_j +
  \nabla \times (0, 0, \bar{\Psi}_j)^T` (`halfSpaceCurlPlusDisp`), whereas all four explicit
  interface continuity equations –
   (lines 197–212) correspond to the negated shear
  potential convention `\bar{\boldsymbol{u}}_j = \nabla \bar{\phi}_j -
  \nabla \times (0, 0, \bar{\Psi}_j)^T` (`halfSpaceHarmonicDisp`), related by the involution
  `(\phi_j, \Psi_j) \mapsto (\phi_j, -\Psi_j)` (`physical_interface_continuity_curlPlus_iff`,
  `epoxyAluminium_curlPlus_interface_counterexample`).
-/

public section

namespace Papers.arxiv_2306_10064

open Filter
open scoped ContDiff Topology

private abbrev proj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 1
private lemma proj1_ev {P : ℝ → Prop} {p : EuclideanSpace ℝ (Fin 2)} (h : ∀ᶠ y in 𝓝 (p 1), P y) :
    ∀ᶠ q : EuclideanSpace ℝ (Fin 2) in 𝓝 p, P (q 1) :=
  (proj1.continuous.continuousAt (x := p)).eventually h
private lemma c2_diffAt {f : ℝ → ℂ} {y : ℝ} (hf : ContDiffAt ℝ 2 f y) : DifferentiableAt ℝ f y :=
  (hf.of_le (by norm_num)).differentiableAt one_ne_zero
private lemma c2_ev_diffAt {f : ℝ → ℂ} {y₀ : ℝ} (hf : ContDiffAt ℝ 2 f y₀) :
    ∀ᶠ y in 𝓝 y₀, DifferentiableAt ℝ f y := (hf.eventually (by simp)).mono fun _ hy ↦ c2_diffAt hy
private lemma c2_deriv_diffAt {f : ℝ → ℂ} {y₀ : ℝ} (hf : ContDiffAt ℝ 2 f y₀) :
    DifferentiableAt ℝ (deriv f) y₀ := by
  rw [show deriv f = fun y ↦ fderiv ℝ f y 1 from funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
  exact (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).differentiableAt.comp y₀
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
private lemma cinfty_diffAt {f : ℝ → ℂ} {y : ℝ} (hf : ContDiff ℝ ∞ f) : DifferentiableAt ℝ f y :=
  (hf.contDiffAt.of_le (by norm_num)).differentiableAt one_ne_zero
private lemma iteratedDeriv_two_eq_deriv_deriv (f : ℝ → ℂ) (y : ℝ) :
    iteratedDeriv 2 f y = deriv (deriv f) y := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
private lemma iteratedDeriv_two_neg (f : ℝ → ℂ) (y : ℝ) :
    iteratedDeriv 2 (-f) y = -iteratedDeriv 2 f y := by
  rw [iteratedDeriv_two_eq_deriv_deriv, iteratedDeriv_two_eq_deriv_deriv,
    show deriv (-f) = -deriv f from funext fun _ ↦ deriv.neg, deriv.neg]

/-! ### Interface Traction and Displacement Continuity and Boundary-Value Problem -/

/-- Algebraic normal Cauchy stress jump residual across a horizontal interface. -/
noncomputable def normalStressJumpExpr (mc mh : ElasticMedium)
    (kx ux uy' phi phi'' psi' : ℂ) : ℂ :=
  (mc.lam + 2 * mc.mu : ℂ) * uy' + (mc.lam : ℂ) * Complex.I * kx * ux +
    (mh.lam : ℂ) * kx ^ 2 * phi - (mh.lam + 2 * mh.mu : ℂ) * phi'' -
    2 * (mh.mu : ℂ) * Complex.I * kx * psi'
/-- Unapplied definitional unfolding of `normalStressJumpExpr`. -/
lemma normalStressJumpExpr_def (mc mh : ElasticMedium) : normalStressJumpExpr mc mh =
    fun kx ux uy' phi phi'' psi' ↦ (mc.lam + 2 * mc.mu : ℂ) * uy' +
      (mc.lam : ℂ) * Complex.I * kx * ux + (mh.lam : ℂ) * kx ^ 2 * phi -
      (mh.lam + 2 * mh.mu : ℂ) * phi'' - 2 * (mh.mu : ℂ) * Complex.I * kx * psi' := by rfl
/-- Pointwise evaluation of `normalStressJumpExpr`. -/
@[simp, grind =] lemma normalStressJumpExpr_apply (mc mh : ElasticMedium)
    (kx ux uy' phi phi'' psi' : ℂ) : normalStressJumpExpr mc mh kx ux uy' phi phi'' psi' =
    (mc.lam + 2 * mc.mu : ℂ) * uy' + (mc.lam : ℂ) * Complex.I * kx * ux +
      (mh.lam : ℂ) * kx ^ 2 * phi - (mh.lam + 2 * mh.mu : ℂ) * phi'' -
      2 * (mh.mu : ℂ) * Complex.I * kx * psi' := by rfl

/-- Algebraic shear Cauchy stress jump residual across a horizontal interface. -/
noncomputable def shearStressJumpExpr (mc mh : ElasticMedium)
    (kx uy ux' phi' psi psi'' : ℂ) : ℂ :=
  (mc.mu : ℂ) * (Complex.I * kx * uy + ux') -
    (mh.mu : ℂ) * (2 * Complex.I * kx * phi' - kx ^ 2 * psi - psi'')
/-- Unapplied definitional unfolding of `shearStressJumpExpr`. -/
lemma shearStressJumpExpr_def (mc mh : ElasticMedium) : shearStressJumpExpr mc mh =
    fun kx uy ux' phi' psi psi'' ↦ (mc.mu : ℂ) * (Complex.I * kx * uy + ux') -
      (mh.mu : ℂ) * (2 * Complex.I * kx * phi' - kx ^ 2 * psi - psi'') := by rfl
/-- Pointwise evaluation of `shearStressJumpExpr`. -/
@[simp, grind =] lemma shearStressJumpExpr_apply (mc mh : ElasticMedium)
    (kx uy ux' phi' psi psi'' : ℂ) : shearStressJumpExpr mc mh kx uy ux' phi' psi psi'' =
    (mc.mu : ℂ) * (Complex.I * kx * uy + ux') -
      (mh.mu : ℂ) * (2 * Complex.I * kx * phi' - kx ^ 2 * psi - psi'') := by rfl

/-- Algebraic tangential (`x`-component) displacement jump residual `u_x - i k_x φ_j + Ψ_j'`. -/
noncomputable def tangentialDispJumpExpr (kx ux phi psi' : ℂ) : ℂ :=
  ux - Complex.I * kx * phi + psi'
/-- Unapplied definitional unfolding of `tangentialDispJumpExpr`. -/
lemma tangentialDispJumpExpr_def :
    tangentialDispJumpExpr = fun kx ux phi psi' ↦ ux - Complex.I * kx * phi + psi' := by rfl
/-- Pointwise evaluation of `tangentialDispJumpExpr`. -/
@[simp, grind =] lemma tangentialDispJumpExpr_apply (kx ux phi psi' : ℂ) :
    tangentialDispJumpExpr kx ux phi psi' = ux - Complex.I * kx * phi + psi' := by rfl

/-- Algebraic normal (`y`-component) displacement jump residual `u_y - φ_j' - i k_x Ψ_j`. -/
noncomputable def normalDispJumpExpr (kx uy phi' psi : ℂ) : ℂ :=
  uy - phi' - Complex.I * kx * psi
/-- Unapplied definitional unfolding of `normalDispJumpExpr`. -/
lemma normalDispJumpExpr_def :
    normalDispJumpExpr = fun kx uy phi' psi ↦ uy - phi' - Complex.I * kx * psi := by rfl
/-- Pointwise evaluation of `normalDispJumpExpr`. -/
@[simp, grind =] lemma normalDispJumpExpr_apply (kx uy phi' psi : ℂ) :
    normalDispJumpExpr kx uy phi' psi = uy - phi' - Complex.I * kx * psi := by rfl

/-- Interface traction and displacement continuity predicate at coordinate `yj`. -/
def IsInterfaceContinuity (mc mh : ElasticMedium) (kx : ℂ) (ux uy phi psi : ℝ → ℂ)
    (yj : ℝ) : Prop :=
  normalStressJumpExpr mc mh kx (ux yj) (deriv uy yj) (phi yj) (iteratedDeriv 2 phi yj)
      (deriv psi yj) = 0 ∧
    shearStressJumpExpr mc mh kx (uy yj) (deriv ux yj) (deriv phi yj) (psi yj)
      (iteratedDeriv 2 psi yj) = 0 ∧
    tangentialDispJumpExpr kx (ux yj) (phi yj) (deriv psi yj) = 0 ∧
    normalDispJumpExpr kx (uy yj) (deriv phi yj) (psi yj) = 0
/-- Definitional unfolding of `IsInterfaceContinuity`. -/
lemma isInterfaceContinuity_def (mc mh : ElasticMedium) (kx : ℂ) (ux uy phi psi : ℝ → ℂ)
    (yj : ℝ) : IsInterfaceContinuity mc mh kx ux uy phi psi yj ↔
      normalStressJumpExpr mc mh kx (ux yj) (deriv uy yj) (phi yj) (iteratedDeriv 2 phi yj)
          (deriv psi yj) = 0 ∧
        shearStressJumpExpr mc mh kx (uy yj) (deriv ux yj) (deriv phi yj) (psi yj)
          (iteratedDeriv 2 psi yj) = 0 ∧
        tangentialDispJumpExpr kx (ux yj) (phi yj) (deriv psi yj) = 0 ∧
        normalDispJumpExpr kx (uy yj) (deriv phi yj) (psi yj) = 0 := by rfl
/-- Characterization of `IsInterfaceContinuity`. -/
@[simp, grind =] lemma isInterfaceContinuity_iff (mc mh : ElasticMedium) (kx : ℂ)
    (ux uy phi psi : ℝ → ℂ) (yj : ℝ) : IsInterfaceContinuity mc mh kx ux uy phi psi yj ↔
    normalStressJumpExpr mc mh kx (ux yj) (deriv uy yj) (phi yj) (iteratedDeriv 2 phi yj)
        (deriv psi yj) = 0 ∧
      shearStressJumpExpr mc mh kx (uy yj) (deriv ux yj) (deriv phi yj) (psi yj)
        (iteratedDeriv 2 psi yj) = 0 ∧
      tangentialDispJumpExpr kx (ux yj) (phi yj) (deriv psi yj) = 0 ∧
      normalDispJumpExpr kx (uy yj) (deriv phi yj) (psi yj) = 0 := by rfl

/-- Coupled boundary-value problem for a sandwiched elastic waveguide `w` at `(omega, kx)`. -/
def IsSandwichedBVP (w : SandwichedWaveguide) (omega : ℝ) (kx : ℂ)
    (ux uy phi₁ psi₁ phi₂ psi₂ : ℝ → ℂ) : Prop :=
  (∀ y ∈ Set.Icc (-w.halfThickness) w.halfThickness, IsWaveguideMotion w.core omega kx ux uy y) ∧
    (∀ y ≤ -w.halfThickness, IsHalfSpaceLongitudinalODE w.halfSpace₁ omega kx phi₁ y ∧
      IsHalfSpaceShearODE w.halfSpace₁ omega kx psi₁ y) ∧
    (∀ y, w.halfThickness ≤ y → IsHalfSpaceLongitudinalODE w.halfSpace₂ omega kx phi₂ y ∧
      IsHalfSpaceShearODE w.halfSpace₂ omega kx psi₂ y) ∧
    IsInterfaceContinuity w.core w.halfSpace₁ kx ux uy phi₁ psi₁ (w.interfaceCoord 0) ∧
    IsInterfaceContinuity w.core w.halfSpace₂ kx ux uy phi₂ psi₂ (w.interfaceCoord 1)
/-- Definitional unfolding of `IsSandwichedBVP`. -/
lemma isSandwichedBVP_def (w : SandwichedWaveguide) (omega : ℝ) (kx : ℂ)
    (ux uy phi₁ psi₁ phi₂ psi₂ : ℝ → ℂ) : IsSandwichedBVP w omega kx ux uy phi₁ psi₁ phi₂ psi₂ ↔
    (∀ y ∈ Set.Icc (-w.halfThickness) w.halfThickness,
        IsWaveguideMotion w.core omega kx ux uy y) ∧
      (∀ y ≤ -w.halfThickness, IsHalfSpaceLongitudinalODE w.halfSpace₁ omega kx phi₁ y ∧
        IsHalfSpaceShearODE w.halfSpace₁ omega kx psi₁ y) ∧
      (∀ y, w.halfThickness ≤ y → IsHalfSpaceLongitudinalODE w.halfSpace₂ omega kx phi₂ y ∧
        IsHalfSpaceShearODE w.halfSpace₂ omega kx psi₂ y) ∧
      IsInterfaceContinuity w.core w.halfSpace₁ kx ux uy phi₁ psi₁ (w.interfaceCoord 0) ∧
      IsInterfaceContinuity w.core w.halfSpace₂ kx ux uy phi₂ psi₂ (w.interfaceCoord 1) := by rfl
/-- Characterization of `IsSandwichedBVP`. -/
@[simp, grind =] lemma isSandwichedBVP_iff (w : SandwichedWaveguide) (omega : ℝ) (kx : ℂ)
    (ux uy phi₁ psi₁ phi₂ psi₂ : ℝ → ℂ) : IsSandwichedBVP w omega kx ux uy phi₁ psi₁ phi₂ psi₂ ↔
    (∀ y ∈ Set.Icc (-w.halfThickness) w.halfThickness,
        IsWaveguideMotion w.core omega kx ux uy y) ∧
      (∀ y ≤ -w.halfThickness, IsHalfSpaceLongitudinalODE w.halfSpace₁ omega kx phi₁ y ∧
        IsHalfSpaceShearODE w.halfSpace₁ omega kx psi₁ y) ∧
      (∀ y, w.halfThickness ≤ y → IsHalfSpaceLongitudinalODE w.halfSpace₂ omega kx phi₂ y ∧
        IsHalfSpaceShearODE w.halfSpace₂ omega kx psi₂ y) ∧
      IsInterfaceContinuity w.core w.halfSpace₁ kx ux uy phi₁ psi₁ (w.interfaceCoord 0) ∧
      IsInterfaceContinuity w.core w.halfSpace₂ kx ux uy phi₂ psi₂ (w.interfaceCoord 1) := by rfl

private lemma cauchyStress_spatialHarmonicDisp (m : ElasticMedium) (kx : ℂ) {ux uy : ℝ → ℂ}
    {p : EuclideanSpace ℝ (Fin 2)} (hux : DifferentiableAt ℝ ux (p 1))
    (huy : DifferentiableAt ℝ uy (p 1)) :
    Elasticity.cauchyStress m.lam m.mu (spatialHarmonicDisp kx ux uy) p 1 1 =
        ((m.lam + 2 * m.mu : ℂ) * deriv uy (p 1) + (m.lam : ℂ) * Complex.I * kx * ux (p 1)) *
          Complex.exp (Complex.I * kx * (p 0 : ℂ)) ∧
      Elasticity.cauchyStress m.lam m.mu (spatialHarmonicDisp kx ux uy) p 0 1 =
        (m.mu : ℂ) * (Complex.I * kx * uy (p 1) + deriv ux (p 1)) *
          Complex.exp (Complex.I * kx * (p 0 : ℂ)) := by
  have hc0 := funext (spatialHarmonicDisp_zero_apply kx ux uy)
  have hc1 := funext (spatialHarmonicDisp_one_apply kx ux uy)
  refine ⟨?_, ?_⟩
  · rw [Elasticity.cauchyStress_apply, Elasticity.planarDiv_def, hc0, hc1,
      planarPartial_zero_spatialHarmonicScalar kx hux,
      planarPartial_one_spatialHarmonicScalar kx huy]
    simp only [spatialHarmonicScalar_apply, Matrix.one_apply_eq]; ring
  · rw [Elasticity.cauchyStress_apply, hc0, hc1, planarPartial_one_spatialHarmonicScalar kx hux,
      planarPartial_zero_spatialHarmonicScalar kx huy]
    simp only [spatialHarmonicScalar_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
    ring

private lemma cauchyStress_congr_nhds (lam mu : ℝ)
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} (h : u₁ =ᶠ[𝓝 p] u₂) :
    Elasticity.cauchyStress lam mu u₁ p = Elasticity.cauchyStress lam mu u₂ p := by
  rw [Elasticity.cauchyStress_def, Elasticity.cauchyStress_def]; congr 1; ext i j
  exact Elasticity.planarPartial_congr_nhds j (h.mono fun _ hq ↦ congr_arg (fun v ↦ v i) hq)

private lemma cauchyStress_halfSpaceHarmonicDisp (m : ElasticMedium) (kx : ℂ) {phi psi : ℝ → ℂ}
    {p : EuclideanSpace ℝ (Fin 2)} (hphi : ContDiffAt ℝ 2 phi (p 1))
    (hpsi : ContDiffAt ℝ 2 psi (p 1)) :
    Elasticity.cauchyStress m.lam m.mu (halfSpaceHarmonicDisp kx phi psi) p 1 1 =
        (-(m.lam : ℂ) * kx ^ 2 * phi (p 1) + (m.lam + 2 * m.mu : ℂ) * iteratedDeriv 2 phi (p 1) +
          2 * (m.mu : ℂ) * Complex.I * kx * deriv psi (p 1)) *
          Complex.exp (Complex.I * kx * (p 0 : ℂ)) ∧
      Elasticity.cauchyStress m.lam m.mu (halfSpaceHarmonicDisp kx phi psi) p 0 1 =
        (m.mu : ℂ) * (2 * Complex.I * kx * deriv phi (p 1) - kx ^ 2 * psi (p 1) -
          iteratedDeriv 2 psi (p 1)) * Complex.exp (Complex.I * kx * (p 0 : ℂ)) := by
  set g₀ : ℝ → ℂ := fun y ↦ Complex.I * kx * phi y - deriv psi y
  set g₁ : ℝ → ℂ := fun y ↦ deriv phi y + Complex.I * kx * psi y
  have hev : halfSpaceHarmonicDisp kx phi psi =ᶠ[𝓝 p] spatialHarmonicDisp kx g₀ g₁ := by
    filter_upwards [proj1_ev (c2_ev_diffAt hphi), proj1_ev (c2_ev_diffAt hpsi)] with q hq₁ hq₂
    obtain ⟨hc0, hc1⟩ := halfSpaceHarmonicDisp_components kx hq₁ hq₂
    exact Elasticity.euclideanFinTwo_ext
      (by rw [hc0, spatialHarmonicDisp_zero_apply, spatialHarmonicScalar_apply])
      (by rw [hc1, spatialHarmonicDisp_one_apply, spatialHarmonicScalar_apply])
  have hg₀_hd : HasDerivAt g₀ (Complex.I * kx * deriv phi (p 1) - iteratedDeriv 2 psi (p 1))
      (p 1) := by
    rw [iteratedDeriv_two_eq_deriv_deriv]
    exact ((c2_diffAt hphi).hasDerivAt.const_mul (Complex.I * kx)).fun_sub
      (c2_deriv_diffAt hpsi).hasDerivAt
  have hg₁_hd : HasDerivAt g₁ (iteratedDeriv 2 phi (p 1) + Complex.I * kx * deriv psi (p 1))
      (p 1) := by
    rw [iteratedDeriv_two_eq_deriv_deriv]
    exact (c2_deriv_diffAt hphi).hasDerivAt.fun_add
      ((c2_diffAt hpsi).hasDerivAt.const_mul (Complex.I * kx))
  obtain ⟨hs11, hs01⟩ := cauchyStress_spatialHarmonicDisp m kx hg₀_hd.differentiableAt
    hg₁_hd.differentiableAt
  rw [cauchyStress_congr_nhds m.lam m.mu hev, hs11, hs01, hg₀_hd.deriv, hg₁_hd.deriv]
  simp only [g₀, g₁]
  exact ⟨by ring_nf; rw [Complex.I_sq]; ring, by ring_nf; rw [Complex.I_sq]; ring⟩

/-- Exact normal Cauchy stress (`σ_{11}`), shear Cauchy stress (`σ_{01}`), tangential
displacement (`u_0`), and normal displacement (`u_1`) jumps between `spatialHarmonicDisp` in `mc`
and `halfSpaceHarmonicDisp` in `mh` at `p 1 = yj`. -/
theorem cauchyStress_and_disp_jumps_eq (mc mh : ElasticMedium) (kx : ℂ) {ux uy phi psi : ℝ → ℂ}
    {p : EuclideanSpace ℝ (Fin 2)} {yj : ℝ} (hp : p 1 = yj)
    (hux : DifferentiableAt ℝ ux yj) (huy : DifferentiableAt ℝ uy yj)
    (hphi : ContDiffAt ℝ 2 phi yj) (hpsi : ContDiffAt ℝ 2 psi yj) :
    (Elasticity.cauchyStress mc.lam mc.mu (spatialHarmonicDisp kx ux uy) p 1 1 -
        Elasticity.cauchyStress mh.lam mh.mu (halfSpaceHarmonicDisp kx phi psi) p 1 1 =
      normalStressJumpExpr mc mh kx (ux yj) (deriv uy yj) (phi yj) (iteratedDeriv 2 phi yj)
        (deriv psi yj) * Complex.exp (Complex.I * kx * (p 0 : ℂ))) ∧
    (Elasticity.cauchyStress mc.lam mc.mu (spatialHarmonicDisp kx ux uy) p 0 1 -
        Elasticity.cauchyStress mh.lam mh.mu (halfSpaceHarmonicDisp kx phi psi) p 0 1 =
      shearStressJumpExpr mc mh kx (uy yj) (deriv ux yj) (deriv phi yj) (psi yj)
        (iteratedDeriv 2 psi yj) * Complex.exp (Complex.I * kx * (p 0 : ℂ))) ∧
    (spatialHarmonicDisp kx ux uy p 0 - halfSpaceHarmonicDisp kx phi psi p 0 =
      tangentialDispJumpExpr kx (ux yj) (phi yj) (deriv psi yj) *
        Complex.exp (Complex.I * kx * (p 0 : ℂ))) ∧
    (spatialHarmonicDisp kx ux uy p 1 - halfSpaceHarmonicDisp kx phi psi p 1 =
      normalDispJumpExpr kx (uy yj) (deriv phi yj) (psi yj) *
        Complex.exp (Complex.I * kx * (p 0 : ℂ))) := by
  subst hp
  obtain ⟨hc11, hc01⟩ := cauchyStress_spatialHarmonicDisp mc kx hux huy
  obtain ⟨hh11, hh01⟩ := cauchyStress_halfSpaceHarmonicDisp mh kx hphi hpsi
  obtain ⟨hu0, hu1⟩ := halfSpaceHarmonicDisp_components kx (c2_diffAt hphi) (c2_diffAt hpsi)
  refine ⟨by rw [hc11, hh11, normalStressJumpExpr_apply]; ring,
    by rw [hc01, hh01, shearStressJumpExpr_apply]; ring,
    by rw [spatialHarmonicDisp_zero_apply, spatialHarmonicScalar_apply, hu0,
      tangentialDispJumpExpr_apply]; ring,
    by rw [spatialHarmonicDisp_one_apply, spatialHarmonicScalar_apply, hu1,
      normalDispJumpExpr_apply]; ring⟩

/-- Physical continuity of planar Cauchy stresses (`σ_{11}, σ_{01}`) and displacements
(`u_0, u_1`) between `spatialHarmonicDisp` and `halfSpaceHarmonicDisp` at `p 1 = yj` holds iff
`IsInterfaceContinuity mc mh kx ux uy phi psi yj`. -/
theorem physical_interface_continuity_iff (mc mh : ElasticMedium) (kx : ℂ)
    {ux uy phi psi : ℝ → ℂ} {p : EuclideanSpace ℝ (Fin 2)} {yj : ℝ} (hp : p 1 = yj)
    (hux : DifferentiableAt ℝ ux yj) (huy : DifferentiableAt ℝ uy yj)
    (hphi : ContDiffAt ℝ 2 phi yj) (hpsi : ContDiffAt ℝ 2 psi yj) :
    (Elasticity.cauchyStress mc.lam mc.mu (spatialHarmonicDisp kx ux uy) p 1 1 =
        Elasticity.cauchyStress mh.lam mh.mu (halfSpaceHarmonicDisp kx phi psi) p 1 1 ∧
      Elasticity.cauchyStress mc.lam mc.mu (spatialHarmonicDisp kx ux uy) p 0 1 =
        Elasticity.cauchyStress mh.lam mh.mu (halfSpaceHarmonicDisp kx phi psi) p 0 1 ∧
      spatialHarmonicDisp kx ux uy p 0 = halfSpaceHarmonicDisp kx phi psi p 0 ∧
      spatialHarmonicDisp kx ux uy p 1 = halfSpaceHarmonicDisp kx phi psi p 1) ↔
      IsInterfaceContinuity mc mh kx ux uy phi psi yj := by
  obtain ⟨hj11, hj01, hju0, hju1⟩ := cauchyStress_and_disp_jumps_eq mc mh kx hp hux huy hphi hpsi
  have hexp : Complex.exp (Complex.I * kx * (p 0 : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  rw [← sub_eq_zero (a := Elasticity.cauchyStress mc.lam mc.mu _ p 1 1),
    ← sub_eq_zero (a := Elasticity.cauchyStress mc.lam mc.mu _ p 0 1),
    ← sub_eq_zero (a := spatialHarmonicDisp kx ux uy p 0),
    ← sub_eq_zero (a := spatialHarmonicDisp kx ux uy p 1), hj11, hj01, hju0, hju1,
    mul_eq_zero_iff_right hexp, mul_eq_zero_iff_right hexp,
    mul_eq_zero_iff_right hexp, mul_eq_zero_iff_right hexp, isInterfaceContinuity_def]

/-! ### Potential Sign-Convention Equivalence and Genuine-Carrier Interface Counterexample -/

/-- Under `halfSpaceCurlPlusDisp kx phi psi`, physical continuity of Cauchy stresses and
displacements at `p 1 = yj` holds iff `IsInterfaceContinuity mc mh kx ux uy phi (-psi) yj`. -/
theorem physical_interface_continuity_curlPlus_iff (mc mh : ElasticMedium) (kx : ℂ)
    {ux uy phi psi : ℝ → ℂ} {p : EuclideanSpace ℝ (Fin 2)} {yj : ℝ} (hp : p 1 = yj)
    (hux : DifferentiableAt ℝ ux yj) (huy : DifferentiableAt ℝ uy yj)
    (hphi : ContDiffAt ℝ 2 phi yj) (hpsi : ContDiffAt ℝ 2 psi yj) :
    (Elasticity.cauchyStress mc.lam mc.mu (spatialHarmonicDisp kx ux uy) p 1 1 =
        Elasticity.cauchyStress mh.lam mh.mu (halfSpaceCurlPlusDisp kx phi psi) p 1 1 ∧
      Elasticity.cauchyStress mc.lam mc.mu (spatialHarmonicDisp kx ux uy) p 0 1 =
        Elasticity.cauchyStress mh.lam mh.mu (halfSpaceCurlPlusDisp kx phi psi) p 0 1 ∧
      spatialHarmonicDisp kx ux uy p 0 = halfSpaceCurlPlusDisp kx phi psi p 0 ∧
      spatialHarmonicDisp kx ux uy p 1 = halfSpaceCurlPlusDisp kx phi psi p 1) ↔
      IsInterfaceContinuity mc mh kx ux uy phi (-psi) yj := by
  rw [halfSpaceCurlPlusDisp_eq_halfSpaceHarmonicDisp_neg]
  exact physical_interface_continuity_iff mc mh kx hp hux huy hphi hpsi.neg

private noncomputable def expMode (ky : ℂ) (y₀ : ℝ) (c₁ c₂ : ℂ) (y : ℝ) : ℂ :=
  c₁ * Complex.exp ((Complex.I * ky) * ((y : ℂ) - (y₀ : ℂ))) +
    c₂ * Complex.exp (-(Complex.I * ky) * ((y : ℂ) - (y₀ : ℂ)))
private noncomputable def ivpMode (ky : ℂ) (y₀ : ℝ) (v dv : ℂ) : ℝ → ℂ :=
  expMode ky y₀ ((v + dv / (Complex.I * ky)) / 2) ((v - dv / (Complex.I * ky)) / 2)

private lemma ivpMode_spec {ky : ℂ} (hky : ky ≠ 0) (y₀ : ℝ) (v dv : ℂ) :
    ContDiff ℝ ∞ (ivpMode ky y₀ v dv) ∧ ContDiff ℝ ∞ (deriv (ivpMode ky y₀ v dv)) ∧
      ivpMode ky y₀ v dv y₀ = v ∧ deriv (ivpMode ky y₀ v dv) y₀ = dv ∧
      (∀ y : ℝ, iteratedDeriv 2 (ivpMode ky y₀ v dv) y = -(ky ^ 2) * ivpMode ky y₀ v dv y) := by
  have hsmooth : ∀ d₁ d₂ : ℂ, ContDiff ℝ ∞ (expMode ky y₀ d₁ d₂) := fun d₁ d₂ ↦ by
    have hlin : ContDiff ℝ ∞ (fun y : ℝ ↦ (y : ℂ) - (y₀ : ℂ)) :=
      Complex.ofRealCLM.contDiff.sub contDiff_const
    exact (contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul hlin))).add
      (contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul hlin)))
  have hd : ∀ (a d₁ d₂ : ℂ) (s : ℝ), HasDerivAt (fun τ : ℝ ↦
        d₁ * Complex.exp (a * ((τ : ℂ) - (y₀ : ℂ))) +
          d₂ * Complex.exp (-a * ((τ : ℂ) - (y₀ : ℂ))))
      ((a * d₁) * Complex.exp (a * ((s : ℂ) - (y₀ : ℂ))) +
        (-a * d₂) * Complex.exp (-a * ((s : ℂ) - (y₀ : ℂ)))) s := fun a d₁ d₂ s ↦ by
    have h0 : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ) - (y₀ : ℂ)) 1 s := by
      simpa using ((hasDerivAt_id s).ofReal_comp.sub_const (y₀ : ℂ))
    convert (((h0.const_mul a).cexp).const_mul d₁).fun_add
      (((h0.const_mul (-a)).cexp).const_mul d₂) using 1; ring
  set c₁ := (v + dv / (Complex.I * ky)) / 2; set c₂ := (v - dv / (Complex.I * ky)) / 2
  have hd1 : deriv (ivpMode ky y₀ v dv) =
      expMode ky y₀ ((Complex.I * ky) * c₁) (-(Complex.I * ky) * c₂) :=
    deriv_eq fun s ↦ hd (Complex.I * ky) c₁ c₂ s
  have hd2 : deriv (expMode ky y₀ ((Complex.I * ky) * c₁) (-(Complex.I * ky) * c₂)) =
      expMode ky y₀ ((Complex.I * ky) * ((Complex.I * ky) * c₁))
        (-(Complex.I * ky) * (-(Complex.I * ky) * c₂)) :=
    deriv_eq fun s ↦ hd (Complex.I * ky) ((Complex.I * ky) * c₁) (-(Complex.I * ky) * c₂) s
  have hIk : Complex.I * ky ≠ 0 := mul_ne_zero Complex.I_ne_zero hky
  refine ⟨hsmooth c₁ c₂, by rw [hd1]; exact hsmooth _ _, ?_, ?_, fun y ↦ ?_⟩
  · simp only [ivpMode, expMode, sub_self, mul_zero, Complex.exp_zero, mul_one]; ring
  · rw [hd1]; simp only [expMode, c₁, c₂, sub_self, mul_zero, Complex.exp_zero, mul_one]
    field_simp [hIk]; ring
  · rw [iteratedDeriv_two_eq_deriv_deriv, hd1, hd2, ivpMode, expMode, expMode]
    ring_nf; rw [Complex.I_sq]; ring

private lemma sq_ofReal_sqrt_sub_one {r : ℝ} (hr : 1 < r ^ 2) :
    ((Real.sqrt (r ^ 2 - 1) : ℂ) ≠ 0) ∧ (Real.sqrt (r ^ 2 - 1) : ℂ) ^ 2 = (r : ℂ) ^ 2 - 1 := by
  have hpos : 0 < r ^ 2 - 1 := sub_pos.mpr hr
  refine ⟨Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne', ?_⟩
  simpa [Complex.ofReal_pow, Complex.ofReal_sub] using
    congr_arg Complex.ofReal (Real.sq_sqrt hpos.le)

/-- Genuine-carrier counterexample on `epoxyAluminiumWaveguide` (`ω = 10`, `k_x = 1`): smooth core
profiles `(ux, uy)` solving `IsWaveguideMotion` in `epoxyMedium` and a nonzero shear partial wave
`(phi, psi) = (0, Ψ)` solving `IsHalfSpaceLongitudinalODE` and `IsHalfSpaceShearODE` in
`aluminiumMedium` have identical displacements and Cauchy stresses (`σ_{11}, σ_{01}`) across
`y = d` under `halfSpaceCurlPlusDisp`, while `tangentialDispJumpExpr`, `normalDispJumpExpr`, and
`IsInterfaceContinuity` evaluated directly on `+psi` fail. -/
theorem epoxyAluminium_curlPlus_interface_counterexample :
    let w := epoxyAluminiumWaveguide
    let d := w.interfaceCoord 1
    ∃ ux uy phi psi : ℝ → ℂ,
      ContDiff ℝ ∞ ux ∧ ContDiff ℝ ∞ uy ∧ ContDiff ℝ ∞ phi ∧ ContDiff ℝ ∞ psi ∧ psi d ≠ 0 ∧
      (∀ y : ℝ, IsWaveguideMotion w.core 10 1 ux uy y) ∧
      (∀ y : ℝ, IsHalfSpaceLongitudinalODE w.halfSpace₂ 10 1 phi y ∧
        IsHalfSpaceShearODE w.halfSpace₂ 10 1 psi y) ∧
      (∀ p : EuclideanSpace ℝ (Fin 2), p 1 = d →
        Elasticity.cauchyStress w.core.lam w.core.mu (spatialHarmonicDisp 1 ux uy) p 1 1 =
          Elasticity.cauchyStress w.halfSpace₂.lam w.halfSpace₂.mu
            (halfSpaceCurlPlusDisp 1 phi psi) p 1 1 ∧
        Elasticity.cauchyStress w.core.lam w.core.mu (spatialHarmonicDisp 1 ux uy) p 0 1 =
          Elasticity.cauchyStress w.halfSpace₂.lam w.halfSpace₂.mu
            (halfSpaceCurlPlusDisp 1 phi psi) p 0 1 ∧
        spatialHarmonicDisp 1 ux uy p = halfSpaceCurlPlusDisp 1 phi psi p) ∧
      tangentialDispJumpExpr 1 (ux d) (phi d) (deriv psi d) ≠ 0 ∧
      normalDispJumpExpr 1 (uy d) (deriv phi d) (psi d) ≠ 0 ∧
      ¬IsInterfaceContinuity w.core w.halfSpace₂ 1 ux uy phi psi d := by
  intro w d
  obtain ⟨hkyl_ne, hkyl_sq⟩ := sq_ofReal_sqrt_sub_one (r := w.core.pWaveNumber 10) (by
    rw [epoxyAluminiumWaveguide_core, epoxyMedium.pWaveNumber_eq_div, epoxyMedium_pWaveSpeed]
    norm_num)
  obtain ⟨hkyt_ne, hkyt_sq⟩ := sq_ofReal_sqrt_sub_one (r := w.core.sWaveNumber 10) (by
    rw [epoxyAluminiumWaveguide_core, epoxyMedium.sWaveNumber_eq_div, epoxyMedium_sWaveSpeed]
    norm_num)
  obtain ⟨hkyh_ne, hkyh_sq⟩ := sq_ofReal_sqrt_sub_one (r := w.halfSpace₂.sWaveNumber 10) (by
    rw [epoxyAluminiumWaveguide_halfSpace₂, aluminiumMedium.sWaveNumber_eq_div,
      aluminiumMedium_sWaveSpeed]; norm_num)
  set kyl : ℂ := (Real.sqrt (w.core.pWaveNumber 10 ^ 2 - 1) : ℂ)
  set kyt : ℂ := (Real.sqrt (w.core.sWaveNumber 10 ^ 2 - 1) : ℂ)
  set kyh : ℂ := (Real.sqrt (w.halfSpace₂.sWaveNumber 10 ^ 2 - 1) : ℂ)
  set R : ℂ := (w.core.rho * (10 : ℝ) ^ 2 : ℂ)
  have hR_ne : R ≠ 0 := by
    simpa [R, Complex.ofReal_mul, Complex.ofReal_pow] using
      (Complex.ofReal_ne_zero.mpr (mul_pos w.core.rho_pos (by norm_num : (0 : ℝ) < 10 ^ 2)).ne')
  set ap : ℂ := 2 * kyh * ((w.core.mu : ℂ) - (w.halfSpace₂.mu : ℂ)) / R
  set dv_s : ℂ := Complex.I * kyh * (R - 2 * ((w.core.mu : ℂ) - (w.halfSpace₂.mu : ℂ))) / R
  set as_c : ℂ := (2 * (w.core.mu : ℂ) + (w.halfSpace₂.mu : ℂ) * (kyh ^ 2 - 1)) / R
  set dv_p : ℂ := Complex.I * (as_c * R - R) / R
  obtain ⟨hphic_s, hdphic_s, hphic_0, hphic_1, hphic_2⟩ := ivpMode_spec hkyl_ne d ap dv_p
  obtain ⟨hpsic_s, hdpsic_s, hpsic_0, hpsic_1, hpsic_2⟩ := ivpMode_spec hkyt_ne d as_c dv_s
  obtain ⟨hpsi_s, -, hpsi_0, hpsi_1, hpsi_2⟩ := ivpMode_spec hkyh_ne d 1 (Complex.I * kyh)
  set phic : ℝ → ℂ := ivpMode kyl d ap dv_p
  set psic : ℝ → ℂ := ivpMode kyt d as_c dv_s
  set psi : ℝ → ℂ := ivpMode kyh d 1 (Complex.I * kyh)
  let ux : ℝ → ℂ := fun y ↦ Complex.I * phic y + deriv psic y
  let uy : ℝ → ℂ := fun y ↦ deriv phic y - Complex.I * psic y
  let phi : ℝ → ℂ := 0
  have hux_s : ContDiff ℝ ∞ ux := (contDiff_const.mul hphic_s).add hdpsic_s
  have huy_s : ContDiff ℝ ∞ uy := hdphic_s.sub (contDiff_const.mul hpsic_s)
  have hcore_eq : spatialHarmonicDisp 1 ux uy = halfSpaceCurlPlusDisp 1 phic psic := by
    ext p : 1
    obtain ⟨h0, h1⟩ := halfSpaceCurlPlusDisp_components (p := p) 1
      (cinfty_diffAt hphic_s) (cinfty_diffAt hpsic_s)
    exact Elasticity.euclideanFinTwo_ext
      (by rw [spatialHarmonicDisp_zero_apply, spatialHarmonicScalar_apply, h0]; simp [ux])
      (by rw [spatialHarmonicDisp_one_apply, spatialHarmonicScalar_apply, h1]; simp [uy])
  have hcore_motion : ∀ y : ℝ, IsWaveguideMotion w.core 10 1 ux uy y := fun y ↦ by
    rw [← Elasticity.planarRealVecMk_one_apply 0 y,
      ← kupradzeNavierOp_spatialHarmonicDisp_eq_zero_iff w.core 10 1
        (hux_s.contDiffAt.of_le (by norm_num)) (huy_s.contDiffAt.of_le (by norm_num)), hcore_eq]
    exact kupradzeNavierOp_halfSpaceCurlPlusDisp_eq_zero w.core 10 1
      (hphic_s.contDiffAt.of_le (by norm_num)) (hpsic_s.contDiffAt.of_le (by norm_num))
      (Filter.Eventually.of_forall fun s ↦ by
        rw [isHalfSpaceLongitudinalODE_iff_wavenumber, hphic_2 s, one_pow, ← hkyl_sq]; ring)
      (Filter.Eventually.of_forall fun s ↦ by
        rw [isHalfSpaceShearODE_iff_wavenumber, hpsic_2 s, one_pow, ← hkyt_sq]; ring)
  have hdux_d : deriv ux d = Complex.I * dv_p - kyt ^ 2 * as_c := by
    rw [(((cinfty_diffAt hphic_s).hasDerivAt.const_mul Complex.I).fun_add
      (cinfty_diffAt hdpsic_s).hasDerivAt).deriv, ← iteratedDeriv_two_eq_deriv_deriv, hphic_1,
      hpsic_2 d, hpsic_0]; ring
  have hduy_d : deriv uy d = -(kyl ^ 2) * ap - Complex.I * dv_s := by
    rw [((cinfty_diffAt hdphic_s).hasDerivAt.fun_sub
      ((cinfty_diffAt hpsic_s).hasDerivAt.const_mul Complex.I)).deriv,
      ← iteratedDeriv_two_eq_deriv_deriv, hphic_2 d, hphic_0, hpsic_1]
  have hp_id : (w.core.lam + 2 * w.core.mu : ℂ) * (kyl ^ 2 + 1) = R := by
    have h0 : ((w.core.lam + 2 * w.core.mu : ℝ) : ℂ) * (w.core.pWaveNumber 10 : ℂ) ^ 2 =
        ((w.core.rho * (10 : ℝ) ^ 2 : ℝ) : ℂ) := by exact_mod_cast w.core.mul_pWaveNumber_sq 10
    rw [hkyl_sq, sub_add_cancel]
    simpa [R, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
      using h0
  have hs_id : (w.core.mu : ℂ) * (kyt ^ 2 + 1) = R := by
    have h0 : (w.core.mu : ℂ) * (w.core.sWaveNumber 10 : ℂ) ^ 2 =
        ((w.core.rho * (10 : ℝ) ^ 2 : ℝ) : ℂ) := by exact_mod_cast w.core.mul_sWaveNumber_sq 10
    rw [hkyt_sq, sub_add_cancel]; simpa [R, Complex.ofReal_mul, Complex.ofReal_pow] using h0
  have hint_neg : IsInterfaceContinuity w.core w.halfSpace₂ 1 ux uy phi (-psi) d := by
    have hphi_z : phi d = 0 ∧ deriv phi d = 0 ∧ iteratedDeriv 2 phi d = 0 := by simp [phi]
    have hux_0 : ux d = Complex.I * ap + dv_s := by
      change Complex.I * phic d + deriv psic d = _; rw [hphic_0, hpsic_1]
    have huy_0 : uy d = dv_p - Complex.I * as_c := by
      change deriv phic d - Complex.I * psic d = _; rw [hphic_1, hpsic_0]
    rw [isInterfaceContinuity_def, hux_0, hdux_d, huy_0, hduy_d, hphi_z.1, hphi_z.2.1, hphi_z.2.2,
      Pi.neg_apply, deriv.neg, iteratedDeriv_two_neg, hpsi_1, hpsi_2 d, hpsi_0]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [normalStressJumpExpr_apply]; simp only [ap, dv_s]; field_simp [hR_ne]
      rw [← hp_id]; ring_nf; rw [Complex.I_sq]; ring
    · rw [shearStressJumpExpr_apply]; simp only [dv_p, as_c]; field_simp [hR_ne]
      rw [← hs_id]; ring_nf; rw [Complex.I_sq]; ring
    · rw [tangentialDispJumpExpr_apply]; simp only [ap, dv_s]; field_simp [hR_ne]; ring
    · rw [normalDispJumpExpr_apply]; simp only [dv_p, as_c]; field_simp [hR_ne]; ring
  have htan_ne : tangentialDispJumpExpr 1 (ux d) (phi d) (deriv psi d) ≠ 0 := by
    have h0 := hint_neg.2.2.1; rw [tangentialDispJumpExpr_apply, deriv.neg, hpsi_1] at h0
    rw [show tangentialDispJumpExpr 1 (ux d) (phi d) (deriv psi d) = 2 * Complex.I * kyh by
      rw [tangentialDispJumpExpr_apply, hpsi_1]; linear_combination h0]
    exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hkyh_ne
  have hnorm_ne : normalDispJumpExpr 1 (uy d) (deriv phi d) (psi d) ≠ 0 := by
    have h0 := hint_neg.2.2.2; rw [normalDispJumpExpr_apply, Pi.neg_apply, hpsi_0] at h0
    rw [show normalDispJumpExpr 1 (uy d) (deriv phi d) (psi d) = -2 * Complex.I by
      rw [normalDispJumpExpr_apply, hpsi_0]; linear_combination h0]
    exact mul_ne_zero (neg_ne_zero.mpr two_ne_zero) Complex.I_ne_zero
  refine ⟨ux, uy, phi, psi, hux_s, huy_s, contDiff_const, hpsi_s,
    by rw [hpsi_0]; exact one_ne_zero, hcore_motion,
    fun y ↦ ⟨by simp [phi],
      by rw [isHalfSpaceShearODE_iff_wavenumber, hpsi_2 y, one_pow, ← hkyh_sq]; ring⟩,
    ?_, htan_ne, hnorm_ne, fun hint ↦ htan_ne hint.2.2.1⟩
  intro p hp
  obtain ⟨hs11, hs01, hu0, hu1⟩ := (physical_interface_continuity_curlPlus_iff w.core
    w.halfSpace₂ 1 hp (cinfty_diffAt hux_s) (cinfty_diffAt huy_s)
    ((contDiff_const : ContDiff ℝ ∞ phi).contDiffAt.of_le (by norm_num))
    (hpsi_s.contDiffAt.of_le (by norm_num))).mpr hint_neg
  exact ⟨hs11, hs01, Elasticity.euclideanFinTwo_ext hu0 hu1⟩

/-- Unconditional non-vacuity witness for `IsSandwichedBVP` on `epoxyAluminiumWaveguide` at
`ω = 10 > 0` and `k_x = 1 ≠ 0`: there exist smooth (`C^∞`) core displacements `(ux, uy)` and
half-space potentials `(phi₁, psi₁, phi₂, psi₂)` with `psi₂ d ≠ 0` solving the core equations of
motion on `[-d, d]`, all four half-space Helmholtz ODEs on `(-∞, -d]` and `[d, ∞)`, and
`IsInterfaceContinuity` simultaneously across both interfaces `y = -d` and `y = d`. -/
theorem epoxyAluminium_sandwichedBVP_witness :
    let w := epoxyAluminiumWaveguide
    ∃ ux uy phi₁ psi₁ phi₂ psi₂ : ℝ → ℂ,
      ContDiff ℝ ∞ ux ∧ ContDiff ℝ ∞ uy ∧
      ContDiff ℝ ∞ phi₁ ∧ ContDiff ℝ ∞ psi₁ ∧
      ContDiff ℝ ∞ phi₂ ∧ ContDiff ℝ ∞ psi₂ ∧
      psi₂ (w.interfaceCoord 1) ≠ 0 ∧
      IsSandwichedBVP w 10 1 ux uy phi₁ psi₁ phi₂ psi₂ := by
  intro w
  set d₀ : ℝ := w.interfaceCoord 0
  set d₁ : ℝ := w.interfaceCoord 1
  obtain ⟨hkyl_ne, hkyl_sq⟩ := sq_ofReal_sqrt_sub_one (r := w.core.pWaveNumber 10) (by
    rw [epoxyAluminiumWaveguide_core, epoxyMedium.pWaveNumber_eq_div, epoxyMedium_pWaveSpeed]
    norm_num)
  obtain ⟨hkyt_ne, hkyt_sq⟩ := sq_ofReal_sqrt_sub_one (r := w.core.sWaveNumber 10) (by
    rw [epoxyAluminiumWaveguide_core, epoxyMedium.sWaveNumber_eq_div, epoxyMedium_sWaveSpeed]
    norm_num)
  obtain ⟨hky₁l_ne, hky₁l_sq⟩ := sq_ofReal_sqrt_sub_one (r := w.halfSpace₁.pWaveNumber 10) (by
    rw [epoxyAluminiumWaveguide_halfSpace₁, aluminiumMedium.pWaveNumber_eq_div,
      aluminiumMedium_pWaveSpeed]; norm_num)
  obtain ⟨hky₁t_ne, hky₁t_sq⟩ := sq_ofReal_sqrt_sub_one (r := w.halfSpace₁.sWaveNumber 10) (by
    rw [epoxyAluminiumWaveguide_halfSpace₁, aluminiumMedium.sWaveNumber_eq_div,
      aluminiumMedium_sWaveSpeed]; norm_num)
  obtain ⟨hky₂t_ne, hky₂t_sq⟩ := sq_ofReal_sqrt_sub_one (r := w.halfSpace₂.sWaveNumber 10) (by
    rw [epoxyAluminiumWaveguide_halfSpace₂, aluminiumMedium.sWaveNumber_eq_div,
      aluminiumMedium_sWaveSpeed]; norm_num)
  set kyl : ℂ := (Real.sqrt (w.core.pWaveNumber 10 ^ 2 - 1) : ℂ)
  set kyt : ℂ := (Real.sqrt (w.core.sWaveNumber 10 ^ 2 - 1) : ℂ)
  set ky₁l : ℂ := (Real.sqrt (w.halfSpace₁.pWaveNumber 10 ^ 2 - 1) : ℂ)
  set ky₁t : ℂ := (Real.sqrt (w.halfSpace₁.sWaveNumber 10 ^ 2 - 1) : ℂ)
  set ky₂t : ℂ := (Real.sqrt (w.halfSpace₂.sWaveNumber 10 ^ 2 - 1) : ℂ)
  set R : ℂ := (w.core.rho * (10 : ℝ) ^ 2 : ℂ)
  have hR_ne : R ≠ 0 := by
    simpa [R, Complex.ofReal_mul, Complex.ofReal_pow] using
      (Complex.ofReal_ne_zero.mpr (mul_pos w.core.rho_pos (by norm_num : (0 : ℝ) < 10 ^ 2)).ne')
  set R₁ : ℂ := (w.halfSpace₁.rho * (10 : ℝ) ^ 2 : ℂ)
  have hR₁_ne : R₁ ≠ 0 := by
    simpa [R₁, Complex.ofReal_mul, Complex.ofReal_pow] using
      (Complex.ofReal_ne_zero.mpr
        (mul_pos w.halfSpace₁.rho_pos (by norm_num : (0 : ℝ) < 10 ^ 2)).ne')
  set ap : ℂ := 2 * ky₂t * ((w.core.mu : ℂ) - (w.halfSpace₂.mu : ℂ)) / R
  set dv_s : ℂ := Complex.I * ky₂t * (R - 2 * ((w.core.mu : ℂ) - (w.halfSpace₂.mu : ℂ))) / R
  set as_c : ℂ := (2 * (w.core.mu : ℂ) + (w.halfSpace₂.mu : ℂ) * (ky₂t ^ 2 - 1)) / R
  set dv_p : ℂ := Complex.I * (as_c * R - R) / R
  obtain ⟨hphic_s, hdphic_s, hphic_0, hphic_1, hphic_2⟩ := ivpMode_spec hkyl_ne d₁ ap dv_p
  obtain ⟨hpsic_s, hdpsic_s, hpsic_0, hpsic_1, hpsic_2⟩ := ivpMode_spec hkyt_ne d₁ as_c dv_s
  obtain ⟨hpsi₂_s, -, hpsi₂_0, hpsi₂_1, hpsi₂_2⟩ := ivpMode_spec hky₂t_ne d₁ 1 (Complex.I * ky₂t)
  set phic : ℝ → ℂ := ivpMode kyl d₁ ap dv_p
  set psic : ℝ → ℂ := ivpMode kyt d₁ as_c dv_s
  set psi₂_raw : ℝ → ℂ := ivpMode ky₂t d₁ 1 (Complex.I * ky₂t)
  let ux : ℝ → ℂ := fun y ↦ Complex.I * phic y + deriv psic y
  let uy : ℝ → ℂ := fun y ↦ deriv phic y - Complex.I * psic y
  let phi₂ : ℝ → ℂ := 0
  let psi₂ : ℝ → ℂ := -psi₂_raw
  have hux_s : ContDiff ℝ ∞ ux := (contDiff_const.mul hphic_s).add hdpsic_s
  have huy_s : ContDiff ℝ ∞ uy := hdphic_s.sub (contDiff_const.mul hpsic_s)
  have hcore_eq : spatialHarmonicDisp 1 ux uy = halfSpaceCurlPlusDisp 1 phic psic := by
    ext p : 1
    obtain ⟨h0, h1⟩ := halfSpaceCurlPlusDisp_components (p := p) 1
      (cinfty_diffAt hphic_s) (cinfty_diffAt hpsic_s)
    exact Elasticity.euclideanFinTwo_ext
      (by rw [spatialHarmonicDisp_zero_apply, spatialHarmonicScalar_apply, h0]; simp [ux])
      (by rw [spatialHarmonicDisp_one_apply, spatialHarmonicScalar_apply, h1]; simp [uy])
  have hcore_motion : ∀ y : ℝ, IsWaveguideMotion w.core 10 1 ux uy y := fun y ↦ by
    rw [← Elasticity.planarRealVecMk_one_apply 0 y,
      ← kupradzeNavierOp_spatialHarmonicDisp_eq_zero_iff w.core 10 1
        (hux_s.contDiffAt.of_le (by norm_num)) (huy_s.contDiffAt.of_le (by norm_num)), hcore_eq]
    exact kupradzeNavierOp_halfSpaceCurlPlusDisp_eq_zero w.core 10 1
      (hphic_s.contDiffAt.of_le (by norm_num)) (hpsic_s.contDiffAt.of_le (by norm_num))
      (Filter.Eventually.of_forall fun s ↦ by
        rw [isHalfSpaceLongitudinalODE_iff_wavenumber, hphic_2 s, one_pow, ← hkyl_sq]; ring)
      (Filter.Eventually.of_forall fun s ↦ by
        rw [isHalfSpaceShearODE_iff_wavenumber, hpsic_2 s, one_pow, ← hkyt_sq]; ring)
  have hdux_d₁ : deriv ux d₁ = Complex.I * dv_p - kyt ^ 2 * as_c := by
    rw [(((cinfty_diffAt hphic_s).hasDerivAt.const_mul Complex.I).fun_add
      (cinfty_diffAt hdpsic_s).hasDerivAt).deriv, ← iteratedDeriv_two_eq_deriv_deriv, hphic_1,
      hpsic_2 d₁, hpsic_0]; ring
  have hduy_d₁ : deriv uy d₁ = -(kyl ^ 2) * ap - Complex.I * dv_s := by
    rw [((cinfty_diffAt hdphic_s).hasDerivAt.fun_sub
      ((cinfty_diffAt hpsic_s).hasDerivAt.const_mul Complex.I)).deriv,
      ← iteratedDeriv_two_eq_deriv_deriv, hphic_2 d₁, hphic_0, hpsic_1]
  have hp_id : (w.core.lam + 2 * w.core.mu : ℂ) * (kyl ^ 2 + 1) = R := by
    have h0 : ((w.core.lam + 2 * w.core.mu : ℝ) : ℂ) * (w.core.pWaveNumber 10 : ℂ) ^ 2 =
        ((w.core.rho * (10 : ℝ) ^ 2 : ℝ) : ℂ) := by exact_mod_cast w.core.mul_pWaveNumber_sq 10
    rw [hkyl_sq, sub_add_cancel]
    simpa [R, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
      using h0
  have hs_id : (w.core.mu : ℂ) * (kyt ^ 2 + 1) = R := by
    have h0 : (w.core.mu : ℂ) * (w.core.sWaveNumber 10 : ℂ) ^ 2 =
        ((w.core.rho * (10 : ℝ) ^ 2 : ℝ) : ℂ) := by exact_mod_cast w.core.mul_sWaveNumber_sq 10
    rw [hkyt_sq, sub_add_cancel]; simpa [R, Complex.ofReal_mul, Complex.ofReal_pow] using h0
  have hint₂ : IsInterfaceContinuity w.core w.halfSpace₂ 1 ux uy phi₂ psi₂ d₁ := by
    have hphi_z : phi₂ d₁ = 0 ∧ deriv phi₂ d₁ = 0 ∧ iteratedDeriv 2 phi₂ d₁ = 0 := by simp [phi₂]
    have hux_0 : ux d₁ = Complex.I * ap + dv_s := by
      change Complex.I * phic d₁ + deriv psic d₁ = _; rw [hphic_0, hpsic_1]
    have huy_0 : uy d₁ = dv_p - Complex.I * as_c := by
      change deriv phic d₁ - Complex.I * psic d₁ = _; rw [hphic_1, hpsic_0]
    rw [isInterfaceContinuity_def, hux_0, hdux_d₁, huy_0, hduy_d₁, hphi_z.1, hphi_z.2.1,
      hphi_z.2.2]
    dsimp only [psi₂]
    rw [Pi.neg_apply, deriv.neg, iteratedDeriv_two_neg, hpsi₂_1, hpsi₂_2 d₁, hpsi₂_0]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [normalStressJumpExpr_apply]; simp only [ap, dv_s]; field_simp [hR_ne]
      rw [← hp_id]; ring_nf; rw [Complex.I_sq]; ring
    · rw [shearStressJumpExpr_apply]; simp only [dv_p, as_c]; field_simp [hR_ne]
      rw [← hs_id]; ring_nf; rw [Complex.I_sq]; ring
    · rw [tangentialDispJumpExpr_apply]; simp only [ap, dv_s]; field_simp [hR_ne]; ring
    · rw [normalDispJumpExpr_apply]; simp only [dv_p, as_c]; field_simp [hR_ne]; ring
  set v_phi₁ : ℂ := -(((w.core.lam + 2 * w.core.mu : ℂ) * deriv uy d₀ +
    ((w.core.lam : ℂ) + 2 * (w.halfSpace₁.mu : ℂ)) * Complex.I * ux d₀) / R₁)
  set dv_psi₁ : ℂ := Complex.I * v_phi₁ - ux d₀
  set v_psi₁ : ℂ := ((w.core.mu : ℂ) * (Complex.I * uy d₀ + deriv ux d₀) -
    2 * (w.halfSpace₁.mu : ℂ) * Complex.I * uy d₀) / R₁
  set dv_phi₁ : ℂ := uy d₀ - Complex.I * v_psi₁
  obtain ⟨hphi₁_s, -, hphi₁_0, hphi₁_1, hphi₁_2⟩ := ivpMode_spec hky₁l_ne d₀ v_phi₁ dv_phi₁
  obtain ⟨hpsi₁_s, -, hpsi₁_0, hpsi₁_1, hpsi₁_2⟩ := ivpMode_spec hky₁t_ne d₀ v_psi₁ dv_psi₁
  set phi₁ : ℝ → ℂ := ivpMode ky₁l d₀ v_phi₁ dv_phi₁
  set psi₁ : ℝ → ℂ := ivpMode ky₁t d₀ v_psi₁ dv_psi₁
  have hp₁_id : (w.halfSpace₁.lam + 2 * w.halfSpace₁.mu : ℂ) * (ky₁l ^ 2 + 1) = R₁ := by
    have h0 : ((w.halfSpace₁.lam + 2 * w.halfSpace₁.mu : ℝ) : ℂ) *
        (w.halfSpace₁.pWaveNumber 10 : ℂ) ^ 2 = ((w.halfSpace₁.rho * (10 : ℝ) ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast w.halfSpace₁.mul_pWaveNumber_sq 10
    rw [hky₁l_sq, sub_add_cancel]
    simpa [R₁, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
      using h0
  have hs₁_id : (w.halfSpace₁.mu : ℂ) * (ky₁t ^ 2 + 1) = R₁ := by
    have h0 : (w.halfSpace₁.mu : ℂ) * (w.halfSpace₁.sWaveNumber 10 : ℂ) ^ 2 =
        ((w.halfSpace₁.rho * (10 : ℝ) ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast w.halfSpace₁.mul_sWaveNumber_sq 10
    rw [hky₁t_sq, sub_add_cancel]; simpa [R₁, Complex.ofReal_mul, Complex.ofReal_pow] using h0
  have hint₁ : IsInterfaceContinuity w.core w.halfSpace₁ 1 ux uy phi₁ psi₁ d₀ := by
    rw [isInterfaceContinuity_def, hphi₁_1, hphi₁_2 d₀, hphi₁_0, hpsi₁_1, hpsi₁_2 d₀, hpsi₁_0]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [normalStressJumpExpr_apply]; dsimp only [v_phi₁, dv_psi₁]; field_simp [hR₁_ne]
      have hlin : (w.halfSpace₁.lam : ℂ) + (w.halfSpace₁.lam + 2 * w.halfSpace₁.mu : ℂ) *
          ky₁l ^ 2 - (R₁ - 2 * (w.halfSpace₁.mu : ℂ)) = 0 := by linear_combination hp₁_id
      set S₀ : ℂ := (w.core.lam + 2 * w.core.mu : ℂ) * deriv uy d₀ +
        ((w.core.lam : ℂ) + 2 * (w.halfSpace₁.mu : ℂ)) * Complex.I * ux d₀
      linear_combination -S₀ * hlin + 2 * (w.halfSpace₁.mu : ℂ) * S₀ * Complex.I_sq
    · rw [shearStressJumpExpr_apply]; dsimp only [dv_phi₁, v_psi₁]; field_simp [hR₁_ne]
      have hlin : (w.halfSpace₁.mu : ℂ) * (ky₁t ^ 2 + 1) - R₁ = 0 := by linear_combination hs₁_id
      set T₀ : ℂ := (w.core.mu : ℂ) * (Complex.I * uy d₀ + deriv ux d₀) -
        2 * (w.halfSpace₁.mu : ℂ) * Complex.I * uy d₀
      linear_combination -T₀ * hlin + 2 * (w.halfSpace₁.mu : ℂ) * T₀ * Complex.I_sq
    · rw [tangentialDispJumpExpr_apply]; dsimp only [dv_psi₁]; ring
    · rw [normalDispJumpExpr_apply]; dsimp only [dv_phi₁]; ring
  refine ⟨ux, uy, phi₁, psi₁, phi₂, psi₂, hux_s, huy_s, hphi₁_s, hpsi₁_s,
    contDiff_const, hpsi₂_s.neg, ?_, ?_⟩
  · dsimp only [psi₂, d₁]; rw [Pi.neg_apply, hpsi₂_0]; norm_num
  · rw [isSandwichedBVP_iff]
    refine ⟨fun y _ ↦ hcore_motion y,
      fun y _ ↦ ⟨by rw [isHalfSpaceLongitudinalODE_iff_wavenumber, hphi₁_2 y, one_pow, ← hky₁l_sq]
                    ring,
                 by rw [isHalfSpaceShearODE_iff_wavenumber, hpsi₁_2 y, one_pow, ← hky₁t_sq]
                    ring⟩,
      fun y _ ↦ ⟨by simp [phi₂],
                 by rw [isHalfSpaceShearODE_iff_wavenumber]
                    dsimp only [psi₂]
                    rw [Pi.neg_apply, iteratedDeriv_two_neg, hpsi₂_2 y, one_pow, ← hky₂t_sq]
                    ring⟩,
      hint₁, hint₂⟩

end Papers.arxiv_2306_10064
