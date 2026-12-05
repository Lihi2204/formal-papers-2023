module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cho, Dami Lee, Wonjoo Lee,
   Seong-Deog Yang, "Spinor representation in isotropic 3-space via Laguerre geometry",
   arXiv:2303.13677, https://arxiv.org/abs/2303.13677, DOI:
   https://doi.org/10.1007/s00025-023-02031-0. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.MinkowskiSpace
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Analysis.Meromorphic.Basic
public import Papers.arxiv_2303_13677.IsotropicLaguerre
public import Papers.arxiv_2303_13677.SpinorRepresentation
public import Papers.arxiv_2303_13677.SurfaceTheory
public import Papers.arxiv_2303_13677.WirtingerCalculus

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import TauCeti.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Analysis.Contour.Primitive
import TauCeti.Analysis.Green.Basic

/-!
# Weierstrass-Type and Kenmotsu-Type Representations in Isotropic 3-Space

This module formalizes Section 3.4 of `spinorI3.tex`
(`arXiv:2303.13677`):

- `kenmotsuIntegrand`: the complex integrand `((\bar{h}_1 + h_2) ω, ω, -i ω, (\bar{h}_1 + h_2) ω)`
  used in both the Weierstrass-type (`h_1 = 0`) and Kenmotsu-type (`dh_1 = H ω`) formulas.
- `exists_weierstrass_representation`: local Weierstrass-type
  representation of minimal (`H = 0`) conformal immersions `x : U → I³`.
- `exists_kenmotsu_representation`: local Kenmotsu-type representation of
  cmc `H` conformal immersions `x : U → I³` (stated uniformly for all `H : ℝ`, including `H ≠ 0`
  and the `H = 0` remark).
- `kenmotsu_minimal_remark`: specializes Kenmotsu data with `H = 0` to Weierstrass data on a
  connected open domain.
- `kenmotsu_representation_of_xZ_eq` and `kenmotsu_representation_converse`: direct verification
  and converse integration of Kenmotsu data `(h_2, ω)` on open and star-convex open domains.
-/

namespace Papers.arxiv_2303_13677

public section

noncomputable section

open Complex Matrix PaperLib.Green PseudoEuclidean TauCeti TauCeti.Green

/-! ### 1. Kenmotsu Integrand and Holomorphic Wirtinger Helpers -/

section IntegrandAndHelpers

/-- Complex integrand vector `((\bar{h}_1 + h_2) ω, ω, -i ω, (\bar{h}_1 + h_2) ω)` appearing in
the Weierstrass-type (`h₁ = 0`) and Kenmotsu-type representations. -/
def kenmotsuIntegrand (h₁ h₂ ω : ℂ → ℂ) (z : ℂ) : Fin 4 → ℂ :=
  ![(star (h₁ z) + h₂ z) * ω z, ω z, -I * ω z, (star (h₁ z) + h₂ z) * ω z]

lemma kenmotsuIntegrand_def (h₁ h₂ ω : ℂ → ℂ) (z : ℂ) :
    kenmotsuIntegrand h₁ h₂ ω z =
      ![(star (h₁ z) + h₂ z) * ω z, ω z, -I * ω z, (star (h₁ z) + h₂ z) * ω z] := by rfl

@[simp] lemma kenmotsuIntegrand_zero (h₁ h₂ ω : ℂ → ℂ) (z : ℂ) :
    kenmotsuIntegrand h₁ h₂ ω z 0 = (star (h₁ z) + h₂ z) * ω z := by rfl

@[simp] lemma kenmotsuIntegrand_one (h₁ h₂ ω : ℂ → ℂ) (z : ℂ) :
    kenmotsuIntegrand h₁ h₂ ω z 1 = ω z := by rfl

@[simp] lemma kenmotsuIntegrand_two (h₁ h₂ ω : ℂ → ℂ) (z : ℂ) :
    kenmotsuIntegrand h₁ h₂ ω z 2 = -I * ω z := by rfl

@[simp] lemma kenmotsuIntegrand_three (h₁ h₂ ω : ℂ → ℂ) (z : ℂ) :
    kenmotsuIntegrand h₁ h₂ ω z 3 = (star (h₁ z) + h₂ z) * ω z := by rfl

private lemma wDz_eq_deriv {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    wDz f z = deriv f z := by
  rw [wDz_def, hf.wirtingerDeriv_eq_fderiv, hf.hasDerivAt.hasFDerivAt.fderiv]
  simp

private lemma wDzBar_eq_zero_of_hol {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    wDzBar f z = 0 := by
  rw [wDzBar_def, hf.conjWirtingerDeriv_eq_zero, zero_apply]

private lemma contDiffOn_real_of_hol {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) : ContDiffOn ℝ 1 f U :=
  ((hf.analyticOnNhd hU).contDiffOn hU.uniqueDiffOn).restrict_scalars ℝ

end IntegrandAndHelpers

/-! ### 2. Weierstrass-Type and Kenmotsu-Type Representation Theorems -/

section ForwardRepresentations

/-- **Weierstrass-type representation of minimal immersions**:
on any star-convex open set `U ⊆ ℂ` centered at `z₀`, every `C²` minimal (`H = 0`) oriented
conformal immersion `x : U → I³` with conformal factor `e^{2σ}` is represented by a meromorphic
(in fact holomorphic on `U`) function `h` and a nonvanishing holomorphic function `ω` (such that
`h² ω` is holomorphic) via `x(z) = x(z₀) + Re ∫_{z₀}^z (h, 1, -i) ω`, with metric `|ω|² dz dz̄`
(omitting the source's spurious outer `1/2` inherited from `\label{eqn:representation}`), Hopf
differential `Q = (1/2) ω h'`, and lightlike Gauss map `spinorGauss h`. -/
theorem exists_weierstrass_representation {x : ℂ → Fin 4 → ℝ} {σ : ℂ → ℝ} {U : Set ℂ} {z₀ : ℂ}
    (hx : IsOrientedConformalImmersionOn x σ U) (hs : StarConvex ℝ z₀ U)
    (hmin : ∀ z ∈ U, meanCurv x σ z = 0) :
    ∃ h ω : ℂ → ℂ,
      MeromorphicOn h U ∧ DifferentiableOn ℂ h U ∧ DifferentiableOn ℂ ω U ∧
      (∀ z ∈ U, ω z ≠ 0) ∧ DifferentiableOn ℂ (fun z ↦ h z ^ 2 * ω z) U ∧
      (∀ z ∈ U, ∀ i : Fin 4,
        x z i = x z₀ i + reLineIntegral z₀ (kenmotsuIntegrand 0 h ω) z i) ∧
      (∀ z ∈ U, Real.exp (2 * σ z) = Complex.normSq (ω z)) ∧
      (∀ z ∈ U, hopfCoeff x z = (2 : ℂ)⁻¹ * ω z * deriv h z) ∧
      (∀ z ∈ U, lightlikeGaussOfImmersion x z = spinorGauss (h z)) := by
  have hU : IsOpen U :=
    ((isConformalSpacelikeImmersionOn_def _ _ _).mp
      ((isOrientedConformalImmersionOn_def _ _ _).mp hx).1).1
  obtain ⟨α, β, hα_hol, hα_ne, hβ_cd, _, _, hint, hmet, hH_eq, hQ_eq, hg_eq⟩ :=
    exists_spinor_representation hx hs
  have hβ_wDzBar : ∀ z ∈ U, wDzBar β z = 0 := fun z hz ↦ by
    have hH0 := hH_eq z hz
    rw [hmin z hz, Complex.ofReal_zero] at hH0
    have hs_ne : star (α z) ≠ 0 := star_ne_zero.mpr (hα_ne z hz)
    have hns_ne : (Complex.normSq (α z) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr (hα_ne z hz)).ne'
    exact (div_eq_zero_iff.mp hH0.symm).resolve_right (mul_ne_zero hs_ne hns_ne)
  have hβ_hol : DifferentiableOn ℂ β U := fun z hz ↦
    ((TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero
      ((hβ_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz))).mpr
      (by rw [← wDzBar_def]; exact hβ_wDzBar z hz)).differentiableWithinAt
  let h : ℂ → ℂ := fun z ↦ β z / α z
  let ω : ℂ → ℂ := fun z ↦ α z ^ 2
  have hh_hol : DifferentiableOn ℂ h U := hβ_hol.div hα_hol hα_ne
  have hh_mero : MeromorphicOn h U := (hh_hol.analyticOnNhd hU).meromorphicOn
  have hω_hol : DifferentiableOn ℂ ω U := hα_hol.pow 2
  have hω_ne : ∀ z ∈ U, ω z ≠ 0 := fun z hz ↦ pow_ne_zero 2 (hα_ne z hz)
  have hh2ω_hol : DifferentiableOn ℂ (fun z ↦ h z ^ 2 * ω z) U := by
    refine (hβ_hol.pow 2).congr fun z hz ↦ ?_
    dsimp [h, ω]
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 (hα_ne z hz))]
  have hint' : ∀ z ∈ U, ∀ i : Fin 4,
      x z i = x z₀ i + reLineIntegral z₀ (kenmotsuIntegrand 0 h ω) z i := fun z hz i ↦ by
    rw [hint z hz i, reLineIntegral_def, reLineIntegral_def]
    congr 1
    have heq : ∀ w ∈ segment ℝ z₀ z, kenmotsuIntegrand 0 h ω w = spinorIntegrand α β w :=
      fun w hw ↦ by
        have hwU := hs.segment_subset hz hw
        rw [kenmotsuIntegrand_def, spinorIntegrand_def]
        ext j; fin_cases j
        · simp [h, ω]; field_simp [hα_ne w hwU]
        · dsimp [ω]
        · dsimp [ω]
        · simp [h, ω]; field_simp [hα_ne w hwU]
    apply planarPoincarePotential_congr
    · intro w hw; simp [heq w hw]
    · intro w hw; simp [heq w hw]
  have hmet' : ∀ z ∈ U, Real.exp (2 * σ z) = Complex.normSq (ω z) := fun z hz ↦ by
    rw [hmet z hz]
    dsimp [ω]
    rw [sq (α z), Complex.normSq_mul, ← sq]
  have hQ' : ∀ z ∈ U, hopfCoeff x z = (2 : ℂ)⁻¹ * ω z * deriv h z := fun z hz ↦ by
    have hα_d : DifferentiableAt ℂ α z := (hα_hol z hz).differentiableAt (hU.mem_nhds hz)
    have hβ_d : DifferentiableAt ℂ β z := (hβ_hol z hz).differentiableAt (hU.mem_nhds hz)
    rw [hQ_eq z hz, wDz_eq_deriv hα_d, wDz_eq_deriv hβ_d]
    have hdh : deriv h z = (deriv β z * α z - β z * deriv α z) / α z ^ 2 := by
      change deriv (fun w ↦ β w / α w) z = _
      exact deriv_div hβ_d hα_d (hα_ne z hz)
    rw [hdh]
    dsimp [ω]
    field_simp [hα_ne z hz]
  exact ⟨h, ω, hh_mero, hh_hol, hω_hol, hω_ne, hh2ω_hol, hint', hmet', hQ', hg_eq⟩

/-- **Kenmotsu-type representation of cmc surfaces**:
on any star-convex open set `U ⊆ ℂ` centered at `z₀`, every `C²` constant mean curvature `H : ℝ`
oriented conformal immersion `x : U → I³` (covering both `H ≠ 0` and `H = 0`) is represented by
holomorphic `h₁`, meromorphic (in fact holomorphic on `U`) `h₂`, and nonvanishing holomorphic `ω`
such that `h₂² ω` is holomorphic and `dh₁ = H ω`, via
`x(z) = x(z₀) + Re ∫_{z₀}^z (\bar{h}_1 + h₂, 1, -i) ω` (omitting the source's spurious outer
`1/2`), with metric `|ω|² dz dz̄`, Hopf differential `Q = (1/2) ω h₂'`, and lightlike Gauss map
`spinorGauss (\bar{h}_1 + h₂)`. -/
theorem exists_kenmotsu_representation {x : ℂ → Fin 4 → ℝ} {σ : ℂ → ℝ} {U : Set ℂ} {z₀ : ℂ}
    {H : ℝ} (hx : IsOrientedConformalImmersionOn x σ U) (hs : StarConvex ℝ z₀ U)
    (hcmc : ∀ z ∈ U, meanCurv x σ z = H) :
    ∃ h₁ h₂ ω : ℂ → ℂ,
      DifferentiableOn ℂ h₁ U ∧ MeromorphicOn h₂ U ∧ DifferentiableOn ℂ h₂ U ∧
      DifferentiableOn ℂ ω U ∧ (∀ z ∈ U, ω z ≠ 0) ∧
      DifferentiableOn ℂ (fun z ↦ h₂ z ^ 2 * ω z) U ∧
      (∀ z ∈ U, deriv h₁ z = (H : ℂ) * ω z) ∧
      (∀ z ∈ U, ∀ i : Fin 4,
        x z i = x z₀ i + reLineIntegral z₀ (kenmotsuIntegrand h₁ h₂ ω) z i) ∧
      (∀ z ∈ U, Real.exp (2 * σ z) = Complex.normSq (ω z)) ∧
      (∀ z ∈ U, hopfCoeff x z = (2 : ℂ)⁻¹ * ω z * deriv h₂ z) ∧
      (∀ z ∈ U, lightlikeGaussOfImmersion x z = spinorGauss (star (h₁ z) + h₂ z)) := by
  have hU : IsOpen U :=
    ((isConformalSpacelikeImmersionOn_def _ _ _).mp
      ((isOrientedConformalImmersionOn_def _ _ _).mp hx).1).1
  obtain ⟨α, β, hα_hol, hα_ne, hβ_cd, _, _, hint, hmet, hH_eq, hQ_eq, hg_eq⟩ :=
    exists_spinor_representation hx hs
  let ω : ℂ → ℂ := fun z ↦ α z ^ 2
  have hω_hol : DifferentiableOn ℂ ω U := hα_hol.pow 2
  have hω_ne : ∀ z ∈ U, ω z ≠ 0 := fun z hz ↦ pow_ne_zero 2 (hα_ne z hz)
  have hex : Complex.IsExactOn (fun z ↦ (H : ℂ) * ω z) U :=
    TauCeti.Contour.isExactOn_of_starConvex hU hs (hω_hol.const_mul (H : ℂ))
  obtain ⟨h₁, _, hh₁_deriv⟩ := hex.with_val_at z₀ 0
  have hh₁_hol : DifferentiableOn ℂ h₁ U := fun z hz ↦
    (hh₁_deriv z hz).differentiableAt.differentiableWithinAt
  have hh₁_eq : ∀ z ∈ U, deriv h₁ z = (H : ℂ) * ω z := fun z hz ↦ (hh₁_deriv z hz).deriv
  let γ : ℂ → ℂ := fun z ↦ β z - α z * star (h₁ z)
  have hα_cd : ContDiffOn ℝ 1 α U := contDiffOn_real_of_hol hU hα_hol
  have hh₁_cd : ContDiffOn ℝ 1 h₁ U := contDiffOn_real_of_hol hU hh₁_hol
  have hγ_cd : ContDiffOn ℝ 1 γ U :=
    hβ_cd.sub (hα_cd.mul (Complex.conjCLE.contDiff.comp_contDiffOn hh₁_cd))
  have hγ_wDzBar : ∀ z ∈ U, wDzBar γ z = 0 := fun z hz ↦ by
    have hα_dC : DifferentiableAt ℂ α z := (hα_hol z hz).differentiableAt (hU.mem_nhds hz)
    have hh₁_dC : DifferentiableAt ℂ h₁ z := (hh₁_hol z hz).differentiableAt (hU.mem_nhds hz)
    have hα_d : DifferentiableAt ℝ α z := hα_dC.restrictScalars ℝ
    have hβ_d : DifferentiableAt ℝ β z :=
      (hβ_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
    have hh₁_d : DifferentiableAt ℝ h₁ z := hh₁_dC.restrictScalars ℝ
    have hstar_h₁_d : DifferentiableAt ℝ (fun w ↦ star (h₁ w)) z :=
      Complex.conjCLE.differentiableAt.comp z hh₁_d
    have hprod_d : DifferentiableAt ℝ (fun w ↦ α w * star (h₁ w)) z := hα_d.mul hstar_h₁_d
    have hDzB_γ : wDzBar γ z = wDzBar β z - wDzBar (fun w ↦ α w * star (h₁ w)) z := by
      have hsub : γ = β + fun w ↦ -(α w * star (h₁ w)) := funext fun w ↦ sub_eq_add_neg _ _
      have hneg : DifferentiableAt ℝ (fun w ↦ -(α w * star (h₁ w))) z := hprod_d.neg
      rw [hsub, wDzBar_add hβ_d hneg, wDzBar_neg, sub_eq_add_neg]
    rw [hDzB_γ, wDzBar_mul hα_d hstar_h₁_d, wDzBar_eq_zero_of_hol hα_dC, zero_mul, add_zero,
      wDzBar_star h₁ hh₁_d, wDz_eq_deriv hh₁_dC, hh₁_eq z hz]
    have hH_z := hH_eq z hz
    rw [hcmc z hz] at hH_z
    have hs_ne : star (α z) ≠ 0 := star_ne_zero.mpr (hα_ne z hz)
    have hns_ne : (Complex.normSq (α z) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr (hα_ne z hz)).ne'
    have hw_eq : wDzBar β z = (H : ℂ) * (star (α z) * (Complex.normSq (α z) : ℂ)) :=
      (div_eq_iff (mul_ne_zero hs_ne hns_ne)).mp hH_z.symm
    have hns_eq : (Complex.normSq (α z) : ℂ) = α z * star (α z) := by
      rw [Complex.star_def, mul_comm, Complex.normSq_eq_conj_mul_self]
    have hstar_H : (starRingEnd ℂ) (H : ℂ) = (H : ℂ) := Complex.conj_ofReal _
    rw [hw_eq, hns_eq]
    dsimp [ω]
    simp only [map_mul, map_pow, hstar_H]
    ring
  have hγ_hol : DifferentiableOn ℂ γ U := fun z hz ↦
    ((TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero
      ((hγ_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz))).mpr
      (by rw [← wDzBar_def]; exact hγ_wDzBar z hz)).differentiableWithinAt
  let h₂ : ℂ → ℂ := fun z ↦ γ z / α z
  have hh₂_hol : DifferentiableOn ℂ h₂ U := hγ_hol.div hα_hol hα_ne
  have hh₂_mero : MeromorphicOn h₂ U := (hh₂_hol.analyticOnNhd hU).meromorphicOn
  have hh₂2ω_hol : DifferentiableOn ℂ (fun z ↦ h₂ z ^ 2 * ω z) U := by
    refine (hγ_hol.pow 2).congr fun z hz ↦ ?_
    dsimp [h₂, ω]
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 (hα_ne z hz))]
  have hratio : ∀ z ∈ U, star (h₁ z) + h₂ z = β z / α z := fun z hz ↦ by
    dsimp [h₂, γ]
    field_simp [hα_ne z hz]
    ring
  have hint' : ∀ z ∈ U, ∀ i : Fin 4,
      x z i = x z₀ i + reLineIntegral z₀ (kenmotsuIntegrand h₁ h₂ ω) z i := fun z hz i ↦ by
    rw [hint z hz i, reLineIntegral_def, reLineIntegral_def]
    congr 1
    have heq : ∀ w ∈ segment ℝ z₀ z, kenmotsuIntegrand h₁ h₂ ω w = spinorIntegrand α β w :=
      fun w hw ↦ by
        have hwU := hs.segment_subset hz hw
        rw [kenmotsuIntegrand_def, spinorIntegrand_def]
        ext j; fin_cases j
        · dsimp only [Matrix.cons_val_zero]
          rw [hratio w hwU]; dsimp [ω]; field_simp [hα_ne w hwU]
        · dsimp [ω]
        · dsimp [ω]
        · dsimp only [Matrix.cons_val]
          rw [hratio w hwU]; dsimp [ω]; field_simp [hα_ne w hwU]
    apply planarPoincarePotential_congr
    · intro w hw; simp [heq w hw]
    · intro w hw; simp [heq w hw]
  have hmet' : ∀ z ∈ U, Real.exp (2 * σ z) = Complex.normSq (ω z) := fun z hz ↦ by
    rw [hmet z hz]
    dsimp [ω]
    rw [sq (α z), Complex.normSq_mul, ← sq]
  have hQ' : ∀ z ∈ U, hopfCoeff x z = (2 : ℂ)⁻¹ * ω z * deriv h₂ z := fun z hz ↦ by
    have hα_dC : DifferentiableAt ℂ α z := (hα_hol z hz).differentiableAt (hU.mem_nhds hz)
    have hh₁_dC : DifferentiableAt ℂ h₁ z := (hh₁_hol z hz).differentiableAt (hU.mem_nhds hz)
    have hγ_dC : DifferentiableAt ℂ γ z := (hγ_hol z hz).differentiableAt (hU.mem_nhds hz)
    have hα_d : DifferentiableAt ℝ α z := hα_dC.restrictScalars ℝ
    have hγ_d : DifferentiableAt ℝ γ z := hγ_dC.restrictScalars ℝ
    have hh₁_d : DifferentiableAt ℝ h₁ z := hh₁_dC.restrictScalars ℝ
    have hstar_h₁_d : DifferentiableAt ℝ (fun w ↦ star (h₁ w)) z :=
      Complex.conjCLE.differentiableAt.comp z hh₁_d
    have hβ_eq : β = (fun w ↦ α w * star (h₁ w)) + γ := funext fun w ↦ by
      dsimp [γ]; ring
    have hβ_wDz : wDz β z = wDz α z * star (h₁ z) + wDz γ z := by
      have hprod_d : DifferentiableAt ℝ (fun w ↦ α w * star (h₁ w)) z := hα_d.mul hstar_h₁_d
      rw [hβ_eq, wDz_add hprod_d hγ_d, wDz_mul hα_d hstar_h₁_d,
        wDz_star h₁ hh₁_d, wDzBar_eq_zero_of_hol hh₁_dC, star_zero, mul_zero, zero_add]
    have hdh₂ : deriv h₂ z = (deriv γ z * α z - γ z * deriv α z) / α z ^ 2 := by
      change deriv (fun w ↦ γ w / α w) z = _
      exact deriv_div hγ_dC hα_dC (hα_ne z hz)
    rw [hQ_eq z hz, hβ_wDz, wDz_eq_deriv hα_dC, wDz_eq_deriv hγ_dC, hdh₂]
    have hβ_val : β z = α z * star (h₁ z) + γ z := by dsimp [γ]; ring
    rw [hβ_val]
    dsimp [ω]
    field_simp [hα_ne z hz]
    ring
  have hg' : ∀ z ∈ U, lightlikeGaussOfImmersion x z = spinorGauss (star (h₁ z) + h₂ z) :=
    fun z hz ↦ by rw [hg_eq z hz, hratio z hz]
  exact ⟨h₁, h₂, ω, hh₁_hol, hh₂_mero, hh₂_hol, hω_hol, hω_ne, hh₂2ω_hol, hh₁_eq, hint',
    hmet', hQ', hg'⟩

/-- **Remark (Weierstrass as the `H = 0` case of Kenmotsu)**: on any connected open domain
`U`, if Kenmotsu data `(h₁, h₂, ω)` satisfies `dh₁ = 0 · ω = 0`, then `h₁` is constant on `U`,
so `h := \bar{h}_1 + h₂` is holomorphic (hence meromorphic) with `h² ω` holomorphic and gives the
same Weierstrass integrand as `kenmotsuIntegrand 0 h ω`. -/
theorem kenmotsu_minimal_remark {h₁ h₂ ω : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hU_conn : IsPreconnected U)
    (hh₁_hol : DifferentiableOn ℂ h₁ U) (hh₂_hol : DifferentiableOn ℂ h₂ U)
    (hω_hol : DifferentiableOn ℂ ω U) (hh₁_zero : ∀ z ∈ U, deriv h₁ z = 0) :
    ∃ c : ℂ, (∀ z ∈ U, h₁ z = c) ∧
      let h : ℂ → ℂ := fun z ↦ star c + h₂ z
      MeromorphicOn h U ∧ DifferentiableOn ℂ h U ∧
        DifferentiableOn ℂ (fun z ↦ h z ^ 2 * ω z) U ∧
        ∀ z ∈ U, kenmotsuIntegrand h₁ h₂ ω z = kenmotsuIntegrand 0 h ω z := by
  have hfderiv0 : U.EqOn (fderiv ℂ h₁) 0 := fun z hz ↦ by
    have hd := (hh₁_hol z hz).differentiableAt (hU.mem_nhds hz)
    rw [hd.hasDerivAt.hasFDerivAt.fderiv, hh₁_zero z hz]
    ext; simp
  obtain ⟨c, hc⟩ := hU.exists_is_const_of_fderiv_eq_zero hU_conn hh₁_hol hfderiv0
  let h : ℂ → ℂ := fun z ↦ star c + h₂ z
  have hh_hol : DifferentiableOn ℂ h U := (differentiableOn_const (star c)).add hh₂_hol
  refine ⟨c, hc, (hh_hol.analyticOnNhd hU).meromorphicOn, hh_hol, (hh_hol.pow 2).mul hω_hol,
    fun z hz ↦ ?_⟩
  ext i; fin_cases i <;> simp [hc z hz]

end ForwardRepresentations

/-! ### 3. Direct Verification and Converse of Kenmotsu Representation -/

section DirectAndConverse

/-- **Direct verification of Kenmotsu data**: any `C²` map `x : U → I³` on an arbitrary open set
`U ⊆ ℂ` whose Wirtinger derivative satisfies `x_z = (1/2)((\bar{h}_1 + h₂) ω, ω, -i ω, ...)`
with `h₁, h₂, ω` holomorphic, `ω ≠ 0`, and `dh₁ = H ω` on `U` is a `C²` oriented conformal
immersion with metric `|ω|² dz dz̄`, constant mean curvature `H`, Hopf differential
`Q = (1/2) ω h₂'`, and lightlike Gauss map `spinorGauss (\bar{h}_1 + h₂)`. -/
theorem kenmotsu_representation_of_xZ_eq {x : ℂ → Fin 4 → ℝ} {h₁ h₂ ω : ℂ → ℂ} {H : ℝ}
    {U : Set ℂ} (hU : IsOpen U) (hx_cd : ContDiffOn ℝ 2 x U)
    (hxI : ∀ z ∈ U, x z ∈ isotropicSpaceSubmodule)
    (hh₁_hol : DifferentiableOn ℂ h₁ U) (hh₂_hol : DifferentiableOn ℂ h₂ U)
    (hω_hol : DifferentiableOn ℂ ω U) (hω_ne : ∀ z ∈ U, ω z ≠ 0)
    (hh₁_eq : ∀ z ∈ U, deriv h₁ z = (H : ℂ) * ω z)
    (hxZ : ∀ z ∈ U, xZ x z = (2 : ℂ)⁻¹ • kenmotsuIntegrand h₁ h₂ ω z) :
    let σ : ℂ → ℝ := fun w ↦ Real.log (Complex.normSq (ω w)) / 2
    IsOrientedConformalImmersionOn x σ U ∧
      (∀ z ∈ U, Real.exp (2 * σ z) = Complex.normSq (ω z)) ∧
      (∀ z ∈ U, complexMinkowskiInner (xZ x z) (xZ x z) = 0) ∧
      (∀ z ∈ U, 2 * complexMinkowskiInner (xZ x z) (xZBar x z) = (Complex.normSq (ω z) : ℝ)) ∧
      (∀ z ∈ U, lightlikeGaussOfImmersion x z = spinorGauss (star (h₁ z) + h₂ z)) ∧
      (∀ z ∈ U, meanCurv x σ z = H) ∧
      (∀ z ∈ U, hopfCoeff x z = (2 : ℂ)⁻¹ * ω z * deriv h₂ z) := by
  intro σ
  have hω_cd : ContDiffOn ℝ 1 ω U := contDiffOn_real_of_hol hU hω_hol
  have hh₁_cd : ContDiffOn ℝ 1 h₁ U := contDiffOn_real_of_hol hU hh₁_hol
  have hh₂_cd : ContDiffOn ℝ 1 h₂ U := contDiffOn_real_of_hol hU hh₂_hol
  have hσ_cd : ContDiffOn ℝ 1 σ U := by
    have hns_cd : ContDiffOn ℝ 1 (fun w ↦ Complex.normSq (ω w)) U := by
      have hre := Complex.reCLM.contDiff.comp_contDiffOn hω_cd
      have him := Complex.imCLM.contDiff.comp_contDiffOn hω_cd
      exact ((hre.mul hre).add (him.mul him)).congr fun w _ ↦ by simp [Complex.normSq_apply]
    exact (hns_cd.log fun w hw ↦ (Complex.normSq_pos.mpr (hω_ne w hw)).ne').div_const 2
  have hmet_exp : ∀ z ∈ U, Real.exp (2 * σ z) = Complex.normSq (ω z) := fun z hz ↦ by
    dsimp [σ]
    rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log (Complex.normSq_pos.mpr (hω_ne z hz))]
  have hfderiv : ∀ z ∈ U,
      fderiv ℝ x z 1 0 = ((star (h₁ z) + h₂ z) * ω z).re ∧
      fderiv ℝ x z Complex.I 0 = -((star (h₁ z) + h₂ z) * ω z).im ∧
      fderiv ℝ x z 1 1 = (ω z).re ∧
      fderiv ℝ x z Complex.I 1 = -(ω z).im ∧
      fderiv ℝ x z 1 2 = (ω z).im ∧
      fderiv ℝ x z Complex.I 2 = (ω z).re := by
    intro z hz
    have hxd : DifferentiableAt ℝ x z :=
      (hx_cd.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)
    have hxZ' := hxZ z hz
    have h0 := congrArg (· 0) hxZ'
    have h1 := congrArg (· 1) hxZ'
    have h2 := congrArg (· 2) hxZ'
    simp only [Pi.smul_apply, smul_eq_mul, kenmotsuIntegrand_zero, kenmotsuIntegrand_one,
      kenmotsuIntegrand_two] at h0 h1 h2
    have hm0 := congrArg (2 * ·) h0
    have hm1 := congrArg (2 * ·) h1
    have hm2 := congrArg (2 * ·) h2
    rw [xZ_apply x hxd 0, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul,
      one_mul] at hm0
    rw [xZ_apply x hxd 1, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul,
      one_mul] at hm1
    rw [xZ_apply x hxd 2, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul,
      one_mul] at hm2
    have hre_I : ∀ a b : ℝ, ((a : ℂ) - I * (b : ℂ)).re = a := fun a b ↦ by simp
    have him_I : ∀ a b : ℝ, ((a : ℂ) - I * (b : ℂ)).im = -b := fun a b ↦ by simp
    have h0re := congrArg Complex.re hm0
    have h0im := congrArg Complex.im hm0
    have h1re := congrArg Complex.re hm1
    have h1im := congrArg Complex.im hm1
    have h2re := congrArg Complex.re hm2
    have h2im := congrArg Complex.im hm2
    rw [hre_I] at h0re h1re h2re
    rw [him_I] at h0im h1im h2im
    rw [neg_mul, Complex.neg_re, Complex.I_mul_re] at h2re
    rw [neg_mul, Complex.neg_im, Complex.I_mul_im] at h2im
    exact ⟨h0re, by linarith, h1re, by linarith, by linarith, by linarith⟩
  have hconf : IsConformalSpacelikeImmersionOn x σ U := by
    refine (isConformalSpacelikeImmersionOn_def _ _ _).mpr ⟨hU, hx_cd, hσ_cd, hxI, fun z hz ↦ ?_⟩
    obtain ⟨_, _, hu1, hv1, hu2, hv2⟩ := hfderiv z hz
    have hxd : DifferentiableAt ℝ x z :=
      (hx_cd.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)
    have h03_1 : fderiv ℝ x z 1 0 = fderiv ℝ x z 1 3 := by
      have h0 : (fun q ↦ x q 0 - x q 3) =ᶠ[nhds z] (fun _ ↦ (0 : ℝ)) :=
        Filter.eventually_of_mem (hU.mem_nhds hz) fun q hq ↦
          sub_eq_zero.mpr ((mem_isotropicSpaceSubmodule_iff_coord (x q)).mp (hxI q hq))
      have hd0 := ((hasFDerivAt_pi'.mp hxd.hasFDerivAt 0).sub
        (hasFDerivAt_pi'.mp hxd.hasFDerivAt 3)).unique
        ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) z).congr_of_eventuallyEq h0)
      exact sub_eq_zero.mp (by simpa using congrArg (fun φ : ℂ →L[ℝ] ℝ ↦ φ 1) hd0)
    have h03_I : fderiv ℝ x z Complex.I 0 = fderiv ℝ x z Complex.I 3 := by
      have h0 : (fun q ↦ x q 0 - x q 3) =ᶠ[nhds z] (fun _ ↦ (0 : ℝ)) :=
        Filter.eventually_of_mem (hU.mem_nhds hz) fun q hq ↦
          sub_eq_zero.mpr ((mem_isotropicSpaceSubmodule_iff_coord (x q)).mp (hxI q hq))
      have hd0 := ((hasFDerivAt_pi'.mp hxd.hasFDerivAt 0).sub
        (hasFDerivAt_pi'.mp hxd.hasFDerivAt 3)).unique
        ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) z).congr_of_eventuallyEq h0)
      exact sub_eq_zero.mp (by simpa using congrArg (fun φ : ℂ →L[ℝ] ℝ ↦ φ Complex.I) hd0)
    have hexp := hmet_exp z hz
    rw [Complex.normSq_apply] at hexp
    refine ⟨?_, ?_, ?_⟩
    · rw [minkowskiInner_apply, ← h03_1, hu1, hu2, hexp]; ring
    · rw [minkowskiInner_apply, ← h03_I, hv1, hv2, hexp]; ring
    · rw [minkowskiInner_apply, ← h03_1, ← h03_I, hu1, hv1, hu2, hv2]; ring
  have hor : IsOrientedConformalImmersionOn x σ U := by
    refine (isOrientedConformalImmersionOn_def _ _ _).mpr ⟨hconf, fun z hz ↦ ?_⟩
    obtain ⟨_, _, hu1, hv1, hu2, hv2⟩ := hfderiv z hz
    rw [hu1, hv1, hu2, hv2]
    have hpos : 0 < Complex.normSq (ω z) := Complex.normSq_pos.mpr (hω_ne z hz)
    rw [Complex.normSq_apply] at hpos
    linarith
  have hnull_xz : ∀ z ∈ U, complexMinkowskiInner (xZ x z) (xZ x z) = 0 := fun z hz ↦ by
    rw [hxZ z hz, complexMinkowskiInner_def]
    simp only [Pi.smul_apply, smul_eq_mul, kenmotsuIntegrand_zero, kenmotsuIntegrand_one,
      kenmotsuIntegrand_two, kenmotsuIntegrand_three]
    linear_combination ((2 : ℂ)⁻¹ ^ 2 * ω z ^ 2) * I_sq
  have hmet_xz : ∀ z ∈ U,
      2 * complexMinkowskiInner (xZ x z) (xZBar x z) = (Complex.normSq (ω z) : ℝ) := by
    intro z hz
    have hxzb : ∀ i : Fin 4, xZBar x z i = star (xZ x z i) := fun i ↦ xZBar_eq_star_xZ x z i
    rw [complexMinkowskiInner_def, hxzb 0, hxzb 1, hxzb 2, hxzb 3, hxZ z hz]
    simp only [Pi.smul_apply, smul_eq_mul, kenmotsuIntegrand_zero, kenmotsuIntegrand_one,
      kenmotsuIntegrand_two, kenmotsuIntegrand_three, star_mul, Complex.star_def,
      map_inv₀, map_ofNat, map_neg, Complex.conj_I, neg_neg]
    have hns_eq : ω z * (starRingEnd ℂ) (ω z) = (Complex.normSq (ω z) : ℂ) := by
      rw [mul_comm, ← Complex.normSq_eq_conj_mul_self]
    linear_combination hns_eq - (2 : ℂ)⁻¹ * (ω z * (starRingEnd ℂ) (ω z)) * I_sq
  have hg_eq : ∀ z ∈ U, lightlikeGaussOfImmersion x z = spinorGauss (star (h₁ z) + h₂ z) := by
    intro z hz
    apply (eq_lightlikeGaussOfImmersion (isSpacelikeImmersionI_of_isConformal hconf) hz
      (isNormalizedIsoPlaneDir_spinorGauss (star (h₁ z) + h₂ z)) _).symm
    have hxz_orth : complexMinkowskiInner (xZ x z)
        (fun i ↦ (spinorGauss (star (h₁ z) + h₂ z) i : ℂ)) = 0 := by
      rw [hxZ z hz, complexMinkowskiInner_def]
      set h := star (h₁ z) + h₂ z
      have hreim : (h.re : ℂ) + I * (h.im : ℂ) = star (h₁ z) + h₂ z := by
        rw [mul_comm I]; exact Complex.re_add_im h
      simp only [Pi.smul_apply, smul_eq_mul, kenmotsuIntegrand_zero, kenmotsuIntegrand_one,
        kenmotsuIntegrand_two, kenmotsuIntegrand_three]
      have hg0 : spinorGauss h 0 = -(1 + Complex.normSq h) / 2 := by rw [spinorGauss_def]; rfl
      have hg1 : spinorGauss h 1 = -h.re := by rw [spinorGauss_def]; rfl
      have hg2 : spinorGauss h 2 = h.im := by rw [spinorGauss_def]; rfl
      have hg3 : spinorGauss h 3 = (1 - Complex.normSq h) / 2 := by rw [spinorGauss_def]; rfl
      rw [hg0, hg1, hg2, hg3]
      push_cast
      linear_combination -(2 : ℂ)⁻¹ * ω z * hreim
    have hxzb_orth : complexMinkowskiInner (xZBar x z)
        (fun i ↦ (spinorGauss (star (h₁ z) + h₂ z) i : ℂ)) = 0 := by
      have hs := congrArg star hxz_orth
      rw [← complexMinkowskiInner_conj, star_zero] at hs
      have h1 : (fun i ↦ star (xZ x z i)) = xZBar x z :=
        funext fun i ↦ (xZBar_eq_star_xZ x z i).symm
      have h2 : (fun i : Fin 4 ↦ star (spinorGauss (star (h₁ z) + h₂ z) i : ℂ)) =
          fun i ↦ (spinorGauss (star (h₁ z) + h₂ z) i : ℂ) := by ext i; simp
      rwa [h1, h2] at hs
    have hxd : DifferentiableAt ℝ x z :=
      (hx_cd.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)
    have h1_orth : minkowskiInner (fderiv ℝ x z 1) (spinorGauss (star (h₁ z) + h₂ z)) = 0 := by
      apply Complex.ofReal_injective
      rw [← complexMinkowskiInner_ofReal, Complex.ofReal_zero]
      have hsum : (fun i ↦ (fderiv ℝ x z 1 i : ℂ)) = xZ x z + xZBar x z :=
        funext fun i ↦ fderiv_one_eq_xZ_add_xZBar x hxd i
      rw [hsum, complexMinkowskiInner_add_left, hxz_orth, hxzb_orth, add_zero]
    have hI_orth :
        minkowskiInner (fderiv ℝ x z Complex.I) (spinorGauss (star (h₁ z) + h₂ z)) = 0 := by
      apply Complex.ofReal_injective
      rw [← complexMinkowskiInner_ofReal, Complex.ofReal_zero]
      have hdiff : (fun i ↦ (fderiv ℝ x z Complex.I i : ℂ)) = I • (xZ x z - xZBar x z) :=
        funext fun i ↦ fderiv_I_eq_I_mul_xZ_sub_xZBar x hxd i
      rw [hdiff, complexMinkowskiInner_smul_left,
        show xZ x z - xZBar x z = xZ x z + (-1 : ℂ) • xZBar x z from by ext i; simp; ring,
        complexMinkowskiInner_add_left, complexMinkowskiInner_smul_left, hxz_orth, hxzb_orth,
        mul_zero, add_zero, mul_zero]
    intro X
    have hX : X = X.re • (1 : ℂ) + X.im • Complex.I := by apply Complex.ext <;> simp
    conv_lhs => rw [hX, map_add, map_smul, map_smul, minkowskiInner_def, signedInner_add_left,
      signedInner_smul_left, signedInner_smul_left, ← minkowskiInner_def, ← minkowskiInner_def,
      h1_orth, hI_orth]
    ring
  have hH_eq : ∀ z ∈ U, meanCurv x σ z = H := fun z hz ↦ by
    have hev : xZ x =ᶠ[nhds z] fun w ↦ (2 : ℂ)⁻¹ • kenmotsuIntegrand h₁ h₂ ω w :=
      Filter.eventually_of_mem (hU.mem_nhds hz) hxZ
    have hh₁_dC : DifferentiableAt ℂ h₁ z := (hh₁_hol z hz).differentiableAt (hU.mem_nhds hz)
    have hh₂_dC : DifferentiableAt ℂ h₂ z := (hh₂_hol z hz).differentiableAt (hU.mem_nhds hz)
    have hω_dC : DifferentiableAt ℂ ω z := (hω_hol z hz).differentiableAt (hU.mem_nhds hz)
    have hh₁_d : DifferentiableAt ℝ h₁ z := hh₁_dC.restrictScalars ℝ
    have hh₂_d : DifferentiableAt ℝ h₂ z := hh₂_dC.restrictScalars ℝ
    have hω_d : DifferentiableAt ℝ ω z := hω_dC.restrictScalars ℝ
    have hsh₁_d : DifferentiableAt ℝ (fun w ↦ star (h₁ w)) z :=
      Complex.conjCLE.differentiableAt.comp z hh₁_d
    have hh_d : DifferentiableAt ℝ (fun w ↦ star (h₁ w) + h₂ w) z := hsh₁_d.add hh₂_d
    have hK_d : DifferentiableAt ℝ (kenmotsuIntegrand h₁ h₂ ω) z := by
      refine differentiableAt_pi.mpr fun i ↦ ?_
      fin_cases i <;> dsimp
      · exact hh_d.mul hω_d
      · exact hω_d
      · exact hω_d.const_mul (-I)
      · exact hh_d.mul hω_d
    have h0_dzb : wDzBar (fun w ↦ (star (h₁ w) + h₂ w) * ω w) z =
        (H : ℂ) * (Complex.normSq (ω z) : ℂ) := by
      have hadd : (fun w ↦ star (h₁ w) + h₂ w) = (fun w ↦ star (h₁ w)) + h₂ := rfl
      rw [wDzBar_mul hh_d hω_d, wDzBar_eq_zero_of_hol hω_dC, mul_zero, zero_add,
        hadd, wDzBar_add hsh₁_d hh₂_d, wDzBar_eq_zero_of_hol hh₂_dC, add_zero,
        wDzBar_star h₁ hh₁_d, wDz_eq_deriv hh₁_dC, hh₁_eq z hz]
      have hstar_H : star (H : ℂ) = (H : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
      have hns_eq : star (ω z) * ω z = (Complex.normSq (ω z) : ℂ) := by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
      rw [star_mul, hstar_H, mul_right_comm, hns_eq, mul_comm]
    have hxzzb_eq : xZZBar x z =
        (2 : ℂ)⁻¹ • ![(H : ℂ) * (Complex.normSq (ω z) : ℂ), 0, 0,
          (H : ℂ) * (Complex.normSq (ω z) : ℂ)] := by
      rw [xZZBar_def, wDzBar_def, Filter.EventuallyEq.conjWirtingerDeriv_eq hev, ← wDzBar_def,
        wDzBar_const_smul]
      congr 1
      ext i
      rw [wDzBar_pi_apply _ hK_d i]
      fin_cases i
      · exact h0_dzb
      · change wDzBar ω z = 0; exact wDzBar_eq_zero_of_hol hω_dC
      · change wDzBar (fun w ↦ -I * ω w) z = 0
        rw [show (fun w ↦ -I * ω w) = fun w ↦ (-I) • ω w from by ext w; simp,
          wDzBar_const_smul, wDzBar_eq_zero_of_hol hω_dC, smul_zero]
      · exact h0_dzb
    apply Complex.ofReal_injective
    rw [ofReal_meanCurv_eq_complexMinkowskiInner hconf hz, hxzzb_eq, hg_eq z hz,
      complexMinkowskiInner_def]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_zero, zero_mul, add_zero]
    have hg03 : (spinorGauss (star (h₁ z) + h₂ z) 3 : ℂ) -
        (spinorGauss (star (h₁ z) + h₂ z) 0 : ℂ) = 1 := by
      simp [spinorGauss_def]; ring
    have hexp : Complex.exp (-2 * (σ z : ℂ)) = (Complex.normSq (ω z) : ℂ)⁻¹ := by
      have h2s : -2 * (σ z : ℂ) = ((-Real.log (Complex.normSq (ω z)) : ℝ) : ℂ) := by
        dsimp [σ]; push_cast; ring
      rw [h2s, ← Complex.ofReal_exp, Real.exp_neg,
        Real.exp_log (Complex.normSq_pos.mpr (hω_ne z hz)), Complex.ofReal_inv]
    have hinner : -(2⁻¹ * ((H : ℂ) * (Complex.normSq (ω z) : ℂ))) *
          (spinorGauss (star (h₁ z) + h₂ z) 0 : ℂ) +
        2⁻¹ * ((H : ℂ) * (Complex.normSq (ω z) : ℂ)) *
          (spinorGauss (star (h₁ z) + h₂ z) 3 : ℂ) =
        2⁻¹ * ((H : ℂ) * (Complex.normSq (ω z) : ℂ)) := by
      linear_combination (2 : ℂ)⁻¹ * ((H : ℂ) * (Complex.normSq (ω z) : ℂ)) * hg03
    rw [hinner, hexp]
    have hns_ne : (Complex.normSq (ω z) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr (hω_ne z hz)).ne'
    field_simp [hns_ne]
  have hQ_eq : ∀ z ∈ U, hopfCoeff x z = (2 : ℂ)⁻¹ * ω z * deriv h₂ z := fun z hz ↦ by
    have hev : xZ x =ᶠ[nhds z] fun w ↦ (2 : ℂ)⁻¹ • kenmotsuIntegrand h₁ h₂ ω w :=
      Filter.eventually_of_mem (hU.mem_nhds hz) hxZ
    have hh₁_dC : DifferentiableAt ℂ h₁ z := (hh₁_hol z hz).differentiableAt (hU.mem_nhds hz)
    have hh₂_dC : DifferentiableAt ℂ h₂ z := (hh₂_hol z hz).differentiableAt (hU.mem_nhds hz)
    have hω_dC : DifferentiableAt ℂ ω z := (hω_hol z hz).differentiableAt (hU.mem_nhds hz)
    have hh₁_d : DifferentiableAt ℝ h₁ z := hh₁_dC.restrictScalars ℝ
    have hh₂_d : DifferentiableAt ℝ h₂ z := hh₂_dC.restrictScalars ℝ
    have hω_d : DifferentiableAt ℝ ω z := hω_dC.restrictScalars ℝ
    have hsh₁_d : DifferentiableAt ℝ (fun w ↦ star (h₁ w)) z :=
      Complex.conjCLE.differentiableAt.comp z hh₁_d
    have hh_d : DifferentiableAt ℝ (fun w ↦ star (h₁ w) + h₂ w) z := hsh₁_d.add hh₂_d
    have hK_d : DifferentiableAt ℝ (kenmotsuIntegrand h₁ h₂ ω) z := by
      refine differentiableAt_pi.mpr fun i ↦ ?_
      fin_cases i <;> dsimp
      · exact hh_d.mul hω_d
      · exact hω_d
      · exact hω_d.const_mul (-I)
      · exact hh_d.mul hω_d
    have h0_dz : wDz (fun w ↦ (star (h₁ w) + h₂ w) * ω w) z =
        (star (h₁ z) + h₂ z) * deriv ω z + deriv h₂ z * ω z := by
      have hadd : (fun w ↦ star (h₁ w) + h₂ w) = (fun w ↦ star (h₁ w)) + h₂ := rfl
      rw [wDz_mul hh_d hω_d, wDz_eq_deriv hω_dC, hadd, wDz_add hsh₁_d hh₂_d,
        wDz_star h₁ hh₁_d, wDzBar_eq_zero_of_hol hh₁_dC, star_zero, zero_add,
        wDz_eq_deriv hh₂_dC]
    have hK_dz : wDz (kenmotsuIntegrand h₁ h₂ ω) z =
        ![(star (h₁ z) + h₂ z) * deriv ω z + deriv h₂ z * ω z,
          deriv ω z, -I * deriv ω z,
          (star (h₁ z) + h₂ z) * deriv ω z + deriv h₂ z * ω z] := by
      ext i
      rw [wDz_pi_apply _ hK_d i]
      fin_cases i
      · exact h0_dz
      · change wDz ω z = deriv ω z; exact wDz_eq_deriv hω_dC
      · change wDz (fun w ↦ -I * ω w) z = -I * deriv ω z
        rw [show (fun w ↦ -I * ω w) = fun w ↦ (-I) • ω w from by ext w; simp,
          wDz_const_smul (-I) ω hω_d, wDz_eq_deriv hω_dC, smul_eq_mul]
      · exact h0_dz
    rw [hopfCoeff_eq_complexMinkowskiInner hconf hz, xZZ_def, wDz_def,
      Filter.EventuallyEq.wirtingerDeriv_eq hev, ← wDz_def,
      wDz_const_smul (2 : ℂ)⁻¹ _ hK_d, hK_dz, hg_eq z hz, complexMinkowskiInner_def]
    set h := star (h₁ z) + h₂ z
    have hreim : (h.re : ℂ) + I * (h.im : ℂ) = star (h₁ z) + h₂ z := by
      rw [mul_comm I]; exact Complex.re_add_im h
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have hg0 : spinorGauss h 0 = -(1 + Complex.normSq h) / 2 := by rw [spinorGauss_def]; rfl
    have hg1 : spinorGauss h 1 = -h.re := by rw [spinorGauss_def]; rfl
    have hg2 : spinorGauss h 2 = h.im := by rw [spinorGauss_def]; rfl
    have hg3 : spinorGauss h 3 = (1 - Complex.normSq h) / 2 := by rw [spinorGauss_def]; rfl
    rw [hg0, hg1, hg2, hg3]
    push_cast
    linear_combination -(2 : ℂ)⁻¹ * deriv ω z * hreim
  exact ⟨hor, hmet_exp, hnull_xz, hmet_xz, hg_eq, hH_eq, hQ_eq⟩

/-- **Converse of Kenmotsu representation**: given holomorphic data `(h₂, ω)` on a star-convex
open set `U ⊆ ℂ` (`ω ≠ 0`), any constant `H : ℝ`, and `x₀ ∈ I³`, integrating `dh₁ = H ω` and
`x(z) = x₀ + Re ∫_{z₀}^z (\bar{h}_1 + h₂, 1, -i) ω` defines a `C²` oriented conformal cmc-`H`
immersion in `I³` with metric `|ω|² dz dz̄`, Hopf differential `Q = (1/2) ω h₂'`, and lightlike
Gauss map `spinorGauss (\bar{h}_1 + h₂)`. -/
theorem kenmotsu_representation_converse {h₂ ω : ℂ → ℂ} {U : Set ℂ} {z₀ : ℂ} {x₀ : Fin 4 → ℝ}
    (H : ℝ) (hU : IsOpen U) (hs : StarConvex ℝ z₀ U) (hx₀ : x₀ ∈ isotropicSpaceSubmodule)
    (hh₂_hol : DifferentiableOn ℂ h₂ U) (hω_hol : DifferentiableOn ℂ ω U)
    (hω_ne : ∀ z ∈ U, ω z ≠ 0) :
    ∃ h₁ : ℂ → ℂ,
      DifferentiableOn ℂ h₁ U ∧ (∀ z ∈ U, deriv h₁ z = (H : ℂ) * ω z) ∧
      let x : ℂ → Fin 4 → ℝ := fun z i ↦ x₀ i + reLineIntegral z₀ (kenmotsuIntegrand h₁ h₂ ω) z i
      let σ : ℂ → ℝ := fun w ↦ Real.log (Complex.normSq (ω w)) / 2
      ContDiffOn ℝ 2 x U ∧ (∀ z ∈ U, x z ∈ isotropicSpaceSubmodule) ∧
        IsOrientedConformalImmersionOn x σ U ∧
        (∀ z ∈ U, Real.exp (2 * σ z) = Complex.normSq (ω z)) ∧
        (∀ z ∈ U, lightlikeGaussOfImmersion x z = spinorGauss (star (h₁ z) + h₂ z)) ∧
        (∀ z ∈ U, meanCurv x σ z = H) ∧
        (∀ z ∈ U, hopfCoeff x z = (2 : ℂ)⁻¹ * ω z * deriv h₂ z) := by
  have hex : Complex.IsExactOn (fun z ↦ (H : ℂ) * ω z) U :=
    TauCeti.Contour.isExactOn_of_starConvex hU hs (hω_hol.const_mul (H : ℂ))
  obtain ⟨h₁, _, hh₁_deriv⟩ := hex.with_val_at z₀ 0
  have hh₁_hol : DifferentiableOn ℂ h₁ U := fun z hz ↦
    (hh₁_deriv z hz).differentiableAt.differentiableWithinAt
  have hh₁_eq : ∀ z ∈ U, deriv h₁ z = (H : ℂ) * ω z := fun z hz ↦ (hh₁_deriv z hz).deriv
  refine ⟨h₁, hh₁_hol, hh₁_eq, ?_⟩
  intro x σ
  have hω_cd : ContDiffOn ℝ 1 ω U := contDiffOn_real_of_hol hU hω_hol
  have hh₁_cd : ContDiffOn ℝ 1 h₁ U := contDiffOn_real_of_hol hU hh₁_hol
  have hh₂_cd : ContDiffOn ℝ 1 h₂ U := contDiffOn_real_of_hol hU hh₂_hol
  have hsh₁_cd : ContDiffOn ℝ 1 (fun w ↦ star (h₁ w)) U :=
    Complex.conjCLE.contDiff.comp_contDiffOn hh₁_cd
  have hF_cd : ∀ i : Fin 4, ContDiffOn ℝ 1 (fun w ↦ kenmotsuIntegrand h₁ h₂ ω w i) U := fun i ↦ by
    fin_cases i <;> dsimp
    · exact (hsh₁_cd.add hh₂_cd).mul hω_cd
    · exact hω_cd
    · exact contDiffOn_const.mul hω_cd
    · exact (hsh₁_cd.add hh₂_cd).mul hω_cd
  have hF_im : ∀ z ∈ U, ∀ i : Fin 4,
      (wDzBar (fun w ↦ kenmotsuIntegrand h₁ h₂ ω w i) z).im = 0 := fun z hz i ↦ by
    have hh₁_dC : DifferentiableAt ℂ h₁ z := (hh₁_hol z hz).differentiableAt (hU.mem_nhds hz)
    have hh₂_dC : DifferentiableAt ℂ h₂ z := (hh₂_hol z hz).differentiableAt (hU.mem_nhds hz)
    have hω_dC : DifferentiableAt ℂ ω z := (hω_hol z hz).differentiableAt (hU.mem_nhds hz)
    have hh₁_d : DifferentiableAt ℝ h₁ z := hh₁_dC.restrictScalars ℝ
    have hh₂_d : DifferentiableAt ℝ h₂ z := hh₂_dC.restrictScalars ℝ
    have hω_d : DifferentiableAt ℝ ω z := hω_dC.restrictScalars ℝ
    have hsh₁_d : DifferentiableAt ℝ (fun w ↦ star (h₁ w)) z :=
      Complex.conjCLE.differentiableAt.comp z hh₁_d
    have hh_d : DifferentiableAt ℝ (fun w ↦ star (h₁ w) + h₂ w) z := hsh₁_d.add hh₂_d
    have hadd : (fun w ↦ star (h₁ w) + h₂ w) = (fun w ↦ star (h₁ w)) + h₂ := rfl
    have h0_dzb : wDzBar (fun w ↦ (star (h₁ w) + h₂ w) * ω w) z =
        ((H * Complex.normSq (ω z) : ℝ) : ℂ) := by
      rw [wDzBar_mul hh_d hω_d, wDzBar_eq_zero_of_hol hω_dC, mul_zero, zero_add,
        hadd, wDzBar_add hsh₁_d hh₂_d, wDzBar_eq_zero_of_hol hh₂_dC, add_zero,
        wDzBar_star h₁ hh₁_d, wDz_eq_deriv hh₁_dC, hh₁_eq z hz]
      have hstar_H : star (H : ℂ) = (H : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
      have hns_eq : star (ω z) * ω z = (Complex.normSq (ω z) : ℂ) := by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
      rw [star_mul, hstar_H, mul_right_comm, hns_eq, mul_comm, Complex.ofReal_mul]
    fin_cases i
    · change (wDzBar (fun w ↦ (star (h₁ w) + h₂ w) * ω w) z).im = 0
      rw [h0_dzb, Complex.ofReal_im]
    · change (wDzBar ω z).im = 0
      rw [wDzBar_eq_zero_of_hol hω_dC, Complex.zero_im]
    · change (wDzBar (fun w ↦ -I * ω w) z).im = 0
      rw [show (fun w ↦ -I * ω w) = fun w ↦ (-I) • ω w from by ext w; simp,
        wDzBar_const_smul, wDzBar_eq_zero_of_hol hω_dC, smul_zero, Complex.zero_im]
    · change (wDzBar (fun w ↦ (star (h₁ w) + h₂ w) * ω w) z).im = 0
      rw [h0_dzb, Complex.ofReal_im]
  have hF03 : ∀ z ∈ U, kenmotsuIntegrand h₁ h₂ ω z 0 = kenmotsuIntegrand h₁ h₂ ω z 3 :=
    fun _ _ ↦ rfl
  obtain ⟨hx_cd, hxI, hxZ⟩ := reLineIntegral_contDiffOn_and_xZ hU hs hx₀ hF_cd hF_im hF03
  obtain ⟨hor, hmet, _, _, hg_eq, hH_eq, hQ_eq⟩ :=
    kenmotsu_representation_of_xZ_eq hU hx_cd hxI hh₁_hol hh₂_hol hω_hol hω_ne hh₁_eq hxZ
  exact ⟨hx_cd, hxI, hor, hmet, hg_eq, hH_eq, hQ_eq⟩

end DirectAndConverse

end

end
end Papers.arxiv_2303_13677
