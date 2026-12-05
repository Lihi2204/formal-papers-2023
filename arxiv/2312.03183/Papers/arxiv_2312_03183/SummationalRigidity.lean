module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeru Takata, Aoto Takahashi, "Note on
   the summational invariant and corresponding local Maxwellian for the Enskog equation",
   arXiv:2312.03183, https://arxiv.org/abs/2312.03183, DOI: https://doi.org/10.3934/krm.2023040.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2312_03183.EnskogEquation

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spatial Rigidity of Enskog Summational Invariants

This module proves three-dimensional conformal-Killing rigidity on connected open subdomains and
establishes the full spatial-velocity characterization (`\eqref{eq:sum}`, Remark 3.1, and
Appendix A) of Enskog summational invariants in Shigeru Takata and Aoto Takahashi, *Note on the
summational invariant and corresponding local Maxwellian for the Enskog equation*
(`arXiv:2312.03183`, `Note20231128.tex`, Section 3 and Appendix A).

## Main declarations

* `eq_const_add_linear_crossVec_of_conformalKillingOn`: if $v : \mathbb{R}^3 \to \mathbb{R}^3$ is
  $C^2$ on a nonempty preconnected open set $U$ and satisfies
  $c \langle w_1, w_2\rangle + \langle w_1, D v(\bm{X}) w_2\rangle +
  \langle w_2, D v(\bm{X}) w_1\rangle = 0$ on $U$, then
  $v(\bm{X}) = \bm{u}_0 - \frac{c}{2}\bm{X} + \bm{X} \times \bm{\omega}$.
* `eq_affine_rot_of_isSummationalInvariantOn`: on any nonempty preconnected open interior
  subdomain $U \subseteq D$ where all collision directions $\bm{\alpha} \in S^2$ keep
  $\bm{X} - \sigma\bm{\alpha} \in D$ (Remark 3.1), every velocity-differentiable, spatially $C^2$
  summational invariant has the canonical 8-parameter form
  $\Psi(\bm{X}, \bm{\xi}) = \langle \bm{\lambda}_0 - \bm{X} \times \bm{\gamma}, \bm{\xi}\rangle +
  \mu_0 \|\bm{\xi}\|^2 + \beta(\bm{X})$ (`\eqref{eq:sum}`).

## Source correspondence

* `Note20231128.tex` (`arXiv:2312.03183`):
  - `\label{eq:sum}` and Remark 3.1 (lines 363–384):
    `eq_affine_rot_of_isSummationalInvariantOn`.
  - `\label{sec:app}` (lines 1047–1065):
    `eq_const_add_linear_crossVec_of_conformalKillingOn`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Set Filter
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2312_03183

private lemma exists_crossVec_of_skewSymmetric (A : Vec3 →L[ℝ] Vec3)
    (hskew : ∀ u v : Vec3, ⟪u, A v⟫ + ⟪v, A u⟫ = 0) :
    ∃ ω : Vec3, ∀ X : Vec3, A X = crossVec X ω := by
  have heX : A eX 0 = 0 := by
    have h := hskew eX eX
    simp only [inner_vec3_eq, eX_zero, eX_one, eX_two] at h
    linarith
  have heY : A eY 1 = 0 := by
    have h := hskew eY eY
    simp only [inner_vec3_eq, eY_zero, eY_one, eY_two] at h
    linarith
  have heZ : A eZ 2 = 0 := by
    have h := hskew eZ eZ
    simp only [inner_vec3_eq, eZ_zero, eZ_one, eZ_two] at h
    linarith
  have hXY : A eY 0 + A eX 1 = 0 := by
    have h := hskew eX eY
    simp only [inner_vec3_eq, eX_zero, eX_one, eX_two, eY_zero, eY_one, eY_two] at h
    linarith
  have hXZ : A eZ 0 + A eX 2 = 0 := by
    have h := hskew eX eZ
    simp only [inner_vec3_eq, eX_zero, eX_one, eX_two, eZ_zero, eZ_one, eZ_two] at h
    linarith
  have hYZ : A eZ 1 + A eY 2 = 0 := by
    have h := hskew eY eZ
    simp only [inner_vec3_eq, eY_zero, eY_one, eY_two, eZ_zero, eZ_one, eZ_two] at h
    linarith
  have h1 : A eX 1 = -A eY 0 := by linarith
  have h2 : A eX 2 = -A eZ 0 := by linarith
  have h3 : A eY 2 = -A eZ 1 := by linarith
  set ω : Vec3 := A eZ 1 • eX + (-A eZ 0) • eY + A eY 0 • eZ
  refine ⟨ω, fun X ↦ ?_⟩
  have hX_decomp : X = X 0 • eX + X 1 • eY + X 2 • eZ := by
    apply vec3_ext <;> simp
  conv_lhs => rw [hX_decomp]
  rw [map_add, map_add, map_smul, map_smul, map_smul]
  apply vec3_ext <;>
    simp only [ω, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      crossVec_apply_zero, crossVec_apply_one, crossVec_apply_two, eX_zero, eX_one, eX_two,
      eY_zero, eY_one, eY_two, eZ_zero, eZ_one, eZ_two, heX, heY, heZ, h1, h2, h3] <;> ring

/-- Conformal-Killing rigidity on connected open subsets of $\mathbb{R}^3$ (Section 3 and
Appendix A, lines 1047–1065): if $v : \mathbb{R}^3 \to \mathbb{R}^3$ is $C^2$ on a nonempty
preconnected open set $U$ and satisfies
$c \langle w_1, w_2\rangle + \langle w_1, D v(\bm{X}) w_2\rangle +
\langle w_2, D v(\bm{X}) w_1\rangle = 0$ for all $\bm{X} \in U$ and $w_1, w_2 \in \mathbb{R}^3$,
then there exist $\bm{u}_0, \bm{\omega} \in \mathbb{R}^3$ such that
$v(\bm{X}) = \bm{u}_0 - \frac{c}{2}\bm{X} + \bm{X} \times \bm{\omega}$ on $U$. -/
theorem eq_const_add_linear_crossVec_of_conformalKillingOn {U : Set Vec3}
    (hUo : IsOpen U) (hUconn : IsPreconnected U) {X₀ : Vec3} (hX₀ : X₀ ∈ U)
    {v : Vec3 → Vec3} (hv : ContDiffOn ℝ 2 v U) {c : ℝ}
    (hkill : ∀ X ∈ U, ∀ w₁ w₂ : Vec3,
      c * ⟪w₁, w₂⟫ + ⟪w₁, fderiv ℝ v X w₂⟫ + ⟪w₂, fderiv ℝ v X w₁⟫ = 0) :
    ∃ (u₀ ω : Vec3), ∀ X ∈ U, v X = u₀ - (c / 2) • X + crossVec X ω := by
  set g : Vec3 → Vec3 := fun X ↦ v X + (c / 2) • X
  have hg_c2 : ContDiffOn ℝ 2 g U := hv.add (contDiff_id.const_smul (c / 2)).contDiffOn
  have hg_diffAt : ∀ X ∈ U, DifferentiableAt ℝ g X := fun X hX ↦
    (hg_c2.contDiffAt (hUo.mem_nhds hX)).differentiableAt (by simp)
  have hfderiv_g : ∀ X ∈ U,
      fderiv ℝ g X = fderiv ℝ v X + (c / 2) • ContinuousLinearMap.id ℝ Vec3 := by
    intro X hX
    have hv_diff : DifferentiableAt ℝ v X :=
      (hv.contDiffAt (hUo.mem_nhds hX)).differentiableAt (by simp)
    exact ((hv_diff.hasFDerivAt).add ((hasFDerivAt_id X).const_smul (c / 2))).fderiv
  have hg_skew : ∀ X ∈ U, ∀ w₁ w₂ : Vec3,
      ⟪w₁, fderiv ℝ g X w₂⟫ + ⟪w₂, fderiv ℝ g X w₁⟫ = 0 := by
    intro X hX w₁ w₂
    rw [hfderiv_g X hX]
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right,
      inner_smul_right]
    have hcomm : ⟪w₂, w₁⟫ = ⟪w₁, w₂⟫ := real_inner_comm w₁ w₂
    rw [hcomm]
    linarith [hkill X hX w₁ w₂]
  have h2_zero : ∀ X ∈ U, fderiv ℝ (fderiv ℝ g) X = 0 := by
    intro X hX
    have hc2At : ContDiffAt ℝ 2 g X := hg_c2.contDiffAt (hUo.mem_nhds hX)
    have hsymm : IsSymmSndFDerivAt ℝ g X := hc2At.isSymmSndFDerivAt (by simp)
    have hDg_diff : DifferentiableAt ℝ (fderiv ℝ g) X := by
      have h1 : ContDiffAt ℝ 1 (fderiv ℝ g) X := by
        have hcd : ContDiffOn ℝ 1 (fderivWithin ℝ g U) U :=
          hg_c2.fderivWithin hUo.uniqueDiffOn (by norm_num)
        have hcdAt := hcd.contDiffAt (hUo.mem_nhds hX)
        refine hcdAt.congr_of_eventuallyEq ?_
        filter_upwards [hUo.mem_nhds hX] with Y hY
        exact (fderivWithin_of_isOpen hUo hY).symm
      exact h1.differentiableAt (by simp)
    have hbraid : ∀ u w₁ w₂ : Vec3,
        ⟪w₁, fderiv ℝ (fderiv ℝ g) X u w₂⟫ + ⟪w₂, fderiv ℝ (fderiv ℝ g) X u w₁⟫ = 0 := by
      intro u w₁ w₂
      have hline : HasDerivAt (fun t : ℝ ↦ X + t • u) u 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const u |>.const_add X
      have hDg0 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) X) (X + (0 : ℝ) • u) := by
        simpa using hDg_diff.hasFDerivAt
      have hF : HasDerivAt (fun t : ℝ ↦ fderiv ℝ g (X + t • u))
          (fderiv ℝ (fderiv ℝ g) X u) 0 :=
        hDg0.comp_hasDerivAt (0 : ℝ) hline
      have happ (a b : Vec3) :
          HasDerivAt (fun t : ℝ ↦ ⟪a, fderiv ℝ g (X + t • u) b⟫)
            ⟪a, fderiv ℝ (fderiv ℝ g) X u b⟫ 0 := by
        have hb : HasDerivAt (fun t : ℝ ↦ fderiv ℝ g (X + t • u) b)
            (fderiv ℝ (fderiv ℝ g) X u b) 0 :=
          (ContinuousLinearMap.apply ℝ Vec3 b).hasFDerivAt.comp_hasDerivAt 0 hF
        simpa using (hasDerivAt_const (0 : ℝ) a).inner ℝ hb
      have hsum := (happ w₁ w₂).add (happ w₂ w₁)
      have hzero_ev : (fun t : ℝ ↦ ⟪w₁, fderiv ℝ g (X + t • u) w₂⟫ +
          ⟪w₂, fderiv ℝ g (X + t • u) w₁⟫) =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) := by
        have hcont : ContinuousAt (fun t : ℝ ↦ X + t • u) 0 := by fun_prop
        have hX0 : (fun t : ℝ ↦ X + t • u) 0 ∈ U := by simpa using hX
        have hmem : ∀ᶠ t : ℝ in 𝓝 0, X + t • u ∈ U :=
          hcont.eventually (hUo.mem_nhds hX0)
        filter_upwards [hmem] with t ht
        exact hg_skew (X + t • u) ht w₁ w₂
      exact (hsum.congr_of_eventuallyEq hzero_ev.symm).unique (hasDerivAt_const 0 0)
    ext u w
    have hinner_zero : ∀ z : Vec3, ⟪z, fderiv ℝ (fderiv ℝ g) X u w⟫ = 0 := by
      intro z
      have hb1 := hbraid u z w
      have hb2 := hbraid w z u
      have hb3 := hbraid z u w
      have hs1 : fderiv ℝ (fderiv ℝ g) X u w = fderiv ℝ (fderiv ℝ g) X w u := hsymm.eq u w
      have hs2 : fderiv ℝ (fderiv ℝ g) X w z = fderiv ℝ (fderiv ℝ g) X z w := hsymm.eq w z
      have hs3 : fderiv ℝ (fderiv ℝ g) X z u = fderiv ℝ (fderiv ℝ g) X u z := hsymm.eq z u
      rw [hs1] at hb1 ⊢
      rw [hs2] at hb2
      rw [hs3] at hb3
      linarith
    exact congrArg (fun V : Vec3 ↦ V _)
      (inner_self_eq_zero.mp (hinner_zero (fderiv ℝ (fderiv ℝ g) X u w)))
  have hDg_diffOn : DifferentiableOn ℝ (fderiv ℝ g) U := by
    have hcd : ContDiffOn ℝ 1 (fderivWithin ℝ g U) U :=
      hg_c2.fderivWithin hUo.uniqueDiffOn (by norm_num)
    refine (hcd.differentiableOn (by simp)).congr fun Y hY ↦ ?_
    exact (fderivWithin_of_isOpen hUo hY).symm
  have hDg_const : ∀ X ∈ U, fderiv ℝ g X = fderiv ℝ g X₀ := fun X hX ↦
    hUo.is_const_of_fderiv_eq_zero hUconn hDg_diffOn h2_zero hX hX₀
  set A : Vec3 →L[ℝ] Vec3 := fderiv ℝ g X₀
  have hlin_const : ∀ X ∈ U, g X - A X = g X₀ - A X₀ := by
    intro X hX
    exact hUo.is_const_of_fderiv_eq_zero (f := fun Z ↦ g Z - A Z) hUconn
      ((hg_c2.differentiableOn (by simp)).sub A.differentiable.differentiableOn)
      (fun Y hY ↦ by
        have hd : HasFDerivAt (fun Z ↦ g Z - A Z) (fderiv ℝ g Y - A) Y :=
          (hg_diffAt Y hY).hasFDerivAt.sub A.hasFDerivAt
        rw [hd.fderiv, hDg_const Y hY, sub_self]
        rfl)
      hX hX₀
  obtain ⟨ω, hω⟩ := exists_crossVec_of_skewSymmetric A (hg_skew X₀ hX₀)
  refine ⟨g X₀ - A X₀, ω, fun X hX ↦ ?_⟩
  have h1 := sub_eq_iff_eq_add.mp (hlin_const X hX)
  rw [hω X] at h1
  ext i
  have hi := congrArg (fun V : Vec3 ↦ V i) h1
  simp only [g, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
  linarith

private def rieszVec (L : Vec3 →L[ℝ] ℝ) : Vec3 :=
  L eX • eX + L eY • eY + L eZ • eZ

private lemma inner_rieszVec (L : Vec3 →L[ℝ] ℝ) (w : Vec3) :
    ⟪rieszVec L, w⟫ = L w := by
  have hw : w = w 0 • eX + w 1 • eY + w 2 • eZ := by
    apply vec3_ext <;> simp
  conv_rhs => rw [hw, map_add, map_add, map_smul, map_smul, map_smul]
  simp only [rieszVec, inner_vec3_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    eX_zero, eX_one, eX_two, eY_zero, eY_one, eY_two, eZ_zero, eZ_one, eZ_two]
  ring

private lemma hasFDerivAt_rieszVec {f : Vec3 → ℝ} (hf : Differentiable ℝ f) (ξ : Vec3) :
    HasFDerivAt f (innerSL ℝ (rieszVec (fderiv ℝ f ξ))) ξ := by
  have hd := (hf ξ).hasFDerivAt
  convert hd using 1
  ext w
  rw [innerSL_apply_apply, inner_rieszVec]

private def orthUnitVec (w : Vec3) : Metric.sphere (0 : Vec3) 1 :=
  let r : ℝ := Real.sqrt (w 0 ^ 2 + w 1 ^ 2)
  if hr : r = 0 then
    ⟨eX, by simp⟩
  else
    ⟨(-w 1 / r) • eX + (w 0 / r) • eY, by
      rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
        norm_sq_vec3_eq]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eX_zero, eX_one, eX_two,
        eY_zero, eY_one, eY_two, mul_one, mul_zero, add_zero, zero_add]
      have hsq : r ^ 2 = w 0 ^ 2 + w 1 ^ 2 := Real.sq_sqrt (by positivity)
      field_simp [hr]
      linarith⟩

private lemma inner_orthUnitVec (w : Vec3) : ⟪(orthUnitVec w).1, w⟫ = 0 := by
  dsimp [orthUnitVec]
  split_ifs with hr
  · have hsum : w 0 ^ 2 + w 1 ^ 2 = 0 := (Real.sqrt_eq_zero (by positivity)).mp hr
    have hw0 : w 0 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (w 0), sq_nonneg (w 1)])
    simp [inner_vec3_eq, hw0]
  · simp only [inner_vec3_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eX_zero, eX_one,
      eX_two, eY_zero, eY_one, eY_two]
    ring

private def greatCircle (α₀ w : Metric.sphere (0 : Vec3) 1) (hw : ⟪α₀.1, w.1⟫ = 0) (θ : ℝ) :
    Metric.sphere (0 : Vec3) 1 :=
  ⟨Real.cos θ • α₀.1 + Real.sin θ • w.1, by
    have hα2 : ⟪α₀.1, α₀.1⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp α₀.2, one_pow]
    have hw2 : ⟪w.1, w.1⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp w.2, one_pow]
    have hw' : ⟪w.1, α₀.1⟫ = 0 := by rwa [real_inner_comm]
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      hα2, hw2, hw, hw', conj_trivial, mul_one, mul_zero, add_zero, zero_add]
    calc Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ
        = Real.cos θ ^ 2 + Real.sin θ ^ 2 := by ring
      _ = 1 := Real.cos_sq_add_sin_sq θ⟩

private lemma hasDerivAt_greatCircle (α₀ w : Metric.sphere (0 : Vec3) 1)
    (hw : ⟪α₀.1, w.1⟫ = 0) (θ : ℝ) :
    HasDerivAt (fun t ↦ (greatCircle α₀ w hw t).1)
      (-Real.sin θ • α₀.1 + Real.cos θ • w.1) θ := by
  have h1 : HasDerivAt (fun t ↦ Real.cos t • α₀.1) ((-Real.sin θ) • α₀.1) θ :=
    (Real.hasDerivAt_cos θ).smul_const α₀.1
  have h2 : HasDerivAt (fun t ↦ Real.sin t • w.1) (Real.cos θ • w.1) θ :=
    (Real.hasDerivAt_sin θ).smul_const w.1
  exact h1.add h2

/-- Full spatial-velocity characterization of summational invariants (`\eqref{eq:sum}`): if
$\sigma > 0$, $U \subseteq D$ is a nonempty preconnected open interior subdomain such that
$\bm{X} - \sigma\bm{\alpha} \in D$ for all $\bm{X} \in U$ and $\bm{\alpha} \in S^2$ (Remark 3.1),
$\Psi$ is velocity-differentiable on $D$ and spatially $C^2$ on $U$, and $\Psi$ satisfies
`IsSummationalInvariantOn D σ Ψ`, then there exist constants $\bm{\lambda}_0, \bm{\gamma} \in
\mathbb{R}^3$, $\mu_0 \in \mathbb{R}$, and a function $\beta : \mathbb{R}^3 \to \mathbb{R}$ such
that $\Psi(\bm{X}, \bm{\xi}) = \langle \bm{\lambda}_0 - \bm{X} \times \bm{\gamma}, \bm{\xi}\rangle
+ \mu_0 \|\bm{\xi}\|^2 + \beta(\bm{X})$ for all $\bm{X} \in U$ and $\bm{\xi} \in \mathbb{R}^3$. -/
theorem eq_affine_rot_of_isSummationalInvariantOn {D U : Set Vec3} {σ : ℝ} (hσ : 0 < σ)
    {Ψ : Vec3 → Vec3 → ℝ} (hΨ : IsSummationalInvariantOn D σ Ψ)
    (hU_sub : U ⊆ D) (hUo : IsOpen U) (hUconn : IsPreconnected U)
    {X₀ : Vec3} (hX₀ : X₀ ∈ U)
    (hball : ∀ X ∈ U, ∀ α : Metric.sphere (0 : Vec3) 1, X - σ • α.1 ∈ D)
    (hdiff_vel : ∀ Y ∈ D, Differentiable ℝ (Ψ Y))
    (hc2_pos : ∀ ξ : Vec3, ContDiffOn ℝ 2 (fun X ↦ Ψ X ξ) U) :
    ∃ (lam₀ gam : Vec3) (μ₀ : ℝ) (β : Vec3 → ℝ),
      ∀ X ∈ U, ∀ ξ : Vec3, Ψ X ξ = affineQuadInvariant lam₀ gam μ₀ β X ξ := by
  set β : Vec3 → ℝ := fun X ↦ Ψ X 0
  set μ : Vec3 → ℝ := fun X ↦ (1 / 2 : ℝ) * (Ψ X eX + Ψ X (-eX)) - Ψ X 0
  set lam : Vec3 → Vec3 := fun X ↦
    ((1 / 2 : ℝ) * (Ψ X eX - Ψ X (-eX))) • eX +
      ((1 / 2 : ℝ) * (Ψ X eY - Ψ X (-eY))) • eY +
      ((1 / 2 : ℝ) * (Ψ X eZ - Ψ X (-eZ))) • eZ
  have hform_U : ∀ X ∈ U, ∀ ξ : Vec3, Ψ X ξ = ⟪lam X, ξ⟫ + μ X * ‖ξ‖ ^ 2 + β X := by
    intro X hX
    obtain ⟨l, m, b, hq⟩ := eq_vel_quadratic_of_isSummationalInvariantOn hΨ (hU_sub hX)
      (hball X hX) (hasFDerivAt_rieszVec (hdiff_vel X (hU_sub hX)))
    have hb0 : b = β X := by
      have h := hq 0
      simp only [inner_zero_right, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, zero_add] at h
      exact h.symm
    have hm0 : m = μ X := by
      have h1 := hq eX
      have h2 := hq (-eX)
      simp only [inner_neg_right, norm_neg, norm_eX, one_pow, mul_one] at h1 h2
      dsimp only [μ]
      linarith
    have hl0 : l = lam X := by
      have hx1 := hq eX; have hx2 := hq (-eX)
      have hy1 := hq eY; have hy2 := hq (-eY)
      have hz1 := hq eZ; have hz2 := hq (-eZ)
      simp only [inner_neg_right, norm_neg, norm_eX, norm_eY, norm_eZ, one_pow, mul_one,
        inner_vec3_eq, eX_zero, eX_one, eX_two, eY_zero, eY_one, eY_two,
        eZ_zero, eZ_one, eZ_two] at hx1 hx2 hy1 hy2 hz1 hz2
      apply vec3_ext <;>
        simp only [lam, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eX_zero, eX_one, eX_two,
          eY_zero, eY_one, eY_two, eZ_zero, eZ_one, eZ_two] <;> linarith
    intro ξ
    rw [hq ξ, hl0, hm0, hb0]
  have hμ_c2 : ContDiffOn ℝ 2 μ U :=
    (((hc2_pos eX).add (hc2_pos (-eX))).const_smul (1 / 2 : ℝ)).sub (hc2_pos 0)
  have hlam_c2 : ContDiffOn ℝ 2 lam U := by
    have hsmul (v : Vec3) {f : Vec3 → ℝ} (hf : ContDiffOn ℝ 2 f U) :
        ContDiffOn ℝ 2 (fun X ↦ f X • v) U :=
      hf.smul contDiffOn_const
    exact (hsmul eX (((hc2_pos eX).sub (hc2_pos (-eX))).const_smul (1 / 2 : ℝ))).add
      (hsmul eY (((hc2_pos eY).sub (hc2_pos (-eY))).const_smul (1 / 2 : ℝ))) |>.add
      (hsmul eZ (((hc2_pos eZ).sub (hc2_pos (-eZ))).const_smul (1 / 2 : ℝ)))
  have hZ_rel : ∀ {Z : Vec3} (hZ : Z ∈ D) (β_dir : Metric.sphere (0 : Vec3) 1)
      (hXZ : Z + σ • β_dir.1 ∈ U) (u : Vec3),
      ⟪rieszVec (fderiv ℝ (Ψ Z) u), β_dir.1⟫ =
        ⟪lam (Z + σ • β_dir.1) + (2 * μ (Z + σ • β_dir.1)) • u, β_dir.1⟫ := by
    intro Z hZ β_dir hXZ u
    set X' : Vec3 := Z + σ • β_dir.1
    have hβ2 : ⟪β_dir.1, β_dir.1⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp β_dir.2, one_pow]
    have hstep : ∀ s : ℝ,
        Ψ Z (u + s • β_dir.1) - Ψ Z u =
          s * ⟪lam X' + (2 * μ X') • u, β_dir.1⟫ + μ X' * s ^ 2 := by
      intro s
      have hrel : relVelAlpha β_dir.1 u (u + s • β_dir.1) = s := by
        rw [relVelAlpha_def, add_sub_cancel_left, inner_smul_left, hβ2, conj_trivial, mul_one]
      have hp : postVel β_dir.1 u (u + s • β_dir.1) = u + s • β_dir.1 := by
        rw [postVel_def, ← relVelAlpha_def, hrel]
      have hps : postVelStar β_dir.1 u (u + s • β_dir.1) = u := by
        rw [postVelStar_def, ← relVelAlpha_def, hrel, add_sub_cancel_right]
      have hX'_sub : X' - σ • β_dir.1 = Z := add_sub_cancel_right Z (σ • β_dir.1)
      have h1 := (isSummationalInvariantOn_iff.mp hΨ) β_dir X' u (u + s • β_dir.1)
        (hU_sub hXZ) (by rwa [hX'_sub])
      rw [hX'_sub, hp, hps, hform_U X' hXZ (u + s • β_dir.1), hform_U X' hXZ u] at h1
      have hnorm : ‖u + s • β_dir.1‖ ^ 2 = ‖u‖ ^ 2 + 2 * s * ⟪u, β_dir.1⟫ + s ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_add_left,
          inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right, hβ2, real_inner_comm β_dir.1 u]
        simp only [conj_trivial]
        ring
      rw [hnorm, inner_add_right, inner_smul_right] at h1
      rw [inner_add_left, inner_smul_left, conj_trivial]
      linarith
    have hd_lhs : HasDerivAt (fun s : ℝ ↦ Ψ Z (u + s • β_dir.1) - Ψ Z u)
        ⟪rieszVec (fderiv ℝ (Ψ Z) u), β_dir.1⟫ 0 := by
      have hline : HasDerivAt (fun s : ℝ ↦ u + s • β_dir.1) β_dir.1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const β_dir.1 |>.const_add u
      have hf0 : HasFDerivAt (Ψ Z) (innerSL ℝ (rieszVec (fderiv ℝ (Ψ Z) u)))
          (u + (0 : ℝ) • β_dir.1) := by
        simpa using hasFDerivAt_rieszVec (hdiff_vel Z hZ) u
      have hcomp : HasDerivAt (fun s : ℝ ↦ Ψ Z (u + s • β_dir.1))
          ((innerSL ℝ (rieszVec (fderiv ℝ (Ψ Z) u))) β_dir.1) 0 :=
        hf0.comp_hasDerivAt (0 : ℝ) hline
      rw [innerSL_apply_apply] at hcomp
      exact hcomp.sub_const (Ψ Z u)
    have hd_rhs : HasDerivAt
        (fun s : ℝ ↦ s * ⟪lam X' + (2 * μ X') • u, β_dir.1⟫ + μ X' * s ^ 2)
        ⟪lam X' + (2 * μ X') • u, β_dir.1⟫ 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s * ⟪lam X' + (2 * μ X') • u, β_dir.1⟫)
          (1 * ⟪lam X' + (2 * μ X') • u, β_dir.1⟫) 0 :=
        (hasDerivAt_id (0 : ℝ)).mul_const ⟪lam X' + (2 * μ X') • u, β_dir.1⟫
      have h2 : HasDerivAt (fun s : ℝ ↦ μ X' * s ^ 2) (μ X' * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1))) 0 :=
        (hasDerivAt_pow 2 (0 : ℝ)).const_mul (μ X')
      have h12 := h1.add h2
      convert h12 using 1
      ring
    have hfun_eq : (fun s : ℝ ↦ Ψ Z (u + s • β_dir.1) - Ψ Z u) =
        fun s : ℝ ↦ s * ⟪lam X' + (2 * μ X') • u, β_dir.1⟫ + μ X' * s ^ 2 :=
      funext hstep
    rw [hfun_eq] at hd_lhs
    exact hd_lhs.unique hd_rhs
  have hμ_fderiv_zero : ∀ X ∈ U, fderiv ℝ μ X = 0 := by
    intro X hX
    have hμ_diffAt : DifferentiableAt ℝ μ X :=
      (hμ_c2.contDiffAt (hUo.mem_nhds hX)).differentiableAt (by simp)
    have hdir_zero : ∀ w : Metric.sphere (0 : Vec3) 1, fderiv ℝ μ X w.1 = 0 := by
      intro w
      set α₀ : Metric.sphere (0 : Vec3) 1 := orthUnitVec w.1
      have hw_orth : ⟪α₀.1, w.1⟫ = 0 := inner_orthUnitVec w.1
      set Z₀ : Vec3 := X - σ • α₀.1
      have hZ₀ : Z₀ ∈ D := hball X hX α₀
      set Xc : ℝ → Vec3 := fun θ ↦ Z₀ + σ • (greatCircle α₀ w hw_orth θ).1
      have hXc0 : Xc 0 = X := by simp [Xc, Z₀, greatCircle]
      have hXc_deriv0 : HasDerivAt Xc (σ • w.1) 0 := by
        have hgc0 : HasDerivAt (fun t ↦ (greatCircle α₀ w hw_orth t).1) w.1 0 := by
          convert hasDerivAt_greatCircle α₀ w hw_orth 0 using 1
          simp
        exact (hgc0.const_smul σ).const_add Z₀
      have hXc_cont : ContinuousAt Xc 0 := hXc_deriv0.continuousAt
      have hmem : ∀ᶠ θ : ℝ in 𝓝 0, Xc θ ∈ U := by
        refine hXc_cont.eventually ?_
        rw [hXc0]
        exact hUo.mem_nhds hX
      set vZ : Vec3 := rieszVec (fderiv ℝ (Ψ Z₀) w.1) - rieszVec (fderiv ℝ (Ψ Z₀) 0)
      have hvZ_orth : ⟪vZ, α₀.1⟫ = 0 := by
        have h1 := hZ_rel hZ₀ α₀ (by simpa [Xc, Z₀] using hX) w.1
        have h0 := hZ_rel hZ₀ α₀ (by simpa [Xc, Z₀] using hX) 0
        have hsub : Z₀ + σ • α₀.1 = X := sub_add_cancel X (σ • α₀.1)
        rw [hsub] at h1 h0
        simp only [smul_zero, add_zero, inner_add_left, inner_smul_left, conj_trivial] at h1 h0
        rw [real_inner_comm α₀.1 w.1, hw_orth, mul_zero, add_zero] at h1
        dsimp only [vZ]
        rw [inner_sub_left, h1, h0, sub_self]
      have hsin_eq : (fun θ : ℝ ↦ Real.sin θ * ⟪vZ, w.1⟫) =ᶠ[𝓝 0]
          fun θ : ℝ ↦ 2 * μ (Xc θ) * Real.sin θ := by
        filter_upwards [hmem] with θ hθ
        have h1 := hZ_rel hZ₀ (greatCircle α₀ w hw_orth θ) hθ w.1
        have h0 := hZ_rel hZ₀ (greatCircle α₀ w hw_orth θ) hθ 0
        have hdiff : ⟪vZ, (greatCircle α₀ w hw_orth θ).1⟫ =
            2 * μ (Xc θ) * ⟪w.1, (greatCircle α₀ w hw_orth θ).1⟫ := by
          dsimp only [vZ, Xc]
          rw [inner_sub_left, h1, h0]
          simp only [smul_zero, add_zero, inner_add_left, inner_smul_left, conj_trivial]
          ring
        have hlhs : ⟪vZ, (greatCircle α₀ w hw_orth θ).1⟫ = Real.sin θ * ⟪vZ, w.1⟫ := by
          simp [greatCircle, inner_add_right, inner_smul_right, hvZ_orth]
        have hrhs : ⟪w.1, (greatCircle α₀ w hw_orth θ).1⟫ = Real.sin θ := by
          have hw2 : ⟪w.1, w.1⟫ = 1 := by
            rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp w.2, one_pow]
          rw [greatCircle, inner_add_right, inner_smul_right, inner_smul_right,
            real_inner_comm α₀.1 w.1, hw_orth, hw2]
          ring
        rw [hlhs, hrhs] at hdiff
        exact hdiff
      have hμ_comp : HasDerivAt (fun θ : ℝ ↦ μ (Xc θ)) (fderiv ℝ μ X (σ • w.1)) 0 := by
        have hf0 : HasFDerivAt μ (fderiv ℝ μ X) (Xc 0) := by
          rw [hXc0]
          exact hμ_diffAt.hasFDerivAt
        exact hf0.comp_hasDerivAt 0 hXc_deriv0
      have hC_eq : ⟪vZ, w.1⟫ = 2 * μ X := by
        have hd1 : HasDerivAt (fun θ : ℝ ↦ Real.sin θ * ⟪vZ, w.1⟫) ⟪vZ, w.1⟫ 0 := by
          convert (Real.hasDerivAt_sin 0).mul_const ⟪vZ, w.1⟫ using 1
          simp
        have hd2 : HasDerivAt (fun θ : ℝ ↦ 2 * μ (Xc θ) * Real.sin θ) (2 * μ X) 0 := by
          have h2μ : HasDerivAt (fun θ : ℝ ↦ 2 * μ (Xc θ)) (2 * fderiv ℝ μ X (σ • w.1)) 0 :=
            hμ_comp.const_mul 2
          convert h2μ.mul (Real.hasDerivAt_sin 0) using 1
          simp [hXc0]
        exact (hd1.congr_of_eventuallyEq hsin_eq.symm).unique hd2
      have hμ_ev_const : (fun θ : ℝ ↦ μ (Xc θ)) =ᶠ[𝓝 0] fun _ ↦ μ X := by
        have hpi : ∀ᶠ θ : ℝ in 𝓝 0, |θ| < Real.pi / 2 :=
          (continuous_abs.tendsto 0).eventually (gt_mem_nhds (by simp [Real.pi_pos]))
        filter_upwards [hsin_eq, hpi] with θ hθ hlt
        change Real.sin θ * ⟪vZ, w.1⟫ = 2 * μ (Xc θ) * Real.sin θ at hθ
        by_cases hθ0 : θ = 0
        · simp [hθ0, hXc0]
        · have hsin_ne : Real.sin θ ≠ 0 := by
            rcases lt_or_gt_of_ne hθ0 with hneg | hpos
            · have hneg_pi : -Real.pi < θ := by linarith [(abs_lt.mp hlt).1, Real.pi_pos]
              exact (Real.sin_neg_of_neg_of_neg_pi_lt hneg hneg_pi).ne
            · have hlt_pi : θ < Real.pi := by linarith [(abs_lt.mp hlt).2, Real.pi_pos]
              exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi).ne'
          rw [hC_eq] at hθ
          have hsub : (2 * μ (Xc θ) - 2 * μ X) * Real.sin θ = 0 := by linarith
          rcases mul_eq_zero.mp hsub with h1 | h2
          · linarith
          · exact (hsin_ne h2).elim
      have h0_eq : fderiv ℝ μ X (σ • w.1) = 0 :=
        (hμ_comp.congr_of_eventuallyEq hμ_ev_const.symm).unique (hasDerivAt_const 0 (μ X))
      rw [map_smul, smul_eq_mul] at h0_eq
      exact (mul_eq_zero.mp h0_eq).resolve_left hσ.ne'
    ext v
    by_cases hv : v = 0
    · simp [hv]
    · have hne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      set w : Metric.sphere (0 : Vec3) 1 := ⟨‖v‖⁻¹ • v, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ hne]⟩
      have hv_eq : v = ‖v‖ • w.1 := by
        dsimp [w]
        rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
      rw [hv_eq, map_smul, hdir_zero w, smul_zero, zero_apply]
  have hμ_const : ∀ X ∈ U, μ X = μ X₀ := fun X hX ↦
    hUo.is_const_of_fderiv_eq_zero hUconn (hμ_c2.differentiableOn (by simp))
      hμ_fderiv_zero hX hX₀
  have hlam_skew : ∀ X ∈ U, ∀ w₁ w₂ : Vec3,
      (0 : ℝ) * ⟪w₁, w₂⟫ + ⟪w₁, fderiv ℝ lam X w₂⟫ + ⟪w₂, fderiv ℝ lam X w₁⟫ = 0 := by
    intro X hX
    have hDlam_diffAt : DifferentiableAt ℝ (fderiv ℝ lam) X := by
      have hcd : ContDiffOn ℝ 1 (fderivWithin ℝ lam U) U :=
        hlam_c2.fderivWithin hUo.uniqueDiffOn (by norm_num)
      have h1 : ContDiffAt ℝ 1 (fderiv ℝ lam) X := by
        refine (hcd.contDiffAt (hUo.mem_nhds hX)).congr_of_eventuallyEq ?_
        filter_upwards [hUo.mem_nhds hX] with Y hY
        exact (fderivWithin_of_isOpen hUo hY).symm
      exact h1.differentiableAt (by simp)
    have h2nd : ∀ (α₀ w : Metric.sphere (0 : Vec3) 1), ⟪α₀.1, w.1⟫ = 0 →
        σ * ⟪fderiv ℝ (fderiv ℝ lam) X w.1 w.1, α₀.1⟫ +
          2 * ⟪fderiv ℝ lam X w.1, w.1⟫ - ⟪fderiv ℝ lam X α₀.1, α₀.1⟫ = 0 := by
      intro α₀ w hw_orth
      set Z₀ : Vec3 := X - σ • α₀.1
      have hZ₀ : Z₀ ∈ D := hball X hX α₀
      set c₀ : Vec3 := rieszVec (fderiv ℝ (Ψ Z₀) 0)
      set αc : ℝ → Vec3 := fun θ ↦ (greatCircle α₀ w hw_orth θ).1
      set αc' : ℝ → Vec3 := fun θ ↦ -Real.sin θ • α₀.1 + Real.cos θ • w.1
      set Xc : ℝ → Vec3 := fun θ ↦ Z₀ + σ • αc θ
      have hXc0 : Xc 0 = X := by simp [Xc, αc, Z₀, greatCircle]
      have hαc0 : αc 0 = α₀.1 := by simp [αc, greatCircle]
      have hαc'0 : αc' 0 = w.1 := by simp [αc']
      have hαc_deriv : ∀ θ : ℝ, HasDerivAt αc (αc' θ) θ :=
        hasDerivAt_greatCircle α₀ w hw_orth
      have hαc'_deriv0 : HasDerivAt αc' (-α₀.1) 0 := by
        have h1 : HasDerivAt (fun θ : ℝ ↦ -Real.sin θ • α₀.1) ((-Real.cos 0) • α₀.1) 0 := by
          have hs : HasDerivAt (fun θ : ℝ ↦ -Real.sin θ) (-Real.cos 0) 0 :=
            (Real.hasDerivAt_sin 0).neg
          convert hs.smul_const α₀.1 using 1
        have h2 : HasDerivAt (fun θ : ℝ ↦ Real.cos θ • w.1) ((-Real.sin 0) • w.1) 0 :=
          (Real.hasDerivAt_cos 0).smul_const w.1
        convert h1.add h2 using 1
        simp
      have hXc_deriv : ∀ θ : ℝ, HasDerivAt Xc (σ • αc' θ) θ := fun θ ↦
        ((hαc_deriv θ).const_smul σ).const_add Z₀
      have hmem : ∀ᶠ θ : ℝ in 𝓝 0, Xc θ ∈ U := by
        refine (hXc_deriv 0).continuousAt.eventually ?_
        rw [hXc0]
        exact hUo.mem_nhds hX
      have hF_zero : (fun θ : ℝ ↦ ⟪lam (Xc θ) - c₀, αc θ⟫) =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hmem] with θ hθ
        have h0 := hZ_rel hZ₀ (greatCircle α₀ w hw_orth θ) hθ 0
        simp only [smul_zero, add_zero] at h0
        change ⟪lam (Xc θ) - c₀, αc θ⟫ = 0
        rw [inner_sub_left]
        linarith
      have hF0 : ⟪lam X - c₀, α₀.1⟫ = 0 := by
        have h0 := hZ_rel hZ₀ α₀ (by simpa [Z₀] using hX) 0
        have hsub : Z₀ + σ • α₀.1 = X := sub_add_cancel X (σ • α₀.1)
        rw [hsub, smul_zero, add_zero] at h0
        rw [inner_sub_left]
        linarith
      have hF'_zero : (fun θ : ℝ ↦ ⟪lam (Xc θ) - c₀, αc' θ⟫ +
          ⟪fderiv ℝ lam (Xc θ) (σ • αc' θ), αc θ⟫) =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) := by
        have hmem_nhds : ∀ᶠ θ : ℝ in 𝓝 0,
            (fun t : ℝ ↦ ⟪lam (Xc t) - c₀, αc t⟫) =ᶠ[𝓝 θ] fun _ ↦ (0 : ℝ) :=
          hF_zero.eventually_nhds
        filter_upwards [hmem, hmem_nhds] with θ hθ hzero_θ
        have hlam_diffθ : DifferentiableAt ℝ lam (Xc θ) :=
          (hlam_c2.contDiffAt (hUo.mem_nhds hθ)).differentiableAt (by simp)
        have hlam_d : HasDerivAt (fun t ↦ lam (Xc t) - c₀)
            (fderiv ℝ lam (Xc θ) (σ • αc' θ)) θ :=
          (hlam_diffθ.hasFDerivAt.comp_hasDerivAt θ (hXc_deriv θ)).sub_const c₀
        have hprod := hlam_d.inner ℝ (hαc_deriv θ)
        exact (hprod.congr_of_eventuallyEq hzero_θ.symm).unique (hasDerivAt_const θ 0)
      have hd_term1 : HasDerivAt (fun θ : ℝ ↦ ⟪lam (Xc θ) - c₀, αc' θ⟫)
          (⟪lam X - c₀, -α₀.1⟫ + ⟪fderiv ℝ lam X (σ • w.1), w.1⟫) 0 := by
        have hlam_diff0 : DifferentiableAt ℝ lam X :=
          (hlam_c2.contDiffAt (hUo.mem_nhds hX)).differentiableAt (by simp)
        have hf0 : HasFDerivAt lam (fderiv ℝ lam X) (Xc 0) := by
          rw [hXc0]
          exact hlam_diff0.hasFDerivAt
        have hlam_d0 : HasDerivAt (fun θ : ℝ ↦ lam (Xc θ) - c₀)
            (fderiv ℝ lam X (σ • w.1)) 0 := by
          have hc0 := (hf0.comp_hasDerivAt 0 (hXc_deriv 0)).sub_const c₀
          rwa [hαc'0] at hc0
        convert hlam_d0.inner ℝ hαc'_deriv0 using 1
        rw [hXc0, hαc'0]
      have hd_term2 : HasDerivAt (fun θ : ℝ ↦ ⟪fderiv ℝ lam (Xc θ) (σ • αc' θ), αc θ⟫)
          (⟪fderiv ℝ lam X (σ • w.1), w.1⟫ +
            ⟪(fderiv ℝ (fderiv ℝ lam) X (σ • w.1)) (σ • w.1) +
              fderiv ℝ lam X (-(σ • α₀.1)), α₀.1⟫) 0 := by
        have hf0 : HasFDerivAt (fderiv ℝ lam) (fderiv ℝ (fderiv ℝ lam) X) (Xc 0) := by
          rw [hXc0]
          exact hDlam_diffAt.hasFDerivAt
        have hD_comp : HasDerivAt (fun θ : ℝ ↦ fderiv ℝ lam (Xc θ))
            (fderiv ℝ (fderiv ℝ lam) X (σ • w.1)) 0 := by
          have hc0 : HasDerivAt (fun θ : ℝ ↦ fderiv ℝ lam (Xc θ))
              (fderiv ℝ (fderiv ℝ lam) X (σ • αc' 0)) 0 :=
            hf0.comp_hasDerivAt 0 (hXc_deriv 0)
          rwa [hαc'0] at hc0
        have hvec_d : HasDerivAt (fun θ : ℝ ↦ σ • αc' θ) (-(σ • α₀.1)) 0 := by
          convert hαc'_deriv0.const_smul σ using 1
          rw [smul_neg]
        have happ : HasDerivAt (fun θ : ℝ ↦ fderiv ℝ lam (Xc θ) (σ • αc' θ))
            ((fderiv ℝ (fderiv ℝ lam) X (σ • w.1)) (σ • w.1) +
              fderiv ℝ lam X (-(σ • α₀.1))) 0 := by
          convert hD_comp.clm_apply hvec_d using 1
          rw [hXc0, hαc'0]
        convert happ.inner ℝ (hαc_deriv 0) using 1
        rw [hXc0, hαc0, hαc'0]
      have htot : HasDerivAt
          (fun θ : ℝ ↦ ⟪lam (Xc θ) - c₀, αc' θ⟫ + ⟪fderiv ℝ lam (Xc θ) (σ • αc' θ), αc θ⟫)
          ((⟪lam X - c₀, -α₀.1⟫ + ⟪fderiv ℝ lam X (σ • w.1), w.1⟫) +
            (⟪fderiv ℝ lam X (σ • w.1), w.1⟫ +
              ⟪(fderiv ℝ (fderiv ℝ lam) X (σ • w.1)) (σ • w.1) +
                fderiv ℝ lam X (-(σ • α₀.1)), α₀.1⟫)) 0 :=
        hd_term1.add hd_term2
      have heq0 := (htot.congr_of_eventuallyEq hF'_zero.symm).unique (hasDerivAt_const 0 0)
      simp only [map_neg, map_smul, inner_add_left, inner_neg_left, inner_smul_left,
        inner_neg_right, hF0, conj_trivial, smul_apply] at heq0
      have hdiv : σ * (σ * ⟪fderiv ℝ (fderiv ℝ lam) X w.1 w.1, α₀.1⟫ +
          2 * ⟪fderiv ℝ lam X w.1, w.1⟫ - ⟪fderiv ℝ lam X α₀.1, α₀.1⟫) = 0 := by
        linarith
      exact (mul_eq_zero.mp hdiv).resolve_left hσ.ne'
    have hquad_zero : ∀ w : Metric.sphere (0 : Vec3) 1, ⟪w.1, fderiv ℝ lam X w.1⟫ = 0 := by
      intro w
      set α₀ : Metric.sphere (0 : Vec3) 1 := orthUnitVec w.1
      set neg_α₀ : Metric.sphere (0 : Vec3) 1 := ⟨-α₀.1, by
        rw [mem_sphere_zero_iff_norm, norm_neg, mem_sphere_zero_iff_norm.mp α₀.2]⟩
      have hw1 : ⟪α₀.1, w.1⟫ = 0 := inner_orthUnitVec w.1
      have hw2 : ⟪neg_α₀.1, w.1⟫ = 0 := by simp [neg_α₀, inner_neg_left, hw1]
      have hw3 : ⟪w.1, α₀.1⟫ = 0 := by rwa [real_inner_comm]
      have eq1 := h2nd α₀ w hw1
      have eq2 := h2nd neg_α₀ w hw2
      have eq3 := h2nd w α₀ hw3
      have eq4 := h2nd ⟨-w.1, by
        rw [mem_sphere_zero_iff_norm, norm_neg, mem_sphere_zero_iff_norm.mp w.2]⟩ α₀
        (by simp [inner_neg_left, hw3])
      simp only [neg_α₀, map_neg, inner_neg_left, inner_neg_right, neg_neg] at eq2 eq4
      have hrel1 : 2 * ⟪fderiv ℝ lam X w.1, w.1⟫ = ⟪fderiv ℝ lam X α₀.1, α₀.1⟫ := by linarith
      have hrel2 : 2 * ⟪fderiv ℝ lam X α₀.1, α₀.1⟫ = ⟪fderiv ℝ lam X w.1, w.1⟫ := by linarith
      rw [real_inner_comm]
      linarith
    have hvec_zero : ∀ u : Vec3, ⟪u, fderiv ℝ lam X u⟫ = 0 := by
      intro u
      by_cases hu : u = 0
      · simp [hu]
      · have hne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
        set w : Metric.sphere (0 : Vec3) 1 := ⟨‖u‖⁻¹ • u, by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
            inv_mul_cancel₀ hne]⟩
        have hu_eq : u = ‖u‖ • w.1 := by
          dsimp [w]
          rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
        rw [hu_eq, map_smul, inner_smul_left, inner_smul_right, hquad_zero w]
        simp
    intro w₁ w₂
    have hp := hvec_zero (w₁ + w₂)
    have hp1 := hvec_zero w₁
    have hp2 := hvec_zero w₂
    rw [map_add, inner_add_left, inner_add_right, inner_add_right] at hp
    linarith
  obtain ⟨lam₀, ω, hlam_eq⟩ :=
    eq_const_add_linear_crossVec_of_conformalKillingOn hUo hUconn hX₀ hlam_c2 hlam_skew
  refine ⟨lam₀, -ω, μ X₀, β, fun X hX ξ ↦ ?_⟩
  rw [hform_U X hX ξ, hμ_const X hX, hlam_eq X hX, zero_div, zero_smul, sub_zero,
    affineQuadInvariant_def]
  have hneg : crossVec X (-ω) = -crossVec X ω := by
    have h1 := crossVec_smul_right (-1 : ℝ) X ω
    simpa using h1
  rw [hneg, sub_neg_eq_add]

end Papers.arxiv_2312_03183
