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
public import Papers.arxiv_2303_13677.CmcExamples
public import Papers.arxiv_2303_13677.HermitianModel
public import Papers.arxiv_2303_13677.IsotropicLaguerre
public import Papers.arxiv_2303_13677.KenmotsuRepresentation
public import Papers.arxiv_2303_13677.LaguerreExtras
public import Papers.arxiv_2303_13677.SpinorRepresentation
public import Papers.arxiv_2303_13677.SurfaceTheory

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Filter.AtTopBot.Ring
import TauCeti.Analysis.Green.Basic

/-!
# Counterexamples for Source Discrepancies in `arXiv:2303.13677`

This module formalizes compiling counterexamples on genuine geometric objects satisfying all
standing hypotheses of `spinorI3.tex`, witnessing the eight
discrepancies recorded in `README.md#formalization-notes`:

1. `lightcone_positivity_source_counterexample`: strict positivity `> 0` (`spinorI3.tex` L633).
2. `cylinder_limit_source_counterexample`: cylinder limit condition (`spinorI3.tex` L678).
3. `lightlike_vertical_plane_source_counterexample`: lightlike vs. spacelike vertical planes
   (`spinorI3.tex` L693, L700, `I3_isoplane.pdf`).
4. `gauss_map_sign_source_counterexample`: Gauss map sign (`\label{prop:norm}`, L804 vs.
   L856/L988–994).
5. `su101_gl2_source_counterexample`: `GL(2, ℂ)` condition in `\label{eqn:lieAlgebra}` (L941).
6. `spurious_half_representation_counterexample`: spurious outer `1/2` in
   `\label{eqn:representation}` (L1342), `\label{thm:Weierstrass}` (L1447), and
   `\label{thm:Kenmotsu}` (L1488).
7. `sphere_missing_half_counterexample`: omitted `1/2` in the `$h_2 = 0$` sphere equation
   (`spinorI3.tex` L1542).
8. `sphere_missing_translation_constant_counterexample`: omitted translation constant `c ∈ I³`
   in the general `$h_2 = 0$` sphere integration (`spinorI3.tex` L1550).
-/

namespace Papers.arxiv_2303_13677

public section

noncomputable section

open Complex Filter PseudoEuclidean

/-! ### 1. Strict Positivity in Lightcone Characterization (`spinorI3.tex` L633) -/

/-- Counterexample to the strict positivity `> 0` in the lightcone characterization
`(x₁ - s₁)² + (x₂ - s₂)² = ((x₀ - s₀) + (x₃ - s₃))((x₀ - s₀) - (x₃ - s₃)) > 0`
(`spinorI3.tex` L633):
(1) the origin `0 = (0, 0, 0, 0)ᵗ` lies on the origin-centered unit isotropic sphere
`orientedSphereI complementaryNullI` (`2 l = x² + y²`), yet both sides equal `0 ≯ 0`;
(2) for every zero-radius sphere `orientedSphereI c` (`c ∈ I³`), every point `x` on the sphere
has `x₁ = c₁` and `x₂ = c₂`, so `(x₁ - c₁)² + (x₂ - c₂)² = 0 ≯ 0` (including `x = c`), making
the strictly positive locus empty. -/
theorem lightcone_positivity_source_counterexample :
    ((0 : Fin 4 → ℝ) ∈ affineLightCone complementaryNullI ∧
      (0 : Fin 4 → ℝ) ∈ orientedSphereI complementaryNullI ∧
      ((0 : Fin 4 → ℝ) 1 - complementaryNullI 1) ^ 2 +
        ((0 : Fin 4 → ℝ) 2 - complementaryNullI 2) ^ 2 = 0 ∧
      ¬ (0 < (((0 : Fin 4 → ℝ) 0 - complementaryNullI 0) +
          ((0 : Fin 4 → ℝ) 3 - complementaryNullI 3)) *
        (((0 : Fin 4 → ℝ) 0 - complementaryNullI 0) -
          ((0 : Fin 4 → ℝ) 3 - complementaryNullI 3)))) ∧
    (∀ {c : Fin 4 → ℝ}, c ∈ isotropicSpaceSubmodule →
      c ∈ orientedSphereI c ∧
      ∀ x ∈ orientedSphereI c,
        (x 1 - c 1) ^ 2 + (x 2 - c 2) ^ 2 = 0 ∧
        ¬ (0 < ((x 0 - c 0) + (x 3 - c 3)) * ((x 0 - c 0) - (x 3 - c 3)))) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun {c} hc ↦ ⟨?_, fun x hx ↦ ?_⟩⟩
  · rw [mem_affineLightCone_iff, minkowskiInner_apply]; simp
  · rw [mem_unitIsotropicSphere_origin_iff]; exact ⟨isotropicSpaceSubmodule.zero_mem, by simp⟩
  · simp
  · simp
  · exact (mem_orientedSphereI_zero_radius_iff hc c).mpr ⟨hc, rfl, rfl⟩
  · obtain ⟨_, h1, h2⟩ := (mem_orientedSphereI_zero_radius_iff hc x).mp hx
    obtain ⟨_, hcoords⟩ := (mem_orientedSphereI_iff_coords c x).mp hx
    have hzero : (x 1 - c 1) ^ 2 + (x 2 - c 2) ^ 2 = 0 := by simp [h1, h2]
    refine ⟨hzero, ?_⟩
    rw [← hcoords, hzero]
    exact lt_irrefl 0

/-! ### 2. Cylinder Limit Condition (`spinorI3.tex` L678) -/

/-- Counterexample to the condition `r c₀ → R ∈ ℝ_{≥ 0}` (`spinorI3.tex` L678):
(1) for any `r → 0` with `r c₀ → R > 0`, the sphere RHS `2 r (l - c₀)` converges to `-2 R ≠ R`;
(2) for the genuine limit `r(n) = 1 / (n + 1)` and `c₀(n) = -(R / 2) (n + 1)` (`r > 0`,
`c₀ → -∞`), `2 r(n) (l - c₀(n)) → R` whereas `r(n) c₀(n) → -R / 2 ≠ R`. -/
theorem cylinder_limit_source_counterexample {R : ℝ} (hR : 0 < R) (l : ℝ) :
    (∀ r c₀ : ℕ → ℝ,
      Tendsto r atTop (nhds 0) →
      Tendsto (fun n ↦ r n * c₀ n) atTop (nhds R) →
      Tendsto (fun n ↦ 2 * r n * (l - c₀ n)) atTop (nhds (-2 * R)) ∧ -2 * R ≠ R) ∧
    (let r : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℝ)
     let c₀ : ℕ → ℝ := fun n ↦ -((R / 2) * (n + 1 : ℝ))
     (∀ n : ℕ, 0 < r n ∧ c₀ n < 0) ∧
       Tendsto r atTop (nhds 0) ∧
       Tendsto c₀ atTop atBot ∧
       Tendsto (fun n ↦ 2 * r n * (l - c₀ n)) atTop (nhds R) ∧
       Tendsto (fun n ↦ r n * c₀ n) atTop (nhds (-(R / 2))) ∧ -(R / 2) ≠ R) := by
  refine ⟨fun r c₀ hr hrc ↦ ?_, ?_⟩
  · have hlim : Tendsto (fun n ↦ -2 * r n * c₀ n) atTop (nhds (-2 * R)) := by
      have h := hrc.const_mul (-2 : ℝ)
      refine h.congr fun n ↦ ?_
      ring
    refine ⟨tendsto_orientedSphereI_cylinder_limit hr hlim, by linarith⟩
  · dsimp
    let r : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℝ)
    let c₀ : ℕ → ℝ := fun n ↦ -((R / 2) * (n + 1 : ℝ))
    have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ by positivity
    have hc_neg : ∀ n : ℕ, c₀ n < 0 := fun n ↦ by
      dsimp [c₀]; nlinarith [show (0 : ℝ) < (n + 1 : ℝ) by positivity]
    have hr_lim : Tendsto r atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hc_lim : Tendsto c₀ atTop atBot := by
      have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hmul := (tendsto_const_nhds (x := R / 2)).pos_mul_atTop (by linarith) hnat
      exact (Filter.tendsto_neg_atBot_iff.mpr hmul).congr fun n ↦ rfl
    have hprod_eq : ∀ n : ℕ, r n * c₀ n = -(R / 2) := fun n ↦ by
      have hn : (n + 1 : ℝ) ≠ 0 := by positivity
      dsimp [r, c₀]
      field_simp [hn]
    have hneg2_eq : ∀ n : ℕ, -2 * r n * c₀ n = R := fun n ↦ by
      have hn : (n + 1 : ℝ) ≠ 0 := by positivity
      dsimp [r, c₀]
      field_simp [hn]
    refine ⟨fun n ↦ ⟨hr_pos n, hc_neg n⟩, hr_lim, hc_lim,
      tendsto_orientedSphereI_cylinder_limit hr_lim (tendsto_const_nhds.congr fun n ↦
        (hneg2_eq n).symm),
      tendsto_const_nhds.congr fun n ↦ (hprod_eq n).symm, by linarith⟩

/-! ### 3. Lightlike vs. Spacelike Vertical Planes (`L693`, `L700`, `I3_isoplane.pdf`) -/

/-- Counterexample to the claim (`spinorI3.tex` L693, L700, `I3_isoplane.pdf`) that vertical
(lightlike) planes in `I³` are defined by lightlike vectors `g ∈ I³`:
(1) every lightlike `g ∈ I³` (`⟨g, g⟩ = 0`) is a scalar multiple `c • p` of `pointSphereComplexI`,
so `orientedPlaneI g q` collapses to all of `I³` (`q = 0`) or `∅` (`q ≠ 0`) and never equals a
genuine vertical plane such as `orientedPlaneI ![0, 1, 0, 0] 0 = {x ∈ I³ | x₁ = 0}`;
(2) conversely, `gVert := ![0, 1, 0, 0] ∈ I³` is strictly spacelike (`⟨gVert, gVert⟩ = 1 > 0`)
and defines the vertical plane `{x ∈ I³ | x₁ = 0}`. -/
theorem lightlike_vertical_plane_source_counterexample :
    let gVert : Fin 4 → ℝ := ![0, 1, 0, 0]
    (gVert ∈ isotropicSpaceSubmodule ∧ minkowskiInner gVert gVert = 1 ∧
      (∀ x : Fin 4 → ℝ, x ∈ orientedPlaneI gVert 0 ↔ x ∈ isotropicSpaceSubmodule ∧ x 1 = 0) ∧
      (0 : Fin 4 → ℝ) ∈ orientedPlaneI gVert 0 ∧
      gVert ∉ orientedPlaneI gVert 0) ∧
    (∀ g ∈ isotropicSpaceSubmodule, minkowskiInner g g = 0 →
      (∃ c : ℝ, g = c • pointSphereComplexI) ∧
      (∀ q : ℝ, orientedPlaneI g q =
        if q = 0 then (isotropicSpaceSubmodule : Set (Fin 4 → ℝ)) else ∅) ∧
      (∀ q : ℝ, orientedPlaneI g q ≠ orientedPlaneI gVert 0)) := by
  intro gVert
  have hgV_mem : gVert ∈ isotropicSpaceSubmodule := by
    rw [mem_isotropicSpaceSubmodule_iff_coord]; rfl
  have hgV_inner : minkowskiInner gVert gVert = 1 := by
    rw [minkowskiInner_apply]; simp [gVert]
  have hgV_iff : ∀ x : Fin 4 → ℝ,
      x ∈ orientedPlaneI gVert 0 ↔ x ∈ isotropicSpaceSubmodule ∧ x 1 = 0 := fun x ↦ by
    rw [mem_orientedPlaneI_vertical_iff hgV_mem 0 x]
    simp [gVert]
  have h0_mem : (0 : Fin 4 → ℝ) ∈ orientedPlaneI gVert 0 :=
    (hgV_iff 0).mpr ⟨isotropicSpaceSubmodule.zero_mem, rfl⟩
  have hgV_nmem : gVert ∉ orientedPlaneI gVert 0 := by
    intro h
    have h1 := ((hgV_iff gVert).mp h).2
    simp [gVert] at h1
  refine ⟨⟨hgV_mem, hgV_inner, hgV_iff, h0_mem, hgV_nmem⟩, fun g hg_mem hg_null ↦ ?_⟩
  refine ⟨⟨_, eq_smul_pointSphereComplexI_of_mem_isotropicSpace_of_null hg_mem hg_null⟩,
    fun q ↦ orientedPlaneI_of_null_mem_isotropicSpace hg_mem hg_null q, fun q hEq ↦ ?_⟩
  rw [orientedPlaneI_of_null_mem_isotropicSpace hg_mem hg_null q] at hEq
  by_cases hq : q = 0
  · subst hq
    simp only [↓reduceIte] at hEq
    exact hgV_nmem (hEq ▸ hgV_mem)
  · simp only [hq, ↓reduceIte] at hEq
    have h0 : (0 : Fin 4 → ℝ) ∈ (∅ : Set (Fin 4 → ℝ)) := hEq.symm ▸ h0_mem
    exact h0

/-! ### 4. Gauss Map Sign Convention (`prop:norm` / L804 vs. L856 / L988–994) -/

/-- Counterexample on the unit cmc-`1` sphere `sphereSurface 1`: with the negated Gauss map
`ν_neg := -π_I(g)` from `\label{eqn:normalI3}` / `\label{prop:norm}`, all three identities stated
at L856 and L988–994 (`g = ν + p̃`, `dg = dν`, `L = -⟨x_u, ν_u⟩`) fail at `z = 0`, whereas
`isoUnitNormalOfImmersion` (`ν = g_I`) satisfies all three. -/
theorem gauss_map_sign_source_counterexample :
    let x := sphereSurface 1
    let g := lightlikeGaussOfImmersion x
    let νPos := isoUnitNormalOfImmersion x
    let νNeg : ℂ → Fin 4 → ℝ := fun w ↦ -projI (g w)
    g 0 ≠ νNeg 0 + complementaryNullI ∧
      fderiv ℝ g 0 1 ≠ fderiv ℝ νNeg 0 1 ∧
      coeffL x 0 = 1 ∧
      -minkowskiInner (fderiv ℝ x 0 1) (fderiv ℝ νPos 0 1) = 1 ∧
      -minkowskiInner (fderiv ℝ x 0 1) (fderiv ℝ νNeg 0 1) = -1 ∧
      -minkowskiInner (fderiv ℝ x 0 1) (fderiv ℝ νNeg 0 1) ≠ coeffL x 0 := by
  intro x g νPos νNeg
  have hprops := sphereSurface_properties 1
  have hor := hprops.1
  have hx := ((isOrientedConformalImmersionOn_def _ _ _).mp hor).1
  have hmean := hprops.2.1 0
  have hhopf := hprops.2.2.1 0
  have hx_cd : ContDiffOn ℝ 2 x Set.univ := contDiffOn_sphereSurface 1 Set.univ
  have hxd : DifferentiableAt ℝ x 0 :=
    (hx_cd.differentiableOn (by norm_num)).differentiableAt (isOpen_univ.mem_nhds (Set.mem_univ 0))
  have hg1 : ContDiffOn ℝ 1 g Set.univ :=
    contDiffOn_lightlikeGaussOfImmersion hx hx_cd (by norm_num)
  have hg_diff : DifferentiableAt ℝ g 0 :=
    (hg1.differentiableOn one_ne_zero).differentiableAt (isOpen_univ.mem_nhds (Set.mem_univ 0))
  have hνPos1 : ContDiffOn ℝ 1 νPos Set.univ :=
    contDiffOn_isoUnitNormalOfImmersion hx hx_cd (by norm_num)
  have hνPos_diff : DifferentiableAt ℝ νPos 0 :=
    (hνPos1.differentiableOn one_ne_zero).differentiableAt (isOpen_univ.mem_nhds (Set.mem_univ 0))
  have hL_plus_N : coeffL x 0 + coeffN x 0 = 2 := by
    have hm := meanCurv_eq_add_div x (fun w ↦ w.re) 0
    rw [hmean] at hm
    simp at hm
    linarith
  have hL_sub_N : coeffL x 0 - coeffN x 0 = 0 := by
    have hre := congrArg Complex.re hhopf
    simp [hopfCoeff_def] at hre
    linarith
  have hL1 : coeffL x 0 = 1 := by linarith
  have hLMN := coeffLMN_eq_neg_minkowskiInner_fderiv_isoUnitNormal hx (Set.mem_univ (0 : ℂ))
  have hpos_eq : -minkowskiInner (fderiv ℝ x 0 1) (fderiv ℝ νPos 0 1) = 1 := by
    rw [← hLMN.1, hL1]
  have hν_neg_eq : νNeg = fun w ↦ -νPos w := funext fun w ↦ by
    dsimp [νNeg, νPos]
    rw [isoUnitNormalOfImmersion_def]
  have hf_neg : fderiv ℝ νNeg 0 = -fderiv ℝ νPos 0 := by
    rw [hν_neg_eq]
    exact hνPos_diff.hasFDerivAt.neg.fderiv
  have hneg_eq : -minkowskiInner (fderiv ℝ x 0 1) (fderiv ℝ νNeg 0 1) = -1 := by
    rw [hf_neg, neg_apply, minkowskiInner_def, signedInner_neg_right,
      ← minkowskiInner_def, neg_neg]
    linarith [hpos_eq]
  have hf_pos : fderiv ℝ g 0 1 = fderiv ℝ νPos 0 1 := by
    rw [fderiv_lightlikeGaussOfImmersion_eq_fderiv_isoUnitNormal]
  have hf_ne_zero : fderiv ℝ νPos 0 1 ≠ 0 := by
    intro h0
    rw [h0, minkowskiInner_apply] at hpos_eq
    simp at hpos_eq
  have hf_ne : fderiv ℝ g 0 1 ≠ fderiv ℝ νNeg 0 1 := by
    rw [hf_pos, hf_neg, neg_apply]
    intro h
    apply hf_ne_zero
    have h2 : (2 : ℝ) • fderiv ℝ νPos 0 1 = 0 := by
      ext i
      have hi := congrFun h i
      simp only [Pi.neg_apply] at hi
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linarith
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hg_ne : g 0 ≠ νNeg 0 + complementaryNullI := by
    have hg_add := lightlikeGaussOfImmersion_eq_isoUnitNormal_add x 0
    have hg0_eq : g 0 = spinorGauss 1 := by
      have h1eq : (fun w : ℂ ↦ ((1 : ℝ) : ℂ) * Complex.exp w) = Complex.exp := by
        ext w; simp
      have h0eq : (0 : ℂ → ℂ) = fun _ ↦ (0 : ℂ) := rfl
      have hk := kenmotsu_representation_of_xZ_eq (H := 1) isOpen_univ hx_cd
        (fun z _ ↦ sphereSurface_mem_isotropicSpace 1 z)
        Complex.differentiable_exp.differentiableOn (differentiableOn_const (c := (0 : ℂ)))
        Complex.differentiable_exp.differentiableOn (fun z _ ↦ Complex.exp_ne_zero z)
        (fun z _ ↦ by simp [(Complex.hasDerivAt_exp z).deriv])
        (fun z _ ↦ by simpa [h1eq, h0eq] using xZ_sphereSurface 1 z)
      have hgk := hk.2.2.2.2.1 0 (Set.mem_univ 0)
      simpa [Complex.exp_zero] using hgk
    intro heq
    have h1 := congrFun (hg_add.symm.trans heq) 1
    simp only [Pi.add_apply] at h1
    have hcancel : isoUnitNormalOfImmersion x 0 1 = νNeg 0 1 := add_right_cancel h1
    have hνpos1 : isoUnitNormalOfImmersion x 0 1 = projI (g 0) 1 := by
      rw [isoUnitNormalOfImmersion_def]
    have hνneg1 : νNeg 0 1 = -projI (g 0) 1 := rfl
    rw [hνpos1, hνneg1, projI_one_coord, hg0_eq] at hcancel
    simp only [spinorGauss_def, Matrix.cons_val_one, Complex.one_re] at hcancel
    norm_num at hcancel
  exact ⟨hg_ne, hf_ne, hL1, hpos_eq, hneg_eq, by linarith⟩

/-! ### 5. `GL(2, ℂ)` Invertibility Condition in `su(1, 0, 1)` (`eqn:lieAlgebra` / L941) -/

/-- Counterexample to the condition `A ∈ GL(2, ℂ)` in `\label{eqn:lieAlgebra}`
(`spinorI3.tex` L941): elements of `su(1, 0, 1)` of the form `[[0, z], [0, 0]]` (`a = 0`, L942)
have determinant `0` and are therefore singular (`¬ IsUnit`), including the zero matrix
`0 ∈ su(1, 0, 1)` and `[[0, 1], [0, 0]] ∈ su(1, 0, 1)`. -/
theorem su101_gl2_source_counterexample :
    (0 : Matrix (Fin 2) (Fin 2) ℂ) ∈ su101 ∧
      (0 : Matrix (Fin 2) (Fin 2) ℂ).det = 0 ∧
      ¬ IsUnit (0 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      Matrix.of ![![(0 : ℂ), 1], ![0, 0]] ∈ su101 ∧
      (Matrix.of ![![(0 : ℂ), 1], ![0, 0]]).det = 0 ∧
      ¬ IsUnit (Matrix.of ![![(0 : ℂ), 1], ![0, 0]]) ∧
      ∀ z : ℂ, Matrix.of ![![(0 : ℂ), z], ![0, 0]] ∈ su101 ∧
        (Matrix.of ![![(0 : ℂ), z], ![0, 0]]).det = 0 ∧
        ¬ IsUnit (Matrix.of ![![(0 : ℂ), z], ![0, 0]]) := by
  have hgen : ∀ z : ℂ, Matrix.of ![![(0 : ℂ), z], ![0, 0]] ∈ su101 ∧
      (Matrix.of ![![(0 : ℂ), z], ![0, 0]]).det = 0 ∧
      ¬ IsUnit (Matrix.of ![![(0 : ℂ), z], ![0, 0]]) := fun z ↦ by
    refine ⟨(mem_su101_iff).mpr ⟨0, z, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩,
      by simp [Matrix.det_fin_two], fun hu ↦ ?_⟩
    obtain ⟨u, hu_eq⟩ := hu
    have hdet := congrArg Matrix.det u.val_inv
    rw [Matrix.det_mul, hu_eq, Matrix.det_one] at hdet
    simp [Matrix.det_fin_two] at hdet
  refine ⟨su101.zero_mem, Matrix.det_zero, not_isUnit_zero,
    (hgen 1).1, (hgen 1).2.1, (hgen 1).2.2, hgen⟩

/-! ### 6. Spurious Outer `1/2` in Representation Formulas (`L1342`, `L1447`, `L1488`) -/

/-- Counterexample to the spurious outer `1/2` in `\label{eqn:representation}` (`thm:spinor`),
and `\label{thm:Kenmotsu}`:
(1) on `flatModelX` (`α = 1`, `β = 0`), multiplying `reLineIntegral` by `1/2` halves the
immersion and yields metric `1/4 ≠ 1 = |α|⁴`;
(2) on `cylinderSurface 1` (`H = 1`, `ω = 1`, `h₁ = h₂ = z`), multiplying `reLineIntegral` by
`1/2` doubles the mean curvature to `2 ≠ 1 = H`. -/
theorem spurious_half_representation_counterexample :
    let xHalf : ℂ → Fin 4 → ℝ := fun z i ↦
      (2 : ℝ)⁻¹ * reLineIntegral 0 (spinorIntegrand (fun _ ↦ 1) (fun _ ↦ 0)) z i
    let cylHalf : ℂ → Fin 4 → ℝ := fun z i ↦
      (2 : ℝ)⁻¹ * reLineIntegral 0 (kenmotsuIntegrand id id (fun _ ↦ 1)) z i
    xHalf 1 1 = 1 / 2 ∧ flatModelX 1 1 = 1 ∧ xHalf 1 1 ≠ flatModelX 1 1 ∧
      minkowskiInner (fderiv ℝ xHalf 0 1) (fderiv ℝ xHalf 0 1) = 1 / 4 ∧
      cylHalf 1 0 = 1 / 2 ∧ cylinderSurface 1 1 0 = 1 ∧ cylHalf 1 0 ≠ cylinderSurface 1 1 0 ∧
      meanCurv cylHalf (fun _ ↦ -Real.log 2) 0 = 2 := by
  intro xHalf cylHalf
  have hflat_int : ∀ z : ℂ, ∀ i : Fin 4,
      reLineIntegral 0 (spinorIntegrand (fun _ ↦ 1) (fun _ ↦ 0)) z i = flatModelX z i := by
    intro z i
    have hxz : (fun w ↦ (2 : ℂ) • xZ flatModelX w) =
        spinorIntegrand (fun _ ↦ 1) (fun _ ↦ 0) := by
      ext w j
      rw [Pi.smul_apply, smul_eq_mul, xZ_flatModelX, spinorIntegrand_def]
      fin_cases j <;> simp; ring
    have hx := eq_add_reLineIntegral_of_xZ isOpen_univ (convex_univ.starConvex (Set.mem_univ 0))
      ((contDiffOn_flatModelX Set.univ).of_le (by norm_num)) (Set.mem_univ z) i
    rw [hxz, show flatModelX 0 i = 0 by fin_cases i <;> simp, zero_add] at hx
    exact hx.symm
  have hcyl_int : ∀ z : ℂ, ∀ i : Fin 4,
      reLineIntegral 0 (kenmotsuIntegrand id id (fun _ ↦ 1)) z i = cylinderSurface 1 z i := by
    intro z i
    have hxz : (fun w ↦ (2 : ℂ) • xZ (cylinderSurface 1) w) =
        kenmotsuIntegrand id id (fun _ ↦ 1) := by
      ext w j
      have h := congrArg (fun v : Fin 4 → ℂ ↦ (2 : ℂ) * v j) (xZ_cylinderSurface 1 w)
      simp only [Pi.smul_apply, smul_eq_mul] at h ⊢
      rw [h, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul,
        kenmotsuIntegrand_def, kenmotsuIntegrand_def]
      fin_cases j <;> simp
    have hx := eq_add_reLineIntegral_of_xZ isOpen_univ (convex_univ.starConvex (Set.mem_univ 0))
      ((contDiffOn_cylinderSurface 1 Set.univ).of_le (by norm_num)) (Set.mem_univ z) i
    rw [hxz, show cylinderSurface 1 0 i = 0 by fin_cases i <;> simp [cylinderSurface_def],
      zero_add] at hx
    exact hx.symm
  have hxHalf_eq : xHalf = fun z ↦ (2 : ℝ)⁻¹ • flatModelX z := by
    ext z i; dsimp [xHalf]; rw [hflat_int z i]
  have hcylHalf_eq : cylHalf = fun z ↦ (2 : ℝ)⁻¹ • cylinderSurface 1 z := by
    ext z i; dsimp [cylHalf]; rw [hcyl_int z i]
  have hxHalf_deriv : fderiv ℝ xHalf 0 1 = ![0, 1 / 2, 0, 0] := by
    have heq : xHalf = fun z ↦ ![(0 : ℝ), z.re / 2, z.im / 2, 0] := by
      ext z i; rw [hxHalf_eq]; fin_cases i <;> simp [flatModelX_def] <;> ring
    have hfd : HasFDerivAt xHalf
        (ContinuousLinearMap.pi ![0, (1 / 2 : ℝ) • Complex.reCLM,
          (1 / 2 : ℝ) • Complex.imCLM, 0]) 0 := by
      rw [heq, hasFDerivAt_pi]
      intro i; fin_cases i
      · exact hasFDerivAt_const (0 : ℝ) 0
      · dsimp
        exact (Complex.reCLM.hasFDerivAt.const_smul (1 / 2 : ℝ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun w ↦ by simp [div_eq_mul_inv, mul_comm])
      · dsimp
        exact (Complex.imCLM.hasFDerivAt.const_smul (1 / 2 : ℝ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun w ↦ by simp [div_eq_mul_inv, mul_comm])
      · exact hasFDerivAt_const (0 : ℝ) 0
    rw [hfd.fderiv]
    ext i; fin_cases i <;> simp [one_div]
  have hcyl_sp : IsOrientedConformalImmersionOn cylHalf (fun _ ↦ -Real.log 2) Set.univ ∧
      meanCurv cylHalf (fun _ ↦ -Real.log 2) 0 = 2 := by
    have hcyl_cd : ContDiffOn ℝ 2 cylHalf Set.univ := by
      rw [hcylHalf_eq]; exact (contDiffOn_cylinderSurface 1 Set.univ).const_smul (2 : ℝ)⁻¹
    have hcyl_mem : ∀ z ∈ (Set.univ : Set ℂ), cylHalf z ∈ isotropicSpaceSubmodule := fun z _ ↦ by
      rw [hcylHalf_eq]
      exact isotropicSpaceSubmodule.smul_mem _ (cylinderSurface_mem_isotropicSpace 1 z)
    have hxz : ∀ z ∈ (Set.univ : Set ℂ),
        xZ cylHalf z = (2 : ℂ)⁻¹ • kenmotsuIntegrand (fun w ↦ (2 : ℂ) * (w / 2))
          (fun w ↦ (2 : ℂ) * (w / 2)) (fun _ ↦ (1 / 2 : ℂ)) z := fun z _ ↦ by
      have hd_cyl : DifferentiableAt ℝ (cylinderSurface 1) z :=
        ((contDiffOn_cylinderSurface 1 Set.univ).differentiableOn (by norm_num)).differentiableAt
          (isOpen_univ.mem_nhds (Set.mem_univ z))
      have hd_half : DifferentiableAt ℝ cylHalf z := by
        rw [hcylHalf_eq]; exact hd_cyl.const_smul (2 : ℝ)⁻¹
      have hfd : fderiv ℝ cylHalf z = (2 : ℝ)⁻¹ • fderiv ℝ (cylinderSurface 1) z := by
        rw [hcylHalf_eq]; exact fderiv_const_smul hd_cyl (2 : ℝ)⁻¹
      have hxz0 := xZ_cylinderSurface 1 z
      ext i
      rw [xZ_apply cylHalf hd_half i, hfd]
      simp only [smul_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
        Complex.ofReal_inv, Complex.ofReal_ofNat]
      have hpi := congrArg (· i) hxz0
      rw [xZ_apply (cylinderSurface 1) hd_cyl i] at hpi
      simp only [Pi.smul_apply, smul_eq_mul] at hpi
      have hscaled : (2 : ℂ)⁻¹ *
            ((2 : ℂ)⁻¹ * (fderiv ℝ (cylinderSurface 1) z 1 i : ℂ) -
              I * ((2 : ℂ)⁻¹ * (fderiv ℝ (cylinderSurface 1) z Complex.I i : ℂ))) =
          (2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹ * kenmotsuIntegrand (fun w ↦ ((1 : ℝ) : ℂ) * w)
            (fun w ↦ ((1 : ℝ) : ℂ) * w) (fun _ ↦ 1) z i) := by
        calc (2 : ℂ)⁻¹ *
              ((2 : ℂ)⁻¹ * (fderiv ℝ (cylinderSurface 1) z 1 i : ℂ) -
                I * ((2 : ℂ)⁻¹ * (fderiv ℝ (cylinderSurface 1) z Complex.I i : ℂ)))
            = (2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹ * ((fderiv ℝ (cylinderSurface 1) z 1 i : ℂ) -
                I * (fderiv ℝ (cylinderSurface 1) z Complex.I i : ℂ))) := by ring
          _ = (2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹ * kenmotsuIntegrand (fun w ↦ ((1 : ℝ) : ℂ) * w)
                (fun w ↦ ((1 : ℝ) : ℂ) * w) (fun _ ↦ 1) z i) := by rw [← hpi]
      rw [hscaled, kenmotsuIntegrand_def, kenmotsuIntegrand_def]
      fin_cases i <;> simp <;> ring
    have hh_hol : DifferentiableOn ℂ (fun w : ℂ ↦ (2 : ℂ) * (w / 2)) Set.univ :=
      ((differentiable_id.div_const 2).const_mul 2).differentiableOn
    have hh_eq : ∀ z ∈ (Set.univ : Set ℂ),
        deriv (fun w : ℂ ↦ (2 : ℂ) * (w / 2)) z = (2 : ℝ) * (1 / 2 : ℂ) := fun z _ ↦ by
      have : (fun w : ℂ ↦ (2 : ℂ) * (w / 2)) = id := funext fun w ↦ by
        dsimp [id]; ring
      rw [this]; simp
    have hres := kenmotsu_representation_of_xZ_eq isOpen_univ hcyl_cd hcyl_mem
      hh_hol hh_hol (differentiableOn_const (c := (1 / 2 : ℂ))) (fun _ _ ↦ by norm_num) hh_eq hxz
    have hσ : (fun w : ℂ ↦ Real.log (Complex.normSq (1 / 2 : ℂ)) / 2) = fun _ ↦ -Real.log 2 := by
      ext w
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.normSq_ofReal,
        show (1 / 2 : ℝ) * (1 / 2 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, Real.log_zpow]
      push_cast; ring
    rw [hσ] at hres
    exact ⟨hres.1, hres.2.2.2.2.2.1 0 (Set.mem_univ 0)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hcyl_sp.2⟩
  · rw [hxHalf_eq]; simp [flatModelX_def]
  · simp
  · rw [hxHalf_eq]; simp [flatModelX_def]
  · rw [hxHalf_deriv, minkowskiInner_apply]; norm_num
  · rw [hcylHalf_eq]; simp [cylinderSurface_def]
  · simp [cylinderSurface_def]
  · rw [hcylHalf_eq]; simp [cylinderSurface_def]

/-! ### 7. Missing `1/2` Factor in the `$h_2 = 0$` Sphere Equation (`L1542`) -/

/-- Counterexample on `sphereSurface 1` (`H = 1`, `ω = exp`, `h₁ = exp`, `h₂ = 0`): the display
`x_z dz = (\bar{h}_1, 1, -i) ω` at `spinorI3.tex` L1542 omits the factor `1/2` (`xZ = 1/2 ≠ 1` in
coordinate `1` at `z = 0`). -/
theorem sphere_missing_half_counterexample :
    xZ (sphereSurface 1) 0 1 = (2 : ℂ)⁻¹ ∧
      kenmotsuIntegrand Complex.exp 0 Complex.exp 0 1 = 1 ∧
      xZ (sphereSurface 1) 0 ≠ kenmotsuIntegrand Complex.exp 0 Complex.exp 0 := by
  have hxz := congrArg (· 1) (xZ_sphereSurface 1 0)
  simp only [Pi.smul_apply, smul_eq_mul, kenmotsuIntegrand_one, Complex.exp_zero, mul_one] at hxz
  have hk1 : kenmotsuIntegrand Complex.exp 0 Complex.exp 0 1 = 1 := by
    simp [kenmotsuIntegrand_one]
  refine ⟨hxz, hk1, fun h ↦ ?_⟩
  have h1 := congrArg (· 1) h
  rw [hxz, hk1] at h1
  norm_num at h1

/-! ### 8. Omitted Translation Constant `c ∈ I³` in General Sphere Integration (`L1550`) -/

/-- Counterexample to the omitted additive integration constant `c ∈ I³` in the general
`h₂ = 0` sphere formula `x = (1/(2H))(|h₁|², 2 Re h₁, 2 Im h₁)` (`spinorI3.tex` L1550):
for `c := (1, 0, 0, 1)ᵗ ∈ I³`, `shiftedSphere := fun z ↦ c + sphereSurface 1 z` satisfies
`x_z = (1/2) kenmotsuIntegrand exp 0 exp` (`H = 1`, `Q = 0`), lies on the translated sphere
`orientedSphereI (c + complementaryNullI)`, and misses the origin-anchored sphere
`orientedSphereI complementaryNullI` at `z = 0`. -/
theorem sphere_missing_translation_constant_counterexample :
    let c : Fin 4 → ℝ := ![1, 0, 0, 1]
    let shiftedSphere : ℂ → Fin 4 → ℝ := fun z ↦ c + sphereSurface 1 z
    c ∈ isotropicSpaceSubmodule ∧
      ContDiffOn ℝ 2 shiftedSphere Set.univ ∧
      (∀ z : ℂ, shiftedSphere z ∈ isotropicSpaceSubmodule) ∧
      (∀ z : ℂ, xZ shiftedSphere z =
        (2 : ℂ)⁻¹ • kenmotsuIntegrand Complex.exp 0 Complex.exp z) ∧
      IsOrientedConformalImmersionOn shiftedSphere (fun w ↦ w.re) Set.univ ∧
      (∀ z : ℂ, meanCurv shiftedSphere (fun w ↦ w.re) z = 1) ∧
      (∀ z : ℂ, hopfCoeff shiftedSphere z = 0) ∧
      (∀ z : ℂ, shiftedSphere z ∈ orientedSphereI (c + (1 / (1 : ℝ)) • complementaryNullI)) ∧
      shiftedSphere 0 ∉ orientedSphereI ((1 / (1 : ℝ)) • complementaryNullI) := by
  intro c shiftedSphere
  have hcI : c ∈ isotropicSpaceSubmodule := by
    rw [mem_isotropicSpaceSubmodule_iff_coord]; rfl
  have hsh_cd : ContDiffOn ℝ 2 shiftedSphere Set.univ :=
    contDiffOn_const.add (contDiffOn_sphereSurface 1 Set.univ)
  have hsh_mem : ∀ z : ℂ, shiftedSphere z ∈ isotropicSpaceSubmodule := fun z ↦
    add_mem hcI (sphereSurface_mem_isotropicSpace 1 z)
  have hxz : ∀ z : ℂ, xZ shiftedSphere z =
      (2 : ℂ)⁻¹ • kenmotsuIntegrand Complex.exp 0 Complex.exp z := fun z ↦ by
    have hsp := contDiffOn_sphereSurface 1 Set.univ
    have hxd_sp : DifferentiableAt ℝ (sphereSurface 1) z :=
      (hsp.differentiableOn (by norm_num)).differentiableAt (isOpen_univ.mem_nhds (Set.mem_univ z))
    have hxd_sh : DifferentiableAt ℝ shiftedSphere z :=
      (hsh_cd.differentiableOn (by norm_num)).differentiableAt
        (isOpen_univ.mem_nhds (Set.mem_univ z))
    have hfd : fderiv ℝ shiftedSphere z = fderiv ℝ (sphereSurface 1) z := by
      have hconst := hasFDerivAt_const (𝕜 := ℝ) c z
      exact (hconst.add hxd_sp.hasFDerivAt).fderiv.trans (by simp)
    have h1 : (fun w : ℂ ↦ ((1 : ℝ) : ℂ) * Complex.exp w) = Complex.exp := by
      ext w; simp
    have hx0 := xZ_sphereSurface 1 z
    rw [h1] at hx0
    rw [← hx0]
    ext i
    rw [xZ_apply shiftedSphere hxd_sh i, xZ_apply (sphereSurface 1) hxd_sp i, hfd]
  have hh_eq : ∀ z ∈ (Set.univ : Set ℂ),
      deriv Complex.exp z = ((1 : ℝ) : ℂ) * Complex.exp z := fun z _ ↦ by
    simp [(Complex.hasDerivAt_exp z).deriv]
  have hcls := generalSphereSurface_classification (H := 1) one_ne_zero isOpen_univ
    isPreconnected_univ hsh_cd (fun z _ ↦ hsh_mem z)
    Complex.differentiable_exp.differentiableOn Complex.differentiable_exp.differentiableOn
    (fun z _ ↦ Complex.exp_ne_zero z) hh_eq (fun z _ ↦ hxz z)
  have hσ_eq : (fun w : ℂ ↦ Real.log (Complex.normSq (Complex.exp w)) / 2) = fun w ↦ w.re := by
    ext w
    rw [Complex.normSq_apply]
    simp only [Complex.exp_re, Complex.exp_im]
    calc Real.log (Real.exp w.re * Real.cos w.im * (Real.exp w.re * Real.cos w.im) +
          Real.exp w.re * Real.sin w.im * (Real.exp w.re * Real.sin w.im)) / 2
        = Real.log (Real.exp w.re ^ 2 * (Real.cos w.im ^ 2 + Real.sin w.im ^ 2)) / 2 := by
          ring_nf
      _ = w.re := by
          rw [Real.cos_sq_add_sin_sq, mul_one, ← Real.exp_nat_mul, Real.log_exp]
          push_cast; ring
  rw [hσ_eq] at hcls
  have hsph_mem : ∀ z : ℂ,
      shiftedSphere z ∈ orientedSphereI (c + (1 / (1 : ℝ)) • complementaryNullI) := fun z ↦ by
    rw [mem_orientedSphereI_center_radius_iff hcI (1 / (1 : ℝ))]
    refine ⟨hsh_mem z, ?_⟩
    have hs := sphereSurface_mem_orientedSphereI one_ne_zero z
    rw [← zero_add ((1 / (1 : ℝ)) • complementaryNullI),
      mem_orientedSphereI_center_radius_iff isotropicSpaceSubmodule.zero_mem (1 / (1 : ℝ))] at hs
    simpa [shiftedSphere] using hs.2
  have hsph_nmem : shiftedSphere 0 ∉ orientedSphereI ((1 / (1 : ℝ)) • complementaryNullI) := by
    intro h
    rw [one_div_one, one_smul, mem_unitIsotropicSphere_origin_iff] at h
    have hcoord := h.2
    simp [shiftedSphere, c, sphereSurface_def] at hcoord
    norm_num at hcoord
  refine ⟨hcI, hsh_cd, hsh_mem, hxz, hcls.1, fun z ↦ hcls.2.1 z (Set.mem_univ z),
    fun z ↦ hcls.2.2.1 z (Set.mem_univ z), hsph_mem, hsph_nmem⟩

end

end

end Papers.arxiv_2303_13677
