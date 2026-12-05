module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Reichle, Jeremias Arf, Bernd
   Simeon, Sven Klinkel, "Smooth multi-patch scaled boundary isogeometric analysis for
   Kirchhoff-Love shells", arXiv:2304.05857 (v1), https://arxiv.org/abs/2304.05857. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.AnalysisSuitableG1
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Convex.Star
public import Papers.arxiv_2304_05857.ScaledBoundary

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quasi AS-$G^1$ Scaled Boundary Patch Coupling and Trimmed Multi-Block Geometries

Formalization of Section 4.1 (Definition 1, Lemma 1, Remark 1) and Section 4.2 (non-star-shaped
multi-block domains, straight-interface coupling, NURBS knot-insertion trimming, Algorithm 1, and
Fig. 8 perforated square) of Reichle, Arf, Simeon, and Klinkel, *Smooth multi-patch scaled
boundary isogeometric analysis for Kirchhoff-Love shells* (`arXiv:2304.05857v1`), under standard
Lean axioms.

## Main declarations

* `sbLeftPatch`, `sbRightPatch`, `sbLeftPatchAffine`, `sbRightPatchAffine`, `IsMultiPatchASG1`,
  `IsMultiPatchQuasiASG1`, `sbOsculatingBilinearRight`, `sbOsculatingBilinearLeft`.
* `sbParamAffine_jet_eq_osculatingBilinear`, `sbParam_sub_osculatingBilinear_isLittleO`,
  `lemma_quasi_ASG1_sbParamAffine`, `lemma_quasi_ASG1_sbParam`,
  `lemma_quasi_ASG1_sbParamAffine_via_bilinear`, `isAnalysisSuitableG1_sbParamAffine`,
  `c1_gluing_of_sbParam`, `exists_curved_sb_quasi_ASG1_witness`.
* `starConvex_sbParam_image`, `starConvex_iUnion_sbParam`, `sbBlockLeftPatch`,
  `sbBlockRightPatch`, `satisfiesASG1Gluing_sbBlock_straight_interface`,
  `isAnalysisSuitableG1_sbBlock_straight_interface`, `boehmNurbsRefinedPoint`,
  `clampedNurbsCurve_insertKnot_eq`, `exists_clampedNurbsCurve_insertKnot`,
  `IsValidSBTrimmingPartition`, `isValidSBTrimmingPartition_interBlock_asg1`,
  `isValidSBTrimmingPartition_interBlock_full_asg1`.
* `puncturedSquare`, `not_starConvex_puncturedSquare`, `puncturedSquare_starBlock_cover`,
  `puncturedSquare_blocks_starConvex`, `puncturedSquare_isValidSBTrimmingPartition`,
  `puncturedSquare_interBlock_asg1`.

## Source correspondence

`Manuscript.tex` (`arXiv:2304.05857v1`):
* Sec. 3 (Remark 1, L331–333) & Sec. 4.1 (Def. 1, `eq:ASG1_cond`, L689–699): `sbLeftPatch`,
  `sbRightPatch`, `sbLeftPatchAffine`, `sbRightPatchAffine`, `IsMultiPatchASG1`,
  `IsMultiPatchQuasiASG1`.
* Sec. 4.1 (Lemma 1, `\label{Lemma:quasi_ASG1}`, L755–764): `sbOsculatingBilinearRight`,
  `sbOsculatingBilinearLeft`, `sbParamAffine_jet_eq_osculatingBilinear`,
  `sbParam_sub_osculatingBilinear_isLittleO`, `lemma_quasi_ASG1_sbParamAffine`,
  `lemma_quasi_ASG1_sbParam`, `lemma_quasi_ASG1_sbParamAffine_via_bilinear`,
  `isAnalysisSuitableG1_sbParamAffine`, `c1_gluing_of_sbParam`,
  `exists_curved_sb_quasi_ASG1_witness`.
* Sec. 4.2 (L766–893, Fig. 8, Alg. 1 `\label{alg:cap}`/`\label{Algo}`):
  `starConvex_sbParam_image`, `starConvex_iUnion_sbParam`, `sbBlockLeftPatch`,
  `sbBlockRightPatch`, `satisfiesASG1Gluing_sbBlock_straight_interface`,
  `isAnalysisSuitableG1_sbBlock_straight_interface`, `clampedNurbsCurve_insertKnot_eq`,
  `IsValidSBTrimmingPartition`, `isValidSBTrimmingPartition_interBlock_asg1`, `puncturedSquare`,
  `not_starConvex_puncturedSquare`, `puncturedSquare_starBlock_cover`,
  `puncturedSquare_blocks_starConvex`, `puncturedSquare_interBlock_asg1`.
-/

@[expose] public section

namespace Papers.arxiv_2304_05857

/-! ### 1. Two-Patch and Multi-Patch AS-$G^1$ Definitions for Scaled Boundary Maps -/

section PatchPair

variable (z₀ : EuclideanSpace ℝ (Fin 2)) (γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2))

/-- Shifted left scaled boundary patch map `sbParam z₀ γ₁ (ζ + 1, ξ)` on `[-1, 0] × [0, 1]`. -/
def sbLeftPatch (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := sbParam z₀ γ₁ (q.1 + 1, q.2)
theorem sbLeftPatch_def : sbLeftPatch z₀ γ₁ = fun q ↦ sbParam z₀ γ₁ (q.1 + 1, q.2) := rfl
@[simp, grind =] theorem sbLeftPatch_apply (q : ℝ × ℝ) :
    sbLeftPatch z₀ γ₁ q = sbParam z₀ γ₁ (q.1 + 1, q.2) := rfl

/-- Right scaled boundary patch map `sbParam z₀ γ₂ (ζ, ξ)` on `[0, 1]²`. -/
def sbRightPatch (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := sbParam z₀ γ₂ q
theorem sbRightPatch_def : sbRightPatch z₀ γ₂ = fun q ↦ sbParam z₀ γ₂ q := rfl
@[simp, grind =] theorem sbRightPatch_apply (q : ℝ × ℝ) :
    sbRightPatch z₀ γ₂ q = sbParam z₀ γ₂ q := rfl

/-- Shifted left affine-radial scaled boundary patch `sbParamAffine z₀ γ₁ c₁ c₂ (ζ + 1, ξ)`. -/
def sbLeftPatchAffine (c₁ c₂ : ℝ) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  sbParamAffine z₀ γ₁ c₁ c₂ (q.1 + 1, q.2)
theorem sbLeftPatchAffine_def (c₁ c₂ : ℝ) :
    sbLeftPatchAffine z₀ γ₁ c₁ c₂ = fun q ↦ sbParamAffine z₀ γ₁ c₁ c₂ (q.1 + 1, q.2) := rfl
@[simp, grind =] theorem sbLeftPatchAffine_apply (c₁ c₂ : ℝ) (q : ℝ × ℝ) :
    sbLeftPatchAffine z₀ γ₁ c₁ c₂ q = sbParamAffine z₀ γ₁ c₁ c₂ (q.1 + 1, q.2) := rfl

/-- Right affine-radial scaled boundary patch `sbParamAffine z₀ γ₂ c₁ c₂ (ζ, ξ)`. -/
def sbRightPatchAffine (c₁ c₂ : ℝ) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  sbParamAffine z₀ γ₂ c₁ c₂ q
theorem sbRightPatchAffine_def (c₁ c₂ : ℝ) :
    sbRightPatchAffine z₀ γ₂ c₁ c₂ = fun q ↦ sbParamAffine z₀ γ₂ c₁ c₂ q := rfl
@[simp, grind =] theorem sbRightPatchAffine_apply (c₁ c₂ : ℝ) (q : ℝ × ℝ) :
    sbRightPatchAffine z₀ γ₂ c₁ c₂ q = sbParamAffine z₀ γ₂ c₁ c₂ q := rfl

/-- Setting `c₁ = 1` and `c₂ = 0` recovers `sbLeftPatch` from `sbLeftPatchAffine`. -/
theorem sbLeftPatchAffine_one_zero : sbLeftPatchAffine z₀ γ₁ 1 0 = sbLeftPatch z₀ γ₁ := by
  ext q; simp [sbLeftPatchAffine_apply, sbLeftPatch_apply]

/-- Setting `c₁ = 1` and `c₂ = 0` recovers `sbRightPatch` from `sbRightPatchAffine`. -/
theorem sbRightPatchAffine_one_zero : sbRightPatchAffine z₀ γ₂ 1 0 = sbRightPatch z₀ γ₂ := by
  ext q; simp [sbRightPatchAffine_apply, sbRightPatch_apply]

end PatchPair

section MultiPatchASG1

variable {ι : Type*} (F : ι → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (adj : ι → ι → Prop)

/-- Multi-patch AS-$G^1$: every adjacent pair `(k, l)` satisfies `IsAnalysisSuitableG1`. -/
def IsMultiPatchASG1 : Prop :=
  ∀ k l, adj k l → Isoparametric.IsAnalysisSuitableG1 (fun q ↦ F k (q.1 + 1, q.2)) (F l)
theorem isMultiPatchASG1_def : IsMultiPatchASG1 (ι := ι) = fun F adj ↦
    ∀ k l, adj k l → Isoparametric.IsAnalysisSuitableG1 (fun q ↦ F k (q.1 + 1, q.2)) (F l) := rfl
@[simp, grind =] theorem isMultiPatchASG1_iff : IsMultiPatchASG1 F adj ↔
    ∀ k l, adj k l → Isoparametric.IsAnalysisSuitableG1 (fun q ↦ F k (q.1 + 1, q.2)) (F l) :=
  Iff.rfl

/-- Multi-patch quasi AS-$G^1$: every adjacent pair `(k, l)` satisfies `SatisfiesASG1Gluing`. -/
def IsMultiPatchQuasiASG1 : Prop :=
  ∀ k l, adj k l → Isoparametric.SatisfiesASG1Gluing (fun q ↦ F k (q.1 + 1, q.2)) (F l)
theorem isMultiPatchQuasiASG1_def : IsMultiPatchQuasiASG1 (ι := ι) = fun F adj ↦
    ∀ k l, adj k l → Isoparametric.SatisfiesASG1Gluing (fun q ↦ F k (q.1 + 1, q.2)) (F l) := rfl
@[simp, grind =] theorem isMultiPatchQuasiASG1_iff : IsMultiPatchQuasiASG1 F adj ↔
    ∀ k l, adj k l → Isoparametric.SatisfiesASG1Gluing (fun q ↦ F k (q.1 + 1, q.2)) (F l) :=
  Iff.rfl

/-- Every full multi-patch AS-$G^1$ parametrization is in particular quasi AS-$G^1$. -/
theorem IsMultiPatchASG1.toQuasi {F : ι → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {adj : ι → ι → Prop}
    (h : IsMultiPatchASG1 F adj) : IsMultiPatchQuasiASG1 F adj :=
  fun k l hkl ↦ (h k l hkl).satisfiesASG1Gluing

end MultiPatchASG1

/-! ### 2. Osculating Bilinear Patches and Quasi AS-$G^1$ SB-IGA Coupling -/

section OsculatingBilinear

variable (z₀ q vL vR : EuclideanSpace ℝ (Fin 2)) (c₁ c₂ : ℝ)

/-- Right osculating bilinear patch matching the 1-jet of `sbRightPatchAffine` on `{0} × [0, 1]`.
-/
noncomputable def sbOsculatingBilinearRight : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
  Isoparametric.bilinearPatch (z₀ + c₂ • (q - z₀)) (z₀ + c₂ • (q - z₀ + vR))
    (z₀ + (c₁ + c₂) • (q - z₀)) (z₀ + (c₁ + c₂) • (q - z₀ + vR))
theorem sbOsculatingBilinearRight_def : sbOsculatingBilinearRight z₀ q vR c₁ c₂ =
    Isoparametric.bilinearPatch (z₀ + c₂ • (q - z₀)) (z₀ + c₂ • (q - z₀ + vR))
      (z₀ + (c₁ + c₂) • (q - z₀)) (z₀ + (c₁ + c₂) • (q - z₀ + vR)) := rfl
@[simp, grind =] theorem sbOsculatingBilinearRight_apply (p : ℝ × ℝ) :
    sbOsculatingBilinearRight z₀ q vR c₁ c₂ p =
      Isoparametric.bilinearPatch (z₀ + c₂ • (q - z₀)) (z₀ + c₂ • (q - z₀ + vR))
        (z₀ + (c₁ + c₂) • (q - z₀)) (z₀ + (c₁ + c₂) • (q - z₀ + vR)) p := rfl

/-- Left osculating bilinear patch matching the 1-jet of `sbLeftPatchAffine` on `{0} × [0, 1]`. -/
noncomputable def sbOsculatingBilinearLeft (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Isoparametric.bilinearPatch (z₀ + c₂ • (q - z₀ - vL)) (z₀ + c₂ • (q - z₀))
    (z₀ + (c₁ + c₂) • (q - z₀ - vL)) (z₀ + (c₁ + c₂) • (q - z₀)) (p.1 + 1, p.2)
theorem sbOsculatingBilinearLeft_def : sbOsculatingBilinearLeft z₀ q vL c₁ c₂ = fun p ↦
    Isoparametric.bilinearPatch (z₀ + c₂ • (q - z₀ - vL)) (z₀ + c₂ • (q - z₀))
      (z₀ + (c₁ + c₂) • (q - z₀ - vL)) (z₀ + (c₁ + c₂) • (q - z₀)) (p.1 + 1, p.2) := rfl
@[simp, grind =] theorem sbOsculatingBilinearLeft_apply (p : ℝ × ℝ) :
    sbOsculatingBilinearLeft z₀ q vL c₁ c₂ p =
      Isoparametric.bilinearPatch (z₀ + c₂ • (q - z₀ - vL)) (z₀ + c₂ • (q - z₀))
        (z₀ + (c₁ + c₂) • (q - z₀ - vL)) (z₀ + (c₁ + c₂) • (q - z₀)) (p.1 + 1, p.2) := rfl

/-- Explicit affine-radial expansion of `sbOsculatingBilinearRight`. -/
theorem sbOsculatingBilinearRight_eq (ζ ξ : ℝ) :
    sbOsculatingBilinearRight z₀ q vR c₁ c₂ (ζ, ξ) =
      z₀ + (c₁ * ξ + c₂) • (q - z₀) + ((c₁ * ξ + c₂) * ζ) • vR := by
  rw [sbOsculatingBilinearRight_apply, Isoparametric.bilinearPatch_apply]; module

/-- Explicit affine-radial expansion of `sbOsculatingBilinearLeft`. -/
theorem sbOsculatingBilinearLeft_eq (ζ ξ : ℝ) :
    sbOsculatingBilinearLeft z₀ q vL c₁ c₂ (ζ, ξ) =
      z₀ + (c₁ * ξ + c₂) • (q - z₀) + ((c₁ * ξ + c₂) * ζ) • vL := by
  rw [sbOsculatingBilinearLeft_apply, Isoparametric.bilinearPatch_apply]; module

/-- Exact bilinear expansion for the standard right SB patch (`c₁ = 1`, `c₂ = 0`). -/
theorem sbOsculatingBilinearRight_one_zero (ζ ξ : ℝ) :
    sbOsculatingBilinearRight z₀ q vR 1 0 (ζ, ξ) = z₀ + ξ • (q - z₀) + (ξ * ζ) • vR := by
  rw [sbOsculatingBilinearRight_eq]; simp

/-- Exact bilinear expansion for the standard left SB patch (`c₁ = 1`, `c₂ = 0`). -/
theorem sbOsculatingBilinearLeft_one_zero (ζ ξ : ℝ) :
    sbOsculatingBilinearLeft z₀ q vL 1 0 (ζ, ξ) = z₀ + ξ • (q - z₀) + (ξ * ζ) • vL := by
  rw [sbOsculatingBilinearLeft_eq]; simp

end OsculatingBilinear

section QuasiASG1

variable {z₀ q vL vR : EuclideanSpace ℝ (Fin 2)} {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)}

private lemma hasDerivWithinAt_sbAffine_ray {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} {S : Set ℝ} (c₁ c₂ ξ : ℝ) (hf : HasDerivWithinAt f v S 0) :
    HasDerivWithinAt (fun ζ ↦ z₀ + (c₁ * ξ + c₂) • (f ζ - z₀)) ((c₁ * ξ + c₂) • v) S 0 := by
  have hsmul : HasDerivWithinAt (fun ζ ↦ (c₁ * ξ + c₂) • (f ζ - z₀))
      ((c₁ * ξ + c₂) • v) S 0 := (hf.sub_const z₀).const_smul (c₁ * ξ + c₂)
  simpa only [zero_add] using (hasDerivWithinAt_const 0 S z₀).fun_add hsmul

private lemma hasDerivWithinAt_sbLeftPatchAffine_fst (c₁ c₂ ξ : ℝ)
    (hγ₁ : HasDerivWithinAt γ₁ vL (Set.Iic 1) 1) :
    HasDerivWithinAt (fun ζ ↦ sbLeftPatchAffine z₀ γ₁ c₁ c₂ (ζ, ξ))
      ((c₁ * ξ + c₂) • vL) (Set.Iic 0) 0 := by
  have hshift : HasDerivWithinAt (fun ζ : ℝ ↦ ζ + 1) 1 (Set.Iic 0) 0 :=
    ((hasDerivAt_id (0 : ℝ)).add_const (1 : ℝ)).hasDerivWithinAt
  have hcomp : HasDerivWithinAt (fun ζ ↦ γ₁ (ζ + 1)) vL (Set.Iic 0) 0 := by
    simpa [Function.comp_def] using ((by simpa using hγ₁ :
      HasDerivWithinAt γ₁ vL (Set.Iic 1) (0 + 1)).scomp (0 : ℝ) hshift
      fun ζ hζ ↦ by simp only [Set.mem_Iic] at hζ ⊢; linarith)
  exact hasDerivWithinAt_sbAffine_ray c₁ c₂ ξ hcomp

private lemma hasDerivWithinAt_sbRightPatchAffine_fst (c₁ c₂ ξ : ℝ)
    (hγ₂ : HasDerivWithinAt γ₂ vR (Set.Ici 0) 0) :
    HasDerivWithinAt (fun ζ ↦ sbRightPatchAffine z₀ γ₂ c₁ c₂ (ζ, ξ))
      ((c₁ * ξ + c₂) • vR) (Set.Ici 0) 0 :=
  hasDerivWithinAt_sbAffine_ray c₁ c₂ ξ hγ₂

private lemma hasDerivAt_affine_ray (p d : EuclideanSpace ℝ (Fin 2)) (c₁ c₂ ξ : ℝ) :
    HasDerivAt (fun ξ' ↦ p + (c₁ * ξ' + c₂) • d) (c₁ • d) ξ := by
  have hlin : HasDerivAt (fun ξ' : ℝ ↦ c₁ * ξ' + c₂) c₁ ξ := by
    simpa using ((hasDerivAt_id ξ).const_mul c₁).add_const c₂
  simpa only [zero_add] using (hasDerivAt_const ξ p).fun_add (hlin.smul_const d)

private lemma hasDerivAt_sbLeftPatchAffine_snd (c₁ c₂ ξ : ℝ) (hγ₁q : γ₁ 1 = q) :
    HasDerivAt (fun ξ' ↦ sbLeftPatchAffine z₀ γ₁ c₁ c₂ (0, ξ')) (c₁ • (q - z₀)) ξ := by
  rw [show (fun ξ' ↦ sbLeftPatchAffine z₀ γ₁ c₁ c₂ (0, ξ')) =
      fun ξ' ↦ z₀ + (c₁ * ξ' + c₂) • (q - z₀) from
    funext fun _ ↦ by simp [sbLeftPatchAffine_apply, sbParamAffine_apply, hγ₁q]]
  exact hasDerivAt_affine_ray z₀ (q - z₀) c₁ c₂ ξ

/-- Exact 1-jet agreement on `{0} × [0, 1]` between an affine-radial SB patch pair and its
osculating bilinear patch pair. -/
theorem sbParamAffine_jet_eq_osculatingBilinear (c₁ c₂ : ℝ)
    (hγ₁q : γ₁ 1 = q) (hγ₂q : γ₂ 0 = q)
    (hγ₁ : HasDerivWithinAt γ₁ vL (Set.Iic 1) 1) (hγ₂ : HasDerivWithinAt γ₂ vR (Set.Ici 0) 0) :
    (∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      sbLeftPatchAffine z₀ γ₁ c₁ c₂ (0, ξ) = sbOsculatingBilinearLeft z₀ q vL c₁ c₂ (0, ξ) ∧
      sbRightPatchAffine z₀ γ₂ c₁ c₂ (0, ξ) = sbOsculatingBilinearRight z₀ q vR c₁ c₂ (0, ξ)) ∧
    (∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      derivWithin (fun ζ ↦ sbLeftPatchAffine z₀ γ₁ c₁ c₂ (ζ, ξ)) (Set.Iic 0) 0 =
        derivWithin (fun ζ ↦ sbOsculatingBilinearLeft z₀ q vL c₁ c₂ (ζ, ξ)) (Set.Iic 0) 0) ∧
    (∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      derivWithin (fun ζ ↦ sbRightPatchAffine z₀ γ₂ c₁ c₂ (ζ, ξ)) (Set.Ici 0) 0 =
        derivWithin (fun ζ ↦ sbOsculatingBilinearRight z₀ q vR c₁ c₂ (ζ, ξ)) (Set.Ici 0) 0) ∧
    (∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      derivWithin (fun ξ' ↦ sbLeftPatchAffine z₀ γ₁ c₁ c₂ (0, ξ')) (Set.Icc 0 1) ξ =
        derivWithin (fun ξ' ↦ sbOsculatingBilinearLeft z₀ q vL c₁ c₂ (0, ξ'))
          (Set.Icc 0 1) ξ) := by
  have hOsc : ∀ (ξ : ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      HasDerivAt (fun s ↦ z₀ + (c₁ * ξ + c₂) • (q - z₀) + ((c₁ * ξ + c₂) * s) • v)
        ((c₁ * ξ + c₂) • v) 0 := fun ξ v ↦ by
    simpa only [add_zero] using hasDerivAt_affine_ray (z₀ + (c₁ * ξ + c₂) • (q - z₀)) v
      (c₁ * ξ + c₂) 0 0
  refine ⟨fun ξ _ ↦ ⟨?_, ?_⟩, fun ξ _ ↦ ?_, fun ξ _ ↦ ?_, fun ξ hξ ↦ ?_⟩
  · rw [sbOsculatingBilinearLeft_eq]; simp [sbLeftPatchAffine_apply, sbParamAffine_apply, hγ₁q]
  · rw [sbOsculatingBilinearRight_eq]; simp [sbRightPatchAffine_apply, sbParamAffine_apply, hγ₂q]
  · rw [(hasDerivWithinAt_sbLeftPatchAffine_fst c₁ c₂ ξ hγ₁).derivWithin
        (uniqueDiffWithinAt_Iic 0),
      (show HasDerivAt (fun s ↦ sbOsculatingBilinearLeft z₀ q vL c₁ c₂ (s, ξ))
        ((c₁ * ξ + c₂) • vL) 0 by simpa only [sbOsculatingBilinearLeft_eq] using hOsc ξ vL
      ).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)]
  · rw [(hasDerivWithinAt_sbRightPatchAffine_fst c₁ c₂ ξ hγ₂).derivWithin
        (uniqueDiffWithinAt_Ici 0),
      (show HasDerivAt (fun s ↦ sbOsculatingBilinearRight z₀ q vR c₁ c₂ (s, ξ))
        ((c₁ * ξ + c₂) • vR) 0 by simpa only [sbOsculatingBilinearRight_eq] using hOsc ξ vR
      ).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)]
  · have hBI : HasDerivAt (fun ξ' ↦ sbOsculatingBilinearLeft z₀ q vL c₁ c₂ (0, ξ'))
        (c₁ • (q - z₀)) ξ := by
      simpa only [sbOsculatingBilinearLeft_eq, mul_zero, zero_smul, add_zero] using
        hasDerivAt_affine_ray z₀ (q - z₀) c₁ c₂ ξ
    rw [(hasDerivAt_sbLeftPatchAffine_snd c₁ c₂ ξ hγ₁q).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one ξ hξ),
      hBI.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one ξ hξ)]

/-- First-order Taylor approximation of `sbRightPatchAffine` by its osculating bilinear patch. -/
theorem sbParamAffine_sub_osculatingBilinear_isLittleO (c₁ c₂ ξ : ℝ)
    (hγ₂ : HasDerivWithinAt γ₂ vR (Set.Ici 0) 0) :
    (fun ζ ↦ sbRightPatchAffine z₀ γ₂ c₁ c₂ (ζ, ξ) -
        sbOsculatingBilinearRight z₀ (γ₂ 0) vR c₁ c₂ (ζ, ξ))
      =o[nhdsWithin 0 (Set.Ici 0)] (fun ζ ↦ ζ) := by
  have h := (hasDerivWithinAt_sbRightPatchAffine_fst (z₀ := z₀) c₁ c₂ ξ hγ₂).isLittleO
  have heq : (fun ζ ↦ sbRightPatchAffine z₀ γ₂ c₁ c₂ (ζ, ξ) -
      sbRightPatchAffine z₀ γ₂ c₁ c₂ (0, ξ) - (ζ - 0) • ((c₁ * ξ + c₂) • vR)) =
      fun ζ ↦ sbRightPatchAffine z₀ γ₂ c₁ c₂ (ζ, ξ) -
        sbOsculatingBilinearRight z₀ (γ₂ 0) vR c₁ c₂ (ζ, ξ) := funext fun _ ↦ by
    rw [sbOsculatingBilinearRight_eq, sbRightPatchAffine_apply, sbRightPatchAffine_apply,
      sbParamAffine_apply, sbParamAffine_apply]; module
  rw [heq] at h; simpa only [sub_zero] using h

/-- First-order Taylor approximation of `sbRightPatch` by its osculating bilinear patch. -/
theorem sbParam_sub_osculatingBilinear_isLittleO (ξ : ℝ)
    (hγ₂ : HasDerivWithinAt γ₂ vR (Set.Ici 0) 0) :
    (fun ζ ↦ sbRightPatch z₀ γ₂ (ζ, ξ) -
        sbOsculatingBilinearRight z₀ (γ₂ 0) vR 1 0 (ζ, ξ))
      =o[nhdsWithin 0 (Set.Ici 0)] (fun ζ ↦ ζ) := by
  simpa [sbRightPatchAffine_one_zero] using
    sbParamAffine_sub_osculatingBilinear_isLittleO (z₀ := z₀) 1 0 ξ hγ₂

private lemma natDegree_affine_le_one (a b : ℝ) :
    (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 :=
  Polynomial.natDegree_add_le_of_degree_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp))

/-- Direct polynomial proof of quasi AS-$G^1$ coupling for affine-radial SB patches: constant
`αL, αR` and degree-`≤ 1` `βL, βR` satisfy `SatisfiesASG1Gluing` on all of `[0, 1]`. -/
theorem lemma_quasi_ASG1_sbParamAffine {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hq : q - z₀ ≠ 0)
    (hγ₁q : γ₁ 1 = q) (hγ₁ : HasDerivWithinAt γ₁ vL (Set.Iic 1) 1)
    (hγ₂ : HasDerivWithinAt γ₂ vR (Set.Ici 0) 0)
    (hpos : 0 < Isoparametric.det2 vL (q - z₀) * Isoparametric.det2 vR (q - z₀)) :
    Isoparametric.SatisfiesASG1Gluing
      (sbLeftPatchAffine z₀ γ₁ c₁ c₂) (sbRightPatchAffine z₀ γ₂ c₁ c₂) := by
  set d := q - z₀; obtain ⟨n, hnd⟩ := Isoparametric.exists_det2_eq_one hq
  let aL := Isoparametric.det2 vL d; let aR := Isoparametric.det2 vR d
  let bL := Isoparametric.det2 n vL; let bR := Isoparametric.det2 n vR
  let βL : Polynomial ℝ := Polynomial.C (bL * c₂ / c₁) + Polynomial.C bL * Polynomial.X
  let βR : Polynomial ℝ := Polynomial.C (bR * c₂ / c₁) + Polynomial.C bR * Polynomial.X
  refine Isoparametric.satisfiesASG1Gluing_of_hasDerivWithinAt
    (fun ξ _ ↦ hasDerivWithinAt_sbLeftPatchAffine_fst c₁ c₂ ξ hγ₁)
    (fun ξ _ ↦ hasDerivWithinAt_sbRightPatchAffine_fst c₁ c₂ ξ hγ₂)
    (fun ξ _ ↦ (hasDerivAt_sbLeftPatchAffine_snd c₁ c₂ ξ hγ₁q).hasDerivWithinAt)
    (αL := Polynomial.C aL) (αR := Polynomial.C aR) (βL := βL) (βR := βR)
    (by simp) (by simp) (natDegree_affine_le_one _ _) (natDegree_affine_le_one _ _)
    (fun _ _ ↦ by simpa [aL, aR] using hpos) (fun ξ _ ↦ ?_)
  have hβ : ∀ b : ℝ, (Polynomial.C (b * c₂ / c₁) + Polynomial.C b * Polynomial.X).eval ξ * c₁ =
      b * (c₁ * ξ + c₂) := fun b ↦ by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    field_simp [ne_of_gt hc₁]; ring
  have hcoeff : (aL * βR.eval ξ - aR * βL.eval ξ) * c₁ = (aL * bR - aR * bL) * (c₁ * ξ + c₂) := by
    rw [sub_mul, mul_assoc, hβ bR, mul_assoc, hβ bL]; ring
  simp only [Polynomial.eval_C]
  rw [smul_smul (aL * βR.eval ξ - aR * βL.eval ξ) c₁ d, hcoeff]
  nth_rw 1 [Isoparametric.eq_det2_smul_add_det2_smul hnd vL,
    Isoparametric.eq_det2_smul_add_det2_smul hnd vR]
  module

/-- Quasi AS-$G^1$ coupling for the standard planar SB parametrization (`c₁ = 1`, `c₂ = 0`). -/
theorem lemma_quasi_ASG1_sbParam (hq : q - z₀ ≠ 0) (hγ₁q : γ₁ 1 = q)
    (hγ₁ : HasDerivWithinAt γ₁ vL (Set.Iic 1) 1) (hγ₂ : HasDerivWithinAt γ₂ vR (Set.Ici 0) 0)
    (hpos : 0 < Isoparametric.det2 vL (q - z₀) * Isoparametric.det2 vR (q - z₀)) :
    Isoparametric.SatisfiesASG1Gluing (sbLeftPatch z₀ γ₁) (sbRightPatch z₀ γ₂) := by
  simpa [sbLeftPatchAffine_one_zero, sbRightPatchAffine_one_zero] using
    lemma_quasi_ASG1_sbParamAffine (c₁ := 1) (c₂ := 0) zero_lt_one hq hγ₁q hγ₁ hγ₂ hpos

/-- Bilinear 1-jet proof of quasi AS-$G^1$ coupling away from the scaling center (`0 < c₂`). -/
theorem lemma_quasi_ASG1_sbParamAffine_via_bilinear {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hq : q - z₀ ≠ 0) (hγ₁q : γ₁ 1 = q) (hγ₂q : γ₂ 0 = q)
    (hγ₁ : HasDerivWithinAt γ₁ vL (Set.Iic 1) 1) (hγ₂ : HasDerivWithinAt γ₂ vR (Set.Ici 0) 0)
    (hpos : 0 < Isoparametric.det2 vL (q - z₀) * Isoparametric.det2 vR (q - z₀)) :
    Isoparametric.SatisfiesASG1Gluing
      (sbLeftPatchAffine z₀ γ₁ c₁ c₂) (sbRightPatchAffine z₀ γ₂ c₁ c₂) := by
  obtain ⟨_, hL, hR, hI⟩ := sbParamAffine_jet_eq_osculatingBilinear c₁ c₂ hγ₁q hγ₂q hγ₁ hγ₂
  refine Isoparametric.satisfiesASG1Gluing_of_jet_eq
    (fun ξ _ ↦ (hasDerivWithinAt_sbLeftPatchAffine_fst c₁ c₂ ξ hγ₁).differentiableWithinAt)
    (fun ξ _ ↦ (hasDerivWithinAt_sbRightPatchAffine_fst c₁ c₂ ξ hγ₂).differentiableWithinAt)
    (fun ξ _ ↦
      (hasDerivAt_sbLeftPatchAffine_snd c₁ c₂ ξ hγ₁q).differentiableAt.differentiableWithinAt)
    hL hR hI ?_
  have hd : (z₀ + (c₁ + c₂) • (q - z₀)) - (z₀ + c₂ • (q - z₀)) = c₁ • (q - z₀) := by module
  refine Isoparametric.satisfiesASG1Gluing_bilinear
    (z₀ + c₂ • (q - z₀ - vL)) (z₀ + c₂ • (q - z₀)) (z₀ + (c₁ + c₂) • (q - z₀ - vL))
    (z₀ + (c₁ + c₂) • (q - z₀)) (z₀ + c₂ • (q - z₀ + vR)) (z₀ + (c₁ + c₂) • (q - z₀ + vR))
    (by rw [hd]; exact smul_ne_zero (ne_of_gt hc₁) hq) fun ξ hξ ↦ ?_
  have hLv : (1 - ξ) • ((z₀ + c₂ • (q - z₀)) - (z₀ + c₂ • (q - z₀ - vL))) +
      ξ • ((z₀ + (c₁ + c₂) • (q - z₀)) - (z₀ + (c₁ + c₂) • (q - z₀ - vL))) =
      (c₁ * ξ + c₂) • vL := by module
  have hRv : (1 - ξ) • ((z₀ + c₂ • (q - z₀ + vR)) - (z₀ + c₂ • (q - z₀))) +
      ξ • ((z₀ + (c₁ + c₂) • (q - z₀ + vR)) - (z₀ + (c₁ + c₂) • (q - z₀))) =
      (c₁ * ξ + c₂) • vR := by module
  rw [hd, hLv, hRv, Isoparametric.det2_smul_left, Isoparametric.det2_smul_right,
    Isoparametric.det2_smul_left, Isoparametric.det2_smul_right]
  have hr : 0 < c₁ * ξ + c₂ := by nlinarith [hξ.1]
  have hfac : ((c₁ * ξ + c₂) * (c₁ * Isoparametric.det2 vL (q - z₀))) *
      ((c₁ * ξ + c₂) * (c₁ * Isoparametric.det2 vR (q - z₀))) =
      ((c₁ * ξ + c₂) ^ 2 * c₁ ^ 2) *
        (Isoparametric.det2 vL (q - z₀) * Isoparametric.det2 vR (q - z₀)) := by ring
  rw [hfac]; positivity

/-- `C¹` smoothness transfer from `γ₁` on `[0, 1]` to `sbLeftPatchAffine` on `leftParamDomain`. -/
theorem contDiffOn_sbLeftPatchAffine (c₁ c₂ : ℝ) (hγ₁ : ContDiffOn ℝ 1 γ₁ (Set.Icc 0 1)) :
    ContDiffOn ℝ 1 (sbLeftPatchAffine z₀ γ₁ c₁ c₂) Isoparametric.leftParamDomain := by
  have hmaps : Set.MapsTo (fun p : ℝ × ℝ ↦ p.1 + 1) Isoparametric.leftParamDomain (Set.Icc 0 1) :=
    fun p hp ↦ by
      rw [Isoparametric.mem_leftParamDomain_iff] at hp; exact ⟨by linarith, by linarith⟩
  exact contDiffOn_const.add (((contDiffOn_const.mul contDiffOn_snd).add contDiffOn_const).smul
    ((hγ₁.comp (contDiffOn_fst.add contDiffOn_const) hmaps).sub contDiffOn_const))

/-- `C¹` transfer from `γ₂` on `[0, 1]` to `sbRightPatchAffine` on `rightParamDomain`. -/
theorem contDiffOn_sbRightPatchAffine (c₁ c₂ : ℝ) (hγ₂ : ContDiffOn ℝ 1 γ₂ (Set.Icc 0 1)) :
    ContDiffOn ℝ 1 (sbRightPatchAffine z₀ γ₂ c₁ c₂) Isoparametric.rightParamDomain :=
  contDiffOn_const.add (((contDiffOn_const.mul contDiffOn_snd).add contDiffOn_const).smul
    ((hγ₂.comp contDiffOn_fst fun _ hp ↦ (Isoparametric.mem_rightParamDomain_iff _).mp hp |>.1
      ).sub contDiffOn_const))

/-- Full AS-$G^1$ regularity away from the scaling center for an injective `C¹` SB patch pair. -/
theorem isAnalysisSuitableG1_sbParamAffine {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hq : q - z₀ ≠ 0)
    (hγ₁q : γ₁ 1 = q) (hγ₂q : γ₂ 0 = q)
    (hγ₁ : HasDerivWithinAt γ₁ vL (Set.Iic 1) 1) (hγ₂ : HasDerivWithinAt γ₂ vR (Set.Ici 0) 0)
    (hpos : 0 < Isoparametric.det2 vL (q - z₀) * Isoparametric.det2 vR (q - z₀))
    (hC1L : ContDiffOn ℝ 1 (sbLeftPatchAffine z₀ γ₁ c₁ c₂) Isoparametric.leftParamDomain)
    (hC1R : ContDiffOn ℝ 1 (sbRightPatchAffine z₀ γ₂ c₁ c₂) Isoparametric.rightParamDomain)
    (hinjL : Set.InjOn (sbLeftPatchAffine z₀ γ₁ c₁ c₂) Isoparametric.leftParamDomain)
    (hinjR : Set.InjOn (sbRightPatchAffine z₀ γ₂ c₁ c₂) Isoparametric.rightParamDomain) :
    Isoparametric.IsAnalysisSuitableG1
      (sbLeftPatchAffine z₀ γ₁ c₁ c₂) (sbRightPatchAffine z₀ γ₂ c₁ c₂) := by
  refine (Isoparametric.isAnalysisSuitableG1_iff _ _).mpr
    ⟨fun ξ _ ↦ by simp [sbLeftPatchAffine_apply, sbRightPatchAffine_apply, hγ₁q, hγ₂q],
     hC1L, hC1R, hinjL, hinjR, fun ξ hξ ↦ ?_,
     lemma_quasi_ASG1_sbParamAffine hc₁ hq hγ₁q hγ₁ hγ₂ hpos⟩
  have hr : c₁ * ξ + c₂ ≠ 0 := fun h0 ↦ by
    have hmem1 : ((-1 : ℝ), ξ) ∈ Isoparametric.leftParamDomain := by
      rw [Isoparametric.mem_leftParamDomain_iff]; exact ⟨⟨le_rfl, by norm_num⟩, hξ⟩
    have hmem2 : ((0 : ℝ), ξ) ∈ Isoparametric.leftParamDomain := by
      rw [Isoparametric.mem_leftParamDomain_iff]; exact ⟨⟨by norm_num, le_rfl⟩, hξ⟩
    have heq := hinjL hmem1 hmem2 (by simp [sbLeftPatchAffine_apply, sbParamAffine_apply, h0])
    have h1 := congrArg Prod.fst heq
    norm_num at h1
  rw [(hasDerivWithinAt_sbLeftPatchAffine_fst c₁ c₂ ξ hγ₁).derivWithin (uniqueDiffWithinAt_Iic 0),
    (hasDerivWithinAt_sbRightPatchAffine_fst c₁ c₂ ξ hγ₂).derivWithin (uniqueDiffWithinAt_Ici 0),
    (hasDerivAt_sbLeftPatchAffine_snd c₁ c₂ ξ hγ₁q).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one ξ hξ),
    Isoparametric.det2_smul_left, Isoparametric.det2_smul_right,
    Isoparametric.det2_smul_left, Isoparametric.det2_smul_right]
  exact ⟨mul_ne_zero hr (mul_ne_zero hc₁.ne' (left_ne_zero_of_mul (ne_of_gt hpos))),
    mul_ne_zero hr (mul_ne_zero hc₁.ne' (right_ne_zero_of_mul (ne_of_gt hpos)))⟩

/-- Global scalar $C^1$-coupling identity along a planar scaled boundary interface. -/
theorem c1_gluing_of_sbParam (hq : q - z₀ ≠ 0) (hγ₁q : γ₁ 1 = q) (hγ₂q : γ₂ 0 = q)
    (hγ₁ : HasDerivWithinAt γ₁ vL (Set.Iic 1) 1) (hγ₂ : HasDerivWithinAt γ₂ vR (Set.Ici 0) 0)
    (hpos : 0 < Isoparametric.det2 vL (q - z₀) * Isoparametric.det2 vR (q - z₀)) :
    ∃ (αL αR βL βR : Polynomial ℝ),
      αL.natDegree ≤ 1 ∧ αR.natDegree ≤ 1 ∧ βL.natDegree ≤ 1 ∧ βR.natDegree ≤ 1 ∧
      (∀ ξ ∈ Set.Icc (0 : ℝ) 1, 0 < αL.eval ξ * αR.eval ξ) ∧
      ∀ (φ : EuclideanSpace ℝ (Fin 2) → ℝ),
        (∀ ξ ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ φ (sbLeftPatch z₀ γ₁ (0, ξ))) →
        ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
          (αR.eval ξ) * derivWithin (fun ζ ↦ φ (sbLeftPatch z₀ γ₁ (ζ, ξ))) (Set.Iic 0) 0 -
          (αL.eval ξ) * derivWithin (fun ζ ↦ φ (sbRightPatch z₀ γ₂ (ζ, ξ))) (Set.Ici 0) 0 +
          (αL.eval ξ * βR.eval ξ - αR.eval ξ * βL.eval ξ) *
            derivWithin (fun ξ' ↦ φ (sbLeftPatch z₀ γ₁ (0, ξ'))) (Set.Icc 0 1) ξ = 0 :=
  Isoparametric.c1_gluing_of_asg1
    (fun ξ _ ↦ by simp [sbLeftPatch_apply, sbRightPatch_apply, hγ₁q, hγ₂q])
    (lemma_quasi_ASG1_sbParam hq hγ₁q hγ₁ hγ₂ hpos)

end QuasiASG1

private lemma vec2_zero (a b : ℝ) : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]) 0 = a := rfl
private lemma vec2_one (a b : ℝ) : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]) 1 = b := rfl

private lemma eq_of_quadratic_ray_eq {c r₁ r₂ s₁ s₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hs₁ : -1 ≤ s₁ ∧ s₁ ≤ 1) (hs₂ : -1 ≤ s₂ ∧ s₂ ≤ 1) (hden : 1 + c * s₂ + s₂ ^ 2 ≠ 0)
    (h0 : r₁ * s₁ = r₂ * s₂)
    (h1 : r₁ * (1 + c * s₁ + s₁ ^ 2) = r₂ * (1 + c * s₂ + s₂ ^ 2)) : s₁ = s₂ ∧ r₁ = r₂ := by
  have hmul : r₁ * s₁ * (r₂ * (1 + c * s₂ + s₂ ^ 2)) =
      r₂ * s₂ * (r₁ * (1 + c * s₁ + s₁ ^ 2)) := by rw [h0, h1]
  have hcross := (mul_eq_zero.mp (by linarith : (r₁ * r₂) * ((s₁ - s₂) * (1 - s₁ * s₂)) = 0)
    ).resolve_left (mul_ne_zero (ne_of_gt hr₁) (ne_of_gt hr₂))
  have hs : s₁ = s₂ := (mul_eq_zero.mp hcross).elim (fun h ↦ by linarith)
    (fun h ↦ by nlinarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2, sq_nonneg (s₁ - s₂)])
  exact ⟨hs, mul_right_cancel₀ hden (hs ▸ h1)⟩

/-- Curved SB witness: two quadratic boundary curves with nonzero second derivatives meeting at a
sharp corner satisfy `SatisfiesASG1Gluing` at `(1, 0)` and `IsAnalysisSuitableG1` at `(1/2, 1/2)`.
-/
theorem exists_curved_sb_quasi_ASG1_witness :
    ∃ (z₀ : EuclideanSpace ℝ (Fin 2)) (γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)),
      γ₁ 1 = γ₂ 0 ∧ deriv (deriv γ₁) 1 ≠ 0 ∧ deriv (deriv γ₂) 0 ≠ 0 ∧
      Isoparametric.det2 (deriv γ₁ 1) (deriv γ₂ 0) ≠ 0 ∧
      Isoparametric.SatisfiesASG1Gluing (sbLeftPatch z₀ γ₁) (sbRightPatch z₀ γ₂) ∧
      Isoparametric.IsAnalysisSuitableG1
        (sbLeftPatchAffine z₀ γ₁ (1 / 2) (1 / 2)) (sbRightPatchAffine z₀ γ₂ (1 / 2) (1 / 2)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
  let γ₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (t - 1) • e₀ + (1 + (t - 1) ^ 2) • e₁
  let γ₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ t • e₀ + (1 + t + t ^ 2) • e₁
  have hγ₁q : γ₁ 1 = e₁ := by simp [γ₁]
  have hγ₂q : γ₂ 0 = e₁ := by simp [γ₂]
  have hne : ∀ c : ℝ, c ≠ 0 → c • e₁ ≠ 0 := fun c hc h ↦ hc (by
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) h; simpa [e₁, vec2_one] using h1)
  have hq : e₁ - (0 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by simpa using hne 1 one_ne_zero
  have hγ₁d : ∀ t : ℝ, HasDerivAt γ₁ (e₀ + (2 * (t - 1)) • e₁) t := fun t ↦ by
    have h0 : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := (hasDerivAt_id t).sub_const 1
    simpa only [one_smul] using (h0.smul_const e₀).fun_add
      ((by convert (hasDerivAt_const t (1 : ℝ)).fun_add (h0.pow 2) using 1; norm_num :
        HasDerivAt (fun s : ℝ ↦ 1 + (s - 1) ^ 2) (2 * (t - 1)) t).smul_const e₁)
  have hγ₂d : ∀ t : ℝ, HasDerivAt γ₂ (e₀ + (1 + 2 * t) • e₁) t := fun t ↦ by
    have h0 : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s + s ^ 2) (1 + 2 * t) t := by
      convert ((hasDerivAt_const t (1 : ℝ)).fun_add h0).fun_add (h0.pow 2) using 1; norm_num
    simpa only [one_smul] using (h0.smul_const e₀).fun_add (h1.smul_const e₁)
  have hγ₁_at1 : HasDerivAt γ₁ e₀ 1 := by simpa using hγ₁d 1
  have hγ₂_at0 : HasDerivAt γ₂ (e₀ + e₁) 0 := by simpa using hγ₂d 0
  have hγ₁dd : deriv (deriv γ₁) 1 ≠ 0 := by
    rw [show deriv γ₁ = fun t ↦ e₀ + (2 * t + (-2)) • e₁ from
      funext fun t ↦ by rw [(hγ₁d t).deriv]; congr 2; ring]
    rw [(hasDerivAt_affine_ray e₀ e₁ 2 (-2) 1).deriv]; exact hne 2 two_ne_zero
  have hγ₂dd : deriv (deriv γ₂) 0 ≠ 0 := by
    rw [show deriv γ₂ = fun t ↦ e₀ + (2 * t + 1) • e₁ from
      funext fun t ↦ by rw [(hγ₂d t).deriv]; congr 2; ring]
    rw [(hasDerivAt_affine_ray e₀ e₁ 2 1 0).deriv]; exact hne 2 two_ne_zero
  have hcorner : Isoparametric.det2 (deriv γ₁ 1) (deriv γ₂ 0) ≠ 0 := by
    rw [hγ₁_at1.deriv, hγ₂_at0.deriv, Isoparametric.det2_apply]
    simp only [WithLp.ofLp_add, Pi.add_apply, e₀, e₁, vec2_zero, vec2_one]; norm_num
  have hpos : 0 < Isoparametric.det2 e₀ (e₁ - 0) * Isoparametric.det2 (e₀ + e₁) (e₁ - 0) := by
    simp only [sub_zero, Isoparametric.det2_apply, WithLp.ofLp_add, Pi.add_apply,
      e₀, e₁, vec2_zero, vec2_one]; norm_num
  have hC1_1 : ContDiffOn ℝ 1 γ₁ (Set.Icc 0 1) :=
    (((contDiff_id.sub contDiff_const).smul contDiff_const).add
      ((contDiff_const.add ((contDiff_id.sub contDiff_const).pow 2)).smul
        contDiff_const)).contDiffOn
  have hC1_2 : ContDiffOn ℝ 1 γ₂ (Set.Icc 0 1) :=
    ((contDiff_id.smul contDiff_const).add
      (((contDiff_const.add contDiff_id).add (contDiff_id.pow 2)).smul
        contDiff_const)).contDiffOn
  have hinj_quad : ∀ {c : ℝ} {p₁ p₂ : ℝ × ℝ}, 0 ≤ p₁.2 → 0 ≤ p₂.2 →
      -1 ≤ p₁.1 → p₁.1 ≤ 1 → -1 ≤ p₂.1 → p₂.1 ≤ 1 → 1 + c * p₂.1 + p₂.1 ^ 2 ≠ 0 →
      ((1 / 2 : ℝ) * p₁.2 + 1 / 2) • (p₁.1 • e₀ + (1 + c * p₁.1 + p₁.1 ^ 2) • e₁) =
      ((1 / 2 : ℝ) * p₂.2 + 1 / 2) • (p₂.1 • e₀ + (1 + c * p₂.1 + p₂.1 ^ 2) • e₁) →
      p₁ = p₂ := fun h1 h2 hs1a hs1b hs2a hs2b hden hEq ↦ by
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hEq
    have h1' := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hEq
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      e₀, e₁, vec2_zero, vec2_one, mul_one, mul_zero, add_zero, zero_add] at h0 h1'
    obtain ⟨hs, hr⟩ := eq_of_quadratic_ray_eq (by linarith) (by linarith) ⟨hs1a, hs1b⟩
      ⟨hs2a, hs2b⟩ hden h0 h1'
    exact Prod.ext hs (by linarith)
  have hinjL : Set.InjOn (sbLeftPatchAffine 0 γ₁ (1 / 2) (1 / 2))
      Isoparametric.leftParamDomain := fun p₁ hp₁ p₂ hp₂ hEq ↦ by
    rw [Isoparametric.mem_leftParamDomain_iff] at hp₁ hp₂
    exact hinj_quad (c := 0) hp₁.2.1 hp₂.2.1 hp₁.1.1 (by linarith [hp₁.1.2]) hp₂.1.1
      (by linarith [hp₂.1.2]) (by nlinarith)
      (by simpa [sbLeftPatchAffine_apply, sbParamAffine_apply, γ₁] using hEq)
  have hinjR : Set.InjOn (sbRightPatchAffine 0 γ₂ (1 / 2) (1 / 2))
      Isoparametric.rightParamDomain := fun p₁ hp₁ p₂ hp₂ hEq ↦ by
    rw [Isoparametric.mem_rightParamDomain_iff] at hp₁ hp₂
    exact hinj_quad (c := 1) hp₁.2.1 hp₂.2.1 (by linarith [hp₁.1.1]) hp₁.1.2
      (by linarith [hp₂.1.1]) hp₂.1.2 (by nlinarith [hp₂.1.1])
      (by simpa [sbRightPatchAffine_apply, sbParamAffine_apply, γ₂] using hEq)
  refine ⟨0, γ₁, γ₂, hγ₁q.trans hγ₂q.symm, hγ₁dd, hγ₂dd, hcorner,
    lemma_quasi_ASG1_sbParam hq hγ₁q hγ₁_at1.hasDerivWithinAt hγ₂_at0.hasDerivWithinAt hpos,
    isAnalysisSuitableG1_sbParamAffine (by norm_num) hq hγ₁q hγ₂q hγ₁_at1.hasDerivWithinAt
      hγ₂_at0.hasDerivWithinAt hpos (contDiffOn_sbLeftPatchAffine (1 / 2) (1 / 2) hC1_1)
      (contDiffOn_sbRightPatchAffine (1 / 2) (1 / 2) hC1_2) hinjL hinjR⟩

/-! ### 3. Star-Convexity, Two-Center Inter-Block Coupling, Trimming, and Perforated Domains -/

/-- Every planar scaled boundary image over `S × [0, 1]` is star-convex about `z₀`. -/
theorem starConvex_sbParam_image (z₀ : EuclideanSpace ℝ (Fin 2))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (S : Set ℝ) :
    StarConvex ℝ z₀ (sbParam z₀ γ '' (S ×ˢ Set.Icc (0 : ℝ) 1)) := by
  rintro _ ⟨⟨ζ, ξ⟩, ⟨hζ, hξ⟩, rfl⟩ a b ha hb hab
  refine ⟨(ζ, b * ξ), ⟨hζ, mul_nonneg hb hξ.1,
    by simpa only [one_mul] using mul_le_mul (by linarith : b ≤ 1) hξ.2 hξ.1 zero_le_one⟩, ?_⟩
  simp only [sbParam_apply]
  calc z₀ + (b * ξ) • (γ ζ - z₀) = (a + b) • z₀ + (b * ξ) • (γ ζ - z₀) := by rw [hab, one_smul]
    _ = a • z₀ + b • (z₀ + ξ • (γ ζ - z₀)) := by module

/-- Any union of scaled boundary patches sharing scaling center `z₀` is star-convex about `z₀`. -/
theorem starConvex_iUnion_sbParam {ι : Type*} (z₀ : EuclideanSpace ℝ (Fin 2))
    (γ : ι → ℝ → EuclideanSpace ℝ (Fin 2)) (S : ι → Set ℝ) :
    StarConvex ℝ z₀ (⋃ m, sbParam z₀ (γ m) '' (S m ×ˢ Set.Icc (0 : ℝ) 1)) :=
  starConvex_iUnion fun m ↦ starConvex_sbParam_image z₀ (γ m) (S m)

section TwoCenterBlock

variable (z₀ z₁ q₀ q₁ : EuclideanSpace ℝ (Fin 2)) (cL1 cL2 cR1 : ℝ)

/-- Left inter-block SB patch with scaling center `z₀` meeting `[q₀, q₁]` along `{0} × [0, 1]`. -/
def sbBlockLeftPatch (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  z₀ + (cL1 * (p.1 + 1) + cL2) • ((1 - p.2) • q₀ + p.2 • q₁ - z₀)
theorem sbBlockLeftPatch_def : sbBlockLeftPatch z₀ q₀ q₁ cL1 cL2 = fun p ↦
    z₀ + (cL1 * (p.1 + 1) + cL2) • ((1 - p.2) • q₀ + p.2 • q₁ - z₀) := rfl
@[simp, grind =] theorem sbBlockLeftPatch_apply (p : ℝ × ℝ) :
    sbBlockLeftPatch z₀ q₀ q₁ cL1 cL2 p =
      z₀ + (cL1 * (p.1 + 1) + cL2) • ((1 - p.2) • q₀ + p.2 • q₁ - z₀) := rfl

/-- Right inter-block SB patch with scaling center `z₁` meeting `[q₀, q₁]` on `{0} × [0, 1]`. -/
def sbBlockRightPatch (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  z₁ + (1 - cR1 * p.1) • ((1 - p.2) • q₀ + p.2 • q₁ - z₁)
theorem sbBlockRightPatch_def : sbBlockRightPatch z₁ q₀ q₁ cR1 = fun p ↦
    z₁ + (1 - cR1 * p.1) • ((1 - p.2) • q₀ + p.2 • q₁ - z₁) := rfl
@[simp, grind =] theorem sbBlockRightPatch_apply (p : ℝ × ℝ) :
    sbBlockRightPatch z₁ q₀ q₁ cR1 p =
      z₁ + (1 - cR1 * p.1) • ((1 - p.2) • q₀ + p.2 • q₁ - z₁) := rfl

/-- Exact bilinear representation of `sbBlockLeftPatch` when `cL1 + cL2 = 1`. -/
theorem sbBlockLeftPatch_eq_bilinearPatch (hcL : cL1 + cL2 = 1) :
    sbBlockLeftPatch z₀ q₀ q₁ cL1 cL2 = fun p ↦
      Isoparametric.bilinearPatch
        (z₀ + cL2 • (q₀ - z₀)) q₀ (z₀ + cL2 • (q₁ - z₀)) q₁ (p.1 + 1, p.2) := by
  ext p i; have hc1 : cL1 = 1 - cL2 := by linarith
  simp only [sbBlockLeftPatch_apply, Isoparametric.bilinearPatch_apply, hc1, WithLp.ofLp_add,
    WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Exact bilinear representation of `sbBlockRightPatch`. -/
theorem sbBlockRightPatch_eq_bilinearPatch :
    sbBlockRightPatch z₁ q₀ q₁ cR1 =
      Isoparametric.bilinearPatch
        q₀ (z₁ + (1 - cR1) • (q₀ - z₁)) q₁ (z₁ + (1 - cR1) • (q₁ - z₁)) := by
  ext p i
  simp only [sbBlockRightPatch_apply, Isoparametric.bilinearPatch_apply, WithLp.ofLp_add,
    WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

end TwoCenterBlock

section InterBlockCoupling

variable {z₀ z₁ q₀ q₁ : EuclideanSpace ℝ (Fin 2)} {cL1 cL2 cR1 : ℝ}

private lemma sbBlock_det2_pos (hcL1 : 0 < cL1) (hcR1 : 0 < cR1) (hcL : cL1 + cL2 = 1)
    (hside : 0 < Isoparametric.det2 (q₀ - z₀) (q₁ - q₀) *
      Isoparametric.det2 (z₁ - q₀) (q₁ - q₀)) (ξ : ℝ) :
    0 < Isoparametric.det2
        ((1 - ξ) • (q₀ - (z₀ + cL2 • (q₀ - z₀))) + ξ • (q₁ - (z₀ + cL2 • (q₁ - z₀)))) (q₁ - q₀) *
      Isoparametric.det2
        ((1 - ξ) • ((z₁ + (1 - cR1) • (q₀ - z₁)) - q₀) +
          ξ • ((z₁ + (1 - cR1) • (q₁ - z₁)) - q₁)) (q₁ - q₀) := by
  have hL : (1 - ξ) • (q₀ - (z₀ + cL2 • (q₀ - z₀))) + ξ • (q₁ - (z₀ + cL2 • (q₁ - z₀))) =
      cL1 • (q₀ - z₀) + (cL1 * ξ) • (q₁ - q₀) := by rw [← (by linarith : 1 - cL2 = cL1)]; module
  have hR : (1 - ξ) • ((z₁ + (1 - cR1) • (q₀ - z₁)) - q₀) +
      ξ • ((z₁ + (1 - cR1) • (q₁ - z₁)) - q₁) = cR1 • (z₁ - q₀) - (cR1 * ξ) • (q₁ - q₀) := by
    module
  rw [hL, hR, Isoparametric.det2_add_left, Isoparametric.det2_sub_left]
  simp only [Isoparametric.det2_smul_left, Isoparametric.det2_self, mul_zero, add_zero, sub_zero]
  rw [show cL1 * Isoparametric.det2 (q₀ - z₀) (q₁ - q₀) *
      (cR1 * Isoparametric.det2 (z₁ - q₀) (q₁ - q₀)) = (cL1 * cR1) *
      (Isoparametric.det2 (q₀ - z₀) (q₁ - q₀) * Isoparametric.det2 (z₁ - q₀) (q₁ - q₀)) by ring]
  positivity

/-- Inter-block quasi AS-$G^1$ coupling across `[q₀, q₁]` with `z₀, z₁` on opposite sides. -/
theorem satisfiesASG1Gluing_sbBlock_straight_interface (hcL1 : 0 < cL1) (hcR1 : 0 < cR1)
    (hcL : cL1 + cL2 = 1) (hd : q₁ - q₀ ≠ 0)
    (hside : 0 < Isoparametric.det2 (q₀ - z₀) (q₁ - q₀) *
      Isoparametric.det2 (z₁ - q₀) (q₁ - q₀)) :
    Isoparametric.SatisfiesASG1Gluing
      (sbBlockLeftPatch z₀ q₀ q₁ cL1 cL2) (sbBlockRightPatch z₁ q₀ q₁ cR1) := by
  rw [sbBlockLeftPatch_eq_bilinearPatch z₀ q₀ q₁ cL1 cL2 hcL,
    sbBlockRightPatch_eq_bilinearPatch z₁ q₀ q₁ cR1]
  exact Isoparametric.satisfiesASG1Gluing_bilinear (z₀ + cL2 • (q₀ - z₀)) q₀
    (z₀ + cL2 • (q₁ - z₀)) q₁ (z₁ + (1 - cR1) • (q₀ - z₁)) (z₁ + (1 - cR1) • (q₁ - z₁))
    hd fun ξ _ ↦ sbBlock_det2_pos hcL1 hcR1 hcL hside ξ

private lemma radialSegment_eq_imp {z : EuclideanSpace ℝ (Fin 2)} (hd : q₁ - q₀ ≠ 0)
    (hdet : Isoparametric.det2 (q₀ - z) (q₁ - q₀) ≠ 0) {r₁ r₂ ξ₁ ξ₂ : ℝ} (hr₁ : 0 < r₁)
    (hEq : z + r₁ • ((1 - ξ₁) • q₀ + ξ₁ • q₁ - z) = z + r₂ • ((1 - ξ₂) • q₀ + ξ₂ • q₁ - z)) :
    r₁ = r₂ ∧ ξ₁ = ξ₂ := by
  have hs : ∀ ξ : ℝ, (1 - ξ) • q₀ + ξ • q₁ - z = (q₀ - z) + ξ • (q₁ - q₀) := fun _ ↦ by module
  have hsub : r₁ • ((q₀ - z) + ξ₁ • (q₁ - q₀)) = r₂ • ((q₀ - z) + ξ₂ • (q₁ - q₀)) := by
    have h1 := add_left_cancel hEq; rwa [hs ξ₁, hs ξ₂] at h1
  have hdetEq := congrArg (fun u ↦ Isoparametric.det2 u (q₁ - q₀)) hsub
  simp only [Isoparametric.det2_smul_left, Isoparametric.det2_add_left,
    Isoparametric.det2_self, mul_zero, add_zero] at hdetEq
  obtain rfl : r₁ = r₂ := mul_right_cancel₀ hdet hdetEq
  have hvec := add_left_cancel (smul_right_injective _ (ne_of_gt hr₁) hsub)
  have hξ : (ξ₁ - ξ₂) • (q₁ - q₀) = 0 := by rw [sub_smul, hvec, sub_self]
  exact ⟨rfl, sub_eq_zero.mp ((smul_eq_zero.mp hξ).resolve_right hd)⟩

/-- Full inter-block AS-$G^1$ regularity away from both scaling centers (`0 < cL2`, `cR1 < 1`). -/
theorem isAnalysisSuitableG1_sbBlock_straight_interface (hcL1 : 0 < cL1) (hcL2 : 0 < cL2)
    (hcR1 : 0 < cR1) (hcR1_lt : cR1 < 1) (hcL : cL1 + cL2 = 1) (hd : q₁ - q₀ ≠ 0)
    (hside : 0 < Isoparametric.det2 (q₀ - z₀) (q₁ - q₀) *
      Isoparametric.det2 (z₁ - q₀) (q₁ - q₀)) :
    Isoparametric.IsAnalysisSuitableG1
      (sbBlockLeftPatch z₀ q₀ q₁ cL1 cL2) (sbBlockRightPatch z₁ q₀ q₁ cR1) := by
  have hdetL : Isoparametric.det2 (q₀ - z₀) (q₁ - q₀) ≠ 0 := left_ne_zero_of_mul (ne_of_gt hside)
  have hdetR : Isoparametric.det2 (q₀ - z₁) (q₁ - q₀) ≠ 0 := by
    rw [show q₀ - z₁ = -(z₁ - q₀) by module, Isoparametric.det2_neg_left, neg_ne_zero]
    exact right_ne_zero_of_mul (ne_of_gt hside)
  have hinjL : Set.InjOn (sbBlockLeftPatch z₀ q₀ q₁ cL1 cL2) Isoparametric.leftParamDomain :=
    fun p₁ hp₁ p₂ _ hEq ↦ by
      rw [Isoparametric.mem_leftParamDomain_iff] at hp₁
      obtain ⟨hr, hξ⟩ := radialSegment_eq_imp hd hdetL (by nlinarith [hp₁.1.1]) hEq
      exact Prod.ext (mul_left_cancel₀ (ne_of_gt hcL1) (by linarith)) hξ
  have hinjR : Set.InjOn (sbBlockRightPatch z₁ q₀ q₁ cR1) Isoparametric.rightParamDomain :=
    fun p₁ hp₁ p₂ _ hEq ↦ by
      rw [Isoparametric.mem_rightParamDomain_iff] at hp₁
      obtain ⟨hr, hξ⟩ := radialSegment_eq_imp hd hdetR (by nlinarith [hp₁.1.2]) hEq
      exact Prod.ext (mul_left_cancel₀ (ne_of_gt hcR1) (by linarith)) hξ
  rw [sbBlockLeftPatch_eq_bilinearPatch z₀ q₀ q₁ cL1 cL2 hcL] at hinjL ⊢
  rw [sbBlockRightPatch_eq_bilinearPatch z₁ q₀ q₁ cR1] at hinjR ⊢
  exact Isoparametric.isAnalysisSuitableG1_bilinear (z₀ + cL2 • (q₀ - z₀)) q₀
    (z₀ + cL2 • (q₁ - z₀)) q₁ (z₁ + (1 - cR1) • (q₀ - z₁)) (z₁ + (1 - cR1) • (q₁ - z₁))
    hd (fun ξ _ ↦ sbBlock_det2_pos hcL1 hcR1 hcL hside ξ) hinjL hinjR

end InterBlockCoupling

/-! ### 4. Exact NURBS Knot Insertion for Trimming Boundaries -/

/-- Böhm-refined planar NURBS control point obtained coordinatewise from
`NURBS.boehmNurbsRefinedCoeff` upon inserting knot `z` at span `k`. -/
noncomputable def boehmNurbsRefinedPoint (t w : ℤ → ℝ) (p : ℕ) (k : ℤ) (z : ℝ)
    (C : ℤ → EuclideanSpace ℝ (Fin 2)) (j : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm fun d ↦
    NURBS.boehmNurbsRefinedCoeff t w p k z (fun i ↦ C i d) j
theorem boehmNurbsRefinedPoint_def (t w : ℤ → ℝ) (p : ℕ) (k : ℤ) (z : ℝ)
    (C : ℤ → EuclideanSpace ℝ (Fin 2)) :
    boehmNurbsRefinedPoint t w p k z C = fun j ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm fun d ↦
      NURBS.boehmNurbsRefinedCoeff t w p k z (fun i ↦ C i d) j := rfl
@[simp, grind =] theorem boehmNurbsRefinedPoint_apply (t w : ℤ → ℝ) (p : ℕ) (k : ℤ) (z : ℝ)
    (C : ℤ → EuclideanSpace ℝ (Fin 2)) (j : ℤ) (d : Fin 2) :
    boehmNurbsRefinedPoint t w p k z C j d =
      NURBS.boehmNurbsRefinedCoeff t w p k z (fun i ↦ C i d) j := rfl

section NurbsTrimming

variable {t w : ℤ → ℝ} {p N : ℕ}

/-- Exact trimming boundary reparametrization via knot insertion at span `[t k, t (k + 1)]`. -/
theorem clampedNurbsCurve_insertKnot_eq (C : ℤ → EuclideanSpace ℝ (Fin 2)) {k : ℤ} {z : ℝ}
    (ht : BSpline.IsClampedKnotVector t p N 0 1) (hw : ∀ i ∈ clampedIdx p N, 0 < w i)
    (hk0 : 0 ≤ k) (hkN : k ≤ (N : ℤ) - (p : ℤ) - 1)
    (hleft : t k ≤ z) (hright : z ≤ t (k + 1)) (hz0 : 0 < z) (hz1 : z < 1) :
    BSpline.IsClampedKnotVector (BSpline.insertKnot t k z) p (N + 1) 0 1 ∧
    (∀ j ∈ clampedIdx p (N + 1), 0 < BSpline.boehmCoeff t p k z w j) ∧
    ∀ ζ : ℝ,
      clampedNurbsCurve (BSpline.insertKnot t k z) (BSpline.boehmCoeff t p k z w)
        p (N + 1) (boehmNurbsRefinedPoint t w p k z C) ζ = clampedNurbsCurve t w p N C ζ := by
  have hw' : ∀ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), 0 < w i :=
    fun i hi ↦ hw i (by simpa [clampedIdx_def] using hi)
  refine ⟨BSpline.isClampedKnotVector_insertKnot ht z hk0 hkN hleft hright hz0 hz1,
    fun j hj ↦ BSpline.boehmCoeff_pos_clamped ht.monotone p N z hleft hright hk0 hkN hw'
      (by simpa [clampedIdx_def] using hj), fun ζ ↦ ?_⟩
  ext d
  simp only [clampedNurbsCurve_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, boehmNurbsRefinedPoint_apply, clampedIdx_def]
  simp_rw [mul_comm (NURBS.clampedBasis _ _ _ _ _ _)]
  exact (NURBS.nurbsCombination_coarse_eq_fine_boehm ht.monotone p N z hleft hright hk0 hkN hw'
    (fun i ↦ C i d) ζ).symm

/-- Existential knot-insertion wrapper for any interior trimming intersection `z ∈ (0, 1)`. -/
theorem exists_clampedNurbsCurve_insertKnot (C : ℤ → EuclideanSpace ℝ (Fin 2)) {z : ℝ}
    (ht : BSpline.IsClampedKnotVector t p N 0 1) (hw : ∀ i ∈ clampedIdx p N, 0 < w i)
    (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ k : ℤ, 0 ≤ k ∧ k ≤ (N : ℤ) - (p : ℤ) - 1 ∧ t k ≤ z ∧ z ≤ t (k + 1) ∧
      BSpline.IsClampedKnotVector (BSpline.insertKnot t k z) p (N + 1) 0 1 ∧
      (∀ j ∈ clampedIdx p (N + 1), 0 < BSpline.boehmCoeff t p k z w j) ∧
      ∀ ζ ∈ Set.Ico (0 : ℝ) 1,
        clampedNurbsCurve (BSpline.insertKnot t k z) (BSpline.boehmCoeff t p k z w)
          p (N + 1) (boehmNurbsRefinedPoint t w p k z C) ζ = clampedNurbsCurve t w p N C ζ := by
  have hz' : z ∈ Set.Ico (t 0) (t ((N : ℤ) - (p : ℤ))) := by
    rw [ht.eval_zero, ht.eval_N_sub_p]; exact ⟨le_of_lt hz.1, hz.2⟩
  obtain ⟨m, hm, hzm⟩ := BSpline.exists_mem_Ico_knot_span ht.monotone hz'
  rw [Finset.mem_Icc] at hm
  have hright : z ≤ t (m - 1 + 1) := by rw [sub_add_cancel]; exact le_of_lt hzm.2
  obtain ⟨hcl, hpos, heq⟩ := clampedNurbsCurve_insertKnot_eq C ht hw
    (k := m - 1) (by omega) (by omega) hzm.1 hright hz.1 hz.2
  exact ⟨m - 1, by omega, by omega, hzm.1, hright, hcl, hpos, fun ζ _ ↦ heq ζ⟩

end NurbsTrimming

/-! ### 5. Trimming Partition Specification and Perforated Non-Star-Shaped Square -/

section TrimmingPartitionDef

variable {ι : Type*} (Ω_untrimmed Ω_cut : Set (EuclideanSpace ℝ (Fin 2)))
  (Ω_blk : ι → Set (EuclideanSpace ℝ (Fin 2))) (z_blk : ι → EuclideanSpace ℝ (Fin 2))
  (cutAdj : ι → ι → Prop) (q₀ q₁ : ι → ι → EuclideanSpace ℝ (Fin 2))

/-- Valid scaled-boundary trimming partition of `Ω_untrimmed \ Ω_cut`: star-convex blocks covering
`Ω_untrimmed \ Ω_cut` with pairwise disjoint interiors and nondegenerate straight cut-line
interfaces separating adjacent scaling centers. -/
def IsValidSBTrimmingPartition : Prop :=
  (⋃ b, Ω_blk b) = Ω_untrimmed \ Ω_cut ∧ (∀ b, StarConvex ℝ (z_blk b) (Ω_blk b)) ∧
  Pairwise (fun b₁ b₂ ↦ Disjoint (interior (Ω_blk b₁)) (interior (Ω_blk b₂))) ∧
  ∀ b₁ b₂, cutAdj b₁ b₂ → q₁ b₁ b₂ - q₀ b₁ b₂ ≠ 0 ∧
    (∀ ξ ∈ Set.Icc (0 : ℝ) 1, (1 - ξ) • q₀ b₁ b₂ + ξ • q₁ b₁ b₂ ∈ Ω_blk b₁ ∩ Ω_blk b₂) ∧
    0 < Isoparametric.det2 (q₀ b₁ b₂ - z_blk b₁) (q₁ b₁ b₂ - q₀ b₁ b₂) *
        Isoparametric.det2 (z_blk b₂ - q₀ b₁ b₂) (q₁ b₁ b₂ - q₀ b₁ b₂)
theorem isValidSBTrimmingPartition_def :
    IsValidSBTrimmingPartition (ι := ι) = fun Ω_untrimmed Ω_cut Ω_blk z_blk cutAdj q₀ q₁ ↦
      (⋃ b, Ω_blk b) = Ω_untrimmed \ Ω_cut ∧ (∀ b, StarConvex ℝ (z_blk b) (Ω_blk b)) ∧
      Pairwise (fun b₁ b₂ ↦ Disjoint (interior (Ω_blk b₁)) (interior (Ω_blk b₂))) ∧
      ∀ b₁ b₂, cutAdj b₁ b₂ → q₁ b₁ b₂ - q₀ b₁ b₂ ≠ 0 ∧
        (∀ ξ ∈ Set.Icc (0 : ℝ) 1, (1 - ξ) • q₀ b₁ b₂ + ξ • q₁ b₁ b₂ ∈ Ω_blk b₁ ∩ Ω_blk b₂) ∧
        0 < Isoparametric.det2 (q₀ b₁ b₂ - z_blk b₁) (q₁ b₁ b₂ - q₀ b₁ b₂) *
            Isoparametric.det2 (z_blk b₂ - q₀ b₁ b₂) (q₁ b₁ b₂ - q₀ b₁ b₂) := rfl
@[simp, grind =] theorem isValidSBTrimmingPartition_iff :
    IsValidSBTrimmingPartition Ω_untrimmed Ω_cut Ω_blk z_blk cutAdj q₀ q₁ ↔
      (⋃ b, Ω_blk b) = Ω_untrimmed \ Ω_cut ∧ (∀ b, StarConvex ℝ (z_blk b) (Ω_blk b)) ∧
      Pairwise (fun b₁ b₂ ↦ Disjoint (interior (Ω_blk b₁)) (interior (Ω_blk b₂))) ∧
      ∀ b₁ b₂, cutAdj b₁ b₂ → q₁ b₁ b₂ - q₀ b₁ b₂ ≠ 0 ∧
        (∀ ξ ∈ Set.Icc (0 : ℝ) 1, (1 - ξ) • q₀ b₁ b₂ + ξ • q₁ b₁ b₂ ∈ Ω_blk b₁ ∩ Ω_blk b₂) ∧
        0 < Isoparametric.det2 (q₀ b₁ b₂ - z_blk b₁) (q₁ b₁ b₂ - q₀ b₁ b₂) *
            Isoparametric.det2 (z_blk b₂ - q₀ b₁ b₂) (q₁ b₁ b₂ - q₀ b₁ b₂) := Iff.rfl

end TrimmingPartitionDef

section TrimmingPartitionThms

variable {ι : Type*} {Ω_untrimmed Ω_cut : Set (EuclideanSpace ℝ (Fin 2))}
  {Ω_blk : ι → Set (EuclideanSpace ℝ (Fin 2))} {z_blk : ι → EuclideanSpace ℝ (Fin 2)}
  {cutAdj : ι → ι → Prop} {q₀ q₁ : ι → ι → EuclideanSpace ℝ (Fin 2)}

/-- Every straight inter-block cut of a valid SB trimming partition is quasi AS-$G^1$. -/
theorem isValidSBTrimmingPartition_interBlock_asg1
    (hpart : IsValidSBTrimmingPartition Ω_untrimmed Ω_cut Ω_blk z_blk cutAdj q₀ q₁)
    {cL1 cL2 cR1 : ℝ} (hcL1 : 0 < cL1) (hcR1 : 0 < cR1) (hcL : cL1 + cL2 = 1)
    {b₁ b₂ : ι} (hadj : cutAdj b₁ b₂) :
    Isoparametric.SatisfiesASG1Gluing
      (sbBlockLeftPatch (z_blk b₁) (q₀ b₁ b₂) (q₁ b₁ b₂) cL1 cL2)
      (sbBlockRightPatch (z_blk b₂) (q₀ b₁ b₂) (q₁ b₁ b₂) cR1) :=
  let ⟨hd, _, hside⟩ := hpart.2.2.2 b₁ b₂ hadj
  satisfiesASG1Gluing_sbBlock_straight_interface hcL1 hcR1 hcL hd hside

/-- Away from scaling centers (`0 < cL2`, `cR1 < 1`), every inter-block cut is full AS-$G^1$. -/
theorem isValidSBTrimmingPartition_interBlock_full_asg1
    (hpart : IsValidSBTrimmingPartition Ω_untrimmed Ω_cut Ω_blk z_blk cutAdj q₀ q₁)
    {cL1 cL2 cR1 : ℝ} (hcL1 : 0 < cL1) (hcL2 : 0 < cL2) (hcR1 : 0 < cR1) (hcR1_lt : cR1 < 1)
    (hcL : cL1 + cL2 = 1) {b₁ b₂ : ι} (hadj : cutAdj b₁ b₂) :
    Isoparametric.IsAnalysisSuitableG1
      (sbBlockLeftPatch (z_blk b₁) (q₀ b₁ b₂) (q₁ b₁ b₂) cL1 cL2)
      (sbBlockRightPatch (z_blk b₂) (q₀ b₁ b₂) (q₁ b₁ b₂) cR1) :=
  let ⟨hd, _, hside⟩ := hpart.2.2.2 b₁ b₂ hadj
  isAnalysisSuitableG1_sbBlock_straight_interface hcL1 hcL2 hcR1 hcR1_lt hcL hd hside

end TrimmingPartitionThms

/-- Perforated square `[0, 3]² \ (1, 2)²`: a canonical non-star-shaped planar trimmed domain. -/
def puncturedSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {θ | 0 ≤ θ 0 ∧ θ 0 ≤ 3 ∧ 0 ≤ θ 1 ∧ θ 1 ≤ 3 ∧ ¬(1 < θ 0 ∧ θ 0 < 2 ∧ 1 < θ 1 ∧ θ 1 < 2)}
theorem puncturedSquare_def : puncturedSquare = {θ : EuclideanSpace ℝ (Fin 2) |
    0 ≤ θ 0 ∧ θ 0 ≤ 3 ∧ 0 ≤ θ 1 ∧ θ 1 ≤ 3 ∧ ¬(1 < θ 0 ∧ θ 0 < 2 ∧ 1 < θ 1 ∧ θ 1 < 2)} := rfl
@[simp, grind =] theorem mem_puncturedSquare_iff (θ : EuclideanSpace ℝ (Fin 2)) :
    θ ∈ puncturedSquare ↔ 0 ≤ θ 0 ∧ θ 0 ≤ 3 ∧ 0 ≤ θ 1 ∧ θ 1 ≤ 3 ∧
      ¬(1 < θ 0 ∧ θ 0 < 2 ∧ 1 < θ 1 ∧ θ 1 < 2) := Iff.rfl

/-- The perforated square `[0, 3]² \ (1, 2)²` is not star-convex about any center `z`. -/
theorem not_starConvex_puncturedSquare (z : EuclideanSpace ℝ (Fin 2)) :
    ¬ StarConvex ℝ z puncturedSquare := fun hz ↦ by
  have hzmem := (mem_puncturedSquare_iff z).mp (hz.mem ⟨0, by norm_num [mem_puncturedSquare_iff]⟩)
  let p : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![3 - z 0, 3 - z 1]
  have hpmem : p ∈ puncturedSquare := by
    rw [mem_puncturedSquare_iff, vec2_zero, vec2_one]
    exact ⟨by linarith [hzmem.2.1], by linarith [hzmem.1], by linarith [hzmem.2.2.2.1],
      by linarith [hzmem.2.2.1],
      fun ⟨h1, h2, h3, h4⟩ ↦ hzmem.2.2.2.2 ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
  have hmid := (mem_puncturedSquare_iff _).mp
    (hz (a := 1 / 2) (b := 1 / 2) hpmem (by norm_num) (by norm_num) (by norm_num))
  have hm0 : ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • p) 0 = 3 / 2 := by
    change (1 / 2 : ℝ) * z 0 + (1 / 2 : ℝ) * (3 - z 0) = 3 / 2; ring
  have hm1 : ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • p) 1 = 3 / 2 := by
    change (1 / 2 : ℝ) * z 1 + (1 / 2 : ℝ) * (3 - z 1) = 3 / 2; ring
  exact hmid.2.2.2.2 ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Four trapezoidal star-shaped blocks partitioning `puncturedSquare`. -/
def puncturedSquareBlock : Fin 4 → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => {θ | 0 ≤ θ 0 ∧ θ 0 ≤ 1 ∧ θ 0 ≤ θ 1 ∧ θ 1 ≤ 3 - θ 0}
  | 1 => {θ | 2 ≤ θ 1 ∧ θ 1 ≤ 3 ∧ 3 - θ 1 ≤ θ 0 ∧ θ 0 ≤ θ 1}
  | 2 => {θ | 2 ≤ θ 0 ∧ θ 0 ≤ 3 ∧ 3 - θ 0 ≤ θ 1 ∧ θ 1 ≤ θ 0}
  | 3 => {θ | 0 ≤ θ 1 ∧ θ 1 ≤ 1 ∧ θ 1 ≤ θ 0 ∧ θ 0 ≤ 3 - θ 1}

/-- Scaling centers `(1/2, 3/2)`, `(3/2, 5/2)`, `(5/2, 3/2)`, `(3/2, 1/2)` of the four blocks. -/
noncomputable def puncturedSquareCenter : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 2, 3 / 2]
  | 1 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![3 / 2, 5 / 2]
  | 2 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![5 / 2, 3 / 2]
  | 3 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![3 / 2, 1 / 2]

/-- Cyclic adjacency relation on the four trapezoidal blocks of `puncturedSquare`. -/
def puncturedSquareAdj (b₁ b₂ : Fin 4) : Prop := b₂ = b₁ + 1

/-- Start point `q₀` of the diagonal cut segment separating block `b₁` from `b₁ + 1`. -/
noncomputable def puncturedSquareCutQ0 : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0, _ => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 3]
  | 1, _ => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2, 2]
  | 2, _ => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2, 1]
  | 3, _ => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0]

/-- End point `q₁` of the diagonal cut segment separating block `b₁` from `b₁ + 1`. -/
noncomputable def puncturedSquareCutQ1 : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0, _ => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 2]
  | 1, _ => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![3, 3]
  | 2, _ => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![3, 0]
  | 3, _ => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]

/-- The four trapezoidal blocks cover `puncturedSquare` exactly. -/
theorem puncturedSquare_starBlock_cover :
    (⋃ b : Fin 4, puncturedSquareBlock b) = puncturedSquare := by
  ext θ; simp only [Set.mem_iUnion, mem_puncturedSquare_iff]; constructor
  · rintro ⟨b, hb⟩
    fin_cases b <;> simp only [puncturedSquareBlock, Set.mem_ofPred_eq] at hb <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith,
        fun h ↦ by linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]⟩
  · rintro ⟨hx0, hx3, hy0, hy3, hhole⟩
    by_cases hxy : θ 0 ≤ θ 1 <;> by_cases hsum : θ 0 + θ 1 ≤ 3
    · exact ⟨0, hx0, by by_contra h; push Not at h; exact hhole ⟨h, by linarith, by linarith,
        by linarith⟩, hxy, by linarith⟩
    · exact ⟨1, by by_contra h; push Not at h; exact hhole ⟨by linarith, by linarith,
        by linarith, h⟩, hy3, by linarith, hxy⟩
    · exact ⟨3, hy0, by by_contra h; push Not at h; exact hhole ⟨by linarith, by linarith, h,
        by linarith⟩, by linarith, by linarith⟩
    · exact ⟨2, by by_contra h; push Not at h; exact hhole ⟨by linarith, h, by linarith,
        by linarith⟩, hx3, by linarith, by linarith⟩

/-- Each of the four trapezoidal blocks of `puncturedSquare` is star-convex about its center. -/
theorem puncturedSquare_blocks_starConvex (b : Fin 4) :
    StarConvex ℝ (puncturedSquareCenter b) (puncturedSquareBlock b) := fun y hy s t hs ht hst ↦ by
  fin_cases b <;>
    simp only [puncturedSquareBlock, puncturedSquareCenter, Set.mem_ofPred_eq, WithLp.ofLp_add,
      WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec2_zero, vec2_one] at hy ⊢ <;>
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private lemma disjoint_interior_of_linear_sep {S T : Set (EuclideanSpace ℝ (Fin 2))}
    (a b c : ℝ) (ha : a ≠ 0)
    (hS : ∀ θ ∈ S, a * θ 0 + b * θ 1 ≤ c) (hT : ∀ θ ∈ T, c ≤ a * θ 0 + b * θ 1) :
    Disjoint (interior S) (interior T) := Set.disjoint_left.mpr fun θ hθS hθT ↦ by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (mem_interior_iff_mem_nhds.mp hθS) (mem_interior_iff_mem_nhds.mp hθT))
  let v : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![r / 2, 0]
  have hnorm : ‖v‖ = r / 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, vec2_zero, vec2_one, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_zero, zero_pow two_ne_zero, add_zero, sq_abs,
      Real.sqrt_sq (by linarith)]
  have hptST : θ + v ∈ S ∩ T :=
    hball (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hnorm]; linarith)
  have heq1 := le_antisymm (hS θ (interior_subset hθS)) (hT θ (interior_subset hθT))
  have heq2 : a * (θ 0 + r / 2) + b * θ 1 = c := by
    simpa only [WithLp.ofLp_add, Pi.add_apply, v, vec2_zero, vec2_one, add_zero] using
      le_antisymm (hS _ hptST.1) (hT _ hptST.2)
  exact (mul_ne_zero ha (by linarith)) (by linarith : a * (r / 2) = 0)

private lemma puncturedSquareBlock_disjoint_lt {i j : Fin 4} (hij : i < j) :
    Disjoint (interior (puncturedSquareBlock i)) (interior (puncturedSquareBlock j)) := by
  fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
  · refine disjoint_interior_of_linear_sep 1 1 3 one_ne_zero ?_ ?_ <;>
      (intro _ h; simp only [puncturedSquareBlock, Set.mem_ofPred_eq] at h; linarith)
  · exact (Set.disjoint_left.mpr fun _ h0 h2 ↦ by
      simp only [puncturedSquareBlock, Set.mem_ofPred_eq] at h0 h2; linarith
      ).mono interior_subset interior_subset
  · refine disjoint_interior_of_linear_sep 1 (-1) 0 one_ne_zero ?_ ?_ <;>
      (intro _ h; simp only [puncturedSquareBlock, Set.mem_ofPred_eq] at h; linarith)
  · refine disjoint_interior_of_linear_sep 1 (-1) 0 one_ne_zero ?_ ?_ <;>
      (intro _ h; simp only [puncturedSquareBlock, Set.mem_ofPred_eq] at h; linarith)
  · exact (Set.disjoint_left.mpr fun _ h1 h3 ↦ by
      simp only [puncturedSquareBlock, Set.mem_ofPred_eq] at h1 h3; linarith
      ).mono interior_subset interior_subset
  · refine (disjoint_interior_of_linear_sep 1 1 3 one_ne_zero ?_ ?_).symm <;>
      (intro _ h; simp only [puncturedSquareBlock, Set.mem_ofPred_eq] at h; linarith)

/-- The four-block decomposition of `puncturedSquare` is a valid SB trimming partition. -/
theorem puncturedSquare_isValidSBTrimmingPartition :
    IsValidSBTrimmingPartition
      {θ | 0 ≤ θ 0 ∧ θ 0 ≤ 3 ∧ 0 ≤ θ 1 ∧ θ 1 ≤ 3}
      {θ | 1 < θ 0 ∧ θ 0 < 2 ∧ 1 < θ 1 ∧ θ 1 < 2}
      puncturedSquareBlock puncturedSquareCenter
      puncturedSquareAdj puncturedSquareCutQ0 puncturedSquareCutQ1 := by
  refine ⟨?_, puncturedSquare_blocks_starConvex, fun i j hij ↦
    (lt_or_gt_of_ne hij).elim puncturedSquareBlock_disjoint_lt
      fun h ↦ (puncturedSquareBlock_disjoint_lt h).symm, ?_⟩
  · rw [puncturedSquare_starBlock_cover]; ext θ
    simp only [mem_puncturedSquare_iff, Set.mem_sdiff, Set.mem_ofPred_eq, and_assoc]
  · intro b₁ b₂ hadj; subst hadj
    rw [(by decide : ∀ k : Fin 4, k + 1 = match k with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0) b₁]
    fin_cases b₁ <;>
      refine ⟨fun h ↦ by
        have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
        simp only [puncturedSquareCutQ0, puncturedSquareCutQ1, WithLp.ofLp_sub, Pi.sub_apply,
          vec2_zero, WithLp.ofLp_zero, Pi.zero_apply] at h0; norm_num at h0,
        fun ξ hξ ↦ by
          constructor <;>
            (simp only [puncturedSquareBlock, puncturedSquareCutQ0, puncturedSquareCutQ1,
               Set.mem_ofPred_eq, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
               Pi.smul_apply, smul_eq_mul, vec2_zero, vec2_one]
             exact ⟨by linarith [hξ.1, hξ.2], by linarith [hξ.1, hξ.2],
               by linarith [hξ.1, hξ.2], by linarith [hξ.1, hξ.2]⟩),
        by simp only [Isoparametric.det2_apply, puncturedSquareCutQ0, puncturedSquareCutQ1,
          puncturedSquareCenter, WithLp.ofLp_sub, Pi.sub_apply, vec2_zero, vec2_one]; norm_num⟩

/-- All four diagonal cut interfaces of `puncturedSquare` satisfy quasi AS-$G^1$ gluing at
`(cL1, cL2, cR1) = (1, 0, 1)` and full AS-$G^1$ regularity at `(1/2, 1/2, 1/2)`. -/
theorem puncturedSquare_interBlock_asg1 {b₁ b₂ : Fin 4} (hadj : puncturedSquareAdj b₁ b₂) :
    Isoparametric.SatisfiesASG1Gluing
      (sbBlockLeftPatch (puncturedSquareCenter b₁)
        (puncturedSquareCutQ0 b₁ b₂) (puncturedSquareCutQ1 b₁ b₂) 1 0)
      (sbBlockRightPatch (puncturedSquareCenter b₂)
        (puncturedSquareCutQ0 b₁ b₂) (puncturedSquareCutQ1 b₁ b₂) 1) ∧
    Isoparametric.IsAnalysisSuitableG1
      (sbBlockLeftPatch (puncturedSquareCenter b₁)
        (puncturedSquareCutQ0 b₁ b₂) (puncturedSquareCutQ1 b₁ b₂) (1 / 2) (1 / 2))
      (sbBlockRightPatch (puncturedSquareCenter b₂)
        (puncturedSquareCutQ0 b₁ b₂) (puncturedSquareCutQ1 b₁ b₂) (1 / 2)) :=
  ⟨isValidSBTrimmingPartition_interBlock_asg1 puncturedSquare_isValidSBTrimmingPartition
      zero_lt_one zero_lt_one (add_zero 1) hadj,
    isValidSBTrimmingPartition_interBlock_full_asg1 puncturedSquare_isValidSBTrimmingPartition
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hadj⟩

end Papers.arxiv_2304_05857
