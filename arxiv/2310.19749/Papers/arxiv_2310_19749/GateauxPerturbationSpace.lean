module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristina Topalova, Nadia Zlateva,
   "Simultaneous perturbed minimization of a convergent sequence of functions",
   arXiv:2310.19749, https://arxiv.org/abs/2310.19749, DOI:
   https://doi.org/10.1080/02331934.2024.2386112. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.Gateaux
public import Papers.arxiv_2310_19749.PerturbationSpace

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Gâteaux-Smooth Perturbation Space $\mathcal{P}_1^G$

Gâteaux-differentiable bounded Lipschitz Banach space $\mathcal{P}_1^G$ on a real normed space
`E`: its norm `‖g‖ = max ‖g‖_∞ ‖g'‖_∞` (using the continuous linear Gâteaux derivative
`gateauxDeriv ℝ g x`), completeness, and verification that $\mathcal{P}_1^G$ is a perturbation
space when `E` admits a Lipschitz bump function Gâteaux differentiable away from `0` (and in
particular when `‖·‖` is Gâteaux differentiable away from `0`).

## Main declarations

- `Papers.arxiv_2310_19749.BoundedLipschitzGDerivFunction`: Banach space $\mathcal{P}_1^G$ of
  bounded, globally Lipschitz, Gâteaux-differentiable functions `g : E → ℝ` under
  `‖g‖ = max ‖(g : E →ᵇ ℝ)‖ (⨆ x : E, ‖gateauxDeriv ℝ (g : E → ℝ) x‖)`.
- `iSup_norm_gateauxDeriv_eq_lipschitzSeminorm` and `norm_eq_max_lipschitzSeminorm`
  (in `Papers.arxiv_2310_19749.BoundedLipschitzGDerivFunction`):
  identification of `⨆ x, ‖gateauxDeriv ℝ g x‖` with `Metric.lipschitzSeminorm g`.
- `Papers.arxiv_2310_19749.BoundedLipschitzGDerivFunction.isPerturbationSpace_of_bump`:
  $\mathcal{P}_1^G$ is a perturbation space when `E` admits a Lipschitz bump function Gâteaux
  differentiable away from `0`.
- `Papers.arxiv_2310_19749.BoundedLipschitzGDerivFunction.isPerturbationSpace`:
  $\mathcal{P}_1^G$ is a perturbation space when `‖·‖` is Gâteaux differentiable away from `0`.

## Source correspondence

- `main.tex`: Section 3 (lines 304–308, 339).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped BoundedContinuousFunction NNReal

namespace Papers.arxiv_2310_19749

open VariationalAnalysis

/-- The Banach space $\mathcal{P}_1^G$ of all bounded, globally Lipschitz, Gâteaux-differentiable
real functions `f : E → ℝ` on a real normed space `E`, equipped with the norm
`‖g‖ = max ‖(g : E →ᵇ ℝ)‖ (⨆ x : E, ‖gateauxDeriv ℝ (g : E → ℝ) x‖)`. -/
structure BoundedLipschitzGDerivFunction (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Underlying bounded continuous function paired with global Gâteaux differentiability and
  global Lipschitz continuity. -/
  val : { f : E →ᵇ ℝ //
    (∀ x : E, GateauxDifferentiableAt ℝ (f : E → ℝ) x) ∧ Metric.IsLipschitz (f : E → ℝ) }

namespace BoundedLipschitzGDerivFunction

section BasicAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `FunLike` coercion sending `g : BoundedLipschitzGDerivFunction E` to `E → ℝ`. -/
instance instFunLike : FunLike (BoundedLipschitzGDerivFunction E) E ℝ where
  coe g := g.val.1
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact Subtype.ext (DFunLike.coe_injective h)

/-- Extensionality for `BoundedLipschitzGDerivFunction` via pointwise equality. -/
@[ext]
theorem ext {f g : BoundedLipschitzGDerivFunction E} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Underlying bounded continuous function `E →ᵇ ℝ`. -/
def toBoundedContinuousFunction (g : BoundedLipschitzGDerivFunction E) : E →ᵇ ℝ :=
  g.val.1

@[simp]
lemma coe_toBoundedContinuousFunction (g : BoundedLipschitzGDerivFunction E) :
    ((g.toBoundedContinuousFunction : E →ᵇ ℝ) : E → ℝ) = g :=
  rfl

@[simp]
lemma toBoundedContinuousFunction_apply (g : BoundedLipschitzGDerivFunction E) (x : E) :
    g.toBoundedContinuousFunction x = g x :=
  rfl

/-- Every `g : BoundedLipschitzGDerivFunction E` is Gâteaux differentiable at every point. -/
theorem gateauxDifferentiableAt (g : BoundedLipschitzGDerivFunction E) (x : E) :
    GateauxDifferentiableAt ℝ (g : E → ℝ) x :=
  g.val.2.1 x

/-- Witness `HasGateauxDerivAt` for `g : BoundedLipschitzGDerivFunction E` with derivative
`gateauxDeriv ℝ (g : E → ℝ) x`. -/
theorem hasGateauxDerivAt (g : BoundedLipschitzGDerivFunction E) (x : E) :
    HasGateauxDerivAt (g : E → ℝ) (gateauxDeriv ℝ (g : E → ℝ) x) x :=
  (g.gateauxDifferentiableAt x).hasGateauxDerivAt

/-- Every `g : BoundedLipschitzGDerivFunction E` is globally Lipschitz. -/
theorem isLipschitz (g : BoundedLipschitzGDerivFunction E) : Metric.IsLipschitz (g : E → ℝ) :=
  g.val.2.2

/-- Every `g : BoundedLipschitzGDerivFunction E` is uniformly continuous. -/
theorem uniformContinuous (g : BoundedLipschitzGDerivFunction E) : UniformContinuous (g : E → ℝ) :=
  g.isLipschitz.uniformContinuous

/-- The family of operator norms `‖gateauxDeriv ℝ (g : E → ℝ) x‖` is bounded above. -/
theorem bddAbove_norm_gateauxDeriv (g : BoundedLipschitzGDerivFunction E) :
    BddAbove (Set.range fun x : E ↦ ‖gateauxDeriv ℝ (g : E → ℝ) x‖) := by
  obtain ⟨L, hL⟩ := g.isLipschitz
  refine ⟨L, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (g.hasGateauxDerivAt x).opNorm_le_of_lipschitzOn univ_mem (lipschitzOnWith_univ.mpr hL)

/-- Construct a `BoundedLipschitzGDerivFunction E` from a bounded continuous globally
Gâteaux-differentiable Lipschitz function. -/
def mkOfGateauxDifferentiableIsLipschitz (f : E →ᵇ ℝ)
    (hd : ∀ x : E, GateauxDifferentiableAt ℝ (f : E → ℝ) x)
    (hl : Metric.IsLipschitz (f : E → ℝ)) : BoundedLipschitzGDerivFunction E :=
  ⟨⟨f, hd, hl⟩⟩

@[simp]
lemma mkOfGateauxDifferentiableIsLipschitz_apply (f : E →ᵇ ℝ)
    (hd : ∀ x : E, GateauxDifferentiableAt ℝ (f : E → ℝ) x)
    (hl : Metric.IsLipschitz (f : E → ℝ)) (x : E) :
    mkOfGateauxDifferentiableIsLipschitz f hd hl x = f x :=
  rfl

/-- Construct a `BoundedLipschitzGDerivFunction E` from `f : E → ℝ`, a derivative family `D`, a
uniform bound on `f`, and a uniform operator-norm bound on `‖D x‖`. -/
noncomputable def mkOfBoundedGateauxDeriv (f : E → ℝ) (D : E → E →L[ℝ] ℝ) {C M : ℝ}
    (hfC : ∀ x : E, |f x| ≤ C) (hfD : ∀ x : E, HasGateauxDerivAt f (D x) x)
    (hDM : ∀ x : E, ‖D x‖ ≤ M) : BoundedLipschitzGDerivFunction E :=
  have hd : ∀ x : E, GateauxDifferentiableAt ℝ f x := fun x ↦
    (hfD x).gateauxDifferentiableAt
  let K : ℝ≥0 := ⟨max M 0, le_max_right M 0⟩
  have hlip : LipschitzWith K f := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, dist_eq_norm]
    have hbd := convex_univ.norm_image_sub_le_of_norm_hasGateauxDerivWithinAt_le
      (mem_univ y) (mem_univ x)
      (fun z _ ↦ (hfD z).hasGateauxDerivWithinAt univ)
      (fun z _ ↦ (hDM z).trans (le_max_left M 0))
    rw [Real.norm_eq_abs] at hbd
    exact hbd
  mkOfGateauxDifferentiableIsLipschitz
    (BoundedContinuousFunction.ofNormedAddCommGroup f hlip.continuous C hfC)
    hd hlip.isLipschitz

@[simp]
lemma mkOfBoundedGateauxDeriv_apply (f : E → ℝ) (D : E → E →L[ℝ] ℝ) {C M : ℝ}
    (hfC : ∀ x : E, |f x| ≤ C) (hfD : ∀ x : E, HasGateauxDerivAt f (D x) x)
    (hDM : ∀ x : E, ‖D x‖ ≤ M) (x : E) :
    mkOfBoundedGateauxDeriv f D hfC hfD hDM x = f x :=
  rfl

/-- Zero function in `BoundedLipschitzGDerivFunction E`. -/
instance instZero : Zero (BoundedLipschitzGDerivFunction E) where
  zero := mkOfGateauxDifferentiableIsLipschitz 0
    (fun x ↦ (hasGateauxDerivAt_const (0 : ℝ) x).gateauxDifferentiableAt)
    Metric.isLipschitz_zero

/-- Pointwise sum in `BoundedLipschitzGDerivFunction E`. -/
instance instAdd : Add (BoundedLipschitzGDerivFunction E) where
  add f g := mkOfGateauxDifferentiableIsLipschitz
    (f.toBoundedContinuousFunction + g.toBoundedContinuousFunction)
    (fun x ↦ (f.gateauxDifferentiableAt x).add (g.gateauxDifferentiableAt x))
    (f.isLipschitz.add g.isLipschitz)

/-- Pointwise negation in `BoundedLipschitzGDerivFunction E`. -/
noncomputable instance instNeg : Neg (BoundedLipschitzGDerivFunction E) where
  neg f := mkOfGateauxDifferentiableIsLipschitz (-f.toBoundedContinuousFunction)
    (fun x ↦ (f.gateauxDifferentiableAt x).neg) f.isLipschitz.neg

/-- Pointwise difference in `BoundedLipschitzGDerivFunction E`. -/
noncomputable instance instSub : Sub (BoundedLipschitzGDerivFunction E) where
  sub f g := mkOfGateauxDifferentiableIsLipschitz
    (f.toBoundedContinuousFunction - g.toBoundedContinuousFunction)
    (fun x ↦ (f.gateauxDifferentiableAt x).sub (g.gateauxDifferentiableAt x))
    (f.isLipschitz.sub g.isLipschitz)

/-- Real scalar multiplication in `BoundedLipschitzGDerivFunction E`. -/
instance instSMul : SMul ℝ (BoundedLipschitzGDerivFunction E) where
  smul c f := mkOfGateauxDifferentiableIsLipschitz (c • f.toBoundedContinuousFunction)
    (fun x ↦ (f.gateauxDifferentiableAt x).const_smul c) (f.isLipschitz.smul c)

@[simp] lemma zero_apply (x : E) : (0 : BoundedLipschitzGDerivFunction E) x = 0 := rfl
@[simp] lemma add_apply (f g : BoundedLipschitzGDerivFunction E) (x : E) :
    (f + g) x = f x + g x := rfl
@[simp] lemma neg_apply (f : BoundedLipschitzGDerivFunction E) (x : E) :
    (-f) x = -f x := rfl
@[simp] lemma sub_apply (f g : BoundedLipschitzGDerivFunction E) (x : E) :
    (f - g) x = f x - g x := rfl
@[simp] lemma smul_apply (c : ℝ) (f : BoundedLipschitzGDerivFunction E) (x : E) :
    (c • f) x = c * f x := rfl

@[simp] lemma toBoundedContinuousFunction_zero :
    (0 : BoundedLipschitzGDerivFunction E).toBoundedContinuousFunction = 0 := rfl
@[simp] lemma toBoundedContinuousFunction_add (f g : BoundedLipschitzGDerivFunction E) :
    (f + g).toBoundedContinuousFunction =
      f.toBoundedContinuousFunction + g.toBoundedContinuousFunction := rfl
@[simp] lemma toBoundedContinuousFunction_neg (f : BoundedLipschitzGDerivFunction E) :
    (-f).toBoundedContinuousFunction = -f.toBoundedContinuousFunction := rfl
@[simp] lemma toBoundedContinuousFunction_sub (f g : BoundedLipschitzGDerivFunction E) :
    (f - g).toBoundedContinuousFunction =
      f.toBoundedContinuousFunction - g.toBoundedContinuousFunction := rfl
@[simp] lemma toBoundedContinuousFunction_smul (c : ℝ) (f : BoundedLipschitzGDerivFunction E) :
    (c • f).toBoundedContinuousFunction = c • f.toBoundedContinuousFunction := rfl

/-- Additive commutative group structure on `BoundedLipschitzGDerivFunction E`. -/
noncomputable instance instAddCommGroup :
    AddCommGroup (BoundedLipschitzGDerivFunction E) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by ext x; exact add_assoc (a x) (b x) (c x)
  zero_add a := by ext x; exact zero_add (a x)
  add_zero a := by ext x; exact add_zero (a x)
  neg_add_cancel a := by ext x; exact neg_add_cancel (a x)
  add_comm a b := by ext x; exact add_comm (a x) (b x)
  sub_eq_add_neg a b := by ext x; exact sub_eq_add_neg (a x) (b x)

/-- Real vector space structure on `BoundedLipschitzGDerivFunction E`. -/
instance instModule : Module ℝ (BoundedLipschitzGDerivFunction E) where
  one_smul a := by ext x; exact one_smul ℝ (a x)
  mul_smul c d a := by ext x; exact mul_smul c d (a x)
  smul_zero c := by ext x; exact smul_zero c
  smul_add c a b := by ext x; exact smul_add c (a x) (b x)
  add_smul c d a := by ext x; exact add_smul c d (a x)
  zero_smul a := by ext x; exact zero_smul ℝ (a x)

/-- Norm `‖g‖ = max ‖(g : E →ᵇ ℝ)‖ (⨆ x : E, ‖gateauxDeriv ℝ (g : E → ℝ) x‖)`. -/
noncomputable instance instNorm : Norm (BoundedLipschitzGDerivFunction E) where
  norm g := max ‖g.toBoundedContinuousFunction‖ (⨆ x : E, ‖gateauxDeriv ℝ (g : E → ℝ) x‖)

/-- Definitional unfolding of the norm on `BoundedLipschitzGDerivFunction E`. -/
theorem norm_def (g : BoundedLipschitzGDerivFunction E) :
    ‖g‖ = max ‖g.toBoundedContinuousFunction‖
      (⨆ x : E, ‖gateauxDeriv ℝ (g : E → ℝ) x‖) :=
  rfl

private lemma iSup_norm_gateauxDeriv_nonneg (g : BoundedLipschitzGDerivFunction E) :
    0 ≤ ⨆ x : E, ‖gateauxDeriv ℝ (g : E → ℝ) x‖ :=
  (norm_nonneg _).trans (le_ciSup g.bddAbove_norm_gateauxDeriv 0)

private lemma iSup_norm_gateauxDeriv_add_le (f g : BoundedLipschitzGDerivFunction E) :
    (⨆ x : E, ‖gateauxDeriv ℝ ((f + g : BoundedLipschitzGDerivFunction E) : E → ℝ) x‖) ≤
      (⨆ x : E, ‖gateauxDeriv ℝ (f : E → ℝ) x‖) +
        ⨆ x : E, ‖gateauxDeriv ℝ (g : E → ℝ) x‖ := by
  refine ciSup_le fun x ↦ ?_
  have hsum : ((f + g : BoundedLipschitzGDerivFunction E) : E → ℝ) =
      fun y ↦ f y + g y := rfl
  rw [hsum, gateauxDeriv_add (f.gateauxDifferentiableAt x) (g.gateauxDifferentiableAt x)]
  exact (norm_add_le _ _).trans (add_le_add (le_ciSup f.bddAbove_norm_gateauxDeriv x)
    (le_ciSup g.bddAbove_norm_gateauxDeriv x))

private lemma iSup_norm_gateauxDeriv_smul (c : ℝ) (f : BoundedLipschitzGDerivFunction E) :
    (⨆ x : E, ‖gateauxDeriv ℝ ((c • f : BoundedLipschitzGDerivFunction E) : E → ℝ) x‖) =
      |c| * ⨆ x : E, ‖gateauxDeriv ℝ (f : E → ℝ) x‖ := by
  have hsmul : ((c • f : BoundedLipschitzGDerivFunction E) : E → ℝ) = fun y ↦ c • f y := rfl
  have hpt : ∀ x : E,
      ‖gateauxDeriv ℝ ((c • f : BoundedLipschitzGDerivFunction E) : E → ℝ) x‖ =
        |c| * ‖gateauxDeriv ℝ (f : E → ℝ) x‖ := by
    intro x
    rw [hsmul, gateauxDeriv_const_smul (f.gateauxDifferentiableAt x), norm_smul, Real.norm_eq_abs]
  simp_rw [hpt]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    refine le_antisymm ?_ ?_
    · exact ciSup_le fun x ↦
        mul_le_mul_of_nonneg_left (le_ciSup f.bddAbove_norm_gateauxDeriv x) hc_pos.le
    · rw [← le_div_iff₀' hc_pos]
      refine ciSup_le fun x ↦ ?_
      rw [le_div_iff₀' hc_pos]
      have hbd : BddAbove (Set.range fun y : E ↦ |c| * ‖gateauxDeriv ℝ (f : E → ℝ) y‖) := by
        simpa only [← hpt] using (c • f).bddAbove_norm_gateauxDeriv
      exact le_ciSup hbd x

/-- Normed-space axioms for `BoundedLipschitzGDerivFunction E`. -/
theorem normedSpaceCore : NormedSpace.Core ℝ (BoundedLipschitzGDerivFunction E) where
  norm_nonneg g := le_max_of_le_left (norm_nonneg g.toBoundedContinuousFunction)
  norm_smul c g := by
    rw [norm_def, norm_def, toBoundedContinuousFunction_smul, norm_smul, Real.norm_eq_abs,
      iSup_norm_gateauxDeriv_smul, mul_max_of_nonneg _ _ (abs_nonneg c)]
  norm_triangle f g := by
    have h1 : ‖(f + g).toBoundedContinuousFunction‖ ≤
        ‖f.toBoundedContinuousFunction‖ + ‖g.toBoundedContinuousFunction‖ := by
      simpa only [toBoundedContinuousFunction_add] using
        norm_add_le f.toBoundedContinuousFunction g.toBoundedContinuousFunction
    have h2 := iSup_norm_gateauxDeriv_add_le f g
    rw [norm_def, norm_def, norm_def]
    exact max_le (h1.trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      (h2.trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  norm_eq_zero_iff g := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hmax : max ‖g.toBoundedContinuousFunction‖
          (⨆ x : E, ‖gateauxDeriv ℝ (g : E → ℝ) x‖) = 0 := h
      have hnorm : ‖g.toBoundedContinuousFunction‖ = 0 :=
        le_antisymm ((le_max_left _ _).trans_eq hmax) (norm_nonneg _)
      rw [norm_eq_zero] at hnorm
      ext x
      exact DFunLike.congr_fun hnorm x
    · rw [h, norm_def, toBoundedContinuousFunction_zero, norm_zero]
      have hfun : ((0 : BoundedLipschitzGDerivFunction E) : E → ℝ) = fun _ ↦ 0 := rfl
      simp [hfun]

/-- Normed group structure on `BoundedLipschitzGDerivFunction E`. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (BoundedLipschitzGDerivFunction E) :=
  NormedAddCommGroup.ofCore normedSpaceCore

/-- Real normed space structure on `BoundedLipschitzGDerivFunction E`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (BoundedLipschitzGDerivFunction E) :=
  NormedSpace.ofCore normedSpaceCore

/-- The uniform norm `‖g.toBoundedContinuousFunction‖` is bounded by `‖g‖`. -/
theorem norm_boundedContinuous_le (g : BoundedLipschitzGDerivFunction E) :
    ‖g.toBoundedContinuousFunction‖ ≤ ‖g‖ :=
  le_max_left _ _

/-- The supremum of `‖gateauxDeriv ℝ (g : E → ℝ) x‖` is bounded by `‖g‖`. -/
theorem iSup_norm_gateauxDeriv_le_norm (g : BoundedLipschitzGDerivFunction E) :
    (⨆ x : E, ‖gateauxDeriv ℝ (g : E → ℝ) x‖) ≤ ‖g‖ :=
  le_max_right _ _

/-- Pointwise bound `|g x| ≤ ‖g‖` for `g : BoundedLipschitzGDerivFunction E`. -/
theorem norm_apply_le (g : BoundedLipschitzGDerivFunction E) (x : E) : |g x| ≤ ‖g‖ :=
  (g.toBoundedContinuousFunction.norm_coe_le_norm x).trans g.norm_boundedContinuous_le

/-- Pointwise Gâteaux derivative bound `‖gateauxDeriv ℝ (g : E → ℝ) x‖ ≤ ‖g‖`. -/
theorem norm_gateauxDeriv_le (g : BoundedLipschitzGDerivFunction E) (x : E) :
    ‖gateauxDeriv ℝ (g : E → ℝ) x‖ ≤ ‖g‖ :=
  (le_ciSup g.bddAbove_norm_gateauxDeriv x).trans g.iSup_norm_gateauxDeriv_le_norm

/-- Identification of `⨆ x : E, ‖gateauxDeriv ℝ (g : E → ℝ) x‖` with the optimal Lipschitz
seminorm `Metric.lipschitzSeminorm (g : E → ℝ)`. -/
theorem iSup_norm_gateauxDeriv_eq_lipschitzSeminorm (g : BoundedLipschitzGDerivFunction E) :
    (⨆ x : E, ‖gateauxDeriv ℝ (g : E → ℝ) x‖) = Metric.lipschitzSeminorm (g : E → ℝ) := by
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun x ↦ ?_
    exact (g.hasGateauxDerivAt x).opNorm_le_of_lipschitzOn univ_mem
      (lipschitzOnWith_univ.mpr g.isLipschitz.lipschitzWith_lipschitzSeminorm)
  · let M : ℝ := ⨆ x : E, ‖gateauxDeriv ℝ (g : E → ℝ) x‖
    have hM_nonneg : 0 ≤ M := iSup_norm_gateauxDeriv_nonneg g
    let K : ℝ≥0 := ⟨M, hM_nonneg⟩
    have hlip : LipschitzWith K (g : E → ℝ) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [Real.dist_eq, dist_eq_norm]
      have hbd := convex_univ.norm_image_sub_le_of_norm_hasGateauxDerivWithinAt_le
        (mem_univ y) (mem_univ x)
        (fun z _ ↦ (g.hasGateauxDerivAt z).hasGateauxDerivWithinAt univ)
        (fun z _ ↦ le_ciSup g.bddAbove_norm_gateauxDeriv z)
      rw [Real.norm_eq_abs] at hbd
      exact hbd
    exact Metric.lipschitzSeminorm_le_coe hlip

/-- Expression of `‖g‖` as
`max ‖g.toBoundedContinuousFunction‖ (Metric.lipschitzSeminorm (g : E → ℝ))`. -/
theorem norm_eq_max_lipschitzSeminorm (g : BoundedLipschitzGDerivFunction E) :
    ‖g‖ = max ‖g.toBoundedContinuousFunction‖ (Metric.lipschitzSeminorm (g : E → ℝ)) := by
  rw [norm_def, g.iSup_norm_gateauxDeriv_eq_lipschitzSeminorm]

private lemma hasDerivAt_line_of_hasGateauxDerivAt {f : E → ℝ} {f' : E → E →L[ℝ] ℝ}
    (hf : ∀ z : E, HasGateauxDerivAt f (f' z) z) (x v : E) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ f (x + τ • v)) (f' (x + t • v) v) t := by
  have hd0 : HasDerivAt (fun h : ℝ ↦ f ((x + t • v) + h • v)) (f' (x + t • v) v) 0 :=
    hf (x + t • v) v
  have hshift : HasDerivAt (fun τ : ℝ ↦ τ - t) 1 t := (hasDerivAt_id' t).sub_const t
  have hcomp := hd0.comp_of_eq t hshift (sub_self t).symm
  convert hcomp using 1
  · ext τ
    dsimp [Function.comp_def]
    congr 1
    rw [sub_smul]
    abel
  · ring

/-- Completeness of $\mathcal{P}_1^G$ via `hasDerivAt_of_tendstoUniformly` on each line. -/
instance instCompleteSpace : CompleteSpace (BoundedLipschitzGDerivFunction E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hbcf_cauchy : CauchySeq (fun n ↦ (u n).toBoundedContinuousFunction) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hsub : (u m - u n).toBoundedContinuousFunction =
        (u m).toBoundedContinuousFunction - (u n).toBoundedContinuousFunction :=
      toBoundedContinuousFunction_sub (u m) (u n)
    rw [← hsub]
    exact ((u m - u n).norm_boundedContinuous_le).trans_lt
      (by simpa [dist_eq_norm] using hN m hm n hn)
  have hdrv_cauchy : ∀ x : E, CauchySeq (fun n ↦ gateauxDeriv ℝ ((u n : _) : E → ℝ) x) := by
    intro x
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm, ← gateauxDeriv_sub ((u m).gateauxDifferentiableAt x)
      ((u n).gateauxDifferentiableAt x)]
    exact ((u m - u n).norm_gateauxDeriv_le x).trans_lt (by simpa [dist_eq_norm] using hN m hm n hn)
  obtain ⟨g₀, hg₀⟩ := cauchySeq_tendsto_of_complete hbcf_cauchy
  choose D₀ hD₀ using fun x : E ↦ cauchySeq_tendsto_of_complete (hdrv_cauchy x)
  rw [Metric.cauchySeq_iff] at hu
  have h_unif_bound : ∀ {ε : ℝ} {N : ℕ},
      (∀ m ≥ N, ∀ n ≥ N, ‖u m - u n‖ < ε) →
      ∀ n ≥ N, ∀ x : E, ‖gateauxDeriv ℝ ((u n : _) : E → ℝ) x - D₀ x‖ ≤ ε := by
    intro ε N hN n hn x
    have htend : Tendsto (fun m ↦ ‖gateauxDeriv ℝ ((u n : _) : E → ℝ) x -
        gateauxDeriv ℝ ((u m : _) : E → ℝ) x‖) atTop
          (𝓝 ‖gateauxDeriv ℝ ((u n : _) : E → ℝ) x - D₀ x‖) :=
      (tendsto_const_nhds.sub (hD₀ x)).norm
    refine le_of_tendsto htend (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
    rw [← gateauxDeriv_sub ((u n).gateauxDifferentiableAt x) ((u m).gateauxDifferentiableAt x)]
    exact ((u n - u m).norm_gateauxDeriv_le x).trans (hN n hn m hm).le
  have h_unif_drv :
      TendstoUniformly (fun n x ↦ gateauxDeriv ℝ ((u n : _) : E → ℝ) x) D₀ atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
    refine eventually_atTop.mpr ⟨N, fun n hn x ↦ ?_⟩
    rw [dist_comm, dist_eq_norm]
    exact (h_unif_bound (fun m hm k hk ↦ by simpa [dist_eq_norm] using hN m hm k hk)
      n hn x).trans_lt (half_lt_self hε)
  have hg₀_unif : TendstoUniformly (fun n ↦ ((u n).toBoundedContinuousFunction : E → ℝ))
      (g₀ : E → ℝ) atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hg₀
  have h_pt_fn : ∀ x : E, Tendsto (fun n ↦ (u n).toBoundedContinuousFunction x) atTop (𝓝 (g₀ x)) :=
    fun x ↦ hg₀_unif.tendsto_at x
  have h_gderiv : ∀ x : E, HasGateauxDerivAt (g₀ : E → ℝ) (D₀ x) x := by
    intro x v
    have h_line_unif : TendstoUniformly
        (fun n (t : ℝ) ↦ gateauxDeriv ℝ ((u n : _) : E → ℝ) (x + t • v) v)
        (fun t : ℝ ↦ D₀ (x + t • v) v) atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hu (ε / (2 * (‖v‖ + 1))) (by positivity)
      refine eventually_atTop.mpr ⟨N, fun n hn t ↦ ?_⟩
      have hsub_val :
          gateauxDeriv ℝ ((u n : _) : E → ℝ) (x + t • v) v - D₀ (x + t • v) v =
            (gateauxDeriv ℝ ((u n : _) : E → ℝ) (x + t • v) - D₀ (x + t • v)) v := rfl
      rw [dist_comm, Real.dist_eq, hsub_val]
      have h_op : ‖gateauxDeriv ℝ ((u n : _) : E → ℝ) (x + t • v) - D₀ (x + t • v)‖ ≤
          ε / (2 * (‖v‖ + 1)) :=
        h_unif_bound (fun m hm k hk ↦ by simpa [dist_eq_norm] using hN m hm k hk) n hn (x + t • v)
      calc
        |(gateauxDeriv ℝ ((u n : _) : E → ℝ) (x + t • v) - D₀ (x + t • v)) v|
            ≤ ‖gateauxDeriv ℝ ((u n : _) : E → ℝ) (x + t • v) - D₀ (x + t • v)‖ * ‖v‖ := by
          rw [← Real.norm_eq_abs]
          exact ContinuousLinearMap.le_opNorm _ v
        _ ≤ (ε / (2 * (‖v‖ + 1))) * ‖v‖ :=
          mul_le_mul_of_nonneg_right h_op (norm_nonneg v)
        _ < (ε / (2 * (‖v‖ + 1))) * (‖v‖ + 1) :=
          mul_lt_mul_of_pos_left (lt_add_one ‖v‖) (by positivity)
        _ = ε / 2 := by
          have hv1 : ‖v‖ + 1 ≠ 0 := (add_pos_of_nonneg_of_pos (norm_nonneg v) zero_lt_one).ne'
          field_simp [hv1]
        _ < ε := half_lt_self hε
    have h_line_deriv : ∀ᶠ n in atTop, ∀ t : ℝ,
        HasDerivAt (fun τ : ℝ ↦ (u n : E → ℝ) (x + τ • v))
          (gateauxDeriv ℝ ((u n : _) : E → ℝ) (x + t • v) v) t :=
      Eventually.of_forall fun n t ↦
        hasDerivAt_line_of_hasGateauxDerivAt (fun z ↦ (u n).hasGateauxDerivAt z) x v t
    have h_line_pt : ∀ t : ℝ,
        Tendsto (fun n ↦ (u n : E → ℝ) (x + t • v)) atTop (𝓝 ((g₀ : E → ℝ) (x + t • v))) :=
      fun t ↦ h_pt_fn (x + t • v)
    simpa [HasLineDerivAt] using hasDerivAt_of_tendstoUniformly h_line_unif h_line_deriv h_line_pt 0
  have hg₀_diff : ∀ x : E, GateauxDifferentiableAt ℝ (g₀ : E → ℝ) x := fun x ↦
    (h_gderiv x).gateauxDifferentiableAt
  obtain ⟨N₁, hN₁⟩ := hu 1 zero_lt_one
  have hD₀_bound : ∀ x : E, ‖D₀ x‖ ≤ ‖u N₁‖ + 1 := by
    intro x
    have hdiff_le : ‖gateauxDeriv ℝ ((u N₁ : _) : E → ℝ) x - D₀ x‖ ≤ 1 :=
      h_unif_bound (fun m hm k hk ↦ by simpa [dist_eq_norm] using hN₁ m hm k hk) N₁ le_rfl x
    calc
      ‖D₀ x‖ = ‖gateauxDeriv ℝ ((u N₁ : _) : E → ℝ) x -
          (gateauxDeriv ℝ ((u N₁ : _) : E → ℝ) x - D₀ x)‖ := by abel_nf
      _ ≤ ‖gateauxDeriv ℝ ((u N₁ : _) : E → ℝ) x‖ +
          ‖gateauxDeriv ℝ ((u N₁ : _) : E → ℝ) x - D₀ x‖ := norm_sub_le _ _
      _ ≤ ‖u N₁‖ + 1 := add_le_add ((u N₁).norm_gateauxDeriv_le x) hdiff_le
  have hg₀_lip : Metric.IsLipschitz (g₀ : E → ℝ) := by
    have hM_nonneg : 0 ≤ ‖u N₁‖ + 1 := add_nonneg (norm_nonneg _) zero_le_one
    let K : ℝ≥0 := ⟨‖u N₁‖ + 1, hM_nonneg⟩
    refine ⟨K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [Real.dist_eq, dist_eq_norm]
    have hbd := convex_univ.norm_image_sub_le_of_norm_hasGateauxDerivWithinAt_le
      (mem_univ y) (mem_univ x)
      (fun z _ ↦ (h_gderiv z).hasGateauxDerivWithinAt univ)
      (fun z _ ↦ hD₀_bound z)
    rw [Real.norm_eq_abs] at hbd
    exact hbd
  let g : BoundedLipschitzGDerivFunction E :=
    mkOfGateauxDifferentiableIsLipschitz g₀ hg₀_diff hg₀_lip
  refine ⟨g, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N₂, hN₂⟩ := hu (ε / 2) (half_pos hε)
  have h_bcf_ev : ∀ᶠ n in atTop, ‖(u n).toBoundedContinuousFunction - g₀‖ < ε := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hg₀
    exact hg₀ (Iio_mem_nhds hε)
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp h_bcf_ev
  refine ⟨max N₂ N₃, fun n hn ↦ ?_⟩
  have hn₂ : N₂ ≤ n := (le_max_left N₂ N₃).trans hn
  have hn₃ : N₃ ≤ n := (le_max_right N₂ N₃).trans hn
  have hg_bcf : g.toBoundedContinuousFunction = g₀ := rfl
  have h1 : ‖(u n - g).toBoundedContinuousFunction‖ < ε := by
    rw [toBoundedContinuousFunction_sub, hg_bcf]
    exact hN₃ n hn₃
  have h2 : (⨆ x : E, ‖gateauxDeriv ℝ ((u n - g : BoundedLipschitzGDerivFunction E) : E → ℝ) x‖) <
      ε := by
    refine (ciSup_le fun x ↦ ?_).trans_lt (half_lt_self hε)
    have hsub_drv : gateauxDeriv ℝ ((u n - g : BoundedLipschitzGDerivFunction E) : E → ℝ) x =
        gateauxDeriv ℝ ((u n : _) : E → ℝ) x - D₀ x := by
      have heq : ((u n - g : BoundedLipschitzGDerivFunction E) : E → ℝ) =
          fun y ↦ u n y - g₀ y := rfl
      rw [heq, gateauxDeriv_sub ((u n).gateauxDifferentiableAt x) (hg₀_diff x),
        (h_gderiv x).gateauxDeriv]
    rw [hsub_drv]
    exact h_unif_bound (fun m hm k hk ↦ by simpa [dist_eq_norm] using hN₂ m hm k hk) n hn₂ x
  rw [dist_eq_norm, norm_def]
  exact max_lt h1 h2

end BasicAPI

/-- Canonical linear embedding of `BoundedLipschitzGDerivFunction E` into
`BoundedContinuousFunction.uniformContinuousSubmodule ℝ E ℝ`. -/
noncomputable def toUniformContinuous (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    BoundedLipschitzGDerivFunction E →ₗ[ℝ]
      BoundedContinuousFunction.uniformContinuousSubmodule ℝ E ℝ where
  toFun g := ⟨g.toBoundedContinuousFunction,
    (BoundedContinuousFunction.mem_uniformContinuousSubmodule _).mpr g.uniformContinuous⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma coe_toUniformContinuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : BoundedLipschitzGDerivFunction E) :
    ((toUniformContinuous E g : E →ᵇ ℝ) : E → ℝ) = g :=
  rfl

private lemma hasGateauxDerivAt_norm_sq_of_norm_diff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hdiff : ∀ x : F, x ≠ 0 → GateauxDifferentiableAt ℝ (‖·‖) x) (z : F) :
    ∃ L : F →L[ℝ] ℝ, HasGateauxDerivAt (fun y : F ↦ ‖y‖ ^ 2) L z ∧ ‖L‖ ≤ 2 * ‖z‖ := by
  by_cases hz : z = 0
  · subst hz
    refine ⟨0, fun v ↦ ?_, by simp⟩
    have heq : (fun t : ℝ ↦ ‖(0 : F) + t • v‖ ^ 2) = fun t : ℝ ↦ t ^ 2 * ‖v‖ ^ 2 := by
      ext t
      rw [zero_add, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [HasLineDerivAt, heq, _root_.zero_apply]
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖v‖ ^ 2))
  · let L : F →L[ℝ] ℝ := gateauxDeriv ℝ (‖·‖) z
    have hL : HasGateauxDerivAt (‖·‖) L z := (hdiff z hz).hasGateauxDerivAt
    refine ⟨(2 * ‖z‖) • L, fun v ↦ ?_, ?_⟩
    · have hv : HasDerivAt (fun t : ℝ ↦ ‖z + t • v‖) (L v) 0 := hL v
      have hsq : HasDerivAt (fun t : ℝ ↦ ‖z + t • v‖ ^ 2) (2 * ‖z‖ * L v) 0 := by
        convert hv.mul hv using 1
        · ext t; exact sq _
        · simp [zero_smul, add_zero]; ring
      simpa [HasLineDerivAt, _root_.smul_apply, smul_eq_mul, mul_assoc] using hsq
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hL_le : ‖L‖ ≤ 1 :=
        (hL.opNorm_le_of_lipschitzOn univ_mem
          (lipschitzOnWith_univ.mpr
            (lipschitzWith_one_norm : LipschitzWith 1 (norm : F → ℝ)))).trans_eq
          NNReal.coe_one
      exact mul_le_of_le_one_right (by positivity) hL_le

private lemma isLipschitz_smoothTransition : Metric.IsLipschitz Real.smoothTransition := by
  have hsupp : HasCompactSupport (fderiv ℝ Real.smoothTransition) := by
    refine HasCompactSupport.of_support_subset_isCompact (K := Icc 0 1) isCompact_Icc fun t ht ↦ ?_
    rw [Function.mem_support, ne_eq] at ht
    by_contra hnot
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with ht0 | ht1
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] 0 :=
        Filter.eventually_of_mem (Iio_mem_nhds ht0) fun s hs ↦
          Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
      exact ht (by simp [hev.fderiv_eq])
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ 1 :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht1) fun s hs ↦
          Real.smoothTransition.one_of_one_le (le_of_lt hs)
      exact ht (by simp [hev.fderiv_eq])
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous
    (Real.smoothTransition.contDiff.continuous_fderiv one_ne_zero)
  refine ⟨⟨max C 0, le_max_right C 0⟩,
    lipschitzWith_of_nnNorm_fderiv_le (Real.smoothTransition.contDiff.differentiable one_ne_zero)
      fun t ↦ ?_⟩
  change ‖fderiv ℝ Real.smoothTransition t‖ ≤ max C 0
  exact (hC t).trans (le_max_left C 0)

private lemma exists_gateaux_bump_of_bump {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : F → ℝ) (hb_lip : Metric.IsLipschitz b) (hb_zero : b 0 ≠ 0)
    {r : ℝ} (hr_pos : 0 < r) (hb_supp : ∀ y : F, r ≤ ‖y‖ → b y = 0)
    (hb_diff : ∀ y : F, y ≠ 0 → GateauxDifferentiableAt ℝ b y) :
    ∃ b₁ : BoundedLipschitzGDerivFunction F,
      b₁ 0 = 1 ∧ (∀ y : F, 0 ≤ b₁ y ∧ b₁ y ≤ 1) ∧ ∀ y : F, r ≤ ‖y‖ → b₁ y = 0 := by
  obtain ⟨L, hL⟩ := hb_lip
  have hb_bd : ∀ y : F, |b y| ≤ |b 0| + L * r := by
    intro y
    by_cases hy : r ≤ ‖y‖
    · rw [hb_supp y hy, abs_zero]
      positivity
    · have hy_lt : ‖y‖ < r := lt_of_not_ge hy
      calc
        |b y| ≤ |b 0| + |b y - b 0| := by
          simpa [sub_eq_add_neg, add_comm] using abs_add_le (b 0) (b y - b 0)
        _ ≤ |b 0| + (L : ℝ) * dist y 0 := by
          gcongr
          simpa [Real.dist_eq] using hL.dist_le_mul y 0
        _ ≤ |b 0| + L * r := by
          rw [dist_zero_right]
          gcongr
  let M : ℝ := |b 0| + L * r
  let q : F → ℝ := fun y ↦ (b y / b 0) ^ 2
  have hq_lip : Metric.IsLipschitz q := by
    let K : ℝ := 2 * M * L / (b 0) ^ 2
    refine Metric.isLipschitz_iff_exists_real.mpr ⟨K, by positivity, fun x y ↦ ?_⟩
    rw [Real.dist_eq]
    have hfact : q x - q y = ((b x + b y) * (b x - b y)) / (b 0) ^ 2 := by
      dsimp [q]
      field_simp [hb_zero]
      ring
    rw [hfact, abs_div, abs_mul, abs_sq]
    have hsum : |b x + b y| ≤ 2 * M :=
      (abs_add_le (b x) (b y)).trans (by linarith [hb_bd x, hb_bd y])
    have hdiff : |b x - b y| ≤ L * dist x y := by
      simpa [Real.dist_eq] using hL.dist_le_mul x y
    calc
      |b x + b y| * |b x - b y| / b 0 ^ 2 = |b x + b y| * |b x - b y| / |b 0| ^ 2 := by
        rw [sq_abs]
      _ ≤ (2 * M) * (L * dist x y) / |b 0| ^ 2 := by gcongr
      _ = K * dist x y := by
        dsimp [K]
        rw [sq_abs]
        ring
  let φ : F → ℝ := fun y ↦ Real.smoothTransition (2 * q y - 1 / 2)
  have hφ_lip : Metric.IsLipschitz φ := by
    have haff : Metric.IsLipschitz (fun y : F ↦ 2 * q y - 1 / 2) :=
      (hq_lip.smul 2).sub (Metric.isLipschitz_const (1 / 2 : ℝ))
    exact isLipschitz_smoothTransition.comp haff
  have hφ_diff : ∀ y : F, GateauxDifferentiableAt ℝ φ y := by
    intro y
    by_cases hy : y = 0
    · subst hy
      have hcont : ContinuousAt (fun z : F ↦ 2 * q z - 1 / 2) 0 :=
        ((continuous_const.mul hq_lip.continuous).sub continuous_const).continuousAt
      have hval : (2 : ℝ) * q 0 - 1 / 2 = 3 / 2 := by
        simp [q, hb_zero]
        ring
      have hev : ∀ᶠ z in 𝓝 (0 : F), 1 < 2 * q z - 1 / 2 :=
        hcont (Ioi_mem_nhds (by linarith [hval]))
      have hcongr : φ =ᶠ[𝓝 (0 : F)] fun _ ↦ 1 :=
        hev.mono fun z hz ↦ Real.smoothTransition.one_of_one_le hz.le
      exact ((hasGateauxDerivAt_const (1 : ℝ) (0 : F)).congr_of_eventuallyEq
        hcongr).gateauxDifferentiableAt
    · let Lb : F →L[ℝ] ℝ := gateauxDeriv ℝ b y
      have hLb : HasGateauxDerivAt b Lb y := (hb_diff y hy).hasGateauxDerivAt
      let s₀ : ℝ := deriv Real.smoothTransition (2 * q y - 1 / 2) * (4 * b y / (b 0) ^ 2)
      refine ⟨s₀ • Lb, fun v ↦ ?_⟩
      have hv : HasDerivAt (fun t : ℝ ↦ b (y + t • v)) (Lb v) 0 := hLb v
      have hq_v : HasDerivAt (fun t : ℝ ↦ q (y + t • v))
          (2 * (b y / b 0) * (Lb v / b 0)) 0 := by
        have hdiv : HasDerivAt (fun t : ℝ ↦ b (y + t • v) / b 0) (Lb v / b 0) 0 :=
          hv.div_const (b 0)
        have hpow : HasDerivAt (fun t : ℝ ↦ (b (y + t • v) / b 0) ^ 2)
            (2 * (b y / b 0) * (Lb v / b 0)) 0 := by
          convert hdiv.mul hdiv using 1
          · ext t; exact sq _
          · simp [zero_smul, add_zero]; ring
        simpa [q] using hpow
      have haff_v : HasDerivAt (fun t : ℝ ↦ 2 * q (y + t • v) - 1 / 2)
          (2 * (2 * (b y / b 0) * (Lb v / b 0))) 0 :=
        (hq_v.const_mul 2).sub_const (1 / 2)
      have hsm_deriv : HasDerivAt Real.smoothTransition
          (deriv Real.smoothTransition (2 * q y - 1 / 2)) (2 * q (y + (0 : ℝ) • v) - 1 / 2) := by
        simpa [zero_smul, add_zero] using
          (Real.smoothTransition.contDiffAt.differentiableAt one_ne_zero).hasDerivAt
      have hcomp := hsm_deriv.comp 0 haff_v
      rw [HasLineDerivAt]
      refine hcomp.congr_deriv ?_
      simp only [_root_.smul_apply, smul_eq_mul, s₀]
      ring
  have hφ_bd : ∀ y : F, |φ y| ≤ 1 := fun y ↦ by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  let b₁ : BoundedLipschitzGDerivFunction F := mkOfGateauxDifferentiableIsLipschitz
    (BoundedContinuousFunction.ofNormedAddCommGroup φ hφ_lip.continuous 1 hφ_bd)
    hφ_diff hφ_lip
  refine ⟨b₁, ?_, fun y ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun y hy ↦ ?_⟩
  · change φ 0 = 1
    dsimp [φ, q]
    rw [div_self hb_zero]
    norm_num
  · change φ y = 0
    dsimp [φ, q]
    rw [hb_supp y hy]
    norm_num

private lemma isPerturbationSpace_of_boundedLipschitzGDeriv_bump
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b₁ : BoundedLipschitzGDerivFunction F) (hb_zero : b₁ 0 = 1)
    (hb_bounds : ∀ y : F, 0 ≤ b₁ y ∧ b₁ y ≤ 1)
    {r : ℝ} (hr_pos : 0 < r) (hb_supp : ∀ y : F, r ≤ ‖y‖ → b₁ y = 0) :
    IsPerturbationSpace F (BoundedLipschitzGDerivFunction F) (toUniformContinuous F) := by
  refine ⟨inferInstance, ⟨1, zero_lt_one, fun g x ↦ ?_⟩, fun ε hε ↦ ?_⟩
  · rw [one_mul]
    exact g.norm_apply_le x
  · by_cases hsub : Subsingleton F
    · refine ⟨1, zero_lt_one, fun x ↦ ⟨0, by simp [hε.le], ?_, ?_⟩⟩
      · rw [mem_epsMinimaSet]
        have h0 : (fun y : F ↦ (((toUniformContinuous F 0 : F →ᵇ ℝ) y : ℝ) : EReal)) =
            fun _ ↦ 0 := by
          ext y
          simp
        rw [h0]
        simp
      · exact Metric.ediam_le fun y _ z _ ↦ by
          rw [Subsingleton.elim y z, edist_self]
          exact zero_le
    · have hb_norm_ge : 1 ≤ ‖b₁‖ := by
        simpa [hb_zero] using b₁.norm_apply_le 0
      have hb_norm_pos : 0 < ‖b₁‖ := lt_of_lt_of_le zero_lt_one hb_norm_ge
      let s : ℝ := 2 * r / ε
      have hs_pos : 0 < s := by positivity
      let α : ℝ := min (ε / ‖b₁‖) (ε / (s * ‖b₁‖))
      have hα_pos : 0 < α :=
        lt_min (div_pos hε hb_norm_pos) (div_pos hε (mul_pos hs_pos hb_norm_pos))
      let δ : ℝ := α / 6
      have hδ_pos : 0 < δ := by positivity
      refine ⟨δ, hδ_pos, fun x ↦ ?_⟩
      let φ : F → ℝ := fun y ↦ -α * b₁ (s • (y - x))
      have hφ_bd : ∀ y : F, |φ y| ≤ α := fun y ↦ by
        dsimp [φ]
        rw [abs_mul, abs_neg, abs_of_pos hα_pos, abs_of_nonneg (hb_bounds _).1]
        exact mul_le_of_le_one_right hα_pos.le (hb_bounds _).2
      let D : F → F →L[ℝ] ℝ := fun y ↦
        (-α * s) • gateauxDeriv ℝ (b₁ : F → ℝ) (s • (y - x))
      have h_gderiv : ∀ y : F, HasGateauxDerivAt φ (D y) y := by
        intro y v
        have hb₁_line : HasDerivAt (fun t : ℝ ↦ b₁ (s • (y - x) + t • (s • v)))
            (gateauxDeriv ℝ (b₁ : F → ℝ) (s • (y - x)) (s • v)) 0 :=
          b₁.hasGateauxDerivAt (s • (y - x)) (s • v)
        have heq : (fun t : ℝ ↦ φ (y + t • v)) =
            fun t : ℝ ↦ -α * b₁ (s • (y - x) + t • (s • v)) := by
          ext t
          dsimp [φ]
          congr 2
          rw [add_sub_right_comm, smul_add, smul_smul, mul_comm s t, ← smul_smul]
        rw [HasLineDerivAt, heq]
        convert hb₁_line.const_mul (-α) using 1
        simp only [D, _root_.smul_apply, map_smul, smul_eq_mul]
        ring
      have hD_norm : ∀ y : F, ‖D y‖ ≤ ε := by
        intro y
        have h1 : ‖D y‖ = α * s * ‖gateauxDeriv ℝ (b₁ : F → ℝ) (s • (y - x))‖ := by
          dsimp [D]
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hα_pos, abs_of_pos hs_pos]
        have h2 : ‖gateauxDeriv ℝ (b₁ : F → ℝ) (s • (y - x))‖ ≤ ‖b₁‖ :=
          b₁.norm_gateauxDeriv_le _
        have hα_le : α ≤ ε / (s * ‖b₁‖) := min_le_right _ _
        calc
          ‖D y‖ = (α * s) * ‖gateauxDeriv ℝ (b₁ : F → ℝ) (s • (y - x))‖ := h1
          _ ≤ (α * s) * ‖b₁‖ := mul_le_mul_of_nonneg_left h2 (mul_nonneg hα_pos.le hs_pos.le)
          _ = α * (s * ‖b₁‖) := mul_assoc _ _ _
          _ ≤ (ε / (s * ‖b₁‖)) * (s * ‖b₁‖) :=
            mul_le_mul_of_nonneg_right hα_le (mul_nonneg hs_pos.le hb_norm_pos.le)
          _ = ε := div_mul_cancel₀ ε (mul_pos hs_pos hb_norm_pos).ne'
      let g : BoundedLipschitzGDerivFunction F :=
        mkOfBoundedGateauxDeriv φ D hφ_bd h_gderiv hD_norm
      have hg_norm : ‖g‖ ≤ ε := by
        have hbcf : ‖g.toBoundedContinuousFunction‖ ≤ ε := by
          refine BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hε.le fun y ↦ ?_
          have hα_le : α ≤ ε / ‖b₁‖ := min_le_left _ _
          have hα_le' : α ≤ ε := hα_le.trans (div_le_self hε.le hb_norm_ge)
          exact (hφ_bd y).trans hα_le'
        have hdrv : (⨆ y : F, ‖gateauxDeriv ℝ (g : F → ℝ) y‖) ≤ ε :=
          ciSup_le fun y ↦ by
            have hg_eq : (g : F → ℝ) = φ := rfl
            rw [hg_eq, (h_gderiv y).gateauxDeriv]
            exact hD_norm y
        rw [norm_def]
        exact max_le hbcf hdrv
      have hg_x : g x = -α := by
        change φ x = -α
        dsimp [φ]
        simp [hb_zero]
      have hg_ge : ∀ y : F, -α ≤ g y := fun y ↦ (abs_le.mp (hφ_bd y)).1
      have hg_inf : (⨅ y : F, ((g y : ℝ) : EReal)) = ((-α : ℝ) : EReal) :=
        le_antisymm ((iInf_le (fun y : F ↦ ((g y : ℝ) : EReal)) x).trans_eq (by simp [hg_x]))
          (le_iInf fun y ↦ EReal.coe_le_coe_iff.mpr (hg_ge y))
      have hx_mem :
          x ∈ epsMinimaSet
            (fun y ↦ (((toUniformContinuous F g : F →ᵇ ℝ) y : ℝ) : EReal)) δ := by
        rw [mem_epsMinimaSet]
        change ((g x : ℝ) : EReal) ≤ (⨅ y : F, ((g y : ℝ) : EReal)) + (δ : EReal)
        rw [hg_x, hg_inf, ← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith
      refine ⟨g, hg_norm, hx_mem, Metric.ediam_le fun y hy z hz ↦ ?_⟩
      rw [mem_epsMinimaSet] at hy hz
      have hy_real : g y ≤ -α / 2 := by
        have hy' : ((g y : ℝ) : EReal) ≤ ((-α : ℝ) : EReal) + ((3 * δ : ℝ) : EReal) := by
          simpa [coe_toUniformContinuous, hg_inf] using hy
        rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hy'
        dsimp [δ] at hy'
        linarith
      have hz_real : g z ≤ -α / 2 := by
        have hz' : ((g z : ℝ) : EReal) ≤ ((-α : ℝ) : EReal) + ((3 * δ : ℝ) : EReal) := by
          simpa [coe_toUniformContinuous, hg_inf] using hz
        rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hz'
        dsimp [δ] at hz'
        linarith
      have hball : ∀ w : F, g w ≤ -α / 2 → dist w x ≤ ε / 2 := by
        intro w hw
        have hw_pos : 0 < b₁ (s • (w - x)) := by
          have hmul : -α * b₁ (s • (w - x)) ≤ -α / 2 := hw
          nlinarith [hα_pos]
        have hlt_r : ‖s • (w - x)‖ < r := by
          by_contra hnot
          have h0 := hb_supp (s • (w - x)) (le_of_not_gt hnot)
          linarith
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos] at hlt_r
        rw [dist_eq_norm]
        have hdiv : ‖w - x‖ < r / s := (lt_div_iff₀' hs_pos).mpr hlt_r
        have hrs : r / s = ε / 2 := by
          dsimp [s]
          field_simp [hε.ne', hr_pos.ne']
        linarith
      have hy_ball : dist y x ≤ ε / 2 := hball y hy_real
      have hz_ball : dist z x ≤ ε / 2 := hball z hz_real
      have hyz : dist y z ≤ ε := by
        calc
          dist y z ≤ dist y x + dist z x := by
            rw [dist_comm z x]
            exact dist_triangle y x z
          _ ≤ ε / 2 + ε / 2 := add_le_add hy_ball hz_ball
          _ = ε := add_halves ε
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal hyz

/-- `BoundedLipschitzGDerivFunction E` ($\mathcal{P}_1^G$) is a perturbation space on any real
normed space `E` admitting a Lipschitz bump function Gâteaux differentiable away from `0`. -/
theorem isPerturbationSpace_of_bump (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : E → ℝ) (hb_lip : Metric.IsLipschitz b) (hb_zero : b 0 ≠ 0)
    (r : ℝ) (hr_pos : 0 < r) (hb_supp : ∀ y : E, r ≤ ‖y‖ → b y = 0)
    (hb_diff : ∀ y : E, y ≠ 0 → GateauxDifferentiableAt ℝ b y) :
    IsPerturbationSpace E (BoundedLipschitzGDerivFunction E) (toUniformContinuous E) := by
  obtain ⟨b₁, hb₁_zero, hb₁_bounds, hb₁_supp⟩ :=
    exists_gateaux_bump_of_bump b hb_lip hb_zero hr_pos hb_supp hb_diff
  exact isPerturbationSpace_of_boundedLipschitzGDeriv_bump b₁ hb₁_zero hb₁_bounds hr_pos hb₁_supp

/-- `BoundedLipschitzGDerivFunction E` ($\mathcal{P}_1^G$) is a perturbation space on any real
normed space `E` whose norm is Gâteaux differentiable away from `0`. -/
theorem isPerturbationSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hdiff : ∀ x : E, x ≠ 0 → GateauxDifferentiableAt ℝ (‖·‖) x) :
    IsPerturbationSpace E (BoundedLipschitzGDerivFunction E) (toUniformContinuous E) := by
  refine ⟨inferInstance, ⟨1, zero_lt_one, fun g x ↦ ?_⟩, fun ε hε ↦ ?_⟩
  · rw [one_mul]
    exact g.norm_apply_le x
  · by_cases hsub : Subsingleton E
    · refine ⟨1, zero_lt_one, fun x ↦ ⟨0, by simp [hε.le], ?_, ?_⟩⟩
      · rw [mem_epsMinimaSet]
        have h0 : (fun y : E ↦ (((toUniformContinuous E 0 : E →ᵇ ℝ) y : ℝ) : EReal)) =
            fun _ ↦ 0 := by
          ext y
          simp
        rw [h0]
        simp
      · exact Metric.ediam_le fun y _ z _ ↦ by
          rw [Subsingleton.elim y z, edist_self]
          exact zero_le
    · let R : ℝ := 4 / (ε ^ 2)
      let α : ℝ := min ε (ε ^ 2 / 4)
      have hR_pos : 0 < R := by positivity
      have hα_pos : 0 < α := lt_min hε (by positivity)
      let δ : ℝ := α / 6
      have hδ_pos : 0 < δ := by positivity
      refine ⟨δ, hδ_pos, fun x ↦ ?_⟩
      let φ : E → ℝ := fun y ↦ -α / (1 + R * ‖y - x‖ ^ 2)
      have h_denom_pos : ∀ y : E, 0 < 1 + R * ‖y - x‖ ^ 2 := fun y ↦ by positivity
      have h_denom_ge : ∀ y : E, 1 ≤ 1 + R * ‖y - x‖ ^ 2 := fun y ↦ by
        nlinarith [mul_nonneg hR_pos.le (sq_nonneg ‖y - x‖)]
      have hφ_bd : ∀ y : E, |φ y| ≤ α := fun y ↦ by
        dsimp [φ]
        rw [abs_div, abs_neg, abs_of_pos hα_pos, abs_of_pos (h_denom_pos y)]
        exact div_le_self hα_pos.le (h_denom_ge y)
      choose L hL_gderiv hL_norm using fun y : E ↦
        hasGateauxDerivAt_norm_sq_of_norm_diff hdiff (y - x)
      let D : E → E →L[ℝ] ℝ := fun y ↦
        (α * R / (1 + R * ‖y - x‖ ^ 2) ^ 2) • L y
      have h_gderiv : ∀ y : E, HasGateauxDerivAt φ (D y) y := by
        intro y v
        have h_sq : HasDerivAt (fun t : ℝ ↦ ‖(y + t • v) - x‖ ^ 2) (L y v) 0 := by
          have heq : (fun t : ℝ ↦ ‖(y + t • v) - x‖ ^ 2) =
              fun t : ℝ ↦ ‖(y - x) + t • v‖ ^ 2 := by
            ext t
            congr 1
            rw [add_sub_right_comm]
          rw [heq]
          exact hL_gderiv y v
        have h_den : HasDerivAt (fun t : ℝ ↦ 1 + R * ‖(y + t • v) - x‖ ^ 2) (R * L y v) 0 :=
          (h_sq.const_mul R).const_add 1
        have h_inv_at : HasDerivAt (fun u : ℝ ↦ u⁻¹)
            (-(((1 + R * ‖y - x‖ ^ 2) ^ 2)⁻¹)) (1 + R * ‖(y + (0 : ℝ) • v) - x‖ ^ 2) := by
          simpa [zero_smul, add_zero] using hasDerivAt_inv (h_denom_pos y).ne'
        have h_inv : HasDerivAt (fun t : ℝ ↦ (1 + R * ‖(y + t • v) - x‖ ^ 2)⁻¹)
            (-(((1 + R * ‖y - x‖ ^ 2) ^ 2)⁻¹) * (R * L y v)) 0 :=
          h_inv_at.comp 0 h_den
        have h_mul := h_inv.const_mul (-α)
        have heq_φ : (fun t : ℝ ↦ φ (y + t • v)) =
            fun t : ℝ ↦ -α * (1 + R * ‖(y + t • v) - x‖ ^ 2)⁻¹ := by
          ext t
          simp [φ, div_eq_mul_inv]
        rw [HasLineDerivAt, heq_φ]
        convert h_mul using 1
        simp only [D, _root_.smul_apply, smul_eq_mul]
        ring
      have hD_norm : ∀ y : E, ‖D y‖ ≤ ε := by
        intro y
        let t : ℝ := Real.sqrt R * ‖y - x‖
        have ht_nonneg : 0 ≤ t := by positivity
        have ht_sq : t ^ 2 = R * ‖y - x‖ ^ 2 := by
          dsimp [t]
          rw [mul_pow, Real.sq_sqrt hR_pos.le]
        have h2t : 2 * t ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
        have h1_pos : 0 < 1 + t ^ 2 := by positivity
        have h_div_le : 2 * t / (1 + t ^ 2) ^ 2 ≤ 1 := by
          have hsq : 1 ≤ 1 + t ^ 2 := by linarith [sq_nonneg t]
          have h1 : 2 * t ≤ (1 + t ^ 2) ^ 2 := by nlinarith
          exact (div_le_one (sq_pos_of_pos h1_pos)).mpr h1
        calc
          ‖D y‖ = |α * R / (1 + R * ‖y - x‖ ^ 2) ^ 2| * ‖L y‖ := by
            rw [norm_smul, Real.norm_eq_abs]
          _ = (α * R / (1 + R * ‖y - x‖ ^ 2) ^ 2) * ‖L y‖ := by
            rw [abs_of_nonneg (by positivity)]
          _ ≤ (α * R / (1 + R * ‖y - x‖ ^ 2) ^ 2) * (2 * ‖y - x‖) :=
            mul_le_mul_of_nonneg_left (hL_norm y) (by positivity)
          _ = (α * Real.sqrt R) * (2 * t / (1 + t ^ 2) ^ 2) := by
            rw [ht_sq]
            dsimp [t]
            calc
              (α * R / (1 + R * ‖y - x‖ ^ 2) ^ 2) * (2 * ‖y - x‖)
                  = (α * (Real.sqrt R * Real.sqrt R) / (1 + R * ‖y - x‖ ^ 2) ^ 2) *
                      (2 * ‖y - x‖) := by
                    rw [Real.mul_self_sqrt hR_pos.le]
              _ = (α * Real.sqrt R) * (2 * (Real.sqrt R * ‖y - x‖) /
                    (1 + R * ‖y - x‖ ^ 2) ^ 2) := by ring
          _ ≤ (α * Real.sqrt R) * 1 :=
            mul_le_mul_of_nonneg_left h_div_le (by positivity)
          _ = α * Real.sqrt R := mul_one _
          _ ≤ ε := by
            have hsqrt_R : Real.sqrt R = 2 / ε := by
              dsimp [R]
              rw [Real.sqrt_div (by positivity), Real.sqrt_sq hε.le,
                show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
            have hα_le : α ≤ ε ^ 2 / 4 := min_le_right _ _
            have h_prod : α * (2 / ε) ≤ (ε ^ 2 / 4) * (2 / ε) :=
              mul_le_mul_of_nonneg_right hα_le (by positivity)
            have h_simp : (ε ^ 2 / 4) * (2 / ε) = ε / 2 := by
              field_simp [hε.ne']
              norm_num
            rw [hsqrt_R]
            linarith
      let g : BoundedLipschitzGDerivFunction E :=
        mkOfBoundedGateauxDeriv φ D hφ_bd h_gderiv hD_norm
      have hg_norm : ‖g‖ ≤ ε := by
        have hbcf : ‖g.toBoundedContinuousFunction‖ ≤ ε := by
          refine BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hε.le fun y ↦ ?_
          exact (hφ_bd y).trans (min_le_left _ _)
        have hdrv : (⨆ y : E, ‖gateauxDeriv ℝ (g : E → ℝ) y‖) ≤ ε :=
          ciSup_le fun y ↦ by
            have hg_eq : (g : E → ℝ) = φ := rfl
            rw [hg_eq, (h_gderiv y).gateauxDeriv]
            exact hD_norm y
        rw [norm_def]
        exact max_le hbcf hdrv
      have hg_x : g x = -α := by
        change φ x = -α
        dsimp [φ]
        simp
      have hg_ge : ∀ y : E, -α ≤ g y := fun y ↦ (abs_le.mp (hφ_bd y)).1
      have hg_inf : (⨅ y : E, ((g y : ℝ) : EReal)) = ((-α : ℝ) : EReal) :=
        le_antisymm ((iInf_le (fun y : E ↦ ((g y : ℝ) : EReal)) x).trans_eq (by simp [hg_x]))
          (le_iInf fun y ↦ EReal.coe_le_coe_iff.mpr (hg_ge y))
      have hx_mem :
          x ∈ epsMinimaSet
            (fun y ↦ (((toUniformContinuous E g : E →ᵇ ℝ) y : ℝ) : EReal)) δ := by
        rw [mem_epsMinimaSet]
        change ((g x : ℝ) : EReal) ≤ (⨅ y : E, ((g y : ℝ) : EReal)) + (δ : EReal)
        rw [hg_x, hg_inf, ← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith
      refine ⟨g, hg_norm, hx_mem, Metric.ediam_le fun y hy z hz ↦ ?_⟩
      rw [mem_epsMinimaSet] at hy hz
      have hy_real : g y ≤ -α / 2 := by
        have hy' : ((g y : ℝ) : EReal) ≤ ((-α : ℝ) : EReal) + ((3 * δ : ℝ) : EReal) := by
          simpa [coe_toUniformContinuous, hg_inf] using hy
        rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hy'
        dsimp [δ] at hy'
        linarith
      have hz_real : g z ≤ -α / 2 := by
        have hz' : ((g z : ℝ) : EReal) ≤ ((-α : ℝ) : EReal) + ((3 * δ : ℝ) : EReal) := by
          simpa [coe_toUniformContinuous, hg_inf] using hz
        rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hz'
        dsimp [δ] at hz'
        linarith
      have hball : ∀ w : E, g w ≤ -α / 2 → dist w x ≤ ε / 2 := by
        intro w hw
        have hden_le : 1 + R * ‖w - x‖ ^ 2 ≤ 2 := by
          have hdiv_le : -α / (1 + R * ‖w - x‖ ^ 2) ≤ -α / 2 := hw
          have hpos_den := h_denom_pos w
          rw [div_le_div_iff₀ hpos_den zero_lt_two] at hdiv_le
          nlinarith [hα_pos]
        have hsq_le : ‖w - x‖ ^ 2 ≤ (ε / 2) ^ 2 := by
          have h1 : R * ‖w - x‖ ^ 2 ≤ 1 := by linarith
          have h2 : ‖w - x‖ ^ 2 ≤ 1 / R := (le_div_iff₀' hR_pos).mpr h1
          have hR_eq : 1 / R = (ε / 2) ^ 2 := by
            dsimp [R]
            field_simp [hε.ne']
            norm_num
          linarith
        rw [dist_eq_norm]
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le
      have hy_ball : dist y x ≤ ε / 2 := hball y hy_real
      have hz_ball : dist z x ≤ ε / 2 := hball z hz_real
      have hyz : dist y z ≤ ε := by
        calc
          dist y z ≤ dist y x + dist z x := by
            rw [dist_comm z x]
            exact dist_triangle y x z
          _ ≤ ε / 2 + ε / 2 := add_le_add hy_ball hz_ball
          _ = ε := add_halves ε
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal hyz

end BoundedLipschitzGDerivFunction

end Papers.arxiv_2310_19749
