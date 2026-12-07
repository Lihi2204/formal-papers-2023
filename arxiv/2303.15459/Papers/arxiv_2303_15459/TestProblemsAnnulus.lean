module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. W. M. C. Bertens, M. J. H. Anthonissen,
   J. H. M. ten Thije Boonkkamp, W. L. IJzerman, "An Iterative Least-Squares Method for the
   Hyperbolic Monge–Ampère Equation with Transport Boundary Condition", arXiv:2303.15459,
   https://arxiv.org/abs/2303.15459, DOI: https://doi.org/10.1137/22m1543252. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15459.TestProblemsBox
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Annulus Segment and Annulus Analytical Test Solutions (`arXiv:2303.15459`)

Formalization of the two exponential-trigonometric exact analytical test solutions from
`arXiv:2303.15459`:

1. **Annulus segment**: `u(x₁, x₂) = exp(x₁) cos(x₂)` on `[0, 1] × [-1/2, 1/2]`.
2. **Annulus**: `u(x₁, x₂) = exp(x₂) cos(x₁)` on `[0, 2π] × [-1/2, 1/2]` with `Γ₁^Y = Γ₃^Y` and
   non-injective boundary map `∇ u` on `frontier ([0, 2π] × [-1/2, 1/2])`.

All statements use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_15459

open Set
open scoped Gradient

/-! ### Private calculus and coordinate helpers -/

private def coordProj (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap

private lemma coordProj_apply (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)) : coordProj i v = v i :=
  rfl

private lemma cproj_00 : coordProj 0 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 1 := by
  simp [coordProj_apply]

private lemma cproj_01 : coordProj 0 (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 0 := by
  simp [coordProj_apply]

private lemma cproj_10 : coordProj 1 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 0 := by
  simp [coordProj_apply]

private lemma cproj_11 : coordProj 1 (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 1 := by
  simp [coordProj_apply]

private lemma e2_ext {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by
  ext i; fin_cases i <;> [exact h0; exact h1]

private lemma fin4_rec {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ k : Fin 4, P k
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3

private lemma hasFDerivAt_coordProj (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) (coordProj i) x :=
  (coordProj i).hasFDerivAt

private lemma clm_eq_coord (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
    L = L (EuclideanSpace.single 0 1) • coordProj 0 +
      L (EuclideanSpace.single 1 1) • coordProj 1 := by
  ext v
  have hv : v = v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, smul_eq_mul, add_apply, smul_apply, coordProj_apply]
  ring

private lemma gradient_of_hasFDerivAt {u g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hg : HasFDerivAt g L x) (hu : ∀ y, u y = g y)
    (h0 : L (EuclideanSpace.single 0 1) = a) (h1 : L (EuclideanSpace.single 1 1) = b) :
    gradient u x = WithLp.toLp 2 ![a, b] := by
  have hf : HasFDerivAt u (a • coordProj 0 + b • coordProj 1) x := by
    refine (hg.congr_of_eventuallyEq (Filter.Eventually.of_forall hu)).congr_fderiv ?_
    rw [← h0, ← h1]; exact clm_eq_coord L
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr (hf.congr_fderiv ?_))
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, add_apply, smul_apply, smul_eq_mul,
    coordProj_apply]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma mongeAmpereDet_of_grad_fderiv {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {g₀ g₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {L₀ L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hm : ∀ y, gradient u y = m y)
    (h₀ : HasFDerivAt g₀ L₀ x) (hg₀ : ∀ y, m y 0 = g₀ y)
    (h₁ : HasFDerivAt g₁ L₁ x) (hg₁ : ∀ y, m y 1 = g₁ y) :
    PaperLib.PDE.mongeAmpereDet u x =
      L₀ (EuclideanSpace.single 0 1) * L₁ (EuclideanSpace.single 1 1) -
        L₀ (EuclideanSpace.single 1 1) * L₁ (EuclideanSpace.single 0 1) := by
  have hdiff : DifferentiableAt ℝ (gradient u) x := by
    have h0 := (h₀.congr_of_eventuallyEq (Filter.Eventually.of_forall hg₀)).differentiableAt
    have h1 := (h₁.congr_of_eventuallyEq (Filter.Eventually.of_forall hg₁)).differentiableAt
    have hpi : DifferentiableAt ℝ (fun y i ↦ m y i) x :=
      differentiableAt_pi.mpr (Fin.forall_fin_two.mpr ⟨h0, h1⟩)
    exact (funext hm) ▸
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.differentiableAt.comp x hpi)
  rw [← det_jacobianMatrix2_gradient hdiff, show gradient u = m from funext hm, Matrix.det_fin_two]
  have hf0 := (h₀.congr_of_eventuallyEq (Filter.Eventually.of_forall hg₀)).fderiv
  have hf1 := (h₁.congr_of_eventuallyEq (Filter.Eventually.of_forall hg₁)).fderiv
  simp only [jacobianMatrix2_apply, hf0, hf1]

private lemma image_frontier_boxRect_eq {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Γ : Fin 4 → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hseg : ∀ k s, m (boxBoundarySeg a₁ b₁ a₂ b₂ k s) = Γ k s) :
    m '' frontier (boxRect a₁ b₁ a₂ b₂) = ⋃ k : Fin 4, Γ k '' Set.Icc 0 1 := by
  rw [frontier_boxRect h₁ h₂, Set.image_iUnion]
  refine Set.iUnion_congr fun k ↦ ?_
  rw [← Set.image_comp]; exact Set.image_congr fun s _ ↦ hseg k s

/-! ### Annulus segment exact solution -/

section AnnulusSegment

/-- Exact solution `u(x₁, x₂) = exp(x₁) cos(x₂)` for the annulus-segment problem. -/
def annulusSegU (x : EuclideanSpace ℝ (Fin 2)) : ℝ := Real.exp (x 0) * Real.cos (x 1)
/-- Function-level unfolding equality for `annulusSegU`. -/
theorem annulusSegU_def :
    annulusSegU = fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (x 0) * Real.cos (x 1) := by
  ext x; rw [annulusSegU]
/-- Pointwise evaluation of `annulusSegU`. -/
@[simp, grind =] theorem annulusSegU_apply (x : EuclideanSpace ℝ (Fin 2)) :
    annulusSegU x = Real.exp (x 0) * Real.cos (x 1) := by rw [annulusSegU]

/-- Right-hand side `f²(x) = exp(2 x₁)` for the annulus-segment problem. -/
def annulusSegFSq (x : EuclideanSpace ℝ (Fin 2)) : ℝ := Real.exp (2 * x 0)
/-- Function-level unfolding equality for `annulusSegFSq`. -/
theorem annulusSegFSq_def :
    annulusSegFSq = fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (2 * x 0) := by
  ext x; rw [annulusSegFSq]
/-- Pointwise evaluation of `annulusSegFSq`. -/
@[simp, grind =] theorem annulusSegFSq_apply (x : EuclideanSpace ℝ (Fin 2)) :
    annulusSegFSq x = Real.exp (2 * x 0) := by rw [annulusSegFSq]

/-- Target boundary segments `Γ₁^Y .. Γ₄^Y` for the annulus-segment problem. -/
def annulusSegGammaY (k : Fin 4) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![Real.cos (1 / 2 - s), Real.sin (1 / 2 - s)],
    WithLp.toLp 2 ![Real.exp s * Real.cos (1 / 2), -(Real.exp s * Real.sin (1 / 2))],
    WithLp.toLp 2 ![Real.exp 1 * Real.cos (1 / 2 - s), Real.exp 1 * Real.sin (s - 1 / 2)],
    WithLp.toLp 2 ![Real.exp (1 - s) * Real.cos (1 / 2), Real.exp (1 - s) * Real.sin (1 / 2)]] k
/-- Function-level unfolding equality for `annulusSegGammaY`. -/
theorem annulusSegGammaY_def : annulusSegGammaY = fun k s ↦
    ![WithLp.toLp 2 ![Real.cos (1 / 2 - s), Real.sin (1 / 2 - s)],
      WithLp.toLp 2 ![Real.exp s * Real.cos (1 / 2), -(Real.exp s * Real.sin (1 / 2))],
      WithLp.toLp 2 ![Real.exp 1 * Real.cos (1 / 2 - s), Real.exp 1 * Real.sin (s - 1 / 2)],
      WithLp.toLp 2 ![Real.exp (1 - s) * Real.cos (1 / 2),
        Real.exp (1 - s) * Real.sin (1 / 2)]] k := by ext k s; rw [annulusSegGammaY]
/-- Pointwise evaluation of `annulusSegGammaY` on segment `k = 0`. -/
@[simp, grind =] theorem annulusSegGammaY_zero (s : ℝ) :
    annulusSegGammaY 0 s = WithLp.toLp 2 ![Real.cos (1 / 2 - s), Real.sin (1 / 2 - s)] := by
  rw [annulusSegGammaY]; rfl
/-- Pointwise evaluation of `annulusSegGammaY` on segment `k = 1`. -/
@[simp, grind =] theorem annulusSegGammaY_one (s : ℝ) : annulusSegGammaY 1 s =
    WithLp.toLp 2 ![Real.exp s * Real.cos (1 / 2), -(Real.exp s * Real.sin (1 / 2))] := by
  rw [annulusSegGammaY]; rfl
/-- Pointwise evaluation of `annulusSegGammaY` on segment `k = 2`. -/
@[simp, grind =] theorem annulusSegGammaY_two (s : ℝ) : annulusSegGammaY 2 s =
    WithLp.toLp 2 ![Real.exp 1 * Real.cos (1 / 2 - s), Real.exp 1 * Real.sin (s - 1 / 2)] := by
  rw [annulusSegGammaY]; rfl
/-- Pointwise evaluation of `annulusSegGammaY` on segment `k = 3`. -/
@[simp, grind =] theorem annulusSegGammaY_three (s : ℝ) : annulusSegGammaY 3 s =
    WithLp.toLp 2 ![Real.exp (1 - s) * Real.cos (1 / 2),
      Real.exp (1 - s) * Real.sin (1 / 2)] := by rw [annulusSegGammaY]; rfl

/-- Smoothness (`C^ω`) of `annulusSegU` on `ℝ²`. -/
theorem contDiff_annulusSegU : ContDiff ℝ ⊤ annulusSegU := by
  rw [annulusSegU_def]
  exact (Real.contDiff_exp.comp (coordProj 0).contDiff).mul
    (Real.contDiff_cos.comp (coordProj 1).contDiff)

/-- Explicit gradient of `annulusSegU`. -/
theorem gradient_annulusSegU (x : EuclideanSpace ℝ (Fin 2)) :
    gradient annulusSegU x =
      WithLp.toLp 2 ![Real.exp (x 0) * Real.cos (x 1), -(Real.exp (x 0) * Real.sin (x 1))] := by
  have h := ((Real.hasDerivAt_exp (x 0)).comp_hasFDerivAt x (hasFDerivAt_coordProj 0 x)).mul
    ((Real.hasDerivAt_cos (x 1)).comp_hasFDerivAt x (hasFDerivAt_coordProj 1 x))
  refine gradient_of_hasFDerivAt h (fun y ↦ by dsimp [Pi.mul_apply]; rw [annulusSegU_apply])
    ?_ ?_
  · simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply, cproj_00, cproj_10]; ring
  · simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply, cproj_01, cproj_11]; ring

/-- `annulusSegU` solves `det(D²u(x)) + exp(2 x₁) = 0` everywhere on `ℝ²`. -/
theorem mongeAmpereDet_annulusSegU (x : EuclideanSpace ℝ (Fin 2)) :
    PaperLib.PDE.mongeAmpereDet annulusSegU x + annulusSegFSq x = 0 := by
  have he := (Real.hasDerivAt_exp (x 0)).comp_hasFDerivAt x (hasFDerivAt_coordProj 0 x)
  have hc := (Real.hasDerivAt_cos (x 1)).comp_hasFDerivAt x (hasFDerivAt_coordProj 1 x)
  have hs := (Real.hasDerivAt_sin (x 1)).comp_hasFDerivAt x (hasFDerivAt_coordProj 1 x)
  rw [mongeAmpereDet_of_grad_fderiv (fun _ ↦ rfl) (he.mul hc)
      (fun y ↦ by dsimp [Pi.mul_apply]; rw [gradient_annulusSegU]; rfl) (he.mul hs).neg
      (fun y ↦ by dsimp [Pi.mul_apply]; rw [gradient_annulusSegU]; rfl),
    annulusSegFSq_apply, show 2 * x 0 = x 0 + x 0 by ring, Real.exp_add]
  simp only [add_apply, neg_apply, smul_apply, smul_eq_mul, Function.comp_apply, cproj_00,
    cproj_01, cproj_10, cproj_11]
  nlinarith [Real.sin_sq_add_cos_sq (x 1)]

/-- Strict positivity of `annulusSegFSq` everywhere on `ℝ²`. -/
theorem annulusSegFSq_pos (x : EuclideanSpace ℝ (Fin 2)) : 0 < annulusSegFSq x := by
  rw [annulusSegFSq_apply]; exact Real.exp_pos _

/-- Segment-wise boundary correspondence `∇ u(Γ_k^X(s)) = Γ_k^Y(s)` for the annulus segment. -/
theorem gradient_annulusSegU_boxBoundarySeg (k : Fin 4) (s : ℝ) :
    gradient annulusSegU (boxBoundarySeg 0 1 (-1 / 2) (1 / 2) k s) = annulusSegGammaY k s := by
  rw [gradient_annulusSegU]; revert k; refine fin4_rec ?_ ?_ ?_ ?_
  · rw [boxBoundarySeg_zero, annulusSegGammaY_zero]
    have ha : (-1 / 2 : ℝ) + s * (1 / 2 - -1 / 2) = -(1 / 2 - s) := by ring
    refine e2_ext ?_ ?_ <;> dsimp
    · rw [Real.exp_zero, one_mul, ha, Real.cos_neg]
    · rw [Real.exp_zero, one_mul, ha, Real.sin_neg, neg_neg]
  · rw [boxBoundarySeg_one, annulusSegGammaY_one]
    refine e2_ext ?_ ?_ <;> dsimp <;> rw [zero_add, sub_zero, mul_one]
  · rw [boxBoundarySeg_two, annulusSegGammaY_two]
    have ha : (1 / 2 : ℝ) - s * (1 / 2 - -1 / 2) = -(s - 1 / 2) := by ring
    refine e2_ext ?_ ?_ <;> dsimp
    · rw [show (1 / 2 : ℝ) - s * (1 / 2 - -1 / 2) = 1 / 2 - s by ring]
    · rw [ha, Real.sin_neg, mul_neg, neg_neg]
  · rw [boxBoundarySeg_three, annulusSegGammaY_three]; refine e2_ext ?_ ?_ <;> dsimp
    · rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.cos_neg, sub_zero, mul_one]
    · rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.sin_neg, mul_neg, neg_neg, sub_zero,
        mul_one]

/-- Exact transport boundary condition for the annulus-segment problem on `[0, 1] × [-1/2, 1/2]`.
-/
theorem annulusSeg_boundary_image :
    gradient annulusSegU '' frontier (boxRect 0 1 (-1 / 2) (1 / 2)) =
      ⋃ k : Fin 4, annulusSegGammaY k '' Set.Icc 0 1 :=
  image_frontier_boxRect_eq (by norm_num) (by norm_num) gradient_annulusSegU_boxBoundarySeg

/-- Symmetry `u(x₁, -x₂) = u(x₁, x₂)` of the annulus-segment solution. -/
theorem annulusSegU_symm (x₀ x₁ : ℝ) :
    annulusSegU (e2 x₀ (-x₁)) = annulusSegU (e2 x₀ x₁) := by simp [Real.cos_neg]

end AnnulusSegment

/-! ### Annulus exact solution and boundary non-injectivity -/

section Annulus

/-- Exact solution `u(x₁, x₂) = exp(x₂) cos(x₁)` for the annulus problem. -/
def annulusU (x : EuclideanSpace ℝ (Fin 2)) : ℝ := Real.exp (x 1) * Real.cos (x 0)
/-- Function-level unfolding equality for `annulusU`. -/
theorem annulusU_def :
    annulusU = fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (x 1) * Real.cos (x 0) := by
  ext x; rw [annulusU]
/-- Pointwise evaluation of `annulusU`. -/
@[simp, grind =] theorem annulusU_apply (x : EuclideanSpace ℝ (Fin 2)) :
    annulusU x = Real.exp (x 1) * Real.cos (x 0) := by rw [annulusU]

/-- Right-hand side `f²(x) = exp(2 x₂)` for the annulus problem. -/
def annulusFSq (x : EuclideanSpace ℝ (Fin 2)) : ℝ := Real.exp (2 * x 1)
/-- Function-level unfolding equality for `annulusFSq`. -/
theorem annulusFSq_def :
    annulusFSq = fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (2 * x 1) := by
  ext x; rw [annulusFSq]
/-- Pointwise evaluation of `annulusFSq`. -/
@[simp, grind =] theorem annulusFSq_apply (x : EuclideanSpace ℝ (Fin 2)) :
    annulusFSq x = Real.exp (2 * x 1) := by rw [annulusFSq]

/-- Target boundary segments `Γ₁^Y .. Γ₄^Y` for the annulus problem. -/
def annulusGammaY (k : Fin 4) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, Real.exp (s - 1 / 2)],
    WithLp.toLp 2 ![-(Real.sqrt (Real.exp 1) * Real.sin (2 * Real.pi * s)),
      Real.sqrt (Real.exp 1) * Real.cos (2 * Real.pi * s)],
    WithLp.toLp 2 ![0, Real.exp (1 / 2 - s)],
    WithLp.toLp 2 ![Real.sin (2 * Real.pi * s) / Real.sqrt (Real.exp 1),
      Real.cos (2 * Real.pi * s) / Real.sqrt (Real.exp 1)]] k
/-- Function-level unfolding equality for `annulusGammaY`. -/
theorem annulusGammaY_def : annulusGammaY = fun k s ↦
    ![WithLp.toLp 2 ![0, Real.exp (s - 1 / 2)],
      WithLp.toLp 2 ![-(Real.sqrt (Real.exp 1) * Real.sin (2 * Real.pi * s)),
        Real.sqrt (Real.exp 1) * Real.cos (2 * Real.pi * s)],
      WithLp.toLp 2 ![0, Real.exp (1 / 2 - s)],
      WithLp.toLp 2 ![Real.sin (2 * Real.pi * s) / Real.sqrt (Real.exp 1),
        Real.cos (2 * Real.pi * s) / Real.sqrt (Real.exp 1)]] k := by ext k s; rw [annulusGammaY]
/-- Pointwise evaluation of `annulusGammaY` on segment `k = 0`. -/
@[simp, grind =] theorem annulusGammaY_zero (s : ℝ) :
    annulusGammaY 0 s = WithLp.toLp 2 ![0, Real.exp (s - 1 / 2)] := by rw [annulusGammaY]; rfl
/-- Pointwise evaluation of `annulusGammaY` on segment `k = 1`. -/
@[simp, grind =] theorem annulusGammaY_one (s : ℝ) : annulusGammaY 1 s =
    WithLp.toLp 2 ![-(Real.sqrt (Real.exp 1) * Real.sin (2 * Real.pi * s)),
      Real.sqrt (Real.exp 1) * Real.cos (2 * Real.pi * s)] := by rw [annulusGammaY]; rfl
/-- Pointwise evaluation of `annulusGammaY` on segment `k = 2`. -/
@[simp, grind =] theorem annulusGammaY_two (s : ℝ) :
    annulusGammaY 2 s = WithLp.toLp 2 ![0, Real.exp (1 / 2 - s)] := by rw [annulusGammaY]; rfl
/-- Pointwise evaluation of `annulusGammaY` on segment `k = 3`. -/
@[simp, grind =] theorem annulusGammaY_three (s : ℝ) : annulusGammaY 3 s =
    WithLp.toLp 2 ![Real.sin (2 * Real.pi * s) / Real.sqrt (Real.exp 1),
      Real.cos (2 * Real.pi * s) / Real.sqrt (Real.exp 1)] := by rw [annulusGammaY]; rfl

/-- Smoothness (`C^ω`) of `annulusU` on `ℝ²`. -/
theorem contDiff_annulusU : ContDiff ℝ ⊤ annulusU := by
  rw [annulusU_def]
  exact (Real.contDiff_exp.comp (coordProj 1).contDiff).mul
    (Real.contDiff_cos.comp (coordProj 0).contDiff)

/-- Explicit gradient of `annulusU`. -/
theorem gradient_annulusU (x : EuclideanSpace ℝ (Fin 2)) :
    gradient annulusU x =
      WithLp.toLp 2 ![-(Real.exp (x 1) * Real.sin (x 0)), Real.exp (x 1) * Real.cos (x 0)] := by
  have h := ((Real.hasDerivAt_exp (x 1)).comp_hasFDerivAt x (hasFDerivAt_coordProj 1 x)).mul
    ((Real.hasDerivAt_cos (x 0)).comp_hasFDerivAt x (hasFDerivAt_coordProj 0 x))
  refine gradient_of_hasFDerivAt h (fun y ↦ by dsimp [Pi.mul_apply]; rw [annulusU_apply])
    ?_ ?_
  · simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply, cproj_00, cproj_10]; ring
  · simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply, cproj_01, cproj_11]; ring

/-- `annulusU` solves `det(D²u(x)) + exp(2 x₂) = 0` everywhere on `ℝ²`. -/
theorem mongeAmpereDet_annulusU (x : EuclideanSpace ℝ (Fin 2)) :
    PaperLib.PDE.mongeAmpereDet annulusU x + annulusFSq x = 0 := by
  have he := (Real.hasDerivAt_exp (x 1)).comp_hasFDerivAt x (hasFDerivAt_coordProj 1 x)
  have hs := (Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x (hasFDerivAt_coordProj 0 x)
  have hc := (Real.hasDerivAt_cos (x 0)).comp_hasFDerivAt x (hasFDerivAt_coordProj 0 x)
  rw [mongeAmpereDet_of_grad_fderiv (fun _ ↦ rfl) (he.mul hs).neg
      (fun y ↦ by dsimp [Pi.mul_apply]; rw [gradient_annulusU]; rfl) (he.mul hc)
      (fun y ↦ by dsimp [Pi.mul_apply]; rw [gradient_annulusU]; rfl),
    annulusFSq_apply, show 2 * x 1 = x 1 + x 1 by ring, Real.exp_add]
  simp only [add_apply, neg_apply, smul_apply, smul_eq_mul, Function.comp_apply, cproj_00,
    cproj_01, cproj_10, cproj_11]
  nlinarith [Real.sin_sq_add_cos_sq (x 0)]

/-- Strict positivity of `annulusFSq` everywhere on `ℝ²`. -/
theorem annulusFSq_pos (x : EuclideanSpace ℝ (Fin 2)) : 0 < annulusFSq x := by
  rw [annulusFSq_apply]; exact Real.exp_pos _

/-- The gradient `∇ annulusU x` has norm `exp(x₂)` and therefore avoids the origin everywhere. -/
theorem norm_gradient_annulusU (x : EuclideanSpace ℝ (Fin 2)) :
    ‖gradient annulusU x‖ = Real.exp (x 1) := by
  have hsq : ‖gradient annulusU x‖ ^ 2 = Real.exp (x 1) ^ 2 := by
    rw [gradient_annulusU, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq (x 0)]
  nlinarith [norm_nonneg (gradient annulusU x), Real.exp_pos (x 1)]

/-- Segment-wise boundary correspondence `∇ u(Γ_k^X(s)) = Γ_k^Y(s)` for the annulus problem. -/
theorem gradient_annulusU_boxBoundarySeg (k : Fin 4) (s : ℝ) :
    gradient annulusU (boxBoundarySeg 0 (2 * Real.pi) (-1 / 2) (1 / 2) k s) =
      annulusGammaY k s := by
  rw [gradient_annulusU]
  have hexp_pos : Real.exp (1 / 2) = Real.sqrt (Real.exp 1) := Real.exp_half 1
  have hexp_neg : Real.exp (-1 / 2) = (Real.sqrt (Real.exp 1))⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg, hexp_pos]
  revert k; refine fin4_rec ?_ ?_ ?_ ?_
  · rw [boxBoundarySeg_zero, annulusGammaY_zero]; refine e2_ext ?_ ?_ <;> dsimp
    · simp [Real.sin_zero]
    · rw [Real.cos_zero, mul_one, show (-1 / 2 : ℝ) + s * (1 / 2 - -1 / 2) = s - 1 / 2 by ring]
  · rw [boxBoundarySeg_one, annulusGammaY_one]
    have harg : (0 : ℝ) + s * (2 * Real.pi - 0) = 2 * Real.pi * s := by ring
    refine e2_ext ?_ ?_ <;> dsimp <;> rw [harg, hexp_pos]
  · rw [boxBoundarySeg_two, annulusGammaY_two]; refine e2_ext ?_ ?_ <;> dsimp
    · simp [Real.sin_two_pi]
    · rw [Real.cos_two_pi, mul_one,
        show (1 / 2 : ℝ) - s * (1 / 2 - -1 / 2) = 1 / 2 - s by ring]
  · rw [boxBoundarySeg_three, annulusGammaY_three]
    have harg : 2 * Real.pi - s * (2 * Real.pi - 0) = 2 * Real.pi - 2 * Real.pi * s := by ring
    refine e2_ext ?_ ?_ <;> dsimp
    · rw [harg, Real.sin_two_pi_sub, hexp_neg, mul_neg, neg_neg, div_eq_inv_mul]
    · rw [harg, Real.cos_two_pi_sub, hexp_neg, div_eq_inv_mul]

/-- Exact transport boundary condition for the annulus problem on `[0, 2π] × [-1/2, 1/2]`. -/
theorem annulus_boundary_image :
    gradient annulusU '' frontier (boxRect 0 (2 * Real.pi) (-1 / 2) (1 / 2)) =
      ⋃ k : Fin 4, annulusGammaY k '' Set.Icc 0 1 :=
  image_frontier_boxRect_eq (by positivity) (by norm_num) gradient_annulusU_boxBoundarySeg

/-- The cut slit segments `Γ₁^Y` and `Γ₃^Y` have identical images in the annulus problem. -/
theorem annulusGammaY_zero_eq_two_image :
    annulusGammaY 0 '' Set.Icc 0 1 = annulusGammaY 2 '' Set.Icc 0 1 := by
  ext y; simp only [Set.mem_image, Set.mem_Icc]; constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by
      rw [annulusGammaY_two, annulusGammaY_zero,
        show (1 / 2 : ℝ) - (1 - s) = s - 1 / 2 by ring]⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by
      rw [annulusGammaY_zero, annulusGammaY_two, show (1 - s) - 1 / 2 = 1 / 2 - s by ring]⟩

/-- Non-injectivity of `∇ annulusU` on `frontier ([0, 2π] × [-1/2, 1/2])`: distinct boundary
points `(0, 0)` and `(2π, 0)` both map to `(0, 1)`. -/
theorem gradient_annulusU_not_injOn_frontier :
    ∃ x₁ ∈ frontier (boxRect 0 (2 * Real.pi) (-1 / 2) (1 / 2)),
      ∃ x₂ ∈ frontier (boxRect 0 (2 * Real.pi) (-1 / 2) (1 / 2)),
        x₁ ≠ x₂ ∧ gradient annulusU x₁ = gradient annulusU x₂ := by
  refine ⟨boxBoundarySeg 0 (2 * Real.pi) (-1 / 2) (1 / 2) 0 (1 / 2),
    boxBoundarySeg_mem_frontier_boxRect (by positivity) (by norm_num) 0 (by norm_num),
    boxBoundarySeg 0 (2 * Real.pi) (-1 / 2) (1 / 2) 2 (1 / 2),
    boxBoundarySeg_mem_frontier_boxRect (by positivity) (by norm_num) 2 (by norm_num), ?_, ?_⟩
  · intro heq
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) heq
    rw [boxBoundarySeg_zero, boxBoundarySeg_two] at h0
    dsimp at h0; linarith [Real.pi_pos]
  · rw [gradient_annulusU_boxBoundarySeg, gradient_annulusU_boxBoundarySeg,
      annulusGammaY_zero, annulusGammaY_two]

end Annulus

end Papers.arxiv_2303_15459
