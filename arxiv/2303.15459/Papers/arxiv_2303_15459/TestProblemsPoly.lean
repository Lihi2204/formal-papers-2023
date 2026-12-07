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

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Polynomial Analytical Test Solutions for Hyperbolic Monge–Ampère (`arXiv:2303.15459`)

Formalization of the two polynomial analytical exact test solutions from `arXiv:2303.15459`:

1. **Deformed square**: `u(x₁, x₂) = x₁⁴/12 + x₁³/3 + x₁ x₂ - x₂²/2` on `[0, 1] × [-1/2, 1/2]`.
2. **Inward fold**: degree-5 polynomial solution on `[0, 1] × [-1/2, 1/2]`, including corner
   `m(1, 1/2) = (5/8, -25/64)` and unique cusp/critical point `(√3/2, 1/2)`.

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

private lemma hasFDerivAt_coordProj_pow (i : Fin 2) (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i ^ n)
      (((n : ℝ) * x i ^ (n - 1)) • coordProj i) x :=
  (hasDerivAt_pow n (x i)).comp_hasFDerivAt x (hasFDerivAt_coordProj i x)

private lemma hasFDerivAt_term (c : ℝ) (p q : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * y 0 ^ p * y 1 ^ q)
      ((c * (p : ℝ) * x 0 ^ (p - 1) * x 1 ^ q) • coordProj 0 +
        (c * x 0 ^ p * (q : ℝ) * x 1 ^ (q - 1)) • coordProj 1) x := by
  have hm := ((hasFDerivAt_coordProj_pow 0 p x).mul
    (hasFDerivAt_coordProj_pow 1 q x)).const_mul c
  refine (hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
    dsimp [Pi.mul_apply]; ring)).congr_fderiv ?_
  ext v; simp only [add_apply, smul_apply, smul_eq_mul, coordProj_apply]; ring

private lemma gradient_of_hasFDerivAt {u g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hg : HasFDerivAt g L x) (hu : ∀ y, u y = g y)
    (h0 : L (EuclideanSpace.single 0 1) = a) (h1 : L (EuclideanSpace.single 1 1) = b) :
    gradient u x = WithLp.toLp 2 ![a, b] := by
  have hf : HasFDerivAt u (a • coordProj 0 + b • coordProj 1) x := by
    refine (hg.congr_of_eventuallyEq (Filter.Eventually.of_forall hu)).congr_fderiv ?_
    rw [← h0, ← h1]; ext v
    have hv : v = v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [hv]
    simp only [map_add, map_smul, smul_eq_mul, add_apply, smul_apply, coordProj_apply]; ring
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

/-! ### Deformed square exact solution -/

section DeformedSquare

/-- Exact solution `u(x₁, x₂) = x₁⁴/12 + x₁³/3 + x₁ x₂ - x₂²/2` for the deformed-square
problem. -/
def deformedSquareU (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 12 : ℝ) * x 0 ^ 4 + (1 / 3 : ℝ) * x 0 ^ 3 + x 0 * x 1 - (1 / 2 : ℝ) * x 1 ^ 2
/-- Function-level unfolding equality for `deformedSquareU`. -/
theorem deformedSquareU_def : deformedSquareU = fun x ↦
    (1 / 12 : ℝ) * x 0 ^ 4 + (1 / 3 : ℝ) * x 0 ^ 3 + x 0 * x 1 - (1 / 2 : ℝ) * x 1 ^ 2 := by
  ext x; rw [deformedSquareU]
/-- Pointwise evaluation of `deformedSquareU`. -/
@[simp, grind =] theorem deformedSquareU_apply (x : EuclideanSpace ℝ (Fin 2)) :
    deformedSquareU x =
      (1 / 12 : ℝ) * x 0 ^ 4 + (1 / 3 : ℝ) * x 0 ^ 3 + x 0 * x 1 - (1 / 2 : ℝ) * x 1 ^ 2 := by
  rw [deformedSquareU]

/-- Right-hand side `f²(x) = (x₁ + 1)²` for the deformed-square problem. -/
def deformedSquareFSq (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (x 0 + 1) ^ 2
/-- Function-level unfolding equality for `deformedSquareFSq`. -/
theorem deformedSquareFSq_def :
    deformedSquareFSq = fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 + 1) ^ 2 := by
  ext x; rw [deformedSquareFSq]
/-- Pointwise evaluation of `deformedSquareFSq`. -/
@[simp, grind =] theorem deformedSquareFSq_apply (x : EuclideanSpace ℝ (Fin 2)) :
    deformedSquareFSq x = (x 0 + 1) ^ 2 := by rw [deformedSquareFSq]

/-- Target boundary segments `Γ₁^Y .. Γ₄^Y` for the deformed-square problem. -/
def deformedSquareGammaY (k : Fin 4) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![s - 1 / 2, -s + 1 / 2],
    WithLp.toLp 2 ![(1 / 3 : ℝ) * s ^ 3 + s ^ 2 + 1 / 2, s - 1 / 2],
    WithLp.toLp 2 ![-s + 11 / 6, s + 1 / 2],
    WithLp.toLp 2 ![-(1 / 3 : ℝ) * s ^ 3 + 2 * s ^ 2 - 3 * s + 5 / 6, 3 / 2 - s]] k
/-- Function-level unfolding equality for `deformedSquareGammaY`. -/
theorem deformedSquareGammaY_def : deformedSquareGammaY = fun k s ↦
    ![WithLp.toLp 2 ![s - 1 / 2, -s + 1 / 2],
      WithLp.toLp 2 ![(1 / 3 : ℝ) * s ^ 3 + s ^ 2 + 1 / 2, s - 1 / 2],
      WithLp.toLp 2 ![-s + 11 / 6, s + 1 / 2],
      WithLp.toLp 2 ![-(1 / 3 : ℝ) * s ^ 3 + 2 * s ^ 2 - 3 * s + 5 / 6, 3 / 2 - s]] k := by
  ext k s; rw [deformedSquareGammaY]
/-- Pointwise evaluation of `deformedSquareGammaY` on segment `k = 0`. -/
@[simp, grind =] theorem deformedSquareGammaY_zero (s : ℝ) :
    deformedSquareGammaY 0 s = WithLp.toLp 2 ![s - 1 / 2, -s + 1 / 2] := by
  rw [deformedSquareGammaY]; rfl
/-- Pointwise evaluation of `deformedSquareGammaY` on segment `k = 1`. -/
@[simp, grind =] theorem deformedSquareGammaY_one (s : ℝ) : deformedSquareGammaY 1 s =
    WithLp.toLp 2 ![(1 / 3 : ℝ) * s ^ 3 + s ^ 2 + 1 / 2, s - 1 / 2] := by
  rw [deformedSquareGammaY]; rfl
/-- Pointwise evaluation of `deformedSquareGammaY` on segment `k = 2`. -/
@[simp, grind =] theorem deformedSquareGammaY_two (s : ℝ) :
    deformedSquareGammaY 2 s = WithLp.toLp 2 ![-s + 11 / 6, s + 1 / 2] := by
  rw [deformedSquareGammaY]; rfl
/-- Pointwise evaluation of `deformedSquareGammaY` on segment `k = 3`. -/
@[simp, grind =] theorem deformedSquareGammaY_three (s : ℝ) : deformedSquareGammaY 3 s =
    WithLp.toLp 2 ![-(1 / 3 : ℝ) * s ^ 3 + 2 * s ^ 2 - 3 * s + 5 / 6, 3 / 2 - s] := by
  rw [deformedSquareGammaY]; rfl

/-- Smoothness (`C^ω`) of `deformedSquareU` on `ℝ²`. -/
theorem contDiff_deformedSquareU : ContDiff ℝ ⊤ deformedSquareU := by
  rw [deformedSquareU_def]
  have h0 : ContDiff ℝ ⊤ (coordProj 0) := (coordProj 0).contDiff
  have h1 : ContDiff ℝ ⊤ (coordProj 1) := (coordProj 1).contDiff
  exact (((contDiff_const.mul (h0.pow 4)).add (contDiff_const.mul (h0.pow 3))).add
    (h0.mul h1)).sub (contDiff_const.mul (h1.pow 2))

/-- Explicit gradient of `deformedSquareU`. -/
theorem gradient_deformedSquareU (x : EuclideanSpace ℝ (Fin 2)) :
    gradient deformedSquareU x =
      WithLp.toLp 2 ![(1 / 3 : ℝ) * x 0 ^ 3 + x 0 ^ 2 + x 1, x 0 - x 1] := by
  have ht := (((hasFDerivAt_term (1 / 12 : ℝ) 4 0 x).add (hasFDerivAt_term (1 / 3 : ℝ) 3 0 x)).add
    (hasFDerivAt_term 1 1 1 x)).add (hasFDerivAt_term (-(1 / 2 : ℝ)) 0 2 x)
  refine gradient_of_hasFDerivAt ht
    (fun y ↦ by dsimp [Pi.add_apply]; rw [deformedSquareU_apply]; ring) ?_ ?_
  · simp only [add_apply, smul_apply, smul_eq_mul, cproj_00, cproj_10, Nat.reduceSub,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; ring
  · simp only [add_apply, smul_apply, smul_eq_mul, cproj_01, cproj_11, Nat.reduceSub,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; ring

/-- `deformedSquareU` solves `det(D²u(x)) + (x₁ + 1)² = 0` everywhere on `ℝ²`. -/
theorem mongeAmpereDet_deformedSquareU (x : EuclideanSpace ℝ (Fin 2)) :
    PaperLib.PDE.mongeAmpereDet deformedSquareU x + deformedSquareFSq x = 0 := by
  have h₀ := ((hasFDerivAt_term (1 / 3 : ℝ) 3 0 x).add (hasFDerivAt_term 1 2 0 x)).add
    (hasFDerivAt_term 1 0 1 x)
  have h₁ := (hasFDerivAt_term 1 1 0 x).add (hasFDerivAt_term (-1) 0 1 x)
  rw [mongeAmpereDet_of_grad_fderiv (fun _ ↦ rfl)
      h₀ (fun y ↦ by dsimp [Pi.add_apply]; rw [gradient_deformedSquareU]; dsimp; ring)
      h₁ (fun y ↦ by dsimp [Pi.add_apply]; rw [gradient_deformedSquareU]; dsimp; ring),
    deformedSquareFSq_apply]
  simp only [add_apply, smul_apply, smul_eq_mul, cproj_00, cproj_01, cproj_10, cproj_11,
    Nat.reduceSub, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; ring

/-- Lower bound `1 ≤ f²(x)` on `[0, 1] × [-1/2, 1/2]` for the deformed-square problem. -/
theorem deformedSquareFSq_ge_one {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ boxRect 0 1 (-1 / 2) (1 / 2)) : 1 ≤ deformedSquareFSq x := by
  rw [mem_boxRect_iff] at hx; rw [deformedSquareFSq_apply]; nlinarith [hx.1.1]

/-- Segment-wise boundary correspondence `∇ u(Γ_k^X(s)) = Γ_k^Y(s)` for the deformed square. -/
theorem gradient_deformedSquareU_boxBoundarySeg (k : Fin 4) (s : ℝ) :
    gradient deformedSquareU (boxBoundarySeg 0 1 (-1 / 2) (1 / 2) k s) =
      deformedSquareGammaY k s := by
  rw [gradient_deformedSquareU]; revert k; refine fin4_rec ?_ ?_ ?_ ?_
  · rw [boxBoundarySeg_zero, deformedSquareGammaY_zero]; refine e2_ext ?_ ?_ <;> dsimp <;> ring
  · rw [boxBoundarySeg_one, deformedSquareGammaY_one]; refine e2_ext ?_ ?_ <;> dsimp <;> ring
  · rw [boxBoundarySeg_two, deformedSquareGammaY_two]; refine e2_ext ?_ ?_ <;> dsimp <;> ring
  · rw [boxBoundarySeg_three, deformedSquareGammaY_three]; refine e2_ext ?_ ?_ <;> dsimp <;> ring

/-- Exact transport boundary condition for the deformed-square problem on `[0, 1] × [-1/2, 1/2]`.
-/
theorem deformedSquare_boundary_image :
    gradient deformedSquareU '' frontier (boxRect 0 1 (-1 / 2) (1 / 2)) =
      ⋃ k : Fin 4, deformedSquareGammaY k '' Set.Icc 0 1 :=
  image_frontier_boxRect_eq (by norm_num) (by norm_num) gradient_deformedSquareU_boxBoundarySeg

end DeformedSquare

/-! ### Inward fold exact solution and cusp analysis -/

section InwardFold

/-- Exact solution `u(x₁, x₂) = x₁²/2 - x₁⁴ x₂/4 - x₂²/2 + x₁² x₂³/2 - x₂⁵/20` for the
inward-fold problem. -/
def inwardFoldU (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 ^ 2 / 2 - x 0 ^ 4 * x 1 / 4 - x 1 ^ 2 / 2 + x 0 ^ 2 * x 1 ^ 3 / 2 - x 1 ^ 5 / 20
/-- Function-level unfolding equality for `inwardFoldU`. -/
theorem inwardFoldU_def : inwardFoldU = fun x ↦
    x 0 ^ 2 / 2 - x 0 ^ 4 * x 1 / 4 - x 1 ^ 2 / 2 + x 0 ^ 2 * x 1 ^ 3 / 2 - x 1 ^ 5 / 20 := by
  ext x; rw [inwardFoldU]
/-- Pointwise evaluation of `inwardFoldU`. -/
@[simp, grind =] theorem inwardFoldU_apply (x : EuclideanSpace ℝ (Fin 2)) : inwardFoldU x =
    x 0 ^ 2 / 2 - x 0 ^ 4 * x 1 / 4 - x 1 ^ 2 / 2 + x 0 ^ 2 * x 1 ^ 3 / 2 - x 1 ^ 5 / 20 := by
  rw [inwardFoldU]

/-- Exact gradient mapping `m = ∇ u` for the inward-fold problem. -/
def inwardFoldM (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 - x 0 ^ 3 * x 1 + x 0 * x 1 ^ 3,
    -(x 0 ^ 4 / 4) - x 1 + 3 * x 0 ^ 2 * x 1 ^ 2 / 2 - x 1 ^ 4 / 4]
/-- Function-level unfolding equality for `inwardFoldM`. -/
theorem inwardFoldM_def : inwardFoldM = fun x ↦ WithLp.toLp 2
    ![x 0 - x 0 ^ 3 * x 1 + x 0 * x 1 ^ 3,
      -(x 0 ^ 4 / 4) - x 1 + 3 * x 0 ^ 2 * x 1 ^ 2 / 2 - x 1 ^ 4 / 4] := by
  ext x; rw [inwardFoldM]
/-- Pointwise evaluation of `inwardFoldM`. -/
@[simp, grind =] theorem inwardFoldM_apply (x : EuclideanSpace ℝ (Fin 2)) :
    inwardFoldM x = WithLp.toLp 2 ![x 0 - x 0 ^ 3 * x 1 + x 0 * x 1 ^ 3,
      -(x 0 ^ 4 / 4) - x 1 + 3 * x 0 ^ 2 * x 1 ^ 2 / 2 - x 1 ^ 4 / 4] := by
  rw [inwardFoldM]

/-- Right-hand side `f²(x)` for the inward-fold problem. -/
def inwardFoldFSq (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 ^ 6 + 3 * x 0 ^ 4 * x 1 ^ 2 + 3 * x 0 ^ 2 * x 1 * (x 1 ^ 3 - 2) + (1 + x 1 ^ 3) ^ 2
/-- Function-level unfolding equality for `inwardFoldFSq`. -/
theorem inwardFoldFSq_def : inwardFoldFSq = fun x ↦
    x 0 ^ 6 + 3 * x 0 ^ 4 * x 1 ^ 2 + 3 * x 0 ^ 2 * x 1 * (x 1 ^ 3 - 2) +
      (1 + x 1 ^ 3) ^ 2 := by ext x; rw [inwardFoldFSq]
/-- Pointwise evaluation of `inwardFoldFSq`. -/
@[simp, grind =] theorem inwardFoldFSq_apply (x : EuclideanSpace ℝ (Fin 2)) : inwardFoldFSq x =
    x 0 ^ 6 + 3 * x 0 ^ 4 * x 1 ^ 2 + 3 * x 0 ^ 2 * x 1 * (x 1 ^ 3 - 2) +
      (1 + x 1 ^ 3) ^ 2 := by rw [inwardFoldFSq]

/-- Target boundary segments `Γ₁^Y .. Γ₄^Y` for the inward-fold problem. -/
def inwardFoldGammaY (k : Fin 4) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, -(1 / 4 : ℝ) * s ^ 4 + (1 / 2 : ℝ) * s ^ 3 - (3 / 8 : ℝ) * s ^ 2 -
      (7 / 8 : ℝ) * s + 31 / 64],
    WithLp.toLp 2 ![(9 / 8 : ℝ) * s - (1 / 2 : ℝ) * s ^ 3,
      -(1 / 4 : ℝ) * s ^ 4 + (3 / 8 : ℝ) * s ^ 2 - 33 / 64],
    WithLp.toLp 2 ![-s ^ 3 + (3 / 2 : ℝ) * s ^ 2 + (1 / 4 : ℝ) * s + 5 / 8,
      -(1 / 4 : ℝ) * s ^ 4 + (1 / 2 : ℝ) * s ^ 3 + (9 / 8 : ℝ) * s ^ 2 - (3 / 8 : ℝ) * s -
        25 / 64],
    WithLp.toLp 2 ![-(1 / 2 : ℝ) * s ^ 3 + (3 / 2 : ℝ) * s ^ 2 - (19 / 8 : ℝ) * s + 11 / 8,
      -(1 / 4 : ℝ) * s ^ 4 + s ^ 3 - (9 / 8 : ℝ) * s ^ 2 + (1 / 4 : ℝ) * s + 39 / 64]] k
/-- Function-level unfolding equality for `inwardFoldGammaY`. -/
theorem inwardFoldGammaY_def : inwardFoldGammaY = fun k s ↦
    ![WithLp.toLp 2 ![0, -(1 / 4 : ℝ) * s ^ 4 + (1 / 2 : ℝ) * s ^ 3 - (3 / 8 : ℝ) * s ^ 2 -
        (7 / 8 : ℝ) * s + 31 / 64],
      WithLp.toLp 2 ![(9 / 8 : ℝ) * s - (1 / 2 : ℝ) * s ^ 3,
        -(1 / 4 : ℝ) * s ^ 4 + (3 / 8 : ℝ) * s ^ 2 - 33 / 64],
      WithLp.toLp 2 ![-s ^ 3 + (3 / 2 : ℝ) * s ^ 2 + (1 / 4 : ℝ) * s + 5 / 8,
        -(1 / 4 : ℝ) * s ^ 4 + (1 / 2 : ℝ) * s ^ 3 + (9 / 8 : ℝ) * s ^ 2 - (3 / 8 : ℝ) * s -
          25 / 64],
      WithLp.toLp 2 ![-(1 / 2 : ℝ) * s ^ 3 + (3 / 2 : ℝ) * s ^ 2 - (19 / 8 : ℝ) * s + 11 / 8,
        -(1 / 4 : ℝ) * s ^ 4 + s ^ 3 - (9 / 8 : ℝ) * s ^ 2 + (1 / 4 : ℝ) * s + 39 / 64]] k := by
  ext k s; rw [inwardFoldGammaY]
/-- Pointwise evaluation of `inwardFoldGammaY` on segment `k = 0`. -/
@[simp, grind =] theorem inwardFoldGammaY_zero (s : ℝ) : inwardFoldGammaY 0 s = WithLp.toLp 2 ![0,
    -(1 / 4 : ℝ) * s ^ 4 + (1 / 2 : ℝ) * s ^ 3 - (3 / 8 : ℝ) * s ^ 2 - (7 / 8 : ℝ) * s +
      31 / 64] := by rw [inwardFoldGammaY]; rfl
/-- Pointwise evaluation of `inwardFoldGammaY` on segment `k = 1`. -/
@[simp, grind =] theorem inwardFoldGammaY_one (s : ℝ) : inwardFoldGammaY 1 s = WithLp.toLp 2
    ![(9 / 8 : ℝ) * s - (1 / 2 : ℝ) * s ^ 3,
      -(1 / 4 : ℝ) * s ^ 4 + (3 / 8 : ℝ) * s ^ 2 - 33 / 64] := by rw [inwardFoldGammaY]; rfl
/-- Pointwise evaluation of `inwardFoldGammaY` on segment `k = 2`. -/
@[simp, grind =] theorem inwardFoldGammaY_two (s : ℝ) : inwardFoldGammaY 2 s = WithLp.toLp 2
    ![-s ^ 3 + (3 / 2 : ℝ) * s ^ 2 + (1 / 4 : ℝ) * s + 5 / 8,
      -(1 / 4 : ℝ) * s ^ 4 + (1 / 2 : ℝ) * s ^ 3 + (9 / 8 : ℝ) * s ^ 2 - (3 / 8 : ℝ) * s -
        25 / 64] := by rw [inwardFoldGammaY]; rfl
/-- Pointwise evaluation of `inwardFoldGammaY` on segment `k = 3`. -/
@[simp, grind =] theorem inwardFoldGammaY_three (s : ℝ) : inwardFoldGammaY 3 s = WithLp.toLp 2
    ![-(1 / 2 : ℝ) * s ^ 3 + (3 / 2 : ℝ) * s ^ 2 - (19 / 8 : ℝ) * s + 11 / 8,
      -(1 / 4 : ℝ) * s ^ 4 + s ^ 3 - (9 / 8 : ℝ) * s ^ 2 + (1 / 4 : ℝ) * s + 39 / 64] := by
  rw [inwardFoldGammaY]; rfl

/-- Smoothness (`C^ω`) of `inwardFoldU` on `ℝ²`. -/
theorem contDiff_inwardFoldU : ContDiff ℝ ⊤ inwardFoldU := by
  rw [inwardFoldU_def]
  have h0 : ContDiff ℝ ⊤ (coordProj 0) := (coordProj 0).contDiff
  have h1 : ContDiff ℝ ⊤ (coordProj 1) := (coordProj 1).contDiff
  exact (((((h0.pow 2).div_const 2).sub (((h0.pow 4).mul h1).div_const 4)).sub
    ((h1.pow 2).div_const 2)).add (((h0.pow 2).mul (h1.pow 3)).div_const 2)).sub
    ((h1.pow 5).div_const 20)

/-- Explicit gradient `∇ inwardFoldU = inwardFoldM`. -/
theorem gradient_inwardFoldU (x : EuclideanSpace ℝ (Fin 2)) :
    gradient inwardFoldU x = inwardFoldM x := by
  rw [inwardFoldM_apply]
  have ht := ((((hasFDerivAt_term (1 / 2 : ℝ) 2 0 x).add
    (hasFDerivAt_term (-(1 / 4 : ℝ)) 4 1 x)).add (hasFDerivAt_term (-(1 / 2 : ℝ)) 0 2 x)).add
    (hasFDerivAt_term (1 / 2 : ℝ) 2 3 x)).add (hasFDerivAt_term (-(1 / 20 : ℝ)) 0 5 x)
  refine gradient_of_hasFDerivAt ht
    (fun y ↦ by dsimp [Pi.add_apply]; rw [inwardFoldU_apply]; ring) ?_ ?_
  · simp only [add_apply, smul_apply, smul_eq_mul, cproj_00, cproj_10, Nat.reduceSub,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; ring
  · simp only [add_apply, smul_apply, smul_eq_mul, cproj_01, cproj_11, Nat.reduceSub,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; ring

/-- Sum-of-squares factorization `f²(x) = r(x)² + s(x)²` of `inwardFoldFSq`. -/
theorem inwardFoldFSq_eq_sum_sq (x : EuclideanSpace ℝ (Fin 2)) :
    inwardFoldFSq x =
      (1 - 3 * x 0 ^ 2 * x 1 + x 1 ^ 3) ^ 2 + (-x 0 ^ 3 + 3 * x 0 * x 1 ^ 2) ^ 2 := by
  rw [inwardFoldFSq_apply]; ring

/-- `inwardFoldU` solves `det(D²u(x)) + f²(x) = 0` everywhere on `ℝ²`. -/
theorem mongeAmpereDet_inwardFoldU (x : EuclideanSpace ℝ (Fin 2)) :
    PaperLib.PDE.mongeAmpereDet inwardFoldU x + inwardFoldFSq x = 0 := by
  have h₀ := ((hasFDerivAt_term 1 1 0 x).add (hasFDerivAt_term (-1) 3 1 x)).add
    (hasFDerivAt_term 1 1 3 x)
  have h₁ := (((hasFDerivAt_term (-(1 / 4 : ℝ)) 4 0 x).add (hasFDerivAt_term (-1) 0 1 x)).add
    (hasFDerivAt_term (3 / 2 : ℝ) 2 2 x)).add (hasFDerivAt_term (-(1 / 4 : ℝ)) 0 4 x)
  rw [mongeAmpereDet_of_grad_fderiv gradient_inwardFoldU
      h₀ (fun y ↦ by dsimp [Pi.add_apply]; rw [inwardFoldM_apply]; dsimp; ring)
      h₁ (fun y ↦ by dsimp [Pi.add_apply]; rw [inwardFoldM_apply]; dsimp; ring),
    inwardFoldFSq_eq_sum_sq]
  simp only [add_apply, smul_apply, smul_eq_mul, cproj_00, cproj_01, cproj_10, cproj_11,
    Nat.reduceSub, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; ring

/-- On `[0, 1] × [-1/2, 1/2]`, `inwardFoldFSq x = 0` holds uniquely at `(√3 / 2, 1 / 2)`. -/
theorem inwardFoldFSq_eq_zero_iff_of_mem_boxRect {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ boxRect 0 1 (-1 / 2) (1 / 2)) :
    inwardFoldFSq x = 0 ↔ x = e2 (Real.sqrt 3 / 2) (1 / 2) := by
  rw [mem_boxRect_iff] at hx
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · intro hzero
    rw [inwardFoldFSq_eq_sum_sq,
      add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff]
      at hzero
    rcases hzero with ⟨hr, hs⟩
    rcases mul_eq_zero.mp (show x 0 * (3 * x 1 ^ 2 - x 0 ^ 2) = 0 by linarith) with hx0 | hrel
    · exfalso
      have hpos : 0 < 1 + x 1 ^ 3 := by
        have h1 : 0 < x 1 + 1 := by linarith [hx.2.1]
        have h2 : 0 < x 1 ^ 2 - x 1 + 1 := by nlinarith [sq_nonneg (x 1 - 1 / 2)]
        linarith [mul_pos h1 h2]
      rw [hx0] at hr; nlinarith
    · have hx0_sq : x 0 ^ 2 = 3 * x 1 ^ 2 := by linarith
      have hcube : (1 - 2 * x 1) * (1 + 2 * x 1 + 4 * x 1 ^ 2) = 0 := by
        have : 1 - 3 * x 0 ^ 2 * x 1 + x 1 ^ 3 = 0 := hr
        rw [hx0_sq] at this; linarith
      have hq : 0 < 1 + 2 * x 1 + 4 * x 1 ^ 2 := by nlinarith [sq_nonneg (2 * x 1 + 1 / 2)]
      have hx1_eq : x 1 = 1 / 2 := by rcases mul_eq_zero.mp hcube with h | h <;> linarith
      have hdiff : (x 0 - Real.sqrt 3 / 2) * (x 0 + Real.sqrt 3 / 2) = 0 := by
        have : x 0 ^ 2 = 3 / 4 := by rw [hx0_sq, hx1_eq]; norm_num
        linarith
      have hsum_pos : 0 < x 0 + Real.sqrt 3 / 2 := by
        linarith [hx.1.1, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
      have hx0_eq : x 0 = Real.sqrt 3 / 2 := by
        rcases mul_eq_zero.mp hdiff with h | h <;> linarith
      rw [e2_apply]; exact e2_ext hx0_eq hx1_eq
  · rintro rfl
    rw [inwardFoldFSq_eq_sum_sq, e2_apply]; dsimp
    rw [show (Real.sqrt 3 / 2) ^ 3 = Real.sqrt 3 * Real.sqrt 3 ^ 2 / 8 by ring,
      show (Real.sqrt 3 / 2) ^ 2 = Real.sqrt 3 ^ 2 / 4 by ring, hsq3]; ring

/-- At the cusp point `(√3 / 2, 1 / 2)`, `inwardFoldFSq` vanishes. -/
theorem inwardFoldFSq_cusp : inwardFoldFSq (e2 (Real.sqrt 3 / 2) (1 / 2)) = 0 := by
  refine (inwardFoldFSq_eq_zero_iff_of_mem_boxRect ?_).mpr rfl
  rw [mem_boxRect_iff, e2_apply]
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs2 : Real.sqrt 3 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  dsimp; exact ⟨⟨by linarith, by linarith⟩, by norm_num⟩

/-- On the open rectangle `(0, 1) × (-1/2, 1/2)`, `inwardFoldFSq` is strictly positive. -/
theorem inwardFoldFSq_pos_on_openBoxRect {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ openBoxRect 0 1 (-1 / 2) (1 / 2)) : 0 < inwardFoldFSq x := by
  have hnonneg : 0 ≤ inwardFoldFSq x := by rw [inwardFoldFSq_eq_sum_sq]; positivity
  rw [mem_openBoxRect_iff] at hx
  have hbox : x ∈ boxRect 0 1 (-1 / 2) (1 / 2) :=
    (mem_boxRect_iff _ _ _ _ _).mpr ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩
  refine lt_of_le_of_ne hnonneg fun hzero ↦ ?_
  have hmem := (inwardFoldFSq_eq_zero_iff_of_mem_boxRect hbox).mp hzero.symm
  have hx1 : x 1 = 1 / 2 := by rw [hmem, e2_apply]; rfl
  linarith [hx.2.2]

/-- Segment-wise boundary correspondence `m(Γ_k^X(s)) = Γ_k^Y(s)` for the inward-fold problem. -/
theorem inwardFoldM_boxBoundarySeg (k : Fin 4) (s : ℝ) :
    inwardFoldM (boxBoundarySeg 0 1 (-1 / 2) (1 / 2) k s) = inwardFoldGammaY k s := by
  rw [inwardFoldM_apply]; revert k; refine fin4_rec ?_ ?_ ?_ ?_
  · rw [boxBoundarySeg_zero, inwardFoldGammaY_zero]; refine e2_ext ?_ ?_ <;> dsimp <;> ring
  · rw [boxBoundarySeg_one, inwardFoldGammaY_one]; refine e2_ext ?_ ?_ <;> dsimp <;> ring
  · rw [boxBoundarySeg_two, inwardFoldGammaY_two]; refine e2_ext ?_ ?_ <;> dsimp <;> ring
  · rw [boxBoundarySeg_three, inwardFoldGammaY_three]; refine e2_ext ?_ ?_ <;> dsimp <;> ring

/-- Exact transport boundary condition for the inward-fold problem on `[0, 1] × [-1/2, 1/2]`. -/
theorem inwardFold_boundary_image :
    gradient inwardFoldU '' frontier (boxRect 0 1 (-1 / 2) (1 / 2)) =
      ⋃ k : Fin 4, inwardFoldGammaY k '' Set.Icc 0 1 :=
  image_frontier_boxRect_eq (by norm_num) (by norm_num)
    fun k s ↦ (gradient_inwardFoldU _).trans (inwardFoldM_boxBoundarySeg k s)

/-- Boundary corner image `m(1, 1/2) = (5/8, -25/64)` in the inward-fold problem. -/
theorem inwardFoldM_corner : inwardFoldM (e2 1 (1 / 2)) = e2 (5 / 8) (-25 / 64) := by
  rw [inwardFoldM_apply, e2_apply, e2_apply]; refine e2_ext ?_ ?_ <;> dsimp <;> norm_num

/-- Along the top source segment `x₂ = 1/2`, `0 ≤ x₁ ≤ 1`, the partial derivatives of `m` with
respect to `x₁` vanish simultaneously if and only if `x₁ = √3 / 2`. -/
theorem inwardFold_cusp_deriv_iff {x₁ : ℝ} (hx₁ : x₁ ∈ Set.Icc 0 1) :
    (deriv (fun t ↦ inwardFoldM (e2 t (1 / 2)) 0) x₁ = 0 ∧
      deriv (fun t ↦ inwardFoldM (e2 t (1 / 2)) 1) x₁ = 0) ↔ x₁ = Real.sqrt 3 / 2 := by
  have hf0 : (fun t ↦ inwardFoldM (e2 t (1 / 2)) 0) =
      fun t ↦ (9 / 8 : ℝ) * t - (1 / 2 : ℝ) * t ^ 3 := by
    ext t; rw [inwardFoldM_apply, e2_apply]; dsimp; ring
  have hf1 : (fun t ↦ inwardFoldM (e2 t (1 / 2)) 1) =
      fun t ↦ -(1 / 4 : ℝ) * t ^ 4 + (3 / 8 : ℝ) * t ^ 2 - 33 / 64 := by
    ext t; rw [inwardFoldM_apply, e2_apply]; dsimp; ring
  have hd0 : HasDerivAt (fun t ↦ (9 / 8 : ℝ) * t - (1 / 2 : ℝ) * t ^ 3)
      (9 / 8 - 3 / 2 * x₁ ^ 2) x₁ :=
    ((((hasDerivAt_id x₁).const_mul (9 / 8 : ℝ)).sub
      ((hasDerivAt_pow 3 x₁).const_mul (1 / 2 : ℝ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by dsimp [Pi.sub_apply])).congr_deriv (by ring)
  have hd1 : HasDerivAt (fun t ↦ -(1 / 4 : ℝ) * t ^ 4 + (3 / 8 : ℝ) * t ^ 2 - 33 / 64)
      (-x₁ ^ 3 + 3 / 4 * x₁) x₁ :=
    (((((hasDerivAt_pow 4 x₁).const_mul (-(1 / 4 : ℝ))).add
      ((hasDerivAt_pow 2 x₁).const_mul (3 / 8 : ℝ))).sub_const
      (33 / 64 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by dsimp [Pi.add_apply])).congr_deriv (by ring)
  rw [hf0, hf1, hd0.deriv, hd1.deriv]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · rintro ⟨hz0, _⟩
    have hdiff : (x₁ - Real.sqrt 3 / 2) * (x₁ + Real.sqrt 3 / 2) = 0 := by
      have : x₁ ^ 2 = 3 / 4 := by linarith
      linarith
    have hpos : 0 < x₁ + Real.sqrt 3 / 2 := by
      linarith [hx₁.1, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
    rcases mul_eq_zero.mp hdiff with h | h <;> linarith
  · rintro rfl; refine ⟨?_, ?_⟩
    · rw [show (Real.sqrt 3 / 2) ^ 2 = Real.sqrt 3 ^ 2 / 4 by ring, hsq3]; ring
    · rw [show (Real.sqrt 3 / 2) ^ 3 = Real.sqrt 3 * Real.sqrt 3 ^ 2 / 8 by ring, hsq3]; ring

/-- Image of the cusp point `m(√3 / 2, 1/2) = (3 √3 / 8, -3/8)` in the inward-fold problem. -/
theorem inwardFoldM_cusp :
    inwardFoldM (e2 (Real.sqrt 3 / 2) (1 / 2)) = e2 (3 * Real.sqrt 3 / 8) (-3 / 8) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [inwardFoldM_apply, e2_apply, e2_apply]
  refine e2_ext ?_ ?_ <;> dsimp
  · rw [show (Real.sqrt 3 / 2) ^ 3 = Real.sqrt 3 * Real.sqrt 3 ^ 2 / 8 by ring, hsq3]; ring
  · rw [show (Real.sqrt 3 / 2) ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 / 16 by ring,
      show (Real.sqrt 3 / 2) ^ 2 = Real.sqrt 3 ^ 2 / 4 by ring, hsq3]; ring

/-- The boundary curve `inwardFoldGammaY 1` has vanishing derivative at `s = √3 / 2`. -/
theorem deriv_inwardFoldGammaY_one_cusp :
    deriv (inwardFoldGammaY 1) (Real.sqrt 3 / 2) = 0 := by
  let s₀ : ℝ := Real.sqrt 3 / 2
  have hs0_sq : s₀ ^ 2 = 3 / 4 := by
    dsimp [s₀]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hdecomp : inwardFoldGammaY 1 = fun s : ℝ ↦
      ((9 / 8 : ℝ) * s - (1 / 2 : ℝ) * s ^ 3) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (-(1 / 4 : ℝ) * s ^ 4 + (3 / 8 : ℝ) * s ^ 2 - 33 / 64) •
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext s i; fin_cases i <;> simp [inwardFoldGammaY_one]
  have hd0 : HasDerivAt (fun s : ℝ ↦ (9 / 8 : ℝ) * s - (1 / 2 : ℝ) * s ^ 3) 0 s₀ :=
    ((((hasDerivAt_id s₀).const_mul (9 / 8 : ℝ)).sub
      ((hasDerivAt_pow 3 s₀).const_mul (1 / 2 : ℝ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by dsimp [Pi.sub_apply])).congr_deriv
      (by rw [show (3 - 1 : ℕ) = 2 from rfl, hs0_sq]; norm_num)
  have hd1 : HasDerivAt (fun s : ℝ ↦ -(1 / 4 : ℝ) * s ^ 4 + (3 / 8 : ℝ) * s ^ 2 - 33 / 64)
      0 s₀ :=
    (((((hasDerivAt_pow 4 s₀).const_mul (-(1 / 4 : ℝ))).add
      ((hasDerivAt_pow 2 s₀).const_mul (3 / 8 : ℝ))).sub_const
      (33 / 64 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by dsimp [Pi.add_apply])).congr_deriv
      (by have hs0_cu : s₀ ^ 3 = s₀ * s₀ ^ 2 := by ring
          rw [show (4 - 1 : ℕ) = 3 from rfl, show (2 - 1 : ℕ) = 1 from rfl, pow_one,
            hs0_cu, hs0_sq]; ring)
  have hcurve := ((hd0.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    (hd1.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by rw [Pi.add_apply])
  rw [hdecomp]; simpa using hcurve.deriv

end InwardFold

end Papers.arxiv_2303_15459
