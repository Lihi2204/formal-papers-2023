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

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Gradient-Dependent Analytical Test Solution (`arXiv:2303.15459`)

Formalization of the gradient-dependent exact analytical test solution
`u(x₁, x₂) = x₂² cos(x₁)` on `[-1, 1] × [1, 3/2]` with right-hand side
`f²(x, m) = 3 x₂² - m₁ sin(x₁) - m₂² / 4` from `arXiv:2303.15459`, including boundary
correspondence and witness showing the `sin 1` linear factor in `Γ₃^Y`.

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

/-! ### Gradient-dependent exact solution -/

section GradientDependent

/-- Exact solution `u(x₁, x₂) = x₂² cos(x₁)` for the gradient-dependent problem. -/
def gradDepU (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 1 ^ 2 * Real.cos (x 0)
/-- Function-level unfolding equality for `gradDepU`. -/
theorem gradDepU_def :
    gradDepU = fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 ^ 2 * Real.cos (x 0) := by
  ext x; rw [gradDepU]
/-- Pointwise evaluation of `gradDepU`. -/
@[simp, grind =] theorem gradDepU_apply (x : EuclideanSpace ℝ (Fin 2)) :
    gradDepU x = x 1 ^ 2 * Real.cos (x 0) := by rw [gradDepU]

/-- Gradient-dependent right-hand side `f²(x, m) = 3 x₂² - m₁ sin(x₁) - m₂² / 4`. -/
def gradDepFSq (x m : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  3 * x 1 ^ 2 - m 0 * Real.sin (x 0) - (1 / 4 : ℝ) * m 1 ^ 2
/-- Function-level unfolding equality for `gradDepFSq`. -/
theorem gradDepFSq_def : gradDepFSq = fun x m ↦
    3 * x 1 ^ 2 - m 0 * Real.sin (x 0) - (1 / 4 : ℝ) * m 1 ^ 2 := by ext x m; rw [gradDepFSq]
/-- Pointwise evaluation of `gradDepFSq`. -/
@[simp, grind =] theorem gradDepFSq_apply (x m : EuclideanSpace ℝ (Fin 2)) :
    gradDepFSq x m = 3 * x 1 ^ 2 - m 0 * Real.sin (x 0) - (1 / 4 : ℝ) * m 1 ^ 2 := by
  rw [gradDepFSq]

/-- Exact target boundary segments `Γ₁^Y .. Γ₄^Y` for the gradient-dependent problem (with the
exact linear coefficient `(3 sin 1 / 2) s` in `Γ₃^Y`). -/
def gradDepGammaY (k : Fin 4) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![(Real.sin 1 / 4) * s ^ 2 + Real.sin 1 * s + Real.sin 1,
      Real.cos 1 * s + 2 * Real.cos 1],
    WithLp.toLp 2 ![-(9 / 4 : ℝ) * Real.sin (2 * s - 1), 3 * Real.cos (2 * s - 1)],
    WithLp.toLp 2 ![-(Real.sin 1 / 4) * s ^ 2 + (3 * Real.sin 1 / 2) * s - 9 * Real.sin 1 / 4,
      -(Real.cos 1) * s + 3 * Real.cos 1],
    WithLp.toLp 2 ![Real.sin (2 * s - 1), 2 * Real.cos (2 * s - 1)]] k
/-- Function-level unfolding equality for `gradDepGammaY`. -/
theorem gradDepGammaY_def : gradDepGammaY = fun k s ↦
    ![WithLp.toLp 2 ![(Real.sin 1 / 4) * s ^ 2 + Real.sin 1 * s + Real.sin 1,
        Real.cos 1 * s + 2 * Real.cos 1],
      WithLp.toLp 2 ![-(9 / 4 : ℝ) * Real.sin (2 * s - 1), 3 * Real.cos (2 * s - 1)],
      WithLp.toLp 2 ![-(Real.sin 1 / 4) * s ^ 2 + (3 * Real.sin 1 / 2) * s -
        9 * Real.sin 1 / 4, -(Real.cos 1) * s + 3 * Real.cos 1],
      WithLp.toLp 2 ![Real.sin (2 * s - 1), 2 * Real.cos (2 * s - 1)]] k := by
  ext k s; rw [gradDepGammaY]
/-- Pointwise evaluation of `gradDepGammaY` on segment `k = 0`. -/
@[simp, grind =] theorem gradDepGammaY_zero (s : ℝ) : gradDepGammaY 0 s = WithLp.toLp 2
    ![(Real.sin 1 / 4) * s ^ 2 + Real.sin 1 * s + Real.sin 1,
      Real.cos 1 * s + 2 * Real.cos 1] := by rw [gradDepGammaY]; rfl
/-- Pointwise evaluation of `gradDepGammaY` on segment `k = 1`. -/
@[simp, grind =] theorem gradDepGammaY_one (s : ℝ) : gradDepGammaY 1 s =
    WithLp.toLp 2 ![-(9 / 4 : ℝ) * Real.sin (2 * s - 1), 3 * Real.cos (2 * s - 1)] := by
  rw [gradDepGammaY]; rfl
/-- Pointwise evaluation of `gradDepGammaY` on segment `k = 2`. -/
@[simp, grind =] theorem gradDepGammaY_two (s : ℝ) : gradDepGammaY 2 s = WithLp.toLp 2
    ![-(Real.sin 1 / 4) * s ^ 2 + (3 * Real.sin 1 / 2) * s - 9 * Real.sin 1 / 4,
      -(Real.cos 1) * s + 3 * Real.cos 1] := by rw [gradDepGammaY]; rfl
/-- Pointwise evaluation of `gradDepGammaY` on segment `k = 3`. -/
@[simp, grind =] theorem gradDepGammaY_three (s : ℝ) :
    gradDepGammaY 3 s = WithLp.toLp 2 ![Real.sin (2 * s - 1), 2 * Real.cos (2 * s - 1)] := by
  rw [gradDepGammaY]; rfl

/-- Smoothness (`C^ω`) of `gradDepU` on `ℝ²`. -/
theorem contDiff_gradDepU : ContDiff ℝ ⊤ gradDepU := by
  rw [gradDepU_def]
  exact ((coordProj 1).contDiff.pow 2).mul (Real.contDiff_cos.comp (coordProj 0).contDiff)

/-- Explicit gradient of `gradDepU`. -/
theorem gradient_gradDepU (x : EuclideanSpace ℝ (Fin 2)) :
    gradient gradDepU x =
      WithLp.toLp 2 ![-(x 1 ^ 2 * Real.sin (x 0)), 2 * x 1 * Real.cos (x 0)] := by
  have h := (hasFDerivAt_coordProj_pow 1 2 x).mul
    ((Real.hasDerivAt_cos (x 0)).comp_hasFDerivAt x (hasFDerivAt_coordProj 0 x))
  refine gradient_of_hasFDerivAt h (fun y ↦ by dsimp [Pi.mul_apply]; rw [gradDepU_apply])
    ?_ ?_
  · simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply, cproj_00, cproj_10,
      Nat.reduceSub, Nat.cast_ofNat]; ring
  · simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply, cproj_01, cproj_11,
      Nat.reduceSub, Nat.cast_ofNat]; ring

/-- Explicit evaluation `f²(x, ∇ u(x)) = 2 x₂² (1 + sin²(x₁))` for the gradient-dependent
problem. -/
theorem gradDepFSq_gradient (x : EuclideanSpace ℝ (Fin 2)) :
    gradDepFSq x (gradient gradDepU x) = 2 * x 1 ^ 2 * (1 + Real.sin (x 0) ^ 2) := by
  rw [gradDepFSq_apply, gradient_gradDepU]
  dsimp; nlinarith [Real.sin_sq_add_cos_sq (x 0)]

/-- Lower bound `2 ≤ f²(x, ∇ u(x))` on `[-1, 1] × [1, 3/2]` for the gradient-dependent problem.
-/
theorem gradDepFSq_gradient_ge_two {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ boxRect (-1) 1 1 (3 / 2)) :
    2 ≤ gradDepFSq x (gradient gradDepU x) := by
  rw [mem_boxRect_iff] at hx; rw [gradDepFSq_gradient]
  have hx1 : 1 ≤ x 1 ^ 2 := by nlinarith [hx.2.1]
  have hsin : 1 ≤ 1 + Real.sin (x 0) ^ 2 := by linarith [sq_nonneg (Real.sin (x 0))]
  nlinarith

/-- `gradDepU` solves `det(D²u(x)) + f²(x, ∇ u(x)) = 0` everywhere on `ℝ²`. -/
theorem mongeAmpereDet_gradDepU (x : EuclideanSpace ℝ (Fin 2)) :
    PaperLib.PDE.mongeAmpereDet gradDepU x + gradDepFSq x (gradient gradDepU x) = 0 := by
  have hp1_2 := hasFDerivAt_coordProj_pow 1 2 x
  have hp1_1 := hasFDerivAt_coordProj 1 x
  have hs := (Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x (hasFDerivAt_coordProj 0 x)
  have hc := (Real.hasDerivAt_cos (x 0)).comp_hasFDerivAt x (hasFDerivAt_coordProj 0 x)
  rw [mongeAmpereDet_of_grad_fderiv (fun _ ↦ rfl) (hp1_2.mul hs).neg
      (fun y ↦ by dsimp [Pi.mul_apply]; rw [gradient_gradDepU]; rfl) ((hp1_1.const_mul 2).mul hc)
      (fun y ↦ by dsimp [Pi.mul_apply]; rw [gradient_gradDepU]; dsimp),
    gradDepFSq_gradient]
  simp only [add_apply, neg_apply, smul_apply, smul_eq_mul, Function.comp_apply, cproj_00,
    cproj_01, cproj_10, cproj_11, Nat.reduceSub, Nat.cast_ofNat]
  nlinarith [Real.sin_sq_add_cos_sq (x 0)]

/-- Segment-wise boundary correspondence `∇ u(Γ_k^X(s)) = Γ_k^Y(s)` for the gradient-dependent
problem. -/
theorem gradient_gradDepU_boxBoundarySeg (k : Fin 4) (s : ℝ) :
    gradient gradDepU (boxBoundarySeg (-1) 1 1 (3 / 2) k s) = gradDepGammaY k s := by
  rw [gradient_gradDepU]; revert k; refine fin4_rec ?_ ?_ ?_ ?_
  · rw [boxBoundarySeg_zero, gradDepGammaY_zero]; refine e2_ext ?_ ?_ <;> dsimp
    · rw [Real.sin_neg]; ring
    · rw [Real.cos_neg]; ring
  · rw [boxBoundarySeg_one, gradDepGammaY_one]
    have ha : (-1 : ℝ) + s * (1 - -1) = 2 * s - 1 := by ring
    refine e2_ext ?_ ?_ <;> dsimp <;> rw [ha] <;> ring
  · rw [boxBoundarySeg_two, gradDepGammaY_two]; refine e2_ext ?_ ?_ <;> dsimp <;> ring
  · rw [boxBoundarySeg_three, gradDepGammaY_three]
    have ha : (1 : ℝ) - s * (1 - -1) = -(2 * s - 1) := by ring
    refine e2_ext ?_ ?_ <;> dsimp
    · rw [ha, Real.sin_neg]; ring
    · rw [ha, Real.cos_neg]; ring

/-- Exact transport boundary condition for the gradient-dependent problem on
`[-1, 1] × [1, 3/2]`. -/
theorem gradDep_boundary_image :
    gradient gradDepU '' frontier (boxRect (-1) 1 1 (3 / 2)) =
      ⋃ k : Fin 4, gradDepGammaY k '' Set.Icc 0 1 :=
  image_frontier_boxRect_eq (by norm_num) (by norm_num) gradient_gradDepU_boxBoundarySeg

/-- Witness showing that omitting the `sin 1` factor in the linear `s` term of `Γ₃^Y` violates
`∇ u(Γ₃^X(1)) = Γ₃^Y(1)` for `u(x₁, x₂) = x₂² cos(x₁)`. -/
theorem gradDep_gamma3_omitted_sin_ne :
    gradient gradDepU (boxBoundarySeg (-1) 1 1 (3 / 2) 2 1) ≠
      WithLp.toLp 2 ![-(Real.sin 1 / 4) * 1 ^ 2 + (3 / 2 : ℝ) * 1 - 9 * Real.sin 1 / 4,
        -(Real.cos 1) * 1 + 3 * Real.cos 1] := by
  intro heq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  rw [gradient_gradDepU_boxBoundarySeg, gradDepGammaY_two] at h0
  dsimp at h0
  nlinarith [Real.sin_sq_add_cos_sq (1 : ℝ), Real.cos_one_pos]

end GradientDependent

end Papers.arxiv_2303_15459
