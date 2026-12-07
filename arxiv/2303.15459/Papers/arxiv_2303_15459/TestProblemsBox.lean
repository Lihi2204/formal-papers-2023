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

public import Papers.arxiv_2303_15459.HyperbolicMAFirstOrder

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Rectangular Domains, Boundary Parametrization, and Bilinear Initial Guess

Formalization of the planar coordinate embedding `e2`, closed and open coordinate rectangles
`boxRect` and `openBoxRect`, clockwise boundary segment parametrization `boxBoundarySeg` with
topological frontier characterization, and the bilinear uniform initial guess `m⁰` with its
explicit quadratic saddle potential and classical `IsHyperbolicMASolution` verification from
`arXiv:2303.15459`.

All statements use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_15459

open Set
open scoped Gradient

/-! ### Helper calculus and coordinate utilities -/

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

private def boxPairEquiv : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ where
  toFun x := (x 0, x 1)
  invFun p := WithLp.toLp 2 ![p.1, p.2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl
  continuous_toFun := (coordProj 0).continuous.prodMk (coordProj 1).continuous
  continuous_invFun := (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd])

private lemma boxPairEquiv_apply (x : EuclideanSpace ℝ (Fin 2)) : boxPairEquiv x = (x 0, x 1) :=
  rfl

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
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hf.congr_fderiv ?_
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

private lemma gradient_quad_of_eq {u : EuclideanSpace ℝ (Fin 2) → ℝ} (a b c d e : ℝ)
    (hu : ∀ y, u y = a * y 0 ^ 2 + b * y 1 ^ 2 + c * y 0 * y 1 + d * y 0 + e * y 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    gradient u x = WithLp.toLp 2 ![2 * a * x 0 + c * x 1 + d, 2 * b * x 1 + c * x 0 + e] := by
  have ht := ((((hasFDerivAt_term a 2 0 x).add (hasFDerivAt_term b 0 2 x)).add
    (hasFDerivAt_term c 1 1 x)).add (hasFDerivAt_term d 1 0 x)).add
    (hasFDerivAt_term e 0 1 x)
  refine gradient_of_hasFDerivAt ht (fun y ↦ by dsimp [Pi.add_apply]; rw [hu y]; ring) ?_ ?_
  · simp only [add_apply, smul_apply, smul_eq_mul, cproj_00, cproj_10, Nat.reduceSub,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; ring
  · simp only [add_apply, smul_apply, smul_eq_mul, cproj_01, cproj_11, Nat.reduceSub,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; ring

private lemma mongeAmpereDet_quad_of_eq {u : EuclideanSpace ℝ (Fin 2) → ℝ} (a b c d e : ℝ)
    (hu : ∀ y, u y = a * y 0 ^ 2 + b * y 1 ^ 2 + c * y 0 * y 1 + d * y 0 + e * y 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    PaperLib.PDE.mongeAmpereDet u x = 4 * a * b - c ^ 2 := by
  have h₀ : HasFDerivAt (fun y ↦ (2 * a) * y 0 + c * y 1 + d)
      ((2 * a) • coordProj 0 + c • coordProj 1) x :=
    ((((coordProj 0).hasFDerivAt (x := x)).const_mul (2 * a)).add
      (((coordProj 1).hasFDerivAt (x := x)).const_mul c)).add_const d
  have h₁ : HasFDerivAt (fun y ↦ c * y 0 + (2 * b) * y 1 + e)
      (c • coordProj 0 + (2 * b) • coordProj 1) x :=
    ((((coordProj 0).hasFDerivAt (x := x)).const_mul c).add
      (((coordProj 1).hasFDerivAt (x := x)).const_mul (2 * b))).add_const e
  rw [mongeAmpereDet_of_grad_fderiv (gradient_quad_of_eq a b c d e hu)
    h₀ (fun _ ↦ rfl) h₁ (fun y ↦ by dsimp; ring)]
  simp only [add_apply, smul_apply, smul_eq_mul, cproj_00, cproj_01, cproj_10, cproj_11]; ring

/-! ### Planar points, rectangular domains, boundary segments, and initial guess -/

section BoxAndInitialGuess

/-- Planar Euclidean vector `(a, b) ∈ ℝ²`. -/
def e2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]
/-- Function-level unfolding equality for `e2`. -/
theorem e2_def : e2 = fun a b : ℝ ↦ WithLp.toLp 2 ![a, b] := by ext a b; rw [e2]
/-- Pointwise evaluation of `e2`. -/
@[simp, grind =] theorem e2_apply (a b : ℝ) : e2 a b = WithLp.toLp 2 ![a, b] := by rw [e2]

/-- Closed coordinate rectangle `[a₁, b₁] × [a₂, b₂] ⊆ ℝ²`. -/
def boxRect (a₁ b₁ a₂ b₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc a₁ b₁ ∧ x 1 ∈ Set.Icc a₂ b₂}
/-- Unfolding equality for `boxRect`. -/
theorem boxRect_def (a₁ b₁ a₂ b₂ : ℝ) : boxRect a₁ b₁ a₂ b₂ =
    {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc a₁ b₁ ∧ x 1 ∈ Set.Icc a₂ b₂} := by rw [boxRect]
/-- Membership characterization for `boxRect`. -/
@[simp, grind =] theorem mem_boxRect_iff (a₁ b₁ a₂ b₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ boxRect a₁ b₁ a₂ b₂ ↔ x 0 ∈ Set.Icc a₁ b₁ ∧ x 1 ∈ Set.Icc a₂ b₂ := by rw [boxRect]; rfl

/-- Open coordinate rectangle `(a₁, b₁) × (a₂, b₂) ⊆ ℝ²`. -/
def openBoxRect (a₁ b₁ a₂ b₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Ioo a₁ b₁ ∧ x 1 ∈ Set.Ioo a₂ b₂}
/-- Unfolding equality for `openBoxRect`. -/
theorem openBoxRect_def (a₁ b₁ a₂ b₂ : ℝ) : openBoxRect a₁ b₁ a₂ b₂ =
    {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo a₁ b₁ ∧ x 1 ∈ Set.Ioo a₂ b₂} := by
  rw [openBoxRect]
/-- Membership characterization for `openBoxRect`. -/
@[simp, grind =] theorem mem_openBoxRect_iff (a₁ b₁ a₂ b₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ openBoxRect a₁ b₁ a₂ b₂ ↔ x 0 ∈ Set.Ioo a₁ b₁ ∧ x 1 ∈ Set.Ioo a₂ b₂ := by
  rw [openBoxRect]; rfl

/-- Clockwise boundary segment parametrization `Γ₁^X .. Γ₄^X` of `[a₁, b₁] × [a₂, b₂]`. -/
def boxBoundarySeg (a₁ b₁ a₂ b₂ : ℝ) (k : Fin 4) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![a₁, a₂ + s * (b₂ - a₂)], WithLp.toLp 2 ![a₁ + s * (b₁ - a₁), b₂],
    WithLp.toLp 2 ![b₁, b₂ - s * (b₂ - a₂)], WithLp.toLp 2 ![b₁ - s * (b₁ - a₁), a₂]] k
/-- Unfolding equality for `boxBoundarySeg`. -/
theorem boxBoundarySeg_def (a₁ b₁ a₂ b₂ : ℝ) : boxBoundarySeg a₁ b₁ a₂ b₂ = fun k s ↦
    ![WithLp.toLp 2 ![a₁, a₂ + s * (b₂ - a₂)], WithLp.toLp 2 ![a₁ + s * (b₁ - a₁), b₂],
      WithLp.toLp 2 ![b₁, b₂ - s * (b₂ - a₂)], WithLp.toLp 2 ![b₁ - s * (b₁ - a₁), a₂]] k := by
  ext k s; rw [boxBoundarySeg]
/-- Evaluation of the first boundary segment `Γ₁^X`. -/
@[simp, grind =] theorem boxBoundarySeg_zero (a₁ b₁ a₂ b₂ s : ℝ) :
    boxBoundarySeg a₁ b₁ a₂ b₂ 0 s = WithLp.toLp 2 ![a₁, a₂ + s * (b₂ - a₂)] := by
  rw [boxBoundarySeg]; rfl
/-- Evaluation of the second boundary segment `Γ₂^X`. -/
@[simp, grind =] theorem boxBoundarySeg_one (a₁ b₁ a₂ b₂ s : ℝ) :
    boxBoundarySeg a₁ b₁ a₂ b₂ 1 s = WithLp.toLp 2 ![a₁ + s * (b₁ - a₁), b₂] := by
  rw [boxBoundarySeg]; rfl
/-- Evaluation of the third boundary segment `Γ₃^X`. -/
@[simp, grind =] theorem boxBoundarySeg_two (a₁ b₁ a₂ b₂ s : ℝ) :
    boxBoundarySeg a₁ b₁ a₂ b₂ 2 s = WithLp.toLp 2 ![b₁, b₂ - s * (b₂ - a₂)] := by
  rw [boxBoundarySeg]; rfl
/-- Evaluation of the fourth boundary segment `Γ₄^X`. -/
@[simp, grind =] theorem boxBoundarySeg_three (a₁ b₁ a₂ b₂ s : ℝ) :
    boxBoundarySeg a₁ b₁ a₂ b₂ 3 s = WithLp.toLp 2 ![b₁ - s * (b₁ - a₁), a₂] := by
  rw [boxBoundarySeg]; rfl

private lemma openBoxRect_eq_preimage (a₁ b₁ a₂ b₂ : ℝ) :
    openBoxRect a₁ b₁ a₂ b₂ = boxPairEquiv ⁻¹' (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂) := by
  ext x; simp only [mem_openBoxRect_iff, Set.mem_preimage, Set.mem_prod, boxPairEquiv_apply]

private lemma boxRect_eq_preimage (a₁ b₁ a₂ b₂ : ℝ) :
    boxRect a₁ b₁ a₂ b₂ = boxPairEquiv ⁻¹' (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) := by
  ext x; simp only [mem_boxRect_iff, Set.mem_preimage, Set.mem_prod, boxPairEquiv_apply]

/-- The open rectangle `openBoxRect a₁ b₁ a₂ b₂` is open in `ℝ²`. -/
theorem isOpen_openBoxRect (a₁ b₁ a₂ b₂ : ℝ) : IsOpen (openBoxRect a₁ b₁ a₂ b₂) := by
  rw [openBoxRect_eq_preimage]
  exact (isOpen_Ioo.prod isOpen_Ioo).preimage boxPairEquiv.continuous

/-- The open rectangle `openBoxRect a₁ b₁ a₂ b₂` is connected in `ℝ²` when `a₁ < b₁` and
`a₂ < b₂`. -/
theorem isConnected_openBoxRect {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    IsConnected (openBoxRect a₁ b₁ a₂ b₂) := by
  rw [openBoxRect_eq_preimage, boxPairEquiv.isConnected_preimage]
  exact (isConnected_Ioo h₁).prod (isConnected_Ioo h₂)

/-- The closed rectangle `boxRect a₁ b₁ a₂ b₂` is closed in `ℝ²`. -/
theorem isClosed_boxRect (a₁ b₁ a₂ b₂ : ℝ) : IsClosed (boxRect a₁ b₁ a₂ b₂) := by
  rw [boxRect_eq_preimage]
  exact (isClosed_Icc.prod isClosed_Icc).preimage boxPairEquiv.continuous

private lemma image_affine_Icc {a b : ℝ} (hab : a ≤ b) :
    (fun s : ℝ ↦ a + s * (b - a)) '' Set.Icc 0 1 = Set.Icc a b := by
  ext y; simp only [Set.mem_image, Set.mem_Icc]; constructor
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩; exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hya, hyb⟩
    by_cases h : a = b
    · subst h; exact ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith⟩
    · have hpos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab h)
      refine ⟨(y - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr hya) hpos.le,
        (div_le_one hpos).mpr (by linarith)⟩, ?_⟩; field_simp; ring

private lemma image_affine_rev_Icc {a b : ℝ} (hab : a ≤ b) :
    (fun s : ℝ ↦ b - s * (b - a)) '' Set.Icc 0 1 = Set.Icc a b := by
  have hcomp :
      (fun s : ℝ ↦ b - s * (b - a)) = (fun s : ℝ ↦ a + s * (b - a)) ∘ (fun s ↦ 1 - s) := by
    ext s; dsimp; ring
  have himg : (fun s : ℝ ↦ 1 - s) '' Set.Icc 0 1 = Set.Icc 0 1 := by
    ext t; simp only [Set.mem_image, Set.mem_Icc]
    exact ⟨fun ⟨s, hs, hst⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ht ↦ ⟨1 - t, ⟨by linarith, by linarith⟩, by ring⟩⟩
  rw [hcomp, Set.image_comp, himg, image_affine_Icc hab]

/-- Every point of `boxBoundarySeg a₁ b₁ a₂ b₂ k s` with `s ∈ [0, 1]` lies on
`frontier (boxRect a₁ b₁ a₂ b₂)` when `a₁ ≤ b₁` and `a₂ ≤ b₂`. -/
theorem boxBoundarySeg_mem_frontier_boxRect {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    (k : Fin 4) {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    boxBoundarySeg a₁ b₁ a₂ b₂ k s ∈ frontier (boxRect a₁ b₁ a₂ b₂) := by
  rw [boxRect_eq_preimage, ← boxPairEquiv.preimage_frontier, Set.mem_preimage, frontier_prod_eq,
    closure_Icc, closure_Icc, frontier_Icc h₁, frontier_Icc h₂]
  simp only [Set.mem_union, Set.mem_prod, Set.mem_insert_iff, Set.mem_singleton_iff,
    boxPairEquiv_apply, Set.mem_Icc]
  have hs0 : 0 ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  revert k; refine fin4_rec ?_ ?_ ?_ ?_
  · right; rw [boxBoundarySeg_zero]
    exact ⟨Or.inl rfl, ⟨by dsimp; nlinarith, by dsimp; nlinarith⟩⟩
  · left; rw [boxBoundarySeg_one]
    exact ⟨⟨by dsimp; nlinarith, by dsimp; nlinarith⟩, Or.inr rfl⟩
  · right; rw [boxBoundarySeg_two]
    exact ⟨Or.inr rfl, ⟨by dsimp; nlinarith, by dsimp; nlinarith⟩⟩
  · left; rw [boxBoundarySeg_three]
    exact ⟨⟨by dsimp; nlinarith, by dsimp; nlinarith⟩, Or.inl rfl⟩

/-- The topological frontier of `boxRect a₁ b₁ a₂ b₂` (when `a₁ ≤ b₁` and `a₂ ≤ b₂`) is the
union of the four boundary segments `boxBoundarySeg a₁ b₁ a₂ b₂ k '' Set.Icc 0 1`. -/
theorem frontier_boxRect {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    frontier (boxRect a₁ b₁ a₂ b₂) =
      ⋃ k : Fin 4, boxBoundarySeg a₁ b₁ a₂ b₂ k '' Set.Icc 0 1 := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [boxRect_eq_preimage, ← boxPairEquiv.preimage_frontier, Set.mem_preimage, frontier_prod_eq,
      closure_Icc, closure_Icc, frontier_Icc h₁, frontier_Icc h₂] at hx
    simp only [Set.mem_union, Set.mem_prod, Set.mem_insert_iff, Set.mem_singleton_iff,
      boxPairEquiv_apply, Set.mem_iUnion, Set.mem_image] at hx ⊢
    rcases hx with ⟨hx0, hfx⟩ | ⟨hfx, hx1⟩
    · rcases hfx with hx1_eq | hx1_eq
      · obtain ⟨s, hs, hsx⟩ := (image_affine_rev_Icc h₁).symm ▸ hx0
        exact ⟨3, s, hs, by rw [boxBoundarySeg_three]; exact e2_ext hsx hx1_eq.symm⟩
      · obtain ⟨s, hs, hsx⟩ := (image_affine_Icc h₁).symm ▸ hx0
        exact ⟨1, s, hs, by rw [boxBoundarySeg_one]; exact e2_ext hsx hx1_eq.symm⟩
    · rcases hfx with hx0_eq | hx0_eq
      · obtain ⟨s, hs, hsx⟩ := (image_affine_Icc h₂).symm ▸ hx1
        exact ⟨0, s, hs, by rw [boxBoundarySeg_zero]; exact e2_ext hx0_eq.symm hsx⟩
      · obtain ⟨s, hs, hsx⟩ := (image_affine_rev_Icc h₂).symm ▸ hx1
        exact ⟨2, s, hs, by rw [boxBoundarySeg_two]; exact e2_ext hx0_eq.symm hsx⟩
  · refine Set.iUnion_subset fun k ↦ ?_
    rintro _ ⟨s, hs, rfl⟩
    exact boxBoundarySeg_mem_frontier_boxRect h₁ h₂ k hs

/-- When `a₁ < b₁` and `a₂ < b₂`, the open and closed rectangles share the same frontier. -/
theorem frontier_openBoxRect_eq_frontier_boxRect {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    frontier (openBoxRect a₁ b₁ a₂ b₂) = frontier (boxRect a₁ b₁ a₂ b₂) := by
  rw [openBoxRect_eq_preimage, boxRect_eq_preimage, ← boxPairEquiv.preimage_frontier,
    ← boxPairEquiv.preimage_frontier, frontier_prod_eq, frontier_prod_eq, closure_Ioo h₁.ne,
    closure_Ioo h₂.ne, closure_Icc, closure_Icc, frontier_Ioo h₁, frontier_Ioo h₂,
    frontier_Icc h₁.le, frontier_Icc h₂.le]

/-- Bilinear uniform initial guess `m⁰` interpolating `[x₁m, x₁M] × [x₂m, x₂M]` onto the
bounding box `[y₁m, y₁M] × [y₂m, y₂M]` with reversed vertical orientation. -/
def initialGuess (x₁m x₁M x₂m x₂M y₁m y₁M y₂m y₂M : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![((x 0 - x₁m) / (x₁M - x₁m)) * y₁M + ((x₁M - x 0) / (x₁M - x₁m)) * y₁m,
    ((x₂M - x 1) / (x₂M - x₂m)) * y₂M + ((x 1 - x₂m) / (x₂M - x₂m)) * y₂m]

/-- Function-level unfolding equality for `initialGuess`. -/
theorem initialGuess_def (x₁m x₁M x₂m x₂M y₁m y₁M y₂m y₂M : ℝ) :
    initialGuess x₁m x₁M x₂m x₂M y₁m y₁M y₂m y₂M = fun x ↦ WithLp.toLp 2
      ![((x 0 - x₁m) / (x₁M - x₁m)) * y₁M + ((x₁M - x 0) / (x₁M - x₁m)) * y₁m,
        ((x₂M - x 1) / (x₂M - x₂m)) * y₂M + ((x 1 - x₂m) / (x₂M - x₂m)) * y₂m] := by
  ext x; rw [initialGuess]

/-- Pointwise evaluation of `initialGuess`. -/
@[simp, grind =] theorem initialGuess_apply (x₁m x₁M x₂m x₂M y₁m y₁M y₂m y₂M : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    initialGuess x₁m x₁M x₂m x₂M y₁m y₁M y₂m y₂M x = WithLp.toLp 2
      ![((x 0 - x₁m) / (x₁M - x₁m)) * y₁M + ((x₁M - x 0) / (x₁M - x₁m)) * y₁m,
        ((x₂M - x 1) / (x₂M - x₂m)) * y₂M + ((x 1 - x₂m) / (x₂M - x₂m)) * y₂m] := by
  rw [initialGuess]

/-- Explicit quadratic potential whose gradient equals `initialGuess`. -/
def initialGuessPotential (x₁m x₁M x₂m x₂M y₁m y₁M y₂m y₂M : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ((y₁M - y₁m) / (x₁M - x₁m)) * x 0 ^ 2 -
    (1 / 2 : ℝ) * ((y₂M - y₂m) / (x₂M - x₂m)) * x 1 ^ 2 +
    ((x₁M * y₁m - x₁m * y₁M) / (x₁M - x₁m)) * x 0 +
    ((x₂M * y₂M - x₂m * y₂m) / (x₂M - x₂m)) * x 1

/-- Function-level unfolding equality for `initialGuessPotential`. -/
theorem initialGuessPotential_def (x₁m x₁M x₂m x₂M y₁m y₁M y₂m y₂M : ℝ) :
    initialGuessPotential x₁m x₁M x₂m x₂M y₁m y₁M y₂m y₂M = fun x ↦
      (1 / 2 : ℝ) * ((y₁M - y₁m) / (x₁M - x₁m)) * x 0 ^ 2 -
        (1 / 2 : ℝ) * ((y₂M - y₂m) / (x₂M - x₂m)) * x 1 ^ 2 +
        ((x₁M * y₁m - x₁m * y₁M) / (x₁M - x₁m)) * x 0 +
        ((x₂M * y₂M - x₂m * y₂m) / (x₂M - x₂m)) * x 1 := by
  ext x; rw [initialGuessPotential]

/-- Pointwise evaluation of `initialGuessPotential`. -/
@[simp, grind =] theorem initialGuessPotential_apply (x₁m x₁M x₂m x₂M y₁m y₁M y₂m y₂M : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    initialGuessPotential x₁m x₁M x₂m x₂M y₁m y₁M y₂m y₂M x =
      (1 / 2 : ℝ) * ((y₁M - y₁m) / (x₁M - x₁m)) * x 0 ^ 2 -
        (1 / 2 : ℝ) * ((y₂M - y₂m) / (x₂M - x₂m)) * x 1 ^ 2 +
        ((x₁M * y₁m - x₁m * y₁M) / (x₁M - x₁m)) * x 0 +
        ((x₂M * y₂M - x₂m * y₂m) / (x₂M - x₂m)) * x 1 := by
  rw [initialGuessPotential]

/-- Smoothness (`C^ω`) of `initialGuessPotential` on `ℝ²`. -/
theorem contDiff_initialGuessPotential (x₁m x₁M x₂m x₂M y₁m y₁M y₂m y₂M : ℝ) :
    ContDiff ℝ ⊤ (initialGuessPotential x₁m x₁M x₂m x₂M y₁m y₁M y₂m y₂M) := by
  rw [initialGuessPotential_def]
  have h0 : ContDiff ℝ ⊤ (coordProj 0) := (coordProj 0).contDiff
  have h1 : ContDiff ℝ ⊤ (coordProj 1) := (coordProj 1).contDiff
  exact (((contDiff_const.mul (h0.pow 2)).sub (contDiff_const.mul (h1.pow 2))).add
    (contDiff_const.mul h0)).add (contDiff_const.mul h1)

/-- When `x₁m ≠ x₁M` and `x₂m ≠ x₂M`, `initialGuess` is the exact gradient of
`initialGuessPotential`. -/
theorem initialGuess_eq_gradient {x₁m x₁M x₂m x₂M : ℝ} (hx₁ : x₁m ≠ x₁M) (hx₂ : x₂m ≠ x₂M)
    (y₁m y₁M y₂m y₂M : ℝ) :
    initialGuess x₁m x₁M x₂m x₂M y₁m y₁M y₂m y₂M =
      gradient (initialGuessPotential x₁m x₁M x₂m x₂M y₁m y₁M y₂m y₂M) := by
  have hdx : x₁M - x₁m ≠ 0 := sub_ne_zero.mpr hx₁.symm
  have hdy : x₂M - x₂m ≠ 0 := sub_ne_zero.mpr hx₂.symm
  ext x : 1; symm
  rw [gradient_quad_of_eq ((1 / 2 : ℝ) * ((y₁M - y₁m) / (x₁M - x₁m)))
    (-((1 / 2 : ℝ) * ((y₂M - y₂m) / (x₂M - x₂m)))) 0
    ((x₁M * y₁m - x₁m * y₁M) / (x₁M - x₁m)) ((x₂M * y₂M - x₂m * y₂m) / (x₂M - x₂m))
    (fun y ↦ by rw [initialGuessPotential_apply]; ring), initialGuess_apply]
  refine e2_ext ?_ ?_ <;> dsimp <;> field_simp <;> ring

/-- The Jacobian determinant of `initialGuess` equals `-area(Ỹ) / area(X)`. -/
theorem initialGuess_det_jacobian {x₁m x₁M x₂m x₂M : ℝ} (hx₁ : x₁m ≠ x₁M) (hx₂ : x₂m ≠ x₂M)
    (y₁m y₁M y₂m y₂M : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (jacobianMatrix2 (initialGuess x₁m x₁M x₂m x₂M y₁m y₁M y₂m y₂M) x).det =
      -((y₁M - y₁m) * (y₂M - y₂m)) / ((x₁M - x₁m) * (x₂M - x₂m)) := by
  have hdx : x₁M - x₁m ≠ 0 := sub_ne_zero.mpr hx₁.symm
  have hdy : x₂M - x₂m ≠ 0 := sub_ne_zero.mpr hx₂.symm
  have hdiff : DifferentiableAt ℝ
      (gradient (initialGuessPotential x₁m x₁M x₂m x₂M y₁m y₁M y₂m y₂M)) x :=
    (((contDiff_initialGuessPotential x₁m x₁M x₂m x₂M y₁m y₁M y₂m y₂M).of_le
      le_top).contDiffAt.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [initialGuess_eq_gradient hx₁ hx₂, det_jacobianMatrix2_gradient hdiff,
    mongeAmpereDet_quad_of_eq ((1 / 2 : ℝ) * ((y₁M - y₁m) / (x₁M - x₁m)))
      (-((1 / 2 : ℝ) * ((y₂M - y₂m) / (x₂M - x₂m)))) 0
      ((x₁M * y₁m - x₁m * y₁M) / (x₁M - x₁m)) ((x₂M * y₂M - x₂m * y₂m) / (x₂M - x₂m))
      (fun y ↦ by rw [initialGuessPotential_apply]; ring)]
  field_simp; ring

/-- When `x₁m < x₁M`, `x₂m < x₂M`, `y₁m < y₁M`, and `y₂m < y₂M`, the Jacobian determinant of
`initialGuess` is strictly negative. -/
theorem initialGuess_det_jacobian_neg {x₁m x₁M x₂m x₂M y₁m y₁M y₂m y₂M : ℝ}
    (hx₁ : x₁m < x₁M) (hx₂ : x₂m < x₂M) (hy₁ : y₁m < y₁M) (hy₂ : y₂m < y₂M)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (jacobianMatrix2 (initialGuess x₁m x₁M x₂m x₂M y₁m y₁M y₂m y₂M) x).det < 0 := by
  rw [initialGuess_det_jacobian hx₁.ne hx₂.ne]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos (sub_pos.mpr hy₁) (sub_pos.mpr hy₂)))
    (mul_pos (sub_pos.mpr hx₁) (sub_pos.mpr hx₂))

/-- Boundary transport of `initialGuess`: it maps `frontier (boxRect x₁m x₁M x₂m x₂M)` onto
`frontier (boxRect y₁m y₁M y₂m y₂M)`. -/
theorem initialGuess_boundary_transport {x₁m x₁M x₂m x₂M y₁m y₁M y₂m y₂M : ℝ}
    (hx₁ : x₁m < x₁M) (hx₂ : x₂m < x₂M) (hy₁ : y₁m ≤ y₁M) (hy₂ : y₂m ≤ y₂M) :
    initialGuess x₁m x₁M x₂m x₂M y₁m y₁M y₂m y₂M '' frontier (boxRect x₁m x₁M x₂m x₂M) =
      frontier (boxRect y₁m y₁M y₂m y₂M) := by
  rw [frontier_boxRect hx₁.le hx₂.le, frontier_boxRect hy₁ hy₂]
  have hdx : x₁M - x₁m ≠ 0 := sub_ne_zero.mpr hx₁.ne'
  have hdy : x₂M - x₂m ≠ 0 := sub_ne_zero.mpr hx₂.ne'
  have hseg : ∀ k : Fin 4, ∀ s : ℝ,
      initialGuess x₁m x₁M x₂m x₂M y₁m y₁M y₂m y₂M (boxBoundarySeg x₁m x₁M x₂m x₂M k s) =
        boxBoundarySeg y₁m y₁M y₂m y₂M (![0, 3, 2, 1] k) (1 - s) := by
    intro k s; revert k; refine fin4_rec ?_ ?_ ?_ ?_
    · rw [boxBoundarySeg_zero, initialGuess_apply]; dsimp; rw [boxBoundarySeg_zero]
      refine e2_ext ?_ ?_ <;> dsimp <;> field_simp <;> ring
    · rw [boxBoundarySeg_one, initialGuess_apply]; dsimp; rw [boxBoundarySeg_three]
      refine e2_ext ?_ ?_ <;> dsimp <;> field_simp <;> ring
    · rw [boxBoundarySeg_two, initialGuess_apply]; dsimp; rw [boxBoundarySeg_two]
      refine e2_ext ?_ ?_ <;> dsimp <;> field_simp <;> ring
    · rw [boxBoundarySeg_three, initialGuess_apply]; dsimp; rw [boxBoundarySeg_one]
      refine e2_ext ?_ ?_ <;> dsimp <;> field_simp <;> ring
  ext z; simp only [Set.mem_image, Set.mem_iUnion]; constructor
  · rintro ⟨_, ⟨k, s, hs, rfl⟩, rfl⟩
    exact ⟨![0, 3, 2, 1] k, 1 - s, ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩,
      (hseg k s).symm⟩
  · rintro ⟨k, t, ht, rfl⟩
    refine ⟨boxBoundarySeg x₁m x₁M x₂m x₂M (![0, 3, 2, 1] k) (1 - t),
      ⟨![0, 3, 2, 1] k, 1 - t, ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩, rfl⟩, ?_⟩
    rw [hseg]
    revert k; refine fin4_rec ?_ ?_ ?_ ?_ <;> simp

/-- `initialGuessPotential` is a classical solution of `IsHyperbolicMASolution` on
`openBoxRect x₁m x₁M x₂m x₂M` with target `openBoxRect y₁m y₁M y₂m y₂M` and constant right-hand
side `√(area(Ỹ) / area(X))`. -/
theorem initialGuessPotential_isHyperbolicMASolution {x₁m x₁M x₂m x₂M y₁m y₁M y₂m y₂M : ℝ}
    (hx₁ : x₁m < x₁M) (hx₂ : x₂m < x₂M) (hy₁ : y₁m < y₁M) (hy₂ : y₂m < y₂M) :
    let f₀ := Real.sqrt (((y₁M - y₁m) * (y₂M - y₂m)) / ((x₁M - x₁m) * (x₂M - x₂m)))
    IsHyperbolicMASolution (openBoxRect x₁m x₁M x₂m x₂M) (openBoxRect y₁m y₁M y₂m y₂M)
      (fun _ _ ↦ f₀) (initialGuessPotential x₁m x₁M x₂m x₂M y₁m y₁M y₂m y₂M) := by
  intro f₀
  have hpos : 0 < ((y₁M - y₁m) * (y₂M - y₂m)) / ((x₁M - x₁m) * (x₂M - x₂m)) :=
    div_pos (mul_pos (sub_pos.mpr hy₁) (sub_pos.mpr hy₂))
      (mul_pos (sub_pos.mpr hx₁) (sub_pos.mpr hx₂))
  rw [isHyperbolicMASolution_iff]
  refine ⟨isOpen_openBoxRect x₁m x₁M x₂m x₂M, isConnected_openBoxRect hx₁ hx₂,
    isOpen_openBoxRect y₁m y₁M y₂m y₂M, isConnected_openBoxRect hy₁ hy₂,
    ((contDiff_initialGuessPotential _ _ _ _ _ _ _ _).of_le le_top).contDiffOn,
    fun _ _ ↦ ((contDiff_initialGuessPotential _ _ _ _ _ _ _ _).of_le le_top).contDiffAt,
    fun _ _ ↦ (Real.sqrt_pos.mpr hpos).ne', fun x _ ↦ ?_, ?_⟩
  · have hdiff : DifferentiableAt ℝ
        (gradient (initialGuessPotential x₁m x₁M x₂m x₂M y₁m y₁M y₂m y₂M)) x :=
      (((contDiff_initialGuessPotential x₁m x₁M x₂m x₂M y₁m y₁M y₂m y₂M).of_le
        le_top).contDiffAt.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
    rw [← det_jacobianMatrix2_gradient hdiff, ← initialGuess_eq_gradient hx₁.ne hx₂.ne,
      initialGuess_det_jacobian hx₁.ne hx₂.ne, Real.sq_sqrt hpos.le]; ring
  · rw [frontier_openBoxRect_eq_frontier_boxRect hx₁ hx₂,
      frontier_openBoxRect_eq_frontier_boxRect hy₁ hy₂,
      ← initialGuess_eq_gradient hx₁.ne hx₂.ne]
    exact initialGuess_boundary_transport hx₁ hx₂ hy₁.le hy₂.le

/-- On centered boxes with matching scaling factor `f`, `initialGuessPotential` reduces to
`(1/2) (x₁² - x₂²) f`. -/
theorem initialGuessPotential_centered {a₁ a₂ : ℝ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (f : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    initialGuessPotential (-a₁) a₁ (-a₂) a₂ (-f * a₁) (f * a₁) (-f * a₂) (f * a₂) x =
      (1 / 2 : ℝ) * (x 0 ^ 2 - x 1 ^ 2) * f := by
  rw [initialGuessPotential_apply]
  have h1 : a₁ - -a₁ ≠ 0 := by rw [sub_neg_eq_add, ← two_mul]; exact mul_ne_zero two_ne_zero ha₁
  have h2 : a₂ - -a₂ ≠ 0 := by rw [sub_neg_eq_add, ← two_mul]; exact mul_ne_zero two_ne_zero ha₂
  field_simp; ring

/-- All four centered quadratic initial guesses `± (x₁² - x₂²) f / 2` and `± x₁ x₂ f` satisfy
`det D²u(x) + f² = 0` everywhere on `ℝ²`. -/
theorem mongeAmpereDet_four_initial_guesses (f : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    PaperLib.PDE.mongeAmpereDet
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (y 0 ^ 2 - y 1 ^ 2) * f) x +
        f ^ 2 = 0 ∧
      PaperLib.PDE.mongeAmpereDet
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (y 1 ^ 2 - y 0 ^ 2) * f) x +
        f ^ 2 = 0 ∧
      PaperLib.PDE.mongeAmpereDet
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 * y 1 * f) x + f ^ 2 = 0 ∧
      PaperLib.PDE.mongeAmpereDet
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(y 0 * y 1 * f)) x + f ^ 2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mongeAmpereDet_quad_of_eq (f / 2) (-(f / 2)) 0 0 0 (fun y ↦ by ring) x]; ring
  · rw [mongeAmpereDet_quad_of_eq (-(f / 2)) (f / 2) 0 0 0 (fun y ↦ by ring) x]; ring
  · rw [mongeAmpereDet_quad_of_eq 0 0 f 0 0 (fun y ↦ by ring) x]; ring
  · rw [mongeAmpereDet_quad_of_eq 0 0 (-f) 0 0 (fun y ↦ by ring) x]; ring

end BoxAndInitialGuess

end Papers.arxiv_2303_15459
