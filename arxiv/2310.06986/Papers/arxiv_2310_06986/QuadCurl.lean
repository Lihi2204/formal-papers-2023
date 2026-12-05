module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Haubold, Sven Beuchler, Joachim
   Schöberl, "High Order Biorthogonal Functions in \({H}\)(curl)", arXiv:2310.06986,
   https://arxiv.org/abs/2310.06986, DOI: https://doi.org/10.1137/23m1606794. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2310_06986.DuffyCalculus
public import Papers.arxiv_2310_06986.PetrovGalerkin

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.Polynomial

/-!
# Quadrilateral `H(curl)` Biorthogonal Dual Functions

Formalizes Section 4.1 (`main.tex:309-417`) and Section 5 (`sec:Con`, `main.tex:924-939`) of
`arXiv:2310.06986` under standard Lean axioms, including counterexamples to `main.tex:404-406`.
-/

public section

namespace Papers.arxiv_2310_06986

open Polynomial MeasureTheory

/-! ### 1. Primal Quadrilateral `H(curl)` Basis (`Dual:QuadCurlBasis`) -/

/-- Type-I primal quadrilateral `H(curl)` face basis function `v_{ij}^{□,I}`. -/
noncomputable def quadCurlBasisI (i j : ℕ) : Vec2 → Vec2 := fun p ↦
  vec2 ((legendrePoly (i - 1)).eval (p 0) * (integratedLegendrePoly j).eval (p 1))
    ((integratedLegendrePoly i).eval (p 0) * (legendrePoly (j - 1)).eval (p 1))
/-- Type-II primal quadrilateral `H(curl)` face basis function `v_{ij}^{□,II}`. -/
noncomputable def quadCurlBasisII (i j : ℕ) : Vec2 → Vec2 := fun p ↦
  vec2 ((legendrePoly (i - 1)).eval (p 0) * (integratedLegendrePoly j).eval (p 1))
    (-(integratedLegendrePoly i).eval (p 0) * (legendrePoly (j - 1)).eval (p 1))
/-- First type-III primal quadrilateral `H(curl)` face basis function `v_i^{□,III}`. -/
noncomputable def quadCurlBasisIII1 (i : ℕ) : Vec2 → Vec2 := fun p ↦
  vec2 ((integratedLegendrePoly i).eval (p 1)) 0
/-- Second type-III primal quadrilateral `H(curl)` face basis function `v_{i+p}^{□,III}`. -/
noncomputable def quadCurlBasisIII2 (i : ℕ) : Vec2 → Vec2 := fun p ↦
  vec2 0 (-(integratedLegendrePoly i).eval (p 0))

/-- Explicit formula for `quadCurlBasisI`. -/
theorem quadCurlBasisI_def (i j : ℕ) : quadCurlBasisI i j = fun p : Vec2 ↦
    vec2 ((legendrePoly (i - 1)).eval (p 0) * (integratedLegendrePoly j).eval (p 1))
      ((integratedLegendrePoly i).eval (p 0) * (legendrePoly (j - 1)).eval (p 1)) := by rfl
/-- Explicit formula for `quadCurlBasisII`. -/
theorem quadCurlBasisII_def (i j : ℕ) : quadCurlBasisII i j = fun p : Vec2 ↦
    vec2 ((legendrePoly (i - 1)).eval (p 0) * (integratedLegendrePoly j).eval (p 1))
      (-(integratedLegendrePoly i).eval (p 0) * (legendrePoly (j - 1)).eval (p 1)) := by rfl
/-- Explicit formula for `quadCurlBasisIII1`. -/
theorem quadCurlBasisIII1_def (i : ℕ) :
    quadCurlBasisIII1 i = fun p : Vec2 ↦ vec2 ((integratedLegendrePoly i).eval (p 1)) 0 := by rfl
/-- Explicit formula for `quadCurlBasisIII2`. -/
theorem quadCurlBasisIII2_def (i : ℕ) :
    quadCurlBasisIII2 i = fun p : Vec2 ↦ vec2 0 (-(integratedLegendrePoly i).eval (p 0)) := by rfl

private lemma cont0 (P : ℝ[X]) : Continuous (fun p : Vec2 ↦ P.eval (p 0)) :=
  P.continuous.comp (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)
private lemma cont1 (P : ℝ[X]) : Continuous (fun p : Vec2 ↦ P.eval (p 1)) :=
  P.continuous.comp (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1)

private lemma hasGradientAt_vec2_fst (P : ℝ[X]) (p : Vec2) :
    HasGradientAt (fun q : Vec2 ↦ P.eval (q 0)) (vec2 (P.derivative.eval (p 0)) 0) p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h0 : HasFDerivAt (fun q : Vec2 ↦ q 0) (InnerProductSpace.toDual ℝ Vec2 (vec2 1 0)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.congr_fderiv (by
      ext h; change h 0 = inner ℝ (vec2 1 0) h; rw [PiLp.inner_apply, Fin.sum_univ_two]; simp)
  refine ((P.hasDerivAt (p 0)).comp_hasFDerivAt p h0).congr_fderiv ?_
  ext h; simp only [smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  rw [← vec2_eta h, inner_vec2, inner_vec2]; ring

/-- Classical `HasGradientAt` identity for `\hat{L}_i(x) \hat{L}_j(y)` (`main.tex:313`). -/
theorem hasGradientAt_quadCurlBasisI {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (p : Vec2) :
    HasGradientAt (fun q : Vec2 ↦
      (integratedLegendrePoly i).eval (q 0) * (integratedLegendrePoly j).eval (q 1))
      (quadCurlBasisI i j p) p := by
  have hm := hasGradientAt_mul (hasGradientAt_vec2_fst (integratedLegendrePoly i) p)
    (hasGradientAt_vec2_snd (integratedLegendrePoly j) p)
  rw [derivative_integratedLegendrePoly hi, derivative_integratedLegendrePoly hj] at hm
  convert hm using 1; refine ext_vec2 ?_ ?_ <;> simp [quadCurlBasisI, mul_comm]

/-- Exact gradient `\nabla(\hat{L}_i(x)\hat{L}_j(y)) = v_{ij}^{□,I}` (`main.tex:313`). -/
theorem gradient_quadCurlBasisI {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (p : Vec2) :
    gradient (fun q : Vec2 ↦
      (integratedLegendrePoly i).eval (q 0) * (integratedLegendrePoly j).eval (q 1)) p =
      quadCurlBasisI i j p := (hasGradientAt_quadCurlBasisI hi hj p).gradient

private lemma eval_intLeg_edge_zero {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : t = -1 ∨ t = 1) :
    (integratedLegendrePoly n).eval t = 0 := by
  rcases ht with rfl | rfl
  exacts [eval_neg_one_integratedLegendrePoly (by omega), eval_one_integratedLegendrePoly hn]

/-- Tangential `x`-trace of all four primal families vanishes on `y = ±1` for `2 ≤ i, j`. -/
theorem quadCurlBasis_horizontal_trace {i j : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) {p : Vec2}
    (hp : p 1 = -1 ∨ p 1 = 1) : quadCurlBasisI i j p 0 = 0 ∧ quadCurlBasisII i j p 0 = 0 ∧
      quadCurlBasisIII1 i p 0 = 0 ∧ quadCurlBasisIII2 i p 0 = 0 := by
  simp [quadCurlBasisI, quadCurlBasisII, quadCurlBasisIII1, quadCurlBasisIII2,
    eval_intLeg_edge_zero hi hp, eval_intLeg_edge_zero hj hp]

/-- Tangential `y`-trace of all four primal families vanishes on `x = ±1` for `2 ≤ i`. -/
theorem quadCurlBasis_vertical_trace {i : ℕ} (hi : 2 ≤ i) (j : ℕ) {p : Vec2}
    (hp : p 0 = -1 ∨ p 0 = 1) : quadCurlBasisI i j p 1 = 0 ∧ quadCurlBasisII i j p 1 = 0 ∧
      quadCurlBasisIII1 i p 1 = 0 ∧ quadCurlBasisIII2 i p 1 = 0 := by
  simp [quadCurlBasisI, quadCurlBasisII, quadCurlBasisIII1, quadCurlBasisIII2,
    eval_intLeg_edge_zero hi hp]

/-! ### 2. Auxiliary Interior Functions (`eq:HcurlI`, `eq:HcurlII`) -/

/-- Auxiliary type-I quadrilateral function `\tilde{v}_{ij}^{□,I}` (`eq:HcurlI`). -/
noncomputable def quadCurlAuxI (i j : ℕ) : Vec2 → Vec2 := fun p ↦
  vec2 ((legendrePoly (i - 1)).eval (p 0) * (integratedLegendrePoly j).eval (p 1)) 0
/-- Auxiliary type-II quadrilateral function `\tilde{v}_{ij}^{□,II}` (`eq:HcurlII`). -/
noncomputable def quadCurlAuxII (i j : ℕ) : Vec2 → Vec2 := fun p ↦
  vec2 0 ((integratedLegendrePoly i).eval (p 0) * (legendrePoly (j - 1)).eval (p 1))

/-- Explicit formula for `quadCurlAuxI`. -/
theorem quadCurlAuxI_def (i j : ℕ) : quadCurlAuxI i j = fun p : Vec2 ↦
    vec2 ((legendrePoly (i - 1)).eval (p 0) * (integratedLegendrePoly j).eval (p 1)) 0 := by rfl
/-- Explicit formula for `quadCurlAuxII`. -/
theorem quadCurlAuxII_def (i j : ℕ) : quadCurlAuxII i j = fun p : Vec2 ↦
    vec2 0 ((integratedLegendrePoly i).eval (p 0) * (legendrePoly (j - 1)).eval (p 1)) := by rfl

private lemma contAuxI (i j : ℕ) : Continuous (quadCurlAuxI i j) :=
  Continuous.vec2 ((cont0 _).mul (cont1 _)) continuous_const
private lemma contAuxII (i j : ℕ) : Continuous (quadCurlAuxII i j) :=
  Continuous.vec2 continuous_const ((cont0 _).mul (cont1 _))

/-- Gradient factorization `\tilde{v}_{ij}^{□,I}(x, y) = \hat{L}_j(y) \nabla(\hat{L}_i(x))`. -/
theorem quadCurlAuxI_eq_smul_gradient {i : ℕ} (hi : 1 ≤ i) (j : ℕ) (p : Vec2) :
    quadCurlAuxI i j p = (integratedLegendrePoly j).eval (p 1) •
      gradient (fun q : Vec2 ↦ (integratedLegendrePoly i).eval (q 0)) p := by
  rw [(hasGradientAt_vec2_fst (integratedLegendrePoly i) p).gradient,
    derivative_integratedLegendrePoly hi]
  refine ext_vec2 ?_ ?_ <;> simp [quadCurlAuxI, mul_comm]

/-- Gradient factorization `\tilde{v}_{ij}^{□,II}(x, y) = \hat{L}_i(x) \nabla(\hat{L}_j(y))`. -/
theorem quadCurlAuxII_eq_smul_gradient (i : ℕ) {j : ℕ} (hj : 1 ≤ j) (p : Vec2) :
    quadCurlAuxII i j p = (integratedLegendrePoly i).eval (p 0) •
      gradient (fun q : Vec2 ↦ (integratedLegendrePoly j).eval (q 1)) p := by
  rw [gradient_vec2_snd, derivative_integratedLegendrePoly hj]
  refine ext_vec2 ?_ ?_ <;> simp [quadCurlAuxII]

/-- Linear decomposition `v_{ij}^{□,I} = \tilde{v}_{ij}^{□,I} + \tilde{v}_{ij}^{□,II}`. -/
theorem quadCurlBasisI_eq_aux_add (i j : ℕ) :
    quadCurlBasisI i j = quadCurlAuxI i j + quadCurlAuxII i j := by
  ext p k; fin_cases k <;> simp [quadCurlBasisI, quadCurlAuxI, quadCurlAuxII]
/-- Linear decomposition `v_{ij}^{□,II} = \tilde{v}_{ij}^{□,I} - \tilde{v}_{ij}^{□,II}`. -/
theorem quadCurlBasisII_eq_aux_sub (i j : ℕ) :
    quadCurlBasisII i j = quadCurlAuxI i j - quadCurlAuxII i j := by
  ext p k; fin_cases k <;> simp [quadCurlBasisII, quadCurlAuxI, quadCurlAuxII]
/-- Identification `v_j^{□,III} = \tilde{v}_{1, j}^{□,I}` (`main.tex:325`). -/
theorem quadCurlBasisIII1_eq_auxI (j : ℕ) : quadCurlBasisIII1 j = quadCurlAuxI 1 j := by
  ext p k; fin_cases k <;> simp [quadCurlBasisIII1, quadCurlAuxI]
/-- Identification `v_{i+p}^{□,III} = -\tilde{v}_{i, 1}^{□,II}` (`main.tex:325`). -/
theorem quadCurlBasisIII2_eq_neg_auxII (i : ℕ) : quadCurlBasisIII2 i = -quadCurlAuxII i 1 := by
  ext p k; fin_cases k <;> simp [quadCurlBasisIII2, quadCurlAuxII]

/-! ### 3. Auxiliary Duals (`eq:BiQuadCurl`) and Corollary 4.2 (`Dual:QuadCurl`) -/

/-- Auxiliary type-I dual function `\tilde{b}_{kl}^{□,I}` (`eq:BiQuadCurl`). -/
noncomputable def quadCurlAuxDualI (k l : ℕ) : Vec2 → Vec2 := fun p ↦
  vec2 ((legendrePoly (k - 1)).eval (p 0) * (Polynomial.jacobiPoly ℝ 1 1 (l - 2)).eval (p 1)) 0
/-- Auxiliary type-II dual function `\tilde{b}_{kl}^{□,II}` (`eq:BiQuadCurl`). -/
noncomputable def quadCurlAuxDualII (k l : ℕ) : Vec2 → Vec2 := fun p ↦
  vec2 0 ((Polynomial.jacobiPoly ℝ 1 1 (k - 2)).eval (p 0) * (legendrePoly (l - 1)).eval (p 1))

/-- Explicit formula for `quadCurlAuxDualI`. -/
theorem quadCurlAuxDualI_def (k l : ℕ) : quadCurlAuxDualI k l = fun p : Vec2 ↦
    vec2 ((legendrePoly (k - 1)).eval (p 0) * (Polynomial.jacobiPoly ℝ 1 1 (l - 2)).eval (p 1))
      0 := by rfl
/-- Explicit formula for `quadCurlAuxDualII`. -/
theorem quadCurlAuxDualII_def (k l : ℕ) : quadCurlAuxDualII k l = fun p : Vec2 ↦
    vec2 0 ((Polynomial.jacobiPoly ℝ 1 1 (k - 2)).eval (p 0) *
      (legendrePoly (l - 1)).eval (p 1)) := by rfl

private lemma contAuxDualI (k l : ℕ) : Continuous (quadCurlAuxDualI k l) :=
  Continuous.vec2 ((cont0 _).mul (cont1 _)) continuous_const
private lemma contAuxDualII (k l : ℕ) : Continuous (quadCurlAuxDualII k l) :=
  Continuous.vec2 continuous_const ((cont0 _).mul (cont1 _))

/-- Normalization coefficient `\alpha_{ij} = \frac{1}{8} i (2i - 1) (2j - 1)` (`Dual:CoefQuad`). -/
noncomputable def quadCurlAlpha (i j : ℕ) : ℝ :=
  (1 / 8 : ℝ) * (i : ℝ) * (2 * (i : ℝ) - 1) * (2 * (j : ℝ) - 1)
/-- Explicit formula for `quadCurlAlpha`. -/
theorem quadCurlAlpha_def (i j : ℕ) :
    quadCurlAlpha i j = (1 / 8 : ℝ) * (i : ℝ) * (2 * (i : ℝ) - 1) * (2 * (j : ℝ) - 1) := by rfl
/-- Non-vanishing of `quadCurlAlpha i j` for `1 ≤ i` and `1 ≤ j`. -/
theorem quadCurlAlpha_ne_zero {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) : quadCurlAlpha i j ≠ 0 := by
  have : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have : (1 : ℝ) ≤ j := by exact_mod_cast hj
  exact (mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) (by linarith)).ne'

/-- Equality of `l2InnerVec` over `openRefQuad` and `refQuad`. -/
theorem l2InnerVec_openRefQuad_eq_refQuad (u v : Vec2 → Vec2) :
    l2InnerVec openRefQuad u v = l2InnerVec refQuad u v := by
  rw [l2InnerVec_def, l2InnerVec_def, setIntegral_congr_set openRefQuad_ae_eq_refQuad]

private lemma integral_legendrePoly_pred_mul {i k : ℕ} (hi : 1 ≤ i) (hk : 1 ≤ k) :
    ∫ x in (-1 : ℝ)..1, (legendrePoly (i - 1)).eval x * (legendrePoly (k - 1)).eval x =
      if i = k then 2 / (2 * (k : ℝ) - 1) else 0 := by
  rw [integral_legendrePoly_mul]; split_ifs <;> try omega
  · rw [Nat.cast_sub hk, Nat.cast_one]; ring
  · rfl

private lemma l2InnerVec_vec2_fst_refQuad (f₁ f₂ g₁ g₂ : ℝ[X]) :
    l2InnerVec refQuad (fun p : Vec2 ↦ vec2 (f₁.eval (p 0) * g₁.eval (p 1)) 0)
      (fun p : Vec2 ↦ vec2 (f₂.eval (p 0) * g₂.eval (p 1)) 0) =
      (∫ x in (-1 : ℝ)..1, f₁.eval x * f₂.eval x) *
        (∫ y in (-1 : ℝ)..1, g₁.eval y * g₂.eval y) := by
  rw [l2InnerVec_def]
  convert integral_refQuad_mul (fun x ↦ f₁.eval x * f₂.eval x) (fun y ↦ g₁.eval y * g₂.eval y)
    (f₁.continuous.mul f₂.continuous).continuousOn (g₁.continuous.mul g₂.continuous).continuousOn
    using 2
  ext p; rw [inner_vec2]; ring

private lemma l2InnerVec_vec2_snd_refQuad (f₁ f₂ g₁ g₂ : ℝ[X]) :
    l2InnerVec refQuad (fun p : Vec2 ↦ vec2 0 (f₁.eval (p 0) * g₁.eval (p 1)))
      (fun p : Vec2 ↦ vec2 0 (f₂.eval (p 0) * g₂.eval (p 1))) =
      (∫ x in (-1 : ℝ)..1, f₁.eval x * f₂.eval x) *
        (∫ y in (-1 : ℝ)..1, g₁.eval y * g₂.eval y) := by
  rw [l2InnerVec_def]
  convert integral_refQuad_mul (fun x ↦ f₁.eval x * f₂.eval x) (fun y ↦ g₁.eval y * g₂.eval y)
    (f₁.continuous.mul f₂.continuous).continuousOn (g₁.continuous.mul g₂.continuous).continuousOn
    using 2
  ext p; rw [inner_vec2]; ring

private lemma quadCurlAlpha_cancel {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) :
    (2 / (2 * (a : ℝ) - 1)) * (-4 / ((b : ℝ) * (2 * (b : ℝ) - 1))) = -(quadCurlAlpha b a)⁻¹ := by
  have : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have : (2 : ℝ) ≤ b := by exact_mod_cast hb
  rw [quadCurlAlpha_def]
  field_simp [show (b : ℝ) ≠ 0 by linarith, show 2 * (a : ℝ) - 1 ≠ 0 by linarith,
    show 2 * (b : ℝ) - 1 ≠ 0 by linarith]; ring

/-- Diagonal pairing `\langle \tilde{v}_{ij}^{□,I}, \tilde{b}_{kl}^{□,I} \rangle`. -/
theorem l2InnerVec_quadCurlAuxI_auxDualI {i j k l : ℕ} (hi : 1 ≤ i) (hj : 2 ≤ j) (hk : 1 ≤ k)
    (hl : 2 ≤ l) : l2InnerVec refQuad (quadCurlAuxI i j) (quadCurlAuxDualI k l) =
      -(quadCurlAlpha l k)⁻¹ * kroneckerDelta i k * kroneckerDelta j l := by
  rw [quadCurlAuxI_def, quadCurlAuxDualI_def, l2InnerVec_vec2_fst_refQuad,
    integral_legendrePoly_pred_mul hi hk,
    integral_integratedLegendrePoly_mul_jacobi_one_one hj hl]
  simp only [kroneckerDelta_eq_ite]; split_ifs
  · rw [quadCurlAlpha_cancel hk hl]; ring
  all_goals ring

/-- Diagonal pairing `\langle \tilde{v}_{ij}^{□,II}, \tilde{b}_{kl}^{□,II} \rangle`. -/
theorem l2InnerVec_quadCurlAuxII_auxDualII {i j k l : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j) (hk : 2 ≤ k)
    (hl : 1 ≤ l) : l2InnerVec refQuad (quadCurlAuxII i j) (quadCurlAuxDualII k l) =
      -(quadCurlAlpha k l)⁻¹ * kroneckerDelta i k * kroneckerDelta j l := by
  rw [quadCurlAuxII_def, quadCurlAuxDualII_def, l2InnerVec_vec2_snd_refQuad,
    integral_integratedLegendrePoly_mul_jacobi_one_one hi hk,
    integral_legendrePoly_pred_mul hj hl]
  simp only [kroneckerDelta_eq_ite]; split_ifs
  · rw [mul_comm, quadCurlAlpha_cancel hl hk]; ring
  all_goals ring

/-- Orthogonality of `\tilde{v}_{ij}^{□,I}` and `\tilde{b}_{kl}^{□,II}` on `refQuad`. -/
theorem l2InnerVec_quadCurlAuxI_auxDualII (i j k l : ℕ) :
    l2InnerVec refQuad (quadCurlAuxI i j) (quadCurlAuxDualII k l) = 0 := by
  rw [l2InnerVec_def]; simp [quadCurlAuxI, quadCurlAuxDualII]

/-- Orthogonality of `\tilde{v}_{ij}^{□,II}` and `\tilde{b}_{kl}^{□,I}` on `refQuad`. -/
theorem l2InnerVec_quadCurlAuxII_auxDualI (i j k l : ℕ) :
    l2InnerVec refQuad (quadCurlAuxII i j) (quadCurlAuxDualI k l) = 0 := by
  rw [l2InnerVec_def]; simp [quadCurlAuxII, quadCurlAuxDualI]

/-- `Fin 2`-tagged auxiliary primal quadrilateral function `\tilde{v}_{ij}^{□,\omega}`. -/
noncomputable def quadCurlAux (ω : Fin 2) (i j : ℕ) : Vec2 → Vec2 :=
  match ω with | 0 => quadCurlAuxI i j | 1 => quadCurlAuxII i j
/-- `Fin 2`-tagged auxiliary dual quadrilateral function `\tilde{b}_{kl}^{□,\omega}`. -/
noncomputable def quadCurlAuxDual (ω : Fin 2) (k l : ℕ) : Vec2 → Vec2 :=
  match ω with | 0 => quadCurlAuxDualI k l | 1 => quadCurlAuxDualII k l

/-- Unified Corollary 4.2 (`Dual:QuadCurl`) over `refQuad`. -/
theorem l2InnerVec_quadCurlAux_auxDual (ω₁ ω₂ : Fin 2) {i j k l : ℕ}
    (h₁ : if ω₁ = 0 then 1 ≤ i ∧ 2 ≤ j else 2 ≤ i ∧ 1 ≤ j)
    (h₂ : if ω₂ = 0 then 1 ≤ k ∧ 2 ≤ l else 2 ≤ k ∧ 1 ≤ l) :
    l2InnerVec refQuad (quadCurlAux ω₁ i j) (quadCurlAuxDual ω₂ k l) =
      (if ω₁ = 0 then -(quadCurlAlpha l k)⁻¹ else -(quadCurlAlpha k l)⁻¹) *
        kroneckerDelta i k * kroneckerDelta j l * kroneckerDelta ω₁ ω₂ := by
  fin_cases ω₁ <;> fin_cases ω₂ <;> simp [quadCurlAux, quadCurlAuxDual, kroneckerDelta_of_ne,
    l2InnerVec_quadCurlAuxI_auxDualII, l2InnerVec_quadCurlAuxII_auxDualI] at h₁ h₂ ⊢
  · simpa [neg_mul] using l2InnerVec_quadCurlAuxI_auxDualI h₁.1 h₁.2 h₂.1 h₂.2
  · simpa [neg_mul] using l2InnerVec_quadCurlAuxII_auxDualII h₁.1 h₁.2 h₂.1 h₂.2

/-- Unified Corollary 4.2 (`Dual:QuadCurl`) over `openRefQuad`. -/
theorem l2InnerVec_openRefQuad_quadCurlAux_auxDual (ω₁ ω₂ : Fin 2) {i j k l : ℕ}
    (h₁ : if ω₁ = 0 then 1 ≤ i ∧ 2 ≤ j else 2 ≤ i ∧ 1 ≤ j)
    (h₂ : if ω₂ = 0 then 1 ≤ k ∧ 2 ≤ l else 2 ≤ k ∧ 1 ≤ l) :
    l2InnerVec openRefQuad (quadCurlAux ω₁ i j) (quadCurlAuxDual ω₂ k l) =
      (if ω₁ = 0 then -(quadCurlAlpha l k)⁻¹ else -(quadCurlAlpha k l)⁻¹) *
        kroneckerDelta i k * kroneckerDelta j l * kroneckerDelta ω₁ ω₂ := by
  rw [l2InnerVec_openRefQuad_eq_refQuad]; exact l2InnerVec_quadCurlAux_auxDual ω₁ ω₂ h₁ h₂

/-! ### 4. Repaired Normalized Duals (`Dual:CoefQuad`), Biorthogonality, and Counterexamples -/

/-- Repaired normalized type-I quadrilateral dual function `b_{kl}^{□,I}`. -/
noncomputable def quadCurlDualI (k l : ℕ) : Vec2 → Vec2 := (-1 / 2 : ℝ) •
  (quadCurlAlpha l k • quadCurlAuxDualI k l + quadCurlAlpha k l • quadCurlAuxDualII k l)
/-- Repaired normalized type-II quadrilateral dual function `b_{kl}^{□,II}`. -/
noncomputable def quadCurlDualII (k l : ℕ) : Vec2 → Vec2 := (-1 / 2 : ℝ) •
  (quadCurlAlpha l k • quadCurlAuxDualI k l - quadCurlAlpha k l • quadCurlAuxDualII k l)
/-- Repaired normalized first type-III quadrilateral dual function `b_k^{□,III}`. -/
noncomputable def quadCurlDualIII1 (k : ℕ) : Vec2 → Vec2 :=
  (-quadCurlAlpha k 1) • quadCurlAuxDualI 1 k
/-- Repaired normalized second type-III quadrilateral dual function `b_{k+p}^{□,III}`. -/
noncomputable def quadCurlDualIII2 (k : ℕ) : Vec2 → Vec2 :=
  quadCurlAlpha k 1 • quadCurlAuxDualII k 1

/-- Explicit definition of `quadCurlDualI`. -/
theorem quadCurlDualI_def (k l : ℕ) : quadCurlDualI k l = (-1 / 2 : ℝ) •
    (quadCurlAlpha l k • quadCurlAuxDualI k l + quadCurlAlpha k l • quadCurlAuxDualII k l) := by
  rfl
/-- Explicit definition of `quadCurlDualII`. -/
theorem quadCurlDualII_def (k l : ℕ) : quadCurlDualII k l = (-1 / 2 : ℝ) •
    (quadCurlAlpha l k • quadCurlAuxDualI k l - quadCurlAlpha k l • quadCurlAuxDualII k l) := by
  rfl
/-- Explicit definition of `quadCurlDualIII1`. -/
theorem quadCurlDualIII1_def (k : ℕ) :
    quadCurlDualIII1 k = (-quadCurlAlpha k 1) • quadCurlAuxDualI 1 k := by rfl
/-- Explicit definition of `quadCurlDualIII2`. -/
theorem quadCurlDualIII2_def (k : ℕ) :
    quadCurlDualIII2 k = quadCurlAlpha k 1 • quadCurlAuxDualII k 1 := by rfl

/-- Unscaled diagonal pairing of `v_j^{□,III}` against `\tilde{b}_{1, k}^{□,I}`. -/
theorem l2InnerVec_quadCurlBasisIII1_auxDualI {j k : ℕ} (hj : 2 ≤ j) (hk : 2 ≤ k) :
    l2InnerVec refQuad (quadCurlBasisIII1 j) (quadCurlAuxDualI 1 k) =
      -(quadCurlAlpha k 1)⁻¹ * kroneckerDelta j k := by
  rw [quadCurlBasisIII1_eq_auxI, l2InnerVec_quadCurlAuxI_auxDualI le_rfl hj le_rfl hk,
    kroneckerDelta_self, mul_one]

/-- Unscaled diagonal pairing of `v_{i+p}^{□,III}` against `\tilde{b}_{k, 1}^{□,II}`. -/
theorem l2InnerVec_quadCurlBasisIII2_auxDualII {i k : ℕ} (hi : 2 ≤ i) (hk : 2 ≤ k) :
    l2InnerVec refQuad (quadCurlBasisIII2 i) (quadCurlAuxDualII k 1) =
      (quadCurlAlpha k 1)⁻¹ * kroneckerDelta i k := by
  rw [quadCurlBasisIII2_eq_neg_auxII, ← neg_one_smul ℝ (quadCurlAuxII i 1), l2InnerVec_smul_left,
    l2InnerVec_quadCurlAuxII_auxDualII hi le_rfl hk le_rfl, kroneckerDelta_self, mul_one]; ring

private def toContQuad (f : Vec2 → Vec2) (hf : Continuous f) : contOnSubmodule refQuad Vec2 :=
  ⟨f, mem_contOnSubmodule_iff.mpr hf.continuousOn⟩

private lemma l2InnerVec_quadCurl_I_II_apply {i j k l : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j)
    (hk : 2 ≤ k) (hl : 2 ≤ l) (t r : Fin 2) :
    l2InnerVec refQuad (if t = 0 then quadCurlBasisI i j else quadCurlBasisII i j)
      (if r = 0 then quadCurlDualI k l else quadCurlDualII k l) =
      kroneckerDelta i k * kroneckerDelta j l * kroneckerDelta r t := by
  let B := l2BilinVec (F := Vec2) isCompact_refQuad
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]
  let C : Matrix (Fin 2) (Fin 2) ℝ := !![-1 / 2, -1 / 2; -1 / 2, 1 / 2]
  let φ (q : {p : ℕ × ℕ // 2 ≤ p.1 ∧ 2 ≤ p.2}) : Fin 2 → contOnSubmodule refQuad Vec2
    | 0 => toContQuad _ (contAuxI q.1.1 q.1.2) | 1 => toContQuad _ (contAuxII q.1.1 q.1.2)
  let ψ (q : {p : ℕ × ℕ // 2 ≤ p.1 ∧ 2 ≤ p.2}) : Fin 2 → contOnSubmodule refQuad Vec2
    | 0 => quadCurlAlpha q.1.2 q.1.1 • toContQuad _ (contAuxDualI q.1.1 q.1.2)
    | 1 => quadCurlAlpha q.1.1 q.1.2 • toContQuad _ (contAuxDualII q.1.1 q.1.2)
  have hbio : ∀ p q : {p : ℕ × ℕ // 2 ≤ p.1 ∧ 2 ≤ p.2}, ∀ s u : Fin 2,
      B (φ p s) (ψ q u) = (-1 : ℝ) * kroneckerDelta p q * kroneckerDelta s u := by
    intro ⟨⟨p₁, p₂⟩, hp₁, hp₂⟩ ⟨⟨q₁, q₂⟩, hq₁, hq₂⟩ s u
    fin_cases s <;> fin_cases u
    · simp only [Fin.zero_eta, Fin.isValue, B, φ, ψ, toContQuad, l2BilinVec_apply,
        Submodule.coe_smul, l2InnerVec_smul_right, kroneckerDelta_self, mul_one]
      rw [l2InnerVec_quadCurlAuxI_auxDualI (by omega) hp₂ (by omega) hq₂]
      rcases eq_or_ne p₁ q₁ with rfl | _ <;> rcases eq_or_ne p₂ q₂ with rfl | _ <;>
        simp [kroneckerDelta_eq_ite, quadCurlAlpha_ne_zero (by omega : 1 ≤ p₂)
          (by omega : 1 ≤ p₁), *]
    · simp [B, φ, ψ, toContQuad, l2InnerVec_smul_right, kroneckerDelta_of_ne,
        l2InnerVec_quadCurlAuxI_auxDualII]
    · simp [B, φ, ψ, toContQuad, l2InnerVec_smul_right, kroneckerDelta_of_ne,
        l2InnerVec_quadCurlAuxII_auxDualI]
    · simp only [Fin.mk_one, Fin.isValue, B, φ, ψ, toContQuad, l2BilinVec_apply,
        Submodule.coe_smul, l2InnerVec_smul_right, kroneckerDelta_self, mul_one]
      rw [l2InnerVec_quadCurlAuxII_auxDualII hp₁ (by omega) hq₁ (by omega)]
      rcases eq_or_ne p₁ q₁ with rfl | _ <;> rcases eq_or_ne p₂ q₂ with rfl | _ <;>
        simp [kroneckerDelta_eq_ite, quadCurlAlpha_ne_zero (by omega : 1 ≤ p₁)
          (by omega : 1 ≤ p₂), *]
  have hres := biorthogonal_linear_comb_const B φ ψ (fun _ _ ↦ (-1 : ℝ)) A C hbio
    (fun _ ↦ by ext a b; fin_cases a <;> fin_cases b <;>
      simp [A, C, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)
    ⟨(i, j), hi, hj⟩ ⟨(k, l), hk, hl⟩ t r
  rw [show kroneckerDelta (⟨(i, j), hi, hj⟩ : {p : ℕ × ℕ // 2 ≤ p.1 ∧ 2 ≤ p.2})
      ⟨(k, l), hk, hl⟩ = kroneckerDelta i k * kroneckerDelta j l by
    rcases eq_or_ne i k with rfl | _ <;> rcases eq_or_ne j l with rfl | _ <;>
      simp [kroneckerDelta_eq_ite, *]] at hres
  convert hres using 1; rw [l2BilinVec_apply]; congr 1
  · fin_cases t <;> simp [A, φ, toContQuad, Fin.sum_univ_two, quadCurlBasisI_eq_aux_add,
      quadCurlBasisII_eq_aux_sub, sub_eq_add_neg]
  · fin_cases r
    · ext p m; simp [C, ψ, toContQuad, Fin.sum_univ_two, quadCurlDualI_def]
    · ext p m; simp [C, ψ, toContQuad, Fin.sum_univ_two, quadCurlDualII_def]; ring

/-- Diagonal biorthogonality `\langle v_{ij}^{□,I}, b_{kl}^{□,I} \rangle =
\delta_{ik}\delta_{jl}`. -/
theorem l2InnerVec_quadCurlBasisI_dualI {i j k l : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) (hk : 2 ≤ k)
    (hl : 2 ≤ l) : l2InnerVec refQuad (quadCurlBasisI i j) (quadCurlDualI k l) =
      kroneckerDelta i k * kroneckerDelta j l := by
  simpa using l2InnerVec_quadCurl_I_II_apply hi hj hk hl 0 0
/-- Cross-type orthogonality `\langle v_{ij}^{□,I}, b_{kl}^{□,II} \rangle = 0`. -/
theorem l2InnerVec_quadCurlBasisI_dualII {i j k l : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) (hk : 2 ≤ k)
    (hl : 2 ≤ l) : l2InnerVec refQuad (quadCurlBasisI i j) (quadCurlDualII k l) = 0 := by
  simpa [kroneckerDelta_of_ne] using l2InnerVec_quadCurl_I_II_apply hi hj hk hl 0 1
/-- Cross-type orthogonality `\langle v_{ij}^{□,II}, b_{kl}^{□,I} \rangle = 0`. -/
theorem l2InnerVec_quadCurlBasisII_dualI {i j k l : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) (hk : 2 ≤ k)
    (hl : 2 ≤ l) : l2InnerVec refQuad (quadCurlBasisII i j) (quadCurlDualI k l) = 0 := by
  simpa [kroneckerDelta_of_ne] using l2InnerVec_quadCurl_I_II_apply hi hj hk hl 1 0
/-- Diagonal biorthogonality `\langle v_{ij}^{□,II}, b_{kl}^{□,II} \rangle =
\delta_{ik}\delta_{jl}`. -/
theorem l2InnerVec_quadCurlBasisII_dualII {i j k l : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) (hk : 2 ≤ k)
    (hl : 2 ≤ l) : l2InnerVec refQuad (quadCurlBasisII i j) (quadCurlDualII k l) =
      kroneckerDelta i k * kroneckerDelta j l := by
  simpa using l2InnerVec_quadCurl_I_II_apply hi hj hk hl 1 1

private lemma l2InnerVec_auxI_auxDualI_of_ne {i j k l : ℕ} (hi : 1 ≤ i) (hk : 1 ≤ k)
    (hik : i ≠ k) : l2InnerVec refQuad (quadCurlAuxI i j) (quadCurlAuxDualI k l) = 0 := by
  rw [quadCurlAuxI_def, quadCurlAuxDualI_def, l2InnerVec_vec2_fst_refQuad,
    integral_legendrePoly_pred_mul hi hk, ite_eq_right_iff.mpr fun h ↦ absurd h hik, zero_mul]

private lemma l2InnerVec_auxII_auxDualII_of_ne {i j k l : ℕ} (hj : 1 ≤ j) (hl : 1 ≤ l)
    (hjl : j ≠ l) : l2InnerVec refQuad (quadCurlAuxII i j) (quadCurlAuxDualII k l) = 0 := by
  rw [quadCurlAuxII_def, quadCurlAuxDualII_def, l2InnerVec_vec2_snd_refQuad,
    integral_legendrePoly_pred_mul hj hl, ite_eq_right_iff.mpr fun h ↦ absurd h hjl, mul_zero]

private lemma l2InnerVec_basisI_II_zero_of_aux {i j : ℕ} {v : Vec2 → Vec2} (hv : Continuous v)
    (h1 : l2InnerVec refQuad (quadCurlAuxI i j) v = 0)
    (h2 : l2InnerVec refQuad (quadCurlAuxII i j) v = 0) :
    l2InnerVec refQuad (quadCurlBasisI i j) v = 0 ∧
      l2InnerVec refQuad (quadCurlBasisII i j) v = 0 := by
  rw [quadCurlBasisI_eq_aux_add, quadCurlBasisII_eq_aux_sub,
    l2InnerVec_add_left_of_continuousOn isCompact_refQuad (contAuxI i j).continuousOn
      (contAuxII i j).continuousOn hv.continuousOn,
    l2InnerVec_sub_left_of_continuousOn isCompact_refQuad (contAuxI i j).continuousOn
      (contAuxII i j).continuousOn hv.continuousOn, h1, h2]
  simp

/-- Orthogonality of `v_{ij}^{□,I}` and `v_{ij}^{□,II}` against `b_k^{□,III}` for `2 ≤ i`. -/
theorem l2InnerVec_quadCurlBasisI_II_dualIII1 {i : ℕ} (hi : 2 ≤ i) (j k : ℕ) :
    l2InnerVec refQuad (quadCurlBasisI i j) (quadCurlDualIII1 k) = 0 ∧
      l2InnerVec refQuad (quadCurlBasisII i j) (quadCurlDualIII1 k) = 0 := by
  refine l2InnerVec_basisI_II_zero_of_aux
    (by rw [quadCurlDualIII1_def]; exact (contAuxDualI 1 k).const_smul _) ?_ ?_
  · rw [quadCurlDualIII1_def, l2InnerVec_smul_right,
      l2InnerVec_auxI_auxDualI_of_ne (by omega) le_rfl (by omega), mul_zero]
  · rw [quadCurlDualIII1_def, l2InnerVec_smul_right, l2InnerVec_quadCurlAuxII_auxDualI, mul_zero]

/-- Orthogonality of `v_{ij}^{□,I}` and `v_{ij}^{□,II}` against `b_{k+p}^{□,III}` (`2 ≤ j`). -/
theorem l2InnerVec_quadCurlBasisI_II_dualIII2 (i : ℕ) {j : ℕ} (hj : 2 ≤ j) (k : ℕ) :
    l2InnerVec refQuad (quadCurlBasisI i j) (quadCurlDualIII2 k) = 0 ∧
      l2InnerVec refQuad (quadCurlBasisII i j) (quadCurlDualIII2 k) = 0 := by
  refine l2InnerVec_basisI_II_zero_of_aux
    (by rw [quadCurlDualIII2_def]; exact (contAuxDualII k 1).const_smul _) ?_ ?_
  · rw [quadCurlDualIII2_def, l2InnerVec_smul_right, l2InnerVec_quadCurlAuxI_auxDualII, mul_zero]
  · rw [quadCurlDualIII2_def, l2InnerVec_smul_right,
      l2InnerVec_auxII_auxDualII_of_ne (by omega) le_rfl (by omega), mul_zero]

private lemma l2InnerVec_dualI_II_zero_of_aux {u : Vec2 → Vec2} (hu : Continuous u) {k l : ℕ}
    (h1 : l2InnerVec refQuad u (quadCurlAuxDualI k l) = 0)
    (h2 : l2InnerVec refQuad u (quadCurlAuxDualII k l) = 0) :
    l2InnerVec refQuad u (quadCurlDualI k l) = 0 ∧
      l2InnerVec refQuad u (quadCurlDualII k l) = 0 := by
  have ha := (contAuxDualI k l).const_smul (quadCurlAlpha l k)
  have hb := (contAuxDualII k l).const_smul (quadCurlAlpha k l)
  rw [quadCurlDualI_def, quadCurlDualII_def, l2InnerVec_smul_right, l2InnerVec_smul_right,
    l2InnerVec_add_right_of_continuousOn isCompact_refQuad hu.continuousOn ha.continuousOn
      hb.continuousOn, l2InnerVec_sub_right_of_continuousOn isCompact_refQuad hu.continuousOn
      ha.continuousOn hb.continuousOn, l2InnerVec_smul_right, l2InnerVec_smul_right, h1, h2]
  simp

/-- Orthogonality of `v_j^{□,III}` against `b_{kl}^{□,I}` and `b_{kl}^{□,II}` for `2 ≤ k`. -/
theorem l2InnerVec_quadCurlBasisIII1_dualI_II (j : ℕ) {k : ℕ} (hk : 2 ≤ k) (l : ℕ) :
    l2InnerVec refQuad (quadCurlBasisIII1 j) (quadCurlDualI k l) = 0 ∧
      l2InnerVec refQuad (quadCurlBasisIII1 j) (quadCurlDualII k l) = 0 := by
  rw [quadCurlBasisIII1_eq_auxI j]
  exact l2InnerVec_dualI_II_zero_of_aux (contAuxI 1 j)
    (l2InnerVec_auxI_auxDualI_of_ne le_rfl (by omega) (by omega))
    (l2InnerVec_quadCurlAuxI_auxDualII 1 j k l)

/-- Orthogonality of `v_{i+p}^{□,III}` against `b_{kl}^{□,I}` and `b_{kl}^{□,II}` (`2 ≤ l`). -/
theorem l2InnerVec_quadCurlBasisIII2_dualI_II (i k : ℕ) {l : ℕ} (hl : 2 ≤ l) :
    l2InnerVec refQuad (quadCurlBasisIII2 i) (quadCurlDualI k l) = 0 ∧
      l2InnerVec refQuad (quadCurlBasisIII2 i) (quadCurlDualII k l) = 0 := by
  rw [quadCurlBasisIII2_eq_neg_auxII i]
  refine l2InnerVec_dualI_II_zero_of_aux (contAuxII i 1).neg ?_ ?_
  · rw [← neg_one_smul ℝ, l2InnerVec_smul_left, l2InnerVec_quadCurlAuxII_auxDualI, mul_zero]
  · rw [← neg_one_smul ℝ, l2InnerVec_smul_left,
      l2InnerVec_auxII_auxDualII_of_ne le_rfl (by omega) (by omega), mul_zero]

/-- Biorthogonality `\langle v_j^{□,III}, b_k^{□,III} \rangle = \delta_{jk}` for `2 ≤ j, k`. -/
theorem l2InnerVec_quadCurlBasisIII1_dualIII1 {j k : ℕ} (hj : 2 ≤ j) (hk : 2 ≤ k) :
    l2InnerVec refQuad (quadCurlBasisIII1 j) (quadCurlDualIII1 k) = kroneckerDelta j k := by
  rw [quadCurlDualIII1_def, l2InnerVec_smul_right, l2InnerVec_quadCurlBasisIII1_auxDualI hj hk]
  have hα := quadCurlAlpha_ne_zero (by omega : 1 ≤ k) le_rfl; field_simp
/-- Orthogonality `\langle v_j^{□,III}, b_{k+p}^{□,III} \rangle = 0`. -/
theorem l2InnerVec_quadCurlBasisIII1_dualIII2 (j k : ℕ) :
    l2InnerVec refQuad (quadCurlBasisIII1 j) (quadCurlDualIII2 k) = 0 := by
  rw [quadCurlBasisIII1_eq_auxI j, quadCurlDualIII2_def,
    l2InnerVec_smul_right, l2InnerVec_quadCurlAuxI_auxDualII, mul_zero]
/-- Orthogonality `\langle v_{i+p}^{□,III}, b_k^{□,III} \rangle = 0`. -/
theorem l2InnerVec_quadCurlBasisIII2_dualIII1 (i k : ℕ) :
    l2InnerVec refQuad (quadCurlBasisIII2 i) (quadCurlDualIII1 k) = 0 := by
  rw [quadCurlBasisIII2_eq_neg_auxII i, ← neg_one_smul ℝ (quadCurlAuxII i 1), quadCurlDualIII1_def,
    l2InnerVec_smul_right, l2InnerVec_smul_left, l2InnerVec_quadCurlAuxII_auxDualI]; simp
/-- Biorthogonality `\langle v_{i+p}^{□,III}, b_{k+p}^{□,III} \rangle = \delta_{ik}` (`2≤i,k`). -/
theorem l2InnerVec_quadCurlBasisIII2_dualIII2 {i k : ℕ} (hi : 2 ≤ i) (hk : 2 ≤ k) :
    l2InnerVec refQuad (quadCurlBasisIII2 i) (quadCurlDualIII2 k) = kroneckerDelta i k := by
  rw [quadCurlDualIII2_def, l2InnerVec_smul_right, l2InnerVec_quadCurlBasisIII2_auxDualII hi hk]
  have hα := quadCurlAlpha_ne_zero (by omega : 1 ≤ k) le_rfl; field_simp

/-- Literal printed formula for `b_{kl}^{□,I}` in `main.tex:404`. -/
noncomputable def quadCurlDualILiteral (k l : ℕ) : Vec2 → Vec2 :=
  quadCurlAlpha k l • quadCurlAuxDualI k l - quadCurlAlpha l k • quadCurlAuxDualII k l
/-- Explicit definition of `quadCurlDualILiteral`. -/
theorem quadCurlDualILiteral_def (k l : ℕ) : quadCurlDualILiteral k l =
    quadCurlAlpha k l • quadCurlAuxDualI k l - quadCurlAlpha l k • quadCurlAuxDualII k l := by rfl

private lemma l2InnerVec_quadCurlBasisII_comb {i j : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) (c₁ c₂ : ℝ) :
    l2InnerVec refQuad (quadCurlBasisII i j)
      (c₁ • quadCurlAuxDualI i j + c₂ • quadCurlAuxDualII i j) =
      -c₁ * (quadCurlAlpha j i)⁻¹ + c₂ * (quadCurlAlpha i j)⁻¹ := by
  have h1 : ContinuousOn (quadCurlAuxI i j) refQuad := (contAuxI i j).continuousOn
  have h2 : ContinuousOn (quadCurlAuxII i j) refQuad := (contAuxII i j).continuousOn
  rw [quadCurlBasisII_eq_aux_sub i j, l2InnerVec_add_right_of_continuousOn isCompact_refQuad
      (h1.sub h2) ((contAuxDualI i j).const_smul _).continuousOn
      ((contAuxDualII i j).const_smul _).continuousOn, l2InnerVec_smul_right,
    l2InnerVec_smul_right, l2InnerVec_sub_left_of_continuousOn isCompact_refQuad h1 h2
      (contAuxDualI i j).continuousOn, l2InnerVec_sub_left_of_continuousOn isCompact_refQuad h1 h2
      (contAuxDualII i j).continuousOn, l2InnerVec_quadCurlAuxI_auxDualI (by omega) hj (by omega)
      hj, l2InnerVec_quadCurlAuxII_auxDualI, l2InnerVec_quadCurlAuxI_auxDualII,
    l2InnerVec_quadCurlAuxII_auxDualII hi (by omega) hi (by omega), kroneckerDelta_self,
    kroneckerDelta_self]; ring

/-- Counterexample to literal `main.tex:404`: `\langle v_{2,2}^{□,II}, b_{2,2}^{□,I,\mathrm{lit}}
\rangle = -2 ≠ 0`. -/
theorem l2InnerVec_quadCurlBasisII_dualILiteral_22 :
    l2InnerVec refQuad (quadCurlBasisII 2 2) (quadCurlDualILiteral 2 2) = -2 := by
  rw [show quadCurlDualILiteral 2 2 = quadCurlAlpha 2 2 • quadCurlAuxDualI 2 2 +
      (-quadCurlAlpha 2 2) • quadCurlAuxDualII 2 2 by ext p m; simp [quadCurlDualILiteral,
      sub_eq_add_neg], l2InnerVec_quadCurlBasisII_comb le_rfl le_rfl]
  have hα : quadCurlAlpha 2 2 ≠ 0 := quadCurlAlpha_ne_zero (by omega) (by omega); field_simp; ring
/-- Non-orthogonality of literal `main.tex:404` at `(2, 2)`. -/
theorem l2InnerVec_quadCurlBasisII_dualILiteral_22_ne_zero :
    l2InnerVec refQuad (quadCurlBasisII 2 2) (quadCurlDualILiteral 2 2) ≠ 0 := by
  rw [l2InnerVec_quadCurlBasisII_dualILiteral_22]; norm_num

/-- Counterexample showing swapped `\alpha_{ij} \leftrightarrow \alpha_{ji}` in `main.tex:404-405`
fails cross-type orthogonality at `(2, 3)` even with `+` sign. -/
theorem l2InnerVec_quadCurlBasisII_swappedAlpha_23_ne_zero :
    l2InnerVec refQuad (quadCurlBasisII 2 3)
      (fun p ↦ quadCurlAlpha 2 3 • quadCurlAuxDualI 2 3 p +
        quadCurlAlpha 3 2 • quadCurlAuxDualII 2 3 p) ≠ 0 := by
  change l2InnerVec refQuad (quadCurlBasisII 2 3)
    (quadCurlAlpha 2 3 • quadCurlAuxDualI 2 3 + quadCurlAlpha 3 2 • quadCurlAuxDualII 2 3) ≠ 0
  rw [l2InnerVec_quadCurlBasisII_comb le_rfl (by omega)]; norm_num [quadCurlAlpha]

/-- Counterexample to literal `main.tex:406`: `\langle v_{i+p}^{□,III}, (0, P(x) L_{l-1}(y))
\rangle = 0` for all `i`, `l ≥ 2`, and `P : ℝ[X]`. -/
theorem l2InnerVec_quadCurlBasisIII2_mul_legendrePoly_eq_zero (i : ℕ) {l : ℕ} (hl : 2 ≤ l)
    (P : ℝ[X]) : l2InnerVec refQuad (quadCurlBasisIII2 i)
      (fun p ↦ vec2 0 (P.eval (p 0) * (legendrePoly (l - 1)).eval (p 1))) = 0 := by
  rw [show quadCurlBasisIII2 i = fun p : Vec2 ↦
      vec2 0 ((-integratedLegendrePoly i).eval (p 0) * (1 : ℝ[X]).eval (p 1)) by
    ext p m; simp [quadCurlBasisIII2], l2InnerVec_vec2_snd_refQuad]
  simp [integral_legendrePoly_eq_zero (by omega : 1 ≤ l - 1)]

/-! ### 5. Section 5 Concrete Petrov–Galerkin Instantiation (`sec:Con`) -/

/-- Finite index set of quadrilateral `H_0(curl, □)` degrees of freedom of order `≤ p`. -/
inductive QuadCurlIdx (p : ℕ) : Type
  | typeI (i j : Finset.Icc 2 p) | typeII (i j : Finset.Icc 2 p)
  | typeIII1 (i : Finset.Icc 2 p) | typeIII2 (i : Finset.Icc 2 p)
  deriving DecidableEq

/-- `Fintype` instance for `QuadCurlIdx p`. -/
instance instFintypeQuadCurlIdx (p : ℕ) : Fintype (QuadCurlIdx p) :=
  Fintype.ofEquiv ((Finset.Icc 2 p × Finset.Icc 2 p) ⊕ (Finset.Icc 2 p × Finset.Icc 2 p) ⊕
      Finset.Icc 2 p ⊕ Finset.Icc 2 p)
    { toFun := fun x ↦ match x with
        | .inl (i, j) => .typeI i j | .inr (.inl (i, j)) => .typeII i j
        | .inr (.inr (.inl i)) => .typeIII1 i | .inr (.inr (.inr i)) => .typeIII2 i
      invFun := fun x ↦ match x with
        | .typeI i j => .inl (i, j) | .typeII i j => .inr (.inl (i, j))
        | .typeIII1 i => .inr (.inr (.inl i)) | .typeIII2 i => .inr (.inr (.inr i))
      left_inv := fun x ↦ by rcases x with ⟨i, j⟩ | (⟨i, j⟩ | (i | i)) <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

/-- Non-emptiness of `QuadCurlIdx p` whenever `2 ≤ p`. -/
theorem quadCurlIdx_nonempty {p : ℕ} (hp : 2 ≤ p) : Nonempty (QuadCurlIdx p) :=
  ⟨QuadCurlIdx.typeI ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hp⟩⟩ ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hp⟩⟩⟩

/-- Bundled primal `H_0(curl, □)` quadrilateral basis family in `contOnSubmodule refQuad Vec2`. -/
noncomputable def quadCurlPrimalFamily (p : ℕ) : QuadCurlIdx p → contOnSubmodule refQuad Vec2
  | .typeI i j => toContQuad (quadCurlBasisI i.1 j.1) (by
      rw [quadCurlBasisI_eq_aux_add]; exact (contAuxI _ _).add (contAuxII _ _))
  | .typeII i j => toContQuad (quadCurlBasisII i.1 j.1) (by
      rw [quadCurlBasisII_eq_aux_sub]; exact (contAuxI _ _).sub (contAuxII _ _))
  | .typeIII1 i => toContQuad (quadCurlBasisIII1 i.1) (by
      rw [quadCurlBasisIII1_eq_auxI]; exact contAuxI _ _)
  | .typeIII2 i => toContQuad (quadCurlBasisIII2 i.1) (by
      rw [quadCurlBasisIII2_eq_neg_auxII]; exact (contAuxII _ _).neg)

/-- Bundled normalized quadrilateral dual family in `contOnSubmodule refQuad Vec2`. -/
noncomputable def quadCurlDualFamily (p : ℕ) : QuadCurlIdx p → contOnSubmodule refQuad Vec2
  | .typeI k l => toContQuad (quadCurlDualI k.1 l.1) (by
      rw [quadCurlDualI_def]
      exact (((contAuxDualI _ _).const_smul _).add ((contAuxDualII _ _).const_smul _)).const_smul _)
  | .typeII k l => toContQuad (quadCurlDualII k.1 l.1) (by
      rw [quadCurlDualII_def]
      exact (((contAuxDualI _ _).const_smul _).sub ((contAuxDualII _ _).const_smul _)).const_smul _)
  | .typeIII1 k => toContQuad (quadCurlDualIII1 k.1) (by
      rw [quadCurlDualIII1_def]; exact (contAuxDualI _ _).const_smul _)
  | .typeIII2 k => toContQuad (quadCurlDualIII2 k.1) (by
      rw [quadCurlDualIII2_def]; exact (contAuxDualII _ _).const_smul _)

/-- Every element of `quadCurlPrimalFamily p` has vanishing tangential traces on `∂□`. -/
theorem quadCurlPrimalFamily_tangential_trace (p : ℕ) (a : QuadCurlIdx p) :
    (∀ {x : Vec2}, x 1 = -1 ∨ x 1 = 1 → (quadCurlPrimalFamily p a).1 x 0 = 0) ∧
      (∀ {x : Vec2}, x 0 = -1 ∨ x 0 = 1 → (quadCurlPrimalFamily p a).1 x 1 = 0) := by
  have hm {i : Finset.Icc 2 p} : 2 ≤ (i : ℕ) := (Finset.mem_Icc.mp i.2).1
  cases a <;> refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩ <;>
    simp [quadCurlPrimalFamily, toContQuad, quadCurlBasisI, quadCurlBasisII, quadCurlBasisIII1,
      quadCurlBasisIII2, eval_intLeg_edge_zero hm hx]

/-- Complete biorthogonality of `quadCurlPrimalFamily p` and `quadCurlDualFamily p` under
`l2BilinVec isCompact_refQuad` (`Dual:CoefQuad`). -/
theorem l2BilinVec_quadCurl_biorthogonal (p : ℕ) (a b : QuadCurlIdx p) :
    l2BilinVec isCompact_refQuad (quadCurlPrimalFamily p a) (quadCurlDualFamily p b) =
      kroneckerDelta a b := by
  have hm {i : Finset.Icc 2 p} : 2 ≤ (i : ℕ) := (Finset.mem_Icc.mp i.2).1
  cases a <;> cases b <;>
    simp only [l2BilinVec_apply, quadCurlPrimalFamily, quadCurlDualFamily, toContQuad]
  · rw [l2InnerVec_quadCurlBasisI_dualI hm hm hm hm]; rename_i i j k l
    rcases eq_or_ne i k with rfl | _ <;> rcases eq_or_ne j l with rfl | _ <;>
      simp [kroneckerDelta_eq_ite, *]
  · simp [kroneckerDelta_eq_ite, l2InnerVec_quadCurlBasisI_dualII hm hm hm hm]
  · simp [kroneckerDelta_eq_ite, (l2InnerVec_quadCurlBasisI_II_dualIII1 hm _ _).1]
  · simp [kroneckerDelta_eq_ite, (l2InnerVec_quadCurlBasisI_II_dualIII2 _ hm _).1]
  · simp [kroneckerDelta_eq_ite, l2InnerVec_quadCurlBasisII_dualI hm hm hm hm]
  · rw [l2InnerVec_quadCurlBasisII_dualII hm hm hm hm]; rename_i i j k l
    rcases eq_or_ne i k with rfl | _ <;> rcases eq_or_ne j l with rfl | _ <;>
      simp [kroneckerDelta_eq_ite, *]
  · simp [kroneckerDelta_eq_ite, (l2InnerVec_quadCurlBasisI_II_dualIII1 hm _ _).2]
  · simp [kroneckerDelta_eq_ite, (l2InnerVec_quadCurlBasisI_II_dualIII2 _ hm _).2]
  · simp [kroneckerDelta_eq_ite, (l2InnerVec_quadCurlBasisIII1_dualI_II _ hm _).1]
  · simp [kroneckerDelta_eq_ite, (l2InnerVec_quadCurlBasisIII1_dualI_II _ hm _).2]
  · rw [l2InnerVec_quadCurlBasisIII1_dualIII1 hm hm]; rename_i j k
    rcases eq_or_ne j k with rfl | _ <;> simp [kroneckerDelta_eq_ite, *]
  · simp [kroneckerDelta_eq_ite, l2InnerVec_quadCurlBasisIII1_dualIII2 _ _]
  · simp [kroneckerDelta_eq_ite, (l2InnerVec_quadCurlBasisIII2_dualI_II _ _ hm).1]
  · simp [kroneckerDelta_eq_ite, (l2InnerVec_quadCurlBasisIII2_dualI_II _ _ hm).2]
  · simp [kroneckerDelta_eq_ite, l2InnerVec_quadCurlBasisIII2_dualIII1 _ _]
  · rw [l2InnerVec_quadCurlBasisIII2_dualIII2 hm hm]; rename_i i k
    rcases eq_or_ne i k with rfl | _ <;> simp [kroneckerDelta_eq_ite, *]

/-- Biorthogonality of `quadCurlPrimalFamily p` and `quadCurlDualFamily p` over `openRefQuad`. -/
theorem l2InnerVec_openRefQuad_quadCurl_biorthogonal (p : ℕ) (a b : QuadCurlIdx p) :
    l2InnerVec openRefQuad (quadCurlPrimalFamily p a).1 (quadCurlDualFamily p b).1 =
      kroneckerDelta a b := by
  simpa [l2BilinVec_apply, l2InnerVec_openRefQuad_eq_refQuad] using
    l2BilinVec_quadCurl_biorthogonal p a b

/-- Section 5 Petrov–Galerkin projection `𝒫_p` onto the degree-`p` quadrilateral `H_0(curl, □)`. -/
noncomputable def quadCurlProj (p : ℕ) :
    contOnSubmodule refQuad Vec2 →ₗ[ℝ] contOnSubmodule refQuad Vec2 :=
  biorthogonalProj (l2BilinVec isCompact_refQuad) (quadCurlPrimalFamily p) (quadCurlDualFamily p)
/-- Explicit formula for `quadCurlProj`. -/
@[simp] theorem quadCurlProj_apply (p : ℕ) (u : contOnSubmodule refQuad Vec2) :
    quadCurlProj p u = ∑ a : QuadCurlIdx p,
      l2BilinVec isCompact_refQuad u (quadCurlDualFamily p a) • quadCurlPrimalFamily p a :=
  biorthogonalProj_apply _ _ _ u
/-- Every value of `quadCurlProj p` lies in the span of `quadCurlPrimalFamily p`. -/
theorem quadCurlProj_mem_span (p : ℕ) (u : contOnSubmodule refQuad Vec2) :
    quadCurlProj p u ∈ Submodule.span ℝ (Set.range (quadCurlPrimalFamily p)) :=
  biorthogonalProj_mem_span _ _ _ u
/-- Idempotence `𝒫_p (𝒫_p u) = 𝒫_p u` of `quadCurlProj p`. -/
theorem quadCurlProj_idem (p : ℕ) (u : contOnSubmodule refQuad Vec2) :
    quadCurlProj p (quadCurlProj p u) = quadCurlProj p u :=
  biorthogonalProj_idem _ _ _ (l2BilinVec_quadCurl_biorthogonal p) u
/-- Petrov–Galerkin variational orthogonality of `quadCurlProj p`. -/
theorem quadCurlProj_petrovGalerkin (p : ℕ) (u : contOnSubmodule refQuad Vec2)
    {v : contOnSubmodule refQuad Vec2}
    (hv : v ∈ Submodule.span ℝ (Set.range (quadCurlDualFamily p))) :
    l2BilinVec isCompact_refQuad (quadCurlProj p u) v = l2BilinVec isCompact_refQuad u v :=
  biorthogonalProj_petrovGalerkin _ _ _ (l2BilinVec_quadCurl_biorthogonal p) u hv
/-- Uniqueness of the Petrov–Galerkin projection onto `quadCurlPrimalFamily p`. -/
theorem eq_quadCurlProj_of_petrovGalerkin (p : ℕ) (u w : contOnSubmodule refQuad Vec2)
    (hw : w ∈ Submodule.span ℝ (Set.range (quadCurlPrimalFamily p)))
    (hpg : ∀ v ∈ Submodule.span ℝ (Set.range (quadCurlDualFamily p)),
      l2BilinVec isCompact_refQuad w v = l2BilinVec isCompact_refQuad u v) :
    w = quadCurlProj p u :=
  eq_biorthogonalProj_of_petrovGalerkin _ _ _ (l2BilinVec_quadCurl_biorthogonal p) u w hw hpg
/-- Linear independence of both `quadCurlPrimalFamily p` and `quadCurlDualFamily p`. -/
theorem quadCurl_linearIndependent (p : ℕ) :
    LinearIndependent ℝ (quadCurlPrimalFamily p) ∧
      LinearIndependent ℝ (quadCurlDualFamily p) :=
  linearIndependent_of_biorthogonal _ _ _ (l2BilinVec_quadCurl_biorthogonal p)

end Papers.arxiv_2310_06986
