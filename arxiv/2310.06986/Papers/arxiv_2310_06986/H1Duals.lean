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

public import TauCeti.Analysis.Sobolev.W1p.Basic
public import Papers.arxiv_2310_06986.DuffyCalculus
public import Papers.arxiv_2310_06986.PetrovGalerkin

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Polynomial

/-!
# Section 3: `H^1` Interior Bubbles and Biorthogonal Dual Functions

Formalizes Section 3 (`sec:H1`, `main.tex:167-253`) and the `H^1` Petrov–Galerkin
instantiations of Section 5 (`sec:Con`, `main.tex:924-939`) for quadrilaterals, hexahedra,
triangles, and tetrahedra under standard Lean axioms.

## Main declarations

* Quadrilateral & hexahedral `H^1` bubbles and duals: `quadH1Basis`, `quadH1Dual1D`,
  `quadH1DualWith`, `quadH1NormFactor`, `quadH1Dual`, `quadH1Basis_biorthogonal_with`,
  `quadH1Basis_biorthogonal`, `quadH1Basis_mem_W1p`, `refHexahedron`, `hexH1Basis`, `hexH1Dual`,
  `hexH1Basis_biorthogonal`.
* Triangular `H^1` bubbles and duals (`Dual:LemTrig`, `Dual:trig`): `triH1Basis`, `triH1Dual`,
  `triH1Const`, `triH1DualNorm`, `triH1Basis_mem_W1p`, `triH1Basis_biorthogonal`,
  `triH1Basis_biorthogonal_norm`.
* Tetrahedral `H^1` bubbles and duals (`Dual:tet`): `tetH1Basis`, `tetH1Dual`, `tetH1Const`,
  `tetH1DualNorm`, `tetH1Basis_mem_W1p`, `tetH1Basis_biorthogonal`,
  `tetH1Basis_biorthogonal_norm`, together with `tetH1DualLiteral` and
  `l2InnerScalar_tetH1Basis_tetH1DualLiteral_ne_zero` witnessing the literal `main.tex:242`
  erratum.
* Section 5 Petrov–Galerkin instantiations: `QuadH1Idx`, `TriH1Idx`, `TetH1Idx`, bundled
  primal/dual families in `contOnSubmodule`, projection idempotence, variational orthogonality, and
  linear independence.

## Source correspondence

* Section 3.1 (`main.tex:170-193`): `quadH1Basis`, `quadH1DualWith`, `quadH1Dual`,
  `hexH1Basis`, `hexH1Dual`.
* Section 3.2 (`eq:TrigFace`, `Dual:LemTrig`, `Dual:trig`, `Dual:tet`, `main.tex:199-253`):
  `triH1Basis`, `triH1Dual`, `tetH1Basis`, `tetH1Dual`.
* Section 5 (`sec:Con`, `main.tex:924-939`): Petrov–Galerkin instantiations on `refQuad`,
  `refTriangle`, and `refTetrahedron`.

## Formalization Notes

In Lemma 3.1 (`main.tex:242`), the displayed formula for the tetrahedral dual function
`b^\blacktriangle_{lnm}(x, y, z)` writes `P_n^{(2i-1,1)}(2z/(1-y))^{(n-1)} P_m^{(2i+2j-1,1)}(z)`
mixing primal indices `(i, j)` with dual indices `(l, n, m)` and swapping `y`, `z` and the power
`((1-z)/2)^{n-1}`; see `tetH1DualLiteral` and `l2InnerScalar_tetH1Basis_tetH1DualLiteral_ne_zero`.
-/

public section

namespace Papers.arxiv_2310_06986

open MeasureTheory Polynomial Set TopologicalSpace
open scoped Gradient

/-! ### Helper lemmas -/

private lemma l2InnerScalar_congr_set {E : Type*} [MeasureSpace E] {s t : Set E}
    (hst : s =ᵐ[volume] t) (u v : E → ℝ) :
    l2InnerScalar s u v = l2InnerScalar t u v := by
  simp only [l2InnerScalar_def]; exact setIntegral_congr_set hst

private lemma contDiff_eval (P : ℝ[X]) : ContDiff ℝ 1 (fun x : ℝ ↦ P.eval x) := by
  have h : (fun x : ℝ ↦ P.eval x) = fun x : ℝ ↦ P.aeval x := by
    ext x
    exact congr_fun (Polynomial.coe_aeval_eq_eval x).symm P
  rw [h]
  exact Polynomial.contDiff_aeval P (1 : WithTop ℕ∞)

private lemma contDiff_homogPolyEval (P : ℝ[X]) (d : ℕ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u v : E → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    ContDiff ℝ 1 (fun p ↦ homogPolyEval P d (u p) (v p)) := by
  simp_rw [homogPolyEval_def]
  exact ContDiff.sum fun r _ ↦ (contDiff_const.mul (hu.pow r)).mul (hv.pow (d - r))

private lemma exists_W1p_of_eqOn_contDiff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} {K : Set E} (hK : IsCompact K) (hΩK : (Ω : Set E) ⊆ K)
    {u u_ext : E → ℝ} (hu_ext : ContDiff ℝ 1 u_ext)
    (heq : ∀ p ∈ (Ω : Set E), u p = u_ext p) (q : ENNReal) [Fact (1 ≤ q)] :
    ∃ U : TauCeti.W1p μ Ω q,
      TauCeti.W1p.value U =ᵐ[μ.restrict (Ω : Set E)] u ∧
      TauCeti.W1p.gradient U =ᵐ[μ.restrict (Ω : Set E)] gradient u := by
  obtain ⟨U, hUv, hUg⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := μ) (Omega := Ω)
      (p := q) isOpen_univ hu_ext.contDiffOn hK hΩK (Set.subset_univ K)
  refine ⟨U, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hUv] with p hp hval
    rw [hval, heq p hp]
  · have hgrad : ∀ p ∈ (Ω : Set E), gradient u_ext p = gradient u p := fun p hp ↦
      Filter.EventuallyEq.gradient_eq
        (Filter.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hp) fun y hy ↦ (heq y hy).symm)
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hUg] with p hp hg
    rw [hg, hgrad p hp]

private lemma contOn_half_sub_pow_mul (n : ℕ) (P Q : ℝ[X]) :
    ContinuousOn (fun y : ℝ ↦ ((1 - y) / 2) ^ n * P.eval y * Q.eval y) (Icc (-1) 1) :=
  (((((continuous_const (y := (1 : ℝ))).sub continuous_id :
    Continuous (fun y : ℝ ↦ 1 - y)).div_const 2).pow n).mul P.continuous |>.mul
    Q.continuous).continuousOn

private lemma kroneckerDelta_prod_two {α β : Type*} (a₁ a₂ : α) (b₁ b₂ : β) :
    kroneckerDelta a₁ a₂ * kroneckerDelta b₁ b₂ = kroneckerDelta (a₁, b₁) (a₂, b₂) := by
  classical
  by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [kroneckerDelta_eq_ite, ha, hb]

private lemma kroneckerDelta_prod_three {α β γ : Type*} (a₁ a₂ : α) (b₁ b₂ : β) (c₁ c₂ : γ) :
    kroneckerDelta a₁ a₂ * kroneckerDelta b₁ b₂ * kroneckerDelta c₁ c₂ =
      kroneckerDelta (a₁, b₁, c₁) (a₂, b₂, c₂) := by
  classical
  by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> by_cases hc : c₁ = c₂ <;>
    simp [kroneckerDelta_eq_ite, ha, hb, hc]

/-! ### 1. Section 3.1: Quadrilateral & Hexahedral `H^1` Bubbles and Duals -/

/-- Standard `H^1` bubble `u_{ij}^\square(x, y) = \hat{L}_i(x)\hat{L}_j(y)` on `refQuad`. -/
noncomputable def quadH1Basis (i j : ℕ) (p : Vec2) : ℝ :=
  (integratedLegendrePoly i).eval (p 0) * (integratedLegendrePoly j).eval (p 1)

/-- Explicit evaluation formula for `quadH1Basis`. -/
theorem quadH1Basis_def (i j : ℕ) :
    quadH1Basis i j = fun p : Vec2 ↦
      (integratedLegendrePoly i).eval (p 0) * (integratedLegendrePoly j).eval (p 1) := by rfl

/-- Pointwise evaluation of `quadH1Basis`. -/
@[simp] theorem quadH1Basis_apply (i j : ℕ) (p : Vec2) :
    quadH1Basis i j p =
      (integratedLegendrePoly i).eval (p 0) * (integratedLegendrePoly j).eval (p 1) := by rfl

/-- One-dimensional quadrilateral dual factor `b_k^\square(x) = \chi_k P_{k-2}^{(1,1)}(x)`. -/
noncomputable def quadH1Dual1D (χ : ℕ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  χ k * (Polynomial.jacobiPoly ℝ 1 1 (k - 2)).eval x

/-- Explicit evaluation formula for `quadH1Dual1D`. -/
theorem quadH1Dual1D_def (χ : ℕ → ℝ) (k : ℕ) :
    quadH1Dual1D χ k = fun x : ℝ ↦ χ k * (Polynomial.jacobiPoly ℝ 1 1 (k - 2)).eval x := by rfl

/-- Pointwise evaluation of `quadH1Dual1D`. -/
theorem quadH1Dual1D_apply (χ : ℕ → ℝ) (k : ℕ) (x : ℝ) :
    quadH1Dual1D χ k x = χ k * (Polynomial.jacobiPoly ℝ 1 1 (k - 2)).eval x := by rfl

/-- Unnormalized quadrilateral `H^1` dual function with scaling sequence `χ`. -/
noncomputable def quadH1DualWith (χ : ℕ → ℝ) (k l : ℕ) (p : Vec2) : ℝ :=
  quadH1Dual1D χ k (p 0) * quadH1Dual1D χ l (p 1)

/-- Explicit evaluation formula for `quadH1DualWith`. -/
theorem quadH1DualWith_def (χ : ℕ → ℝ) (k l : ℕ) :
    quadH1DualWith χ k l = fun p : Vec2 ↦ quadH1Dual1D χ k (p 0) * quadH1Dual1D χ l (p 1) := by
  rfl

/-- Pointwise evaluation of `quadH1DualWith`. -/
theorem quadH1DualWith_apply (χ : ℕ → ℝ) (k l : ℕ) (p : Vec2) :
    quadH1DualWith χ k l p = quadH1Dual1D χ k (p 0) * quadH1Dual1D χ l (p 1) := by rfl

/-- Normalization factor `\chi_k = -k(2k - 1)/4` yielding unit diagonal entries for `quadH1Dual`. -/
noncomputable def quadH1NormFactor (k : ℕ) : ℝ :=
  -(k : ℝ) * (2 * (k : ℝ) - 1) / 4

/-- Explicit formula for `quadH1NormFactor`. -/
theorem quadH1NormFactor_def (k : ℕ) :
    quadH1NormFactor k = -(k : ℝ) * (2 * (k : ℝ) - 1) / 4 := by rfl

/-- Normalized quadrilateral `H^1` dual function `b_{kl}^\square`. -/
noncomputable def quadH1Dual (k l : ℕ) (p : Vec2) : ℝ :=
  quadH1DualWith quadH1NormFactor k l p

/-- Explicit evaluation formula for `quadH1Dual`. -/
theorem quadH1Dual_def (k l : ℕ) :
    quadH1Dual k l = quadH1DualWith quadH1NormFactor k l := by rfl

/-- Pointwise evaluation of `quadH1Dual`. -/
theorem quadH1Dual_apply (k l : ℕ) (p : Vec2) :
    quadH1Dual k l p = quadH1DualWith quadH1NormFactor k l p := by rfl

/-- Continuity of `quadH1Basis i j` on `Vec2`. -/
theorem continuous_quadH1Basis (i j : ℕ) : Continuous (quadH1Basis i j) := by
  simp only [quadH1Basis_def]
  exact ((integratedLegendrePoly i).continuous.comp (PiLp.continuous_apply 2 _ 0)).mul
    ((integratedLegendrePoly j).continuous.comp (PiLp.continuous_apply 2 _ 1))

/-- Continuity of `quadH1DualWith χ k l` on `Vec2`. -/
theorem continuous_quadH1DualWith (χ : ℕ → ℝ) (k l : ℕ) : Continuous (quadH1DualWith χ k l) := by
  simp only [quadH1DualWith_def, quadH1Dual1D_def]
  exact (continuous_const.mul ((Polynomial.jacobiPoly ℝ 1 1 (k - 2)).continuous.comp
    (PiLp.continuous_apply 2 _ 0))).mul (continuous_const.mul
      ((Polynomial.jacobiPoly ℝ 1 1 (l - 2)).continuous.comp (PiLp.continuous_apply 2 _ 1)))

/-- Continuity of `quadH1Dual k l` on `Vec2`. -/
theorem continuous_quadH1Dual (k l : ℕ) : Continuous (quadH1Dual k l) :=
  continuous_quadH1DualWith quadH1NormFactor k l

/-- Homogeneous Dirichlet trace of `quadH1Basis i j` on `\partial\square` for `2 ≤ i, j`. -/
theorem quadH1Basis_eq_zero_on_boundary {i j : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) {p : Vec2}
    (hp : p 0 = -1 ∨ p 0 = 1 ∨ p 1 = -1 ∨ p 1 = 1) :
    quadH1Basis i j p = 0 := by
  rcases hp with h | h | h | h
  · simp [h, eval_neg_one_integratedLegendrePoly (by omega : 1 ≤ i)]
  · simp [h, eval_one_integratedLegendrePoly hi]
  · simp [h, eval_neg_one_integratedLegendrePoly (by omega : 1 ≤ j)]
  · simp [h, eval_one_integratedLegendrePoly hj]

/-- `TauCeti.W1p` Sobolev regularity of `quadH1Basis i j` on `openRefQuad` for all `1 ≤ q`. -/
theorem quadH1Basis_mem_W1p (i j : ℕ) (q : ENNReal) [Fact (1 ≤ q)] :
    ∃ U : TauCeti.W1p volume ⟨openRefQuad, isOpen_openRefQuad⟩ q,
      TauCeti.W1p.value U =ᵐ[volume.restrict openRefQuad] quadH1Basis i j ∧
      TauCeti.W1p.gradient U =ᵐ[volume.restrict openRefQuad] gradient (quadH1Basis i j) := by
  have hcd : ContDiff ℝ 1 (quadH1Basis i j) := by
    simp only [quadH1Basis_def]
    exact ((contDiff_eval (integratedLegendrePoly i)).comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul
      ((contDiff_eval (integratedLegendrePoly j)).comp
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
  refine exists_W1p_of_eqOn_contDiff isCompact_refQuad (fun p hp ↦ ?_) hcd (fun _ _ ↦ rfl) q
  have hmem : p ∈ openRefQuad := hp
  exact ⟨Ioo_subset_Icc_self hmem.1, Ioo_subset_Icc_self hmem.2⟩

/-- General-`\chi` quadrilateral biorthogonality on `refQuad` (`main.tex:181, 190`). -/
theorem quadH1Basis_biorthogonal_with (χ : ℕ → ℝ) {i j k l : ℕ}
    (hi : 2 ≤ i) (hj : 2 ≤ j) (hk : 2 ≤ k) (hl : 2 ≤ l) :
    l2InnerScalar refQuad (quadH1Basis i j) (quadH1DualWith χ k l) =
      (16 * χ k * χ l / ((k : ℝ) * (2 * (k : ℝ) - 1) * (l : ℝ) * (2 * (l : ℝ) - 1))) *
        kroneckerDelta i k * kroneckerDelta j l := by
  classical
  have hrew : (fun p : Vec2 ↦ quadH1Basis i j p * quadH1DualWith χ k l p) = fun p : Vec2 ↦
      ((integratedLegendrePoly i).eval (p 0) * quadH1Dual1D χ k (p 0)) *
        ((integratedLegendrePoly j).eval (p 1) * quadH1Dual1D χ l (p 1)) := by
    ext p; simp only [quadH1Basis_apply, quadH1DualWith_apply]; ring
  have hc (a b : ℕ) : ContinuousOn
      (fun x : ℝ ↦ (integratedLegendrePoly a).eval x * quadH1Dual1D χ b x) (Icc (-1) 1) :=
    ((integratedLegendrePoly a).continuous.mul
      (continuous_const.mul (Polynomial.jacobiPoly ℝ 1 1 (b - 2)).continuous)).continuousOn
  have h1d (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
      ∫ x in (-1 : ℝ)..1, (integratedLegendrePoly a).eval x * quadH1Dual1D χ b x =
        if a = b then χ b * (-4 / ((b : ℝ) * (2 * (b : ℝ) - 1))) else 0 := by
    have hf : (fun x : ℝ ↦ (integratedLegendrePoly a).eval x * quadH1Dual1D χ b x) =
        fun x : ℝ ↦ χ b * ((integratedLegendrePoly a).eval x *
          (Polynomial.jacobiPoly ℝ 1 1 (b - 2)).eval x) := by
      ext x; simp only [quadH1Dual1D_apply]; ring
    rw [hf, intervalIntegral.integral_const_mul,
      integral_integratedLegendrePoly_mul_jacobi_one_one ha hb]
    split_ifs <;> simp
  rw [l2InnerScalar_def, hrew, integral_refQuad_mul _ _ (hc i k) (hc j l),
    h1d i k hi hk, h1d j l hj hl]
  by_cases hik : i = k <;> by_cases hjl : j = l <;>
    simp only [kroneckerDelta_eq_ite, hik, hjl, ↓reduceIte]
  · rw [mul_div_assoc', mul_div_assoc', div_mul_div_comm]; ring
  · simp
  · simp
  · simp

/-- General-`\chi` quadrilateral biorthogonality over `openRefQuad`. -/
theorem quadH1Basis_biorthogonal_with_open (χ : ℕ → ℝ) {i j k l : ℕ}
    (hi : 2 ≤ i) (hj : 2 ≤ j) (hk : 2 ≤ k) (hl : 2 ≤ l) :
    l2InnerScalar openRefQuad (quadH1Basis i j) (quadH1DualWith χ k l) =
      (16 * χ k * χ l / ((k : ℝ) * (2 * (k : ℝ) - 1) * (l : ℝ) * (2 * (l : ℝ) - 1))) *
        kroneckerDelta i k * kroneckerDelta j l := by
  rw [l2InnerScalar_congr_set openRefQuad_ae_eq_refQuad]
  exact quadH1Basis_biorthogonal_with χ hi hj hk hl

private lemma quadH1NormFactor_mul {k : ℕ} (hk : 2 ≤ k) :
    quadH1NormFactor k * (-4 / ((k : ℝ) * (2 * (k : ℝ) - 1))) = 1 := by
  have hk_le : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  have hk2 : 2 * (k : ℝ) - 1 ≠ 0 := by linarith
  rw [quadH1NormFactor_def, div_mul_div_comm, div_eq_one_iff_eq]
  · ring
  · exact mul_ne_zero (by norm_num) (mul_ne_zero hk0 hk2)

/-- Normalized quadrilateral biorthogonality `l2InnerScalar refQuad (quadH1Basis i j)
(quadH1Dual k l) = δ_{(i,j),(k,l)}` for `2 ≤ i, j, k, l`. -/
theorem quadH1Basis_biorthogonal {i j k l : ℕ}
    (hi : 2 ≤ i) (hj : 2 ≤ j) (hk : 2 ≤ k) (hl : 2 ≤ l) :
    l2InnerScalar refQuad (quadH1Basis i j) (quadH1Dual k l) =
      kroneckerDelta (i, j) (k, l) := by
  rw [quadH1Dual_def, quadH1Basis_biorthogonal_with quadH1NormFactor hi hj hk hl,
    ← kroneckerDelta_prod_two]
  have h1 := quadH1NormFactor_mul hk
  have h2 := quadH1NormFactor_mul hl
  have hmul : (quadH1NormFactor k * (-4 / ((k : ℝ) * (2 * (k : ℝ) - 1)))) *
      (quadH1NormFactor l * (-4 / ((l : ℝ) * (2 * (l : ℝ) - 1)))) =
      16 * quadH1NormFactor k * quadH1NormFactor l /
        ((k : ℝ) * (2 * (k : ℝ) - 1) * (l : ℝ) * (2 * (l : ℝ) - 1)) := by
    rw [mul_div_assoc', mul_div_assoc', div_mul_div_comm]; ring
  rw [← hmul, h1, h2, mul_one, one_mul]

/-- Closed reference hexahedron `[-1, 1]^3` in `Vec3`. -/
@[expose] def refHexahedron : Set Vec3 :=
  {p | p 0 ∈ Icc (-1 : ℝ) 1 ∧ p 1 ∈ Icc (-1 : ℝ) 1 ∧ p 2 ∈ Icc (-1 : ℝ) 1}

/-- Membership characterization for `refHexahedron`. -/
@[simp] theorem mem_refHexahedron_iff {p : Vec3} :
    p ∈ refHexahedron ↔ -1 ≤ p 0 ∧ p 0 ≤ 1 ∧ -1 ≤ p 1 ∧ p 1 ≤ 1 ∧ -1 ≤ p 2 ∧ p 2 ≤ 1 := by
  simp only [refHexahedron, mem_ofPred_eq, mem_Icc]; tauto

/-- `refHexahedron` is compact. -/
theorem isCompact_refHexahedron : IsCompact refHexahedron := by
  have heq : refHexahedron = (fun q : ℝ × ℝ × ℝ ↦ vec3 q.1 q.2.1 q.2.2) ''
      (Icc (-1 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := by
    ext p
    exact ⟨fun hp ↦ ⟨(p 0, p 1, p 2), ⟨hp.1, hp.2.1, hp.2.2⟩, vec3_eta p⟩,
      fun ⟨_, hq, hp⟩ ↦ hp ▸ ⟨hq.1, hq.2.1, hq.2.2⟩⟩
  rw [heq]
  exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image continuous_vec3

/-- Standard `H^1` interior bubble basis function on `refHexahedron`. -/
noncomputable def hexH1Basis (i j m : ℕ) (p : Vec3) : ℝ :=
  (integratedLegendrePoly i).eval (p 0) * (integratedLegendrePoly j).eval (p 1) *
    (integratedLegendrePoly m).eval (p 2)

/-- Explicit evaluation formula for `hexH1Basis`. -/
theorem hexH1Basis_def (i j m : ℕ) :
    hexH1Basis i j m = fun p : Vec3 ↦
      (integratedLegendrePoly i).eval (p 0) * (integratedLegendrePoly j).eval (p 1) *
        (integratedLegendrePoly m).eval (p 2) := by rfl

/-- Pointwise evaluation of `hexH1Basis`. -/
@[simp] theorem hexH1Basis_apply (i j m : ℕ) (p : Vec3) :
    hexH1Basis i j m p =
      (integratedLegendrePoly i).eval (p 0) * (integratedLegendrePoly j).eval (p 1) *
        (integratedLegendrePoly m).eval (p 2) := by rfl

/-- Normalized hexahedral `H^1` dual function on `refHexahedron`. -/
noncomputable def hexH1Dual (k l n : ℕ) (p : Vec3) : ℝ :=
  quadH1Dual1D quadH1NormFactor k (p 0) * quadH1Dual1D quadH1NormFactor l (p 1) *
    quadH1Dual1D quadH1NormFactor n (p 2)

/-- Explicit evaluation formula for `hexH1Dual`. -/
theorem hexH1Dual_def (k l n : ℕ) :
    hexH1Dual k l n = fun p : Vec3 ↦
      quadH1Dual1D quadH1NormFactor k (p 0) * quadH1Dual1D quadH1NormFactor l (p 1) *
        quadH1Dual1D quadH1NormFactor n (p 2) := by rfl

/-- Pointwise evaluation of `hexH1Dual`. -/
theorem hexH1Dual_apply (k l n : ℕ) (p : Vec3) :
    hexH1Dual k l n p =
      quadH1Dual1D quadH1NormFactor k (p 0) * quadH1Dual1D quadH1NormFactor l (p 1) *
        quadH1Dual1D quadH1NormFactor n (p 2) := by rfl

private lemma integral_refHexahedron_mul (f g h : ℝ → ℝ)
    (hf : ContinuousOn f (Icc (-1) 1)) (hg : ContinuousOn g (Icc (-1) 1))
    (hh : ContinuousOn h (Icc (-1) 1)) :
    ∫ p in refHexahedron, f (p 0) * g (p 1) * h (p 2) =
      (∫ x in (-1 : ℝ)..1, f x) * (∫ y in (-1 : ℝ)..1, g y) * (∫ z in (-1 : ℝ)..1, h z) := by
  let e0 : Vec3 ≃ᵐ (Fin 3 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  let e1 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2
  let e2 : Vec2 ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  let e : Vec3 ≃ᵐ ℝ × Vec2 := e0.trans (e1.trans ((MeasurableEquiv.refl ℝ).prodCongr e2.symm))
  have he : ∀ z : ℝ, ∀ q : Vec2, e.symm (z, q) = vec3 (q 0) (q 1) z :=
    fun z q ↦ ext_vec3 rfl rfl rfl
  have hmp2 : MeasurePreserving e2 volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
    ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans <|
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).trans
        ((MeasurePreserving.id volume).prod (hmp2.symm e2))).symm e
  let I : Set ℝ := Icc (-1 : ℝ) 1
  have hpre : e.symm ⁻¹' refHexahedron = I ×ˢ refQuad := by
    ext ⟨z, q⟩
    simp only [mem_preimage, refHexahedron, mem_ofPred_eq, he, vec3_zero, vec3_one, vec3_two,
      mem_prod, mem_refQuad_iff, I]
    tauto
  have hc (i : Fin 3) : ContinuousOn (fun p : Vec3 ↦ p i) refHexahedron :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).continuousOn
  have hcont : ContinuousOn (fun p : Vec3 ↦ f (p 0) * g (p 1) * h (p 2)) refHexahedron :=
    ((hf.comp (hc 0) fun _ hp ↦ hp.1).mul (hg.comp (hc 1) fun _ hp ↦ hp.2.1)).mul
      (hh.comp (hc 2) fun _ hp ↦ hp.2.2)
  have hint : IntegrableOn (fun r ↦ f ((e.symm r) 0) * g ((e.symm r) 1) * h ((e.symm r) 2))
      (I ×ˢ refQuad) (volume.prod volume) := by
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr
      (hcont.integrableOn_compact isCompact_refHexahedron)
  rw [← hmp.setIntegral_preimage_emb e.symm.measurableEmbedding
      (fun p ↦ f (p 0) * g (p 1) * h (p 2)) refHexahedron, hpre,
    setIntegral_prod _ hint, intervalIntegral.integral_of_le (by norm_num),
    setIntegral_congr_set Ioc_ae_eq_Icc]
  have hinner : ∫ z in I,
        ∫ q in refQuad, f ((e.symm (z, q)) 0) * g ((e.symm (z, q)) 1) * h ((e.symm (z, q)) 2) =
      ∫ z in I, ((∫ x in (-1 : ℝ)..1, f x) * (∫ y in (-1 : ℝ)..1, g y)) * h z := by
    refine setIntegral_congr_fun measurableSet_Icc fun z _ ↦ ?_
    have hq : (fun q : Vec2 ↦
          f ((e.symm (z, q)) 0) * g ((e.symm (z, q)) 1) * h ((e.symm (z, q)) 2)) =
        fun q : Vec2 ↦ (f (q 0) * g (q 1)) * h z := by
      ext q; rw [he]; simp only [vec3_zero, vec3_one, vec3_two]
    rw [hq, integral_mul_const, integral_refQuad_mul f g hf hg]
  rw [hinner, ← setIntegral_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_const_mul,
    ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by norm_num),
    mul_comm]

/-- Normalized hexahedral biorthogonality (`main.tex:193`): `l2InnerScalar refHexahedron
(hexH1Basis i j m) (hexH1Dual k l n) = δ_{(i,j,m),(k,l,n)}` for `2 ≤ i, j, m, k, l, n`. -/
theorem hexH1Basis_biorthogonal {i j m k l n : ℕ}
    (hi : 2 ≤ i) (hj : 2 ≤ j) (hm : 2 ≤ m) (hk : 2 ≤ k) (hl : 2 ≤ l) (hn : 2 ≤ n) :
    l2InnerScalar refHexahedron (hexH1Basis i j m) (hexH1Dual k l n) =
      kroneckerDelta (i, j, m) (k, l, n) := by
  classical
  have h1d (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
      ∫ x in (-1 : ℝ)..1,
          (integratedLegendrePoly a).eval x * quadH1Dual1D quadH1NormFactor b x =
        kroneckerDelta a b := by
    have hf : (fun x : ℝ ↦ (integratedLegendrePoly a).eval x *
          quadH1Dual1D quadH1NormFactor b x) =
        fun x : ℝ ↦ quadH1NormFactor b *
          ((integratedLegendrePoly a).eval x * (Polynomial.jacobiPoly ℝ 1 1 (b - 2)).eval x) := by
      ext x; simp only [quadH1Dual1D_apply]; ring
    rw [hf, intervalIntegral.integral_const_mul,
      integral_integratedLegendrePoly_mul_jacobi_one_one ha hb]
    by_cases hab : a = b
    · subst hab; simp [quadH1NormFactor_mul ha]
    · simp [hab, kroneckerDelta_of_ne hab]
  have hrew : (fun p : Vec3 ↦ hexH1Basis i j m p * hexH1Dual k l n p) = fun p : Vec3 ↦
      ((integratedLegendrePoly i).eval (p 0) * quadH1Dual1D quadH1NormFactor k (p 0)) *
      ((integratedLegendrePoly j).eval (p 1) * quadH1Dual1D quadH1NormFactor l (p 1)) *
      ((integratedLegendrePoly m).eval (p 2) * quadH1Dual1D quadH1NormFactor n (p 2)) := by
    ext p; simp only [hexH1Basis_apply, hexH1Dual_apply]; ring
  have hcont (a b : ℕ) : ContinuousOn
      (fun x : ℝ ↦ (integratedLegendrePoly a).eval x * quadH1Dual1D quadH1NormFactor b x)
      (Icc (-1) 1) :=
    ((integratedLegendrePoly a).continuous.mul
      (continuous_const.mul (Polynomial.jacobiPoly ℝ 1 1 (b - 2)).continuous)).continuousOn
  rw [l2InnerScalar_def, hrew, integral_refHexahedron_mul _ _ _ (hcont i k) (hcont j l) (hcont m n),
    h1d i k hi hk, h1d j l hj hl, h1d m n hm hn, kroneckerDelta_prod_three]

/-! ### 2. Section 3.2: Triangular `H^1` Interior Bubbles and Duals -/

/-- Triangular `H^1` interior bubble basis function `u_{ij}^\triangle` (`eq:TrigFace`). -/
noncomputable def triH1Basis (i j : ℕ) (p : Vec2) : ℝ :=
  (integratedLegendrePoly i).eval (2 * p 0 / (1 - p 1)) * ((1 - p 1) / 2) ^ i *
    (integratedJacobiPoly (2 * (i : ℝ)) j).eval (p 1)

/-- Explicit evaluation formula for `triH1Basis`. -/
theorem triH1Basis_def (i j : ℕ) :
    triH1Basis i j = fun p : Vec2 ↦
      (integratedLegendrePoly i).eval (2 * p 0 / (1 - p 1)) * ((1 - p 1) / 2) ^ i *
        (integratedJacobiPoly (2 * (i : ℝ)) j).eval (p 1) := by rfl

/-- Pointwise evaluation of `triH1Basis`. -/
@[simp] theorem triH1Basis_apply (i j : ℕ) (p : Vec2) :
    triH1Basis i j p =
      (integratedLegendrePoly i).eval (2 * p 0 / (1 - p 1)) * ((1 - p 1) / 2) ^ i *
        (integratedJacobiPoly (2 * (i : ℝ)) j).eval (p 1) := by rfl

/-- Unnormalized triangular `H^1` dual function `\hat{b}_{kl}^\triangle` (`Dual:trig`). -/
noncomputable def triH1Dual (k l : ℕ) (p : Vec2) : ℝ :=
  (Polynomial.jacobiPoly ℝ 1 1 (k - 2)).eval (2 * p 0 / (1 - p 1)) * ((1 - p 1) / 2) ^ (k - 2) *
    (Polynomial.jacobiPoly ℝ (2 * (k : ℝ) - 1) 1 (l - 1)).eval (p 1)

/-- Explicit evaluation formula for `triH1Dual`. -/
theorem triH1Dual_def (k l : ℕ) :
    triH1Dual k l = fun p : Vec2 ↦
      (Polynomial.jacobiPoly ℝ 1 1 (k - 2)).eval (2 * p 0 / (1 - p 1)) *
        ((1 - p 1) / 2) ^ (k - 2) *
        (Polynomial.jacobiPoly ℝ (2 * (k : ℝ) - 1) 1 (l - 1)).eval (p 1) := by rfl

/-- Pointwise evaluation of `triH1Dual`. -/
@[simp] theorem triH1Dual_apply (k l : ℕ) (p : Vec2) :
    triH1Dual k l p =
      (Polynomial.jacobiPoly ℝ 1 1 (k - 2)).eval (2 * p 0 / (1 - p 1)) *
        ((1 - p 1) / 2) ^ (k - 2) *
        (Polynomial.jacobiPoly ℝ (2 * (k : ℝ) - 1) 1 (l - 1)).eval (p 1) := by rfl

/-- Exact diagonal pairing constant for `triH1Basis` and `triH1Dual`. -/
noncomputable def triH1Const (k l : ℕ) : ℝ :=
  -16 / ((k : ℝ) * (2 * (k : ℝ) - 1) * (2 * (l : ℝ) + 2 * (k : ℝ) - 1) *
    ((l : ℝ) + 2 * (k : ℝ) - 1))

/-- Explicit formula for `triH1Const`. -/
theorem triH1Const_def (k l : ℕ) :
    triH1Const k l =
      -16 / ((k : ℝ) * (2 * (k : ℝ) - 1) * (2 * (l : ℝ) + 2 * (k : ℝ) - 1) *
        ((l : ℝ) + 2 * (k : ℝ) - 1)) := by rfl

/-- Nonvanishing of `triH1Const k l` for `2 ≤ k` and `1 ≤ l`. -/
theorem triH1Const_ne_zero {k l : ℕ} (hk : 2 ≤ k) (hl : 1 ≤ l) : triH1Const k l ≠ 0 := by
  have hk_le : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hl_le : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  rw [triH1Const_def]
  exact div_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (by linarith) (by linarith)) (by linarith)) (by linarith))

/-- Normalized triangular `H^1` dual function. -/
noncomputable def triH1DualNorm (k l : ℕ) (p : Vec2) : ℝ :=
  (triH1Const k l)⁻¹ * triH1Dual k l p

/-- Explicit evaluation formula for `triH1DualNorm`. -/
theorem triH1DualNorm_def (k l : ℕ) :
    triH1DualNorm k l = fun p : Vec2 ↦ (triH1Const k l)⁻¹ * triH1Dual k l p := by rfl

/-- Pointwise evaluation of `triH1DualNorm`. -/
theorem triH1DualNorm_apply (k l : ℕ) (p : Vec2) :
    triH1DualNorm k l p = (triH1Const k l)⁻¹ * triH1Dual k l p := by rfl

/-- Continuity of `triH1Basis i j` on `refTriangle`. -/
theorem continuousOn_triH1Basis (i j : ℕ) : ContinuousOn (triH1Basis i j) refTriangle := by
  simp only [triH1Basis_def]
  exact (continuousOn_refTriangle_scale (natDegree_integratedLegendrePoly_le i)).mul
    ((integratedJacobiPoly (2 * (i : ℝ)) j).continuous.comp
      (PiLp.continuous_apply 2 _ 1)).continuousOn

/-- Continuity of `triH1Dual k l` on `refTriangle`. -/
theorem continuousOn_triH1Dual (k l : ℕ) : ContinuousOn (triH1Dual k l) refTriangle := by
  simp only [triH1Dual_def]
  exact (continuousOn_refTriangle_scale (Polynomial.natDegree_jacobiPoly_le ℝ 1 1 (k - 2))).mul
    ((Polynomial.jacobiPoly ℝ (2 * (k : ℝ) - 1) 1 (l - 1)).continuous.comp
      (PiLp.continuous_apply 2 _ 1)).continuousOn

/-- Continuity of `triH1DualNorm k l` on `refTriangle`. -/
theorem continuousOn_triH1DualNorm (k l : ℕ) : ContinuousOn (triH1DualNorm k l) refTriangle :=
  continuousOn_const.mul (continuousOn_triH1Dual k l)

/-- Homogeneous Dirichlet trace of `triH1Basis i j` on all three edges of `refTriangle`. -/
theorem triH1Basis_eq_zero_on_boundary {i j : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j) {p : Vec2}
    (hb : p 1 = -1 ∨ 2 * p 0 = -(1 - p 1) ∨ 2 * p 0 = 1 - p 1) :
    triH1Basis i j p = 0 := by
  simp only [triH1Basis_apply]
  rcases hb with h | h | h
  · simp [h, eval_neg_one_integratedJacobiPoly (2 * (i : ℝ)) hj]
  · by_cases hy : p 1 = 1
    · simp [hy, zero_pow (by omega : i ≠ 0)]
    · have h1y : 1 - p 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
      have harg : 2 * p 0 / (1 - p 1) = -1 := by rw [h]; field_simp
      rw [harg, eval_neg_one_integratedLegendrePoly (by omega : 1 ≤ i), zero_mul, zero_mul]
  · by_cases hy : p 1 = 1
    · simp [hy, zero_pow (by omega : i ≠ 0)]
    · have h1y : 1 - p 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
      have harg : 2 * p 0 / (1 - p 1) = 1 := by rw [h]; field_simp
      rw [harg, eval_one_integratedLegendrePoly hi, zero_mul, zero_mul]

/-- `TauCeti.W1p` Sobolev regularity of `triH1Basis i j` on `openRefTriangle`. -/
theorem triH1Basis_mem_W1p (i j : ℕ) (q : ENNReal) [Fact (1 ≤ q)] :
    ∃ U : TauCeti.W1p volume ⟨openRefTriangle, isOpen_openRefTriangle⟩ q,
      TauCeti.W1p.value U =ᵐ[volume.restrict openRefTriangle] triH1Basis i j ∧
      TauCeti.W1p.gradient U =ᵐ[volume.restrict openRefTriangle] gradient (triH1Basis i j) := by
  let u_ext : Vec2 → ℝ := fun p ↦
    homogPolyEval (integratedLegendrePoly i) i (p 0) ((1 - p 1) / 2) *
      (integratedJacobiPoly (2 * (i : ℝ)) j).eval (p 1)
  have hu_ext : ContDiff ℝ 1 u_ext := by
    have c0 : ContDiff ℝ 1 (fun p : Vec2 ↦ p 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have c1 : ContDiff ℝ 1 (fun p : Vec2 ↦ p 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    exact (contDiff_homogPolyEval (integratedLegendrePoly i) i c0
      ((contDiff_const.sub c1).div_const 2)).mul
      ((contDiff_eval (integratedJacobiPoly (2 * (i : ℝ)) j)).comp c1)
  refine exists_W1p_of_eqOn_contDiff isCompact_refTriangle (fun p hp ↦ ?_) hu_ext (fun p hp ↦ ?_) q
  · have hmem : p ∈ openRefTriangle := hp
    rw [mem_openRefTriangle_iff] at hmem
    exact ⟨hmem.1.le, hmem.2.1.le, hmem.2.2.1.le, hmem.2.2.2.le⟩
  · have hmem : p ∈ openRefTriangle := hp
    rw [mem_openRefTriangle_iff] at hmem
    have h1y : (1 - p 1) / 2 ≠ 0 := by linarith [hmem.2.1]
    have hscale : 2 * p 0 / (1 - p 1) = p 0 / ((1 - p 1) / 2) := by field_simp
    have hev := eval_div_mul_pow_eq_homogPolyEval
      (natDegree_integratedLegendrePoly_le i) (u := p 0) (Or.inl h1y)
    simp only [triH1Basis_apply, u_ext]
    rw [hscale, hev]

/-- Lemma 3.1 Part 1 (`Dual:LemTrig`): triangular `H^1` biorthogonality on `refTriangle`. -/
theorem triH1Basis_biorthogonal {i j k l : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j)
    (hk : 2 ≤ k) (hl : 1 ≤ l) :
    l2InnerScalar refTriangle (triH1Basis i j) (triH1Dual k l) =
      triH1Const k l * kroneckerDelta i k * kroneckerDelta j l := by
  classical
  let f : ℝ → ℝ := fun η ↦ (integratedLegendrePoly i).eval η *
    (Polynomial.jacobiPoly ℝ 1 1 (k - 2)).eval η
  let g : ℝ → ℝ := fun y ↦ ((1 - y) / 2) ^ (i + k - 2) *
    (integratedJacobiPoly (2 * (i : ℝ)) j).eval y *
    (Polynomial.jacobiPoly ℝ (2 * (k : ℝ) - 1) 1 (l - 1)).eval y
  have hf : ContinuousOn f (Icc (-1) 1) :=
    ((integratedLegendrePoly i).continuous.mul
      (Polynomial.jacobiPoly ℝ 1 1 (k - 2)).continuous).continuousOn
  have hg : ContinuousOn g (Icc (-1) 1) :=
    contOn_half_sub_pow_mul (i + k - 2) _ _
  have hprod : ContinuousOn (fun p : Vec2 ↦ triH1Basis i j p * triH1Dual k l p) refTriangle :=
    (continuousOn_triH1Basis i j).mul (continuousOn_triH1Dual k l)
  have heq : ∀ η ∈ Ioo (-1 : ℝ) 1, ∀ y ∈ Ioo (-1 : ℝ) 1,
      triH1Basis i j (duffyTri η y) * triH1Dual k l (duffyTri η y) = f η * g y := by
    intro η _ y hy
    simp only [triH1Basis_apply, triH1Dual_apply, f, g]
    rw [two_mul_duffyTri_div hy.2.ne, duffyTri_one]
    have hexp : ((1 - y) / 2) ^ i * ((1 - y) / 2) ^ (k - 2) = ((1 - y) / 2) ^ (i + k - 2) := by
      rw [← pow_add, show i + (k - 2) = i + k - 2 by omega]
    rw [← hexp]; ring
  rw [l2InnerScalar_def, integral_refTriangle_duffy_mul hprod hf hg heq,
    integral_integratedLegendrePoly_mul_jacobi_one_one hi hk]
  by_cases hik : i = k
  · subst hik
    have hg_rew : (fun y : ℝ ↦ ((1 - y) / 2) * g y) = fun y : ℝ ↦
        ((1 - y) / 2) ^ (2 * i - 1) * (integratedJacobiPoly ((2 * i : ℕ) : ℝ) j).eval y *
          (Polynomial.jacobiPoly ℝ (((2 * i : ℕ) : ℝ) - 1) 1 (l - 1)).eval y := by
      ext y; simp only [g, Nat.cast_mul, Nat.cast_ofNat]
      rw [← mul_assoc, ← mul_assoc, ← pow_succ', show i + i - 2 + 1 = 2 * i - 1 by omega]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hg_rew,
      integral_half_one_sub_pow_mul_integratedJacobi_mul_jacobi (by omega : 1 ≤ 2 * i) hj hl]
    by_cases hjl : j = l
    · subst hjl
      simp only [↓reduceIte, kroneckerDelta_self, mul_one, triH1Const_def,
        Nat.cast_mul, Nat.cast_ofNat]
      rw [div_mul_div_comm]; congr 1 <;> ring
    · simp [hjl, kroneckerDelta_of_ne hjl]
  · simp [hik, kroneckerDelta_of_ne hik]

/-- Normalized triangular biorthogonality on `refTriangle`. -/
theorem triH1Basis_biorthogonal_norm {i j k l : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j)
    (hk : 2 ≤ k) (hl : 1 ≤ l) :
    l2InnerScalar refTriangle (triH1Basis i j) (triH1DualNorm k l) =
      kroneckerDelta (i, j) (k, l) := by
  have hrew : triH1DualNorm k l = (triH1Const k l)⁻¹ • triH1Dual k l := by
    ext p; simp [triH1DualNorm_apply]
  rw [hrew, l2InnerScalar_smul_right, triH1Basis_biorthogonal hi hj hk hl,
    ← kroneckerDelta_prod_two]
  have hne := triH1Const_ne_zero hk hl
  field_simp

/-- Normalized triangular biorthogonality on `openRefTriangle`. -/
theorem triH1Basis_biorthogonal_norm_open {i j k l : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j)
    (hk : 2 ≤ k) (hl : 1 ≤ l) :
    l2InnerScalar openRefTriangle (triH1Basis i j) (triH1DualNorm k l) =
      kroneckerDelta (i, j) (k, l) := by
  rw [l2InnerScalar_congr_set openRefTriangle_ae_eq_refTriangle]
  exact triH1Basis_biorthogonal_norm hi hj hk hl

/-! ### 3. Section 3.2: Tetrahedral `H^1` Interior Bubbles and Duals -/

/-- Tetrahedral `H^1` interior bubble basis function `u_{ijk}^\blacktriangle` (`eq:TrigFace`). -/
noncomputable def tetH1Basis (i j k : ℕ) (p : Vec3) : ℝ :=
  (integratedLegendrePoly i).eval (4 * p 0 / (1 - 2 * p 1 - p 2)) *
    ((1 - 2 * p 1 - p 2) / 4) ^ i *
    (integratedJacobiPoly (2 * (i : ℝ)) j).eval (2 * p 1 / (1 - p 2)) * ((1 - p 2) / 2) ^ j *
    (integratedJacobiPoly (2 * (i : ℝ) + 2 * (j : ℝ)) k).eval (p 2)

/-- Explicit evaluation formula for `tetH1Basis`. -/
theorem tetH1Basis_def (i j k : ℕ) :
    tetH1Basis i j k = fun p : Vec3 ↦
      (integratedLegendrePoly i).eval (4 * p 0 / (1 - 2 * p 1 - p 2)) *
        ((1 - 2 * p 1 - p 2) / 4) ^ i *
        (integratedJacobiPoly (2 * (i : ℝ)) j).eval (2 * p 1 / (1 - p 2)) * ((1 - p 2) / 2) ^ j *
        (integratedJacobiPoly (2 * (i : ℝ) + 2 * (j : ℝ)) k).eval (p 2) := by rfl

/-- Pointwise evaluation of `tetH1Basis`. -/
@[simp] theorem tetH1Basis_apply (i j k : ℕ) (p : Vec3) :
    tetH1Basis i j k p =
      (integratedLegendrePoly i).eval (4 * p 0 / (1 - 2 * p 1 - p 2)) *
        ((1 - 2 * p 1 - p 2) / 4) ^ i *
        (integratedJacobiPoly (2 * (i : ℝ)) j).eval (2 * p 1 / (1 - p 2)) * ((1 - p 2) / 2) ^ j *
        (integratedJacobiPoly (2 * (i : ℝ) + 2 * (j : ℝ)) k).eval (p 2) := by rfl

/-- Repaired unnormalized tetrahedral `H^1` dual function `b_{lnm}^\blacktriangle`
(`main.tex:242` repaired). -/
noncomputable def tetH1Dual (l n m : ℕ) (p : Vec3) : ℝ :=
  (Polynomial.jacobiPoly ℝ 1 1 (l - 2)).eval (4 * p 0 / (1 - 2 * p 1 - p 2)) *
    ((1 - 2 * p 1 - p 2) / 4) ^ (l - 2) *
    (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) - 1) 1 (n - 1)).eval (2 * p 1 / (1 - p 2)) *
    ((1 - p 2) / 2) ^ (n - 1) *
    (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) + 2 * (n : ℝ) - 1) 1 (m - 1)).eval (p 2)

/-- Explicit evaluation formula for `tetH1Dual`. -/
theorem tetH1Dual_def (l n m : ℕ) :
    tetH1Dual l n m = fun p : Vec3 ↦
      (Polynomial.jacobiPoly ℝ 1 1 (l - 2)).eval (4 * p 0 / (1 - 2 * p 1 - p 2)) *
        ((1 - 2 * p 1 - p 2) / 4) ^ (l - 2) *
        (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) - 1) 1 (n - 1)).eval (2 * p 1 / (1 - p 2)) *
        ((1 - p 2) / 2) ^ (n - 1) *
        (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) + 2 * (n : ℝ) - 1) 1 (m - 1)).eval (p 2) := by rfl

/-- Pointwise evaluation of `tetH1Dual`. -/
@[simp] theorem tetH1Dual_apply (l n m : ℕ) (p : Vec3) :
    tetH1Dual l n m p =
      (Polynomial.jacobiPoly ℝ 1 1 (l - 2)).eval (4 * p 0 / (1 - 2 * p 1 - p 2)) *
        ((1 - 2 * p 1 - p 2) / 4) ^ (l - 2) *
        (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) - 1) 1 (n - 1)).eval (2 * p 1 / (1 - p 2)) *
        ((1 - p 2) / 2) ^ (n - 1) *
        (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) + 2 * (n : ℝ) - 1) 1 (m - 1)).eval (p 2) := by rfl

/-- Exact diagonal pairing constant `\tilde{c}` for `tetH1Basis` and `tetH1Dual`. -/
noncomputable def tetH1Const (l n m : ℕ) : ℝ :=
  -64 / ((l : ℝ) * (2 * (l : ℝ) - 1) * (2 * (n : ℝ) + 2 * (l : ℝ) - 1) *
    ((n : ℝ) + 2 * (l : ℝ) - 1) * (2 * (m : ℝ) + 2 * (l : ℝ) + 2 * (n : ℝ) - 1) *
    ((m : ℝ) + 2 * (l : ℝ) + 2 * (n : ℝ) - 1))

/-- Explicit formula for `tetH1Const`. -/
theorem tetH1Const_def (l n m : ℕ) :
    tetH1Const l n m =
      -64 / ((l : ℝ) * (2 * (l : ℝ) - 1) * (2 * (n : ℝ) + 2 * (l : ℝ) - 1) *
        ((n : ℝ) + 2 * (l : ℝ) - 1) * (2 * (m : ℝ) + 2 * (l : ℝ) + 2 * (n : ℝ) - 1) *
        ((m : ℝ) + 2 * (l : ℝ) + 2 * (n : ℝ) - 1)) := by rfl

/-- Nonvanishing of `tetH1Const l n m` for `2 ≤ l`, `1 ≤ n`, `1 ≤ m`. -/
theorem tetH1Const_ne_zero {l n m : ℕ} (hl : 2 ≤ l) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    tetH1Const l n m ≠ 0 := by
  have hl_le : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hn_le : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm_le : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [tetH1Const_def]
  exact div_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by linarith) (by linarith)) (by linarith)) (by linarith)) (by linarith))
    (by linarith))

/-- Normalized tetrahedral `H^1` dual function. -/
noncomputable def tetH1DualNorm (l n m : ℕ) (p : Vec3) : ℝ :=
  (tetH1Const l n m)⁻¹ * tetH1Dual l n m p

/-- Explicit evaluation formula for `tetH1DualNorm`. -/
theorem tetH1DualNorm_def (l n m : ℕ) :
    tetH1DualNorm l n m = fun p : Vec3 ↦ (tetH1Const l n m)⁻¹ * tetH1Dual l n m p := by rfl

/-- Pointwise evaluation of `tetH1DualNorm`. -/
theorem tetH1DualNorm_apply (l n m : ℕ) (p : Vec3) :
    tetH1DualNorm l n m p = (tetH1Const l n m)⁻¹ * tetH1Dual l n m p := by rfl

/-- Continuity of `tetH1Basis i j k` on `refTetrahedron`. -/
theorem continuousOn_tetH1Basis (i j k : ℕ) :
    ContinuousOn (tetH1Basis i j k) refTetrahedron := by
  have hx := continuousOn_refTetrahedron_scale_x (natDegree_integratedLegendrePoly_le i)
  have hy := continuousOn_refTetrahedron_scale_y
    (natDegree_integratedJacobiPoly_le (2 * (i : ℝ)) j)
  have hz : ContinuousOn
      (fun p : Vec3 ↦ (integratedJacobiPoly (2 * (i : ℝ) + 2 * (j : ℝ)) k).eval (p 2))
      refTetrahedron :=
    ((integratedJacobiPoly (2 * (i : ℝ) + 2 * (j : ℝ)) k).continuous.comp
      (PiLp.continuous_apply 2 _ 2)).continuousOn
  refine ((hx.mul hy).mul hz).congr fun p _ ↦ ?_
  simp only [Pi.mul_apply, tetH1Basis_apply]; ring

/-- Continuity of `tetH1Dual l n m` on `refTetrahedron`. -/
theorem continuousOn_tetH1Dual (l n m : ℕ) :
    ContinuousOn (tetH1Dual l n m) refTetrahedron := by
  have hx := continuousOn_refTetrahedron_scale_x (Polynomial.natDegree_jacobiPoly_le ℝ 1 1 (l - 2))
  have hy := continuousOn_refTetrahedron_scale_y
    (Polynomial.natDegree_jacobiPoly_le ℝ (2 * (l : ℝ) - 1) 1 (n - 1))
  have hz : ContinuousOn
      (fun p : Vec3 ↦ (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) + 2 * (n : ℝ) - 1) 1
        (m - 1)).eval (p 2)) refTetrahedron :=
    ((Polynomial.jacobiPoly ℝ (2 * (l : ℝ) + 2 * (n : ℝ) - 1) 1 (m - 1)).continuous.comp
      (PiLp.continuous_apply 2 _ 2)).continuousOn
  refine ((hx.mul hy).mul hz).congr fun p _ ↦ ?_
  simp only [Pi.mul_apply, tetH1Dual_apply]; ring

/-- Continuity of `tetH1DualNorm l n m` on `refTetrahedron`. -/
theorem continuousOn_tetH1DualNorm (l n m : ℕ) :
    ContinuousOn (tetH1DualNorm l n m) refTetrahedron :=
  continuousOn_const.mul (continuousOn_tetH1Dual l n m)

/-- Homogeneous Dirichlet trace of `tetH1Basis i j k` on all four faces of `refTetrahedron`. -/
theorem tetH1Basis_eq_zero_on_boundary {i j k : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    {p : Vec3}
    (hb : p 2 = -1 ∨ 2 * p 1 = -(1 - p 2) ∨ 4 * p 0 = -(1 - 2 * p 1 - p 2) ∨
      4 * p 0 = 1 - 2 * p 1 - p 2) :
    tetH1Basis i j k p = 0 := by
  simp only [tetH1Basis_apply]
  rcases hb with h | h | h | h
  · simp [h, eval_neg_one_integratedJacobiPoly (2 * (i : ℝ) + 2 * (j : ℝ)) hk]
  · by_cases hz : p 2 = 1
    · simp [hz, zero_pow (by omega : j ≠ 0)]
    · have h1z : 1 - p 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
      have harg : 2 * p 1 / (1 - p 2) = -1 := by rw [h]; field_simp
      rw [harg, eval_neg_one_integratedJacobiPoly (2 * (i : ℝ)) hj]; ring
  · by_cases hw : 1 - 2 * p 1 - p 2 = 0
    · simp [hw, zero_pow (by omega : i ≠ 0)]
    · have harg : 4 * p 0 / (1 - 2 * p 1 - p 2) = -1 := by rw [h]; field_simp
      rw [harg, eval_neg_one_integratedLegendrePoly (by omega : 1 ≤ i)]; ring
  · by_cases hw : 1 - 2 * p 1 - p 2 = 0
    · simp [hw, zero_pow (by omega : i ≠ 0)]
    · have harg : 4 * p 0 / (1 - 2 * p 1 - p 2) = 1 := by rw [h]; field_simp
      rw [harg, eval_one_integratedLegendrePoly hi]; ring

/-- `TauCeti.W1p` Sobolev regularity of `tetH1Basis i j k` on `openRefTetrahedron`. -/
theorem tetH1Basis_mem_W1p (i j k : ℕ) (q : ENNReal) [Fact (1 ≤ q)] :
    ∃ U : TauCeti.W1p volume ⟨openRefTetrahedron, isOpen_openRefTetrahedron⟩ q,
      TauCeti.W1p.value U =ᵐ[volume.restrict openRefTetrahedron] tetH1Basis i j k ∧
      TauCeti.W1p.gradient U =ᵐ[volume.restrict openRefTetrahedron]
        gradient (tetH1Basis i j k) := by
  let u_ext : Vec3 → ℝ := fun p ↦
    homogPolyEval (integratedLegendrePoly i) i (p 0) ((1 - 2 * p 1 - p 2) / 4) *
      homogPolyEval (integratedJacobiPoly (2 * (i : ℝ)) j) j (p 1) ((1 - p 2) / 2) *
      (integratedJacobiPoly (2 * (i : ℝ) + 2 * (j : ℝ)) k).eval (p 2)
  have hu_ext : ContDiff ℝ 1 u_ext := by
    have c0 : ContDiff ℝ 1 (fun p : Vec3 ↦ p 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
    have c1 : ContDiff ℝ 1 (fun p : Vec3 ↦ p 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
    have c2 : ContDiff ℝ 1 (fun p : Vec3 ↦ p 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
    exact ((contDiff_homogPolyEval (integratedLegendrePoly i) i c0
        (((contDiff_const.sub (contDiff_const.mul c1)).sub c2).div_const 4)).mul
      (contDiff_homogPolyEval (integratedJacobiPoly (2 * (i : ℝ)) j) j c1
        ((contDiff_const.sub c2).div_const 2))).mul
      ((contDiff_eval (integratedJacobiPoly (2 * (i : ℝ) + 2 * (j : ℝ)) k)).comp c2)
  refine exists_W1p_of_eqOn_contDiff isCompact_refTetrahedron (fun p hp ↦ ?_) hu_ext
    (fun p hp ↦ ?_) q
  · have hmem : p ∈ openRefTetrahedron := hp
    rw [mem_openRefTetrahedron_iff] at hmem
    exact ⟨hmem.1.le, hmem.2.1.le, hmem.2.2.1.le, hmem.2.2.2.1.le, hmem.2.2.2.2.1.le,
      hmem.2.2.2.2.2.le⟩
  · have hmem : p ∈ openRefTetrahedron := hp
    rw [mem_openRefTetrahedron_iff] at hmem
    have h1z : (1 - p 2) / 2 ≠ 0 := by linarith [hmem.2.1]
    have hw0 : (1 - 2 * p 1 - p 2) / 4 ≠ 0 := by linarith [hmem.2.2.2.1, hmem.2.2.2.2.1]
    have hsx : 4 * p 0 / (1 - 2 * p 1 - p 2) = p 0 / ((1 - 2 * p 1 - p 2) / 4) := by field_simp
    have hsy : 2 * p 1 / (1 - p 2) = p 1 / ((1 - p 2) / 2) := by field_simp
    have hevx := eval_div_mul_pow_eq_homogPolyEval
      (natDegree_integratedLegendrePoly_le i) (u := p 0) (Or.inl hw0)
    have hevy := eval_div_mul_pow_eq_homogPolyEval
      (natDegree_integratedJacobiPoly_le (2 * (i : ℝ)) j) (u := p 1) (Or.inl h1z)
    simp only [tetH1Basis_apply, u_ext]
    rw [hsx, hsy, hevx, mul_assoc _ ((integratedJacobiPoly (2 * (i : ℝ)) j).eval _) _, hevy]

/-- Lemma 3.1 Part 2 (`Dual:tet`): tetrahedral `H^1` biorthogonality on `refTetrahedron`. -/
theorem tetH1Basis_biorthogonal {i j k l n m : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hl : 2 ≤ l) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    l2InnerScalar refTetrahedron (tetH1Basis i j k) (tetH1Dual l n m) =
      tetH1Const l n m * kroneckerDelta i l * kroneckerDelta j n * kroneckerDelta k m := by
  classical
  let f : ℝ → ℝ := fun η ↦ (integratedLegendrePoly i).eval η *
    (Polynomial.jacobiPoly ℝ 1 1 (l - 2)).eval η
  let g : ℝ → ℝ := fun χ ↦ ((1 - χ) / 2) ^ (i + l - 2) *
    (integratedJacobiPoly (2 * (i : ℝ)) j).eval χ *
    (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) - 1) 1 (n - 1)).eval χ
  let h : ℝ → ℝ := fun z ↦ ((1 - z) / 2) ^ (i + j + (l - 2) + (n - 1)) *
    (integratedJacobiPoly (2 * (i : ℝ) + 2 * (j : ℝ)) k).eval z *
    (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) + 2 * (n : ℝ) - 1) 1 (m - 1)).eval z
  have hf : ContinuousOn f (Icc (-1) 1) :=
    ((integratedLegendrePoly i).continuous.mul
      (Polynomial.jacobiPoly ℝ 1 1 (l - 2)).continuous).continuousOn
  have hg : ContinuousOn g (Icc (-1) 1) := contOn_half_sub_pow_mul (i + l - 2) _ _
  have hh : ContinuousOn h (Icc (-1) 1) :=
    contOn_half_sub_pow_mul (i + j + (l - 2) + (n - 1)) _ _
  have hprod : ContinuousOn (fun p : Vec3 ↦ tetH1Basis i j k p * tetH1Dual l n m p)
      refTetrahedron :=
    (continuousOn_tetH1Basis i j k).mul (continuousOn_tetH1Dual l n m)
  have heq : ∀ η ∈ Ioo (-1 : ℝ) 1, ∀ χ ∈ Ioo (-1 : ℝ) 1, ∀ z ∈ Ioo (-1 : ℝ) 1,
      tetH1Basis i j k (duffyTet η χ z) * tetH1Dual l n m (duffyTet η χ z) = f η * g χ * h z := by
    intro η _ χ hχ z hz
    simp only [tetH1Basis_apply, tetH1Dual_apply, f, g, h]
    rw [four_mul_duffyTet_div hχ.2.ne hz.2.ne, two_mul_duffyTet_div hz.2.ne,
      one_sub_two_duffyTet_sub_eq, duffyTet_two, mul_pow, mul_pow]
    have hexp_χ : ((1 - χ) / 2) ^ i * ((1 - χ) / 2) ^ (l - 2) = ((1 - χ) / 2) ^ (i + l - 2) := by
      rw [← pow_add, show i + (l - 2) = i + l - 2 by omega]
    have hexp_z : ((1 - z) / 2) ^ i * ((1 - z) / 2) ^ j * ((1 - z) / 2) ^ (l - 2) *
        ((1 - z) / 2) ^ (n - 1) = ((1 - z) / 2) ^ (i + j + (l - 2) + (n - 1)) := by
      simp only [← pow_add]
    rw [← hexp_χ, ← hexp_z]; ring
  rw [l2InnerScalar_def, integral_refTetrahedron_duffy_mul hprod hf hg hh heq,
    integral_integratedLegendrePoly_mul_jacobi_one_one hi hl]
  by_cases hil : i = l
  · subst hil
    have hg_rew : (fun χ : ℝ ↦ ((1 - χ) / 2) * g χ) = fun χ : ℝ ↦
        ((1 - χ) / 2) ^ (2 * i - 1) * (integratedJacobiPoly ((2 * i : ℕ) : ℝ) j).eval χ *
          (Polynomial.jacobiPoly ℝ (((2 * i : ℕ) : ℝ) - 1) 1 (n - 1)).eval χ := by
      ext χ; simp only [g, Nat.cast_mul, Nat.cast_ofNat]
      rw [← mul_assoc, ← mul_assoc, ← pow_succ', show i + i - 2 + 1 = 2 * i - 1 by omega]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hg_rew,
      integral_half_one_sub_pow_mul_integratedJacobi_mul_jacobi (by omega : 1 ≤ 2 * i) hj hn]
    by_cases hjn : j = n
    · subst hjn
      have hh_rew : (fun z : ℝ ↦ ((1 - z) / 2) ^ 2 * h z) = fun z : ℝ ↦
          ((1 - z) / 2) ^ (2 * i + 2 * j - 1) *
            (integratedJacobiPoly ((2 * i + 2 * j : ℕ) : ℝ) k).eval z *
            (Polynomial.jacobiPoly ℝ (((2 * i + 2 * j : ℕ) : ℝ) - 1) 1 (m - 1)).eval z := by
        ext z; simp only [h, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        rw [← mul_assoc, ← mul_assoc, ← pow_add,
          show 2 + (i + j + (i - 2) + (j - 1)) = 2 * i + 2 * j - 1 by omega]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hh_rew,
        integral_half_one_sub_pow_mul_integratedJacobi_mul_jacobi
          (by omega : 1 ≤ 2 * i + 2 * j) hk hm]
      by_cases hkm : k = m
      · subst hkm
        simp only [↓reduceIte, kroneckerDelta_self, mul_one, tetH1Const_def,
          Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        rw [div_mul_div_comm, div_mul_div_comm]; congr 1 <;> ring
      · simp [hkm, kroneckerDelta_of_ne hkm]
    · simp [hjn, kroneckerDelta_of_ne hjn]
  · simp [hil, kroneckerDelta_of_ne hil]

/-- Normalized tetrahedral biorthogonality on `refTetrahedron`. -/
theorem tetH1Basis_biorthogonal_norm {i j k l n m : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hl : 2 ≤ l) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    l2InnerScalar refTetrahedron (tetH1Basis i j k) (tetH1DualNorm l n m) =
      kroneckerDelta (i, j, k) (l, n, m) := by
  have hrew : tetH1DualNorm l n m = (tetH1Const l n m)⁻¹ • tetH1Dual l n m := by
    ext p; simp [tetH1DualNorm_apply]
  rw [hrew, l2InnerScalar_smul_right, tetH1Basis_biorthogonal hi hj hk hl hn hm,
    ← kroneckerDelta_prod_three]
  have hne := tetH1Const_ne_zero hl hn hm
  field_simp

/-- Normalized tetrahedral biorthogonality on `openRefTetrahedron`. -/
theorem tetH1Basis_biorthogonal_norm_open {i j k l n m : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j)
    (hk : 1 ≤ k) (hl : 2 ≤ l) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    l2InnerScalar openRefTetrahedron (tetH1Basis i j k) (tetH1DualNorm l n m) =
      kroneckerDelta (i, j, k) (l, n, m) := by
  rw [l2InnerScalar_congr_set openRefTetrahedron_ae_eq_refTetrahedron]
  exact tetH1Basis_biorthogonal_norm hi hj hk hl hn hm

/-- Literal un-repaired expression from `main.tex:242` mixing primal `(i, j)` and dual
`(l, n, m)` indices and writing `(P_n^{(2i-1,1)}(2z/(1-y)))^{n-1} P_m^{(2i+2j-1,1)}(z)`. -/
noncomputable def tetH1DualLiteral (i j l n m : ℕ) (p : Vec3) : ℝ :=
  (Polynomial.jacobiPoly ℝ 1 1 (l - 2)).eval (4 * p 0 / (1 - 2 * p 1 - p 2)) *
    ((1 - 2 * p 1 - p 2) / 4) ^ (l - 2) *
    ((Polynomial.jacobiPoly ℝ (2 * (i : ℝ) - 1) 1 n).eval (2 * p 2 / (1 - p 1))) ^ (n - 1) *
    (Polynomial.jacobiPoly ℝ (2 * (i : ℝ) + 2 * (j : ℝ) - 1) 1 m).eval (p 2)

/-- Genuine-carrier counterexample to the literal `main.tex:242` display: at `(i, j, k) =
(2, 1, 2) ≠ (2, 1, 1) = (l, n, m)`, the pairing over `refTetrahedron` equals `-8 / 945 ≠ 0`. -/
theorem l2InnerScalar_tetH1Basis_tetH1DualLiteral_ne_zero :
    l2InnerScalar refTetrahedron (tetH1Basis 2 1 2) (tetH1DualLiteral 2 1 2 1 1) ≠ 0 := by
  let f : ℝ → ℝ := fun η ↦ (integratedLegendrePoly 2).eval η *
    (Polynomial.jacobiPoly ℝ 1 1 0).eval η
  let g : ℝ → ℝ := fun χ ↦ ((1 - χ) / 2) ^ 2 * (integratedJacobiPoly 4 1).eval χ * (1 : ℝ[X]).eval χ
  let h : ℝ → ℝ := fun z ↦ ((1 - z) / 2) ^ 3 * (integratedJacobiPoly 6 2).eval z *
    (Polynomial.jacobiPoly ℝ 5 1 1).eval z
  have hf : ContinuousOn f (Icc (-1) 1) :=
    ((integratedLegendrePoly 2).continuous.mul
      (Polynomial.jacobiPoly ℝ 1 1 0).continuous).continuousOn
  have hg : ContinuousOn g (Icc (-1) 1) := contOn_half_sub_pow_mul 2 _ _
  have hh : ContinuousOn h (Icc (-1) 1) := contOn_half_sub_pow_mul 3 _ _
  have hprod : ContinuousOn
      (fun p : Vec3 ↦ tetH1Basis 2 1 2 p * tetH1DualLiteral 2 1 2 1 1 p) refTetrahedron := by
    refine (continuousOn_tetH1Basis 2 1 2).mul ?_
    have h1 := continuousOn_refTetrahedron_scale_x (Polynomial.natDegree_jacobiPoly_le ℝ 1 1 0)
    have h2 : ContinuousOn (fun p : Vec3 ↦ (Polynomial.jacobiPoly ℝ 5 1 1).eval (p 2))
        refTetrahedron :=
      ((Polynomial.jacobiPoly ℝ 5 1 1).continuous.comp
        (PiLp.continuous_apply 2 _ 2)).continuousOn
    refine (h1.mul h2).congr fun p _ ↦ ?_
    simp only [Pi.mul_apply, tetH1DualLiteral, Nat.cast_ofNat, Nat.sub_self, pow_zero, mul_one]
    norm_num
  have heq : ∀ η ∈ Ioo (-1 : ℝ) 1, ∀ χ ∈ Ioo (-1 : ℝ) 1, ∀ z ∈ Ioo (-1 : ℝ) 1,
      tetH1Basis 2 1 2 (duffyTet η χ z) * tetH1DualLiteral 2 1 2 1 1 (duffyTet η χ z) =
        f η * g χ * h z := by
    intro η _ χ hχ z hz
    simp only [tetH1Basis_apply, tetH1DualLiteral, f, g, h, Polynomial.eval_one, mul_one]
    rw [four_mul_duffyTet_div hχ.2.ne hz.2.ne, two_mul_duffyTet_div hz.2.ne,
      one_sub_two_duffyTet_sub_eq, duffyTet_two, mul_pow]
    norm_num; ring
  rw [l2InnerScalar_def, integral_refTetrahedron_duffy_mul hprod hf hg hh heq]
  have hint_f : ∫ η in (-1 : ℝ)..1, f η = -(2 / 3 : ℝ) := by
    have hval := integral_integratedLegendrePoly_mul_jacobi_one_one (i := 2) (k := 2)
      (by omega) (by omega)
    change ∫ η in (-1 : ℝ)..1, (integratedLegendrePoly 2).eval η *
      (Polynomial.jacobiPoly ℝ 1 1 (2 - 2)).eval η = _
    rw [hval]; norm_num
  have hint_g : ∫ χ in (-1 : ℝ)..1, ((1 - χ) / 2) * g χ = 1 / 5 := by
    have hrew_g : (fun χ : ℝ ↦ ((1 - χ) / 2) * g χ) = fun χ : ℝ ↦
        ((1 - χ) / 2) ^ (4 - 1) * (integratedJacobiPoly ((4 : ℕ) : ℝ) 1).eval χ *
          (Polynomial.jacobiPoly ℝ (((4 : ℕ) : ℝ) - 1) 1 (1 - 1)).eval χ := by
      ext χ; simp only [g, Nat.cast_ofNat, Polynomial.eval_one, mul_one, Nat.sub_self,
        Polynomial.jacobiPoly_zero]; ring
    rw [hrew_g, integral_half_one_sub_pow_mul_integratedJacobi_mul_jacobi (s := 4) (j := 1) (l := 1)
      (by omega) (by omega) (by omega)]
    norm_num
  have hint_h : ∫ z in (-1 : ℝ)..1, ((1 - z) / 2) ^ 2 * h z = 4 / 63 := by
    have hrew_h : (fun z : ℝ ↦ ((1 - z) / 2) ^ 2 * h z) = fun z : ℝ ↦
        ((1 - z) / 2) ^ (6 - 1) * (integratedJacobiPoly ((6 : ℕ) : ℝ) 2).eval z *
          (Polynomial.jacobiPoly ℝ (((6 : ℕ) : ℝ) - 1) 1 (2 - 1)).eval z := by
      ext z; simp only [h, Nat.cast_ofNat]; norm_num; ring
    rw [hrew_h, integral_half_one_sub_pow_mul_integratedJacobi_mul_jacobi (s := 6) (j := 2) (l := 2)
      (by omega) (by omega) (by omega)]
    norm_num
  rw [hint_f, hint_g, hint_h]; norm_num

/-! ### 4. Section 5: Concrete `H^1` Petrov–Galerkin Instantiations -/

/-- Finite index set `{(i, j) | 2 ≤ i ≤ p ∧ 2 ≤ j ≤ p}` for degree-`p` quadrilateral `H^1`
interior bubbles (`sec:Con`, `main.tex:924-939`). -/
abbrev QuadH1Idx (p : ℕ) : Type :=
  {idx : ℕ × ℕ // idx ∈ Finset.Icc 2 p ×ˢ Finset.Icc 2 p}

/-- Lower bound `2 ≤ idx.1.1` for `idx : QuadH1Idx p`. -/
theorem QuadH1Idx.fst_ge {p : ℕ} (idx : QuadH1Idx p) : 2 ≤ idx.1.1 :=
  (Finset.mem_Icc.mp (Finset.mem_product.mp idx.2).1).1

/-- Lower bound `2 ≤ idx.1.2` for `idx : QuadH1Idx p`. -/
theorem QuadH1Idx.snd_ge {p : ℕ} (idx : QuadH1Idx p) : 2 ≤ idx.1.2 :=
  (Finset.mem_Icc.mp (Finset.mem_product.mp idx.2).2).1

/-- Nonempty witness `(2, 2) ∈ QuadH1Idx 2`. -/
def quadH1IdxWitness : QuadH1Idx 2 := ⟨(2, 2), by decide⟩

/-- Bundled degree-`p` quadrilateral `H^1` primal family in `contOnSubmodule refQuad ℝ`. -/
noncomputable def quadH1PrimalFamily (p : ℕ) (idx : QuadH1Idx p) :
    contOnSubmodule refQuad ℝ :=
  ⟨quadH1Basis idx.1.1 idx.1.2,
    mem_contOnSubmodule_iff.mpr (continuous_quadH1Basis idx.1.1 idx.1.2).continuousOn⟩

/-- Bundled degree-`p` quadrilateral `H^1` normalized dual family in `contOnSubmodule refQuad ℝ`. -/
noncomputable def quadH1DualFamily (p : ℕ) (idx : QuadH1Idx p) :
    contOnSubmodule refQuad ℝ :=
  ⟨quadH1Dual idx.1.1 idx.1.2,
    mem_contOnSubmodule_iff.mpr (continuous_quadH1Dual idx.1.1 idx.1.2).continuousOn⟩

/-- Biorthogonality of `quadH1PrimalFamily p` and `quadH1DualFamily p`. -/
theorem quadH1_biorthogonal_bilin (p : ℕ) (a b : QuadH1Idx p) :
    l2BilinScalar isCompact_refQuad (quadH1PrimalFamily p a) (quadH1DualFamily p b) =
      kroneckerDelta a b := by
  classical
  rw [l2BilinScalar_apply]
  change l2InnerScalar refQuad (quadH1Basis a.1.1 a.1.2) (quadH1Dual b.1.1 b.1.2) = _
  rw [quadH1Basis_biorthogonal a.fst_ge a.snd_ge b.fst_ge b.snd_ge]
  by_cases hab : a = b
  · subst hab; simp
  · exact (kroneckerDelta_of_ne (fun h ↦ hab (Subtype.ext (Prod.ext
      (congr_arg Prod.fst h) (congr_arg Prod.snd h))))).trans (kroneckerDelta_of_ne hab).symm

/-- Quadrilateral `H^1` Petrov–Galerkin projection idempotence, variational orthogonality, and
linear independence (`sec:Con`, `main.tex:930-939`). -/
theorem quadH1_petrovGalerkin (p : ℕ) :
    (∀ u, biorthogonalProj (l2BilinScalar isCompact_refQuad)
        (quadH1PrimalFamily p) (quadH1DualFamily p)
        (biorthogonalProj (l2BilinScalar isCompact_refQuad)
          (quadH1PrimalFamily p) (quadH1DualFamily p) u) =
      biorthogonalProj (l2BilinScalar isCompact_refQuad)
        (quadH1PrimalFamily p) (quadH1DualFamily p) u) ∧
    (∀ u {v}, v ∈ Submodule.span ℝ (Set.range (quadH1DualFamily p)) →
      l2BilinScalar isCompact_refQuad
        (biorthogonalProj (l2BilinScalar isCompact_refQuad)
          (quadH1PrimalFamily p) (quadH1DualFamily p) u) v =
      l2BilinScalar isCompact_refQuad u v) ∧
    (LinearIndependent ℝ (quadH1PrimalFamily p) ∧
      LinearIndependent ℝ (quadH1DualFamily p)) :=
  ⟨fun u ↦ biorthogonalProj_idem _ _ _ (quadH1_biorthogonal_bilin p) u,
   fun u _ hv ↦ biorthogonalProj_petrovGalerkin _ _ _ (quadH1_biorthogonal_bilin p) u hv,
   linearIndependent_of_biorthogonal _ _ _ (quadH1_biorthogonal_bilin p)⟩

/-- Finite index set `{(i, j) | 2 ≤ i ∧ 1 ≤ j ∧ i + j ≤ p}` for degree-`p` triangular `H^1`
interior bubbles (`sec:Con`, `main.tex:924-939`). -/
abbrev TriH1Idx (p : ℕ) : Type :=
  {idx : ℕ × ℕ // idx ∈ (Finset.Icc 2 p ×ˢ Finset.Icc 1 p).filter (fun x ↦ x.1 + x.2 ≤ p)}

/-- Lower bound `2 ≤ idx.1.1` for `idx : TriH1Idx p`. -/
theorem TriH1Idx.fst_ge {p : ℕ} (idx : TriH1Idx p) : 2 ≤ idx.1.1 :=
  (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp idx.2).1).1).1

/-- Lower bound `1 ≤ idx.1.2` for `idx : TriH1Idx p`. -/
theorem TriH1Idx.snd_ge {p : ℕ} (idx : TriH1Idx p) : 1 ≤ idx.1.2 :=
  (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp idx.2).1).2).1

/-- Nonempty witness `(2, 1) ∈ TriH1Idx 3`. -/
def triH1IdxWitness : TriH1Idx 3 := ⟨(2, 1), by decide⟩

/-- Bundled degree-`p` triangular `H^1` primal family in `contOnSubmodule refTriangle ℝ`. -/
noncomputable def triH1PrimalFamily (p : ℕ) (idx : TriH1Idx p) :
    contOnSubmodule refTriangle ℝ :=
  ⟨triH1Basis idx.1.1 idx.1.2,
    mem_contOnSubmodule_iff.mpr (continuousOn_triH1Basis idx.1.1 idx.1.2)⟩

/-- Bundled degree-`p` triangular `H^1` normalized dual family in
`contOnSubmodule refTriangle ℝ`. -/
noncomputable def triH1DualFamily (p : ℕ) (idx : TriH1Idx p) :
    contOnSubmodule refTriangle ℝ :=
  ⟨triH1DualNorm idx.1.1 idx.1.2,
    mem_contOnSubmodule_iff.mpr (continuousOn_triH1DualNorm idx.1.1 idx.1.2)⟩

/-- Biorthogonality of `triH1PrimalFamily p` and `triH1DualFamily p`. -/
theorem triH1_biorthogonal_bilin (p : ℕ) (a b : TriH1Idx p) :
    l2BilinScalar isCompact_refTriangle (triH1PrimalFamily p a) (triH1DualFamily p b) =
      kroneckerDelta a b := by
  classical
  rw [l2BilinScalar_apply]
  change l2InnerScalar refTriangle (triH1Basis a.1.1 a.1.2) (triH1DualNorm b.1.1 b.1.2) = _
  rw [triH1Basis_biorthogonal_norm a.fst_ge a.snd_ge b.fst_ge b.snd_ge]
  by_cases hab : a = b
  · subst hab; simp
  · exact (kroneckerDelta_of_ne (fun h ↦ hab (Subtype.ext (Prod.ext
      (congr_arg Prod.fst h) (congr_arg Prod.snd h))))).trans (kroneckerDelta_of_ne hab).symm

/-- Triangular `H^1` Petrov–Galerkin projection idempotence, variational orthogonality, and
linear independence (`sec:Con`, `main.tex:930-939`). -/
theorem triH1_petrovGalerkin (p : ℕ) :
    (∀ u, biorthogonalProj (l2BilinScalar isCompact_refTriangle)
        (triH1PrimalFamily p) (triH1DualFamily p)
        (biorthogonalProj (l2BilinScalar isCompact_refTriangle)
          (triH1PrimalFamily p) (triH1DualFamily p) u) =
      biorthogonalProj (l2BilinScalar isCompact_refTriangle)
        (triH1PrimalFamily p) (triH1DualFamily p) u) ∧
    (∀ u {v}, v ∈ Submodule.span ℝ (Set.range (triH1DualFamily p)) →
      l2BilinScalar isCompact_refTriangle
        (biorthogonalProj (l2BilinScalar isCompact_refTriangle)
          (triH1PrimalFamily p) (triH1DualFamily p) u) v =
      l2BilinScalar isCompact_refTriangle u v) ∧
    (LinearIndependent ℝ (triH1PrimalFamily p) ∧
      LinearIndependent ℝ (triH1DualFamily p)) :=
  ⟨fun u ↦ biorthogonalProj_idem _ _ _ (triH1_biorthogonal_bilin p) u,
   fun u _ hv ↦ biorthogonalProj_petrovGalerkin _ _ _ (triH1_biorthogonal_bilin p) u hv,
   linearIndependent_of_biorthogonal _ _ _ (triH1_biorthogonal_bilin p)⟩

/-- Finite index set `{(i, j, k) | 2 ≤ i ∧ 1 ≤ j ∧ 1 ≤ k ∧ i + j + k ≤ p}` for degree-`p`
tetrahedral `H^1` interior bubbles (`sec:Con`, `main.tex:924-939`). -/
abbrev TetH1Idx (p : ℕ) : Type :=
  {idx : ℕ × ℕ × ℕ //
    idx ∈ (Finset.Icc 2 p ×ˢ (Finset.Icc 1 p ×ˢ Finset.Icc 1 p)).filter
      (fun x ↦ x.1 + x.2.1 + x.2.2 ≤ p)}

/-- Lower bound `2 ≤ idx.1.1` for `idx : TetH1Idx p`. -/
theorem TetH1Idx.fst_ge {p : ℕ} (idx : TetH1Idx p) : 2 ≤ idx.1.1 :=
  (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp idx.2).1).1).1

/-- Lower bound `1 ≤ idx.1.2.1` for `idx : TetH1Idx p`. -/
theorem TetH1Idx.snd_ge {p : ℕ} (idx : TetH1Idx p) : 1 ≤ idx.1.2.1 :=
  (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp
    (Finset.mem_filter.mp idx.2).1).2).1).1

/-- Lower bound `1 ≤ idx.1.2.2` for `idx : TetH1Idx p`. -/
theorem TetH1Idx.trd_ge {p : ℕ} (idx : TetH1Idx p) : 1 ≤ idx.1.2.2 :=
  (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp
    (Finset.mem_filter.mp idx.2).1).2).2).1

/-- Nonempty witness `(2, 1, 1) ∈ TetH1Idx 4`. -/
def tetH1IdxWitness : TetH1Idx 4 := ⟨(2, 1, 1), by decide⟩

/-- Bundled degree-`p` tetrahedral `H^1` primal family in `contOnSubmodule refTetrahedron ℝ`. -/
noncomputable def tetH1PrimalFamily (p : ℕ) (idx : TetH1Idx p) :
    contOnSubmodule refTetrahedron ℝ :=
  ⟨tetH1Basis idx.1.1 idx.1.2.1 idx.1.2.2,
    mem_contOnSubmodule_iff.mpr (continuousOn_tetH1Basis idx.1.1 idx.1.2.1 idx.1.2.2)⟩

/-- Bundled degree-`p` tetrahedral `H^1` normalized dual family in
`contOnSubmodule refTetrahedron ℝ`. -/
noncomputable def tetH1DualFamily (p : ℕ) (idx : TetH1Idx p) :
    contOnSubmodule refTetrahedron ℝ :=
  ⟨tetH1DualNorm idx.1.1 idx.1.2.1 idx.1.2.2,
    mem_contOnSubmodule_iff.mpr (continuousOn_tetH1DualNorm idx.1.1 idx.1.2.1 idx.1.2.2)⟩

/-- Biorthogonality of `tetH1PrimalFamily p` and `tetH1DualFamily p`. -/
theorem tetH1_biorthogonal_bilin (p : ℕ) (a b : TetH1Idx p) :
    l2BilinScalar isCompact_refTetrahedron (tetH1PrimalFamily p a) (tetH1DualFamily p b) =
      kroneckerDelta a b := by
  classical
  rw [l2BilinScalar_apply]
  change l2InnerScalar refTetrahedron (tetH1Basis a.1.1 a.1.2.1 a.1.2.2)
    (tetH1DualNorm b.1.1 b.1.2.1 b.1.2.2) = _
  rw [tetH1Basis_biorthogonal_norm a.fst_ge a.snd_ge a.trd_ge b.fst_ge b.snd_ge b.trd_ge]
  by_cases hab : a = b
  · subst hab; simp
  · exact (kroneckerDelta_of_ne (fun h ↦ hab (Subtype.ext (Prod.ext (congr_arg Prod.fst h)
      (Prod.ext (congr_arg (fun x ↦ x.2.1) h) (congr_arg (fun x ↦ x.2.2) h)))))).trans
      (kroneckerDelta_of_ne hab).symm

/-- Tetrahedral `H^1` Petrov–Galerkin projection idempotence, variational orthogonality, and
linear independence (`sec:Con`, `main.tex:930-939`). -/
theorem tetH1_petrovGalerkin (p : ℕ) :
    (∀ u, biorthogonalProj (l2BilinScalar isCompact_refTetrahedron)
        (tetH1PrimalFamily p) (tetH1DualFamily p)
        (biorthogonalProj (l2BilinScalar isCompact_refTetrahedron)
          (tetH1PrimalFamily p) (tetH1DualFamily p) u) =
      biorthogonalProj (l2BilinScalar isCompact_refTetrahedron)
        (tetH1PrimalFamily p) (tetH1DualFamily p) u) ∧
    (∀ u {v}, v ∈ Submodule.span ℝ (Set.range (tetH1DualFamily p)) →
      l2BilinScalar isCompact_refTetrahedron
        (biorthogonalProj (l2BilinScalar isCompact_refTetrahedron)
          (tetH1PrimalFamily p) (tetH1DualFamily p) u) v =
      l2BilinScalar isCompact_refTetrahedron u v) ∧
    (LinearIndependent ℝ (tetH1PrimalFamily p) ∧
      LinearIndependent ℝ (tetH1DualFamily p)) :=
  ⟨fun u ↦ biorthogonalProj_idem _ _ _ (tetH1_biorthogonal_bilin p) u,
   fun u _ hv ↦ biorthogonalProj_petrovGalerkin _ _ _ (tetH1_biorthogonal_bilin p) u hv,
   linearIndependent_of_biorthogonal _ _ _ (tetH1_biorthogonal_bilin p)⟩

end Papers.arxiv_2310_06986
