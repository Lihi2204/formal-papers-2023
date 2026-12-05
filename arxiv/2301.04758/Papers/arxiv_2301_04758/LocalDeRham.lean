module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Olivier, Terry S. Haut, "High-Order
   Mixed Finite Element Variable Eddington Factor Methods", arXiv:2301.04758,
   https://arxiv.org/abs/2301.04758. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.RaviartThomas
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Local Quadrilateral Finite Element Spaces and the 2D Discrete de Rham Complex

This module formalizes exact iterated Lebesgue integration on the reference square $[0, 1]^2$, the
anisotropic tensor-product polynomial spaces $\mathcal{Q}_{m, n}$, $Y_p$, $W_p$, and
$\mathrm{RT}_p$ on `MvPolynomial (Fin 2) ℝ`, exactness of the 2D discrete de Rham complex
$\mathcal{Q}_{p+1, p+1} \xrightarrow{\hat{\nabla} \times} \mathrm{RT}_p
\xrightarrow{\hat{\nabla} \cdot} Y_p$, the sharp strict divergence sandwich
$Y_p < \nabla \cdot W_{p+1} < Y_{p+1}$, and general-degree discrete inf-sup solvability and absence
of spurious divergence modes for $\mathrm{RT}_p \times Y_p$ from Samuel Olivier and Terry S. Haut,
*High-Order Mixed Finite Element Variable Eddington Factor Methods* (`arXiv:2301.04758`).

## Main declarations

* `Papers.arxiv_2301_04758.unitSquareIntegral`,
  `Papers.arxiv_2301_04758.unitSquareIntegralLinear`,
  `Papers.arxiv_2301_04758.unitSquareIntegral_monomial`,
  `Papers.arxiv_2301_04758.unitSquareIntegral_X_pow_mul_X_pow`,
  `Papers.arxiv_2301_04758.unitSquareIntegral_sq_pos`,
  `Papers.arxiv_2301_04758.l2BilinForm`, `Papers.arxiv_2301_04758.divBilinForm`
* `Papers.arxiv_2301_04758.QSpace`, `Papers.arxiv_2301_04758.refDG`,
  `Papers.arxiv_2301_04758.refH1Vec`, `Papers.arxiv_2301_04758.refRT`,
  `Papers.arxiv_2301_04758.polyCurl`, `Papers.arxiv_2301_04758.polyDiv_polyCurl`,
  `Papers.arxiv_2301_04758.polyCurl_mem_refRT`,
  `Papers.arxiv_2301_04758.map_polyDiv_refRT`,
  `Papers.arxiv_2301_04758.exact_deRham_refRT`
* `Papers.arxiv_2301_04758.map_polyDiv_refH1Vec_succ`,
  `Papers.arxiv_2301_04758.refDG_lt_map_polyDiv_refH1Vec_succ`,
  `Papers.arxiv_2301_04758.map_polyDiv_refH1Vec_succ_lt_refDG_succ`,
  `Papers.arxiv_2301_04758.not_refDG_zero_le_map_polyDiv_refH1Vec_zero`,
  `Papers.arxiv_2301_04758.not_refDG_one_le_map_polyDiv_refH1Vec_one`
* `Papers.arxiv_2301_04758.infSup_refRT_refDG`,
  `Papers.arxiv_2301_04758.divBilinForm_eq_zero_iff_polyDiv_eq_zero_of_mem_refRT`

## Source correspondence

* `doc.tex` (`arXiv:2301.04758`):
  * Section 4.3 (, lines 414–425): `QSpace`, `refRT`, `polyCurl`,
    `polyDiv_polyCurl`, `polyCurl_mem_refRT`, `map_polyDiv_refRT`, `exact_deRham_refRT`.
  * Appendix B.2 (, lines 1794–1860): `unitSquareIntegral`,
    `l2BilinForm`, `divBilinForm`, `refDG`, `refH1Vec`, `infSup_refRT_refDG`,
    `divBilinForm_eq_zero_iff_polyDiv_eq_zero_of_mem_refRT`, `map_polyDiv_refH1Vec_succ`,
    `refDG_lt_map_polyDiv_refH1Vec_succ`, `map_polyDiv_refH1Vec_succ_lt_refDG_succ`.

## Formalization Notes

* Appendix B.2 (, line 1860, `arXiv:2301.04758`) writes
  $Y_p \subset \nabla \cdot W_p \subset Y_{p+1}$ instead of
  $Y_p \subset \nabla \cdot W_{p+1} \subset Y_{p+1}$ (matching the $Y_p \times W_{p+1}$ pairing
  used throughout the paper). The unshifted inclusion fails at $p = 0, 1$
  (`not_refDG_zero_le_map_polyDiv_refH1Vec_zero`, `not_refDG_one_le_map_polyDiv_refH1Vec_one`), and
  the sharp strict sandwich for $W_{p+1}$ holds for every $p : \mathbb{N}$
  (`refDG_lt_map_polyDiv_refH1Vec_succ`, `map_polyDiv_refH1Vec_succ_lt_refDG_succ`).
-/

@[expose] public section

namespace Papers.arxiv_2301_04758

open MvPolynomial

/-! ### 1. Exact $L^2([0, 1]^2)$ Integral and Bilinear Forms on Bivariate Polynomials -/

/-- Exact iterated interval integral of a bivariate polynomial on `K = [0, 1]^2`. -/
noncomputable def unitSquareIntegral (f : MvPolynomial (Fin 2) ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, MvPolynomial.eval ![x, y] f

theorem unitSquareIntegral_def (f : MvPolynomial (Fin 2) ℝ) :
    unitSquareIntegral f = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, MvPolynomial.eval ![x, y] f := rfl

private lemma eval_vec2_eq_sum (f : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    MvPolynomial.eval ![x, y] f = ∑ s ∈ f.support, f.coeff s * x ^ s 0 * y ^ s 1 := by
  rw [eval_eq']; exact Finset.sum_congr rfl fun s _ ↦ by
    rw [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_assoc]

private lemma continuous_eval_snd (f : MvPolynomial (Fin 2) ℝ) (x : ℝ) :
    Continuous fun y : ℝ ↦ MvPolynomial.eval ![x, y] f := by simp_rw [eval_vec2_eq_sum]; fun_prop

private lemma continuous_inner_integral (f : MvPolynomial (Fin 2) ℝ) :
    Continuous fun x : ℝ ↦ ∫ y in (0 : ℝ)..1, MvPolynomial.eval ![x, y] f := by
  have hinner : ∀ x : ℝ, (∫ y in (0 : ℝ)..1, MvPolynomial.eval ![x, y] f) =
      ∑ s ∈ f.support, f.coeff s * x ^ s 0 * ((1 : ℝ) / (s 1 + 1)) := fun x ↦ by
    simp_rw [eval_vec2_eq_sum]
    rw [intervalIntegral.integral_finsetSum (fun s _ ↦
      ((continuous_const.mul (continuous_pow (s 1))).intervalIntegrable 0 1))]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [intervalIntegral.integral_const_mul, integral_pow, one_pow,
        zero_pow (Nat.succ_ne_zero _), sub_zero]
  simp_rw [hinner]; fun_prop

@[simp, grind =] theorem unitSquareIntegral_zero : unitSquareIntegral 0 = 0 := by
  simp [unitSquareIntegral_def]

/-- Exact additivity of `unitSquareIntegral` on `MvPolynomial (Fin 2) ℝ`. -/
theorem unitSquareIntegral_add (f g : MvPolynomial (Fin 2) ℝ) :
    unitSquareIntegral (f + g) = unitSquareIntegral f + unitSquareIntegral g := by
  rw [unitSquareIntegral_def, unitSquareIntegral_def, unitSquareIntegral_def]
  have hinner : ∀ x : ℝ, (∫ y in (0 : ℝ)..1, MvPolynomial.eval ![x, y] (f + g)) =
      (∫ y in (0 : ℝ)..1, MvPolynomial.eval ![x, y] f) +
        (∫ y in (0 : ℝ)..1, MvPolynomial.eval ![x, y] g) := fun x ↦ by
    simp_rw [map_add]
    exact intervalIntegral.integral_add ((continuous_eval_snd f x).intervalIntegrable 0 1)
      ((continuous_eval_snd g x).intervalIntegrable 0 1)
  simp_rw [hinner]
  exact intervalIntegral.integral_add ((continuous_inner_integral f).intervalIntegrable 0 1)
    ((continuous_inner_integral g).intervalIntegrable 0 1)

/-- Exact scalar homogeneity of `unitSquareIntegral` on `MvPolynomial (Fin 2) ℝ`. -/
theorem unitSquareIntegral_smul (c : ℝ) (f : MvPolynomial (Fin 2) ℝ) :
    unitSquareIntegral (c • f) = c * unitSquareIntegral f := by
  rw [unitSquareIntegral_def, unitSquareIntegral_def]
  have hinner : ∀ x : ℝ, (∫ y in (0 : ℝ)..1, MvPolynomial.eval ![x, y] (c • f)) =
      c * ∫ y in (0 : ℝ)..1, MvPolynomial.eval ![x, y] f := fun x ↦ by
    have hsmul : ∀ y : ℝ, MvPolynomial.eval ![x, y] (c • f) = c * MvPolynomial.eval ![x, y] f :=
      fun y ↦ by rw [smul_eq_C_mul, map_mul, eval_C]
    simp_rw [hsmul]; exact intervalIntegral.integral_const_mul c _
  simp_rw [hinner]; exact intervalIntegral.integral_const_mul c _

@[simp, grind =] theorem unitSquareIntegral_neg (f : MvPolynomial (Fin 2) ℝ) :
    unitSquareIntegral (-f) = -unitSquareIntegral f := by
  rw [← neg_one_smul ℝ f, unitSquareIntegral_smul, neg_one_mul]

/-- Exact subtraction linearity of `unitSquareIntegral` on `MvPolynomial (Fin 2) ℝ`. -/
theorem unitSquareIntegral_sub (f g : MvPolynomial (Fin 2) ℝ) :
    unitSquareIntegral (f - g) = unitSquareIntegral f - unitSquareIntegral g := by
  rw [sub_eq_add_neg, unitSquareIntegral_add, unitSquareIntegral_neg, sub_eq_add_neg]

/-- Bundled `ℝ`-linear functional `f ↦ ∫_{[0,1]^2} f` on `MvPolynomial (Fin 2) ℝ`. -/
noncomputable def unitSquareIntegralLinear : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ where
  toFun := unitSquareIntegral; map_add' := unitSquareIntegral_add
  map_smul' c f := by rw [RingHom.id_apply, smul_eq_mul, unitSquareIntegral_smul]

@[simp, grind =] theorem unitSquareIntegralLinear_apply (f : MvPolynomial (Fin 2) ℝ) :
    unitSquareIntegralLinear f = unitSquareIntegral f := rfl

/-- Exact monomial integration formula on `[0, 1]^2`:
`∫_{[0,1]^2} c x^{s_0} y^{s_1} dx dy = c / ((s_0 + 1)(s_1 + 1))`. -/
@[simp, grind =] theorem unitSquareIntegral_monomial (s : Fin 2 →₀ ℕ) (c : ℝ) :
    unitSquareIntegral (MvPolynomial.monomial s c) = c / ((s 0 + 1 : ℝ) * (s 1 + 1)) := by
  rw [unitSquareIntegral_def]
  have heval : ∀ x y : ℝ,
      MvPolynomial.eval ![x, y] (MvPolynomial.monomial s c) = c * x ^ s 0 * y ^ s 1 := fun x y ↦ by
    rw [eval_monomial, Finsupp.prod_of_support_subset s (s := Finset.univ) (Finset.subset_univ _) _
      (fun _ _ ↦ pow_zero _), Fin.prod_univ_two]; simp [mul_assoc]
  have h1 : (∫ y in (0 : ℝ)..1, y ^ s 1) = (1 : ℝ) / (s 1 + 1) := by
    rw [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
  have h0 : (∫ x in (0 : ℝ)..1, x ^ s 0) = (1 : ℝ) / (s 0 + 1) := by
    rw [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
  simp_rw [heval, intervalIntegral.integral_const_mul, h1, mul_assoc,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, h0]
  rw [one_div, one_div, div_eq_mul_inv, mul_inv]

@[simp, grind =] theorem unitSquareIntegral_C (c : ℝ) :
    unitSquareIntegral (MvPolynomial.C c) = c := by
  rw [← monomial_zero', unitSquareIntegral_monomial]; norm_num

@[simp, grind =] theorem unitSquareIntegral_one : unitSquareIntegral 1 = 1 := by
  simpa using unitSquareIntegral_C 1

/-- Exact integration of pure coordinate powers `X 0 ^ a * X 1 ^ b` on `[0, 1]^2`. -/
theorem unitSquareIntegral_X_pow_mul_X_pow (a b : ℕ) :
    unitSquareIntegral (X 0 ^ a * X 1 ^ b) = ((a + 1 : ℝ) * (b + 1))⁻¹ := by
  have hmon : (X 0 ^ a * X 1 ^ b : MvPolynomial (Fin 2) ℝ) =
      MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1 := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  rw [hmon, unitSquareIntegral_monomial]; simp [one_div]

/-- Nonnegativity of `unitSquareIntegral (p ^ 2)` on `[0, 1]^2`. -/
theorem unitSquareIntegral_sq_nonneg (p : MvPolynomial (Fin 2) ℝ) :
    0 ≤ unitSquareIntegral (p ^ 2) := by
  rw [unitSquareIntegral_def]
  exact intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦
    intervalIntegral.integral_nonneg (by norm_num) fun y _ ↦ by rw [map_pow]; exact sq_nonneg _

/-- Strict positivity of the exact `L^2([0, 1]^2)` squared norm on nonzero bivariate polynomials:
if `p ≠ 0`, then `0 < unitSquareIntegral (p ^ 2)`. -/
theorem unitSquareIntegral_sq_pos {p : MvPolynomial (Fin 2) ℝ} (hp : p ≠ 0) :
    0 < unitSquareIntegral (p ^ 2) := by
  have hex : ∃ z ∈ Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1),
      MvPolynomial.eval z p ≠ 0 := by
    by_contra! hall
    exact hp <| MvPolynomial.funext_set (fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1)
      (fun _ ↦ Set.Ioo_infinite (by norm_num)) fun z hz ↦ by rw [hall z hz, map_zero]
  rcases hex with ⟨z, hz, hne⟩
  have hz_eq : (![z 0, z 1] : Fin 2 → ℝ) = z := by ext i; fin_cases i <;> rfl
  have hinner_pos : 0 < ∫ y in (0 : ℝ)..1, MvPolynomial.eval ![z 0, y] (p ^ 2) :=
    intervalIntegral.integral_pos (by norm_num) ((continuous_eval_snd (p ^ 2) (z 0)).continuousOn)
      (fun y _ ↦ by rw [map_pow]; exact sq_nonneg _)
      ⟨z 1, Set.Ioo_subset_Icc_self (hz 1 trivial),
        by rw [hz_eq, map_pow]; exact sq_pos_of_ne_zero hne⟩
  rw [unitSquareIntegral_def]
  exact intervalIntegral.integral_pos (by norm_num)
    ((continuous_inner_integral (p ^ 2)).continuousOn)
    (fun x _ ↦ intervalIntegral.integral_nonneg (by norm_num) fun y _ ↦ by
      rw [map_pow]; exact sq_nonneg _)
    ⟨z 0, Set.Ioo_subset_Icc_self (hz 0 trivial), hinner_pos⟩

/-- Exact `L^2([0, 1]^2)` mass bilinear form `M(u, w) = ∫_{[0,1]^2} u w dx dy`. -/
noncomputable def l2BilinForm (u w : MvPolynomial (Fin 2) ℝ) : ℝ := unitSquareIntegral (u * w)

/-- Exact mixed divergence bilinear form `D(u, v) = ∫_{[0,1]^2} u (∇ · v) dx dy`. -/
noncomputable def divBilinForm (u : MvPolynomial (Fin 2) ℝ)
    (v : Fin 2 → MvPolynomial (Fin 2) ℝ) : ℝ :=
  unitSquareIntegral (u * FiniteElement.polyDiv v)

theorem l2BilinForm_def (u w : MvPolynomial (Fin 2) ℝ) :
    l2BilinForm u w = unitSquareIntegral (u * w) := rfl

theorem divBilinForm_def (u : MvPolynomial (Fin 2) ℝ) (v : Fin 2 → MvPolynomial (Fin 2) ℝ) :
    divBilinForm u v = unitSquareIntegral (u * FiniteElement.polyDiv v) := rfl

/-- Expresses `divBilinForm u v` as `l2BilinForm u (polyDiv v)`. -/
theorem divBilinForm_eq_l2BilinForm_polyDiv (u : MvPolynomial (Fin 2) ℝ)
    (v : Fin 2 → MvPolynomial (Fin 2) ℝ) :
    divBilinForm u v = l2BilinForm u (FiniteElement.polyDiv v) := rfl

/-- Symmetry of `l2BilinForm` on `MvPolynomial (Fin 2) ℝ`. -/
theorem l2BilinForm_comm (u w : MvPolynomial (Fin 2) ℝ) :
    l2BilinForm u w = l2BilinForm w u := by rw [l2BilinForm_def, l2BilinForm_def, mul_comm]

@[simp, grind =] theorem l2BilinForm_zero_left (w : MvPolynomial (Fin 2) ℝ) :
    l2BilinForm 0 w = 0 := by simp [l2BilinForm_def]

@[simp, grind =] theorem l2BilinForm_zero_right (u : MvPolynomial (Fin 2) ℝ) :
    l2BilinForm u 0 = 0 := by simp [l2BilinForm_def]

/-- Left additivity of `l2BilinForm`. -/
theorem l2BilinForm_add_left (u₁ u₂ w : MvPolynomial (Fin 2) ℝ) :
    l2BilinForm (u₁ + u₂) w = l2BilinForm u₁ w + l2BilinForm u₂ w := by
  rw [l2BilinForm_def, add_mul, unitSquareIntegral_add, l2BilinForm_def, l2BilinForm_def]

/-- Right additivity of `l2BilinForm`. -/
theorem l2BilinForm_add_right (u w₁ w₂ : MvPolynomial (Fin 2) ℝ) :
    l2BilinForm u (w₁ + w₂) = l2BilinForm u w₁ + l2BilinForm u w₂ := by
  rw [l2BilinForm_def, mul_add, unitSquareIntegral_add, l2BilinForm_def, l2BilinForm_def]

/-- Left scalar linearity of `l2BilinForm`. -/
theorem l2BilinForm_smul_left (c : ℝ) (u w : MvPolynomial (Fin 2) ℝ) :
    l2BilinForm (c • u) w = c * l2BilinForm u w := by
  rw [l2BilinForm_def, smul_mul_assoc, unitSquareIntegral_smul, l2BilinForm_def]

/-- Right scalar linearity of `l2BilinForm`. -/
theorem l2BilinForm_smul_right (c : ℝ) (u w : MvPolynomial (Fin 2) ℝ) :
    l2BilinForm u (c • w) = c * l2BilinForm u w := by
  rw [l2BilinForm_def, mul_smul_comm, unitSquareIntegral_smul, l2BilinForm_def]

/-- Strict positivity `0 < l2BilinForm u u` for every nonzero bivariate polynomial `u ≠ 0`. -/
theorem l2BilinForm_self_pos {u : MvPolynomial (Fin 2) ℝ} (hu : u ≠ 0) :
    0 < l2BilinForm u u := by rw [l2BilinForm_def, ← sq]; exact unitSquareIntegral_sq_pos hu

@[simp, grind =] theorem l2BilinForm_self_eq_zero_iff {u : MvPolynomial (Fin 2) ℝ} :
    l2BilinForm u u = 0 ↔ u = 0 :=
  ⟨fun h ↦ by by_contra hu; exact (l2BilinForm_self_pos hu).ne' h, fun h ↦ by simp [h]⟩

@[simp, grind =] theorem divBilinForm_zero_left (v : Fin 2 → MvPolynomial (Fin 2) ℝ) :
    divBilinForm 0 v = 0 := by simp [divBilinForm_def]

@[simp, grind =] theorem divBilinForm_zero_right (u : MvPolynomial (Fin 2) ℝ) :
    divBilinForm u 0 = 0 := by simp [divBilinForm_def]

/-- Left additivity of `divBilinForm`. -/
theorem divBilinForm_add_left (u₁ u₂ : MvPolynomial (Fin 2) ℝ)
    (v : Fin 2 → MvPolynomial (Fin 2) ℝ) :
    divBilinForm (u₁ + u₂) v = divBilinForm u₁ v + divBilinForm u₂ v :=
  l2BilinForm_add_left u₁ u₂ (FiniteElement.polyDiv v)

/-- Right additivity of `divBilinForm`. -/
theorem divBilinForm_add_right (u : MvPolynomial (Fin 2) ℝ)
    (v₁ v₂ : Fin 2 → MvPolynomial (Fin 2) ℝ) :
    divBilinForm u (v₁ + v₂) = divBilinForm u v₁ + divBilinForm u v₂ := by
  rw [divBilinForm_eq_l2BilinForm_polyDiv, map_add, l2BilinForm_add_right,
    ← divBilinForm_eq_l2BilinForm_polyDiv, ← divBilinForm_eq_l2BilinForm_polyDiv]

/-- Left scalar linearity of `divBilinForm`. -/
theorem divBilinForm_smul_left (c : ℝ) (u : MvPolynomial (Fin 2) ℝ)
    (v : Fin 2 → MvPolynomial (Fin 2) ℝ) :
    divBilinForm (c • u) v = c * divBilinForm u v :=
  l2BilinForm_smul_left c u (FiniteElement.polyDiv v)

/-- Right scalar linearity of `divBilinForm`. -/
theorem divBilinForm_smul_right (c : ℝ) (u : MvPolynomial (Fin 2) ℝ)
    (v : Fin 2 → MvPolynomial (Fin 2) ℝ) :
    divBilinForm u (c • v) = c * divBilinForm u v := by
  rw [divBilinForm_eq_l2BilinForm_polyDiv, map_smul, l2BilinForm_smul_right,
    ← divBilinForm_eq_l2BilinForm_polyDiv]

/-! ### 2. Anisotropic Polynomial Spaces $\mathcal{Q}_{m, n}$, $Y_p$, $W_p$, $\mathrm{RT}_p$
and the Discrete de Rham Complex -/

/-- Anisotropic tensor-product polynomial space `\mathcal{Q}_{m, n}` on `[0, 1]^2` of coordinate
degree at most `m` in `x_0` and at most `n` in `x_1`. -/
noncomputable def QSpace (m n : ℕ) : Submodule ℝ (MvPolynomial (Fin 2) ℝ) :=
  MvPolynomial.restrictSupport ℝ { s : Fin 2 →₀ ℕ | s 0 ≤ m ∧ s 1 ≤ n }

/-- Scalar discontinuous Galerkin local polynomial space `Y_p = \mathcal{Q}_{p, p}` on `[0, 1]^2`.
-/
noncomputable def refDG (p : ℕ) : Submodule ℝ (MvPolynomial (Fin 2) ℝ) := QSpace p p

/-- Vector `H^1`-conforming local polynomial space `W_p = [\mathcal{Q}_{p, p}]^2` on `[0, 1]^2`. -/
noncomputable def refH1Vec (p : ℕ) : Submodule ℝ (Fin 2 → MvPolynomial (Fin 2) ℝ) :=
  Submodule.pi Set.univ fun _ ↦ QSpace p p

/-- Vector Raviart–Thomas local polynomial space
`\mathrm{RT}_p = \mathcal{Q}_{p+1, p} \times \mathcal{Q}_{p, p+1}` on `[0, 1]^2`. -/
noncomputable def refRT (p : ℕ) : Submodule ℝ (Fin 2 → MvPolynomial (Fin 2) ℝ) :=
  Submodule.pi Set.univ ![QSpace (p + 1) p, QSpace p (p + 1)]

/-- Two-dimensional scalar-to-vector polynomial curl operator
`\hat{\nabla} \times u = (\partial_y u, -\partial_x u)` on `MvPolynomial (Fin 2) ℝ`. -/
noncomputable def polyCurl : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] (Fin 2 → MvPolynomial (Fin 2) ℝ) where
  toFun u := ![MvPolynomial.pderiv 1 u, -MvPolynomial.pderiv 0 u]
  map_add' u₁ u₂ := funext fun i ↦ by
    fin_cases i
    · simp
    · change -MvPolynomial.pderiv 0 (u₁ + u₂) =
        -MvPolynomial.pderiv 0 u₁ + -MvPolynomial.pderiv 0 u₂
      rw [map_add, neg_add]
  map_smul' c u := funext fun i ↦ by
    fin_cases i
    · simp
    · change -MvPolynomial.pderiv 0 (c • u) = c • (-MvPolynomial.pderiv 0 u)
      rw [(MvPolynomial.pderiv (0 : Fin 2)).map_smul c u, smul_neg]

theorem QSpace_def (m n : ℕ) :
    QSpace m n = MvPolynomial.restrictSupport ℝ { s : Fin 2 →₀ ℕ | s 0 ≤ m ∧ s 1 ≤ n } := rfl

theorem refDG_def (p : ℕ) : refDG p = QSpace p p := rfl

theorem refH1Vec_def (p : ℕ) : refH1Vec p = Submodule.pi Set.univ fun _ ↦ QSpace p p := rfl

theorem refRT_def (p : ℕ) :
    refRT p = Submodule.pi Set.univ ![QSpace (p + 1) p, QSpace p (p + 1)] := rfl

theorem polyCurl_def (u : MvPolynomial (Fin 2) ℝ) :
    polyCurl u = ![MvPolynomial.pderiv 1 u, -MvPolynomial.pderiv 0 u] := rfl

@[simp, grind =] theorem polyCurl_apply_zero (u : MvPolynomial (Fin 2) ℝ) :
    polyCurl u 0 = MvPolynomial.pderiv 1 u := rfl

@[simp, grind =] theorem polyCurl_apply_one (u : MvPolynomial (Fin 2) ℝ) :
    polyCurl u 1 = -MvPolynomial.pderiv 0 u := rfl

@[grind =] theorem mem_QSpace_iff {m n : ℕ} {f : MvPolynomial (Fin 2) ℝ} :
    f ∈ QSpace m n ↔ ∀ s ∈ f.support, s 0 ≤ m ∧ s 1 ≤ n := by
  rw [QSpace_def, MvPolynomial.mem_restrictSupport_iff]; rfl

/-- Coordinate-degree characterization of `QSpace m n`: `f ∈ QSpace m n` if and only if
`f.degreeOf 0 ≤ m` and `f.degreeOf 1 ≤ n`. -/
theorem mem_QSpace_iff_degreeOf {m n : ℕ} {f : MvPolynomial (Fin 2) ℝ} :
    f ∈ QSpace m n ↔ f.degreeOf 0 ≤ m ∧ f.degreeOf 1 ≤ n := by
  rw [mem_QSpace_iff, MvPolynomial.degreeOf_le_iff, MvPolynomial.degreeOf_le_iff]
  exact ⟨fun h ↦ ⟨fun s hs ↦ (h s hs).1, fun s hs ↦ (h s hs).2⟩,
    fun h s hs ↦ ⟨h.1 s hs, h.2 s hs⟩⟩

@[simp, grind =] theorem mem_refDG_iff {p : ℕ} {f : MvPolynomial (Fin 2) ℝ} :
    f ∈ refDG p ↔ f ∈ QSpace p p := Iff.rfl

@[simp, grind =] theorem mem_refH1Vec_iff {p : ℕ} {v : Fin 2 → MvPolynomial (Fin 2) ℝ} :
    v ∈ refH1Vec p ↔ v 0 ∈ QSpace p p ∧ v 1 ∈ QSpace p p := by
  simp [refH1Vec_def, Submodule.mem_pi, Fin.forall_fin_two]

@[simp, grind =] theorem mem_refRT_iff {p : ℕ} {v : Fin 2 → MvPolynomial (Fin 2) ℝ} :
    v ∈ refRT p ↔ v 0 ∈ QSpace (p + 1) p ∧ v 1 ∈ QSpace p (p + 1) := by
  simp [refRT_def, Submodule.mem_pi, Fin.forall_fin_two]

/-- Monotonicity of `QSpace m n` in both coordinate degree bounds. -/
theorem QSpace_mono {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) :
    QSpace m₁ n₁ ≤ QSpace m₂ n₂ := fun _ hf ↦
  mem_QSpace_iff.mpr fun s hs ↦ ⟨(mem_QSpace_iff.mp hf s hs).1.trans hm,
    (mem_QSpace_iff.mp hf s hs).2.trans hn⟩

/-- Explicit two-variable expansion `polyDiv v = pderiv 0 (v 0) + pderiv 1 (v 1)`. -/
theorem polyDiv_fin2 (v : Fin 2 → MvPolynomial (Fin 2) ℝ) :
    FiniteElement.polyDiv v = MvPolynomial.pderiv 0 (v 0) + MvPolynomial.pderiv 1 (v 1) := by
  rw [FiniteElement.polyDiv_apply, Fin.sum_univ_two]

/-- The divergence of the 2D polynomial curl vanishes identically:
`\nabla \cdot (\nabla \times u) = 0`. -/
theorem polyDiv_polyCurl (u : MvPolynomial (Fin 2) ℝ) :
    FiniteElement.polyDiv (polyCurl u) = 0 := by
  rw [polyDiv_fin2, polyCurl_apply_zero, polyCurl_apply_one, map_neg,
    MvPolynomial.pderiv_comm 0 1 u, add_neg_cancel]

private lemma pderiv_mem_QSpace {m n : ℕ} {f : MvPolynomial (Fin 2) ℝ} (i : Fin 2)
    (hf : f ∈ QSpace m n) :
    MvPolynomial.pderiv i f ∈ QSpace (if i = 0 then m - 1 else m) (if i = 1 then n - 1 else n) := by
  rw [mem_QSpace_iff]; intro s hs
  have hne : (MvPolynomial.pderiv i f).coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  rw [MvPolynomial.coeff_pderiv] at hne
  have hdeg := mem_QSpace_iff.mp hf _ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
  fin_cases i
  · simp only [Fin.zero_eta, ↓reduceIte, zero_ne_one, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero] at hdeg ⊢
    exact ⟨by omega, hdeg.2⟩
  · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero] at hdeg ⊢
    exact ⟨hdeg.1, by omega⟩

/-- For every `p : ℕ`, `polyCurl` maps `\mathcal{Q}_{p+1, p+1}` into `\mathrm{RT}_p`. -/
theorem polyCurl_mem_refRT {p : ℕ} {u : MvPolynomial (Fin 2) ℝ}
    (hu : u ∈ QSpace (p + 1) (p + 1)) : polyCurl u ∈ refRT p :=
  mem_refRT_iff.mpr ⟨by simpa using pderiv_mem_QSpace 1 hu,
    Submodule.neg_mem _ (by simpa using pderiv_mem_QSpace 0 hu)⟩

private noncomputable def polyInt (i : Fin 2) (f : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  ∑ s ∈ f.support, MvPolynomial.monomial (s + Finsupp.single i 1) (f.coeff s / (s i + 1 : ℝ))

private lemma pderiv_polyInt_self (i : Fin 2) (f : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.pderiv i (polyInt i f) = f := by
  unfold polyInt; rw [map_sum]; conv_rhs => rw [f.as_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [MvPolynomial.pderiv_monomial, add_tsub_cancel_right]; congr 1
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one]
  exact div_mul_cancel₀ _ (by positivity)

private lemma polyInt_mem_QSpace {m n : ℕ} {f : MvPolynomial (Fin 2) ℝ} (i : Fin 2)
    (hf : f ∈ QSpace m n) :
    polyInt i f ∈ QSpace (if i = 0 then m + 1 else m) (if i = 1 then n + 1 else n) := by
  unfold polyInt; refine Submodule.sum_mem _ fun s hs ↦ mem_QSpace_iff.mpr fun t ht ↦ ?_
  rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ht)]
  have hdeg := mem_QSpace_iff.mp hf s hs
  fin_cases i
  · simp only [Fin.zero_eta, ↓reduceIte, zero_ne_one, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero]
    exact ⟨Nat.add_le_add_right hdeg.1 1, hdeg.2⟩
  · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero]
    exact ⟨hdeg.1, Nat.add_le_add_right hdeg.2 1⟩

private lemma pderiv_zero_eq_zero_iff_degreeOf_zero {f : MvPolynomial (Fin 2) ℝ} :
    MvPolynomial.pderiv 0 f = 0 ↔ f.degreeOf 0 = 0 := by
  rw [← Nat.le_zero, MvPolynomial.degreeOf_le_iff]
  refine ⟨fun hp s hs ↦ ?_, fun hdeg ↦ ?_⟩
  · by_contra hgt; let t : Fin 2 →₀ ℕ := s - Finsupp.single 0 1
    have hadd : t + Finsupp.single 0 1 = s := by
      ext i; fin_cases i
      · simp [t]; omega
      · simp [t]
    have hcoeff : (MvPolynomial.pderiv 0 f).coeff t = 0 := by
      rw [hp, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    rw [MvPolynomial.coeff_pderiv, hadd] at hcoeff
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hs) (by positivity) hcoeff
  · ext s; rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_pderiv]
    have hnot : s + Finsupp.single 0 1 ∉ f.support := fun hmem ↦ by
      have h0 := hdeg _ hmem; simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h0; omega
    rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]

/-- Exact divergence surjectivity `\nabla \cdot \mathrm{RT}_p = Y_p` on `[0, 1]^2` for all `p : ℕ`.
-/
theorem map_polyDiv_refRT (p : ℕ) : Submodule.map FiniteElement.polyDiv (refRT p) = refDG p := by
  refine le_antisymm ?_ fun f hf ↦ Submodule.mem_map.mpr
    ⟨![polyInt 0 f, 0],
      mem_refRT_iff.mpr ⟨by simpa using polyInt_mem_QSpace 0 hf, Submodule.zero_mem _⟩, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩; rcases mem_refRT_iff.mp hv with ⟨hv0, hv1⟩
    rw [mem_refDG_iff, polyDiv_fin2]
    exact Submodule.add_mem _ (by simpa using pderiv_mem_QSpace 0 hv0)
      (by simpa using pderiv_mem_QSpace 1 hv1)
  · rw [polyDiv_fin2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      map_zero, add_zero, pderiv_polyInt_self]

/-- Exactness of the 2D quadrilateral discrete de Rham complex
`\mathcal{Q}_{p+1, p+1} \xrightarrow{\nabla \times} \mathrm{RT}_p \xrightarrow{\nabla \cdot} Y_p`
for all `p : ℕ`: `v ∈ refRT p` satisfies `polyDiv v = 0` if and only if `v = polyCurl u` for some
`u ∈ QSpace (p + 1) (p + 1)`. -/
theorem exact_deRham_refRT {p : ℕ} {v : Fin 2 → MvPolynomial (Fin 2) ℝ} (hv : v ∈ refRT p) :
    FiniteElement.polyDiv v = 0 ↔ ∃ u ∈ QSpace (p + 1) (p + 1), polyCurl u = v := by
  refine ⟨fun hdiv ↦ ?_, fun ⟨u, _, hu⟩ ↦ hu ▸ polyDiv_polyCurl u⟩
  rcases mem_refRT_iff.mp hv with ⟨hv0, hv1⟩; let u₀ := -polyInt 0 (v 1)
  have hu₀_mem : u₀ ∈ QSpace (p + 1) (p + 1) :=
    Submodule.neg_mem _ (by simpa using polyInt_mem_QSpace 0 hv1)
  have hp0_u₀ : MvPolynomial.pderiv 0 u₀ = -v 1 := by simp [u₀, pderiv_polyInt_self]
  let g := v 0 - MvPolynomial.pderiv 1 u₀
  have hg_pderiv0 : MvPolynomial.pderiv 0 g = 0 := by
    simp only [g, map_sub]
    rw [MvPolynomial.pderiv_comm 0 1 u₀, hp0_u₀, map_neg, sub_neg_eq_add, ← polyDiv_fin2, hdiv]
  have hg_mem0 : g ∈ QSpace 0 p := mem_QSpace_iff_degreeOf.mpr
    ⟨(pderiv_zero_eq_zero_iff_degreeOf_zero.mp hg_pderiv0).le,
      (mem_QSpace_iff_degreeOf.mp
        (Submodule.sub_mem _ hv0 (by simpa using pderiv_mem_QSpace 1 hu₀_mem))).2⟩
  let h := polyInt 1 g
  have hh_mem : h ∈ QSpace 0 (p + 1) := by simpa using polyInt_mem_QSpace 1 hg_mem0
  have hh_pderiv0 : MvPolynomial.pderiv 0 h = 0 := pderiv_zero_eq_zero_iff_degreeOf_zero.mpr
    (Nat.eq_zero_of_le_zero (mem_QSpace_iff_degreeOf.mp hh_mem).1)
  refine ⟨u₀ + h, Submodule.add_mem _ hu₀_mem (QSpace_mono (Nat.zero_le _) le_rfl hh_mem), ?_⟩
  ext i; fin_cases i
  · simp [h, pderiv_polyInt_self, g]
  · simp [hp0_u₀, hh_pderiv0]

/-- Exact characterization of `\nabla \cdot W_{p+1}` for all `p : ℕ`:
`Submodule.map polyDiv (refH1Vec (p + 1)) = QSpace p (p + 1) ⊔ QSpace (p + 1) p`. -/
theorem map_polyDiv_refH1Vec_succ (p : ℕ) :
    Submodule.map FiniteElement.polyDiv (refH1Vec (p + 1)) =
      QSpace p (p + 1) ⊔ QSpace (p + 1) p := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ ⟨v, hv, rfl⟩; rcases mem_refH1Vec_iff.mp hv with ⟨hv0, hv1⟩; rw [polyDiv_fin2]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (by simpa using pderiv_mem_QSpace 0 hv0))
      (Submodule.mem_sup_right (by simpa using pderiv_mem_QSpace 1 hv1))
  · intro f hf; refine Submodule.mem_map.mpr
      ⟨![polyInt 0 f, 0],
        mem_refH1Vec_iff.mpr ⟨by simpa using polyInt_mem_QSpace 0 hf, Submodule.zero_mem _⟩, ?_⟩
    rw [polyDiv_fin2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      map_zero, add_zero, pderiv_polyInt_self]
  · intro f hf; refine Submodule.mem_map.mpr
      ⟨![0, polyInt 1 f],
        mem_refH1Vec_iff.mpr ⟨Submodule.zero_mem _, by simpa using polyInt_mem_QSpace 1 hf⟩, ?_⟩
    rw [polyDiv_fin2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      map_zero, zero_add, pderiv_polyInt_self]

private lemma X_pow_mul_X_pow_eq_monomial (a b : ℕ) :
    (X 0 ^ a * X 1 ^ b : MvPolynomial (Fin 2) ℝ) =
      MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]

/-- Membership criterion for a monomial power `X 0 ^ a * X 1 ^ b` in `QSpace m n`. -/
theorem X_pow_mul_X_pow_mem_QSpace_iff {a b m n : ℕ} :
    (X 0 ^ a * X 1 ^ b : MvPolynomial (Fin 2) ℝ) ∈ QSpace m n ↔ a ≤ m ∧ b ≤ n := by
  rw [X_pow_mul_X_pow_eq_monomial, mem_QSpace_iff]
  have hsupp : (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b)
      (1 : ℝ)).support = {Finsupp.single 0 a + Finsupp.single 1 b} :=
    MvPolynomial.support_monomial_subset.antisymm fun s hs ↦ by
      rw [Finset.mem_singleton.mp hs, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial]
      simp
  rw [hsupp]; simp

/-- Coefficients of `f ∈ QSpace m n` vanish whenever either coordinate degree exceeds `(m, n)`. -/
theorem coeff_eq_zero_of_gt {m n : ℕ} {f : MvPolynomial (Fin 2) ℝ} (hf : f ∈ QSpace m n)
    (s : Fin 2 →₀ ℕ) (hs : m < s 0 ∨ n < s 1) : f.coeff s = 0 := by
  by_contra hne; have := mem_QSpace_iff.mp hf s (MvPolynomial.mem_support_iff.mpr hne); omega

/-- Strict lower inclusion `Y_p < \nabla \cdot W_{p+1}` for all `p : ℕ`, witnessed by `x^{p+1}`. -/
theorem refDG_lt_map_polyDiv_refH1Vec_succ (p : ℕ) :
    refDG p < Submodule.map FiniteElement.polyDiv (refH1Vec (p + 1)) := by
  rw [map_polyDiv_refH1Vec_succ]
  refine lt_of_le_of_ne ((QSpace_mono le_rfl (Nat.le_succ p)).trans le_sup_left) fun heq ↦ ?_
  have hmem : (X 0 ^ (p + 1) * X 1 ^ 0 : MvPolynomial (Fin 2) ℝ) ∈
      QSpace p (p + 1) ⊔ QSpace (p + 1) p :=
    Submodule.mem_sup_right (X_pow_mul_X_pow_mem_QSpace_iff.mpr ⟨le_rfl, Nat.zero_le _⟩)
  have hnot : (X 0 ^ (p + 1) * X 1 ^ 0 : MvPolynomial (Fin 2) ℝ) ∉ refDG p := by
    rw [mem_refDG_iff, X_pow_mul_X_pow_mem_QSpace_iff]; omega
  exact hnot (heq ▸ hmem)

/-- Strict upper inclusion `\nabla \cdot W_{p+1} < Y_{p+1}` for all `p : ℕ`, witnessed by
`x^{p+1} y^{p+1}`. -/
theorem map_polyDiv_refH1Vec_succ_lt_refDG_succ (p : ℕ) :
    Submodule.map FiniteElement.polyDiv (refH1Vec (p + 1)) < refDG (p + 1) := by
  rw [map_polyDiv_refH1Vec_succ]
  refine lt_of_le_of_ne (sup_le (QSpace_mono (Nat.le_succ p) le_rfl)
    (QSpace_mono le_rfl (Nat.le_succ p))) fun heq ↦ ?_
  let m₀ : Fin 2 →₀ ℕ := Finsupp.single 0 (p + 1) + Finsupp.single 1 (p + 1)
  have hm₀_sup : (X 0 ^ (p + 1) * X 1 ^ (p + 1) : MvPolynomial (Fin 2) ℝ) ∈
      QSpace p (p + 1) ⊔ QSpace (p + 1) p :=
    heq.symm ▸ X_pow_mul_X_pow_mem_QSpace_iff.mpr ⟨le_rfl, le_rfl⟩
  rcases Submodule.mem_sup.mp hm₀_sup with ⟨a, ha, b, hb, hab⟩
  have h1 : (a + b).coeff m₀ = 1 := by
    rw [hab, X_pow_mul_X_pow_eq_monomial, MvPolynomial.coeff_monomial]; simp [m₀]
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    coeff_eq_zero_of_gt ha m₀ (Or.inl (by simp [m₀])),
    coeff_eq_zero_of_gt hb m₀ (Or.inr (by simp [m₀])), add_zero] at h1
  exact zero_ne_one h1

/-- Counterexample to the unshifted inclusion `Y_p \subset \nabla \cdot W_p` at `p = 0`:
`1 ∈ refDG 0`, whereas `\nabla \cdot W_0 = \{0\}`. -/
theorem not_refDG_zero_le_map_polyDiv_refH1Vec_zero :
    ¬ (refDG 0 ≤ Submodule.map FiniteElement.polyDiv (refH1Vec 0)) := by
  intro hle
  have h1 : (1 : MvPolynomial (Fin 2) ℝ) ∈ refDG 0 := by
    simpa using X_pow_mul_X_pow_mem_QSpace_iff (a := 0) (b := 0) (m := 0) (n := 0) |>.mpr
      ⟨le_rfl, le_rfl⟩
  rcases Submodule.mem_map.mp (hle h1) with ⟨v, hv, hv_div⟩
  rcases mem_refH1Vec_iff.mp hv with ⟨hv0, hv1⟩
  have hp0 : MvPolynomial.pderiv 0 (v 0) = 0 := pderiv_zero_eq_zero_iff_degreeOf_zero.mpr
    (Nat.eq_zero_of_le_zero (mem_QSpace_iff_degreeOf.mp hv0).1)
  have hp1 : MvPolynomial.pderiv 1 (v 1) = 0 := by
    ext s; rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_pderiv,
      coeff_eq_zero_of_gt hv1 _ (Or.inr (by simp)), zero_mul]
  rw [polyDiv_fin2, hp0, hp1, add_zero] at hv_div; exact zero_ne_one hv_div

/-- Counterexample to the unshifted inclusion `Y_p \subset \nabla \cdot W_p` at `p = 1`:
`x y ∈ Y_1`, whereas `x y ∉ \nabla \cdot W_1`. -/
theorem not_refDG_one_le_map_polyDiv_refH1Vec_one :
    ¬ (refDG 1 ≤ Submodule.map FiniteElement.polyDiv (refH1Vec 1)) :=
  (map_polyDiv_refH1Vec_succ_lt_refDG_succ 0).not_ge

/-! ### 3. General $\mathrm{RT}_p \times Y_p$ Solvability and Absence of Spurious Modes -/

/-- Discrete inf-sup solvability ($N(D^T) = \{0\}$) for `\mathrm{RT}_p \times Y_p` at every
polynomial order `p : ℕ`. -/
theorem infSup_refRT_refDG {p : ℕ} {u : MvPolynomial (Fin 2) ℝ} (hu : u ∈ refDG p) :
    (∀ v ∈ refRT p, divBilinForm u v = 0) ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h v _ ↦ by simp [h]⟩
  rcases Submodule.mem_map.mp (map_polyDiv_refRT p ▸ hu) with ⟨v, hv, hv_eq⟩
  have h0 := h v hv
  rwa [divBilinForm_eq_l2BilinForm_polyDiv, hv_eq, l2BilinForm_self_eq_zero_iff] at h0

/-- Absence of spurious divergence modes ($N(D) = N(\nabla \cdot \mathrm{RT}_p)$) for
`\mathrm{RT}_p \times Y_p` at every polynomial order `p : ℕ`. -/
theorem divBilinForm_eq_zero_iff_polyDiv_eq_zero_of_mem_refRT {p : ℕ}
    {v : Fin 2 → MvPolynomial (Fin 2) ℝ} (hv : v ∈ refRT p) :
    (∀ u ∈ refDG p, divBilinForm u v = 0) ↔ FiniteElement.polyDiv v = 0 := by
  refine ⟨fun h ↦ ?_, fun hdiv u _ ↦ by
    rw [divBilinForm_def, hdiv, mul_zero, unitSquareIntegral_zero]⟩
  have h0 := h (FiniteElement.polyDiv v) (map_polyDiv_refRT p ▸ Submodule.mem_map_of_mem hv)
  rwa [divBilinForm_eq_l2BilinForm_polyDiv, l2BilinForm_self_eq_zero_iff] at h0

end Papers.arxiv_2301_04758
