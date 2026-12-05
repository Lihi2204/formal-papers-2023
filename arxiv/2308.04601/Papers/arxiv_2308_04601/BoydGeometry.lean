module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subham Roy, "Generalized Mahler measures of
   Laurent polynomials", arXiv:2308.04601, https://arxiv.org/abs/2308.04601, DOI:
   https://doi.org/10.1007/s11139-023-00814-1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2308_04601.ArgumentPrinciple
public import Papers.arxiv_2308_04601.Defs
public import Papers.arxiv_2308_04601.ExplicitRegionRefutation

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.IntermediateValue

/-!
# Geometry of the Boyd Torus Image $\mathcal{R}_{a, b}$

This module formalizes the geometry of the Boyd polynomial family
$Q_r(x, y) = x + x^{-1} + y + y^{-1} + r$, its torus image
$\mathcal{R}_{a, b} = q(\mathbb{T}_{a, b}^2)$, and the connected components of
$\mathbb{C} \setminus \mathcal{R}_{a, b}$:

- Symmetries of $\mathcal{R}_{a, b}$ and of $\mathrm{m}_{a, b}(Q_r)$ under variable swap and
  coordinate inversions.
- Trigonometric parameterization of the Joukowski ellipses $e_a$, the Minkowski-sum and
  shifted-ellipse characterizations of $\mathcal{R}_{a, b}$ (Property (A)), and reflection
  symmetries (Property (B)).
- Sharp imaginary-part and modulus bounds on the filled ellipses $D_a$, exact torus radius
  $R_{a, b} = a + a^{-1} + b + b^{-1}$, and characterization of $0 \in \mathcal{R}_{a, b}$.
- Exact decomposition $\mathbb{C} \setminus \mathcal{R}_{a, b} = W_{a, b}^{\circ} \sqcup
  (D_a + D_b)^c$ for $a \ge b \ge 1$, identification of $U_{a, b} = (D_a + D_b)^c$ (hence
  $U_{a, b} \subseteq U_{1, 1}$ for all $a, b > 0$) and $V_{a, b} = W_{a, b}^{\circ}$ for
  $a > b \ge 1$, the first-quadrant focus-sum Claim, and uniqueness/origin-containment of the
  bounded component of $\mathbb{C} \setminus \mathcal{R}_{a, b}$.

All proofs use standard Lean axioms only.

## Source correspondence

* `Main_Article_Subham_Roy.tex`:
  - Section 5 introduction (L578–591): `boydPoly`, `evalLaurent_boydPoly`,
    `hasNoConstTerm_neg_boydCore`, `torusImage_neg_boydCore`, `torusRadius_neg_boydCore`,
    `boyd_unboundedComponent_subset_unit`.
  - Section 5.2.1 (L646–670), equations (15)–(16), Properties
    (A) and (B): `joukowskiEllipse`, `filledEllipse`, `openFilledEllipse`, `shiftedEllipse`,
    `joukowskiEllipse_eq_range`, `boydRegion_eq_add_joukowski`,
    `boydRegion_eq_iUnion_shiftedEllipse`, `boydRegion_conj`, `boydRegion_neg_conj`,
    `boydRegion_neg`, `zero_mem_boydRegion_iff`, `boyd_mahler_symm`.
  - Section 5.2.1 Claim (L694) and Proposition 5.3 (`\label{prop0Rh}`, L652–654):
    `minkowskiFilled`, `boydInnerOpen`, `compl_boydRegion_eq_union`,
    `unboundedComponent_neg_boydCore_eq`, `boydBoundedComponent_eq_boydInnerOpen`,
    `boyd_claim_quadrant`, `prop_prop0Rh`, `boyd_no_boundedComponent_of_zero_mem`.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_04601

open Real Complex Set Filter Topology

/-! ### Section 1: Boyd Family Polynomials and Symmetries -/

/-- The Boyd family Laurent polynomial $Q_r(x, y) = x + x^{-1} + y + y^{-1} + r$. -/
def boydPoly (r : ℂ) : LaurentPoly 2 :=
  familyPoly (-boydCore) r

theorem boydPoly_def (r : ℂ) : boydPoly r = familyPoly (-boydCore) r := by rfl

private lemma evalLaurent_boydCore_val (z : Fin 2 → ℂ) :
    evalLaurent boydCore z = z 0 + (z 0)⁻¹ + z 1 + (z 1)⁻¹ := by
  rw [boydCore_def, varX_def, varY_def, laurentVarPow_def, laurentVarPow_def,
    laurentVarPow_def, laurentVarPow_def]
  simp only [evalLaurent_add, evalLaurent_single, one_mul, Fin.prod_univ_two]
  simp

/-- Evaluation of the Boyd family polynomial $Q_r$ at $(x, y) \in (\mathbb{C}^*)^2$. -/
theorem evalLaurent_boydPoly (r x y : ℂ) :
    evalLaurent (boydPoly r) ![x, y] = x + x⁻¹ + y + y⁻¹ + r := by
  rw [boydPoly_def, evalLaurent_familyPoly, evalLaurent_neg, evalLaurent_boydCore_val]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma coeff_zero_laurentVarPow {n : ℕ} (j : Fin n) {e : ℤ} (he : e ≠ 0) :
    (laurentVarPow j e).coeff 0 = 0 := by
  rw [laurentVarPow_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right_iff]
  intro h
  have hj := congr_fun h j
  simp only [Pi.single_eq_same, Pi.zero_apply] at hj
  exact absurd hj he

/-- `-boydCore` has zero constant term. -/
theorem hasNoConstTerm_neg_boydCore : HasNoConstTerm (-boydCore) := by
  rw [hasNoConstTerm_iff, constTerm_def, AddMonoidAlgebra.coeff_neg, boydCore_def,
    varX_def, varY_def]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.neg_apply, Finsupp.add_apply,
    coeff_zero_laurentVarPow 0 (by decide : (1 : ℤ) ≠ 0),
    coeff_zero_laurentVarPow 0 (by decide : (-1 : ℤ) ≠ 0),
    coeff_zero_laurentVarPow 1 (by decide : (1 : ℤ) ≠ 0),
    coeff_zero_laurentVarPow 1 (by decide : (-1 : ℤ) ≠ 0), add_zero, neg_zero]

/-- Symmetry of $\mathcal{R}_{a, b}$ under negation: $r \in \mathcal{R}_{a, b} \Rightarrow
-r \in \mathcal{R}_{a, b}$. -/
theorem boydRegion_neg {a b : ℝ} {r : ℂ} (hr : r ∈ boydRegion a b) :
    -r ∈ boydRegion a b := by
  rw [mem_boydRegion_iff] at hr ⊢
  obtain ⟨α, β, rfl⟩ := hr
  refine ⟨α + Real.pi, β + Real.pi, ?_⟩
  apply Complex.ext <;> simp [Real.cos_add_pi, Real.sin_add_pi] <;> ring

/-- Symmetry of $\mathcal{R}_{a, b}$ under complex conjugation: $r \in \mathcal{R}_{a, b}
\Rightarrow \bar{r} \in \mathcal{R}_{a, b}$. -/
theorem boydRegion_conj {a b : ℝ} {r : ℂ} (hr : r ∈ boydRegion a b) :
    starRingEnd ℂ r ∈ boydRegion a b := by
  rw [mem_boydRegion_iff] at hr ⊢
  obtain ⟨α, β, rfl⟩ := hr
  refine ⟨-α, -β, Complex.ext (by simp) ?_⟩
  simp; ring

/-- Symmetry of $\mathcal{R}_{a, b}$ under reflection across the imaginary axis:
$r \in \mathcal{R}_{a, b} \Rightarrow -\bar{r} \in \mathcal{R}_{a, b}$. -/
theorem boydRegion_neg_conj {a b : ℝ} {r : ℂ}
    (hr : r ∈ boydRegion a b) : -starRingEnd ℂ r ∈ boydRegion a b :=
  boydRegion_neg (boydRegion_conj hr)

/-- The torus image of `-boydCore` coincides with `boydRegion a b`. -/
theorem torusImage_neg_boydCore (a b : ℝ) :
    torusImage (pairRadii a b) (-boydCore) = boydRegion a b := by
  ext r
  rw [mem_torusImage_iff]
  constructor
  · rintro ⟨θ, hθ⟩
    have hneg : -r ∈ boydRegion a b := by
      rw [boydRegion_def, mem_torusImage_iff]
      exact ⟨θ, by rw [← hθ, evalLaurent_neg, neg_neg]⟩
    simpa using boydRegion_neg hneg
  · intro hr
    have hneg := boydRegion_neg hr
    rw [boydRegion_def, mem_torusImage_iff] at hneg
    obtain ⟨θ, hθ⟩ := hneg
    exact ⟨θ, by rw [evalLaurent_neg, hθ, neg_neg]⟩

/-- Symmetry of $\mathcal{R}_{a, b}$ under swapping $(a, b) \mapsto (b, a)$. -/
theorem boydRegion_swap (a b : ℝ) :
    boydRegion b a = boydRegion a b := by
  ext r
  rw [mem_boydRegion_iff, mem_boydRegion_iff]
  constructor <;>
    (rintro ⟨α, β, rfl⟩
     exact ⟨β, α, Complex.ext (by simp [add_comm]) (by simp [add_comm])⟩)

/-- Symmetry of $\mathcal{R}_{a, b}$ under $a \mapsto a^{-1}$. -/
theorem boydRegion_inv_left (a b : ℝ) :
    boydRegion a⁻¹ b = boydRegion a b := by
  ext r
  rw [mem_boydRegion_iff, mem_boydRegion_iff]
  constructor
  · rintro ⟨α, β, rfl⟩
    exact ⟨-α, β, Complex.ext (by simp [add_comm]) (by simp; ring)⟩
  · rintro ⟨α, β, rfl⟩
    exact ⟨-α, β, Complex.ext (by simp [add_comm]) (by simp; ring)⟩

/-- Symmetry of $\mathcal{R}_{a, b}$ under $b \mapsto b^{-1}$. -/
theorem boydRegion_inv_right (a b : ℝ) :
    boydRegion a b⁻¹ = boydRegion a b := by
  rw [← boydRegion_swap a b⁻¹, boydRegion_inv_left b a, boydRegion_swap a b]

/-- Symmetry of the generalized Mahler measure of the Boyd family under variable swap and
coordinate inversions. -/
theorem boyd_mahler_symm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (r : ℂ) :
    generalizedMahlerMeasure2 a b (boydPoly r) = generalizedMahlerMeasure2 b a (boydPoly r) ∧
    generalizedMahlerMeasure2 a b (boydPoly r) = generalizedMahlerMeasure2 a⁻¹ b (boydPoly r) ∧
    generalizedMahlerMeasure2 a b (boydPoly r) = generalizedMahlerMeasure2 a b⁻¹ (boydPoly r) ∧
    generalizedMahlerMeasure2 a b (boydPoly r) =
      generalizedMahlerMeasure2 a⁻¹ b⁻¹ (boydPoly r) := by
  have hswap : ∀ x y : ℂ, x ≠ 0 → y ≠ 0 →
      evalLaurent (-boydCore) (pairPoint y x) = evalLaurent (-boydCore) (pairPoint x y) := by
    intro x y _ _
    simp only [evalLaurent_neg, evalLaurent_boydCore_val, pairPoint_zero, pairPoint_one]; ring
  have hinvX : ∀ x y : ℂ, x ≠ 0 → y ≠ 0 →
      evalLaurent (-boydCore) (pairPoint x⁻¹ y) = evalLaurent (-boydCore) (pairPoint x y) := by
    intro x y _ _
    simp only [evalLaurent_neg, evalLaurent_boydCore_val, pairPoint_zero, pairPoint_one, inv_inv]
    ring
  have hinvY : ∀ x y : ℂ, x ≠ 0 → y ≠ 0 →
      evalLaurent (-boydCore) (pairPoint x y⁻¹) = evalLaurent (-boydCore) (pairPoint x y) := by
    intro x y _ _
    simp only [evalLaurent_neg, evalLaurent_boydCore_val, pairPoint_zero, pairPoint_one, inv_inv]
    ring
  have h1 := lem1_symmetric hswap hinvX hinvY ha hb r
  have h2 := lem1_symmetric hswap hinvX hinvY hb ha r
  have h3 := lem1_symmetric hswap hinvX hinvY (inv_pos.mpr hb) ha r
  simp only [boydPoly_def]
  exact ⟨h1.1, h1.2.1, h1.1.trans (h2.2.1.trans h3.1), h1.2.2⟩

/-! ### Section 2: Joukowski Ellipses, Shifted Ellipses, and Bounds -/

/-- The Joukowski ellipse $e_a = \{z \in \mathbb{C} : |z - 2| + |z + 2| = 2(a + a^{-1})\}$. -/
def joukowskiEllipse (a : ℝ) : Set ℂ :=
  {z : ℂ | ‖z - 2‖ + ‖z + 2‖ = 2 * (a + a⁻¹)}

/-- The closed filled ellipse
$D_a = \{z \in \mathbb{C} : |z - 2| + |z + 2| \le 2(a + a^{-1})\}$. -/
def filledEllipse (a : ℝ) : Set ℂ :=
  {z : ℂ | ‖z - 2‖ + ‖z + 2‖ ≤ 2 * (a + a⁻¹)}

/-- The open filled ellipse
$D_a^{\circ} = \{z \in \mathbb{C} : |z - 2| + |z + 2| < 2(a + a^{-1})\}$. -/
def openFilledEllipse (a : ℝ) : Set ℂ :=
  {z : ℂ | ‖z - 2‖ + ‖z + 2‖ < 2 * (a + a⁻¹)}

/-- The shifted ellipse
$E_{b, z} = \{r \in \mathbb{C} : |r - (z + 2)| + |r - (z - 2)| = 2(b + b^{-1})\}$. -/
def shiftedEllipse (b : ℝ) (z : ℂ) : Set ℂ :=
  {r : ℂ | ‖r - (z + 2)‖ + ‖r - (z - 2)‖ = 2 * (b + b⁻¹)}

/-- The Minkowski sum $D_a + D_b$ of the closed filled ellipses $D_a$ and $D_b$. -/
def minkowskiFilled (a b : ℝ) : Set ℂ :=
  {r : ℂ | ∃ z ∈ filledEllipse a, ∃ w ∈ filledEllipse b, r = z + w}

/-- The inner open set $W_{a, b}^{\circ} = \{r \in \mathbb{C} : \forall w \in e_b,\;
r + w \in D_a^{\circ}\}$. -/
def boydInnerOpen (a b : ℝ) : Set ℂ :=
  {r : ℂ | ∀ w ∈ joukowskiEllipse b, r + w ∈ openFilledEllipse a}

theorem joukowskiEllipse_def (a : ℝ) :
    joukowskiEllipse a = {z : ℂ | ‖z - 2‖ + ‖z + 2‖ = 2 * (a + a⁻¹)} := by rfl

theorem filledEllipse_def (a : ℝ) :
    filledEllipse a = {z : ℂ | ‖z - 2‖ + ‖z + 2‖ ≤ 2 * (a + a⁻¹)} := by rfl

theorem openFilledEllipse_def (a : ℝ) :
    openFilledEllipse a = {z : ℂ | ‖z - 2‖ + ‖z + 2‖ < 2 * (a + a⁻¹)} := by rfl

theorem shiftedEllipse_def (b : ℝ) (z : ℂ) :
    shiftedEllipse b z = {r : ℂ | ‖r - (z + 2)‖ + ‖r - (z - 2)‖ = 2 * (b + b⁻¹)} := by rfl

theorem minkowskiFilled_def (a b : ℝ) :
    minkowskiFilled a b = {r : ℂ | ∃ z ∈ filledEllipse a, ∃ w ∈ filledEllipse b, r = z + w} := by
  rfl

theorem boydInnerOpen_def (a b : ℝ) :
    boydInnerOpen a b = {r : ℂ | ∀ w ∈ joukowskiEllipse b, r + w ∈ openFilledEllipse a} := by rfl

private def focusSum (z : ℂ) : ℝ := ‖z - 2‖ + ‖z + 2‖

private lemma continuous_focusSum : Continuous focusSum := by
  unfold focusSum; fun_prop

private lemma focusSum_zero : focusSum 0 = 4 := by
  unfold focusSum; norm_num

private lemma focusSum_neg (z : ℂ) : focusSum (-z) = focusSum z := by
  unfold focusSum
  rw [show -z - 2 = -(z + 2) by ring, show -z + 2 = -(z - 2) by ring, norm_neg, norm_neg, add_comm]

private lemma focusSum_convex_combo {z w : ℂ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) : focusSum (s • z + t • w) ≤ s * focusSum z + t * focusSum w := by
  unfold focusSum
  have hlin : ∀ c : ℂ, s • z + t • w + c = s • (z + c) + t • (w + c) := fun c ↦ by
    simp only [Complex.real_smul]
    calc (s : ℂ) * z + (t : ℂ) * w + c
        = (s : ℂ) * z + (t : ℂ) * w + ((s + t : ℝ) : ℂ) * c := by rw [hst]; simp
      _ = (s : ℂ) * (z + c) + (t : ℂ) * (w + c) := by push_cast; ring
  have h1 : ‖s • z + t • w - 2‖ ≤ s * ‖z - 2‖ + t * ‖w - 2‖ := by
    rw [sub_eq_add_neg, hlin (-2), ← sub_eq_add_neg, ← sub_eq_add_neg]
    calc ‖s • (z - 2) + t • (w - 2)‖ ≤ ‖s • (z - 2)‖ + ‖t • (w - 2)‖ := norm_add_le _ _
      _ = s * ‖z - 2‖ + t * ‖w - 2‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
  have h2 : ‖s • z + t • w + 2‖ ≤ s * ‖z + 2‖ + t * ‖w + 2‖ := by
    rw [hlin 2]
    calc ‖s • (z + 2) + t • (w + 2)‖ ≤ ‖s • (z + 2)‖ + ‖t • (w + 2)‖ := norm_add_le _ _
      _ = s * ‖z + 2‖ + t * ‖w + 2‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
  linarith

private lemma two_le_add_inv {a : ℝ} (ha : 0 < a) : 2 ≤ a + a⁻¹ := by
  have h : 0 ≤ (a - 1) ^ 2 / a := div_nonneg (sq_nonneg _) ha.le
  have hne : a ≠ 0 := ne_of_gt ha
  have heq : (a - 1) ^ 2 / a = a + a⁻¹ - 2 := by field_simp; ring
  linarith

private lemma add_inv_le_add_inv {a b : ℝ} (hb : 1 ≤ b) (hba : b ≤ a) : b + b⁻¹ ≤ a + a⁻¹ := by
  have hb0 : 0 < b := by linarith
  have ha0 : 0 < a := by linarith
  have hdiff : (a + a⁻¹) - (b + b⁻¹) = (a - b) * (a * b - 1) / (a * b) := by field_simp; ring
  have hnn : 0 ≤ (a - b) * (a * b - 1) / (a * b) :=
    div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by positivity)
  linarith

private lemma add_inv_lt_add_inv {a b : ℝ} (hb : 1 ≤ b) (hba : b < a) : b + b⁻¹ < a + a⁻¹ := by
  have hb0 : 0 < b := by linarith
  have ha0 : 0 < a := by linarith
  have hdiff : (a + a⁻¹) - (b + b⁻¹) = (a - b) * (a * b - 1) / (a * b) := by field_simp; ring
  have hpos : 0 < (a - b) * (a * b - 1) / (a * b) :=
    div_pos (mul_pos (by linarith) (by nlinarith)) (by positivity)
  linarith

private lemma add_inv_sq_sub_sub_inv_sq {a : ℝ} (ha : a ≠ 0) :
    (a + a⁻¹) ^ 2 - (a - a⁻¹) ^ 2 = 4 := by
  field_simp; ring

private lemma norm_sq_eq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma joukowskiParam_re_im (a α : ℝ) :
    (((a + a⁻¹) * Real.cos α : ℂ) + ((a - a⁻¹) * Real.sin α : ℂ) * Complex.I).re =
      (a + a⁻¹) * Real.cos α ∧
    (((a + a⁻¹) * Real.cos α : ℂ) + ((a - a⁻¹) * Real.sin α : ℂ) * Complex.I).im =
      (a - a⁻¹) * Real.sin α := by
  have hre : (((a + a⁻¹) * Real.cos α : ℝ) : ℂ) = ((a + a⁻¹) * Real.cos α : ℂ) := by
    push_cast; rfl
  have him : (((a - a⁻¹) * Real.sin α : ℝ) : ℂ) = ((a - a⁻¹) * Real.sin α : ℂ) := by
    push_cast; rfl
  rw [← hre, ← him]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero, zero_add, and_self]

/-- Trigonometric parameterization of the Joukowski ellipse $e_a$ for $a > 0$. -/
theorem joukowskiEllipse_eq_range {a : ℝ} (ha : 0 < a) :
    joukowskiEllipse a =
      Set.range (fun α : ℝ ↦
        ((a + a⁻¹) * Real.cos α : ℂ) + ((a - a⁻¹) * Real.sin α : ℂ) * Complex.I) := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  set c : ℝ := a + a⁻¹
  set d : ℝ := a - a⁻¹
  have hc2 : 2 ≤ c := two_le_add_inv ha
  have hcd : c ^ 2 - d ^ 2 = 4 := add_inv_sq_sub_sub_inv_sq ha0
  ext z
  rw [joukowskiEllipse_def, Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · intro hz
    by_cases ha1 : a = 1
    · have hc_eq : c = 2 := by simp [c, ha1]; norm_num
      have hd_eq : d = 0 := by simp [d, ha1]
      have hsum4 : ‖z - 2‖ + ‖z + 2‖ = 4 := by rw [hz]; change 2 * c = 4; linarith
      have hre1 : |z.re - 2| ≤ ‖z - 2‖ := by simpa using Complex.abs_re_le_norm (z - 2)
      have hre2 : |z.re + 2| ≤ ‖z + 2‖ := by simpa using Complex.abs_re_le_norm (z + 2)
      have htri : 4 ≤ |z.re - 2| + |z.re + 2| := by
        have hle := abs_sub (z.re + 2) (z.re - 2)
        have h4 : |(z.re + 2) - (z.re - 2)| = 4 := by norm_num
        linarith
      have heq1 : ‖z - 2‖ = |z.re - 2| := by linarith
      have him0 : z.im = 0 := by
        have hsq : ‖z - 2‖ ^ 2 = (z.re - 2) ^ 2 := by rw [heq1, sq_abs]
        have hns : ‖z - 2‖ ^ 2 = (z.re - 2) ^ 2 + z.im ^ 2 := by rw [norm_sq_eq_re_im]; simp
        exact sq_eq_zero_iff.mp (by linarith)
      have habs : |z.re - 2| + |z.re + 2| = 4 := by linarith
      have hzre_lo : -2 ≤ z.re := by
        by_contra hlt; push Not at hlt
        rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at habs; linarith
      have hzre_hi : z.re ≤ 2 := by
        by_contra hlt; push Not at hlt
        rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at habs; linarith
      refine ⟨Real.arccos (z.re / 2), Complex.ext ?_ ?_⟩
      · rw [(joukowskiParam_re_im a _).1, show a + a⁻¹ = 2 from hc_eq,
          Real.cos_arccos (by linarith) (by linarith)]; ring
      · rw [(joukowskiParam_re_im a _).2, show a - a⁻¹ = 0 from hd_eq, zero_mul, him0]
    · have hd0 : d ≠ 0 := by
        intro h0
        have h1 : a * (a - a⁻¹) = 0 := by rw [show a - a⁻¹ = d from rfl, h0, mul_zero]
        have h2 : a ^ 2 - 1 = 0 := by field_simp [ha0] at h1; linarith
        rcases mul_eq_zero.mp (show (a - 1) * (a + 1) = 0 by linarith) with h | h
        · exact ha1 (by linarith)
        · linarith
      have hc0 : c ≠ 0 := by linarith
      set u : ℝ := ‖z - 2‖
      set v : ℝ := ‖z + 2‖
      have huv : u + v = 2 * c := hz
      have hu2 : u ^ 2 = (z.re - 2) ^ 2 + z.im ^ 2 := by rw [norm_sq_eq_re_im]; simp
      have hv2 : v ^ 2 = (z.re + 2) ^ 2 + z.im ^ 2 := by rw [norm_sq_eq_re_im]; simp
      have hv_eq : v = c + 2 * z.re / c := by
        have h1 : v ^ 2 - u ^ 2 = 8 * z.re := by linarith
        have h2 : v ^ 2 - u ^ 2 = 4 * c * (v - c) := by
          rw [show u = 2 * c - v by linarith]; ring
        field_simp [hc0]; linarith
      have hunit : (z.re / c) ^ 2 + (z.im / d) ^ 2 = 1 := by
        have h1 : (c + 2 * z.re / c) ^ 2 = (z.re + 2) ^ 2 + z.im ^ 2 := by rw [← hv_eq, hv2]
        have h1' : (c ^ 2 + 2 * z.re) ^ 2 = c ^ 2 * ((z.re + 2) ^ 2 + z.im ^ 2) := by
          have hl : c ^ 2 * (c + 2 * z.re / c) ^ 2 = (c ^ 2 + 2 * z.re) ^ 2 := by
            field_simp [hc0]
          linarith [congr_arg (fun t ↦ c ^ 2 * t) h1]
        have h3 : d ^ 2 * (c ^ 2 - z.re ^ 2) = c ^ 2 * z.im ^ 2 := by nlinarith
        field_simp [hc0, hd0]; linarith
      let w : ℂ := ⟨z.re / c, z.im / d⟩
      have hwnorm : ‖w‖ = 1 := by
        have hsq : ‖w‖ ^ 2 = 1 := by rw [norm_sq_eq_re_im]; exact hunit
        nlinarith [norm_nonneg w]
      refine ⟨Complex.arg w, ?_⟩
      have hexp : Complex.exp ((Complex.arg w : ℂ) * Complex.I) = w := by
        have h := Complex.norm_mul_exp_arg_mul_I w
        rw [hwnorm] at h; simpa using h
      have hcos : Real.cos (Complex.arg w) = z.re / c := by
        simpa [Complex.exp_ofReal_mul_I_re, w] using congr_arg Complex.re hexp
      have hsin : Real.sin (Complex.arg w) = z.im / d := by
        simpa [Complex.exp_ofReal_mul_I_im, w] using congr_arg Complex.im hexp
      refine Complex.ext ?_ ?_
      · rw [(joukowskiParam_re_im a _).1, hcos]; exact mul_div_cancel₀ z.re hc0
      · rw [(joukowskiParam_re_im a _).2, hsin]; exact mul_div_cancel₀ z.im hd0
  · rintro ⟨α, rfl⟩
    set p : ℂ := ((a + a⁻¹) * Real.cos α : ℂ) + ((a - a⁻¹) * Real.sin α : ℂ) * Complex.I
    have hre : p.re = c * Real.cos α := (joukowskiParam_re_im a α).1
    have him : p.im = d * Real.sin α := (joukowskiParam_re_im a α).2
    have hsc : Real.sin α ^ 2 = 1 - Real.cos α ^ 2 := Real.sin_sq α
    have h1sq : ‖p - 2‖ ^ 2 = (c - 2 * Real.cos α) ^ 2 := by
      rw [norm_sq_eq_re_im, Complex.sub_re, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat,
        sub_zero, hre, him]
      have hd2 : d ^ 2 = c ^ 2 - 4 := by linarith
      calc (c * Real.cos α - 2) ^ 2 + (d * Real.sin α) ^ 2
          = (c * Real.cos α - 2) ^ 2 + d ^ 2 * Real.sin α ^ 2 := by ring
        _ = (c * Real.cos α - 2) ^ 2 + (c ^ 2 - 4) * (1 - Real.cos α ^ 2) := by rw [hd2, hsc]
        _ = (c - 2 * Real.cos α) ^ 2 := by ring
    have h2sq : ‖p + 2‖ ^ 2 = (c + 2 * Real.cos α) ^ 2 := by
      rw [norm_sq_eq_re_im, Complex.add_re, Complex.add_im, Complex.re_ofNat, Complex.im_ofNat,
        add_zero, hre, him]
      have hd2 : d ^ 2 = c ^ 2 - 4 := by linarith
      calc (c * Real.cos α + 2) ^ 2 + (d * Real.sin α) ^ 2
          = (c * Real.cos α + 2) ^ 2 + d ^ 2 * Real.sin α ^ 2 := by ring
        _ = (c * Real.cos α + 2) ^ 2 + (c ^ 2 - 4) * (1 - Real.cos α ^ 2) := by rw [hd2, hsc]
        _ = (c + 2 * Real.cos α) ^ 2 := by ring
    have h1 : ‖p - 2‖ = c - 2 * Real.cos α := by
      nlinarith [norm_nonneg (p - 2), Real.cos_le_one α]
    have h2 : ‖p + 2‖ = c + 2 * Real.cos α := by
      nlinarith [norm_nonneg (p + 2), Real.neg_one_le_cos α]
    change ‖p - 2‖ + ‖p + 2‖ = 2 * c
    linarith

/-- Minkowski-sum characterization of $\mathcal{R}_{a, b}$ as $e_a + e_b$ (Property (A)). -/
theorem boydRegion_eq_add_joukowski {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    boydRegion a b =
      {r : ℂ | ∃ z ∈ joukowskiEllipse a, ∃ w ∈ joukowskiEllipse b, r = z + w} := by
  ext r
  rw [mem_boydRegion_iff, Set.mem_ofPred_eq, joukowskiEllipse_eq_range ha,
    joukowskiEllipse_eq_range hb]
  constructor
  · rintro ⟨α, β, rfl⟩
    refine ⟨_, ⟨α, rfl⟩, _, ⟨β, rfl⟩, Complex.ext ?_ ?_⟩
    · rw [boydParam_re, Complex.add_re, (joukowskiParam_re_im a α).1, (joukowskiParam_re_im b β).1]
    · rw [boydParam_im, Complex.add_im, (joukowskiParam_re_im a α).2, (joukowskiParam_re_im b β).2]
  · rintro ⟨_, ⟨α, rfl⟩, _, ⟨β, rfl⟩, rfl⟩
    refine ⟨α, β, Complex.ext ?_ ?_⟩
    · rw [boydParam_re, Complex.add_re, (joukowskiParam_re_im a α).1, (joukowskiParam_re_im b β).1]
    · rw [boydParam_im, Complex.add_im, (joukowskiParam_re_im a α).2, (joukowskiParam_re_im b β).2]

/-- Shifted-ellipse union characterization $\mathcal{R}_{a, b} = \bigcup_{z \in e_a} E_{b, z}$
(Property (A)). -/
theorem boydRegion_eq_iUnion_shiftedEllipse {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    boydRegion a b = ⋃ z ∈ joukowskiEllipse a, shiftedEllipse b z := by
  rw [boydRegion_eq_add_joukowski ha hb]
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, shiftedEllipse_def, joukowskiEllipse_def]
  constructor
  · rintro ⟨z, hz, w, hw, rfl⟩
    refine ⟨z, hz, ?_⟩
    rw [show z + w - (z + 2) = w - 2 by ring, show z + w - (z - 2) = w + 2 by ring]
    exact hw
  · rintro ⟨z, hz, hr⟩
    refine ⟨z, hz, r - z, ?_, by ring⟩
    rw [show r - z - 2 = r - (z + 2) by ring, show r - z + 2 = r - (z - 2) by ring]
    exact hr

/-- Imaginary-part bound on the filled ellipse $D_a$: $|\mathrm{Im}(z)| \le |a - a^{-1}|$. -/
theorem abs_im_le_of_mem_filledEllipse {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ filledEllipse a) :
    |z.im| ≤ |a - a⁻¹| := by
  rw [filledEllipse_def, Set.mem_ofPred_eq] at hz
  have hdiff : (z - 2) - starRingEnd ℂ (z + 2) = ⟨-4, 2 * z.im⟩ := by
    apply Complex.ext <;> simp <;> ring
  have htri : ‖(z - 2) - starRingEnd ℂ (z + 2)‖ ≤ 2 * (a + a⁻¹) := by
    calc ‖(z - 2) - starRingEnd ℂ (z + 2)‖
        ≤ ‖z - 2‖ + ‖starRingEnd ℂ (z + 2)‖ := norm_sub_le _ _
      _ = ‖z - 2‖ + ‖z + 2‖ := by rw [Complex.norm_conj]
      _ ≤ 2 * (a + a⁻¹) := hz
  have hsq : ‖(z - 2) - starRingEnd ℂ (z + 2)‖ ^ 2 ≤ (2 * (a + a⁻¹)) ^ 2 := by
    nlinarith [norm_nonneg ((z - 2) - starRingEnd ℂ (z + 2)), two_le_add_inv ha]
  rw [hdiff, norm_sq_eq_re_im] at hsq
  simp only at hsq
  have hcd := add_inv_sq_sub_sub_inv_sq (ne_of_gt ha)
  exact sq_le_sq.mp (by nlinarith)

/-- Modulus bound on the filled ellipse $D_a$: $|z| \le a + a^{-1}$. -/
theorem norm_le_of_mem_filledEllipse {a : ℝ} {z : ℂ} (hz : z ∈ filledEllipse a) :
    ‖z‖ ≤ a + a⁻¹ := by
  rw [filledEllipse_def, Set.mem_ofPred_eq] at hz
  have htri : 2 * ‖z‖ ≤ ‖z - 2‖ + ‖z + 2‖ := by
    have h := norm_add_le (z - 2) (z + 2)
    rw [show (z - 2) + (z + 2) = (2 : ℂ) * z by ring, norm_mul, Complex.norm_ofNat] at h
    exact h
  linarith

private lemma norm_le_of_mem_minkowskiFilled {a b : ℝ} {r : ℂ} (hr : r ∈ minkowskiFilled a b) :
    ‖r‖ ≤ a + a⁻¹ + b + b⁻¹ := by
  rw [minkowskiFilled_def, Set.mem_ofPred_eq] at hr
  obtain ⟨z, hz, w, hw, rfl⟩ := hr
  calc ‖z + w‖ ≤ ‖z‖ + ‖w‖ := norm_add_le z w
    _ ≤ (a + a⁻¹) + (b + b⁻¹) :=
        add_le_add (norm_le_of_mem_filledEllipse hz) (norm_le_of_mem_filledEllipse hw)
    _ = a + a⁻¹ + b + b⁻¹ := by ring

private lemma boydRegion_subset_minkowskiFilled {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    boydRegion a b ⊆ minkowskiFilled a b := by
  intro r hr
  rw [boydRegion_eq_add_joukowski ha hb, Set.mem_ofPred_eq] at hr
  obtain ⟨z, hz, w, hw, rfl⟩ := hr
  exact ⟨z, le_of_eq hz, w, le_of_eq hw, rfl⟩

/-- Exact torus radius $R_{a, b} = a + a^{-1} + b + b^{-1}$ of `-boydCore`. -/
theorem torusRadius_neg_boydCore {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    torusRadius (pairRadii a b) (-boydCore) = a + a⁻¹ + b + b⁻¹ := by
  rw [torusRadius_def, torusImage_neg_boydCore a b]
  have hmem_max : ((a + a⁻¹ + b + b⁻¹ : ℝ) : ℂ) ∈ boydRegion a b := by
    rw [mem_boydRegion_iff]
    exact ⟨0, 0, Complex.ext (by simp; ring) (by simp)⟩
  have hnorm_max : ‖((a + a⁻¹ + b + b⁻¹ : ℝ) : ℂ)‖ = a + a⁻¹ + b + b⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hle_all : ∀ x ∈ (fun z : ℂ ↦ ‖z‖) '' boydRegion a b, x ≤ a + a⁻¹ + b + b⁻¹ := by
    rintro _ ⟨r, hr, rfl⟩
    exact norm_le_of_mem_minkowskiFilled (boydRegion_subset_minkowskiFilled ha hb hr)
  refine le_antisymm (csSup_le ⟨_, ⟨_, hmem_max, rfl⟩⟩ hle_all) ?_
  rw [← hnorm_max]
  exact le_csSup ⟨a + a⁻¹ + b + b⁻¹, hle_all⟩ ⟨_, hmem_max, rfl⟩

/-- Characterization of $0 \in \mathcal{R}_{a, b}$ via $a + a^{-1} = b + b^{-1}$. -/
theorem zero_mem_boydRegion_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (0 : ℂ) ∈ boydRegion a b ↔ a + a⁻¹ = b + b⁻¹ := by
  rw [boydRegion_eq_add_joukowski ha hb, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, hz, w, hw, h0⟩
    have hwz : w = -z := eq_neg_of_add_eq_zero_right h0.symm
    have hf : focusSum w = focusSum z := by rw [hwz, focusSum_neg]
    change focusSum z = 2 * (a + a⁻¹) at hz
    change focusSum w = 2 * (b + b⁻¹) at hw
    linarith
  · intro heq
    refine ⟨((a + a⁻¹ : ℝ) : ℂ), ?_, (-(b + b⁻¹ : ℝ) : ℂ), ?_, ?_⟩
    · rw [joukowskiEllipse_eq_range ha]; exact ⟨0, by simp⟩
    · rw [joukowskiEllipse_eq_range hb]; exact ⟨Real.pi, by simp [Real.cos_pi, Real.sin_pi]⟩
    · rw [heq]; ring

/-- Characterization of $0 \in \mathcal{R}_{a, b}$ as $a = b \lor a = b^{-1}$. -/
theorem zero_mem_boydRegion_iff_eq_or_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (0 : ℂ) ∈ boydRegion a b ↔ a = b ∨ a = b⁻¹ := by
  rw [zero_mem_boydRegion_iff ha hb]
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hb0 : b ≠ 0 := ne_of_gt hb
  constructor
  · intro h
    have hfac : (a - b) * (a * b - 1) = 0 := by
      have : (a + a⁻¹) - (b + b⁻¹) = 0 := by linarith
      field_simp [ha0, hb0] at this; linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (by linarith)
    · right; field_simp [hb0]; linarith
  · rintro (rfl | rfl)
    · rfl
    · rw [inv_inv, add_comm]

/-! ### Section 3: Complement Decomposition, Claim, and Uniqueness of Bounded Component -/

/-- Each filled ellipse $D_a$ is compact. -/
theorem isCompact_filledEllipse (a : ℝ) : IsCompact (filledEllipse a) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · rw [filledEllipse_def]; exact isClosed_le continuous_focusSum continuous_const
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨max 0 (a + a⁻¹), fun z hz ↦ ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact le_trans (norm_le_of_mem_filledEllipse hz) (le_max_right _ _)

/-- Each filled ellipse $D_a$ is convex. -/
theorem convex_filledEllipse (a : ℝ) : Convex ℝ (filledEllipse a) := by
  intro z hz w hw s t hs ht hst
  change focusSum z ≤ 2 * (a + a⁻¹) at hz
  change focusSum w ≤ 2 * (a + a⁻¹) at hw
  change focusSum (s • z + t • w) ≤ 2 * (a + a⁻¹)
  calc focusSum (s • z + t • w)
      ≤ s * focusSum z + t * focusSum w := focusSum_convex_combo hs ht hst
    _ ≤ s * (2 * (a + a⁻¹)) + t * (2 * (a + a⁻¹)) :=
        add_le_add (mul_le_mul_of_nonneg_left hz hs) (mul_le_mul_of_nonneg_left hw ht)
    _ = 2 * (a + a⁻¹) := by rw [← add_mul, hst, one_mul]

/-- Each open filled ellipse $D_a^{\circ}$ is open. -/
theorem isOpen_openFilledEllipse (a : ℝ) : IsOpen (openFilledEllipse a) := by
  rw [openFilledEllipse_def]; exact isOpen_lt continuous_focusSum continuous_const

/-- Each open filled ellipse $D_a^{\circ}$ is convex. -/
theorem convex_openFilledEllipse (a : ℝ) : Convex ℝ (openFilledEllipse a) := by
  intro z hz w hw s t hs ht hst
  change focusSum z < 2 * (a + a⁻¹) at hz
  change focusSum w < 2 * (a + a⁻¹) at hw
  change focusSum (s • z + t • w) < 2 * (a + a⁻¹)
  have hlt : s * focusSum z + t * focusSum w < 2 * (a + a⁻¹) := by
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · have ht1 : t = 1 := by linarith
      simp [ht1, hw]
    · have h1 := mul_lt_mul_of_pos_left hz hs_pos
      have h2 := mul_le_mul_of_nonneg_left hw.le ht
      have h3 : s * (2 * (a + a⁻¹)) + t * (2 * (a + a⁻¹)) = 2 * (a + a⁻¹) := by
        rw [← add_mul, hst, one_mul]
      linarith
  linarith [focusSum_convex_combo (z := z) (w := w) hs ht hst]

private lemma isCompact_joukowskiEllipse (a : ℝ) : IsCompact (joukowskiEllipse a) := by
  refine (isCompact_filledEllipse a).of_isClosed_subset ?_ (fun _ hz ↦ le_of_eq hz)
  rw [joukowskiEllipse_def]; exact isClosed_eq continuous_focusSum continuous_const

private lemma isConnected_joukowskiEllipse {a : ℝ} (ha : 0 < a) :
    IsConnected (joukowskiEllipse a) := by
  rw [joukowskiEllipse_eq_range ha]; exact isConnected_range (by fun_prop)

private lemma neg_mem_joukowskiEllipse {a : ℝ} {w : ℂ} (hw : w ∈ joukowskiEllipse a) :
    -w ∈ joukowskiEllipse a := by
  change focusSum (-w) = 2 * (a + a⁻¹)
  rw [focusSum_neg]; exact hw

/-- The Minkowski sum $D_a + D_b$ is compact. -/
theorem isCompact_minkowskiFilled (a b : ℝ) : IsCompact (minkowskiFilled a b) := by
  have heq : minkowskiFilled a b =
      (fun p : ℂ × ℂ ↦ p.1 + p.2) '' (filledEllipse a ×ˢ filledEllipse b) := by
    ext r
    simp only [minkowskiFilled_def, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Prod.exists]
    exact ⟨fun ⟨z, hz, w, hw, h⟩ ↦ ⟨z, w, ⟨hz, hw⟩, h.symm⟩,
      fun ⟨z, w, ⟨hz, hw⟩, h⟩ ↦ ⟨z, hz, w, hw, h.symm⟩⟩
  rw [heq]
  exact ((isCompact_filledEllipse a).prod (isCompact_filledEllipse b)).image continuous_add

/-- The Minkowski sum $D_a + D_b$ is convex. -/
theorem convex_minkowskiFilled (a b : ℝ) : Convex ℝ (minkowskiFilled a b) := by
  intro r₁ hr₁ r₂ hr₂ s t hs ht hst
  rw [minkowskiFilled_def, Set.mem_ofPred_eq] at hr₁ hr₂ ⊢
  obtain ⟨z₁, hz₁, w₁, hw₁, rfl⟩ := hr₁
  obtain ⟨z₂, hz₂, w₂, hw₂, rfl⟩ := hr₂
  refine ⟨s • z₁ + t • z₂, convex_filledEllipse a hz₁ hz₂ hs ht hst,
    s • w₁ + t • w₂, convex_filledEllipse b hw₁ hw₂ hs ht hst, ?_⟩
  simp only [smul_add]; abel

/-- For $a, b > 0$, the origin $0$ lies in $D_a + D_b$. -/
theorem zero_mem_minkowskiFilled {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (0 : ℂ) ∈ minkowskiFilled a b := by
  refine ⟨0, ?_, 0, ?_, by ring⟩
  · change focusSum 0 ≤ 2 * (a + a⁻¹); rw [focusSum_zero]; linarith [two_le_add_inv ha]
  · change focusSum 0 ≤ 2 * (b + b⁻¹); rw [focusSum_zero]; linarith [two_le_add_inv hb]

private lemma boydInnerOpen_subset_minkowskiFilled {a b : ℝ} (hb : 0 < b) :
    boydInnerOpen a b ⊆ minkowskiFilled a b := by
  intro r hr
  have hw : ((b + b⁻¹ : ℝ) : ℂ) ∈ joukowskiEllipse b := by
    rw [joukowskiEllipse_eq_range hb]; exact ⟨0, by simp⟩
  have hnw : (-((b + b⁻¹ : ℝ) : ℂ)) ∈ filledEllipse b :=
    le_of_eq (neg_mem_joukowskiEllipse hw)
  have hrw : r + ((b + b⁻¹ : ℝ) : ℂ) ∈ filledEllipse a :=
    le_of_lt (show focusSum (r + ((b + b⁻¹ : ℝ) : ℂ)) < 2 * (a + a⁻¹) from hr _ hw)
  exact ⟨r + ((b + b⁻¹ : ℝ) : ℂ), hrw, -((b + b⁻¹ : ℝ) : ℂ), hnw, by ring⟩

/-- Disjointness of $W_{a, b}^{\circ}$ and $(D_a + D_b)^c$. -/
theorem disjoint_boydInnerOpen_compl_minkowskiFilled {a b : ℝ} (hb : 0 < b) :
    Disjoint (boydInnerOpen a b) (minkowskiFilled a b)ᶜ :=
  Set.disjoint_compl_right_iff_subset.mpr (boydInnerOpen_subset_minkowskiFilled hb)

/-- Exact decomposition $\mathbb{C} \setminus \mathcal{R}_{a, b} =
W_{a, b}^{\circ} \cup (D_a + D_b)^c$ for $a \ge b \ge 1$. -/
theorem compl_boydRegion_eq_union {a b : ℝ} (hb : 1 ≤ b) (hba : b ≤ a) :
    (boydRegion a b)ᶜ = boydInnerOpen a b ∪ (minkowskiFilled a b)ᶜ := by
  have hb0 : 0 < b := by linarith
  have ha0 : 0 < a := by linarith
  have hle : b + b⁻¹ ≤ a + a⁻¹ := add_inv_le_add_inv hb hba
  ext r
  simp only [Set.mem_compl_iff, Set.mem_union]
  constructor
  · intro hr
    have hne : ∀ w ∈ joukowskiEllipse b, focusSum (r + w) ≠ 2 * (a + a⁻¹) := by
      intro w hw heq
      apply hr
      rw [boydRegion_eq_add_joukowski ha0 hb0, Set.mem_ofPred_eq]
      exact ⟨r + w, heq, -w, neg_mem_joukowskiEllipse hw, by ring⟩
    have hconn : IsConnected ((fun w ↦ focusSum (r + w)) '' joukowskiEllipse b) :=
      (isConnected_joukowskiEllipse hb0).image _
        (continuous_focusSum.comp (continuous_const.add continuous_id)).continuousOn
    by_cases hlt : ∃ w₀ ∈ joukowskiEllipse b, focusSum (r + w₀) < 2 * (a + a⁻¹)
    · left
      intro w hw
      change focusSum (r + w) < 2 * (a + a⁻¹)
      by_contra hge; push Not at hge
      have hgt : 2 * (a + a⁻¹) < focusSum (r + w) := lt_of_le_of_ne hge (hne w hw).symm
      obtain ⟨w₀, hw₀, hw₀_lt⟩ := hlt
      obtain ⟨u, hu, hu_eq⟩ :=
        hconn.isPreconnected.Icc_subset ⟨w₀, hw₀, rfl⟩ ⟨w, hw, rfl⟩ ⟨hw₀_lt.le, hgt.le⟩
      exact hne u hu hu_eq
    · push Not at hlt
      have hall_gt : ∀ w ∈ joukowskiEllipse b, 2 * (a + a⁻¹) < focusSum (r + w) := fun w hw ↦
        lt_of_le_of_ne (hlt w hw) (hne w hw).symm
      right
      rintro ⟨z, hz, w, hw, hr_eq⟩
      let q : ℂ := if 0 ≤ r.re then -((a + a⁻¹ : ℝ) : ℂ) else ((a + a⁻¹ : ℝ) : ℂ)
      have hpa : ((a + a⁻¹ : ℝ) : ℂ) ∈ joukowskiEllipse a := by
        rw [joukowskiEllipse_eq_range ha0]; exact ⟨0, by simp⟩
      have hq_mem : q ∈ filledEllipse a := by
        by_cases hre : 0 ≤ r.re
        · simp only [q, hre, ↓reduceIte]; exact le_of_eq (neg_mem_joukowskiEllipse hpa)
        · simp only [q, hre, ↓reduceIte]; exact le_of_eq hpa
      have hq_far : 2 * (b + b⁻¹) ≤ focusSum (q - r) := by
        have hc2 : 2 ≤ a + a⁻¹ := two_le_add_inv ha0
        unfold focusSum
        by_cases hre : 0 ≤ r.re
        · simp only [q, hre, ↓reduceIte]
          have h1 := Complex.abs_re_le_norm (-((a + a⁻¹ : ℝ) : ℂ) - r - 2)
          have h2 := Complex.abs_re_le_norm (-((a + a⁻¹ : ℝ) : ℂ) - r + 2)
          simp only [Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
            Complex.re_ofNat] at h1 h2
          rw [abs_of_nonpos (by linarith)] at h1; rw [abs_of_nonpos (by linarith)] at h2
          linarith
        · push Not at hre
          simp only [q, not_le.mpr hre, ↓reduceIte]
          have h1 := Complex.abs_re_le_norm (((a + a⁻¹ : ℝ) : ℂ) - r - 2)
          have h2 := Complex.abs_re_le_norm (((a + a⁻¹ : ℝ) : ℂ) - r + 2)
          simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofNat] at h1 h2
          rw [abs_of_nonneg (by linarith)] at h1; rw [abs_of_nonneg (by linarith)] at h2
          linarith
      have hz_near : focusSum (z - r) ≤ 2 * (b + b⁻¹) := by
        rw [show z - r = -w by rw [hr_eq]; ring, focusSum_neg]; exact hw
      let g : ℝ → ℝ := fun t ↦ focusSum (((1 - t) • z + t • q) - r)
      have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
        (continuous_focusSum.comp (by fun_prop)).continuousOn
      obtain ⟨t₀, ht₀, ht₀_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hg_cont
        ⟨by simpa [g] using hz_near, by simpa [g] using hq_far⟩
      set z₀ : ℂ := (1 - t₀) • z + t₀ • q
      have hz₀_mem : z₀ ∈ filledEllipse a :=
        convex_filledEllipse a hz hq_mem (by linarith [ht₀.2]) ht₀.1 (by ring)
      have hgt := hall_gt (z₀ - r) ht₀_eq
      rw [show r + (z₀ - r) = z₀ by ring] at hgt
      change focusSum z₀ ≤ 2 * (a + a⁻¹) at hz₀_mem
      linarith
  · rintro (hr | hr) hmem
    · rw [boydRegion_eq_add_joukowski ha0 hb0, Set.mem_ofPred_eq] at hmem
      obtain ⟨z, hz, w, hw, rfl⟩ := hmem
      have hlt : focusSum (z + w + -w) < 2 * (a + a⁻¹) := hr (-w) (neg_mem_joukowskiEllipse hw)
      rw [show z + w + -w = z by ring] at hlt
      change focusSum z = 2 * (a + a⁻¹) at hz
      linarith
    · exact hr (boydRegion_subset_minkowskiFilled ha0 hb0 hmem)

/-- The inner open set $W_{a, b}^{\circ}$ is open for $b > 0$. -/
theorem isOpen_boydInnerOpen {a b : ℝ} (hb : 0 < b) : IsOpen (boydInnerOpen a b) := by
  rw [Metric.isOpen_iff]
  intro r hr
  have hcont : ContinuousOn (fun w : ℂ ↦ focusSum (r + w)) (joukowskiEllipse b) :=
    (continuous_focusSum.comp (continuous_const.add continuous_id)).continuousOn
  obtain ⟨w₀, hw₀, hmax⟩ := (isCompact_joukowskiEllipse b).exists_isMaxOn
    (isConnected_joukowskiEllipse hb).nonempty hcont
  have hlt0 : focusSum (r + w₀) < 2 * (a + a⁻¹) := hr w₀ hw₀
  let ε : ℝ := (2 * (a + a⁻¹) - focusSum (r + w₀)) / 2
  refine ⟨ε, by dsimp only [ε]; linarith, fun r' hr' w hw ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hr'
  have hle_max : focusSum (r + w) ≤ focusSum (r + w₀) := hmax hw
  have h1 : ‖r' + w - 2‖ ≤ ‖r + w - 2‖ + ‖r' - r‖ := by
    rw [show r' + w - 2 = (r + w - 2) + (r' - r) by ring]; exact norm_add_le _ _
  have h2 : ‖r' + w + 2‖ ≤ ‖r + w + 2‖ + ‖r' - r‖ := by
    rw [show r' + w + 2 = (r + w + 2) + (r' - r) by ring]; exact norm_add_le _ _
  change focusSum (r' + w) < 2 * (a + a⁻¹)
  have hsum : focusSum (r' + w) ≤ focusSum (r + w) + 2 * ‖r' - r‖ := by
    unfold focusSum; linarith
  dsimp only [ε] at hr'
  linarith

/-- The inner open set $W_{a, b}^{\circ}$ is convex. -/
theorem convex_boydInnerOpen (a b : ℝ) : Convex ℝ (boydInnerOpen a b) := by
  intro r₁ hr₁ r₂ hr₂ s t hs ht hst w hw
  have heq : (s • r₁ + t • r₂) + w = s • (r₁ + w) + t • (r₂ + w) := by
    simp only [Complex.real_smul]
    calc (s : ℂ) * r₁ + (t : ℂ) * r₂ + w
        = (s : ℂ) * r₁ + (t : ℂ) * r₂ + ((s + t : ℝ) : ℂ) * w := by rw [hst]; simp
      _ = (s : ℂ) * (r₁ + w) + (t : ℂ) * (r₂ + w) := by push_cast; ring
  rw [heq]
  exact convex_openFilledEllipse a (hr₁ w hw) (hr₂ w hw) hs ht hst

/-- The inner open set $W_{a, b}^{\circ}$ is bounded for $b > 0$. -/
theorem isBounded_boydInnerOpen {a b : ℝ} (hb : 0 < b) :
    Bornology.IsBounded (boydInnerOpen a b) :=
  (isCompact_minkowskiFilled a b).isBounded.subset (boydInnerOpen_subset_minkowskiFilled hb)

/-- For $a \ge b \ge 1$, $a > b \iff 0 \in W_{a, b}^{\circ}$. -/
theorem zero_mem_boydInnerOpen_iff {a b : ℝ} (hb : 1 ≤ b) (hba : b ≤ a) :
    a > b ↔ (0 : ℂ) ∈ boydInnerOpen a b := by
  have hb0 : 0 < b := by linarith
  constructor
  · intro hlt w hw
    change focusSum (0 + w) < 2 * (a + a⁻¹)
    rw [zero_add]
    change focusSum w = 2 * (b + b⁻¹) at hw
    linarith [add_inv_lt_add_inv hb hlt]
  · intro h0
    obtain ⟨w, hw⟩ := (isConnected_joukowskiEllipse hb0).nonempty
    have hlt : focusSum (0 + w) < 2 * (a + a⁻¹) := h0 w hw
    rw [zero_add] at hlt
    change focusSum w = 2 * (b + b⁻¹) at hw
    by_contra hle; push Not at hle
    have hab : a = b := le_antisymm hle hba
    subst hab; linarith

/-- For $a \ge b \ge 1$, $W_{a, b}^{\circ}$ is nonempty iff $a > b$. -/
theorem boydInnerOpen_nonempty_iff {a b : ℝ} (hb : 1 ≤ b) (hba : b ≤ a) :
    (boydInnerOpen a b).Nonempty ↔ a > b := by
  constructor
  · rintro ⟨r, hr⟩
    have hnr : -r ∈ boydInnerOpen a b := by
      intro w hw
      have hmem : focusSum (r + -w) < 2 * (a + a⁻¹) := hr (-w) (neg_mem_joukowskiEllipse hw)
      change focusSum (-r + w) < 2 * (a + a⁻¹)
      rw [show -r + w = -(r + -w) by ring, focusSum_neg]; exact hmem
    have h0 : (0 : ℂ) ∈ boydInnerOpen a b := by
      have hmid := convex_boydInnerOpen a b hr hnr (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      rwa [show ((1 / 2 : ℝ) • r + (1 / 2 : ℝ) • (-r) : ℂ) = 0 by simp [Complex.real_smul]] at hmid
    exact (zero_mem_boydInnerOpen_iff hb hba).mpr h0
  · intro hlt; exact ⟨0, (zero_mem_boydInnerOpen_iff hb hba).mp hlt⟩

/-- The exterior $(D_a + D_b)^c$ is open. -/
theorem isOpen_compl_minkowskiFilled (a b : ℝ) : IsOpen (minkowskiFilled a b)ᶜ :=
  (isCompact_minkowskiFilled a b).isClosed.isOpen_compl

/-- The exterior $(D_a + D_b)^c$ is unbounded. -/
theorem not_isBounded_compl_minkowskiFilled (a b : ℝ) :
    ¬ Bornology.IsBounded (minkowskiFilled a b)ᶜ := by
  intro hbdd
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  set M : ℝ := max (max 0 (a + a⁻¹ + b + b⁻¹)) R + 1
  have hM0 : 0 ≤ M := by
    have h1 : 0 ≤ max 0 (a + a⁻¹ + b + b⁻¹) := le_max_left _ _
    have h2 : 0 ≤ max (max 0 (a + a⁻¹ + b + b⁻¹)) R := le_trans h1 (le_max_left _ _)
    linarith
  have hnormM : ‖((M : ℝ) : ℂ)‖ = M := by rw [Complex.norm_real, Real.norm_of_nonneg hM0]
  have hM_mem : ((M : ℝ) : ℂ) ∈ (minkowskiFilled a b)ᶜ := by
    intro hmem
    have hle := norm_le_of_mem_minkowskiFilled hmem
    rw [hnormM] at hle
    have hle1 : a + a⁻¹ + b + b⁻¹ ≤ max (max 0 (a + a⁻¹ + b + b⁻¹)) R :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    linarith
  have hdist := hR hM_mem
  simp only [Metric.mem_closedBall, dist_zero_right, hnormM] at hdist
  have hle2 : R ≤ max (max 0 (a + a⁻¹ + b + b⁻¹)) R := le_max_right _ _
  linarith

/-- For $a, b > 0$, the exterior $(D_a + D_b)^c$ is connected. -/
theorem isConnected_compl_minkowskiFilled {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsConnected (minkowskiFilled a b)ᶜ := by
  set R : ℝ := a + a⁻¹ + b + b⁻¹
  have hR0 : 0 ≤ R := by positivity
  have hsub : ∀ z : ℂ, R < ‖z‖ → z ∈ (minkowskiFilled a b)ᶜ := fun z hz hmem ↦
    not_le_of_gt hz (norm_le_of_mem_minkowskiFilled hmem)
  have hbase_mem : ((R + 1 : ℝ) : ℂ) ∈ (minkowskiFilled a b)ᶜ :=
    hsub _ (by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith)
  have hray : ∀ {z : ℂ}, z ∈ (minkowskiFilled a b)ᶜ → ∀ s : ℝ, 1 ≤ s →
      s • z ∈ (minkowskiFilled a b)ᶜ := by
    intro z hz s hs hmem
    apply hz
    have hs0 : 0 < s := by linarith
    have hconv := convex_minkowskiFilled a b (zero_mem_minkowskiFilled ha hb) hmem
      (show 0 ≤ 1 - s⁻¹ by linarith [inv_le_one_of_one_le₀ hs]) (inv_nonneg.mpr hs0.le) (by ring)
    rwa [smul_zero, zero_add, smul_smul, inv_mul_cancel₀ (ne_of_gt hs0), one_smul] at hconv
  have hpath : IsPathConnected (minkowskiFilled a b)ᶜ := by
    refine ⟨((R + 1 : ℝ) : ℂ), hbase_mem, fun z hz ↦ ?_⟩
    have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr fun h0 ↦ hz (h0 ▸ zero_mem_minkowskiFilled ha hb)
    set S : ℝ := max 1 ((R + 1) / ‖z‖)
    have hS1 : 1 ≤ S := le_max_left _ _
    have hS_norm : R < ‖S • z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      have := mul_le_mul_of_nonneg_right (le_max_right 1 ((R + 1) / ‖z‖)) hznorm.le
      rw [div_mul_cancel₀ _ (ne_of_gt hznorm)] at this; linarith
    have hjoin1 : JoinedIn (minkowskiFilled a b)ᶜ z (S • z) :=
      ⟨⟨⟨fun t ↦ (1 + (t : ℝ) * (S - 1)) • z, by fun_prop⟩, by simp, by simp⟩,
        fun t ↦ hray hz _ (by nlinarith [t.2.1])⟩
    set w : ℂ := S • z
    let θ₀ : ℝ := Complex.arg w
    have harg : w = (‖w‖ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I w).symm
    have hjoin2 : JoinedIn (minkowskiFilled a b)ᶜ w (‖w‖ : ℂ) := by
      refine ⟨⟨⟨fun t ↦ (‖w‖ : ℂ) * Complex.exp (((1 - (t : ℝ)) * θ₀ : ℝ) * Complex.I),
        by fun_prop⟩, by simp [← harg], by simp⟩, fun t ↦ hsub _ ?_⟩
      change R < ‖(‖w‖ : ℂ) * Complex.exp (((1 - (t : ℝ)) * θ₀ : ℝ) * Complex.I)‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hS_norm
    have hjoin3 : JoinedIn (minkowskiFilled a b)ᶜ (‖w‖ : ℂ) ((R + 1 : ℝ) : ℂ) := by
      refine ⟨⟨⟨fun t ↦ (((1 - (t : ℝ)) * ‖w‖ + (t : ℝ) * (R + 1) : ℝ) : ℂ), by fun_prop⟩,
        by simp, by simp⟩, fun t ↦ hsub _ ?_⟩
      have hpos : R < (1 - (t : ℝ)) * ‖w‖ + (t : ℝ) * (R + 1) := by
        by_cases ht : (t : ℝ) = 0
        · simp [ht, hS_norm]
        · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
          have h1 := mul_le_mul_of_nonneg_left hS_norm.le (show 0 ≤ 1 - (t : ℝ) by linarith [t.2.2])
          linarith
      change R < ‖(((1 - (t : ℝ)) * ‖w‖ + (t : ℝ) * (R + 1) : ℝ) : ℂ)‖
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact hpos
    exact ((hjoin1.trans hjoin2).trans hjoin3).symm
  exact hpath.isConnected

private lemma preconnected_subset_of_disjoint_open_union {S U V : Set ℂ} (hS : IsPreconnected S)
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V) (hsub : S ⊆ U ∪ V)
    {x : ℂ} (hxS : x ∈ S) (hxU : x ∈ U) : S ⊆ U := by
  intro y hyS
  rcases hsub hyS with hyU | hyV
  · exact hyU
  · exfalso
    obtain ⟨z, _, hzU, hzV⟩ := hS U V hU hV hsub ⟨x, hxS, hxU⟩ ⟨y, hyS, hyV⟩
    exact Set.disjoint_left.mp hdisj hzU hzV

/-- For $a \ge b \ge 1$, the unbounded component of $\mathbb{C} \setminus \mathcal{R}_{a, b}$
equals $(D_a + D_b)^c$. -/
theorem unboundedComponent_neg_boydCore_eq {a b : ℝ} (hb : 1 ≤ b) (hba : b ≤ a) :
    unboundedComponent (pairRadii a b) (-boydCore) = (minkowskiFilled a b)ᶜ := by
  have hb0 : 0 < b := by linarith
  have ha0 : 0 < a := by linarith
  rw [unboundedComponent_def, torusImage_neg_boydCore a b,
    torusRadius_neg_boydCore ha0 hb0]
  set x₀ : ℂ := ((a + a⁻¹ + b + b⁻¹ + 1 : ℝ) : ℂ)
  have hx₀_mem : x₀ ∈ (minkowskiFilled a b)ᶜ := fun hmem ↦ by
    have hle := norm_le_of_mem_minkowskiFilled hmem
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle; linarith
  have hcompl_sub : (minkowskiFilled a b)ᶜ ⊆ (boydRegion a b)ᶜ := by
    rw [compl_boydRegion_eq_union hb hba]; exact Set.subset_union_right
  refine Set.Subset.antisymm ?_ ?_
  · refine preconnected_subset_of_disjoint_open_union isPreconnected_connectedComponentIn
      (isOpen_compl_minkowskiFilled a b) (isOpen_boydInnerOpen hb0)
      (disjoint_boydInnerOpen_compl_minkowskiFilled hb0).symm ?_
      (mem_connectedComponentIn (hcompl_sub hx₀_mem)) hx₀_mem
    rw [Set.union_comm, ← compl_boydRegion_eq_union hb hba]
    exact connectedComponentIn_subset _ _
  · exact (isConnected_compl_minkowskiFilled ha0 hb0).isPreconnected.subset_connectedComponentIn
      hx₀_mem hcompl_sub

private lemma filledEllipse_inv (a : ℝ) : filledEllipse a⁻¹ = filledEllipse a := by
  ext z; simp only [filledEllipse_def, Set.mem_ofPred_eq, inv_inv, add_comm]

private lemma minkowskiFilled_swap (a b : ℝ) : minkowskiFilled b a = minkowskiFilled a b := by
  ext r; simp only [minkowskiFilled_def, Set.mem_ofPred_eq]
  exact ⟨fun ⟨z, hz, w, hw, h⟩ ↦ ⟨w, hw, z, hz, by rw [h, add_comm]⟩,
    fun ⟨z, hz, w, hw, h⟩ ↦ ⟨w, hw, z, hz, by rw [h, add_comm]⟩⟩

private lemma exists_ordered_ge_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ A B : ℝ, 1 ≤ B ∧ B ≤ A ∧
      boydRegion a b = boydRegion A B ∧
      minkowskiFilled a b = minkowskiFilled A B ∧
      a + a⁻¹ + b + b⁻¹ = A + A⁻¹ + B + B⁻¹ := by
  set a₁ : ℝ := max a a⁻¹
  set b₁ : ℝ := max b b⁻¹
  have hge1 : ∀ {x : ℝ}, 0 < x → 1 ≤ max x x⁻¹ := fun {x} hx ↦ by
    by_cases h : 1 ≤ x
    · exact le_trans h (le_max_left _ _)
    · push Not at h; exact le_trans ((one_le_inv₀ hx).mpr h.le) (le_max_right _ _)
  have ha₁ : 1 ≤ a₁ := hge1 ha
  have hb₁ : 1 ≤ b₁ := hge1 hb
  have hsum : ∀ x : ℝ, x + x⁻¹ = max x x⁻¹ + (max x x⁻¹)⁻¹ := fun x ↦ by
    rcases le_total x x⁻¹ with h | h
    · simp [max_eq_right h, add_comm]
    · simp [max_eq_left h]
  have hreg1 : boydRegion a b = boydRegion a₁ b₁ := by
    have h1 : boydRegion a b = boydRegion a₁ b := by
      rcases le_total a a⁻¹ with h | h
      · simp only [a₁, max_eq_right h]; exact (boydRegion_inv_left a b).symm
      · simp [a₁, max_eq_left h]
    have h2 : boydRegion a₁ b = boydRegion a₁ b₁ := by
      rcases le_total b b⁻¹ with h | h
      · simp only [b₁, max_eq_right h]; exact (boydRegion_inv_right a₁ b).symm
      · simp [b₁, max_eq_left h]
    exact h1.trans h2
  have hmink1 : minkowskiFilled a b = minkowskiFilled a₁ b₁ := by
    have h1 : filledEllipse a = filledEllipse a₁ := by
      rcases le_total a a⁻¹ with h | h
      · simp only [a₁, max_eq_right h]; exact (filledEllipse_inv a).symm
      · simp [a₁, max_eq_left h]
    have h2 : filledEllipse b = filledEllipse b₁ := by
      rcases le_total b b⁻¹ with h | h
      · simp only [b₁, max_eq_right h]; exact (filledEllipse_inv b).symm
      · simp [b₁, max_eq_left h]
    simp only [minkowskiFilled_def, h1, h2]
  rcases le_total b₁ a₁ with hba | hab
  · exact ⟨a₁, b₁, hb₁, hba, hreg1, hmink1, by linarith [hsum a, hsum b]⟩
  · exact ⟨b₁, a₁, ha₁, hab, hreg1.trans (boydRegion_swap a₁ b₁).symm,
      hmink1.trans (minkowskiFilled_swap a₁ b₁).symm, by linarith [hsum a, hsum b]⟩

/-- For all $a, b > 0$, the unbounded component of $\mathbb{C} \setminus \mathcal{R}_{a, b}$
equals $(D_a + D_b)^c$. -/
theorem unboundedComponent_neg_boydCore_eq_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    unboundedComponent (pairRadii a b) (-boydCore) = (minkowskiFilled a b)ᶜ := by
  obtain ⟨A, B, hB1, hBA, hreg, hmink, hsum⟩ := exists_ordered_ge_one ha hb
  have hAB := unboundedComponent_neg_boydCore_eq hB1 hBA
  rw [unboundedComponent_def, torusImage_neg_boydCore a b,
    torusRadius_neg_boydCore ha hb, hreg, hsum, hmink]
  rw [unboundedComponent_def, torusImage_neg_boydCore A B,
    torusRadius_neg_boydCore (by linarith) (by linarith)] at hAB
  exact hAB

/-- For all $a, b > 0$, $U_{a, b} \subseteq U_{1, 1}$. -/
theorem boyd_unboundedComponent_subset_unit {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    unboundedComponent (pairRadii a b) (-boydCore) ⊆
      unboundedComponent (pairRadii 1 1) (-boydCore) := by
  rw [unboundedComponent_neg_boydCore_eq_of_pos ha hb,
    unboundedComponent_neg_boydCore_eq_of_pos zero_lt_one zero_lt_one]
  refine Set.compl_subset_compl.mpr fun r ⟨z, hz, w, hw, hr⟩ ↦ ⟨z, ?_, w, ?_, hr⟩
  · change focusSum z ≤ 2 * (a + a⁻¹); change focusSum z ≤ 2 * (1 + 1⁻¹) at hz
    linarith [two_le_add_inv ha]
  · change focusSum w ≤ 2 * (b + b⁻¹); change focusSum w ≤ 2 * (1 + 1⁻¹) at hw
    linarith [two_le_add_inv hb]

/-- For $a > b \ge 1$, the bounded component $V_{a, b}$ containing $0$ coincides with
$W_{a, b}^{\circ}$. -/
theorem boydBoundedComponent_eq_boydInnerOpen {a b : ℝ} (hb : 1 ≤ b) (hba : b < a) :
    boydBoundedComponent a b = boydInnerOpen a b := by
  have hb0 : 0 < b := by linarith
  have h0_mem : (0 : ℂ) ∈ boydInnerOpen a b := (zero_mem_boydInnerOpen_iff hb hba.le).mp hba
  have hsub : boydInnerOpen a b ⊆ (boydRegion a b)ᶜ := by
    rw [compl_boydRegion_eq_union hb hba.le]; exact Set.subset_union_left
  rw [boydBoundedComponent_def]
  refine Set.Subset.antisymm ?_ ?_
  · refine preconnected_subset_of_disjoint_open_union isPreconnected_connectedComponentIn
      (isOpen_boydInnerOpen hb0) (isOpen_compl_minkowskiFilled a b)
      (disjoint_boydInnerOpen_compl_minkowskiFilled hb0) ?_
      (mem_connectedComponentIn (hsub h0_mem)) h0_mem
    rw [← compl_boydRegion_eq_union hb hba.le]
    exact connectedComponentIn_subset _ _
  · exact (convex_boydInnerOpen a b).isPreconnected.subset_connectedComponentIn h0_mem hsub

/-- Focus-sum claim: for $a > b \ge 1$ and $P \in \mathbb{C}$ with $\mathrm{Im}(P) > a - a^{-1}$,
if there exists $P' \in \mathcal{R}_{a, b}$ vertically above $P$, then some shifted ellipse
$E_{b, z'}$ ($z' \in e_a$) strictly encloses $P$. -/
theorem boyd_claim_quadrant {a b : ℝ} (hb : 1 ≤ b) (hba : b < a) (P : ℂ)
    (hPim : a - a⁻¹ < P.im)
    (hP' : ∃ P' ∈ boydRegion a b, P'.re = P.re ∧ P.im < P'.im) :
    ∃ z' ∈ joukowskiEllipse a, ‖P - (z' - 2)‖ + ‖P - (z' + 2)‖ < 2 * (b + b⁻¹) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  obtain ⟨P', hP'_mem, hre, him⟩ := hP'
  rw [boydRegion_eq_iUnion_shiftedEllipse ha0 hb0, Set.mem_iUnion₂] at hP'_mem
  obtain ⟨z', hz', hP'_ell⟩ := hP'_mem
  rw [shiftedEllipse_def, Set.mem_ofPred_eq] at hP'_ell
  have hz'_im_le : z'.im ≤ a - a⁻¹ := by
    have habs := abs_im_le_of_mem_filledEllipse ha0 (le_of_eq hz')
    have hnn : |a - a⁻¹| = a - a⁻¹ :=
      abs_of_nonneg (by linarith [inv_le_one_of_one_le₀ (show 1 ≤ a by linarith)])
    linarith [le_abs_self z'.im]
  have hlt1 : ‖P - (z' - 2)‖ < ‖P' - (z' - 2)‖ := by
    have hsq : ‖P - (z' - 2)‖ ^ 2 < ‖P' - (z' - 2)‖ ^ 2 := by
      rw [norm_sq_eq_re_im, norm_sq_eq_re_im]
      simp only [Complex.sub_re, Complex.re_ofNat, Complex.sub_im, Complex.im_ofNat, sub_zero, hre]
      nlinarith
    nlinarith [norm_nonneg (P - (z' - 2)), norm_nonneg (P' - (z' - 2))]
  have hlt2 : ‖P - (z' + 2)‖ < ‖P' - (z' + 2)‖ := by
    have hsq : ‖P - (z' + 2)‖ ^ 2 < ‖P' - (z' + 2)‖ ^ 2 := by
      rw [norm_sq_eq_re_im, norm_sq_eq_re_im]
      simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.sub_im, Complex.add_im,
        Complex.im_ofNat, add_zero, hre]
      nlinarith
    nlinarith [norm_nonneg (P - (z' + 2)), norm_nonneg (P' - (z' + 2))]
  exact ⟨z', hz', by linarith⟩

private lemma prop_prop0Rh_ordered {a b : ℝ} (hb : 1 ≤ b) (hba : b ≤ a) :
    ∀ x ∈ (boydRegion a b)ᶜ,
      Bornology.IsBounded (connectedComponentIn (boydRegion a b)ᶜ x) →
        (0 : ℂ) ∈ connectedComponentIn (boydRegion a b)ᶜ x := by
  intro x hx hbdd
  rw [compl_boydRegion_eq_union hb hba] at hx
  rcases hx with hx_in | hx_out
  · have h0_in : (0 : ℂ) ∈ boydInnerOpen a b :=
      (zero_mem_boydInnerOpen_iff hb hba).mp ((boydInnerOpen_nonempty_iff hb hba).mp ⟨x, hx_in⟩)
    have hsub : boydInnerOpen a b ⊆ (boydRegion a b)ᶜ := by
      rw [compl_boydRegion_eq_union hb hba]; exact Set.subset_union_left
    exact (convex_boydInnerOpen a b).isPreconnected.subset_connectedComponentIn hx_in hsub h0_in
  · exfalso
    have hsub : (minkowskiFilled a b)ᶜ ⊆ (boydRegion a b)ᶜ := by
      rw [compl_boydRegion_eq_union hb hba]; exact Set.subset_union_right
    have hconn :=
      (isConnected_compl_minkowskiFilled (a := a) (b := b)
        (by linarith) (by linarith)).isPreconnected
    have hcompl_sub := hconn.subset_connectedComponentIn hx_out hsub
    exact not_isBounded_compl_minkowskiFilled a b (hbdd.subset hcompl_sub)

/-- For all $a, b > 0$, $\mathbb{C} \setminus \mathcal{R}_{a, b}$ has at most one bounded
connected component, and if a bounded connected component exists then it contains $0$. -/
theorem prop_prop0Rh {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∀ x ∈ (boydRegion a b)ᶜ,
      Bornology.IsBounded (connectedComponentIn (boydRegion a b)ᶜ x) →
        (0 : ℂ) ∈ connectedComponentIn (boydRegion a b)ᶜ x) ∧
    (∀ x y, x ∈ (boydRegion a b)ᶜ → y ∈ (boydRegion a b)ᶜ →
      Bornology.IsBounded (connectedComponentIn (boydRegion a b)ᶜ x) →
      Bornology.IsBounded (connectedComponentIn (boydRegion a b)ᶜ y) →
        connectedComponentIn (boydRegion a b)ᶜ x =
          connectedComponentIn (boydRegion a b)ᶜ y) := by
  obtain ⟨A, B, hB1, hBA, hreg, _, _⟩ := exists_ordered_ge_one ha hb
  have hzero : ∀ x ∈ (boydRegion a b)ᶜ,
      Bornology.IsBounded (connectedComponentIn (boydRegion a b)ᶜ x) →
        (0 : ℂ) ∈ connectedComponentIn (boydRegion a b)ᶜ x := by
    rw [hreg]; exact prop_prop0Rh_ordered hB1 hBA
  refine ⟨hzero, fun x y hx hy hbx hby ↦ ?_⟩
  exact (connectedComponentIn_eq (hzero x hx hbx)).trans
    (connectedComponentIn_eq (hzero y hy hby)).symm

/-- If $0 \in \mathcal{R}_{a, b}$, then no connected component of
$\mathbb{C} \setminus \mathcal{R}_{a, b}$ is bounded. -/
theorem boyd_no_boundedComponent_of_zero_mem {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h0 : (0 : ℂ) ∈ boydRegion a b) :
    ∀ x ∈ (boydRegion a b)ᶜ,
      ¬ Bornology.IsBounded (connectedComponentIn (boydRegion a b)ᶜ x) := fun x hx hbdd ↦
  connectedComponentIn_subset (boydRegion a b)ᶜ x ((prop_prop0Rh ha hb).1 x hx hbdd) h0

end Papers.arxiv_2308_04601
