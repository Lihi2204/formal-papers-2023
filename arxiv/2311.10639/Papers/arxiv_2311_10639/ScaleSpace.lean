module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Hauch, Claudia Redenbach,
   "Mathematical morphology on directional data", arXiv:2311.10639 (v1),
   https://arxiv.org/abs/2311.10639v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2311_10639.GreyScaleMorphology
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Morphological Scale-Space, Supremal Convolution, and Poweroids

This module formalizes Section 2.3 of Konstantin Hauch and Claudia Redenbach,
*Mathematical morphology on directional data*, `arXiv:2311.10639v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_10639.supConv`: supremal convolution `(f ⊕ g)(i) = sup_j (f(i - j) + g(j))`
  on an additive commutative group, with commutativity and agreement with symmetric `greyDilation`.
* `Papers.arxiv_2311_10639.convex_smul_add_smul_eq` and
  `Papers.arxiv_2311_10639.supConv_flatStructuringFun_smul`: Minkowski scaling semigroup law for
  convex sets and flat structuring functions.
* `Papers.arxiv_2311_10639.poweroidStructuringFun` and
  `Papers.arxiv_2311_10639.poweroidStructuringFunEReal`: Poweroid scaled structuring functions
  `b_t(i) = -t (‖i‖ / t)^a`.
* `Papers.arxiv_2311_10639.poweroidStructuringFun_zero_exp_origin_ne_zero`,
  `Papers.arxiv_2311_10639.eq_zero_of_convexOn_nonpos_zero`,
  `Papers.arxiv_2311_10639.not_concaveOn_poweroid_half`,
  `Papers.arxiv_2311_10639.not_convexOn_poweroid_half`, and
  `Papers.arxiv_2311_10639.supConv_poweroid_half_ne`: formal counterexamples for `a = 0` and
  `a = 1 / 2` in every positive spatial dimension `1 ≤ q` (including `q = 2, 3`).
* `Papers.arxiv_2311_10639.concaveOn_poweroidStructuringFun` and
  `Papers.arxiv_2311_10639.supConv_poweroidStructuringFunEReal`: repaired concavity and exact
  supremal-convolution semigroup theorem for `1 ≤ a` and `0 < t, s`.

## Source correspondence

* Section 2.3 (morphological scale-space and Poweroid structuring functions): `supConv`,
  `convex_smul_add_smul_eq`, `supConv_flatStructuringFun_smul`, `poweroidStructuringFun`,
  `concaveOn_poweroidStructuringFun`, `supConv_poweroidStructuringFunEReal`.

## Formalization Notes

* In Section 2.3, the Poweroid structuring function `b_t(i) = -t (‖i‖ / t)^a` is stated for
  `a ≥ 0, t > 0` and described as convex with `b_t(0) = 0` and satisfying the supremal-convolution
  semigroup law `b_t ⊕ b_s = b_{t+s}`. At `a = 0`, `b_t(0) = -t ≠ 0`
  (`poweroidStructuringFun_zero_exp_origin_ne_zero`). At `a = 1 / 2` on `ℝ^q` (`1 ≤ q`, including
  the image dimensions `q = 2, 3`) with `t = s = 1`, `b_t` is neither concave nor convex
  (`not_concaveOn_poweroid_half`, `not_convexOn_poweroid_half`) and violates the
  supremal-convolution semigroup law (`supConv_poweroid_half_ne`). Moreover, any non-positive
  function on `ℝ^q` vanishing at `0` that is convex in the epigraph sense is identically zero
  (`eq_zero_of_convexOn_nonpos_zero`), reflecting Jackway's hypograph-convexity convention
  (`ConcaveOn`). For `1 ≤ a` and `0 < t, s`, `poweroidStructuringFun` is concave
  (`concaveOn_poweroidStructuringFun`) and satisfies the exact supremal-convolution semigroup law
  (`supConv_poweroidStructuringFunEReal`).
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2311_10639

/-! ### Supremal Convolution & Convex Flat Scale-Space -/

/-- Supremal convolution `(f ⊕ g)(i) = sup_j (f(i - j) + g(j))` of two `EReal`-valued structuring
functions on an additive commutative group. -/
noncomputable def supConv {α : Type*} [AddCommGroup α] (f g : α → EReal) (i : α) : EReal :=
  ⨆ j : α, (f (i - j) + g j)

/-- Unfolding lemma for `supConv`. -/
theorem supConv_def {α : Type*} [AddCommGroup α] (f g : α → EReal) (i : α) :
    supConv f g i = ⨆ j : α, (f (i - j) + g j) := by rfl

/-- Commutativity of supremal convolution. -/
theorem supConv_comm {α : Type*} [AddCommGroup α] (f g : α → EReal) :
    supConv f g = supConv g f := by
  ext i; simp only [supConv_def]
  refine Equiv.iSup_congr (Equiv.subLeft i) fun j ↦ ?_
  simp only [Equiv.subLeft_apply, sub_sub_cancel, add_comm]

/-- When `f` is symmetric, supremal convolution `supConv f g` coincides with `greyDilation f g`. -/
theorem supConv_eq_greyDilation {α : Type*} [AddCommGroup α] {f : α → EReal}
    (hf : IsSymmetricFun f) (g : α → EReal) :
    supConv f g = greyDilation f g := by
  ext i; simp only [supConv_def, greyDilation_apply]
  refine iSup_congr fun j ↦ ?_
  have hidx : i - j = -(j - i) := by abel
  rw [hidx, isSymmetricFun_iff.mp hf (j - i), add_comm]

/-- Minkowski scaling semigroup law for convex subsets of `ℝ^q`: `t • B + s • B = (t + s) • B`
for all `0 ≤ t` and `0 ≤ s`. -/
theorem convex_smul_add_smul_eq {q : ℕ} {B : Set (EuclideanSpace ℝ (Fin q))}
    (hB : Convex ℝ B) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    t • B + s • B = (t + s) • B := (hB.add_smul ht hs).symm

/-- Supremal convolution of flat structuring functions is the flat structuring function of the
Minkowski sum. -/
theorem supConv_flatStructuringFun {α : Type*} [AddCommGroup α] (A B : Set α) :
    supConv (flatStructuringFun A) (flatStructuringFun B) = flatStructuringFun (A + B) := by
  ext i; rw [supConv_def]
  by_cases hi : i ∈ A + B
  · rw [flatStructuringFun_of_mem hi]
    rcases Set.mem_add.mp hi with ⟨a, ha, b, hb, hab⟩
    refine le_antisymm (iSup_le fun j ↦ ?_) ?_
    · by_cases hjA : i - j ∈ A <;> by_cases hjB : j ∈ B <;> simp [hjA, hjB]
    · have hij : i - b = a := by rw [← hab, add_sub_cancel_right]
      have hterm : (0 : EReal) ≤ flatStructuringFun A (i - b) + flatStructuringFun B b := by
        rw [hij, flatStructuringFun_of_mem ha, flatStructuringFun_of_mem hb, add_zero]
      exact hterm.trans (le_iSup (fun j ↦ flatStructuringFun A (i - j) + flatStructuringFun B j) b)
  · rw [flatStructuringFun_of_notMem hi]
    refine le_antisymm (iSup_le fun j ↦ ?_) bot_le
    by_cases hjA : i - j ∈ A
    · have hjB : j ∉ B := fun hb ↦ hi (Set.mem_add.mpr ⟨i - j, hjA, j, hb, sub_add_cancel i j⟩)
      simp [hjA, hjB]
    · simp [hjA]

/-- Scale-space semigroup law for flat structuring functions of scaled convex sets:
`supConv (flatStructuringFun (t • B)) (flatStructuringFun (s • B)) =
flatStructuringFun ((t + s) • B)` for `0 ≤ t, s`. -/
theorem supConv_flatStructuringFun_smul {q : ℕ} {B : Set (EuclideanSpace ℝ (Fin q))}
    (hB : Convex ℝ B) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    supConv (flatStructuringFun (t • B)) (flatStructuringFun (s • B)) =
      flatStructuringFun ((t + s) • B) := by
  rw [supConv_flatStructuringFun, convex_smul_add_smul_eq hB ht hs]

/-! ### Poweroid Structuring Functions -/

/-- Poweroid scaled structuring function `b_t(i) = -t * (‖i‖ / t)^a` on `ℝ^q`. -/
noncomputable def poweroidStructuringFun (q : ℕ) (a t : ℝ)
    (i : EuclideanSpace ℝ (Fin q)) : ℝ := -t * (‖i‖ / t) ^ a

/-- Unfolding lemma for `poweroidStructuringFun`. -/
theorem poweroidStructuringFun_def (q : ℕ) (a t : ℝ) (i : EuclideanSpace ℝ (Fin q)) :
    poweroidStructuringFun q a t i = -t * (‖i‖ / t) ^ a := by rfl

/-- `EReal`-valued Poweroid structuring function `(poweroidStructuringFun q a t i : EReal)`. -/
noncomputable def poweroidStructuringFunEReal (q : ℕ) (a t : ℝ)
    (i : EuclideanSpace ℝ (Fin q)) : EReal := (poweroidStructuringFun q a t i : EReal)

/-- Unfolding lemma for `poweroidStructuringFunEReal`. -/
theorem poweroidStructuringFunEReal_def (q : ℕ) (a t : ℝ) (i : EuclideanSpace ℝ (Fin q)) :
    poweroidStructuringFunEReal q a t i = (poweroidStructuringFun q a t i : EReal) := by rfl

/-- `poweroidStructuringFun` is symmetric for every dimension `q`, exponent `a`, and scale `t`. -/
theorem isSymmetricFun_poweroidStructuringFun (q : ℕ) (a t : ℝ) :
    IsSymmetricFun (poweroidStructuringFun q a t) := by
  rw [isSymmetricFun_iff]; intro i; simp [poweroidStructuringFun]

/-- `poweroidStructuringFunEReal` is symmetric. -/
theorem isSymmetricFun_poweroidStructuringFunEReal (q : ℕ) (a t : ℝ) :
    IsSymmetricFun (poweroidStructuringFunEReal q a t) := by
  rw [isSymmetricFun_iff]; intro i; simp [poweroidStructuringFunEReal, poweroidStructuringFun]

/-- Continuity of `poweroidStructuringFun q a t` on `ℝ^q` when `0 ≤ a`. -/
theorem continuous_poweroidStructuringFun (q : ℕ) {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    Continuous (poweroidStructuringFun q a t) :=
  continuous_const.mul ((continuous_norm.div_const t).rpow_const fun _ ↦ Or.inr ha)

/-- Non-positivity of `poweroidStructuringFun q a t` for `0 < t`. -/
theorem poweroidStructuringFun_nonpos (q : ℕ) (a : ℝ) {t : ℝ} (ht : 0 < t)
    (i : EuclideanSpace ℝ (Fin q)) : poweroidStructuringFun q a t i ≤ 0 := by
  rw [poweroidStructuringFun]
  have hrpow : 0 ≤ (‖i‖ / t) ^ a := Real.rpow_nonneg (div_nonneg (norm_nonneg i) ht.le) a
  nlinarith

/-- Radial monotonic decrease of `poweroidStructuringFun q a t` for `0 ≤ a` and `0 < t`. -/
theorem poweroidStructuringFun_le_of_norm_lt (q : ℕ) {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t)
    {i j : EuclideanSpace ℝ (Fin q)} (hij : ‖i‖ < ‖j‖) :
    poweroidStructuringFun q a t j ≤ poweroidStructuringFun q a t i := by
  rw [poweroidStructuringFun, poweroidStructuringFun]
  have hrpow : (‖i‖ / t) ^ a ≤ (‖j‖ / t) ^ a :=
    Real.rpow_le_rpow (div_nonneg (norm_nonneg i) ht.le) (div_lt_div_of_pos_right hij ht).le ha
  nlinarith

/-- At the origin `0`, `poweroidStructuringFun q a t 0 = 0` whenever `0 < a`. -/
theorem poweroidStructuringFun_origin (q : ℕ) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    poweroidStructuringFun q a t 0 = 0 := by
  rw [poweroidStructuringFun, norm_zero, zero_div, Real.zero_rpow ha.ne', mul_zero]

/-! ### Source Erratum 1 Disproofs (`a = 0` and `a = 1 / 2`) -/

/-- Boundary counterexample at `a = 0`: for `0 < t`, `poweroidStructuringFun q 0 t` is identically
`-t`, so `poweroidStructuringFun q 0 t 0 = -t ≠ 0`. -/
theorem poweroidStructuringFun_zero_exp_origin_ne_zero (q : ℕ) {t : ℝ} (ht : 0 < t) :
    poweroidStructuringFun q 0 t = (fun _ ↦ -t) ∧
      poweroidStructuringFun q 0 t 0 = -t ∧
      poweroidStructuringFun q 0 t 0 ≠ 0 := by
  have hfun : poweroidStructuringFun q 0 t = fun _ ↦ -t := by ext i; simp [poweroidStructuringFun]
  exact ⟨hfun, by rw [hfun], by rw [hfun]; linarith⟩

/-- Any non-positive function `f : ℝ^q → ℝ` vanishing at `0` that is convex in the epigraph sense
(`ConvexOn ℝ Set.univ f`) is identically zero; non-trivial Poweroid structuring functions with
`f ≤ 0` and `f 0 = 0` are instead hypograph-convex (`ConcaveOn`). -/
theorem eq_zero_of_convexOn_nonpos_zero {q : ℕ} {f : EuclideanSpace ℝ (Fin q) → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hnonpos : ∀ x, f x ≤ 0) (h0 : f 0 = 0) :
    f = 0 := by
  ext x; change f x = 0; apply le_antisymm (hnonpos x)
  have hmid : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x)) = 0 := by rw [smul_neg, add_neg_cancel]
  have hineq := hconv.2 (Set.mem_univ x) (Set.mem_univ (-x))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid, h0] at hineq; have hnx : f (-x) ≤ 0 := hnonpos (-x)
  simp only [smul_eq_mul] at hineq; linarith

/-- Sublinear counterexample (`a = 1 / 2`, `1 ≤ q`, `t = 1`): `poweroidStructuringFun q (1 / 2) 1`
is not concave on `ℝ^q` for any `1 ≤ q` (including `q = 2, 3`). -/
theorem not_concaveOn_poweroid_half {q : ℕ} (hq : 1 ≤ q) :
    ¬ ConcaveOn ℝ Set.univ (poweroidStructuringFun q (1 / 2) 1) := by
  intro hconc
  let idx : Fin q := ⟨0, hq⟩
  let e : EuclideanSpace ℝ (Fin q) := EuclideanSpace.single idx 4
  have he : ‖e‖ = 4 := by rw [PiLp.norm_single]; norm_num
  have hhalf : ‖(1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin q)) + (1 / 2 : ℝ) • e‖ = 2 := by
    rw [smul_zero, zero_add, norm_smul, he]; norm_num
  have hineq := hconc.2 (Set.mem_univ (0 : EuclideanSpace ℝ (Fin q))) (Set.mem_univ e)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [poweroidStructuringFun, norm_zero, div_one, hhalf, he, smul_eq_mul] at hineq
  have h0 : (0 : ℝ) ^ (1 / 2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
  have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.sqrt_eq_rpow]
    exact (by norm_num : (4 : ℝ) = 2 ^ 2) ▸ Real.sqrt_sq (by norm_num)
  have h2_gt : (1 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [h0, h4] at hineq; linarith

/-- Sublinear counterexample (`a = 1 / 2`, `1 ≤ q`, `t = 1`): `poweroidStructuringFun q (1 / 2) 1`
is not convex on `ℝ^q` for any `1 ≤ q` (including `q = 2, 3`). -/
theorem not_convexOn_poweroid_half {q : ℕ} (hq : 1 ≤ q) :
    ¬ ConvexOn ℝ Set.univ (poweroidStructuringFun q (1 / 2) 1) := by
  intro hconv
  have hzero := eq_zero_of_convexOn_nonpos_zero hconv
    (poweroidStructuringFun_nonpos q (1 / 2) zero_lt_one)
    (poweroidStructuringFun_origin q (by norm_num) 1)
  let idx : Fin q := ⟨0, hq⟩
  let e : EuclideanSpace ℝ (Fin q) := EuclideanSpace.single idx 1
  have he : ‖e‖ = 1 := by rw [PiLp.norm_single]; norm_num
  have hval : poweroidStructuringFun q (1 / 2) 1 e = -1 := by simp [poweroidStructuringFun, he]
  have hval0 : poweroidStructuringFun q (1 / 2) 1 e = 0 := congrFun hzero e
  linarith

/-- Sublinear semigroup counterexample (`a = 1 / 2`, `1 ≤ q`, `t = s = 1`): supremal convolution
`b_1 ⊕ b_1` does NOT equal `b_2` at `e₀ = EuclideanSpace.single ⟨0, hq⟩ 1` on `ℝ^q` (including
`q = 2, 3`). -/
theorem supConv_poweroid_half_ne {q : ℕ} (hq : 1 ≤ q) :
    supConv (poweroidStructuringFunEReal q (1 / 2) 1)
      (poweroidStructuringFunEReal q (1 / 2) 1) (EuclideanSpace.single ⟨0, hq⟩ 1) ≠
      poweroidStructuringFunEReal q (1 / 2) 2 (EuclideanSpace.single ⟨0, hq⟩ 1) := by
  let idx : Fin q := ⟨0, hq⟩
  let e : EuclideanSpace ℝ (Fin q) := EuclideanSpace.single idx 1
  have he : ‖e‖ = 1 := by rw [PiLp.norm_single]; norm_num
  have hlhs_ge : ((-1 : ℝ) : EReal) ≤
      supConv (poweroidStructuringFunEReal q (1 / 2) 1)
        (poweroidStructuringFunEReal q (1 / 2) 1) e := by
    have hterm : poweroidStructuringFunEReal q (1 / 2) 1 (e - 0) +
        poweroidStructuringFunEReal q (1 / 2) 1 0 = ((-1 : ℝ) : EReal) := by
      rw [sub_zero, poweroidStructuringFunEReal, poweroidStructuringFunEReal,
        poweroidStructuringFun_origin q (by norm_num) 1, ← EReal.coe_add]
      congr 1; simp [poweroidStructuringFun, he]
    exact hterm.symm.trans_le (le_iSup (fun j ↦
      poweroidStructuringFunEReal q (1 / 2) 1 (e - j) +
        poweroidStructuringFunEReal q (1 / 2) 1 j) 0)
  have hrhs_lt : poweroidStructuringFunEReal q (1 / 2) 2 e < ((-1 : ℝ) : EReal) := by
    rw [poweroidStructuringFunEReal, EReal.coe_lt_coe_iff, poweroidStructuringFun, he,
      ← Real.sqrt_eq_rpow]
    have hsqrt_pos : 1 / 2 < Real.sqrt (1 / 2) := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  exact fun heq ↦ (hrhs_lt.trans_le hlhs_ge).ne' heq

/-! ### Repaired Poweroid Concavity & Semigroup Theorem (`1 ≤ a`, `0 < t`, `0 < s`) -/

/-- For `1 ≤ a` and `0 < t`, `-poweroidStructuringFun q a t` is convex on `ℝ^q`. -/
theorem convexOn_neg_poweroidStructuringFun (q : ℕ) {a t : ℝ} (ha : 1 ≤ a) (ht : 0 < t) :
    ConvexOn ℝ Set.univ (fun i ↦ -poweroidStructuringFun q a t i) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [poweroidStructuringFun, neg_mul, neg_neg, smul_eq_mul]
  have htri : ‖u • x + v • y‖ / t ≤ u * (‖x‖ / t) + v * (‖y‖ / t) := by
    have hn : ‖u • x + v • y‖ ≤ u * ‖x‖ + v * ‖y‖ := by
      calc ‖u • x + v • y‖ ≤ ‖u • x‖ + ‖v • y‖ := norm_add_le _ _
        _ = |u| * ‖x‖ + |v| * ‖y‖ := by simp [norm_smul]
        _ = u * ‖x‖ + v * ‖y‖ := by rw [abs_of_nonneg hu, abs_of_nonneg hv]
    exact (div_le_div_of_nonneg_right hn ht.le).trans_eq (by ring)
  have hmono : (‖u • x + v • y‖ / t) ^ a ≤ (u * (‖x‖ / t) + v * (‖y‖ / t)) ^ a :=
    Real.rpow_le_rpow (div_nonneg (norm_nonneg _) ht.le) htri (zero_le_one.trans ha)
  have hconv := (convexOn_rpow ha).2 (Set.mem_Ici.mpr (div_nonneg (norm_nonneg x) ht.le))
    (Set.mem_Ici.mpr (div_nonneg (norm_nonneg y) ht.le)) hu hv huv
  simp only [smul_eq_mul] at hconv
  have hmul := mul_le_mul_of_nonneg_left (hmono.trans hconv) ht.le
  linarith

/-- Repaired Poweroid concavity: for `1 ≤ a` and `0 < t`, `poweroidStructuringFun q a t` is
concave (hypograph-convex) on `ℝ^q`. -/
theorem concaveOn_poweroidStructuringFun (q : ℕ) {a t : ℝ} (ha : 1 ≤ a) (ht : 0 < t) :
    ConcaveOn ℝ Set.univ (poweroidStructuringFun q a t) := by
  rw [← neg_convexOn_iff]; exact convexOn_neg_poweroidStructuringFun q ha ht

/-- Repaired Poweroid supremal-convolution semigroup theorem: for `1 ≤ a`, `0 < t`, and `0 < s`,
`supConv (poweroidStructuringFunEReal q a t) (poweroidStructuringFunEReal q a s) =
poweroidStructuringFunEReal q a (t + s)`. -/
theorem supConv_poweroidStructuringFunEReal (q : ℕ) {a t s : ℝ} (ha : 1 ≤ a)
    (ht : 0 < t) (hs : 0 < s) :
    supConv (poweroidStructuringFunEReal q a t) (poweroidStructuringFunEReal q a s) =
      poweroidStructuringFunEReal q a (t + s) := by
  have hts : 0 < t + s := add_pos ht hs
  have ha0 : 0 ≤ a := zero_le_one.trans ha
  ext i; rw [supConv_def]
  apply le_antisymm
  · refine iSup_le fun j ↦ ?_
    rw [poweroidStructuringFunEReal, poweroidStructuringFunEReal, poweroidStructuringFunEReal,
      ← EReal.coe_add, EReal.coe_le_coe_iff,
      poweroidStructuringFun, poweroidStructuringFun, poweroidStructuringFun]
    have htri : ‖i‖ / (t + s) ≤
        (t / (t + s)) * (‖i - j‖ / t) + (s / (t + s)) * (‖j‖ / s) := by
      have hn : ‖i‖ ≤ ‖i - j‖ + ‖j‖ := by simpa [sub_add_cancel] using norm_add_le (i - j) j
      exact (div_le_div_of_nonneg_right hn hts.le).trans_eq
        (by field_simp [ht.ne', hs.ne', hts.ne'])
    have hmono : (‖i‖ / (t + s)) ^ a ≤
        ((t / (t + s)) * (‖i - j‖ / t) + (s / (t + s)) * (‖j‖ / s)) ^ a :=
      Real.rpow_le_rpow (div_nonneg (norm_nonneg i) hts.le) htri ha0
    have hw_sum : t / (t + s) + s / (t + s) = 1 := by rw [← add_div, div_self hts.ne']
    have hconv := (convexOn_rpow ha).2
      (Set.mem_Ici.mpr (div_nonneg (norm_nonneg (i - j)) ht.le))
      (Set.mem_Ici.mpr (div_nonneg (norm_nonneg j) hs.le))
      (div_nonneg ht.le hts.le) (div_nonneg hs.le hts.le) hw_sum
    simp only [smul_eq_mul] at hconv
    have hcomb := mul_le_mul_of_nonneg_left (hmono.trans hconv) hts.le
    have hrhs : (t + s) *
        ((t / (t + s)) * (‖i - j‖ / t) ^ a + (s / (t + s)) * (‖j‖ / s) ^ a) =
        t * (‖i - j‖ / t) ^ a + s * (‖j‖ / s) ^ a := by field_simp [hts.ne']
    rw [hrhs] at hcomb; linarith
  · let jStar : EuclideanSpace ℝ (Fin q) := (s / (t + s)) • i
    have hj_sub : i - jStar = (t / (t + s)) • i := by
      calc i - jStar = (1 : ℝ) • i - (s / (t + s)) • i := by rw [one_smul]
        _ = (1 - s / (t + s)) • i := (sub_smul 1 (s / (t + s)) i).symm
        _ = (t / (t + s)) • i := by congr 1; field_simp [hts.ne']; ring
    have hnorm_j : ‖jStar‖ / s = ‖i‖ / (t + s) := by
      dsimp only [jStar]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hs.le hts.le)]
      field_simp [hs.ne', hts.ne']
    have hnorm_sub : ‖i - jStar‖ / t = ‖i‖ / (t + s) := by
      rw [hj_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ht.le hts.le)]
      field_simp [ht.ne', hts.ne']
    have hval : poweroidStructuringFunEReal q a (t + s) i =
        poweroidStructuringFunEReal q a t (i - jStar) +
          poweroidStructuringFunEReal q a s jStar := by
      rw [poweroidStructuringFunEReal, poweroidStructuringFunEReal, poweroidStructuringFunEReal,
        ← EReal.coe_add]
      congr 1
      rw [poweroidStructuringFun, poweroidStructuringFun, poweroidStructuringFun,
        hnorm_sub, hnorm_j]; ring
    exact hval.trans_le (le_iSup (fun j ↦
      poweroidStructuringFunEReal q a t (i - j) + poweroidStructuringFunEReal q a s j) jStar)

end Papers.arxiv_2311_10639
