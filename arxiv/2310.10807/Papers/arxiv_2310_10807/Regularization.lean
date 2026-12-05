module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antônio H. Ribeiro, Dave Zachariah, Francis
   Bach, Thomas B. Schön, "Regularization properties of adversarially-trained linear
   regression", arXiv:2310.10807 (v1), https://arxiv.org/abs/2310.10807. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Sign
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2310_10807.Defs
public import Papers.arxiv_2310_10807.GeneralLoss

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.StrongLaw
import Mathlib.Topology.Constructions

/-!
# Regularization Properties and Parameter-Shrinking Equivalents

Formalization of Section 4 (`sec:regularization`) and Appendix B (`sec:properties-advattack`) of
`arXiv:2310.10807v1` (Ribeiro–Zachariah–Bach–Schön), proved under standard Lean axioms:
`thm:zero-solution` (`main.tex:298-301, 785-799`), `thm:proxy-paramshriking` and repaired
`thm:proxy-paramshriking3` (`main.tex:320-324, 805-836`), `eq:lagrangian_form` Lasso/ridge/ball
equivalents (`main.tex:327-337`), symmetric zero-mean covariates asymptotic (`main.tex:339-341,
846-848`), `n = 1` abrupt transition (`sec:transition`, `main.tex:374-379`), and a `Fin 3` witness.
-/

public section
noncomputable section
namespace Papers.arxiv_2310_10807
open Matrix MeasureTheory Set

/-! ### Private helper lemmas -/

private lemma sum_mul_dotProduct {m p : Type*} [Fintype m] [Fintype p]
    (X : Matrix m p ℝ) (y : m → ℝ) (v : p → ℝ) :
    ∑ i : m, y i * (X i ⬝ᵥ v) = (Xᵀ *ᵥ y) ⬝ᵥ v := by
  change y ⬝ᵥ (X *ᵥ v) = (Xᵀ *ᵥ y) ⬝ᵥ v; rw [dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma sum_sign_mul {m : Type*} [Fintype m] (r : m → ℝ) :
    ∑ i : m, Real.sign (r i) * r i = Seminorm.l1Coord m r := by
  rw [Seminorm.l1Coord_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain hn | hz | hp := lt_trichotomy (r i) 0
  · rw [Real.sign_of_neg hn, abs_of_neg hn, neg_one_mul]
  · rw [hz, Real.sign_zero, mul_zero, abs_zero]
  · rw [Real.sign_of_pos hp, abs_of_pos hp, one_mul]

private lemma sum_sq_sub_dotProduct {m p : Type*} [Fintype m] [Fintype p]
    (X : Matrix m p ℝ) (y : m → ℝ) (β : p → ℝ) : ∑ i : m, |y i - X i ⬝ᵥ β| ^ 2 =
      ∑ i : m, |y i| ^ 2 - 2 * ((Xᵀ *ᵥ y) ⬝ᵥ β) + ∑ i : m, (X i ⬝ᵥ β) ^ 2 := by
  have hterm : ∑ i : m, |y i - X i ⬝ᵥ β| ^ 2 =
      ∑ i : m, (|y i| ^ 2 - 2 * (y i * (X i ⬝ᵥ β)) + (X i ⬝ᵥ β) ^ 2) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [sq_abs, sq_abs, sub_sq]; ring
  rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_mul_dotProduct]

private lemma convexOn_sq_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (hf0 : ∀ x, 0 ≤ f x) :
    ConvexOn ℝ Set.univ (fun x ↦ f x ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsq := pow_le_pow_left₀ (hf0 _)
    (by simpa only [smul_eq_mul] using hf.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab) 2
  have hid : a * f x ^ 2 + b * f y ^ 2 - (a * f x + b * f y) ^ 2 =
      a * b * (f x - f y) ^ 2 := by rw [← one_mul (a * f x ^ 2 + b * f y ^ 2), ← hab]; ring
  simp only [smul_eq_mul]; nlinarith [mul_nonneg ha hb, sq_nonneg (f x - f y)]

private lemma mse_eq_advRisk_zero {m p : Type*} [Fintype m] [Fintype p]
    (X : Matrix m p ℝ) (y : m → ℝ) (ν : Seminorm ℝ (p → ℝ)) (hν : ν.IsDefinite) (β : p → ℝ) :
    (Fintype.card m : ℝ)⁻¹ * ∑ i : m, |y i - X i ⬝ᵥ β| ^ 2 = advRisk X y 0 ν β := by
  rw [advtraining_closeform X y le_rfl ν hν β]; simp only [zero_mul, add_zero]

private lemma add_nonneg_of_small_mul {a b tb : ℝ} (hb : 0 ≤ b) (htb : 0 < tb)
    (h : ∀ t : ℝ, 0 < t → t ≤ tb → 0 ≤ a + t * b) : 0 ≤ a := by
  by_contra! ha
  have hbad := h (min tb (-a / (2 * (b + 1))))
    (lt_min htb (div_pos (neg_pos.mpr ha) (by positivity))) (min_le_left _ _)
  have hmul : min tb (-a / (2 * (b + 1))) * b ≤ -a / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hb).trans <| by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [neg_pos.mpr ha]
  linarith

private lemma abs_sub_add_sq_le {y r s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hsmall : y ≠ 0 → t * |r| ≤ |y|) :
    (|y - t * r| + t * s) ^ 2 - |y| ^ 2 ≤
      2 * t * (s * |y| - y * r) + t ^ 2 * (|r| + s) ^ 2 := by
  have htr_abs : |t * r| = t * |r| := by rw [abs_mul, abs_of_nonneg ht]
  obtain hy | rfl | hy := lt_trichotomy y 0
  · have htr : t * |r| ≤ -y := by simpa [abs_of_neg hy] using hsmall hy.ne
    have h1 : y - t * r ≤ 0 := by linarith [neg_le_abs (t * r)]
    have hsq : (s + r) ^ 2 ≤ (|r| + s) ^ 2 := by
      rw [add_sq, add_sq, sq_abs]; nlinarith [mul_le_mul_of_nonneg_left (le_abs_self r) hs]
    rw [abs_of_nonpos h1, abs_of_neg hy]; nlinarith [sq_nonneg t]
  · exact (by rw [zero_sub, abs_neg, htr_abs, abs_zero]; ring :
      (|0 - t * r| + t * s) ^ 2 - |0| ^ 2 = 2 * t * (s * |0| - 0 * r) + t ^ 2 * (|r| + s) ^ 2).le
  · have htr : t * |r| ≤ y := by simpa [abs_of_pos hy] using hsmall hy.ne'
    have h1 : 0 ≤ y - t * r := by linarith [le_abs_self (t * r)]
    have hsq : (s - r) ^ 2 ≤ (|r| + s) ^ 2 := by
      rw [sub_sq, add_sq, sq_abs]; nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs r) hs]
    rw [abs_of_nonneg h1, abs_of_pos hy]; nlinarith [sq_nonneg t]

/-! ### Section 1: Zero solution threshold (`thm:zero-solution`) -/

/-- **Zero solution threshold (`thm:zero-solution`)**: `0` minimizes `advRisk X y δ ν` iff
`ν (Xᵀ *ᵥ y) ≤ δ * Seminorm.l1Coord m y`. -/
theorem isMinOn_advRisk_zero_iff {m p : Type*} [Fintype m] [Nonempty m] [Fintype p]
    (X : Matrix m p ℝ) (y : m → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (ν : Seminorm ℝ (p → ℝ))
    (hν : ν.IsDefinite) :
    IsMinOn (advRisk X y δ ν) Set.univ 0 ↔ ν (Xᵀ *ᵥ y) ≤ δ * Seminorm.l1Coord m y := by
  classical
  rw [isMinOn_univ_iff]
  have hinv_pos : (0 : ℝ) < (Fintype.card m : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  constructor
  · intro hmin
    obtain ⟨v, hv_norm, hv_dot⟩ :=
      Seminorm.exists_dotProduct_eq_coordDual (Seminorm.isDefinite_coordDual hν) (Xᵀ *ᵥ y)
    rw [Seminorm.coordDual_coordDual ν hν] at hv_dot
    let d := Seminorm.coordDual ν hν v; let C := ∑ i : m, (|X i ⬝ᵥ v| + δ * d) ^ 2
    let tb := Finset.univ.inf' Finset.univ_nonempty fun i : m ↦
      if y i = 0 then 1 else |y i| / (|X i ⬝ᵥ v| + 1)
    have htb_pos : 0 < tb := (Finset.lt_inf'_iff _).mpr fun i _ ↦ by
      split_ifs with hyi; exacts [zero_lt_one, div_pos (abs_pos.mpr hyi) (by positivity)]
    have hineq : 0 ≤ 2 * (δ * d * Seminorm.l1Coord m y - (Xᵀ *ᵥ y) ⬝ᵥ v) := by
      refine add_nonneg_of_small_mul (show 0 ≤ C from Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        htb_pos fun t ht_pos htb ↦ ?_
      have htsmall : ∀ i : m, y i ≠ 0 → t * |X i ⬝ᵥ v| ≤ |y i| := fun i hyi ↦ by
        have h1 : t * (|X i ⬝ᵥ v| + 1) ≤ |y i| := (le_div_iff₀ (by positivity)).mp (htb.trans
          (by simpa [hyi] using Finset.inf'_le (fun j : m ↦
            if y j = 0 then 1 else |y j| / (|X j ⬝ᵥ v| + 1)) (Finset.mem_univ i)))
        exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht_pos.le).trans h1
      have h0 := hmin (t • v)
      rw [advtraining_closeform X y hδ ν hν 0, advtraining_closeform X y hδ ν hν (t • v)] at h0
      simp only [dotProduct_zero, sub_zero, map_zero, mul_zero, add_zero] at h0
      have hsum : 0 ≤ ∑ i : m, (2 * t * (δ * d * |y i| - y i * (X i ⬝ᵥ v)) +
          t ^ 2 * (|X i ⬝ᵥ v| + δ * d) ^ 2) := by
        have hsub := sub_nonneg.mpr ((mul_le_mul_iff_of_pos_left hinv_pos).mp h0)
        rw [← Finset.sum_sub_distrib] at hsub
        refine hsub.trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [dotProduct_smul, smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg ht_pos.le,
          mul_left_comm δ t]
        exact abs_sub_add_sq_le (mul_nonneg hδ (apply_nonneg _ _)) ht_pos.le (htsmall i)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Seminorm.l1Coord_apply, sum_mul_dotProduct] at hsum
      exact (mul_nonneg_iff_of_pos_left ht_pos).mp <| (show 2 * t * (δ * d * Seminorm.l1Coord m y -
        (Xᵀ *ᵥ y) ⬝ᵥ v) + t ^ 2 * C = t * (2 * (δ * d * Seminorm.l1Coord m y -
          (Xᵀ *ᵥ y) ⬝ᵥ v) + t * C) by ring) ▸ hsum
    exact (hv_dot.symm.trans_le (by linarith)).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv_norm hδ) (apply_nonneg _ _)).trans_eq (by rw [mul_one]))
  · intro hle β; rw [advtraining_closeform X y hδ ν hν 0, advtraining_closeform X y hδ ν hν β]
    simp only [dotProduct_zero, sub_zero, map_zero, mul_zero, add_zero]
    refine mul_le_mul_of_nonneg_left ?_ hinv_pos.le
    let a : m → ℝ := fun i ↦ |y i|
    let b : m → ℝ := fun i ↦ |y i - X i ⬝ᵥ β| + δ * Seminorm.coordDual ν hν β
    have hab_ge : ∑ i : m, |y i| ^ 2 ≤ ∑ i : m, a i * b i := by
      have hdot := (le_abs_self _).trans ((Seminorm.abs_dotProduct_le_mul_coordDual ν hν
        (Xᵀ *ᵥ y) β).trans (mul_le_mul_of_nonneg_right hle (apply_nonneg _ _)))
      have hsum1 : ∑ i : m, (|y i| ^ 2 - y i * (X i ⬝ᵥ β) +
          |y i| * (δ * Seminorm.coordDual ν hν β)) ≤ ∑ i : m, a i * b i :=
        Finset.sum_le_sum fun i _ ↦ by
          have h1 : y i * (y i - X i ⬝ᵥ β) ≤ |y i| * |y i - X i ⬝ᵥ β| :=
            abs_mul (y i) (y i - X i ⬝ᵥ β) ▸ le_abs_self _
          dsimp [a, b]; linarith [show y i * (y i - X i ⬝ᵥ β) = |y i| ^ 2 - y i * (X i ⬝ᵥ β) by
            rw [sq_abs]; ring]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_mul_dotProduct,
        ← Finset.sum_mul, ← Seminorm.l1Coord_apply] at hsum1; linarith
    have hsq_le : (∑ i : m, |y i| ^ 2) ^ 2 ≤ (∑ i : m, |y i| ^ 2) * (∑ i : m, b i ^ 2) := by
      simpa [a] using (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hab_ge 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b)
    rcases eq_or_lt_of_le (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (|y i|))
        with h0 | hpos
    · exact h0 ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    · exact le_of_mul_le_mul_left (by simpa only [sq] using hsq_le) hpos

/-- Quotient form of `thm:zero-solution` when `y ≠ 0`. -/
theorem isMinOn_advRisk_zero_iff_div {m p : Type*} [Fintype m] [Nonempty m] [Fintype p]
    (X : Matrix m p ℝ) {y : m → ℝ} (hy : y ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (ν : Seminorm ℝ (p → ℝ)) (hν : ν.IsDefinite) :
    IsMinOn (advRisk X y δ ν) Set.univ 0 ↔ ν (Xᵀ *ᵥ y) / Seminorm.l1Coord m y ≤ δ := by
  rw [isMinOn_advRisk_zero_iff X y hδ ν hν,
    div_le_iff₀ ((Seminorm.isDefinite_l1Coord m).pos_of_ne_zero hy)]

/-- Degenerate zero-response check for `thm:zero-solution`: `0` minimizes `advRisk X 0 δ ν`. -/
theorem isMinOn_advRisk_zero_of_eq_zero {m p : Type*} [Fintype m] [Fintype p]
    (X : Matrix m p ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (ν : Seminorm ℝ (p → ℝ)) (hν : ν.IsDefinite) :
    IsMinOn (advRisk X 0 δ ν) Set.univ 0 := by
  rw [isMinOn_univ_iff]; exact fun β ↦ (by rw [advtraining_closeform X 0 hδ ν hν 0]; simp :
    advRisk X 0 δ ν 0 = 0) ▸ advRisk_nonneg X 0 hδ ν hν β

/-! ### Section 2: Proxy parameter-shrinking reductions (`thm:proxy-paramshriking`) -/

/-- When `s i = Real.sign (y i - X i ⬝ᵥ βhat)` satisfies `Xᵀ *ᵥ s = 0`, `s ⬝ᵥ y` equals
`‖y - X *ᵥ βhat‖₁ ≥ 0`. -/
theorem dotProduct_sign_residual_eq_l1Coord {m p : Type*} [Fintype m] [Fintype p]
    (X : Matrix m p ℝ) (y : m → ℝ) (βhat : p → ℝ)
    (hortho : Xᵀ *ᵥ (fun i ↦ Real.sign (y i - X i ⬝ᵥ βhat)) = 0) :
    (fun i ↦ Real.sign (y i - X i ⬝ᵥ βhat)) ⬝ᵥ y = Seminorm.l1Coord m (y - X *ᵥ βhat) ∧
    0 ≤ (fun i ↦ Real.sign (y i - X i ⬝ᵥ βhat)) ⬝ᵥ y := by
  let s : m → ℝ := fun i ↦ Real.sign (y i - X i ⬝ᵥ βhat)
  have hxs : s ⬝ᵥ (X *ᵥ βhat) = 0 := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hortho, zero_dotProduct]
  have heq : s ⬝ᵥ y = Seminorm.l1Coord m (y - X *ᵥ βhat) := by
    rw [← sub_zero (s ⬝ᵥ y), ← hxs, ← dotProduct_sub]; exact sum_sign_mul _
  exact ⟨heq, heq ▸ apply_nonneg (Seminorm.l1Coord m) _⟩

/-- Convexity of `proxyAdvRisk X y δ ν hν s` on `p → ℝ` when `0 ≤ δ` and `0 ≤ s ⬝ᵥ y`. -/
theorem convexOn_proxyAdvRisk {m p : Type*} [Fintype m] [Fintype p]
    (X : Matrix m p ℝ) (y : m → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (ν : Seminorm ℝ (p → ℝ))
    (hν : ν.IsDefinite) {s : m → ℝ} (hs : 0 ≤ s ⬝ᵥ y) :
    ConvexOn ℝ Set.univ (proxyAdvRisk X y δ ν hν s) := by
  have heq : proxyAdvRisk X y δ ν hν s = fun β : p → ℝ ↦ advRisk X y 0 ν β +
      (δ * Seminorm.coordDual ν hν β + (Fintype.card m : ℝ)⁻¹ * (s ⬝ᵥ y)) ^ 2 :=
    funext fun β ↦ by rw [proxyAdvRisk_apply, mse_eq_advRisk_zero X y ν hν β]
  rw [heq]
  have hsmul : ConvexOn ℝ Set.univ (fun β : p → ℝ ↦ δ * Seminorm.coordDual ν hν β) := by
    simpa only [smul_eq_mul] using (Seminorm.coordDual ν hν).convexOn.smul hδ
  exact (convexOn_advRisk X y le_rfl ν hν).add (convexOn_sq_nonneg
    (hsmul.add (convexOn_const _ convex_univ)) fun β ↦
      add_nonneg (mul_nonneg hδ (apply_nonneg _ _))
        (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hs))

/-- **Proxy parameter-shrinking reduction (`thm:proxy-paramshriking`)**: if `βhat` minimizes
`advRisk X y δ ν` with nonzero residuals and `Xᵀ *ᵥ s = 0`, then `βhat` minimizes
`proxyAdvRisk X y δ ν hν s`. -/
theorem isMinOn_proxyAdvRisk_of_isMinOn_advRisk {m p : Type*} [Fintype m] [Nonempty m]
    [Fintype p] (X : Matrix m p ℝ) (y : m → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (ν : Seminorm ℝ (p → ℝ)) (hν : ν.IsDefinite) {βhat : p → ℝ}
    (hmin : IsMinOn (advRisk X y δ ν) Set.univ βhat)
    (hne : ∀ i : m, y i - X i ⬝ᵥ βhat ≠ 0)
    (hortho : Xᵀ *ᵥ (fun i ↦ Real.sign (y i - X i ⬝ᵥ βhat)) = 0) :
    IsMinOn (proxyAdvRisk X y δ ν hν (fun i ↦ Real.sign (y i - X i ⬝ᵥ βhat))) Set.univ βhat := by
  let s : m → ℝ := fun i ↦ Real.sign (y i - X i ⬝ᵥ βhat)
  have hs_abs : ∀ i : m, |s i| = 1 := fun i ↦ by
    rcases Real.sign_apply_eq_of_ne_zero _ (hne i) with h | h <;> simp [s, h]
  have hconv := convexOn_proxyAdvRisk X y hδ ν hν
    (dotProduct_sign_residual_eq_l1Coord X y βhat hortho).2
  have hcard_ne : (Fintype.card m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hbridge : ∀ w : p → ℝ, (∀ i : m, 0 ≤ s i * (y i - X i ⬝ᵥ w)) → advRisk X y δ ν w =
      proxyAdvRisk X y δ ν hν s w - ((Fintype.card m : ℝ)⁻¹ * (s ⬝ᵥ y)) ^ 2 := by
    intro w hw
    have hsum_abs : ∑ i : m, |y i - X i ⬝ᵥ w| = s ⬝ᵥ y := by
      have hxw : s ⬝ᵥ (X *ᵥ w) = 0 := by
        rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hortho, zero_dotProduct]
      calc ∑ i : m, |y i - X i ⬝ᵥ w| = ∑ i : m, s i * (y i - X i ⬝ᵥ w) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [← one_mul |y i - X i ⬝ᵥ w|, ← hs_abs i, ← abs_mul, abs_of_nonneg (hw i)]
        _ = s ⬝ᵥ y - s ⬝ᵥ (X *ᵥ w) := by simp_rw [mul_sub, Finset.sum_sub_distrib]; rfl
        _ = s ⬝ᵥ y := by rw [hxw, sub_zero]
    rw [advtraining_closeform X y hδ ν hν w, proxyAdvRisk_apply]
    let d := δ * Seminorm.coordDual ν hν w; let n : ℝ := (Fintype.card m : ℝ)
    have hexp : ∑ i : m, (|y i - X i ⬝ᵥ w| + d) ^ 2 = ∑ i : m, |y i - X i ⬝ᵥ w| ^ 2 +
        2 * d * (∑ i : m, |y i - X i ⬝ᵥ w|) + n * d ^ 2 := by
      simp_rw [add_sq, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    rw [hexp, hsum_abs, mul_add, mul_add, inv_mul_cancel_left₀ hcard_ne]; ring
  have hβhat_sign : ∀ i : m, 0 ≤ s i * (y i - X i ⬝ᵥ βhat) := fun i ↦ by
    simpa [s] using Real.sign_mul_nonneg (y i - X i ⬝ᵥ βhat)
  rw [isMinOn_univ_iff] at hmin ⊢; intro β
  let rmin := Finset.univ.inf' Finset.univ_nonempty fun i : m ↦ |y i - X i ⬝ᵥ βhat|
  have hrmin_pos : 0 < rmin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ abs_pos.mpr (hne i)
  let M := Finset.univ.sup' Finset.univ_nonempty fun i : m ↦ |X i ⬝ᵥ (β - βhat)|
  obtain ⟨i₀⟩ := ‹Nonempty m›
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans
    (Finset.le_sup' (fun i : m ↦ |X i ⬝ᵥ (β - βhat)|) (Finset.mem_univ i₀))
  let t := min 1 (rmin / (M + 1))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hrmin_pos (by linarith))
  let w := (1 - t) • βhat + t • β
  have hw_sign : ∀ i : m, 0 ≤ s i * (y i - X i ⬝ᵥ w) := fun i ↦ by
    have hlin : y i - X i ⬝ᵥ w = (y i - X i ⬝ᵥ βhat) - t * (X i ⬝ᵥ (β - βhat)) := by
      dsimp [w]; rw [dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_sub,
        smul_eq_mul, smul_eq_mul]; ring
    have hmul_le : s i * (t * (X i ⬝ᵥ (β - βhat))) ≤ |y i - X i ⬝ᵥ βhat| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, hs_abs i, one_mul, abs_mul, abs_of_nonneg ht_pos.le]
      have hM_i := Finset.le_sup' (fun j : m ↦ |X j ⬝ᵥ (β - βhat)|) (Finset.mem_univ i)
      exact ((mul_le_mul (min_le_right _ _) (by linarith) (abs_nonneg _) (by positivity)).trans_eq
        (div_mul_cancel₀ _ (by linarith))).trans
        (Finset.inf'_le (fun j : m ↦ |y j - X j ⬝ᵥ βhat|) (Finset.mem_univ i))
    have hs_eq : s i * (y i - X i ⬝ᵥ βhat) = |y i - X i ⬝ᵥ βhat| := by
      rw [← abs_of_nonneg (hβhat_sign i), abs_mul, hs_abs i, one_mul]
    rw [hlin, mul_sub, hs_eq]; linarith
  have hle_adv := hmin w; rw [hbridge βhat hβhat_sign, hbridge w hw_sign] at hle_adv
  have hconv_w : proxyAdvRisk X y δ ν hν s w ≤ (1 - t) * proxyAdvRisk X y δ ν hν s βhat +
      t * proxyAdvRisk X y δ ν hν s β := by
    dsimp only [s]; simpa only [smul_eq_mul] using hconv.2
      (Set.mem_univ βhat) (Set.mem_univ β) (sub_nonneg.mpr (min_le_left _ _)) ht_pos.le (by ring)
  change proxyAdvRisk X y δ ν hν s βhat ≤ proxyAdvRisk X y δ ν hν s β
  exact le_of_mul_le_mul_left (by linarith) ht_pos

/-- Weakened interior condition (`main.tex:836`) for `thm:proxy-paramshriking3`. -/
theorem isMinOn_proxyAdvRisk_ones_of_abs_dotProduct_lt {m p : Type*} [Fintype m] [Nonempty m]
    [Fintype p] (X : Matrix m p ℝ) {y : m → ℝ} (hy : ∀ i : m, 0 < y i)
    (hnorm : Xᵀ *ᵥ (fun _ : m ↦ (1 : ℝ)) = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (ν : Seminorm ℝ (p → ℝ)) (hν : ν.IsDefinite) {βhat : p → ℝ}
    (hmin : IsMinOn (advRisk X y δ ν) Set.univ βhat) (habs : ∀ i : m, |X i ⬝ᵥ βhat| < y i) :
    IsMinOn (fun β ↦ (Fintype.card m : ℝ)⁻¹ * ∑ i : m, |y i - X i ⬝ᵥ β| ^ 2 +
      (δ * Seminorm.coordDual ν hν β +
        (Fintype.card m : ℝ)⁻¹ * Seminorm.l1Coord m y) ^ 2) Set.univ βhat := by
  have hpos_res : ∀ i : m, 0 < y i - X i ⬝ᵥ βhat := fun i ↦ by linarith [(abs_lt.mp (habs i)).2]
  have hs_eq : (fun i : m ↦ Real.sign (y i - X i ⬝ᵥ βhat)) = fun _ ↦ 1 :=
    funext fun i ↦ Real.sign_of_pos (hpos_res i)
  have hdot_eq : (fun _ : m ↦ (1 : ℝ)) ⬝ᵥ y = Seminorm.l1Coord m y := by
    rw [Seminorm.l1Coord_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [one_mul, abs_of_pos (hy i)]
  have hproxy := isMinOn_proxyAdvRisk_of_isMinOn_advRisk X y hδ ν hν hmin
    (fun i ↦ (hpos_res i).ne') (by simpa [hs_eq] using hnorm)
  rw [hs_eq] at hproxy; simpa [proxyAdvRisk_def, hdot_eq] using hproxy

/-- **Normalized positive-output proxy equivalence (`thm:proxy-paramshriking3`)**. -/
theorem isMinOn_proxyAdvRisk_ones_of_isMinOn_advRisk {m p : Type*} [Fintype m] [Nonempty m]
    [Fintype p] (X : Matrix m p ℝ) {y : m → ℝ} (hy : ∀ i : m, 0 < y i)
    (hnorm : Xᵀ *ᵥ (fun _ : m ↦ (1 : ℝ)) = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (ν : Seminorm ℝ (p → ℝ)) (hν : ν.IsDefinite) {βhat : p → ℝ}
    (hmin : IsMinOn (advRisk X y δ ν) Set.univ βhat)
    (hbd : ∀ i : m, ν (X i) * Seminorm.coordDual ν hν βhat < y i) :
    IsMinOn (fun β ↦ (Fintype.card m : ℝ)⁻¹ * ∑ i : m, |y i - X i ⬝ᵥ β| ^ 2 +
      (δ * Seminorm.coordDual ν hν β +
        (Fintype.card m : ℝ)⁻¹ * Seminorm.l1Coord m y) ^ 2) Set.univ βhat :=
  isMinOn_proxyAdvRisk_ones_of_abs_dotProduct_lt X hy hnorm hδ ν hν hmin fun i ↦
    (Seminorm.abs_dotProduct_le_mul_coordDual ν hν (X i) βhat).trans_lt (hbd i)

/-! ### Section 3: Lasso, ridge, and constrained optimization equivalents (`eq:lagrangian_form`) -/

/-- **General norm-penalized Lagrangian equivalence**: `βhat` minimizes `proxyAdvRisk` iff it
minimizes the linearized `coordDual ν hν`-penalized objective. -/
theorem isMinOn_proxyAdvRisk_iff_normPenalized {m p : Type*} [Fintype m] [Fintype p]
    (X : Matrix m p ℝ) (y : m → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (ν : Seminorm ℝ (p → ℝ))
    (hν : ν.IsDefinite) {s : m → ℝ} (hs : 0 ≤ s ⬝ᵥ y) (βhat : p → ℝ) :
    IsMinOn (proxyAdvRisk X y δ ν hν s) Set.univ βhat ↔
      IsMinOn (fun β ↦ (Fintype.card m : ℝ)⁻¹ * ∑ i : m, |y i - X i ⬝ᵥ β| ^ 2 +
        (2 * δ * (δ * Seminorm.coordDual ν hν βhat +
          (Fintype.card m : ℝ)⁻¹ * (s ⬝ᵥ y))) * Seminorm.coordDual ν hν β) Set.univ βhat := by
  let mse : (p → ℝ) → ℝ := fun β ↦ (Fintype.card m : ℝ)⁻¹ * ∑ i : m, |y i - X i ⬝ᵥ β| ^ 2
  let c := (Fintype.card m : ℝ)⁻¹ * (s ⬝ᵥ y)
  let g : (p → ℝ) → ℝ := fun β ↦ δ * Seminorm.coordDual ν hν β + c
  have hg_nn : ∀ β : p → ℝ, 0 ≤ g β := fun β ↦ add_nonneg (mul_nonneg hδ (apply_nonneg _ _))
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hs)
  have hmse_conv : ConvexOn ℝ Set.univ mse := by
    have hfun : mse = advRisk X y 0 ν := funext fun β ↦ mse_eq_advRisk_zero X y ν hν β
    rw [hfun]; exact convexOn_advRisk X y le_rfl ν hν
  have hg_conv : ConvexOn ℝ Set.univ g :=
    (by simpa only [smul_eq_mul] using (Seminorm.coordDual ν hν).convexOn.smul hδ :
      ConvexOn ℝ Set.univ (fun β ↦ δ * Seminorm.coordDual ν hν β)).add
      (convexOn_const _ convex_univ)
  rw [isMinOn_univ_iff, isMinOn_univ_iff]; constructor
  · intro hmin β
    have hstep : 0 ≤ (mse β - mse βhat) + 2 * g βhat * (g β - g βhat) := by
      refine add_nonneg_of_small_mul (sq_nonneg (g β - g βhat)) zero_lt_one fun t ht ht1 ↦ ?_
      have hw_mse : mse ((1 - t) • βhat + t • β) ≤ (1 - t) * mse βhat + t * mse β := by
        simpa only [smul_eq_mul] using hmse_conv.2
          (Set.mem_univ _) (Set.mem_univ _) (sub_nonneg.mpr ht1) ht.le (by ring)
      have hw_g : g ((1 - t) • βhat + t • β) ≤ (1 - t) * g βhat + t * g β := by
        simpa only [smul_eq_mul] using hg_conv.2
          (Set.mem_univ _) (Set.mem_univ _) (sub_nonneg.mpr ht1) ht.le (by ring)
      have hw_gsq := pow_le_pow_left₀ (hg_nn _) hw_g 2
      have hmin_w := hmin ((1 - t) • βhat + t • β)
      rw [proxyAdvRisk_apply, proxyAdvRisk_apply] at hmin_w
      exact (mul_nonneg_iff_of_pos_left ht).mp
        (by dsimp [mse, g, c] at hmin_w hw_mse hw_gsq ⊢; linarith)
    have hg_diff : 2 * g βhat * (g β - g βhat) =
        2 * δ * g βhat * (Seminorm.coordDual ν hν β - Seminorm.coordDual ν hν βhat) := by
      dsimp [g]; ring
    rw [hg_diff] at hstep; dsimp [mse, g, c] at hstep ⊢; linarith
  · intro hmin β; have hβ := hmin β; rw [proxyAdvRisk_apply, proxyAdvRisk_apply]
    have hdg : 2 * δ * g βhat * (Seminorm.coordDual ν hν β - Seminorm.coordDual ν hν βhat) =
        2 * g βhat * (g β - g βhat) := by dsimp [g]; ring
    have hsq_ge := sq_nonneg (g β - g βhat)
    dsimp [mse, g, c] at hβ hdg hsq_ge ⊢; linarith

/-- **Lasso equivalence (`eq:lagrangian_form`)** between `lassoRisk` and `proxyAdvRisk`. -/
theorem isMinOn_lassoRisk_iff_isMinOn_proxyAdvRisk {m p : Type*} [Fintype m] [Fintype p]
    (X : Matrix m p ℝ) (y : m → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    {s : m → ℝ} (hs : 0 ≤ s ⬝ᵥ y) (βhat : p → ℝ) :
    IsMinOn (lassoRisk X y (2 * δ * (δ * Seminorm.l1Coord p βhat +
      (Fintype.card m : ℝ)⁻¹ * (s ⬝ᵥ y)))) Set.univ βhat ↔
    IsMinOn (proxyAdvRisk X y δ (Seminorm.lInfCoord p)
      (Seminorm.isDefinite_lInfCoord p) s) Set.univ βhat := by
  have heq := isMinOn_proxyAdvRisk_iff_normPenalized X y hδ (Seminorm.lInfCoord p)
    (Seminorm.isDefinite_lInfCoord p) hs βhat
  rw [Seminorm.coordDual_lInfCoord p] at heq; simpa only [lassoRisk_def] using heq.symm

/-- **Lasso consequence (`eq:lagrangian_form`)** of minimizing `proxyAdvRisk` under `lInfCoord`. -/
theorem isMinOn_lassoRisk_of_isMinOn_proxyAdvRisk {m p : Type*} [Fintype m] [Fintype p]
    (X : Matrix m p ℝ) (y : m → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    {s : m → ℝ} (hs : 0 ≤ s ⬝ᵥ y) {βhat : p → ℝ}
    (hmin : IsMinOn (proxyAdvRisk X y δ (Seminorm.lInfCoord p)
      (Seminorm.isDefinite_lInfCoord p) s) Set.univ βhat) :
    IsMinOn (lassoRisk X y (2 * δ * (δ * Seminorm.l1Coord p βhat +
      (Fintype.card m : ℝ)⁻¹ * (s ⬝ᵥ y)))) Set.univ βhat :=
  (isMinOn_lassoRisk_iff_isMinOn_proxyAdvRisk X y hδ hs βhat).mpr hmin

/-- **Ridge consequence for `βhat ≠ 0` (`main.tex:336-337`)** under `l2Coord`. -/
theorem isMinOn_ridgeRisk_of_isMinOn_proxyAdvRisk {m p : Type*} [Fintype m] [Fintype p]
    (X : Matrix m p ℝ) (y : m → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    {s : m → ℝ} (hs : 0 ≤ s ⬝ᵥ y) {βhat : p → ℝ} (hβ : βhat ≠ 0)
    (hmin : IsMinOn (proxyAdvRisk X y δ (Seminorm.l2Coord p)
      (Seminorm.isDefinite_l2Coord p) s) Set.univ βhat) :
    IsMinOn (ridgeRisk X y (δ * (δ * Seminorm.l2Coord p βhat +
      (Fintype.card m : ℝ)⁻¹ * (s ⬝ᵥ y)) / Seminorm.l2Coord p βhat)) Set.univ βhat := by
  have hpen := (isMinOn_proxyAdvRisk_iff_normPenalized X y hδ (Seminorm.l2Coord p)
    (Seminorm.isDefinite_l2Coord p) hs βhat).mp hmin
  rw [Seminorm.coordDual_l2Coord p, isMinOn_univ_iff] at hpen; rw [isMinOn_univ_iff]; intro β
  have hnorm_pos := (Seminorm.isDefinite_l2Coord p).pos_of_ne_zero hβ
  let g₀ := δ * Seminorm.l2Coord p βhat + (Fintype.card m : ℝ)⁻¹ * (s ⬝ᵥ y)
  have hg₀_nn : 0 ≤ g₀ := add_nonneg (mul_nonneg hδ hnorm_pos.le)
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hs)
  let b := Seminorm.l2Coord p β; let b₀ := Seminorm.l2Coord p βhat
  have hb₀_pos : 0 < b₀ := hnorm_pos
  have hmul := mul_le_mul_of_nonneg_left
    (show 2 * b₀ * (b - b₀) ≤ b ^ 2 - b₀ ^ 2 by linarith [sq_nonneg (b - b₀)])
    (div_nonneg (mul_nonneg hδ hg₀_nn) hb₀_pos.le)
  have hcancel : (δ * g₀ / b₀) * (2 * b₀ * (b - b₀)) = 2 * δ * g₀ * (b - b₀) := by
    field_simp [hb₀_pos.ne']
  rw [hcancel] at hmul; have hpen_le := hpen β; rw [ridgeRisk_apply, ridgeRisk_apply]
  dsimp [g₀, b, b₀] at hpen_le hmul ⊢; linarith

/-- **Zero-minimizer characterization for `ridgeRisk`**: `0` minimizes `ridgeRisk X y lam` iff
`Xᵀ *ᵥ y = 0`. -/
theorem isMinOn_ridgeRisk_zero_iff {m p : Type*} [Fintype m] [Nonempty m] [Fintype p]
    (X : Matrix m p ℝ) (y : m → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsMinOn (ridgeRisk X y lam) Set.univ 0 ↔ Xᵀ *ᵥ y = 0 := by
  rw [isMinOn_univ_iff]
  have hinv_pos : (0 : ℝ) < (Fintype.card m : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  constructor
  · intro hmin; let v := Xᵀ *ᵥ y
    let A := (Fintype.card m : ℝ)⁻¹ * (∑ i : m, (X i ⬝ᵥ v) ^ 2) + lam * Seminorm.l2Coord p v ^ 2
    have hA_nn : 0 ≤ A := add_nonneg (mul_nonneg hinv_pos.le
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (mul_nonneg hlam (sq_nonneg _))
    have hv_neg : 0 ≤ -2 * (Fintype.card m : ℝ)⁻¹ * (v ⬝ᵥ v) := by
      refine add_nonneg_of_small_mul hA_nn zero_lt_one fun t ht_pos _ ↦ ?_
      have hle := hmin (t • v); rw [ridgeRisk_apply, ridgeRisk_apply] at hle
      simp only [dotProduct_zero, sub_zero, map_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
        add_zero] at hle
      rw [sum_sq_sub_dotProduct X y (t • v), dotProduct_smul, smul_eq_mul, map_smul_eq_mul,
        Real.norm_of_nonneg ht_pos.le, mul_pow, show ∑ i : m, (X i ⬝ᵥ (t • v)) ^ 2 =
        t ^ 2 * ∑ i : m, (X i ⬝ᵥ v) ^ 2 by
          simp_rw [dotProduct_smul, smul_eq_mul, mul_pow, ← Finset.mul_sum]] at hle
      exact (mul_nonneg_iff_of_pos_left ht_pos).mp (by dsimp [A]; linarith)
    have hv_sq : Seminorm.l2Coord p v ^ 2 = v ⬝ᵥ v := by
      rw [Seminorm.l2Coord_sq]; exact Finset.sum_congr rfl fun i _ ↦ sq (v i)
    exact (Seminorm.isDefinite_l2Coord p).eq_zero_iff.mp
      (sq_eq_zero_iff.mp (le_antisymm (hv_sq ▸ (by nlinarith : v ⬝ᵥ v ≤ 0)) (sq_nonneg _)))
  · intro hxy β; rw [ridgeRisk_apply, ridgeRisk_apply]
    simp only [dotProduct_zero, sub_zero, map_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
      add_zero]
    have hmse : ∑ i : m, |y i| ^ 2 ≤ ∑ i : m, |y i - X i ⬝ᵥ β| ^ 2 := by
      rw [sum_sq_sub_dotProduct, hxy, zero_dotProduct, mul_zero, sub_zero]
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (X i ⬝ᵥ β)]
    linarith [mul_le_mul_of_nonneg_left hmse hinv_pos.le,
      mul_nonneg hlam (sq_nonneg (Seminorm.l2Coord p β))]

/-- Quadratic proxy constraint equals a norm ball (`main.tex:333-335`). -/
theorem proxyConstraint_eq_ball {m p : Type*} [Fintype m] [Fintype p]
    {y : m → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (ν : Seminorm ℝ (p → ℝ)) (hν : ν.IsDefinite)
    {s : m → ℝ} (hs : 0 ≤ s ⬝ᵥ y) (βhat : p → ℝ) :
    {β : p → ℝ | (δ * Seminorm.coordDual ν hν β + (Fintype.card m : ℝ)⁻¹ * (s ⬝ᵥ y)) ^ 2 ≤
        (δ * Seminorm.coordDual ν hν βhat + (Fintype.card m : ℝ)⁻¹ * (s ⬝ᵥ y)) ^ 2} =
      {β : p → ℝ | δ * Seminorm.coordDual ν hν β ≤
        Real.sqrt ((δ * Seminorm.coordDual ν hν βhat +
          (Fintype.card m : ℝ)⁻¹ * (s ⬝ᵥ y)) ^ 2) - (Fintype.card m : ℝ)⁻¹ * (s ⬝ᵥ y)} := by
  ext β
  have hc_nn := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card m))) hs
  have h1 := add_nonneg (mul_nonneg hδ (apply_nonneg (Seminorm.coordDual ν hν) β)) hc_nn
  have h2 := add_nonneg (mul_nonneg hδ (apply_nonneg (Seminorm.coordDual ν hν) βhat)) hc_nn
  simp only [Set.mem_ofPred_eq, Real.sqrt_sq h2]
  exact ⟨fun hsq ↦ by linarith [(abs_le_of_sq_le_sq' hsq h2).2],
    fun hlin ↦ pow_le_pow_left₀ h1 (by linarith) 2⟩

/-- **Constrained MSE minimization (`main.tex:333-335`)** over the quadratic proxy constraint. -/
theorem isMinOn_mse_constrained_of_isMinOn_proxyAdvRisk {m p : Type*} [Fintype m] [Fintype p]
    (X : Matrix m p ℝ) (y : m → ℝ) (δ : ℝ) (ν : Seminorm ℝ (p → ℝ)) (hν : ν.IsDefinite)
    (s : m → ℝ) {βhat : p → ℝ} (hmin : IsMinOn (proxyAdvRisk X y δ ν hν s) Set.univ βhat) :
    IsMinOn (fun β ↦ (Fintype.card m : ℝ)⁻¹ * ∑ i : m, |y i - X i ⬝ᵥ β| ^ 2)
      {β : p → ℝ | (δ * Seminorm.coordDual ν hν β + (Fintype.card m : ℝ)⁻¹ * (s ⬝ᵥ y)) ^ 2 ≤
        (δ * Seminorm.coordDual ν hν βhat + (Fintype.card m : ℝ)⁻¹ * (s ⬝ᵥ y)) ^ 2}
      βhat := by
  rw [isMinOn_univ_iff] at hmin; rw [isMinOn_iff]; intro β hβ; have hmin_β := hmin β
  rw [proxyAdvRisk_apply, proxyAdvRisk_apply] at hmin_β; rw [Set.mem_ofPred_eq] at hβ; linarith

/-- **Norm-ball constrained MSE minimization (`main.tex:333-335`)** on `coordDual` ball. -/
theorem isMinOn_mse_normBall_of_isMinOn_proxyAdvRisk {m p : Type*} [Fintype m] [Fintype p]
    (X : Matrix m p ℝ) (y : m → ℝ) {δ : ℝ} (hδ : 0 < δ) (ν : Seminorm ℝ (p → ℝ))
    (hν : ν.IsDefinite) {s : m → ℝ} (hs : 0 ≤ s ⬝ᵥ y) {βhat : p → ℝ}
    (hmin : IsMinOn (proxyAdvRisk X y δ ν hν s) Set.univ βhat) :
    IsMinOn (fun β ↦ (Fintype.card m : ℝ)⁻¹ * ∑ i : m, |y i - X i ⬝ᵥ β| ^ 2)
      {β : p → ℝ | Seminorm.coordDual ν hν β ≤ Seminorm.coordDual ν hν βhat} βhat := by
  have hcon := isMinOn_mse_constrained_of_isMinOn_proxyAdvRisk X y δ ν hν s hmin
  rw [isMinOn_iff] at hcon ⊢; intro β hβ; refine hcon β ?_; rw [Set.mem_ofPred_eq] at hβ ⊢
  exact pow_le_pow_left₀ (add_nonneg (mul_nonneg hδ.le (apply_nonneg _ _))
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hs)) (by gcongr) 2

/-! ### Section 4: Symmetric zero-mean covariates asymptotic (`main.tex:339-341, 846-848`) -/

/-- For zero-mean symmetric `X`, `s • X` with `s ∈ {1, -1}` has mean `0` and the same law. -/
theorem integral_smul_eq_zero_of_symm {Ω p : Type*} [MeasurableSpace Ω] [Fintype p]
    {μ : Measure Ω} (X : Ω → (p → ℝ)) (hsymm : Measure.map (fun ω ↦ -X ω) μ = Measure.map X μ)
    (hmean : ∫ ω, X ω ∂μ = 0) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∫ ω, s • X ω ∂μ = 0 ∧ Measure.map (fun ω ↦ s • X ω) μ = Measure.map X μ :=
  ⟨by rw [integral_smul, hmean, smul_zero],
    hs.elim (fun h ↦ by simp [h]) (fun h ↦ by simpa [h] using hsymm)⟩

/-- **Asymptotic orthogonality (`main.tex:846-848`)**: for symmetric zero-mean i.i.d. covariates
`X` and deterministic `s i ∈ {1, -1}`, `n⁻¹ • ∑ i ∈ Finset.range n, s i • X i ω → 0` a.s. -/
theorem ae_tendsto_inv_sum_smul_of_symm_iid {Ω p : Type*} [MeasurableSpace Ω] [Fintype p]
    {μ : Measure Ω} (X : ℕ → Ω → (p → ℝ)) (hindep : ProbabilityTheory.iIndepFun X μ)
    (hident : ∀ i : ℕ, ProbabilityTheory.IdentDistrib (X i) (X 0) μ μ)
    (hsymm : Measure.map (fun ω ↦ -X 0 ω) μ = Measure.map (X 0) μ)
    (hint : Integrable (X 0) μ) (hmean : ∫ ω, X 0 ω ∂μ = 0)
    (s : ℕ → ℝ) (hs : ∀ i : ℕ, s i = 1 ∨ s i = -1) :
    ∀ᵐ ω ∂μ, Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, s i • X i ω) Filter.atTop (nhds 0) := by
  have hneg_symm : ProbabilityTheory.IdentDistrib (fun ω ↦ -X 0 ω) (X 0) μ μ :=
    ⟨measurable_neg.aemeasurable.comp_aemeasurable (hident 0).aemeasurable_fst,
      (hident 0).aemeasurable_fst, hsymm⟩
  have hi_smul : ∀ i : ℕ, ProbabilityTheory.IdentDistrib (fun ω ↦ s i • X i ω) (X 0) μ μ :=
    fun i ↦ (hs i).elim (fun hsi ↦ by simpa [hsi] using hident i) fun hsi ↦ by
      have hneg : ProbabilityTheory.IdentDistrib (fun ω ↦ -X i ω) (X 0) μ μ :=
        ((hident i).comp measurable_neg).trans hneg_symm
      simpa [hsi] using hneg
  have hcoord : ∀ j : p, ∀ᵐ ω ∂μ, Filter.Tendsto
      (fun n : ℕ ↦ (∑ i ∈ Finset.range n, s i * X i ω j) / (n : ℝ)) Filter.atTop (nhds 0) := by
    intro j; let Y : ℕ → Ω → ℝ := fun i ω ↦ s i * X i ω j
    let proj : (p → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : p ↦ ℝ) j
    have hmean_j : ∫ ω, Y 0 ω ∂μ = 0 := by
      calc ∫ ω, Y 0 ω ∂μ = s 0 * ∫ ω, proj (X 0 ω) ∂μ := integral_const_mul _ _
        _ = s 0 * proj (∫ ω, X 0 ω ∂μ) := by rw [proj.integral_comp_comm hint]
        _ = 0 := by rw [hmean, map_zero, mul_zero]
    simpa [Y, hmean_j] using ProbabilityTheory.strong_law_ae_real Y
      ((proj.integrable_comp hint).const_mul (s 0))
      (fun i k hik ↦ (hindep.indepFun hik).comp (measurable_const.mul (measurable_pi_apply j))
        (measurable_const.mul (measurable_pi_apply j)))
      (fun i ↦ ((hi_smul i).comp (measurable_pi_apply j)).trans
        ((hi_smul 0).comp (measurable_pi_apply j)).symm)
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω; rw [tendsto_pi_nhds]; intro j
  simpa [div_eq_inv_mul, Finset.mul_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul] using hω j

/-! ### Section 5: Abrupt transition for `n = 1` (`sec:transition`) -/

private lemma dotProduct_self_eq_one {p : Type*} [Fintype p] {x : p → ℝ}
    (hx : Seminorm.l2Coord p x = 1) : x ⬝ᵥ x = 1 := by
  simpa only [dotProduct, sq] using (Seminorm.l2Coord_sq p x).symm.trans (by rw [hx, one_pow])

private lemma l2Coord_proj_sq_add {p : Type*} [Fintype p] {x : p → ℝ}
    (hx : Seminorm.l2Coord p x = 1) (β : p → ℝ) :
    Seminorm.l2Coord p β ^ 2 = (x ⬝ᵥ β) ^ 2 + Seminorm.l2Coord p (β - (x ⬝ᵥ β) • x) ^ 2 := by
  have hxx := dotProduct_self_eq_one hx
  have hxr : ∑ i : p, x i * (β i - (x ⬝ᵥ β) * x i) = 0 := by
    change x ⬝ᵥ (β - (x ⬝ᵥ β) • x) = 0
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hxx, mul_one, sub_self]
  rw [Seminorm.l2Coord_sq, Seminorm.l2Coord_sq]
  have hsum : ∑ i : p, β i ^ 2 = ∑ i : p, ((x ⬝ᵥ β) ^ 2 * x i ^ 2 +
      2 * (x ⬝ᵥ β) * (x i * (β i - (x ⬝ᵥ β) * x i)) + (β i - (x ⬝ᵥ β) * x i) ^ 2) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    show ∑ i : p, x i ^ 2 = 1 by simpa only [dotProduct, sq] using hxx, mul_one, hxr, mul_zero,
    add_zero]; rfl

private lemma abs_dotProduct_le_l2Coord_unit {p : Type*} [Fintype p] {x : p → ℝ}
    (hx : Seminorm.l2Coord p x = 1) (β : p → ℝ) : |x ⬝ᵥ β| ≤ Seminorm.l2Coord p β := by
  have hnn := sq_nonneg (Seminorm.l2Coord p (β - (x ⬝ᵥ β) • x))
  exact (abs_le_of_sq_le_sq' (by rw [sq_abs, l2Coord_proj_sq_add hx β]; linarith)
    (apply_nonneg _ _)).2

private lemma eq_proj_of_l2Coord_eq_abs_dotProduct {p : Type*} [Fintype p] {x : p → ℝ}
    (hx : Seminorm.l2Coord p x = 1) {β : p → ℝ} (heq : Seminorm.l2Coord p β = |x ⬝ᵥ β|) :
    β = (x ⬝ᵥ β) • x := by
  have hsq := l2Coord_proj_sq_add hx β; rw [heq, sq_abs] at hsq
  exact sub_eq_zero.mp ((Seminorm.isDefinite_l2Coord p).eq_zero_iff.mp
    (sq_eq_zero_iff.mp (by linarith)))

private lemma n_one_advRisk_formula {p : Type*} [Fintype p] (x : p → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (β : p → ℝ) : advRisk (Matrix.of (fun _ : Fin 1 ↦ x)) (fun _ : Fin 1 ↦ 1) δ
      (Seminorm.l2Coord p) β = (|1 - x ⬝ᵥ β| + δ * Seminorm.l2Coord p β) ^ 2 := by
  rw [advtraining_closeform (Matrix.of (fun _ : Fin 1 ↦ x)) (fun _ : Fin 1 ↦ 1) hδ
      (Seminorm.l2Coord p) (Seminorm.isDefinite_l2Coord p) β, Seminorm.coordDual_l2Coord p]
  have hrow : Matrix.of (fun _ : Fin 1 ↦ x) 0 = x := rfl; simp [hrow]

private lemma oneDim_abrupt_lower {δ α : ℝ} (hδ : 0 ≤ δ) : min 1 δ ≤ |1 - α| + δ * |α| := by
  rcases le_total α 0 with hα0 | hα0
  · rw [abs_of_nonneg (by linarith : 0 ≤ 1 - α), abs_of_nonpos hα0]
    exact (min_le_left 1 δ).trans (by nlinarith)
  · rcases le_total α 1 with hα1 | hα1
    · rw [abs_of_nonneg (by linarith : 0 ≤ 1 - α), abs_of_nonneg hα0]
      nlinarith [min_le_left (1 : ℝ) δ, min_le_right (1 : ℝ) δ]
    · rw [abs_of_nonpos (by linarith : 1 - α ≤ 0), abs_of_nonneg hα0]
      exact (min_le_right 1 δ).trans (by nlinarith)

private lemma oneDim_abrupt_lt_one_eq {δ α : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1)
    (h : |1 - α| + δ * |α| ≤ δ) : α = 1 := by
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · rcases le_total α 0 with h0 | h0
    · rw [abs_of_nonneg (by linarith), abs_of_nonpos h0] at h; nlinarith
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg h0] at h
      nlinarith [mul_pos (sub_pos.mpr hδ) (sub_pos.mpr hlt)]
  · rfl
  · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)] at h; nlinarith

private lemma oneDim_abrupt_eq_one_iff {α : ℝ} : |1 - α| + |α| ≤ 1 ↔ α ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨fun h ↦ ⟨by_contra fun hn ↦ ?_, by_contra fun hg ↦ ?_⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  · rw [abs_of_nonneg (by linarith), abs_of_neg (lt_of_not_ge hn)] at h; linarith
  · rw [abs_of_neg (by linarith), abs_of_pos (by linarith)] at h; linarith
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg h0]; linarith

private lemma n_one_isMinOn_iff {p : Type*} [Fintype p] {x : p → ℝ}
    (hx : Seminorm.l2Coord p x = 1) {δ : ℝ} (hδ : 0 ≤ δ) (β : p → ℝ) :
    IsMinOn (advRisk (Matrix.of (fun _ : Fin 1 ↦ x)) (fun _ : Fin 1 ↦ 1) δ (Seminorm.l2Coord p))
      Set.univ β ↔ |1 - x ⬝ᵥ β| + δ * Seminorm.l2Coord p β ≤ min 1 δ := by
  rw [isMinOn_univ_iff]; constructor
  · intro hmin; rcases le_total δ 1 with h1 | h1
    · have hle := hmin x
      rw [n_one_advRisk_formula x δ hδ β, n_one_advRisk_formula x δ hδ x,
        dotProduct_self_eq_one hx, sub_self, abs_zero, zero_add, hx, mul_one] at hle
      simpa [min_eq_right h1] using (abs_le_of_sq_le_sq' hle hδ).2
    · have hle := hmin 0
      rw [n_one_advRisk_formula x δ hδ β, n_one_advRisk_formula x δ hδ 0,
        dotProduct_zero, sub_zero, abs_one, map_zero, mul_zero, add_zero] at hle
      simpa [min_eq_left h1] using (abs_le_of_sq_le_sq' hle zero_le_one).2
  · intro hle β'; rw [n_one_advRisk_formula x δ hδ β, n_one_advRisk_formula x δ hδ β']
    exact pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (mul_nonneg hδ (apply_nonneg _ _)))
      (hle.trans ((oneDim_abrupt_lower (α := x ⬝ᵥ β') hδ).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (abs_dotProduct_le_l2Coord_unit hx β') hδ)))) 2

/-- Subspace reduction for `n = 1` (`main.tex:376-378`): `advRisk` reduces onto `span {x}`. -/
theorem n_one_advRisk_proj_le {p : Type*} [Fintype p] {x : p → ℝ}
    (hx : Seminorm.l2Coord p x = 1) {δ : ℝ} (hδ : 0 ≤ δ) (β : p → ℝ) :
    advRisk (Matrix.of (fun _ : Fin 1 ↦ x)) (fun _ : Fin 1 ↦ 1) δ (Seminorm.l2Coord p)
        ((x ⬝ᵥ β) • x) ≤
      advRisk (Matrix.of (fun _ : Fin 1 ↦ x)) (fun _ : Fin 1 ↦ 1) δ (Seminorm.l2Coord p) β := by
  rw [n_one_advRisk_formula x δ hδ, n_one_advRisk_formula x δ hδ, dotProduct_smul, smul_eq_mul,
    dotProduct_self_eq_one hx, mul_one, map_smul_eq_mul, hx, mul_one, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (mul_nonneg hδ (abs_nonneg _)))
    (by gcongr; exact abs_dotProduct_le_l2Coord_unit hx β) 2

/-- **Abrupt transition for `n = 1` (`sec:transition`, `main.tex:374-379`, Figure 4)**:
characterizes the minimizers across `δ = 0`, `0 < δ < 1`, `δ = 1`, and `1 < δ`. -/
theorem n_one_abrupt_transition {p : Type*} [Fintype p] {x : p → ℝ}
    (hx : Seminorm.l2Coord p x = 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    let X : Matrix (Fin 1) p ℝ := Matrix.of (fun _ ↦ x)
    let y : Fin 1 → ℝ := fun _ ↦ 1
    (∀ β : p → ℝ, advRisk X y δ (Seminorm.l2Coord p) ((x ⬝ᵥ β) • x) ≤
      advRisk X y δ (Seminorm.l2Coord p) β) ∧
    (δ = 0 → ∀ β : p → ℝ,
      IsMinOn (advRisk X y δ (Seminorm.l2Coord p)) Set.univ β ↔ x ⬝ᵥ β = 1) ∧
    (0 < δ → δ < 1 → ∀ β : p → ℝ,
      IsMinOn (advRisk X y δ (Seminorm.l2Coord p)) Set.univ β ↔ β = x) ∧
    (δ = 1 → (∀ α : ℝ, IsMinOn (advRisk X y δ (Seminorm.l2Coord p)) Set.univ (α • x) ↔
        α ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ β : p → ℝ, IsMinOn (advRisk X y δ (Seminorm.l2Coord p)) Set.univ β ↔
        ∃ α ∈ Set.Icc (0 : ℝ) 1, β = α • x)) ∧
    (1 < δ → ∀ β : p → ℝ, IsMinOn (advRisk X y δ (Seminorm.l2Coord p)) Set.univ β ↔ β = 0) := by
  intro X y; refine ⟨n_one_advRisk_proj_le hx hδ, ?_, ?_, ?_, ?_⟩
  · rintro rfl β; rw [n_one_isMinOn_iff hx le_rfl β, zero_mul, add_zero, min_eq_right zero_le_one]
    exact ⟨fun h ↦ by linarith [abs_eq_zero.mp (le_antisymm h (abs_nonneg _))],
      fun h ↦ by rw [h, sub_self, abs_zero]⟩
  · intro hδ_pos hδ_lt β; rw [n_one_isMinOn_iff hx hδ β, min_eq_right hδ_lt.le]
    refine ⟨fun h ↦ ?_, fun hβ ↦ by rw [hβ, dotProduct_self_eq_one hx, sub_self, abs_zero,
      zero_add, hx, mul_one]⟩
    have hdot_one : x ⬝ᵥ β = 1 := oneDim_abrupt_lt_one_eq hδ hδ_lt
      ((add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (abs_dotProduct_le_l2Coord_unit hx β) hδ)).trans h)
    have hnorm_le : Seminorm.l2Coord p β ≤ 1 := by
      rw [hdot_one, sub_self, abs_zero, zero_add] at h
      exact le_of_mul_le_mul_left (by simpa [mul_one] using h) hδ_pos
    simpa [hdot_one] using eq_proj_of_l2Coord_eq_abs_dotProduct hx
      (le_antisymm (by rwa [hdot_one, abs_one]) (abs_dotProduct_le_l2Coord_unit hx β))
  · rintro rfl
    have hchar : ∀ β : p → ℝ, IsMinOn (advRisk X y 1 (Seminorm.l2Coord p)) Set.univ β ↔
        ∃ α ∈ Set.Icc (0 : ℝ) 1, β = α • x := by
      intro β; rw [n_one_isMinOn_iff hx zero_le_one β, min_self, one_mul]
      refine ⟨fun h ↦ ?_, ?_⟩
      · have habs := abs_dotProduct_le_l2Coord_unit hx β
        have hmem := oneDim_abrupt_eq_one_iff.mp (by linarith)
        have hge : 1 ≤ |1 - x ⬝ᵥ β| + |x ⬝ᵥ β| := by
          simpa [min_self] using oneDim_abrupt_lower (δ := 1) (α := x ⬝ᵥ β) zero_le_one
        exact ⟨x ⬝ᵥ β, hmem,
          eq_proj_of_l2Coord_eq_abs_dotProduct hx (le_antisymm (by linarith) habs)⟩
      · rintro ⟨α, hα, rfl⟩
        rw [dotProduct_smul, smul_eq_mul, dotProduct_self_eq_one hx, mul_one, map_smul_eq_mul, hx,
          mul_one, Real.norm_eq_abs]; exact oneDim_abrupt_eq_one_iff.mpr hα
    refine ⟨fun α ↦ ?_, hchar⟩; rw [hchar (α • x)]
    exact ⟨fun ⟨α', hα', hsmul⟩ ↦ (show α = α' by
      simpa only [dotProduct_smul, smul_eq_mul, dotProduct_self_eq_one hx, mul_one] using
        congrArg (fun v : p → ℝ ↦ x ⬝ᵥ v) hsmul) ▸ hα', fun hα ↦ ⟨α, hα, rfl⟩⟩
  · intro hδ_gt β; rw [n_one_isMinOn_iff hx hδ β, min_eq_left hδ_gt.le]
    refine ⟨fun h ↦ ?_, fun hβ ↦ by rw [hβ, dotProduct_zero, sub_zero, abs_one, map_zero,
      mul_zero, add_zero]⟩
    have h1 := oneDim_abrupt_lower (δ := 1) (α := x ⬝ᵥ β) zero_le_one
    have h2 := abs_dotProduct_le_l2Coord_unit hx β
    exact (Seminorm.isDefinite_l2Coord p).eq_zero_iff.mp (le_antisymm
      (nonpos_of_mul_nonpos_right (by linarith [min_self (1 : ℝ)]) (sub_pos.mpr hδ_gt))
      (apply_nonneg _ _))

/-! ### Section 6: Concrete `Fin 3` joint witness -/

/-- Concrete `Fin 3` witness jointly instantiating `thm:zero-solution`, `thm:proxy-paramshriking`,
`thm:proxy-paramshriking3`, Lasso equivalence, and `n_one_abrupt_transition`. -/
theorem regularization_finThree_witness :
    let X : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 0; -1, 0, 1; 0, -1, -1]
    let y : Fin 3 → ℝ := ![12, 4, 7]
    let βhat : Fin 3 → ℝ := ![2, 0, 0]
    let ν := Seminorm.lInfCoord (Fin 3)
    let hν := Seminorm.isDefinite_lInfCoord (Fin 3)
    let s : Fin 3 → ℝ := fun i ↦ Real.sign (y i - X i ⬝ᵥ βhat)
    let x₁ : Fin 3 → ℝ := ![2 / 3, 2 / 3, 1 / 3]
    let X₁ : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of (fun _ ↦ x₁)
    let y₁ : Fin 1 → ℝ := fun _ ↦ 1
    IsMinOn (advRisk X y (1 / 2) ν) Set.univ 0 ∧
      ¬ IsMinOn (advRisk X y (1 / 6) ν) Set.univ 0 ∧
      IsMinOn (advRisk X y (1 / 6) ν) Set.univ βhat ∧
      IsMinOn (proxyAdvRisk X y (1 / 6) ν hν s) Set.univ βhat ∧
      IsMinOn (fun β ↦ (3 : ℝ)⁻¹ * ∑ i : Fin 3, |y i - X i ⬝ᵥ β| ^ 2 +
        ((1 / 6 : ℝ) * Seminorm.l1Coord (Fin 3) β +
          (3 : ℝ)⁻¹ * Seminorm.l1Coord (Fin 3) y) ^ 2) Set.univ βhat ∧
      IsMinOn (lassoRisk X y (8 / 3)) Set.univ βhat ∧
      IsMinOn (advRisk X₁ y₁ (1 / 2) (Seminorm.l2Coord (Fin 3))) Set.univ x₁ ∧
      IsMinOn (advRisk X₁ y₁ 1 (Seminorm.l2Coord (Fin 3))) Set.univ ((1 / 2 : ℝ) • x₁) ∧
      ¬ IsMinOn (advRisk X₁ y₁ 1 (Seminorm.l2Coord (Fin 3))) Set.univ ((3 / 2 : ℝ) • x₁) ∧
      IsMinOn (advRisk X₁ y₁ 2 (Seminorm.l2Coord (Fin 3))) Set.univ 0 := by
  intro X y βhat ν hν s x₁ X₁ y₁
  have hy_pos : ∀ i : Fin 3, 0 < y i := fun i ↦ by fin_cases i <;> simp [y]
  have hy_ne : y ≠ 0 := fun h ↦ by have := congrFun h 0; simp [y] at this
  have hl1_y : Seminorm.l1Coord (Fin 3) y = 23 := by
    rw [Seminorm.l1Coord_apply, Fin.sum_univ_three]; simp [y]; norm_num
  have hν_XTy : ν (Xᵀ *ᵥ y) = 8 := by
    have hXTy : Xᵀ *ᵥ y = ![8, 5, -3] := by
      ext j; fin_cases j <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, X, y] <;> norm_num
    rw [hXTy]; dsimp [ν]; rw [Seminorm.lInfCoord_eq_sup']; simp [Fin.univ_succ]; norm_num
  have hzero_half : IsMinOn (advRisk X y (1 / 2) ν) Set.univ 0 := by
    rw [isMinOn_advRisk_zero_iff_div X hy_ne (by norm_num) ν hν, hν_XTy, hl1_y]; norm_num
  have hzero_sixth : ¬ IsMinOn (advRisk X y (1 / 6) ν) Set.univ 0 := by
    rw [isMinOn_advRisk_zero_iff_div X hy_ne (by norm_num) ν hν, hν_XTy, hl1_y]; norm_num
  have hmin_adv : IsMinOn (advRisk X y (1 / 6) ν) Set.univ βhat := by
    rw [isMinOn_univ_iff]; intro β
    rw [advtraining_closeform X y (by norm_num) ν hν βhat,
      advtraining_closeform X y (by norm_num) ν hν β, Seminorm.coordDual_lInfCoord (Fin 3)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    let a := β 0; let b := β 1; let c := β 2
    have hnβ : Seminorm.l1Coord (Fin 3) β = |a| + |b| + |c| := by
      rw [Seminorm.l1Coord_apply, Fin.sum_univ_three]
    have hd0 : X 0 ⬝ᵥ β = a + b := by simp [dotProduct, Fin.sum_univ_three, X, a, b]
    have hd1 : X 1 ⬝ᵥ β = -a + c := by simp [dotProduct, Fin.sum_univ_three, X, a, c]
    have hd2 : X 2 ⬝ᵥ β = -b - c := by simp [dotProduct, Fin.sum_univ_three, X, b, c]; ring
    have hbh : ∑ i : Fin 3, (|y i - X i ⬝ᵥ βhat| + 1 / 6 * Seminorm.l1Coord (Fin 3) βhat) ^ 2 =
        602 / 3 := by
      rw [Seminorm.l1Coord_apply]; simp [dotProduct, Fin.sum_univ_three, X, y, βhat]; norm_num
    rw [hbh, Fin.sum_univ_three, hnβ, hd0, hd1, hd2]
    let r0 := |12 - (a + b)| + 1 / 6 * (|a| + |b| + |c|)
    let r1 := |4 - (-a + c)| + 1 / 6 * (|a| + |b| + |c|)
    let r2 := |7 - (-b - c)| + 1 / 6 * (|a| + |b| + |c|)
    have hL : 602 ≤ 31 * r0 + 19 * r1 + 22 * r2 := by
      dsimp [r0, r1, r2]; linarith [le_abs_self (12 - (a + b)), le_abs_self (4 - (-a + c)),
        le_abs_self (7 - (-b - c)), le_abs_self a, le_abs_self b, neg_le_abs b,
        le_abs_self c, neg_le_abs c]
    change 602 / 3 ≤ r0 ^ 2 + r1 ^ 2 + r2 ^ 2
    nlinarith [sq_nonneg (r0 - 31 / 3), sq_nonneg (r1 - 19 / 3), sq_nonneg (r2 - 22 / 3)]
  have hnorm_ones : Xᵀ *ᵥ (fun _ : Fin 3 ↦ (1 : ℝ)) = 0 := by
    ext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, X]
  have hres_pos : ∀ i : Fin 3, 0 < y i - X i ⬝ᵥ βhat := fun i ↦ by
    fin_cases i <;> simp [dotProduct, Fin.sum_univ_three, X, y, βhat] <;> norm_num
  have hs_ones : s = fun _ ↦ 1 := funext fun i ↦ Real.sign_of_pos (hres_pos i)
  have hproxy := isMinOn_proxyAdvRisk_of_isMinOn_advRisk X y (by norm_num) ν hν hmin_adv
    (fun i ↦ (hres_pos i).ne') (by change Xᵀ *ᵥ s = 0; rw [hs_ones]; exact hnorm_ones)
  have hbd : ∀ i : Fin 3, ν (X i) * Seminorm.coordDual ν hν βhat < y i := fun i ↦ by
    have hd : Seminorm.coordDual ν hν βhat = 2 := by
      rw [Seminorm.coordDual_lInfCoord, Seminorm.l1Coord_apply, Fin.sum_univ_three]; simp [βhat]
    have hνXi : ν (X i) = 1 := by
      dsimp [ν]; rw [Seminorm.lInfCoord_eq_sup']; fin_cases i <;> simp [Fin.univ_succ, X]
    rw [hd, hνXi, one_mul]; fin_cases i <;> simp [y] <;> norm_num
  have hproxy3 := isMinOn_proxyAdvRisk_ones_of_isMinOn_advRisk X hy_pos hnorm_ones
    (by norm_num) ν hν hmin_adv hbd
  rw [Seminorm.coordDual_lInfCoord (Fin 3)] at hproxy3
  have hlasso : IsMinOn (lassoRisk X y (8 / 3)) Set.univ βhat := by
    have hs_dot : s ⬝ᵥ y = 23 := by
      rw [hs_ones]; simp [dotProduct, Fin.sum_univ_three, y]; norm_num
    have hL := isMinOn_lassoRisk_of_isMinOn_proxyAdvRisk X y (by norm_num) (by linarith) hproxy
    rwa [show 2 * (1 / 6 : ℝ) * ((1 / 6 : ℝ) * Seminorm.l1Coord (Fin 3) βhat +
      (Fintype.card (Fin 3) : ℝ)⁻¹ * (s ⬝ᵥ y)) = 8 / 3 by
        rw [Seminorm.l1Coord_apply, Fin.sum_univ_three, hs_dot, Fintype.card_fin]
        simp [βhat]; norm_num] at hL
  have hx₁ : Seminorm.l2Coord (Fin 3) x₁ = 1 := by
    rw [Seminorm.l2Coord_apply, Fin.sum_univ_three]; norm_num [x₁]
  have htr_one := (n_one_abrupt_transition hx₁ zero_le_one).2.2.2.1 rfl
  refine ⟨hzero_half, hzero_sixth, hmin_adv, hproxy,
    by simpa only [Fintype.card_fin, Nat.cast_ofNat] using hproxy3, hlasso,
    ((n_one_abrupt_transition hx₁ (by norm_num)).2.2.1 (by norm_num) (by norm_num) x₁).mpr rfl,
    (htr_one.1 (1 / 2)).mpr ⟨by norm_num, by norm_num⟩,
    fun hbad ↦ by have := (htr_one.1 (3 / 2)).mp hbad; norm_num at this,
    ((n_one_abrupt_transition hx₁ (by norm_num)).2.2.2.2 (by norm_num) 0).mpr rfl⟩

end Papers.arxiv_2310_10807
end
