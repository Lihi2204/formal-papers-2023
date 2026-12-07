module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Cassandra Marcussen, "Uniformity
   Testing over Hypergrids with Subcube Conditioning", arXiv:2302.09013 (v2),
   https://arxiv.org/abs/2302.09013. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09013.RobustPisier
public import Papers.arxiv_2302_09013.GraphOrientation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Fiber-Robust Pisier's Inequality and Hypergraph Fiber-Peeling

Fiber-based strengthening of Robust Pisier's inequality and greedy hypergraph fiber-peeling for
Xi Chen and Cassandra Marcussen, *"Uniformity Testing over Hypergrids with Subcube Conditioning"*
(`arXiv:2302.09013v2`), closing the non-Boolean (`m_i >= 3`) subtraction bound in Section 4.5:

- **Fiber-Robust Pisier's Inequality**: `fiberPisierKernel`, `fiber_robust_pisier`, and the
  1D-Parseval second-moment bound `expectPMF_y_norm_fiberPisierKernel_le`.
- **Clean scale-`κ` fibers**: `isUnevenFiber`, `isCleanScaleFiber`, scale uniqueness
  `scale_eq_of_isCleanScaleFiber`, existence `existsUnique_isCleanScaleFiber_of_not_uneven_of_ne`,
  positivity `pos_of_isCleanScaleFiber`, ratio bound `prob_le_mul_of_isCleanScaleFiber`, and
  relative-difference bound `relDiff_le_of_isCleanScaleFiber`.
- **Hypergraph fiber-peeling**: `fiberPeelOrder`, `fiberOutCoord`, `unique_fiberOutCoord`,
  `fiberOutDeg`, `exists_fiberOutDeg_eq_zero_of_gt`, and Hypergraph Lemma 3.4 `fiber_lemma3_4`.
- **Fiber outdegree reduction**: `fiber_lemma3_6`, giving either large expected square-root
  outdegree in `unevenDigraph m_max ℓ` (`m_max` denominator) or in `fiberOutDeg m_max ℓ κ`
  (`m_max^3` denominator) for some scale `1 ≤ κ ≤ 24 * log (k * m_max / β)`.

## Main declarations

- `Papers.arxiv_2302_09013.fiberPisierKernel`, `Papers.arxiv_2302_09013.fiber_robust_pisier`,
  `Papers.arxiv_2302_09013.expectPMF_y_norm_fiberPisierKernel_le`
- `Papers.arxiv_2302_09013.isUnevenFiber`, `Papers.arxiv_2302_09013.isCleanScaleFiber`,
  `Papers.arxiv_2302_09013.existsUnique_isCleanScaleFiber_of_not_uneven_of_ne`,
  `Papers.arxiv_2302_09013.prob_le_mul_of_isCleanScaleFiber`,
  `Papers.arxiv_2302_09013.relDiff_le_of_isCleanScaleFiber`
- `Papers.arxiv_2302_09013.fiberPeelOrder`, `Papers.arxiv_2302_09013.fiberOutCoord`,
  `Papers.arxiv_2302_09013.unique_fiberOutCoord`, `Papers.arxiv_2302_09013.fiberOutDeg`,
  `Papers.arxiv_2302_09013.fiber_lemma3_4`, `Papers.arxiv_2302_09013.fiber_lemma3_6`

## Source correspondence

- Section 3 & Section 4.1 (`main.tex:563-568, 846-972`, Section 4.5 `main.tex:1370-1375`).

## Formalization Notes

None in the results proved in this module.
-/

public section

namespace Papers.arxiv_2302_09013

open Finset ProbabilityTheory
open scoped BigOperators

/-! ### 1. Fiber-Robust Pisier's Inequality and 1D Parseval Bound -/

section FiberRobustPisier

/-- Fiber-anchored gradient kernel summing over coordinates `i` where `x i = anchor i x` and
evaluating the nonzero Fourier modes of `c ↦ f (coordUpdate x i c) - f x`. -/
noncomputable def fiberPisierKernel {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (f : Hypergrid m → ℂ) (anchor : ∀ i : ι, Hypergrid m → ZMod (m i))
    (x y : Hypergrid m) : ℂ :=
  ∑ i : ι, (if x i = anchor i x then (1 : ℂ) else 0) *
    ∑ a ∈ univ.filter (fun a : ZMod (m i) ↦ a ≠ 0), ZMod.stdAddChar (-a * y i) *
      ∑ c : ZMod (m i), ZMod.stdAddChar (a * c) * (f (coordUpdate x i c) - f x)

/-- Definitional formula for `fiberPisierKernel`. -/
lemma fiberPisierKernel_def {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (f : Hypergrid m → ℂ) (anchor : ∀ i : ι, Hypergrid m → ZMod (m i))
    (x y : Hypergrid m) :
    fiberPisierKernel f anchor x y =
      ∑ i : ι, (if x i = anchor i x then (1 : ℂ) else 0) *
        ∑ a ∈ univ.filter (fun a : ZMod (m i) ↦ a ≠ 0), ZMod.stdAddChar (-a * y i) *
          ∑ c : ZMod (m i), ZMod.stdAddChar (a * c) * (f (coordUpdate x i c) - f x) := by rfl

private lemma expectUniformC_prod_hypergrid {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (h : ∀ j : ι, ZMod (m j) → ℂ) :
    expectUniformC (fun y : Hypergrid m ↦ ∏ j : ι, h j (y j)) =
      ∏ j : ι, expectUniformC (h j) := by
  rw [expectUniformC_def, card_hypergrid, Nat.cast_prod, ← Finset.prod_inv_distrib,
    ← Fintype.prod_sum fun j b ↦ h j b, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [expectUniformC_def, ZMod.card]

private lemma expectUniformC_stdAddChar_mul {L : ℕ} [NeZero L] (k : ZMod L) :
    expectUniformC (fun a : ZMod L ↦ ZMod.stdAddChar (k * a)) = if k = 0 then 1 else 0 := by
  rw [expectUniformC_def, sum_stdAddChar_mul, ZMod.card]
  split_ifs
  · exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne L))
  · simp

private lemma expectUniformC_coord {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (i : ι) (h : ZMod (m i) → ℂ) :
    expectUniformC (fun y : Hypergrid m ↦ h (y i)) = expectUniformC h := by
  let Y (k : ι) (yk : ZMod (m k)) : ℂ := if hki : k = i then h (hki ▸ yk) else 1
  have hfun : (fun y : Hypergrid m ↦ h (y i)) = fun y ↦ ∏ k : ι, Y k (y k) := funext fun y ↦ by
    rw [Finset.prod_eq_single i (fun _ _ hk ↦ dite_eq_right hk)
      (fun hi ↦ absurd (mem_univ i) hi), dite_eq_left rfl]
  rw [hfun, expectUniformC_prod_hypergrid, ← Finset.mul_prod_erase univ _ (mem_univ i),
    Finset.prod_eq_one fun _ hk ↦ by simp [Y, Finset.ne_of_mem_erase hk], mul_one]; simp [Y]

private lemma expectUniformC_interp_y_inv_coordUpdate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (g : Hypergrid m → ℂ) (i : ι) {a : ZMod (m i)} (ha : a ≠ 0) (x : Hypergrid m)
    (c : ZMod (m i)) :
    expectUniformC (fun y : Hypergrid m ↦
        starRingEnd ℂ (interpOp t ht0 ht1 g (coordUpdate x i c) y) * ZMod.stdAddChar (-a * y i)) =
      expectUniformC (fun y : Hypergrid m ↦
        starRingEnd ℂ (interpOp t ht0 ht1 g x y) * ZMod.stdAddChar (-a * y i)) := by
  let fac (x' u : Hypergrid m) (j : ι) (yj : ZMod (m j)) : ℂ :=
    (if hji : j = i then ZMod.stdAddChar (-(hji ▸ a) * yj) else 1) *
      ((t : ℂ) * ZMod.stdAddChar (-(u j * x' j)) +
        ((1 - t : ℝ) : ℂ) * ZMod.stdAddChar (-(u j * yj)))
  have hformula (x' : Hypergrid m) :
      expectUniformC (fun y : Hypergrid m ↦
          starRingEnd ℂ (interpOp t ht0 ht1 g x' y) * ZMod.stdAddChar (-a * y i)) =
        ∑ u : Hypergrid m, starRingEnd ℂ (fourierCoeffHypergrid g u) *
          ∏ j : ι, expectUniformC (fac x' u j) := by
    have hrew (y : Hypergrid m) :
        starRingEnd ℂ (interpOp t ht0 ht1 g x' y) * ZMod.stdAddChar (-a * y i) =
          ∑ u : Hypergrid m, starRingEnd ℂ (fourierCoeffHypergrid g u) *
            ∏ j : ι, fac x' u j (y j) := by
      rw [interpOp_eq_fourier, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [map_mul, map_prod, map_add, Complex.conj_ofReal, conj_stdAddChar]
      have hch : ZMod.stdAddChar (-a * y i) =
          ∏ j : ι, if hji : j = i then ZMod.stdAddChar (-(hji ▸ a) * y j) else 1 := by
        rw [Finset.prod_eq_single i (fun _ _ hj ↦ dite_eq_right hj)
          (fun h ↦ absurd (mem_univ i) h), dite_eq_left rfl]
      rw [mul_assoc, hch, mul_comm (∏ _ : ι, _), ← Finset.prod_mul_distrib]
    simp_rw [hrew]; rw [expectUniformC_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [expectUniformC_const_mul, expectUniformC_prod_hypergrid]
  have hi_eval (x' u : Hypergrid m) : expectUniformC (fac x' u i) =
      ((1 - t : ℝ) : ℂ) * expectUniformC (fun yi ↦ ZMod.stdAddChar (-(a + u i) * yi)) := by
    have hsplit : fac x' u i = fun yi : ZMod (m i) ↦
        ((t : ℂ) * ZMod.stdAddChar (-(u i * x' i))) * ZMod.stdAddChar (-a * yi) +
        ((1 - t : ℝ) : ℂ) * ZMod.stdAddChar (-(a + u i) * yi) := funext fun yi ↦ by
      dsimp only [fac]; rw [dite_eq_left rfl, mul_add]
      have hadd : ZMod.stdAddChar (-a * yi) * ZMod.stdAddChar (-(u i * yi)) =
          ZMod.stdAddChar (-(a + u i) * yi) := by rw [← AddChar.map_add_eq_mul]; congr 1; ring
      rw [← hadd]; ring
    rw [hsplit, expectUniformC_add, expectUniformC_const_mul, expectUniformC_const_mul,
      expectUniformC_stdAddChar_mul, ite_eq_right_iff.mpr fun h ↦ absurd h (neg_ne_zero.mpr ha),
      mul_zero, zero_add]
  rw [hformula (coordUpdate x i c), hformula x]
  refine Finset.sum_congr rfl fun u _ ↦ congrArg _ ?_
  rw [← Finset.mul_prod_erase univ _ (mem_univ i), ← Finset.mul_prod_erase univ _ (mem_univ i),
    hi_eval, hi_eval]
  exact congrArg _ (Finset.prod_congr rfl fun j hj ↦ congrArg expectUniformC <| funext fun _ ↦
    by simp [fac, Finset.ne_of_mem_erase hj])

private lemma expectUniformC_fiber_pairing {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (f g : Hypergrid m → ℂ)
    {anchor : ∀ i : ι, Hypergrid m → ZMod (m i)}
    (hanchor : ∀ i x c, anchor i (coordUpdate x i c) = anchor i x) :
    expectUniformC (fun p : Hypergrid m × Hypergrid m ↦
        starRingEnd ℂ (interpOp t ht0 ht1 g p.1 p.2) * pisierGradTerm 0 f p.1 p.2) =
      expectUniformC (fun p : Hypergrid m × Hypergrid m ↦
        starRingEnd ℂ (interpOp t ht0 ht1 g p.1 p.2) * fiberPisierKernel f anchor p.1 p.2) := by
  have hexpL (x y : Hypergrid m) :
      starRingEnd ℂ (interpOp t ht0 ht1 g x y) * pisierGradTerm 0 f x y =
        ∑ i : ι, ∑ a ∈ univ.filter (fun a : ZMod (m i) ↦ a ≠ 0),
          (starRingEnd ℂ (interpOp t ht0 ht1 g x y) * ZMod.stdAddChar (-a * y i)) *
            (ZMod.stdAddChar (a * x i) * coordLaplacian i f x) := by
    rw [pisierGradTerm_def, degreeOp_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hexpR (x y : Hypergrid m) :
      starRingEnd ℂ (interpOp t ht0 ht1 g x y) * fiberPisierKernel f anchor x y =
        ∑ i : ι, ∑ a ∈ univ.filter (fun a : ZMod (m i) ↦ a ≠ 0),
          (starRingEnd ℂ (interpOp t ht0 ht1 g x y) * ZMod.stdAddChar (-a * y i)) *
            ((if x i = anchor i x then (1 : ℂ) else 0) *
              ∑ c : ZMod (m i), ZMod.stdAddChar (a * c) * (f (coordUpdate x i c) - f x)) := by
    rw [fiberPisierKernel_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [fun p : Hypergrid m × Hypergrid m ↦ hexpL p.1 p.2,
    fun p : Hypergrid m × Hypergrid m ↦ hexpR p.1 p.2, expectUniformC_sum, expectUniformC_prod]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a ha ↦ ?_
  have ha_ne : a ≠ 0 := (Finset.mem_filter.mp ha).2
  have hsum_char0 : ∑ c : ZMod (m i), ZMod.stdAddChar (a * c) = 0 := by
    rw [sum_stdAddChar_mul, ite_eq_right_iff.mpr fun h ↦ absurd h ha_ne]
  let S (x : Hypergrid m) : ℂ := expectUniformC fun y ↦
    starRingEnd ℂ (interpOp t ht0 ht1 g x y) * ZMod.stdAddChar (-a * y i)
  have hS_inv (x c) : S (coordUpdate x i c) = S x :=
    expectUniformC_interp_y_inv_coordUpdate ht0 ht1 g i ha_ne x c
  let H₁ (x : Hypergrid m) : ℂ := S x * (ZMod.stdAddChar (a * x i) * coordLaplacian i f x)
  let H₂ (x : Hypergrid m) : ℂ := S x * ((if x i = anchor i x then (1 : ℂ) else 0) *
    ∑ d : ZMod (m i), ZMod.stdAddChar (a * d) * (f (coordUpdate x i d) - f x))
  have hLHS_eq : expectUniformC (fun x : Hypergrid m ↦ expectUniformC fun y : Hypergrid m ↦
        (starRingEnd ℂ (interpOp t ht0 ht1 g x y) * ZMod.stdAddChar (-a * y i)) *
          (ZMod.stdAddChar (a * x i) * coordLaplacian i f x)) = expectUniformC H₁ :=
    congrArg expectUniformC (funext fun x ↦ expectUniformC_mul_const _ _)
  have hRHS_eq : expectUniformC (fun x : Hypergrid m ↦ expectUniformC fun y : Hypergrid m ↦
        (starRingEnd ℂ (interpOp t ht0 ht1 g x y) * ZMod.stdAddChar (-a * y i)) *
          ((if x i = anchor i x then (1 : ℂ) else 0) *
            ∑ c : ZMod (m i), ZMod.stdAddChar (a * c) * (f (coordUpdate x i c) - f x))) =
      expectUniformC H₂ :=
    congrArg expectUniformC (funext fun x ↦ expectUniformC_mul_const _ _)
  have havg (H : Hypergrid m → ℂ) : (m i : ℂ) * ∑ x : Hypergrid m, H x =
      ∑ x : Hypergrid m, ∑ c : ZMod (m i), H (coordUpdate x i c) := by
    let e : Hypergrid m × ZMod (m i) ≃ Hypergrid m × ZMod (m i) :=
      ⟨fun p ↦ (coordUpdate p.1 i p.2, p.1 i), fun p ↦ (coordUpdate p.1 i p.2, p.1 i),
        fun ⟨_, _⟩ ↦ by ext1 <;> simp, fun ⟨_, _⟩ ↦ by ext1 <;> simp⟩
    calc (m i : ℂ) * ∑ x : Hypergrid m, H x
        = ∑ p : Hypergrid m × ZMod (m i), H p.1 := by
          rw [Fintype.sum_prod_type]; simp [Finset.sum_const, ZMod.card, Finset.mul_sum]
      _ = ∑ p : Hypergrid m × ZMod (m i), H (e p).1 := (Equiv.sum_comp e fun p ↦ H p.1).symm
      _ = ∑ x : Hypergrid m, ∑ c : ZMod (m i), H (coordUpdate x i c) := Fintype.sum_prod_type _
  have hF₁ (x : Hypergrid m) : ∑ c : ZMod (m i), H₁ (coordUpdate x i c) =
      S x * ∑ c : ZMod (m i), ZMod.stdAddChar (a * c) * f (coordUpdate x i c) := by
    let avg := (m i : ℂ)⁻¹ * ∑ d : ZMod (m i), f (coordUpdate x i d)
    have ht (c) : H₁ (coordUpdate x i c) = S x *
        (ZMod.stdAddChar (a * c) * f (coordUpdate x i c) - avg * ZMod.stdAddChar (a * c)) := by
      dsimp only [H₁, avg]; rw [hS_inv, coordUpdate_same, coordLaplacian_def]
      simp only [coordUpdate_idem]; ring
    simp_rw [ht, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_char0,
      mul_zero, sub_zero]
  have hF₂ (x : Hypergrid m) : ∑ c : ZMod (m i), H₂ (coordUpdate x i c) =
      S x * ∑ d : ZMod (m i), ZMod.stdAddChar (a * d) * f (coordUpdate x i d) := by
    have hdrop (c) : ∑ d : ZMod (m i), ZMod.stdAddChar (a * d) *
          (f (coordUpdate (coordUpdate x i c) i d) - f (coordUpdate x i c)) =
        ∑ d : ZMod (m i), ZMod.stdAddChar (a * d) * f (coordUpdate x i d) := by
      simp_rw [coordUpdate_idem, mul_sub, Finset.sum_sub_distrib,
        mul_comm _ (f (coordUpdate x i c)), ← Finset.mul_sum, hsum_char0, mul_zero, sub_zero]
    have ht (c) : H₂ (coordUpdate x i c) = (if c = anchor i x then (1 : ℂ) else 0) *
        (S x * ∑ d : ZMod (m i), ZMod.stdAddChar (a * d) * f (coordUpdate x i d)) := by
      dsimp only [H₂]; rw [hS_inv, coordUpdate_same, hanchor, hdrop]; ring
    simp_rw [ht, ← Finset.sum_mul]; simp [Finset.sum_ite_eq']
  have hsum_eq : ∑ x : Hypergrid m, H₁ x = ∑ x : Hypergrid m, H₂ x := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne (m i)) : (m i : ℂ) ≠ 0)
    rw [havg H₁, havg H₂]; exact Finset.sum_congr rfl fun x _ ↦ (hF₁ x).trans (hF₂ x).symm
  rw [hLHS_eq, hRHS_eq, expectUniformC_def, expectUniformC_def, hsum_eq]

/-- Fiber-robust Pisier's inequality: bounds `‖f‖_s` by `3 log(2|ι| + 2)` times `‖K‖_s` for the
fiber-anchored kernel `fiberPisierKernel f anchor` whenever `anchor` is invariant along fibers. -/
theorem fiber_robust_pisier {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] {s : ℝ} (hs : 1 ≤ s) {f : Hypergrid m → ℂ}
    (hf0 : expectUniformC f = 0) {anchor : ∀ i : ι, Hypergrid m → ZMod (m i)}
    (hanchor : ∀ i x c, anchor i (coordUpdate x i c) = anchor i x) :
    lpNormUniform s f ≤ 3 * Real.log (2 * (Fintype.card ι : ℝ) + 2) *
      lpNormUniform s (fun p : Hypergrid m × Hypergrid m ↦ fiberPisierKernel f anchor p.1 p.2) := by
  let H : Hypergrid m × Hypergrid m → ℂ := fun p ↦ fiberPisierKernel f anchor p.1 p.2
  let n := Fintype.card ι
  let ρ : ℝ := 1 - 1 / (2 * (n : ℝ) + 2)
  have hden_pos : (0 : ℝ) < 2 * (n : ℝ) + 2 := by positivity
  have hρ_half : 1 / 2 ≤ ρ := by
    have : 1 / (2 * (n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    dsimp only [ρ]; linarith
  have hρ0 : 0 ≤ ρ := le_trans (by norm_num) hρ_half
  have hρ_lt1 : ρ < 1 := by dsimp only [ρ]; linarith [one_div_pos.mpr hden_pos]
  let T := noiseOp ρ hρ0 hρ_lt1.le f
  have h3_le : (1 / 3 : ℝ) ≤ (2 * ρ - 1) ^ n := by
    rw [show 2 * ρ - 1 = (n : ℝ) / ((n : ℝ) + 1) by dsimp only [ρ]; field_simp [hden_pos.ne']; ring]
    rcases Nat.eq_zero_or_pos n with hn0 | hn
    · rw [hn0]; norm_num
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hle : 1 + 1 / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by
        linarith [Real.add_one_le_exp (1 / (n : ℝ))]
      have hpow : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 :=
        (pow_le_pow_left₀ (by positivity) hle n).trans_eq
          (by rw [← Real.exp_nat_mul, mul_one_div_cancel hn_pos.ne'])
      rw [show (n : ℝ) / ((n : ℝ) + 1) = (1 + 1 / (n : ℝ))⁻¹ by field_simp [hn_pos.ne'],
        inv_pow, ← one_div]
      exact one_div_le_one_div_of_le (by positivity)
        (hpow.trans (lt_trans Real.exp_one_lt_d9 (by norm_num)).le)
  have hnorm_T : (1 / 3 : ℝ) * lpNormUniform s f ≤ lpNormUniform s T :=
    (mul_le_mul_of_nonneg_right h3_le (lpNormUniform_nonneg s f)).trans
      (lpNormUniform_le_noiseOp hρ0 hρ_lt1.le hρ_half hs f)
  have hlog_nn : 0 ≤ Real.log (2 * (n : ℝ) + 2) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  rcases eq_or_lt_of_le (lpNormUniform_nonneg s T) with hT0 | hTpos
  · rw [le_antisymm (by linarith) (lpNormUniform_nonneg s f)]
    exact mul_nonneg (mul_nonneg (by norm_num) hlog_nn) (lpNormUniform_nonneg s H)
  · have hwitness : ∃ g : Hypergrid m → ℂ, innerUniform T g = (lpNormUniform s T : ℂ) ∧
        ∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
          ‖expectUniformC (fun p : Hypergrid m × Hypergrid m ↦
            starRingEnd ℂ (interpOp t ht0 ht1 g p.1 p.2) * H p)‖ ≤ lpNormUniform s H := by
      rcases hs.eq_or_lt with rfl | hs_gt1
      · obtain ⟨g, hg_inf, hg_inn⟩ := exists_norm_le_one_innerUniform_eq_lpNormUniform_one T
        refine ⟨g, hg_inn, fun t ht0 ht1 ↦ (norm_expectUniformC_le _).trans ?_⟩
        rw [lpNormUniform_one]
        exact expectPMF_mono _ fun p ↦ by
          rw [norm_mul, RCLike.norm_conj]
          exact mul_le_of_le_one_left (norm_nonneg _) (norm_interpOp_le ht0 ht1 hg_inf p.1 p.2)
      · have hpq := Real.HolderConjugate.conjExponent hs_gt1
        obtain ⟨g, hg_q, hg_inn⟩ := exists_lpNormUniform_eq_one_innerUniform_eq hpq hTpos
        refine ⟨g, hg_inn, fun t ht0 ht1 ↦ ?_⟩
        have hh := norm_expectUniformC_mul_le hpq.symm
          (fun p : Hypergrid m × Hypergrid m ↦ starRingEnd ℂ (interpOp t ht0 ht1 g p.1 p.2)) H
        rw [lpNormUniform_conj] at hh
        exact hh.trans ((mul_le_mul_of_nonneg_right
          ((lpNormUniform_interpOp_le ht0 ht1 hpq.symm.lt.le g).trans_eq hg_q)
          (lpNormUniform_nonneg s H)).trans (one_mul _).le)
    obtain ⟨g, hg_inn, hg_bound⟩ := hwitness
    let coeff (u : Hypergrid m) : ℝ := (freqWeight u : ℝ) *
      (fourierCoeffHypergrid f u * starRingEnd ℂ (fourierCoeffHypergrid g u)).re
    let P (t : ℝ) : ℝ :=
      ∑ u ∈ univ.filter (fun u : Hypergrid m ↦ u ≠ 0), coeff u * t ^ (freqWeight u - 1)
    have hT_eq_int : lpNormUniform s T = ∫ t in (0 : ℝ)..ρ, P t := by
      have hT_sum : (lpNormUniform s T : ℂ) =
          ∑ u ∈ univ.filter (fun u : Hypergrid m ↦ u ≠ 0), (ρ : ℂ) ^ (freqWeight u) *
            fourierCoeffHypergrid f u * starRingEnd ℂ (fourierCoeffHypergrid g u) := by
        rw [← hg_inn, innerUniform_eq_sum_fourierCoeffHypergrid, Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [show fourierCoeffHypergrid T u = _ from
          fourierCoeffHypergrid_noiseOp ρ hρ0 hρ_lt1.le f u]
        by_cases hu0 : u = 0
        · subst hu0; simp [hf0]
        · simp [hu0, mul_assoc]
      have hre := congrArg Complex.re hT_sum
      rw [Complex.ofReal_re, Complex.re_sum] at hre
      have hP_sum : ∫ t in (0 : ℝ)..ρ, P t =
          ∑ u ∈ univ.filter (fun u : Hypergrid m ↦ u ≠ 0),
            ∫ t in (0 : ℝ)..ρ, coeff u * t ^ (freqWeight u - 1) :=
        intervalIntegral.integral_finsetSum fun _ _ ↦
          (continuous_const.mul (continuous_pow _)).intervalIntegrable 0 ρ
      rw [hre, hP_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hw_pos : 0 < freqWeight u := freqWeight_pos_iff.mpr (Finset.mem_filter.mp hu).2
      have hw_sub : freqWeight u - 1 + 1 = freqWeight u := Nat.sub_add_cancel hw_pos
      have hcast : ((freqWeight u - 1 : ℕ) : ℝ) + 1 = (freqWeight u : ℝ) := by exact_mod_cast hw_sub
      rw [intervalIntegral.integral_const_mul, integral_pow, hw_sub, zero_pow hw_pos.ne', sub_zero,
        hcast, mul_assoc, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
      dsimp only [coeff]; field_simp [(Nat.cast_pos.mpr hw_pos).ne']
    have hP_le (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) ρ) : P t ≤ (1 - t)⁻¹ * lpNormUniform s H := by
      have ht_lt1 : t < 1 := ht.2.trans_lt hρ_lt1
      have hP_eq : P t = (((1 - t : ℝ) : ℂ)⁻¹ *
          expectUniformC (fun p : Hypergrid m × Hypergrid m ↦
            starRingEnd ℂ (interpOp t ht.1 ht_lt1.le g p.1 p.2) *
              pisierGradTerm 0 f p.1 p.2)).re := by
        rw [← congrArg Complex.re (pisier_subpart ht.1 ht_lt1 0 f g), Complex.re_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [zero_add, Real.rpow_one, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
          mul_assoc (↑(t ^ (freqWeight u - 1) * (freqWeight u : ℝ))) (fourierCoeffHypergrid f u),
          Complex.re_ofReal_mul]; dsimp only [coeff]; ring
      rw [hP_eq, expectUniformC_fiber_pairing ht.1 ht_lt1.le f g hanchor,
        ← Complex.ofReal_inv, Complex.re_ofReal_mul]
      exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (hg_bound t ht.1 ht_lt1.le))
        (inv_nonneg.mpr (sub_pos.mpr ht_lt1).le)
    have hR_cont : ContinuousOn (fun t : ℝ ↦ (1 - t)⁻¹ * lpNormUniform s H) (Set.Icc 0 ρ) :=
      (ContinuousOn.inv₀ (continuous_const.sub continuous_id).continuousOn fun _ ht ↦
        sub_ne_zero.mpr (by dsimp; linarith [ht.2, hρ_lt1])).mul continuousOn_const
    have hP_int : IntervalIntegrable P MeasureTheory.volume 0 ρ :=
      (continuous_finsetSum _ fun _ _ ↦
        continuous_const.mul (continuous_pow _)).intervalIntegrable 0 ρ
    have hR_int : IntervalIntegrable (fun t : ℝ ↦ (1 - t)⁻¹ * lpNormUniform s H)
        MeasureTheory.volume 0 ρ := hR_cont.intervalIntegrable_of_Icc hρ0
    have hint := intervalIntegral.integral_mono_on hρ0 hP_int hR_int hP_le
    have hlog_eq : ∫ t in (0 : ℝ)..ρ, (1 - t)⁻¹ = Real.log (2 * (n : ℝ) + 2) := by
      change ∫ t in (0 : ℝ)..ρ, (fun x : ℝ ↦ x⁻¹) (1 - t) = Real.log (2 * (n : ℝ) + 2)
      rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x⁻¹) 1, sub_zero,
        integral_inv_of_pos (by dsimp only [ρ]; positivity) (by norm_num)]
      dsimp only [ρ]
      rw [show 1 - (1 - 1 / (2 * (n : ℝ) + 2)) = 1 / (2 * (n : ℝ) + 2) by ring, one_div_one_div]
    rw [← hT_eq_int, intervalIntegral.integral_mul_const, hlog_eq] at hint; linarith

/-- Second-moment 1D-Parseval bound on the `y`-expectation of `‖fiberPisierKernel‖` at a vertex
`x : Hypergrid m` for real-valued `f`. -/
theorem expectPMF_y_norm_fiberPisierKernel_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] (f : Hypergrid m → ℝ)
    (anchor : ∀ i : ι, Hypergrid m → ZMod (m i)) (x : Hypergrid m) :
    expectPMF (uniformPMF (Hypergrid m))
        (fun y ↦ ‖fiberPisierKernel (fun z ↦ (f z : ℂ)) anchor x y‖) ≤
      √(∑ i : ι, if x i = anchor i x then
        (m i : ℝ) * ∑ c : ZMod (m i), (f (coordUpdate x i c) - f x) ^ 2 else 0) := by
  classical
  let U := uniformPMF (Hypergrid m)
  let c (i : ι) (a : ZMod (m i)) : ℂ :=
    ∑ k : ZMod (m i), ZMod.stdAddChar (a * k) * (((f (coordUpdate x i k) : ℂ) - (f x : ℂ)))
  let X (i : ι) (yi : ZMod (m i)) : ℂ := (if x i = anchor i x then (1 : ℂ) else 0) *
    ∑ a ∈ univ.filter (fun a : ZMod (m i) ↦ a ≠ 0), ZMod.stdAddChar (-a * yi) * c i a
  simp_rw [show ∀ y : Hypergrid m,
    fiberPisierKernel (fun z ↦ (f z : ℂ)) anchor x y = ∑ i : ι, X i (y i) from
    fun y ↦ by rw [fiberPisierKernel_def]]
  have hjensen : (expectPMF U (fun y ↦ ‖∑ i : ι, X i (y i)‖)) ^ 2 ≤
      expectPMF U (fun y ↦ ‖∑ i : ι, X i (y i)‖ ^ 2) := by
    have hj := Real.inner_le_weight_mul_Lp_of_nonneg (s := univ) (p := 2) (by norm_num)
      U.toProbDist (fun y ↦ ‖∑ i : ι, X i (y i)‖)
      (fun y ↦ U.toProbDist_nonneg y) (fun _ ↦ norm_nonneg _)
    rw [U.isProbDist_toProbDist.sum_eq_one, Real.one_rpow, one_mul] at hj
    have hj2 : expectPMF U (fun y ↦ ‖∑ i : ι, X i (y i)‖) ≤
        (expectPMF U (fun y ↦ ‖∑ i : ι, X i (y i)‖ ^ (2 : ℝ))) ^ (1 / 2 : ℝ) := by
      simpa [expectPMF_def, one_div] using hj
    refine (pow_le_pow_left₀ (expectPMF_nonneg _ fun _ ↦ norm_nonneg _) hj2 2).trans_eq ?_
    simp_rw [Real.rpow_two]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (expectPMF_nonneg _ fun _ ↦ sq_nonneg _)]; norm_num
  have hX_mean (i : ι) : expectUniformC (fun yi : ZMod (m i) ↦ X i yi) = 0 := by
    dsimp only [X]; rw [expectUniformC_const_mul, expectUniformC_sum]
    rw [Finset.sum_eq_zero fun a ha ↦ by
      rw [expectUniformC_mul_const, expectUniformC_stdAddChar_mul,
        ite_eq_right_iff.mpr fun h ↦ absurd h (neg_ne_zero.mpr (Finset.mem_filter.mp ha).2),
        zero_mul], mul_zero]
  have hcross {i j : ι} (hij : i ≠ j) :
      expectUniformC (fun y : Hypergrid m ↦ X i (y i) * starRingEnd ℂ (X j (y j))) = 0 := by
    let Y (k : ι) (yk : ZMod (m k)) : ℂ := if hki : k = i then X i (hki ▸ yk)
      else if hkj : k = j then starRingEnd ℂ (X j (hkj ▸ yk)) else 1
    have hfun : (fun y : Hypergrid m ↦ X i (y i) * starRingEnd ℂ (X j (y j))) =
        fun y ↦ ∏ k : ι, Y k (y k) := funext fun y ↦ by
      rw [← Finset.mul_prod_erase univ _ (mem_univ i),
        ← Finset.mul_prod_erase (univ.erase i) _ (Finset.mem_erase.mpr ⟨hij.symm, mem_univ j⟩),
        Finset.prod_eq_one fun k hk ↦ by
          simp [Y, Finset.ne_of_mem_erase hk, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)],
        mul_one]; simp [Y, hij.symm]
    rw [hfun, expectUniformC_prod_hypergrid, ← Finset.mul_prod_erase univ _ (mem_univ i),
      show expectUniformC (Y i) = 0 by simpa [Y] using hX_mean i, zero_mul]
  have hdiag (i : ι) :
      expectUniformC (fun y : Hypergrid m ↦ X i (y i) * starRingEnd ℂ (X i (y i))) =
        (if x i = anchor i x then (1 : ℂ) else 0) *
          ∑ a ∈ univ.filter (fun a : ZMod (m i) ↦ a ≠ 0), (‖c i a‖ ^ 2 : ℂ) := by
    rw [expectUniformC_coord i (fun z ↦ X i z * starRingEnd ℂ (X i z))]
    let w : ℂ := if x i = anchor i x then 1 else 0
    have hw_sq : w * starRingEnd ℂ w = w := by dsimp [w]; split_ifs <;> simp
    have hexp (z : ZMod (m i)) : X i z * starRingEnd ℂ (X i z) =
        w * ∑ a ∈ univ.filter (fun a : ZMod (m i) ↦ a ≠ 0),
          ∑ b ∈ univ.filter (fun b : ZMod (m i) ↦ b ≠ 0),
            (c i a * starRingEnd ℂ (c i b)) * ZMod.stdAddChar ((b - a) * z) := by
      dsimp only [X]
      rw [map_mul, mul_mul_mul_comm, show (if x i = anchor i x then (1 : ℂ) else 0) *
        starRingEnd ℂ (if x i = anchor i x then (1 : ℂ) else 0) = w from hw_sq, map_sum,
        Finset.sum_mul_sum]
      refine congrArg (w * ·) (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_)
      rw [(starRingEnd ℂ).map_mul, conj_stdAddChar]
      have hch : ZMod.stdAddChar (-a * z) * ZMod.stdAddChar (-(-b * z)) =
          ZMod.stdAddChar ((b - a) * z) := by rw [← AddChar.map_add_eq_mul]; congr 1; ring
      rw [← hch]; ring
    simp_rw [hexp]; rw [expectUniformC_const_mul, expectUniformC_sum]
    refine congrArg (w * ·) (Finset.sum_congr rfl fun a ha ↦ ?_)
    rw [expectUniformC_sum]; simp_rw [expectUniformC_const_mul, expectUniformC_stdAddChar_mul]
    rw [Finset.sum_eq_single a (fun _ _ hba ↦ by simp [sub_ne_zero.mpr hba])
      (fun ha' ↦ absurd ha ha')]
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hparseval : expectPMF U (fun y ↦ ‖∑ i : ι, X i (y i)‖ ^ 2) =
      ∑ i : ι, if x i = anchor i x then
        ∑ a ∈ univ.filter (fun a : ZMod (m i) ↦ a ≠ 0), ‖c i a‖ ^ 2 else 0 := by
    have hC : expectUniformC (fun y : Hypergrid m ↦ ((‖∑ i : ι, X i (y i)‖ ^ 2 : ℝ) : ℂ)) =
        ∑ i : ι, (if x i = anchor i x then (1 : ℂ) else 0) *
          ∑ a ∈ univ.filter (fun a : ZMod (m i) ↦ a ≠ 0), (‖c i a‖ ^ 2 : ℂ) := by
      have hnormSq (y : Hypergrid m) : ((‖∑ i : ι, X i (y i)‖ ^ 2 : ℝ) : ℂ) =
          ∑ i : ι, ∑ j : ι, X i (y i) * starRingEnd ℂ (X j (y j)) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm,
          Finset.sum_mul, map_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      simp_rw [hnormSq]; rw [expectUniformC_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [expectUniformC_sum, Finset.sum_eq_single i (fun _ _ hji ↦ hcross hji.symm)
          (fun hi ↦ absurd (mem_univ i) hi)]; exact hdiag i
    have hre := congrArg Complex.re hC
    rw [expectUniformC_ofReal, Complex.ofReal_re, Complex.re_sum] at hre
    exact hre.trans (Finset.sum_congr rfl fun i _ ↦ by
      by_cases hanc : x i = anchor i x <;> simp [hanc, Complex.re_sum, ← Complex.ofReal_pow])
  have h1d (i : ι) : ∑ a ∈ univ.filter (fun a : ZMod (m i) ↦ a ≠ 0), ‖c i a‖ ^ 2 ≤
      (m i : ℝ) * ∑ k : ZMod (m i), (f (coordUpdate x i k) - f x) ^ 2 := by
    let g : ZMod (m i) → ℂ := fun k ↦ (f (coordUpdate x i k) : ℂ) - (f x : ℂ)
    have hc_dft (a : ZMod (m i)) : c i a = ZMod.dft g (-a) := by
      rw [ZMod.dft_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [g, mul_comm]
    calc ∑ a ∈ univ.filter (fun a : ZMod (m i) ↦ a ≠ 0), ‖c i a‖ ^ 2
        ≤ ∑ a : ZMod (m i), ‖c i a‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
      _ = ∑ a : ZMod (m i), ‖ZMod.dft g (-a)‖ ^ 2 := Finset.sum_congr rfl fun a _ ↦ by rw [hc_dft]
      _ = ∑ a : ZMod (m i), ‖ZMod.dft g a‖ ^ 2 :=
          Fintype.sum_equiv (Equiv.neg (ZMod (m i))) _ _ fun _ ↦ rfl
      _ = (m i : ℝ) * ∑ k : ZMod (m i), ‖g k‖ ^ 2 := ZMod.sum_norm_dft_sq_eq g
      _ = (m i : ℝ) * ∑ k : ZMod (m i), (f (coordUpdate x i k) - f x) ^ 2 :=
          congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
            simp only [g, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs])
  exact Real.le_sqrt_of_sq_le (hjensen.trans (hparseval.le.trans (Finset.sum_le_sum fun i _ ↦ by
    split_ifs <;> [exact h1d i; exact le_rfl])))

end FiberRobustPisier

/-! ### 2. Clean Scale-`κ` Fibers and Hypergraph Fiber-Peeling -/

section CleanScaleFibers

/-- Predicate that the coordinate-`i` fiber of `x` contains at least one uneven edge of
`hypergridGraph K`. -/
def isUnevenFiber {ι_K : Type*} [DecidableEq ι_K] {K : ι_K → ℕ}
    (m_max : ℕ) (ℓ : PMF (Hypergrid K)) (i : ι_K) (x : Hypergrid K) : Prop :=
  ∃ a b : ZMod (K i), a ≠ b ∧ isUnevenEdge m_max ℓ (coordUpdate x i a) (coordUpdate x i b)

/-- Characterization of `isUnevenFiber`. -/
lemma isUnevenFiber_iff {ι_K : Type*} [DecidableEq ι_K] {K : ι_K → ℕ}
    {m_max : ℕ} {ℓ : PMF (Hypergrid K)} {i : ι_K} {x : Hypergrid K} :
    isUnevenFiber m_max ℓ i x ↔
      ∃ a b : ZMod (K i), a ≠ b ∧
        isUnevenEdge m_max ℓ (coordUpdate x i a) (coordUpdate x i b) := by rfl

/-- `isUnevenFiber` depends only on the coordinate-`i` fiber of `x`. -/
@[simp]
lemma isUnevenFiber_coordUpdate {ι_K : Type*} [DecidableEq ι_K] {K : ι_K → ℕ}
    (m_max : ℕ) (ℓ : PMF (Hypergrid K)) (i : ι_K) (x : Hypergrid K) (c : ZMod (K i)) :
    isUnevenFiber m_max ℓ i (coordUpdate x i c) ↔ isUnevenFiber m_max ℓ i x := by
  simp only [isUnevenFiber_iff, coordUpdate_idem]

/-- Predicate that the coordinate-`i` fiber of `x` is a clean scale-`κ` fiber: `1 ≤ κ`, no uneven
edges on the fiber, at least one scale-`κ` edge, and all fiber edge weights at most
`m_max ^ (-κ + 1)`. -/
def isCleanScaleFiber {ι_K : Type*} [DecidableEq ι_K] {K : ι_K → ℕ}
    (m_max : ℕ) (ℓ : PMF (Hypergrid K)) (κ : ℕ) (i : ι_K) (x : Hypergrid K) : Prop :=
  1 ≤ κ ∧ ¬ isUnevenFiber m_max ℓ i x ∧
    (∃ a b : ZMod (K i), a ≠ b ∧
      isScaleEdge m_max ℓ κ (coordUpdate x i a) (coordUpdate x i b)) ∧
    (∀ a b : ZMod (K i), a ≠ b →
      edgeWeight ℓ (coordUpdate x i a) (coordUpdate x i b) ≤ (m_max : ℝ) ^ (-(κ : ℤ) + 1))

/-- Characterization of `isCleanScaleFiber`. -/
lemma isCleanScaleFiber_iff {ι_K : Type*} [DecidableEq ι_K] {K : ι_K → ℕ}
    {m_max : ℕ} {ℓ : PMF (Hypergrid K)} {κ : ℕ} {i : ι_K} {x : Hypergrid K} :
    isCleanScaleFiber m_max ℓ κ i x ↔
      1 ≤ κ ∧ ¬ isUnevenFiber m_max ℓ i x ∧
        (∃ a b : ZMod (K i), a ≠ b ∧
          isScaleEdge m_max ℓ κ (coordUpdate x i a) (coordUpdate x i b)) ∧
        (∀ a b : ZMod (K i), a ≠ b →
          edgeWeight ℓ (coordUpdate x i a) (coordUpdate x i b) ≤
            (m_max : ℝ) ^ (-(κ : ℤ) + 1)) := by rfl

/-- `isCleanScaleFiber` depends only on the coordinate-`i` fiber of `x`. -/
@[simp]
lemma isCleanScaleFiber_coordUpdate {ι_K : Type*} [DecidableEq ι_K] {K : ι_K → ℕ}
    (m_max : ℕ) (ℓ : PMF (Hypergrid K)) (κ : ℕ) (i : ι_K) (x : Hypergrid K) (c : ZMod (K i)) :
    isCleanScaleFiber m_max ℓ κ i (coordUpdate x i c) ↔ isCleanScaleFiber m_max ℓ κ i x := by
  simp only [isCleanScaleFiber_iff, isUnevenFiber_coordUpdate, coordUpdate_idem]

/-- Uniqueness of the clean scale `κ` on a coordinate fiber. -/
lemma scale_eq_of_isCleanScaleFiber {ι_K : Type*} [DecidableEq ι_K] {K : ι_K → ℕ}
    {m_max : ℕ} {ℓ : PMF (Hypergrid K)} {κ₁ κ₂ : ℕ} {i : ι_K} {x : Hypergrid K}
    (h₁ : isCleanScaleFiber m_max ℓ κ₁ i x) (h₂ : isCleanScaleFiber m_max ℓ κ₂ i x) :
    κ₁ = κ₂ := by
  have haux {k₁ k₂ : ℕ} (hk₁ : isCleanScaleFiber m_max ℓ k₁ i x)
      (hk₂ : isCleanScaleFiber m_max ℓ k₂ i x) (hlt : k₁ < k₂) : False := by
    rcases hk₁ with ⟨_, _, ⟨a, b, hab, hsc⟩, _⟩
    have hlow := (isScaleEdge_iff.mp hsc).2.2.1; have hhigh := hk₂.2.2.2 a b hab
    rcases Nat.eq_zero_or_pos m_max with rfl | hm_pos
    · rw [Nat.cast_zero, zero_zpow _ (by omega)] at hlow hhigh; linarith
    · have := zpow_le_zpow_right₀ (by exact_mod_cast hm_pos : (1 : ℝ) ≤ m_max)
        (by omega : -(k₂ : ℤ) + 1 ≤ -(k₁ : ℤ)); linarith
  rcases lt_trichotomy κ₁ κ₂ with h | rfl | h
  · exact absurd h (haux h₁ h₂)
  · rfl
  · exact absurd h (haux h₂ h₁)

/-- Every non-uneven, non-constant coordinate fiber belongs to a unique clean scale `κ ≥ 1`
whenever `2 ≤ m_max`. -/
theorem existsUnique_isCleanScaleFiber_of_not_uneven_of_ne {ι_K : Type*} [DecidableEq ι_K]
    {K : ι_K → ℕ} {m_max : ℕ} (hm : 2 ≤ m_max) {ℓ : PMF (Hypergrid K)}
    {i : ι_K} [NeZero (K i)] {x : Hypergrid K} (hnot : ¬ isUnevenFiber m_max ℓ i x)
    {a b : ZMod (K i)}
    (hne : ℓ.toProbDist (coordUpdate x i a) ≠ ℓ.toProbDist (coordUpdate x i b)) :
    ∃! κ : ℕ, isCleanScaleFiber m_max ℓ κ i x := by
  classical
  let P : Finset (ZMod (K i) × ZMod (K i)) := univ.filter fun p ↦ p.1 ≠ p.2 ∧
    ℓ.toProbDist (coordUpdate x i p.1) ≠ ℓ.toProbDist (coordUpdate x i p.2)
  obtain ⟨p₀, hp₀_mem, hp₀_max⟩ := Finset.exists_max_image P
    (fun p ↦ edgeWeight ℓ (coordUpdate x i p.1) (coordUpdate x i p.2))
    ⟨(a, b), mem_filter.mpr ⟨mem_univ _, fun h ↦ hne (by dsimp at h; rw [h]), hne⟩⟩
  rw [mem_filter] at hp₀_mem
  have hadj : (hypergridGraph K).Adj (coordUpdate x i p₀.1) (coordUpdate x i p₀.2) := by
    rw [show coordUpdate x i p₀.2 = coordUpdate (coordUpdate x i p₀.1) i p₀.2 by simp,
      hypergridGraph_adj_coordUpdate_iff]
    simpa using hp₀_mem.2.1
  have hw_lt : edgeWeight ℓ (coordUpdate x i p₀.1) (coordUpdate x i p₀.2) <
      (m_max : ℝ) / ((m_max : ℝ) + 1) := by
    by_contra hge; push Not at hge
    exact hnot ⟨p₀.1, p₀.2, hp₀_mem.2.1, isUnevenEdge_iff.mpr ⟨hadj, hp₀_mem.2.2, hge⟩⟩
  obtain ⟨κ, hκ_sc, _⟩ :=
    existsUnique_scale_of_isEvenEdge hm (isEvenEdge_iff.mpr ⟨hadj, hp₀_mem.2.2, hw_lt⟩)
  have hκ_sc' := isScaleEdge_iff.mp hκ_sc
  have hcl : isCleanScaleFiber m_max ℓ κ i x := ⟨hκ_sc'.1, hnot,
    ⟨p₀.1, p₀.2, hp₀_mem.2.1, hκ_sc⟩, fun c d hcd ↦ by
      by_cases hprob : ℓ.toProbDist (coordUpdate x i c) = ℓ.toProbDist (coordUpdate x i d)
      · rw [edgeWeight_def, hprob, sub_self, abs_zero, zero_div]; positivity
      · exact (hp₀_max (c, d) (mem_filter.mpr ⟨mem_univ _, hcd, hprob⟩)).trans hκ_sc'.2.2.2⟩
  exact ⟨κ, hcl, fun _ hκ' ↦ scale_eq_of_isCleanScaleFiber hκ' hcl⟩

/-- Any vertex on a clean scale-`κ` fiber has strictly positive probability under `ℓ`. -/
lemma pos_of_isCleanScaleFiber {ι_K : Type*} [DecidableEq ι_K] {K : ι_K → ℕ}
    {m_max : ℕ} {ℓ : PMF (Hypergrid K)} {κ : ℕ} {i : ι_K} {x : Hypergrid K}
    (h : isCleanScaleFiber m_max ℓ κ i x) : 0 < ℓ.toProbDist x := by
  rcases h with ⟨_, hnot, ⟨a, _, _, hsc⟩, _⟩
  obtain ⟨ha_pos, _⟩ := pos_of_isEvenEdge (isScaleEdge_iff.mp hsc).2.1
  by_cases hxa : x i = a
  · rwa [← coordUpdate_eq_self x i, hxa]
  · rcases (ℓ.toProbDist_nonneg x).eq_or_lt with hx0 | hxpos
    · exfalso; refine hnot ⟨a, x i, fun hax ↦ hxa hax.symm, isUnevenEdge_iff.mpr ⟨?_, ?_, ?_⟩⟩
      · rw [coordUpdate_eq_self]; exact ((hypergridGraph_adj_coordUpdate_iff x i a).mpr hxa).symm
      · rw [coordUpdate_eq_self, ← hx0]; exact ha_pos.ne'
      · rw [edgeWeight_def, coordUpdate_eq_self, ← hx0, sub_zero, abs_of_pos ha_pos,
          max_eq_left ha_pos.le, div_self ha_pos.ne']
        exact (div_lt_one (by positivity : (0 : ℝ) < (m_max : ℝ) + 1)).mpr (by linarith) |>.le
    · exact hxpos

/-- Along any clean scale-`κ` fiber `i`, `ℓ(x) ≤ (m_max + 1) * ℓ(x^{(i) → c})` for every `c`. -/
theorem prob_le_mul_of_isCleanScaleFiber {ι_K : Type*} [DecidableEq ι_K] {K : ι_K → ℕ}
    {m_max : ℕ} {ℓ : PMF (Hypergrid K)} {κ : ℕ} {i : ι_K} {x : Hypergrid K}
    (h : isCleanScaleFiber m_max ℓ κ i x) (c : ZMod (K i)) :
    ℓ.toProbDist x ≤ ((m_max : ℝ) + 1) * ℓ.toProbDist (coordUpdate x i c) := by
  have hx_nn := ℓ.toProbDist_nonneg x; have hw_nn := ℓ.toProbDist_nonneg (coordUpdate x i c)
  have hm_nn : (0 : ℝ) ≤ m_max := Nat.cast_nonneg m_max
  by_cases hxc : x i = c
  · rw [show coordUpdate x i c = x by rw [← hxc, coordUpdate_eq_self]]; nlinarith
  · rcases le_or_gt (ℓ.toProbDist x) (ℓ.toProbDist (coordUpdate x i c)) with hle | hgt
    · nlinarith
    · have hnu : ¬ isUnevenEdge m_max ℓ (coordUpdate x i (x i)) (coordUpdate x i c) :=
        fun hu ↦ h.2.1 ⟨x i, c, hxc, hu⟩
      rw [coordUpdate_eq_self, isUnevenEdge_iff, not_and_or, not_and_or] at hnu
      rcases hnu with hna | hne | hlt
      · exact absurd ((hypergridGraph_adj_coordUpdate_iff x i c).mpr hxc) hna
      · exact absurd hgt.ne' hne
      · push Not at hlt
        rw [edgeWeight_def, max_eq_left hgt.le, abs_of_pos (sub_pos.mpr hgt),
          div_lt_div_iff₀ (lt_of_le_of_lt hw_nn hgt) (by positivity : (0 : ℝ) < m_max + 1)] at hlt
        linarith

/-- Relative probability difference bound along a clean scale-`κ` fiber:
`|ℓ(x) - ℓ(x^{(i) → c})| / ℓ(x) ≤ 2 * m_max ^ (-κ + 2)` when `2 ≤ m_max`. -/
theorem relDiff_le_of_isCleanScaleFiber {ι_K : Type*} [DecidableEq ι_K] {K : ι_K → ℕ}
    {m_max : ℕ} (hm : 2 ≤ m_max) {ℓ : PMF (Hypergrid K)} {κ : ℕ} {i : ι_K} {x : Hypergrid K}
    (h : isCleanScaleFiber m_max ℓ κ i x) (c : ZMod (K i)) :
    |ℓ.toProbDist x - ℓ.toProbDist (coordUpdate x i c)| / ℓ.toProbDist x ≤
      2 * (m_max : ℝ) ^ (-(κ : ℤ) + 2) := by
  have hx_pos := pos_of_isCleanScaleFiber h
  have hm_real : (2 : ℝ) ≤ m_max := by exact_mod_cast hm
  have hm_ne : (m_max : ℝ) ≠ 0 := by linarith
  by_cases hxc : x i = c
  · rw [show coordUpdate x i c = x by rw [← hxc, coordUpdate_eq_self], sub_self, abs_zero,
      zero_div]; positivity
  · have hy_le : ℓ.toProbDist (coordUpdate x i c) ≤ ((m_max : ℝ) + 1) * ℓ.toProbDist x := by
      simpa using prob_le_mul_of_isCleanScaleFiber
        ((isCleanScaleFiber_coordUpdate m_max ℓ κ i x c).mpr h) (x i)
    have hmax_le : max (ℓ.toProbDist x) (ℓ.toProbDist (coordUpdate x i c)) ≤
        ((m_max : ℝ) + 1) * ℓ.toProbDist x :=
      max_le (by nlinarith) hy_le
    have hmax_pos : 0 < max (ℓ.toProbDist x) (ℓ.toProbDist (coordUpdate x i c)) :=
      lt_of_lt_of_le hx_pos (le_max_left _ _)
    have hw_le : edgeWeight ℓ x (coordUpdate x i c) ≤ (m_max : ℝ) ^ (-(κ : ℤ) + 1) := by
      simpa [coordUpdate_eq_self] using h.2.2.2 (x i) c hxc
    calc |ℓ.toProbDist x - ℓ.toProbDist (coordUpdate x i c)| / ℓ.toProbDist x
        = edgeWeight ℓ x (coordUpdate x i c) *
            (max (ℓ.toProbDist x) (ℓ.toProbDist (coordUpdate x i c)) / ℓ.toProbDist x) := by
          rw [edgeWeight_def]; field_simp [hx_pos.ne', hmax_pos.ne']
      _ ≤ (m_max : ℝ) ^ (-(κ : ℤ) + 1) * ((m_max : ℝ) + 1) :=
          mul_le_mul hw_le ((div_le_iff₀ hx_pos).mpr hmax_le) (by positivity) (by positivity)
      _ ≤ (m_max : ℝ) ^ (-(κ : ℤ) + 1) * (2 * (m_max : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * (m_max : ℝ) ^ (-(κ : ℤ) + 2) := by
          rw [mul_comm (2 : ℝ) (m_max : ℝ), ← mul_assoc, ← zpow_add_one₀ hm_ne,
            show -(κ : ℤ) + 1 + 1 = -(κ : ℤ) + 2 by ring, mul_comm]

end CleanScaleFibers

/-! ### 3. Hypergraph Fiber-Peeling and Hypergraph Lemma 3.4 -/

section FiberPeeling

private noncomputable def fiberCleanDeg {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K]
    {K : ι_K → ℕ} [∀ i, NeZero (K i)] (m_max : ℕ) (ℓ : PMF (Hypergrid K)) (κ : ℕ)
    (R : Finset (Hypergrid K)) (v : Hypergrid K) : ℕ := by
  classical exact (univ.filter fun i : ι_K ↦
    isCleanScaleFiber m_max ℓ κ i v ∧ ∀ c : ZMod (K i), coordUpdate v i c ∈ R).card

private noncomputable def fiberPeelPick {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K]
    {K : ι_K → ℕ} [∀ i, NeZero (K i)] (m_max : ℕ) (ℓ : PMF (Hypergrid K)) (κ : ℕ)
    (R : Finset (Hypergrid K)) (hR : R.Nonempty) : Hypergrid K := by
  classical exact (Finset.exists_max_image R (fiberCleanDeg m_max ℓ κ R) hR).choose

private noncomputable def fiberPeelRem {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K]
    {K : ι_K → ℕ} [∀ i, NeZero (K i)] (m_max : ℕ) (ℓ : PMF (Hypergrid K)) (κ : ℕ) :
    ℕ → Finset (Hypergrid K)
  | 0 => univ
  | k + 1 =>
    if h : (fiberPeelRem m_max ℓ κ k).Nonempty then
      (fiberPeelRem m_max ℓ κ k).erase (fiberPeelPick m_max ℓ κ (fiberPeelRem m_max ℓ κ k) h)
    else ∅

private lemma fiberPeelPick_mem {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] (m_max : ℕ) (ℓ : PMF (Hypergrid K)) (κ : ℕ)
    (R : Finset (Hypergrid K)) (hR : R.Nonempty) : fiberPeelPick m_max ℓ κ R hR ∈ R := by
  classical exact (Finset.exists_max_image R (fiberCleanDeg m_max ℓ κ R) hR).choose_spec.1

private lemma card_fiberPeelRem {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] (m_max : ℕ) (ℓ : PMF (Hypergrid K)) (κ k : ℕ) :
    (fiberPeelRem m_max ℓ κ k).card = Fintype.card (Hypergrid K) - k := by
  induction k with
  | zero => simp [fiberPeelRem]
  | succ k ih =>
    simp only [fiberPeelRem]; split_ifs with h
    · rw [Finset.card_erase_of_mem (fiberPeelPick_mem m_max ℓ κ _ h), ih]; omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty] at ih
      rw [Finset.card_empty]; omega

private lemma fiberPeelRem_anti {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] (m_max : ℕ) (ℓ : PMF (Hypergrid K)) (κ : ℕ) {a b : ℕ}
    (hab : a ≤ b) : fiberPeelRem m_max ℓ κ b ⊆ fiberPeelRem m_max ℓ κ a := by
  induction hab with
  | refl => exact Subset.rfl
  | @step _ _ ih =>
    refine Subset.trans ?_ ih; simp only [fiberPeelRem]; split_ifs
    · exact Finset.erase_subset _ _
    · exact Finset.empty_subset _

private lemma fiberPeelRem_nonempty {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] (m_max : ℕ) (ℓ : PMF (Hypergrid K)) (κ : ℕ)
    (i : Fin (Fintype.card (Hypergrid K))) : (fiberPeelRem m_max ℓ κ i.1).Nonempty := by
  rw [← Finset.card_pos, card_fiberPeelRem]; have := i.isLt; omega

private noncomputable def fiberPeelVertex {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K]
    {K : ι_K → ℕ} [∀ i, NeZero (K i)] (m_max : ℕ) (ℓ : PMF (Hypergrid K)) (κ : ℕ)
    (i : Fin (Fintype.card (Hypergrid K))) : Hypergrid K :=
  fiberPeelPick m_max ℓ κ (fiberPeelRem m_max ℓ κ i.1) (fiberPeelRem_nonempty m_max ℓ κ i)

private lemma fiberPeelVertex_bijective {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K]
    {K : ι_K → ℕ} [∀ i, NeZero (K i)] (m_max : ℕ) (ℓ : PMF (Hypergrid K)) (κ : ℕ) :
    Function.Bijective (fiberPeelVertex m_max ℓ κ) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun i j hij ↦ ?_, Fintype.card_fin _⟩
  have hnot (k : Fin (Fintype.card (Hypergrid K))) :
      fiberPeelVertex m_max ℓ κ k ∉ fiberPeelRem m_max ℓ κ (k.1 + 1) := by
    simp only [fiberPeelRem, fiberPeelRem_nonempty m_max ℓ κ k, ↓reduceDIte, fiberPeelVertex]
    exact Finset.notMem_erase _ _
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd (hij ▸ fiberPeelRem_anti m_max ℓ κ (Nat.succ_le_of_lt hlt)
      (fiberPeelPick_mem m_max ℓ κ _ _)) (hnot i)
  · rfl
  · exact absurd (hij.symm ▸ fiberPeelRem_anti m_max ℓ κ (Nat.succ_le_of_lt hgt)
      (fiberPeelPick_mem m_max ℓ κ _ _)) (hnot j)

/-- Greedy hypergraph fiber-peeling bijection `Hypergrid K ≃ Fin (Fintype.card (Hypergrid K))`:
at each step, removes a remaining vertex `v ∈ R` maximizing the number of clean scale-`κ`
coordinates `i` whose entire coordinate-`i` fiber still lies in `R`. -/
noncomputable def fiberPeelOrder {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] (m_max : ℕ) (ℓ : PMF (Hypergrid K)) (κ : ℕ) :
    Hypergrid K ≃ Fin (Fintype.card (Hypergrid K)) := by
  classical
  exact (Equiv.ofBijective (fiberPeelVertex m_max ℓ κ)
    (fiberPeelVertex_bijective m_max ℓ κ)).symm

private lemma fiberPeelOrder_deg_le {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] (m_max : ℕ) (ℓ : PMF (Hypergrid K)) (κ : ℕ)
    {u v : Hypergrid K} (huv : fiberPeelOrder m_max ℓ κ u ≤ fiberPeelOrder m_max ℓ κ v) :
    fiberCleanDeg m_max ℓ κ (univ.filter fun w ↦
        fiberPeelOrder m_max ℓ κ u ≤ fiberPeelOrder m_max ℓ κ w) v ≤
      fiberCleanDeg m_max ℓ κ (univ.filter fun w ↦
        fiberPeelOrder m_max ℓ κ u ≤ fiberPeelOrder m_max ℓ κ w) u := by
  classical
  let e := Equiv.ofBijective (fiberPeelVertex m_max ℓ κ) (fiberPeelVertex_bijective m_max ℓ κ)
  let ρ : Hypergrid K ≃ Fin (Fintype.card (Hypergrid K)) := e.symm
  have hmem_iff (i : Fin (Fintype.card (Hypergrid K))) (w : Hypergrid K) :
      w ∈ fiberPeelRem m_max ℓ κ i.1 ↔ i ≤ ρ w := by
    have hw : fiberPeelVertex m_max ℓ κ (ρ w) = w := e.apply_symm_apply w
    rw [← hw]; constructor
    · intro hmem; by_contra hlt; push Not at hlt
      rw [congrArg ρ hw] at hlt
      have hnot : fiberPeelVertex m_max ℓ κ (ρ w) ∉ fiberPeelRem m_max ℓ κ ((ρ w).1 + 1) := by
        simp only [fiberPeelRem, fiberPeelRem_nonempty m_max ℓ κ (ρ w), ↓reduceDIte,
          fiberPeelVertex]; exact Finset.notMem_erase _ _
      exact hnot (fiberPeelRem_anti m_max ℓ κ (Nat.succ_le_of_lt hlt) hmem)
    · intro hle; rw [congrArg ρ hw] at hle
      exact fiberPeelRem_anti m_max ℓ κ hle (fiberPeelPick_mem m_max ℓ κ _ _)
  let i := ρ u
  have hmax := (Finset.exists_max_image (fiberPeelRem m_max ℓ κ i.1)
    (fiberCleanDeg m_max ℓ κ (fiberPeelRem m_max ℓ κ i.1))
    (fiberPeelRem_nonempty m_max ℓ κ i)).choose_spec.2 v ((hmem_iff i v).mpr huv)
  change fiberCleanDeg _ _ _ _ v ≤ fiberCleanDeg _ _ _ _ (fiberPeelVertex m_max ℓ κ i) at hmax
  rw [show fiberPeelVertex m_max ℓ κ i = u from e.apply_symm_apply u] at hmax
  have hR : fiberPeelRem m_max ℓ κ i.1 =
      univ.filter fun w ↦ fiberPeelOrder m_max ℓ κ u ≤ fiberPeelOrder m_max ℓ κ w := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hmem_iff i w
  rwa [hR] at hmax

/-- Predicate that `x` is the earliest-peeled vertex on its clean scale-`κ` coordinate-`i`
fiber under `fiberPeelOrder`. -/
def fiberOutCoord {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] (m_max : ℕ) (ℓ : PMF (Hypergrid K)) (κ : ℕ)
    (x : Hypergrid K) (i : ι_K) : Prop :=
  isCleanScaleFiber m_max ℓ κ i x ∧
    ∀ c : ZMod (K i), fiberPeelOrder m_max ℓ κ x ≤ fiberPeelOrder m_max ℓ κ (coordUpdate x i c)

/-- Characterization of `fiberOutCoord`. -/
lemma fiberOutCoord_iff {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] {m_max : ℕ} {ℓ : PMF (Hypergrid K)} {κ : ℕ}
    {x : Hypergrid K} {i : ι_K} :
    fiberOutCoord m_max ℓ κ x i ↔
      isCleanScaleFiber m_max ℓ κ i x ∧
        ∀ c : ZMod (K i),
          fiberPeelOrder m_max ℓ κ x ≤ fiberPeelOrder m_max ℓ κ (coordUpdate x i c) := by rfl

/-- At most one vertex `coordUpdate w i a` on a coordinate-`i` fiber can satisfy
`fiberOutCoord m_max ℓ κ · i`. -/
lemma unique_fiberOutCoord {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] {m_max : ℕ} {ℓ : PMF (Hypergrid K)} {κ : ℕ}
    {w : Hypergrid K} {i : ι_K} {a b : ZMod (K i)}
    (ha : fiberOutCoord m_max ℓ κ (coordUpdate w i a) i)
    (hb : fiberOutCoord m_max ℓ κ (coordUpdate w i b) i) : a = b := by
  have h1 := ha.2 b; have h2 := hb.2 a; rw [coordUpdate_idem] at h1 h2
  simpa using congrFun ((fiberPeelOrder m_max ℓ κ).injective (le_antisymm h1 h2)) i

/-- Number of coordinate directions `i : ι_K` for which `fiberOutCoord m_max ℓ κ x i` holds. -/
noncomputable def fiberOutDeg {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] (m_max : ℕ) (ℓ : PMF (Hypergrid K)) (κ : ℕ)
    (x : Hypergrid K) : ℕ := by
  classical exact (univ.filter (fun i : ι_K ↦ fiberOutCoord m_max ℓ κ x i)).card

/-- Finset cardinality formula for `fiberOutDeg`. -/
lemma fiberOutDeg_eq_card {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] (m_max : ℕ) (ℓ : PMF (Hypergrid K)) (κ : ℕ) (x : Hypergrid K)
    [DecidablePred (fiberOutCoord m_max ℓ κ x)] :
    fiberOutDeg m_max ℓ κ x =
      (univ.filter (fun i : ι_K ↦ fiberOutCoord m_max ℓ κ x i)).card := by
  rw [fiberOutDeg]; congr

/-- The fiber outdegree at any vertex is at most `Fintype.card ι_K`. -/
lemma fiberOutDeg_le_card {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] (m_max : ℕ) (ℓ : PMF (Hypergrid K)) (κ : ℕ) (x : Hypergrid K) :
    fiberOutDeg m_max ℓ κ x ≤ Fintype.card ι_K := by
  classical
  simpa [fiberOutDeg] using Finset.card_filter_le (univ : Finset ι_K) (fiberOutCoord m_max ℓ κ x)

/-- Finite support of clean scale fibers: for all sufficiently large scales `κ`,
`fiberOutDeg m_max ℓ κ x = 0` for every vertex `x`. -/
theorem exists_fiberOutDeg_eq_zero_of_gt {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K]
    {K : ι_K → ℕ} [∀ i, NeZero (K i)] (m_max : ℕ) (ℓ : PMF (Hypergrid K)) :
    ∃ K_max : ℕ, ∀ κ : ℕ, K_max < κ → ∀ x : Hypergrid K, fiberOutDeg m_max ℓ κ x = 0 := by
  classical
  let scaleOf (p : Hypergrid K × ι_K) : ℕ :=
    if h : ∃ κ : ℕ, isCleanScaleFiber m_max ℓ κ p.2 p.1 then h.choose else 0
  refine ⟨univ.sup scaleOf, fun κ hκ x ↦ ?_⟩
  rw [fiberOutDeg_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hi
  have hmem : ∃ κ' : ℕ, isCleanScaleFiber m_max ℓ κ' i x := ⟨κ, hi.1⟩
  have hle : scaleOf (x, i) ≤ univ.sup scaleOf := Finset.le_sup (mem_univ (x, i))
  have hval : scaleOf (x, i) = hmem.choose := by dsimp only [scaleOf]; simp [hmem]
  have huniq := scale_eq_of_isCleanScaleFiber hi.1 hmem.choose_spec; omega

/-- Hypergraph Lemma 3.4: if every vertex `u ∈ U` has `fiberOutDeg m_max ℓ κ u ≤ g`, then any
vertex `w ∉ U` has at most `g` coordinate neighbors `coordUpdate w i a ∈ U` satisfying
`fiberOutCoord m_max ℓ κ (coordUpdate w i a) i`. -/
theorem fiber_lemma3_4 {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] (m_max : ℕ) (ℓ : PMF (Hypergrid K)) (κ : ℕ)
    [DecidableRel (fiberOutCoord m_max ℓ κ)]
    (U : Finset (Hypergrid K)) {w : Hypergrid K} (hw : w ∉ U) {g : ℕ}
    (hdeg : ∀ u ∈ U, fiberOutDeg m_max ℓ κ u ≤ g) :
    ∑ i : ι_K, (univ.filter (fun a : ZMod (K i) ↦
      coordUpdate w i a ∈ U ∧ fiberOutCoord m_max ℓ κ (coordUpdate w i a) i)).card ≤ g := by
  classical
  let I : Finset ι_K := univ.filter fun i : ι_K ↦
    ∃ a : ZMod (K i), coordUpdate w i a ∈ U ∧ fiberOutCoord m_max ℓ κ (coordUpdate w i a) i
  have hsum_eq : ∑ i : ι_K, (univ.filter (fun a : ZMod (K i) ↦
      coordUpdate w i a ∈ U ∧ fiberOutCoord m_max ℓ κ (coordUpdate w i a) i)).card = I.card := by
    have hpt (i : ι_K) : (univ.filter (fun a : ZMod (K i) ↦
        coordUpdate w i a ∈ U ∧ fiberOutCoord m_max ℓ κ (coordUpdate w i a) i)).card =
        if i ∈ I then 1 else 0 := by
      by_cases hi : i ∈ I
      · obtain ⟨a, haU, haOut⟩ := (Finset.mem_filter.mp hi).2
        have hsing : univ.filter (fun b : ZMod (K i) ↦
            coordUpdate w i b ∈ U ∧ fiberOutCoord m_max ℓ κ (coordUpdate w i b) i) = {a} := by
          ext b; simp only [mem_filter, mem_univ, true_and, mem_singleton]
          exact ⟨fun hb ↦ unique_fiberOutCoord hb.2 haOut, fun hba ↦ hba ▸ ⟨haU, haOut⟩⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, hsing, Finset.card_singleton]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro a _ ha; exact hi (mem_filter.mpr ⟨mem_univ i, a, ha⟩)
    simp_rw [hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext i; simp
  rw [hsum_eq]
  let ρ := fiberPeelOrder m_max ℓ κ
  obtain ⟨s, hs_mem, hs_min⟩ :=
    Finset.exists_min_image (insert w U) ρ (Finset.insert_nonempty w U)
  rcases Finset.mem_insert.mp hs_mem with hsw | hsU
  · have hI_empty : I = ∅ := by
      rw [Finset.filter_eq_empty_iff]; rintro i _ ⟨a, haU, haOut⟩
      have h1 : ρ (coordUpdate w i a) ≤ ρ w := by
        simpa [coordUpdate_idem, coordUpdate_eq_self] using haOut.2 (w i)
      exact hw ((ρ.injective (le_antisymm h1
        (hsw ▸ hs_min (coordUpdate w i a) (Finset.mem_insert_of_mem haU)))) ▸ haU)
    rw [hI_empty, Finset.card_empty]; exact Nat.zero_le g
  · let R := univ.filter fun z : Hypergrid K ↦ ρ s ≤ ρ z
    have hI_sub : I ⊆ univ.filter (fun i : ι_K ↦
        isCleanScaleFiber m_max ℓ κ i w ∧ ∀ c : ZMod (K i), coordUpdate w i c ∈ R) := by
      intro i hi; obtain ⟨a, haU, haOut⟩ := (Finset.mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ i, (isCleanScaleFiber_coordUpdate m_max ℓ κ i w a).mp haOut.1,
        fun c ↦ mem_filter.mpr ⟨mem_univ _, (hs_min _ (Finset.mem_insert_of_mem haU)).trans
          (by simpa [coordUpdate_idem] using haOut.2 c)⟩⟩
    calc I.card ≤ fiberCleanDeg m_max ℓ κ R w := Finset.card_le_card hI_sub
      _ ≤ fiberCleanDeg m_max ℓ κ R s :=
          fiberPeelOrder_deg_le m_max ℓ κ (hs_min w (Finset.mem_insert_self w U))
      _ = fiberOutDeg m_max ℓ κ s := by
          rw [fiberCleanDeg, fiberOutDeg_eq_card]; congr 2; ext i; simp [fiberOutCoord_iff, R, ρ]
      _ ≤ g := hdeg s hsU

end FiberPeeling

/-! ### 4. Fiber Outdegree Reduction (`fiber_lemma3_6`) -/

section FiberOutdegreeReduction

private lemma sum_Icc_zpow_inv_le {m_max : ℕ} (hm : 2 ≤ m_max) (a b : ℕ) :
    ∑ κ ∈ Finset.Icc (a + 1) b, (m_max : ℝ) ^ (-(κ : ℤ)) ≤ (2 : ℝ) ^ (-(a : ℤ)) := by
  have hm_real : (2 : ℝ) ≤ m_max := by exact_mod_cast hm
  have hgeom : ∑ κ ∈ Finset.Icc (a + 1) b, ((m_max : ℝ)⁻¹) ^ κ ≤
      ∑ κ ∈ Finset.Icc (a + 1) b, (1 / 2 : ℝ) ^ κ :=
    Finset.sum_le_sum fun κ _ ↦ pow_le_pow_left₀ (by positivity)
      (by rw [one_div]; exact inv_anti₀ (by norm_num) hm_real) κ
  have hhalf : ∑ κ ∈ Finset.Icc (a + 1) b, (1 / 2 : ℝ) ^ κ ≤ (1 / 2 : ℝ) ^ a := by
    rcases le_or_gt b a with hba | hab
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
    · have hsum : ∑ κ ∈ Finset.Icc (a + 1) b, (1 / 2 : ℝ) ^ κ =
          (1 / 2 : ℝ) ^ a - (1 / 2 : ℝ) ^ b := by
        clear hgeom; induction b, hab using Nat.le_induction with
        | base => simp [pow_succ]; ring
        | succ b _ ih =>
          rw [Finset.sum_Icc_succ_top (by omega : a + 1 ≤ b + 1), ih, pow_succ]; ring
      rw [hsum]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ b by positivity]
  exact ((Finset.sum_congr rfl fun _ _ ↦ by rw [zpow_neg, zpow_natCast, inv_pow]).symm).trans_le
    (hgeom.trans (hhalf.trans_eq (by rw [one_div, inv_pow, ← zpow_natCast, ← zpow_neg])))

private lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b) ≤ √a + √b :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]⟩

private lemma sqrt_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    √(∑ i ∈ s, f i) ≤ ∑ i ∈ s, √(f i) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (sqrt_add_le (hf a) (Finset.sum_nonneg fun _ _ ↦ hf _)).trans (add_le_add le_rfl ih)

private noncomputable def fiberAnchorCore {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K]
    {K : ι_K → ℕ} [∀ i, NeZero (K i)] {m_max : ℕ} (hm : 2 ≤ m_max)
    (ℓ : PMF (Hypergrid K)) (i : ι_K) (y₀ : Hypergrid K) : ZMod (K i) := by
  classical
  exact if hun : isUnevenFiber m_max ℓ i y₀ then
    (Finset.exists_max_image (univ : Finset (ZMod (K i)))
      (fun c ↦ ℓ.toProbDist (coordUpdate y₀ i c)) Finset.univ_nonempty).choose
  else if hne : ∃ p : ZMod (K i) × ZMod (K i),
      ℓ.toProbDist (coordUpdate y₀ i p.1) ≠ ℓ.toProbDist (coordUpdate y₀ i p.2) then
    let κ := (existsUnique_isCleanScaleFiber_of_not_uneven_of_ne hm hun hne.choose_spec).choose
    (Finset.exists_min_image (univ : Finset (ZMod (K i)))
      (fun c ↦ fiberPeelOrder m_max ℓ κ (coordUpdate y₀ i c)) Finset.univ_nonempty).choose
  else 0

private noncomputable def fiberAnchor {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] {m_max : ℕ} (hm : 2 ≤ m_max) (ℓ : PMF (Hypergrid K))
    (i : ι_K) (x : Hypergrid K) : ZMod (K i) :=
  fiberAnchorCore hm ℓ i (coordUpdate x i 0)

private lemma fiberAnchor_coordUpdate {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] {m_max : ℕ} (hm : 2 ≤ m_max) (ℓ : PMF (Hypergrid K))
    (i : ι_K) (x : Hypergrid K) (c : ZMod (K i)) :
    fiberAnchor hm ℓ i (coordUpdate x i c) = fiberAnchor hm ℓ i x := by
  simp only [fiberAnchor, coordUpdate_idem]

private lemma uneven_of_fiberAnchor {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] {m_max : ℕ} (hm : 2 ≤ m_max) (ℓ : PMF (Hypergrid K))
    {i : ι_K} {x : Hypergrid K} (hanc : x i = fiberAnchor hm ℓ i x)
    (hun : isUnevenFiber m_max ℓ i x) :
    (∀ c : ZMod (K i), ℓ.toProbDist (coordUpdate x i c) ≤ ℓ.toProbDist x) ∧
      hasUnevenOutAlong m_max ℓ x i := by
  classical
  let y₀ := coordUpdate x i 0
  have hun₀ : isUnevenFiber m_max ℓ i y₀ := (isUnevenFiber_coordUpdate m_max ℓ i x 0).mpr hun
  have hanc' : x i = (Finset.exists_max_image (univ : Finset (ZMod (K i)))
      (fun c ↦ ℓ.toProbDist (coordUpdate y₀ i c)) Finset.univ_nonempty).choose := by
    simpa [fiberAnchor, fiberAnchorCore, y₀, hun₀] using hanc
  have hmax : ∀ c : ZMod (K i), ℓ.toProbDist (coordUpdate x i c) ≤ ℓ.toProbDist x := fun c ↦ by
    have hc := (Finset.exists_max_image (univ : Finset (ZMod (K i)))
      (fun d ↦ ℓ.toProbDist (coordUpdate y₀ i d)) Finset.univ_nonempty).choose_spec.2 c
      (mem_univ c)
    rw [← hanc'] at hc; simpa [y₀] using hc
  refine ⟨hmax, ?_⟩
  have hstep (a b : ZMod (K i))
      (hlt : ℓ.toProbDist (coordUpdate x i a) < ℓ.toProbDist (coordUpdate x i b))
      (hw : (m_max : ℝ) / ((m_max : ℝ) + 1) ≤
        edgeWeight ℓ (coordUpdate x i b) (coordUpdate x i a)) :
      hasUnevenOutAlong m_max ℓ x i := by
    have hb_ge := hmax b
    have hx_pos : 0 < ℓ.toProbDist x := lt_of_le_of_lt (ℓ.toProbDist_nonneg _) (hlt.trans_le hb_ge)
    have hb_pos : 0 < ℓ.toProbDist (coordUpdate x i b) :=
      lt_of_le_of_lt (ℓ.toProbDist_nonneg _) hlt
    rw [edgeWeight_def, max_eq_left hlt.le, abs_of_pos (sub_pos.mpr hlt),
      div_le_div_iff₀ (by positivity : (0 : ℝ) < (m_max : ℝ) + 1) hb_pos] at hw
    have hxa : x i ≠ a := fun h ↦ by
      have := coordUpdate_eq_self x i; rw [h] at this; linarith [congrArg ℓ.toProbDist this]
    have hlt_x : ℓ.toProbDist (coordUpdate x i a) < ℓ.toProbDist x := hlt.trans_le hb_ge
    have hw_x : (m_max : ℝ) / ((m_max : ℝ) + 1) ≤ edgeWeight ℓ x (coordUpdate x i a) := by
      rw [edgeWeight_def, max_eq_left hlt_x.le, abs_of_pos (sub_pos.mpr hlt_x),
        div_le_div_iff₀ (by positivity : (0 : ℝ) < (m_max : ℝ) + 1) hx_pos]; linarith
    exact hasUnevenOutAlong_iff.mpr ⟨a, unevenDigraph_adj_iff.mpr
      ⟨isUnevenEdge_iff.mpr ⟨(hypergridGraph_adj_coordUpdate_iff x i a).mpr hxa, hlt_x.ne', hw_x⟩,
        hlt_x⟩⟩
  rcases hun with ⟨a, b, _, hue⟩; rw [isUnevenEdge_iff] at hue
  rcases lt_or_gt_of_ne hue.2.1 with hlt | hgt
  · exact hstep a b hlt (by rw [edgeWeight_comm]; exact hue.2.2)
  · exact hstep b a hgt hue.2.2

private lemma fiberAnchorCore_clean {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K]
    {K : ι_K → ℕ} [∀ i, NeZero (K i)] {m_max : ℕ} (hm : 2 ≤ m_max) (ℓ : PMF (Hypergrid K))
    {i : ι_K} {y₀ : Hypergrid K} (h1 : ¬ isUnevenFiber m_max ℓ i y₀)
    (h2 : ∃ p : ZMod (K i) × ZMod (K i),
      ℓ.toProbDist (coordUpdate y₀ i p.1) ≠ ℓ.toProbDist (coordUpdate y₀ i p.2)) :
    fiberAnchorCore hm ℓ i y₀ = (Finset.exists_min_image (univ : Finset (ZMod (K i)))
      (fun c ↦ fiberPeelOrder m_max ℓ
        (existsUnique_isCleanScaleFiber_of_not_uneven_of_ne hm h1 h2.choose_spec).choose
        (coordUpdate y₀ i c)) Finset.univ_nonempty).choose := by
  dsimp only [fiberAnchorCore]; split_ifs; rfl

private lemma clean_of_fiberAnchor {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] {m_max : ℕ} (hm : 2 ≤ m_max) (ℓ : PMF (Hypergrid K))
    {i : ι_K} {x : Hypergrid K} (hanc : x i = fiberAnchor hm ℓ i x)
    (hun : ¬ isUnevenFiber m_max ℓ i x) (hne : ∃ p : ZMod (K i) × ZMod (K i),
      ℓ.toProbDist (coordUpdate x i p.1) ≠ ℓ.toProbDist (coordUpdate x i p.2)) :
    ∃ κ : ℕ, isCleanScaleFiber m_max ℓ κ i x ∧ fiberOutCoord m_max ℓ κ x i := by
  classical
  let y₀ := coordUpdate x i 0
  have hnot₀ : ¬ isUnevenFiber m_max ℓ i y₀ := by simpa [y₀] using hun
  have hne₀ : ∃ p : ZMod (K i) × ZMod (K i),
      ℓ.toProbDist (coordUpdate y₀ i p.1) ≠ ℓ.toProbDist (coordUpdate y₀ i p.2) := by
    simpa [y₀] using hne
  let κ := (existsUnique_isCleanScaleFiber_of_not_uneven_of_ne hm hnot₀ hne₀.choose_spec).choose
  have hanc' : x i = (Finset.exists_min_image (univ : Finset (ZMod (K i)))
      (fun c ↦ fiberPeelOrder m_max ℓ κ (coordUpdate y₀ i c)) Finset.univ_nonempty).choose :=
    hanc.trans (fiberAnchorCore_clean hm ℓ hnot₀ hne₀)
  have hcl : isCleanScaleFiber m_max ℓ κ i x := (isCleanScaleFiber_coordUpdate m_max ℓ κ i x 0).mp
    (existsUnique_isCleanScaleFiber_of_not_uneven_of_ne hm hnot₀ hne₀.choose_spec).choose_spec.1
  refine ⟨κ, hcl, hcl, fun c ↦ ?_⟩
  have hc := (Finset.exists_min_image (univ : Finset (ZMod (K i)))
    (fun d ↦ fiberPeelOrder m_max ℓ κ (coordUpdate y₀ i d))
    Finset.univ_nonempty).choose_spec.2 c (mem_univ c)
  rw [← hanc'] at hc; simpa [y₀] using hc

private lemma fiber_lemma3_6_rad_bound {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K]
    {K : ι_K → ℕ} [∀ i, NeZero (K i)] {m_max : ℕ} (hm : 2 ≤ m_max) (hK : ∀ i, K i ≤ m_max)
    (ℓ : PMF (Hypergrid K)) {M : ℕ}
    (hM : ∀ κ : ℕ, M < κ → ∀ x : Hypergrid K, fiberOutDeg m_max ℓ κ x = 0) (x : Hypergrid K) :
    let N : ℝ := Fintype.card (Hypergrid K)
    let f : Hypergrid K → ℝ := fun z ↦ N * ℓ.toProbDist z - 1
    √(∑ i : ι_K, if x i = fiberAnchor hm ℓ i x then
        (K i : ℝ) * ∑ c : ZMod (K i), (f (coordUpdate x i c) - f x) ^ 2 else 0) ≤
      N * ℓ.toProbDist x * ((m_max : ℝ) * √((unevenDigraph m_max ℓ).outDegree x : ℝ) +
        ∑ κ ∈ Finset.Icc 1 M,
          2 * (m_max : ℝ) ^ (-(κ : ℤ) + 3) * √(fiberOutDeg m_max ℓ κ x : ℝ)) := by
  classical
  let N : ℝ := Fintype.card (Hypergrid K)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hm_real : (2 : ℝ) ≤ m_max := by exact_mod_cast hm
  have hm_ne : (m_max : ℝ) ≠ 0 := by linarith
  let p := ℓ.toProbDist x; let D := N * p
  let w (κ : ℕ) : ℝ := 2 * (m_max : ℝ) ^ (-(κ : ℤ) + 3)
  let f : Hypergrid K → ℝ := fun z ↦ N * ℓ.toProbDist z - 1
  let anc := fiberAnchor hm ℓ
  let term (i : ι_K) : ℝ :=
    if x i = anc i x then (K i : ℝ) * ∑ c : ZMod (K i), (f (coordUpdate x i c) - f x) ^ 2 else 0
  have hcoord_eq (i : ι_K) (c : ZMod (K i)) :
      (f (coordUpdate x i c) - f x) ^ 2 = N ^ 2 * (ℓ.toProbDist (coordUpdate x i c) - p) ^ 2 := by
    dsimp only [f, p]; ring
  have hterm_le (i : ι_K) : term i ≤
      (if x i = anc i x ∧ hasUnevenOutAlong m_max ℓ x i then D ^ 2 * (m_max : ℝ) ^ 2 else 0) +
      ∑ κ ∈ Finset.Icc 1 M, if fiberOutCoord m_max ℓ κ x i then D ^ 2 * w κ ^ 2 else 0 := by
    have hsum_nn : 0 ≤ ∑ κ ∈ Finset.Icc 1 M,
        if fiberOutCoord m_max ℓ κ x i then D ^ 2 * w κ ^ 2 else 0 :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    have hun_nn : 0 ≤ if x i = anc i x ∧ hasUnevenOutAlong m_max ℓ x i then
        D ^ 2 * (m_max : ℝ) ^ 2 else 0 := by split_ifs <;> positivity
    by_cases hanc : x i = anc i x
    · by_cases hun : isUnevenFiber m_max ℓ i x
      · obtain ⟨hle, hout⟩ := uneven_of_fiberAnchor hm ℓ hanc hun
        have hK_le : (K i : ℝ) ≤ m_max := by exact_mod_cast hK i
        have hsum_le : ∑ c : ZMod (K i), (ℓ.toProbDist (coordUpdate x i c) - p) ^ 2 ≤
            (m_max : ℝ) * p ^ 2 := by
          refine (Finset.sum_le_sum (g := fun _ ↦ p ^ 2) fun c _ ↦ ?_).trans ?_
          · have := ℓ.toProbDist_nonneg (coordUpdate x i c); have := hle c
            dsimp only [p]; nlinarith
          · simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hK_le (sq_nonneg _)
        have hbound : term i ≤ D ^ 2 * (m_max : ℝ) ^ 2 := by
          dsimp only [term]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hanc h]
          simp_rw [hcoord_eq, ← Finset.mul_sum]
          exact (mul_le_mul hK_le (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _))
            (by positivity) (by positivity)).trans_eq (by dsimp only [D]; ring)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hanc, hout⟩ h]; linarith
      · by_cases hne : ∃ q : ZMod (K i) × ZMod (K i),
            ℓ.toProbDist (coordUpdate x i q.1) ≠ ℓ.toProbDist (coordUpdate x i q.2)
        · obtain ⟨κ, hcl, hout⟩ := clean_of_fiberAnchor hm ℓ hanc hun hne
          have hκ_mem : κ ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hcl.1, by
            by_contra hgt; have h0 := hM κ (by omega) x
            rw [fiberOutDeg_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
            exact h0 (mem_univ i) hout⟩
          have hm_w : (m_max : ℝ) * (2 * (m_max : ℝ) ^ (-(κ : ℤ) + 2)) = w κ := by
            dsimp only [w]
            rw [← mul_assoc, mul_comm (m_max : ℝ) 2, mul_assoc, ← zpow_one_add₀ hm_ne,
              show (1 : ℤ) + (-(κ : ℤ) + 2) = -(κ : ℤ) + 3 by ring]
          have hrel (c : ZMod (K i)) : (ℓ.toProbDist (coordUpdate x i c) - p) ^ 2 ≤
              (2 * (m_max : ℝ) ^ (-(κ : ℤ) + 2) * p) ^ 2 := by
            have habs : |ℓ.toProbDist (coordUpdate x i c) - p| ≤
                2 * (m_max : ℝ) ^ (-(κ : ℤ) + 2) * p := by
              rw [abs_sub_comm]
              exact (div_le_iff₀ (pos_of_isCleanScaleFiber hcl)).mp
                (relDiff_le_of_isCleanScaleFiber hm hcl c)
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
          have hK_le : (K i : ℝ) ≤ m_max := by exact_mod_cast hK i
          have hsum_le : ∑ c : ZMod (K i), (ℓ.toProbDist (coordUpdate x i c) - p) ^ 2 ≤
              (m_max : ℝ) * (2 * (m_max : ℝ) ^ (-(κ : ℤ) + 2) * p) ^ 2 :=
            (Finset.sum_le_sum fun c _ ↦ hrel c).trans (by
              simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right hK_le (by positivity))
          have hbound : term i ≤ D ^ 2 * w κ ^ 2 := by
            dsimp only [term]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hanc h]
            simp_rw [hcoord_eq, ← Finset.mul_sum]
            refine (mul_le_mul hK_le (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _))
              (by positivity) (by positivity)).trans_eq ?_
            rw [← hm_w]; dsimp only [D]; ring
          have hsing := Finset.single_le_sum (f := fun κ' ↦
              if fiberOutCoord m_max ℓ κ' x i then D ^ 2 * w κ' ^ 2 else 0)
            (fun _ _ ↦ by split_ifs <;> positivity) hκ_mem
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hout h] at hsing; linarith
        · push Not at hne
          have h0 : term i = 0 := by
            dsimp only [term]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hanc h,
              Finset.sum_eq_zero fun c _ ↦ by
                rw [hcoord_eq, hne (c, x i), coordUpdate_eq_self]; dsimp only [p]; simp, mul_zero]
          rw [h0]; exact add_nonneg hun_nn hsum_nn
    · have h0 : term i = 0 := by dsimp only [term]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hanc]
      rw [h0]; exact add_nonneg hun_nn hsum_nn
  have hun_count : #(univ.filter fun i : ι_K ↦ x i = anc i x ∧ hasUnevenOutAlong m_max ℓ x i) ≤
      (unevenDigraph m_max ℓ).outDegree x := by
    rw [← sum_card_coordUpdate_eq_outDegree (unevenDigraph m_max ℓ) x
      (fun _ hy ↦ (isUnevenEdge_iff.mp (unevenDigraph_adj_iff.mp hy).1).1)]
    calc #(univ.filter fun i : ι_K ↦ x i = anc i x ∧ hasUnevenOutAlong m_max ℓ x i)
        ≤ #(univ.filter fun i : ι_K ↦ hasUnevenOutAlong m_max ℓ x i) :=
          Finset.card_le_card fun _ hi ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.2⟩
      _ = ∑ _i ∈ univ.filter (fun i : ι_K ↦ hasUnevenOutAlong m_max ℓ x i), 1 := by simp
      _ ≤ ∑ i ∈ univ.filter (fun i : ι_K ↦ hasUnevenOutAlong m_max ℓ x i),
            #(univ.filter fun b : ZMod (K i) ↦ (unevenDigraph m_max ℓ).Adj x (coordUpdate x i b)) :=
          Finset.sum_le_sum fun _ hi ↦
            let ⟨b, hb⟩ := hasUnevenOutAlong_iff.mp (mem_filter.mp hi).2
            Finset.card_pos.mpr ⟨b, mem_filter.mpr ⟨mem_univ b, hb⟩⟩
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have htot : ∑ i : ι_K, term i ≤ D ^ 2 * ((m_max : ℝ) ^ 2 *
      ((unevenDigraph m_max ℓ).outDegree x : ℝ) +
      ∑ κ ∈ Finset.Icc 1 M, w κ ^ 2 * (fiberOutDeg m_max ℓ κ x : ℝ)) := by
    calc ∑ i : ι_K, term i
        ≤ (∑ i : ι_K, if x i = anc i x ∧ hasUnevenOutAlong m_max ℓ x i then
            D ^ 2 * (m_max : ℝ) ^ 2 else 0) +
          ∑ κ ∈ Finset.Icc 1 M, ∑ i : ι_K,
            if fiberOutCoord m_max ℓ κ x i then D ^ 2 * w κ ^ 2 else 0 := by
          have hle := Finset.sum_le_sum fun i (_ : i ∈ univ) ↦ hterm_le i
          rw [Finset.sum_add_distrib] at hle; exact hle.trans_eq (congrArg _ Finset.sum_comm)
      _ = #(univ.filter fun i : ι_K ↦ x i = anc i x ∧ hasUnevenOutAlong m_max ℓ x i) *
            (D ^ 2 * (m_max : ℝ) ^ 2) + ∑ κ ∈ Finset.Icc 1 M,
              #(univ.filter fun i : ι_K ↦ fiberOutCoord m_max ℓ κ x i) * (D ^ 2 * w κ ^ 2) := by
          simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((unevenDigraph m_max ℓ).outDegree x : ℝ) * (D ^ 2 * (m_max : ℝ) ^ 2) +
          ∑ κ ∈ Finset.Icc 1 M, (fiberOutDeg m_max ℓ κ x : ℝ) * (D ^ 2 * w κ ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hun_count) (by positivity))
            (Finset.sum_le_sum fun κ _ ↦ by rw [fiberOutDeg_eq_card])
      _ = _ := by
          rw [mul_add, Finset.mul_sum]
          exact congrArg₂ _ (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  refine (Real.sqrt_le_sqrt htot).trans ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hN_pos.le (ℓ.toProbDist_nonneg x))]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hN_pos.le (ℓ.toProbDist_nonneg x))
  refine (sqrt_add_le (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)).trans ?_
  refine add_le_add (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)])
    ((sqrt_finset_sum_le _ _ fun _ ↦ by positivity).trans (Finset.sum_le_sum fun κ _ ↦ ?_))
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

private lemma fiber_tail_small {k m_max K_cut : ℕ} {β : ℝ} (hk : 1 ≤ k) (hβ_pos : 0 < β)
    (hβ_le1 : β ≤ 1) (hX_ge2 : 2 ≤ (k : ℝ) * m_max / β)
    (hpow2_ge : ((k : ℝ) * m_max / β) ^ 11 ≤ (2 : ℝ) ^ K_cut) :
    3 * Real.log (2 * (k : ℝ) + 2) *
      (2 * (k : ℝ) * (m_max : ℝ) ^ 3 * (2 : ℝ) ^ (-(K_cut : ℤ))) ≤ β := by
  let X : ℝ := (k : ℝ) * m_max / β
  have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog_le : Real.log (2 * (k : ℝ) + 2) ≤ 3 * (k : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * (k : ℝ) + 2)]
  have hpow_bound : 18 * (k : ℝ) ^ 2 * (m_max : ℝ) ^ 3 ≤ 18 * X ^ 3 * β := by
    have h3 : (k : ℝ) ^ 2 * (m_max : ℝ) ^ 3 ≤ X ^ 3 * β := by
      rw [show X ^ 3 * β = (k : ℝ) ^ 3 * (m_max : ℝ) ^ 3 / β ^ 2 by
        dsimp only [X]; field_simp [hβ_pos.ne'], le_div_iff₀ (pow_pos hβ_pos 2)]
      have hk2 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith
      have hβ2 : β ^ 2 ≤ 1 := pow_le_one₀ hβ_pos.le hβ_le1
      nlinarith [mul_nonneg (sq_nonneg (k : ℝ))
        (pow_nonneg (Nat.cast_nonneg m_max : (0 : ℝ) ≤ m_max) 3),
        pow_nonneg (Nat.cast_nonneg m_max : (0 : ℝ) ≤ m_max) 3]
    linarith
  have h18 : 18 * X ^ 3 ≤ (2 : ℝ) ^ K_cut :=
    (mul_le_mul_of_nonneg_right ((by norm_num : (18 : ℝ) ≤ (2 : ℝ) ^ 8).trans
      (pow_le_pow_left₀ (by norm_num) hX_ge2 8)) (by positivity)).trans
      (by rw [show X ^ 8 * X ^ 3 = X ^ 11 by ring]; exact hpow2_ge)
  calc 3 * Real.log (2 * (k : ℝ) + 2) *
        (2 * (k : ℝ) * (m_max : ℝ) ^ 3 * (2 : ℝ) ^ (-(K_cut : ℤ)))
      ≤ 3 * (3 * (k : ℝ)) * (2 * (k : ℝ) * (m_max : ℝ) ^ 3 * (2 : ℝ) ^ (-(K_cut : ℤ))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by positivity))
          (by positivity)
    _ = 18 * (k : ℝ) ^ 2 * (m_max : ℝ) ^ 3 * (2 : ℝ) ^ (-(K_cut : ℤ)) := by ring
    _ ≤ (18 * X ^ 3 * β) * (2 : ℝ) ^ (-(K_cut : ℤ)) :=
        mul_le_mul_of_nonneg_right hpow_bound (by positivity)
    _ = (18 * X ^ 3 / (2 : ℝ) ^ K_cut) * β := by rw [zpow_neg, zpow_natCast]; ring
    _ ≤ (18 * X ^ 3 / (18 * X ^ 3)) * β := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < 18 * X ^ 3) h18) hβ_pos.le
    _ = β := by rw [div_self (by positivity), one_mul]

/-- Fiber outdegree reduction (`fiber_lemma3_6`): either `unevenDigraph m_max ℓ` has expected
square-root outdegree at least `β / (12 * m_max * log (2k + 2))`, or some scale `1 ≤ κ ≤ 24 *
log (k * m_max / β)` has `expectPMF ℓ (fun x ↦ √(fiberOutDeg m_max ℓ κ x))` at least
`m_max^κ * β / (576 * m_max^3 * log (2k + 2) * log (k * m_max / β))`. -/
theorem fiber_lemma3_6 {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] {m_max : ℕ} (hm : 2 ≤ m_max) (hK : ∀ i, K i ≤ m_max)
    (ℓ : PMF (Hypergrid K)) :
    tvDistUniform ℓ /
        (12 * (m_max : ℝ) * Real.log (2 * (Fintype.card ι_K : ℝ) + 2)) ≤
      expectPMF ℓ (fun x ↦ √((unevenDigraph m_max ℓ).outDegree x : ℝ)) ∨
    (0 < tvDistUniform ℓ ∧ 1 ≤ Fintype.card ι_K ∧ ∃ κ : ℕ, 1 ≤ κ ∧
      (κ : ℝ) ≤ 24 * Real.log ((Fintype.card ι_K : ℝ) * m_max / tvDistUniform ℓ) ∧
      (m_max : ℝ) ^ κ * tvDistUniform ℓ /
        (576 * (m_max : ℝ) ^ 3 * Real.log (2 * (Fintype.card ι_K : ℝ) + 2) *
          Real.log ((Fintype.card ι_K : ℝ) * m_max / tvDistUniform ℓ)) ≤
        expectPMF ℓ (fun x ↦ √(fiberOutDeg m_max ℓ κ x : ℝ))) := by
  classical
  let k := Fintype.card ι_K; let β := tvDistUniform ℓ
  let U := uniformPMF (Hypergrid K)
  let degU (x : Hypergrid K) : ℝ := √((unevenDigraph m_max ℓ).outDegree x : ℝ)
  let degF (κ : ℕ) (x : Hypergrid K) : ℝ := √(fiberOutDeg m_max ℓ κ x : ℝ)
  let w (κ : ℕ) : ℝ := 2 * (m_max : ℝ) ^ (-(κ : ℤ) + 3)
  let L2 : ℝ := Real.log (2 * (k : ℝ) + 2)
  have hm_real : (2 : ℝ) ≤ m_max := by exact_mod_cast hm
  have hlog2k_pos : 0 < L2 := Real.log_pos (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  rcases eq_or_lt_of_le (tvDistUniform_nonneg ℓ) with hβ0 | hβ_pos
  · left; rw [← hβ0, zero_div]; exact expectPMF_nonneg ℓ fun _ ↦ Real.sqrt_nonneg _
  · have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hempty : IsEmpty ι_K := Fintype.card_eq_zero_iff.mp (by omega)
      have hsub : Subsingleton (Hypergrid K) := ⟨fun _ _ ↦ funext fun i ↦ hempty.elim i⟩
      have hℓu : ℓ = U := (probDistEquivPMF _).symm.injective (by
        ext x; simp only [probDistEquivPMF_symm_apply]
        have h1 : ℓ.toProbDist x = 1 := by
          rw [← ℓ.isProbDist_toProbDist.sum_eq_one, Fintype.sum_subsingleton _ x]
        have h2 : U.toProbDist x = 1 := by
          rw [← U.isProbDist_toProbDist.sum_eq_one, Fintype.sum_subsingleton _ x]
        exact h1.trans h2.symm)
      rw [hℓu, tvDistUniform_uniform] at hβ_pos; exact lt_irrefl 0 hβ_pos
    have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
    have hβ_le1 : β ≤ 1 := tvDistUniform_le_one ℓ
    let X : ℝ := (k : ℝ) * m_max / β
    have hX_ge2 : 2 ≤ X := by dsimp only [X]; rw [le_div_iff₀ hβ_pos]; nlinarith
    have hX_pos : 0 < X := lt_of_lt_of_le (by norm_num) hX_ge2
    have hlogX_gt : 1 < 2 * Real.log X := by
      have h1 : 1 < Real.log 4 := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num))
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat] at h1
      linarith [Real.log_le_log (by norm_num) hX_ge2]
    have hlogX_pos : 0 < Real.log X := by linarith
    let K_cut : ℕ := Nat.ceil (22 * Real.log X)
    have hKcut_ge1 : 1 ≤ K_cut := by dsimp only [K_cut]; rw [Nat.one_le_ceil_iff]; linarith
    have hKcut_lt : (K_cut : ℝ) < 24 * Real.log X := by
      have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 22 * Real.log X); linarith
    have hpow2_ge : X ^ 11 ≤ (2 : ℝ) ^ K_cut := by
      have hle : 22 * Real.log X ≤ (K_cut : ℝ) := Nat.le_ceil _
      have hexp4 : Real.exp 1 ≤ 4 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
      have hX11 : X ^ 11 = (Real.exp 1) ^ (11 * Real.log X) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hX_pos, mul_comm,
          Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]; norm_cast
      have h4_le : (4 : ℝ) ^ (11 * Real.log X) ≤ (2 : ℝ) ^ K_cut := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      exact hX11.le.trans
        ((Real.rpow_le_rpow (Real.exp_pos 1).le hexp4 (by positivity)).trans h4_le)
    let N : ℝ := Fintype.card (Hypergrid K)
    have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
    let f : Hypergrid K → ℝ := fun z ↦ N * ℓ.toProbDist z - 1
    have hf_mean : expectUniformC (fun z ↦ (f z : ℂ)) = 0 := by
      rw [expectUniformC_ofReal, expectPMF_def]
      have hR : ∑ x : Hypergrid K, U.toProbDist x * f x = 0 := by
        simp_rw [U, toProbDist_uniformPMF, f]
        calc ∑ x : Hypergrid K, (Fintype.card (Hypergrid K) : ℝ)⁻¹ * (N * ℓ.toProbDist x - 1)
            = ∑ x : Hypergrid K, (ℓ.toProbDist x - N⁻¹) := Finset.sum_congr rfl fun _ _ ↦ by
                dsimp only [N]; field_simp [hN_pos.ne']
          _ = (∑ x : Hypergrid K, ℓ.toProbDist x) - N * N⁻¹ := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ = 0 := by rw [ℓ.isProbDist_toProbDist.sum_eq_one, mul_inv_cancel₀ hN_pos.ne', sub_self]
      rw [hR, Complex.ofReal_zero]
    have hfnorm1 : lpNormUniform 1 (fun z ↦ (f z : ℂ)) = 2 * β := by
      rw [lpNormUniform_one, expectPMF_def]; dsimp only [β]
      rw [tvDistUniform_def, tvDistPMF_def, ← mul_assoc (2 : ℝ),
        show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
      simp_rw [Complex.norm_real, Real.norm_eq_abs, toProbDist_uniformPMF, f]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [show ℓ.toProbDist x - (Fintype.card (Hypergrid K) : ℝ)⁻¹ =
            N⁻¹ * (N * ℓ.toProbDist x - 1) by dsimp only [N]; field_simp [hN_pos.ne'],
          abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
    let anc := fiberAnchor hm ℓ
    have hpis := fiber_robust_pisier (s := 1) le_rfl hf_mean (fiberAnchor_coordUpdate hm ℓ)
    rw [hfnorm1, lpNormUniform_one] at hpis
    have hprod : expectPMF (uniformPMF (Hypergrid K × Hypergrid K))
        (fun p ↦ ‖fiberPisierKernel (fun z ↦ (f z : ℂ)) anc p.1 p.2‖) =
        expectPMF U (fun x ↦ expectPMF U (fun y ↦
          ‖fiberPisierKernel (fun z ↦ (f z : ℂ)) anc x y‖)) := by
      have h1 := expectUniformC_ofReal (fun p : Hypergrid K × Hypergrid K ↦
        ‖fiberPisierKernel (fun z ↦ (f z : ℂ)) anc p.1 p.2‖)
      rw [expectUniformC_prod] at h1; dsimp only at h1
      simp_rw [expectUniformC_ofReal] at h1
      exact Complex.ofReal_injective h1.symm
    rw [hprod] at hpis
    obtain ⟨K_max, hK_max⟩ := exists_fiberOutDeg_eq_zero_of_gt m_max ℓ
    let M := max K_max K_cut
    have htail_pt (x : Hypergrid K) : ∑ κ ∈ Finset.Icc (K_cut + 1) M, w κ * degF κ x ≤
        2 * (k : ℝ) * (m_max : ℝ) ^ 3 * (2 : ℝ) ^ (-(K_cut : ℤ)) := by
      have hsqrt_k : √(k : ℝ) ≤ (k : ℝ) := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      calc ∑ κ ∈ Finset.Icc (K_cut + 1) M, w κ * degF κ x
          ≤ ∑ κ ∈ Finset.Icc (K_cut + 1) M, w κ * (k : ℝ) := Finset.sum_le_sum fun κ _ ↦
              mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt
                (by exact_mod_cast fiberOutDeg_le_card m_max ℓ κ x)).trans hsqrt_k) (by positivity)
        _ = 2 * (k : ℝ) * (m_max : ℝ) ^ 3 *
              ∑ κ ∈ Finset.Icc (K_cut + 1) M, (m_max : ℝ) ^ (-(κ : ℤ)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun κ _ ↦ by
              have hne : (m_max : ℝ) ≠ 0 := by linarith
              dsimp only [w]; rw [show -(κ : ℤ) + 3 = -(κ : ℤ) + (3 : ℤ) by ring, zpow_add₀ hne]
              norm_num; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (sum_Icc_zpow_inv_le hm K_cut M) (by positivity)
    have hsplit_Icc (x : Hypergrid K) : ∑ κ ∈ Finset.Icc 1 M, w κ * degF κ x =
        (∑ κ ∈ Finset.Icc 1 K_cut, w κ * degF κ x) +
        ∑ κ ∈ Finset.Icc (K_cut + 1) M, w κ * degF κ x := by
      have hd : Disjoint (Finset.Icc 1 K_cut) (Finset.Icc (K_cut + 1) M) :=
        Finset.disjoint_left.mpr fun _ ha hb ↦ by rw [Finset.mem_Icc] at ha hb; omega
      have hun : Finset.Icc 1 K_cut ∪ Finset.Icc (K_cut + 1) M = Finset.Icc 1 M := by
        ext a; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      rw [← hun, Finset.sum_union hd]
    let G (x : Hypergrid K) : ℝ := (m_max : ℝ) * degU x +
      (∑ κ ∈ Finset.Icc 1 K_cut, w κ * degF κ x) +
      2 * (k : ℝ) * (m_max : ℝ) ^ 3 * (2 : ℝ) ^ (-(K_cut : ℤ))
    have hsum_x : expectPMF U (fun x ↦ expectPMF U (fun y ↦
          ‖fiberPisierKernel (fun z ↦ (f z : ℂ)) anc x y‖)) ≤
        (m_max : ℝ) * expectPMF ℓ degU + (∑ κ ∈ Finset.Icc 1 K_cut, w κ * expectPMF ℓ (degF κ)) +
        2 * (k : ℝ) * (m_max : ℝ) ^ 3 * (2 : ℝ) ^ (-(K_cut : ℤ)) := by
      have h1 : expectPMF U (fun x ↦ expectPMF U (fun y ↦
            ‖fiberPisierKernel (fun z ↦ (f z : ℂ)) anc x y‖)) ≤
          expectPMF U (fun x ↦ N * ℓ.toProbDist x * G x) :=
        expectPMF_mono U fun x ↦ (expectPMF_y_norm_fiberPisierKernel_le f anc x).trans
          ((fiber_lemma3_6_rad_bound hm hK ℓ (M := M) (fun κ hκ ↦ hK_max κ (by omega)) x).trans
            (mul_le_mul_of_nonneg_left (by dsimp only [G]; rw [hsplit_Icc]; linarith [htail_pt x])
              (mul_nonneg hN_pos.le (ℓ.toProbDist_nonneg x))))
      have hU_eq : expectPMF U (fun x ↦ N * ℓ.toProbDist x * G x) = expectPMF ℓ G := by
        simp only [expectPMF_def, U, toProbDist_uniformPMF]
        exact Finset.sum_congr rfl fun x _ ↦ by
          dsimp only [N]; rw [mul_assoc, ← mul_assoc _ (Fintype.card (Hypergrid K) : ℝ),
            inv_mul_cancel₀ hN_pos.ne', one_mul]
      rw [hU_eq] at h1; refine h1.trans_eq ?_; dsimp only [G]
      rw [expectPMF_add, expectPMF_add, expectPMF_const_mul, expectPMF_const]; congr 2
      simp only [expectPMF_def, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have htail_small := fiber_tail_small hk_pos hβ_pos hβ_le1 hX_ge2 hpow2_ge
    have hrem : β ≤ 3 * L2 * ((m_max : ℝ) * expectPMF ℓ degU +
        ∑ κ ∈ Finset.Icc 1 K_cut, w κ * expectPMF ℓ (degF κ)) := by
      have h1 := hpis.trans (mul_le_mul_of_nonneg_left hsum_x (by positivity))
      change 2 * β ≤ 3 * L2 * _ at h1; rw [mul_add] at h1; linarith
    by_cases hcase1 : β / 2 ≤ 3 * L2 * ((m_max : ℝ) * expectPMF ℓ degU)
    · left; rw [div_le_iff₀ (by positivity)]
      calc β ≤ expectPMF ℓ degU * (6 * (m_max : ℝ) * L2) := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (by dsimp only [L2, k] at hlog2k_pos ⊢; nlinarith)
            (expectPMF_nonneg _ fun _ ↦ Real.sqrt_nonneg _)
    · right; push Not at hcase1
      have hsum_ge : β / (6 * L2) ≤ ∑ κ ∈ Finset.Icc 1 K_cut, w κ * expectPMF ℓ (degF κ) := by
        rw [div_le_iff₀ (by positivity)]; rw [mul_add] at hrem; linarith
      obtain ⟨κ, hκ_mem, hκ_ge⟩ : ∃ κ ∈ Finset.Icc 1 K_cut,
          β / (6 * L2 * (K_cut : ℝ)) ≤ w κ * expectPMF ℓ (degF κ) := by
        by_contra hall; push Not at hall
        have hlt := Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hKcut_ge1⟩⟩ hall
        simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul] at hlt
        have heq : (K_cut : ℝ) * (β / (6 * L2 * (K_cut : ℝ))) = β / (6 * L2) := by
          field_simp [(Nat.cast_ne_zero.mpr (by omega) : (K_cut : ℝ) ≠ 0)]
        linarith
      have hκ_bounds := Finset.mem_Icc.mp hκ_mem
      refine ⟨hβ_pos, hk_pos, κ, hκ_bounds.1,
        (by exact_mod_cast hκ_bounds.2 : (κ : ℝ) ≤ K_cut).trans hKcut_lt.le, ?_⟩
      have hden_pos : 0 < w κ := by positivity
      have hm_ne : (m_max : ℝ) ≠ 0 := by linarith
      have h1 := div_le_div_of_nonneg_right hκ_ge hden_pos.le
      rw [mul_div_cancel_left₀ _ hden_pos.ne'] at h1
      refine le_trans ?_ h1
      have hpow_eq : (m_max : ℝ) ^ (-(κ : ℤ) + 3) = (m_max : ℝ) ^ 3 / (m_max : ℝ) ^ κ := by
        rw [show -(κ : ℤ) + 3 = (3 : ℤ) - (κ : ℤ) by ring, zpow_sub₀ hm_ne, zpow_natCast,
          show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast]
      have hleft : (m_max : ℝ) ^ κ * β / (576 * (m_max : ℝ) ^ 3 * L2 * Real.log X) ≤
          (m_max : ℝ) ^ κ * β / (12 * (m_max : ℝ) ^ 3 * L2 * (K_cut : ℝ)) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        calc 12 * (m_max : ℝ) ^ 3 * L2 * (K_cut : ℝ)
            = (m_max : ℝ) ^ 3 * L2 * (12 * (K_cut : ℝ)) := by ring
          _ ≤ (m_max : ℝ) ^ 3 * L2 * (576 * Real.log X) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = _ := by ring
      refine hleft.trans (le_of_eq ?_)
      change (m_max : ℝ) ^ κ * β / (12 * (m_max : ℝ) ^ 3 * L2 * (K_cut : ℝ)) =
        β / (6 * L2 * (K_cut : ℝ)) / (2 * (m_max : ℝ) ^ (-(κ : ℤ) + 3))
      rw [hpow_eq]; have hK_ne : (K_cut : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpow_ne : (m_max : ℝ) ^ κ ≠ 0 := pow_ne_zero κ hm_ne
      field_simp [hK_ne, hpow_ne, hm_ne]; ring

end FiberOutdegreeReduction

end Papers.arxiv_2302_09013
