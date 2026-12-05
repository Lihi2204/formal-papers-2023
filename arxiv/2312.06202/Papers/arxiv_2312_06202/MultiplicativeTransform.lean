module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yitong Wang, Chang Liu, Jun Zhao,
   "Transforms for Multiplicative and Fractional Programming with Broad Applications in Edge
   Computing and Communication Networks", arXiv:2312.06202 (v1),
   https://arxiv.org/abs/2312.06202v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Optimization.Convex.FenchelRockafellar
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Papers.arxiv_2312_06202.FractionalTransform
public import Papers.arxiv_2312_06202.UpdatedTransform

import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Quadratic Transform for Single-Product and Sum-of-Products Multiplicative Programming

Formalizes Section II-C ("Multiplicative Programming") of Yitong Wang, Chang Liu, and Jun Zhao,
*"Transforms for Multiplicative and Fractional Programming with Broad Applications in Edge
Computing and Communication Networks"* (`arXiv:2312.06202v1`) under standard Lean axioms.

## Main declarations
- Single-product MP: `mpObj`, `zhaoMPProdSurrogate`, `zhaoMPObj`, `zhaoMPAux`, `zhaoMPAux_pos`,
  `zhaoMPProdSurrogate_sub_mul_eq_sq`, `mul_le_zhaoMPProdSurrogate`, `mpObj_le_zhaoMPObj`,
  `zhaoMPProdSurrogate_aux`, `zhaoMPObj_aux`, `zhaoMPProdSurrogate_eq_mul_iff`,
  `zhaoMPObj_eq_mpObj_iff`, `isLeast_zhaoMPObj_aux`, `convexOn_zhaoMPProdSurrogate`,
  `convexOn_zhaoMPObj`, `isMinOn_mpObj_iff_zhaoMPObj`, `ZhaoMPAOSeq`, `mpObj_aoSeq_antitone`,
  `zhaoMPObj_aoSeq_antitone`, `hasFDerivAt_zhaoMPProdSurrogate_aux`,
  `hasFDerivAt_zhaoMPProdSurrogate_eq_mul`, `fderiv_zhaoMPProdSurrogate_eq_mul`,
  `fderiv_zhaoMPObj_eq_mpObj`, `isKKTPoint_zhaoMPObj_iff_mpObj`,
  `isKKTPoint_mpObj_of_ao_fixedPoint`, `exists_isKKTPoint_mpObj_of_ao_fixedPoint_slater`,
  `exists_isKKTPoint_mpObj_of_aoSeq_tendsto_slater`.
- Sum-of-products MP: `zhaoMPSumAux`, `zhaoMPSumAux_pos`, `mpSumObj`, `zhaoMPSumSurrogate`,
  `zhaoMPSumObj`, `mpSumObj_le_zhaoMPSumObj`, `zhaoMPSumSurrogate_aux`, `zhaoMPSumObj_aux`,
  `zhaoMPSumObj_eq_mpSumObj_iff`, `convexOn_zhaoMPSumSurrogate`, `convexOn_zhaoMPSumObj`,
  `isMinOn_mpSumObj_iff_zhaoMPSumObj`, `ZhaoMPSumAOSeq`, `mpSumObj_aoSeq_antitone`,
  `hasFDerivAt_zhaoMPSumSurrogate_aux`, `fderiv_zhaoMPSumSurrogate_eq_sum_mul`,
  `fderiv_zhaoMPSumObj_eq_mpSumObj`, `isKKTPoint_zhaoMPSumObj_iff_mpSumObj`,
  `isKKTPoint_mpSumObj_of_ao_fixedPoint`, `exists_isKKTPoint_mpSumObj_of_ao_fixedPoint_slater`,
  `exists_isKKTPoint_mpSumObj_of_aoSeq_tendsto_slater`, `exists_mpSum_kkt_and_ao_witness_fin2`.

## Source correspondence
Anchored to `main.tex` (`arXiv:2312.06202v1`, lines 396–475):
- Section II-C, Theorem 2 (`\label{SingleMP}`, lines 399–429,
  472–474): `mpObj`, `zhaoMPProdSurrogate`, `zhaoMPObj`, `zhaoMPAux`, `ZhaoMPAOSeq`,
  `isKKTPoint_mpObj_of_ao_fixedPoint`, `exists_isKKTPoint_mpObj_of_ao_fixedPoint_slater`.
- Section II-C, Corollary 2 (`\label{MultipltMP}`, lines 430–474):
  `zhaoMPSumAux`, `mpSumObj`, `zhaoMPSumSurrogate`, `zhaoMPSumObj`, `ZhaoMPSumAOSeq`,
  `isKKTPoint_mpSumObj_of_ao_fixedPoint`, `exists_isKKTPoint_mpSumObj_of_ao_fixedPoint_slater`,
  `exists_mpSum_kkt_and_ao_witness_fin2`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2312_06202

open Filter Set Optimization
open scoped Topology BigOperators

section MPSurrogateHelpers
private lemma isMinOn_iff_mp_surrogate {V W : Type*} {X : Set V} {Y : Set W}
    {obj : V → ℝ} {surr : V → W → ℝ} {aux : V → W} {xStar : V}
    (hxStar : xStar ∈ X) (haux_mem : ∀ x ∈ X, aux x ∈ Y)
    (hle : ∀ x ∈ X, ∀ y ∈ Y, obj x ≤ surr x y) (haux_eq : ∀ x ∈ X, surr x (aux x) = obj x) :
    IsMinOn obj X xStar ↔ IsMinOn (fun p : V × W ↦ surr p.1 p.2) (X ×ˢ Y) (xStar, aux xStar) :=
  ⟨fun hmin ⟨x, y⟩ ⟨hx, hy⟩ ↦ by
    change surr xStar (aux xStar) ≤ surr x y; rw [haux_eq xStar hxStar]
    exact (hmin hx).trans (hle x hx y hy),
   fun hmin x hx ↦ by
    have h := hmin (show (x, aux x) ∈ X ×ˢ Y from ⟨hx, haux_mem x hx⟩)
    change surr xStar (aux xStar) ≤ surr x (aux x) at h
    rwa [haux_eq xStar hxStar, haux_eq x hx] at h⟩
private lemma antitone_of_mp_surrogate_ao {V W : Type*} {X : Set V} {obj : V → ℝ}
    {surr : V → W → ℝ} {aux : V → W} {xSeq : ℕ → V} {ySeq : ℕ → W}
    (hx : ∀ n, xSeq n ∈ X) (hy : ∀ n, ySeq n = aux (xSeq n))
    (hmin : ∀ n, IsMinOn (fun x ↦ surr x (ySeq n)) X (xSeq (n + 1)))
    (hle : ∀ x ∈ X, ∀ n, obj x ≤ surr x (ySeq n)) (haux : ∀ x ∈ X, surr x (aux x) = obj x) :
    Antitone (fun n ↦ obj (xSeq n)) :=
  antitone_nat_of_succ_le fun n ↦ (hle _ (hx (n + 1)) n).trans
    ((hmin n (hx n)).trans_eq (by dsimp only; rw [hy n, haux _ (hx n)]))
end MPSurrogateHelpers

section SingleProductMP
variable {V : Type*}

/-- Single-product multiplicative programming objective `E(x) + A(x) * B(x)`. -/
noncomputable def mpObj (E A B : V → ℝ) (x : V) : ℝ := E x + A x * B x
theorem mpObj_def (E A B : V → ℝ) : mpObj E A B = fun x ↦ E x + A x * B x := by rfl
@[simp, grind =] theorem mpObj_apply (E A B : V → ℝ) (x : V) :
    mpObj E A B x = E x + A x * B x := by rfl
/-- Quadratic product surrogate `A(x)^2 * y + B(x)^2 / (4 * y)` for `A(x) * B(x)`. -/
noncomputable def zhaoMPProdSurrogate (A B : V → ℝ) (x : V) (y : ℝ) : ℝ :=
  (A x) ^ 2 * y + (B x) ^ 2 / (4 * y)
theorem zhaoMPProdSurrogate_def (A B : V → ℝ) :
    zhaoMPProdSurrogate A B = fun x y ↦ (A x) ^ 2 * y + (B x) ^ 2 / (4 * y) := by rfl
@[simp, grind =] theorem zhaoMPProdSurrogate_apply (A B : V → ℝ) (x : V) (y : ℝ) :
    zhaoMPProdSurrogate A B x y = (A x) ^ 2 * y + (B x) ^ 2 / (4 * y) := by rfl
/-- Transformed single-product multiplicative objective `E(x) + zhaoMPProdSurrogate A B x y`. -/
noncomputable def zhaoMPObj (E A B : V → ℝ) (x : V) (y : ℝ) : ℝ :=
  E x + zhaoMPProdSurrogate A B x y
theorem zhaoMPObj_def (E A B : V → ℝ) :
    zhaoMPObj E A B = fun x y ↦ E x + zhaoMPProdSurrogate A B x y := by rfl
@[simp, grind =] theorem zhaoMPObj_apply (E A B : V → ℝ) (x : V) (y : ℝ) :
    zhaoMPObj E A B x y = E x + zhaoMPProdSurrogate A B x y := by rfl
/-- Optimal auxiliary variable `B(x) / (2 * A(x))` for the quadratic product surrogate. -/
noncomputable def zhaoMPAux (A B : V → ℝ) (x : V) : ℝ := B x / (2 * A x)
theorem zhaoMPAux_def (A B : V → ℝ) : zhaoMPAux A B = fun x ↦ B x / (2 * A x) := by rfl
@[simp, grind =] theorem zhaoMPAux_apply (A B : V → ℝ) (x : V) :
    zhaoMPAux A B x = B x / (2 * A x) := by rfl
/-- Strict positivity of `zhaoMPAux A B x` when `A(x) > 0` and `B(x) > 0`. -/
theorem zhaoMPAux_pos {A B : V → ℝ} {x : V} (hA : 0 < A x) (hB : 0 < B x) :
    0 < zhaoMPAux A B x := by rw [zhaoMPAux_apply]; positivity
/-- Completing-the-square identity for `zhaoMPProdSurrogate A B x y - A(x) * B(x)`. -/
theorem zhaoMPProdSurrogate_sub_mul_eq_sq (A B : V → ℝ) (x : V) {y : ℝ} (hy : 0 < y) :
    zhaoMPProdSurrogate A B x y - A x * B x =
      (A x * Real.sqrt y - B x / (2 * Real.sqrt y)) ^ 2 := by
  set s := Real.sqrt y; have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  rw [zhaoMPProdSurrogate_apply, ← Real.sq_sqrt hy.le]; field_simp [hs_ne]; ring
/-- For `y > 0`, `zhaoMPProdSurrogate A B x y` upper-bounds `A(x) * B(x)`. -/
theorem mul_le_zhaoMPProdSurrogate (A B : V → ℝ) (x : V) {y : ℝ} (hy : 0 < y) :
    A x * B x ≤ zhaoMPProdSurrogate A B x y := by
  linarith [zhaoMPProdSurrogate_sub_mul_eq_sq A B x hy,
    sq_nonneg (A x * Real.sqrt y - B x / (2 * Real.sqrt y))]
/-- For `y > 0`, `zhaoMPObj E A B x y` upper-bounds `mpObj E A B x`. -/
theorem mpObj_le_zhaoMPObj (E A B : V → ℝ) (x : V) {y : ℝ} (hy : 0 < y) :
    mpObj E A B x ≤ zhaoMPObj E A B x y :=
  add_le_add_right (mul_le_zhaoMPProdSurrogate A B x hy) (E x)
/-- Evaluating `zhaoMPProdSurrogate` at `zhaoMPAux A B x` recovers `A(x) * B(x)`. -/
theorem zhaoMPProdSurrogate_aux (A B : V → ℝ) (x : V) (hA : A x ≠ 0) (hB : B x ≠ 0) :
    zhaoMPProdSurrogate A B x (zhaoMPAux A B x) = A x * B x := by
  rw [zhaoMPProdSurrogate_apply, zhaoMPAux_apply]; field_simp; ring
/-- Evaluating `zhaoMPObj` at `zhaoMPAux A B x` recovers `mpObj E A B x`. -/
theorem zhaoMPObj_aux (E A B : V → ℝ) (x : V) (hA : A x ≠ 0) (hB : B x ≠ 0) :
    zhaoMPObj E A B x (zhaoMPAux A B x) = mpObj E A B x := by
  rw [zhaoMPObj_apply, mpObj_apply, zhaoMPProdSurrogate_aux A B x hA hB]
/-- Equality `zhaoMPProdSurrogate A B x y = A(x) * B(x)` iff `y = zhaoMPAux A B x`. -/
theorem zhaoMPProdSurrogate_eq_mul_iff {A B : V → ℝ} {x : V} {y : ℝ}
    (hA : 0 < A x) (hB : 0 < B x) (hy : 0 < y) :
    zhaoMPProdSurrogate A B x y = A x * B x ↔ y = zhaoMPAux A B x := by
  refine ⟨fun heq ↦ ?_, fun hy_eq ↦ by rw [hy_eq, zhaoMPProdSurrogate_aux A B x hA.ne' hB.ne']⟩
  have hsq0 : (A x * Real.sqrt y - B x / (2 * Real.sqrt y)) ^ 2 = 0 := by
    rw [← zhaoMPProdSurrogate_sub_mul_eq_sq A B x hy, heq, sub_self]
  have hdiff := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hsqrt_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have h1 := congr_arg (fun t ↦ t * (2 * Real.sqrt y)) hdiff
  change A x * Real.sqrt y * (2 * Real.sqrt y) = B x / (2 * Real.sqrt y) * (2 * Real.sqrt y) at h1
  rw [div_mul_cancel₀ (B x) (by positivity)] at h1
  have hmul : 2 * A x * y = B x := by rw [← Real.mul_self_sqrt hy.le]; linarith
  rw [zhaoMPAux_apply, eq_div_iff (by positivity)]; linarith
/-- Equality `zhaoMPObj E A B x y = mpObj E A B x` iff `y = zhaoMPAux A B x`. -/
theorem zhaoMPObj_eq_mpObj_iff (E : V → ℝ) {A B : V → ℝ} {x : V} {y : ℝ}
    (hA : 0 < A x) (hB : 0 < B x) (hy : 0 < y) :
    zhaoMPObj E A B x y = mpObj E A B x ↔ y = zhaoMPAux A B x := by
  rw [zhaoMPObj_apply, mpObj_apply, add_left_cancel_iff]
  exact zhaoMPProdSurrogate_eq_mul_iff hA hB hy
/-- `zhaoMPAux A B x` minimizes `y ↦ zhaoMPObj E A B x y` on `(0, ∞)` with minimum `mpObj`. -/
theorem isLeast_zhaoMPObj_aux (E A B : V → ℝ) {x : V} (hA : 0 < A x) (hB : 0 < B x) :
    IsLeast ((fun y ↦ zhaoMPObj E A B x y) '' Set.Ioi 0) (mpObj E A B x) ∧
      IsMinOn (fun y ↦ zhaoMPObj E A B x y) (Set.Ioi 0) (zhaoMPAux A B x) :=
  ⟨⟨⟨zhaoMPAux A B x, zhaoMPAux_pos hA hB, zhaoMPObj_aux E A B x hA.ne' hB.ne'⟩,
    by rintro _ ⟨y, hy, rfl⟩; exact mpObj_le_zhaoMPObj E A B x hy⟩,
   fun y hy ↦ by
    change zhaoMPObj E A B x (zhaoMPAux A B x) ≤ zhaoMPObj E A B x y
    rw [zhaoMPObj_aux E A B x hA.ne' hB.ne']; exact mpObj_le_zhaoMPObj E A B x hy⟩
/-- Convexity of `x ↦ zhaoMPProdSurrogate A B x y` on `X` for fixed `y > 0`. -/
theorem convexOn_zhaoMPProdSurrogate [AddCommMonoid V] [Module ℝ V] {X : Set V} {A B : V → ℝ}
    {y : ℝ} (hA_conv : ConvexOn ℝ X A) (hA_nn : ∀ x ∈ X, 0 ≤ A x)
    (hB_conv : ConvexOn ℝ X B) (hB_nn : ∀ x ∈ X, 0 ≤ B x) (hy : 0 < y) :
    ConvexOn ℝ X (fun x ↦ zhaoMPProdSurrogate A B x y) :=
  (((convexOn_sq_of_convexOn_nonneg hA_conv hA_nn).smul hy.le).add
    ((convexOn_sq_of_convexOn_nonneg hB_conv hB_nn).smul
      (by positivity : 0 ≤ 1 / (4 * y)))).congr
    fun x _ ↦ by simp only [Pi.add_apply, zhaoMPProdSurrogate_apply, smul_eq_mul]; ring
/-- Convexity of `x ↦ zhaoMPObj E A B x y` on `X` for fixed `y > 0`. -/
theorem convexOn_zhaoMPObj [AddCommMonoid V] [Module ℝ V] {X : Set V} {E A B : V → ℝ} {y : ℝ}
    (hE : ConvexOn ℝ X E) (hA_conv : ConvexOn ℝ X A) (hA_nn : ∀ x ∈ X, 0 ≤ A x)
    (hB_conv : ConvexOn ℝ X B) (hB_nn : ∀ x ∈ X, 0 ≤ B x) (hy : 0 < y) :
    ConvexOn ℝ X (fun x ↦ zhaoMPObj E A B x y) :=
  hE.add (convexOn_zhaoMPProdSurrogate hA_conv hA_nn hB_conv hB_nn hy)
/-- Global minimizer equivalence between `mpObj E A B` on `X` and `zhaoMPObj` on `X × (0, ∞)`. -/
theorem isMinOn_mpObj_iff_zhaoMPObj {X : Set V} {E A B : V → ℝ} {xStar : V} (hxStar : xStar ∈ X)
    (hA : ∀ x ∈ X, 0 < A x) (hB : ∀ x ∈ X, 0 < B x) :
    IsMinOn (mpObj E A B) X xStar ↔ IsMinOn (fun p : V × ℝ ↦ zhaoMPObj E A B p.1 p.2)
      (X ×ˢ Set.Ioi 0) (xStar, zhaoMPAux A B xStar) :=
  isMinOn_iff_mp_surrogate hxStar (fun x hx ↦ zhaoMPAux_pos (hA x hx) (hB x hx))
    (fun x _ _ hy ↦ mpObj_le_zhaoMPObj E A B x hy)
    (fun x hx ↦ zhaoMPObj_aux E A B x (hA x hx).ne' (hB x hx).ne')
/-- Alternating optimization sequence predicate for single-product multiplicative programming. -/
def ZhaoMPAOSeq (X : Set V) (E A B : V → ℝ) (xSeq : ℕ → V) (ySeq : ℕ → ℝ) : Prop :=
  (∀ n, xSeq n ∈ X) ∧ (∀ n, ySeq n = zhaoMPAux A B (xSeq n)) ∧
    (∀ n, IsMinOn (fun x ↦ zhaoMPObj E A B x (ySeq n)) X (xSeq (n + 1)))
theorem zhaoMPAOSeq_def (X : Set V) (E A B : V → ℝ) (xSeq : ℕ → V) (ySeq : ℕ → ℝ) :
    ZhaoMPAOSeq X E A B xSeq ySeq = ((∀ n, xSeq n ∈ X) ∧ (∀ n, ySeq n = zhaoMPAux A B (xSeq n)) ∧
      (∀ n, IsMinOn (fun x ↦ zhaoMPObj E A B x (ySeq n)) X (xSeq (n + 1)))) := by rfl
@[simp, grind =] theorem zhaoMPAOSeq_iff (X : Set V) (E A B : V → ℝ) (xSeq : ℕ → V) (ySeq : ℕ → ℝ) :
    ZhaoMPAOSeq X E A B xSeq ySeq ↔ (∀ n, xSeq n ∈ X) ∧ (∀ n, ySeq n = zhaoMPAux A B (xSeq n)) ∧
      (∀ n, IsMinOn (fun x ↦ zhaoMPObj E A B x (ySeq n)) X (xSeq (n + 1))) := by rfl
/-- Monotone non-increasing property of `mpObj E A B` along alternating optimization iterates. -/
theorem mpObj_aoSeq_antitone {X : Set V} {E A B : V → ℝ} {xSeq : ℕ → V} {ySeq : ℕ → ℝ}
    (hao : ZhaoMPAOSeq X E A B xSeq ySeq) (hA : ∀ x ∈ X, 0 < A x) (hB : ∀ x ∈ X, 0 < B x) :
    Antitone (fun n ↦ mpObj E A B (xSeq n)) :=
  antitone_of_mp_surrogate_ao hao.1 hao.2.1 hao.2.2
    (fun x _ n ↦ mpObj_le_zhaoMPObj E A B x
      (by rw [hao.2.1 n]; exact zhaoMPAux_pos (hA _ (hao.1 n)) (hB _ (hao.1 n))))
    (fun x hx ↦ zhaoMPObj_aux E A B x (hA x hx).ne' (hB x hx).ne')
/-- Monotone non-increasing property of `zhaoMPObj E A B` along alternating optimization. -/
theorem zhaoMPObj_aoSeq_antitone {X : Set V} {E A B : V → ℝ} {xSeq : ℕ → V} {ySeq : ℕ → ℝ}
    (hao : ZhaoMPAOSeq X E A B xSeq ySeq) (hA : ∀ x ∈ X, 0 < A x) (hB : ∀ x ∈ X, 0 < B x) :
    Antitone (fun n ↦ zhaoMPObj E A B (xSeq n) (ySeq n)) := by
  have heq : (fun n ↦ zhaoMPObj E A B (xSeq n) (ySeq n)) = (fun n ↦ mpObj E A B (xSeq n)) :=
    funext fun n ↦ by
      rw [hao.2.1 n, zhaoMPObj_aux E A B _ (hA _ (hao.1 n)).ne' (hB _ (hao.1 n)).ne']
  rw [heq]; exact mpObj_aoSeq_antitone hao hA hB
end SingleProductMP

section SingleProductMPCalculus
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Fréchet derivative of `z ↦ zhaoMPProdSurrogate A B z (zhaoMPAux A B x)` at `x`. -/
theorem hasFDerivAt_zhaoMPProdSurrogate_aux {A B : V → ℝ} {x : V} {A' B' : StrongDual ℝ V}
    (hA' : HasFDerivAt A A' x) (hB' : HasFDerivAt B B' x) (hA : A x ≠ 0) (hB : B x ≠ 0) :
    HasFDerivAt (fun z ↦ zhaoMPProdSurrogate A B z (zhaoMPAux A B x))
      ((A x) • B' + (B x) • A') x := by
  set y := zhaoMPAux A B x
  have h1 : HasFDerivAt (fun z ↦ (A z) ^ 2 * y) ((y * (2 * A x)) • A') x := by
    have hsq : HasFDerivAt (fun z ↦ (A z) ^ 2) ((2 * A x) • A') x := by
      simpa [pow_one] using hA'.pow 2
    simpa [mul_comm, smul_smul] using hsq.mul_const y
  have h2 : HasFDerivAt (fun z ↦ (B z) ^ 2 / (4 * y)) (((4 * y)⁻¹ * (2 * B x)) • B') x := by
    have hsq : HasFDerivAt (fun z ↦ (B z) ^ 2) ((2 * B x) • B') x := by
      simpa [pow_one] using hB'.pow 2
    refine ((hsq.mul_const (4 * y)⁻¹).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦
      div_eq_mul_inv ((B z) ^ 2) (4 * y))).congr_fderiv ?_
    ext v; simp only [smul_apply, smul_eq_mul]; ring
  refine (h1.fun_add h2).congr_fderiv ?_
  ext v; simp only [add_apply, smul_apply, smul_eq_mul, y, zhaoMPAux_apply]; field_simp; ring
/-- Equivalence of `HasFDerivAt` between `zhaoMPProdSurrogate` at `zhaoMPAux` and `A * B`. -/
theorem hasFDerivAt_zhaoMPProdSurrogate_eq_mul {A B : V → ℝ} {x : V} {A' B' : StrongDual ℝ V}
    (hA' : HasFDerivAt A A' x) (hB' : HasFDerivAt B B' x)
    (hA : A x ≠ 0) (hB : B x ≠ 0) (D : StrongDual ℝ V) :
    HasFDerivAt (fun z ↦ zhaoMPProdSurrogate A B z (zhaoMPAux A B x)) D x ↔
      HasFDerivAt (fun z ↦ A z * B z) D x := by
  have hsurr := hasFDerivAt_zhaoMPProdSurrogate_aux hA' hB' hA hB
  have hmul : HasFDerivAt (fun z ↦ A z * B z) ((A x) • B' + (B x) • A') x := hA'.fun_mul hB'
  exact ⟨fun h ↦ by rwa [h.unique hsurr], fun h ↦ by rwa [h.unique hmul]⟩
/-- Fréchet derivative equality between `zhaoMPProdSurrogate` at `zhaoMPAux` and `A * B`. -/
theorem fderiv_zhaoMPProdSurrogate_eq_mul {A B : V → ℝ} {x : V}
    (hA' : DifferentiableAt ℝ A x) (hB' : DifferentiableAt ℝ B x) (hA : A x ≠ 0) (hB : B x ≠ 0) :
    fderiv ℝ (fun z ↦ zhaoMPProdSurrogate A B z (zhaoMPAux A B x)) x =
      fderiv ℝ (fun z ↦ A z * B z) x := by
  rw [(hasFDerivAt_zhaoMPProdSurrogate_aux hA'.hasFDerivAt hB'.hasFDerivAt hA hB).fderiv,
    (hA'.hasFDerivAt.fun_mul hB'.hasFDerivAt).fderiv]
/-- Fréchet derivative equality between `zhaoMPObj` at `zhaoMPAux A B x` and `mpObj E A B`. -/
theorem fderiv_zhaoMPObj_eq_mpObj {E A B : V → ℝ} {x : V} (hE' : DifferentiableAt ℝ E x)
    (hA' : DifferentiableAt ℝ A x) (hB' : DifferentiableAt ℝ B x) (hA : A x ≠ 0) (hB : B x ≠ 0) :
    fderiv ℝ (fun z ↦ zhaoMPObj E A B z (zhaoMPAux A B x)) x = fderiv ℝ (mpObj E A B) x := by
  have hsurr := hasFDerivAt_zhaoMPProdSurrogate_aux hA'.hasFDerivAt hB'.hasFDerivAt hA hB
  have hmul := hA'.hasFDerivAt.fun_mul hB'.hasFDerivAt
  change fderiv ℝ (fun z ↦ E z + zhaoMPProdSurrogate A B z (zhaoMPAux A B x)) x =
    fderiv ℝ (fun z ↦ E z + A z * B z) x
  rw [(hE'.hasFDerivAt.fun_add hsurr).fderiv, (hE'.hasFDerivAt.fun_add hmul).fderiv]
/-- KKT stationary-point equivalence between `zhaoMPObj` at `zhaoMPAux A B x` and `mpObj`. -/
theorem isKKTPoint_zhaoMPObj_iff_mpObj {ιEq ιIneq : Type*} [Fintype ιEq] [Fintype ιIneq]
    {E A B : V → ℝ} {eqCon : ιEq → V → ℝ} {ineqCon : ιIneq → V → ℝ} {x : V}
    (μ : ιEq → ℝ) (lam : ιIneq → ℝ) (hE' : DifferentiableAt ℝ E x)
    (hA' : DifferentiableAt ℝ A x) (hB' : DifferentiableAt ℝ B x) (hA : A x ≠ 0) (hB : B x ≠ 0) :
    (NonlinearProgram.mk (fun z ↦ zhaoMPObj E A B z (zhaoMPAux A B x)) eqCon ineqCon).IsKKTPoint
      x μ lam ↔ (NonlinearProgram.mk (mpObj E A B) eqCon ineqCon).IsKKTPoint x μ lam := by
  simp only [NonlinearProgram.isKKTPoint_iff, NonlinearProgram.isFeasible_iff,
    fderiv_zhaoMPObj_eq_mpObj hE' hA' hB' hA hB]
/-- Under LICQ, an alternating-optimization fixed point is a KKT point of `mpObj`. -/
theorem isKKTPoint_mpObj_of_ao_fixedPoint [CompleteSpace V] {ιEq ιIneq : Type*}
    [Fintype ιEq] [Fintype ιIneq] {E A B : V → ℝ} {eqCon : ιEq → V → ℝ} {ineqCon : ιIneq → V → ℝ}
    {xStar : V} {yStar : ℝ}
    (hfeas : (NonlinearProgram.mk (mpObj E A B) eqCon ineqCon).IsFeasible xStar)
    (hyStar : yStar = zhaoMPAux A B xStar)
    (hmin : IsLocalMinOn (fun z ↦ zhaoMPObj E A B z yStar)
      (NonlinearProgram.mk (mpObj E A B) eqCon ineqCon).feasibleSet xStar)
    (hE' : DifferentiableAt ℝ E xStar) (hA' : DifferentiableAt ℝ A xStar)
    (hB' : DifferentiableAt ℝ B xStar) (hA : A xStar ≠ 0) (hB : B xStar ≠ 0)
    (hEq : ∀ i, HasStrictFDerivAt (eqCon i) (fderiv ℝ (eqCon i) xStar) xStar)
    (hIneq : ∀ j, HasStrictFDerivAt (ineqCon j) (fderiv ℝ (ineqCon j) xStar) xStar)
    (hlicq : (NonlinearProgram.mk (mpObj E A B) eqCon ineqCon).HasLICQ xStar) :
    ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ),
      (NonlinearProgram.mk (mpObj E A B) eqCon ineqCon).IsKKTPoint xStar μ lam := by
  subst hyStar
  let Pz : NonlinearProgram V ιEq ιIneq :=
    ⟨fun z ↦ zhaoMPObj E A B z (zhaoMPAux A B xStar), eqCon, ineqCon⟩
  have hObj := hE'.add ((hasFDerivAt_zhaoMPProdSurrogate_aux hA'.hasFDerivAt hB'.hasFDerivAt
    hA hB).differentiableAt)
  obtain ⟨μ, lam, hkkt⟩ :=
    Pz.exists_isKKTPoint_of_isLocalMinOn_hasLICQ hfeas hmin hObj hEq hIneq hlicq
  exact ⟨μ, lam, (isKKTPoint_zhaoMPObj_iff_mpObj μ lam hE' hA' hB' hA hB).mp hkkt⟩
/-- Under Slater strict feasibility for convex inequalities `Q q x ≤ 0` and affine equalities
`L r x - c r = 0`, an alternating-optimization fixed point is a KKT point of `mpObj`. -/
theorem exists_isKKTPoint_mpObj_of_ao_fixedPoint_slater {ιEq ιIneq : Type*}
    [Fintype ιEq] [Fintype ιIneq] {E A B : V → ℝ} {L : ιEq → StrongDual ℝ V} {c : ιEq → ℝ}
    {Q : ιIneq → V → ℝ} {xStar : V} {yStar : ℝ}
    (hE_conv : ConvexOn ℝ {x : V | ∀ r, L r x - c r = 0} E)
    (hA_conv : ConvexOn ℝ {x : V | ∀ r, L r x - c r = 0} A)
    (hA_pos : ∀ x, (∀ r, L r x - c r = 0) → 0 < A x)
    (hB_conv : ConvexOn ℝ {x : V | ∀ r, L r x - c r = 0} B)
    (hB_pos : ∀ x, (∀ r, L r x - c r = 0) → 0 < B x)
    (hQ_conv : ∀ q, ConvexOn ℝ {x : V | ∀ r, L r x - c r = 0} (Q q))
    (hslater : TauCeti.HasSlaterCondition {x : V | ∀ r, L r x - c r = 0} Q)
    (hfeas : (NonlinearProgram.mk (mpObj E A B)
      (fun r x ↦ L r x - c r) (fun q x ↦ -Q q x)).IsFeasible xStar)
    (hyStar : yStar = zhaoMPAux A B xStar)
    (hmin : IsMinOn (fun x ↦ zhaoMPObj E A B x yStar)
      (NonlinearProgram.mk (mpObj E A B) (fun r x ↦ L r x - c r) (fun q x ↦ -Q q x)).feasibleSet
        xStar)
    (hE' : DifferentiableAt ℝ E xStar) (hA' : DifferentiableAt ℝ A xStar)
    (hB' : DifferentiableAt ℝ B xStar) (hQ' : ∀ q, DifferentiableAt ℝ (Q q) xStar) :
    ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ),
      (NonlinearProgram.mk (mpObj E A B) (fun r x ↦ L r x - c r)
        (fun q x ↦ -Q q x)).IsKKTPoint xStar μ lam := by
  subst hyStar
  have hAx : 0 < A xStar := hA_pos xStar hfeas.1; have hBx : 0 < B xStar := hB_pos xStar hfeas.1
  have hf₀_conv := convexOn_zhaoMPObj hE_conv hA_conv (fun x hx ↦ (hA_pos x hx).le) hB_conv
    (fun x hx ↦ (hB_pos x hx).le) (zhaoMPAux_pos hAx hBx)
  have hf₀' := hE'.add ((hasFDerivAt_zhaoMPProdSurrogate_aux hA'.hasFDerivAt hB'.hasFDerivAt
    hAx.ne' hBx.ne').differentiableAt)
  obtain ⟨μ, lam, hkkt⟩ :=
    (feasible_and_isMinOn_iff_exists_isKKTPoint_of_slater hf₀_conv hQ_conv hslater hf₀' hQ').mp
      ⟨hfeas, hmin⟩
  exact ⟨μ, lam, (isKKTPoint_zhaoMPObj_iff_mpObj μ lam hE' hA' hB' hAx.ne' hBx.ne').mp hkkt⟩
/-- If a single-product alternating-optimization sequence `xSeq` converges to `xStar`, then `ySeq`
converges to `zhaoMPAux A B xStar` and `xStar` is a KKT point of `mpObj` under Slater's condition.
-/
theorem exists_isKKTPoint_mpObj_of_aoSeq_tendsto_slater {ιEq ιIneq : Type*}
    [Fintype ιEq] [Fintype ιIneq] {E A B : V → ℝ} {L : ιEq → StrongDual ℝ V} {c : ιEq → ℝ}
    {Q : ιIneq → V → ℝ} {xSeq : ℕ → V} {ySeq : ℕ → ℝ} {xStar : V}
    (hE_conv : ConvexOn ℝ {x : V | ∀ r, L r x - c r = 0} E)
    (hA_conv : ConvexOn ℝ {x : V | ∀ r, L r x - c r = 0} A)
    (hA_pos : ∀ x, (∀ r, L r x - c r = 0) → 0 < A x)
    (hB_conv : ConvexOn ℝ {x : V | ∀ r, L r x - c r = 0} B)
    (hB_pos : ∀ x, (∀ r, L r x - c r = 0) → 0 < B x)
    (hQ_conv : ∀ q, ConvexOn ℝ {x : V | ∀ r, L r x - c r = 0} (Q q))
    (hslater : TauCeti.HasSlaterCondition {x : V | ∀ r, L r x - c r = 0} Q)
    (hao : ZhaoMPAOSeq (NonlinearProgram.mk (mpObj E A B)
      (fun r x ↦ L r x - c r) (fun q x ↦ -Q q x)).feasibleSet E A B xSeq ySeq)
    (hxLim : Tendsto xSeq atTop (𝓝 xStar))
    (hE' : DifferentiableAt ℝ E xStar) (hA' : DifferentiableAt ℝ A xStar)
    (hB' : DifferentiableAt ℝ B xStar) (hQ' : ∀ q, DifferentiableAt ℝ (Q q) xStar) :
    Tendsto ySeq atTop (𝓝 (zhaoMPAux A B xStar)) ∧
      ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ),
        (NonlinearProgram.mk (mpObj E A B) (fun r x ↦ L r x - c r)
          (fun q x ↦ -Q q x)).IsKKTPoint xStar μ lam := by
  let P : NonlinearProgram V ιEq ιIneq := ⟨mpObj E A B, fun r x ↦ L r x - c r, fun q x ↦ -Q q x⟩
  have hfeas : P.IsFeasible xStar := by
    refine ⟨fun r ↦ ?_, fun q ↦ ?_⟩
    · have hL : Tendsto (fun n ↦ L r (xSeq n) - c r) atTop (𝓝 (L r xStar - c r)) :=
        ((L r).continuous.sub continuous_const).continuousAt.tendsto.comp hxLim
      exact tendsto_nhds_unique hL (tendsto_const_nhds.congr fun n ↦ ((hao.1 n).1 r).symm)
    · have hQ : Tendsto (fun n ↦ -Q q (xSeq n)) atTop (𝓝 (-Q q xStar)) :=
        (hQ' q).continuousAt.neg.tendsto.comp hxLim
      exact ge_of_tendsto hQ (Eventually.of_forall fun n ↦ (hao.1 n).2 q)
  have hAx : 0 < A xStar := hA_pos xStar hfeas.1; have hBx : 0 < B xStar := hB_pos xStar hfeas.1
  set yStar := zhaoMPAux A B xStar
  have hy_pos : 0 < yStar := zhaoMPAux_pos hAx hBx
  have hyLim : Tendsto ySeq atTop (𝓝 yStar) := by
    have hcont : ContinuousAt (zhaoMPAux A B) xStar := by
      simpa only [zhaoMPAux_def] using hB'.continuousAt.div₀
        (continuousAt_const.fun_mul hA'.continuousAt) (mul_ne_zero two_ne_zero hAx.ne')
    exact (hcont.tendsto.comp hxLim).congr fun n ↦ (hao.2.1 n).symm
  have hmin : IsMinOn (fun x ↦ zhaoMPObj E A B x yStar) P.feasibleSet xStar := fun x hx ↦ by
    have hL : Tendsto (fun n ↦ zhaoMPObj E A B (xSeq (n + 1)) (ySeq n)) atTop
        (𝓝 (zhaoMPObj E A B xStar yStar)) := by
      have hcont : ContinuousAt (fun p : V × ℝ ↦ zhaoMPObj E A B p.1 p.2) (xStar, yStar) := by
        have hEf : ContinuousAt (fun p : V × ℝ ↦ E p.1) (xStar, yStar) :=
          hE'.continuousAt.comp continuousAt_fst
        have hAf : ContinuousAt (fun p : V × ℝ ↦ A p.1) (xStar, yStar) :=
          hA'.continuousAt.comp continuousAt_fst
        have hBf : ContinuousAt (fun p : V × ℝ ↦ B p.1) (xStar, yStar) :=
          hB'.continuousAt.comp continuousAt_fst
        have hsnd : ContinuousAt (fun p : V × ℝ ↦ p.2) (xStar, yStar) := continuousAt_snd
        simpa only [zhaoMPObj_def, zhaoMPProdSurrogate_def] using
          hEf.fun_add (((hAf.fun_pow 2).fun_mul hsnd).fun_add
            ((hBf.fun_pow 2).div₀ (continuousAt_const.fun_mul hsnd)
              (mul_ne_zero (by norm_num) hy_pos.ne')))
      exact hcont.tendsto.comp ((hxLim.comp (tendsto_add_atTop_nat 1)).prodMk_nhds hyLim)
    have hR : Tendsto (fun n ↦ zhaoMPObj E A B x (ySeq n)) atTop (𝓝 (zhaoMPObj E A B x yStar)) := by
      have hcont : ContinuousAt (fun y : ℝ ↦ zhaoMPObj E A B x y) yStar := by
        have hid : ContinuousAt (fun y : ℝ ↦ y) yStar := continuousAt_id
        simpa only [zhaoMPObj_def, zhaoMPProdSurrogate_def] using continuousAt_const.fun_add
          ((continuousAt_const.fun_mul hid).fun_add (continuousAt_const.div₀
            (continuousAt_const.fun_mul hid) (mul_ne_zero (by norm_num) hy_pos.ne')))
      exact hcont.tendsto.comp hyLim
    exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun n ↦ hao.2.2 n hx)
  exact ⟨hyLim, exists_isKKTPoint_mpObj_of_ao_fixedPoint_slater hE_conv hA_conv hA_pos hB_conv
    hB_pos hQ_conv hslater hfeas rfl hmin hE' hA' hB' hQ'⟩
end SingleProductMPCalculus

section SumOfProductsMP
variable {V ι : Type*}

/-- Coordinatewise optimal auxiliary vector `k ↦ zhaoMPAux (A k) (B k) x`. -/
noncomputable def zhaoMPSumAux (A B : ι → V → ℝ) (x : V) (k : ι) : ℝ := zhaoMPAux (A k) (B k) x
theorem zhaoMPSumAux_def (A B : ι → V → ℝ) :
    zhaoMPSumAux A B = fun x k ↦ zhaoMPAux (A k) (B k) x := by rfl
@[simp, grind =] theorem zhaoMPSumAux_apply (A B : ι → V → ℝ) (x : V) (k : ι) :
    zhaoMPSumAux A B x k = zhaoMPAux (A k) (B k) x := by rfl
/-- Coordinatewise strict positivity of `zhaoMPSumAux`. -/
theorem zhaoMPSumAux_pos {A B : ι → V → ℝ} {x : V} {k : ι} (hA : 0 < A k x) (hB : 0 < B k x) :
    0 < zhaoMPSumAux A B x k := zhaoMPAux_pos hA hB

variable [Fintype ι]

/-- Sum-of-products multiplicative programming objective `E(x) + ∑ k, A_k(x) * B_k(x)`. -/
noncomputable def mpSumObj (E : V → ℝ) (A B : ι → V → ℝ) (x : V) : ℝ := E x + ∑ k, A k x * B k x
theorem mpSumObj_def (E : V → ℝ) (A B : ι → V → ℝ) :
    mpSumObj E A B = fun x ↦ E x + ∑ k, A k x * B k x := by rfl
@[simp, grind =] theorem mpSumObj_apply (E : V → ℝ) (A B : ι → V → ℝ) (x : V) :
    mpSumObj E A B x = E x + ∑ k, A k x * B k x := by rfl
/-- Sum-of-products quadratic surrogate `∑ k, zhaoMPProdSurrogate (A k) (B k) x (y k)`. -/
noncomputable def zhaoMPSumSurrogate (A B : ι → V → ℝ) (x : V) (y : ι → ℝ) : ℝ :=
  ∑ k, zhaoMPProdSurrogate (A k) (B k) x (y k)
theorem zhaoMPSumSurrogate_def (A B : ι → V → ℝ) :
    zhaoMPSumSurrogate A B = fun x y ↦ ∑ k, zhaoMPProdSurrogate (A k) (B k) x (y k) := by rfl
@[simp, grind =] theorem zhaoMPSumSurrogate_apply (A B : ι → V → ℝ) (x : V) (y : ι → ℝ) :
    zhaoMPSumSurrogate A B x y = ∑ k, zhaoMPProdSurrogate (A k) (B k) x (y k) := by rfl
/-- Transformed sum-of-products objective `E(x) + zhaoMPSumSurrogate A B x y`. -/
noncomputable def zhaoMPSumObj (E : V → ℝ) (A B : ι → V → ℝ) (x : V) (y : ι → ℝ) : ℝ :=
  E x + zhaoMPSumSurrogate A B x y
theorem zhaoMPSumObj_def (E : V → ℝ) (A B : ι → V → ℝ) :
    zhaoMPSumObj E A B = fun x y ↦ E x + zhaoMPSumSurrogate A B x y := by rfl
@[simp, grind =] theorem zhaoMPSumObj_apply (E : V → ℝ) (A B : ι → V → ℝ) (x : V) (y : ι → ℝ) :
    zhaoMPSumObj E A B x y = E x + zhaoMPSumSurrogate A B x y := by rfl
/-- Whenever `y k > 0` for all `k`, `zhaoMPSumObj` upper-bounds `mpSumObj`. -/
theorem mpSumObj_le_zhaoMPSumObj (E : V → ℝ) (A B : ι → V → ℝ) (x : V) {y : ι → ℝ}
    (hy : ∀ k, 0 < y k) : mpSumObj E A B x ≤ zhaoMPSumObj E A B x y :=
  add_le_add_right
    (Finset.sum_le_sum fun k _ ↦ mul_le_zhaoMPProdSurrogate (A k) (B k) x (hy k)) (E x)
/-- Evaluating `zhaoMPSumSurrogate` at `zhaoMPSumAux A B x` recovers `∑ k, A_k(x) * B_k(x)`. -/
theorem zhaoMPSumSurrogate_aux (A B : ι → V → ℝ) (x : V)
    (hA : ∀ k, A k x ≠ 0) (hB : ∀ k, B k x ≠ 0) :
    zhaoMPSumSurrogate A B x (zhaoMPSumAux A B x) = ∑ k, A k x * B k x :=
  Finset.sum_congr rfl fun k _ ↦ zhaoMPProdSurrogate_aux (A k) (B k) x (hA k) (hB k)
/-- Evaluating `zhaoMPSumObj` at `zhaoMPSumAux A B x` recovers `mpSumObj E A B x`. -/
theorem zhaoMPSumObj_aux (E : V → ℝ) (A B : ι → V → ℝ) (x : V)
    (hA : ∀ k, A k x ≠ 0) (hB : ∀ k, B k x ≠ 0) :
    zhaoMPSumObj E A B x (zhaoMPSumAux A B x) = mpSumObj E A B x := by
  rw [zhaoMPSumObj_apply, mpSumObj_apply, zhaoMPSumSurrogate_aux A B x hA hB]
/-- Equality `zhaoMPSumObj E A B x y = mpSumObj E A B x` iff `y = zhaoMPSumAux A B x`. -/
theorem zhaoMPSumObj_eq_mpSumObj_iff (E : V → ℝ) {A B : ι → V → ℝ} {x : V} {y : ι → ℝ}
    (hA : ∀ k, 0 < A k x) (hB : ∀ k, 0 < B k x) (hy : ∀ k, 0 < y k) :
    zhaoMPSumObj E A B x y = mpSumObj E A B x ↔ y = zhaoMPSumAux A B x := by
  refine ⟨fun heq ↦ funext fun k ↦ ?_,
    fun hy_eq ↦ by rw [hy_eq, zhaoMPSumObj_aux E A B x (fun i ↦ (hA i).ne') (fun i ↦ (hB i).ne')]⟩
  have hsum : ∑ i, (zhaoMPProdSurrogate (A i) (B i) x (y i) - A i x * B i x) = 0 := by
    rw [Finset.sum_sub_distrib]
    simp only [zhaoMPSumObj_apply, zhaoMPSumSurrogate_apply, mpSumObj_apply] at heq; linarith
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    sub_nonneg.mpr (mul_le_zhaoMPProdSurrogate (A i) (B i) x (hy i))).mp hsum k (Finset.mem_univ k)
  exact (zhaoMPProdSurrogate_eq_mul_iff (hA k) (hB k) (hy k)).mp (sub_eq_zero.mp hterm0)
/-- Convexity of `x ↦ zhaoMPSumSurrogate A B x y` on `X` for coordinatewise positive `y`. -/
theorem convexOn_zhaoMPSumSurrogate [AddCommMonoid V] [Module ℝ V] {X : Set V} (hX : Convex ℝ X)
    {A B : ι → V → ℝ} {y : ι → ℝ} (hA_conv : ∀ k, ConvexOn ℝ X (A k))
    (hA_nn : ∀ k, ∀ x ∈ X, 0 ≤ A k x) (hB_conv : ∀ k, ConvexOn ℝ X (B k))
    (hB_nn : ∀ k, ∀ x ∈ X, 0 ≤ B k x) (hy : ∀ k, 0 < y k) :
    ConvexOn ℝ X (fun x ↦ zhaoMPSumSurrogate A B x y) :=
  (convexOn_finset_sum Finset.univ hX fun k _ ↦
    convexOn_zhaoMPProdSurrogate (hA_conv k) (hA_nn k) (hB_conv k) (hB_nn k) (hy k)).congr
    fun x _ ↦ by rw [zhaoMPSumSurrogate_apply]
/-- Convexity of `x ↦ zhaoMPSumObj E A B x y` on `X` for coordinatewise positive `y`. -/
theorem convexOn_zhaoMPSumObj [AddCommMonoid V] [Module ℝ V] {X : Set V} {E : V → ℝ}
    {A B : ι → V → ℝ} {y : ι → ℝ} (hE : ConvexOn ℝ X E) (hA_conv : ∀ k, ConvexOn ℝ X (A k))
    (hA_nn : ∀ k, ∀ x ∈ X, 0 ≤ A k x) (hB_conv : ∀ k, ConvexOn ℝ X (B k))
    (hB_nn : ∀ k, ∀ x ∈ X, 0 ≤ B k x) (hy : ∀ k, 0 < y k) :
    ConvexOn ℝ X (fun x ↦ zhaoMPSumObj E A B x y) :=
  hE.add (convexOn_zhaoMPSumSurrogate hE.1 hA_conv hA_nn hB_conv hB_nn hy)
/-- Global minimizer equivalence between `mpSumObj E A B` and `zhaoMPSumObj E A B`. -/
theorem isMinOn_mpSumObj_iff_zhaoMPSumObj {X : Set V} {E : V → ℝ} {A B : ι → V → ℝ} {xStar : V}
    (hxStar : xStar ∈ X) (hA : ∀ k, ∀ x ∈ X, 0 < A k x) (hB : ∀ k, ∀ x ∈ X, 0 < B k x) :
    IsMinOn (mpSumObj E A B) X xStar ↔
      IsMinOn (fun p : V × (ι → ℝ) ↦ zhaoMPSumObj E A B p.1 p.2)
        (X ×ˢ {y : ι → ℝ | ∀ k, 0 < y k}) (xStar, zhaoMPSumAux A B xStar) :=
  isMinOn_iff_mp_surrogate hxStar (fun x hx k ↦ zhaoMPSumAux_pos (hA k x hx) (hB k x hx))
    (fun x _ _ hy ↦ mpSumObj_le_zhaoMPSumObj E A B x hy)
    (fun x hx ↦ zhaoMPSumObj_aux E A B x (fun k ↦ (hA k x hx).ne') (fun k ↦ (hB k x hx).ne'))
/-- Alternating optimization sequence predicate for sum-of-products multiplicative programming. -/
def ZhaoMPSumAOSeq (X : Set V) (E : V → ℝ) (A B : ι → V → ℝ)
    (xSeq : ℕ → V) (ySeq : ℕ → ι → ℝ) : Prop :=
  (∀ n, xSeq n ∈ X) ∧ (∀ n, ySeq n = zhaoMPSumAux A B (xSeq n)) ∧
    (∀ n, IsMinOn (fun x ↦ zhaoMPSumObj E A B x (ySeq n)) X (xSeq (n + 1)))
theorem zhaoMPSumAOSeq_def (X : Set V) (E : V → ℝ) (A B : ι → V → ℝ)
    (xSeq : ℕ → V) (ySeq : ℕ → ι → ℝ) : ZhaoMPSumAOSeq X E A B xSeq ySeq =
    ((∀ n, xSeq n ∈ X) ∧ (∀ n, ySeq n = zhaoMPSumAux A B (xSeq n)) ∧
      (∀ n, IsMinOn (fun x ↦ zhaoMPSumObj E A B x (ySeq n)) X (xSeq (n + 1)))) := by rfl
@[simp, grind =] theorem zhaoMPSumAOSeq_iff (X : Set V) (E : V → ℝ) (A B : ι → V → ℝ)
    (xSeq : ℕ → V) (ySeq : ℕ → ι → ℝ) : ZhaoMPSumAOSeq X E A B xSeq ySeq ↔
    (∀ n, xSeq n ∈ X) ∧ (∀ n, ySeq n = zhaoMPSumAux A B (xSeq n)) ∧
      (∀ n, IsMinOn (fun x ↦ zhaoMPSumObj E A B x (ySeq n)) X (xSeq (n + 1))) := by rfl
/-- Monotone non-increasing property of `mpSumObj E A B` along alternating optimization iterates. -/
theorem mpSumObj_aoSeq_antitone {X : Set V} {E : V → ℝ} {A B : ι → V → ℝ}
    {xSeq : ℕ → V} {ySeq : ℕ → ι → ℝ} (hao : ZhaoMPSumAOSeq X E A B xSeq ySeq)
    (hA : ∀ k, ∀ x ∈ X, 0 < A k x) (hB : ∀ k, ∀ x ∈ X, 0 < B k x) :
    Antitone (fun n ↦ mpSumObj E A B (xSeq n)) :=
  antitone_of_mp_surrogate_ao hao.1 hao.2.1 hao.2.2
    (fun x _ n ↦ mpSumObj_le_zhaoMPSumObj E A B x
      (fun k ↦ by rw [hao.2.1 n]; exact zhaoMPSumAux_pos (hA k _ (hao.1 n)) (hB k _ (hao.1 n))))
    (fun x hx ↦ zhaoMPSumObj_aux E A B x (fun k ↦ (hA k x hx).ne') (fun k ↦ (hB k x hx).ne'))
end SumOfProductsMP

section SumOfProductsMPCalculus
variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

/-- Fréchet derivative of `z ↦ zhaoMPSumSurrogate A B z (zhaoMPSumAux A B x)` at `x`. -/
theorem hasFDerivAt_zhaoMPSumSurrogate_aux {A B : ι → V → ℝ} {x : V}
    {A' B' : ι → StrongDual ℝ V} (hA' : ∀ k, HasFDerivAt (A k) (A' k) x)
    (hB' : ∀ k, HasFDerivAt (B k) (B' k) x) (hA : ∀ k, A k x ≠ 0) (hB : ∀ k, B k x ≠ 0) :
    HasFDerivAt (fun z ↦ zhaoMPSumSurrogate A B z (zhaoMPSumAux A B x))
      (∑ k, ((A k x) • B' k + (B k x) • A' k)) x :=
  HasFDerivAt.fun_sum fun k _ ↦ hasFDerivAt_zhaoMPProdSurrogate_aux (hA' k) (hB' k) (hA k) (hB k)
/-- Fréchet derivative equality between `zhaoMPSumSurrogate` at `zhaoMPSumAux` and `∑ A_k * B_k`. -/
theorem fderiv_zhaoMPSumSurrogate_eq_sum_mul {A B : ι → V → ℝ} {x : V}
    (hA' : ∀ k, DifferentiableAt ℝ (A k) x) (hB' : ∀ k, DifferentiableAt ℝ (B k) x)
    (hA : ∀ k, A k x ≠ 0) (hB : ∀ k, B k x ≠ 0) :
    fderiv ℝ (fun z ↦ zhaoMPSumSurrogate A B z (zhaoMPSumAux A B x)) x =
      fderiv ℝ (fun z ↦ ∑ k, A k z * B k z) x := by
  have h1 := hasFDerivAt_zhaoMPSumSurrogate_aux (fun k ↦ (hA' k).hasFDerivAt)
    (fun k ↦ (hB' k).hasFDerivAt) hA hB
  have h2 : HasFDerivAt (fun z ↦ ∑ k, A k z * B k z)
      (∑ k, ((A k x) • fderiv ℝ (B k) x + (B k x) • fderiv ℝ (A k) x)) x :=
    HasFDerivAt.fun_sum fun k _ ↦ (hA' k).hasFDerivAt.fun_mul (hB' k).hasFDerivAt
  rw [h1.fderiv, h2.fderiv]
/-- Fréchet derivative equality between `zhaoMPSumObj` at `zhaoMPSumAux` and `mpSumObj`. -/
theorem fderiv_zhaoMPSumObj_eq_mpSumObj {E : V → ℝ} {A B : ι → V → ℝ} {x : V}
    (hE' : DifferentiableAt ℝ E x) (hA' : ∀ k, DifferentiableAt ℝ (A k) x)
    (hB' : ∀ k, DifferentiableAt ℝ (B k) x) (hA : ∀ k, A k x ≠ 0) (hB : ∀ k, B k x ≠ 0) :
    fderiv ℝ (fun z ↦ zhaoMPSumObj E A B z (zhaoMPSumAux A B x)) x =
      fderiv ℝ (mpSumObj E A B) x := by
  have h1 := hasFDerivAt_zhaoMPSumSurrogate_aux (fun k ↦ (hA' k).hasFDerivAt)
    (fun k ↦ (hB' k).hasFDerivAt) hA hB
  have h2 : HasFDerivAt (fun z ↦ ∑ k, A k z * B k z)
      (∑ k, ((A k x) • fderiv ℝ (B k) x + (B k x) • fderiv ℝ (A k) x)) x :=
    HasFDerivAt.fun_sum fun k _ ↦ (hA' k).hasFDerivAt.fun_mul (hB' k).hasFDerivAt
  change fderiv ℝ (fun z ↦ E z + zhaoMPSumSurrogate A B z (zhaoMPSumAux A B x)) x =
    fderiv ℝ (fun z ↦ E z + ∑ k, A k z * B k z) x
  rw [(hE'.hasFDerivAt.fun_add h1).fderiv, (hE'.hasFDerivAt.fun_add h2).fderiv]
/-- KKT equivalence between `zhaoMPSumObj` at `zhaoMPSumAux A B x` and `mpSumObj`. -/
theorem isKKTPoint_zhaoMPSumObj_iff_mpSumObj {ιEq ιIneq : Type*} [Fintype ιEq] [Fintype ιIneq]
    {E : V → ℝ} {A B : ι → V → ℝ} {eqCon : ιEq → V → ℝ} {ineqCon : ιIneq → V → ℝ}
    {x : V} (μ : ιEq → ℝ) (lam : ιIneq → ℝ) (hE' : DifferentiableAt ℝ E x)
    (hA' : ∀ k, DifferentiableAt ℝ (A k) x) (hB' : ∀ k, DifferentiableAt ℝ (B k) x)
    (hA : ∀ k, A k x ≠ 0) (hB : ∀ k, B k x ≠ 0) :
    (NonlinearProgram.mk (fun z ↦ zhaoMPSumObj E A B z (zhaoMPSumAux A B x)) eqCon
      ineqCon).IsKKTPoint x μ lam ↔
      (NonlinearProgram.mk (mpSumObj E A B) eqCon ineqCon).IsKKTPoint x μ lam := by
  simp only [NonlinearProgram.isKKTPoint_iff, NonlinearProgram.isFeasible_iff,
    fderiv_zhaoMPSumObj_eq_mpSumObj hE' hA' hB' hA hB]
/-- Under LICQ, an alternating-optimization fixed point is a KKT point of `mpSumObj`. -/
theorem isKKTPoint_mpSumObj_of_ao_fixedPoint [CompleteSpace V] {ιEq ιIneq : Type*}
    [Fintype ιEq] [Fintype ιIneq] {E : V → ℝ} {A B : ι → V → ℝ}
    {eqCon : ιEq → V → ℝ} {ineqCon : ιIneq → V → ℝ} {xStar : V} {yStar : ι → ℝ}
    (hfeas : (NonlinearProgram.mk (mpSumObj E A B) eqCon ineqCon).IsFeasible xStar)
    (hyStar : yStar = zhaoMPSumAux A B xStar)
    (hmin : IsLocalMinOn (fun z ↦ zhaoMPSumObj E A B z yStar)
      (NonlinearProgram.mk (mpSumObj E A B) eqCon ineqCon).feasibleSet xStar)
    (hE' : DifferentiableAt ℝ E xStar)
    (hA' : ∀ k, DifferentiableAt ℝ (A k) xStar) (hB' : ∀ k, DifferentiableAt ℝ (B k) xStar)
    (hA : ∀ k, A k xStar ≠ 0) (hB : ∀ k, B k xStar ≠ 0)
    (hEq : ∀ i, HasStrictFDerivAt (eqCon i) (fderiv ℝ (eqCon i) xStar) xStar)
    (hIneq : ∀ j, HasStrictFDerivAt (ineqCon j) (fderiv ℝ (ineqCon j) xStar) xStar)
    (hlicq : (NonlinearProgram.mk (mpSumObj E A B) eqCon ineqCon).HasLICQ xStar) :
    ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ),
      (NonlinearProgram.mk (mpSumObj E A B) eqCon ineqCon).IsKKTPoint xStar μ lam := by
  subst hyStar
  let Pz : NonlinearProgram V ιEq ιIneq :=
    ⟨fun z ↦ zhaoMPSumObj E A B z (zhaoMPSumAux A B xStar), eqCon, ineqCon⟩
  have hObj := hE'.add ((hasFDerivAt_zhaoMPSumSurrogate_aux
    (fun k ↦ (hA' k).hasFDerivAt) (fun k ↦ (hB' k).hasFDerivAt) hA hB).differentiableAt)
  obtain ⟨μ, lam, hkkt⟩ :=
    Pz.exists_isKKTPoint_of_isLocalMinOn_hasLICQ hfeas hmin hObj hEq hIneq hlicq
  exact ⟨μ, lam, (isKKTPoint_zhaoMPSumObj_iff_mpSumObj μ lam hE' hA' hB' hA hB).mp hkkt⟩
/-- Under Slater strict feasibility for convex inequalities `Q q x ≤ 0` and affine equalities
`L r x - c r = 0`, an alternating-optimization fixed point is a KKT point of `mpSumObj`. -/
theorem exists_isKKTPoint_mpSumObj_of_ao_fixedPoint_slater {ιEq ιIneq : Type*}
    [Fintype ιEq] [Fintype ιIneq] {E : V → ℝ} {A B : ι → V → ℝ}
    {L : ιEq → StrongDual ℝ V} {c : ιEq → ℝ} {Q : ιIneq → V → ℝ} {xStar : V} {yStar : ι → ℝ}
    (hE_conv : ConvexOn ℝ {x : V | ∀ r, L r x - c r = 0} E)
    (hA_conv : ∀ k, ConvexOn ℝ {x : V | ∀ r, L r x - c r = 0} (A k))
    (hA_pos : ∀ k, ∀ x, (∀ r, L r x - c r = 0) → 0 < A k x)
    (hB_conv : ∀ k, ConvexOn ℝ {x : V | ∀ r, L r x - c r = 0} (B k))
    (hB_pos : ∀ k, ∀ x, (∀ r, L r x - c r = 0) → 0 < B k x)
    (hQ_conv : ∀ q, ConvexOn ℝ {x : V | ∀ r, L r x - c r = 0} (Q q))
    (hslater : TauCeti.HasSlaterCondition {x : V | ∀ r, L r x - c r = 0} Q)
    (hfeas : (NonlinearProgram.mk (mpSumObj E A B)
      (fun r x ↦ L r x - c r) (fun q x ↦ -Q q x)).IsFeasible xStar)
    (hyStar : yStar = zhaoMPSumAux A B xStar)
    (hmin : IsMinOn (fun x ↦ zhaoMPSumObj E A B x yStar)
      (NonlinearProgram.mk (mpSumObj E A B)
        (fun r x ↦ L r x - c r) (fun q x ↦ -Q q x)).feasibleSet xStar)
    (hE' : DifferentiableAt ℝ E xStar)
    (hA' : ∀ k, DifferentiableAt ℝ (A k) xStar) (hB' : ∀ k, DifferentiableAt ℝ (B k) xStar)
    (hQ' : ∀ q, DifferentiableAt ℝ (Q q) xStar) :
    ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ),
      (NonlinearProgram.mk (mpSumObj E A B)
        (fun r x ↦ L r x - c r) (fun q x ↦ -Q q x)).IsKKTPoint xStar μ lam := by
  subst hyStar
  have hAx : ∀ k, 0 < A k xStar := fun k ↦ hA_pos k xStar hfeas.1
  have hBx : ∀ k, 0 < B k xStar := fun k ↦ hB_pos k xStar hfeas.1
  have hf₀_conv := convexOn_zhaoMPSumObj hE_conv hA_conv (fun k x hx ↦ (hA_pos k x hx).le)
    hB_conv (fun k x hx ↦ (hB_pos k x hx).le) (fun k ↦ zhaoMPSumAux_pos (hAx k) (hBx k))
  have hf₀' := hE'.add ((hasFDerivAt_zhaoMPSumSurrogate_aux
    (fun k ↦ (hA' k).hasFDerivAt) (fun k ↦ (hB' k).hasFDerivAt)
    (fun k ↦ (hAx k).ne') (fun k ↦ (hBx k).ne')).differentiableAt)
  obtain ⟨μ, lam, hkkt⟩ :=
    (feasible_and_isMinOn_iff_exists_isKKTPoint_of_slater hf₀_conv hQ_conv hslater hf₀' hQ').mp
      ⟨hfeas, hmin⟩
  exact ⟨μ, lam, (isKKTPoint_zhaoMPSumObj_iff_mpSumObj μ lam hE' hA' hB'
    (fun k ↦ (hAx k).ne') (fun k ↦ (hBx k).ne')).mp hkkt⟩
private lemma tendsto_finset_sum_nhds {κ : Type*} (s : Finset κ) {f : κ → ℕ → ℝ}
    {a : κ → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
/-- If a sum-of-products alternating-optimization sequence `xSeq` converges to `xStar`, then `ySeq`
converges coordinatewise to `zhaoMPSumAux A B xStar` and `xStar` is a KKT point of `mpSumObj` under
Slater's condition. -/
theorem exists_isKKTPoint_mpSumObj_of_aoSeq_tendsto_slater {ιEq ιIneq : Type*}
    [Fintype ιEq] [Fintype ιIneq] {E : V → ℝ} {A B : ι → V → ℝ}
    {L : ιEq → StrongDual ℝ V} {c : ιEq → ℝ} {Q : ιIneq → V → ℝ}
    {xSeq : ℕ → V} {ySeq : ℕ → ι → ℝ} {xStar : V}
    (hE_conv : ConvexOn ℝ {x : V | ∀ r, L r x - c r = 0} E)
    (hA_conv : ∀ k, ConvexOn ℝ {x : V | ∀ r, L r x - c r = 0} (A k))
    (hA_pos : ∀ k, ∀ x, (∀ r, L r x - c r = 0) → 0 < A k x)
    (hB_conv : ∀ k, ConvexOn ℝ {x : V | ∀ r, L r x - c r = 0} (B k))
    (hB_pos : ∀ k, ∀ x, (∀ r, L r x - c r = 0) → 0 < B k x)
    (hQ_conv : ∀ q, ConvexOn ℝ {x : V | ∀ r, L r x - c r = 0} (Q q))
    (hslater : TauCeti.HasSlaterCondition {x : V | ∀ r, L r x - c r = 0} Q)
    (hao : ZhaoMPSumAOSeq (NonlinearProgram.mk (mpSumObj E A B)
      (fun r x ↦ L r x - c r) (fun q x ↦ -Q q x)).feasibleSet E A B xSeq ySeq)
    (hxLim : Tendsto xSeq atTop (𝓝 xStar))
    (hE' : DifferentiableAt ℝ E xStar)
    (hA' : ∀ k, DifferentiableAt ℝ (A k) xStar) (hB' : ∀ k, DifferentiableAt ℝ (B k) xStar)
    (hQ' : ∀ q, DifferentiableAt ℝ (Q q) xStar) :
    (∀ k, Tendsto (fun n ↦ ySeq n k) atTop (𝓝 (zhaoMPSumAux A B xStar k))) ∧
      ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ),
        (NonlinearProgram.mk (mpSumObj E A B) (fun r x ↦ L r x - c r)
          (fun q x ↦ -Q q x)).IsKKTPoint xStar μ lam := by
  let P : NonlinearProgram V ιEq ιIneq :=
    ⟨mpSumObj E A B, fun r x ↦ L r x - c r, fun q x ↦ -Q q x⟩
  have hfeas : P.IsFeasible xStar := by
    refine ⟨fun r ↦ ?_, fun q ↦ ?_⟩
    · have hL : Tendsto (fun n ↦ L r (xSeq n) - c r) atTop (𝓝 (L r xStar - c r)) :=
        ((L r).continuous.sub continuous_const).continuousAt.tendsto.comp hxLim
      exact tendsto_nhds_unique hL (tendsto_const_nhds.congr fun n ↦ ((hao.1 n).1 r).symm)
    · have hQ : Tendsto (fun n ↦ -Q q (xSeq n)) atTop (𝓝 (-Q q xStar)) :=
        (hQ' q).continuousAt.neg.tendsto.comp hxLim
      exact ge_of_tendsto hQ (Eventually.of_forall fun n ↦ (hao.1 n).2 q)
  have hAx : ∀ k, 0 < A k xStar := fun k ↦ hA_pos k xStar hfeas.1
  have hBx : ∀ k, 0 < B k xStar := fun k ↦ hB_pos k xStar hfeas.1
  set yStar : ι → ℝ := zhaoMPSumAux A B xStar
  have hy_pos : ∀ k, 0 < yStar k := fun k ↦ zhaoMPSumAux_pos (hAx k) (hBx k)
  have hyLim : ∀ k, Tendsto (fun n ↦ ySeq n k) atTop (𝓝 (yStar k)) := fun k ↦ by
    have hcont : ContinuousAt (fun z ↦ zhaoMPAux (A k) (B k) z) xStar := by
      have hkA := hAx k
      simpa only [zhaoMPAux_def] using (hB' k).continuousAt.div₀
        (continuousAt_const.fun_mul (hA' k).continuousAt) (mul_ne_zero two_ne_zero hkA.ne')
    exact (hcont.tendsto.comp hxLim).congr fun n ↦ (congrFun (hao.2.1 n) k).symm
  have hmin : IsMinOn (fun x ↦ zhaoMPSumObj E A B x yStar) P.feasibleSet xStar := fun x hx ↦ by
    have hL : Tendsto (fun n ↦ zhaoMPSumObj E A B (xSeq (n + 1)) (ySeq n)) atTop
        (𝓝 (zhaoMPSumObj E A B xStar yStar)) := by
      simp only [zhaoMPSumObj_apply, zhaoMPSumSurrogate_apply]
      refine hE'.continuousAt.tendsto.comp (hxLim.comp (tendsto_add_atTop_nat 1)) |>.add
        (tendsto_finset_sum_nhds Finset.univ fun k _ ↦ ?_)
      have hky := hy_pos k
      have hcont : ContinuousAt
          (fun p : V × ℝ ↦ zhaoMPProdSurrogate (A k) (B k) p.1 p.2) (xStar, yStar k) := by
        have hAf : ContinuousAt (fun p : V × ℝ ↦ A k p.1) (xStar, yStar k) :=
          (hA' k).continuousAt.comp continuousAt_fst
        have hBf : ContinuousAt (fun p : V × ℝ ↦ B k p.1) (xStar, yStar k) :=
          (hB' k).continuousAt.comp continuousAt_fst
        have hsnd : ContinuousAt (fun p : V × ℝ ↦ p.2) (xStar, yStar k) := continuousAt_snd
        simpa only [zhaoMPProdSurrogate_def] using
          ((hAf.fun_pow 2).fun_mul hsnd).fun_add
            ((hBf.fun_pow 2).div₀ (continuousAt_const.fun_mul hsnd)
              (mul_ne_zero (by norm_num) hky.ne'))
      exact hcont.tendsto.comp ((hxLim.comp (tendsto_add_atTop_nat 1)).prodMk_nhds (hyLim k))
    have hR : Tendsto (fun n ↦ zhaoMPSumObj E A B x (ySeq n)) atTop
        (𝓝 (zhaoMPSumObj E A B x yStar)) := by
      simp only [zhaoMPSumObj_apply, zhaoMPSumSurrogate_apply]
      refine tendsto_const_nhds.add (tendsto_finset_sum_nhds Finset.univ fun k _ ↦ ?_)
      have hky := hy_pos k
      have hcont : ContinuousAt
          (fun y : ℝ ↦ zhaoMPProdSurrogate (A k) (B k) x y) (yStar k) := by
        have hid : ContinuousAt (fun y : ℝ ↦ y) (yStar k) := continuousAt_id
        simpa only [zhaoMPProdSurrogate_def] using
          (continuousAt_const.fun_mul hid).fun_add
            (continuousAt_const.div₀ (continuousAt_const.fun_mul hid)
              (mul_ne_zero (by norm_num) hky.ne'))
      exact hcont.tendsto.comp (hyLim k)
    exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun n ↦ hao.2.2 n hx)
  exact ⟨hyLim, exists_isKKTPoint_mpSumObj_of_ao_fixedPoint_slater hE_conv hA_conv hA_pos hB_conv
    hB_pos hQ_conv hslater hfeas rfl hmin hE' hA' hB' hQ'⟩
end SumOfProductsMPCalculus

section ConcreteMPWitness
private abbrev R2 := EuclideanSpace ℝ (Fin 2)
private abbrev e0 : R2 := WithLp.toLp 2 ![1, 0]
private abbrev e1 : R2 := WithLp.toLp 2 ![0, 1]
private noncomputable abbrev slaterPt : R2 := WithLp.toLp 2 ![1 / 4, 1 / 4]
private noncomputable abbrev proj2 (i : Fin 2) : StrongDual ℝ R2 := EuclideanSpace.proj (𝕜 := ℝ) i
private lemma proj2_apply (i : Fin 2) (x : R2) : proj2 i x = x i := rfl
private def mpSimplexIneq : Fin 3 → R2 → ℝ := ![fun x ↦ x 0, fun x ↦ x 1, fun x ↦ 1 - x 0 - x 1]

private lemma fderiv_mpSimplexIneq_zero :
    fderiv ℝ (mpSimplexIneq 0) (0 : R2) = proj2 0 ∧
      fderiv ℝ (mpSimplexIneq 1) (0 : R2) = proj2 1 ∧
      fderiv ℝ (mpSimplexIneq 2) (0 : R2) = -proj2 0 - proj2 1 := by
  refine ⟨(proj2 0).hasFDerivAt.fderiv, (proj2 1).hasFDerivAt.fderiv, ?_⟩
  have h2 : mpSimplexIneq 2 = fun x : R2 ↦ 1 - x 0 - x 1 := rfl
  rw [h2]
  exact ((((proj2 0).hasFDerivAt (x := 0)).const_sub 1).fun_sub
    ((proj2 1).hasFDerivAt (x := 0))).fderiv

/-- Concrete two-product multiplicative program on `EuclideanSpace ℝ (Fin 2)` over the unit
simplex where `A k` and `B k` are non-constant positive convex functions, both `∑ k, A_k * B_k`
and `mpSumObj E A B` are genuinely non-convex, and the quadratic surrogate is convex while
jointly satisfying Slater regularity, LICQ, KKT, and alternating-optimization optimality. -/
theorem exists_mpSum_kkt_and_ao_witness_fin2 :
    ∃ (E : EuclideanSpace ℝ (Fin 2) → ℝ) (A B : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (ineqCon : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (xStar : EuclideanSpace ℝ (Fin 2)) (yStar : Fin 2 → ℝ) (lamStar : Fin 3 → ℝ),
      let P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) Empty (Fin 3) :=
        ⟨mpSumObj E A B, isEmptyElim, ineqCon⟩
      let Pz : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) Empty (Fin 3) :=
        ⟨fun x ↦ zhaoMPSumObj E A B x yStar, isEmptyElim, ineqCon⟩
      ConvexOn ℝ P.feasibleSet E ∧
      (∀ k, ConvexOn ℝ P.feasibleSet (A k)) ∧ (∀ k, ∀ x ∈ P.feasibleSet, 0 < A k x) ∧
      (∀ k, ConvexOn ℝ P.feasibleSet (B k)) ∧ (∀ k, ∀ x ∈ P.feasibleSet, 0 < B k x) ∧
      ¬ ConvexOn ℝ P.feasibleSet (fun x ↦ ∑ k, A k x * B k x) ∧
      ¬ ConvexOn ℝ P.feasibleSet P.obj ∧
      TauCeti.HasSlaterCondition Set.univ (fun j x ↦ -ineqCon j x) ∧
      yStar = zhaoMPSumAux A B xStar ∧ ConvexOn ℝ P.feasibleSet Pz.obj ∧
      ZhaoMPSumAOSeq P.feasibleSet E A B (fun _ ↦ xStar) (fun _ ↦ yStar) ∧
      P.HasLICQ xStar ∧ Pz.IsKKTPoint xStar isEmptyElim lamStar ∧
      P.IsKKTPoint xStar isEmptyElim lamStar ∧ IsMinOn P.obj P.feasibleSet xStar := by
  let E : R2 → ℝ := fun x ↦ 2 * (x 0 + x 1); let A : Fin 2 → R2 → ℝ := fun k x ↦ x k + 1
  let B : Fin 2 → R2 → ℝ := fun k x ↦ 2 - x k
  let xStar : R2 := 0; let yStar : Fin 2 → ℝ := zhaoMPSumAux A B xStar
  let lamStar : Fin 3 → ℝ := ![3, 3, 0]
  let P : NonlinearProgram R2 Empty (Fin 3) := ⟨mpSumObj E A B, isEmptyElim, mpSimplexIneq⟩
  let Pz : NonlinearProgram R2 Empty (Fin 3) :=
    ⟨fun x ↦ zhaoMPSumObj E A B x yStar, isEmptyElim, mpSimplexIneq⟩
  have hmem : ∀ {x : R2}, x ∈ P.feasibleSet ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 := fun {x} ↦
    ⟨fun ⟨_, h⟩ ↦ ⟨h 0, h 1, by have h2 : 0 ≤ 1 - x 0 - x 1 := h 2; linarith⟩,
     fun ⟨h0, h1, h2⟩ ↦ ⟨isEmptyElim, fun j ↦ by
      fin_cases j
      · exact h0
      · exact h1
      · change 0 ≤ 1 - x 0 - x 1; linarith⟩⟩
  have hX_conv : Convex ℝ P.feasibleSet := fun x hx y hy a b ha hb hab ↦ by
    obtain ⟨hx0, hx1, hxs⟩ := hmem.mp hx; obtain ⟨hy0, hy1, hys⟩ := hmem.mp hy
    refine hmem.mpr ?_; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by positivity, by positivity, by nlinarith⟩
  have hE_conv : ConvexOn ℝ P.feasibleSet E :=
    (((proj2 0).toLinearMap.convexOn hX_conv).add
      ((proj2 1).toLinearMap.convexOn hX_conv)).smul (by norm_num : (0 : ℝ) ≤ 2)
  have hA_conv : ∀ k, ConvexOn ℝ P.feasibleSet (A k) := fun k ↦
    ((proj2 k).toLinearMap.convexOn hX_conv).add_const 1
  have hB_conv : ∀ k, ConvexOn ℝ P.feasibleSet (B k) := fun k ↦
    (((-1 : ℝ) • (proj2 k).toLinearMap).convexOn hX_conv).add_const 2 |>.congr fun x _ ↦ by
      simp [B, sub_eq_neg_add]
  have hcoord : ∀ k, ∀ x ∈ P.feasibleSet, 0 ≤ x k ∧ x k ≤ 1 := fun k x hx ↦ by
    obtain ⟨hx0, hx1, hxs⟩ := hmem.mp hx
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one] <;> exact ⟨by assumption, by linarith⟩
  have hA_pos : ∀ k, ∀ x ∈ P.feasibleSet, 0 < A k x := fun k x hx ↦ by
    have := (hcoord k x hx).1; dsimp [A]; linarith
  have hB_pos : ∀ k, ∀ x ∈ P.feasibleSet, 0 < B k x := fun k x hx ↦ by
    have := (hcoord k x hx).2; dsimp [B]; linarith
  have h0_mem : (0 : R2) ∈ P.feasibleSet := hmem.mpr (by simp)
  have he0_mem : e0 ∈ P.feasibleSet := hmem.mpr (by simp)
  have hprod_not_conv : ¬ ConvexOn ℝ P.feasibleSet (fun x ↦ ∑ k, A k x * B k x) := fun hconv ↦ by
    have hm := hconv.2 h0_mem he0_mem (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [Fin.sum_univ_two, A, B, e0, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
      smul_eq_mul] at hm; norm_num at hm
  have hP_not_conv : ¬ ConvexOn ℝ P.feasibleSet P.obj := fun hconv ↦ by
    have hm := hconv.2 h0_mem he0_mem (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [P, mpSumObj_apply, Fin.sum_univ_two, E, A, B, e0,
      PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hm; norm_num at hm
  have hslater : TauCeti.HasSlaterCondition Set.univ (fun j (x : R2) ↦ -mpSimplexIneq j x) :=
    TauCeti.hasSlaterCondition_iff.mpr ⟨slaterPt, mem_univ _, fun j ↦ by
      fin_cases j
      · change -(slaterPt 0) < 0; simp
      · change -(slaterPt 1) < 0; simp
      · change -(1 - slaterPt 0 - slaterPt 1) < 0; simp; norm_num⟩
  have hfeas : P.IsFeasible xStar := h0_mem
  have hy_pos : ∀ k, 0 < yStar k := fun k ↦
    zhaoMPSumAux_pos (hA_pos k xStar hfeas) (hB_pos k xStar hfeas)
  have hmin_P : IsMinOn P.obj P.feasibleSet xStar := fun x hx ↦ by
    change mpSumObj E A B 0 ≤ mpSumObj E A B x
    simp only [mpSumObj_apply, Fin.sum_univ_two, E, A, B, PiLp.zero_apply]
    obtain ⟨hx0, hx0_1⟩ := hcoord 0 x hx; obtain ⟨hx1, hx1_1⟩ := hcoord 1 x hx; nlinarith
  have hmin_Pz : IsMinOn Pz.obj P.feasibleSet xStar := fun x hx ↦ by
    change zhaoMPSumObj E A B xStar yStar ≤ zhaoMPSumObj E A B x yStar
    rw [zhaoMPSumObj_aux E A B xStar (fun k ↦ (hA_pos k xStar hfeas).ne')
      (fun k ↦ (hB_pos k xStar hfeas).ne')]
    exact (hmin_P hx).trans (mpSumObj_le_zhaoMPSumObj E A B x hy_pos)
  have hE_fd : HasFDerivAt E ((2 : ℝ) • proj2 0 + (2 : ℝ) • proj2 1) xStar :=
    ((((proj2 0).hasFDerivAt (x := xStar)).fun_add
      ((proj2 1).hasFDerivAt (x := xStar))).const_mul 2).congr_fderiv
      (by ext v; simp [smul_add])
  have hA_fd : ∀ k, HasFDerivAt (A k) (proj2 k) xStar := fun k ↦
    ((proj2 k).hasFDerivAt (x := xStar)).add_const 1
  have hB_fd : ∀ k, HasFDerivAt (B k) (-proj2 k) xStar := fun k ↦
    ((proj2 k).hasFDerivAt (x := xStar)).const_sub 2
  have hfderiv_P : fderiv ℝ (mpSumObj E A B) xStar = (3 : ℝ) • proj2 0 + (3 : ℝ) • proj2 1 := by
    have hsum := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 2))) fun k _ ↦
      (hA_fd k).fun_mul (hB_fd k)
    refine ((hE_fd.fun_add hsum).congr_fderiv ?_).fderiv
    ext v; simp only [Fin.sum_univ_two, A, B, xStar, PiLp.zero_apply, add_apply, neg_apply,
      smul_apply, smul_eq_mul]; ring
  obtain ⟨hfd0, hfd1, hfd2⟩ := fderiv_mpSimplexIneq_zero
  have hlicq : P.HasLICQ xStar := by
    rw [P.hasLICQ_iff_forall_sum_eq_zero xStar]; intro _ lam hzero hsum
    have hlam2 : lam 2 = 0 := hzero 2 (by
      change ¬ mpSimplexIneq 2 0 = 0; change ¬ (1 - (0 : R2) 0 - (0 : R2) 1) = 0; simp)
    have hsum' : lam 0 • proj2 0 + lam 1 • proj2 1 = 0 := by
      simpa [P, Fin.sum_univ_three, xStar, hfd0, hfd1, hfd2, hlam2] using hsum
    have h0 : lam 0 = 0 := by simpa [proj2_apply, e0] using congr_arg (fun L ↦ L e0) hsum'
    have h1 : lam 1 = 0 := by simpa [proj2_apply, e1] using congr_arg (fun L ↦ L e1) hsum'
    exact ⟨funext isEmptyElim, funext fun j ↦ by fin_cases j <;> assumption⟩
  have hkkt_P : P.IsKKTPoint xStar isEmptyElim lamStar :=
    ⟨hfeas, fun j ↦ by fin_cases j <;> simp [lamStar],
      fun j ↦ by
        fin_cases j
        · change lamStar 0 * mpSimplexIneq 0 0 = 0; simp [mpSimplexIneq]
        · change lamStar 1 * mpSimplexIneq 1 0 = 0; simp [mpSimplexIneq]
        · change lamStar 2 * mpSimplexIneq 2 0 = 0; change 0 * _ = 0; ring,
      by ext v; simp [P, hfderiv_P, Fin.sum_univ_three, hfd0, hfd1, hfd2, lamStar, xStar]⟩
  exact ⟨E, A, B, mpSimplexIneq, xStar, yStar, lamStar, hE_conv, hA_conv, hA_pos, hB_conv,
    hB_pos, hprod_not_conv, hP_not_conv, hslater, rfl,
    convexOn_zhaoMPSumObj hE_conv hA_conv (fun k x hx ↦ (hA_pos k x hx).le)
      hB_conv (fun k x hx ↦ (hB_pos k x hx).le) hy_pos,
    ⟨fun _ ↦ hfeas, fun _ ↦ rfl, fun _ ↦ hmin_Pz⟩, hlicq,
    (isKKTPoint_zhaoMPSumObj_iff_mpSumObj isEmptyElim lamStar hE_fd.differentiableAt
      (fun k ↦ (hA_fd k).differentiableAt) (fun k ↦ (hB_fd k).differentiableAt)
      (fun k ↦ (hA_pos k xStar hfeas).ne') (fun k ↦ (hB_pos k xStar hfeas).ne')).mpr hkkt_P,
    hkkt_P, hmin_P⟩
end ConcreteMPWitness

end Papers.arxiv_2312_06202
