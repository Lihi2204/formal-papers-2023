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
public import Papers.arxiv_2312_06202.UpdatedTransform

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Quadratic Transform for Single-Ratio and Sum-of-Ratios Fractional Programming

Formalizes Section II-A and Section II-B of Yitong Wang, Chang Liu, and Jun Zhao, *"Transforms
for Multiplicative and Fractional Programming with Broad Applications in Edge Computing and
Communication Networks"* (`arXiv:2312.06202v1`) under standard Lean axioms.

## Main declarations
- Convexity & Slater KKT: `isConvexSet`, `isConvexSet_iff_convex`, `isConvexFunOn`,
  `isConvexFunOn_iff_convexOn`, `concaveOn_iff_neg_convexOn`, `convexOn_inv_sq_of_concaveOn_pos`,
  `feasible_and_isMinOn_iff_exists_isKKTPoint_of_slater`.
- Single-ratio FP: `fpObj`, `zhaoFPRatioSurrogate`, `zhaoFPObj`, `zhaoFPAux`, `zhaoFPAux_pos`,
  `zhaoFPRatioSurrogate_sub_div_eq_sq`, `div_le_zhaoFPRatioSurrogate`, `fpObj_le_zhaoFPObj`,
  `zhaoFPRatioSurrogate_aux`, `zhaoFPObj_aux`, `zhaoFPRatioSurrogate_eq_div_iff`,
  `zhaoFPObj_eq_fpObj_iff`, `isLeast_zhaoFPObj_aux`, `convexOn_zhaoFPRatioSurrogate`,
  `convexOn_zhaoFPObj`, `isMinOn_fpObj_iff_zhaoFPObj`, `ZhaoFPAOSeq`, `fpObj_aoSeq_antitone`,
  `zhaoFPObj_aoSeq_antitone`, `hasFDerivAt_zhaoFPRatioSurrogate_aux`,
  `hasFDerivAt_zhaoFPRatioSurrogate_eq_div`, `fderiv_zhaoFPRatioSurrogate_eq_div`,
  `fderiv_zhaoFPObj_eq_fpObj`, `isKKTPoint_zhaoFPObj_iff_fpObj`,
  `isKKTPoint_fpObj_of_ao_fixedPoint`, `exists_isKKTPoint_fpObj_of_ao_fixedPoint_slater`,
  `exists_isKKTPoint_fpObj_of_aoSeq_tendsto_slater`.
- Sum-of-ratios FP: `zhaoFPSumAux`, `zhaoFPSumAux_pos`, `fpSumObj`, `zhaoFPSumSurrogate`,
  `zhaoFPSumObj`, `fpSumObj_le_zhaoFPSumObj`, `zhaoFPSumSurrogate_aux`, `zhaoFPSumObj_aux`,
  `zhaoFPSumObj_eq_fpSumObj_iff`, `convexOn_zhaoFPSumSurrogate`, `convexOn_zhaoFPSumObj`,
  `isMinOn_fpSumObj_iff_zhaoFPSumObj`, `ZhaoFPSumAOSeq`, `fpSumObj_aoSeq_antitone`,
  `hasFDerivAt_zhaoFPSumSurrogate_aux`, `fderiv_zhaoFPSumSurrogate_eq_sum_div`,
  `fderiv_zhaoFPSumObj_eq_fpSumObj`, `isKKTPoint_zhaoFPSumObj_iff_fpSumObj`,
  `isKKTPoint_fpSumObj_of_ao_fixedPoint`, `exists_isKKTPoint_fpSumObj_of_ao_fixedPoint_slater`,
  `exists_isKKTPoint_fpSumObj_of_aoSeq_tendsto_slater`, `exists_fpSum_kkt_and_ao_witness_fin2`.

## Source correspondence
Anchored to `main.tex` (`arXiv:2312.06202v1`, lines 219–395):
- Section II-A, Definitions 1–2 and Lemma 1 (`\label{lemmaConvexityvsConcavity}`, lines 227–245):
  `isConvexSet`, `isConvexFunOn`, `concaveOn_iff_neg_convexOn`, `convexOn_inv_sq_of_concaveOn_pos`.
- Section II-B, Theorem 1, Assumption 1, Algorithm 1, and Remark 3 (lines 253–365).
- Section II-B, Corollary 1 (`\label{ProbP3}`, lines 372–394).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2312_06202

open Filter Set Optimization
open scoped Topology BigOperators

section ConvexityAndConcavity
variable {V : Type*} [AddCommMonoid V] [Module ℝ V]

/-- Segment convexity of `C`: for all `x₁, x₂ ∈ C` and `t ∈ [0, 1]`, `t • x₁ + (1 - t) • x₂ ∈ C`. -/
def isConvexSet (C : Set V) : Prop :=
  ∀ x₁ ∈ C, ∀ x₂ ∈ C, ∀ t ∈ Set.Icc (0 : ℝ) 1, t • x₁ + (1 - t) • x₂ ∈ C
theorem isConvexSet_def (C : Set V) : isConvexSet C =
    (∀ x₁ ∈ C, ∀ x₂ ∈ C, ∀ t ∈ Set.Icc (0 : ℝ) 1, t • x₁ + (1 - t) • x₂ ∈ C) := by rfl
@[simp, grind =] theorem isConvexSet_iff (C : Set V) : isConvexSet C ↔
    ∀ x₁ ∈ C, ∀ x₂ ∈ C, ∀ t ∈ Set.Icc (0 : ℝ) 1, t • x₁ + (1 - t) • x₂ ∈ C := by rfl
/-- Equivalence between segment convexity `isConvexSet C` and `Convex ℝ C`. -/
theorem isConvexSet_iff_convex (C : Set V) : isConvexSet C ↔ Convex ℝ C :=
  ⟨fun h x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ by
    rw [show b = 1 - a by linarith]; exact h x₁ hx₁ x₂ hx₂ a ⟨ha, by linarith⟩,
   fun h x₁ hx₁ x₂ hx₂ t ht ↦ h hx₁ hx₂ ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)⟩
/-- Segment convexity of `f : V → ℝ` on `S`. -/
def isConvexFunOn (S : Set V) (f : V → ℝ) : Prop := isConvexSet S ∧
  ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1, f (t • x₁ + (1 - t) • x₂) ≤ t * f x₁ + (1 - t) * f x₂
theorem isConvexFunOn_def (S : Set V) (f : V → ℝ) : isConvexFunOn S f = (isConvexSet S ∧
    ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      f (t • x₁ + (1 - t) • x₂) ≤ t * f x₁ + (1 - t) * f x₂) := by rfl
@[simp, grind =] theorem isConvexFunOn_iff (S : Set V) (f : V → ℝ) : isConvexFunOn S f ↔
    isConvexSet S ∧ ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      f (t • x₁ + (1 - t) • x₂) ≤ t * f x₁ + (1 - t) * f x₂ := by rfl
/-- Equivalence between segment convexity `isConvexFunOn S f` and `ConvexOn ℝ S f`. -/
theorem isConvexFunOn_iff_convexOn (S : Set V) (f : V → ℝ) :
    isConvexFunOn S f ↔ ConvexOn ℝ S f := by
  rw [isConvexFunOn_iff, isConvexSet_iff_convex]
  exact and_congr_right fun _ ↦ ⟨fun h x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ by
    rw [show b = 1 - a by linarith]; simpa [smul_eq_mul] using h x₁ hx₁ x₂ hx₂ a ⟨ha, by linarith⟩,
   fun h x₁ hx₁ x₂ hx₂ t ht ↦ by
    simpa [smul_eq_mul] using h hx₁ hx₂ ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)⟩
/-- A function `f` is concave on `S` if and only if `-f` is convex on `S`. -/
theorem concaveOn_iff_neg_convexOn (S : Set V) (f : V → ℝ) :
    ConcaveOn ℝ S f ↔ ConvexOn ℝ S (-f) := neg_convexOn_iff.symm
/-- If `g` is concave and strictly positive on `X`, then `x ↦ 1 / (g x) ^ 2` is convex on `X`. -/
theorem convexOn_inv_sq_of_concaveOn_pos {X : Set V} {g : V → ℝ}
    (hg : ConcaveOn ℝ X g) (hpos : ∀ x ∈ X, 0 < g x) :
    ConvexOn ℝ X (fun x ↦ 1 / (g x) ^ 2) := by
  refine ⟨hg.1, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  set u := g x₁; set v := g x₂; set w := g (a • x₁ + b • x₂)
  have hu : 0 < u := hpos x₁ hx₁; have hv : 0 < v := hpos x₂ hx₂
  have hw : 0 < w := hpos _ (hg.1 hx₁ hx₂ ha hb hab)
  have hcomb : a * u + b * v ≤ w := by simpa [smul_eq_mul, u, v, w] using hg.2 hx₁ hx₂ ha hb hab
  have huv_pos : 0 < a * u + b * v := lt_of_lt_of_le
    (by rw [show 0 < (a + b) * min u v ↔ 0 < min u v by rw [hab, one_mul]]; exact lt_min hu hv)
    (by nlinarith [min_le_left u v, min_le_right u v])
  refine (one_div_le_one_div_of_le (sq_pos_of_pos huv_pos)
    (sq_le_sq.mpr (by rw [abs_of_pos huv_pos, abs_of_pos hw]; exact hcomb))).trans ?_
  rw [div_le_iff₀ (sq_pos_of_pos huv_pos)]
  have hu2 : u ^ 2 ≠ 0 := (sq_pos_of_pos hu).ne'; have hv2 : v ^ 2 ≠ 0 := (sq_pos_of_pos hv).ne'
  have hkey : (a * (1 / u ^ 2) + b * (1 / v ^ 2)) * (a * u + b * v) ^ 2 - 1 =
      (a * b * (u - v) ^ 2 * (a * u * (u + 2 * v) + b * v * (2 * u + v))) / (u ^ 2 * v ^ 2) := by
    nth_rw 3 [show (1 : ℝ) = (a + b) ^ 3 by rw [hab, one_pow]]; field_simp; ring
  linarith [show 0 ≤ (a * b * (u - v) ^ 2 * (a * u * (u + 2 * v) + b * v * (2 * u + v))) /
    (u ^ 2 * v ^ 2) by positivity]
end ConvexityAndConcavity

section SurrogateAndSlaterHelpers
private lemma isMinOn_iff_surrogate {V W : Type*} {X : Set V} {Y : Set W}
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
private lemma antitone_of_surrogate_ao {V W : Type*} {X : Set V} {obj : V → ℝ}
    {surr : V → W → ℝ} {aux : V → W} {xSeq : ℕ → V} {ySeq : ℕ → W}
    (hx : ∀ n, xSeq n ∈ X) (hy : ∀ n, ySeq n = aux (xSeq n))
    (hmin : ∀ n, IsMinOn (fun x ↦ surr x (ySeq n)) X (xSeq (n + 1)))
    (hle : ∀ x ∈ X, ∀ n, obj x ≤ surr x (ySeq n)) (haux : ∀ x ∈ X, surr x (aux x) = obj x) :
    Antitone (fun n ↦ obj (xSeq n)) :=
  antitone_nat_of_succ_le fun n ↦ (hle _ (hx (n + 1)) n).trans
    ((hmin n (hx n)).trans_eq (by dsimp only; rw [hy n, haux _ (hx n)]))

/-- Necessary and sufficient KKT characterization for minimizing a differentiable convex objective
subject to affine equalities `L r x - c r = 0` and differentiable convex inequalities `Q q x ≤ 0`
under Slater strict feasibility. -/
theorem feasible_and_isMinOn_iff_exists_isKKTPoint_of_slater
    {V ιEq ιIneq : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ιEq] [Fintype ιIneq]
    {f₀ : V → ℝ} {L : ιEq → StrongDual ℝ V} {c : ιEq → ℝ} {Q : ιIneq → V → ℝ} {xStar : V}
    (hf₀_conv : ConvexOn ℝ {x : V | ∀ r, L r x - c r = 0} f₀)
    (hQ_conv : ∀ q, ConvexOn ℝ {x : V | ∀ r, L r x - c r = 0} (Q q))
    (hslater : TauCeti.HasSlaterCondition {x : V | ∀ r, L r x - c r = 0} Q)
    (hf₀' : DifferentiableAt ℝ f₀ xStar) (hQ' : ∀ q, DifferentiableAt ℝ (Q q) xStar) :
    let P : NonlinearProgram V ιEq ιIneq :=
      NonlinearProgram.mk f₀ (fun r x ↦ L r x - c r) (fun q x ↦ -Q q x)
    (P.IsFeasible xStar ∧ IsMinOn f₀ P.feasibleSet xStar) ↔
      ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ), P.IsKKTPoint xStar μ lam := by
  let C : Set V := {x : V | ∀ r, L r x - c r = 0}
  let P : NonlinearProgram V ιEq ιIneq := ⟨f₀, fun r x ↦ L r x - c r, fun q x ↦ -Q q x⟩
  have hC : Convex ℝ C := fun x hx y hy a b _ _ hab r ↦ by
    simp only [C, mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
    rw [show c r = (a + b) * c r by rw [hab, one_mul],
      show a * L r x + b * L r y - (a + b) * c r = a * (L r x - c r) + b * (L r y - c r) by ring,
      hx r, hy r]; ring
  have hset : TauCeti.ineqFeasibleSet C Q = P.feasibleSet := by
    ext x; simp [TauCeti.mem_ineqFeasibleSet_iff, NonlinearProgram.mem_feasibleSet_iff,
      NonlinearProgram.isFeasible_iff, C, P]
  have hfderiv_eq : ∀ r, fderiv ℝ (fun x ↦ L r x - c r) xStar = L r := fun r ↦
    (((L r).hasFDerivAt (x := xStar)).sub_const (c r)).fderiv
  have hfderiv_ineq : ∀ q, fderiv ℝ (fun x ↦ -Q q x) xStar = -fderiv ℝ (Q q) xStar :=
    fun q ↦ (hQ' q).hasFDerivAt.neg.fderiv
  have hf₀_w := hf₀'.hasFDerivAt.hasFDerivWithinAt (s := C)
  have hQ_w : ∀ q, HasFDerivWithinAt (Q q) (fderiv ℝ (Q q) xStar) C xStar :=
    fun q ↦ (hQ' q).hasFDerivAt.hasFDerivWithinAt
  refine ⟨fun ⟨hfeas, hmin⟩ ↦ ?_, fun ⟨μ, lam, hkkt⟩ ↦ ?_⟩
  · have hfeas_C : xStar ∈ TauCeti.ineqFeasibleSet C Q := by
      rwa [hset, NonlinearProgram.mem_feasibleSet_iff]
    obtain ⟨lam, hkkt_pair⟩ := (TauCeti.feasible_and_isMinOn_iff_exists_isKKTPairOn hC hf₀_conv
      hQ_conv hf₀_w hQ_w hslater).mp ⟨hfeas_C, by rwa [hset]⟩
    obtain ⟨_, _, _, hlam_nn, hcompl, hstat⟩ := TauCeti.isKKTPairOn_iff.mp hkkt_pair
    let G : StrongDual ℝ V := fderiv ℝ f₀ xStar + ∑ q, lam q • fderiv ℝ (Q q) xStar
    obtain ⟨α, _, hα⟩ := Optimization.exists_nonneg_sum_smul_eq_of_forall_nonneg
      (Sum.elim L (-L)) G fun d hd ↦ by
        have hLd : ∀ r, L r d = 0 := fun r ↦ by
          linarith [show 0 ≤ L r d from hd (Sum.inl r),
            show 0 ≤ -L r d by simpa [Sum.elim_inr, Pi.neg_apply, neg_apply] using hd (Sum.inr r)]
        simpa [G] using hstat (xStar + d) (fun r ↦ by rw [map_add, hLd r]; linarith [hfeas.1 r])
    let μ : ιEq → ℝ := fun r ↦ α (Sum.inl r) - α (Sum.inr r)
    have hμ_eq : ∑ r, μ r • L r = G := by
      rw [← hα, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ext v; simp only [μ, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, add_apply, smul_apply,
        neg_apply, smul_eq_mul]; ring
    refine ⟨μ, lam, hfeas, hlam_nn,
      fun q ↦ by change lam q * (-Q q xStar) = 0; rw [mul_neg, hcompl q, neg_zero], ?_⟩
    ext v; simp only [hfderiv_eq, hfderiv_ineq, smul_neg, Finset.sum_neg_distrib, hμ_eq, G,
      sub_apply, add_apply, neg_apply, zero_apply]; ring
  · obtain ⟨hfeas, hlam_nn, hcompl_neg, hstat⟩ := (P.isKKTPoint_iff xStar μ lam).mp hkkt
    have hfeas_C : xStar ∈ TauCeti.ineqFeasibleSet C Q := by
      rwa [hset, NonlinearProgram.mem_feasibleSet_iff]
    have hkkt_pair : TauCeti.IsKKTPairOn C f₀ Q (fderiv ℝ f₀ xStar)
        (fun q ↦ fderiv ℝ (Q q) xStar) xStar lam := by
      refine TauCeti.isKKTPairOn_iff.mpr ⟨hfeas_C, hf₀_w, hQ_w, hlam_nn,
        fun q ↦ by have h := hcompl_neg q; change lam q * (-Q q xStar) = 0 at h; linarith,
        fun x hxC ↦ ?_⟩
      have hdiff0 : ∀ r, L r (x - xStar) = 0 := fun r ↦ by
        rw [map_sub]; linarith [show L r x - c r = 0 from hxC r, hfeas.1 r]
      have heval := congr_arg (fun T : StrongDual ℝ V ↦ T (x - xStar)) hstat
      simp only [P, hfderiv_eq, hfderiv_ineq, sub_apply, sum_apply, smul_apply, neg_apply,
        zero_apply, smul_eq_mul, hdiff0, mul_zero, Finset.sum_const_zero, sub_zero, mul_neg,
        Finset.sum_neg_distrib, sub_neg_eq_add] at heval
      simp only [add_apply, sum_apply, smul_apply, smul_eq_mul]; linarith
    have hres := (TauCeti.feasible_and_isMinOn_iff_exists_isKKTPairOn hC hf₀_conv hQ_conv
      hf₀_w hQ_w hslater).mpr ⟨lam, hkkt_pair⟩
    rw [hset] at hres; exact ⟨hfeas, hres.2⟩
end SurrogateAndSlaterHelpers

section SingleRatioFP
variable {V : Type*}

/-- Single-ratio fractional programming objective `E(x) + A(x) / B(x)`. -/
noncomputable def fpObj (E A B : V → ℝ) (x : V) : ℝ := E x + A x / B x
theorem fpObj_def (E A B : V → ℝ) : fpObj E A B = fun x ↦ E x + A x / B x := by rfl
@[simp, grind =] theorem fpObj_apply (E A B : V → ℝ) (x : V) : fpObj E A B x = E x + A x / B x := by
  rfl
/-- Quadratic ratio surrogate `A(x)^2 * y + 1 / (4 * B(x)^2 * y)` for `A(x) / B(x)`. -/
noncomputable def zhaoFPRatioSurrogate (A B : V → ℝ) (x : V) (y : ℝ) : ℝ :=
  (A x) ^ 2 * y + 1 / (4 * (B x) ^ 2 * y)
theorem zhaoFPRatioSurrogate_def (A B : V → ℝ) :
    zhaoFPRatioSurrogate A B = fun x y ↦ (A x) ^ 2 * y + 1 / (4 * (B x) ^ 2 * y) := by rfl
@[simp, grind =] theorem zhaoFPRatioSurrogate_apply (A B : V → ℝ) (x : V) (y : ℝ) :
    zhaoFPRatioSurrogate A B x y = (A x) ^ 2 * y + 1 / (4 * (B x) ^ 2 * y) := by rfl
/-- Transformed single-ratio fractional objective `E(x) + zhaoFPRatioSurrogate A B x y`. -/
noncomputable def zhaoFPObj (E A B : V → ℝ) (x : V) (y : ℝ) : ℝ :=
  E x + zhaoFPRatioSurrogate A B x y
theorem zhaoFPObj_def (E A B : V → ℝ) :
    zhaoFPObj E A B = fun x y ↦ E x + zhaoFPRatioSurrogate A B x y := by rfl
@[simp, grind =] theorem zhaoFPObj_apply (E A B : V → ℝ) (x : V) (y : ℝ) :
    zhaoFPObj E A B x y = E x + zhaoFPRatioSurrogate A B x y := by rfl
/-- Optimal auxiliary variable `1 / (2 * A(x) * B(x))` for the quadratic ratio surrogate. -/
noncomputable def zhaoFPAux (A B : V → ℝ) (x : V) : ℝ := 1 / (2 * A x * B x)
theorem zhaoFPAux_def (A B : V → ℝ) : zhaoFPAux A B = fun x ↦ 1 / (2 * A x * B x) := by rfl
@[simp, grind =] theorem zhaoFPAux_apply (A B : V → ℝ) (x : V) :
    zhaoFPAux A B x = 1 / (2 * A x * B x) := by rfl
/-- Strict positivity of `zhaoFPAux A B x` when `A(x) > 0` and `B(x) > 0`. -/
theorem zhaoFPAux_pos {A B : V → ℝ} {x : V} (hA : 0 < A x) (hB : 0 < B x) :
    0 < zhaoFPAux A B x := by rw [zhaoFPAux_apply]; positivity
/-- Completing-the-square identity for `zhaoFPRatioSurrogate A B x y - A(x) / B(x)`. -/
theorem zhaoFPRatioSurrogate_sub_div_eq_sq (A B : V → ℝ) (x : V) {y : ℝ}
    (hB : B x ≠ 0) (hy : 0 < y) : zhaoFPRatioSurrogate A B x y - A x / B x =
      (A x * Real.sqrt y - 1 / (2 * B x * Real.sqrt y)) ^ 2 := by
  set s := Real.sqrt y; have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  rw [zhaoFPRatioSurrogate_apply, ← Real.sq_sqrt hy.le]; field_simp [hB, hs_ne]; ring
/-- For `B(x) ≠ 0` and `y > 0`, `zhaoFPRatioSurrogate A B x y` upper-bounds `A(x) / B(x)`. -/
theorem div_le_zhaoFPRatioSurrogate (A B : V → ℝ) (x : V) {y : ℝ} (hB : B x ≠ 0) (hy : 0 < y) :
    A x / B x ≤ zhaoFPRatioSurrogate A B x y := by
  linarith [zhaoFPRatioSurrogate_sub_div_eq_sq A B x hB hy,
    sq_nonneg (A x * Real.sqrt y - 1 / (2 * B x * Real.sqrt y))]
/-- For `B(x) ≠ 0` and `y > 0`, `zhaoFPObj E A B x y` upper-bounds `fpObj E A B x`. -/
theorem fpObj_le_zhaoFPObj (E A B : V → ℝ) (x : V) {y : ℝ} (hB : B x ≠ 0) (hy : 0 < y) :
    fpObj E A B x ≤ zhaoFPObj E A B x y :=
  add_le_add_right (div_le_zhaoFPRatioSurrogate A B x hB hy) (E x)
/-- Evaluating `zhaoFPRatioSurrogate` at `zhaoFPAux A B x` recovers `A(x) / B(x)`. -/
theorem zhaoFPRatioSurrogate_aux (A B : V → ℝ) (x : V) (hA : A x ≠ 0) (hB : B x ≠ 0) :
    zhaoFPRatioSurrogate A B x (zhaoFPAux A B x) = A x / B x := by
  rw [zhaoFPRatioSurrogate_apply, zhaoFPAux_apply]; field_simp; ring
/-- Evaluating `zhaoFPObj` at `zhaoFPAux A B x` recovers `fpObj E A B x`. -/
theorem zhaoFPObj_aux (E A B : V → ℝ) (x : V) (hA : A x ≠ 0) (hB : B x ≠ 0) :
    zhaoFPObj E A B x (zhaoFPAux A B x) = fpObj E A B x := by
  rw [zhaoFPObj_apply, fpObj_apply, zhaoFPRatioSurrogate_aux A B x hA hB]
/-- Equality `zhaoFPRatioSurrogate A B x y = A(x) / B(x)` iff `y = zhaoFPAux A B x`. -/
theorem zhaoFPRatioSurrogate_eq_div_iff {A B : V → ℝ} {x : V} {y : ℝ}
    (hA : 0 < A x) (hB : 0 < B x) (hy : 0 < y) :
    zhaoFPRatioSurrogate A B x y = A x / B x ↔ y = zhaoFPAux A B x := by
  refine ⟨fun heq ↦ ?_, fun hy_eq ↦ by rw [hy_eq, zhaoFPRatioSurrogate_aux A B x hA.ne' hB.ne']⟩
  have hsq0 : (A x * Real.sqrt y - 1 / (2 * B x * Real.sqrt y)) ^ 2 = 0 := by
    rw [← zhaoFPRatioSurrogate_sub_div_eq_sq A B x hB.ne' hy, heq, sub_self]
  have hdiff := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hsqrt_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have h1 := congr_arg (fun t ↦ t * (2 * B x * Real.sqrt y)) hdiff
  change A x * Real.sqrt y * (2 * B x * Real.sqrt y) =
    1 / (2 * B x * Real.sqrt y) * (2 * B x * Real.sqrt y) at h1
  rw [div_mul_cancel₀ 1 (by positivity)] at h1
  have hmul : 2 * A x * B x * y = 1 := by rw [← Real.mul_self_sqrt hy.le]; linarith
  rw [zhaoFPAux_apply, eq_div_iff (by positivity)]; linarith
/-- Equality `zhaoFPObj E A B x y = fpObj E A B x` iff `y = zhaoFPAux A B x`. -/
theorem zhaoFPObj_eq_fpObj_iff (E : V → ℝ) {A B : V → ℝ} {x : V} {y : ℝ}
    (hA : 0 < A x) (hB : 0 < B x) (hy : 0 < y) :
    zhaoFPObj E A B x y = fpObj E A B x ↔ y = zhaoFPAux A B x := by
  rw [zhaoFPObj_apply, fpObj_apply, add_left_cancel_iff]
  exact zhaoFPRatioSurrogate_eq_div_iff hA hB hy
/-- `zhaoFPAux A B x` minimizes `y ↦ zhaoFPObj E A B x y` on `(0, ∞)` with minimum `fpObj`. -/
theorem isLeast_zhaoFPObj_aux (E A B : V → ℝ) {x : V} (hA : 0 < A x) (hB : 0 < B x) :
    IsLeast ((fun y ↦ zhaoFPObj E A B x y) '' Set.Ioi 0) (fpObj E A B x) ∧
      IsMinOn (fun y ↦ zhaoFPObj E A B x y) (Set.Ioi 0) (zhaoFPAux A B x) :=
  ⟨⟨⟨zhaoFPAux A B x, zhaoFPAux_pos hA hB, zhaoFPObj_aux E A B x hA.ne' hB.ne'⟩,
    by rintro _ ⟨y, hy, rfl⟩; exact fpObj_le_zhaoFPObj E A B x hB.ne' hy⟩,
   fun y hy ↦ by
    change zhaoFPObj E A B x (zhaoFPAux A B x) ≤ zhaoFPObj E A B x y
    rw [zhaoFPObj_aux E A B x hA.ne' hB.ne']; exact fpObj_le_zhaoFPObj E A B x hB.ne' hy⟩
/-- Convexity of `x ↦ zhaoFPRatioSurrogate A B x y` on `X` for fixed `y > 0`. -/
theorem convexOn_zhaoFPRatioSurrogate [AddCommMonoid V] [Module ℝ V] {X : Set V} {A B : V → ℝ}
    {y : ℝ} (hA_conv : ConvexOn ℝ X A) (hA_nn : ∀ x ∈ X, 0 ≤ A x)
    (hB_conc : ConcaveOn ℝ X B) (hB_pos : ∀ x ∈ X, 0 < B x) (hy : 0 < y) :
    ConvexOn ℝ X (fun x ↦ zhaoFPRatioSurrogate A B x y) :=
  (((convexOn_sq_of_convexOn_nonneg hA_conv hA_nn).smul hy.le).add
    ((convexOn_inv_sq_of_concaveOn_pos hB_conc hB_pos).smul
      (by positivity : 0 ≤ 1 / (4 * y)))).congr
    fun x _ ↦ by simp only [Pi.add_apply, zhaoFPRatioSurrogate_apply, smul_eq_mul]; ring
/-- Convexity of `x ↦ zhaoFPObj E A B x y` on `X` for fixed `y > 0`. -/
theorem convexOn_zhaoFPObj [AddCommMonoid V] [Module ℝ V] {X : Set V} {E A B : V → ℝ} {y : ℝ}
    (hE : ConvexOn ℝ X E) (hA_conv : ConvexOn ℝ X A) (hA_nn : ∀ x ∈ X, 0 ≤ A x)
    (hB_conc : ConcaveOn ℝ X B) (hB_pos : ∀ x ∈ X, 0 < B x) (hy : 0 < y) :
    ConvexOn ℝ X (fun x ↦ zhaoFPObj E A B x y) :=
  hE.add (convexOn_zhaoFPRatioSurrogate hA_conv hA_nn hB_conc hB_pos hy)
/-- Global minimizer equivalence between `fpObj E A B` on `X` and `zhaoFPObj` on `X × (0, ∞)`. -/
theorem isMinOn_fpObj_iff_zhaoFPObj {X : Set V} {E A B : V → ℝ} {xStar : V} (hxStar : xStar ∈ X)
    (hA : ∀ x ∈ X, 0 < A x) (hB : ∀ x ∈ X, 0 < B x) :
    IsMinOn (fpObj E A B) X xStar ↔ IsMinOn (fun p : V × ℝ ↦ zhaoFPObj E A B p.1 p.2)
      (X ×ˢ Set.Ioi 0) (xStar, zhaoFPAux A B xStar) :=
  isMinOn_iff_surrogate hxStar (fun x hx ↦ zhaoFPAux_pos (hA x hx) (hB x hx))
    (fun x hx _ hy ↦ fpObj_le_zhaoFPObj E A B x (hB x hx).ne' hy)
    (fun x hx ↦ zhaoFPObj_aux E A B x (hA x hx).ne' (hB x hx).ne')
/-- Alternating optimization sequence predicate for single-ratio fractional programming. -/
def ZhaoFPAOSeq (X : Set V) (E A B : V → ℝ) (xSeq : ℕ → V) (ySeq : ℕ → ℝ) : Prop :=
  (∀ n, xSeq n ∈ X) ∧ (∀ n, ySeq n = zhaoFPAux A B (xSeq n)) ∧
    (∀ n, IsMinOn (fun x ↦ zhaoFPObj E A B x (ySeq n)) X (xSeq (n + 1)))
theorem zhaoFPAOSeq_def (X : Set V) (E A B : V → ℝ) (xSeq : ℕ → V) (ySeq : ℕ → ℝ) :
    ZhaoFPAOSeq X E A B xSeq ySeq = ((∀ n, xSeq n ∈ X) ∧ (∀ n, ySeq n = zhaoFPAux A B (xSeq n)) ∧
      (∀ n, IsMinOn (fun x ↦ zhaoFPObj E A B x (ySeq n)) X (xSeq (n + 1)))) := by rfl
@[simp, grind =] theorem zhaoFPAOSeq_iff (X : Set V) (E A B : V → ℝ) (xSeq : ℕ → V) (ySeq : ℕ → ℝ) :
    ZhaoFPAOSeq X E A B xSeq ySeq ↔ (∀ n, xSeq n ∈ X) ∧ (∀ n, ySeq n = zhaoFPAux A B (xSeq n)) ∧
      (∀ n, IsMinOn (fun x ↦ zhaoFPObj E A B x (ySeq n)) X (xSeq (n + 1))) := by rfl
/-- Monotone non-increasing property of `fpObj E A B` along an alternating optimization sequence. -/
theorem fpObj_aoSeq_antitone {X : Set V} {E A B : V → ℝ} {xSeq : ℕ → V} {ySeq : ℕ → ℝ}
    (hao : ZhaoFPAOSeq X E A B xSeq ySeq) (hA : ∀ x ∈ X, 0 < A x) (hB : ∀ x ∈ X, 0 < B x) :
    Antitone (fun n ↦ fpObj E A B (xSeq n)) :=
  antitone_of_surrogate_ao hao.1 hao.2.1 hao.2.2
    (fun x hx n ↦ fpObj_le_zhaoFPObj E A B x (hB x hx).ne'
      (by rw [hao.2.1 n]; exact zhaoFPAux_pos (hA _ (hao.1 n)) (hB _ (hao.1 n))))
    (fun x hx ↦ zhaoFPObj_aux E A B x (hA x hx).ne' (hB x hx).ne')
/-- Monotone non-increasing property of `zhaoFPObj E A B` along alternating optimization. -/
theorem zhaoFPObj_aoSeq_antitone {X : Set V} {E A B : V → ℝ} {xSeq : ℕ → V} {ySeq : ℕ → ℝ}
    (hao : ZhaoFPAOSeq X E A B xSeq ySeq) (hA : ∀ x ∈ X, 0 < A x) (hB : ∀ x ∈ X, 0 < B x) :
    Antitone (fun n ↦ zhaoFPObj E A B (xSeq n) (ySeq n)) := by
  have heq : (fun n ↦ zhaoFPObj E A B (xSeq n) (ySeq n)) = (fun n ↦ fpObj E A B (xSeq n)) :=
    funext fun n ↦ by
      rw [hao.2.1 n, zhaoFPObj_aux E A B _ (hA _ (hao.1 n)).ne' (hB _ (hao.1 n)).ne']
  rw [heq]; exact fpObj_aoSeq_antitone hao hA hB
end SingleRatioFP

section SingleRatioFPCalculus
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma hasFDerivAt_fun_div {A B : V → ℝ} {x : V} {A' B' : StrongDual ℝ V}
    (hA' : HasFDerivAt A A' x) (hB' : HasFDerivAt B B' x) (hB : B x ≠ 0) :
    HasFDerivAt (fun z ↦ A z / B z) ((1 / B x) • A' - (A x / (B x) ^ 2) • B') x := by
  have hinv : HasFDerivAt (fun z ↦ (B z)⁻¹) (-((B x) ^ 2)⁻¹ • B') x :=
    (hasDerivAt_inv hB).comp_hasFDerivAt x hB'
  refine ((hA'.fun_mul hinv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦
    div_eq_mul_inv (A z) (B z))).congr_fderiv ?_
  ext v; simp only [add_apply, smul_apply, sub_apply, smul_eq_mul]; ring
/-- Fréchet derivative of `z ↦ zhaoFPRatioSurrogate A B z (zhaoFPAux A B x)` at `x`. -/
theorem hasFDerivAt_zhaoFPRatioSurrogate_aux {A B : V → ℝ} {x : V} {A' B' : StrongDual ℝ V}
    (hA' : HasFDerivAt A A' x) (hB' : HasFDerivAt B B' x) (hA : A x ≠ 0) (hB : B x ≠ 0) :
    HasFDerivAt (fun z ↦ zhaoFPRatioSurrogate A B z (zhaoFPAux A B x))
      ((1 / B x) • A' - (A x / (B x) ^ 2) • B') x := by
  set y := zhaoFPAux A B x
  have hy_ne : y ≠ 0 := one_div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hA) hB)
  have h1 : HasFDerivAt (fun z ↦ (A z) ^ 2 * y) ((y * (2 * A x)) • A') x := by
    have hsq : HasFDerivAt (fun z ↦ (A z) ^ 2) ((2 * A x) • A') x := by
      simpa [pow_one] using hA'.pow 2
    simpa [mul_comm, smul_smul] using hsq.mul_const y
  have h2 : HasFDerivAt (fun z ↦ 1 / (4 * (B z) ^ 2 * y))
      ((-((4 * (B x) ^ 2 * y) ^ 2)⁻¹ * (4 * y * (2 * B x))) • B') x := by
    have hsq : HasFDerivAt (fun z ↦ (B z) ^ 2) ((2 * B x) • B') x := by
      simpa [pow_one] using hB'.pow 2
    have hden : HasFDerivAt (fun z ↦ 4 * (B z) ^ 2 * y) ((4 * y * (2 * B x)) • B') x :=
      ((hsq.const_mul 4).mul_const y).congr_fderiv
        (by ext v; simp only [smul_apply, smul_eq_mul]; ring)
    have hden_ne := mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (pow_ne_zero 2 hB)) hy_ne
    have hinv : HasFDerivAt (fun z ↦ (4 * (B z) ^ 2 * y)⁻¹)
        (-((4 * (B x) ^ 2 * y) ^ 2)⁻¹ • ((4 * y * (2 * B x)) • B')) x :=
      (hasDerivAt_inv hden_ne).comp_hasFDerivAt x hden
    refine (hinv.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ one_div (4 * (B z) ^ 2 * y))).congr_fderiv ?_
    ext v; simp only [smul_apply, smul_eq_mul]; ring
  refine (h1.fun_add h2).congr_fderiv ?_
  ext v; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, y, zhaoFPAux_apply]
  field_simp; ring
/-- Equivalence of `HasFDerivAt` between `zhaoFPRatioSurrogate` at `zhaoFPAux` and `A / B`. -/
theorem hasFDerivAt_zhaoFPRatioSurrogate_eq_div {A B : V → ℝ} {x : V} {A' B' : StrongDual ℝ V}
    (hA' : HasFDerivAt A A' x) (hB' : HasFDerivAt B B' x)
    (hA : A x ≠ 0) (hB : B x ≠ 0) (D : StrongDual ℝ V) :
    HasFDerivAt (fun z ↦ zhaoFPRatioSurrogate A B z (zhaoFPAux A B x)) D x ↔
      HasFDerivAt (fun z ↦ A z / B z) D x := by
  have hsurr := hasFDerivAt_zhaoFPRatioSurrogate_aux hA' hB' hA hB
  have hdiv := hasFDerivAt_fun_div hA' hB' hB
  exact ⟨fun h ↦ by rwa [h.unique hsurr], fun h ↦ by rwa [h.unique hdiv]⟩
/-- Fréchet derivative equality between `zhaoFPRatioSurrogate` at `zhaoFPAux` and `A / B`. -/
theorem fderiv_zhaoFPRatioSurrogate_eq_div {A B : V → ℝ} {x : V}
    (hA' : DifferentiableAt ℝ A x) (hB' : DifferentiableAt ℝ B x) (hA : A x ≠ 0) (hB : B x ≠ 0) :
    fderiv ℝ (fun z ↦ zhaoFPRatioSurrogate A B z (zhaoFPAux A B x)) x =
      fderiv ℝ (fun z ↦ A z / B z) x := by
  rw [(hasFDerivAt_zhaoFPRatioSurrogate_aux hA'.hasFDerivAt hB'.hasFDerivAt hA hB).fderiv,
    (hasFDerivAt_fun_div hA'.hasFDerivAt hB'.hasFDerivAt hB).fderiv]
/-- Fréchet derivative equality between `zhaoFPObj` at `zhaoFPAux A B x` and `fpObj E A B`. -/
theorem fderiv_zhaoFPObj_eq_fpObj {E A B : V → ℝ} {x : V} (hE' : DifferentiableAt ℝ E x)
    (hA' : DifferentiableAt ℝ A x) (hB' : DifferentiableAt ℝ B x) (hA : A x ≠ 0) (hB : B x ≠ 0) :
    fderiv ℝ (fun z ↦ zhaoFPObj E A B z (zhaoFPAux A B x)) x = fderiv ℝ (fpObj E A B) x := by
  have hsurr := hasFDerivAt_zhaoFPRatioSurrogate_aux hA'.hasFDerivAt hB'.hasFDerivAt hA hB
  have hdiv := hasFDerivAt_fun_div hA'.hasFDerivAt hB'.hasFDerivAt hB
  change fderiv ℝ (fun z ↦ E z + zhaoFPRatioSurrogate A B z (zhaoFPAux A B x)) x =
    fderiv ℝ (fun z ↦ E z + A z / B z) x
  rw [(hE'.hasFDerivAt.fun_add hsurr).fderiv, (hE'.hasFDerivAt.fun_add hdiv).fderiv]
/-- KKT stationary-point equivalence between `zhaoFPObj` at `zhaoFPAux A B x` and `fpObj`. -/
theorem isKKTPoint_zhaoFPObj_iff_fpObj {ιEq ιIneq : Type*} [Fintype ιEq] [Fintype ιIneq]
    {E A B : V → ℝ} {eqCon : ιEq → V → ℝ} {ineqCon : ιIneq → V → ℝ} {x : V}
    (μ : ιEq → ℝ) (lam : ιIneq → ℝ) (hE' : DifferentiableAt ℝ E x)
    (hA' : DifferentiableAt ℝ A x) (hB' : DifferentiableAt ℝ B x) (hA : A x ≠ 0) (hB : B x ≠ 0) :
    (NonlinearProgram.mk (fun z ↦ zhaoFPObj E A B z (zhaoFPAux A B x)) eqCon ineqCon).IsKKTPoint
      x μ lam ↔ (NonlinearProgram.mk (fpObj E A B) eqCon ineqCon).IsKKTPoint x μ lam := by
  simp only [NonlinearProgram.isKKTPoint_iff, NonlinearProgram.isFeasible_iff,
    fderiv_zhaoFPObj_eq_fpObj hE' hA' hB' hA hB]
/-- Under LICQ, an alternating-optimization fixed point is a KKT point of `fpObj`. -/
theorem isKKTPoint_fpObj_of_ao_fixedPoint [CompleteSpace V] {ιEq ιIneq : Type*}
    [Fintype ιEq] [Fintype ιIneq] {E A B : V → ℝ} {eqCon : ιEq → V → ℝ} {ineqCon : ιIneq → V → ℝ}
    {xStar : V} {yStar : ℝ}
    (hfeas : (NonlinearProgram.mk (fpObj E A B) eqCon ineqCon).IsFeasible xStar)
    (hyStar : yStar = zhaoFPAux A B xStar)
    (hmin : IsLocalMinOn (fun z ↦ zhaoFPObj E A B z yStar)
      (NonlinearProgram.mk (fpObj E A B) eqCon ineqCon).feasibleSet xStar)
    (hE' : DifferentiableAt ℝ E xStar) (hA' : DifferentiableAt ℝ A xStar)
    (hB' : DifferentiableAt ℝ B xStar) (hA : A xStar ≠ 0) (hB : B xStar ≠ 0)
    (hEq : ∀ i, HasStrictFDerivAt (eqCon i) (fderiv ℝ (eqCon i) xStar) xStar)
    (hIneq : ∀ j, HasStrictFDerivAt (ineqCon j) (fderiv ℝ (ineqCon j) xStar) xStar)
    (hlicq : (NonlinearProgram.mk (fpObj E A B) eqCon ineqCon).HasLICQ xStar) :
    ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ),
      (NonlinearProgram.mk (fpObj E A B) eqCon ineqCon).IsKKTPoint xStar μ lam := by
  subst hyStar
  let Pz : NonlinearProgram V ιEq ιIneq :=
    ⟨fun z ↦ zhaoFPObj E A B z (zhaoFPAux A B xStar), eqCon, ineqCon⟩
  have hObj := hE'.add ((hasFDerivAt_zhaoFPRatioSurrogate_aux hA'.hasFDerivAt hB'.hasFDerivAt
    hA hB).differentiableAt)
  obtain ⟨μ, lam, hkkt⟩ :=
    Pz.exists_isKKTPoint_of_isLocalMinOn_hasLICQ hfeas hmin hObj hEq hIneq hlicq
  exact ⟨μ, lam, (isKKTPoint_zhaoFPObj_iff_fpObj μ lam hE' hA' hB' hA hB).mp hkkt⟩
/-- Under Slater strict feasibility for convex inequalities `Q q x ≤ 0` and affine equalities
`L r x - c r = 0`, an alternating-optimization fixed point is a KKT point of `fpObj`. -/
theorem exists_isKKTPoint_fpObj_of_ao_fixedPoint_slater {ιEq ιIneq : Type*}
    [Fintype ιEq] [Fintype ιIneq] {E A B : V → ℝ} {L : ιEq → StrongDual ℝ V} {c : ιEq → ℝ}
    {Q : ιIneq → V → ℝ} {xStar : V} {yStar : ℝ}
    (hE_conv : ConvexOn ℝ {x : V | ∀ r, L r x - c r = 0} E)
    (hA_conv : ConvexOn ℝ {x : V | ∀ r, L r x - c r = 0} A)
    (hA_pos : ∀ x, (∀ r, L r x - c r = 0) → 0 < A x)
    (hB_conc : ConcaveOn ℝ {x : V | ∀ r, L r x - c r = 0} B)
    (hB_pos : ∀ x, (∀ r, L r x - c r = 0) → 0 < B x)
    (hQ_conv : ∀ q, ConvexOn ℝ {x : V | ∀ r, L r x - c r = 0} (Q q))
    (hslater : TauCeti.HasSlaterCondition {x : V | ∀ r, L r x - c r = 0} Q)
    (hfeas : (NonlinearProgram.mk (fpObj E A B)
      (fun r x ↦ L r x - c r) (fun q x ↦ -Q q x)).IsFeasible xStar)
    (hyStar : yStar = zhaoFPAux A B xStar)
    (hmin : IsMinOn (fun x ↦ zhaoFPObj E A B x yStar)
      (NonlinearProgram.mk (fpObj E A B) (fun r x ↦ L r x - c r) (fun q x ↦ -Q q x)).feasibleSet
        xStar)
    (hE' : DifferentiableAt ℝ E xStar) (hA' : DifferentiableAt ℝ A xStar)
    (hB' : DifferentiableAt ℝ B xStar) (hQ' : ∀ q, DifferentiableAt ℝ (Q q) xStar) :
    ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ),
      (NonlinearProgram.mk (fpObj E A B) (fun r x ↦ L r x - c r)
        (fun q x ↦ -Q q x)).IsKKTPoint xStar μ lam := by
  subst hyStar
  have hAx : 0 < A xStar := hA_pos xStar hfeas.1; have hBx : 0 < B xStar := hB_pos xStar hfeas.1
  have hf₀_conv := convexOn_zhaoFPObj hE_conv hA_conv (fun x hx ↦ (hA_pos x hx).le) hB_conc
    (fun x hx ↦ hB_pos x hx) (zhaoFPAux_pos hAx hBx)
  have hf₀' := hE'.add ((hasFDerivAt_zhaoFPRatioSurrogate_aux hA'.hasFDerivAt hB'.hasFDerivAt
    hAx.ne' hBx.ne').differentiableAt)
  obtain ⟨μ, lam, hkkt⟩ :=
    (feasible_and_isMinOn_iff_exists_isKKTPoint_of_slater hf₀_conv hQ_conv hslater hf₀' hQ').mp
      ⟨hfeas, hmin⟩
  exact ⟨μ, lam, (isKKTPoint_zhaoFPObj_iff_fpObj μ lam hE' hA' hB' hAx.ne' hBx.ne').mp hkkt⟩
/-- If a single-ratio alternating-optimization sequence `xSeq` converges to `xStar`, then `ySeq`
converges to `zhaoFPAux A B xStar` and `xStar` is a KKT point of `fpObj` under Slater's condition.
-/
theorem exists_isKKTPoint_fpObj_of_aoSeq_tendsto_slater {ιEq ιIneq : Type*}
    [Fintype ιEq] [Fintype ιIneq] {E A B : V → ℝ} {L : ιEq → StrongDual ℝ V} {c : ιEq → ℝ}
    {Q : ιIneq → V → ℝ} {xSeq : ℕ → V} {ySeq : ℕ → ℝ} {xStar : V}
    (hE_conv : ConvexOn ℝ {x : V | ∀ r, L r x - c r = 0} E)
    (hA_conv : ConvexOn ℝ {x : V | ∀ r, L r x - c r = 0} A)
    (hA_pos : ∀ x, (∀ r, L r x - c r = 0) → 0 < A x)
    (hB_conc : ConcaveOn ℝ {x : V | ∀ r, L r x - c r = 0} B)
    (hB_pos : ∀ x, (∀ r, L r x - c r = 0) → 0 < B x)
    (hQ_conv : ∀ q, ConvexOn ℝ {x : V | ∀ r, L r x - c r = 0} (Q q))
    (hslater : TauCeti.HasSlaterCondition {x : V | ∀ r, L r x - c r = 0} Q)
    (hao : ZhaoFPAOSeq (NonlinearProgram.mk (fpObj E A B)
      (fun r x ↦ L r x - c r) (fun q x ↦ -Q q x)).feasibleSet E A B xSeq ySeq)
    (hxLim : Tendsto xSeq atTop (𝓝 xStar))
    (hE' : DifferentiableAt ℝ E xStar) (hA' : DifferentiableAt ℝ A xStar)
    (hB' : DifferentiableAt ℝ B xStar) (hQ' : ∀ q, DifferentiableAt ℝ (Q q) xStar) :
    Tendsto ySeq atTop (𝓝 (zhaoFPAux A B xStar)) ∧
      ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ),
        (NonlinearProgram.mk (fpObj E A B) (fun r x ↦ L r x - c r)
          (fun q x ↦ -Q q x)).IsKKTPoint xStar μ lam := by
  let P : NonlinearProgram V ιEq ιIneq := ⟨fpObj E A B, fun r x ↦ L r x - c r, fun q x ↦ -Q q x⟩
  have hfeas : P.IsFeasible xStar := by
    refine ⟨fun r ↦ ?_, fun q ↦ ?_⟩
    · have hL : Tendsto (fun n ↦ L r (xSeq n) - c r) atTop (𝓝 (L r xStar - c r)) :=
        ((L r).continuous.sub continuous_const).continuousAt.tendsto.comp hxLim
      exact tendsto_nhds_unique hL (tendsto_const_nhds.congr fun n ↦ ((hao.1 n).1 r).symm)
    · have hQ : Tendsto (fun n ↦ -Q q (xSeq n)) atTop (𝓝 (-Q q xStar)) :=
        (hQ' q).continuousAt.neg.tendsto.comp hxLim
      exact ge_of_tendsto hQ (Eventually.of_forall fun n ↦ (hao.1 n).2 q)
  have hAx : 0 < A xStar := hA_pos xStar hfeas.1; have hBx : 0 < B xStar := hB_pos xStar hfeas.1
  set yStar := zhaoFPAux A B xStar
  have hy_pos : 0 < yStar := zhaoFPAux_pos hAx hBx
  have hyLim : Tendsto ySeq atTop (𝓝 yStar) := by
    have hcont : ContinuousAt (zhaoFPAux A B) xStar := by
      simpa only [zhaoFPAux_def] using continuousAt_const.div₀
        ((continuousAt_const.fun_mul hA'.continuousAt).fun_mul hB'.continuousAt)
        (mul_ne_zero (mul_ne_zero two_ne_zero hAx.ne') hBx.ne')
    exact (hcont.tendsto.comp hxLim).congr fun n ↦ (hao.2.1 n).symm
  have hmin : IsMinOn (fun x ↦ zhaoFPObj E A B x yStar) P.feasibleSet xStar := fun x hx ↦ by
    have hBx' : 0 < B x := hB_pos x hx.1
    have hL : Tendsto (fun n ↦ zhaoFPObj E A B (xSeq (n + 1)) (ySeq n)) atTop
        (𝓝 (zhaoFPObj E A B xStar yStar)) := by
      have hcont : ContinuousAt (fun p : V × ℝ ↦ zhaoFPObj E A B p.1 p.2) (xStar, yStar) := by
        have hEf : ContinuousAt (fun p : V × ℝ ↦ E p.1) (xStar, yStar) :=
          hE'.continuousAt.comp continuousAt_fst
        have hAf : ContinuousAt (fun p : V × ℝ ↦ A p.1) (xStar, yStar) :=
          hA'.continuousAt.comp continuousAt_fst
        have hBf : ContinuousAt (fun p : V × ℝ ↦ B p.1) (xStar, yStar) :=
          hB'.continuousAt.comp continuousAt_fst
        have hsnd : ContinuousAt (fun p : V × ℝ ↦ p.2) (xStar, yStar) := continuousAt_snd
        simpa only [zhaoFPObj_def, zhaoFPRatioSurrogate_def] using
          hEf.fun_add (((hAf.fun_pow 2).fun_mul hsnd).fun_add
            (continuousAt_const.div₀ ((continuousAt_const.fun_mul (hBf.fun_pow 2)).fun_mul hsnd)
              (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hBx.ne')) hy_pos.ne')))
      exact hcont.tendsto.comp ((hxLim.comp (tendsto_add_atTop_nat 1)).prodMk_nhds hyLim)
    have hR : Tendsto (fun n ↦ zhaoFPObj E A B x (ySeq n)) atTop (𝓝 (zhaoFPObj E A B x yStar)) := by
      have hcont : ContinuousAt (fun y : ℝ ↦ zhaoFPObj E A B x y) yStar := by
        have hid : ContinuousAt (fun y : ℝ ↦ y) yStar := continuousAt_id
        simpa only [zhaoFPObj_def, zhaoFPRatioSurrogate_def] using continuousAt_const.fun_add
          ((continuousAt_const.fun_mul hid).fun_add (continuousAt_const.div₀
            (continuousAt_const.fun_mul hid)
            (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hBx'.ne')) hy_pos.ne')))
      exact hcont.tendsto.comp hyLim
    exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun n ↦ hao.2.2 n hx)
  exact ⟨hyLim, exists_isKKTPoint_fpObj_of_ao_fixedPoint_slater hE_conv hA_conv hA_pos hB_conc
    hB_pos hQ_conv hslater hfeas rfl hmin hE' hA' hB' hQ'⟩
end SingleRatioFPCalculus

section SumOfRatiosFP
variable {V ι : Type*}

/-- Coordinatewise optimal auxiliary vector `k ↦ zhaoFPAux (A k) (B k) x`. -/
noncomputable def zhaoFPSumAux (A B : ι → V → ℝ) (x : V) (k : ι) : ℝ := zhaoFPAux (A k) (B k) x
theorem zhaoFPSumAux_def (A B : ι → V → ℝ) :
    zhaoFPSumAux A B = fun x k ↦ zhaoFPAux (A k) (B k) x := by rfl
@[simp, grind =] theorem zhaoFPSumAux_apply (A B : ι → V → ℝ) (x : V) (k : ι) :
    zhaoFPSumAux A B x k = zhaoFPAux (A k) (B k) x := by rfl
/-- Coordinatewise strict positivity of `zhaoFPSumAux`. -/
theorem zhaoFPSumAux_pos {A B : ι → V → ℝ} {x : V} {k : ι} (hA : 0 < A k x) (hB : 0 < B k x) :
    0 < zhaoFPSumAux A B x k := zhaoFPAux_pos hA hB

variable [Fintype ι]

/-- Sum-of-ratios fractional programming objective `E(x) + ∑ k, A_k(x) / B_k(x)`. -/
noncomputable def fpSumObj (E : V → ℝ) (A B : ι → V → ℝ) (x : V) : ℝ := E x + ∑ k, A k x / B k x
theorem fpSumObj_def (E : V → ℝ) (A B : ι → V → ℝ) :
    fpSumObj E A B = fun x ↦ E x + ∑ k, A k x / B k x := by rfl
@[simp, grind =] theorem fpSumObj_apply (E : V → ℝ) (A B : ι → V → ℝ) (x : V) :
    fpSumObj E A B x = E x + ∑ k, A k x / B k x := by rfl
/-- Sum-of-ratios quadratic surrogate `∑ k, zhaoFPRatioSurrogate (A k) (B k) x (y k)`. -/
noncomputable def zhaoFPSumSurrogate (A B : ι → V → ℝ) (x : V) (y : ι → ℝ) : ℝ :=
  ∑ k, zhaoFPRatioSurrogate (A k) (B k) x (y k)
theorem zhaoFPSumSurrogate_def (A B : ι → V → ℝ) :
    zhaoFPSumSurrogate A B = fun x y ↦ ∑ k, zhaoFPRatioSurrogate (A k) (B k) x (y k) := by rfl
@[simp, grind =] theorem zhaoFPSumSurrogate_apply (A B : ι → V → ℝ) (x : V) (y : ι → ℝ) :
    zhaoFPSumSurrogate A B x y = ∑ k, zhaoFPRatioSurrogate (A k) (B k) x (y k) := by rfl
/-- Transformed sum-of-ratios objective `E(x) + zhaoFPSumSurrogate A B x y`. -/
noncomputable def zhaoFPSumObj (E : V → ℝ) (A B : ι → V → ℝ) (x : V) (y : ι → ℝ) : ℝ :=
  E x + zhaoFPSumSurrogate A B x y
theorem zhaoFPSumObj_def (E : V → ℝ) (A B : ι → V → ℝ) :
    zhaoFPSumObj E A B = fun x y ↦ E x + zhaoFPSumSurrogate A B x y := by rfl
@[simp, grind =] theorem zhaoFPSumObj_apply (E : V → ℝ) (A B : ι → V → ℝ) (x : V) (y : ι → ℝ) :
    zhaoFPSumObj E A B x y = E x + zhaoFPSumSurrogate A B x y := by rfl
/-- Whenever `B k x ≠ 0` and `y k > 0` for all `k`, `zhaoFPSumObj` upper-bounds `fpSumObj`. -/
theorem fpSumObj_le_zhaoFPSumObj (E : V → ℝ) (A B : ι → V → ℝ) (x : V) {y : ι → ℝ}
    (hB : ∀ k, B k x ≠ 0) (hy : ∀ k, 0 < y k) : fpSumObj E A B x ≤ zhaoFPSumObj E A B x y :=
  add_le_add_right
    (Finset.sum_le_sum fun k _ ↦ div_le_zhaoFPRatioSurrogate (A k) (B k) x (hB k) (hy k)) (E x)
/-- Evaluating `zhaoFPSumSurrogate` at `zhaoFPSumAux A B x` recovers `∑ k, A_k(x) / B_k(x)`. -/
theorem zhaoFPSumSurrogate_aux (A B : ι → V → ℝ) (x : V)
    (hA : ∀ k, A k x ≠ 0) (hB : ∀ k, B k x ≠ 0) :
    zhaoFPSumSurrogate A B x (zhaoFPSumAux A B x) = ∑ k, A k x / B k x :=
  Finset.sum_congr rfl fun k _ ↦ zhaoFPRatioSurrogate_aux (A k) (B k) x (hA k) (hB k)
/-- Evaluating `zhaoFPSumObj` at `zhaoFPSumAux A B x` recovers `fpSumObj E A B x`. -/
theorem zhaoFPSumObj_aux (E : V → ℝ) (A B : ι → V → ℝ) (x : V)
    (hA : ∀ k, A k x ≠ 0) (hB : ∀ k, B k x ≠ 0) :
    zhaoFPSumObj E A B x (zhaoFPSumAux A B x) = fpSumObj E A B x := by
  rw [zhaoFPSumObj_apply, fpSumObj_apply, zhaoFPSumSurrogate_aux A B x hA hB]
/-- Equality `zhaoFPSumObj E A B x y = fpSumObj E A B x` iff `y = zhaoFPSumAux A B x`. -/
theorem zhaoFPSumObj_eq_fpSumObj_iff (E : V → ℝ) {A B : ι → V → ℝ} {x : V} {y : ι → ℝ}
    (hA : ∀ k, 0 < A k x) (hB : ∀ k, 0 < B k x) (hy : ∀ k, 0 < y k) :
    zhaoFPSumObj E A B x y = fpSumObj E A B x ↔ y = zhaoFPSumAux A B x := by
  refine ⟨fun heq ↦ funext fun k ↦ ?_,
    fun hy_eq ↦ by rw [hy_eq, zhaoFPSumObj_aux E A B x (fun i ↦ (hA i).ne') (fun i ↦ (hB i).ne')]⟩
  have hsum : ∑ i, (zhaoFPRatioSurrogate (A i) (B i) x (y i) - A i x / B i x) = 0 := by
    rw [Finset.sum_sub_distrib]
    simp only [zhaoFPSumObj_apply, zhaoFPSumSurrogate_apply, fpSumObj_apply] at heq; linarith
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    sub_nonneg.mpr (div_le_zhaoFPRatioSurrogate (A i) (B i) x (hB i).ne' (hy i))).mp hsum k
    (Finset.mem_univ k)
  exact (zhaoFPRatioSurrogate_eq_div_iff (hA k) (hB k) (hy k)).mp (sub_eq_zero.mp hterm0)
/-- Convexity of `x ↦ zhaoFPSumSurrogate A B x y` on `X` for coordinatewise positive `y`. -/
theorem convexOn_zhaoFPSumSurrogate [AddCommMonoid V] [Module ℝ V] {X : Set V} (hX : Convex ℝ X)
    {A B : ι → V → ℝ} {y : ι → ℝ} (hA_conv : ∀ k, ConvexOn ℝ X (A k))
    (hA_nn : ∀ k, ∀ x ∈ X, 0 ≤ A k x) (hB_conc : ∀ k, ConcaveOn ℝ X (B k))
    (hB_pos : ∀ k, ∀ x ∈ X, 0 < B k x) (hy : ∀ k, 0 < y k) :
    ConvexOn ℝ X (fun x ↦ zhaoFPSumSurrogate A B x y) :=
  (convexOn_finset_sum Finset.univ hX fun k _ ↦
    convexOn_zhaoFPRatioSurrogate (hA_conv k) (hA_nn k) (hB_conc k) (hB_pos k) (hy k)).congr
    fun x _ ↦ by rw [zhaoFPSumSurrogate_apply]
/-- Convexity of `x ↦ zhaoFPSumObj E A B x y` on `X` for coordinatewise positive `y`. -/
theorem convexOn_zhaoFPSumObj [AddCommMonoid V] [Module ℝ V] {X : Set V} {E : V → ℝ}
    {A B : ι → V → ℝ} {y : ι → ℝ} (hE : ConvexOn ℝ X E) (hA_conv : ∀ k, ConvexOn ℝ X (A k))
    (hA_nn : ∀ k, ∀ x ∈ X, 0 ≤ A k x) (hB_conc : ∀ k, ConcaveOn ℝ X (B k))
    (hB_pos : ∀ k, ∀ x ∈ X, 0 < B k x) (hy : ∀ k, 0 < y k) :
    ConvexOn ℝ X (fun x ↦ zhaoFPSumObj E A B x y) :=
  hE.add (convexOn_zhaoFPSumSurrogate hE.1 hA_conv hA_nn hB_conc hB_pos hy)
/-- Global minimizer equivalence between `fpSumObj E A B` and `zhaoFPSumObj E A B`. -/
theorem isMinOn_fpSumObj_iff_zhaoFPSumObj {X : Set V} {E : V → ℝ} {A B : ι → V → ℝ} {xStar : V}
    (hxStar : xStar ∈ X) (hA : ∀ k, ∀ x ∈ X, 0 < A k x) (hB : ∀ k, ∀ x ∈ X, 0 < B k x) :
    IsMinOn (fpSumObj E A B) X xStar ↔
      IsMinOn (fun p : V × (ι → ℝ) ↦ zhaoFPSumObj E A B p.1 p.2)
        (X ×ˢ {y : ι → ℝ | ∀ k, 0 < y k}) (xStar, zhaoFPSumAux A B xStar) :=
  isMinOn_iff_surrogate hxStar (fun x hx k ↦ zhaoFPSumAux_pos (hA k x hx) (hB k x hx))
    (fun x hx _ hy ↦ fpSumObj_le_zhaoFPSumObj E A B x (fun k ↦ (hB k x hx).ne') hy)
    (fun x hx ↦ zhaoFPSumObj_aux E A B x (fun k ↦ (hA k x hx).ne') (fun k ↦ (hB k x hx).ne'))
/-- Alternating optimization sequence predicate for sum-of-ratios fractional programming. -/
def ZhaoFPSumAOSeq (X : Set V) (E : V → ℝ) (A B : ι → V → ℝ)
    (xSeq : ℕ → V) (ySeq : ℕ → ι → ℝ) : Prop :=
  (∀ n, xSeq n ∈ X) ∧ (∀ n, ySeq n = zhaoFPSumAux A B (xSeq n)) ∧
    (∀ n, IsMinOn (fun x ↦ zhaoFPSumObj E A B x (ySeq n)) X (xSeq (n + 1)))
theorem zhaoFPSumAOSeq_def (X : Set V) (E : V → ℝ) (A B : ι → V → ℝ)
    (xSeq : ℕ → V) (ySeq : ℕ → ι → ℝ) : ZhaoFPSumAOSeq X E A B xSeq ySeq =
    ((∀ n, xSeq n ∈ X) ∧ (∀ n, ySeq n = zhaoFPSumAux A B (xSeq n)) ∧
      (∀ n, IsMinOn (fun x ↦ zhaoFPSumObj E A B x (ySeq n)) X (xSeq (n + 1)))) := by rfl
@[simp, grind =] theorem zhaoFPSumAOSeq_iff (X : Set V) (E : V → ℝ) (A B : ι → V → ℝ)
    (xSeq : ℕ → V) (ySeq : ℕ → ι → ℝ) : ZhaoFPSumAOSeq X E A B xSeq ySeq ↔
    (∀ n, xSeq n ∈ X) ∧ (∀ n, ySeq n = zhaoFPSumAux A B (xSeq n)) ∧
      (∀ n, IsMinOn (fun x ↦ zhaoFPSumObj E A B x (ySeq n)) X (xSeq (n + 1))) := by rfl
/-- Monotone non-increasing property of `fpSumObj E A B` along alternating optimization iterates. -/
theorem fpSumObj_aoSeq_antitone {X : Set V} {E : V → ℝ} {A B : ι → V → ℝ}
    {xSeq : ℕ → V} {ySeq : ℕ → ι → ℝ} (hao : ZhaoFPSumAOSeq X E A B xSeq ySeq)
    (hA : ∀ k, ∀ x ∈ X, 0 < A k x) (hB : ∀ k, ∀ x ∈ X, 0 < B k x) :
    Antitone (fun n ↦ fpSumObj E A B (xSeq n)) :=
  antitone_of_surrogate_ao hao.1 hao.2.1 hao.2.2
    (fun x hx n ↦ fpSumObj_le_zhaoFPSumObj E A B x (fun k ↦ (hB k x hx).ne')
      (fun k ↦ by rw [hao.2.1 n]; exact zhaoFPSumAux_pos (hA k _ (hao.1 n)) (hB k _ (hao.1 n))))
    (fun x hx ↦ zhaoFPSumObj_aux E A B x (fun k ↦ (hA k x hx).ne') (fun k ↦ (hB k x hx).ne'))
end SumOfRatiosFP

section SumOfRatiosFPCalculus
variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

/-- Fréchet derivative of `z ↦ zhaoFPSumSurrogate A B z (zhaoFPSumAux A B x)` at `x`. -/
theorem hasFDerivAt_zhaoFPSumSurrogate_aux {A B : ι → V → ℝ} {x : V}
    {A' B' : ι → StrongDual ℝ V} (hA' : ∀ k, HasFDerivAt (A k) (A' k) x)
    (hB' : ∀ k, HasFDerivAt (B k) (B' k) x) (hA : ∀ k, A k x ≠ 0) (hB : ∀ k, B k x ≠ 0) :
    HasFDerivAt (fun z ↦ zhaoFPSumSurrogate A B z (zhaoFPSumAux A B x))
      (∑ k, ((1 / B k x) • A' k - (A k x / (B k x) ^ 2) • B' k)) x :=
  HasFDerivAt.fun_sum fun k _ ↦ hasFDerivAt_zhaoFPRatioSurrogate_aux (hA' k) (hB' k) (hA k) (hB k)
/-- Fréchet derivative equality between `zhaoFPSumSurrogate` at `zhaoFPSumAux` and `∑ A_k / B_k`. -/
theorem fderiv_zhaoFPSumSurrogate_eq_sum_div {A B : ι → V → ℝ} {x : V}
    (hA' : ∀ k, DifferentiableAt ℝ (A k) x) (hB' : ∀ k, DifferentiableAt ℝ (B k) x)
    (hA : ∀ k, A k x ≠ 0) (hB : ∀ k, B k x ≠ 0) :
    fderiv ℝ (fun z ↦ zhaoFPSumSurrogate A B z (zhaoFPSumAux A B x)) x =
      fderiv ℝ (fun z ↦ ∑ k, A k z / B k z) x := by
  rw [(hasFDerivAt_zhaoFPSumSurrogate_aux (fun k ↦ (hA' k).hasFDerivAt)
      (fun k ↦ (hB' k).hasFDerivAt) hA hB).fderiv,
    (HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
      hasFDerivAt_fun_div (hA' k).hasFDerivAt (hB' k).hasFDerivAt (hB k)).fderiv]
/-- Fréchet derivative equality between `zhaoFPSumObj` at `zhaoFPSumAux` and `fpSumObj`. -/
theorem fderiv_zhaoFPSumObj_eq_fpSumObj {E : V → ℝ} {A B : ι → V → ℝ} {x : V}
    (hE' : DifferentiableAt ℝ E x) (hA' : ∀ k, DifferentiableAt ℝ (A k) x)
    (hB' : ∀ k, DifferentiableAt ℝ (B k) x) (hA : ∀ k, A k x ≠ 0) (hB : ∀ k, B k x ≠ 0) :
    fderiv ℝ (fun z ↦ zhaoFPSumObj E A B z (zhaoFPSumAux A B x)) x =
      fderiv ℝ (fpSumObj E A B) x := by
  have h1 := hasFDerivAt_zhaoFPSumSurrogate_aux (fun k ↦ (hA' k).hasFDerivAt)
    (fun k ↦ (hB' k).hasFDerivAt) hA hB
  have h2 := HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
    hasFDerivAt_fun_div (hA' k).hasFDerivAt (hB' k).hasFDerivAt (hB k)
  change fderiv ℝ (fun z ↦ E z + zhaoFPSumSurrogate A B z (zhaoFPSumAux A B x)) x =
    fderiv ℝ (fun z ↦ E z + ∑ k, A k z / B k z) x
  rw [(hE'.hasFDerivAt.fun_add h1).fderiv, (hE'.hasFDerivAt.fun_add h2).fderiv]
/-- KKT equivalence between `zhaoFPSumObj` at `zhaoFPSumAux A B x` and `fpSumObj`. -/
theorem isKKTPoint_zhaoFPSumObj_iff_fpSumObj {ιEq ιIneq : Type*} [Fintype ιEq] [Fintype ιIneq]
    {E : V → ℝ} {A B : ι → V → ℝ} {eqCon : ιEq → V → ℝ} {ineqCon : ιIneq → V → ℝ}
    {x : V} (μ : ιEq → ℝ) (lam : ιIneq → ℝ) (hE' : DifferentiableAt ℝ E x)
    (hA' : ∀ k, DifferentiableAt ℝ (A k) x) (hB' : ∀ k, DifferentiableAt ℝ (B k) x)
    (hA : ∀ k, A k x ≠ 0) (hB : ∀ k, B k x ≠ 0) :
    (NonlinearProgram.mk (fun z ↦ zhaoFPSumObj E A B z (zhaoFPSumAux A B x)) eqCon
      ineqCon).IsKKTPoint x μ lam ↔
      (NonlinearProgram.mk (fpSumObj E A B) eqCon ineqCon).IsKKTPoint x μ lam := by
  simp only [NonlinearProgram.isKKTPoint_iff, NonlinearProgram.isFeasible_iff,
    fderiv_zhaoFPSumObj_eq_fpSumObj hE' hA' hB' hA hB]
/-- Under LICQ, an alternating-optimization fixed point is a KKT point of `fpSumObj`. -/
theorem isKKTPoint_fpSumObj_of_ao_fixedPoint [CompleteSpace V] {ιEq ιIneq : Type*}
    [Fintype ιEq] [Fintype ιIneq] {E : V → ℝ} {A B : ι → V → ℝ}
    {eqCon : ιEq → V → ℝ} {ineqCon : ιIneq → V → ℝ} {xStar : V} {yStar : ι → ℝ}
    (hfeas : (NonlinearProgram.mk (fpSumObj E A B) eqCon ineqCon).IsFeasible xStar)
    (hyStar : yStar = zhaoFPSumAux A B xStar)
    (hmin : IsLocalMinOn (fun z ↦ zhaoFPSumObj E A B z yStar)
      (NonlinearProgram.mk (fpSumObj E A B) eqCon ineqCon).feasibleSet xStar)
    (hE' : DifferentiableAt ℝ E xStar)
    (hA' : ∀ k, DifferentiableAt ℝ (A k) xStar) (hB' : ∀ k, DifferentiableAt ℝ (B k) xStar)
    (hA : ∀ k, A k xStar ≠ 0) (hB : ∀ k, B k xStar ≠ 0)
    (hEq : ∀ i, HasStrictFDerivAt (eqCon i) (fderiv ℝ (eqCon i) xStar) xStar)
    (hIneq : ∀ j, HasStrictFDerivAt (ineqCon j) (fderiv ℝ (ineqCon j) xStar) xStar)
    (hlicq : (NonlinearProgram.mk (fpSumObj E A B) eqCon ineqCon).HasLICQ xStar) :
    ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ),
      (NonlinearProgram.mk (fpSumObj E A B) eqCon ineqCon).IsKKTPoint xStar μ lam := by
  subst hyStar
  let Pz : NonlinearProgram V ιEq ιIneq :=
    ⟨fun z ↦ zhaoFPSumObj E A B z (zhaoFPSumAux A B xStar), eqCon, ineqCon⟩
  have hObj := hE'.add ((hasFDerivAt_zhaoFPSumSurrogate_aux
    (fun k ↦ (hA' k).hasFDerivAt) (fun k ↦ (hB' k).hasFDerivAt) hA hB).differentiableAt)
  obtain ⟨μ, lam, hkkt⟩ :=
    Pz.exists_isKKTPoint_of_isLocalMinOn_hasLICQ hfeas hmin hObj hEq hIneq hlicq
  exact ⟨μ, lam, (isKKTPoint_zhaoFPSumObj_iff_fpSumObj μ lam hE' hA' hB' hA hB).mp hkkt⟩
/-- Under Slater strict feasibility for convex inequalities `Q q x ≤ 0` and affine equalities
`L r x - c r = 0`, an alternating-optimization fixed point is a KKT point of `fpSumObj`. -/
theorem exists_isKKTPoint_fpSumObj_of_ao_fixedPoint_slater {ιEq ιIneq : Type*}
    [Fintype ιEq] [Fintype ιIneq] {E : V → ℝ} {A B : ι → V → ℝ}
    {L : ιEq → StrongDual ℝ V} {c : ιEq → ℝ} {Q : ιIneq → V → ℝ} {xStar : V} {yStar : ι → ℝ}
    (hE_conv : ConvexOn ℝ {x : V | ∀ r, L r x - c r = 0} E)
    (hA_conv : ∀ k, ConvexOn ℝ {x : V | ∀ r, L r x - c r = 0} (A k))
    (hA_pos : ∀ k, ∀ x, (∀ r, L r x - c r = 0) → 0 < A k x)
    (hB_conc : ∀ k, ConcaveOn ℝ {x : V | ∀ r, L r x - c r = 0} (B k))
    (hB_pos : ∀ k, ∀ x, (∀ r, L r x - c r = 0) → 0 < B k x)
    (hQ_conv : ∀ q, ConvexOn ℝ {x : V | ∀ r, L r x - c r = 0} (Q q))
    (hslater : TauCeti.HasSlaterCondition {x : V | ∀ r, L r x - c r = 0} Q)
    (hfeas : (NonlinearProgram.mk (fpSumObj E A B)
      (fun r x ↦ L r x - c r) (fun q x ↦ -Q q x)).IsFeasible xStar)
    (hyStar : yStar = zhaoFPSumAux A B xStar)
    (hmin : IsMinOn (fun x ↦ zhaoFPSumObj E A B x yStar)
      (NonlinearProgram.mk (fpSumObj E A B)
        (fun r x ↦ L r x - c r) (fun q x ↦ -Q q x)).feasibleSet xStar)
    (hE' : DifferentiableAt ℝ E xStar)
    (hA' : ∀ k, DifferentiableAt ℝ (A k) xStar) (hB' : ∀ k, DifferentiableAt ℝ (B k) xStar)
    (hQ' : ∀ q, DifferentiableAt ℝ (Q q) xStar) :
    ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ),
      (NonlinearProgram.mk (fpSumObj E A B)
        (fun r x ↦ L r x - c r) (fun q x ↦ -Q q x)).IsKKTPoint xStar μ lam := by
  subst hyStar
  have hAx : ∀ k, 0 < A k xStar := fun k ↦ hA_pos k xStar hfeas.1
  have hBx : ∀ k, 0 < B k xStar := fun k ↦ hB_pos k xStar hfeas.1
  have hf₀_conv := convexOn_zhaoFPSumObj hE_conv hA_conv (fun k x hx ↦ (hA_pos k x hx).le)
    hB_conc hB_pos (fun k ↦ zhaoFPSumAux_pos (hAx k) (hBx k))
  have hf₀' := hE'.add ((hasFDerivAt_zhaoFPSumSurrogate_aux
    (fun k ↦ (hA' k).hasFDerivAt) (fun k ↦ (hB' k).hasFDerivAt)
    (fun k ↦ (hAx k).ne') (fun k ↦ (hBx k).ne')).differentiableAt)
  obtain ⟨μ, lam, hkkt⟩ :=
    (feasible_and_isMinOn_iff_exists_isKKTPoint_of_slater hf₀_conv hQ_conv hslater hf₀' hQ').mp
      ⟨hfeas, hmin⟩
  exact ⟨μ, lam, (isKKTPoint_zhaoFPSumObj_iff_fpSumObj μ lam hE' hA' hB'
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
/-- If a sum-of-ratios alternating-optimization sequence `xSeq` converges to `xStar`, then `ySeq`
converges coordinatewise to `zhaoFPSumAux A B xStar` and `xStar` is a KKT point of `fpSumObj` under
Slater's condition. -/
theorem exists_isKKTPoint_fpSumObj_of_aoSeq_tendsto_slater {ιEq ιIneq : Type*}
    [Fintype ιEq] [Fintype ιIneq] {E : V → ℝ} {A B : ι → V → ℝ}
    {L : ιEq → StrongDual ℝ V} {c : ιEq → ℝ} {Q : ιIneq → V → ℝ}
    {xSeq : ℕ → V} {ySeq : ℕ → ι → ℝ} {xStar : V}
    (hE_conv : ConvexOn ℝ {x : V | ∀ r, L r x - c r = 0} E)
    (hA_conv : ∀ k, ConvexOn ℝ {x : V | ∀ r, L r x - c r = 0} (A k))
    (hA_pos : ∀ k, ∀ x, (∀ r, L r x - c r = 0) → 0 < A k x)
    (hB_conc : ∀ k, ConcaveOn ℝ {x : V | ∀ r, L r x - c r = 0} (B k))
    (hB_pos : ∀ k, ∀ x, (∀ r, L r x - c r = 0) → 0 < B k x)
    (hQ_conv : ∀ q, ConvexOn ℝ {x : V | ∀ r, L r x - c r = 0} (Q q))
    (hslater : TauCeti.HasSlaterCondition {x : V | ∀ r, L r x - c r = 0} Q)
    (hao : ZhaoFPSumAOSeq (NonlinearProgram.mk (fpSumObj E A B)
      (fun r x ↦ L r x - c r) (fun q x ↦ -Q q x)).feasibleSet E A B xSeq ySeq)
    (hxLim : Tendsto xSeq atTop (𝓝 xStar))
    (hE' : DifferentiableAt ℝ E xStar)
    (hA' : ∀ k, DifferentiableAt ℝ (A k) xStar) (hB' : ∀ k, DifferentiableAt ℝ (B k) xStar)
    (hQ' : ∀ q, DifferentiableAt ℝ (Q q) xStar) :
    (∀ k, Tendsto (fun n ↦ ySeq n k) atTop (𝓝 (zhaoFPSumAux A B xStar k))) ∧
      ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ),
        (NonlinearProgram.mk (fpSumObj E A B) (fun r x ↦ L r x - c r)
          (fun q x ↦ -Q q x)).IsKKTPoint xStar μ lam := by
  let P : NonlinearProgram V ιEq ιIneq :=
    ⟨fpSumObj E A B, fun r x ↦ L r x - c r, fun q x ↦ -Q q x⟩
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
  set yStar : ι → ℝ := zhaoFPSumAux A B xStar
  have hy_pos : ∀ k, 0 < yStar k := fun k ↦ zhaoFPSumAux_pos (hAx k) (hBx k)
  have hyLim : ∀ k, Tendsto (fun n ↦ ySeq n k) atTop (𝓝 (yStar k)) := fun k ↦ by
    have hcont : ContinuousAt (fun z ↦ zhaoFPAux (A k) (B k) z) xStar := by
      have hkA := hAx k; have hkB := hBx k
      simpa only [zhaoFPAux_def] using continuousAt_const.div₀
        ((continuousAt_const.fun_mul (hA' k).continuousAt).fun_mul (hB' k).continuousAt)
        (mul_ne_zero (mul_ne_zero two_ne_zero hkA.ne') hkB.ne')
    exact (hcont.tendsto.comp hxLim).congr fun n ↦ (congrFun (hao.2.1 n) k).symm
  have hmin : IsMinOn (fun x ↦ zhaoFPSumObj E A B x yStar) P.feasibleSet xStar := fun x hx ↦ by
    have hL : Tendsto (fun n ↦ zhaoFPSumObj E A B (xSeq (n + 1)) (ySeq n)) atTop
        (𝓝 (zhaoFPSumObj E A B xStar yStar)) := by
      simp only [zhaoFPSumObj_apply, zhaoFPSumSurrogate_apply]
      refine hE'.continuousAt.tendsto.comp (hxLim.comp (tendsto_add_atTop_nat 1)) |>.add
        (tendsto_finset_sum_nhds Finset.univ fun k _ ↦ ?_)
      have hkB := hBx k; have hky := hy_pos k
      have hcont : ContinuousAt
          (fun p : V × ℝ ↦ zhaoFPRatioSurrogate (A k) (B k) p.1 p.2) (xStar, yStar k) := by
        have hAf : ContinuousAt (fun p : V × ℝ ↦ A k p.1) (xStar, yStar k) :=
          (hA' k).continuousAt.comp continuousAt_fst
        have hBf : ContinuousAt (fun p : V × ℝ ↦ B k p.1) (xStar, yStar k) :=
          (hB' k).continuousAt.comp continuousAt_fst
        have hsnd : ContinuousAt (fun p : V × ℝ ↦ p.2) (xStar, yStar k) := continuousAt_snd
        simpa only [zhaoFPRatioSurrogate_def] using
          ((hAf.fun_pow 2).fun_mul hsnd).fun_add (continuousAt_const.div₀
            ((continuousAt_const.fun_mul (hBf.fun_pow 2)).fun_mul hsnd)
            (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hkB.ne')) hky.ne'))
      exact hcont.tendsto.comp ((hxLim.comp (tendsto_add_atTop_nat 1)).prodMk_nhds (hyLim k))
    have hR : Tendsto (fun n ↦ zhaoFPSumObj E A B x (ySeq n)) atTop
        (𝓝 (zhaoFPSumObj E A B x yStar)) := by
      simp only [zhaoFPSumObj_apply, zhaoFPSumSurrogate_apply]
      refine tendsto_const_nhds.add (tendsto_finset_sum_nhds Finset.univ fun k _ ↦ ?_)
      have hkB := hB_pos k x hx.1; have hky := hy_pos k
      have hcont : ContinuousAt
          (fun y : ℝ ↦ zhaoFPRatioSurrogate (A k) (B k) x y) (yStar k) := by
        have hid : ContinuousAt (fun y : ℝ ↦ y) (yStar k) := continuousAt_id
        simpa only [zhaoFPRatioSurrogate_def] using
          (continuousAt_const.fun_mul hid).fun_add
            (continuousAt_const.div₀ (continuousAt_const.fun_mul hid)
              (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hkB.ne')) hky.ne'))
      exact hcont.tendsto.comp (hyLim k)
    exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun n ↦ hao.2.2 n hx)
  exact ⟨hyLim, exists_isKKTPoint_fpSumObj_of_ao_fixedPoint_slater hE_conv hA_conv hA_pos hB_conc
    hB_pos hQ_conv hslater hfeas rfl hmin hE' hA' hB' hQ'⟩
end SumOfRatiosFPCalculus

section ConcreteFPWitness
private abbrev R2 := EuclideanSpace ℝ (Fin 2)
private abbrev e0 : R2 := WithLp.toLp 2 ![1, 0]
private abbrev e1 : R2 := WithLp.toLp 2 ![0, 1]
private abbrev one2 : R2 := WithLp.toLp 2 ![1, 1]
private noncomputable abbrev proj2 (i : Fin 2) : StrongDual ℝ R2 := EuclideanSpace.proj (𝕜 := ℝ) i
private lemma proj2_apply (i : Fin 2) (x : R2) : proj2 i x = x i := rfl

/-- Concrete two-ratio fractional program on `EuclideanSpace ℝ (Fin 2)` with non-constant convex
numerators, non-constant concave denominators, genuinely non-convex sum-of-ratios objective, and
convex quadratic surrogate jointly satisfying Slater regularity, LICQ, KKT, and AO optimality. -/
theorem exists_fpSum_kkt_and_ao_witness_fin2 :
    ∃ (E : EuclideanSpace ℝ (Fin 2) → ℝ) (A B : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (ineqCon : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (xStar : EuclideanSpace ℝ (Fin 2)) (yStar : Fin 2 → ℝ) (lamStar : Fin 2 → ℝ),
      let P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) Empty (Fin 2) :=
        ⟨fpSumObj E A B, isEmptyElim, ineqCon⟩
      let Pz : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) Empty (Fin 2) :=
        ⟨fun x ↦ zhaoFPSumObj E A B x yStar, isEmptyElim, ineqCon⟩
      ConvexOn ℝ P.feasibleSet E ∧
      (∀ k, ConvexOn ℝ P.feasibleSet (A k)) ∧ (∀ k, ∀ x ∈ P.feasibleSet, 0 < A k x) ∧
      (∀ k, ConcaveOn ℝ P.feasibleSet (B k)) ∧ (∀ k, ∀ x ∈ P.feasibleSet, 0 < B k x) ∧
      (∃ x₁ ∈ P.feasibleSet, ∃ x₂ ∈ P.feasibleSet, ∀ k, B k x₁ ≠ B k x₂) ∧
      ¬ ConvexOn ℝ P.feasibleSet P.obj ∧
      TauCeti.HasSlaterCondition Set.univ (fun j x ↦ -ineqCon j x) ∧
      yStar = zhaoFPSumAux A B xStar ∧ ConvexOn ℝ P.feasibleSet Pz.obj ∧
      ZhaoFPSumAOSeq P.feasibleSet E A B (fun _ ↦ xStar) (fun _ ↦ yStar) ∧
      P.HasLICQ xStar ∧ Pz.IsKKTPoint xStar isEmptyElim lamStar ∧
      P.IsKKTPoint xStar isEmptyElim lamStar ∧ IsMinOn P.obj P.feasibleSet xStar := by
  let E : R2 → ℝ := fun x ↦ x 0 + x 1; let A : Fin 2 → R2 → ℝ := fun k x ↦ 3 * x k + 1
  let B : Fin 2 → R2 → ℝ := fun k x ↦ x k + 1; let ineqCon : Fin 2 → R2 → ℝ := fun k x ↦ x k
  let xStar : R2 := 0; let yStar : Fin 2 → ℝ := zhaoFPSumAux A B xStar
  let lamStar : Fin 2 → ℝ := fun _ ↦ 3
  let P : NonlinearProgram R2 Empty (Fin 2) := ⟨fpSumObj E A B, isEmptyElim, ineqCon⟩
  let Pz : NonlinearProgram R2 Empty (Fin 2) :=
    ⟨fun x ↦ zhaoFPSumObj E A B x yStar, isEmptyElim, ineqCon⟩
  have hX_conv : Convex ℝ P.feasibleSet := fun x hx y hy a b ha hb _ ↦
    ⟨isEmptyElim, fun k ↦ add_nonneg (mul_nonneg ha (hx.2 k)) (mul_nonneg hb (hy.2 k))⟩
  have hE_conv : ConvexOn ℝ P.feasibleSet E :=
    ((proj2 0).toLinearMap.convexOn hX_conv).add ((proj2 1).toLinearMap.convexOn hX_conv)
  have hA_conv : ∀ k, ConvexOn ℝ P.feasibleSet (A k) := fun k ↦
    (((3 : ℝ) • (proj2 k).toLinearMap).convexOn hX_conv).add_const 1
  have hB_conc : ∀ k, ConcaveOn ℝ P.feasibleSet (B k) := fun k ↦
    ((proj2 k).toLinearMap.concaveOn hX_conv).add_const 1
  have hA_pos : ∀ k, ∀ x ∈ P.feasibleSet, 0 < A k x := fun k x hx ↦ by
    have := hx.2 k; dsimp [A]; linarith
  have hB_pos : ∀ k, ∀ x ∈ P.feasibleSet, 0 < B k x := fun k x hx ↦ by
    have := hx.2 k; dsimp [B]; linarith
  have hfeas : P.IsFeasible xStar := ⟨isEmptyElim, fun _ ↦ by simp [P, ineqCon, xStar]⟩
  have he0_mem : e0 ∈ P.feasibleSet :=
    ⟨isEmptyElim, fun k ↦ by fin_cases k <;> simp [P, ineqCon, e0]⟩
  have hone_mem : one2 ∈ P.feasibleSet :=
    ⟨isEmptyElim, fun k ↦ by fin_cases k <;> simp [P, ineqCon, one2]⟩
  have hB_nonconst : ∃ x₁ ∈ P.feasibleSet, ∃ x₂ ∈ P.feasibleSet, ∀ k, B k x₁ ≠ B k x₂ :=
    ⟨xStar, hfeas, one2, hone_mem, fun k ↦ by fin_cases k <;> simp [B, xStar, one2]⟩
  have hP_not_conv : ¬ ConvexOn ℝ P.feasibleSet P.obj := fun hconv ↦ by
    have hm := hconv.2 hfeas he0_mem (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [P, fpSumObj_apply, Fin.sum_univ_two, E, A, B, xStar, e0,
      PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hm; norm_num at hm
  have hslater : TauCeti.HasSlaterCondition Set.univ (fun j (x : R2) ↦ -ineqCon j x) :=
    TauCeti.hasSlaterCondition_iff.mpr ⟨one2, mem_univ _,
      fun k ↦ by fin_cases k <;> simp [ineqCon, one2]⟩
  have hy_pos : ∀ k, 0 < yStar k := fun k ↦
    zhaoFPSumAux_pos (hA_pos k xStar hfeas) (hB_pos k xStar hfeas)
  have hmin_P : IsMinOn P.obj P.feasibleSet xStar := fun x hx ↦ by
    change fpSumObj E A B 0 ≤ fpSumObj E A B x
    simp only [fpSumObj_apply, Fin.sum_univ_two, E, A, B, PiLp.zero_apply]
    have hx0 := hx.2 0; have hx1 := hx.2 1
    have hr0 : (1 : ℝ) ≤ (3 * x 0 + 1) / (x 0 + 1) := (le_div_iff₀ (by linarith)).mpr (by linarith)
    have hr1 : (1 : ℝ) ≤ (3 * x 1 + 1) / (x 1 + 1) := (le_div_iff₀ (by linarith)).mpr (by linarith)
    norm_num; linarith
  have hmin_Pz : IsMinOn Pz.obj P.feasibleSet xStar := fun x hx ↦ by
    change zhaoFPSumObj E A B xStar yStar ≤ zhaoFPSumObj E A B x yStar
    rw [zhaoFPSumObj_aux E A B xStar (fun k ↦ (hA_pos k xStar hfeas).ne')
      (fun k ↦ (hB_pos k xStar hfeas).ne')]
    exact (hmin_P hx).trans (fpSumObj_le_zhaoFPSumObj E A B x (fun k ↦ (hB_pos k x hx).ne') hy_pos)
  have hE_fd := ((proj2 0).hasFDerivAt (x := xStar)).fun_add ((proj2 1).hasFDerivAt (x := xStar))
  have hA_fd : ∀ k, HasFDerivAt (A k) ((3 : ℝ) • proj2 k) xStar := fun k ↦
    (((proj2 k).hasFDerivAt (x := xStar)).const_mul 3).add_const 1
  have hB_fd : ∀ k, HasFDerivAt (B k) (proj2 k) xStar := fun k ↦
    ((proj2 k).hasFDerivAt (x := xStar)).add_const 1
  have hfderiv_P : fderiv ℝ (fpSumObj E A B) xStar = (3 : ℝ) • proj2 0 + (3 : ℝ) • proj2 1 := by
    have hsum := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 2))) fun k _ ↦
      hasFDerivAt_fun_div (hA_fd k) (hB_fd k) (hB_pos k xStar hfeas).ne'
    refine ((hE_fd.fun_add hsum).congr_fderiv ?_).fderiv
    ext v; simp only [Fin.sum_univ_two, A, B, xStar, PiLp.zero_apply, add_apply, sub_apply,
      smul_apply, smul_eq_mul]; ring
  have hfd_ineq : ∀ k, fderiv ℝ (ineqCon k) xStar = proj2 k := fun k ↦ (proj2 k).hasFDerivAt.fderiv
  have hlicq : P.HasLICQ xStar := by
    rw [P.hasLICQ_iff_forall_sum_eq_zero xStar]; intro _ lam _ hsum
    have hsum' : lam 0 • proj2 0 + lam 1 • proj2 1 = 0 := by
      simpa [P, Fin.sum_univ_two, hfd_ineq] using hsum
    have h0 : lam 0 = 0 := by simpa [proj2_apply, e0] using congr_arg (fun L ↦ L e0) hsum'
    have h1 : lam 1 = 0 := by simpa [proj2_apply, e1] using congr_arg (fun L ↦ L e1) hsum'
    exact ⟨funext isEmptyElim, funext fun j ↦ by fin_cases j <;> assumption⟩
  have hkkt_P : P.IsKKTPoint xStar isEmptyElim lamStar :=
    ⟨hfeas, fun _ ↦ by norm_num [lamStar], fun k ↦ by fin_cases k <;> simp [P, ineqCon, xStar],
      by ext v; simp [P, hfderiv_P, Fin.sum_univ_two, hfd_ineq, lamStar]⟩
  exact ⟨E, A, B, ineqCon, xStar, yStar, lamStar, hE_conv, hA_conv, hA_pos, hB_conc, hB_pos,
    hB_nonconst, hP_not_conv, hslater, rfl,
    convexOn_zhaoFPSumObj hE_conv hA_conv (fun k x hx ↦ (hA_pos k x hx).le) hB_conc hB_pos hy_pos,
    ⟨fun _ ↦ hfeas, fun _ ↦ rfl, fun _ ↦ hmin_Pz⟩, hlicq,
    (isKKTPoint_zhaoFPSumObj_iff_fpSumObj isEmptyElim lamStar hE_fd.differentiableAt
      (fun k ↦ (hA_fd k).differentiableAt) (fun k ↦ (hB_fd k).differentiableAt)
      (fun k ↦ (hA_pos k xStar hfeas).ne') (fun k ↦ (hB_pos k xStar hfeas).ne')).mpr hkkt_P,
    hkkt_P, hmin_P⟩
end ConcreteFPWitness

end Papers.arxiv_2312_06202
