module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Pesme, Nicolas Flammarion,
   "Saddle-to-Saddle Dynamics in Diagonal Linear Networks", arXiv:2304.00488 (v2),
   https://arxiv.org/abs/2304.00488. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00488.HeteroclinicLimit
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

import PaperLib.Analysis.GradientFlow.KurdykaLojasiewicz.Basic
import PaperLib.Analysis.GradientFlow.KurdykaLojasiewicz.Convergence
import PaperLib.Optimization.VariationalAnalysis.AnalyticKL
import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
import PaperLib.Optimization.VariationalAnalysis.TwoSidedKL
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.Gradient

/-!
# Finiteness of Visited Saddles, Plateau Clock Speed, and Binomial Entropy Bound

This module formalizes Lemma 5 (`app:lemma:finite_saddles`, `Appendix/appendix.tex` §F), the
constant-plateau unit-speed theorem for `tHat` via the single-point real-analytic
Kurdyka–Łojasiewicz inequality, joint continuity of `dlnInverseReparam` at `(0, β₀)`, and the
binary-entropy iteration complexity bound (`Appendix/appendix.tex` §D.1, line 377) from Scott Pesme
and Nicolas Flammarion, *Saddle-to-Saddle Dynamics in Diagonal Linear Networks*
(`arXiv:2304.00488v2`) under standard Lean axioms:

1. **Lemma 5 (`finite_visited_saddles`, `quadLoss_betaHat_lt_of_ne`,
   `ordConnected_levelSet_betaHat`)**: along any `RescaledSubseqLimit` under `GeneralPosition X`,
   every critical point `b` (`|b| ⊙ ∇L(b) = 0`) reached at `τ ≥ 0` is uniquely determined by its
   support, so at most `min (2^d) (∑_{k=0}^n d.choose k) ≤ 2^d` critical points can be visited;
   moreover `quadLoss X y (betaHat τ₂) < quadLoss X y (betaHat τ₁)` whenever `0 ≤ τ₁ ≤ τ₂` and
   `betaHat τ₁ ≠ betaHat τ₂`, so each critical point is visited on at most one connected interval.
2. **Joint continuity of `dlnInverseReparam` at `(0, β₀)` and constant-plateau clock speed
   (`norm_dlnInverseReparam_sub_zero_le`, `continuousAt_dlnInverseReparam_zero`,
   `tHat_sub_eq_of_const_betaHat`)**: if `betaHat = β_c` on `[τ₁, τ₂]` (`0 ≤ τ₁ ≤ τ₂`), then
   `dlnFlow X y (α (φ k))` converges uniformly on `[L_k * slowTime α_k τ₁, L_k * slowTime α_k τ₂]`
   to `dlnInverseReparam 0 β_c`, so the local real-analytic Łojasiewicz inequality forces the
   accelerated path length on `[slowTime α_k τ₁, slowTime α_k τ₂]` to vanish as `k → ∞`, yielding
   `tHat τ₂ - tHat τ₁ = τ₂ - τ₁`.
3. **Binary-entropy binomial upper bound (`sum_choose_le_rpow_binEntropy`)**: for `0 < n` and
   `2 * n ≤ d`, with `ε = n / d ≤ 1 / 2`,
   `∑_{k=0}^n d.choose k ≤ 2 ^ ((Real.binEntropy ε / Real.log 2) * d) ≤ (d / n) ^ (2 * n)`.

## Main declarations

* `Papers.arxiv_2304_00488.isSaddlePoint`
* `Papers.arxiv_2304_00488.visitedSaddles`
* `Papers.arxiv_2304_00488.finite_visited_saddles`
* `Papers.arxiv_2304_00488.quadLoss_betaHat_lt_of_ne`
* `Papers.arxiv_2304_00488.ordConnected_levelSet_betaHat`
* `Papers.arxiv_2304_00488.continuousAt_dlnInverseReparam_zero`
* `Papers.arxiv_2304_00488.tHat_sub_eq_of_const_betaHat`
* `Papers.arxiv_2304_00488.sum_choose_le_rpow_binEntropy`

## Source correspondence

- `Appendix/appendix.tex` §F, Lemma 5 (`app:lemma:finite_saddles`, lines 823–839).
- `Appendix/appendix.tex` §E, Theorem 2 (`th:rescaled_time`, plateau speed, lines 619–679).
- `Appendix/appendix.tex` §D.1, binary-entropy remark after Proposition 6 (line 377).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Metric Set Topology Real
open scoped BigOperators ContDiff InnerProductSpace NNReal

namespace Papers.arxiv_2304_00488

/-! ### 1. Finiteness of Visited Saddles and Strict Loss Decrease on Non-Constant Intervals -/

/-- Critical-point predicate `|β| ⊙ ∇L(β) = 0` in predictor space (equivalently `β ⊙ ∇L(β) = 0`,
corresponding to critical points of the non-convex loss `F` via `dlnInverseReparam 0`). -/
def isSaddlePoint {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : EuclideanSpace ℝ (Fin d)) : Prop :=
  hadamard (vecAbs β) (quadGrad X y β) = 0

/-- Definitional equality for `isSaddlePoint`. -/
theorem isSaddlePoint_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : EuclideanSpace ℝ (Fin d)) :
    isSaddlePoint X y β = (hadamard (vecAbs β) (quadGrad X y β) = 0) := by
  rfl

/-- Coordinatewise characterization of `isSaddlePoint`. -/
theorem isSaddlePoint_iff {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : EuclideanSpace ℝ (Fin d)) :
    isSaddlePoint X y β ↔ ∀ i : Fin d, β i = 0 ∨ quadGrad X y β i = 0 := by
  rw [isSaddlePoint_def]
  constructor
  · intro h i
    have hi : |β i| * quadGrad X y β i = 0 := by
      simpa [hadamard_apply, vecAbs_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h
    exact (mul_eq_zero.1 hi).imp abs_eq_zero.1 id
  · intro h
    ext i
    change |β i| * quadGrad X y β i = 0
    rcases h i with h0 | hg0
    · rw [h0, abs_zero, zero_mul]
    · rw [hg0, mul_zero]

/-- Equivalence of `|β| ⊙ ∇L(β) = 0` and `β ⊙ ∇L(β) = 0`. -/
theorem isSaddlePoint_iff_hadamard_self {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : EuclideanSpace ℝ (Fin d)) :
    isSaddlePoint X y β ↔ hadamard β (quadGrad X y β) = 0 := by
  rw [isSaddlePoint_iff]
  constructor
  · intro h
    ext i
    change β i * quadGrad X y β i = 0
    rcases h i with h0 | hg0
    · rw [h0, zero_mul]
    · rw [hg0, mul_zero]
  · intro h i
    have hi : β i * quadGrad X y β i = 0 := by
      simpa [hadamard_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h
    exact mul_eq_zero.1 hi

@[simp] theorem zero_isSaddlePoint {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : isSaddlePoint X y 0 := by
  rw [isSaddlePoint_iff]; intro _; exact Or.inl rfl

/-- Closedness of the set `{β | isSaddlePoint X y β}`. -/
theorem isClosed_setOf_isSaddlePoint {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : IsClosed {β | isSaddlePoint X y β} := by
  simp_rw [isSaddlePoint_def]
  have hg : Continuous (quadGrad X y) :=
    (((analyticOnNhd_quadLoss X y).contDiff (n := ∞)).continuous_gradient (by simp)).congr
      fun β ↦ gradient_quadLoss X y β
  have hcoord : ∀ i : Fin d,
      Continuous (fun β : EuclideanSpace ℝ (Fin d) ↦ |β i| * quadGrad X y β i) := fun i ↦
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).abs.mul
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp hg)
  have hcont : Continuous (fun β ↦ hadamard (vecAbs β) (quadGrad X y β)) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp (continuous_pi hcoord)
  exact isClosed_eq hcont continuous_const

/-- Set of critical points in predictor space visited by `betaHat` on `[0, ∞)`. -/
def visitedSaddles {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (betaHat : ℝ → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {b | ∃ τ ≥ (0 : ℝ), betaHat τ = b ∧ isSaddlePoint X y b}

/-- Definitional equality for `visitedSaddles`. -/
theorem visitedSaddles_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (betaHat : ℝ → EuclideanSpace ℝ (Fin d)) :
    visitedSaddles X y betaHat = {b | ∃ τ ≥ (0 : ℝ), betaHat τ = b ∧ isSaddlePoint X y b} := by
  rfl

@[simp] theorem mem_visitedSaddles_iff {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (betaHat : ℝ → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) :
    b ∈ visitedSaddles X y betaHat ↔ ∃ τ ≥ (0 : ℝ), betaHat τ = b ∧ isSaddlePoint X y b := by
  rfl

/-- Support-uniqueness of visited saddles: under `GeneralPosition X`, if `betaHat τ₁` (`τ₁ ≥ 0`)
and `betaHat τ₂` are critical points with the same zero-coordinate pattern, then
`betaHat τ₁ = betaHat τ₂`. -/
theorem eq_of_isSaddlePoint_of_same_support {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) {y : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {φ : ℕ → ℕ}
    {tHat : ℝ → ℝ} {betaHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hlim : RescaledSubseqLimit X y α φ tHat betaHat) {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁)
    (hs₁ : isSaddlePoint X y (betaHat τ₁)) (hs₂ : isSaddlePoint X y (betaHat τ₂))
    (hsupp : ∀ i : Fin d, betaHat τ₁ i = 0 ↔ betaHat τ₂ i = 0) :
    betaHat τ₁ = betaHat τ₂ := by
  set b₁ := betaHat τ₁
  set b₂ := betaHat τ₂
  set s₁ := limitDual X y tHat betaHat τ₁
  have hsub₁ := (subdifferential_l1Norm_iff s₁ b₁).1 (limitDual_mem_subdifferential hlim hτ₁)
  obtain ⟨hli₁, hcard₁⟩ :=
    linearIndependent_equicorrSet_of_generalPosition hgp (hlim.inRowSpan_limitDual τ₁)
  have hsupp_in_eq : ∀ i : Fin d, b₁ i ≠ 0 → i ∈ equicorrSet s₁ := fun i hne ↦ by
    rw [mem_equicorrSet_iff]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inr ((hsub₁ i).2.2.1 hlt)
    · exact Or.inl ((hsub₁ i).2.1 hgt)
  have hdiff_zero_outside : ∀ i : Fin d, i ∉ equicorrSet s₁ → (b₂ - b₁) i = 0 := fun i hnot ↦ by
    have hb₁0 : b₁ i = 0 := by
      by_contra hne
      exact hnot (hsupp_in_eq i hne)
    have hb₂0 : b₂ i = 0 := (hsupp i).1 hb₁0
    simp [hb₁0, hb₂0]
  by_cases hn0 : n = 0
  · subst hn0
    have hempty : equicorrSet s₁ = ∅ :=
      Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero (hcard₁.trans_eq (Nat.zero_min d)))
    ext i
    have h0 := hdiff_zero_outside i (by simp [hempty])
    rw [PiLp.sub_apply, sub_eq_zero] at h0
    exact h0.symm
  · have hinner₁ : ⟪quadGrad X y b₁, b₂ - b₁⟫_ℝ = 0 := by
      rw [PiLp.inner_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
      by_cases hb : b₁ i = 0
      · rw [hb, (hsupp i).1 hb, sub_self, zero_mul]
      · have hg0 : quadGrad X y b₁ i = 0 :=
          ((isSaddlePoint_iff X y b₁).1 hs₁ i).resolve_left hb
        rw [hg0, mul_zero]
    have hinner₂ : ⟪quadGrad X y b₂, b₁ - b₂⟫_ℝ = 0 := by
      rw [PiLp.inner_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
      by_cases hb : b₁ i = 0
      · rw [hb, (hsupp i).1 hb, sub_self, zero_mul]
      · have hb₂ : b₂ i ≠ 0 := fun h ↦ hb ((hsupp i).2 h)
        have hg0 : quadGrad X y b₂ i = 0 :=
          ((isSaddlePoint_iff X y b₂).1 hs₂ i).resolve_left hb₂
        rw [hg0, mul_zero]
    have ht₁ := quadLoss_taylor X y b₁ b₂
    have ht₂ := quadLoss_taylor X y b₂ b₁
    rw [hinner₁, add_zero] at ht₁
    rw [hinner₂, add_zero] at ht₂
    have hsum_sq_zero : ∑ r : Fin n, ⟪b₂ - b₁, matrixRow X r⟫_ℝ ^ 2 = 0 := by
      have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
      have hnonneg : 0 ≤ ∑ r : Fin n, ⟪b₁ - b₂, matrixRow X r⟫_ℝ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hmul_zero : (2 * (n : ℝ))⁻¹ * ∑ r : Fin n, ⟪b₂ - b₁, matrixRow X r⟫_ℝ ^ 2 ≤ 0 := by
        have hinv_nn : 0 ≤ (2 * (n : ℝ))⁻¹ := inv_nonneg.2 hn_pos.le
        nlinarith [mul_nonneg hinv_nn hnonneg]
      have hge_zero : 0 ≤ ∑ r : Fin n, ⟪b₂ - b₁, matrixRow X r⟫_ℝ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      exact le_antisymm
        (nonpos_of_mul_nonpos_right hmul_zero (inv_pos.2 hn_pos)) hge_zero
    have hrow_zero : ∀ r : Fin n, ⟪b₂ - b₁, matrixRow X r⟫_ℝ = 0 := fun r ↦
      sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1
        hsum_sq_zero r (Finset.mem_univ r))
    have hlin_comb : ∑ j : equicorrSet s₁, (b₂ - b₁) j.1 • matrixCol X j.1 = 0 := by
      ext r
      have hsum_r : (∑ j : equicorrSet s₁, (b₂ - b₁) j.1 • matrixCol X j.1) r =
          ∑ j : equicorrSet s₁, ((b₂ - b₁) j.1 • matrixCol X j.1) r := by
        let pr : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj r
        exact map_sum pr _ Finset.univ
      rw [hsum_r, PiLp.zero_apply]
      have hcol_eq : ∀ j : equicorrSet s₁,
          ((b₂ - b₁) j.1 • matrixCol X j.1) r = X r j.1 * (b₂ - b₁) j.1 := fun j ↦ by
        rw [PiLp.smul_apply, smul_eq_mul, matrixCol_apply, mul_comm]
      simp_rw [hcol_eq]
      have hfull := hrow_zero r
      rw [inner_matrixRow_eq] at hfull
      rw [← hfull]
      refine (Finset.sum_coe_sort (equicorrSet s₁) (fun i ↦ X r i * (b₂ - b₁) i)).trans ?_
      exact Finset.sum_subset (equicorrSet s₁).subset_univ fun i _ hi ↦ by
        rw [hdiff_zero_outside i hi, mul_zero]
    have hcoeff_zero := (Fintype.linearIndependent_iff.1 hli₁)
      (fun j : equicorrSet s₁ ↦ (b₂ - b₁) j.1) hlin_comb
    ext i
    by_cases hi : i ∈ equicorrSet s₁
    · have h0 := hcoeff_zero ⟨i, hi⟩
      rw [PiLp.sub_apply, sub_eq_zero] at h0
      exact h0.symm
    · have h0 := hdiff_zero_outside i hi
      rw [PiLp.sub_apply, sub_eq_zero] at h0
      exact h0.symm

/-- Finiteness and explicit cardinality bound on `visitedSaddles X y betaHat`: under
`GeneralPosition X`, `betaHat` visits at most `min (2^d) (∑_{k=0}^n d.choose k) ≤ 2^d` critical
points on `[0, ∞)`. -/
theorem finite_visited_saddles {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) {y : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {φ : ℕ → ℕ}
    {tHat : ℝ → ℝ} {betaHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hlim : RescaledSubseqLimit X y α φ tHat betaHat) :
    (visitedSaddles X y betaHat).Finite ∧
      ∃ F : Finset (EuclideanSpace ℝ (Fin d)),
        visitedSaddles X y betaHat = (F : Set (EuclideanSpace ℝ (Fin d))) ∧
        F.card ≤ min (2 ^ d) (∑ k ∈ Finset.range (n + 1), d.choose k) ∧
        F.card ≤ 2 ^ d := by
  classical
  let suppMap : EuclideanSpace ℝ (Fin d) → Finset (Fin d) :=
    fun b ↦ Finset.univ.filter fun i : Fin d ↦ b i ≠ 0
  let C_supps : Finset (Finset (Fin d)) :=
    (Finset.univ : Finset (Finset (Fin d))).filter fun S ↦ S.card ≤ min n d
  have hmaps : Set.MapsTo suppMap (visitedSaddles X y betaHat)
      (C_supps : Set (Finset (Fin d))) := by
    rintro b ⟨τ, hτ, rfl, _⟩
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    set s := limitDual X y tHat betaHat τ
    have hsub := (subdifferential_l1Norm_iff s (betaHat τ)).1
      (limitDual_mem_subdifferential hlim hτ)
    obtain ⟨_, hcard⟩ :=
      linearIndependent_equicorrSet_of_generalPosition hgp (hlim.inRowSpan_limitDual τ)
    have hsub_eq : suppMap (betaHat τ) ⊆ equicorrSet s := by
      intro i hi
      have hne : betaHat τ i ≠ 0 := (Finset.mem_filter.1 hi).2
      rw [mem_equicorrSet_iff]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ((hsub i).2.2.1 hlt)
      · exact Or.inl ((hsub i).2.1 hgt)
    exact (Finset.card_le_card hsub_eq).trans hcard
  have hinj : Set.InjOn suppMap (visitedSaddles X y betaHat) := by
    rintro b₁ ⟨τ₁, hτ₁, rfl, hs₁⟩ b₂ ⟨τ₂, _, rfl, hs₂⟩ heq
    refine eq_of_isSaddlePoint_of_same_support hgp hlim hτ₁ hs₁ hs₂ fun i ↦ ?_
    have hmem_iff : i ∈ suppMap (betaHat τ₁) ↔ i ∈ suppMap (betaHat τ₂) := by rw [heq]
    simp only [suppMap, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hmem_iff
    exact not_iff_not.1 hmem_iff
  have hfin : (visitedSaddles X y betaHat).Finite :=
    C_supps.finite_toSet.of_injOn hmaps hinj
  let F : Finset (EuclideanSpace ℝ (Fin d)) := hfin.toFinset
  have hF_eq : visitedSaddles X y betaHat = (F : Set (EuclideanSpace ℝ (Fin d))) :=
    hfin.coe_toFinset.symm
  have hcard_C : C_supps.card = min (2 ^ d) (∑ k ∈ Finset.range (n + 1), d.choose k) := by
    have hpart : C_supps =
        (Finset.range (min n d + 1)).biUnion fun k ↦
          (Finset.univ : Finset (Fin d)).powersetCard k := by
      ext S
      simp only [C_supps, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
      exact ⟨fun hle ↦ ⟨S.card, Nat.lt_succ_of_le hle, rfl⟩, fun ⟨k, hk, hc⟩ ↦ by omega⟩
    rw [hpart, Finset.card_biUnion]
    · simp_rw [Finset.card_powersetCard, Finset.card_fin]
      by_cases hnd : n ≤ d
      · rw [min_eq_left hnd]
        have hle : ∑ k ∈ Finset.range (n + 1), d.choose k ≤ 2 ^ d :=
          (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hnd))).trans_eq
            (Nat.sum_range_choose d)
        exact (min_eq_right hle).symm
      · have hdn : d ≤ n := (not_le.1 hnd).le
        rw [min_eq_right hdn, Nat.sum_range_choose d]
        have hge : 2 ^ d ≤ ∑ k ∈ Finset.range (n + 1), d.choose k :=
          (Nat.sum_range_choose d).symm.trans_le
            (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hdn)))
        exact (min_eq_left hge).symm
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro S hSi hSj
      rw [Finset.mem_powersetCard] at hSi hSj
      exact hij (hSi.2.symm.trans hSj.2)
  have hF_le : F.card ≤ min (2 ^ d) (∑ k ∈ Finset.range (n + 1), d.choose k) := by
    rw [← hcard_C]
    refine Finset.card_le_card_of_injOn suppMap
      (fun b hb ↦ hmaps (hfin.mem_toFinset.1 hb))
      (fun b₁ hb₁ b₂ hb₂ ↦ hinj (hfin.mem_toFinset.1 hb₁) (hfin.mem_toFinset.1 hb₂))
  exact ⟨hfin, F, hF_eq, hF_le, hF_le.trans (min_le_left _ _)⟩

/-- Strict loss decrease between any two distinct positions of `betaHat`: under
`GeneralPosition X`, if `0 ≤ τ₁ ≤ τ₂` and `betaHat τ₁ ≠ betaHat τ₂`, then
`quadLoss X y (betaHat τ₂) < quadLoss X y (betaHat τ₁)`. -/
theorem quadLoss_betaHat_lt_of_ne {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) {y : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {φ : ℕ → ℕ}
    {tHat : ℝ → ℝ} {betaHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hlim : RescaledSubseqLimit X y α φ tHat betaHat) {τ₁ τ₂ : ℝ}
    (hτ₁ : 0 ≤ τ₁) (hle : τ₁ ≤ τ₂) (hne : betaHat τ₁ ≠ betaHat τ₂) :
    quadLoss X y (betaHat τ₂) < quadLoss X y (betaHat τ₁) := by
  classical
  have hanti := antitoneOn_quadLoss_betaHat hlim
  have hloss_le : quadLoss X y (betaHat τ₂) ≤ quadLoss X y (betaHat τ₁) :=
    hanti hτ₁ (hτ₁.trans hle) hle
  refine lt_of_le_of_ne hloss_le fun hloss_eq ↦ ?_
  have hlt : τ₁ < τ₂ := lt_of_le_of_ne hle fun heq ↦ hne (congrArg betaHat heq)
  have hsaddle_ioo : ∀ s ∈ Set.Ioo τ₁ τ₂, betaHat s ∈ visitedSaddles X y betaHat := by
    intro s hs
    have hconst_ev : (fun u ↦ quadLoss X y (betaHat u)) =ᶠ[𝓝 s]
        fun _ ↦ quadLoss X y (betaHat τ₁) := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
      have hu_nn : 0 ≤ u := hτ₁.trans hu.1.le
      exact le_antisymm (hanti hτ₁ hu_nn hu.1.le)
        (hloss_eq ▸ hanti hu_nn (hτ₁.trans hle) hu.2.le)
    have hd_zero : HasDerivAt (fun u ↦ quadLoss X y (betaHat u)) 0 s :=
      (hasDerivAt_const s (quadLoss X y (betaHat τ₁))).congr_of_eventuallyEq hconst_ev
    have hs_crit : isSaddlePoint X y (betaHat s) := by
      by_contra hnot_crit
      have hh := hasDerivAt_heteroclinic_of_ne_zero hlim hnot_crit
      have heq_d := hh.2.2.2.1.unique hd_zero
      linarith [hh.2.2.2.2]
    exact ⟨s, hτ₁.trans hs.1.le, rfl, hs_crit⟩
  obtain ⟨_, F, hF_eq, _, _⟩ := finite_visited_saddles hgp hlim
  let g : ℝ → ℝ := fun s ↦ dist (betaHat τ₁) (betaHat s)
  have hg_cont : ContinuousOn g (Set.Icc τ₁ τ₂) :=
    (continuous_const.dist hlim.lipschitzWith_betaHat.continuous).continuousOn
  have hg_pos : 0 < g τ₂ := dist_pos.2 hne
  have hg_zero : g τ₁ = 0 := dist_self _
  let D : Finset ℝ := F.image (dist (betaHat τ₁))
  let r_val : ℕ → ℝ := fun m ↦ g τ₂ / ((m : ℝ) + 2)
  have hmaps_D : ∀ m ∈ Finset.range (D.card + 1), r_val m ∈ D := by
    intro m _
    have hr_pos : 0 < r_val m := div_pos hg_pos (by positivity)
    have hr_lt : r_val m < g τ₂ := div_lt_self hg_pos (by linarith)
    have hr_mem : r_val m ∈ Set.Icc (g τ₁) (g τ₂) := ⟨hg_zero ▸ hr_pos.le, hr_lt.le⟩
    obtain ⟨s, hs_icc, hs_eq⟩ := intermediate_value_Icc hle hg_cont hr_mem
    have hs_ne1 : s ≠ τ₁ := fun h ↦ by subst h; linarith
    have hs_ne2 : s ≠ τ₂ := fun h ↦ by subst h; linarith
    have hs_ioo : s ∈ Set.Ioo τ₁ τ₂ :=
      ⟨lt_of_le_of_ne hs_icc.1 hs_ne1.symm, lt_of_le_of_ne hs_icc.2 hs_ne2⟩
    have hbs_F : betaHat s ∈ F := by
      have := hsaddle_ioo s hs_ioo
      rwa [hF_eq, Finset.mem_coe] at this
    exact Finset.mem_image.2 ⟨betaHat s, hbs_F, hs_eq⟩
  have hinj_r : Set.InjOn r_val (Finset.range (D.card + 1)) := by
    intro m₁ _ m₂ _ heq
    have hd1 : (0 : ℝ) < (m₁ : ℝ) + 2 := by positivity
    have hd2 : (0 : ℝ) < (m₂ : ℝ) + 2 := by positivity
    have hmul : g τ₂ * ((m₂ : ℝ) + 2) = g τ₂ * ((m₁ : ℝ) + 2) := by
      dsimp [r_val] at heq
      exact (div_eq_div_iff hd1.ne' hd2.ne').1 heq
    have heq_cast : (m₁ : ℝ) + 2 = (m₂ : ℝ) + 2 :=
      (mul_left_cancel₀ hg_pos.ne' hmul).symm
    exact Nat.cast_injective (by linarith : (m₁ : ℝ) = (m₂ : ℝ))
  have hcard_bad := Finset.card_le_card_of_injOn r_val hmaps_D hinj_r
  rw [Finset.card_range] at hcard_bad
  omega

/-- Single-interval visit property: under `GeneralPosition X`, if `0 ≤ τ₁ ≤ u ≤ τ₂` and
`betaHat τ₁ = betaHat τ₂ = b`, then `betaHat u = b`. -/
theorem eq_of_betaHat_eq_endpoints {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) {y : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {φ : ℕ → ℕ}
    {tHat : ℝ → ℝ} {betaHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hlim : RescaledSubseqLimit X y α φ tHat betaHat)
    {b : EuclideanSpace ℝ (Fin d)} {τ₁ u τ₂ : ℝ}
    (hτ₁ : 0 ≤ τ₁) (h₁u : τ₁ ≤ u) (hu₂ : u ≤ τ₂)
    (hb₁ : betaHat τ₁ = b) (hb₂ : betaHat τ₂ = b) :
    betaHat u = b := by
  by_contra hne
  have hne1 : betaHat τ₁ ≠ betaHat u := fun h ↦ hne (h.symm.trans hb₁)
  have hlt1 := quadLoss_betaHat_lt_of_ne hgp hlim hτ₁ h₁u hne1
  have hle2 := antitoneOn_quadLoss_betaHat hlim (hτ₁.trans h₁u) (hτ₁.trans (h₁u.trans hu₂)) hu₂
  dsimp only at hle2
  rw [hb₁] at hlt1
  rw [hb₂] at hle2
  linarith

/-- Order-connectedness (`Set.OrdConnected`) of every level set `{τ ≥ 0 | betaHat τ = b}` under
`GeneralPosition X`, formalizing that each saddle point is visited at most once. -/
theorem ordConnected_levelSet_betaHat {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) {y : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {φ : ℕ → ℕ}
    {tHat : ℝ → ℝ} {betaHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hlim : RescaledSubseqLimit X y α φ tHat betaHat) (b : EuclideanSpace ℝ (Fin d)) :
    Set.OrdConnected {τ : ℝ | 0 ≤ τ ∧ betaHat τ = b} :=
  ⟨fun _ h₁ _ h₂ _ hu ↦
    ⟨h₁.1.trans hu.1, eq_of_betaHat_eq_endpoints hgp hlim h₁.1 hu.1 hu.2 h₁.2 h₂.2⟩⟩

/-! ### 2. Joint Continuity of `dlnInverseReparam` at `(0, β₀)` and Plateau Clock Speed -/

private lemma sq_sqrt_sub_sqrt_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (√x - √y) ^ 2 ≤ |x - y| := by
  rcases le_total x y with hxy | hyx
  · have hsqrt : √x ≤ √y := Real.sqrt_le_sqrt hxy
    have h1 : 0 ≤ √y - √x := sub_nonneg.2 hsqrt
    have h2 : √y - √x ≤ √y + √x := by linarith [Real.sqrt_nonneg x]
    calc (√x - √y) ^ 2 = (√y - √x) * (√y - √x) := by ring
      _ ≤ (√y - √x) * (√y + √x) := mul_le_mul_of_nonneg_left h2 h1
      _ = (√y) ^ 2 - (√x) ^ 2 := by ring
      _ = y - x := by rw [Real.sq_sqrt hy, Real.sq_sqrt hx]
      _ = |x - y| := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy)]
  · have hsqrt : √y ≤ √x := Real.sqrt_le_sqrt hyx
    have h1 : 0 ≤ √x - √y := sub_nonneg.2 hsqrt
    have h2 : √x - √y ≤ √x + √y := by linarith [Real.sqrt_nonneg y]
    calc (√x - √y) ^ 2 = (√x - √y) * (√x - √y) := by ring
      _ ≤ (√x - √y) * (√x + √y) := mul_le_mul_of_nonneg_left h2 h1
      _ = (√x) ^ 2 - (√y) ^ 2 := by ring
      _ = x - y := by rw [Real.sq_sqrt hx, Real.sq_sqrt hy]
      _ = |x - y| := (abs_of_nonneg (sub_nonneg.2 hyx)).symm

/-- Global uniform bound `‖dlnInverseReparam αvec β - dlnInverseReparam 0 β‖ ^ 2 ≤ 3 * ‖αvec‖ ^ 2`
independent of `β`. -/
theorem norm_dlnInverseReparam_sub_zero_sq_le {d : ℕ} (αvec β : EuclideanSpace ℝ (Fin d)) :
    ‖dlnInverseReparam αvec β - dlnInverseReparam 0 β‖ ^ 2 ≤ 3 * ‖αvec‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set a := αvec i
  set x := β i
  have hroot_ge : |x| ≤ √(x ^ 2 + a ^ 4) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg x, show 0 ≤ a ^ 4 by positivity])
  have hroot_le : √(x ^ 2 + a ^ 4) ≤ |x| + a ^ 2 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ |x| + a ^ 2)]
    exact Real.sqrt_le_sqrt (by
      have := sq_abs x
      nlinarith [abs_nonneg x, sq_nonneg a, show a ^ 4 = (a ^ 2) ^ 2 by ring])
  have hnn_snd : 0 ≤ -a ^ 2 + √(x ^ 2 + a ^ 4) := by
    have ha2 : a ^ 2 ≤ √(x ^ 2 + a ^ 4) := by
      rw [← Real.sqrt_sq (sq_nonneg a)]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg x, show a ^ 4 = (a ^ 2) ^ 2 by ring])
    linarith
  have hfst : ((dlnInverseReparam αvec β - dlnInverseReparam 0 β).ofLp.1 i) ^ 2 ≤ 2 * a ^ 2 := by
    change (√(a ^ 2 + √(x ^ 2 + a ^ 4)) - √((0 : ℝ) ^ 2 + √(x ^ 2 + (0 : ℝ) ^ 4))) ^ 2 ≤ 2 * a ^ 2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, add_zero,
      Real.sqrt_sq_eq_abs]
    have h1 := sq_sqrt_sub_sqrt_le (by positivity : 0 ≤ a ^ 2 + √(x ^ 2 + a ^ 4)) (abs_nonneg x)
    have h2 : |(a ^ 2 + √(x ^ 2 + a ^ 4)) - (|x|)| ≤ 2 * a ^ 2 := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    exact h1.trans h2
  have hsnd : ((dlnInverseReparam αvec β - dlnInverseReparam 0 β).ofLp.2 i) ^ 2 ≤ a ^ 2 := by
    change (Real.sign x * √(-a ^ 2 + √(x ^ 2 + a ^ 4)) -
      Real.sign x * √(-(0 : ℝ) ^ 2 + √(x ^ 2 + (0 : ℝ) ^ 4))) ^ 2 ≤ a ^ 2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_add,
      add_zero, Real.sqrt_sq_eq_abs]
    rw [← mul_sub, mul_pow]
    have hsign2 : Real.sign x ^ 2 ≤ 1 := by
      rcases Real.sign_apply_eq x with h | h | h <;> simp [h]
    have h1 := sq_sqrt_sub_sqrt_le hnn_snd (abs_nonneg x)
    have h2 : |(-a ^ 2 + √(x ^ 2 + a ^ 4)) - (|x|)| ≤ a ^ 2 := by
      rw [abs_le]
      exact ⟨by linarith [sq_nonneg a], by linarith⟩
    calc Real.sign x ^ 2 * (√(-a ^ 2 + √(x ^ 2 + a ^ 4)) - √(|x|)) ^ 2
        ≤ 1 * (√(-a ^ 2 + √(x ^ 2 + a ^ 4)) - √(|x|)) ^ 2 :=
          mul_le_mul_of_nonneg_right hsign2 (sq_nonneg _)
      _ ≤ a ^ 2 := by linarith
  change ((dlnInverseReparam αvec β - dlnInverseReparam 0 β).ofLp.1 i) ^ 2 +
      ((dlnInverseReparam αvec β - dlnInverseReparam 0 β).ofLp.2 i) ^ 2 ≤ 3 * a ^ 2
  linarith

/-- Global uniform bound `‖dlnInverseReparam αvec β - dlnInverseReparam 0 β‖ ≤ 2 * ‖αvec‖`. -/
theorem norm_dlnInverseReparam_sub_zero_le {d : ℕ} (αvec β : EuclideanSpace ℝ (Fin d)) :
    ‖dlnInverseReparam αvec β - dlnInverseReparam 0 β‖ ≤ 2 * ‖αvec‖ := by
  have hsq : ‖dlnInverseReparam αvec β - dlnInverseReparam 0 β‖ ^ 2 ≤ (2 * ‖αvec‖) ^ 2 :=
    (norm_dlnInverseReparam_sub_zero_sq_le αvec β).trans (by nlinarith [sq_nonneg ‖αvec‖])
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

/-- Global continuity of `β ↦ dlnInverseReparam 0 β` (`u_i = √|β_i|`, `v_i = sign(β_i) √|β_i|`). -/
theorem continuous_dlnInverseReparam_zero {d : ℕ} :
    Continuous (dlnInverseReparam (0 : EuclideanSpace ℝ (Fin d))) := by
  have hfst : ∀ i : Fin d,
      Continuous (fun β : EuclideanSpace ℝ (Fin d) ↦
        (dlnInverseReparam 0 β).ofLp.1 i) := fun i ↦ by
    have heq : (fun β : EuclideanSpace ℝ (Fin d) ↦ (dlnInverseReparam 0 β).ofLp.1 i) =
        fun β ↦ √(|β i|) := by
      ext β
      change √((0 : ℝ) ^ 2 + √(β i ^ 2 + (0 : ℝ) ^ 4)) = √(|β i|)
      simp [Real.sqrt_sq_eq_abs]
    rw [heq]
    exact (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).abs.sqrt
  have hsnd : ∀ i : Fin d,
      Continuous (fun β : EuclideanSpace ℝ (Fin d) ↦
        (dlnInverseReparam 0 β).ofLp.2 i) := fun i ↦ by
    rw [continuous_iff_continuousAt]
    intro β₀
    have heq_fn : (fun β : EuclideanSpace ℝ (Fin d) ↦ (dlnInverseReparam 0 β).ofLp.2 i) =
        fun β ↦ Real.sign (β i) * √(|β i|) := by
      ext β
      change Real.sign (β i) * √(-(0 : ℝ) ^ 2 + √(β i ^ 2 + (0 : ℝ) ^ 4)) =
        Real.sign (β i) * √(|β i|)
      simp [Real.sqrt_sq_eq_abs]
    rw [heq_fn]
    rcases lt_trichotomy (β₀ i) 0 with hneg | hzero | hpos
    · have hev : (fun β : EuclideanSpace ℝ (Fin d) ↦ Real.sign (β i) * √(|β i|)) =ᶠ[𝓝 β₀]
          fun β ↦ -√(|β i|) := by
        filter_upwards [((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).tendsto β₀).eventually
          (Iio_mem_nhds hneg)] with β hβ
        rw [Real.sign_of_neg hβ, neg_one_mul]
      exact (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).abs.sqrt.neg).continuousAt).congr hev.symm
    · rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε ^ 2, sq_pos_of_pos hε, fun {β} hβ ↦ ?_⟩
      simp only [hzero, abs_zero, Real.sqrt_zero, mul_zero, Real.dist_eq, sub_zero, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      have hsign_le : |Real.sign (β i)| ≤ 1 := by
        rcases Real.sign_apply_eq (β i) with h | h | h <;> simp [h]
      have hbi_lt : |β i| < ε ^ 2 := by
        have hle_n : |β i - β₀ i| ≤ ‖β - β₀‖ := by
          simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (β - β₀) i
        rw [hzero, sub_zero] at hle_n
        exact hle_n.trans_lt (by simpa [dist_eq_norm] using hβ)
      have hsqrt_lt : √(|β i|) < ε :=
        (Real.sqrt_lt_sqrt (abs_nonneg _) hbi_lt).trans_eq (Real.sqrt_sq hε.le)
      calc |Real.sign (β i)| * √(|β i|) ≤ 1 * √(|β i|) :=
            mul_le_mul_of_nonneg_right hsign_le (Real.sqrt_nonneg _)
        _ < ε := by rwa [one_mul]
    · have hev : (fun β : EuclideanSpace ℝ (Fin d) ↦ Real.sign (β i) * √(|β i|)) =ᶠ[𝓝 β₀]
          fun β ↦ √(|β i|) := by
        filter_upwards [((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).tendsto β₀).eventually
          (Ioi_mem_nhds hpos)] with β hβ
        rw [Real.sign_of_pos hβ, one_mul]
      exact (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).abs.sqrt).continuousAt).congr hev.symm
  have h1 : Continuous (fun β : EuclideanSpace ℝ (Fin d) ↦ (dlnInverseReparam 0 β).ofLp.1) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp (continuous_pi hfst)
  have h2 : Continuous (fun β : EuclideanSpace ℝ (Fin d) ↦ (dlnInverseReparam 0 β).ofLp.2) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp (continuous_pi hsnd)
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin d))).symm.continuous.comp (h1.prodMk h2)

/-- Joint continuity of `(αvec, β) ↦ dlnInverseReparam αvec β` at `(0, β₀)`. -/
theorem continuousAt_dlnInverseReparam_zero {d : ℕ} (β₀ : EuclideanSpace ℝ (Fin d)) :
    ContinuousAt
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ dlnInverseReparam p.1 p.2)
      (0, β₀) := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ_b, hδb_pos, hδb⟩ :=
    Metric.continuousAt_iff.1 (continuous_dlnInverseReparam_zero.continuousAt (x := β₀))
      (ε / 2) (half_pos hε)
  let δ : ℝ := min (ε / 4) δ_b
  have hδ_pos : 0 < δ := lt_min (by positivity) hδb_pos
  refine ⟨δ, hδ_pos, fun {p} hp ↦ ?_⟩
  rw [Prod.dist_eq] at hp
  have hp1 : ‖p.1‖ < ε / 4 := by
    have h := (le_max_left _ _).trans_lt hp
    rw [dist_zero_right] at h
    exact h.trans_le (min_le_left _ _)
  have hp2 : dist p.2 β₀ < δ_b :=
    ((le_max_right _ _).trans_lt hp).trans_le (min_le_right _ _)
  have hpart1 : dist (dlnInverseReparam p.1 p.2) (dlnInverseReparam 0 p.2) ≤ 2 * ‖p.1‖ := by
    rw [dist_eq_norm]; exact norm_dlnInverseReparam_sub_zero_le p.1 p.2
  have hpart2 : dist (dlnInverseReparam 0 p.2) (dlnInverseReparam 0 β₀) < ε / 2 := hδb hp2
  linarith [dist_triangle (dlnInverseReparam p.1 p.2) (dlnInverseReparam 0 p.2)
    (dlnInverseReparam 0 β₀)]

private def klSignedProfile (c θ r : ℝ) : ℝ :=
  if 0 ≤ r then TauCeti.lojasiewiczProfile c θ r else -TauCeti.lojasiewiczProfile c θ (-r)

private lemma abs_klSignedProfile_le {c θ M r : ℝ} (hc : 0 ≤ c) (hθ : θ < 1)
    (hr : |r| ≤ M) : |klSignedProfile c θ r| ≤ c / (1 - θ) * M ^ (1 - θ) := by
  have hp_pos : 0 < 1 - θ := sub_pos.2 hθ
  have hval : |klSignedProfile c θ r| = c / (1 - θ) * |r| ^ (1 - θ) := by
    dsimp [klSignedProfile]
    split_ifs with h
    · rw [abs_of_nonneg (by
        rw [TauCeti.lojasiewiczProfile_eq_mul_rpow_of_nonneg hθ h]
        exact mul_nonneg (div_nonneg hc hp_pos.le) (Real.rpow_nonneg h _)),
        TauCeti.lojasiewiczProfile_eq_mul_rpow_of_nonneg hθ h, abs_of_nonneg h]
    · have hpos : 0 < -r := neg_pos.2 (lt_of_not_ge h)
      rw [abs_neg, TauCeti.lojasiewiczProfile_of_pos hpos,
        abs_of_nonneg (mul_nonneg (div_nonneg hc hp_pos.le) (Real.rpow_nonneg hpos.le _)),
        abs_of_neg (lt_of_not_ge h)]
  rw [hval]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg r) hr hp_pos.le)
    (div_nonneg hc hp_pos.le)

private lemma monotone_klSignedProfile {c θ : ℝ} (hc : 0 ≤ c) (hθ : θ < 1) :
    Monotone (klSignedProfile c θ) := by
  intro a b hab
  have hp_pos : 0 < 1 - θ := sub_pos.2 hθ
  have hscale : 0 ≤ c / (1 - θ) := div_nonneg hc hp_pos.le
  dsimp [klSignedProfile]
  split_ifs with ha hb hb
  · rw [TauCeti.lojasiewiczProfile_eq_mul_rpow_of_nonneg hθ ha,
      TauCeti.lojasiewiczProfile_eq_mul_rpow_of_nonneg hθ hb]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha hab hp_pos.le) hscale
  · exfalso; exact hb (ha.trans hab)
  · have h1 : 0 ≤ TauCeti.lojasiewiczProfile c θ (-a) := by
      rw [TauCeti.lojasiewiczProfile_eq_mul_rpow_of_nonneg hθ (by linarith)]
      exact mul_nonneg hscale (Real.rpow_nonneg (by linarith) _)
    have h2 : 0 ≤ TauCeti.lojasiewiczProfile c θ b := by
      rw [TauCeti.lojasiewiczProfile_eq_mul_rpow_of_nonneg hθ hb]
      exact mul_nonneg hscale (Real.rpow_nonneg hb _)
    linarith
  · rw [TauCeti.lojasiewiczProfile_eq_mul_rpow_of_nonneg hθ (by linarith),
      TauCeti.lojasiewiczProfile_eq_mul_rpow_of_nonneg hθ (by linarith)]
    exact neg_le_neg (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith) (neg_le_neg hab) hp_pos.le) hscale)

private lemma hasDerivAt_klSignedProfile {c θ r : ℝ} (hθ : θ < 1) (hr : r ≠ 0) :
    HasDerivAt (klSignedProfile c θ) (c * |r| ^ (-θ)) r := by
  rcases lt_or_gt_of_ne hr with hr_neg | hr_pos
  · have hpos : 0 < -r := neg_pos.2 hr_neg
    have hderiv := ((TauCeti.hasDerivAt_lojasiewiczProfile (c := c) hθ hpos).comp r
      (hasDerivAt_id r).neg).neg
    have hrew : -(c * (-r) ^ (-θ) * -1) = c * |r| ^ (-θ) := by
      rw [abs_of_neg hr_neg]; ring
    rw [hrew] at hderiv
    refine hderiv.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hr_neg] with u hu
    change klSignedProfile c θ u = -TauCeti.lojasiewiczProfile c θ (-u)
    rw [klSignedProfile, ite_eq_right (not_le.2 hu)]
  · have hderiv : HasDerivAt (TauCeti.lojasiewiczProfile c θ) (c * |r| ^ (-θ)) r := by
      rw [abs_of_pos hr_pos]
      exact TauCeti.hasDerivAt_lojasiewiczProfile (c := c) hθ hr_pos
    refine hderiv.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr_pos] with u hu
    rw [klSignedProfile, ite_eq_left (le_of_lt hu)]

private lemma analytic_local_kl_length_small {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf : AnalyticOnNhd ℝ f univ) (w₀ : E) :
    ∀ ρ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ (w : ℝ → E) (T : ℝ), 0 ≤ T →
      ContinuousOn w (Set.Icc 0 T) →
      (∀ t ∈ Set.Icc 0 T, dist (w t) w₀ < r) →
      (∀ t ∈ Set.Ioo 0 T, HasDerivAt w (-gradient f (w t)) t) →
      ∫ t in (0 : ℝ)..T, ‖gradient f (w t)‖ ≤ ρ := by
  obtain ⟨ε_kl, hε_kl, η_kl, hη_kl, c, hc, θ, hθ, hsat⟩ :=
    VariationalAnalysis.exists_uniform_twoSidedLojasiewicz_analytic_of_isCompact
      (K := {w₀}) isCompact_singleton (Set.singleton_nonempty w₀)
      (fun x hx ↦ congrArg f (Set.mem_singleton_iff.1 hx)) (fun x _ ↦ hf x (Set.mem_univ x))
  have hf_cont : Continuous f := (hf.contDiff (n := ∞)).continuous
  have hg_cont : Continuous (gradient f) :=
    (hf.contDiff (n := ∞)).continuous_gradient (by simp)
  intro ρ hρ
  have hp_pos : 0 < 1 - θ := sub_pos.2 hθ.2
  have hscale_pos : 0 < 2 * (c / (1 - θ)) := by positivity
  let δ_val : ℝ := min (η_kl / 2) ((ρ / (2 * (c / (1 - θ)))) ^ (1 - θ)⁻¹)
  have hδ_pos : 0 < δ_val :=
    lt_min (half_pos hη_kl) (Real.rpow_pos_of_pos (div_pos hρ hscale_pos) _)
  obtain ⟨r_f, hrf_pos, hrf⟩ := Metric.continuousAt_iff.1 (hf_cont.continuousAt (x := w₀))
    δ_val hδ_pos
  let r : ℝ := min ε_kl r_f
  refine ⟨r, lt_min hε_kl hrf_pos, fun w T hT hw_cont hw_ball hw_deriv ↦ ?_⟩
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp [hρ.le]
  let E_fn : ℝ → ℝ := fun t ↦ f (w t)
  have hE_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt E_fn (-‖gradient f (w t)‖ ^ 2) t := by
    intro t ht
    have hgrad_at : HasGradientAt f (gradient f (w t)) (w t) :=
      (hf (w t) (Set.mem_univ _)).differentiableAt.hasGradientAt
    have hcomp := (hasGradientAt_iff_hasFDerivAt.1 hgrad_at).comp_hasDerivAt t (hw_deriv t ht)
    refine hcomp.congr_deriv ?_
    rw [InnerProductSpace.toDual_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq]
  have hE_anti : AntitoneOn E_fn (Set.Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) (hf_cont.comp_continuousOn hw_cont)
      (f' := fun t ↦ -‖gradient f (w t)‖ ^ 2)
      (by rw [interior_Icc]; exact fun t ht ↦ (hE_deriv t ht).hasDerivWithinAt)
      (by rw [interior_Icc]; exact fun _ _ ↦ neg_nonpos.2 (sq_nonneg _))
  let H : ℝ → ℝ := fun t ↦ klSignedProfile c θ (E_fn t - f w₀)
  have hH_anti : AntitoneOn H (Set.Icc 0 T) := fun a ha b hb hab ↦
    monotone_klSignedProfile hc.le hθ.2 (sub_le_sub_right (hE_anti ha hb hab) (f w₀))
  obtain ⟨hH_ae_diff, hH_lint⟩ := TauCeti.antitoneOn_ae_diff_and_lintegral hT hH_anti
  let S_zero : Set ℝ := {t ∈ Set.Icc 0 T | E_fn t = f w₀}
  let F_ends : Finset ℝ := {sInf S_zero, sSup S_zero}
  have hF_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), t ∉ (F_ends : Set ℝ) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    have hnull : volume (F_ends : Set ℝ) = 0 := (Finset.finite_toSet F_ends).measure_zero volume
    have hcompl : ∀ᵐ t : ℝ, t ∉ (F_ends : Set ℝ) := by rw [ae_iff]; simp [hnull]
    exact hcompl.mono fun _ ht _ ↦ ht
  have hae_le : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T), ‖gradient f (w t)‖ ≤ -deriv H t := by
    rw [← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hH_ae_diff, hF_ae] with
      t ht_oo _ ht_notF
    by_cases heq0 : E_fn t = f w₀
    · have ht_mem : t ∈ S_zero := ⟨Set.Ioo_subset_Icc_self ht_oo, heq0⟩
      have hbddB : BddBelow S_zero := ⟨0, fun _ hs ↦ hs.1.1⟩
      have hbddA : BddAbove S_zero := ⟨T, fun _ hs ↦ hs.1.2⟩
      have hinf_lt : sInf S_zero < t := lt_of_le_of_ne (csInf_le hbddB ht_mem)
        (fun h ↦ ht_notF (by simp [F_ends, h.symm]))
      have hlt_sup : t < sSup S_zero := lt_of_le_of_ne (le_csSup hbddA ht_mem)
        (fun h ↦ ht_notF (by simp [F_ends, h]))
      obtain ⟨t₁, ht₁_mem, ht₁_lt⟩ := (csInf_lt_iff hbddB ⟨t, ht_mem⟩).1 hinf_lt
      obtain ⟨t₂, ht₂_mem, ht_lt₂⟩ := (lt_csSup_iff hbddA ⟨t, ht_mem⟩).1 hlt_sup
      have hconst_nhds : E_fn =ᶠ[𝓝 t] fun _ ↦ f w₀ := by
        filter_upwards [Ioo_mem_nhds ht₁_lt ht_lt₂] with s hs
        have hsIcc : s ∈ Set.Icc 0 T := ⟨ht₁_mem.1.1.trans hs.1.le, hs.2.le.trans ht₂_mem.1.2⟩
        exact le_antisymm (ht₁_mem.2 ▸ hE_anti ht₁_mem.1 hsIcc hs.1.le)
          (ht₂_mem.2 ▸ hE_anti hsIcc ht₂_mem.1 hs.2.le)
      have hsq0 : -‖gradient f (w t)‖ ^ 2 = 0 :=
        (hE_deriv t ht_oo).unique ((hasDerivAt_const t (f w₀)).congr_of_eventuallyEq hconst_nhds)
      have hnorm0 : ‖gradient f (w t)‖ = 0 := sq_eq_zero_iff.1 (by linarith)
      have hH_np : deriv H t ≤ 0 := by
        have hsl := hH_anti.derivWithin_nonpos (x := t) (s := Set.Icc 0 T)
        rwa [derivWithin_of_mem_nhds (Icc_mem_nhds ht_oo.1 ht_oo.2)] at hsl
      linarith
    · have hHd : HasDerivAt H
          ((c * |E_fn t - f w₀| ^ (-θ)) * (-‖gradient f (w t)‖ ^ 2)) t := by
        have hd1 := hasDerivAt_klSignedProfile (c := c) (r := E_fn t - f w₀) hθ.2
          (sub_ne_zero.2 heq0)
        simpa only [Function.comp_def, smul_eq_mul, mul_comm] using
          hd1.comp t ((hE_deriv t ht_oo).sub_const (f w₀))
      have hH_eq : -deriv H t = c * |E_fn t - f w₀| ^ (-θ) * ‖gradient f (w t)‖ ^ 2 := by
        rw [hHd.deriv]; ring
      rw [hH_eq]
      have ht_icc : t ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self ht_oo
      have hdist_ε : Metric.infDist (w t) {w₀} < ε_kl := by
        rw [Metric.infDist_singleton]
        exact (hw_ball t ht_icc).trans_le (min_le_left _ _)
      have hf_δ : |f (w t) - f w₀| < δ_val := by
        simpa [Real.dist_eq] using hrf ((hw_ball t ht_icc).trans_le (min_le_right _ _))
      have hpos_r : 0 < |(f (w t) : EReal).toReal - f w₀| := by
        simpa only [EReal.toReal_coe] using abs_pos.2 (sub_ne_zero.2 heq0)
      have hlt_r : |(f (w t) : EReal).toReal - f w₀| < η_kl := by
        simpa only [EReal.toReal_coe] using
          hf_δ.trans_le ((min_le_left _ _).trans_lt (half_lt_self hη_kl)).le
      have hsubdiff : fderiv ℝ f (w t) ∈
          VariationalAnalysis.limitingSubdiff (fun x ↦ (f x : EReal)) (w t) := by
        rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
          ((hf (w t) (Set.mem_univ _)).contDiffAt (n := 1))]
        exact Set.mem_singleton _
      have hkl_t := hsat.2 (w t) hdist_ε (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
        hpos_r hlt_r (fderiv ℝ f (w t)) hsubdiff
      have hderiv_psi :
          deriv (TauCeti.lojasiewiczProfile c θ) |(f (w t) : EReal).toReal - f w₀| =
            c * |E_fn t - f w₀| ^ (-θ) := by
        rw [TauCeti.deriv_lojasiewiczProfile hθ.2 hpos_r, EReal.toReal_coe]
      have hnorm_fd : ‖fderiv ℝ f (w t)‖ = ‖gradient f (w t)‖ := by
        rw [(hasGradientAt_iff_hasFDerivAt.1
          (hf (w t) (Set.mem_univ _)).differentiableAt.hasGradientAt).fderiv]
        exact LinearIsometryEquiv.norm_map _ _
      rw [hderiv_psi, hnorm_fd] at hkl_t
      calc ‖gradient f (w t)‖ = ‖gradient f (w t)‖ * 1 := (mul_one _).symm
        _ ≤ ‖gradient f (w t)‖ * (c * |E_fn t - f w₀| ^ (-θ) * ‖gradient f (w t)‖) :=
            mul_le_mul_of_nonneg_left hkl_t (norm_nonneg _)
        _ = c * |E_fn t - f w₀| ^ (-θ) * ‖gradient f (w t)‖ ^ 2 := by ring
  have hint_norm : IntegrableOn (fun t ↦ ‖gradient f (w t)‖) (Set.Ioc 0 T) volume :=
    (hg_cont.norm.comp_continuousOn hw_cont).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hH_drop_le : H 0 - H T ≤ ρ := by
    have hf0_δ : |E_fn 0 - f w₀| ≤ δ_val := by
      simpa [Real.dist_eq] using
        (hrf ((hw_ball 0 (Set.left_mem_Icc.2 hT)).trans_le (min_le_right _ _))).le
    have hfT_δ : |E_fn T - f w₀| ≤ δ_val := by
      simpa [Real.dist_eq] using
        (hrf ((hw_ball T (Set.right_mem_Icc.2 hT)).trans_le (min_le_right _ _))).le
    have ha0 := abs_klSignedProfile_le hc.le hθ.2 hf0_δ
    have haT := abs_klSignedProfile_le hc.le hθ.2 hfT_δ
    have hδ_rpow : δ_val ^ (1 - θ) ≤ ρ / (2 * (c / (1 - θ))) := by
      have hle_min : δ_val ≤ (ρ / (2 * (c / (1 - θ)))) ^ (1 - θ)⁻¹ := min_le_right _ _
      calc δ_val ^ (1 - θ)
          ≤ ((ρ / (2 * (c / (1 - θ)))) ^ (1 - θ)⁻¹) ^ (1 - θ) :=
            Real.rpow_le_rpow hδ_pos.le hle_min hp_pos.le
        _ = (ρ / (2 * (c / (1 - θ)))) ^ ((1 - θ)⁻¹ * (1 - θ)) :=
            (Real.rpow_mul (div_pos hρ hscale_pos).le _ _).symm
        _ = ρ / (2 * (c / (1 - θ))) := by rw [inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
    have hprod_le : 2 * (c / (1 - θ) * δ_val ^ (1 - θ)) ≤ ρ := by
      have hm := mul_le_mul_of_nonneg_left hδ_rpow hscale_pos.le
      refine (le_of_eq (by ring)).trans (hm.trans_eq ?_)
      field_simp [hscale_pos.ne']
    dsimp only [H]
    linarith [le_abs_self (klSignedProfile c θ (E_fn 0 - f w₀)),
      neg_le_abs (klSignedProfile c θ (E_fn T - f w₀))]
  have hofReal_le : ENNReal.ofReal (∫ t in (0 : ℝ)..T, ‖gradient f (w t)‖) ≤ ENNReal.ofReal ρ :=
    calc ENNReal.ofReal (∫ t in (0 : ℝ)..T, ‖gradient f (w t)‖)
        = ENNReal.ofReal (∫ t in Set.Ioc 0 T, ‖gradient f (w t)‖) := by
            rw [intervalIntegral.integral_of_le hT]
      _ = ∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal ‖gradient f (w t)‖ :=
            MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_norm
              (ae_of_all _ fun _ ↦ norm_nonneg _)
      _ ≤ ∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal (-deriv H t) :=
            lintegral_mono_ae (hae_le.mono fun _ ht ↦ ENNReal.ofReal_le_ofReal ht)
      _ ≤ ENNReal.ofReal (H 0 - H T) := hH_lint
      _ ≤ ENNReal.ofReal ρ := ENNReal.ofReal_le_ofReal hH_drop_le
  exact (ENNReal.ofReal_le_ofReal_iff hρ.le).1 hofReal_le

private lemma norm_deriv_dlnBeta_le_flow {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (α : ℝ) {s : ℝ} (hs : 0 < s) :
    ‖deriv (dlnBeta X y α) s‖ ≤ ‖dlnFlow X y α s‖ * ‖deriv (dlnFlow X y α) s‖ := by
  set w := dlnFlow X y α s
  set Lmap : WeightSpace d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i ↦
        ((WithLp.equiv 2 _ w).2 i • coordFstCLM d i) +
        ((WithLp.equiv 2 _ w).1 i • coordSndCLM d i))
  have hd_flow : HasDerivAt (dlnFlow X y α) (-dlnGrad X y w) s :=
    hasDerivAt_dlnFlow X y α hs
  have hd_beta : HasDerivAt (dlnBeta X y α) (Lmap (-dlnGrad X y w)) s :=
    (hasFDerivAt_betaOfWeight w).comp_hasDerivAt s hd_flow
  rw [hd_flow.deriv, hd_beta.deriv, norm_neg]
  set u := WithLp.fst w
  set v := WithLp.snd w
  set du := WithLp.fst (dlnGrad X y w)
  set dv := WithLp.snd (dlnGrad X y w)
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
    EuclideanSpace.real_norm_sq_eq, WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  have hcoord : ∀ i : Fin d,
      (Lmap (-dlnGrad X y w) i) ^ 2 ≤ (u i ^ 2 + v i ^ 2) * (du i ^ 2 + dv i ^ 2) := fun i ↦ by
    change (v i * (-du i) + u i * (-dv i)) ^ 2 ≤ _
    nlinarith [sq_nonneg (v i * dv i - u i * du i)]
  have hsum_prod : ∑ i : Fin d, (u i ^ 2 + v i ^ 2) * (du i ^ 2 + dv i ^ 2) ≤
      (∑ i : Fin d, (u i ^ 2 + v i ^ 2)) * (∑ j : Fin d, (du j ^ 2 + dv j ^ 2)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
        (Finset.mem_univ i))
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  exact (Finset.sum_le_sum fun i _ ↦ hcoord i).trans hsum_prod

/-- Constant-plateau unit-speed theorem: whenever `betaHat` is constant (`= β_c`) on `[τ₁, τ₂]`
with `0 ≤ τ₁ ≤ τ₂`, the limiting rescaled clock advances at exact unit speed:
`tHat τ₂ - tHat τ₁ = τ₂ - τ₁`. -/
theorem tHat_sub_eq_of_const_betaHat {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {φ : ℕ → ℕ}
    {tHat : ℝ → ℝ} {betaHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hlim : RescaledSubseqLimit X y α φ tHat betaHat)
    {β_c : EuclideanSpace ℝ (Fin d)} {τ₁ τ₂ : ℝ}
    (hτ₁ : 0 ≤ τ₁) (hle : τ₁ ≤ τ₂) (hconst : ∀ τ ∈ Set.Icc τ₁ τ₂, betaHat τ = β_c) :
    tHat τ₂ - tHat τ₁ = τ₂ - τ₁ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  let z₀ : EuclideanSpace ℝ (Fin d) := 0
  let w_c : WeightSpace d := dlnInverseReparam z₀ β_c
  let L_k : ℕ → ℝ := fun k ↦ Real.log (1 / α (φ k))
  let t₁ : ℕ → ℝ := fun k ↦ slowTime X y (α (φ k)) τ₁
  let t₂ : ℕ → ℝ := fun k ↦ slowTime X y (α (φ k)) τ₂
  let s₁ : ℕ → ℝ := fun k ↦ L_k k * t₁ k
  let s₂ : ℕ → ℝ := fun k ↦ L_k k * t₂ k
  have hflow_close : ∀ r > (0 : ℝ), ∀ᶠ k in atTop,
      ∀ s ∈ Set.Icc (s₁ k) (s₂ k), dist (dlnFlow X y (α (φ k)) s) w_c < r := by
    intro r hr
    obtain ⟨δ_b, hδb_pos, hδb⟩ :=
      Metric.continuousAt_iff.1
        ((continuous_dlnInverseReparam_zero (d := d)).continuousAt (x := β_c))
        (r / 2) (half_pos hr)
    have hα_vec_zero : Tendsto (fun k ↦ α (φ k) • onesVec d) atTop (𝓝 0) := by
      simpa using ((tendsto_nhdsWithin_iff.1 hlim.tendsto_alpha_subseq).1).smul_const (onesVec d)
    have hunif_b : TendstoUniformlyOn (fun k τ ↦ slowBeta X y (α (φ k)) τ)
        betaHat atTop (Set.Icc τ₁ τ₂) :=
      (hlim.tendstoUniformlyOn_betaHat τ₂ (hτ₁.trans hle)).mono
        (Set.Icc_subset_Icc hτ₁ le_rfl)
    filter_upwards [hlim.eventually_alpha_mem_Ioo_one,
      hα_vec_zero.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < r / 4)),
      (Metric.tendstoUniformlyOn_iff.1 hunif_b) δ_b hδb_pos]
      with k hk_α hk_αv hk_b s hs
    have hL_pos : 0 < L_k k := Real.log_pos (one_lt_one_div hk_α.1 hk_α.2)
    have hs_nn : 0 ≤ s := (mul_nonneg hL_pos.le (slowTime_nonneg X y _ τ₁)).trans hs.1
    let u : ℝ := s / L_k k
    have hu_nn : 0 ≤ u := div_nonneg hs_nn hL_pos.le
    have hu_mem : u ∈ Set.Icc (t₁ k) (t₂ k) := by
      refine ⟨?_, ?_⟩
      · exact (le_div_iff₀ hL_pos).2 (by simpa [mul_comm] using hs.1)
      · exact (div_le_iff₀ hL_pos).2 (by simpa [mul_comm] using hs.2)
    let τ_u : ℝ := arcTime X y (α (φ k)) u
    have hτu_mem : τ_u ∈ Set.Icc τ₁ τ₂ := by
      have hmono_arc := (strictMonoOn_arcTime X y hk_α).monotoneOn
      have h1 := hmono_arc (slowTime_nonneg X y _ τ₁) hu_nn hu_mem.1
      have h2 := hmono_arc hu_nn (slowTime_nonneg X y _ τ₂) hu_mem.2
      rw [arcTime_slowTime X y hk_α hτ₁] at h1
      rw [arcTime_slowTime X y hk_α (hτ₁.trans hle)] at h2
      exact ⟨h1, h2⟩
    have hbeta_eq : dlnBeta X y (α (φ k)) s = slowBeta X y (α (φ k)) τ_u := by
      have hLu : L_k k * u = s := mul_div_cancel₀ s hL_pos.ne'
      rw [← hLu, ← accelBeta_def, ← slowBeta_arcTime X y hk_α hu_nn]
    rw [dlnFlow_eq_dlnInverseReparam X y hk_α.1 hs_nn, hbeta_eq]
    have hα_lt : ‖α (φ k) • onesVec d‖ < r / 4 := by
      simpa [dist_zero_right] using hk_αv
    have h1 : dist (dlnInverseReparam (α (φ k) • onesVec d) (slowBeta X y (α (φ k)) τ_u))
        (dlnInverseReparam z₀ (slowBeta X y (α (φ k)) τ_u)) ≤ 2 * ‖α (φ k) • onesVec d‖ := by
      rw [dist_eq_norm]
      exact norm_dlnInverseReparam_sub_zero_le _ _
    have hb_dist : dist (slowBeta X y (α (φ k)) τ_u) β_c < δ_b := by
      have hb := hk_b τ_u hτu_mem
      rwa [hconst τ_u hτu_mem, dist_comm] at hb
    have h2 : dist (dlnInverseReparam z₀ (slowBeta X y (α (φ k)) τ_u)) w_c < r / 2 :=
      hδb hb_dist
    linarith [dist_triangle (dlnInverseReparam (α (φ k) • onesVec d) (slowBeta X y (α (φ k)) τ_u))
      (dlnInverseReparam z₀ (slowBeta X y (α (φ k)) τ_u)) w_c]
  have hint_accel_zero : Tendsto
      (fun k ↦ ∫ u in (t₁ k)..(t₂ k), ‖deriv (accelBeta X y (α (φ k))) u‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let M_w : ℝ := ‖w_c‖ + 2
    have hMw_pos : 0 < M_w := by dsimp [M_w]; positivity
    let ρ : ℝ := ε / (2 * M_w)
    have hρ_pos : 0 < ρ := div_pos hε (by positivity)
    obtain ⟨r_kl, hr_kl_pos, hkl_small⟩ :=
      analytic_local_kl_length_small (analyticOnNhd_dlnLoss X y) w_c ρ hρ_pos
    filter_upwards [hlim.eventually_alpha_mem_Ioo_one,
      hflow_close (min r_kl 1) (lt_min hr_kl_pos zero_lt_one)]
      with k hk_α hk_close
    rw [dist_zero_right]
    have hL_pos : 0 < L_k k := Real.log_pos (one_lt_one_div hk_α.1 hk_α.2)
    have ht_le : t₁ k ≤ t₂ k :=
      (strictMonoOn_slowTime X y hk_α).monotoneOn hτ₁ (hτ₁.trans hle) hle
    have hs_le : s₁ k ≤ s₂ k := mul_le_mul_of_nonneg_left ht_le hL_pos.le
    have hchg : ∫ u in (t₁ k)..(t₂ k), ‖deriv (accelBeta X y (α (φ k))) u‖ =
        ∫ s in (s₁ k)..(s₂ k), ‖deriv (dlnBeta X y (α (φ k))) s‖ := by
      rcases eq_or_lt_of_le ht_le with heq_t | hlt_t
      · dsimp [s₁, s₂]; rw [heq_t]; simp
      · have h_ae : Set.EqOn (fun u ↦ ‖deriv (accelBeta X y (α (φ k))) u‖)
            (fun u ↦ L_k k * ‖deriv (dlnBeta X y (α (φ k))) (L_k k * u)‖)
            (Set.Ioc (t₁ k) (t₂ k)) := fun u hu ↦ by
          dsimp only
          have hu_pos : 0 < u := lt_of_le_of_lt (slowTime_nonneg X y _ τ₁) hu.1
          rw [(hasDerivAt_accelBeta X y hk_α hu_pos).deriv,
            (hasDerivAt_dlnBeta X y (α (φ k)) (mul_pos hL_pos hu_pos)).deriv]
          change ‖(-2 * L_k k) •
              hadamard (WithLp.toLp 2 fun i ↦ √(accelBeta X y (α (φ k)) u i ^ 2 + α (φ k) ^ 4))
                (quadGrad X y (accelBeta X y (α (φ k)) u))‖ =
            L_k k * ‖(-2 : ℝ) •
              hadamard
                (WithLp.toLp 2 fun i ↦ √(dlnBeta X y (α (φ k)) (L_k k * u) i ^ 2 + α (φ k) ^ 4))
                (quadGrad X y (dlnBeta X y (α (φ k)) (L_k k * u)))‖
          rw [← accelBeta_def, norm_smul, norm_smul,
            Real.norm_of_nonpos (by linarith), Real.norm_of_nonpos (by norm_num)]
          ring
        rw [intervalIntegral.integral_congr_ae
          (ae_of_all _ fun u hu ↦ h_ae (by rwa [Set.uIoc_of_le ht_le] at hu)),
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_mul_left
            (fun s ↦ ‖deriv (dlnBeta X y (α (φ k))) s‖) hL_pos.ne']
        simp [s₁, s₂, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hL_pos.ne']
    have hint_nn : 0 ≤ ∫ u in (t₁ k)..(t₂ k), ‖deriv (accelBeta X y (α (φ k))) u‖ :=
      intervalIntegral.integral_nonneg ht_le fun _ _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hint_nn, hchg]
    rcases eq_or_lt_of_le hs_le with heq_s | hlt_s
    · rw [heq_s]; simpa using hε
    · let T_s : ℝ := s₂ k - s₁ k
      let w_sh : ℝ → WeightSpace d := fun t ↦ dlnFlow X y (α (φ k)) (s₁ k + t)
      have hs₁_nn : 0 ≤ s₁ k := mul_nonneg hL_pos.le (slowTime_nonneg X y _ τ₁)
      have hw_cont : ContinuousOn w_sh (Set.Icc 0 T_s) :=
        (continuousOn_dlnFlow X y (α (φ k))).comp (continuousOn_const.add continuousOn_id)
          fun t ht ↦ add_nonneg hs₁_nn ht.1
      have hw_ball : ∀ t ∈ Set.Icc 0 T_s, dist (w_sh t) w_c < r_kl := fun t ht ↦ by
        have hmem : s₁ k + t ∈ Set.Icc (s₁ k) (s₂ k) :=
          ⟨by linarith [ht.1], by dsimp [T_s] at ht; linarith [ht.2]⟩
        exact (hk_close (s₁ k + t) hmem).trans_le (min_le_left _ _)
      have hw_deriv : ∀ t ∈ Set.Ioo 0 T_s, HasDerivAt w_sh (-gradient (dlnLoss X y) (w_sh t)) t :=
        fun t ht ↦ by
          have hs_pos : 0 < s₁ k + t := add_pos_of_nonneg_of_pos hs₁_nn ht.1
          have hd := (hasDerivAt_dlnFlow X y (α (φ k)) hs_pos).scomp t
            ((hasDerivAt_id t).const_add (s₁ k))
          refine hd.congr_deriv ?_
          rw [one_smul, gradient_dlnLoss]
      have hkl_bd : ∫ t in (0 : ℝ)..T_s, ‖gradient (dlnLoss X y) (w_sh t)‖ ≤ ρ :=
        hkl_small w_sh T_s (sub_nonneg.2 hs_le) hw_cont hw_ball hw_deriv
      have hshift_eq : ∫ s in (s₁ k)..(s₂ k), ‖gradient (dlnLoss X y) (dlnFlow X y (α (φ k)) s)‖ =
          ∫ t in (0 : ℝ)..T_s, ‖gradient (dlnLoss X y) (w_sh t)‖ := by
        have hcomp := intervalIntegral.integral_comp_add_left
          (fun s ↦ ‖gradient (dlnLoss X y) (dlnFlow X y (α (φ k)) s)‖) (s₁ k) (a := 0) (b := T_s)
        dsimp [w_sh, T_s] at hcomp ⊢
        simpa [add_sub_cancel] using hcomp.symm
      have hg_dln : Continuous (gradient (dlnLoss X y)) :=
        ((analyticOnNhd_dlnLoss X y).contDiff (n := ∞)).continuous_gradient (by simp)
      have hint_grad : IntervalIntegrable
          (fun s ↦ M_w * ‖gradient (dlnLoss X y) (dlnFlow X y (α (φ k)) s)‖)
          volume (s₁ k) (s₂ k) := by
        have hfl_sub : ContinuousOn (dlnFlow X y (α (φ k))) (Set.Icc (s₁ k) (s₂ k)) :=
          (continuousOn_dlnFlow X y (α (φ k))).mono
            (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.2 hs₁_nn))
        exact (continuousOn_const.mul (hg_dln.norm.comp_continuousOn hfl_sub)
          ).intervalIntegrable_of_Icc hs_le
      have hint_db : IntervalIntegrable (fun s ↦ ‖deriv (dlnBeta X y (α (φ k))) s‖)
          volume (s₁ k) (s₂ k) := by
        have hgrad_q : Continuous (quadGrad X y) :=
          (((analyticOnNhd_quadLoss X y).contDiff (n := ∞)).continuous_gradient (by simp)).congr
            fun β ↦ gradient_quadLoss X y β
        have hdb_c : ContinuousOn (dlnBeta X y (α (φ k))) (Set.Icc (s₁ k) (s₂ k)) :=
          (continuousOn_dlnBeta X y (α (φ k))).mono
            (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.2 hs₁_nn))
        have hcoord : ∀ i : Fin d, ContinuousOn
            (fun s ↦ √(dlnBeta X y (α (φ k)) s i ^ 2 + α (φ k) ^ 4) *
              quadGrad X y (dlnBeta X y (α (φ k)) s) i) (Set.Icc (s₁ k) (s₂ k)) := fun i ↦
          ((((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp_continuousOn hdb_c).pow 2).add
            continuousOn_const).sqrt.mul
            (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp hgrad_q).comp_continuousOn hdb_c)
        have hrhs : ContinuousOn
            (fun s ↦ 2 * ‖hadamard
              (WithLp.toLp 2 fun i : Fin d ↦ √(dlnBeta X y (α (φ k)) s i ^ 2 + α (φ k) ^ 4))
              (quadGrad X y (dlnBeta X y (α (φ k)) s))‖) (Set.Icc (s₁ k) (s₂ k)) :=
          continuousOn_const.mul
            (((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp_continuousOn
              (continuousOn_pi.2 hcoord)).norm)
        refine (hrhs.intervalIntegrable_of_Icc hs_le).congr_ae ?_
        rw [Set.uIoc_of_le hs_le, ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
        refine (ae_restrict_mem measurableSet_Ioo).mono fun s hs_oo ↦ ?_
        dsimp only
        rw [(hasDerivAt_dlnBeta X y (α (φ k)) (lt_of_le_of_lt hs₁_nn hs_oo.1)).deriv,
          norm_smul, Real.norm_of_nonpos (by norm_num)]
        ring
      have hmono_int : ∫ s in (s₁ k)..(s₂ k), ‖deriv (dlnBeta X y (α (φ k))) s‖ ≤
          ∫ s in (s₁ k)..(s₂ k), M_w * ‖gradient (dlnLoss X y) (dlnFlow X y (α (φ k)) s)‖ := by
        rw [intervalIntegral.integral_of_le hs_le, intervalIntegral.integral_of_le hs_le,
          ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
        refine setIntegral_mono_on
          (hint_db.1.mono_set Set.Ioo_subset_Ioc_self)
          (hint_grad.1.mono_set Set.Ioo_subset_Ioc_self) measurableSet_Ioo fun s hs_oo ↦ ?_
        have hs_pos : 0 < s := lt_of_le_of_lt hs₁_nn hs_oo.1
        have h1 := norm_deriv_dlnBeta_le_flow X y (α (φ k)) hs_pos
        have hd_eq : ‖deriv (dlnFlow X y (α (φ k)) ) s‖ =
            ‖gradient (dlnLoss X y) (dlnFlow X y (α (φ k)) s)‖ := by
          rw [(hasDerivAt_dlnFlow X y (α (φ k)) hs_pos).deriv, norm_neg, gradient_dlnLoss]
        have hnorm_w : ‖dlnFlow X y (α (φ k)) s‖ ≤ M_w := by
          have hd_wc : dist (dlnFlow X y (α (φ k)) s) w_c < 1 :=
            (hk_close s (Set.Ioo_subset_Icc_self hs_oo)).trans_le (min_le_right _ _)
          have hsub := norm_sub_norm_le (dlnFlow X y (α (φ k)) s) w_c
          rw [← dist_eq_norm] at hsub
          dsimp [M_w]; linarith
        rw [hd_eq] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hnorm_w (norm_nonneg _))
      rw [intervalIntegral.integral_const_mul, hshift_eq] at hmono_int
      have hmul_ρ : M_w * ρ = ε / 2 := by dsimp [ρ]; field_simp [hMw_pos.ne']
      calc ∫ s in (s₁ k)..(s₂ k), ‖deriv (dlnBeta X y (α (φ k))) s‖
          ≤ M_w * ∫ t in (0 : ℝ)..T_s, ‖gradient (dlnLoss X y) (w_sh t)‖ := hmono_int
        _ ≤ M_w * ρ := mul_le_mul_of_nonneg_left hkl_bd hMw_pos.le
        _ = ε / 2 := hmul_ρ
        _ < ε := half_lt_self hε
  have hlim_lhs : Tendsto
      (fun k ↦ (t₂ k - t₁ k) + ∫ u in (t₁ k)..(t₂ k), ‖deriv (accelBeta X y (α (φ k))) u‖)
      atTop (𝓝 ((tHat τ₂ - tHat τ₁) + 0)) :=
    ((hlim.tendsto_tHat_at τ₂).sub (hlim.tendsto_tHat_at τ₁)).add hint_accel_zero
  have hev_const :
      (fun k ↦ (t₂ k - t₁ k) + ∫ u in (t₁ k)..(t₂ k), ‖deriv (accelBeta X y (α (φ k))) u‖)
        =ᶠ[atTop] fun _ ↦ τ₂ - τ₁ := by
    filter_upwards [hlim.eventually_alpha_mem_Ioo_one] with k hk_α
    obtain ⟨hp1, hp2⟩ := slowTime_sub_add_integral_norm_deriv_slowBeta X y hk_α hτ₁ hle
    dsimp [t₁, t₂]
    rw [← hp2, hp1]
  have heq := tendsto_nhds_unique hlim_lhs (tendsto_const_nhds.congr' hev_const.symm)
  linarith

/-! ### 3. Binary-Entropy Binomial Sum Bound -/

private lemma binEntropy_le_neg_two_mul_log {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    Real.binEntropy ε ≤ -2 * ε * Real.log ε := by
  let g : ℝ → ℝ := fun x ↦ Real.negMulLog x - Real.negMulLog (1 - x)
  have hg_cont : ContinuousOn g (Set.Icc 0 (1 / 2)) :=
    (Real.continuous_negMulLog.sub
      (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))).continuousOn
  have hg_hd : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivAt g (-Real.log x - Real.log (1 - x) - 2) x := fun x hx ↦ by
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    have hd1 := Real.hasDerivAt_negMulLog hx0
    have hd2 := (Real.hasDerivAt_negMulLog hx1).comp x ((hasDerivAt_id x).const_sub 1)
    refine (hd1.sub hd2).congr_deriv ?_
    ring
  have hderiv_eq : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2),
      deriv g x = -Real.log x - Real.log (1 - x) - 2 :=
    fun x hx ↦ (hg_hd x hx).deriv
  have hg'_diff : DifferentiableOn ℝ g (interior (Set.Icc (0 : ℝ) (1 / 2))) := by
    rw [interior_Icc]
    exact fun x hx ↦ (hg_hd x hx).differentiableAt.differentiableWithinAt
  have hg''_hd : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivAt (deriv g) (-x⁻¹ + (1 - x)⁻¹) x := fun x hx ↦ by
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    have hlog_hd : HasDerivAt (fun u ↦ -Real.log u - Real.log (1 - u) - 2)
        (-x⁻¹ + (1 - x)⁻¹) x := by
      have h1 := (Real.hasDerivAt_log hx0).neg
      have h2 := (Real.hasDerivAt_log hx1).comp x ((hasDerivAt_id x).const_sub 1)
      have hsub := (h1.sub h2).sub_const 2
      refine hsub.congr_deriv ?_
      ring
    refine hlog_hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu
    exact hderiv_eq u hu
  have hg''_diff : DifferentiableOn ℝ (deriv g) (interior (Set.Icc (0 : ℝ) (1 / 2))) := by
    rw [interior_Icc]
    exact fun x hx ↦ (hg''_hd x hx).differentiableAt.differentiableWithinAt
  have hg''_np : ∀ x ∈ interior (Set.Icc (0 : ℝ) (1 / 2)), deriv^[2] g x ≤ 0 := by
    rw [interior_Icc]
    intro x hx
    change deriv (deriv g) x ≤ 0
    rw [(hg''_hd x hx).deriv]
    have hinv_le : (1 - x)⁻¹ ≤ x⁻¹ := inv_anti₀ hx.1 (by linarith [hx.2])
    linarith
  have hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) g :=
    concaveOn_of_deriv2_nonpos (convex_Icc 0 (1 / 2)) hg_cont hg'_diff hg''_diff hg''_np
  have hg0 : g 0 = 0 := by simp [g]
  have hg_half : g (1 / 2) = 0 := by
    dsimp [g]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_self]
  have ha_nn : 0 ≤ 1 - 2 * ε := by linarith
  have hb_nn : 0 ≤ 2 * ε := by linarith
  have hcomb := hconc.2 (Set.left_mem_Icc.2 (by norm_num)) (Set.right_mem_Icc.2 (by norm_num))
    ha_nn hb_nn (by ring)
  simp only [hg0, hg_half, smul_eq_mul, mul_zero, zero_add, add_zero,
    show 2 * ε * (1 / 2 : ℝ) = ε by ring] at hcomb
  have hbin := Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub ε
  have hnml : Real.negMulLog ε = -ε * Real.log ε := congrFun Real.negMulLog_def ε
  dsimp [g] at hcomb
  linarith

/-- Binary-entropy binomial upper bound: for `0 < n` and `2 * n ≤ d`, with `ε = (n : ℝ) / d`,
`∑_{k=0}^n d.choose k ≤ 2 ^ ((Real.binEntropy ε / Real.log 2) * d)` and
`2 ^ ((Real.binEntropy ε / Real.log 2) * d) ≤ (d / n) ^ (2 * n)`. -/
theorem sum_choose_le_rpow_binEntropy {n d : ℕ} (hn : 0 < n) (h2n : 2 * n ≤ d) :
    let ε : ℝ := (n : ℝ) / d
    ∑ k ∈ Finset.range (n + 1), (d.choose k : ℝ) ≤
      (2 : ℝ) ^ (Real.binEntropy ε / Real.log 2 * d) ∧
    (2 : ℝ) ^ (Real.binEntropy ε / Real.log 2 * d) ≤ ((d : ℝ) / n) ^ (2 * n) := by
  intro ε
  have hd_pos : 0 < d := by omega
  have hnd : n ≤ d := by omega
  have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.2 hd_pos
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hε_pos : 0 < ε := div_pos hn_rpos hd_rpos
  have hε_half : ε ≤ 1 / 2 := by
    dsimp [ε]
    rw [div_le_div_iff₀ hd_rpos zero_lt_two]
    have hcast : (2 : ℝ) * n ≤ d := by exact_mod_cast h2n
    linarith
  have h1ε_pos : 0 < 1 - ε := by linarith
  have hratio_le : ε / (1 - ε) ≤ 1 := (div_le_one h1ε_pos).2 (by linarith)
  have hterm_ge : ∀ k ∈ Finset.range (n + 1),
      ε ^ n * (1 - ε) ^ (d - n) ≤ ε ^ k * (1 - ε) ^ (d - k) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hkd : k ≤ d := hkn.trans hnd
    have hpow_le : (ε / (1 - ε)) ^ n ≤ (ε / (1 - ε)) ^ k :=
      pow_le_pow_of_le_one (by positivity) hratio_le hkn
    have hmul_le := mul_le_mul_of_nonneg_right hpow_le (pow_nonneg h1ε_pos.le d)
    have hsimp : ∀ m ≤ d, (ε / (1 - ε)) ^ m * (1 - ε) ^ d = ε ^ m * (1 - ε) ^ (d - m) := by
      intro m hm
      have hsplit : (1 - ε) ^ d = (1 - ε) ^ m * (1 - ε) ^ (d - m) := by
        rw [← pow_add, Nat.add_sub_cancel' hm]
      rw [hsplit, div_pow, ← mul_assoc,
        div_mul_cancel₀ _ (pow_ne_zero m h1ε_pos.ne')]
    rwa [hsimp n hnd, hsimp k hkd] at hmul_le
  have hprod_pos : 0 < ε ^ n * (1 - ε) ^ (d - n) := mul_pos (pow_pos hε_pos n) (pow_pos h1ε_pos _)
  have hsum_binom : (ε ^ n * (1 - ε) ^ (d - n)) *
      ∑ k ∈ Finset.range (n + 1), (d.choose k : ℝ) ≤ 1 := by
    rw [Finset.mul_sum]
    have hle1 : ∑ k ∈ Finset.range (n + 1), (ε ^ n * (1 - ε) ^ (d - n)) * (d.choose k : ℝ) ≤
        ∑ k ∈ Finset.range (n + 1), ε ^ k * (1 - ε) ^ (d - k) * (d.choose k : ℝ) :=
      Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right (hterm_ge k hk) (Nat.cast_nonneg _)
    have hle2 : ∑ k ∈ Finset.range (n + 1), ε ^ k * (1 - ε) ^ (d - k) * (d.choose k : ℝ) ≤
        ∑ k ∈ Finset.range (d + 1), ε ^ k * (1 - ε) ^ (d - k) * (d.choose k : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hnd))
        fun k _ _ ↦ by positivity
    have hbinom : ∑ k ∈ Finset.range (d + 1), ε ^ k * (1 - ε) ^ (d - k) * (d.choose k : ℝ) = 1 := by
      have h := (add_pow ε (1 - ε) d).symm
      rw [add_sub_cancel, one_pow] at h
      exact h
    exact (hle1.trans hle2).trans_eq hbinom
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hrpow_eq_exp :
      (2 : ℝ) ^ (Real.binEntropy ε / Real.log 2 * d) = Real.exp (d * Real.binEntropy ε) := by
    rw [Real.rpow_def_of_pos zero_lt_two]
    congr 1
    field_simp [hlog2_pos.ne']
  have hexp_eq_inv : Real.exp (d * Real.binEntropy ε) = (ε ^ n * (1 - ε) ^ (d - n))⁻¹ := by
    have hdε : (d : ℝ) * ε = n := mul_div_cancel₀ _ hd_rpos.ne'
    have hd1ε : (d : ℝ) * (1 - ε) = ((d - n : ℕ) : ℝ) := by
      rw [Nat.cast_sub hnd, mul_sub, mul_one, hdε]
    have hbin : (d : ℝ) * Real.binEntropy ε =
        -((n : ℝ) * Real.log ε + ((d - n : ℕ) : ℝ) * Real.log (1 - ε)) := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
        congrFun Real.negMulLog_def ε, congrFun Real.negMulLog_def (1 - ε)]
      calc (d : ℝ) * (-ε * Real.log ε + -(1 - ε) * Real.log (1 - ε))
          = -((d : ℝ) * ε) * Real.log ε - ((d : ℝ) * (1 - ε)) * Real.log (1 - ε) := by ring
        _ = -((n : ℝ) * Real.log ε + ((d - n : ℕ) : ℝ) * Real.log (1 - ε)) := by
            rw [hdε, hd1ε]; ring
    rw [hbin, Real.exp_neg, Real.exp_add, mul_comm (n : ℝ), mul_comm ((d - n : ℕ) : ℝ),
      ← Real.rpow_def_of_pos hε_pos, ← Real.rpow_def_of_pos h1ε_pos,
      Real.rpow_natCast, Real.rpow_natCast]
  have hpart1 : ∑ k ∈ Finset.range (n + 1), (d.choose k : ℝ) ≤
      (2 : ℝ) ^ (Real.binEntropy ε / Real.log 2 * d) := by
    rw [hrpow_eq_exp, hexp_eq_inv]
    have hm := mul_le_mul_of_nonneg_left hsum_binom (inv_nonneg.2 hprod_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hprod_pos.ne', one_mul, mul_one] at hm
  have hpart2 : (2 : ℝ) ^ (Real.binEntropy ε / Real.log 2 * d) ≤ ((d : ℝ) / n) ^ (2 * n) := by
    rw [hrpow_eq_exp]
    have hbin_le := binEntropy_le_neg_two_mul_log hε_pos hε_half
    have hm := mul_le_mul_of_nonneg_left hbin_le hd_rpos.le
    have hdε : (d : ℝ) * (-2 * ε * Real.log ε) = Real.log ((d : ℝ) / n) * (2 * n : ℕ) := by
      have hmul_n : (d : ℝ) * ε = n := mul_div_cancel₀ _ hd_rpos.ne'
      have hlog_inv : -Real.log ε = Real.log ((d : ℝ) / n) := by
        dsimp [ε]
        rw [Real.log_div hn_rpos.ne' hd_rpos.ne', Real.log_div hd_rpos.ne' hn_rpos.ne']
        ring
      push_cast
      calc (d : ℝ) * (-2 * ε * Real.log ε)
          = 2 * ((d : ℝ) * ε) * (-Real.log ε) := by ring
        _ = Real.log ((d : ℝ) / n) * (2 * (n : ℝ)) := by rw [hmul_n, hlog_inv]; ring
    rw [hdε] at hm
    calc Real.exp ((d : ℝ) * Real.binEntropy ε)
        ≤ Real.exp (Real.log ((d : ℝ) / n) * (2 * n : ℕ)) := Real.exp_le_exp.2 hm
      _ = ((d : ℝ) / n) ^ ((2 * n : ℕ) : ℝ) :=
          (Real.rpow_def_of_pos (div_pos hd_rpos hn_rpos) _).symm
      _ = ((d : ℝ) / n) ^ (2 * n) := Real.rpow_natCast _ (2 * n)
  exact ⟨hpart1, hpart2⟩

end Papers.arxiv_2304_00488
