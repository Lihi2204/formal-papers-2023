module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola Spasić, "A note on forcing triples
   with no forcing pairs", arXiv:2312.05969 (v1), https://arxiv.org/abs/2312.05969. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_05969/README.md.
-/

public import Papers.arxiv_2312_05969.NonForcingPairs
public import Papers.arxiv_2312_05969.Parameters

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Vertex Weight Criterion, Appendix B Inequalities, and Non-Forcing of Pairs

This module formalizes the two-vertex weight calculations (`wOneZeroOne`, `wXOneX`), the
non-forcing ratio criterion Proposition 5.4 (`prop_condition`, `prop_condition_iso`), the Appendix B
ratio chains (`ratioG1_triple*_chain`, `ratioG2_triple*_chain`), the indexed forcing triples
(`tripleOneSet`, `tripleTwoSet`, `tripleThreeSet`, `tripleSet`, `tripleIsoSet`), and the pair
non-forcing theorem Theorem 5.1 (`theorem_non_forcing`, `theorem_non_forcing_iso`) from Nikola
Spasić, "A note on forcing triples with no forcing pairs" (`arXiv:2312.05969v1`), under standard
Lean axioms.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.05969v1`):
- Section 5: two-vertex weights `(1, 0, 1)` and `(x, 1, x)`,
  Proposition 5.4 (`\ref{prop:condition}`), and Theorem 5.1 (`\ref{theorem:non-forcing}`).
- Appendix B: verification of `g_1` and `g_2` inequalities across
  `\mathcal{H}_1(T)`, `\mathcal{H}_2(T)`, and `\mathcal{H}_3(T)`.

## Formalization Notes

None in the sections formalized by this module.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology unitInterval

namespace Papers.arxiv_2312_05969

/-! ### 1. Two-Vertex Weight Calculations and Proposition 5.4 (`prop:condition`) -/

section TwoVertexWeights

/-- The two-vertex symmetric weight matrix `(1, 0, 1)` on `Fin 2`. -/
def wOneZeroOne : SymmWeightMatrix 2 where
  toFun i j := if i = j then 1 else 0
  symm i j := by simp [eq_comm]

/-- Evaluation of `wOneZeroOne.toFun`. -/
@[simp]
theorem wOneZeroOne_toFun_apply (i j : Fin 2) :
    wOneZeroOne.toFun i j = if i = j then 1 else 0 := by rfl

/-- For any connected finite graph `F`, `t_{(1,0,1)}(F) = 2 / 2 ^ |V(F)|`. -/
theorem homDensity_wOneZeroOne {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (hconn : F.Connected) :
    TauCeti.DenseGraphLimits.homDensity F (symmWeightGraphon (by decide) wOneZeroOne) =
      2 / (2 : ℝ) ^ Fintype.card V := by
  classical
  rw [homDensity_symmWeightGraphon_eq, weightedHomDensity_def]
  have hterm : ∀ φ : V → Fin 2,
      (∏ e ∈ F.edgeFinset,
        Sym2.lift ⟨fun u v ↦ (wOneZeroOne.toFun (φ u) (φ v) : ℝ),
          fun u v ↦ congrArg Subtype.val (wOneZeroOne.symm (φ u) (φ v))⟩ e) =
        if φ = (fun _ ↦ 0) ∨ φ = (fun _ ↦ 1) then (1 : ℝ) else 0 := by
    intro φ
    split_ifs with hconst
    · refine Finset.prod_eq_one fun e _ ↦ ?_
      induction e using Sym2.ind with
      | _ u v => rcases hconst with rfl | rfl <;> simp
    · obtain ⟨v₀⟩ := hconn.nonempty
      have hex_adj : ∃ u v : V, F.Adj u v ∧ φ u ≠ φ v := by
        by_contra! hall
        have hconst_v0 : ∀ w : V, φ w = φ v₀ := by
          intro w
          obtain ⟨walk⟩ := hconn v₀ w
          symm
          induction walk with
          | nil => rfl
          | cons hadj _ ih => exact (hall _ _ hadj).trans ih
        rcases (by decide : ∀ y : Fin 2, y = 0 ∨ y = 1) (φ v₀) with h0 | h1
        · exact hconst (Or.inl (funext fun w ↦ (hconst_v0 w).trans h0))
        · exact hconst (Or.inr (funext fun w ↦ (hconst_v0 w).trans h1))
      obtain ⟨u, v, huv, hne⟩ := hex_adj
      refine Finset.prod_eq_zero (SimpleGraph.mem_edgeFinset.mpr (F.mem_edgeSet.mpr huv)) ?_
      simp [hne]
  have hfilt : (Finset.univ.filter fun φ : V → Fin 2 ↦ φ = (fun _ ↦ 0) ∨ φ = (fun _ ↦ 1)) =
      {fun _ ↦ (0 : Fin 2), fun _ ↦ (1 : Fin 2)} := by
    ext φ; simp
  have hne01 : (fun _ : V ↦ (0 : Fin 2)) ≠ (fun _ : V ↦ (1 : Fin 2)) := by
    obtain ⟨v₀⟩ := hconn.nonempty
    intro h
    exact absurd (congrFun h v₀) (by decide)
  rw [Finset.sum_congr rfl fun φ _ ↦ hterm φ, Finset.sum_ite, Finset.sum_const,
    Finset.sum_const_zero, add_zero, hfilt, Finset.card_pair hne01, nsmul_eq_mul, mul_one]
  ring

/-- For any connected finite graph `F` with positive edge count,
`f_{(1,0,1)}(F) = (1 / 2) ^ ((|V(F)| - 1) / |E(F)|)`. -/
theorem weightedRootDensity_wOneZeroOne {V : Type*} [Fintype V] (F : SimpleGraph V)
    (hconn : F.Connected) (_hm : 0 < F.edgeSet.ncard) :
    weightedRootDensity (by decide) wOneZeroOne F =
      (1 / 2 : ℝ) ^ (((Fintype.card V - 1 : ℕ) : ℝ) / F.edgeSet.ncard) := by
  let : DecidableRel F.Adj := Classical.decRel F.Adj
  rw [weightedRootDensity_def (by decide) wOneZeroOne F, homDensity_wOneZeroOne F hconn]
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
  obtain ⟨k, hk⟩ : ∃ k : ℕ, Fintype.card V = k + 1 := ⟨Fintype.card V - 1, by omega⟩
  have hbase : 2 / (2 : ℝ) ^ Fintype.card V = (1 / 2 : ℝ) ^ (Fintype.card V - 1 : ℕ) := by
    rw [hk, Nat.add_sub_cancel, pow_succ, div_pow, one_pow]
    field_simp
  rw [hbase, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← div_eq_mul_inv]

/-- The two-vertex symmetric weight matrix `(x, 1, x)` on `Fin 2`. -/
def wXOneX (x : unitInterval) : SymmWeightMatrix 2 where
  toFun i j := if i = j then x else 1
  symm i j := by simp [eq_comm]

/-- Evaluation of `(wXOneX x).toFun`. -/
@[simp]
theorem wXOneX_toFun_apply (x : unitInterval) (i j : Fin 2) :
    (wXOneX x).toFun i j = if i = j then x else 1 := by rfl

/-- Exact max-cut bounds on `weightedRootDensity` for `wXOneX x` (`0 < x ≤ 1`):
`(1 / 2 ^ n) ^ (1 / m) * x ^ ((m - b) / m) ≤ f_{(x, 1, x)}(F) ≤ x ^ ((m - b) / m)`. -/
theorem weightedRootDensity_wXOneX_bounds (x : unitInterval) (hx : 0 < (x : ℝ))
    {V : Type*} [Fintype V] [DecidableEq V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (_hm : 0 < F.edgeSet.ncard) :
    ((1 / (2 : ℝ) ^ Fintype.card V) ^ ((edgeCount F : ℝ)⁻¹)) *
        (x : ℝ) ^ (((edgeCount F - F.maxCutSize : ℕ) : ℝ) / edgeCount F) ≤
      weightedRootDensity (by decide) (wXOneX x) F ∧
    weightedRootDensity (by decide) (wXOneX x) F ≤
      (x : ℝ) ^ (((edgeCount F - F.maxCutSize : ℕ) : ℝ) / edgeCount F) := by
  let XOf (φ : V → Fin 2) : Finset V := Finset.univ.filter fun v ↦ φ v = 1
  let edgeW (φ : V → Fin 2) : Sym2 V → ℝ :=
    Sym2.lift ⟨fun u v ↦ ((wXOneX x).toFun (φ u) (φ v) : ℝ),
      fun u v ↦ congrArg Subtype.val ((wXOneX x).symm (φ u) (φ v))⟩
  have hprod_eq : ∀ φ : V → Fin 2,
      (∏ e ∈ F.edgeFinset, edgeW φ e) =
        (x : ℝ) ^ (edgeCount F - F.cutEdgeCount (XOf φ) (XOf φ)ᶜ) := by
    intro φ
    classical
    let B := (F.between (XOf φ : Set V) (((XOf φ)ᶜ : Finset V) : Set V)).edgeFinset
    have hBsub : B ⊆ F.edgeFinset := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact SimpleGraph.edgeSet_mono SimpleGraph.between_le he
    rw [← Finset.prod_sdiff hBsub]
    have hmem_XOf : ∀ u v : V,
        ((u ∈ (XOf φ : Set V) ∧ v ∈ (((XOf φ)ᶜ : Finset V) : Set V)) ∨
          (u ∈ (((XOf φ)ᶜ : Finset V) : Set V) ∧ v ∈ (XOf φ : Set V))) ↔ φ u ≠ φ v := by
      intro u v
      simp only [Finset.mem_coe, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
        true_and, XOf]
      rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) (φ u) with hu | hu <;>
        rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) (φ v) with hv | hv <;>
        simp [hu, hv]
    have hB_one : ∏ e ∈ B, edgeW φ e = 1 := by
      refine Finset.prod_eq_one fun e he ↦ ?_
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : (F.between (XOf φ : Set V) (((XOf φ)ᶜ : Finset V) : Set V)).Adj u v :=
          (F.between _ _).mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
        have hne : φ u ≠ φ v := (hmem_XOf u v).mp (SimpleGraph.between_adj.mp hadj).2
        simp [edgeW, hne]
    have hsdiff_pow : ∏ e ∈ F.edgeFinset \ B, edgeW φ e = (x : ℝ) ^ (F.edgeFinset \ B).card := by
      have hconst : ∀ e ∈ F.edgeFinset \ B, edgeW φ e = (x : ℝ) := by
        intro e he
        induction e using Sym2.ind with
        | _ u v =>
          rw [Finset.mem_sdiff] at he
          have hadj : F.Adj u v := F.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he.1)
          have hnot : ¬ (F.between (XOf φ : Set V) (((XOf φ)ᶜ : Finset V) : Set V)).Adj u v :=
            fun h ↦ he.2 (SimpleGraph.mem_edgeFinset.mpr ((F.between _ _).mem_edgeSet.mpr h))
          have heq : φ u = φ v := by
            by_contra hne
            exact hnot (SimpleGraph.between_adj.mpr ⟨hadj, (hmem_XOf u v).mpr hne⟩)
          simp [edgeW, heq]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const]
    have hcard : (F.edgeFinset \ B).card =
        edgeCount F - F.cutEdgeCount (XOf φ) (XOf φ)ᶜ := by
      have hadd := Finset.card_sdiff_add_card_eq_card hBsub
      rw [edgeCount_eq_card_edgeFinset,
        F.cutEdgeCount_eq_card_edgeFinset_between disjoint_compl_right]
      have hb_eq : B.card =
          (F.between (XOf φ : Set V) (((XOf φ)ᶜ : Finset V) : Set V)).edgeFinset.card := by
        congr 1
      omega
    rw [hB_one, mul_one, hsdiff_pow, hcard]
  have hhom_upper : weightedHomDensity (wXOneX x) F ≤
      (x : ℝ) ^ (edgeCount F - F.maxCutSize) := by
    rw [weightedHomDensity_def]
    have hle : ∀ φ : V → Fin 2,
        (x : ℝ) ^ (edgeCount F - F.cutEdgeCount (XOf φ) (XOf φ)ᶜ) ≤
          (x : ℝ) ^ (edgeCount F - F.maxCutSize) := by
      intro φ
      have hcut : F.cutEdgeCount (XOf φ) (XOf φ)ᶜ ≤ F.maxCutSize :=
        F.cutEdgeCount_compl_le_maxCutSize (XOf φ)
      exact pow_le_pow_of_le_one x.2.1 x.2.2 (by omega)
    have hsum : (∑ φ : V → Fin 2, ∏ e ∈ F.edgeFinset, edgeW φ e) ≤
        (2 : ℝ) ^ Fintype.card V * (x : ℝ) ^ (edgeCount F - F.maxCutSize) := by
      calc ∑ φ : V → Fin 2, ∏ e ∈ F.edgeFinset, edgeW φ e
          ≤ ∑ _φ : V → Fin 2, (x : ℝ) ^ (edgeCount F - F.maxCutSize) :=
            Finset.sum_le_sum fun φ _ ↦ by rw [hprod_eq φ]; exact hle φ
        _ = (2 : ℝ) ^ Fintype.card V * (x : ℝ) ^ (edgeCount F - F.maxCutSize) := by
            simp [Finset.sum_const, Fintype.card_fin]
    calc (1 / (2 : ℝ) ^ Fintype.card V) * ∑ φ : V → Fin 2, ∏ e ∈ F.edgeFinset, edgeW φ e
        ≤ (1 / (2 : ℝ) ^ Fintype.card V) *
            ((2 : ℝ) ^ Fintype.card V * (x : ℝ) ^ (edgeCount F - F.maxCutSize)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (x : ℝ) ^ (edgeCount F - F.maxCutSize) := by field_simp
  have hhom_lower : (1 / (2 : ℝ) ^ Fintype.card V) * (x : ℝ) ^ (edgeCount F - F.maxCutSize) ≤
      weightedHomDensity (wXOneX x) F := by
    obtain ⟨X₀, Y₀, hXY₀⟩ := F.exists_isMaxCut
    have hcut0 : F.cutEdgeCount X₀ (X₀ᶜ) = F.maxCutSize := by
      rw [hXY₀.1.compl_eq]
      exact ((F.isMaxCut_iff_cutEdgeCount_eq_maxCutSize).mp hXY₀).2
    let φ₀ : V → Fin 2 := fun v ↦ if v ∈ X₀ then 1 else 0
    have hXφ₀ : XOf φ₀ = X₀ := by
      ext v
      simp only [XOf, Finset.mem_filter, Finset.mem_univ, true_and, φ₀]
      split_ifs with hv <;> simp [hv]
    rw [weightedHomDensity_def]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hterm0 : (x : ℝ) ^ (edgeCount F - F.maxCutSize) = ∏ e ∈ F.edgeFinset, edgeW φ₀ e := by
      rw [hprod_eq φ₀, hXφ₀, hcut0]
    change (x : ℝ) ^ (edgeCount F - F.maxCutSize) ≤ ∑ φ : V → Fin 2, ∏ e ∈ F.edgeFinset, edgeW φ e
    rw [hterm0]
    exact Finset.single_le_sum (f := fun φ : V → Fin 2 ↦ ∏ e ∈ F.edgeFinset, edgeW φ e)
      (fun φ _ ↦ by rw [hprod_eq φ]; positivity) (Finset.mem_univ φ₀)
  have hm_eq : F.edgeSet.ncard = edgeCount F := (edgeCount_def F).symm
  have hexp_nn : (0 : ℝ) ≤ (edgeCount F : ℝ)⁻¹ := by positivity
  have hrpow_x : ((x : ℝ) ^ (edgeCount F - F.maxCutSize)) ^ ((edgeCount F : ℝ)⁻¹) =
      (x : ℝ) ^ (((edgeCount F - F.maxCutSize : ℕ) : ℝ) / edgeCount F) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, div_eq_mul_inv]
  rw [weightedRootDensity_eq_weightedHomDensity_rpow (by decide) (wXOneX x) F, hm_eq]
  constructor
  · calc ((1 / (2 : ℝ) ^ Fintype.card V) ^ ((edgeCount F : ℝ)⁻¹)) *
          (x : ℝ) ^ (((edgeCount F - F.maxCutSize : ℕ) : ℝ) / edgeCount F)
        = ((1 / (2 : ℝ) ^ Fintype.card V) * (x : ℝ) ^ (edgeCount F - F.maxCutSize)) ^
            ((edgeCount F : ℝ)⁻¹) := by
          rw [← hrpow_x, Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ (weightedHomDensity (wXOneX x) F) ^ ((edgeCount F : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) hhom_lower hexp_nn
  · calc (weightedHomDensity (wXOneX x) F) ^ ((edgeCount F : ℝ)⁻¹)
        ≤ ((x : ℝ) ^ (edgeCount F - F.maxCutSize)) ^ ((edgeCount F : ℝ)⁻¹) := by
          refine Real.rpow_le_rpow ?_ hhom_upper hexp_nn
          have : 0 ≤ (1 / (2 : ℝ) ^ Fintype.card V) * (x : ℝ) ^ (edgeCount F - F.maxCutSize) := by
            positivity
          exact this.trans hhom_lower
      _ = (x : ℝ) ^ (((edgeCount F - F.maxCutSize : ℕ) : ℝ) / edgeCount F) := hrpow_x

/-- **Proposition 5.4 (`prop:condition`)**, part 1: if connected finite graphs `F₁, F₂` satisfy
`(n(F₁) - 1) / m(F₁) > (n(F₂) - 1) / m(F₂)`, then `f_w(F₁) < f_w(F₂)` at `w = (1, 0, 1)`. -/
theorem prop_condition_lt {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (F₁ : SimpleGraph V₁) (F₂ : SimpleGraph V₂)
    (hconn₁ : F₁.Connected) (hconn₂ : F₂.Connected)
    (hm₁ : 0 < edgeCount F₁) (hm₂ : 0 < edgeCount F₂)
    (hgt : ((vertexCount F₂ - 1 : ℕ) : ℝ) / edgeCount F₂ <
      ((vertexCount F₁ - 1 : ℕ) : ℝ) / edgeCount F₁) :
    ∃ w : SymmWeightMatrix 2,
      weightedRootDensity (by decide) w F₁ < weightedRootDensity (by decide) w F₂ := by
  refine ⟨wOneZeroOne, ?_⟩
  have hm₁' : 0 < F₁.edgeSet.ncard := by rwa [← edgeCount_def]
  have hm₂' : 0 < F₂.edgeSet.ncard := by rwa [← edgeCount_def]
  rw [weightedRootDensity_wOneZeroOne F₁ hconn₁ hm₁',
    weightedRootDensity_wOneZeroOne F₂ hconn₂ hm₂']
  rw [vertexCount_eq_card, vertexCount_eq_card, edgeCount_def, edgeCount_def] at hgt
  exact Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hgt

/-- **Proposition 5.4 (`prop:condition`)**, part 2: if finite graphs `F₁, F₂` with positive edge
counts satisfy `b(F₁) / m(F₁) > b(F₂) / m(F₂)`, then `f_w(F₁) > f_w(F₂)` at `w = (x, 1, x)` for
sufficiently small `x > 0`. -/
theorem prop_condition_gt {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (F₁ : SimpleGraph V₁) (F₂ : SimpleGraph V₂)
    [DecidableRel F₁.Adj] [DecidableRel F₂.Adj]
    (hm₁ : 0 < edgeCount F₁) (hm₂ : 0 < edgeCount F₂)
    (hgt : (F₂.maxCutSize : ℝ) / edgeCount F₂ < (F₁.maxCutSize : ℝ) / edgeCount F₁) :
    ∃ w : SymmWeightMatrix 2,
      weightedRootDensity (by decide) w F₂ < weightedRootDensity (by decide) w F₁ := by
  let e₁ : ℝ := ((edgeCount F₁ - F₁.maxCutSize : ℕ) : ℝ) / edgeCount F₁
  let e₂ : ℝ := ((edgeCount F₂ - F₂.maxCutSize : ℕ) : ℝ) / edgeCount F₂
  have hb₁ : F₁.maxCutSize ≤ edgeCount F₁ := maxCutSize_le_edgeCount F₁
  have hb₂ : F₂.maxCutSize ≤ edgeCount F₂ := maxCutSize_le_edgeCount F₂
  have hm₁_pos : (0 : ℝ) < edgeCount F₁ := Nat.cast_pos.mpr hm₁
  have hm₂_pos : (0 : ℝ) < edgeCount F₂ := Nat.cast_pos.mpr hm₂
  have he₁_eq : e₁ = 1 - (F₁.maxCutSize : ℝ) / edgeCount F₁ := by
    dsimp only [e₁]; rw [Nat.cast_sub hb₁, sub_div, div_self hm₁_pos.ne']
  have he₂_eq : e₂ = 1 - (F₂.maxCutSize : ℝ) / edgeCount F₂ := by
    dsimp only [e₂]; rw [Nat.cast_sub hb₂, sub_div, div_self hm₂_pos.ne']
  have he_lt : e₁ < e₂ := by linarith
  have hdiff_pos : 0 < e₂ - e₁ := sub_pos.mpr he_lt
  let C₁ : ℝ := (1 / (2 : ℝ) ^ Fintype.card V₁) ^ ((edgeCount F₁ : ℝ)⁻¹)
  have hC₁_pos : 0 < C₁ := Real.rpow_pos_of_pos (by positivity) _
  let x₀ : ℝ := min (1 / 2) ((C₁ / 2) ^ ((e₂ - e₁)⁻¹))
  have hx₀_pos : 0 < x₀ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)
  have hx₀_le_half : x₀ ≤ 1 / 2 := min_le_left _ _
  have hx₀_le_pow : x₀ ≤ (C₁ / 2) ^ ((e₂ - e₁)⁻¹) := min_le_right _ _
  let x : unitInterval := ⟨x₀, hx₀_pos.le, hx₀_le_half.trans (by norm_num)⟩
  have hm₁' : 0 < F₁.edgeSet.ncard := by rwa [← edgeCount_def]
  have hm₂' : 0 < F₂.edgeSet.ncard := by rwa [← edgeCount_def]
  have hlow := (weightedRootDensity_wXOneX_bounds x hx₀_pos F₁ hm₁').1
  have hhigh := (weightedRootDensity_wXOneX_bounds x hx₀_pos F₂ hm₂').2
  have hpow_lt : x₀ ^ (e₂ - e₁) < C₁ := by
    calc x₀ ^ (e₂ - e₁)
        ≤ ((C₁ / 2) ^ ((e₂ - e₁)⁻¹)) ^ (e₂ - e₁) :=
          Real.rpow_le_rpow hx₀_pos.le hx₀_le_pow hdiff_pos.le
      _ = C₁ / 2 := by
          rw [← Real.rpow_mul (by linarith), inv_mul_cancel₀ hdiff_pos.ne', Real.rpow_one]
      _ < C₁ := by linarith
  have hx_e₂ : x₀ ^ e₂ < C₁ * x₀ ^ e₁ := by
    have he₂_split : e₂ = e₁ + (e₂ - e₁) := by ring
    calc x₀ ^ e₂ = x₀ ^ (e₁ + (e₂ - e₁)) := by conv_lhs => rw [he₂_split]
      _ = x₀ ^ e₁ * x₀ ^ (e₂ - e₁) := Real.rpow_add hx₀_pos e₁ (e₂ - e₁)
      _ < x₀ ^ e₁ * C₁ := mul_lt_mul_of_pos_left hpow_lt (Real.rpow_pos_of_pos hx₀_pos e₁)
      _ = C₁ * x₀ ^ e₁ := by ring
  refine ⟨wXOneX x, ?_⟩
  exact hhigh.trans_lt (hx_e₂.trans_le hlow)

/-- **Proposition 5.4 (`prop:condition`)**, part 3: if connected finite graphs `F₁, F₂` satisfy
`(n(F₁) - 1) / m(F₁) > (n(F₂) - 1) / m(F₂)` and `b(F₁) / m(F₁) > b(F₂) / m(F₂)`, then `{F₁, F₂}`
is not forcing. -/
theorem prop_condition {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (F₁ : SimpleGraph V₁) (F₂ : SimpleGraph V₂)
    [DecidableRel F₁.Adj] [DecidableRel F₂.Adj]
    (hconn₁ : F₁.Connected) (hconn₂ : F₂.Connected)
    (hm₁ : 0 < edgeCount F₁) (hm₂ : 0 < edgeCount F₂)
    (hg₁ : ((vertexCount F₂ - 1 : ℕ) : ℝ) / edgeCount F₂ <
      ((vertexCount F₁ - 1 : ℕ) : ℝ) / edgeCount F₁)
    (hg₂ : (F₂.maxCutSize : ℝ) / edgeCount F₂ < (F₁.maxCutSize : ℝ) / edgeCount F₁)
    {S₁ S₂ : SkeletalGraph} (e₁ : S₁.2 ≃g F₁) (e₂ : S₂.2 ≃g F₂) :
    ¬ IsForcingSet {S₁, S₂} := by
  obtain ⟨w₁, hlt⟩ := prop_condition_lt F₁ F₂ hconn₁ hconn₂ hm₁ hm₂ hg₁
  obtain ⟨w₂, hgt⟩ := prop_condition_gt F₁ F₂ hm₁ hm₂ hg₂
  exact prop_path (by decide) w₁ w₂ hlt hgt e₁ e₂

/-- Isomorphism-class version of `prop_condition`. -/
theorem prop_condition_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (F₁ : SimpleGraph V₁) (F₂ : SimpleGraph V₂)
    [DecidableRel F₁.Adj] [DecidableRel F₂.Adj]
    (hconn₁ : F₁.Connected) (hconn₂ : F₂.Connected)
    (hm₁ : 0 < edgeCount F₁) (hm₂ : 0 < edgeCount F₂)
    (hg₁ : ((vertexCount F₂ - 1 : ℕ) : ℝ) / edgeCount F₂ <
      ((vertexCount F₁ - 1 : ℕ) : ℝ) / edgeCount F₁)
    (hg₂ : (F₂.maxCutSize : ℝ) / edgeCount F₂ < (F₁.maxCutSize : ℝ) / edgeCount F₁) :
    ¬ IsForcingIsoSet {SimpleGraph.toFinGraphIso F₁, SimpleGraph.toFinGraphIso F₂} :=
  (not_isForcingIsoSet_pair_iff F₁ F₂).mpr fun ⟨e₁⟩ ⟨e₂⟩ ↦
    prop_condition F₁ F₂ hconn₁ hconn₂ hm₁ hm₂ hg₁ hg₂ e₁ e₂

end TwoVertexWeights

/-! ### 2. Appendix B Inequalities and Theorem 5.1 (`theorem:non-forcing`) -/

section VerificationAndMain

/-- First parameter ratio $g_1(F) = (n(F) - 1) / m(F)$. -/
def ratioG1 {V : Type*} (F : SimpleGraph V) : ℝ :=
  ((vertexCount F - 1 : ℕ) : ℝ) / edgeCount F

/-- Definitional expansion of `ratioG1`. -/
theorem ratioG1_def {V : Type*} (F : SimpleGraph V) :
    ratioG1 F = ((vertexCount F - 1 : ℕ) : ℝ) / edgeCount F := by rfl

/-- Second parameter ratio $g_2(F) = b(F) / m(F)$. -/
def ratioG2 {V : Type*} [Fintype V] [DecidableEq V] (F : SimpleGraph V) [DecidableRel F.Adj] :
    ℝ :=
  (F.maxCutSize : ℝ) / edgeCount F

/-- Definitional expansion of `ratioG2`. -/
theorem ratioG2_def {V : Type*} [Fintype V] [DecidableEq V] (F : SimpleGraph V)
    [DecidableRel F.Adj] :
    ratioG2 F = (F.maxCutSize : ℝ) / edgeCount F := by rfl

/-- Appendix B `g₁` chain for $\mathcal{H}_1(T) = \{C_{2N}, T', \mathrm{db}_{0,1}(T')\}$:
`g₁(C_{2N}) > g₁(T') > g₁(db_{0,1}(T'))`. -/
theorem ratioG1_tripleOne_chain {V : Type*} [Fintype V] (T : SimpleGraph V) (v₀ : V)
    (hconn : T.Connected) (hnbip : ¬ T.IsBipartite) :
    ratioG1 (SimpleGraph.cycleGraph (2 * Fintype.card V)) > ratioG1 (graphTPrime T v₀) ∧
      ratioG1 (graphTPrime T v₀) > ratioG1 (graphDb01TPrime T v₀) := by
  classical
  have hN3 : 3 ≤ vertexCount T := three_le_vertexCount_of_connected_not_isBipartite hconn hnbip
  have hNM : vertexCount T ≤ edgeCount T :=
    vertexCount_le_edgeCount_of_connected_not_isBipartite hconn hnbip
  have hNc : 3 ≤ Fintype.card V := by rwa [← vertexCount_eq_card]
  obtain ⟨hnC, hmC, _⟩ := params_cycleGraph_even (a := Fintype.card V) (by omega)
  obtain ⟨hn1, hm1, _⟩ := params_graphTPrime T v₀
  obtain ⟨hn2, hm2, _⟩ := params_graphDb01TPrime T v₀
  rw [ratioG1_def, ratioG1_def, ratioG1_def, hnC, hmC, hn1, hm1, hn2, hm2,
    Nat.add_sub_cancel, ← vertexCount_eq_card T]
  have hsubC : ((2 * vertexCount T - 1 : ℕ) : ℝ) = 2 * (vertexCount T : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hsubC]
  have hN_r : (3 : ℝ) ≤ vertexCount T := by exact_mod_cast hN3
  have hM_r : (vertexCount T : ℝ) ≤ edgeCount T := by exact_mod_cast hNM
  constructor <;> rw [gt_iff_lt, div_lt_div_iff₀ (by positivity) (by positivity)] <;>
    push_cast <;> nlinarith

/-- Appendix B `g₂` chain for $\mathcal{H}_1(T) = \{C_{2N}, T', \mathrm{db}_{0,1}(T')\}$:
`g₂(C_{2N}) > g₂(T') > g₂(db_{0,1}(T'))`. -/
theorem ratioG2_tripleOne_chain {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (v₀ : V) (hconn : T.Connected) (hnbip : ¬ T.IsBipartite) :
    ratioG2 (SimpleGraph.cycleGraph (2 * Fintype.card V)) > ratioG2 (graphTPrime T v₀) ∧
      ratioG2 (graphTPrime T v₀) > ratioG2 (graphDb01TPrime T v₀) := by
  have hN3 : 3 ≤ vertexCount T := three_le_vertexCount_of_connected_not_isBipartite hconn hnbip
  have hBM : T.maxCutSize < edgeCount T := maxCutSize_lt_edgeCount_of_not_isBipartite hnbip
  have hNc : 3 ≤ Fintype.card V := by rwa [← vertexCount_eq_card]
  obtain ⟨_, hmC, hbC⟩ := params_cycleGraph_even (a := Fintype.card V) (by omega)
  obtain ⟨_, hm1, hb1⟩ := params_graphTPrime T v₀
  obtain ⟨_, hm2, hb2⟩ := params_graphDb01TPrime T v₀
  rw [ratioG2_def, ratioG2_def, ratioG2_def, hbC, hmC, hb1, hm1, hb2, hm2, ← vertexCount_eq_card T]
  have hB_r : (T.maxCutSize : ℝ) + 1 ≤ edgeCount T := by exact_mod_cast hBM
  have hN_r : (3 : ℝ) ≤ vertexCount T := by exact_mod_cast hN3
  constructor <;> rw [gt_iff_lt, div_lt_div_iff₀ (by positivity) (by positivity)] <;>
    push_cast <;> nlinarith

private lemma ratioG1_tripleTwo_arith {N M : ℝ} (hN : 3 ≤ N) (hNM : N ≤ M) :
    (1 : ℝ) / 1 > N / (M + 1) ∧ N / (M + 1) > (8 * N - 5) / (8 * M + 4) := by
  constructor <;> rw [gt_iff_lt, div_lt_div_iff₀ (by linarith) (by linarith)] <;> nlinarith

/-- Appendix B `g₁` chain for
$\mathcal{H}_2(T) = \{e, T', \mathrm{db}_{1,2}(\mathrm{db}_0^2(T)'')\}$:
`g₁(e) > g₁(T') > g₁(db_{1,2}(db_0^2(T)''))`. -/
theorem ratioG1_tripleTwo_chain {V : Type*} [Finite V] (T : SimpleGraph V) (v₀ : V)
    (hconn : T.Connected) (hnbip : ¬ T.IsBipartite) :
    ratioG1 (⊤ : SimpleGraph (Fin 2)) > ratioG1 (graphTPrime T v₀) ∧
      ratioG1 (graphTPrime T v₀) > ratioG1 (graphTripleTwoThird T v₀) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hN3 : 3 ≤ vertexCount T := three_le_vertexCount_of_connected_not_isBipartite hconn hnbip
  have hNM : vertexCount T ≤ edgeCount T :=
    vertexCount_le_edgeCount_of_connected_not_isBipartite hconn hnbip
  obtain ⟨hnE, hmE, _⟩ := params_top_fin_two
  obtain ⟨hn1, hm1, _⟩ := params_graphTPrime T v₀
  obtain ⟨hn2, hm2, _⟩ := params_graphTripleTwoThird T v₀
  rw [ratioG1_def, ratioG1_def, ratioG1_def, hnE, hmE, hn1, hm1, hn2, hm2, Nat.add_sub_cancel]
  have h21 : ((2 - 1 : ℕ) : ℝ) = 1 := by norm_num
  have hsub2 : ((8 * vertexCount T - 4 - 1 : ℕ) : ℝ) = 8 * (vertexCount T : ℝ) - 5 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [h21, hsub2]
  push_cast
  exact ratioG1_tripleTwo_arith (by exact_mod_cast hN3) (by exact_mod_cast hNM)

private lemma ratioG2_tripleTwo_arith {B M : ℝ} (hB0 : 0 ≤ B) (hBM : B + 1 ≤ M) :
    (1 : ℝ) / 1 > (B + 1) / (M + 1) ∧ (B + 1) / (M + 1) > (8 * B + 4) / (8 * M + 4) := by
  constructor <;> rw [gt_iff_lt, div_lt_div_iff₀ (by linarith) (by linarith)] <;> nlinarith

/-- Appendix B `g₂` chain for
$\mathcal{H}_2(T) = \{e, T', \mathrm{db}_{1,2}(\mathrm{db}_0^2(T)'')\}$:
`g₂(e) > g₂(T') > g₂(db_{1,2}(db_0^2(T)''))`. -/
theorem ratioG2_tripleTwo_chain {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (v₀ : V) (_ : T.Connected) (hnbip : ¬ T.IsBipartite) :
    ratioG2 (⊤ : SimpleGraph (Fin 2)) > ratioG2 (graphTPrime T v₀) ∧
      ratioG2 (graphTPrime T v₀) > ratioG2 (graphTripleTwoThird T v₀) := by
  have hBM : T.maxCutSize < edgeCount T := maxCutSize_lt_edgeCount_of_not_isBipartite hnbip
  obtain ⟨_, hmE, hbE⟩ := params_top_fin_two
  obtain ⟨_, hm1, hb1⟩ := params_graphTPrime T v₀
  obtain ⟨_, hm2, hb2⟩ := params_graphTripleTwoThird T v₀
  rw [ratioG2_def, ratioG2_def, ratioG2_def, hbE, hmE, hb1, hm1, hb2, hm2]
  push_cast
  exact ratioG2_tripleTwo_arith (Nat.cast_nonneg _) (by exact_mod_cast hBM)

/-- Appendix B `g₁` chain for
$\mathcal{H}_3(T) = \{\mathrm{db}_{1,2}(\mathrm{db}_0(T^{(N)})''), T', T\}$:
`g₁(db_{1,2}(db_0(T^{(N)})'')) > g₁(T') > g₁(T)`. -/
theorem ratioG1_tripleThree_chain {V : Type*} [Fintype V] (T : SimpleGraph V) (v₀ : V)
    (hconn : T.Connected) (hnbip : ¬ T.IsBipartite) :
    ratioG1 (graphTripleThreeThird T v₀) > ratioG1 (graphTPrime T v₀) ∧
      ratioG1 (graphTPrime T v₀) > ratioG1 T := by
  classical
  have hN3 : 3 ≤ vertexCount T := three_le_vertexCount_of_connected_not_isBipartite hconn hnbip
  have hNM : vertexCount T ≤ edgeCount T :=
    vertexCount_le_edgeCount_of_connected_not_isBipartite hconn hnbip
  obtain ⟨hn3, hm3, _⟩ := params_graphTripleThreeThird T v₀
  obtain ⟨hn1, hm1, _⟩ := params_graphTPrime T v₀
  rw [ratioG1_def, ratioG1_def, ratioG1_def, hn3, hm3, hn1, hm1, Nat.add_sub_cancel]
  have hsub3 : ((8 * vertexCount T - 1 : ℕ) : ℝ) = 8 * (vertexCount T : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hsubT : ((vertexCount T - 1 : ℕ) : ℝ) = (vertexCount T : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hsub3, hsubT]
  have hN_r : (3 : ℝ) ≤ vertexCount T := by exact_mod_cast hN3
  have hM_r : (vertexCount T : ℝ) ≤ edgeCount T := by exact_mod_cast hNM
  have hmT_r : (0 : ℝ) < edgeCount T := by linarith
  constructor <;>
    rw [gt_iff_lt, div_lt_div_iff₀ (by push_cast; positivity) (by push_cast; positivity)] <;>
    push_cast <;> nlinarith

/-- Appendix B `g₂` chain for
$\mathcal{H}_3(T) = \{\mathrm{db}_{1,2}(\mathrm{db}_0(T^{(N)})''), T', T\}$:
`g₂(db_{1,2}(db_0(T^{(N)})'')) > g₂(T') > g₂(T)`. -/
theorem ratioG2_tripleThree_chain {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (v₀ : V) (hconn : T.Connected) (hnbip : ¬ T.IsBipartite) :
    ratioG2 (graphTripleThreeThird T v₀) > ratioG2 (graphTPrime T v₀) ∧
      ratioG2 (graphTPrime T v₀) > ratioG2 T := by
  have hN3 : 3 ≤ vertexCount T := three_le_vertexCount_of_connected_not_isBipartite hconn hnbip
  have hNM : vertexCount T ≤ edgeCount T :=
    vertexCount_le_edgeCount_of_connected_not_isBipartite hconn hnbip
  have hBM : T.maxCutSize < edgeCount T := maxCutSize_lt_edgeCount_of_not_isBipartite hnbip
  obtain ⟨_, hm3, hb3⟩ := params_graphTripleThreeThird T v₀
  obtain ⟨_, hm1, hb1⟩ := params_graphTPrime T v₀
  rw [ratioG2_def, ratioG2_def, ratioG2_def, hb3, hm3, hb1, hm1]
  have hB_r : (T.maxCutSize : ℝ) + 1 ≤ edgeCount T := by exact_mod_cast hBM
  have hN_r : (3 : ℝ) ≤ vertexCount T := by exact_mod_cast hN3
  have hM_r : (vertexCount T : ℝ) ≤ edgeCount T := by exact_mod_cast hNM
  have hmT_r : (0 : ℝ) < edgeCount T := by linarith
  constructor <;>
    rw [gt_iff_lt, div_lt_div_iff₀ (by push_cast; positivity) (by push_cast; positivity)] <;>
    push_cast <;> nlinarith

/-- The first forcing triple $\mathcal{H}_1(T) = \{T', \mathrm{db}_{0,1}(T'), C_{2N}\}$ as a
set of `SkeletalGraph` representatives. -/
def tripleOneSet {V : Type*} [Fintype V] (T : SimpleGraph V) (v₀ : V) : Set SkeletalGraph :=
  {toSkeletalGraph (graphTPrime T v₀), toSkeletalGraph (graphDb01TPrime T v₀),
    toSkeletalGraph (SimpleGraph.cycleGraph (2 * Fintype.card V))}

/-- Definitional expansion of `tripleOneSet`. -/
theorem tripleOneSet_def {V : Type*} [Fintype V] (T : SimpleGraph V) (v₀ : V) :
    tripleOneSet T v₀ =
      {toSkeletalGraph (graphTPrime T v₀), toSkeletalGraph (graphDb01TPrime T v₀),
        toSkeletalGraph (SimpleGraph.cycleGraph (2 * Fintype.card V))} := by rfl

/-- The second forcing triple
$\mathcal{H}_2(T) = \{e, T', \mathrm{db}_{1,2}(\mathrm{db}_0^2(T)'')\}$ as a set of
`SkeletalGraph` representatives. -/
def tripleTwoSet {V : Type*} [Fintype V] (T : SimpleGraph V) (v₀ : V) : Set SkeletalGraph :=
  {toSkeletalGraph (⊤ : SimpleGraph (Fin 2)), toSkeletalGraph (graphTPrime T v₀),
    toSkeletalGraph (graphTripleTwoThird T v₀)}

/-- Definitional expansion of `tripleTwoSet`. -/
theorem tripleTwoSet_def {V : Type*} [Fintype V] (T : SimpleGraph V) (v₀ : V) :
    tripleTwoSet T v₀ =
      {toSkeletalGraph (⊤ : SimpleGraph (Fin 2)), toSkeletalGraph (graphTPrime T v₀),
        toSkeletalGraph (graphTripleTwoThird T v₀)} := by rfl

/-- The third forcing triple
$\mathcal{H}_3(T) = \{T, T', \mathrm{db}_{1,2}(\mathrm{db}_0(T^{(N)})'')\}$ as a set of
`SkeletalGraph` representatives. -/
def tripleThreeSet {V : Type*} [Fintype V] (T : SimpleGraph V) (v₀ : V) : Set SkeletalGraph :=
  {toSkeletalGraph T, toSkeletalGraph (graphTPrime T v₀),
    toSkeletalGraph (graphTripleThreeThird T v₀)}

/-- Definitional expansion of `tripleThreeSet`. -/
theorem tripleThreeSet_def {V : Type*} [Fintype V] (T : SimpleGraph V) (v₀ : V) :
    tripleThreeSet T v₀ =
      {toSkeletalGraph T, toSkeletalGraph (graphTPrime T v₀),
        toSkeletalGraph (graphTripleThreeThird T v₀)} := by rfl

/-- Indexed family of forcing triples $\mathcal{H}_i(T)$ (`i : Fin 3`) as sets of
`SkeletalGraph` representatives. -/
def tripleSet (i : Fin 3) {V : Type*} [Fintype V] (T : SimpleGraph V) (v₀ : V) :
    Set SkeletalGraph :=
  match i with
  | 0 => tripleOneSet T v₀
  | 1 => tripleTwoSet T v₀
  | 2 => tripleThreeSet T v₀

/-- Definitional expansion of `tripleSet`. -/
theorem tripleSet_def (i : Fin 3) {V : Type*} [Fintype V] (T : SimpleGraph V) (v₀ : V) :
    tripleSet i T v₀ =
      match i with
      | 0 => tripleOneSet T v₀
      | 1 => tripleTwoSet T v₀
      | 2 => tripleThreeSet T v₀ := by rfl

/-- Indexed family of forcing triples $\mathcal{H}_i(T)$ (`i : Fin 3`) as sets of
`SimpleGraph.FinGraphIso` isomorphism classes. -/
def tripleIsoSet (i : Fin 3) {V : Type*} [Finite V] (T : SimpleGraph V) (v₀ : V) :
    Set SimpleGraph.FinGraphIso :=
  let : Fintype V := Fintype.ofFinite V
  SimpleGraph.FinGraphIso.mk '' tripleSet i T v₀

/-- Definitional expansion of `tripleIsoSet`. -/
theorem tripleIsoSet_def (i : Fin 3) {V : Type*} [Fintype V] (T : SimpleGraph V) (v₀ : V) :
    tripleIsoSet i T v₀ = SimpleGraph.FinGraphIso.mk '' tripleSet i T v₀ := by
  dsimp only [tripleIsoSet]
  congr!

private lemma not_isForcingSet_singleton {V : Type*} [Finite V] {F : SimpleGraph V}
    (hm : 0 < F.edgeSet.ncard) {S : SkeletalGraph} (e : S.2 ≃g F) :
    ¬ IsForcingSet {S} := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let w := wXOneX ⟨1 / 2, by norm_num⟩
  let edgeW (φ : V → Fin 2) : Sym2 V → ℝ :=
    Sym2.lift ⟨fun u v ↦ (w.toFun (φ u) (φ v) : ℝ),
      fun u v ↦ congrArg Subtype.val (w.symm (φ u) (φ v))⟩
  have hnc : ∃ i₁ j₁ i₂ j₂ : Fin 2, (w.toFun i₁ j₁ : ℝ) ≠ (w.toFun i₂ j₂ : ℝ) :=
    ⟨0, 0, 0, 1, by simp [w]⟩
  have hw_pos : ∀ i j : Fin 2, (0 : ℝ) < w.toFun i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [w]
  have hcardE : 0 < F.edgeFinset.card := by
    rwa [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] at hm
  obtain ⟨e₀, _⟩ := Finset.card_pos.mp hcardE
  have : Nonempty V := ⟨e₀.out.1⟩
  have hhom_pos : 0 < weightedHomDensity w F := by
    rw [weightedHomDensity_def]
    refine mul_pos (by positivity) (Finset.sum_pos (fun φ _ ↦ Finset.prod_pos fun e' _ ↦ ?_)
      Finset.univ_nonempty)
    induction e' using Sym2.ind with | _ u v => exact hw_pos (φ u) (φ v)
  have hhom_lt_one : weightedHomDensity w F < 1 := by
    let φ₀ : V → Fin 2 := fun _ ↦ 0
    have hprod0 : (∏ e' ∈ F.edgeFinset, edgeW φ₀ e') < 1 := by
      have hfac0 : (∏ e' ∈ F.edgeFinset, edgeW φ₀ e') = (1 / 2 : ℝ) ^ F.edgeFinset.card := by
        have h1 : ∀ e' ∈ F.edgeFinset, edgeW φ₀ e' = (1 / 2 : ℝ) := by
          intro e' _
          induction e' using Sym2.ind with | _ u v => simp [edgeW, w, φ₀]
        rw [Finset.prod_congr rfl h1, Finset.prod_const]
      rw [hfac0]
      exact pow_lt_one₀ (by norm_num) (by norm_num) hcardE.ne'
    have hle1 : ∀ φ : V → Fin 2, (∏ e' ∈ F.edgeFinset, edgeW φ e') ≤ 1 := by
      intro φ
      refine Finset.prod_le_one₀
        (fun e' _ ↦ by induction e' using Sym2.ind with | _ u v => exact (hw_pos (φ u) (φ v)).le)
        (fun e' _ ↦ by
          induction e' using Sym2.ind with | _ u v => exact (w.toFun (φ u) (φ v)).2.2)
    have hsum_lt : (∑ φ : V → Fin 2, ∏ e' ∈ F.edgeFinset, edgeW φ e') <
        (2 : ℝ) ^ Fintype.card V := by
      have hlt_card := Finset.sum_lt_sum (fun φ _ ↦ hle1 φ) ⟨φ₀, Finset.mem_univ _, hprod0⟩
      simpa [Finset.sum_const, Fintype.card_fin] using hlt_card
    rw [weightedHomDensity_def, one_div, inv_mul_lt_iff₀ (by positivity), mul_one]
    exact hsum_lt
  have hp_Ioo : weightedRootDensity (by decide) w F ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [weightedRootDensity_eq_weightedHomDensity_rpow (by decide) w F]
    have hexp : (0 : ℝ) < (F.edgeSet.ncard : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hm)
    exact ⟨Real.rpow_pos_of_pos hhom_pos _, Real.rpow_lt_one hhom_pos.le hhom_lt_one hexp⟩
  simpa [Set.pair_eq_singleton] using
    prop_non_forcing_of_weight (by decide) w hnc hp_Ioo rfl rfl e e

private lemma not_isForcingSet_of_cond {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {F₁ : SimpleGraph V₁} {F₂ : SimpleGraph V₂}
    [DecidableRel F₁.Adj] [DecidableRel F₂.Adj]
    (hconn₁ : F₁.Connected) (hconn₂ : F₂.Connected)
    (hm₁ : 0 < edgeCount F₁) (hm₂ : 0 < edgeCount F₂)
    (hg₁ : ratioG1 F₁ > ratioG1 F₂) (hg₂ : ratioG2 F₁ > ratioG2 F₂)
    {S₁ S₂ : SkeletalGraph} (e₁ : S₁.2 ≃g F₁) (e₂ : S₂.2 ≃g F₂) :
    ¬ IsForcingSet {S₁, S₂} :=
  prop_condition F₁ F₂ hconn₁ hconn₂ hm₁ hm₂ hg₁ hg₂ e₁ e₂

private lemma not_isForcingSet_pair_diag {U : Type*} [Finite U] {F : SimpleGraph U}
    (hmF : 0 < edgeCount F) {A₁ A₂ : SkeletalGraph} (f₁ : A₁.2 ≃g F) (f₂ : A₂.2 ≃g F) :
    ¬ IsForcingSet {A₁, A₂} := by
  have heq : SimpleGraph.FinGraphIso.mk '' ({A₁, A₂} : Set SkeletalGraph) =
      SimpleGraph.FinGraphIso.mk '' ({A₁} : Set SkeletalGraph) := by
    have hm : SimpleGraph.FinGraphIso.mk A₁ = SimpleGraph.FinGraphIso.mk A₂ := by
      rw [SimpleGraph.mk_eq_mk_finGraphIso_iff]
      exact ⟨f₁.trans f₂.symm⟩
    rw [Set.image_pair, Set.image_singleton, hm, Set.pair_eq_singleton]
  intro hf
  apply not_isForcingSet_singleton (hm := by rwa [← edgeCount_def]) f₁
  rwa [← isForcingIsoSet_image_mk_iff, ← heq, isForcingIsoSet_image_mk_iff]

/-- **Theorem 5.1 (`theorem:non-forcing`)**: for every `i : Fin 3`, every connected non-bipartite
finite graph `T` with distinguished vertex `v₀`, and every pair of graphs `H₁, H₂ ∈ ℋᵢ(T)`, the
pair `{S₁, S₂}` (for any `S₁ ≃g H₁` and `S₂ ≃g H₂`) is not forcing. -/
theorem theorem_non_forcing (i : Fin 3) {V : Type*} [Fintype V] (T : SimpleGraph V) (v₀ : V)
    (hconn : T.Connected) (hnbip : ¬ T.IsBipartite)
    {H₁ H₂ : SkeletalGraph} (h₁ : H₁ ∈ tripleSet i T v₀) (h₂ : H₂ ∈ tripleSet i T v₀)
    {S₁ S₂ : SkeletalGraph} (e₁ : S₁.2 ≃g H₁.2) (e₂ : S₂.2 ≃g H₂.2) :
    ¬ IsForcingSet {S₁, S₂} := by
  classical
  have hN3 : 3 ≤ vertexCount T := three_le_vertexCount_of_connected_not_isBipartite hconn hnbip
  have hNM : vertexCount T ≤ edgeCount T :=
    vertexCount_le_edgeCount_of_connected_not_isBipartite hconn hnbip
  have hmT : 0 < edgeCount T := by omega
  have hmT' : 0 < edgeCount (graphTPrime T v₀) := by
    obtain ⟨_, hm1, _⟩ := params_graphTPrime T v₀; omega
  have hcT' : (graphTPrime T v₀).Connected := connected_graphTPrime hconn v₀
  let iT' := toSkeletalGraphIso (graphTPrime T v₀)
  fin_cases i
  · rw [tripleSet_def, tripleOneSet_def] at h₁ h₂
    have hNc : 3 ≤ Fintype.card V := by rwa [← vertexCount_eq_card]
    have hcC : (SimpleGraph.cycleGraph (2 * Fintype.card V)).Connected :=
      connected_cycleGraph (by omega)
    have hcDb : (graphDb01TPrime T v₀).Connected := connected_graphDb01TPrime hconn v₀
    have hmC : 0 < edgeCount (SimpleGraph.cycleGraph (2 * Fintype.card V)) := by
      obtain ⟨_, hm, _⟩ := params_cycleGraph_even (a := Fintype.card V) (by omega); omega
    have hmDb : 0 < edgeCount (graphDb01TPrime T v₀) := by
      obtain ⟨_, hm, _⟩ := params_graphDb01TPrime T v₀; omega
    obtain ⟨g1a, g1b⟩ := ratioG1_tripleOne_chain T v₀ hconn hnbip
    obtain ⟨g2a, g2b⟩ := ratioG2_tripleOne_chain T v₀ hconn hnbip
    let iDb := toSkeletalGraphIso (graphDb01TPrime T v₀)
    let iC := toSkeletalGraphIso (SimpleGraph.cycleGraph (2 * Fintype.card V))
    rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl
    · exact not_isForcingSet_pair_diag hmT' (e₁.trans iT') (e₂.trans iT')
    · exact not_isForcingSet_of_cond hcT' hcDb hmT' hmDb g1b g2b (e₁.trans iT') (e₂.trans iDb)
    · rw [Set.pair_comm]
      exact not_isForcingSet_of_cond hcC hcT' hmC hmT' g1a g2a (e₂.trans iC) (e₁.trans iT')
    · rw [Set.pair_comm]
      exact not_isForcingSet_of_cond hcT' hcDb hmT' hmDb g1b g2b (e₂.trans iT') (e₁.trans iDb)
    · exact not_isForcingSet_pair_diag hmDb (e₁.trans iDb) (e₂.trans iDb)
    · rw [Set.pair_comm]
      exact not_isForcingSet_of_cond hcC hcDb hmC hmDb (g1b.trans g1a) (g2b.trans g2a)
        (e₂.trans iC) (e₁.trans iDb)
    · exact not_isForcingSet_of_cond hcC hcT' hmC hmT' g1a g2a (e₁.trans iC) (e₂.trans iT')
    · exact not_isForcingSet_of_cond hcC hcDb hmC hmDb (g1b.trans g1a) (g2b.trans g2a)
        (e₁.trans iC) (e₂.trans iDb)
    · exact not_isForcingSet_pair_diag hmC (e₁.trans iC) (e₂.trans iC)
  · rw [tripleSet_def, tripleTwoSet_def] at h₁ h₂
    have hcE : (⊤ : SimpleGraph (Fin 2)).Connected := connected_top_fin_two
    have hc23 : (graphTripleTwoThird T v₀).Connected := connected_graphTripleTwoThird hconn v₀
    have hmE : 0 < edgeCount (⊤ : SimpleGraph (Fin 2)) := by
      obtain ⟨_, hm, _⟩ := params_top_fin_two; omega
    have hm23 : 0 < edgeCount (graphTripleTwoThird T v₀) := by
      obtain ⟨_, hm, _⟩ := params_graphTripleTwoThird T v₀; omega
    obtain ⟨g1a, g1b⟩ := ratioG1_tripleTwo_chain T v₀ hconn hnbip
    obtain ⟨g2a, g2b⟩ := ratioG2_tripleTwo_chain T v₀ hconn hnbip
    let iE := toSkeletalGraphIso (⊤ : SimpleGraph (Fin 2))
    let i23 := toSkeletalGraphIso (graphTripleTwoThird T v₀)
    rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl
    · exact not_isForcingSet_pair_diag hmE (e₁.trans iE) (e₂.trans iE)
    · exact not_isForcingSet_of_cond hcE hcT' hmE hmT' g1a g2a (e₁.trans iE) (e₂.trans iT')
    · exact not_isForcingSet_of_cond hcE hc23 hmE hm23 (g1b.trans g1a) (g2b.trans g2a)
        (e₁.trans iE) (e₂.trans i23)
    · rw [Set.pair_comm]
      exact not_isForcingSet_of_cond hcE hcT' hmE hmT' g1a g2a (e₂.trans iE) (e₁.trans iT')
    · exact not_isForcingSet_pair_diag hmT' (e₁.trans iT') (e₂.trans iT')
    · exact not_isForcingSet_of_cond hcT' hc23 hmT' hm23 g1b g2b (e₁.trans iT') (e₂.trans i23)
    · rw [Set.pair_comm]
      exact not_isForcingSet_of_cond hcE hc23 hmE hm23 (g1b.trans g1a) (g2b.trans g2a)
        (e₂.trans iE) (e₁.trans i23)
    · rw [Set.pair_comm]
      exact not_isForcingSet_of_cond hcT' hc23 hmT' hm23 g1b g2b (e₂.trans iT') (e₁.trans i23)
    · exact not_isForcingSet_pair_diag hm23 (e₁.trans i23) (e₂.trans i23)
  · rw [tripleSet_def, tripleThreeSet_def] at h₁ h₂
    have hc33 : (graphTripleThreeThird T v₀).Connected :=
      connected_graphTripleThreeThird hconn v₀
    have hm33 : 0 < edgeCount (graphTripleThreeThird T v₀) := by
      obtain ⟨_, hm, _⟩ := params_graphTripleThreeThird T v₀; omega
    obtain ⟨g1a, g1b⟩ := ratioG1_tripleThree_chain T v₀ hconn hnbip
    obtain ⟨g2a, g2b⟩ := ratioG2_tripleThree_chain T v₀ hconn hnbip
    let iT := toSkeletalGraphIso T
    let i33 := toSkeletalGraphIso (graphTripleThreeThird T v₀)
    rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl
    · exact not_isForcingSet_pair_diag hmT (e₁.trans iT) (e₂.trans iT)
    · rw [Set.pair_comm]
      exact not_isForcingSet_of_cond hcT' hconn hmT' hmT g1b g2b (e₂.trans iT') (e₁.trans iT)
    · rw [Set.pair_comm]
      exact not_isForcingSet_of_cond hc33 hconn hm33 hmT (g1b.trans g1a) (g2b.trans g2a)
        (e₂.trans i33) (e₁.trans iT)
    · exact not_isForcingSet_of_cond hcT' hconn hmT' hmT g1b g2b (e₁.trans iT') (e₂.trans iT)
    · exact not_isForcingSet_pair_diag hmT' (e₁.trans iT') (e₂.trans iT')
    · rw [Set.pair_comm]
      exact not_isForcingSet_of_cond hc33 hcT' hm33 hmT' g1a g2a (e₂.trans i33) (e₁.trans iT')
    · exact not_isForcingSet_of_cond hc33 hconn hm33 hmT (g1b.trans g1a) (g2b.trans g2a)
        (e₁.trans i33) (e₂.trans iT)
    · exact not_isForcingSet_of_cond hc33 hcT' hm33 hmT' g1a g2a (e₁.trans i33) (e₂.trans iT')
    · exact not_isForcingSet_pair_diag hm33 (e₁.trans i33) (e₂.trans i33)

/-- Isomorphism-class version of **Theorem 5.1 (`theorem:non-forcing`)** for `[Finite V]`. -/
theorem theorem_non_forcing_iso (i : Fin 3) {V : Type*} [Finite V] (T : SimpleGraph V) (v₀ : V)
    (hconn : T.Connected) (hnbip : ¬ T.IsBipartite)
    {X₁ X₂ : SimpleGraph.FinGraphIso}
    (h₁ : X₁ ∈ tripleIsoSet i T v₀) (h₂ : X₂ ∈ tripleIsoSet i T v₀) :
    ¬ IsForcingIsoSet {X₁, X₂} := by
  let : Fintype V := Fintype.ofFinite V
  rw [tripleIsoSet_def] at h₁ h₂
  obtain ⟨H₁, hH₁, rfl⟩ := h₁
  obtain ⟨H₂, hH₂, rfl⟩ := h₂
  rw [← Set.image_pair, isForcingIsoSet_image_mk_iff]
  exact theorem_non_forcing i T v₀ hconn hnbip hH₁ hH₂
    SimpleGraph.Iso.refl SimpleGraph.Iso.refl

/-- The 5-cycle graph $C_5$ is connected. -/
theorem connected_cycleGraph_five : (SimpleGraph.cycleGraph 5).Connected :=
  connected_cycleGraph (by decide)

/-- The 5-cycle graph $C_5$ is not bipartite. -/
theorem not_isBipartite_cycleGraph_five : ¬ (SimpleGraph.cycleGraph 5).IsBipartite := by
  rintro ⟨C⟩
  have h : ∀ a b c d e : Fin 2, a = b ∨ b = c ∨ c = d ∨ d = e ∨ e = a := by decide
  rcases h (C 0) (C 1) (C 2) (C 3) (C 4) with h0 | h0 | h0 | h0 | h0 <;>
    exact C.valid (by decide) h0

/-- Concrete non-vacuity instance of **Theorem 5.1 (`theorem:non-forcing`)** for $T = C_5$. -/
theorem theorem_non_forcing_cycleFive (i : Fin 3) :
    ∀ X₁ ∈ tripleIsoSet i (SimpleGraph.cycleGraph 5) 0,
      ∀ X₂ ∈ tripleIsoSet i (SimpleGraph.cycleGraph 5) 0,
        ¬ IsForcingIsoSet {X₁, X₂} :=
  fun _ h₁ _ h₂ ↦ theorem_non_forcing_iso i (SimpleGraph.cycleGraph 5) 0
    connected_cycleGraph_five not_isBipartite_cycleGraph_five h₁ h₂

end VerificationAndMain

end Papers.arxiv_2312_05969
