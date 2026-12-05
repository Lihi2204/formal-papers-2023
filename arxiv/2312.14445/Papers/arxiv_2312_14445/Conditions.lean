module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Bender, S. E. Ferrando, K. Gajewski, A.
   L. Gonzalez, "Superhedging Supermartingales", arXiv:2312.14445,
   https://arxiv.org/abs/2312.14445. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Martingale.Superhedging.Supermartingale
public import Mathlib.Data.ENat.Lattice

/-!
# Structural Hypotheses `(H.1)`–`(H.5)` and Good Nodes for *Superhedging Supermartingales*

This module defines the shared trajectory-space hypotheses `(H.1)`–`(H.5)` and the notion of good
and bad nodes used across the convergence theorem, continuity-from-below criteria, and examples in
Bender–Ferrando–Gajewski–Gonzalez (*Superhedging Supermartingales*, `arXiv:2312.14445`).

## Main declarations

* `Papers.arxiv_2312_14445.ConditionH1`: hypothesis `(H.1)` for Doob's supermartingale
  convergence theorem.
* `Papers.arxiv_2312_14445.ConditionH2`: hypothesis `(H.2)` for sufficient conditions under
  trajectorial completeness.
* `Papers.arxiv_2312_14445.ConditionH3`: hypothesis `(H.3)` implying `(L)`-a.e. and `(H.1)`.
* `Papers.arxiv_2312_14445.IsGoodNode`, `Papers.arxiv_2312_14445.IsBadNode`: good and bad
  nodes relative to the arbitrage tail set `N(S, j)`.
* `Papers.arxiv_2312_14445.ConditionH4`, `Papers.arxiv_2312_14445.ConditionH5`: general
  hypotheses `(H.4)` and `(H.5)` characterizing `(L_{(S, j)})` via good nodes.

## Source correspondence

Reference: `main.tex` (`arXiv:2312.14445`).

* `\label{doobConvergence}` (hypothesis `(H.1)`): `ConditionH1`.
* `\label{thm:L}` (hypothesis `(H.2)`): `ConditionH2`.
* `\label{cor:L}` (hypothesis `(H.3)`): `ConditionH3`.
* `\label{admissibleNodes}`: `IsGoodNode`, `IsBadNode`.
* `\label{proofOfL}` (hypotheses `(H.4)` and `(H.5)`): `ConditionH4`, `ConditionH5`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_14445

open PaperLib.ProbabilityTheory.Superhedging

/-- Condition `(H.1)`: whenever `(S, j)` is an up-down node where `(L_{(S, j)})` holds and
`(L_{(S, j + 1)})` fails, there exist continuations `S⁰, S¹ ∈ 𝒮_{(S, j)}` bracketing `S_{j + 1}`
at which `(L_{(S⁰, j + 1)})` and `(L_{(S¹, j + 1)})` hold. -/
def ConditionH1 (𝒮 : TrajectorySpace) : Prop :=
  ∀ S ∈ 𝒮, ∀ j : ℕ, IsUpDownNode 𝒮 S j → PropertyL 𝒮 S j → ¬ PropertyL 𝒮 S (j + 1) →
    ∃ S1 ∈ condSpace 𝒮 S j, ∃ S0 ∈ condSpace 𝒮 S j,
      S0 (j + 1) ≤ S (j + 1) ∧ S (j + 1) ≤ S1 (j + 1) ∧
      PropertyL 𝒮 S0 (j + 1) ∧ PropertyL 𝒮 S1 (j + 1)

lemma conditionH1_def (𝒮 : TrajectorySpace) :
    ConditionH1 𝒮 ↔
      ∀ S ∈ 𝒮, ∀ j : ℕ, IsUpDownNode 𝒮 S j → PropertyL 𝒮 S j → ¬ PropertyL 𝒮 S (j + 1) →
        ∃ S1 ∈ condSpace 𝒮 S j, ∃ S0 ∈ condSpace 𝒮 S j,
          S0 (j + 1) ≤ S (j + 1) ∧ S (j + 1) ≤ S1 (j + 1) ∧
          PropertyL 𝒮 S0 (j + 1) ∧ PropertyL 𝒮 S1 (j + 1) :=
  Iff.rfl

/-- Condition `(H.1)` holds automatically whenever `(L_{(S, j)})` holds at every node. -/
lemma conditionH1_of_forall_propertyL {𝒮 : TrajectorySpace}
    (hL : ∀ S ∈ 𝒮, ∀ j : ℕ, PropertyL 𝒮 S j) : ConditionH1 𝒮 :=
  fun S hS j _ _ hnL ↦ absurd (hL S hS (j + 1)) hnL

/-- Condition `(H.2)`: every type II arbitrage node `(S, j)` has `j ≥ 1`, an up-down predecessor
`(S, j - 1)`, and arbitrarily close non-type-II continuations from `(S, j - 1)` on both sides of
`S_{j - 1}`. -/
def ConditionH2 (𝒮 : TrajectorySpace) : Prop :=
  ∀ S ∈ 𝒮, ∀ j : ℕ, IsTypeIIArbitrageNode 𝒮 S j →
    1 ≤ j ∧ IsUpDownNode 𝒮 S (j - 1) ∧
    ∀ ε : ℝ, 0 < ε →
      ∃ S1 ∈ condSpace 𝒮 S (j - 1), ∃ S2 ∈ condSpace 𝒮 S (j - 1),
        -ε ≤ S1 j - S (j - 1) ∧ S2 j - S (j - 1) ≤ ε ∧
        ¬ IsTypeIIArbitrageNode 𝒮 S1 j ∧ ¬ IsTypeIIArbitrageNode 𝒮 S2 j

lemma conditionH2_def (𝒮 : TrajectorySpace) :
    ConditionH2 𝒮 ↔
      ∀ S ∈ 𝒮, ∀ j : ℕ, IsTypeIIArbitrageNode 𝒮 S j →
        1 ≤ j ∧ IsUpDownNode 𝒮 S (j - 1) ∧
        ∀ ε : ℝ, 0 < ε →
          ∃ S1 ∈ condSpace 𝒮 S (j - 1), ∃ S2 ∈ condSpace 𝒮 S (j - 1),
            -ε ≤ S1 j - S (j - 1) ∧ S2 j - S (j - 1) ≤ ε ∧
            ¬ IsTypeIIArbitrageNode 𝒮 S1 j ∧ ¬ IsTypeIIArbitrageNode 𝒮 S2 j :=
  Iff.rfl

/-- Condition `(H.3)`: every type II arbitrage node `(S, j)` has `j ≥ 1`, an up-down predecessor
`(S, j - 1)`, and non-type-II continuations `S¹, S² ∈ 𝒮_{(S, j - 1)}` strictly bracketing `S_j`. -/
def ConditionH3 (𝒮 : TrajectorySpace) : Prop :=
  ∀ S ∈ 𝒮, ∀ j : ℕ, IsTypeIIArbitrageNode 𝒮 S j →
    1 ≤ j ∧ IsUpDownNode 𝒮 S (j - 1) ∧
    ∃ S1 ∈ condSpace 𝒮 S (j - 1), ∃ S2 ∈ condSpace 𝒮 S (j - 1),
      S2 j < S j ∧ S j < S1 j ∧
      ¬ IsTypeIIArbitrageNode 𝒮 S1 j ∧ ¬ IsTypeIIArbitrageNode 𝒮 S2 j

lemma conditionH3_def (𝒮 : TrajectorySpace) :
    ConditionH3 𝒮 ↔
      ∀ S ∈ 𝒮, ∀ j : ℕ, IsTypeIIArbitrageNode 𝒮 S j →
        1 ≤ j ∧ IsUpDownNode 𝒮 S (j - 1) ∧
        ∃ S1 ∈ condSpace 𝒮 S (j - 1), ∃ S2 ∈ condSpace 𝒮 S (j - 1),
          S2 j < S j ∧ S j < S1 j ∧
          ¬ IsTypeIIArbitrageNode 𝒮 S1 j ∧ ¬ IsTypeIIArbitrageNode 𝒮 S2 j :=
  Iff.rfl

/-- A node `(S, j)` is good if its conditional space `𝒮_{(S, j)}` is not exhausted by the arbitrage
path set `N(S, j)`. -/
def IsGoodNode (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) : Prop :=
  condSpace 𝒮 S j ≠ arbNodeSet 𝒮 S j

lemma isGoodNode_def (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) :
    IsGoodNode 𝒮 S j ↔ condSpace 𝒮 S j ≠ arbNodeSet 𝒮 S j :=
  Iff.rfl

/-- A node `(S, j)` is bad if `𝒮_{(S, j)} = N(S, j)`. -/
def IsBadNode (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) : Prop :=
  ¬ IsGoodNode 𝒮 S j

lemma isBadNode_def (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) :
    IsBadNode 𝒮 S j ↔ condSpace 𝒮 S j = arbNodeSet 𝒮 S j := by
  rw [IsBadNode, IsGoodNode, not_ne_iff]

/-- Condition `(H.4)`: from every good up-down node `(S, j)` and every `ε > 0`, there exist good
successor nodes `(S^{ε, 1}, j + 1)` and `(S^{ε, 2}, j + 1)` in `𝒮_{(S, j)}` with increments
`≥ -ε` and `≤ ε` respectively. -/
def ConditionH4 (𝒮 : TrajectorySpace) : Prop :=
  ∀ S ∈ 𝒮, ∀ j : ℕ, IsGoodNode 𝒮 S j → IsUpDownNode 𝒮 S j →
    ∀ ε : ℝ, 0 < ε →
      ∃ S1 ∈ condSpace 𝒮 S j, ∃ S2 ∈ condSpace 𝒮 S j,
        IsGoodNode 𝒮 S1 (j + 1) ∧ IsGoodNode 𝒮 S2 (j + 1) ∧
        -ε ≤ S1 (j + 1) - S j ∧ S2 (j + 1) - S j ≤ ε

lemma conditionH4_def (𝒮 : TrajectorySpace) :
    ConditionH4 𝒮 ↔
      ∀ S ∈ 𝒮, ∀ j : ℕ, IsGoodNode 𝒮 S j → IsUpDownNode 𝒮 S j →
        ∀ ε : ℝ, 0 < ε →
          ∃ S1 ∈ condSpace 𝒮 S j, ∃ S2 ∈ condSpace 𝒮 S j,
            IsGoodNode 𝒮 S1 (j + 1) ∧ IsGoodNode 𝒮 S2 (j + 1) ∧
            -ε ≤ S1 (j + 1) - S j ∧ S2 (j + 1) - S j ≤ ε :=
  Iff.rfl

/-- Condition `(H.5)`: every consistent sequence `(S^n)` in `𝒮` whose nodes `(S^n, n)` are
eventually good has its diagonal limit `(S^n_n)_{n ≥ 0}` in `𝒮`. -/
def ConditionH5 (𝒮 : TrajectorySpace) : Prop :=
  ∀ seq : ℕ → ℕ → ℝ, IsConsistentSeq 𝒮 seq →
    (∃ n0 : ℕ, ∀ n, n0 ≤ n → IsGoodNode 𝒮 (seq n) n) →
    diagLimit seq ∈ 𝒮

lemma conditionH5_def (𝒮 : TrajectorySpace) :
    ConditionH5 𝒮 ↔
      ∀ seq : ℕ → ℕ → ℝ, IsConsistentSeq 𝒮 seq →
        (∃ n0 : ℕ, ∀ n, n0 ≤ n → IsGoodNode 𝒮 (seq n) n) →
        diagLimit seq ∈ 𝒮 :=
  Iff.rfl

/-! ### Finite Maturity Lemma and Portfolio Aggregation -/

/-- Finite-maturity superhedging bound: under `PropertyL 𝒮 S nf`, any superhedging cover of a
maturity-`nf` real payoff `f` on `condSpace 𝒮 S j` (`j ≤ nf`) already superhedges `f` at time
`nf` using the portfolio values at time `nf` (with `H0` truncated at `min nf n0`). -/
theorem finite_maturity_superhedging {𝒮 : TrajectorySpace} {f : (ℕ → ℝ) → ℝ} {j nf n0 : ℕ}
    {S : ℕ → ℝ} (hf : HasMaturity 𝒮 nf f) (hj : j ≤ nf) (hS : S ∈ 𝒮) (hL : PropertyL 𝒮 S nf)
    {V0 : ℝ} {H0 : ℕ → (ℕ → ℝ) → ℝ} {V : ℕ → ℝ} {H : ℕ → ℕ → (ℕ → ℝ) → ℝ}
    (hcp0 : IsCondPortfolio 𝒮 S j H0) (hnp : ∀ m, IsNonnegCondPortfolio 𝒮 S j (V m) (H m))
    (hcov : ∀ T ∈ condSpace 𝒮 S j,
      (f T : EReal) ≤ upperAdd (portfolioVal V0 H0 j n0 T : EReal)
        (nonnegSeries (fun m ↦ liminfPortfolio (V m) (H m) j T))) :
    ∀ T ∈ condSpace 𝒮 S nf,
      (f T : EReal) ≤ upperAdd (portfolioVal V0 H0 j (min nf n0) T : EReal)
        (nonnegSeries (fun m ↦ (portfolioVal (V m) (H m) j nf T : EReal))) := by
  have hS_j : S ∈ condSpace 𝒮 S j := self_mem_condSpace hS j
  have hnp_shift : ∀ m, IsNonnegCondPortfolio 𝒮 S nf (portfolioVal (V m) (H m) j nf S) (H m) :=
    fun m ↦ (hnp m).shift hj hS_j
  have hcp0_shift : IsCondPortfolio 𝒮 S nf (fun i U ↦ -H0 i U) := (hcp0.mono hj hS_j).neg
  let V' : ℝ := f S - portfolioVal V0 H0 j (min nf n0) S
  have hdom : ∀ U ∈ condSpace 𝒮 S nf,
      (portfolioVal V' (fun i W ↦ -H0 i W) nf n0 U : EReal) ≤
        nonnegSeries (fun m ↦ liminfPortfolio (portfolioVal (V m) (H m) j nf S) (H m) nf U) := by
    intro U hU
    have hU_j : U ∈ condSpace 𝒮 S j := condSpace_mono hj hU
    have hfU : f U = f S := hf S hS U hU
    have hval0 : portfolioVal V' (fun i W ↦ -H0 i W) nf n0 U =
        f U - portfolioVal V0 H0 j n0 U := by
      have hcongr0 : portfolioVal V0 H0 j (min nf n0) S =
          portfolioVal V0 H0 j (min nf n0) U :=
        portfolioVal_congr_on_condSpace hcp0 V0 hS_j hU_j
          fun k hk ↦ (hU.2 k (hk.trans (min_le_left nf n0))).symm
      rw [hfU]
      by_cases hle : nf ≤ n0
      · rw [min_eq_left hle] at hcongr0
        rw [portfolioVal_split V0 H0 hj hle U, ← hcongr0, portfolioVal_def, portfolioVal_def]
        dsimp only [V']
        rw [min_eq_left hle]
        simp only [neg_mul, Finset.sum_neg_distrib]
        ring
      · have hn0_le : n0 ≤ nf := le_of_not_ge hle
        rw [min_eq_right hn0_le] at hcongr0
        rw [portfolioVal_of_le V' _ hn0_le U]
        dsimp only [V']
        rw [min_eq_right hn0_le, hcongr0]
    have hlim_eq : ∀ m, liminfPortfolio (portfolioVal (V m) (H m) j nf S) (H m) nf U =
        liminfPortfolio (V m) (H m) j U := fun m ↦ by
      have hcm : portfolioVal (V m) (H m) j nf S = portfolioVal (V m) (H m) j nf U :=
        portfolioVal_congr_on_condSpace (hnp m).1 (V m) hS_j hU_j fun k hk ↦ (hU.2 k hk).symm
      rw [hcm, ← liminfPortfolio_shift (V m) (H m) hj U]
    simp_rw [hlim_eq, hval0]
    have hc := hcov U hU_j
    induction hser : nonnegSeries (fun m ↦ liminfPortfolio (V m) (H m) j U) with
    | bot => exact absurd (hser ▸ nonnegSeries_nonneg _) (not_le_of_gt EReal.bot_lt_zero)
    | top => exact le_top
    | coe x =>
      rw [hser, upperAdd_coe, EReal.coe_le_coe_iff] at hc
      rw [EReal.coe_le_coe_iff]
      linarith
  have hS_bound : (V' : EReal) ≤
      nonnegSeries (fun m ↦ (portfolioVal (V m) (H m) j nf S : EReal)) :=
    hL V' (fun i W ↦ -H0 i W) n0 _ H hcp0_shift hnp_shift hdom
  intro T hT
  have hT_j : T ∈ condSpace 𝒮 S j := condSpace_mono hj hT
  have hfT : f T = f S := hf S hS T hT
  have hcongr0 : portfolioVal V0 H0 j (min nf n0) T = portfolioVal V0 H0 j (min nf n0) S :=
    portfolioVal_congr_on_condSpace hcp0 V0 hT_j hS_j
      fun k hk ↦ hT.2 k (hk.trans (min_le_left nf n0))
  have hcongrm : ∀ m, portfolioVal (V m) (H m) j nf T = portfolioVal (V m) (H m) j nf S :=
    fun m ↦ portfolioVal_congr_on_condSpace (hnp m).1 (V m) hT_j hS_j hT.2
  rw [hfT, hcongr0]
  simp_rw [hcongrm]
  induction hser : nonnegSeries (fun m ↦ (portfolioVal (V m) (H m) j nf S : EReal)) with
  | bot => exact absurd (hser ▸ nonnegSeries_nonneg _) (not_le_of_gt EReal.bot_lt_zero)
  | top => simp
  | coe x =>
    rw [hser, EReal.coe_le_coe_iff] at hS_bound
    rw [upperAdd_coe, EReal.coe_le_coe_iff]
    dsimp only [V'] at hS_bound
    linarith

private lemma summable_coord_step {𝒮 : TrajectorySpace} {S T : ℕ → ℝ} {j k : ℕ}
    {V : ℕ → ℝ} {H : ℕ → ℕ → (ℕ → ℝ) → ℝ}
    (hnp : ∀ m, IsNonnegCondPortfolio 𝒮 S j (V m) (H m))
    (hjk : j ≤ k) (hT : T ∈ condSpace 𝒮 S j) (hud : IsUpDownNode 𝒮 T k)
    (hsum : Summable (fun m ↦ portfolioVal (V m) (H m) j k T)) :
    Summable (fun m ↦ H m k T) := by
  rcases hud with ⟨_, ⟨T_pos, hT_pos, hd_pos⟩, ⟨T_neg, hT_neg, hd_neg⟩⟩
  have hT_pos_j : T_pos ∈ condSpace 𝒮 S j :=
    (condSpace_mono hjk).trans_eq (condSpace_eq_of_mem hT) hT_pos
  have hT_neg_j : T_neg ∈ condSpace 𝒮 S j :=
    (condSpace_mono hjk).trans_eq (condSpace_eq_of_mem hT) hT_neg
  let C : ℝ := max (delta T_pos k)⁻¹ (-delta T_neg k)⁻¹
  have hC_pos : 0 ≤ C := le_trans (inv_nonneg.mpr hd_pos.le) (le_max_left _ _)
  have habs_le : ∀ m, |H m k T| ≤ C * portfolioVal (V m) (H m) j k T := fun m ↦ by
    have hval_pos : 0 ≤ portfolioVal (V m) (H m) j k T + H m k T * delta T_pos k := by
      have h0 := (hnp m).2.2 (k + 1) (hjk.trans (Nat.le_succ k)) T_pos hT_pos_j
      rw [portfolioVal_succ (V m) (H m) hjk T_pos,
        portfolioVal_congr_on_condSpace (hnp m).1 (V m) hT_pos_j hT hT_pos.2,
        (hnp m).1 k hjk T_pos hT_pos_j T hT hT_pos.2] at h0
      exact h0
    have hval_neg : 0 ≤ portfolioVal (V m) (H m) j k T + H m k T * delta T_neg k := by
      have h0 := (hnp m).2.2 (k + 1) (hjk.trans (Nat.le_succ k)) T_neg hT_neg_j
      rw [portfolioVal_succ (V m) (H m) hjk T_neg,
        portfolioVal_congr_on_condSpace (hnp m).1 (V m) hT_neg_j hT hT_neg.2,
        (hnp m).1 k hjk T_neg hT_neg_j T hT hT_neg.2] at h0
      exact h0
    have hval_nn : 0 ≤ portfolioVal (V m) (H m) j k T := (hnp m).2.2 k hjk T hT
    rw [abs_le]
    constructor
    · have h1 : -H m k T ≤ (delta T_pos k)⁻¹ * portfolioVal (V m) (H m) j k T := by
        have := mul_le_mul_of_nonneg_left (show -H m k T * delta T_pos k ≤
            portfolioVal (V m) (H m) j k T by linarith) (inv_nonneg.mpr hd_pos.le)
        have hmul : (delta T_pos k)⁻¹ * (-H m k T * delta T_pos k) = -H m k T := by
          field_simp [hd_pos.ne']
        linarith
      have h2 : (delta T_pos k)⁻¹ * portfolioVal (V m) (H m) j k T ≤
          C * portfolioVal (V m) (H m) j k T :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hval_nn
      linarith
    · have hneg_pos : 0 < -delta T_neg k := by linarith
      have h1 : H m k T ≤ (-delta T_neg k)⁻¹ * portfolioVal (V m) (H m) j k T := by
        have := mul_le_mul_of_nonneg_left (show H m k T * (-delta T_neg k) ≤
            portfolioVal (V m) (H m) j k T by linarith) (inv_nonneg.mpr hneg_pos.le)
        have hmul : (-delta T_neg k)⁻¹ * (H m k T * (-delta T_neg k)) = H m k T := by
          rw [mul_comm (H m k T), ← mul_assoc, inv_mul_cancel₀ hneg_pos.ne', one_mul]
        linarith
      have h2 : (-delta T_neg k)⁻¹ * portfolioVal (V m) (H m) j k T ≤
          C * portfolioVal (V m) (H m) j k T :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hval_nn
      linarith
  have hsum_abs : Summable (fun m ↦ |H m k T|) :=
    Summable.of_nonneg_of_le (fun m ↦ abs_nonneg _) habs_le (hsum.mul_left C)
  exact hsum_abs.of_abs

private lemma portfolioVal_aggregation_aux {𝒮 : TrajectorySpace} {S T : ℕ → ℝ} {j k : ℕ}
    {V : ℕ → ℝ} {H : ℕ → ℕ → (ℕ → ℝ) → ℝ}
    (hnp : ∀ m, IsNonnegCondPortfolio 𝒮 S j (V m) (H m)) (hV : Summable V)
    (hjk : j ≤ k) (hT : T ∈ condSpace 𝒮 S j)
    (hpath : ∀ p, j ≤ p → p < k → IsUpDownNode 𝒮 T p ∨ delta T p = 0) :
    Summable (fun m ↦ portfolioVal (V m) (H m) j k T) ∧
      (∑' m, portfolioVal (V m) (H m) j k T) =
        portfolioVal (∑' m, V m) (fun i U ↦ ∑' m, H m i U) j k T := by
  induction k, hjk using Nat.le_induction with
  | base =>
    simp only [portfolioVal_self]
    exact ⟨hV, trivial⟩
  | succ k hjk ih =>
    have hpath_k : ∀ p, j ≤ p → p < k → IsUpDownNode 𝒮 T p ∨ delta T p = 0 :=
      fun p hjp hpk ↦ hpath p hjp (Nat.lt_succ_of_lt hpk)
    obtain ⟨hsum_k, htsum_k⟩ := ih hpath_k
    have hstep_eq : ∀ m, portfolioVal (V m) (H m) j (k + 1) T =
        portfolioVal (V m) (H m) j k T + H m k T * delta T k :=
      fun m ↦ portfolioVal_succ (V m) (H m) hjk T
    simp_rw [hstep_eq]
    rw [portfolioVal_succ (∑' m, V m) (fun i U ↦ ∑' m, H m i U) hjk T, ← htsum_k]
    rcases hpath k hjk (Nat.lt_succ_self k) with hud | hd0
    · have hH_sum : Summable (fun m ↦ H m k T) :=
        summable_coord_step hnp hjk hT hud hsum_k
      have hterm_sum : Summable (fun m ↦ H m k T * delta T k) := hH_sum.mul_right (delta T k)
      refine ⟨hsum_k.add hterm_sum, ?_⟩
      rw [hsum_k.tsum_add hterm_sum, tsum_mul_right]
    · simp only [hd0, mul_zero, add_zero]
      exact ⟨hsum_k, trivial⟩

/-- Summability of portfolio wealth processes along a path of up-down or zero-increment steps. -/
theorem summable_portfolioVal_of_upDown_or_flat {𝒮 : TrajectorySpace} {S T : ℕ → ℝ} {j k : ℕ}
    {V : ℕ → ℝ} {H : ℕ → ℕ → (ℕ → ℝ) → ℝ}
    (hnp : ∀ m, IsNonnegCondPortfolio 𝒮 S j (V m) (H m)) (hV : Summable V)
    (hjk : j ≤ k) (hT : T ∈ condSpace 𝒮 S j)
    (hpath : ∀ p, j ≤ p → p < k → IsUpDownNode 𝒮 T p ∨ delta T p = 0) :
    Summable (fun m ↦ portfolioVal (V m) (H m) j k T) :=
  (portfolioVal_aggregation_aux hnp hV hjk hT hpath).1

/-- Termwise aggregation of a summable sequence of nonnegative portfolios along an up-down or
zero-increment path. -/
theorem tsum_portfolioVal_eq {𝒮 : TrajectorySpace} {S T : ℕ → ℝ} {j k : ℕ}
    {V : ℕ → ℝ} {H : ℕ → ℕ → (ℕ → ℝ) → ℝ}
    (hnp : ∀ m, IsNonnegCondPortfolio 𝒮 S j (V m) (H m)) (hV : Summable V)
    (hjk : j ≤ k) (hT : T ∈ condSpace 𝒮 S j)
    (hpath : ∀ p, j ≤ p → p < k → IsUpDownNode 𝒮 T p ∨ delta T p = 0) :
    (∑' m, portfolioVal (V m) (H m) j k T) =
      portfolioVal (∑' m, V m) (fun i U ↦ ∑' m, H m i U) j k T :=
  (portfolioVal_aggregation_aux hnp hV hjk hT hpath).2

/-- Coordinatewise summability `∑' m, H m k T` at an up-down node `(T, k)`. -/
theorem summable_portfolio_coord {𝒮 : TrajectorySpace} {S T : ℕ → ℝ} {j k : ℕ}
    {V : ℕ → ℝ} {H : ℕ → ℕ → (ℕ → ℝ) → ℝ}
    (hnp : ∀ m, IsNonnegCondPortfolio 𝒮 S j (V m) (H m)) (hV : Summable V)
    (hjk : j ≤ k) (hT : T ∈ condSpace 𝒮 S j)
    (hud : IsUpDownNode 𝒮 T k)
    (hpath : ∀ p, j ≤ p → p < k → IsUpDownNode 𝒮 T p ∨ delta T p = 0) :
    Summable (fun m ↦ H m k T) :=
  summable_coord_step hnp hjk hT hud
    (summable_portfolioVal_of_upDown_or_flat hnp hV hjk hT hpath)

/-- The termwise `tsum` of conditional portfolios is again a conditional portfolio. -/
lemma isCondPortfolio_tsum {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ}
    {H : ℕ → ℕ → (ℕ → ℝ) → ℝ} (hH : ∀ m, IsCondPortfolio 𝒮 S j (H m)) :
    IsCondPortfolio 𝒮 S j (fun i U ↦ ∑' m, H m i U) :=
  fun i hi T hT U hU heq ↦ tsum_congr fun m ↦ hH m i hi T hT U hU heq

/-! ### Constructive Supermartingale Decomposition -/

/-- Local failure predicate at time `n` for the supermartingale decomposition of `f`: failure of
`(L_{(S, n)})`, failure of the one-step supermartingale inequality at `(S, n)`, or a nonzero step
leaving a type I arbitrage node at time `n - 1`. -/
@[expose] def decompBadAt (𝒮 : TrajectorySpace) (f : ℕ → (ℕ → ℝ) → ℝ) (n : ℕ) (S : ℕ → ℝ) :
    Prop :=
  ¬ PropertyL 𝒮 S n ∨
    ¬ (overlineSigma 𝒮 n (fun T ↦ (f (n + 1) T : EReal)) S ≤ (f n S : EReal)) ∨
    ∃ p : ℕ, n = p + 1 ∧ IsTypeIArbitrageNode 𝒮 S p ∧ delta S p ≠ 0

/-- First failure time `τ^#` for the constructive supermartingale decomposition of `f`. -/
noncomputable def decompStopTime (𝒮 : TrajectorySpace) (f : ℕ → (ℕ → ℝ) → ℝ)
    (S : ℕ → ℝ) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ n : ℕ, k = (n : ℕ∞) ∧ decompBadAt 𝒮 f n S}

lemma not_decompBadAt_of_lt_decompStopTime {𝒮 : TrajectorySpace} {f : ℕ → (ℕ → ℝ) → ℝ}
    {n : ℕ} {S : ℕ → ℝ} (h : (n : ℕ∞) < decompStopTime 𝒮 f S) :
    ¬ decompBadAt 𝒮 f n S :=
  fun hbad ↦ not_le_of_gt h (sInf_le ⟨n, rfl, hbad⟩)

lemma propertyL_of_lt_decompStopTime {𝒮 : TrajectorySpace} {f : ℕ → (ℕ → ℝ) → ℝ}
    {n : ℕ} {S : ℕ → ℝ} (h : (n : ℕ∞) < decompStopTime 𝒮 f S) :
    PropertyL 𝒮 S n :=
  by_contra fun hnL ↦ not_decompBadAt_of_lt_decompStopTime h (Or.inl hnL)

private lemma supermart_step_of_lt_decompStopTime {𝒮 : TrajectorySpace} {f : ℕ → (ℕ → ℝ) → ℝ}
    {n : ℕ} {S : ℕ → ℝ} (h : (n : ℕ∞) < decompStopTime 𝒮 f S) :
    overlineSigma 𝒮 n (fun T ↦ (f (n + 1) T : EReal)) S ≤ (f n S : EReal) :=
  by_contra fun hns ↦ not_decompBadAt_of_lt_decompStopTime h (Or.inr (Or.inl hns))

private lemma decompBadAt_congr {𝒮 : TrajectorySpace} {f : ℕ → (ℕ → ℝ) → ℝ}
    (hf_na : IsNonAnticipativeSeq 𝒮 f) {n : ℕ} {S T : ℕ → ℝ}
    (hS : S ∈ 𝒮) (hT : T ∈ condSpace 𝒮 S n) :
    decompBadAt 𝒮 f n T ↔ decompBadAt 𝒮 f n S := by
  have hL : PropertyL 𝒮 T n ↔ PropertyL 𝒮 S n := propertyL_iff_of_mem_condSpace hT
  have hsig : overlineSigma 𝒮 n (fun U ↦ (f (n + 1) U : EReal)) T =
      overlineSigma 𝒮 n (fun U ↦ (f (n + 1) U : EReal)) S :=
    overlineSigma_eq_of_mem_condSpace hT
  have hfn : f n T = f n S := hf_na n S hS T hT
  have htypeI : (∃ p : ℕ, n = p + 1 ∧ IsTypeIArbitrageNode 𝒮 T p ∧ delta T p ≠ 0) ↔
      (∃ p : ℕ, n = p + 1 ∧ IsTypeIArbitrageNode 𝒮 S p ∧ delta S p ≠ 0) := by
    refine exists_congr fun p ↦ and_congr_right fun hnp ↦ ?_
    subst hnp
    have hTp : T ∈ condSpace 𝒮 S p := condSpace_mono (Nat.le_succ p) hT
    have hI : IsTypeIArbitrageNode 𝒮 T p ↔ IsTypeIArbitrageNode 𝒮 S p := by
      simp only [IsTypeIArbitrageNode, isArbitrageNode_congr hTp hS, condSpace_eq_of_mem hTp]
    have hd : delta T p = delta S p := by
      rw [delta_def, delta_def, hT.2 (p + 1) le_rfl, hT.2 p (Nat.le_succ p)]
    rw [hI, hd]
  simp only [decompBadAt, hL, hsig, hfn, htypeI]

lemma isStoppingTime_decompStopTime {𝒮 : TrajectorySpace} {f : ℕ → (ℕ → ℝ) → ℝ}
    (hf_na : IsNonAnticipativeSeq 𝒮 f) :
    IsStoppingTime 𝒮 (decompStopTime 𝒮 f) := by
  rw [isStoppingTime_def]
  intro S hS S' hS' hagree
  induction hval : decompStopTime 𝒮 f S with
  | top =>
    have heq : S = S' := funext fun k ↦ hagree k (hval ▸ le_top)
    rw [← hval, heq]
  | coe n =>
    have hlt_succ : decompStopTime 𝒮 f S < ((n + 1 : ℕ) : ℕ∞) := by
      rw [hval, ENat.natCast_lt_natCast]
      exact Nat.lt_succ_self n
    rw [decompStopTime, sInf_lt_iff] at hlt_succ
    rcases hlt_succ with ⟨_, ⟨m, rfl, hbad_m⟩, hm_lt⟩
    have hm_le : m ≤ n := Nat.lt_succ_iff.mp (ENat.natCast_lt_natCast.mp hm_lt)
    have hn_le_m : n ≤ m :=
      ENat.natCast_le_natCast.mp (hval ▸ (sInf_le ⟨m, rfl, hbad_m⟩ : decompStopTime 𝒮 f S ≤ _))
    have hbad_n : decompBadAt 𝒮 f n S := le_antisymm hm_le hn_le_m ▸ hbad_m
    have hS'_mem : S' ∈ condSpace 𝒮 S n :=
      ⟨hS', fun k hk ↦ (hagree k (hval ▸ ENat.natCast_le_natCast.mpr hk)).symm⟩
    have hbad_S' : decompBadAt 𝒮 f n S' := (decompBadAt_congr hf_na hS hS'_mem).mpr hbad_n
    refine le_antisymm ?_ (sInf_le ⟨n, rfl, hbad_S'⟩)
    refine le_sInf ?_
    rintro _ ⟨r, rfl, hbad_r⟩
    by_contra hlt_r
    have hr_lt_n : r < n := ENat.natCast_lt_natCast.mp (lt_of_not_ge hlt_r)
    have hS'_r : S' ∈ condSpace 𝒮 S r := condSpace_mono hr_lt_n.le hS'_mem
    have hbad_Sr : decompBadAt 𝒮 f r S := (decompBadAt_congr hf_na hS hS'_r).mp hbad_r
    have hle_r : decompStopTime 𝒮 f S ≤ (r : ℕ∞) := sInf_le ⟨r, rfl, hbad_Sr⟩
    rw [hval, ENat.natCast_le_natCast] at hle_r
    exact not_lt_of_ge hle_r hr_lt_n

lemma one_le_decompStopTime {𝒮 : TrajectorySpace} {f : ℕ → (ℕ → ℝ) → ℝ}
    (hLAE : AssumptionLAE 𝒮) (hf : IsSupermartingale 𝒮 (fun j T ↦ (f j T : EReal)))
    {S : ℕ → ℝ} (hS : S ∈ 𝒮) :
    (1 : ℕ∞) ≤ decompStopTime 𝒮 f S := by
  refine le_sInf ?_
  rintro _ ⟨n, rfl, hbad⟩
  rcases n with _ | n
  · exfalso
    rcases hbad with hnL | hnsup | ⟨p, hp, _⟩
    · exact hnL ((propertyL_zero_iff hS).mpr hLAE.1)
    · apply hnsup
      have hex : ∃ T ∈ 𝒮, overlineSigma 𝒮 0 (fun U ↦ (f 1 U : EReal)) T ≤ (f 0 T : EReal) := by
        by_contra hnone
        push Not at hnone
        refine not_isNullSet_carrier_of_propertyL0 hLAE.1 (isNullSet_subset ?_ (hf.2 0))
        rintro T ⟨hT, _⟩
        exact ⟨hT, not_le_of_gt (hnone T hT)⟩
      rcases hex with ⟨T, hT, hle⟩
      have hT0 : T ∈ condSpace 𝒮 S 0 := by rw [condSpace_zero hS]; exact hT
      have hf0 : f 0 T = f 0 S := EReal.coe_eq_coe_iff.mp (hf.1 0 S hS T hT0)
      have hsig0 : overlineSigma 𝒮 0 (fun U ↦ (f 1 U : EReal)) T =
          overlineSigma 𝒮 0 (fun U ↦ (f 1 U : EReal)) S :=
        overlineSigma_eq_of_mem_condSpace hT0
      rwa [hf0, hsig0] at hle
    · exact Nat.succ_ne_zero p hp.symm
  · exact ENat.natCast_le_natCast.mpr (Nat.succ_pos n)

lemma isNullSet_decompStopTime_lt_top {𝒮 : TrajectorySpace} {f : ℕ → (ℕ → ℝ) → ℝ}
    (hLAE : AssumptionLAE 𝒮) (hf : IsSupermartingale 𝒮 (fun j T ↦ (f j T : EReal))) :
    IsNullSet 𝒮 {S ∈ 𝒮 | decompStopTime 𝒮 f S < ⊤} := by
  have hsub : {S ∈ 𝒮 | decompStopTime 𝒮 f S < ⊤} ∩ 𝒮.carrier ⊆
      ⋃ n : ℕ, {S ∈ 𝒮 | decompBadAt 𝒮 f n S} := by
    rintro S ⟨⟨hS, hlt⟩, _⟩
    rw [decompStopTime, sInf_lt_iff] at hlt
    rcases hlt with ⟨_, ⟨n, rfl, hbad⟩, _⟩
    exact Set.mem_iUnion.mpr ⟨n, hS, hbad⟩
  refine isNullSet_subset hsub (isNullSet_iUnion fun n ↦ ?_)
  have hsplit : {S ∈ 𝒮 | decompBadAt 𝒮 f n S} ∩ 𝒮.carrier ⊆
      ({S ∈ 𝒮 | ¬ PropertyL 𝒮 S n} ∪
        {S ∈ 𝒮 | ¬ (overlineSigma 𝒮 n (fun T ↦ (f (n + 1) T : EReal)) S ≤ (f n S : EReal))}) ∪
      typeIArbSet 𝒮 := by
    rintro S ⟨⟨hS, hbad⟩, _⟩
    rcases hbad with hnL | hnsup | ⟨p, _, hI, hd⟩
    · exact Or.inl (Or.inl ⟨hS, hnL⟩)
    · exact Or.inl (Or.inr ⟨hS, hnsup⟩)
    · exact Or.inr ⟨hS, p, hI, hd⟩
  exact isNullSet_subset hsplit
    (isNullSet_union
      (isNullSet_union (holdsAE_propertyL_of_assumptionLAE hLAE n) (hf.2 n))
      (isNullSet_typeIArbSet 𝒮))

private def decompSlopeProp (𝒮 : TrajectorySpace) (f : ℕ → (ℕ → ℝ) → ℝ)
    (δ : ℕ → ℝ) (j : ℕ) (C : Set (ℕ → ℝ)) (r : ℝ) : Prop :=
  ∀ T ∈ C, PropertyL 𝒮 T (j + 1) →
    f (j + 1) T - f j T ≤ δ j + r * delta T j

private noncomputable def decompPortfolioAux (𝒮 : TrajectorySpace) (f : ℕ → (ℕ → ℝ) → ℝ)
    (δ : ℕ → ℝ) (j : ℕ) (C : Set (ℕ → ℝ)) : ℝ := by
  classical
  exact if h : (∃ U ∈ C, IsUpDownNode 𝒮 U j) ∧
      (∀ T ∈ C, (j : ℕ∞) < decompStopTime 𝒮 f T) ∧
      ∃ r : ℝ, decompSlopeProp 𝒮 f δ j C r
    then h.2.2.choose
    else 0

/-- Constructive supermartingale decomposition portfolio `H_j(S)` (vanishing outside active
up-down nodes before `decompStopTime 𝒮 f`). -/
noncomputable def decompPortfolio (𝒮 : TrajectorySpace) (f : ℕ → (ℕ → ℝ) → ℝ)
    (δ : ℕ → ℝ) (j : ℕ) (S : ℕ → ℝ) : ℝ :=
  decompPortfolioAux 𝒮 f δ j (condSpace 𝒮 S j)

lemma isNonAnticipativeSeq_decompPortfolio (𝒮 : TrajectorySpace) (f : ℕ → (ℕ → ℝ) → ℝ)
    (δ : ℕ → ℝ) :
    IsNonAnticipativeSeq 𝒮 (decompPortfolio 𝒮 f δ) :=
  fun j _ _ _ hT ↦ congrArg (decompPortfolioAux 𝒮 f δ j) (condSpace_eq_of_mem hT)

lemma decompPortfolio_eq_zero_of_not_upDown {𝒮 : TrajectorySpace} (f : ℕ → (ℕ → ℝ) → ℝ)
    (δ : ℕ → ℝ) {j : ℕ} {S : ℕ → ℝ} (hS : S ∈ 𝒮) (hud : ¬ IsUpDownNode 𝒮 S j) :
    decompPortfolio 𝒮 f δ j S = 0 := by
  classical
  have hno : ¬ ∃ U ∈ condSpace 𝒮 S j, IsUpDownNode 𝒮 U j := by
    rintro ⟨U, hU, hUud⟩
    exact hud ((isUpDownNode_congr hU hS).mp hUud)
  simp [decompPortfolio, decompPortfolioAux, hno]

lemma decompPortfolio_eq_zero_of_stop_le {𝒮 : TrajectorySpace} {f : ℕ → (ℕ → ℝ) → ℝ}
    (_hf_na : IsNonAnticipativeSeq 𝒮 f) (δ : ℕ → ℝ) {j : ℕ} {S : ℕ → ℝ} (hS : S ∈ 𝒮)
    (hstop : decompStopTime 𝒮 f S ≤ (j : ℕ∞)) :
    decompPortfolio 𝒮 f δ j S = 0 := by
  classical
  have hno : ¬ ∀ T ∈ condSpace 𝒮 S j, (j : ℕ∞) < decompStopTime 𝒮 f T :=
    fun hall ↦ not_le_of_gt (hall S (self_mem_condSpace hS j)) hstop
  simp [decompPortfolio, decompPortfolioAux, hno]

private lemma exists_decompSlope_of_upDown {𝒮 : TrajectorySpace} {f : ℕ → (ℕ → ℝ) → ℝ}
    {δ : ℕ → ℝ} {j : ℕ} {S : ℕ → ℝ} (hf_na : IsNonAnticipativeSeq 𝒮 f) (hS : S ∈ 𝒮)
    (hδ : 0 < δ j) (hud : IsUpDownNode 𝒮 S j)
    (hsup : overlineSigma 𝒮 j (fun T ↦ (f (j + 1) T : EReal)) S ≤ (f j S : EReal)) :
    ∃ r : ℝ, decompSlopeProp 𝒮 f δ j (condSpace 𝒮 S j) r := by
  have hlt : overlineSigma 𝒮 j (fun T ↦ (f (j + 1) T : EReal)) S <
      ((f j S + δ j : ℝ) : EReal) :=
    lt_of_le_of_lt hsup (EReal.coe_lt_coe_iff.mpr (by linarith))
  rw [overlineSigma_def, sInf_lt_iff] at hlt
  rcases hlt with ⟨_, ⟨V0, H0, n0, V, H, hcp0, hnp, hcov, rfl⟩, hc_lt⟩
  have hV_lt_top : nonnegSeries (fun m ↦ (V m : EReal)) < ⊤ := by
    by_contra htop
    have heq : nonnegSeries (fun m ↦ (V m : EReal)) = ⊤ := top_unique (le_of_not_gt htop)
    rw [heq, upperAdd_top] at hc_lt
    exact not_lt_of_ge le_top hc_lt
  have hV_sum : Summable V :=
    (nonnegSeries_lt_top_iff fun m ↦ (hnp m).2.1).mp hV_lt_top
  rw [nonnegSeries_coe_eq_tsum (fun m ↦ (hnp m).2.1) hV_sum, upperAdd_coe,
    EReal.coe_lt_coe_iff] at hc_lt
  have hS_j : S ∈ condSpace 𝒮 S j := self_mem_condSpace hS j
  have hH_sum : Summable (fun m ↦ H m j S) :=
    summable_portfolio_coord hnp hV_sum le_rfl hS_j hud (fun _ h1 h2 ↦ absurd h2 (not_lt_of_ge h1))
  let r0 : ℝ := if j < n0 then H0 j S else 0
  refine ⟨r0 + ∑' m, H m j S, fun T hT hLT1 ↦ ?_⟩
  have hcp0_T : IsCondPortfolio 𝒮 T j H0 := (IsCondPortfolio.congr_condSpace hT).mpr hcp0
  have hnp_T : ∀ m, IsNonnegCondPortfolio 𝒮 T j (V m) (H m) := fun m ↦ by
    refine ⟨(IsCondPortfolio.congr_condSpace hT).mpr (hnp m).1, (hnp m).2.1, fun n hn U hU ↦ ?_⟩
    exact (hnp m).2.2 n hn U (condSpace_eq_of_mem hT ▸ hU)
  have hcov_T : ∀ U ∈ condSpace 𝒮 T j,
      (f (j + 1) U : EReal) ≤ upperAdd (portfolioVal V0 H0 j n0 U : EReal)
        (nonnegSeries (fun m ↦ liminfPortfolio (V m) (H m) j U)) :=
    fun U hU ↦ hcov U (condSpace_eq_of_mem hT ▸ hU)
  have hfm := finite_maturity_superhedging (hf_na (j + 1)) (Nat.le_succ j) hT.1 hLT1
    hcp0_T hnp_T hcov_T T (self_mem_condSpace hT.1 (j + 1))
  have hpath : ∀ p, j ≤ p → p < j + 1 → IsUpDownNode 𝒮 T p ∨ delta T p = 0 := fun p hjp hp1 ↦ by
    obtain rfl : p = j := by omega
    exact Or.inl ((isUpDownNode_congr hT hS).mpr hud)
  have hval_sum : Summable (fun m ↦ portfolioVal (V m) (H m) j (j + 1) T) :=
    summable_portfolioVal_of_upDown_or_flat hnp hV_sum (Nat.le_succ j) hT hpath
  have hval_nn : ∀ m, 0 ≤ portfolioVal (V m) (H m) j (j + 1) T :=
    fun m ↦ (hnp m).2.2 (j + 1) (Nat.le_succ j) T hT
  rw [nonnegSeries_coe_eq_tsum hval_nn hval_sum,
    tsum_portfolioVal_eq hnp hV_sum (Nat.le_succ j) hT hpath, upperAdd_coe,
    EReal.coe_le_coe_iff] at hfm
  have hagg_val : portfolioVal (∑' m, V m) (fun i U ↦ ∑' m, H m i U) j (j + 1) T =
      (∑' m, V m) + (∑' m, H m j S) * delta T j := by
    rw [portfolioVal_succ _ _ le_rfl T, portfolioVal_self]
    congr 2
    refine tsum_congr fun m ↦ (hnp m).1 j le_rfl T hT S hS_j hT.2
  have h0_val : portfolioVal V0 H0 j (min (j + 1) n0) T = V0 + r0 * delta T j := by
    by_cases hjn0 : j < n0
    · have hmin : min (j + 1) n0 = j + 1 := min_eq_left hjn0
      rw [hmin, portfolioVal_succ _ _ le_rfl T, portfolioVal_self,
        hcp0 j le_rfl T hT S hS_j hT.2]
      simp [r0, hjn0]
    · have hmin_le : min (j + 1) n0 ≤ j := (min_le_right _ _).trans (le_of_not_gt hjn0)
      rw [portfolioVal_of_le V0 H0 hmin_le T]
      simp [r0, hjn0]
  have hfT : f j T = f j S := hf_na j S hS T hT
  rw [hagg_val, h0_val] at hfm
  linarith

lemma decompPortfolio_step_bound {𝒮 : TrajectorySpace} {f : ℕ → (ℕ → ℝ) → ℝ}
    {δ : ℕ → ℝ} {j : ℕ} {S : ℕ → ℝ} (hf_na : IsNonAnticipativeSeq 𝒮 f) (hS : S ∈ 𝒮)
    (hδ : 0 < δ j) (hstop : ((j + 1 : ℕ) : ℕ∞) ≤ decompStopTime 𝒮 f S)
    (hL1 : PropertyL 𝒮 S (j + 1)) (hgood : IsUpDownNode 𝒮 S j ∨ delta S j = 0) :
    f (j + 1) S - f j S ≤ δ j + decompPortfolio 𝒮 f δ j S * delta S j := by
  have hlt_j : (j : ℕ∞) < decompStopTime 𝒮 f S :=
    lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self j)) hstop
  have hsup : overlineSigma 𝒮 j (fun T ↦ (f (j + 1) T : EReal)) S ≤ (f j S : EReal) :=
    supermart_step_of_lt_decompStopTime hlt_j
  rcases hgood with hud | hd0
  · have hcond1 : ∃ U ∈ condSpace 𝒮 S j, IsUpDownNode 𝒮 U j :=
      ⟨S, self_mem_condSpace hS j, hud⟩
    have hcond2 : ∀ T ∈ condSpace 𝒮 S j, (j : ℕ∞) < decompStopTime 𝒮 f T :=
      fun T hT ↦ ((isStoppingTime_decompStopTime hf_na).lt_iff_lt_of_eq_upto hT.1 hS hT.2).mpr hlt_j
    have hcond3 : ∃ r : ℝ, decompSlopeProp 𝒮 f δ j (condSpace 𝒮 S j) r :=
      exists_decompSlope_of_upDown hf_na hS hδ hud hsup
    have hall : (∃ U ∈ condSpace 𝒮 S j, IsUpDownNode 𝒮 U j) ∧
        (∀ T ∈ condSpace 𝒮 S j, (j : ℕ∞) < decompStopTime 𝒮 f T) ∧
        ∃ r : ℝ, decompSlopeProp 𝒮 f δ j (condSpace 𝒮 S j) r :=
      ⟨hcond1, hcond2, hcond3⟩
    classical
    have hdef : decompPortfolio 𝒮 f δ j S = hall.2.2.choose := by
      dsimp only [decompPortfolio, decompPortfolioAux]
      split_ifs
      rfl
    rw [hdef]
    exact hall.2.2.choose_spec S (self_mem_condSpace hS j) hL1
  · rw [hd0, mul_zero, add_zero]
    have hlt : overlineSigma 𝒮 j (fun T ↦ (f (j + 1) T : EReal)) S <
        ((f j S + δ j : ℝ) : EReal) :=
      lt_of_le_of_lt hsup (EReal.coe_lt_coe_iff.mpr (by linarith))
    rw [overlineSigma_def, sInf_lt_iff] at hlt
    rcases hlt with ⟨_, ⟨V0, H0, n0, V, H, hcp0, hnp, hcov, rfl⟩, hc_lt⟩
    have hV_lt_top : nonnegSeries (fun m ↦ (V m : EReal)) < ⊤ := by
      by_contra htop
      have heq : nonnegSeries (fun m ↦ (V m : EReal)) = ⊤ := top_unique (le_of_not_gt htop)
      rw [heq, upperAdd_top] at hc_lt
      exact not_lt_of_ge le_top hc_lt
    have hV_sum : Summable V :=
      (nonnegSeries_lt_top_iff fun m ↦ (hnp m).2.1).mp hV_lt_top
    rw [nonnegSeries_coe_eq_tsum (fun m ↦ (hnp m).2.1) hV_sum, upperAdd_coe,
      EReal.coe_lt_coe_iff] at hc_lt
    have hfm := finite_maturity_superhedging (hf_na (j + 1)) (Nat.le_succ j) hS hL1
      hcp0 hnp hcov S (self_mem_condSpace hS (j + 1))
    have h0_eq : portfolioVal V0 H0 j (min (j + 1) n0) S = V0 := by
      by_cases hjn0 : j < n0
      · rw [min_eq_left hjn0, portfolioVal_succ _ _ le_rfl S, portfolioVal_self, hd0, mul_zero,
          add_zero]
      · exact portfolioVal_of_le V0 H0 ((min_le_right _ _).trans (le_of_not_gt hjn0)) S
    have hm_eq : ∀ m, portfolioVal (V m) (H m) j (j + 1) S = V m := fun m ↦ by
      rw [portfolioVal_succ _ _ le_rfl S, portfolioVal_self, hd0, mul_zero, add_zero]
    rw [h0_eq] at hfm
    simp_rw [hm_eq] at hfm
    rw [nonnegSeries_coe_eq_tsum (fun m ↦ (hnp m).2.1) hV_sum, upperAdd_coe,
      EReal.coe_le_coe_iff] at hfm
    linarith

lemma decompPortfolio_step_bound_of_two_le {𝒮 : TrajectorySpace} {f : ℕ → (ℕ → ℝ) → ℝ}
    {δ : ℕ → ℝ} {j : ℕ} {S : ℕ → ℝ} (hf_na : IsNonAnticipativeSeq 𝒮 f) (hS : S ∈ 𝒮)
    (hδ : 0 < δ j) (hstop : ((j + 2 : ℕ) : ℕ∞) ≤ decompStopTime 𝒮 f S) :
    f (j + 1) S - f j S ≤ δ j + decompPortfolio 𝒮 f δ j S * delta S j := by
  have hlt1 : ((j + 1 : ℕ) : ℕ∞) < decompStopTime 𝒮 f S :=
    lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self (j + 1))) hstop
  have hlt0 : (j : ℕ∞) < decompStopTime 𝒮 f S :=
    lt_trans (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self j)) hlt1
  have hL1 : PropertyL 𝒮 S (j + 1) := propertyL_of_lt_decompStopTime hlt1
  have hgood : IsUpDownNode 𝒮 S j ∨ delta S j = 0 := by
    rcases node_four_way_classification hS j with hud | hfl | hI | hII
    · exact Or.inl hud
    · exact Or.inr (hfl.2 S (self_mem_condSpace hS j))
    · by_cases hd : delta S j = 0
      · exact Or.inr hd
      · exact absurd (Or.inr (Or.inr ⟨j, rfl, hI, hd⟩))
          (not_decompBadAt_of_lt_decompStopTime hlt1)
    · exact absurd (propertyL_of_lt_decompStopTime hlt0) (not_propertyL_of_typeII hII)
  exact decompPortfolio_step_bound hf_na hS hδ hlt1.le hL1 hgood

/-- Constructive nondecreasing compensator `A_i(S)` for the supermartingale decomposition of `f`. -/
noncomputable def decompCompensator (𝒮 : TrajectorySpace) (f : ℕ → (ℕ → ℝ) → ℝ)
    (δ : ℕ → ℝ) (i : ℕ) (S : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range i,
    max (f j S - f (j + 1) S + decompPortfolio 𝒮 f δ j S * delta S j + δ j) 0

@[simp]
lemma decompCompensator_zero (𝒮 : TrajectorySpace) (f : ℕ → (ℕ → ℝ) → ℝ)
    (δ : ℕ → ℝ) (S : ℕ → ℝ) :
    decompCompensator 𝒮 f δ 0 S = 0 := by
  simp [decompCompensator]

lemma monotone_decompCompensator (𝒮 : TrajectorySpace) (f : ℕ → (ℕ → ℝ) → ℝ)
    (δ : ℕ → ℝ) (S : ℕ → ℝ) :
    Monotone (fun i ↦ decompCompensator 𝒮 f δ i S) := by
  intro i₁ i₂ hle
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle)
    fun j _ _ ↦ le_max_right _ _

lemma isNonAnticipativeSeq_decompCompensator {𝒮 : TrajectorySpace} {f : ℕ → (ℕ → ℝ) → ℝ}
    (hf_na : IsNonAnticipativeSeq 𝒮 f) (δ : ℕ → ℝ) :
    IsNonAnticipativeSeq 𝒮 (decompCompensator 𝒮 f δ) := by
  intro i S hS T hT
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < i := Finset.mem_range.mp hj
  have hTj : T ∈ condSpace 𝒮 S j := condSpace_mono hj_lt.le hT
  have hTj1 : T ∈ condSpace 𝒮 S (j + 1) := condSpace_mono (Nat.succ_le_of_lt hj_lt) hT
  have hf_j : f j T = f j S := hf_na j S hS T hTj
  have hf_j1 : f (j + 1) T = f (j + 1) S := hf_na (j + 1) S hS T hTj1
  have hH_j : decompPortfolio 𝒮 f δ j T = decompPortfolio 𝒮 f δ j S :=
    isNonAnticipativeSeq_decompPortfolio 𝒮 f δ j S hS T hTj
  have hd_j : delta T j = delta S j := by
    rw [delta_def, delta_def, hT.2 (j + 1) (Nat.succ_le_of_lt hj_lt), hT.2 j hj_lt.le]
  rw [hf_j, hf_j1, hH_j, hd_j]

lemma decomp_eq_of_decompStopTime_eq_top {𝒮 : TrajectorySpace} {f : ℕ → (ℕ → ℝ) → ℝ}
    {δ : ℕ → ℝ} {S : ℕ → ℝ} (hf_na : IsNonAnticipativeSeq 𝒮 f) (hδ : ∀ j, 0 < δ j)
    (hS : S ∈ 𝒮) (htop : decompStopTime 𝒮 f S = ⊤) (i : ℕ) :
    f i S = f 0 S + (∑ j ∈ Finset.range i, decompPortfolio 𝒮 f δ j S * delta S j) -
      decompCompensator 𝒮 f δ i S + ∑ j ∈ Finset.range i, δ j := by
  have hA : decompCompensator 𝒮 f δ i S =
      ∑ j ∈ Finset.range i,
        (f j S - f (j + 1) S + decompPortfolio 𝒮 f δ j S * delta S j + δ j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hstep := decompPortfolio_step_bound_of_two_le hf_na hS (hδ j) (htop ▸ le_top)
    exact max_eq_left (by linarith)
  have htel : ∑ j ∈ Finset.range i, (f j S - f (j + 1) S) = f 0 S - f i S := by
    have h := Finset.sum_range_sub (fun j ↦ f j S) i
    have hneg : ∑ j ∈ Finset.range i, (f j S - f (j + 1) S) =
        -(∑ j ∈ Finset.range i, (f (j + 1) S - f j S)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  rw [hA, Finset.sum_add_distrib, Finset.sum_add_distrib, htel]
  ring

/-- Converse of the supermartingale decomposition theorem: admitting `δ`-error decompositions
outside a fixed `Ī`-null set for every positive sequence `δ` implies `f` is a supermartingale. -/
theorem isSupermartingale_of_decomposition {𝒮 : TrajectorySpace} {f : ℕ → (ℕ → ℝ) → ℝ}
    (hf : IsNonAnticipativeSeq 𝒮 f)
    (hdec : ∃ Nf : Set (ℕ → ℝ), IsNullSet 𝒮 Nf ∧
      ∀ δ : ℕ → ℝ, (∀ j, 0 < δ j) → ∃ H A : ℕ → (ℕ → ℝ) → ℝ,
        IsNonAnticipativeSeq 𝒮 H ∧ IsNonAnticipativeSeq 𝒮 A ∧
        (∀ S ∈ 𝒮, Monotone (fun i ↦ A i S)) ∧ (∀ S ∈ 𝒮, A 0 S = 0) ∧
        ∀ S ∈ 𝒮.carrier \ Nf, ∀ i : ℕ, f i S = f 0 S +
          (∑ j ∈ Finset.range i, H j S * delta S j) - A i S + (∑ j ∈ Finset.range i, δ j)) :
    IsSupermartingale 𝒮 (fun j S ↦ (f j S : EReal)) := by
  refine ⟨fun j S hS T hT ↦ congrArg Real.toEReal (hf j S hS T hT), fun j ↦ ?_⟩
  rcases hdec with ⟨Nf, hNf, hfor⟩
  refine holdsAE_mono (fun S hS hcond_null ↦ ?_) (holdsAE_isCondNullSet_of_isNullSet hNf j)
  suffices hforall : ∀ ε : ℝ, 0 < ε →
      overlineSigma 𝒮 j (fun T ↦ (f (j + 1) T : EReal)) S ≤ ((f j S + ε : ℝ) : EReal) by
    induction hval : overlineSigma 𝒮 j (fun T ↦ (f (j + 1) T : EReal)) S with
    | bot => exact bot_le
    | top => exact absurd (hval ▸ hforall 1 zero_lt_one) (not_le_of_gt (EReal.coe_lt_top _))
    | coe r =>
      rw [EReal.coe_le_coe_iff]
      by_contra hgt
      have hstep := hforall ((r - f j S) / 2) (by linarith)
      rw [hval, EReal.coe_le_coe_iff] at hstep
      linarith
  intro ε hε
  obtain ⟨H, A, hH, _, hA_mono, _, hrep⟩ := hfor (fun _ ↦ ε) (fun _ ↦ hε)
  have hcond_ae : HoldsCondAE 𝒮 S j
      (fun T ↦ (f (j + 1) T : EReal) ≤ (portfolioVal (f j S + ε) H j (j + 1) T : EReal)) := by
    rw [holdsCondAE_def]
    refine isCondNullSet_subset ?_ hcond_null
    rintro T ⟨⟨hT, hnle⟩, _⟩
    by_contra hnot
    apply hnle
    have hrep1 := hrep T ⟨hT.1, hnot⟩ (j + 1)
    have hrep0 := hrep T ⟨hT.1, hnot⟩ j
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at hrep1
    have hA_le : A j T ≤ A (j + 1) T := hA_mono T hT.1 (Nat.le_succ j)
    have hfT : f j T = f j S := hf j S hS T hT
    rw [portfolioVal_succ _ _ le_rfl T, portfolioVal_self, EReal.coe_le_coe_iff]
    linarith
  exact (overlineSigma_mono_of_condAE_le hcond_ae).trans
    (overlineSigma_le_of_portfolioVal (hH.isCondPortfolio S j) fun _ _ ↦ le_rfl)

/-- Trajectorial supermartingale decomposition characterization under `AssumptionLAE 𝒮`. -/
theorem supermartingale_decomposition_iff {𝒮 : TrajectorySpace} (hLAE : AssumptionLAE 𝒮)
    {f : ℕ → (ℕ → ℝ) → ℝ} (hf : IsNonAnticipativeSeq 𝒮 f) :
    IsSupermartingale 𝒮 (fun j S ↦ (f j S : EReal)) ↔ ∃ Nf : Set (ℕ → ℝ), IsNullSet 𝒮 Nf ∧
      ∀ δ : ℕ → ℝ, (∀ j, 0 < δ j) → ∃ H A : ℕ → (ℕ → ℝ) → ℝ,
        IsNonAnticipativeSeq 𝒮 H ∧ IsNonAnticipativeSeq 𝒮 A ∧
        (∀ S ∈ 𝒮, Monotone (fun i ↦ A i S)) ∧ (∀ S ∈ 𝒮, A 0 S = 0) ∧
        ∀ S ∈ 𝒮.carrier \ Nf, ∀ i : ℕ, f i S = f 0 S +
          (∑ j ∈ Finset.range i, H j S * delta S j) - A i S + (∑ j ∈ Finset.range i, δ j) := by
  refine ⟨fun hsup ↦ ?_, isSupermartingale_of_decomposition hf⟩
  refine ⟨{S ∈ 𝒮 | decompStopTime 𝒮 f S < ⊤}, isNullSet_decompStopTime_lt_top hLAE hsup,
    fun δ hδ ↦ ⟨decompPortfolio 𝒮 f δ, decompCompensator 𝒮 f δ,
      isNonAnticipativeSeq_decompPortfolio 𝒮 f δ,
      isNonAnticipativeSeq_decompCompensator hf δ,
      fun S _ ↦ monotone_decompCompensator 𝒮 f δ S,
      fun S _ ↦ decompCompensator_zero 𝒮 f δ S,
      fun S ⟨hS, hnot⟩ i ↦ decomp_eq_of_decompStopTime_eq_top hf hδ hS
        (top_unique (le_of_not_gt fun hlt ↦ hnot ⟨hS, hlt⟩)) i⟩⟩

end Papers.arxiv_2312_14445
