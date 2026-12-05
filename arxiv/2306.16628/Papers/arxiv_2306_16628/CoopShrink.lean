module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ge Chen, Yongyuan Yu, "Convergence Analysis
   and Strategy Control of Evolutionary Games with Imitation Rule on Toroidal Grid: A Full
   Version", arXiv:2306.16628v1, https://arxiv.org/abs/2306.16628v1. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_16628/README.md.
-/

public import Papers.arxiv_2306_16628.GreedyControl

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.Fin.Basic

/-!
# Rectangular Constant-Cooperation Configurations and Cooperator-Shrinking Reduction (Steps 1–4)

This module formalizes constant-cooperation initial configurations (`fixedCoopInitConfig`,
`rectAllDConfig`), admissible rectangular cooperation side-length margins (`IsValidCoopRect`) and
their equivariance under toroidal grid symmetries, and Steps 1–4 of the rectangular cooperation
control proof establishing uniform finite-time reachability of `{rectAllDConfig i₀ N₁ j₀ M₁, allC}`
under $F$-CEG.

## Main declarations

* `Papers.arxiv_2306_16628.fixedCoopInitConfig`, `Papers.arxiv_2306_16628.rectAllDConfig`,
  `Papers.arxiv_2306_16628.IsValidCoopRect`: constant-cooperation initial states and admissible
  rectangular margin conditions.
* `Papers.arxiv_2306_16628.cyclicRect_map_translate`,
  `Papers.arxiv_2306_16628.cyclicRect_map_negFst`,
  `Papers.arxiv_2306_16628.cyclicRect_map_negSnd`,
  `Papers.arxiv_2306_16628.cyclicRect_map_swap`: equivariance of `SimpleGraph.cyclicRect` under
  translations, coordinate reflections, and axis swaps.
* `Papers.arxiv_2306_16628.exists_coopShrink_step2`,
  `Papers.arxiv_2306_16628.exists_coopShrink_step3`,
  `Papers.arxiv_2306_16628.exists_coopShrink_step4`,
  `Papers.arxiv_2306_16628.finiteTimeReachable_rectAllD_or_allC`: two-step cooperator-shrinking
  reductions and uniform finite-time reachability of `{rectAllDConfig i₀ N₁ j₀ M₁, allC N M}`.

## Source correspondence

* `main.tex` (`arXiv:2306.16628v1`): Section IV and Section IV.A (`\label{proof_mr3}`,
  `\label{mr3_1}`–`\label{mr3_13}`,
  Steps 1–4).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_16628

open Finset Function
open scoped SimpleGraph

/-! ### 1. Constant-Cooperation Configurations and Rectangular Symmetry Equivariance -/

section RectConfigsAndSymmetries

/-- Initial strategy configuration in which vertices in `F` cooperate and all others defect. -/
def fixedCoopInitConfig {N M : ℕ} (F : Finset (Fin N × Fin M)) : StrategyConfig N M :=
  fun u ↦ if u ∈ F then Strategy.C else Strategy.D

/-- Definitional unfolding of `fixedCoopInitConfig`. -/
theorem fixedCoopInitConfig_def {N M : ℕ} (F : Finset (Fin N × Fin M)) :
    fixedCoopInitConfig F = fun u ↦ if u ∈ F then Strategy.C else Strategy.D := by rfl

/-- Pointwise evaluation of `fixedCoopInitConfig`. -/
@[simp, grind =] theorem fixedCoopInitConfig_apply {N M : ℕ} (F : Finset (Fin N × Fin M))
    (u : Fin N × Fin M) :
    fixedCoopInitConfig F u = if u ∈ F then Strategy.C else Strategy.D := by rfl

/-- Vertices in `F` cooperate in `fixedCoopInitConfig F`. -/
theorem fixedCoopInitConfig_of_mem {N M : ℕ} {F : Finset (Fin N × Fin M)} {u : Fin N × Fin M}
    (hu : u ∈ F) : fixedCoopInitConfig F u = Strategy.C := by
  rw [fixedCoopInitConfig_apply, ite_eq_left hu]

/-- Vertices outside `F` defect in `fixedCoopInitConfig F`. -/
theorem fixedCoopInitConfig_of_notMem {N M : ℕ} {F : Finset (Fin N × Fin M)} {u : Fin N × Fin M}
    (hu : u ∉ F) : fixedCoopInitConfig F u = Strategy.D := by
  rw [fixedCoopInitConfig_apply, ite_eq_right hu]

/-- The number of cooperators in `fixedCoopInitConfig F` equals `F.card`. -/
@[simp, grind =] theorem coopCount_fixedCoopInitConfig {N M : ℕ} (F : Finset (Fin N × Fin M)) :
    coopCount (fixedCoopInitConfig F) = F.card := by
  rw [coopCount_def]; congr 1; ext u; simp [fixedCoopInitConfig_apply]

/-- Reference configuration $S^*$ in which `cyclicRect i₀ N₁ j₀ M₁` cooperates and others defect. -/
abbrev rectAllDConfig {N M : ℕ} (i₀ : Fin N) (N₁ : ℕ) (j₀ : Fin M) (M₁ : ℕ) : StrategyConfig N M :=
  fixedCoopInitConfig (SimpleGraph.cyclicRect i₀ N₁ j₀ M₁)

/-- Definitional unfolding of `rectAllDConfig`. -/
theorem rectAllDConfig_def {N M : ℕ} (i₀ : Fin N) (N₁ : ℕ) (j₀ : Fin M) (M₁ : ℕ) :
    rectAllDConfig i₀ N₁ j₀ M₁ = fixedCoopInitConfig (SimpleGraph.cyclicRect i₀ N₁ j₀ M₁) := by rfl

/-- Pointwise evaluation of `rectAllDConfig`. -/
@[grind =] theorem rectAllDConfig_apply {N M : ℕ} (i₀ : Fin N) (N₁ : ℕ) (j₀ : Fin M) (M₁ : ℕ)
    (u : Fin N × Fin M) : rectAllDConfig i₀ N₁ j₀ M₁ u =
      if u ∈ SimpleGraph.cyclicRect i₀ N₁ j₀ M₁ then Strategy.C else Strategy.D := by rfl

/-- Admissible side lengths $N_1 \in [2, N - 3] \cup \{N\}$, $M_1 \in [2, M - 3] \cup \{M\}$. -/
def IsValidCoopRect (N M N₁ M₁ : ℕ) : Prop :=
  ((2 ≤ N₁ ∧ N₁ ≤ N - 3) ∨ N₁ = N) ∧ ((2 ≤ M₁ ∧ M₁ ≤ M - 3) ∨ M₁ = M)

/-- Definitional unfolding of `IsValidCoopRect`. -/
theorem isValidCoopRect_def (N M N₁ M₁ : ℕ) : IsValidCoopRect N M N₁ M₁ ↔
    ((2 ≤ N₁ ∧ N₁ ≤ N - 3) ∨ N₁ = N) ∧ ((2 ≤ M₁ ∧ M₁ ≤ M - 3) ∨ M₁ = M) := by rfl

/-- Characterization of `IsValidCoopRect`. -/
@[simp, grind =] theorem isValidCoopRect_iff {N M N₁ M₁ : ℕ} : IsValidCoopRect N M N₁ M₁ ↔
    ((2 ≤ N₁ ∧ N₁ ≤ N - 3) ∨ N₁ = N) ∧ ((2 ≤ M₁ ∧ M₁ ≤ M - 3) ∨ M₁ = M) := by rfl

/-- Symmetry of `IsValidCoopRect` under swapping the two grid axes. -/
theorem isValidCoopRect_swap {N M N₁ M₁ : ℕ} (h : IsValidCoopRect N M N₁ M₁) :
    IsValidCoopRect M N M₁ N₁ := ⟨h.2, h.1⟩

private lemma isValidCoopRect_bounds {N M N₁ M₁ : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    (h : IsValidCoopRect N M N₁ M₁) :
    2 ≤ N₁ ∧ N₁ ≤ N ∧ (N₁ ≤ N - 3 ∨ N₁ = N) ∧ 2 ≤ M₁ ∧ M₁ ≤ M ∧ (M₁ ≤ M - 3 ∨ M₁ = M) := by
  rw [isValidCoopRect_iff] at h; rcases h with ⟨⟨_, _⟩ | rfl, ⟨_, _⟩ | rfl⟩ <;>
    refine ⟨by omega, by omega, ?_, by omega, by omega, ?_⟩ <;> omega

private lemma cyclicInterval_map_addRight {N : ℕ} [NeZero N] (i₀ d : Fin N) {L : ℕ} (hL : L ≤ N) :
    (SimpleGraph.cyclicInterval i₀ L).map (Equiv.addRight d).toEmbedding =
      SimpleGraph.cyclicInterval (i₀ + d) L := by
  ext x; rw [Finset.mem_map_equiv]
  simp only [Equiv.addRight_symm, Equiv.coe_addRight, SimpleGraph.mem_cyclicInterval hL]
  rw [show x + -d - i₀ = x - (i₀ + d) by abel]

private lemma cyclicInterval_map_neg {N : ℕ} [NeZero N] (i₀ : Fin N) {L : ℕ} (hL1 : 1 ≤ L)
    (hLN : L ≤ N) : (SimpleGraph.cyclicInterval i₀ L).map (Equiv.neg (Fin N)).toEmbedding =
      SimpleGraph.cyclicInterval (-(i₀ + ⟨L - 1, by omega⟩)) L := by
  ext x; rw [Finset.mem_map_equiv]
  simp only [Equiv.neg_symm, Equiv.neg_apply, SimpleGraph.mem_cyclicInterval hLN]
  set c : Fin N := ⟨L - 1, by omega⟩; set a : Fin N := x - -(i₀ + c); set b : Fin N := -x - i₀
  have hval : (a.val + b.val) % N = L - 1 := by
    have hc := congrArg Fin.val (show a + b = c by simp [a, b]; abel); rwa [Fin.val_add] at hc
  have haN := a.isLt; have hbN := b.isLt
  by_cases hsum : a.val + b.val < N
  · rw [Nat.mod_eq_of_lt hsum] at hval; omega
  · rw [(Nat.mod_eq_sub_mod (not_lt.mp hsum)).trans (Nat.mod_eq_of_lt (by omega))] at hval; omega

/-- Translation equivariance of `SimpleGraph.cyclicRect`. -/
theorem cyclicRect_map_translate {N M : ℕ} [NeZero N] [NeZero M] (i₀ dx : Fin N) {N₁ : ℕ}
    (hN₁ : N₁ ≤ N) (j₀ dy : Fin M) {M₁ : ℕ} (hM₁ : M₁ ≤ M) :
    (SimpleGraph.cyclicRect i₀ N₁ j₀ M₁).map
      (SimpleGraph.toroidalGridTranslateIso N M dx dy).toEquiv.toEmbedding =
      SimpleGraph.cyclicRect (i₀ + dx) N₁ (j₀ + dy) M₁ := by
  ext ⟨x, y⟩; rw [Finset.mem_map_equiv, SimpleGraph.cyclicRect_def, SimpleGraph.cyclicRect_def,
    mem_product, mem_product, ← cyclicInterval_map_addRight i₀ dx hN₁,
    ← cyclicInterval_map_addRight j₀ dy hM₁, Finset.mem_map_equiv, Finset.mem_map_equiv]
  change ((SimpleGraph.toroidalGridTranslateIso N M dx dy).symm (x, y)).1 ∈ _ ∧
    ((SimpleGraph.toroidalGridTranslateIso N M dx dy).symm (x, y)).2 ∈ _ ↔ _
  rw [SimpleGraph.toroidalGridTranslateIso_symm_apply]; simp [sub_eq_add_neg]

/-- First-coordinate reflection equivariance of `SimpleGraph.cyclicRect`. -/
theorem cyclicRect_map_negFst {N M : ℕ} [NeZero N] (i₀ : Fin N) {N₁ : ℕ} (hN₁_lo : 1 ≤ N₁)
    (hN₁_hi : N₁ ≤ N) (j₀ : Fin M) (M₁ : ℕ) : (SimpleGraph.cyclicRect i₀ N₁ j₀ M₁).map
      (SimpleGraph.toroidalGridNegFstIso N M).toEquiv.toEmbedding =
      SimpleGraph.cyclicRect (-(i₀ + ⟨N₁ - 1, by omega⟩)) N₁ j₀ M₁ := by
  ext ⟨x, y⟩; rw [Finset.mem_map_equiv, SimpleGraph.cyclicRect_def, SimpleGraph.cyclicRect_def,
    mem_product, mem_product, ← cyclicInterval_map_neg i₀ hN₁_lo hN₁_hi, Finset.mem_map_equiv]
  change ((SimpleGraph.toroidalGridNegFstIso N M).symm (x, y)).1 ∈ _ ∧
    ((SimpleGraph.toroidalGridNegFstIso N M).symm (x, y)).2 ∈ _ ↔ _
  rw [SimpleGraph.toroidalGridNegFstIso_symm_apply]; rfl

/-- Second-coordinate reflection equivariance of `SimpleGraph.cyclicRect`. -/
theorem cyclicRect_map_negSnd {N M : ℕ} [NeZero M] (i₀ : Fin N) (N₁ : ℕ) (j₀ : Fin M) {M₁ : ℕ}
    (hM₁_lo : 1 ≤ M₁) (hM₁_hi : M₁ ≤ M) : (SimpleGraph.cyclicRect i₀ N₁ j₀ M₁).map
      (SimpleGraph.toroidalGridNegSndIso N M).toEquiv.toEmbedding =
      SimpleGraph.cyclicRect i₀ N₁ (-(j₀ + ⟨M₁ - 1, by omega⟩)) M₁ := by
  ext ⟨x, y⟩; rw [Finset.mem_map_equiv, SimpleGraph.cyclicRect_def, SimpleGraph.cyclicRect_def,
    mem_product, mem_product, ← cyclicInterval_map_neg j₀ hM₁_lo hM₁_hi, Finset.mem_map_equiv]
  change ((SimpleGraph.toroidalGridNegSndIso N M).symm (x, y)).1 ∈ _ ∧
    ((SimpleGraph.toroidalGridNegSndIso N M).symm (x, y)).2 ∈ _ ↔ _
  rw [SimpleGraph.toroidalGridNegSndIso_symm_apply]; rfl

/-- Axis-swap equivariance of `SimpleGraph.cyclicRect`. -/
theorem cyclicRect_map_swap {N M : ℕ} (i₀ : Fin N) (N₁ : ℕ) (j₀ : Fin M) (M₁ : ℕ) :
    (SimpleGraph.cyclicRect i₀ N₁ j₀ M₁).map
      (SimpleGraph.toroidalGridSwapIso N M).toEquiv.toEmbedding =
      SimpleGraph.cyclicRect j₀ M₁ i₀ N₁ := by
  ext ⟨x, y⟩; rw [Finset.mem_map_equiv, SimpleGraph.cyclicRect_def, SimpleGraph.cyclicRect_def,
    mem_product, mem_product]
  change ((SimpleGraph.toroidalGridSwapIso N M).symm (x, y)).1 ∈ _ ∧
    ((SimpleGraph.toroidalGridSwapIso N M).symm (x, y)).2 ∈ _ ↔ _
  rw [SimpleGraph.toroidalGridSwapIso_symm_apply]; exact and_comm

end RectConfigsAndSymmetries

/-! ### 2. Cooperator-Shrinking Reduction to `{rectAllDConfig, allC}` (Steps 1–4) -/

section CoopShrinkSteps

private lemma fin_one_add_one {n : ℕ} [NeZero n] : (1 : Fin n) + 1 = 2 := by
  apply Fin.ext; simp only [Fin.val_add, Fin.val_one', Nat.mod_add_mod]; rw [Nat.add_mod_mod]; rfl

private def PreservesValidRect {N M N' M' : ℕ}
    (φ : SimpleGraph.toroidalGridGraph N M ≃g SimpleGraph.toroidalGridGraph N' M') : Prop :=
  5 ≤ N' ∧ 5 ≤ M' ∧ ∀ (i₀ : Fin N) (N₁ : ℕ) (j₀ : Fin M) (M₁ : ℕ), IsValidCoopRect N M N₁ M₁ →
    ∃ (i'₀ : Fin N') (N'₁ : ℕ) (j'₀ : Fin M') (M'₁ : ℕ), IsValidCoopRect N' M' N'₁ M'₁ ∧
      (SimpleGraph.cyclicRect i₀ N₁ j₀ M₁).map φ.toEquiv.toEmbedding =
        SimpleGraph.cyclicRect i'₀ N'₁ j'₀ M'₁

private lemma preservesValidRect_trans {N₁ M₁ N₂ M₂ N₃ M₃ : ℕ}
    {φ₁ : SimpleGraph.toroidalGridGraph N₁ M₁ ≃g SimpleGraph.toroidalGridGraph N₂ M₂}
    {φ₂ : SimpleGraph.toroidalGridGraph N₂ M₂ ≃g SimpleGraph.toroidalGridGraph N₃ M₃}
    (h₁ : PreservesValidRect φ₁) (h₂ : PreservesValidRect φ₂) :
    PreservesValidRect (φ₁.trans φ₂) := ⟨h₂.1, h₂.2.1, fun i₀ a j₀ b hrect ↦ by
  obtain ⟨i₁, a₁, j₁, b₁, hrect₁, heq₁⟩ := h₁.2.2 i₀ a j₀ b hrect
  obtain ⟨i₂, a₂, j₂, b₂, hrect₂, heq₂⟩ := h₂.2.2 i₁ a₁ j₁ b₁ hrect₁
  exact ⟨i₂, a₂, j₂, b₂, hrect₂, by rw [← heq₂, ← heq₁, Finset.map_map]; rfl⟩⟩

private lemma exists_unit_iso_rect {N M : ℕ} [NeZero N] [NeZero M] (hN : 5 ≤ N) (hM : 5 ≤ M)
    (x : Fin N) (hx : SimpleGraph.cycleStep' 0 x) (y : Fin M) (hy : SimpleGraph.cycleStep' 0 y) :
    ∃ γ : SimpleGraph.toroidalGridGraph N M ≃g SimpleGraph.toroidalGridGraph N M,
      PreservesValidRect γ ∧ γ (0, 0) = (0, 0) ∧ γ (0, y) = (0, 1) ∧ γ (x, 0) = (1, 0) := by
  have hrefl : PreservesValidRect (SimpleGraph.Iso.refl :
      SimpleGraph.toroidalGridGraph N M ≃g SimpleGraph.toroidalGridGraph N M) :=
    ⟨hN, hM, fun i₀ N₁ j₀ M₁ h ↦ ⟨i₀, N₁, j₀, M₁, h, Finset.map_refl⟩⟩
  have hneg1 : PreservesValidRect (SimpleGraph.toroidalGridNegFstIso N M) :=
    ⟨hN, hM, fun i₀ N₁ j₀ M₁ h ↦ by
      have hb := isValidCoopRect_bounds (by omega) (by omega) h
      exact ⟨_, N₁, j₀, M₁, h, cyclicRect_map_negFst i₀ (by omega) hb.2.1 j₀ M₁⟩⟩
  have hneg2 : PreservesValidRect (SimpleGraph.toroidalGridNegSndIso N M) :=
    ⟨hN, hM, fun i₀ N₁ j₀ M₁ h ↦ by
      have hb := isValidCoopRect_bounds (by omega) (by omega) h
      exact ⟨i₀, N₁, _, M₁, h, cyclicRect_map_negSnd i₀ N₁ j₀ (by omega) hb.2.2.2.2.1⟩⟩
  rw [SimpleGraph.cycleStep_iff_eq_add_or_sub, zero_add, zero_sub] at hx hy
  rcases hx.2 with rfl | rfl <;> rcases hy.2 with rfl | rfl
  exacts [⟨SimpleGraph.Iso.refl, hrefl, rfl, rfl, rfl⟩,
    ⟨_, hneg2, by simp, by simp, by simp⟩,
    ⟨_, hneg1, by simp, by simp, by simp⟩,
    ⟨_, preservesValidRect_trans hneg1 hneg2, by simp, by simp, by simp⟩]

private lemma hasTwoStepReduce_of_orth_frame {pm : PayoffMatrix} {N M : ℕ} (hN : 5 ≤ N) (hM : 5 ≤ M)
    {i₀ : Fin N} {N₁ : ℕ} {j₀ : Fin M} {M₁ : ℕ} (hrect : IsValidCoopRect N M N₁ M₁)
    {S : StrategyConfig N M} (hfix : IsGreedyFixed pm (SimpleGraph.cyclicRect i₀ N₁ j₀ M₁) S)
    (hFC : ∀ z ∈ SimpleGraph.cyclicRect i₀ N₁ j₀ M₁, S z = Strategy.C) {u v w : Fin N × Fin M}
    (huF : u ∉ SimpleGraph.cyclicRect i₀ N₁ j₀ M₁) (huC : S u = Strategy.C)
    (huv : (SimpleGraph.toroidalGridGraph N M).Adj u v) (hvD : S v = Strategy.D)
    (huw : (SimpleGraph.toroidalGridGraph N M).Adj u w) (hwC : S w = Strategy.C)
    (hvw : v.1 ≠ w.1 ∧ v.2 ≠ w.2)
    (hbody : ∀ {N' M' : ℕ} [NeZero N'] [NeZero M'] (_ : 5 ≤ N') (_ : 5 ≤ M')
      {i'₀ : Fin N'} {N'₁ : ℕ} {j'₀ : Fin M'} {M'₁ : ℕ} (_ : IsValidCoopRect N' M' N'₁ M'₁)
      {S' : StrategyConfig N' M'},
      IsGreedyFixed pm (SimpleGraph.cyclicRect i'₀ N'₁ j'₀ M'₁) S' →
      (∀ z ∈ SimpleGraph.cyclicRect i'₀ N'₁ j'₀ M'₁, S' z = Strategy.C) →
      (0, 0) ∉ SimpleGraph.cyclicRect i'₀ N'₁ j'₀ M'₁ →
      ((1, 0) ∉ SimpleGraph.cyclicRect i'₀ N'₁ j'₀ M'₁ ↔
        w ∉ SimpleGraph.cyclicRect i₀ N₁ j₀ M₁) →
      S' (0, 0) = Strategy.C → S' (0, 1) = Strategy.D → S' (1, 0) = Strategy.C →
      coopNeighborCount S' (0, 0) = coopNeighborCount S u →
      HasTwoStepReduce pm (SimpleGraph.cyclicRect i'₀ N'₁ j'₀ M'₁) S') :
    HasTwoStepReduce pm (SimpleGraph.cyclicRect i₀ N₁ j₀ M₁) S := by
  let : NeZero N := ⟨by omega⟩; let : NeZero M := ⟨by omega⟩
  let τ := SimpleGraph.toroidalGridTranslateIso N M (-u.1) (-u.2)
  have hτ_p : PreservesValidRect τ := ⟨hN, hM, fun a b c d h ↦ by
    have hb := isValidCoopRect_bounds (by omega) (by omega) h
    exact ⟨_, b, _, d, h, cyclicRect_map_translate a _ hb.2.1 c _ hb.2.2.2.2.1⟩⟩
  have huv' := τ.map_rel_iff.mpr huv; have huw' := τ.map_rel_iff.mpr huw
  have huτ : τ u = (0, 0) :=
    (SimpleGraph.toroidalGridTranslateIso_apply N M (-u.1) (-u.2) u).trans
      (Prod.ext (add_neg_cancel u.1) (add_neg_cancel u.2))
  rw [huτ, SimpleGraph.toroidalGridGraph_adj] at huv' huw'
  obtain ⟨N', M', _, _, φ, hφp, hu0, hv0, hw0⟩ :
      ∃ N' M' : ℕ, ∃ _ : NeZero N', ∃ _ : NeZero M',
        ∃ φ : SimpleGraph.toroidalGridGraph N M ≃g SimpleGraph.toroidalGridGraph N' M',
          PreservesValidRect φ ∧ φ u = (0, 0) ∧ φ v = (0, 1) ∧ φ w = (1, 0) := by
    rcases huv' with ⟨hv_s, hv2⟩ | ⟨hv1, hv_s⟩
    · rcases huw' with ⟨_, hw2⟩ | ⟨hw1, hw_s⟩
      · dsimp only [τ] at hv2 hw2
        rw [SimpleGraph.toroidalGridTranslateIso_apply] at hv2 hw2
        exact absurd (add_right_cancel (hv2.symm.trans hw2)) hvw.2
      · obtain ⟨γ, hγp, hγ0, hγv, hγw⟩ := exists_unit_iso_rect hM hN (τ w).2 hw_s (τ v).1 hv_s
        have hv_eq : τ v = ((τ v).1, 0) := Prod.ext rfl hv2.symm
        have hw_eq : τ w = (0, (τ w).2) := Prod.ext hw1.symm rfl
        exact ⟨M, N, inferInstance, inferInstance,
          (τ.trans (SimpleGraph.toroidalGridSwapIso N M)).trans γ,
          preservesValidRect_trans (preservesValidRect_trans hτ_p ⟨hM, hN, fun a b c d h ↦
            ⟨c, d, a, b, isValidCoopRect_swap h, cyclicRect_map_swap a b c d⟩⟩) hγp,
          by simp [huτ, hγ0],
          by rw [RelIso.trans_apply, RelIso.trans_apply, hv_eq,
                 SimpleGraph.toroidalGridSwapIso_apply, hγv],
          by rw [RelIso.trans_apply, RelIso.trans_apply, hw_eq,
                 SimpleGraph.toroidalGridSwapIso_apply, hγw]⟩
    · rcases huw' with ⟨hw_s, hw2⟩ | ⟨hw1, _⟩
      · obtain ⟨γ, hγp, hγ0, hγv, hγw⟩ := exists_unit_iso_rect hN hM (τ w).1 hw_s (τ v).2 hv_s
        have hv_eq : τ v = (0, (τ v).2) := Prod.ext hv1.symm rfl
        have hw_eq : τ w = ((τ w).1, 0) := Prod.ext rfl hw2.symm
        exact ⟨N, M, inferInstance, inferInstance, τ.trans γ, preservesValidRect_trans hτ_p hγp,
          by rw [RelIso.trans_apply, huτ, hγ0], by rw [RelIso.trans_apply, hv_eq, hγv],
          by rw [RelIso.trans_apply, hw_eq, hγw]⟩
      · dsimp only [τ] at hv1 hw1
        rw [SimpleGraph.toroidalGridTranslateIso_apply] at hv1 hw1
        exact absurd (add_right_cancel (hv1.symm.trans hw1)) hvw.1
  obtain ⟨i'₀, N'₁, j'₀, M'₁, hrect', hFmap⟩ := hφp.2.2 i₀ N₁ j₀ M₁ hrect
  refine exists_twoStep_reduce_of_iso φ ?_; rw [hFmap]
  exact hbody hφp.1 hφp.2.1 hrect'
    (hFmap ▸ (isGreedyFixed_map_iso pm (by omega) (by omega) φ _ S).mpr hfix)
    (fun z hz ↦ hFC _ (Finset.mem_map_equiv.mp (hFmap ▸ hz)))
    (by rw [← hFmap, notMem_map_iso_iff, ← hu0, φ.symm_apply_apply]; exact huF)
    (by rw [← hFmap, notMem_map_iso_iff, ← hw0, φ.symm_apply_apply])
    (by simp [← hu0, huC]) (by simp [← hv0, hvD]) (by simp [← hw0, hwC])
    (by rw [coopNeighborCount_comp_iso_symm φ, ← hu0, φ.symm_apply_apply])

private lemma adj00_01 {N M : ℕ} [NeZero N] [NeZero M] (hM : 3 ≤ M) :
    (SimpleGraph.toroidalGridGraph N M).Adj (0, 0) (0, 1) :=
  Or.inr ⟨rfl, by simpa using SimpleGraph.cycleStep_add_one (by omega : 2 ≤ M) (0 : Fin M)⟩
private lemma adj01_11 {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) :
    (SimpleGraph.toroidalGridGraph N M).Adj (0, 1) (1, 1) :=
  Or.inl ⟨by simpa using SimpleGraph.cycleStep_add_one (by omega : 2 ≤ N) (0 : Fin N), rfl⟩
private lemma adj01_m11 {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) :
    (SimpleGraph.toroidalGridGraph N M).Adj (0, 1) (-1, 1) :=
  Or.inl ⟨SimpleGraph.cycleStep_sub_one (by omega : 2 ≤ N) (0 : Fin N), rfl⟩
private lemma adj10_11 {N M : ℕ} [NeZero N] [NeZero M] (hM : 3 ≤ M) :
    (SimpleGraph.toroidalGridGraph N M).Adj (1, 0) (1, 1) :=
  Or.inr ⟨rfl, by simpa using SimpleGraph.cycleStep_add_one (by omega : 2 ≤ M) (0 : Fin M)⟩
private lemma adjm10_m11 {N M : ℕ} [NeZero N] [NeZero M] (hM : 3 ≤ M) :
    (SimpleGraph.toroidalGridGraph N M).Adj (-1, 0) (-1, 1) :=
  Or.inr ⟨rfl, by simpa using SimpleGraph.cycleStep_add_one (by omega : 2 ≤ M) (0 : Fin M)⟩
private lemma fin_one_ne_zero {n : ℕ} [NeZero n] (hn : 3 ≤ n) : (1 : Fin n) ≠ 0 := by
  simpa using TauCeti.add_one_ne_self (by omega : 2 ≤ n) (0 : Fin n)
private lemma fin_neg_one_ne_zero {n : ℕ} [NeZero n] (hn : 3 ≤ n) : (-1 : Fin n) ≠ 0 :=
  TauCeti.sub_one_ne_self (by omega : 2 ≤ n) (0 : Fin n)
private lemma fin_one_ne_neg_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) : (1 : Fin n) ≠ -1 := by
  simpa using TauCeti.add_one_ne_sub_one hn 0
private lemma sub_two_ne_self {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a : Fin n) : a - 2 ≠ a := by
  intro h
  have h1 : a + 1 = a - 1 := by
    calc a + 1 = (a - 2) + 1 := congrArg (· + 1) h.symm
      _ = a - 1 := by rw [← fin_one_add_one]; abel
  exact TauCeti.add_one_ne_sub_one hn a h1

private lemma exists_coopShrink_step2_right_notMem {pm : PayoffMatrix} {N M : ℕ} [NeZero N]
    [NeZero M] (hN : 5 ≤ N) (hM : 5 ≤ M) {i₀ : Fin N} {N₁ : ℕ} {j₀ : Fin M} {M₁ : ℕ}
    (hrect : IsValidCoopRect N M N₁ M₁) (hpm : IsConvergentPayoff pm)
    (hdisj : DisjointEdgePayoffs pm) (h2coop : pm.p3 + 3 * pm.p4 < 2 * pm.p1 + 2 * pm.p2)
    {S : StrategyConfig N M} (hfix : IsGreedyFixed pm (SimpleGraph.cyclicRect i₀ N₁ j₀ M₁) S)
    (hFC : ∀ z ∈ SimpleGraph.cyclicRect i₀ N₁ j₀ M₁, S z = Strategy.C)
    (h00F : (0, 0) ∉ SimpleGraph.cyclicRect i₀ N₁ j₀ M₁)
    (h10F : (1, 0) ∉ SimpleGraph.cyclicRect i₀ N₁ j₀ M₁) (h00C : S (0, 0) = Strategy.C)
    (h10C : S (1, 0) = Strategy.C) (hm10C : S (-1, 0) = Strategy.C)
    (h01D : S (0, 1) = Strategy.D) :
    HasTwoStepReduce pm (SimpleGraph.cyclicRect i₀ N₁ j₀ M₁) S := by
  set F := SimpleGraph.cyclicRect i₀ N₁ j₀ M₁
  have ⟨hN3, hM3⟩ : 3 ≤ N ∧ 3 ≤ M := ⟨by omega, by omega⟩
  have hb := isValidCoopRect_bounds (by omega) (by omega) hrect
  have hnotD : ∀ z, S z = Strategy.D → z ∉ F := fun z hz hmem ↦
    Strategy.noConfusion (hz.symm.trans (hFC z hmem))
  have hlt01 := lt_of_disjoint_edge hN3 hM3 hpm hfix hdisj h00F h00C (adj00_01 hM3) h01D
  have hk01_le := defect_coopCount_le_two_of_mixed_le hpm h00C
    (coopNeighborCount_le_three_of_adj_defect hN3 hM3 S (adj00_01 hM3) h01D) h01D hlt01.le
  have ⟨h1N, hm1N⟩ := (⟨fin_one_ne_zero hN3, fin_neg_one_ne_zero hN3⟩ : (1 : Fin N) ≠ 0 ∧ _)
  have ⟨h1m1N, h1M⟩ := (⟨fin_one_ne_neg_one hN3, fin_one_ne_zero hM3⟩ : (1 : Fin N) ≠ -1 ∧ _)
  cases hm11 : S (-1, 1)
  · have h11D : S (1, 1) = Strategy.D := by
      cases h : S (1, 1) <;> [skip; rfl]
      have := three_le_coopNeighborCount_of_mem S (0, 1) (-1, 1) (1, 1) (0, 0)
        (fun e ↦ h1m1N.symm (congrArg Prod.fst e)) (fun e ↦ hm1N (congrArg Prod.fst e))
        (fun e ↦ h1N (congrArg Prod.fst e)) ⟨adj01_m11 hN3, hm11⟩ ⟨adj01_11 hN3, h⟩
        ⟨(adj00_01 hM3).symm, h00C⟩
      omega
    exact twoStep_flip_single_three_hub hN3 hM3 hpm hfix (1, 1) (1, 0) (0, 1) (-1, 1) (0, 0)
      (hnotD _ h11D) h00F (fun h ↦ h1N (congrArg Prod.fst h)) (fun h ↦ h1m1N (congrArg Prod.fst h))
      (fun h ↦ h1N (congrArg Prod.fst h)) (fun h ↦ hm1N (congrArg Prod.fst h))
      (adj10_11 hM3).symm h10C (lt_of_disjoint_edge hN3 hM3 hpm hfix hdisj h10F h10C
        (adj10_11 hM3) h11D) h01D (adj01_11 hN3) (adj01_m11 hN3) (adj00_01 hM3).symm hm11 h00C
  · have hm11_cases : payoff pm S (-1, 1) < payoff pm S (-1, 0) ∨
        ((-1, 0) ∈ F ∧ payoff pm S (-1, 0) < payoff pm S (-1, 1) ∧
          coopNeighborCount S (-1, 0) = 3) := by
      by_cases hm10F : (-1, 0) ∈ F
      · have h2nbr := SimpleGraph.two_le_card_neighborFinset_inter_cyclicRect i₀ N₁ j₀ M₁
          hb.1 hb.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hm10F
        have hsub : insert (0, 0)
            ((SimpleGraph.toroidalGridGraph N M).neighborFinset (-1, 0) ∩ F) ⊆
            ((SimpleGraph.toroidalGridGraph N M).neighborFinset (-1, 0)).filter
              (S · = Strategy.C) := insert_subset_iff.mpr ⟨mem_filter.mpr
          ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr
            (Or.inl ⟨by simpa using SimpleGraph.cycleStep_add_one (by omega : 2 ≤ N) (-1 : Fin N),
              rfl⟩), h00C⟩, fun z hz ↦ mem_filter.mpr
            ⟨(mem_inter.mp hz).1, hFC z (mem_inter.mp hz).2⟩⟩
        have hk_ge3 : 3 ≤ coopNeighborCount S (-1, 0) := by
          rw [coopNeighborCount_def]; have hc := card_le_card hsub
          rw [card_insert_of_notMem (fun h ↦ h00F (mem_inter.mp h).2)] at hc
          exact (Nat.add_le_add_right h2nbr 1).trans hc
        have hk_le3 := coopNeighborCount_le_three_of_adj_defect hN3 hM3 S (adjm10_m11 hM3) hm11
        rcases lt_trichotomy (payoff pm S (-1, 1)) (payoff pm S (-1, 0)) with hlt | heq | hgt
        · exact Or.inl hlt
        · by_cases hkm11 : coopNeighborCount S (-1, 1) ≤ 2
          · exact False.elim (mixed_edge_payoff_ne_of_disjoint hdisj hm10C (by omega) hk_le3 hm11
              (one_le_coopNeighborCount_of_adj_coop S (adjm10_m11 hM3) hm10C) hkm11 heq.symm)
          · exact False.elim ((coop_le_three_lt_defect_ge_three hpm hm10C hk_le3 hm11
              (by omega)).ne heq.symm)
        · exact Or.inr ⟨hm10F, hgt, by omega⟩
      · exact Or.inl (lt_of_disjoint_edge hN3 hM3 hpm hfix hdisj hm10F hm10C (adjm10_m11 hM3) hm11)
    rcases hm11_cases with hlt_m11 | ⟨hm10F, hgt_m11, hkm10_3⟩
    · cases h11 : S (1, 1)
      · exact twoStep_flip_single_three_hub hN3 hM3 hpm hfix (-1, 1) (-1, 0) (0, 1) (1, 1) (0, 0)
          (hnotD _ hm11) h00F (fun h ↦ hm1N (congrArg Prod.fst h))
          (fun h ↦ h1m1N.symm (congrArg Prod.fst h)) (fun h ↦ hm1N (congrArg Prod.fst h))
          (fun h ↦ h1N (congrArg Prod.fst h)) (adjm10_m11 hM3).symm hm10C hlt_m11 h01D
          (adj01_m11 hN3) (adj01_11 hN3) (adj00_01 hM3).symm h11 h00C
      · exact twoStep_flip_pair_three_hub hN3 hM3 hpm hfix (-1, 1) (1, 1) (-1, 0) (1, 0) (0, 1)
          (0, 0) (fun h ↦ h1m1N.symm (congrArg Prod.fst h)) (hnotD _ hm11) (hnotD _ h11) h00F
          (fun h ↦ hm1N (congrArg Prod.fst h)) (fun h ↦ h1N (congrArg Prod.fst h))
          (fun h ↦ hm1N (congrArg Prod.fst h)) (fun h ↦ h1N (congrArg Prod.fst h))
          (adjm10_m11 hM3).symm hm10C hlt_m11 (adj10_11 hM3).symm h10C
          (lt_of_disjoint_edge hN3 hM3 hpm hfix hdisj h10F h10C (adj10_11 hM3) h11) h01D
          (adj01_m11 hN3) (adj01_11 hN3) (adj00_01 hM3).symm h00C
    · have hkm11_ge2 : 2 ≤ coopNeighborCount S (-1, 1) := by
        by_contra hlt2; have h1 := one_le_coopNeighborCount_of_adj_coop S (adjm10_m11 hM3) hm10C
        have hk1 : coopNeighborCount S (-1, 1) = 1 := by omega
        rw [payoff_coop pm S (-1, 0) hm10C, hkm10_3, payoff_defect pm S (-1, 1) hm11, hk1]
          at hgt_m11
        norm_num at hgt_m11; linarith [((isConvergentPayoff_iff pm).mp hpm).1, h2coop]
      have hm10_prod : (-1 : Fin N) ∈ SimpleGraph.cyclicInterval i₀ N₁ ∧
          (0 : Fin M) ∈ SimpleGraph.cyclicInterval j₀ M₁ := by
        simpa [F, SimpleGraph.cyclicRect_def] using hm10F
      have h1_notJ : (1 : Fin M) ∉ SimpleGraph.cyclicInterval j₀ M₁ := fun h1J ↦
        hnotD (-1, 1) hm11 (by simp [F, SimpleGraph.cyclicRect_def, hm10_prod.1, h1J])
      have hM₁_le3 : M₁ ≤ M - 3 := hb.2.2.2.2.2.resolve_right fun heq ↦
        h1_notJ (by rw [SimpleGraph.cyclicInterval_eq_univ j₀ heq]; simp)
      have h2_ne0 : ((1 : Fin M) + 1) ≠ 0 := by
        simpa using TauCeti.add_one_ne_sub_one hM3 (1 : Fin M)
      have h2_notJ : ((1 : Fin M) + 1) ∉ SimpleGraph.cyclicInterval j₀ M₁ := fun h2J ↦
        h2_ne0 (card_le_one.mp
          (SimpleGraph.card_filter_cycleStep_cyclicInterval_le_one j₀ 1 hM₁_le3 h1_notJ)
          ((1 : Fin M) + 1) (mem_filter.mpr ⟨h2J, SimpleGraph.cycleStep_add_one (by omega) 1⟩) 0
          (mem_filter.mpr ⟨hm10_prod.2,
            by simpa using SimpleGraph.cycleStep_sub_one (by omega : 2 ≤ M) (1 : Fin M)⟩))
      obtain ⟨w₀, hw₀F, hw₀C, hadj_w₀, h01_w₀, hm10_w₀⟩ :
          ∃ w₀ ∉ F, S w₀ = Strategy.C ∧ (SimpleGraph.toroidalGridGraph N M).Adj (-1, 1) w₀ ∧
            (0, 1) ≠ w₀ ∧ (-1, 0) ≠ w₀ := by
        have hc := coopNeighborCount_eq_four_neighbors hN3 hM3 S (-1, 1)
        rw [neg_add_cancel (1 : Fin N), sub_self (1 : Fin M)] at hc
        cases ha : S ((-1 : Fin N) - 1, 1)
        · have hm2_ne0 : (-1 : Fin N) - 1 ≠ 0 :=
            (show (-1 : Fin N) - 1 = 0 - 2 by
              rw [show (-1 : Fin N) = 0 - 1 by abel, sub_sub, fin_one_add_one]) ▸
              sub_two_ne_self hN3 0
          exact ⟨((-1 : Fin N) - 1, 1), fun h ↦ h1_notJ (mem_product.mp
            (by rwa [← SimpleGraph.cyclicRect_def])).2, ha,
            Or.inl ⟨SimpleGraph.cycleStep_sub_one (by omega) (-1 : Fin N), rfl⟩,
            fun h ↦ hm2_ne0.symm (Prod.ext_iff.mp h).1, fun h ↦ h1M.symm (Prod.ext_iff.mp h).2⟩
        · have hb' : S (-1, (1 : Fin M) + 1) = Strategy.C := by
            cases hb' : S (-1, (1 : Fin M) + 1) <;>
              [rfl; (simp [h01D, hm10C, ha, hb'] at hc; omega)]
          exact ⟨(-1, (1 : Fin M) + 1), fun h ↦ h2_notJ (mem_product.mp
            (by rwa [← SimpleGraph.cyclicRect_def])).2, hb',
            Or.inr ⟨rfl, SimpleGraph.cycleStep_add_one (by omega) (1 : Fin M)⟩,
            fun h ↦ (TauCeti.add_one_ne_self (by omega) 1).symm (Prod.ext_iff.mp h).2,
            fun h ↦ h2_ne0.symm (Prod.ext_iff.mp h).2⟩
      exact twoStep_flip_single_three_hub hN3 hM3 hpm hfix (0, 1) (0, 0) (-1, 1) (-1, 0) w₀
        (hnotD _ h01D) hw₀F (fun h ↦ hm1N.symm (Prod.ext_iff.mp h).1)
        (fun h ↦ hm1N.symm (Prod.ext_iff.mp h).1) h01_w₀ hm10_w₀
        (adj00_01 hM3).symm h00C hlt01 hm11 (adj01_m11 hN3).symm (adjm10_m11 hM3).symm
        hadj_w₀ hm10C hw₀C

/-- Step 2 of rectangular cooperation control: an uncontrolled cooperator with $3$ cooperating
neighbors admits `HasTwoStepReduce`. -/
theorem exists_coopShrink_step2 {pm : PayoffMatrix} {N M : ℕ} (hN : 5 ≤ N) (hM : 5 ≤ M)
    {i₀ : Fin N} {N₁ : ℕ} {j₀ : Fin M} {M₁ : ℕ} (hrect : IsValidCoopRect N M N₁ M₁)
    (hpm : IsConvergentPayoff pm) (hdisj : DisjointEdgePayoffs pm)
    (h2coop : pm.p3 + 3 * pm.p4 < 2 * pm.p1 + 2 * pm.p2) {S : StrategyConfig N M}
    (hfix : IsGreedyFixed pm (SimpleGraph.cyclicRect i₀ N₁ j₀ M₁) S)
    (hFC : ∀ z ∈ SimpleGraph.cyclicRect i₀ N₁ j₀ M₁, S z = Strategy.C)
    (hex : ∃ u ∉ SimpleGraph.cyclicRect i₀ N₁ j₀ M₁, S u = Strategy.C ∧ coopNeighborCount S u = 3) :
    HasTwoStepReduce pm (SimpleGraph.cyclicRect i₀ N₁ j₀ M₁) S := by
  obtain ⟨u, huF, huC, hku3⟩ := hex
  obtain ⟨v, w, huv, hvD, huw, hwC, hvw⟩ :=
    exists_orth_coop_defect_neighbors (by omega) (by omega) S u (by omega) (by omega)
  refine hasTwoStepReduce_of_orth_frame hN hM hrect hfix hFC huF huC huv hvD huw hwC hvw ?_
  intro N' M' _ _ hN' hM' i'₀ N'₁ j'₀ M'₁ hrect' S' hfix' hFC' h00F _ h00C h01D h10C hk00
  set F' := SimpleGraph.cyclicRect i'₀ N'₁ j'₀ M'₁; rw [hku3] at hk00
  have hm10C : S' (-1, 0) = Strategy.C := by
    have hc := coopNeighborCount_eq_four_neighbors (by omega) (by omega) S' (0, 0); rw [hk00] at hc
    cases h1 : S' (-1, 0) with
    | C => rfl | D => cases h2 : S' (0, -1) <;> simp [h10C, h01D, h1, h2] at hc
  by_cases h10F : (1, 0) ∉ F'
  · exact exists_coopShrink_step2_right_notMem hN' hM' hrect' hpm hdisj h2coop hfix' hFC'
      h00F h10F h00C h10C hm10C h01D
  · push Not at h10F; have hb' := isValidCoopRect_bounds (by omega) (by omega) hrect'
    have hm10F : (-1, 0) ∉ F' := fun hm10_in ↦ fin_one_ne_neg_one (by omega)
      (Prod.ext_iff.mp (card_le_one.mp
        (SimpleGraph.card_neighborFinset_inter_cyclicRect_le_one i'₀ N'₁ j'₀ M'₁
          hb'.2.2.1 hb'.2.2.2.2.2 h00F) (1, 0)
        (mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr
          (Or.inl ⟨by simpa using SimpleGraph.cycleStep_add_one (by omega : 2 ≤ N') (0 : Fin N'),
            rfl⟩), h10F⟩) (-1, 0)
        (mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr
          (Or.inl ⟨SimpleGraph.cycleStep_sub_one (by omega : 2 ≤ N') (0 : Fin N'), rfl⟩),
          hm10_in⟩))).1
    let ψ := SimpleGraph.toroidalGridNegFstIso N' M'
    refine exists_twoStep_reduce_of_iso ψ ?_
    have hψF := cyclicRect_map_negFst i'₀ (by omega) hb'.2.1 j'₀ M'₁; rw [hψF]
    exact exists_coopShrink_step2_right_notMem hN' hM' hrect' hpm hdisj h2coop
      (hψF ▸ (isGreedyFixed_map_iso pm (by omega) (by omega) ψ F' S').mpr hfix')
      (fun z hz ↦ hFC' _ (Finset.mem_map_equiv.mp (hψF ▸ hz)))
      (by rw [← hψF, notMem_map_iso_iff]; simpa [ψ] using h00F)
      (by rw [← hψF, notMem_map_iso_iff]; simpa [ψ] using hm10F)
      (by simpa [ψ] using h00C) (by simpa [ψ] using hm10C) (by simpa [ψ] using h10C)
      (by simpa [ψ] using h01D)

private lemma twoStep_reduce_from_frame {pm : PayoffMatrix} {N M : ℕ} [NeZero N] [NeZero M]
    (hN : 3 ≤ N) (hM : 3 ≤ M) (hpm : IsConvergentPayoff pm) {F : Finset (Fin N × Fin M)}
    {S : StrategyConfig N M} (hfix : IsGreedyFixed pm F S) (hFC : ∀ z ∈ F, S z = Strategy.C)
    (h00F : (0, 0) ∉ F) (h10F : (1, 0) ∉ F) (h00C : S (0, 0) = Strategy.C)
    (h10C : S (1, 0) = Strategy.C) (h01D : S (0, 1) = Strategy.D)
    (hk00 : coopNeighborCount S (0, 0) ≤ 2) (hk01 : coopNeighborCount S (0, 1) = 1)
    (hlt01 : payoff pm S (0, 1) < payoff pm S (0, 0)) : HasTwoStepReduce pm F S := by
  have h11D : S (1, 1) = Strategy.D := by
    have hc := coopNeighborCount_eq_four_neighbors hN hM S (0, 1); rw [hk01] at hc
    cases h : S (1, 1) with | D => rfl | C => simp [h00C, h] at hc
  exact twoStep_reduce_square hN hM hpm hfix h00F h10F
    (fun h ↦ Strategy.noConfusion (h01D.symm.trans (hFC _ h)))
    (fun h ↦ Strategy.noConfusion (h11D.symm.trans (hFC _ h)))
    h00C h10C h01D h11D hk00 hk01 hlt01

private lemma defect_or_of_coop_le_two {N M : ℕ} {S : StrategyConfig N M}
    (u v₁ v₂ w : Fin N × Fin M) (hk : coopNeighborCount S u ≤ 2)
    (hu₁ : (SimpleGraph.toroidalGridGraph N M).Adj u v₁)
    (hu₂ : (SimpleGraph.toroidalGridGraph N M).Adj u v₂)
    (huw : (SimpleGraph.toroidalGridGraph N M).Adj u w) (hwC : S w = Strategy.C)
    (hv : v₁ ≠ v₂) (hw₁ : v₁ ≠ w) (hw₂ : v₂ ≠ w) : S v₁ = Strategy.D ∨ S v₂ = Strategy.D := by
  cases hs1 : S v₁ <;> [cases hs2 : S v₂ <;> [skip; exact Or.inr rfl]; exact Or.inl rfl]
  exact absurd (three_le_coopNeighborCount_of_mem S u v₁ v₂ w hv hw₁ hw₂
    ⟨hu₁, hs1⟩ ⟨hu₂, hs2⟩ ⟨huw, hwC⟩) (by omega)

/-- Step 3 of rectangular cooperation control: an uncontrolled cooperator with $2$ cooperating
neighbors admits `HasTwoStepReduce`. -/
theorem exists_coopShrink_step3 {pm : PayoffMatrix} {N M : ℕ} (hN : 5 ≤ N) (hM : 5 ≤ M)
    {i₀ : Fin N} {N₁ : ℕ} {j₀ : Fin M} {M₁ : ℕ} (hrect : IsValidCoopRect N M N₁ M₁)
    (hpm : IsConvergentPayoff pm) (h2coop : pm.p3 + 3 * pm.p4 < 2 * pm.p1 + 2 * pm.p2)
    {S : StrategyConfig N M} (hfix : IsGreedyFixed pm (SimpleGraph.cyclicRect i₀ N₁ j₀ M₁) S)
    (hFC : ∀ z ∈ SimpleGraph.cyclicRect i₀ N₁ j₀ M₁, S z = Strategy.C)
    (hex : ∃ u ∉ SimpleGraph.cyclicRect i₀ N₁ j₀ M₁, S u = Strategy.C ∧ coopNeighborCount S u = 2) :
    HasTwoStepReduce pm (SimpleGraph.cyclicRect i₀ N₁ j₀ M₁) S := by
  set F := SimpleGraph.cyclicRect i₀ N₁ j₀ M₁; obtain ⟨u, huF, huC, hku2⟩ := hex
  have hb := isValidCoopRect_bounds (by omega) (by omega) hrect
  set C_u := ((SimpleGraph.toroidalGridGraph N M).neighborFinset u).filter (S · = Strategy.C)
  have hcard_Cu : C_u.card = 2 := by rwa [← coopNeighborCount_def]
  have hle1 : (C_u ∩ F).card ≤ 1 :=
    (card_le_card (inter_subset_inter_right (filter_subset _ _))).trans
      (SimpleGraph.card_neighborFinset_inter_cyclicRect_le_one i₀ N₁ j₀ M₁
        hb.2.2.1 hb.2.2.2.2.2 huF)
  obtain ⟨w, hwCu, hw_not⟩ := exists_mem_notMem_of_card_lt_card (s := C_u ∩ F) (t := C_u) (by omega)
  have hwF : w ∉ F := fun h ↦ hw_not (mem_inter.mpr ⟨hwCu, h⟩)
  have huw := (SimpleGraph.mem_neighborFinset _ _ _).mp (mem_filter.mp hwCu).1
  have hwC : S w = Strategy.C := (mem_filter.mp hwCu).2
  let : NeZero N := ⟨by omega⟩; let : NeZero M := ⟨by omega⟩
  obtain ⟨v, huv, hvD, hvw⟩ : ∃ v, (SimpleGraph.toroidalGridGraph N M).Adj u v ∧
      S v = Strategy.D ∧ v.1 ≠ w.1 ∧ v.2 ≠ w.2 := by
    rcases SimpleGraph.toroidalGridGraph_adj.mp huw with ⟨hstep1, heq2⟩ | ⟨heq1, hstep2⟩
    · have hw1 := (SimpleGraph.cycleStep_iff_cycleGraph_adj.mp hstep1).ne
      have hv₁ : (SimpleGraph.toroidalGridGraph N M).Adj u (u.1, u.2 + 1) :=
        Or.inr ⟨rfl, SimpleGraph.cycleStep_add_one (by omega) u.2⟩
      have hv₂ : (SimpleGraph.toroidalGridGraph N M).Adj u (u.1, u.2 - 1) :=
        Or.inr ⟨rfl, SimpleGraph.cycleStep_sub_one (by omega) u.2⟩
      rcases defect_or_of_coop_le_two u (u.1, u.2 + 1) (u.1, u.2 - 1) w hku2.le hv₁ hv₂ huw hwC
          (fun h ↦ TauCeti.add_one_ne_sub_one (by omega) u.2 (Prod.ext_iff.mp h).2)
          (fun h ↦ hw1 (Prod.ext_iff.mp h).1) (fun h ↦ hw1 (Prod.ext_iff.mp h).1) with h1 | h2
      exacts [⟨_, hv₁, h1, hw1, heq2 ▸ TauCeti.add_one_ne_self (by omega) u.2⟩,
        ⟨_, hv₂, h2, hw1, heq2 ▸ TauCeti.sub_one_ne_self (by omega) u.2⟩]
    · have hw2 := (SimpleGraph.cycleStep_iff_cycleGraph_adj.mp hstep2).ne
      have hv₁ : (SimpleGraph.toroidalGridGraph N M).Adj u (u.1 + 1, u.2) :=
        Or.inl ⟨SimpleGraph.cycleStep_add_one (by omega) u.1, rfl⟩
      have hv₂ : (SimpleGraph.toroidalGridGraph N M).Adj u (u.1 - 1, u.2) :=
        Or.inl ⟨SimpleGraph.cycleStep_sub_one (by omega) u.1, rfl⟩
      rcases defect_or_of_coop_le_two u (u.1 + 1, u.2) (u.1 - 1, u.2) w hku2.le hv₁ hv₂ huw hwC
          (fun h ↦ TauCeti.add_one_ne_sub_one (by omega) u.1 (Prod.ext_iff.mp h).1)
          (fun h ↦ hw2 (Prod.ext_iff.mp h).2) (fun h ↦ hw2 (Prod.ext_iff.mp h).2) with h1 | h2
      exacts [⟨_, hv₁, h1, heq1 ▸ TauCeti.add_one_ne_self (by omega) u.1, hw2⟩,
        ⟨_, hv₂, h2, heq1 ▸ TauCeti.sub_one_ne_self (by omega) u.1, hw2⟩]
  refine hasTwoStepReduce_of_orth_frame hN hM hrect hfix hFC huF huC huv hvD huw hwC hvw ?_
  intro N' M' _ _ hN' hM' _ _ _ _ _ S' hfix' hFC' h00F h10F_iff h00C h01D h10C hk00
  rw [hku2] at hk00
  have hpay00 : pm.p3 + 3 * pm.p4 < payoff pm S' (0, 0) := by
    rw [payoff_coop pm S' (0, 0) h00C, hk00]; norm_num; exact h2coop
  obtain ⟨hk01, hlt01⟩ := defect_neighbor_coopCount_eq_one_of_le_two hpm hfix' h00F h00C
    hk00.le hpay00 (adj00_01 (by omega)) h01D
  exact twoStep_reduce_from_frame (by omega) (by omega) hpm hfix' hFC' h00F (h10F_iff.mpr hwF)
    h00C h10C h01D hk00.le hk01 hlt01

private lemma exists_coop_notMem_of_ne_rectAllD {N M : ℕ} {i₀ : Fin N} {N₁ : ℕ} {j₀ : Fin M}
    {M₁ : ℕ} {S : StrategyConfig N M}
    (hFC : ∀ z ∈ SimpleGraph.cyclicRect i₀ N₁ j₀ M₁, S z = Strategy.C)
    (hne : S ≠ rectAllDConfig i₀ N₁ j₀ M₁) :
    ∃ u ∉ SimpleGraph.cyclicRect i₀ N₁ j₀ M₁, S u = Strategy.C := by
  by_contra hn; push Not at hn; apply hne; funext x
  by_cases hx : x ∈ SimpleGraph.cyclicRect i₀ N₁ j₀ M₁
  · exact (hFC x hx).trans (fixedCoopInitConfig_of_mem hx).symm
  · cases hsx : S x <;> [exact False.elim (hn x hx hsx);
      exact (fixedCoopInitConfig_of_notMem hx).symm]

/-- Step 4 of rectangular cooperation control: if no uncontrolled cooperator has $2$ or $3$
cooperating neighbors in `S ∉ {rectAllDConfig, allC}`, then `HasTwoStepReduce` holds. -/
theorem exists_coopShrink_step4 {pm : PayoffMatrix} {N M : ℕ} (hN : 5 ≤ N) (hM : 5 ≤ M)
    {i₀ : Fin N} {N₁ : ℕ} {j₀ : Fin M} {M₁ : ℕ} (hrect : IsValidCoopRect N M N₁ M₁)
    (hproper : (N₁, M₁) ≠ (N, M)) (hpm : IsConvergentPayoff pm) (hdisj : DisjointEdgePayoffs pm)
    {S : StrategyConfig N M} (hfix : IsGreedyFixed pm (SimpleGraph.cyclicRect i₀ N₁ j₀ M₁) S)
    (hFC : ∀ z ∈ SimpleGraph.cyclicRect i₀ N₁ j₀ M₁, S z = Strategy.C)
    (hne_rect : S ≠ rectAllDConfig i₀ N₁ j₀ M₁) (hne_allC : S ≠ allC N M)
    (hno23 : ∀ x ∉ SimpleGraph.cyclicRect i₀ N₁ j₀ M₁, S x = Strategy.C →
      coopNeighborCount S x ≠ 2 ∧ coopNeighborCount S x ≠ 3) :
    HasTwoStepReduce pm (SimpleGraph.cyclicRect i₀ N₁ j₀ M₁) S := by
  set F := SimpleGraph.cyclicRect i₀ N₁ j₀ M₁
  obtain ⟨uC, huCF, huCC⟩ := exists_coop_notMem_of_ne_rectAllD hFC hne_rect
  obtain ⟨uD, huDF, huDD⟩ : ∃ v ∉ F, S v = Strategy.D := by
    by_contra hn; push Not at hn; apply hne_allC; funext x
    by_cases hx : x ∈ F <;> [rw [hFC x hx, allC_apply];
      (cases hsx : S x <;> [simp [allC_apply]; exact False.elim (hn x hx hsx)])]
  set Gc := (SimpleGraph.toroidalGridGraph N M).induce {x | x ∉ F}
  obtain ⟨p⟩ := SimpleGraph.connected_induce_compl_cyclicRect hN hM i₀ N₁ j₀ M₁
    hrect.1 hrect.2 hproper ⟨uC, huCF⟩ ⟨uD, huDF⟩
  have hex_edge : ∀ {a b : {x // x ∉ F}}, Gc.Walk a b → S a.1 ≠ S b.1 →
      ∃ x y : {z // z ∉ F}, Gc.Adj x y ∧ S x.1 ≠ S y.1 := by
    intro a b q; induction q with
    | nil => intro h; exact False.elim (h rfl)
    | @cons x y _ hxy _ ih =>
      intro hxz; by_cases hxyS : S x.1 = S y.1 <;> [exact ih (hxyS ▸ hxz); exact ⟨x, y, hxy, hxyS⟩]
  obtain ⟨x, y, hxy, hneS⟩ := hex_edge p (by rw [huCC, huDD]; exact Strategy.noConfusion)
  obtain ⟨u, huF, huC, v₀, huv₀, hv₀D⟩ : ∃ u ∉ F, S u = Strategy.C ∧
      ∃ v₀, (SimpleGraph.toroidalGridGraph N M).Adj u v₀ ∧ S v₀ = Strategy.D := by
    cases hx : S x.1 <;> cases hy : S y.1 <;> first
      | exact False.elim (hneS (hx.trans hy.symm))
      | exact ⟨x.1, x.2, hx, y.1, hxy, hy⟩ | exact ⟨y.1, y.2, hy, x.1, hxy.symm, hx⟩
  have hku_lo := greedyFixed_one_le_coopNeighborCount (by omega) hpm hfix huF huC
  have hku_hi := coopNeighborCount_le_three_of_adj_defect (by omega) (by omega) S huv₀ hv₀D
  have ⟨hno2, hno3⟩ := hno23 u huF huC; have hku1 : coopNeighborCount S u = 1 := by omega
  obtain ⟨v, w, huv, hvD, huw, hwC, hvw⟩ :=
    exists_orth_coop_defect_neighbors (by omega) (by omega) S u (by omega) (by omega)
  refine hasTwoStepReduce_of_orth_frame hN hM hrect hfix hFC huF huC huv hvD huw hwC hvw ?_
  intro N' M' _ _ hN' hM' i'₀ N'₁ j'₀ M'₁ hrect' S' hfix' hFC' h00F _ h00C h01D h10C hk00
  set F' := SimpleGraph.cyclicRect i'₀ N'₁ j'₀ M'₁; rw [hku1] at hk00
  have ⟨hN3', hM3'⟩ : 3 ≤ N' ∧ 3 ≤ M' := ⟨by omega, by omega⟩
  have hb' := isValidCoopRect_bounds (by omega) (by omega) hrect'
  have h0m1D : S' (0, -1) = Strategy.D := by
    have hc := coopNeighborCount_eq_four_neighbors hN3' hM3' S' (0, 0)
    rw [hk00, zero_add, zero_sub, zero_add, zero_sub] at hc
    cases h : S' (0, -1) with
    | D => rfl | C => simp only [h10C, h, ite_true] at hc; split_ifs at hc <;> omega
  have h10F : (1, 0) ∉ F' := fun h10_in ↦ by
    have h10_prod : (1 : Fin N') ∈ SimpleGraph.cyclicInterval i'₀ N'₁ ∧
        (0 : Fin M') ∈ SimpleGraph.cyclicInterval j'₀ M'₁ := by
      simpa [F', SimpleGraph.cyclicRect_def] using h10_in
    obtain ⟨y₁, hy₁_mem, hy₁_step⟩ :=
      SimpleGraph.exists_cycleStep_mem_cyclicInterval hb'.2.2.2.1 hb'.2.2.2.2.1 h10_prod.2
    have h1y₁C := hFC' (1, y₁) (by simp [F', SimpleGraph.cyclicRect_def, h10_prod.1, hy₁_mem])
    have h0y₁D : S' (0, y₁) = Strategy.D := by
      rw [SimpleGraph.cycleStep_iff_eq_add_or_sub, zero_add, zero_sub] at hy₁_step
      rcases hy₁_step.2 with rfl | rfl <;> assumption
    have hadj_00 : (SimpleGraph.toroidalGridGraph N' M').Adj (0, 0) (0, y₁) :=
      Or.inr ⟨rfl, hy₁_step⟩
    have hadj_1y : (SimpleGraph.toroidalGridGraph N' M').Adj (0, y₁) (1, y₁) :=
      Or.inl ⟨by simpa using SimpleGraph.cycleStep_add_one (by omega : 2 ≤ N') (0 : Fin N'), rfl⟩
    have hk_ge2 : 2 ≤ coopNeighborCount S' (0, y₁) := by
      rw [coopNeighborCount_def]
      exact (card_pair (fun h ↦ (fin_one_ne_zero hN3').symm (Prod.ext_iff.mp h).1)).symm.trans_le
        (card_le_card (s := ({(0, 0), (1, y₁)} : Finset (Fin N' × Fin M'))) fun z hz ↦ by
          rcases mem_insert.mp hz with rfl | h
          · exact mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_00.symm, h00C⟩
          · rw [mem_singleton.mp h]
            exact mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_1y, h1y₁C⟩)
    exact (not_lt.mpr (greedyFixed_payoff_le_of_adj hfix' h00F h00C hadj_00 h0y₁D))
      (coop_le_one_lt_defect_ge_two hpm h00C hk00.le h0y₁D hk_ge2)
  have hlt01 := lt_of_disjoint_edge hN3' hM3' hpm hfix' hdisj h00F h00C (adj00_01 hM3') h01D
  have hk01 : coopNeighborCount S' (0, 1) = 1 := by
    have h1 := one_le_coopNeighborCount_of_adj_coop S' (adj00_01 hM3') h00C
    by_contra hne1
    exact (not_lt.mpr hlt01.le) (coop_le_one_lt_defect_ge_two hpm h00C hk00.le h01D (by omega))
  exact twoStep_reduce_from_frame hN3' hM3' hpm hfix' hFC' h00F h10F h00C h10C h01D
    (by omega) hk01 hlt01

/-- Combined Steps 1–4: `{rectAllDConfig i₀ N₁ j₀ M₁, allC N M}` is uniformly finite-time
reachable under $F$-CEG from `{s | ∀ u ∈ F, s u = Strategy.C}` for any proper valid rectangle. -/
theorem finiteTimeReachable_rectAllD_or_allC (pm : PayoffMatrix) {N M : ℕ} (hN : 5 ≤ N) (hM : 5 ≤ M)
    (i₀ : Fin N) (N₁ : ℕ) (j₀ : Fin M) (M₁ : ℕ) (hrect : IsValidCoopRect N M N₁ M₁)
    (hproper : (N₁, M₁) ≠ (N, M)) (hpm : IsConvergentPayoff pm) (hdisj : DisjointEdgePayoffs pm)
    (h2coop : pm.p3 + 3 * pm.p4 < 2 * pm.p1 + 2 * pm.p2) :
    FiniteTimeReachable pm (SimpleGraph.cyclicRect i₀ N₁ j₀ M₁)
      {rectAllDConfig i₀ N₁ j₀ M₁, allC N M}
      {s | ∀ u ∈ SimpleGraph.cyclicRect i₀ N₁ j₀ M₁, s u = Strategy.C} := by
  classical
  let F := SimpleGraph.cyclicRect i₀ N₁ j₀ M₁
  let A₁ : Set (StrategyConfig N M) := {rectAllDConfig i₀ N₁ j₀ M₁, allC N M}
  let A₂ : Set (StrategyConfig N M) := {s | ∀ u ∈ F, s u = Strategy.C}
  let V : StrategyConfig N M → ℕ := fun s ↦ if s ∈ A₁ then 0 else coopCount s - F.card
  refine exists_finiteTimeReachable_of_strict_lyapunov pm (by omega) (by omega) F A₁ A₂ V (N * M)
    (Nat.mul_pos (by omega) (by omega))
    (fun s _ ↦ by
      dsimp only [V]; split_ifs <;> [omega; exact (Nat.sub_le _ _).trans (coopCount_le s)])
    (fun s hs c _ u hu ↦ by rw [fixedCegStep_apply, ite_eq_left hu]; exact hs u hu)
    fun s hsA₂ hsA₁ ↦ ?_
  have hs_ne_rect : s ≠ rectAllDConfig i₀ N₁ j₀ M₁ := fun h ↦ hsA₁ (Or.inl h)
  have hs_ne_allC : s ≠ allC N M := fun h ↦ hsA₁ (Or.inr h)
  have hF_lt_coop : F.card < coopCount s := by
    obtain ⟨u₀, hu₀F, hu₀C⟩ := exists_coop_notMem_of_ne_rectAllD hsA₂ hs_ne_rect
    rw [coopCount_def]; have hc := card_le_card (s := insert u₀ F) (insert_subset_iff.mpr
      ⟨mem_filter.mpr ⟨mem_univ u₀, hu₀C⟩, fun u hu ↦ mem_filter.mpr ⟨mem_univ u, hsA₂ u hu⟩⟩)
    rw [card_insert_of_notMem hu₀F] at hc; exact hc
  have hVs_eq : V s = coopCount s - F.card := by simp [V, hsA₁]
  by_cases hfix : IsGreedyFixed pm F s
  · have hred : HasTwoStepReduce pm F s := by
      by_cases h3 : ∃ u ∉ F, s u = Strategy.C ∧ coopNeighborCount s u = 3
      · exact exists_coopShrink_step2 hN hM hrect hpm hdisj h2coop hfix hsA₂ h3
      · by_cases h2 : ∃ u ∉ F, s u = Strategy.C ∧ coopNeighborCount s u = 2
        · exact exists_coopShrink_step3 hN hM hrect hpm h2coop hfix hsA₂ h2
        · exact exists_coopShrink_step4 hN hM hrect hproper hpm hdisj hfix hsA₂
            hs_ne_rect hs_ne_allC fun x hxF hxC ↦
              ⟨fun hk2 ↦ h2 ⟨x, hxF, hxC, hk2⟩, fun hk3 ↦ h3 ⟨x, hxF, hxC, hk3⟩⟩
    obtain ⟨c₀, c₁, hc₀, hc₁, hlt⟩ := hasTwoStepReduce_iff.mp hred
    refine ⟨2, by omega, by omega, fun t _ ↦ if t = 0 then c₀ else c₁,
      fun t _ u ↦ by by_cases ht : t = 0 <;> [simpa [ht] using hc₀ u; simpa [ht] using hc₁ u], ?_⟩
    change V (fixedCegStep pm F (fixedCegStep pm F s c₀) c₁) < V s
    rw [hVs_eq]; dsimp only [V]; split_ifs <;> omega
  · refine ⟨1, le_rfl, by omega, fun _ _ ↦ greedyDefectionControl pm s,
      fun _ _ u ↦ greedyDefectionControl_adj pm (by omega) (by omega) s u, ?_⟩
    change V (fixedCegStep pm F s (greedyDefectionControl pm s)) < V s
    have hlt := fixedCegStep_greedy_coopCount_lt_of_ne pm (by omega) (by omega) hpm F s
      (isGreedyFixed_iff.not.mp hfix)
    rw [hVs_eq]; dsimp only [V]; split_ifs <;> omega

end CoopShrinkSteps

end Papers.arxiv_2306_16628
