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

public import Papers.arxiv_2306_16628.CoopShrink
public import Papers.arxiv_2306_16628.StagHunt

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.Fin.Basic

/-!
# Cooperation Control, Small-Set & Near-Total Obstructions on Toroidal Grids

This module completes the formalization of Section IV of Chen and Yu:
* Step 5 of the rectangular cooperation control proof (`finiteTimeReachable_allC_of_rectAllD`,
  `finiteTimeReachable_allC_of_validCoopRect`), expanding the constant-cooperation rectangle
  `rectAllDConfig` to `allC N M` under $2 p_1 + 2 p_2 > p_3 + 3 p_4$;
* **Theorem 4** (`\label{Main_result_3}`, `rectCoopControl_ae_converges_allC`,
  `rectCoopControl_dirac_ae_converges_allC`): almost-sure finite-time convergence of $F$-SEG to
  total cooperation for admissible rectangular control sets `F = SimpleGraph.cyclicRect i₀ N₁ j₀ M₁`
  with $N, M \ge 5$ under both Prisoner's Dilemma and Snowdrift payoff regimes;
* **Proposition 2** (`\label{Main_result_4}`, `prop2_smallCoop_stationary_of_no_twoNbrs`,
  `prop2_smallCoop_outside_nonadj_defect`, `prop2_smallCoop_not_deterministic_allC`,
  `prop2_smallCoop_seg_not_allC`): obstructions to deterministic and pathwise convergence to
  `allC N M` when `F.card < 4` on $\mathcal{G}_{N,M}$ ($N, M \ge 4$) in Prisoner's Dilemma starting
  from `fixedCoopInitConfig F`;
* **Remark 6** (`nearTotalCoop_singleDefector_stays_defect`): when $|F| = N M - 1$ (`F = univ \
  {w₀}`) in Prisoner's Dilemma starting from `fixedCoopInitConfig F`, the remaining vertex `w₀`
  remains at `Strategy.D` at all times almost surely;
* Concrete $5 \times 5$ intended-domain non-vacuity witnesses for Theorem 4 (both PD and SD
  regimes, $(2, 2)$ and $(2, 5)$ rectangles), Proposition 2 (both subcases), and Remark 6.

## Main declarations

* `Papers.arxiv_2306_16628.finiteTimeReachable_allC_of_rectAllD`,
  `Papers.arxiv_2306_16628.finiteTimeReachable_allC_of_validCoopRect`: Step 5 rectangle expansion
  and full uniform finite-time $F$-CEG reachability of `{allC N M}`.
* `Papers.arxiv_2306_16628.rectCoopControl_ae_converges_allC`,
  `Papers.arxiv_2306_16628.rectCoopControl_dirac_ae_converges_allC`: Theorem 4.
* `Papers.arxiv_2306_16628.prop2_smallCoop_stationary_of_no_twoNbrs`,
  `Papers.arxiv_2306_16628.prop2_smallCoop_outside_nonadj_defect`,
  `Papers.arxiv_2306_16628.prop2_smallCoop_not_deterministic_allC`,
  `Papers.arxiv_2306_16628.prop2_smallCoop_seg_not_allC`: Proposition 2.
* `Papers.arxiv_2306_16628.nearTotalCoop_singleDefector_stays_defect`: Remark 6.

## Source correspondence

* `main.tex` (`arXiv:2306.16628v1`): Section IV
  (`\label{Main_result_4}`, `main.tex:1161-1172`; `\label{Main_result_3}`, `main.tex:1176-1187`;
  Remark 6, `main.tex:1191-1196`) and Section IV.A (`\label{proof_mr3}`, Step 5,
  `main.tex:1364-1375`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_16628

open Filter Finset Function MeasureTheory ProbabilityTheory
open scoped ENNReal SimpleGraph

/-! ### 1. Step 5: Rectangle Expansion and Theorem 4 (Control to Total Cooperation) -/

section RectCoopControl

private lemma hasLaw_id_fixedSegTrajMeasure' {N M : ℕ} (rule : ImitationRule N M)
    (hN : 3 ≤ N) (hM : 3 ≤ M) (F : Finset (Fin N × Fin M)) (μ₀ : Measure (StrategyConfig N M)) :
    ProbabilityTheory.HasLaw (fun (ω : ℕ → StrategyConfig N M) n ↦ ω n)
      (fixedSegTrajMeasure rule hN hM F μ₀) (fixedSegTrajMeasure rule hN hM F μ₀) :=
  ⟨measurable_id.aemeasurable, Measure.map_id⟩

private lemma isConvergentPayoff_of_rectCoop {pm : PayoffMatrix}
    (hpay : ((pm.p3 > pm.p1 ∧ pm.p1 > pm.p4 ∧ pm.p4 > pm.p2) ∧
        pm.p3 + 3 * pm.p4 < 2 * pm.p1 + 2 * pm.p2) ∨
      ((pm.p3 > pm.p1 ∧ pm.p1 > pm.p2 ∧ pm.p2 > pm.p4) ∧
        2 * pm.p3 + 2 * pm.p4 > 2 * pm.p1 + 2 * pm.p2 ∧
        2 * pm.p1 + 2 * pm.p2 > pm.p3 + 3 * pm.p4 ∧
        pm.p3 + 3 * pm.p4 > 4 * pm.p2)) :
    IsConvergentPayoff pm ∧ pm.p3 + 3 * pm.p4 < 2 * pm.p1 + 2 * pm.p2 := by
  rw [isConvergentPayoff_iff]
  rcases hpay with ⟨⟨h31, h14, h42⟩, h2c⟩ | ⟨⟨h31, h12, h24⟩, hsum2, h2c, hfour⟩
  · exact ⟨⟨by linarith, by linarith, h31, by linarith, by linarith⟩, h2c⟩
  · exact ⟨⟨h12, by linarith, h31, by linarith, by linarith⟩, h2c⟩

private lemma cyclicInterval_mem_zero {n : ℕ} [NeZero n] (a : Fin n) {l : ℕ} (hl : 0 < l) :
    a ∈ SimpleGraph.cyclicInterval a l := by
  rw [SimpleGraph.cyclicInterval_def, dite_eq_left (NeZero.pos n), mem_image]
  exact ⟨0, mem_range.mpr hl, by simp⟩

private lemma cyclicInterval_mem_succ_left {n : ℕ} [NeZero n] {a x : Fin n} {l : ℕ}
    (hl : l ≤ n) (hx : x ∈ SimpleGraph.cyclicInterval a l) :
    x ∈ SimpleGraph.cyclicInterval (a - 1) (l + 1) := by
  rw [SimpleGraph.mem_cyclicInterval hl] at hx
  rcases Nat.lt_or_ge l n with hlt | hge
  · rw [SimpleGraph.mem_cyclicInterval (by omega)]
    rw [show x - (a - 1) = (x - a) + 1 by abel, Fin.val_add, Fin.val_one']
    rcases Nat.lt_or_ge 1 n with hn1 | hn1
    · rw [Nat.mod_eq_of_lt hn1, Nat.mod_eq_of_lt (by omega)]; omega
    · have : n = 1 := by have := NeZero.pos n; omega
      omega
  · have hln : l = n := le_antisymm hl hge
    rw [hln, SimpleGraph.cyclicInterval_def, dite_eq_left (NeZero.pos n), mem_image]
    let k := (x - (a - 1)).val
    exact ⟨k, mem_range.mpr (Nat.lt_succ_of_lt (x - (a - 1)).isLt), by
      have hmk : (⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩ : Fin n) = x - (a - 1) :=
        Fin.ext (Nat.mod_eq_of_lt (x - (a - 1)).isLt)
      rw [hmk, add_sub_cancel]⟩

private lemma cyclicInterval_mem_succ_right {n : ℕ} [NeZero n] {a x : Fin n} {l : ℕ}
    (hl : l ≤ n) (hx : x ∈ SimpleGraph.cyclicInterval a l) :
    x ∈ SimpleGraph.cyclicInterval a (l + 1) := by
  rcases Nat.lt_or_ge l n with hlt | hge
  · rw [SimpleGraph.mem_cyclicInterval hl] at hx
    rw [SimpleGraph.mem_cyclicInterval (by omega)]; omega
  · have hln : l = n := le_antisymm hl hge
    rw [hln, SimpleGraph.cyclicInterval_def, dite_eq_left (NeZero.pos n), mem_image]
    let k := (x - a).val
    exact ⟨k, mem_range.mpr (Nat.lt_succ_of_lt (x - a).isLt), by
      have hmk : (⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩ : Fin n) = x - a :=
        Fin.ext (Nat.mod_eq_of_lt (x - a).isLt)
      rw [hmk, add_sub_cancel]⟩

private lemma cyclicInterval_succ_right_eq_iff {n : ℕ} [NeZero n] (_hn : 2 ≤ n) (a x : Fin n)
    {l : ℕ} (hlt : l < n) :
    x ∈ SimpleGraph.cyclicInterval a (l + 1) ↔
      x ∈ SimpleGraph.cyclicInterval a l ∨ x = a + ⟨l, hlt⟩ := by
  rw [SimpleGraph.mem_cyclicInterval (by omega), SimpleGraph.mem_cyclicInterval (by omega)]
  constructor
  · intro hx
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hx) with h | h
    · exact Or.inl h
    · right
      have he : x - a = ⟨l, hlt⟩ := Fin.ext h
      exact eq_add_of_sub_eq' he
  · rintro (hx | rfl)
    · omega
    · rw [add_sub_cancel_left]; dsimp only; omega

private lemma two_le_coopNeighborCount_rectAllD {N M : ℕ}
    (i₀ : Fin N) {n₁ : ℕ} (hn1_lo : 2 ≤ n₁) (hn1_hi : n₁ ≤ N)
    (j₀ : Fin M) {m₁ : ℕ} (hm1_lo : 2 ≤ m₁) (hm1_hi : m₁ ≤ M)
    {u : Fin N × Fin M} (hu : u ∈ SimpleGraph.cyclicRect i₀ n₁ j₀ m₁) :
    2 ≤ coopNeighborCount (rectAllDConfig i₀ n₁ j₀ m₁) u := by
  rw [coopNeighborCount_def]
  refine (SimpleGraph.two_le_card_neighborFinset_inter_cyclicRect
    i₀ n₁ j₀ m₁ hn1_lo hn1_hi hm1_lo hm1_hi hu).trans (Finset.card_le_card fun v hv ↦ ?_)
  rw [mem_inter] at hv
  exact mem_filter.mpr ⟨hv.1, fixedCoopInitConfig_of_mem hv.2⟩

private lemma coopNeighborCount_rectAllD_notMem_le_one {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M)
    (i₀ : Fin N) {n₁ : ℕ} (hn1_lo : 2 ≤ n₁) (hn1_hi : n₁ ≤ N)
    (j₀ : Fin M) {m₁ : ℕ} (hm1_lo : 2 ≤ m₁) (hm1_hi : m₁ ≤ M)
    (hm_gap : m₁ ≤ M - 2 ∨ m₁ = M) (hn_gap : n₁ ≤ N - 2 ∨ n₁ = N)
    {u : Fin N × Fin M} (hu : u ∉ SimpleGraph.cyclicRect i₀ n₁ j₀ m₁) :
    coopNeighborCount (rectAllDConfig i₀ n₁ j₀ m₁) u ≤ 1 := by
  let : NeZero N := ⟨by omega⟩; let : NeZero M := ⟨by omega⟩
  rw [coopNeighborCount_def]
  have heq : ((SimpleGraph.toroidalGridGraph N M).neighborFinset u).filter
      (fun v ↦ rectAllDConfig i₀ n₁ j₀ m₁ v = Strategy.C) =
      (SimpleGraph.toroidalGridGraph N M).neighborFinset u ∩
        SimpleGraph.cyclicRect i₀ n₁ j₀ m₁ := by
    ext v; simp
  rw [heq]
  have hcyc_le_one : ∀ (n : ℕ) [NeZero n] (a x : Fin n) (l : ℕ),
      2 ≤ l → l ≤ n - 2 → x ∉ SimpleGraph.cyclicInterval a l →
      ((SimpleGraph.cyclicInterval a l).filter (SimpleGraph.cycleStep' x)).card ≤ 1 := by
    intro n _ a x l _ hln hx
    rw [SimpleGraph.mem_cyclicInterval (by omega), not_lt] at hx
    have hsub : (SimpleGraph.cyclicInterval a l).filter (SimpleGraph.cycleStep' x) ⊆
        {x + 1, x - 1} := fun y hy ↦ by
      rw [mem_filter, SimpleGraph.cycleStep_iff_eq_add_or_sub] at hy
      rcases hy.2.2 with rfl | rfl <;> simp
    by_cases hboth : x + 1 ∈ SimpleGraph.cyclicInterval a l ∧
        x - 1 ∈ SimpleGraph.cyclicInterval a l
    · exfalso
      rw [SimpleGraph.mem_cyclicInterval (by omega),
        SimpleGraph.mem_cyclicInterval (by omega)] at hboth
      have h1v : (1 : Fin n).val = 1 := (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))
      have hplus : (x + 1 - a).val = ((x - a).val + 1) % n := by
        rw [add_sub_right_comm, Fin.val_add, h1v]
      have hpos : 1 ≤ (x - a).val := by omega
      have hm_eq : x - 1 - a =
          ⟨(x - a).val - 1, lt_of_le_of_lt (Nat.sub_le _ 1) (x - a).isLt⟩ := by
        rw [sub_right_comm]; apply (eq_sub_of_add_eq ?_).symm
        ext; rw [Fin.val_add, h1v, Nat.sub_add_cancel hpos, Nat.mod_eq_of_lt (x - a).isLt]
      have hk : (x - a).val = l := by rw [hm_eq] at hboth; dsimp only at hboth; omega
      rw [hplus, hk, Nat.mod_eq_of_lt (by omega : l + 1 < n)] at hboth; omega
    · by_cases hplus : x + 1 ∈ SimpleGraph.cyclicInterval a l
      · have hminus : x - 1 ∉ SimpleGraph.cyclicInterval a l := fun h ↦ hboth ⟨hplus, h⟩
        refine (card_le_card (t := ({x + 1} : Finset (Fin n))) fun y hy ↦ ?_).trans
          (card_singleton _).le
        rcases mem_insert.mp (hsub hy) with rfl | h
        · exact mem_singleton_self _
        · rw [mem_singleton.mp h] at hy; exact absurd (mem_filter.mp hy).1 hminus
      · refine (card_le_card (t := ({x - 1} : Finset (Fin n))) fun y hy ↦ ?_).trans
          (card_singleton _).le
        rcases mem_insert.mp (hsub hy) with rfl | h
        · exact absurd (mem_filter.mp hy).1 hplus
        · exact h
  rw [SimpleGraph.cyclicRect_def, mem_product, not_and_or] at hu
  rcases hu with hu1 | hu2
  · rcases hn_gap with hgap | rfl
    · have hinj : ∀ v₁ ∈ (SimpleGraph.toroidalGridGraph N M).neighborFinset u ∩
          SimpleGraph.cyclicRect i₀ n₁ j₀ m₁,
          ∀ v₂ ∈ (SimpleGraph.toroidalGridGraph N M).neighborFinset u ∩
          SimpleGraph.cyclicRect i₀ n₁ j₀ m₁, v₁.1 = v₂.1 → v₁ = v₂ := by
        intro v₁ hv₁ v₂ hv₂ hfst
        rw [mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.toroidalGridGraph_adj,
          SimpleGraph.cyclicRect_def, mem_product] at hv₁ hv₂
        rcases hv₁.1 with ⟨_, h12⟩ | ⟨h11, _⟩
        · rcases hv₂.1 with ⟨_, h22⟩ | ⟨h21, _⟩
          · exact Prod.ext hfst (h12.symm.trans h22)
          · exact absurd (h21 ▸ hv₂.2.1) hu1
        · exact absurd (h11 ▸ hv₁.2.1) hu1
      have hmap : ((SimpleGraph.toroidalGridGraph N M).neighborFinset u ∩
          SimpleGraph.cyclicRect i₀ n₁ j₀ m₁).image Prod.fst ⊆
          (SimpleGraph.cyclicInterval i₀ n₁).filter (SimpleGraph.cycleStep' u.1) := by
        intro x hx; rw [mem_image] at hx; rcases hx with ⟨v, hv, rfl⟩
        rw [mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.toroidalGridGraph_adj,
          SimpleGraph.cyclicRect_def, mem_product] at hv
        rw [mem_filter]; refine ⟨hv.2.1, ?_⟩
        rcases hv.1 with ⟨hs, _⟩ | ⟨he, _⟩
        · exact hs
        · exact absurd (he ▸ hv.2.1) hu1
      calc ((SimpleGraph.toroidalGridGraph N M).neighborFinset u ∩
            SimpleGraph.cyclicRect i₀ n₁ j₀ m₁).card
          = (((SimpleGraph.toroidalGridGraph N M).neighborFinset u ∩
              SimpleGraph.cyclicRect i₀ n₁ j₀ m₁).image Prod.fst).card :=
              (card_image_of_injOn hinj).symm
        _ ≤ ((SimpleGraph.cyclicInterval i₀ n₁).filter (SimpleGraph.cycleStep' u.1)).card :=
              card_le_card hmap
        _ ≤ 1 := hcyc_le_one N i₀ u.1 n₁ hn1_lo hgap hu1
    · rw [SimpleGraph.cyclicInterval_eq_univ i₀ rfl] at hu1; exact absurd (mem_univ _) hu1
  · rcases hm_gap with hgap | rfl
    · have hinj : ∀ v₁ ∈ (SimpleGraph.toroidalGridGraph N M).neighborFinset u ∩
          SimpleGraph.cyclicRect i₀ n₁ j₀ m₁,
          ∀ v₂ ∈ (SimpleGraph.toroidalGridGraph N M).neighborFinset u ∩
          SimpleGraph.cyclicRect i₀ n₁ j₀ m₁, v₁.2 = v₂.2 → v₁ = v₂ := by
        intro v₁ hv₁ v₂ hv₂ hsnd
        rw [mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.toroidalGridGraph_adj,
          SimpleGraph.cyclicRect_def, mem_product] at hv₁ hv₂
        rcases hv₁.1 with ⟨_, h12⟩ | ⟨h11, _⟩
        · exact absurd (h12 ▸ hv₁.2.2) hu2
        · rcases hv₂.1 with ⟨_, h22⟩ | ⟨h21, _⟩
          · exact absurd (h22 ▸ hv₂.2.2) hu2
          · exact Prod.ext (h11.symm.trans h21) hsnd
      have hmap : ((SimpleGraph.toroidalGridGraph N M).neighborFinset u ∩
          SimpleGraph.cyclicRect i₀ n₁ j₀ m₁).image Prod.snd ⊆
          (SimpleGraph.cyclicInterval j₀ m₁).filter (SimpleGraph.cycleStep' u.2) := by
        intro y hy; rw [mem_image] at hy; rcases hy with ⟨v, hv, rfl⟩
        rw [mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.toroidalGridGraph_adj,
          SimpleGraph.cyclicRect_def, mem_product] at hv
        rw [mem_filter]; refine ⟨hv.2.2, ?_⟩
        rcases hv.1 with ⟨_, he⟩ | ⟨_, hs⟩
        · exact absurd (he ▸ hv.2.2) hu2
        · exact hs
      calc ((SimpleGraph.toroidalGridGraph N M).neighborFinset u ∩
            SimpleGraph.cyclicRect i₀ n₁ j₀ m₁).card
          = (((SimpleGraph.toroidalGridGraph N M).neighborFinset u ∩
              SimpleGraph.cyclicRect i₀ n₁ j₀ m₁).image Prod.snd).card :=
              (card_image_of_injOn hinj).symm
        _ ≤ ((SimpleGraph.cyclicInterval j₀ m₁).filter (SimpleGraph.cycleStep' u.2)).card :=
              card_le_card hmap
        _ ≤ 1 := hcyc_le_one M j₀ u.2 m₁ hm1_lo hgap hu2
    · rw [SimpleGraph.cyclicInterval_eq_univ j₀ rfl] at hu2; exact absurd (mem_univ _) hu2

private lemma payoff_defect_one_lt_coop_two (pm : PayoffMatrix) {N M : ℕ}
    (hp12 : pm.p2 ≤ pm.p1) (hp34 : pm.p4 ≤ pm.p3)
    (h2c : pm.p3 + 3 * pm.p4 < 2 * pm.p1 + 2 * pm.p2)
    {S : StrategyConfig N M} {u v : Fin N × Fin M} (huD : S u = Strategy.D)
    (hku : coopNeighborCount S u ≤ 1) (hvC : S v = Strategy.C)
    (hkv : 2 ≤ coopNeighborCount S v) :
    payoff pm S u < payoff pm S v := by
  rw [payoff_defect pm S u huD, payoff_coop pm S v hvC]
  have hkuR : (coopNeighborCount S u : ℝ) ≤ 1 := by exact_mod_cast hku
  have hkvR : (2 : ℝ) ≤ coopNeighborCount S v := by exact_mod_cast hkv
  have h1 : (coopNeighborCount S u : ℝ) * pm.p3 + (4 - coopNeighborCount S u) * pm.p4 ≤
      pm.p3 + 3 * pm.p4 := by nlinarith
  have h2 : 2 * pm.p1 + 2 * pm.p2 ≤
      (coopNeighborCount S v : ℝ) * pm.p1 + (4 - coopNeighborCount S v) * pm.p2 := by nlinarith
  linarith

private lemma snd_add_or_sub_notMem_rect {N M : ℕ} [NeZero M] (hM : 3 ≤ M)
    (i₀ : Fin N) (n₁ : ℕ) (j₀ : Fin M) {m₁ : ℕ} (hm1_hi : m₁ ≤ M)
    (hm1_gap : m₁ ≤ M - 2 ∨ m₁ = M) {u : Fin N × Fin M}
    (hu_not : u ∉ SimpleGraph.cyclicRect i₀ n₁ j₀ m₁)
    (hplus : (u.1, u.2 + 1) ∈ SimpleGraph.cyclicRect i₀ n₁ j₀ m₁) :
    (u.1, u.2 - 1) ∉ SimpleGraph.cyclicRect i₀ n₁ j₀ m₁ := by
  rw [SimpleGraph.cyclicRect_def, mem_product] at hu_not hplus
  have hu2_not : u.2 ∉ SimpleGraph.cyclicInterval j₀ m₁ := fun h ↦ hu_not ⟨hplus.1, h⟩
  rcases hm1_gap with hgap | rfl
  · rw [SimpleGraph.mem_cyclicInterval hm1_hi] at hplus
    rw [SimpleGraph.mem_cyclicInterval hm1_hi, not_lt] at hu2_not
    have h1v : (1 : Fin M).val = 1 := (Fin.val_one' M).trans (Nat.mod_eq_of_lt (by omega))
    have hadd_v : (u.2 + 1 - j₀).val = ((u.2 - j₀).val + 1) % M := by
      rw [add_sub_right_comm, Fin.val_add, h1v]
    have hltM : (u.2 - j₀).val + 1 ≤ M := (u.2 - j₀).isLt
    have hu2_eq : (u.2 - j₀).val = M - 1 := by
      rcases Nat.lt_or_eq_of_le hltM with hlt' | heq'
      · rw [hadd_v, Nat.mod_eq_of_lt hlt'] at hplus; dsimp only at hplus; omega
      · omega
    have hsub_eq : u.2 - 1 - j₀ = ⟨M - 2, by omega⟩ := by
      rw [sub_right_comm, show u.2 - j₀ = ⟨M - 1, by omega⟩ from Fin.ext hu2_eq]
      apply sub_eq_of_eq_add
      ext; rw [Fin.val_add, h1v]; dsimp only
      rw [Nat.mod_eq_of_lt (by omega : M - 2 + 1 < M)]; omega
    intro hmem
    rw [SimpleGraph.cyclicRect_def, mem_product,
      SimpleGraph.mem_cyclicInterval hm1_hi, hsub_eq] at hmem
    dsimp only at hmem
    omega
  · rw [SimpleGraph.cyclicInterval_eq_univ j₀ rfl] at hu2_not
    exact absurd (mem_univ _) hu2_not

private lemma fin_add_natCast_sub_one_eq_sub_one {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    (i₀ : Fin N) {n₁ : ℕ} (hn1_lo : 1 ≤ n₁) (hn1_lt : n₁ < N) :
    i₀ + ⟨n₁, hn1_lt⟩ - 1 = i₀ + ⟨n₁ - 1, by omega⟩ := by
  have h1v : (1 : Fin N).val = 1 := (Fin.val_one' N).trans (Nat.mod_eq_of_lt (by omega))
  apply sub_eq_of_eq_add
  rw [add_assoc]; congr 1; ext
  rw [Fin.val_add, h1v, Nat.mod_eq_of_lt (by omega : n₁ - 1 + 1 < N),
    Nat.sub_add_cancel hn1_lo]

private lemma fixedCegStep_rectAllD_expand_fst_one (pm : PayoffMatrix) {N M : ℕ}
    (hN : 3 ≤ N) (hM : 3 ≤ M) (hp12 : pm.p2 ≤ pm.p1) (hp34 : pm.p4 ≤ pm.p3)
    (h2c : pm.p3 + 3 * pm.p4 < 2 * pm.p1 + 2 * pm.p2)
    (F : Finset (Fin N × Fin M)) (i₀ : Fin N) {n₁ : ℕ} (hn1_lo : 2 ≤ n₁) (hn1_lt : n₁ < N - 1)
    (j₀ : Fin M) {m₁ : ℕ} (hm1_lo : 2 ≤ m₁) (hm1_gap : m₁ ≤ M - 2 ∨ m₁ = M)
    (hFsub : F ⊆ SimpleGraph.cyclicRect i₀ n₁ j₀ m₁) :
    ∃ c : Fin N × Fin M → Fin N × Fin M,
      (∀ u, (SimpleGraph.toroidalGridGraph N M).Adj u (c u)) ∧
      fixedCegStep pm F (rectAllDConfig i₀ n₁ j₀ m₁) c =
        rectAllDConfig i₀ (n₁ + 1) j₀ m₁ := by
  let : NeZero N := ⟨by omega⟩; let : NeZero M := ⟨by omega⟩
  have hm1_hi : m₁ ≤ M := by rcases hm1_gap with h | rfl <;> omega
  let S := rectAllDConfig i₀ n₁ j₀ m₁
  let target : Fin N := i₀ + ⟨n₁, by omega⟩
  have htarget_not : target ∉ SimpleGraph.cyclicInterval i₀ n₁ := by
    rw [SimpleGraph.mem_cyclicInterval (by omega), add_sub_cancel_left]
    simp
  let c : Fin N × Fin M → Fin N × Fin M :=
    fun u ↦ if u.1 = target ∧ u.2 ∈ SimpleGraph.cyclicInterval j₀ m₁ then (u.1 - 1, u.2)
      else if (u.1, u.2 + 1) ∉ SimpleGraph.cyclicRect i₀ n₁ j₀ m₁ then (u.1, u.2 + 1)
      else (u.1, u.2 - 1)
  have hc_adj : ∀ u, (SimpleGraph.toroidalGridGraph N M).Adj u (c u) := fun u ↦ by
    dsimp only [c]; split_ifs
    · exact Or.inl ⟨SimpleGraph.cycleStep_sub_one (by omega) u.1, rfl⟩
    · exact Or.inr ⟨rfl, SimpleGraph.cycleStep_sub_one (by omega) u.2⟩
    · exact Or.inr ⟨rfl, SimpleGraph.cycleStep_add_one (by omega) u.2⟩
  refine ⟨c, hc_adj, funext fun u ↦ ?_⟩
  by_cases huF : u ∈ F
  · have hu_old : u ∈ SimpleGraph.cyclicRect i₀ n₁ j₀ m₁ := hFsub huF
    have hu_new : u ∈ SimpleGraph.cyclicRect i₀ (n₁ + 1) j₀ m₁ := by
      rw [SimpleGraph.cyclicRect_def, mem_product] at hu_old ⊢
      exact ⟨cyclicInterval_mem_succ_right (by omega) hu_old.1, hu_old.2⟩
    rw [fixedCegStep_apply, ite_eq_left huF, rectAllDConfig_apply, ite_eq_left hu_old,
      rectAllDConfig_apply, ite_eq_left hu_new]
  · rw [fixedCegStep_apply, ite_eq_right huF]
    by_cases htg : u.1 = target ∧ u.2 ∈ SimpleGraph.cyclicInterval j₀ m₁
    · have hu_not : u ∉ SimpleGraph.cyclicRect i₀ n₁ j₀ m₁ := fun h ↦ by
        rw [SimpleGraph.cyclicRect_def, mem_product] at h; exact htarget_not (htg.1 ▸ h.1)
      have huD : S u = Strategy.D := fixedCoopInitConfig_of_notMem hu_not
      have hcu_eq : c u = (i₀ + ⟨n₁ - 1, by omega⟩, u.2) := by
        dsimp only [c]; rw [ite_eq_left htg, htg.1]
        exact Prod.ext (fin_add_natCast_sub_one_eq_sub_one hN i₀ (by omega) (by omega)) rfl
      have hcu_in : c u ∈ SimpleGraph.cyclicRect i₀ n₁ j₀ m₁ := by
        rw [hcu_eq, SimpleGraph.cyclicRect_def, mem_product,
          SimpleGraph.mem_cyclicInterval (by omega), add_sub_cancel_left]
        exact ⟨by dsimp only; omega, htg.2⟩
      have hcuC : S (c u) = Strategy.C := fixedCoopInitConfig_of_mem hcu_in
      have hku_le := coopNeighborCount_rectAllD_notMem_le_one hN hM
        i₀ hn1_lo (by omega) j₀ hm1_lo hm1_hi hm1_gap (Or.inl (by omega)) hu_not
      have hkcu_ge := two_le_coopNeighborCount_rectAllD
        i₀ hn1_lo (by omega) j₀ hm1_lo hm1_hi hcu_in
      have hlt := payoff_defect_one_lt_coop_two pm hp12 hp34 h2c huD hku_le hcuC hkcu_ge
      have hu_new : u ∈ SimpleGraph.cyclicRect i₀ (n₁ + 1) j₀ m₁ := by
        rw [SimpleGraph.cyclicRect_def, mem_product,
          cyclicInterval_succ_right_eq_iff (by omega) i₀ u.1 (by omega)]
        exact ⟨Or.inr htg.1, htg.2⟩
      rw [cegNodeUpdate_of_lt pm S hlt, hcuC, rectAllDConfig_apply, ite_eq_left hu_new]
    · have hcu_eq : c u = if (u.1, u.2 + 1) ∉ SimpleGraph.cyclicRect i₀ n₁ j₀ m₁
          then (u.1, u.2 + 1) else (u.1, u.2 - 1) := by
        dsimp only [c]; rw [ite_eq_right htg]
      by_cases hu_old : u ∈ SimpleGraph.cyclicRect i₀ n₁ j₀ m₁
      · have huC : S u = Strategy.C := fixedCoopInitConfig_of_mem hu_old
        have hku := two_le_coopNeighborCount_rectAllD i₀ hn1_lo (by omega) j₀ hm1_lo hm1_hi hu_old
        have hcu_stay : payoff pm S (c u) ≤ payoff pm S u ∨ S (c u) = Strategy.C := by
          by_cases hcu_in : c u ∈ SimpleGraph.cyclicRect i₀ n₁ j₀ m₁
          · exact Or.inr (fixedCoopInitConfig_of_mem hcu_in)
          · left
            have hcuD : S (c u) = Strategy.D := fixedCoopInitConfig_of_notMem hcu_in
            have hkcu := coopNeighborCount_rectAllD_notMem_le_one hN hM i₀ hn1_lo (by omega)
              j₀ hm1_lo hm1_hi hm1_gap (Or.inl (by omega)) hcu_in
            exact (payoff_defect_one_lt_coop_two pm hp12 hp34 h2c hcuD hkcu huC hku).le
        have hu_new : u ∈ SimpleGraph.cyclicRect i₀ (n₁ + 1) j₀ m₁ := by
          rw [SimpleGraph.cyclicRect_def, mem_product] at hu_old ⊢
          exact ⟨cyclicInterval_mem_succ_right (by omega) hu_old.1, hu_old.2⟩
        rw [rectAllDConfig_apply, ite_eq_left hu_new]
        rcases hcu_stay with hle | hC
        · rw [cegNodeUpdate_of_le pm S hle, huC]
        · rw [cegNodeUpdate_def]; split_ifs <;> assumption
      · have hu_new : u ∉ SimpleGraph.cyclicRect i₀ (n₁ + 1) j₀ m₁ := fun h ↦ by
          rw [SimpleGraph.cyclicRect_def, mem_product,
            cyclicInterval_succ_right_eq_iff (by omega) i₀ u.1 (by omega)] at h
          rcases h with ⟨h1 | h1, h2⟩
          · exact hu_old (by simp [SimpleGraph.cyclicRect_def, h1, h2])
          · exact htg ⟨h1, h2⟩
        have huD : S u = Strategy.D := fixedCoopInitConfig_of_notMem hu_old
        have hcu_not : c u ∉ SimpleGraph.cyclicRect i₀ n₁ j₀ m₁ := by
          rw [hcu_eq]
          by_cases hplus : (u.1, u.2 + 1) ∉ SimpleGraph.cyclicRect i₀ n₁ j₀ m₁
          · rwa [ite_eq_left hplus]
          · rw [ite_eq_right hplus]
            exact snd_add_or_sub_notMem_rect hM i₀ n₁ j₀ hm1_hi hm1_gap hu_old (not_not.mp hplus)
        have hcuD : S (c u) = Strategy.D := fixedCoopInitConfig_of_notMem hcu_not
        rw [rectAllDConfig_apply, ite_eq_right hu_new, cegNodeUpdate_def]
        split_ifs <;> assumption

private lemma fixedCegStep_rectAllD_expand_fst_two (pm : PayoffMatrix) {N M : ℕ}
    [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 3 ≤ M) (hp12 : pm.p2 ≤ pm.p1)
    (hp34 : pm.p4 ≤ pm.p3) (h2c : pm.p3 + 3 * pm.p4 < 2 * pm.p1 + 2 * pm.p2)
    (F : Finset (Fin N × Fin M)) (i₀ : Fin N) {n₁ : ℕ} (hn1_lo : 2 ≤ n₁) (hn1_le : n₁ + 2 ≤ N)
    (j₀ : Fin M) {m₁ : ℕ} (hm1_lo : 2 ≤ m₁) (hm1_gap : m₁ ≤ M - 2 ∨ m₁ = M)
    (hFsub : F ⊆ SimpleGraph.cyclicRect i₀ n₁ j₀ m₁) :
    ∃ c : Fin N × Fin M → Fin N × Fin M,
      (∀ u, (SimpleGraph.toroidalGridGraph N M).Adj u (c u)) ∧
      fixedCegStep pm F (rectAllDConfig i₀ n₁ j₀ m₁) c =
        rectAllDConfig (i₀ - 1) (n₁ + 2) j₀ m₁ := by
  have hm1_hi : m₁ ≤ M := by rcases hm1_gap with h | rfl <;> omega
  let S := rectAllDConfig i₀ n₁ j₀ m₁
  let tR : Fin N := i₀ + ⟨n₁, by omega⟩
  let tL : Fin N := i₀ - 1
  have htR_not : tR ∉ SimpleGraph.cyclicInterval i₀ n₁ := by
    rw [SimpleGraph.mem_cyclicInterval (by omega), add_sub_cancel_left]
    simp
  have htL_not : tL ∉ SimpleGraph.cyclicInterval i₀ n₁ := by
    rw [SimpleGraph.mem_cyclicInterval (by omega), show tL - i₀ = -1 by dsimp [tL]; abel]
    have h1v : (1 : Fin N).val = 1 := (Fin.val_one' N).trans (Nat.mod_eq_of_lt (by omega))
    have hneg : ((-1 : Fin N)).val = N - 1 := by
      have : (-1 : Fin N) = ⟨N - 1, by omega⟩ := by
        apply neg_eq_of_add_eq_zero_left; ext; rw [Fin.val_add, h1v]
        simp [Nat.sub_add_cancel (by omega : 1 ≤ N)]
      rw [this]
    rw [hneg]; omega
  let c : Fin N × Fin M → Fin N × Fin M := fun u ↦
    if u.1 = tR ∧ u.2 ∈ SimpleGraph.cyclicInterval j₀ m₁ then (u.1 - 1, u.2)
    else if u.1 = tL ∧ u.2 ∈ SimpleGraph.cyclicInterval j₀ m₁ then (u.1 + 1, u.2)
    else if (u.1, u.2 + 1) ∉ SimpleGraph.cyclicRect i₀ n₁ j₀ m₁ then (u.1, u.2 + 1)
    else (u.1, u.2 - 1)
  have hc_adj : ∀ u, (SimpleGraph.toroidalGridGraph N M).Adj u (c u) := fun u ↦ by
    dsimp only [c]; split_ifs
    · exact Or.inl ⟨SimpleGraph.cycleStep_sub_one (by omega) u.1, rfl⟩
    · exact Or.inl ⟨SimpleGraph.cycleStep_add_one (by omega) u.1, rfl⟩
    · exact Or.inr ⟨rfl, SimpleGraph.cycleStep_sub_one (by omega) u.2⟩
    · exact Or.inr ⟨rfl, SimpleGraph.cycleStep_add_one (by omega) u.2⟩
  have hmem_new : ∀ u : Fin N × Fin M, u ∈ SimpleGraph.cyclicRect (i₀ - 1) (n₁ + 2) j₀ m₁ ↔
      u ∈ SimpleGraph.cyclicRect i₀ n₁ j₀ m₁ ∨
        (u.1 = tR ∧ u.2 ∈ SimpleGraph.cyclicInterval j₀ m₁) ∨
        (u.1 = tL ∧ u.2 ∈ SimpleGraph.cyclicInterval j₀ m₁) := fun u ↦ by
    rw [SimpleGraph.cyclicRect_def, SimpleGraph.cyclicRect_def, mem_product, mem_product]
    have h1v : (1 : Fin N).val = 1 := (Fin.val_one' N).trans (Nat.mod_eq_of_lt (by omega))
    have hsub : (u.1 - (i₀ - 1)).val < n₁ + 2 ↔
        (u.1 - i₀).val < n₁ ∨ u.1 = tR ∨ u.1 = tL := by
      rw [show u.1 - (i₀ - 1) = (u.1 - i₀) + 1 by abel]
      by_cases huL : u.1 = tL
      · have h0 : u.1 - i₀ + 1 = 0 := by rw [huL]; dsimp [tL]; abel
        rw [h0, Fin.val_zero]; exact iff_of_true (by omega) (Or.inr (Or.inr huL))
      · have hne0 : (u.1 - i₀) + 1 ≠ 0 := fun h ↦ huL (by
          dsimp [tL]; rw [← sub_eq_zero]
          rw [show u.1 - (i₀ - 1) = (u.1 - i₀) + 1 by abel]; exact h)
        have hnot : (u.1 - i₀).val ≠ N - 1 := fun h ↦ hne0 (by
          ext; rw [Fin.val_add, h, h1v, Nat.sub_add_cancel (by omega : 1 ≤ N), Nat.mod_self,
            Fin.val_zero])
        have hadd : ((u.1 - i₀) + 1).val = (u.1 - i₀).val + 1 := by
          rw [Fin.val_add, h1v, Nat.mod_eq_of_lt (by have := (u.1 - i₀).isLt; omega)]
        rw [hadd]; constructor
        · intro hlt
          rcases Nat.lt_or_eq_of_le (by omega : (u.1 - i₀).val ≤ n₁) with h | h
          · exact Or.inl h
          · right; left; exact eq_add_of_sub_eq' (Fin.ext h)
        · rintro (hlt | huR | hL)
          · omega
          · rw [huR]; dsimp only [tR]; rw [add_sub_cancel_left]; dsimp only; omega
          · exact absurd hL huL
    rw [SimpleGraph.mem_cyclicInterval (by omega), SimpleGraph.mem_cyclicInterval (by omega), hsub,
      SimpleGraph.mem_cyclicInterval (by omega)]
    constructor
    · rintro ⟨h1 | h1 | h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨Or.inl h1, h2⟩
      · exact ⟨Or.inr (Or.inl h1), h2⟩
      · exact ⟨Or.inr (Or.inr h1), h2⟩
  refine ⟨c, hc_adj, funext fun u ↦ ?_⟩
  by_cases huF : u ∈ F
  · have hu_old := hFsub huF
    have hu_new := (hmem_new u).mpr (Or.inl hu_old)
    rw [fixedCegStep_apply, ite_eq_left huF, rectAllDConfig_apply, ite_eq_left hu_old,
      rectAllDConfig_apply, ite_eq_left hu_new]
  · rw [fixedCegStep_apply, ite_eq_right huF]
    have hflip : ∀ u : Fin N × Fin M, u ∉ SimpleGraph.cyclicRect i₀ n₁ j₀ m₁ →
        c u ∈ SimpleGraph.cyclicRect i₀ n₁ j₀ m₁ →
        ((u.1 = tR ∧ u.2 ∈ SimpleGraph.cyclicInterval j₀ m₁) ∨
          (u.1 = tL ∧ u.2 ∈ SimpleGraph.cyclicInterval j₀ m₁)) →
        cegNodeUpdate pm S u (c u) = Strategy.C := fun u hu_not hcu_in _ ↦ by
      have huD : S u = Strategy.D := fixedCoopInitConfig_of_notMem hu_not
      have hcuC : S (c u) = Strategy.C := fixedCoopInitConfig_of_mem hcu_in
      have hk_le := coopNeighborCount_rectAllD_notMem_le_one hN hM
        i₀ hn1_lo (by omega) j₀ hm1_lo hm1_hi hm1_gap (Or.inl (by omega)) hu_not
      have hkc_ge := two_le_coopNeighborCount_rectAllD
        i₀ hn1_lo (by omega) j₀ hm1_lo hm1_hi hcu_in
      have hlt := payoff_defect_one_lt_coop_two pm hp12 hp34 h2c huD hk_le hcuC hkc_ge
      rw [cegNodeUpdate_of_lt pm S hlt, hcuC]
    by_cases htgR : u.1 = tR ∧ u.2 ∈ SimpleGraph.cyclicInterval j₀ m₁
    · have hu_not : u ∉ SimpleGraph.cyclicRect i₀ n₁ j₀ m₁ := fun h ↦ by
        rw [SimpleGraph.cyclicRect_def, mem_product] at h; exact htR_not (htgR.1 ▸ h.1)
      have hcu_eq : c u = (i₀ + ⟨n₁ - 1, by omega⟩, u.2) := by
        dsimp only [c]; rw [ite_eq_left htgR, htgR.1]
        exact Prod.ext (fin_add_natCast_sub_one_eq_sub_one hN i₀ (by omega) (by omega)) rfl
      have hcu_in : c u ∈ SimpleGraph.cyclicRect i₀ n₁ j₀ m₁ := by
        rw [hcu_eq, SimpleGraph.cyclicRect_def, mem_product,
          SimpleGraph.mem_cyclicInterval (by omega), add_sub_cancel_left]
        exact ⟨by dsimp only; omega, htgR.2⟩
      rw [hflip u hu_not hcu_in (Or.inl htgR),
        rectAllDConfig_apply, ite_eq_left ((hmem_new u).mpr (Or.inr (Or.inl htgR)))]
    · by_cases htgL : u.1 = tL ∧ u.2 ∈ SimpleGraph.cyclicInterval j₀ m₁
      · have hu_not : u ∉ SimpleGraph.cyclicRect i₀ n₁ j₀ m₁ := fun h ↦ by
          rw [SimpleGraph.cyclicRect_def, mem_product] at h; exact htL_not (htgL.1 ▸ h.1)
        have hcu_eq : c u = (i₀, u.2) := by
          dsimp only [c]; rw [ite_eq_right htgR, ite_eq_left htgL, htgL.1]; dsimp [tL]; simp
        have hcu_in : c u ∈ SimpleGraph.cyclicRect i₀ n₁ j₀ m₁ := by
          rw [hcu_eq, SimpleGraph.cyclicRect_def, mem_product]
          exact ⟨cyclicInterval_mem_zero i₀ (by omega), htgL.2⟩
        rw [hflip u hu_not hcu_in (Or.inr htgL),
          rectAllDConfig_apply, ite_eq_left ((hmem_new u).mpr (Or.inr (Or.inr htgL)))]
      · have hcu_eq : c u = if (u.1, u.2 + 1) ∉ SimpleGraph.cyclicRect i₀ n₁ j₀ m₁
            then (u.1, u.2 + 1) else (u.1, u.2 - 1) := by
          dsimp only [c]; rw [ite_eq_right htgR, ite_eq_right htgL]
        by_cases hu_old : u ∈ SimpleGraph.cyclicRect i₀ n₁ j₀ m₁
        · have huC : S u = Strategy.C := fixedCoopInitConfig_of_mem hu_old
          have hku := two_le_coopNeighborCount_rectAllD
            i₀ hn1_lo (by omega) j₀ hm1_lo hm1_hi hu_old
          have hcu_stay : payoff pm S (c u) ≤ payoff pm S u ∨ S (c u) = Strategy.C := by
            by_cases hcu_in : c u ∈ SimpleGraph.cyclicRect i₀ n₁ j₀ m₁
            · exact Or.inr (fixedCoopInitConfig_of_mem hcu_in)
            · left
              have hcuD : S (c u) = Strategy.D := fixedCoopInitConfig_of_notMem hcu_in
              have hkcu := coopNeighborCount_rectAllD_notMem_le_one hN hM i₀ hn1_lo (by omega)
                j₀ hm1_lo hm1_hi hm1_gap (Or.inl (by omega)) hcu_in
              exact (payoff_defect_one_lt_coop_two pm hp12 hp34 h2c hcuD hkcu huC hku).le
          rw [rectAllDConfig_apply, ite_eq_left ((hmem_new u).mpr (Or.inl hu_old))]
          rcases hcu_stay with hle | hC
          · rw [cegNodeUpdate_of_le pm S hle, huC]
          · rw [cegNodeUpdate_def]; split_ifs <;> assumption
        · have hu_new : u ∉ SimpleGraph.cyclicRect (i₀ - 1) (n₁ + 2) j₀ m₁ := fun h ↦ by
            rcases (hmem_new u).mp h with h1 | h2 | h3
            exacts [hu_old h1, htgR h2, htgL h3]
          have huD : S u = Strategy.D := fixedCoopInitConfig_of_notMem hu_old
          have hcu_not : c u ∉ SimpleGraph.cyclicRect i₀ n₁ j₀ m₁ := by
            rw [hcu_eq]
            by_cases hplus : (u.1, u.2 + 1) ∉ SimpleGraph.cyclicRect i₀ n₁ j₀ m₁
            · rwa [ite_eq_left hplus]
            · rw [ite_eq_right hplus]
              exact snd_add_or_sub_notMem_rect hM i₀ n₁ j₀ hm1_hi hm1_gap hu_old (not_not.mp hplus)
          have hcuD : S (c u) = Strategy.D := fixedCoopInitConfig_of_notMem hcu_not
          rw [rectAllDConfig_apply, ite_eq_right hu_new, cegNodeUpdate_def]
          split_ifs <;> assumption

private lemma exists_cegWalk_expand_fst_to_N (pm : PayoffMatrix) {N M : ℕ}
    (hN : 3 ≤ N) (hM : 3 ≤ M) (hp12 : pm.p2 ≤ pm.p1) (hp34 : pm.p4 ≤ pm.p3)
    (h2c : pm.p3 + 3 * pm.p4 < 2 * pm.p1 + 2 * pm.p2)
    (F : Finset (Fin N × Fin M)) (j₀ : Fin M) {m₁ : ℕ} (hm1_lo : 2 ≤ m₁)
    (hm1_gap : m₁ ≤ M - 2 ∨ m₁ = M) (d : ℕ) :
    ∀ (i₀ : Fin N) (n₁ : ℕ), 2 ≤ n₁ → (n₁ ≤ N - 2 ∨ n₁ = N) → N - n₁ ≤ d →
      F ⊆ SimpleGraph.cyclicRect i₀ n₁ j₀ m₁ →
      ∃ k ≤ d, ∃ c : ℕ → StrategyConfig N M → Fin N × Fin M → Fin N × Fin M,
        (∀ t s u, (SimpleGraph.toroidalGridGraph N M).Adj u (c t s u)) ∧
        cegTraj pm F (rectAllDConfig i₀ n₁ j₀ m₁) c k = rectAllDConfig i₀ N j₀ m₁ := by
  let : NeZero N := ⟨by omega⟩; let : NeZero M := ⟨by omega⟩
  have hrect_univ : ∀ a b : Fin N, rectAllDConfig a N j₀ m₁ = rectAllDConfig b N j₀ m₁ := by
    intro a b; funext u
    simp [SimpleGraph.cyclicRect_def,
      SimpleGraph.cyclicInterval_eq_univ a rfl, SimpleGraph.cyclicInterval_eq_univ b rfl]
  have hprepend : ∀ {s₀ s₁ s₂ : StrategyConfig N M} {d' : ℕ}
      (c₁ : Fin N × Fin M → Fin N × Fin M),
      (∀ u, (SimpleGraph.toroidalGridGraph N M).Adj u (c₁ u)) →
      fixedCegStep pm F s₀ c₁ = s₁ →
      (∃ k ≤ d', ∃ crest : ℕ → StrategyConfig N M → Fin N × Fin M → Fin N × Fin M,
        (∀ t s u, (SimpleGraph.toroidalGridGraph N M).Adj u (crest t s u)) ∧
        cegTraj pm F s₁ crest k = s₂) →
      ∃ k ≤ d' + 1, ∃ c : ℕ → StrategyConfig N M → Fin N × Fin M → Fin N × Fin M,
        (∀ t s u, (SimpleGraph.toroidalGridGraph N M).Adj u (c t s u)) ∧
        cegTraj pm F s₀ c k = s₂ := by
    intro s₀ s₁ s₂ d' c₁ hc₁ hstep ⟨k', hk', crest, hcr_adj, hcr⟩
    let c : ℕ → StrategyConfig N M → Fin N × Fin M → Fin N × Fin M :=
      fun t s u ↦ if t = 0 then c₁ u else crest (t - 1) s u
    refine ⟨k' + 1, by omega, c, fun t s u ↦ by
      dsimp only [c]; split_ifs <;> [exact hc₁ u; exact hcr_adj (t - 1) s u], ?_⟩
    have hshift : ∀ m, cegTraj pm F s₀ c (m + 1) = cegTraj pm F s₁ crest m := fun m ↦ by
      induction m with
      | zero =>
        rw [cegTraj_succ, cegTraj_zero, show c 0 s₀ = c₁ by funext; simp [c], hstep, cegTraj_zero]
      | succ m ihm =>
        rw [cegTraj_succ, ihm, cegTraj_succ,
          show c (m + 1) (cegTraj pm F s₁ crest m) = crest m (cegTraj pm F s₁ crest m) by
            funext; simp [c]]
    rw [hshift k', hcr]
  induction d with
  | zero =>
    intro i₀ n₁ _ hn1_gap hd _
    have hn1_eq : n₁ = N := by rcases hn1_gap with h | rfl <;> omega
    subst hn1_eq
    exact ⟨0, le_rfl, fun _ _ u ↦ (u.1 + 1, u.2), fun _ _ u ↦
      Or.inl ⟨SimpleGraph.cycleStep_add_one (by omega) u.1, rfl⟩, cegTraj_zero _ _ _ _⟩
  | succ d ih =>
    intro i₀ n₁ hn1_lo hn1_gap hd hFsub
    rcases hn1_gap with hn1_le2 | rfl
    · rcases (by omega : n₁ = N - 2 ∨ n₁ = N - 3 ∨ n₁ ≤ N - 4) with h2 | h3 | h4
      · have hle2 : n₁ + 2 ≤ N := by omega
        obtain ⟨c₂, hc₂_adj, hc₂_step⟩ := fixedCegStep_rectAllD_expand_fst_two pm hN hM hp12 hp34
          h2c F i₀ hn1_lo hle2 j₀ hm1_lo hm1_gap hFsub
        have heq_univ : rectAllDConfig (i₀ - 1) (n₁ + 2) j₀ m₁ = rectAllDConfig i₀ N j₀ m₁ := by
          rw [show n₁ + 2 = N by omega, hrect_univ]
        exact hprepend c₂ hc₂_adj hc₂_step ⟨0, Nat.zero_le _, fun _ _ u ↦ (u.1 + 1, u.2),
          fun _ _ u ↦ Or.inl ⟨SimpleGraph.cycleStep_add_one (by omega) u.1, rfl⟩,
          (cegTraj_zero _ _ _ _).trans heq_univ⟩
      · have hlt : n₁ < N - 1 := by omega
        obtain ⟨c₁, hc₁_adj, hc₁_step⟩ := fixedCegStep_rectAllD_expand_fst_one pm hN hM hp12 hp34
          h2c F i₀ hn1_lo hlt j₀ hm1_lo hm1_gap hFsub
        have hFsub' : F ⊆ SimpleGraph.cyclicRect i₀ (n₁ + 1) j₀ m₁ := fun u hu ↦ by
          have h := hFsub hu; rw [SimpleGraph.cyclicRect_def, mem_product] at h ⊢
          exact ⟨cyclicInterval_mem_succ_right (by omega) h.1, h.2⟩
        exact hprepend c₁ hc₁_adj hc₁_step
          (ih i₀ (n₁ + 1) (by omega) (Or.inl (by omega)) (by omega) hFsub')
      · have hle2 : n₁ + 2 ≤ N := by omega
        obtain ⟨c₂, hc₂_adj, hc₂_step⟩ := fixedCegStep_rectAllD_expand_fst_two pm hN hM hp12 hp34
          h2c F i₀ hn1_lo hle2 j₀ hm1_lo hm1_gap hFsub
        have hFsub' : F ⊆ SimpleGraph.cyclicRect (i₀ - 1) (n₁ + 2) j₀ m₁ := fun u hu ↦ by
          have h := hFsub hu; rw [SimpleGraph.cyclicRect_def, mem_product] at h ⊢
          exact ⟨cyclicInterval_mem_succ_right (by omega)
            (cyclicInterval_mem_succ_left (by omega) h.1), h.2⟩
        obtain ⟨k', hk', crest, hcr_adj, hcr⟩ :=
          ih (i₀ - 1) (n₁ + 2) (by omega) (Or.inl (by omega)) (by omega) hFsub'
        rw [hrect_univ (i₀ - 1) i₀] at hcr
        exact hprepend c₂ hc₂_adj hc₂_step ⟨k', hk', crest, hcr_adj, hcr⟩
    · exact ⟨0, Nat.zero_le _, fun _ _ u ↦ (u.1 + 1, u.2), fun _ _ u ↦
        Or.inl ⟨SimpleGraph.cycleStep_add_one (by omega) u.1, rfl⟩, cegTraj_zero _ _ _ _⟩

private lemma finiteTimeReachable_expand_fst_to_N (pm : PayoffMatrix) {N M : ℕ}
    (hN : 5 ≤ N) (hM : 5 ≤ M) (hp12 : pm.p2 ≤ pm.p1) (hp34 : pm.p4 ≤ pm.p3)
    (h2c : pm.p3 + 3 * pm.p4 < 2 * pm.p1 + 2 * pm.p2)
    (i₀ : Fin N) (N₁ : ℕ) (j₀ : Fin M) (M₁ : ℕ)
    (hN1_lo : 2 ≤ N₁) (hN1_gap : N₁ ≤ N - 2 ∨ N₁ = N)
    (hM1_lo : 2 ≤ M₁) (hM1_gap : M₁ ≤ M - 2 ∨ M₁ = M) :
    FiniteTimeReachable pm (SimpleGraph.cyclicRect i₀ N₁ j₀ M₁)
      {rectAllDConfig i₀ N j₀ M₁} {rectAllDConfig i₀ N₁ j₀ M₁} := by
  rw [finiteTimeReachable_def]
  refine ⟨N + 1, by omega, fun s₀ hs₀ ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hs₀; subst hs₀
  obtain ⟨k, hk, c, hc_adj, htraj⟩ := exists_cegWalk_expand_fst_to_N pm (by omega) (by omega)
    hp12 hp34 h2c (SimpleGraph.cyclicRect i₀ N₁ j₀ M₁) j₀ hM1_lo hM1_gap N i₀ N₁ hN1_lo
    hN1_gap (Nat.sub_le N N₁) Subset.rfl
  exact ⟨k, by omega, c, hc_adj, by rw [← cegTraj_eq_rec, htraj, Set.mem_singleton_iff]⟩

private lemma finiteTimeReachable_expand_snd_to_allC (pm : PayoffMatrix) {N M : ℕ}
    (hN : 5 ≤ N) (hM : 5 ≤ M) (hp12 : pm.p2 ≤ pm.p1) (hp34 : pm.p4 ≤ pm.p3)
    (h2c : pm.p3 + 3 * pm.p4 < 2 * pm.p1 + 2 * pm.p2)
    (i₀ : Fin N) (N₁ : ℕ) (j₀ : Fin M) (M₁ : ℕ)
    (_hN1_lo : 2 ≤ N₁) (hN1_gap : N₁ ≤ N - 2 ∨ N₁ = N)
    (hM1_lo : 2 ≤ M₁) (hM1_gap : M₁ ≤ M - 2 ∨ M₁ = M) :
    FiniteTimeReachable pm (SimpleGraph.cyclicRect i₀ N₁ j₀ M₁)
      {allC N M} {rectAllDConfig i₀ N j₀ M₁} := by
  let : NeZero N := ⟨by omega⟩; let : NeZero M := ⟨by omega⟩
  let φ := SimpleGraph.toroidalGridSwapIso N M
  have hN1_hi : N₁ ≤ N := by rcases hN1_gap with h | rfl <;> omega
  have hF_swap : (SimpleGraph.cyclicRect i₀ N₁ j₀ M₁).map φ.toEquiv.toEmbedding =
      SimpleGraph.cyclicRect j₀ M₁ i₀ N₁ := cyclicRect_map_swap i₀ N₁ j₀ M₁
  have hF_sub : SimpleGraph.cyclicRect j₀ M₁ i₀ N₁ ⊆ SimpleGraph.cyclicRect j₀ M₁ i₀ N := by
    intro u hu; rw [SimpleGraph.cyclicRect_def, mem_product] at hu ⊢
    exact ⟨hu.1, (SimpleGraph.mem_cyclicInterval le_rfl).mpr
      ((SimpleGraph.mem_cyclicInterval hN1_hi).mp hu.2 |>.trans_le hN1_hi)⟩
  have hreach_swap : FiniteTimeReachable pm (SimpleGraph.cyclicRect j₀ M₁ i₀ N₁)
      {rectAllDConfig j₀ M i₀ N} {rectAllDConfig j₀ M₁ i₀ N} := by
    rw [finiteTimeReachable_def]
    refine ⟨M + 1, by omega, fun s₀ hs₀ ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hs₀; subst hs₀
    obtain ⟨k, hk, c, hc_adj, htraj⟩ := exists_cegWalk_expand_fst_to_N pm (by omega) (by omega)
      hp12 hp34 h2c (SimpleGraph.cyclicRect j₀ M₁ i₀ N₁) i₀ (m₁ := N) (by omega) (Or.inr rfl)
      M j₀ M₁ hM1_lo hM1_gap (Nat.sub_le M M₁) hF_sub
    exact ⟨k, by omega, c, hc_adj, by rw [← cegTraj_eq_rec, htraj, Set.mem_singleton_iff]⟩
  have htrans := finiteTimeReachable_map_iso pm φ.symm (SimpleGraph.cyclicRect j₀ M₁ i₀ N₁)
    (A₁' := {allC N M}) (A₂' := {rectAllDConfig i₀ N j₀ M₁})
    (fun s hs ↦ by
      rw [Set.mem_singleton_iff] at hs; subst hs; rw [Set.mem_singleton_iff]; funext ⟨x, y⟩
      simp only [Function.comp_apply, RelIso.symm_symm, φ, SimpleGraph.toroidalGridSwapIso_apply,
        rectAllDConfig_apply, allC_apply, ite_eq_left_iff]
      intro hnot; exfalso; apply hnot
      rw [SimpleGraph.cyclicRect_def, SimpleGraph.cyclicInterval_eq_univ j₀ rfl,
        SimpleGraph.cyclicInterval_eq_univ i₀ rfl]
      exact mem_product.mpr ⟨mem_univ _, mem_univ _⟩)
    (fun s' hs' ↦ by
      rw [Set.mem_singleton_iff] at hs'; subst hs'; rw [Set.mem_singleton_iff]; funext ⟨y, x⟩
      simp only [Function.comp_apply, φ, SimpleGraph.toroidalGridSwapIso_symm_apply,
        rectAllDConfig_apply, SimpleGraph.cyclicRect_def, mem_product,
        SimpleGraph.cyclicInterval_eq_univ i₀ rfl, mem_univ, true_and, and_true])
    hreach_swap
  have hmap_back : (SimpleGraph.cyclicRect j₀ M₁ i₀ N₁).map φ.symm.toEquiv.toEmbedding =
      SimpleGraph.cyclicRect i₀ N₁ j₀ M₁ := by
    rw [← hF_swap, Finset.map_map]; ext u; simp
  rwa [hmap_back] at htrans

/-- Step 5 of rectangular cooperation control: starting from `rectAllDConfig i₀ N₁ j₀ M₁`,
`{allC N M}` is uniformly finite-time reachable under $F$-CEG when $2 p_1 + 2 p_2 > p_3 + 3 p_4$. -/
theorem finiteTimeReachable_allC_of_rectAllD (pm : PayoffMatrix) {N M : ℕ} (hN : 5 ≤ N)
    (hM : 5 ≤ M) (i₀ : Fin N) (N₁ : ℕ) (j₀ : Fin M) (M₁ : ℕ)
    (hrect : IsValidCoopRect N M N₁ M₁) (hpm : IsConvergentPayoff pm)
    (h2c : pm.p3 + 3 * pm.p4 < 2 * pm.p1 + 2 * pm.p2) :
    FiniteTimeReachable pm (SimpleGraph.cyclicRect i₀ N₁ j₀ M₁)
      {allC N M} {rectAllDConfig i₀ N₁ j₀ M₁} := by
  obtain ⟨hp12, hp34, _⟩ := (isConvergentPayoff_iff pm).mp hpm
  rw [isValidCoopRect_iff] at hrect
  have hN1_lo : 2 ≤ N₁ := by rcases hrect.1 with ⟨h, _⟩ | rfl <;> omega
  have hN1_gap : N₁ ≤ N - 2 ∨ N₁ = N := by rcases hrect.1 with ⟨_, h⟩ | rfl <;> omega
  have hM1_lo : 2 ≤ M₁ := by rcases hrect.2 with ⟨h, _⟩ | rfl <;> omega
  have hM1_gap : M₁ ≤ M - 2 ∨ M₁ = M := by rcases hrect.2 with ⟨_, h⟩ | rfl <;> omega
  exact finiteTimeReachable_trans pm (SimpleGraph.cyclicRect i₀ N₁ j₀ M₁)
    (finiteTimeReachable_expand_snd_to_allC pm hN hM hp12.le hp34.le h2c i₀ N₁ j₀ M₁
      hN1_lo hN1_gap hM1_lo hM1_gap)
    (finiteTimeReachable_expand_fst_to_N pm hN hM hp12.le hp34.le h2c i₀ N₁ j₀ M₁
      hN1_lo hN1_gap hM1_lo hM1_gap)

/-- Complete Steps 1–5: `{allC N M}` is uniformly finite-time reachable under $F$-CEG from
`{s | ∀ u ∈ F, s u = Strategy.C}` for any `F = SimpleGraph.cyclicRect i₀ N₁ j₀ M₁` with
`IsValidCoopRect N M N₁ M₁` ($N, M \ge 5$). -/
theorem finiteTimeReachable_allC_of_validCoopRect (pm : PayoffMatrix) {N M : ℕ} (hN : 5 ≤ N)
    (hM : 5 ≤ M) (i₀ : Fin N) (N₁ : ℕ) (j₀ : Fin M) (M₁ : ℕ)
    (hrect : IsValidCoopRect N M N₁ M₁) (hpm : IsConvergentPayoff pm)
    (hdisj : DisjointEdgePayoffs pm) (h2c : pm.p3 + 3 * pm.p4 < 2 * pm.p1 + 2 * pm.p2) :
    FiniteTimeReachable pm (SimpleGraph.cyclicRect i₀ N₁ j₀ M₁)
      {allC N M} {s | ∀ u ∈ SimpleGraph.cyclicRect i₀ N₁ j₀ M₁, s u = Strategy.C} := by
  let : NeZero N := ⟨by omega⟩; let : NeZero M := ⟨by omega⟩
  by_cases hproper : (N₁, M₁) = (N, M)
  · have hNM_eq := Prod.mk.inj hproper
    have hN1_eq : N₁ = N := hNM_eq.1
    have hM1_eq : M₁ = M := hNM_eq.2
    rw [finiteTimeReachable_def]
    refine ⟨1, zero_lt_one, fun s₀ hs₀ ↦ ⟨0, by omega, fun _ _ u ↦ (u.1 + 1, u.2),
      fun _ _ u ↦ Or.inl ⟨SimpleGraph.cycleStep_add_one (by omega) u.1, rfl⟩, ?_⟩⟩
    rw [Set.mem_singleton_iff]; funext u
    have hu : u ∈ SimpleGraph.cyclicRect i₀ N₁ j₀ M₁ := by
      rw [SimpleGraph.cyclicRect_def, SimpleGraph.cyclicInterval_eq_univ i₀ hN1_eq,
        SimpleGraph.cyclicInterval_eq_univ j₀ hM1_eq]
      exact mem_product.mpr ⟨mem_univ _, mem_univ _⟩
    exact (hs₀ u hu).trans (allC_apply N M u).symm
  · have hsteps14 := finiteTimeReachable_rectAllD_or_allC pm hN hM i₀ N₁ j₀ M₁
      hrect hproper hpm hdisj h2c
    have hstep5 := finiteTimeReachable_allC_of_rectAllD pm hN hM i₀ N₁ j₀ M₁ hrect hpm h2c
    have hcombine : FiniteTimeReachable pm (SimpleGraph.cyclicRect i₀ N₁ j₀ M₁)
        {allC N M} {rectAllDConfig i₀ N₁ j₀ M₁, allC N M} := by
      rw [finiteTimeReachable_def] at hstep5 ⊢
      obtain ⟨t₅, ht₅, hreach₅⟩ := hstep5
      refine ⟨t₅, ht₅, fun s₀ hs₀ ↦ ?_⟩
      rcases hs₀ with rfl | rfl
      · exact hreach₅ _ rfl
      · exact ⟨0, Nat.zero_le _, fun _ _ u ↦ (u.1 + 1, u.2), fun _ _ u ↦
          Or.inl ⟨SimpleGraph.cycleStep_add_one (by omega) u.1, rfl⟩, rfl⟩
    exact finiteTimeReachable_trans pm (SimpleGraph.cyclicRect i₀ N₁ j₀ M₁) hcombine hsteps14

/-- **Theorem 4 (Control to Total Cooperation)**: On $\mathcal{G}_{N,M}$
with $N, M \ge 5$, let `F = SimpleGraph.cyclicRect i₀ N₁ j₀ M₁` satisfy `IsValidCoopRect N M N₁ M₁`.
Under Assumption (A1), `DisjointEdgePayoffs`, and either (i) Prisoner's Dilemma
($p_3 > p_1 > p_4 > p_2$ with $2 p_1 + 2 p_2 > p_3 + 3 p_4$) or (ii) Snowdrift
($p_3 > p_1 > p_2 > p_4$ with $2 p_3 + 2 p_4 > 2 p_1 + 2 p_2 > p_3 + 3 p_4 > 4 p_2$), for any
initial distribution supported on `{s | ∀ u ∈ F, s u = Strategy.C}`, the $F$-SEG converges in
finite time almost surely to `allC N M`. -/
theorem rectCoopControl_ae_converges_allC {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (rule : ImitationRule N M) (hN : 5 ≤ N) (hM : 5 ≤ M)
    (i₀ : Fin N) (N₁ : ℕ) (j₀ : Fin M) (M₁ : ℕ) (hrect : IsValidCoopRect N M N₁ M₁)
    (hpay : ((rule.payoff.p3 > rule.payoff.p1 ∧ rule.payoff.p1 > rule.payoff.p4 ∧
          rule.payoff.p4 > rule.payoff.p2) ∧
        rule.payoff.p3 + 3 * rule.payoff.p4 < 2 * rule.payoff.p1 + 2 * rule.payoff.p2) ∨
      ((rule.payoff.p3 > rule.payoff.p1 ∧ rule.payoff.p1 > rule.payoff.p2 ∧
          rule.payoff.p2 > rule.payoff.p4) ∧
        2 * rule.payoff.p3 + 2 * rule.payoff.p4 > 2 * rule.payoff.p1 + 2 * rule.payoff.p2 ∧
        2 * rule.payoff.p1 + 2 * rule.payoff.p2 > rule.payoff.p3 + 3 * rule.payoff.p4 ∧
        rule.payoff.p3 + 3 * rule.payoff.p4 > 4 * rule.payoff.p2))
    (hdisj : DisjointEdgePayoffs rule.payoff)
    {μ₀ : Measure (StrategyConfig N M)} [IsProbabilityMeasure μ₀] {P : Measure Ω}
    {S : ℕ → Ω → StrategyConfig N M}
    (hS : ProbabilityTheory.HasLaw (fun ω n ↦ S n ω)
      (fixedSegTrajMeasure rule (by omega) (by omega) (SimpleGraph.cyclicRect i₀ N₁ j₀ M₁) μ₀) P)
    (hμ₀ : μ₀ {s | ∀ u ∈ SimpleGraph.cyclicRect i₀ N₁ j₀ M₁, s u = Strategy.C}ᶜ = 0) :
    ∀ᵐ ω ∂P, ∃ T : ℕ, ∀ t ≥ T, S t ω = allC N M := by
  obtain ⟨hpm, h2c⟩ := isConvergentPayoff_of_rectCoop hpay
  let F := SimpleGraph.cyclicRect i₀ N₁ j₀ M₁
  have hinv := isKernelInvariant_fixedSet rule (by omega : 3 ≤ N) (by omega : 3 ≤ M) F
    (fun _ ↦ Strategy.C)
  have hreach := finiteTimeReachable_allC_of_validCoopRect rule.payoff hN hM i₀ N₁ j₀ M₁
    hrect hpm hdisj h2c
  filter_upwards [hasLaw_ae_reach_of_finiteTimeReachable rule (by omega) (by omega) F hS hinv
      hreach hμ₀,
    hasLaw_ae_stabilize_of_reach_equilibrium rule (by omega) (by omega) F hS] with ω ⟨T, hT⟩ hstab
  rw [Set.mem_singleton_iff] at hT
  exact ⟨T, fun t ht ↦ (hstab T (hT ▸ isEquilibriumEdgeConfig_allC rule.payoff N M) t ht).trans hT⟩

/-- Hitting-form corollary of **Theorem 4**: almost every $F$-SEG
trajectory reaches `allC N M` in finite time. -/
theorem rectCoopControl_ae_reach_allC {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (rule : ImitationRule N M) (hN : 5 ≤ N) (hM : 5 ≤ M)
    (i₀ : Fin N) (N₁ : ℕ) (j₀ : Fin M) (M₁ : ℕ) (hrect : IsValidCoopRect N M N₁ M₁)
    (hpay : ((rule.payoff.p3 > rule.payoff.p1 ∧ rule.payoff.p1 > rule.payoff.p4 ∧
          rule.payoff.p4 > rule.payoff.p2) ∧
        rule.payoff.p3 + 3 * rule.payoff.p4 < 2 * rule.payoff.p1 + 2 * rule.payoff.p2) ∨
      ((rule.payoff.p3 > rule.payoff.p1 ∧ rule.payoff.p1 > rule.payoff.p2 ∧
          rule.payoff.p2 > rule.payoff.p4) ∧
        2 * rule.payoff.p3 + 2 * rule.payoff.p4 > 2 * rule.payoff.p1 + 2 * rule.payoff.p2 ∧
        2 * rule.payoff.p1 + 2 * rule.payoff.p2 > rule.payoff.p3 + 3 * rule.payoff.p4 ∧
        rule.payoff.p3 + 3 * rule.payoff.p4 > 4 * rule.payoff.p2))
    (hdisj : DisjointEdgePayoffs rule.payoff)
    {μ₀ : Measure (StrategyConfig N M)} [IsProbabilityMeasure μ₀] {P : Measure Ω}
    {S : ℕ → Ω → StrategyConfig N M}
    (hS : ProbabilityTheory.HasLaw (fun ω n ↦ S n ω)
      (fixedSegTrajMeasure rule (by omega) (by omega) (SimpleGraph.cyclicRect i₀ N₁ j₀ M₁) μ₀) P)
    (hμ₀ : μ₀ {s | ∀ u ∈ SimpleGraph.cyclicRect i₀ N₁ j₀ M₁, s u = Strategy.C}ᶜ = 0) :
    ∀ᵐ ω ∂P, ∃ T : ℕ, S T ω = allC N M := by
  filter_upwards [rectCoopControl_ae_converges_allC rule hN hM i₀ N₁ j₀ M₁ hrect hpay hdisj hS hμ₀]
    with ω ⟨T, hT⟩
  exact ⟨T, hT T le_rfl⟩

/-- Dirac initial-state specialization of **Theorem 4**. -/
theorem rectCoopControl_dirac_ae_converges_allC {N M : ℕ} (rule : ImitationRule N M)
    (hN : 5 ≤ N) (hM : 5 ≤ M) (i₀ : Fin N) (N₁ : ℕ) (j₀ : Fin M) (M₁ : ℕ)
    (hrect : IsValidCoopRect N M N₁ M₁)
    (hpay : ((rule.payoff.p3 > rule.payoff.p1 ∧ rule.payoff.p1 > rule.payoff.p4 ∧
          rule.payoff.p4 > rule.payoff.p2) ∧
        rule.payoff.p3 + 3 * rule.payoff.p4 < 2 * rule.payoff.p1 + 2 * rule.payoff.p2) ∨
      ((rule.payoff.p3 > rule.payoff.p1 ∧ rule.payoff.p1 > rule.payoff.p2 ∧
          rule.payoff.p2 > rule.payoff.p4) ∧
        2 * rule.payoff.p3 + 2 * rule.payoff.p4 > 2 * rule.payoff.p1 + 2 * rule.payoff.p2 ∧
        2 * rule.payoff.p1 + 2 * rule.payoff.p2 > rule.payoff.p3 + 3 * rule.payoff.p4 ∧
        rule.payoff.p3 + 3 * rule.payoff.p4 > 4 * rule.payoff.p2))
    (hdisj : DisjointEdgePayoffs rule.payoff)
    {s₀ : StrategyConfig N M}
    (hs₀ : ∀ u ∈ SimpleGraph.cyclicRect i₀ N₁ j₀ M₁, s₀ u = Strategy.C) :
    ∀ᵐ ω ∂(fixedSegTrajMeasure rule (by omega) (by omega)
      (SimpleGraph.cyclicRect i₀ N₁ j₀ M₁) (Measure.dirac s₀)),
      ∃ T : ℕ, ∀ t ≥ T, ω t = allC N M := by
  have hmeas : MeasurableSet
      {s : StrategyConfig N M | ∀ u ∈ SimpleGraph.cyclicRect i₀ N₁ j₀ M₁, s u = Strategy.C} :=
    (Set.to_countable _).measurableSet
  have hμ₀ : (Measure.dirac s₀)
      {s : StrategyConfig N M |
        ∀ u ∈ SimpleGraph.cyclicRect i₀ N₁ j₀ M₁, s u = Strategy.C}ᶜ = 0 := by
    rw [Measure.dirac_apply' _ hmeas.compl, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hs₀)]
  exact rectCoopControl_ae_converges_allC rule hN hM i₀ N₁ j₀ M₁ hrect hpay hdisj
    (hasLaw_id_fixedSegTrajMeasure' rule (by omega) (by omega) _ _) hμ₀

end RectCoopControl

/-! ### 2. Proposition 2 (Small Constant-Cooperation Sets) and Remark 6 (Near-Total Cooperation) -/

section SmallCoopAndRemark6

private lemma fin_one_unit_ne_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n) {a : Fin n}
    (ha : a = 1 ∨ a = -1) : a ≠ 0 := by
  rcases ha with rfl | rfl
  · simpa using TauCeti.add_one_ne_self hn (0 : Fin n)
  · simpa using TauCeti.sub_one_ne_self hn (0 : Fin n)

private lemma fin_three_unit_sum_ne_zero {n : ℕ} [NeZero n] (hn : 4 ≤ n) {a b c : Fin n}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) : a + b + c ≠ 0 := by
  have h3 : (1 : Fin n) + 1 + 1 ≠ 0 := by
    intro h
    have h1v : (1 : Fin n).val = 1 := (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))
    rw [Fin.ext_iff, Fin.val_add, Fin.val_add, h1v, Nat.mod_eq_of_lt (by omega : 1 + 1 < n),
      Nat.mod_eq_of_lt (by omega : (1 + 1) + 1 < n), Fin.val_zero] at h
    omega
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · exact h3
  · simpa [show (1 : Fin n) + 1 + -1 = 1 by abel] using
      fin_one_unit_ne_zero (n := n) (by omega) (Or.inl rfl)
  · simpa [show (1 : Fin n) + -1 + 1 = 1 by abel] using
      fin_one_unit_ne_zero (n := n) (by omega) (Or.inl rfl)
  · simpa [show (1 : Fin n) + -1 + -1 = -1 by abel] using
      fin_one_unit_ne_zero (n := n) (by omega) (Or.inr rfl)
  · simpa [show (-1 : Fin n) + 1 + 1 = 1 by abel] using
      fin_one_unit_ne_zero (n := n) (by omega) (Or.inl rfl)
  · simpa [show (-1 : Fin n) + 1 + -1 = -1 by abel] using
      fin_one_unit_ne_zero (n := n) (by omega) (Or.inr rfl)
  · simpa [show (-1 : Fin n) + -1 + 1 = -1 by abel] using
      fin_one_unit_ne_zero (n := n) (by omega) (Or.inr rfl)
  · intro h
    apply h3
    rw [← neg_eq_zero]
    convert h using 1
    abel

private lemma toroidalGridGraph_triangle_free {N M : ℕ} (hN : 4 ≤ N) (hM : 4 ≤ M)
    {a b c : Fin N × Fin M}
    (hab : (SimpleGraph.toroidalGridGraph N M).Adj a b)
    (hbc : (SimpleGraph.toroidalGridGraph N M).Adj b c)
    (hca : (SimpleGraph.toroidalGridGraph N M).Adj c a) : False := by
  let : NeZero N := ⟨by omega⟩; let : NeZero M := ⟨by omega⟩
  have hadj : ∀ {x y : Fin N × Fin M}, (SimpleGraph.toroidalGridGraph N M).Adj x y →
      ((y.1 - x.1 = 1 ∨ y.1 - x.1 = -1) ∧ y.2 - x.2 = 0) ∨
        (y.1 - x.1 = 0 ∧ (y.2 - x.2 = 1 ∨ y.2 - x.2 = -1)) := by
    intro x y hxy
    rw [SimpleGraph.toroidalGridGraph_adj, SimpleGraph.cycleStep_iff_eq_add_or_sub,
      SimpleGraph.cycleStep_iff_eq_add_or_sub] at hxy
    rcases hxy with ⟨⟨_, h1⟩, h2⟩ | ⟨h1, ⟨_, h2⟩⟩
    · refine Or.inl ⟨?_, sub_eq_zero.mpr h2.symm⟩
      rcases h1 with h1 | h1
      · left; rw [h1]; abel
      · right; rw [h1]; abel
    · refine Or.inr ⟨sub_eq_zero.mpr h1.symm, ?_⟩
      rcases h2 with h2 | h2
      · left; rw [h2]; abel
      · right; rw [h2]; abel
  have hsum1 : (b.1 - a.1) + (c.1 - b.1) + (a.1 - c.1) = 0 := by abel
  have hsum2 : (b.2 - a.2) + (c.2 - b.2) + (a.2 - c.2) = 0 := by abel
  rcases hadj hab with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ <;>
    rcases hadj hbc with ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩ <;>
    rcases hadj hca with ⟨hx3, hy3⟩ | ⟨hx3, hy3⟩
  · exact fin_three_unit_sum_ne_zero hN hx1 hx2 hx3 hsum1
  · rw [hy1, hy2, zero_add, zero_add] at hsum2; exact fin_one_unit_ne_zero (by omega) hy3 hsum2
  · rw [hy1, hy3, zero_add, add_zero] at hsum2; exact fin_one_unit_ne_zero (by omega) hy2 hsum2
  · rw [hx2, hx3, add_zero, add_zero] at hsum1; exact fin_one_unit_ne_zero (by omega) hx1 hsum1
  · rw [hy2, hy3, add_zero, add_zero] at hsum2; exact fin_one_unit_ne_zero (by omega) hy1 hsum2
  · rw [hx1, hx3, zero_add, add_zero] at hsum1; exact fin_one_unit_ne_zero (by omega) hx2 hsum1
  · rw [hx1, hx2, zero_add, zero_add] at hsum1; exact fin_one_unit_ne_zero (by omega) hx3 hsum1
  · exact fin_three_unit_sum_ne_zero hM hy1 hy2 hy3 hsum2

private lemma payoff_coop_le_one_lt_defect_adj {pm : PayoffMatrix} {N M : ℕ}
    (hN : 3 ≤ N) (hM : 3 ≤ M) (hPD : pm.p3 > pm.p1 ∧ pm.p1 > pm.p4 ∧ pm.p4 > pm.p2)
    {s : StrategyConfig N M} {u v : Fin N × Fin M}
    (huv : (SimpleGraph.toroidalGridGraph N M).Adj u v) (huD : s u = Strategy.D)
    (hvC : s v = Strategy.C) (hkv : coopNeighborCount s v ≤ 1) :
    payoff pm s v < payoff pm s u := by
  have hdef := payoff_defect_ge_of_adj_coop pm hN hM (by linarith) s huv.symm hvC huD
  rw [payoff_coop pm s v hvC]
  have hkvR : (coopNeighborCount s v : ℝ) ≤ 1 := by exact_mod_cast hkv
  have hcoop : (coopNeighborCount s v : ℝ) * pm.p1 +
      (4 - (coopNeighborCount s v : ℝ)) * pm.p2 ≤ pm.p1 + 3 * pm.p2 := by nlinarith
  linarith

private lemma hasLaw_ae_forall_mem_dirac {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (rule : ImitationRule N M) (hN : 3 ≤ N) (hM : 3 ≤ M) (F : Finset (Fin N × Fin M))
    {A : Set (StrategyConfig N M)}
    (hinv : ProbabilityTheory.Kernel.IsKernelInvariant (fixedSegKernel rule hN hM F) A)
    {s₀ : StrategyConfig N M} (hs₀ : s₀ ∈ A)
    {P : Measure Ω} {S : ℕ → Ω → StrategyConfig N M}
    (hS : ProbabilityTheory.HasLaw (fun ω n ↦ S n ω)
      (fixedSegTrajMeasure rule hN hM F (Measure.dirac s₀)) P) :
    ∀ᵐ ω ∂P, ∀ t : ℕ, S t ω ∈ A := by
  have hA : MeasurableSet A := (Set.to_countable A).measurableSet
  have hdirac : (Measure.dirac s₀) Aᶜ = 0 := by
    rw [Measure.dirac_apply' _ hA.compl, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hs₀)]
  have hm : MeasurableSet {w : ℕ → StrategyConfig N M | ∀ t : ℕ, w t ∈ A} := by
    convert MeasurableSet.iInter fun t : ℕ ↦ hA.preimage (measurable_pi_apply t) using 1
    ext w; simp
  refine (hS.ae_iff (measurableSet_setOfPred.1 hm)).2 ?_
  rw [fixedSegTrajMeasure_def]
  exact ProbabilityTheory.Kernel.ae_forall_mem_of_isKernelInvariant
    (fixedSegKernel rule hN hM F) hA hinv (Measure.dirac s₀) hdirac

private lemma not_ae_reach_allC_of_ae_ne {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (rule : ImitationRule N M) (hN : 3 ≤ N) (hM : 3 ≤ M) (F : Finset (Fin N × Fin M))
    (s₀ : StrategyConfig N M) {P : Measure Ω} {S : ℕ → Ω → StrategyConfig N M}
    (hS : ProbabilityTheory.HasLaw (fun ω n ↦ S n ω)
      (fixedSegTrajMeasure rule hN hM F (Measure.dirac s₀)) P)
    (hne : ∀ᵐ ω ∂P, ∀ t : ℕ, S t ω ≠ allC N M) :
    ¬ (∀ᵐ ω ∂P, ∃ T : ℕ, S T ω = allC N M) := by
  intro hreach
  have hfalse : ∀ᵐ _ω ∂P, False := by
    filter_upwards [hreach, hne] with ω ⟨T, hT⟩ hforall
    exact hforall T hT
  have hzero : P Set.univ = 0 := by simpa using (ae_iff (μ := P) (p := fun _ ↦ False)).mp hfalse
  have hmk := hS.aemeasurable
  have h1 : (P.map (hmk.mk _)) Set.univ = 1 := by
    rw [← Measure.map_congr hmk.ae_eq_mk, hS.map_eq, measure_univ]
  rw [Measure.map_apply hmk.measurable_mk MeasurableSet.univ, Set.preimage_univ] at h1
  exact one_ne_zero (h1.symm.trans hzero)

/-- **Proposition 2, Case 1**: in Prisoner's Dilemma
($p_3 > p_1 > p_4 > p_2$) on $\mathcal{G}_{N,M}$ ($N, M \ge 3$), if no vertex in `F` has two or
more neighbors in `F`, then the $F$-SEG started from `fixedCoopInitConfig F` remains equal to
`fixedCoopInitConfig F` at all times almost surely. -/
theorem prop2_smallCoop_stationary_of_no_twoNbrs {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (rule : ImitationRule N M) (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hPD : rule.payoff.p3 > rule.payoff.p1 ∧ rule.payoff.p1 > rule.payoff.p4 ∧
      rule.payoff.p4 > rule.payoff.p2)
    (F : Finset (Fin N × Fin M))
    (hno2 : ∀ u ∈ F, ((SimpleGraph.toroidalGridGraph N M).neighborFinset u ∩ F).card ≤ 1)
    {P : Measure Ω} {S : ℕ → Ω → StrategyConfig N M}
    (hS : ProbabilityTheory.HasLaw (fun ω n ↦ S n ω)
      (fixedSegTrajMeasure rule hN hM F (Measure.dirac (fixedCoopInitConfig F))) P) :
    ∀ᵐ ω ∂P, ∀ t : ℕ, S t ω = fixedCoopInitConfig F := by
  let s₀ := fixedCoopInitConfig F
  have hinv : ProbabilityTheory.Kernel.IsKernelInvariant (fixedSegKernel rule hN hM F) {s₀} := by
    rw [isKernelInvariant_fixedSegKernel_iff]
    intro t s s' hs hpos; rw [Set.mem_singleton_iff] at hs ⊢; subst hs; funext u
    rcases eq_of_fixedSegKernel_pos rule hN hM F t s₀ s' hpos u with
        heq | ⟨huF, v, hv_mem, hlt, hsv⟩
    · exact heq
    · have huD : s₀ u = Strategy.D := fixedCoopInitConfig_of_notMem huF
      by_cases hvF : v ∈ F
      · have hvC : s₀ v = Strategy.C := fixedCoopInitConfig_of_mem hvF
        have hkv : coopNeighborCount s₀ v ≤ 1 := by
          rw [coopNeighborCount_def]
          refine (card_le_card fun w hw ↦ ?_).trans (hno2 v hvF)
          rw [mem_filter] at hw
          refine mem_inter.mpr ⟨hw.1, ?_⟩
          by_contra hwF
          exact Strategy.noConfusion ((fixedCoopInitConfig_of_notMem hwF).symm.trans hw.2)
        exact False.elim ((payoff_coop_le_one_lt_defect_adj hN hM hPD
          ((SimpleGraph.mem_neighborFinset _ _ _).mp hv_mem) huD hvC hkv).not_gt hlt)
      · exact hsv.trans ((fixedCoopInitConfig_of_notMem hvF).trans huD.symm)
  simpa only [Set.mem_singleton_iff] using
    hasLaw_ae_forall_mem_dirac rule hN hM F hinv (Set.mem_singleton s₀) hS

/-- **Proposition 2, Case 2**: in Prisoner's Dilemma
($p_3 > p_1 > p_4 > p_2$) on $\mathcal{G}_{N,M}$ ($N, M \ge 4$), if `F.card < 4` and `u₀ ∈ F` has
at least two neighbors in `F`, then every vertex `x` other than `u₀` and its four neighbors
remains at `Strategy.D` at all times almost surely along the $F$-SEG started from
`fixedCoopInitConfig F`. -/
theorem prop2_smallCoop_outside_nonadj_defect {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (rule : ImitationRule N M) (hN : 4 ≤ N) (hM : 4 ≤ M)
    (hPD : rule.payoff.p3 > rule.payoff.p1 ∧ rule.payoff.p1 > rule.payoff.p4 ∧
      rule.payoff.p4 > rule.payoff.p2)
    (F : Finset (Fin N × Fin M)) (hF : F.card < 4) {u₀ : Fin N × Fin M} (hu₀F : u₀ ∈ F)
    (hdeg2 : 2 ≤ ((SimpleGraph.toroidalGridGraph N M).neighborFinset u₀ ∩ F).card)
    {P : Measure Ω} {S : ℕ → Ω → StrategyConfig N M}
    (hS : ProbabilityTheory.HasLaw (fun ω n ↦ S n ω)
      (fixedSegTrajMeasure rule (by omega) (by omega) F
        (Measure.dirac (fixedCoopInitConfig F))) P) :
    ∀ᵐ ω ∂P, ∀ t : ℕ, ∀ x : Fin N × Fin M,
      x ≠ u₀ → ¬ (SimpleGraph.toroidalGridGraph N M).Adj u₀ x → S t ω x = Strategy.D := by
  let B : Finset (Fin N × Fin M) :=
    insert u₀ ((SimpleGraph.toroidalGridGraph N M).neighborFinset u₀)
  have hu₀_not : u₀ ∉ (SimpleGraph.toroidalGridGraph N M).neighborFinset u₀ ∩ F := fun h ↦
    (SimpleGraph.toroidalGridGraph N M).loopless.irrefl u₀
      ((SimpleGraph.mem_neighborFinset _ _ _).mp (mem_inter.mp h).1)
  have hF_eq : insert u₀ ((SimpleGraph.toroidalGridGraph N M).neighborFinset u₀ ∩ F) = F := by
    apply eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hu₀F, inter_subset_right⟩)
    rw [card_insert_of_notMem hu₀_not]
    omega
  have hFsubB : F ⊆ B := by
    rw [← hF_eq]
    exact insert_subset_insert u₀ inter_subset_left
  have hB_nbr : ∀ v ∈ (SimpleGraph.toroidalGridGraph N M).neighborFinset u₀,
      ((SimpleGraph.toroidalGridGraph N M).neighborFinset v ∩ B).card ≤ 1 := by
    intro v hv
    refine (card_le_card (t := ({u₀} : Finset (Fin N × Fin M))) fun w hw ↦ ?_).trans
      (card_singleton _).le
    rw [mem_inter, SimpleGraph.mem_neighborFinset] at hw
    rcases mem_insert.mp hw.2 with rfl | hwu₀
    · exact mem_singleton_self _
    · exact False.elim (toroidalGridGraph_triangle_free hN hM
        ((SimpleGraph.mem_neighborFinset _ _ _).mp hv) hw.1
        ((SimpleGraph.mem_neighborFinset _ _ _).mp hwu₀).symm)
  let A : Set (StrategyConfig N M) :=
    {s | (∀ u ∈ F, s u = Strategy.C) ∧ (∀ x ∉ B, s x = Strategy.D)}
  have hs₀A : fixedCoopInitConfig F ∈ A :=
    ⟨fun _ hu ↦ fixedCoopInitConfig_of_mem hu,
      fun _ hxB ↦ fixedCoopInitConfig_of_notMem fun h ↦ hxB (hFsubB h)⟩
  have hinv : ProbabilityTheory.Kernel.IsKernelInvariant
      (fixedSegKernel rule (by omega) (by omega) F) A := by
    rw [isKernelInvariant_fixedSegKernel_iff]
    intro t s s' ⟨hsF, hsB⟩ hpos
    refine ⟨fun u huF ↦ ?_, fun x hxB ↦ ?_⟩
    · rcases eq_of_fixedSegKernel_pos rule (by omega) (by omega) F t s s' hpos u with
          heq | ⟨hu_not, _⟩
      · exact heq.trans (hsF u huF)
      · exact False.elim (hu_not huF)
    · have hxD : s x = Strategy.D := hsB x hxB
      rcases eq_of_fixedSegKernel_pos rule (by omega) (by omega) F t s s' hpos x with
          heq | ⟨_, v, hv_mem, hlt, hsv⟩
      · exact heq.trans hxD
      · cases hvS : s v with
        | D => exact hsv.trans hvS
        | C =>
          have hvB : v ∈ B := by
            by_contra hv_not
            exact Strategy.noConfusion ((hsB v hv_not).symm.trans hvS)
          have hxv : (SimpleGraph.toroidalGridGraph N M).Adj x v :=
            (SimpleGraph.mem_neighborFinset _ _ _).mp hv_mem
          have hvu₀ : v ≠ u₀ := fun h ↦ hxB (mem_insert_of_mem
            ((SimpleGraph.mem_neighborFinset _ _ _).mpr (h ▸ hxv.symm)))
          have hv_nbr : v ∈ (SimpleGraph.toroidalGridGraph N M).neighborFinset u₀ := by
            rcases mem_insert.mp hvB with rfl | hv_mem'
            · exact False.elim (hvu₀ rfl)
            · exact hv_mem'
          have hkv : coopNeighborCount s v ≤ 1 := by
            rw [coopNeighborCount_def]
            refine (card_le_card fun w hw ↦ ?_).trans (hB_nbr v hv_nbr)
            rw [mem_filter] at hw
            refine mem_inter.mpr ⟨hw.1, ?_⟩
            by_contra hwB
            exact Strategy.noConfusion ((hsB w hwB).symm.trans hw.2)
          exact False.elim ((payoff_coop_le_one_lt_defect_adj (by omega) (by omega) hPD
            hxv hxD hvS hkv).not_gt hlt)
  filter_upwards [hasLaw_ae_forall_mem_dirac rule (by omega) (by omega) F hinv hs₀A hS]
    with ω hω t x hne hnot
  refine (hω t).2 x ?_
  intro hxB
  rcases mem_insert.mp hxB with rfl | hx_nbr
  · exact hne rfl
  · exact hnot ((SimpleGraph.mem_neighborFinset _ _ _).mp hx_nbr)

/-- **Proposition 2**: on $\mathcal{G}_{N,M}$ with $N, M \ge 4$ in
Prisoner's Dilemma ($p_3 > p_1 > p_4 > p_2$), if `F.card < 4`, then the $F$-SEG started from
`fixedCoopInitConfig F` keeps at least one vertex at `Strategy.D` at all times almost surely,
never visits `allC N M` almost surely, and fails to reach `allC N M` almost surely. -/
theorem prop2_smallCoop_not_deterministic_allC {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (rule : ImitationRule N M) (hN : 4 ≤ N) (hM : 4 ≤ M)
    (hPD : rule.payoff.p3 > rule.payoff.p1 ∧ rule.payoff.p1 > rule.payoff.p4 ∧
      rule.payoff.p4 > rule.payoff.p2)
    (F : Finset (Fin N × Fin M)) (hF : F.card < 4)
    {P : Measure Ω} {S : ℕ → Ω → StrategyConfig N M}
    (hS : ProbabilityTheory.HasLaw (fun ω n ↦ S n ω)
      (fixedSegTrajMeasure rule (by omega) (by omega) F
        (Measure.dirac (fixedCoopInitConfig F))) P) :
    (∃ x₀ : Fin N × Fin M, ∀ᵐ ω ∂P, ∀ t : ℕ, S t ω x₀ = Strategy.D) ∧
      (∀ᵐ ω ∂P, ∀ t : ℕ, S t ω ≠ allC N M) ∧
      ¬ (∀ᵐ ω ∂P, ∃ T : ℕ, S T ω = allC N M) := by
  have h16 : 16 ≤ N * M := by nlinarith
  have hex : ∃ x₀ : Fin N × Fin M, ∀ᵐ ω ∂P, ∀ t : ℕ, S t ω x₀ = Strategy.D := by
    by_cases htwo :
        ∃ u₀ ∈ F, 2 ≤ ((SimpleGraph.toroidalGridGraph N M).neighborFinset u₀ ∩ F).card
    · obtain ⟨u₀, hu₀F, hdeg2⟩ := htwo
      let B : Finset (Fin N × Fin M) :=
        insert u₀ ((SimpleGraph.toroidalGridGraph N M).neighborFinset u₀)
      have hB_card : B.card ≤ 5 := by
        calc B.card ≤ ((SimpleGraph.toroidalGridGraph N M).neighborFinset u₀).card + 1 :=
              card_insert_le _ _
          _ = (SimpleGraph.toroidalGridGraph N M).degree u₀ + 1 := by
              rw [SimpleGraph.card_neighborFinset_eq_degree]
          _ = 5 := by rw [SimpleGraph.toroidalGridGraph_degree (by omega) (by omega) u₀]
      have hcard_lt : B.card < (Finset.univ : Finset (Fin N × Fin M)).card := by
        simp only [card_univ, Fintype.card_prod, Fintype.card_fin]; omega
      obtain ⟨x₀, _, hx₀B⟩ := exists_mem_notMem_of_card_lt_card hcard_lt
      refine ⟨x₀, ?_⟩
      have hne : x₀ ≠ u₀ := fun h ↦ hx₀B (h ▸ mem_insert_self _ _)
      have hnot : ¬ (SimpleGraph.toroidalGridGraph N M).Adj u₀ x₀ := fun h ↦
        hx₀B (mem_insert_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr h))
      filter_upwards [prop2_smallCoop_outside_nonadj_defect rule hN hM hPD F hF hu₀F hdeg2 hS]
        with ω hω t
      exact hω t x₀ hne hnot
    · push Not at htwo
      have hno2 : ∀ u ∈ F, ((SimpleGraph.toroidalGridGraph N M).neighborFinset u ∩ F).card ≤ 1 :=
        fun u hu ↦ Nat.lt_succ_iff.mp (htwo u hu)
      have hcard_lt : F.card < (Finset.univ : Finset (Fin N × Fin M)).card := by
        simp only [card_univ, Fintype.card_prod, Fintype.card_fin]; omega
      obtain ⟨x₀, _, hx₀F⟩ := exists_mem_notMem_of_card_lt_card hcard_lt
      refine ⟨x₀, ?_⟩
      filter_upwards [prop2_smallCoop_stationary_of_no_twoNbrs rule (by omega) (by omega) hPD F
        hno2 hS] with ω hω t
      rw [hω t, fixedCoopInitConfig_of_notMem hx₀F]
  obtain ⟨x₀, hx₀D⟩ := hex
  have hne : ∀ᵐ ω ∂P, ∀ t : ℕ, S t ω ≠ allC N M := by
    filter_upwards [hx₀D] with ω hω t heq
    have hD := hω t
    rw [heq, allC_apply] at hD
    exact Strategy.noConfusion hD
  exact ⟨⟨x₀, hx₀D⟩, hne,
    not_ae_reach_allC_of_ae_ne rule (by omega) (by omega) F (fixedCoopInitConfig F) hS hne⟩

/-- Canonical trajectory-measure specialization of **Proposition 2**. -/
theorem prop2_smallCoop_seg_not_allC {N M : ℕ} (rule : ImitationRule N M) (hN : 4 ≤ N) (hM : 4 ≤ M)
    (hPD : rule.payoff.p3 > rule.payoff.p1 ∧ rule.payoff.p1 > rule.payoff.p4 ∧
      rule.payoff.p4 > rule.payoff.p2)
    (F : Finset (Fin N × Fin M)) (hF : F.card < 4) :
    ¬ (∀ᵐ ω ∂(fixedSegTrajMeasure rule (by omega) (by omega) F
        (Measure.dirac (fixedCoopInitConfig F))), ∃ T : ℕ, ω T = allC N M) :=
  (prop2_smallCoop_not_deterministic_allC rule hN hM hPD F hF
    (hasLaw_id_fixedSegTrajMeasure' rule (by omega) (by omega) F _)).2.2

/-- **Remark 6** (Near-Total Constant Cooperation): in Prisoner's Dilemma ($p_3 > p_1 > p_4 > p_2$)
on $\mathcal{G}_{N,M}$ ($N, M \ge 3$), if `F.card = N * M - 1` and `w₀ ∉ F`, then the $F$-SEG
started from `fixedCoopInitConfig F` remains equal to `fixedCoopInitConfig F` and keeps `w₀` at
`Strategy.D` at all times almost surely. -/
theorem nearTotalCoop_singleDefector_stays_defect {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (rule : ImitationRule N M) (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hPD : rule.payoff.p3 > rule.payoff.p1 ∧ rule.payoff.p1 > rule.payoff.p4 ∧
      rule.payoff.p4 > rule.payoff.p2)
    (F : Finset (Fin N × Fin M)) (hF : F.card = N * M - 1)
    {w₀ : Fin N × Fin M} (hw₀ : w₀ ∉ F)
    {P : Measure Ω} {S : ℕ → Ω → StrategyConfig N M}
    (hS : ProbabilityTheory.HasLaw (fun ω n ↦ S n ω)
      (fixedSegTrajMeasure rule hN hM F (Measure.dirac (fixedCoopInitConfig F))) P) :
    ∀ᵐ ω ∂P, ∀ t : ℕ, S t ω = fixedCoopInitConfig F ∧ S t ω w₀ = Strategy.D := by
  have hF_eq : F = Finset.univ.erase w₀ := by
    apply eq_of_subset_of_card_le
    · intro u hu; exact mem_erase.mpr ⟨fun h ↦ hw₀ (h ▸ hu), mem_univ u⟩
    · rw [card_erase_of_mem (mem_univ w₀), card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, hF]
  let s₀ := fixedCoopInitConfig F
  have hs₀w : s₀ w₀ = Strategy.D := fixedCoopInitConfig_of_notMem hw₀
  have hs₀_ne : ∀ u : Fin N × Fin M, u ≠ w₀ → s₀ u = Strategy.C := fun u hu ↦
    fixedCoopInitConfig_of_mem (hF_eq ▸ mem_erase.mpr ⟨hu, mem_univ u⟩)
  have hk_w₀ : coopNeighborCount s₀ w₀ = 4 := by
    rw [coopNeighborCount_def]
    have hfilt : ((SimpleGraph.toroidalGridGraph N M).neighborFinset w₀).filter
        (fun v ↦ s₀ v = Strategy.C) =
        (SimpleGraph.toroidalGridGraph N M).neighborFinset w₀ := by
      rw [filter_eq_self]
      intro v hv
      exact hs₀_ne v ((SimpleGraph.toroidalGridGraph N M).ne_of_adj
        ((SimpleGraph.mem_neighborFinset _ _ _).mp hv)).symm
    rw [hfilt, SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.toroidalGridGraph_degree hN hM w₀]
  have hinv : ProbabilityTheory.Kernel.IsKernelInvariant (fixedSegKernel rule hN hM F) {s₀} := by
    rw [isKernelInvariant_fixedSegKernel_iff]
    intro t s s' hs hpos; rw [Set.mem_singleton_iff] at hs ⊢; subst hs; funext u
    rcases eq_of_fixedSegKernel_pos rule hN hM F t s₀ s' hpos u with
        heq | ⟨huF, v, hv_mem, hlt, _⟩
    · exact heq
    · have hu_eq : u = w₀ := by
        by_contra hu_ne
        exact huF (hF_eq ▸ mem_erase.mpr ⟨hu_ne, mem_univ u⟩)
      rw [hu_eq] at hv_mem hlt
      have hv_adj : (SimpleGraph.toroidalGridGraph N M).Adj v w₀ :=
        ((SimpleGraph.mem_neighborFinset _ _ _).mp hv_mem).symm
      have hv_ne : v ≠ w₀ := (SimpleGraph.toroidalGridGraph N M).ne_of_adj hv_adj
      have hvC : s₀ v = Strategy.C := hs₀_ne v hv_ne
      have hkv_le : coopNeighborCount s₀ v ≤ 3 :=
        coopNeighborCount_le_three_of_adj_defect hN hM s₀ hv_adj hs₀w
      have hpay_v : payoff rule.payoff s₀ v ≤ 3 * rule.payoff.p1 + rule.payoff.p2 := by
        rw [payoff_coop rule.payoff s₀ v hvC]
        have : (coopNeighborCount s₀ v : ℝ) ≤ 3 := by exact_mod_cast hkv_le
        nlinarith [hPD.1, hPD.2.1, hPD.2.2]
      have hpay_w₀ : payoff rule.payoff s₀ w₀ = 4 * rule.payoff.p3 := by
        rw [payoff_defect rule.payoff s₀ w₀ hs₀w, hk_w₀]; norm_num
      exact False.elim ((by linarith [hPD.1, hPD.2.1, hPD.2.2] :
        payoff rule.payoff s₀ v < payoff rule.payoff s₀ w₀).not_gt hlt)
  filter_upwards [hasLaw_ae_forall_mem_dirac rule hN hM F hinv (Set.mem_singleton s₀) hS]
    with ω hω t
  have ht : S t ω = s₀ := Set.mem_singleton_iff.mp (hω t)
  exact ⟨ht, ht ▸ hs₀w⟩

end SmallCoopAndRemark6

/-! ### 3. Intended-Domain $5 \times 5$ Non-Vacuity Witnesses -/

section Witnesses

/-- Strictly stochastic $5 \times 5$ Prisoner's Dilemma imitation rule with payoff matrix
`⟨10, 0, 11, 2⟩` (`2p₁ + 2p₂ = 20 > 17 = p₃ + 3p₄`, disjoint edge payoffs `{10, 20, 30}` vs.
`{17, 26}`) and `delta = 1 / 2`. -/
noncomputable def coopControlPdRule : ImitationRule 5 5 where
  payoff := ⟨10, 0, 11, 2⟩
  delta := 1 / 2
  deltaPos := by norm_num
  prob := fun _ s u v ↦
    if payoff ⟨10, 0, 11, 2⟩ s u < payoff ⟨10, 0, 11, 2⟩ s v then 1 / 2 else 0
  nonneg := fun _ _ _ _ ↦ by split_ifs <;> norm_num
  leOne := fun _ _ _ _ ↦ by split_ifs <;> norm_num
  imitateLowerBound := fun _ _ _ _ _ hlt ↦ by rw [ite_eq_left hlt]

/-- Definitional unfolding of `coopControlPdRule`. -/
theorem coopControlPdRule_def : coopControlPdRule =
    { payoff := ⟨10, 0, 11, 2⟩, delta := 1 / 2, deltaPos := by norm_num
      prob := fun _ s u v ↦
        if payoff ⟨10, 0, 11, 2⟩ s u < payoff ⟨10, 0, 11, 2⟩ s v then 1 / 2 else 0
      nonneg := fun _ _ _ _ ↦ by split_ifs <;> norm_num
      leOne := fun _ _ _ _ ↦ by split_ifs <;> norm_num
      imitateLowerBound := fun _ _ _ _ _ hlt ↦ by rw [ite_eq_left hlt] } := by rfl

/-- Evaluation of `coopControlPdRule.payoff`. -/
@[simp, grind =] theorem coopControlPdRule_payoff :
    coopControlPdRule.payoff = ⟨10, 0, 11, 2⟩ := by rfl

/-- Strictly stochastic $5 \times 5$ Snowdrift imitation rule with payoff matrix `⟨7, 2, 10, 0⟩`
(`2p₃ + 2p₄ = 20 > 2p₁ + 2p₂ = 18 > p₃ + 3p₄ = 10 > 4p₂ = 8`, disjoint edge payoffs
`{13, 18, 23}` vs. `{10, 20}`) and `delta = 1 / 2`. -/
noncomputable def coopControlSdRule : ImitationRule 5 5 where
  payoff := ⟨7, 2, 10, 0⟩
  delta := 1 / 2
  deltaPos := by norm_num
  prob := fun _ s u v ↦
    if payoff ⟨7, 2, 10, 0⟩ s u < payoff ⟨7, 2, 10, 0⟩ s v then 1 / 2 else 0
  nonneg := fun _ _ _ _ ↦ by split_ifs <;> norm_num
  leOne := fun _ _ _ _ ↦ by split_ifs <;> norm_num
  imitateLowerBound := fun _ _ _ _ _ hlt ↦ by rw [ite_eq_left hlt]

/-- Definitional unfolding of `coopControlSdRule`. -/
theorem coopControlSdRule_def : coopControlSdRule =
    { payoff := ⟨7, 2, 10, 0⟩, delta := 1 / 2, deltaPos := by norm_num
      prob := fun _ s u v ↦
        if payoff ⟨7, 2, 10, 0⟩ s u < payoff ⟨7, 2, 10, 0⟩ s v then 1 / 2 else 0
      nonneg := fun _ _ _ _ ↦ by split_ifs <;> norm_num
      leOne := fun _ _ _ _ ↦ by split_ifs <;> norm_num
      imitateLowerBound := fun _ _ _ _ _ hlt ↦ by rw [ite_eq_left hlt] } := by rfl

/-- Evaluation of `coopControlSdRule.payoff`. -/
@[simp, grind =] theorem coopControlSdRule_payoff :
    coopControlSdRule.payoff = ⟨7, 2, 10, 0⟩ := by rfl

/-- End-to-end $5 \times 5$ Prisoner's Dilemma witness for Theorem 4 on a $2 \times 2$ cyclic
rectangle. -/
theorem coopControlPdRule_2x2_ae_converges_allC :
    ∀ᵐ ω ∂(fixedSegTrajMeasure coopControlPdRule (by omega) (by omega)
      (SimpleGraph.cyclicRect 0 2 0 2) (Measure.dirac (rectAllDConfig 0 2 0 2))),
      ∃ T : ℕ, ∀ t ≥ T, ω t = allC 5 5 :=
  rectCoopControl_dirac_ae_converges_allC coopControlPdRule (by omega) (by omega) 0 2 0 2
    (by rw [isValidCoopRect_iff]; exact ⟨Or.inl ⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩)
    (Or.inl (by simp; norm_num)) (by rw [disjointEdgePayoffs_iff]; simp; norm_num)
    fun _ hu ↦ fixedCoopInitConfig_of_mem hu

/-- End-to-end $5 \times 5$ Prisoner's Dilemma witness for Theorem 4 on a $2 \times 5$ wrapping
strip. -/
theorem coopControlPdRule_2x5_ae_converges_allC :
    ∀ᵐ ω ∂(fixedSegTrajMeasure coopControlPdRule (by omega) (by omega)
      (SimpleGraph.cyclicRect 0 2 0 5) (Measure.dirac (rectAllDConfig 0 2 0 5))),
      ∃ T : ℕ, ∀ t ≥ T, ω t = allC 5 5 :=
  rectCoopControl_dirac_ae_converges_allC coopControlPdRule (by omega) (by omega) 0 2 0 5
    (by rw [isValidCoopRect_iff]; exact ⟨Or.inl ⟨by omega, by omega⟩, Or.inr rfl⟩)
    (Or.inl (by simp; norm_num)) (by rw [disjointEdgePayoffs_iff]; simp; norm_num)
    fun _ hu ↦ fixedCoopInitConfig_of_mem hu

/-- End-to-end $5 \times 5$ Snowdrift witness for Theorem 4 on a $2 \times 2$ cyclic rectangle. -/
theorem coopControlSdRule_2x2_ae_converges_allC :
    ∀ᵐ ω ∂(fixedSegTrajMeasure coopControlSdRule (by omega) (by omega)
      (SimpleGraph.cyclicRect 0 2 0 2) (Measure.dirac (rectAllDConfig 0 2 0 2))),
      ∃ T : ℕ, ∀ t ≥ T, ω t = allC 5 5 :=
  rectCoopControl_dirac_ae_converges_allC coopControlSdRule (by omega) (by omega) 0 2 0 2
    (by rw [isValidCoopRect_iff]; exact ⟨Or.inl ⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩)
    (Or.inr (by simp; norm_num)) (by rw [disjointEdgePayoffs_iff]; simp; norm_num)
    fun _ hu ↦ fixedCoopInitConfig_of_mem hu

/-- End-to-end $5 \times 5$ Snowdrift witness for Theorem 4 on a $2 \times 5$ wrapping strip. -/
theorem coopControlSdRule_2x5_ae_converges_allC :
    ∀ᵐ ω ∂(fixedSegTrajMeasure coopControlSdRule (by omega) (by omega)
      (SimpleGraph.cyclicRect 0 2 0 5) (Measure.dirac (rectAllDConfig 0 2 0 5))),
      ∃ T : ℕ, ∀ t ≥ T, ω t = allC 5 5 :=
  rectCoopControl_dirac_ae_converges_allC coopControlSdRule (by omega) (by omega) 0 2 0 5
    (by rw [isValidCoopRect_iff]; exact ⟨Or.inl ⟨by omega, by omega⟩, Or.inr rfl⟩)
    (Or.inr (by simp; norm_num)) (by rw [disjointEdgePayoffs_iff]; simp; norm_num)
    fun _ hu ↦ fixedCoopInitConfig_of_mem hu

/-- $3$-element constant-cooperation set `{(0, 0), (1, 0), (3, 3)}` on $\mathcal{G}_{5,5}$ where no
vertex has two neighbors in the set (Proposition 2, Case 1). -/
def prop2DisjointSet : Finset (Fin 5 × Fin 5) := {(0, 0), (1, 0), (3, 3)}

/-- Definitional unfolding of `prop2DisjointSet`. -/
theorem prop2DisjointSet_def : prop2DisjointSet = {(0, 0), (1, 0), (3, 3)} := by rfl

/-- End-to-end $5 \times 5$ witness for Proposition 2, Case 1: the trajectory stays at
`fixedCoopInitConfig prop2DisjointSet` almost surely and never reaches `allC 5 5`. -/
theorem prop2DisjointSet_stationary_and_not_allC :
    (∀ᵐ ω ∂(fixedSegTrajMeasure coopControlPdRule (by omega) (by omega) prop2DisjointSet
        (Measure.dirac (fixedCoopInitConfig prop2DisjointSet))),
        ∀ t : ℕ, ω t = fixedCoopInitConfig prop2DisjointSet) ∧
      ¬ (∀ᵐ ω ∂(fixedSegTrajMeasure coopControlPdRule (by omega) (by omega) prop2DisjointSet
          (Measure.dirac (fixedCoopInitConfig prop2DisjointSet))), ∃ T : ℕ, ω T = allC 5 5) := by
  have hno2 : ∀ u ∈ prop2DisjointSet,
      ((SimpleGraph.toroidalGridGraph 5 5).neighborFinset u ∩ prop2DisjointSet).card ≤ 1 := by
    decide
  have hcard : prop2DisjointSet.card < 4 := by decide
  refine ⟨prop2_smallCoop_stationary_of_no_twoNbrs coopControlPdRule (by omega) (by omega)
      (by simp; norm_num) prop2DisjointSet hno2
      (hasLaw_id_fixedSegTrajMeasure' coopControlPdRule (by omega) (by omega) _ _),
    prop2_smallCoop_seg_not_allC coopControlPdRule (by omega) (by omega)
      (by simp; norm_num) prop2DisjointSet hcard⟩

/-- $3$-element L-shaped constant-cooperation set `{(0, 0), (1, 0), (0, 1)}` on $\mathcal{G}_{5,5}$
with hub `(0, 0)` having two neighbors in the set (Proposition 2, Case 2). -/
def prop2LShapeSet : Finset (Fin 5 × Fin 5) := {(0, 0), (1, 0), (0, 1)}

/-- Definitional unfolding of `prop2LShapeSet`. -/
theorem prop2LShapeSet_def : prop2LShapeSet = {(0, 0), (1, 0), (0, 1)} := by rfl

/-- End-to-end $5 \times 5$ witness for Proposition 2, Case 2: vertices outside
`{ (0, 0) } ∪ N(0, 0)` stay at `Strategy.D` almost surely and `allC 5 5` is not reached almost
surely. -/
theorem prop2LShapeSet_outside_defect_and_not_allC :
    (∀ᵐ ω ∂(fixedSegTrajMeasure coopControlPdRule (by omega) (by omega) prop2LShapeSet
        (Measure.dirac (fixedCoopInitConfig prop2LShapeSet))),
        ∀ t : ℕ, ∀ x : Fin 5 × Fin 5,
          x ≠ (0, 0) → ¬ (SimpleGraph.toroidalGridGraph 5 5).Adj (0, 0) x → ω t x = Strategy.D) ∧
      ¬ (∀ᵐ ω ∂(fixedSegTrajMeasure coopControlPdRule (by omega) (by omega) prop2LShapeSet
          (Measure.dirac (fixedCoopInitConfig prop2LShapeSet))), ∃ T : ℕ, ω T = allC 5 5) := by
  have hcard : prop2LShapeSet.card < 4 := by decide
  have hu₀ : ((0 : Fin 5), (0 : Fin 5)) ∈ prop2LShapeSet := by decide
  have hdeg2 : 2 ≤ ((SimpleGraph.toroidalGridGraph 5 5).neighborFinset (0, 0) ∩
      prop2LShapeSet).card := by decide
  refine ⟨prop2_smallCoop_outside_nonadj_defect coopControlPdRule (by omega) (by omega)
      (by simp; norm_num) prop2LShapeSet hcard hu₀ hdeg2
      (hasLaw_id_fixedSegTrajMeasure' coopControlPdRule (by omega) (by omega) _ _),
    prop2_smallCoop_seg_not_allC coopControlPdRule (by omega) (by omega)
      (by simp; norm_num) prop2LShapeSet hcard⟩

/-- End-to-end $5 \times 5$ Prisoner's Dilemma witness for Remark 6: when `24` out of `25` vertices
are fixed to cooperation (`F = univ.erase (0, 0)`), the single defector `(0, 0)` stays at
`Strategy.D` forever almost surely. -/
theorem remark6Witness_singleDefector_stays_defect :
    ∀ᵐ ω ∂(fixedSegTrajMeasure coopControlPdRule (by omega) (by omega)
      (Finset.univ.erase ((0 : Fin 5), (0 : Fin 5)))
      (Measure.dirac (fixedCoopInitConfig (Finset.univ.erase ((0 : Fin 5), (0 : Fin 5)))))),
      ∀ t : ℕ, ω t = fixedCoopInitConfig (Finset.univ.erase ((0 : Fin 5), (0 : Fin 5))) ∧
        ω t (0, 0) = Strategy.D :=
  nearTotalCoop_singleDefector_stays_defect coopControlPdRule (by omega) (by omega)
    (by simp; norm_num) (Finset.univ.erase ((0 : Fin 5), (0 : Fin 5)))
    (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_prod, Fintype.card_fin])
    (notMem_erase _ _)
    (hasLaw_id_fixedSegTrajMeasure' coopControlPdRule (by omega) (by omega) _ _)

end Witnesses

end Papers.arxiv_2306_16628
