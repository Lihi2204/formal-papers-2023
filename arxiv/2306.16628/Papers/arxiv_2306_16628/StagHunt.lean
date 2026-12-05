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

public import Papers.arxiv_2306_16628.Bridge

import Mathlib.Tactic.Linarith

/-!
# Evolutionary Stag Hunt Convergence and Game Payoff Matrix Specializations

This module formalizes almost-sure finite-time convergence to total cooperation (`allC`) for the
evolutionary stag hunt game on $N \times M$ toroidal grids ($N, M \ge 3$) starting from any
configuration containing a $2 \times 2$ square of cooperators, together with the canonical payoff
matrix parameterizations and convergence criteria for the snowdrift, hawk-dove, chicken, and stag
hunt games.

## Main declarations

* `Papers.arxiv_2306_16628.HasCoopSquare`: predicate asserting that four grid vertices forming a
  $2 \times 2$ cyclic square `(i₀, j₀), (i₀ + 1, j₀), (i₀, j₀ + 1), (i₀ + 1, j₀ + 1)` all adopt
  cooperation.
* `Papers.arxiv_2306_16628.isKernelInvariant_hasCoopSquare`: kernel invariance of the $2 \times 2$
  cooperator-square configuration set under the stochastic imitation rule when
  $p_1 > p_3 > p_4 > p_2$ and $p_1 + p_2 > 2 p_3$.
* `Papers.arxiv_2306_16628.finiteTimeReachable_allC_of_hasCoopSquare`: uniform finite-time
  reachability of `{allC N M}` from `{s | HasCoopSquare N M s i₀ j₀}` under controllable imitation
  dynamics via cyclic rectangle expansion.
* `Papers.arxiv_2306_16628.stagHunt_ae_converges_allC`,
  `Papers.arxiv_2306_16628.stagHunt_exists_square_ae_converges_allC`,
  `Papers.arxiv_2306_16628.stagHunt_dirac_ae_converges_allC`: almost-sure finite-time
  convergence of the evolutionary stag hunt game to total cooperation.
* `Papers.arxiv_2306_16628.snowdriftGameMatrix`, `Papers.arxiv_2306_16628.hawkDoveGameMatrix`,
  `Papers.arxiv_2306_16628.chickenGameMatrix`, `Papers.arxiv_2306_16628.stagHuntGameMatrix` and
  their parameter-regime convergence lemmas.

## Source correspondence

* `main.tex` (`arXiv:2306.16628v1`):
  * Section III, Remark 3: `snowdriftGameMatrix`, `hawkDoveGameMatrix`,
    `chickenGameMatrix`, and `*_satisfies_convergence`.
  * Section III, Theorem 3 & Section III.C:
    `HasCoopSquare`, `isKernelInvariant_hasCoopSquare`,
    `finiteTimeReachable_allC_of_hasCoopSquare`, `stagHunt_ae_converges_allC`,
    `stagHunt_exists_square_ae_converges_allC`, `stagHunt_dirac_ae_converges_allC`.
  * Section III, Remark 4: `stagHuntGameMatrix`,
    `stagHuntGameMatrix_satisfies_convergence`, `stagHuntGameMatrix_ae_converges_allC`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2306_16628

/-! ### 1. Cooperating Squares, Kernel Invariance, and Stag Hunt Convergence -/

section StagHuntConvergence

/-- Predicate asserting that the $2 \times 2$ cyclic square anchored at `(i₀, j₀)` consists
entirely of cooperating vertices in configuration `S`. -/
def HasCoopSquare (N M : ℕ) (S : StrategyConfig N M) (i₀ : Fin N) (j₀ : Fin M) : Prop :=
  let : NeZero N := i₀.neZero
  let : NeZero M := j₀.neZero
  S (i₀, j₀) = Strategy.C ∧ S (i₀ + 1, j₀) = Strategy.C ∧
    S (i₀, j₀ + 1) = Strategy.C ∧ S (i₀ + 1, j₀ + 1) = Strategy.C

/-- Definitional unfolding of `HasCoopSquare`. -/
theorem hasCoopSquare_def (N M : ℕ) (S : StrategyConfig N M) (i₀ : Fin N) (j₀ : Fin M) :
    HasCoopSquare N M S i₀ j₀ =
      (let : NeZero N := i₀.neZero
       let : NeZero M := j₀.neZero
       S (i₀, j₀) = Strategy.C ∧ S (i₀ + 1, j₀) = Strategy.C ∧
         S (i₀, j₀ + 1) = Strategy.C ∧ S (i₀ + 1, j₀ + 1) = Strategy.C) := by rfl

/-- Characterization of `HasCoopSquare`. -/
@[simp, grind =]
theorem hasCoopSquare_iff {N M : ℕ} {S : StrategyConfig N M} {i₀ : Fin N} {j₀ : Fin M} :
    HasCoopSquare N M S i₀ j₀ ↔
      (let : NeZero N := i₀.neZero
       let : NeZero M := j₀.neZero
       S (i₀, j₀) = Strategy.C ∧ S (i₀ + 1, j₀) = Strategy.C ∧
         S (i₀, j₀ + 1) = Strategy.C ∧ S (i₀ + 1, j₀ + 1) = Strategy.C) := by rfl

private lemma mem_cyclicInterval_two {n : ℕ} [NeZero n] (hn : 2 ≤ n) (start x : Fin n) :
    x ∈ SimpleGraph.cyclicInterval start 2 ↔ x = start ∨ x = start + 1 := by
  rw [SimpleGraph.mem_cyclicInterval hn]
  constructor
  · intro hx
    rcases (by omega : (x - start).val = 0 ∨ (x - start).val = 1) with h0 | h1
    · exact Or.inl (sub_eq_zero.mp (Fin.ext h0))
    · have h1val : (1 : Fin n).val = 1 := by
        rw [Fin.val_one']
        exact Nat.mod_eq_of_lt (by omega)
      exact Or.inr (eq_add_of_sub_eq' (Fin.ext (h1.trans h1val.symm)))
  · rintro (rfl | rfl)
    · rw [sub_self, Fin.val_zero]
      omega
    · rw [add_sub_cancel_left, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      omega

/-- Equivalence between `HasCoopSquare N M S i₀ j₀` and universal cooperation on the $2 \times 2$
cyclic rectangle `SimpleGraph.cyclicRect i₀ 2 j₀ 2` for $N, M \ge 2$. -/
theorem hasCoopSquare_iff_forall_mem_cyclicRect {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    (S : StrategyConfig N M) (i₀ : Fin N) (j₀ : Fin M) :
    HasCoopSquare N M S i₀ j₀ ↔ ∀ u ∈ SimpleGraph.cyclicRect i₀ 2 j₀ 2, S u = Strategy.C := by
  let : NeZero N := i₀.neZero
  let : NeZero M := j₀.neZero
  rw [hasCoopSquare_iff]
  simp only [SimpleGraph.cyclicRect_def, Finset.mem_product, mem_cyclicInterval_two hN,
    mem_cyclicInterval_two hM]
  constructor
  · rintro ⟨h00, h10, h01, h11⟩ ⟨a, b⟩ ⟨rfl | rfl, rfl | rfl⟩
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  · intro h
    refine ⟨h _ ⟨Or.inl rfl, Or.inl rfl⟩, h _ ⟨Or.inr rfl, Or.inl rfl⟩,
      h _ ⟨Or.inl rfl, Or.inr rfl⟩, h _ ⟨Or.inr rfl, Or.inr rfl⟩⟩

private lemma two_le_coopNeighborCount_of_cyclicRect {N M : ℕ}
    (i₀ : Fin N) (N₁ : ℕ) (j₀ : Fin M) (M₁ : ℕ)
    (hN₁_low : 2 ≤ N₁) (hN₁_high : N₁ ≤ N) (hM₁_low : 2 ≤ M₁) (hM₁_high : M₁ ≤ M)
    {S : StrategyConfig N M}
    (hrect : ∀ v ∈ SimpleGraph.cyclicRect i₀ N₁ j₀ M₁, S v = Strategy.C)
    {u : Fin N × Fin M} (hu : u ∈ SimpleGraph.cyclicRect i₀ N₁ j₀ M₁) :
    2 ≤ coopNeighborCount S u := by
  rw [coopNeighborCount_def]
  have hsub : (SimpleGraph.toroidalGridGraph N M).neighborFinset u ∩
      SimpleGraph.cyclicRect i₀ N₁ j₀ M₁ ⊆
      ((SimpleGraph.toroidalGridGraph N M).neighborFinset u).filter
        fun v ↦ S v = Strategy.C := by
    intro v hv
    rw [Finset.mem_inter] at hv
    exact Finset.mem_filter.mpr ⟨hv.1, hrect v hv.2⟩
  exact (SimpleGraph.two_le_card_neighborFinset_inter_cyclicRect
    i₀ N₁ j₀ M₁ hN₁_low hN₁_high hM₁_low hM₁_high hu).trans (Finset.card_le_card hsub)

private lemma payoff_defect_lt_payoff_coop_of_two_le (pm : PayoffMatrix) {N M : ℕ}
    (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hp12 : pm.p2 ≤ pm.p1) (hp34 : pm.p4 ≤ pm.p3) (hsum : 2 * pm.p3 < pm.p1 + pm.p2)
    {S : StrategyConfig N M} {u v : Fin N × Fin M}
    (hu : S u = Strategy.C) (hk : 2 ≤ coopNeighborCount S u) (hv : S v = Strategy.D) :
    payoff pm S v < payoff pm S u := by
  rw [payoff_coop pm S u hu, payoff_defect pm S v hv]
  have hku : (2 : ℝ) ≤ coopNeighborCount S u := by exact_mod_cast hk
  have hkv : (coopNeighborCount S v : ℝ) ≤ 4 := by
    exact_mod_cast coopNeighborCount_le_four hN hM S v
  have hco : 2 * pm.p1 + 2 * pm.p2 ≤
      (coopNeighborCount S u : ℝ) * pm.p1 + (4 - (coopNeighborCount S u : ℝ)) * pm.p2 := by
    nlinarith
  have hdf : (coopNeighborCount S v : ℝ) * pm.p3 + (4 - (coopNeighborCount S v : ℝ)) * pm.p4 ≤
      4 * pm.p3 := by
    nlinarith
  linarith

/-- Invariance of `{s | HasCoopSquare N M s i₀ j₀}` under the stochastic imitation Markov kernel
`segKernel rule hN hM` when $p_1 > p_3 > p_4 > p_2$ and $p_1 + p_2 > 2 p_3$. -/
theorem isKernelInvariant_hasCoopSquare {N M : ℕ} (rule : ImitationRule N M)
    (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hSH : rule.payoff.p1 > rule.payoff.p3 ∧ rule.payoff.p3 > rule.payoff.p4 ∧
      rule.payoff.p4 > rule.payoff.p2)
    (hsum : rule.payoff.p1 + rule.payoff.p2 > 2 * rule.payoff.p3)
    (i₀ : Fin N) (j₀ : Fin M) :
    ProbabilityTheory.Kernel.IsKernelInvariant (segKernel rule hN hM)
      {s | HasCoopSquare N M s i₀ j₀} := by
  rw [segKernel_def, isKernelInvariant_fixedSegKernel_iff]
  intro t s s' hs hpos
  rw [Set.mem_ofPred_eq, hasCoopSquare_iff_forall_mem_cyclicRect (by omega) (by omega)] at hs ⊢
  intro u hu
  have hsu : s u = Strategy.C := hs u hu
  have hku : 2 ≤ coopNeighborCount s u :=
    two_le_coopNeighborCount_of_cyclicRect i₀ 2 j₀ 2 le_rfl (by omega) le_rfl (by omega) hs hu
  rcases eq_of_fixedSegKernel_pos rule hN hM ∅ t s s' hpos u with heq | ⟨_, v, _, hlt, hsv⟩
  · exact heq.trans hsu
  · cases hsv_strat : s v with
    | C => exact hsv.trans hsv_strat
    | D =>
      have hp12 : rule.payoff.p2 ≤ rule.payoff.p1 := by linarith [hSH.1, hSH.2.1, hSH.2.2]
      have hp34 : rule.payoff.p4 ≤ rule.payoff.p3 := by linarith [hSH.2.1]
      have hlt' := payoff_defect_lt_payoff_coop_of_two_le rule.payoff hN hM hp12 hp34 hsum
        hsu hku hsv_strat
      exact False.elim (lt_asymm hlt hlt')

private lemma cegNodeUpdate_eq_coop_of_target (pm : PayoffMatrix) {N M : ℕ}
    (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hp12 : pm.p2 ≤ pm.p1) (hp34 : pm.p4 ≤ pm.p3) (hsum : 2 * pm.p3 < pm.p1 + pm.p2)
    {S : StrategyConfig N M} {u w : Fin N × Fin M}
    (hw : S w = Strategy.C) (hk : 2 ≤ coopNeighborCount S w) :
    cegNodeUpdate pm S u w = Strategy.C := by
  cases hSu : S u with
  | C =>
    rw [cegNodeUpdate_def]
    split_ifs
    · exact hw
    · exact hSu
  | D =>
    have hlt := payoff_defect_lt_payoff_coop_of_two_le pm hN hM hp12 hp34 hsum hw hk hSu
    rw [cegNodeUpdate_of_lt pm S hlt, hw]

private lemma val_sub_one_of_ne_zero {n : ℕ} [NeZero n] {a : Fin n} (ha : a ≠ 0) :
    (a - 1).val = a.val - 1 := by
  have ha_pos : 1 ≤ a.val := Nat.pos_of_ne_zero fun h0 ↦ ha (Fin.ext (by simpa using h0))
  let b : Fin n := ⟨a.val - 1, by omega⟩
  have hba : b + 1 = a := by
    ext
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    dsimp only [b]
    rw [Nat.sub_add_cancel ha_pos, Nat.mod_eq_of_lt a.isLt]
  have hab : a - 1 = b := sub_eq_of_eq_add hba.symm
  rw [hab]

private lemma cegStep_cyclicRect_fst_succ (pm : PayoffMatrix) {N M : ℕ}
    (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hp12 : pm.p2 ≤ pm.p1) (hp34 : pm.p4 ≤ pm.p3) (hsum : 2 * pm.p3 < pm.p1 + pm.p2)
    (i₀ : Fin N) {n₁ : ℕ} (hn1_low : 2 ≤ n₁) (hn1_lt : n₁ < N)
    (j₀ : Fin M) {m₁ : ℕ} (hm1_low : 2 ≤ m₁) (hm1_high : m₁ ≤ M)
    (S : StrategyConfig N M)
    (hrect : ∀ u ∈ SimpleGraph.cyclicRect i₀ n₁ j₀ m₁, S u = Strategy.C) :
    ∃ c : Fin N × Fin M → Fin N × Fin M,
      (∀ u, (SimpleGraph.toroidalGridGraph N M).Adj u (c u)) ∧
      ∀ u ∈ SimpleGraph.cyclicRect i₀ (n₁ + 1) j₀ m₁, cegStep pm S c u = Strategy.C := by
  let : NeZero N := i₀.neZero
  let : NeZero M := j₀.neZero
  let c : Fin N × Fin M → Fin N × Fin M :=
    fun u ↦ if u.1 = i₀ then (u.1 + 1, u.2) else (u.1 - 1, u.2)
  refine ⟨c, fun u ↦ ?_, fun u hu ↦ ?_⟩
  · dsimp only [c]
    rw [SimpleGraph.toroidalGridGraph_adj]
    split_ifs
    · exact Or.inl ⟨SimpleGraph.cycleStep_add_one (by omega) u.1, rfl⟩
    · exact Or.inl ⟨SimpleGraph.cycleStep_sub_one (by omega) u.1, rfl⟩
  · rw [SimpleGraph.mem_cyclicRect (by omega) hm1_high] at hu
    have hcu : c u ∈ SimpleGraph.cyclicRect i₀ n₁ j₀ m₁ := by
      rw [SimpleGraph.mem_cyclicRect (by omega) hm1_high]
      dsimp only [c]
      split_ifs with hi
      · refine ⟨?_, hu.2⟩
        rw [hi, add_sub_cancel_left, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
        omega
      · refine ⟨?_, hu.2⟩
        have hne0 : u.1 - i₀ ≠ 0 := fun h0 ↦ hi (sub_eq_zero.mp h0)
        rw [sub_right_comm, val_sub_one_of_ne_zero hne0]
        omega
    rw [cegStep_apply]
    exact cegNodeUpdate_eq_coop_of_target pm hN hM hp12 hp34 hsum (hrect (c u) hcu)
      (two_le_coopNeighborCount_of_cyclicRect
        i₀ n₁ j₀ m₁ hn1_low (by omega) hm1_low hm1_high hrect hcu)

private lemma cegStep_cyclicRect_snd_succ (pm : PayoffMatrix) {N M : ℕ}
    (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hp12 : pm.p2 ≤ pm.p1) (hp34 : pm.p4 ≤ pm.p3) (hsum : 2 * pm.p3 < pm.p1 + pm.p2)
    (i₀ : Fin N) {n₁ : ℕ} (hn1_low : 2 ≤ n₁) (hn1_high : n₁ ≤ N)
    (j₀ : Fin M) {m₁ : ℕ} (hm1_low : 2 ≤ m₁) (hm1_lt : m₁ < M)
    (S : StrategyConfig N M)
    (hrect : ∀ u ∈ SimpleGraph.cyclicRect i₀ n₁ j₀ m₁, S u = Strategy.C) :
    ∃ c : Fin N × Fin M → Fin N × Fin M,
      (∀ u, (SimpleGraph.toroidalGridGraph N M).Adj u (c u)) ∧
      ∀ u ∈ SimpleGraph.cyclicRect i₀ n₁ j₀ (m₁ + 1), cegStep pm S c u = Strategy.C := by
  let : NeZero N := i₀.neZero
  let : NeZero M := j₀.neZero
  let c : Fin N × Fin M → Fin N × Fin M :=
    fun u ↦ if u.2 = j₀ then (u.1, u.2 + 1) else (u.1, u.2 - 1)
  refine ⟨c, fun u ↦ ?_, fun u hu ↦ ?_⟩
  · dsimp only [c]
    rw [SimpleGraph.toroidalGridGraph_adj]
    split_ifs
    · exact Or.inr ⟨rfl, SimpleGraph.cycleStep_add_one (by omega) u.2⟩
    · exact Or.inr ⟨rfl, SimpleGraph.cycleStep_sub_one (by omega) u.2⟩
  · rw [SimpleGraph.mem_cyclicRect hn1_high (by omega)] at hu
    have hcu : c u ∈ SimpleGraph.cyclicRect i₀ n₁ j₀ m₁ := by
      rw [SimpleGraph.mem_cyclicRect hn1_high (by omega)]
      dsimp only [c]
      split_ifs with hj
      · refine ⟨hu.1, ?_⟩
        rw [hj, add_sub_cancel_left, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
        omega
      · refine ⟨hu.1, ?_⟩
        have hne0 : u.2 - j₀ ≠ 0 := fun h0 ↦ hj (sub_eq_zero.mp h0)
        rw [sub_right_comm, val_sub_one_of_ne_zero hne0]
        omega
    rw [cegStep_apply]
    exact cegNodeUpdate_eq_coop_of_target pm hN hM hp12 hp34 hsum (hrect (c u) hcu)
      (two_le_coopNeighborCount_of_cyclicRect
        i₀ n₁ j₀ m₁ hn1_low hn1_high hm1_low (by omega) hrect hcu)

private noncomputable def cegWalk (pm : PayoffMatrix) {N M : ℕ} (s₀ : StrategyConfig N M)
    (c : ℕ → StrategyConfig N M → Fin N × Fin M → Fin N × Fin M) : ℕ → StrategyConfig N M
  | 0 => s₀
  | n + 1 => cegStep pm (cegWalk pm s₀ c n) (c n (cegWalk pm s₀ c n))

private lemma cegWalk_eq_rec (pm : PayoffMatrix) {N M : ℕ} (s₀ : StrategyConfig N M)
    (c : ℕ → StrategyConfig N M → Fin N × Fin M → Fin N × Fin M) (n : ℕ) :
    cegWalk pm s₀ c n = Nat.rec s₀ (fun t s ↦ fixedCegStep pm ∅ s (c t s)) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [cegWalk, cegStep_def, ih]

private lemma cegWalk_succ_left (pm : PayoffMatrix) {N M : ℕ} (s₀ : StrategyConfig N M)
    (c : ℕ → StrategyConfig N M → Fin N × Fin M → Fin N × Fin M) (n : ℕ) :
    cegWalk pm s₀ c (n + 1) = cegWalk pm (cegStep pm s₀ (c 0 s₀)) (fun t ↦ c (t + 1)) n := by
  induction n generalizing s₀ c with
  | zero => rfl
  | succ n ih =>
    rw [cegWalk, ih s₀ c]
    rfl

private lemma cegWalk_prepend_step (pm : PayoffMatrix) {N M : ℕ} (S target : StrategyConfig N M)
    (d : ℕ) (c₁ : Fin N × Fin M → Fin N × Fin M)
    (hc₁ : ∀ u, (SimpleGraph.toroidalGridGraph N M).Adj u (c₁ u))
    (hrest : ∃ k ≤ d, ∃ crest : ℕ → StrategyConfig N M → Fin N × Fin M → Fin N × Fin M,
      (∀ t s u, (SimpleGraph.toroidalGridGraph N M).Adj u (crest t s u)) ∧
      cegWalk pm (cegStep pm S c₁) crest k = target) :
    ∃ k ≤ d + 1, ∃ c : ℕ → StrategyConfig N M → Fin N × Fin M → Fin N × Fin M,
      (∀ t s u, (SimpleGraph.toroidalGridGraph N M).Adj u (c t s u)) ∧
      cegWalk pm S c k = target := by
  obtain ⟨k₁, hk₁, crest, hcrest_adj, hcrest_walk⟩ := hrest
  let c : ℕ → StrategyConfig N M → Fin N × Fin M → Fin N × Fin M :=
    fun t s u ↦ if t = 0 then c₁ u else crest (t - 1) s u
  refine ⟨k₁ + 1, by omega, c, fun t s u ↦ ?_, ?_⟩
  · dsimp only [c]
    split_ifs
    · exact hc₁ u
    · exact hcrest_adj (t - 1) s u
  · rw [cegWalk_succ_left]
    have hc0 : c 0 S = c₁ := by
      funext u
      simp [c]
    have hshift : (fun t ↦ c (t + 1)) = crest := by
      funext t s u
      simp [c]
    rw [hc0, hshift]
    exact hcrest_walk

private lemma exists_cegWalk_allC_of_cyclicRect (pm : PayoffMatrix) {N M : ℕ}
    (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hp12 : pm.p2 ≤ pm.p1) (hp34 : pm.p4 ≤ pm.p3) (hsum : 2 * pm.p3 < pm.p1 + pm.p2)
    (i₀ : Fin N) (j₀ : Fin M) (d : ℕ) :
    ∀ (n₁ m₁ : ℕ), 2 ≤ n₁ → n₁ ≤ N → 2 ≤ m₁ → m₁ ≤ M →
      d = (N - n₁) + (M - m₁) →
      ∀ S : StrategyConfig N M,
        (∀ u ∈ SimpleGraph.cyclicRect i₀ n₁ j₀ m₁, S u = Strategy.C) →
        ∃ k ≤ d, ∃ c : ℕ → StrategyConfig N M → Fin N × Fin M → Fin N × Fin M,
          (∀ t s u, (SimpleGraph.toroidalGridGraph N M).Adj u (c t s u)) ∧
          cegWalk pm S c k = allC N M := by
  let : NeZero N := i₀.neZero
  let : NeZero M := j₀.neZero
  induction d with
  | zero =>
    intro n₁ m₁ _ hn1 _ hm1 hd S hrect
    have hn1_eq : n₁ = N := by omega
    have hm1_eq : m₁ = M := by omega
    let c₀ : ℕ → StrategyConfig N M → Fin N × Fin M → Fin N × Fin M :=
      fun _ _ u ↦ (u.1 + 1, u.2)
    refine ⟨0, le_rfl, c₀, fun _ _ u ↦ ?_, ?_⟩
    · rw [SimpleGraph.toroidalGridGraph_adj]
      exact Or.inl ⟨SimpleGraph.cycleStep_add_one (by omega) u.1, rfl⟩
    · funext u
      have hu : u ∈ SimpleGraph.cyclicRect i₀ n₁ j₀ m₁ := by
        rw [SimpleGraph.cyclicRect_def, SimpleGraph.cyclicInterval_eq_univ i₀ hn1_eq,
          SimpleGraph.cyclicInterval_eq_univ j₀ hm1_eq]
        exact Finset.mk_mem_product (Finset.mem_univ u.1) (Finset.mem_univ u.2)
      exact (hrect u hu).trans (allC_apply N M u).symm
  | succ d ih =>
    intro n₁ m₁ hn1_low hn1_high hm1_low hm1_high hd S hrect
    rcases (by omega : n₁ < N ∨ m₁ < M) with hn1_lt | hm1_lt
    · obtain ⟨c₁, hc₁_adj, hc₁_rect⟩ := cegStep_cyclicRect_fst_succ
        pm hN hM hp12 hp34 hsum i₀ hn1_low hn1_lt j₀ hm1_low hm1_high S hrect
      exact cegWalk_prepend_step pm S (allC N M) d c₁ hc₁_adj
        (ih (n₁ + 1) m₁ (by omega) (by omega) hm1_low hm1_high (by omega)
          (cegStep pm S c₁) hc₁_rect)
    · obtain ⟨c₁, hc₁_adj, hc₁_rect⟩ := cegStep_cyclicRect_snd_succ
        pm hN hM hp12 hp34 hsum i₀ hn1_low hn1_high j₀ hm1_low hm1_lt S hrect
      exact cegWalk_prepend_step pm S (allC N M) d c₁ hc₁_adj
        (ih n₁ (m₁ + 1) hn1_low hn1_high (by omega) (by omega) (by omega)
          (cegStep pm S c₁) hc₁_rect)

private lemma exists_cegWalk_allC_of_hasCoopSquare (pm : PayoffMatrix) {N M : ℕ}
    (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hSH : pm.p1 > pm.p3 ∧ pm.p3 > pm.p4 ∧ pm.p4 > pm.p2)
    (hsum : pm.p1 + pm.p2 > 2 * pm.p3)
    (i₀ : Fin N) (j₀ : Fin M) {s₀ : StrategyConfig N M}
    (hs₀ : HasCoopSquare N M s₀ i₀ j₀) :
    ∃ k ≤ (N - 2) + (M - 2),
      ∃ c : ℕ → StrategyConfig N M → Fin N × Fin M → Fin N × Fin M,
        (∀ t s u, (SimpleGraph.toroidalGridGraph N M).Adj u (c t s u)) ∧
        Nat.rec s₀ (fun t s ↦ fixedCegStep pm ∅ s (c t s)) k = allC N M := by
  rw [hasCoopSquare_iff_forall_mem_cyclicRect (by omega) (by omega)] at hs₀
  have hp12 : pm.p2 ≤ pm.p1 := by linarith [hSH.1, hSH.2.1, hSH.2.2]
  have hp34 : pm.p4 ≤ pm.p3 := by linarith [hSH.2.1]
  obtain ⟨k, hk, c, hc_adj, hwalk⟩ := exists_cegWalk_allC_of_cyclicRect
    pm hN hM hp12 hp34 hsum i₀ j₀ ((N - 2) + (M - 2)) 2 2 le_rfl (by omega) le_rfl (by omega) rfl
    s₀ hs₀
  exact ⟨k, hk, c, hc_adj, (cegWalk_eq_rec pm s₀ c k).symm.trans hwalk⟩

/-- Uniform finite-time reachability of `{allC N M}` from `{s | HasCoopSquare N M s i₀ j₀}`
under uncontrolled controllable imitation dynamics (`F = ∅`) when $N, M \ge 3$,
$p_1 > p_3 > p_4 > p_2$, and $p_1 + p_2 > 2 p_3$. -/
theorem finiteTimeReachable_allC_of_hasCoopSquare (pm : PayoffMatrix) {N M : ℕ}
    (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hSH : pm.p1 > pm.p3 ∧ pm.p3 > pm.p4 ∧ pm.p4 > pm.p2)
    (hsum : pm.p1 + pm.p2 > 2 * pm.p3)
    (i₀ : Fin N) (j₀ : Fin M) :
    FiniteTimeReachable pm ∅ {allC N M} {s | HasCoopSquare N M s i₀ j₀} := by
  rw [finiteTimeReachable_def]
  refine ⟨(N - 2) + (M - 2), by omega, fun s₀ hs₀ ↦ ?_⟩
  rw [Set.mem_ofPred_eq] at hs₀
  obtain ⟨k, hk, c, hc_adj, hrec⟩ :=
    exists_cegWalk_allC_of_hasCoopSquare pm hN hM hSH hsum i₀ j₀ hs₀
  exact ⟨k, hk, c, hc_adj, hrec ▸ Set.mem_singleton (allC N M)⟩

/-- Almost-sure finite-time convergence to `allC N M` for the evolutionary stag hunt game on an
$N \times M$ toroidal grid ($N, M \ge 3$) when $p_1 > p_3 > p_4 > p_2$, $p_1 + p_2 > 2 p_3$, and
the initial distribution is supported on configurations having a $2 \times 2$ square of
cooperators at `(i₀, j₀)`. -/
theorem stagHunt_ae_converges_allC {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (rule : ImitationRule N M) (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hSH : rule.payoff.p1 > rule.payoff.p3 ∧ rule.payoff.p3 > rule.payoff.p4 ∧
      rule.payoff.p4 > rule.payoff.p2)
    (hsum : rule.payoff.p1 + rule.payoff.p2 > 2 * rule.payoff.p3)
    (i₀ : Fin N) (j₀ : Fin M)
    {μ₀ : Measure (StrategyConfig N M)} [IsProbabilityMeasure μ₀]
    {P : Measure Ω} {S : ℕ → Ω → StrategyConfig N M}
    (hS : ProbabilityTheory.HasLaw (fun ω n ↦ S n ω) (segTrajMeasure rule hN hM μ₀) P)
    (hμ₀ : μ₀ {s | HasCoopSquare N M s i₀ j₀}ᶜ = 0) :
    ∀ᵐ ω ∂P, ∃ T : ℕ, ∀ t ≥ T, S t ω = allC N M := by
  have hinv := isKernelInvariant_hasCoopSquare rule hN hM hSH hsum i₀ j₀
  have hreach := finiteTimeReachable_allC_of_hasCoopSquare rule.payoff hN hM hSH hsum i₀ j₀
  have h1 := hasLaw_ae_reach_of_finiteTimeReachable rule hN hM ∅ hS hinv hreach hμ₀
  have h2 := hasLaw_ae_stabilize_of_reach_equilibrium rule hN hM ∅ hS
  filter_upwards [h1, h2] with ω ⟨T, hT⟩ hstab
  rw [Set.mem_singleton_iff] at hT
  refine ⟨T, fun t ht ↦ ?_⟩
  have heq : IsEquilibriumEdgeConfig rule.payoff (S T ω) :=
    hT ▸ isEquilibriumEdgeConfig_allC rule.payoff N M
  exact (hstab T heq t ht).trans hT

/-- Almost-sure finite-time convergence to `allC N M` for the evolutionary stag hunt game when the
initial distribution is supported on configurations containing at least one $2 \times 2$ square
of cooperators (whose anchor `(i, j)` may vary across initial configurations). -/
theorem stagHunt_exists_square_ae_converges_allC {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (rule : ImitationRule N M) (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hSH : rule.payoff.p1 > rule.payoff.p3 ∧ rule.payoff.p3 > rule.payoff.p4 ∧
      rule.payoff.p4 > rule.payoff.p2)
    (hsum : rule.payoff.p1 + rule.payoff.p2 > 2 * rule.payoff.p3)
    {μ₀ : Measure (StrategyConfig N M)} [IsProbabilityMeasure μ₀]
    {P : Measure Ω} {S : ℕ → Ω → StrategyConfig N M}
    (hS : ProbabilityTheory.HasLaw (fun ω n ↦ S n ω) (segTrajMeasure rule hN hM μ₀) P)
    (hμ₀ : μ₀ {s | ∃ i₀ j₀, HasCoopSquare N M s i₀ j₀}ᶜ = 0) :
    ∀ᵐ ω ∂P, ∃ T : ℕ, ∀ t ≥ T, S t ω = allC N M := by
  let A₂ : Set (StrategyConfig N M) := {s | ∃ i₀ j₀, HasCoopSquare N M s i₀ j₀}
  have hinv : ProbabilityTheory.Kernel.IsKernelInvariant (segKernel rule hN hM) A₂ := by
    rw [segKernel_def, isKernelInvariant_fixedSegKernel_iff]
    rintro t s s' ⟨i₀, j₀, hs⟩ hpos
    have hinv_ij := isKernelInvariant_hasCoopSquare rule hN hM hSH hsum i₀ j₀
    rw [segKernel_def, isKernelInvariant_fixedSegKernel_iff] at hinv_ij
    exact ⟨i₀, j₀, hinv_ij t s s' hs hpos⟩
  have hreach : FiniteTimeReachable rule.payoff ∅ {allC N M} A₂ := by
    rw [finiteTimeReachable_def]
    refine ⟨(N - 2) + (M - 2), by omega, fun s₀ ⟨i₀, j₀, hs₀⟩ ↦ ?_⟩
    obtain ⟨k, hk, c, hc_adj, hrec⟩ :=
      exists_cegWalk_allC_of_hasCoopSquare rule.payoff hN hM hSH hsum i₀ j₀ hs₀
    exact ⟨k, hk, c, hc_adj, hrec ▸ Set.mem_singleton (allC N M)⟩
  have h1 := hasLaw_ae_reach_of_finiteTimeReachable rule hN hM ∅ hS hinv hreach hμ₀
  have h2 := hasLaw_ae_stabilize_of_reach_equilibrium rule hN hM ∅ hS
  filter_upwards [h1, h2] with ω ⟨T, hT⟩ hstab
  rw [Set.mem_singleton_iff] at hT
  refine ⟨T, fun t ht ↦ ?_⟩
  have heq : IsEquilibriumEdgeConfig rule.payoff (S T ω) :=
    hT ▸ isEquilibriumEdgeConfig_allC rule.payoff N M
  exact (hstab T heq t ht).trans hT

/-- Dirac initial-state specialization of `stagHunt_ae_converges_allC`: starting from any
deterministic configuration `s₀` containing a $2 \times 2$ square of cooperators, the canonical
SEG trajectory converges almost surely in finite time to `allC N M`. -/
theorem stagHunt_dirac_ae_converges_allC {N M : ℕ} (rule : ImitationRule N M)
    (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hSH : rule.payoff.p1 > rule.payoff.p3 ∧ rule.payoff.p3 > rule.payoff.p4 ∧
      rule.payoff.p4 > rule.payoff.p2)
    (hsum : rule.payoff.p1 + rule.payoff.p2 > 2 * rule.payoff.p3)
    {i₀ : Fin N} {j₀ : Fin M} {s₀ : StrategyConfig N M}
    (hs₀ : HasCoopSquare N M s₀ i₀ j₀) :
    ∀ᵐ ω ∂(segTrajMeasure rule hN hM (Measure.dirac s₀)),
      ∃ T : ℕ, ∀ t ≥ T, ω t = allC N M := by
  have hS : ProbabilityTheory.HasLaw (fun (ω : ℕ → StrategyConfig N M) n ↦ ω n)
      (segTrajMeasure rule hN hM (Measure.dirac s₀))
      (segTrajMeasure rule hN hM (Measure.dirac s₀)) :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hmeas : MeasurableSet {s : StrategyConfig N M | HasCoopSquare N M s i₀ j₀} :=
    (Set.to_countable _).measurableSet
  have hμ₀ : (Measure.dirac s₀) {s | HasCoopSquare N M s i₀ j₀}ᶜ = 0 := by
    rw [Measure.dirac_apply' _ hmeas.compl, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hs₀)]
  exact stagHunt_ae_converges_allC rule hN hM hSH hsum i₀ j₀ hS hμ₀

end StagHuntConvergence

/-! ### 2. Canonical Game Payoff Matrix Specializations -/

section GamePayoffMatrices

/-- Traditional two-player snowdrift game payoff matrix with entries `p1 = b - c / 2`,
`p2 = b - c`, `p3 = b`, and `p4 = 0`. -/
noncomputable def snowdriftGameMatrix (b c : ℝ) : PayoffMatrix := ⟨b - c / 2, b - c, b, 0⟩

/-- Definitional unfolding of `snowdriftGameMatrix`. -/
theorem snowdriftGameMatrix_def (b c : ℝ) :
    snowdriftGameMatrix b c = ⟨b - c / 2, b - c, b, 0⟩ := by rfl

/-- Evaluation of `(snowdriftGameMatrix b c).p1`. -/
@[simp, grind =]
theorem snowdriftGameMatrix_p1 (b c : ℝ) : (snowdriftGameMatrix b c).p1 = b - c / 2 := by rfl

/-- Evaluation of `(snowdriftGameMatrix b c).p2`. -/
@[simp, grind =]
theorem snowdriftGameMatrix_p2 (b c : ℝ) : (snowdriftGameMatrix b c).p2 = b - c := by rfl

/-- Evaluation of `(snowdriftGameMatrix b c).p3`. -/
@[simp, grind =]
theorem snowdriftGameMatrix_p3 (b c : ℝ) : (snowdriftGameMatrix b c).p3 = b := by rfl

/-- Evaluation of `(snowdriftGameMatrix b c).p4`. -/
@[simp, grind =]
theorem snowdriftGameMatrix_p4 (b c : ℝ) : (snowdriftGameMatrix b c).p4 = 0 := by rfl

/-- Verification of the snowdrift convergence conditions $p_3 > p_1 > p_2 > p_4$,
$p_1 + p_2 < p_3 + p_4$, and $4 p_2 < p_3 + 3 p_4$ in the parameter regime $0 < c < b < 4c/3$. -/
theorem snowdriftGameMatrix_satisfies_convergence {b c : ℝ}
    (hc : 0 < c) (hcb : c < b) (hbc : b < 4 * c / 3) :
    ((snowdriftGameMatrix b c).p3 > (snowdriftGameMatrix b c).p1 ∧
      (snowdriftGameMatrix b c).p1 > (snowdriftGameMatrix b c).p2 ∧
      (snowdriftGameMatrix b c).p2 > (snowdriftGameMatrix b c).p4) ∧
    (snowdriftGameMatrix b c).p1 + (snowdriftGameMatrix b c).p2 <
      (snowdriftGameMatrix b c).p3 + (snowdriftGameMatrix b c).p4 ∧
    4 * (snowdriftGameMatrix b c).p2 <
      (snowdriftGameMatrix b c).p3 + 3 * (snowdriftGameMatrix b c).p4 := by
  simp only [snowdriftGameMatrix_p1, snowdriftGameMatrix_p2, snowdriftGameMatrix_p3,
    snowdriftGameMatrix_p4]
  refine ⟨⟨by linarith only [hc], by linarith only [hc], by linarith only [hcb]⟩,
    by linarith only [hbc, hc], by linarith only [hbc]⟩

/-- Traditional two-player hawk-dove game payoff matrix with entries `p1 = b / 2`, `p2 = 0`,
`p3 = b`, and `p4 = (b - c) / 2`. -/
noncomputable def hawkDoveGameMatrix (b c : ℝ) : PayoffMatrix := ⟨b / 2, 0, b, (b - c) / 2⟩

/-- Definitional unfolding of `hawkDoveGameMatrix`. -/
theorem hawkDoveGameMatrix_def (b c : ℝ) :
    hawkDoveGameMatrix b c = ⟨b / 2, 0, b, (b - c) / 2⟩ := by rfl

/-- Evaluation of `(hawkDoveGameMatrix b c).p1`. -/
@[simp, grind =]
theorem hawkDoveGameMatrix_p1 (b c : ℝ) : (hawkDoveGameMatrix b c).p1 = b / 2 := by rfl

/-- Evaluation of `(hawkDoveGameMatrix b c).p2`. -/
@[simp, grind =]
theorem hawkDoveGameMatrix_p2 (b c : ℝ) : (hawkDoveGameMatrix b c).p2 = 0 := by rfl

/-- Evaluation of `(hawkDoveGameMatrix b c).p3`. -/
@[simp, grind =]
theorem hawkDoveGameMatrix_p3 (b c : ℝ) : (hawkDoveGameMatrix b c).p3 = b := by rfl

/-- Evaluation of `(hawkDoveGameMatrix b c).p4`. -/
@[simp, grind =]
theorem hawkDoveGameMatrix_p4 (b c : ℝ) : (hawkDoveGameMatrix b c).p4 = (b - c) / 2 := by rfl

/-- Verification of the snowdrift convergence conditions $p_3 > p_1 > p_2 > p_4$,
$p_1 + p_2 < p_3 + p_4$, and $4 p_2 < p_3 + 3 p_4$ for the hawk-dove game in the parameter regime
$0 < b < c < 5b/3$. -/
theorem hawkDoveGameMatrix_satisfies_convergence {b c : ℝ}
    (hb : 0 < b) (hbc : b < c) (hcb : c < 5 * b / 3) :
    ((hawkDoveGameMatrix b c).p3 > (hawkDoveGameMatrix b c).p1 ∧
      (hawkDoveGameMatrix b c).p1 > (hawkDoveGameMatrix b c).p2 ∧
      (hawkDoveGameMatrix b c).p2 > (hawkDoveGameMatrix b c).p4) ∧
    (hawkDoveGameMatrix b c).p1 + (hawkDoveGameMatrix b c).p2 <
      (hawkDoveGameMatrix b c).p3 + (hawkDoveGameMatrix b c).p4 ∧
    4 * (hawkDoveGameMatrix b c).p2 <
      (hawkDoveGameMatrix b c).p3 + 3 * (hawkDoveGameMatrix b c).p4 := by
  simp only [hawkDoveGameMatrix_p1, hawkDoveGameMatrix_p2, hawkDoveGameMatrix_p3,
    hawkDoveGameMatrix_p4]
  refine ⟨⟨by linarith only [hb], by linarith only [hb], by linarith only [hbc]⟩,
    by linarith only [hcb, hb], by linarith only [hcb]⟩

/-- Traditional two-player chicken game payoff matrix with entries `p1 = b / 2`, `p2 = 0`,
`p3 = b`, and `p4 = -c`. -/
noncomputable def chickenGameMatrix (b c : ℝ) : PayoffMatrix := ⟨b / 2, 0, b, -c⟩

/-- Definitional unfolding of `chickenGameMatrix`. -/
theorem chickenGameMatrix_def (b c : ℝ) :
    chickenGameMatrix b c = ⟨b / 2, 0, b, -c⟩ := by rfl

/-- Evaluation of `(chickenGameMatrix b c).p1`. -/
@[simp, grind =]
theorem chickenGameMatrix_p1 (b c : ℝ) : (chickenGameMatrix b c).p1 = b / 2 := by rfl

/-- Evaluation of `(chickenGameMatrix b c).p2`. -/
@[simp, grind =]
theorem chickenGameMatrix_p2 (b c : ℝ) : (chickenGameMatrix b c).p2 = 0 := by rfl

/-- Evaluation of `(chickenGameMatrix b c).p3`. -/
@[simp, grind =]
theorem chickenGameMatrix_p3 (b c : ℝ) : (chickenGameMatrix b c).p3 = b := by rfl

/-- Evaluation of `(chickenGameMatrix b c).p4`. -/
@[simp, grind =]
theorem chickenGameMatrix_p4 (b c : ℝ) : (chickenGameMatrix b c).p4 = -c := by rfl

/-- Verification of the snowdrift convergence conditions $p_3 > p_1 > p_2 > p_4$,
$p_1 + p_2 < p_3 + p_4$, and $4 p_2 < p_3 + 3 p_4$ for the chicken game in the parameter regime
$b > 0$, $c > 0$, and $b > 3c$. -/
theorem chickenGameMatrix_satisfies_convergence {b c : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hbc : b > 3 * c) :
    ((chickenGameMatrix b c).p3 > (chickenGameMatrix b c).p1 ∧
      (chickenGameMatrix b c).p1 > (chickenGameMatrix b c).p2 ∧
      (chickenGameMatrix b c).p2 > (chickenGameMatrix b c).p4) ∧
    (chickenGameMatrix b c).p1 + (chickenGameMatrix b c).p2 <
      (chickenGameMatrix b c).p3 + (chickenGameMatrix b c).p4 ∧
    4 * (chickenGameMatrix b c).p2 <
      (chickenGameMatrix b c).p3 + 3 * (chickenGameMatrix b c).p4 := by
  simp only [chickenGameMatrix_p1, chickenGameMatrix_p2, chickenGameMatrix_p3,
    chickenGameMatrix_p4]
  refine ⟨⟨by linarith only [hb], by linarith only [hb], by linarith only [hc]⟩,
    by linarith only [hbc, hc], by linarith only [hbc]⟩

/-- Canonical normalized two-player stag hunt game payoff matrix with entries `p1 = 1`,
`p2 = -r`, `p3 = r`, and `p4 = 0`. -/
def stagHuntGameMatrix (r : ℝ) : PayoffMatrix := ⟨1, -r, r, 0⟩

/-- Definitional unfolding of `stagHuntGameMatrix`. -/
theorem stagHuntGameMatrix_def (r : ℝ) :
    stagHuntGameMatrix r = ⟨1, -r, r, 0⟩ := by rfl

/-- Evaluation of `(stagHuntGameMatrix r).p1`. -/
@[simp, grind =]
theorem stagHuntGameMatrix_p1 (r : ℝ) : (stagHuntGameMatrix r).p1 = 1 := by rfl

/-- Evaluation of `(stagHuntGameMatrix r).p2`. -/
@[simp, grind =]
theorem stagHuntGameMatrix_p2 (r : ℝ) : (stagHuntGameMatrix r).p2 = -r := by rfl

/-- Evaluation of `(stagHuntGameMatrix r).p3`. -/
@[simp, grind =]
theorem stagHuntGameMatrix_p3 (r : ℝ) : (stagHuntGameMatrix r).p3 = r := by rfl

/-- Evaluation of `(stagHuntGameMatrix r).p4`. -/
@[simp, grind =]
theorem stagHuntGameMatrix_p4 (r : ℝ) : (stagHuntGameMatrix r).p4 = 0 := by rfl

/-- Verification of the stag hunt convergence conditions $p_1 > p_3 > p_4 > p_2$ and
$p_1 + p_2 > 2 p_3$ for `stagHuntGameMatrix r` when $0 < r < 1/3$. -/
theorem stagHuntGameMatrix_satisfies_convergence {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 3) :
    ((stagHuntGameMatrix r).p1 > (stagHuntGameMatrix r).p3 ∧
      (stagHuntGameMatrix r).p3 > (stagHuntGameMatrix r).p4 ∧
      (stagHuntGameMatrix r).p4 > (stagHuntGameMatrix r).p2) ∧
    (stagHuntGameMatrix r).p1 + (stagHuntGameMatrix r).p2 > 2 * (stagHuntGameMatrix r).p3 := by
  simp only [stagHuntGameMatrix_p1, stagHuntGameMatrix_p2, stagHuntGameMatrix_p3,
    stagHuntGameMatrix_p4]
  refine ⟨⟨by linarith only [hr1], by linarith only [hr0], by linarith only [hr0]⟩,
    by linarith only [hr1]⟩

/-- Almost-sure finite-time convergence to `allC N M` for the canonical normalized stag hunt game
`stagHuntGameMatrix r` with $0 < r < 1/3$ when the initial distribution is supported on
configurations containing a $2 \times 2$ square of cooperators at `(i₀, j₀)`. -/
theorem stagHuntGameMatrix_ae_converges_allC {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (rule : ImitationRule N M) (hN : 3 ≤ N) (hM : 3 ≤ M)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 3)
    (hpay : rule.payoff = stagHuntGameMatrix r)
    (i₀ : Fin N) (j₀ : Fin M)
    {μ₀ : Measure (StrategyConfig N M)} [IsProbabilityMeasure μ₀]
    {P : Measure Ω} {S : ℕ → Ω → StrategyConfig N M}
    (hS : ProbabilityTheory.HasLaw (fun ω n ↦ S n ω) (segTrajMeasure rule hN hM μ₀) P)
    (hμ₀ : μ₀ {s | HasCoopSquare N M s i₀ j₀}ᶜ = 0) :
    ∀ᵐ ω ∂P, ∃ T : ℕ, ∀ t ≥ T, S t ω = allC N M := by
  have hconv := stagHuntGameMatrix_satisfies_convergence hr0 hr1
  rw [← hpay] at hconv
  exact stagHunt_ae_converges_allC rule hN hM hconv.1 hconv.2 i₀ j₀ hS hμ₀

/-- Dirac initial-state specialization of `stagHuntGameMatrix_ae_converges_allC`: starting from any
deterministic configuration `s₀` containing a $2 \times 2$ square of cooperators under
`stagHuntGameMatrix r` ($0 < r < 1/3$), the canonical SEG trajectory converges almost surely in
finite time to `allC N M`. -/
theorem stagHuntGameMatrix_dirac_ae_converges_allC {N M : ℕ} (rule : ImitationRule N M)
    (hN : 3 ≤ N) (hM : 3 ≤ M) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 3)
    (hpay : rule.payoff = stagHuntGameMatrix r)
    {i₀ : Fin N} {j₀ : Fin M} {s₀ : StrategyConfig N M}
    (hs₀ : HasCoopSquare N M s₀ i₀ j₀) :
    ∀ᵐ ω ∂(segTrajMeasure rule hN hM (Measure.dirac s₀)),
      ∃ T : ℕ, ∀ t ≥ T, ω t = allC N M := by
  have hconv := stagHuntGameMatrix_satisfies_convergence hr0 hr1
  rw [← hpay] at hconv
  exact stagHunt_dirac_ae_converges_allC rule hN hM hconv.1 hconv.2 hs₀

end GamePayoffMatrices

/-! ### 3. Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

/-- Deterministic stag hunt imitation rule on a $4 \times 4$ toroidal grid with normalized payoff
matrix `stagHuntGameMatrix (1 / 4)` and imitation lower bound `delta = 1`. -/
noncomputable def deterministicStagHuntRule : ImitationRule 4 4 where
  payoff := stagHuntGameMatrix (1 / 4)
  delta := 1
  deltaPos := zero_lt_one
  prob := fun _ s u v ↦
    if payoff (stagHuntGameMatrix (1 / 4)) s u < payoff (stagHuntGameMatrix (1 / 4)) s v then
      1
    else 0
  nonneg := fun _ _ _ _ ↦ by split_ifs <;> norm_num
  leOne := fun _ _ _ _ ↦ by split_ifs <;> norm_num
  imitateLowerBound := fun _ s u v _ hlt ↦ by rw [ite_eq_left hlt]

/-- Definitional unfolding of `deterministicStagHuntRule`. -/
theorem deterministicStagHuntRule_def :
    deterministicStagHuntRule =
      { payoff := stagHuntGameMatrix (1 / 4)
        delta := 1
        deltaPos := zero_lt_one
        prob := fun _ s u v ↦
          if payoff (stagHuntGameMatrix (1 / 4)) s u < payoff (stagHuntGameMatrix (1 / 4)) s v then
            1
          else 0
        nonneg := fun _ _ _ _ ↦ by split_ifs <;> norm_num
        leOne := fun _ _ _ _ ↦ by split_ifs <;> norm_num
        imitateLowerBound := fun _ s u v _ hlt ↦ by rw [ite_eq_left hlt] } := by rfl

/-- Evaluation of `deterministicStagHuntRule.payoff`. -/
@[simp, grind =]
theorem deterministicStagHuntRule_payoff :
    deterministicStagHuntRule.payoff = stagHuntGameMatrix (1 / 4) := by rfl

/-- Evaluation of `deterministicStagHuntRule.delta`. -/
@[simp, grind =]
theorem deterministicStagHuntRule_delta :
    deterministicStagHuntRule.delta = 1 := by rfl

/-- Concrete $4 \times 4$ mixed configuration with a $2 \times 2$ square of cooperators at
`(1, 1), (2, 1), (1, 2), (2, 2)` and defectors at the remaining $12$ vertices. -/
def stagHuntSquareConfig : StrategyConfig 4 4 :=
  fun u ↦ if u ∈ SimpleGraph.cyclicRect (1 : Fin 4) 2 (1 : Fin 4) 2 then Strategy.C else Strategy.D

/-- Definitional unfolding of `stagHuntSquareConfig`. -/
theorem stagHuntSquareConfig_def :
    stagHuntSquareConfig =
      fun u : Fin 4 × Fin 4 ↦
        if u ∈ SimpleGraph.cyclicRect (1 : Fin 4) 2 (1 : Fin 4) 2 then Strategy.C
        else Strategy.D := by rfl

/-- Pointwise evaluation of `stagHuntSquareConfig`. -/
@[simp, grind =]
theorem stagHuntSquareConfig_apply (u : Fin 4 × Fin 4) :
    stagHuntSquareConfig u =
      if u ∈ SimpleGraph.cyclicRect (1 : Fin 4) 2 (1 : Fin 4) 2 then Strategy.C
      else Strategy.D := by rfl

/-- `stagHuntSquareConfig` satisfies `HasCoopSquare` at anchor `(1, 1)`. -/
theorem stagHuntSquareConfig_hasCoopSquare :
    HasCoopSquare 4 4 stagHuntSquareConfig 1 1 := by
  rw [hasCoopSquare_iff_forall_mem_cyclicRect (by omega) (by omega)]
  intro u hu
  simp [hu]

/-- Non-vacuity witness for `stagHuntGameMatrix_dirac_ae_converges_allC`: starting from the mixed
configuration `stagHuntSquareConfig`, `deterministicStagHuntRule` converges almost surely in finite
time to `allC 4 4`. -/
theorem stagHuntSquareConfig_ae_converges_allC :
    ∀ᵐ ω ∂(segTrajMeasure deterministicStagHuntRule (by omega) (by omega)
      (Measure.dirac stagHuntSquareConfig)),
      ∃ T : ℕ, ∀ t ≥ T, ω t = allC 4 4 :=
  stagHuntGameMatrix_dirac_ae_converges_allC deterministicStagHuntRule (by omega) (by omega)
    (by norm_num) (by norm_num) deterministicStagHuntRule_payoff stagHuntSquareConfig_hasCoopSquare

end Witnesses

end Papers.arxiv_2306_16628
