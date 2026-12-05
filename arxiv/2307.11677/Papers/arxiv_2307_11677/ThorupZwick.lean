module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Shiri Chechik, Keerti
   Choudhary, Sarel Cohen, Tobias Friedrich, Martin Schirneck, "Improved Approximate Distance
   Oracles: Bypassing the Thorup-Zwick Bound in Dense Graphs", arXiv:2307.11677,
   https://arxiv.org/abs/2307.11677. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_11677.PivotSampling

import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Thorup–Zwick Subset Distance Oracle on `B × B` (Theorem 7)

This module proves unconditionally under standard Lean axioms the existence of a `(B × B)`-subset
approximate distance oracle with multiplicative stretch `2k - 1`, space `O_k(|B|^{1 + 1/k})`,
and `≤ k` query operations (`O_k(1)` query time for every fixed `k ≥ 1`), corresponding to
Theorem 7 (`thm:lean_ThorupZwick`, `main.tex:709-716`) of Bilò, Chechik, Choudhary, Cohen,
Friedrich, and Schirneck, *"Improved Approximate Distance Oracles: Bypassing the Thorup-Zwick
Bound in Dense Graphs"* (`arXiv:2307.11677`, Section 5).

We formalize the Thorup–Zwick (2005) hierarchy construction restricted to the metric `(B, d_G)`
on `B ⊆ V`:

* A decreasing hierarchy `B = A₀ ⊇ A₁ ⊇ ⋯ ⊇ A_{k-1} ⊇ A_k = ∅`,
* For each `u ∈ B` and `i < k`, a closest reachable pivot `p_i(u) ∈ A_i` and its distance
  `d(u, A_i)`,
* Bunches `Bunch(u) = ⋃_{i < k} {x ∈ A_i | d(u, x) < d(u, A_{i+1})}`,
* The `≤ k`-step alternating query loop (`tzQueryLoop`), proved to achieve exact multiplicative
  stretch `2k - 1` on all pairs `(u, v) ∈ B × B` (returning `⊤` on disconnected pairs),
* The probabilistic-method expectation bound `E[∑_{u ∈ B} |Bunch(u)|] ≤ k |B|^{1 + 1/k}` under
  independent coin flips with probability `q = |B|^{-1/k}`, yielding a deterministic hierarchy
  with total space `≤ (2k + 1) |B| + 2k |B|^{1 + 1/k}`.

## Main definitions

* `levelEDist`: distance `d_G(u, A_i)` in `WithTop ℝ`.
* `tzBunchLayer` / `tzBunch`: level-`i` bunch and total bunch `Bunch(u)`.
* `SubsetThorupZwickOracle`: concrete subset distance oracle storing the hierarchy, pivots,
  and bunches, with value-coupled `wordSpace`, `query`, and `querySteps`.

## Main results

* `SubsetThorupZwickOracle.querySteps_le`: every query executes at most `k` loop iterations.
* `SubsetThorupZwickOracle.hasSubsetMultStretch`: exact multiplicative stretch `2k - 1` on
  `B × B`.
* `exists_hierarchy_bunch_sum_le`: probabilistic-method existence of a hierarchy with
  `∑_{u ∈ B} |Bunch(u)| ≤ k |B|^{1 + 1/k}`.
* `theorem_lean_thorupZwick`: Theorem 7 (`thm:lean_ThorupZwick`), unconditional existence of
  `SubsetThorupZwickOracle G w B k` with stretch `2k - 1`, space `O_k(|B|^{1 + 1/k})`, and
  `≤ k` query steps.
-/

public section

namespace Papers.arxiv_2307_11677

open SimpleGraph
open scoped NNReal

section SubsetOracleStructure

variable {V : Type*}

/-- Extended distance `d_G(u, S) = min_{p ∈ S} d_G(u, p)` in `WithTop ℝ` (`⊤` if `S` has no
vertex reachable from `u`). -/
noncomputable def levelEDist (G : SimpleGraph V) (w : Sym2 V → ℝ) (S : Finset V) (u : V) :
    WithTop ℝ :=
  S.inf fun p => graphEDist G w u p

lemma levelEDist_empty (G : SimpleGraph V) (w : Sym2 V → ℝ) (u : V) :
    levelEDist G w ∅ u = ⊤ := by
  simp [levelEDist]

lemma levelEDist_le_of_mem (G : SimpleGraph V) (w : Sym2 V → ℝ) {S : Finset V} {u p : V}
    (hp : p ∈ S) : levelEDist G w S u ≤ graphEDist G w u p :=
  Finset.inf_le hp

lemma levelEDist_eq_zero_of_mem {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) {S : Finset V} {u : V} (hu : u ∈ S) :
    levelEDist G w S u = (0 : ℝ) := by
  refine le_antisymm ?_ ?_
  · exact (levelEDist_le_of_mem G w hu).trans_eq (graphEDist_self hw u)
  · refine Finset.le_inf fun p _ => ?_
    by_cases hr : G.Reachable u p
    · rw [graphEDist_of_reachable hr]
      exact WithTop.coe_le_coe.mpr (vertexDist_nonneg hw u p)
    · rw [graphEDist_of_not_reachable hr]; exact le_top

/-- Level-`i` Thorup–Zwick bunch of vertex `u`: all vertices in `A_i` strictly closer to `u` than
the closest vertex in `A_{i+1}`. -/
noncomputable def tzBunchLayer (G : SimpleGraph V) (w : Sym2 V → ℝ) {k : ℕ}
    (A : Fin (k + 1) → Finset V) (u : V) (i : Fin k) : Finset V := by
  classical
  exact (A i.castSucc).filter fun x => graphEDist G w u x < levelEDist G w (A i.succ) u

/-- Total Thorup–Zwick bunch `Bunch(u) = ⋃_{i < k} tzBunchLayer A u i`. -/
noncomputable def tzBunch [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ℝ) {k : ℕ}
    (A : Fin (k + 1) → Finset V) (u : V) : Finset V :=
  Finset.univ.biUnion fun i : Fin k => tzBunchLayer G w A u i

lemma mem_tzBunchLayer_iff {G : SimpleGraph V} {w : Sym2 V → ℝ} {k : ℕ}
    {A : Fin (k + 1) → Finset V} {u x : V} {i : Fin k} :
    x ∈ tzBunchLayer G w A u i ↔
      x ∈ A i.castSucc ∧ graphEDist G w u x < levelEDist G w (A i.succ) u := by
  classical
  simp [tzBunchLayer]

lemma mem_tzBunch_iff [DecidableEq V] {G : SimpleGraph V} {w : Sym2 V → ℝ} {k : ℕ}
    {A : Fin (k + 1) → Finset V} {u x : V} :
    x ∈ tzBunch G w A u ↔ ∃ i : Fin k, x ∈ tzBunchLayer G w A u i := by
  simp [tzBunch]

/-- Concrete `(B × B)`-subset Thorup–Zwick distance oracle with parameter `k`. -/
structure SubsetThorupZwickOracle [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (B : Finset V) (k : ℕ) where
  /-- Decreasing hierarchy `B = levels 0 ⊇ levels 1 ⊇ ⋯ ⊇ levels k = ∅`. -/
  levels : Fin (k + 1) → Finset V
  /-- Base level equals `B`. -/
  levels_zero : levels 0 = B
  /-- Top level is empty. -/
  levels_last : levels (Fin.last k) = ∅
  /-- Hierarchy monotonicity. -/
  levels_anti : ∀ i : Fin k, levels i.succ ⊆ levels i.castSucc
  /-- Stored level-`i` closest reachable pivot `p_i(u) ∈ levels i` for each `u ∈ B` and `i < k`.
  -/
  pivot : V → Fin k → Option V
  /-- When `pivot u i = some p`, `p` lies in `levels i.castSucc`, is reachable from `u`, and
  achieves `levelEDist G w (levels i.castSucc) u`. -/
  pivot_some : ∀ {u : V} {i : Fin k} {p : V}, pivot u i = some p →
    p ∈ levels i.castSucc ∧ G.Reachable u p ∧
    graphEDist G w u p = levelEDist G w (levels i.castSucc) u
  /-- When `pivot u i = none`, no vertex in `levels i.castSucc` is reachable from `u`. -/
  pivot_none : ∀ {u : V} {i : Fin k}, pivot u i = none →
    levelEDist G w (levels i.castSucc) u = ⊤
  /-- Stored bunch `Bunch(u)` for each vertex `u`. -/
  bunch : V → Finset V
  /-- For every `u ∈ B`, `bunch u` equals `tzBunch G w levels u`. -/
  bunch_eq : ∀ u ∈ B, bunch u = tzBunch G w levels u

namespace SubsetThorupZwickOracle

variable [DecidableEq V] {G : SimpleGraph V} {w : Sym2 V → ℝ} {B : Finset V} {k : ℕ}

/-- Value-coupled machine-word space of `SubsetThorupZwickOracle`:
* `|B|` words for subset index/component metadata,
* `2 k |B|` words for `(p_i(u), d(u, p_i(u)))` over `u ∈ B, i < k`,
* `2 ∑_{u ∈ B} |Bunch(u)|` words for the bunch distance hash/lookup tables. -/
def wordSpace (O : SubsetThorupZwickOracle G w B k) : ℕ :=
  B.card + 2 * k * B.card + 2 * ∑ u ∈ B, (O.bunch u).card

/-- Explicit Thorup–Zwick alternating query loop returning `(distance estimate, step count)`. -/
noncomputable def tzQueryLoop (O : SubsetThorupZwickOracle G w B k)
    (step : ℕ) (x y : V) : WithTop ℝ × ℕ :=
  if hstep : step < k then
    match O.pivot x ⟨step, hstep⟩ with
    | none => (⊤, 1)
    | some p =>
      if p ∈ O.bunch y then
        (graphEDist G w x p + graphEDist G w y p, 1)
      else
        let res := O.tzQueryLoop (step + 1) y x
        (res.1, res.2 + 1)
  else (⊤, 0)
termination_by k - step

/-- Distance estimate returned by `SubsetThorupZwickOracle` on query `(u, v)`. -/
noncomputable def query (O : SubsetThorupZwickOracle G w B k) (u v : V) : WithTop ℝ :=
  (O.tzQueryLoop 0 u v).1

/-- Exact number of loop iterations executed by `O.query u v`. -/
noncomputable def querySteps (O : SubsetThorupZwickOracle G w B k) (u v : V) : ℕ :=
  (O.tzQueryLoop 0 u v).2

private lemma tzQueryLoop_steps_le (O : SubsetThorupZwickOracle G w B k) (step : ℕ) (x y : V) :
    (O.tzQueryLoop step x y).2 ≤ k - step := by
  induction hn : k - step generalizing step x y with
  | zero =>
    have hge : ¬(step < k) := by omega
    rw [tzQueryLoop]
    simp [hge]
  | succ m ih =>
    have hstep : step < k := by omega
    rw [tzQueryLoop]
    simp only [hstep, ↓reduceDIte]
    cases hcp : O.pivot x ⟨step, hstep⟩ with
    | none => simp only; omega
    | some p =>
      by_cases hmem : p ∈ O.bunch y
      · simp only [hmem, ↓reduceIte]; omega
      · simp only [hmem, ↓reduceIte]
        have hsub : k - (step + 1) = m := by omega
        have hrec := ih (step + 1) y x hsub
        omega

/-- Every query executes at most `k` iterations (`O_k(1)` query time). -/
theorem querySteps_le (O : SubsetThorupZwickOracle G w B k) (u v : V) :
    O.querySteps u v ≤ k := by
  simpa [querySteps] using O.tzQueryLoop_steps_le 0 u v

private lemma graphEDist_le_tzQueryLoop {W : ℝ} (hw : BoundedPosWeights G w W)
    (O : SubsetThorupZwickOracle G w B k) (step : ℕ) (x y : V) :
    graphEDist G w x y ≤ (O.tzQueryLoop step x y).1 := by
  induction hn : k - step generalizing step x y with
  | zero =>
    have hge : ¬(step < k) := by omega
    rw [tzQueryLoop]
    simp [hge]
  | succ m ih =>
    have hstep : step < k := by omega
    rw [tzQueryLoop]
    simp only [hstep, ↓reduceDIte]
    cases hcp : O.pivot x ⟨step, hstep⟩ with
    | none => exact le_top
    | some p =>
      by_cases hmem : p ∈ O.bunch y
      · simp only [hmem, ↓reduceIte]
        rw [graphEDist_comm G w y p]
        exact graphEDist_triangle hw.nonneg x p y
      · simp only [hmem, ↓reduceIte]
        have hrec := ih (step + 1) y x (by omega)
        rwa [graphEDist_comm G w y x] at hrec

/-- Core Thorup–Zwick stretch induction: if `levelEDist O.levels x step ≤ step * d(x, y)` on a
reachable pair `x, y ∈ B`, then `tzQueryLoop step x y` returns at most `(2k - 1) * d(x, y)`. -/
private lemma tzQueryLoop_le_stretch {W : ℝ} (hw : BoundedPosWeights G w W)
    (O : SubsetThorupZwickOracle G w B k) (hk : 1 ≤ k) :
    ∀ (m : ℕ) (step : ℕ), k - step = m →
      ∀ (x y : V), x ∈ B → y ∈ B → G.Reachable x y →
        (hstep : step < k) →
        levelEDist G w (O.levels ⟨step, by omega⟩) x ≤
          (((step : ℝ) * vertexDist G w x y : ℝ) : WithTop ℝ) →
        (O.tzQueryLoop step x y).1 ≤
          ((((2 * k - 1 : ℕ) : ℝ) * vertexDist G w x y : ℝ) : WithTop ℝ) := by
  intro m
  induction m with
  | zero =>
    intro step hsub _ _ _ _ _ hstep
    omega
  | succ m ih =>
    intro step hsub x y hxB hyB hreach hstep hlev
    set Δ := vertexDist G w x y
    have hΔ_nn : 0 ≤ Δ := vertexDist_nonneg hw.nonneg x y
    rw [tzQueryLoop]
    simp only [hstep, ↓reduceDIte]
    cases hcp : O.pivot x ⟨step, hstep⟩ with
    | none =>
      have htop := O.pivot_none hcp
      change levelEDist G w (O.levels ⟨step, by omega⟩) x = ⊤ at htop
      rw [htop] at hlev
      exact absurd (top_le_iff.mp hlev) WithTop.coe_ne_top
    | some p =>
      obtain ⟨hp_lev, hp_reach, hp_edist⟩ := O.pivot_some hcp
      have hp_dist_le : vertexDist G w x p ≤ (step : ℝ) * Δ := by
        have h1 : graphEDist G w x p ≤ (((step : ℝ) * Δ : ℝ) : WithTop ℝ) := by
          rw [hp_edist]; exact hlev
        rw [graphEDist_of_reachable hp_reach] at h1
        exact WithTop.coe_le_coe.mp h1
      have hyp_reach : G.Reachable y p := hreach.symm.trans hp_reach
      have hyp_dist_le : vertexDist G w y p ≤ ((step : ℝ) + 1) * Δ := by
        have htri := vertexDist_triangle hw.nonneg hreach.symm hp_reach
        rw [vertexDist_comm y x] at htri
        linarith
      by_cases hmem : p ∈ O.bunch y
      · simp only [hmem, ↓reduceIte]
        rw [graphEDist_of_reachable hp_reach, graphEDist_of_reachable hyp_reach, ← WithTop.coe_add]
        refine WithTop.coe_le_coe.mpr ?_
        have hcoef : (2 * (step : ℝ) + 1) ≤ ((2 * k - 1 : ℕ) : ℝ) := by
          have : 2 * step + 1 ≤ 2 * k - 1 := by omega
          exact_mod_cast this
        have hsum : vertexDist G w x p + vertexDist G w y p ≤ (2 * (step : ℝ) + 1) * Δ := by
          linarith
        exact hsum.trans (mul_le_mul_of_nonneg_right hcoef hΔ_nn)
      · simp only [hmem, ↓reduceIte]
        have hnot_layer : p ∉ tzBunchLayer G w O.levels y ⟨step, hstep⟩ := by
          intro hin
          exact hmem (by rw [O.bunch_eq y hyB]; exact mem_tzBunch_iff.mpr ⟨⟨step, hstep⟩, hin⟩)
        have hnext_le : levelEDist G w (O.levels ⟨step + 1, by omega⟩) y ≤ graphEDist G w y p := by
          by_contra hlt
          push Not at hlt
          exact hnot_layer (mem_tzBunchLayer_iff.mpr ⟨hp_lev, hlt⟩)
        have hstep1_lt : step + 1 < k := by
          by_contra hge
          have heq : (⟨step + 1, by omega⟩ : Fin (k + 1)) = Fin.last k := by
            ext; simp [Fin.last]; omega
          rw [heq, O.levels_last, levelEDist_empty] at hnext_le
          rw [graphEDist_of_reachable hyp_reach] at hnext_le
          exact WithTop.coe_ne_top (top_le_iff.mp hnext_le)
        have hlev_next : levelEDist G w (O.levels ⟨step + 1, by omega⟩) y ≤
            ((((step + 1 : ℕ) : ℝ) * vertexDist G w y x : ℝ) : WithTop ℝ) := by
          refine hnext_le.trans ?_
          rw [graphEDist_of_reachable hyp_reach, vertexDist_comm y x]
          exact WithTop.coe_le_coe.mpr (by push_cast; linarith)
        have hrec := ih (step + 1) (by omega) y x hyB hxB hreach.symm hstep1_lt hlev_next
        rwa [vertexDist_comm y x] at hrec

/-- **Multiplicative stretch `2k - 1` of `SubsetThorupZwickOracle` on `B × B`** (handles both
connected and disconnected pairs cleanly). -/
theorem hasSubsetMultStretch {W : ℝ} (hw : BoundedPosWeights G w W)
    (O : SubsetThorupZwickOracle G w B k) (hk : 1 ≤ k) :
    HasSubsetMultStretch G w B ((2 * k - 1 : ℕ) : ℝ) O.query := by
  rw [hasSubsetMultStretch_iff]
  intro s hs t ht
  constructor
  · intro hnot
    have hlo := O.graphEDist_le_tzQueryLoop hw 0 s t
    rw [graphEDist_of_not_reachable hnot] at hlo
    exact top_le_iff.mp hlo
  · intro hreach
    have h0 : levelEDist G w (O.levels ⟨0, by omega⟩) s ≤
        ((((0 : ℕ) : ℝ) * vertexDist G w s t : ℝ) : WithTop ℝ) := by
      have hlev0 : O.levels ⟨0, by omega⟩ = B := O.levels_zero
      rw [hlev0, levelEDist_eq_zero_of_mem hw.nonneg hs]
      simp
    have hhi : O.query s t ≤ ((((2 * k - 1 : ℕ) : ℝ) * vertexDist G w s t : ℝ) : WithTop ℝ) :=
      O.tzQueryLoop_le_stretch hw hk k 0 (by omega) s t hs ht hreach hk h0
    have hne : O.query s t ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hhi
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hne
    have hlo : graphEDist G w s t ≤ O.query s t := O.graphEDist_le_tzQueryLoop hw 0 s t
    rw [graphEDist_of_reachable hreach, ← hr] at hlo
    rw [← hr] at hhi
    exact ⟨r, hr.symm, WithTop.coe_le_coe.mp hlo, WithTop.coe_le_coe.mp hhi⟩

end SubsetThorupZwickOracle

end SubsetOracleStructure

section ProbabilisticHierarchyExistence

variable {V : Type*}

/-- Construct a `SubsetThorupZwickOracle` from any valid decreasing hierarchy `A`. -/
theorem exists_subsetThorupZwickOracle_of_levels [DecidableEq V]
    {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {B : Finset V} {k : ℕ} (A : Fin (k + 1) → Finset V)
    (h0 : A 0 = B) (hlast : A (Fin.last k) = ∅)
    (hanti : ∀ i : Fin k, A i.succ ⊆ A i.castSucc) :
    ∃ O : SubsetThorupZwickOracle G w B k,
      O.levels = A ∧ ∀ u ∈ B, O.bunch u = tzBunch G w A u := by
  classical
  let reachIn : V → Fin k → Finset V := fun u i =>
    (A i.castSucc).filter fun p => G.Reachable u p
  let pivot : V → Fin k → Option V := fun u i =>
    if hne : (reachIn u i).Nonempty then
      some (Finset.exists_min_image (reachIn u i) (fun p => vertexDist G w u p) hne).choose
    else none
  have hpivot_some : ∀ {u : V} {i : Fin k} {p : V}, pivot u i = some p →
      p ∈ A i.castSucc ∧ G.Reachable u p ∧
      graphEDist G w u p = levelEDist G w (A i.castSucc) u := by
    intro u i p hcp
    by_cases hne : (reachIn u i).Nonempty
    · simp only [pivot, hne, ↓reduceDIte, Option.some.injEq] at hcp
      have hspec :=
        (Finset.exists_min_image (reachIn u i) (fun q => vertexDist G w u q) hne).choose_spec
      subst hcp
      have hmem := Finset.mem_filter.mp hspec.1
      refine ⟨hmem.1, hmem.2, le_antisymm ?_ (levelEDist_le_of_mem G w hmem.1)⟩
      refine Finset.le_inf fun q hq => ?_
      by_cases hqr : G.Reachable u q
      · rw [graphEDist_of_reachable hmem.2, graphEDist_of_reachable hqr]
        exact WithTop.coe_le_coe.mpr (hspec.2 q (Finset.mem_filter.mpr ⟨hq, hqr⟩))
      · rw [graphEDist_of_not_reachable hqr]; exact le_top
    · simp only [pivot, hne, ↓reduceDIte, reduceCtorEq] at hcp
  have hpivot_none : ∀ {u : V} {i : Fin k}, pivot u i = none →
      levelEDist G w (A i.castSucc) u = ⊤ := by
    intro u i hcp
    refine top_le_iff.mp (Finset.le_inf fun q hq => ?_)
    by_contra hlt
    have hqr : G.Reachable u q := by
      by_contra hnr
      rw [graphEDist_of_not_reachable hnr] at hlt
      exact hlt le_rfl
    have hne : (reachIn u i).Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hq, hqr⟩⟩
    simp only [pivot, hne, ↓reduceDIte, reduceCtorEq] at hcp
  refine ⟨⟨A, h0, hlast, hanti, pivot, hpivot_some, hpivot_none,
    fun u => if u ∈ B then tzBunch G w A u else ∅, fun u hu => by simp [hu]⟩, rfl,
    fun u hu => by simp [hu]⟩

/-- Finite geometric series identity: `q * ∑_{t < m} (1 - q)^t = 1 - (1 - q)^m`. -/
private lemma mul_geom_sum_one_sub (q : ℝ) (m : ℕ) :
    q * ∑ t ∈ Finset.range m, (1 - q) ^ t = 1 - (1 - q) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- Consequently, for `0 < q ≤ 1`, `∑_{t < m} (1 - q) ^ (t + 1) ≤ 1 / q`. -/
private lemma sum_one_sub_pow_succ_le_inv {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (m : ℕ) :
    ∑ t ∈ Finset.range m, (1 - q) ^ (t + 1) ≤ 1 / q := by
  have h0 : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have h1 : 0 ≤ (1 - q) ^ m := pow_nonneg h0 m
  have hmul : q * ∑ t ∈ Finset.range m, (1 - q) ^ (t + 1) ≤ 1 := by
    calc q * ∑ t ∈ Finset.range m, (1 - q) ^ (t + 1)
        ≤ q * ∑ t ∈ Finset.range m, (1 - q) ^ t := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) hq0.le
          rw [pow_succ]
          nlinarith [pow_nonneg h0 t]
      _ = 1 - (1 - q) ^ m := mul_geom_sum_one_sub q m
      _ ≤ 1 := by linarith
  rw [le_div_iff₀ hq0, mul_comm]
  exact hmul

/-- Independent hierarchy levels generated by coin matrix `ω : V × Fin (k - 1) → Bool`:
vertex `v ∈ B` survives to level `i < k` iff `ω (v, j) = true` for all `j < i`. -/
private def sampleLevels (B : Finset V) (k : ℕ) (ω : V × Fin (k - 1) → Bool)
    (i : Fin (k + 1)) : Finset V :=
  if i.val = k then ∅
  else B.filter fun v => ∀ j : Fin (k - 1), j.val < i.val → ω (v, j) = true

private lemma sampleLevels_zero (B : Finset V) (k : ℕ) (hk : 1 ≤ k)
    (ω : V × Fin (k - 1) → Bool) :
    sampleLevels B k ω 0 = B := by
  have hk0 : (0 : ℕ) ≠ k := by omega
  simp [sampleLevels, hk0]

private lemma sampleLevels_last (B : Finset V) (k : ℕ) (ω : V × Fin (k - 1) → Bool) :
    sampleLevels B k ω (Fin.last k) = ∅ := by
  simp [sampleLevels, Fin.last]

private lemma sampleLevels_anti (B : Finset V) (k : ℕ) (ω : V × Fin (k - 1) → Bool)
    (i : Fin k) :
    sampleLevels B k ω i.succ ⊆ sampleLevels B k ω i.castSucc := by
  intro v hv
  dsimp only [sampleLevels] at hv ⊢
  by_cases h1 : i.succ.val = k
  · simp only [h1, ↓reduceIte] at hv
    exact absurd hv (Finset.notMem_empty v)
  · have h0 : i.castSucc.val ≠ k := by
      have hi := i.isLt
      simp only [Fin.val_castSucc]
      omega
    simp only [h1, ↓reduceIte, Finset.mem_filter] at hv
    simp only [h0, ↓reduceIte, Finset.mem_filter]
    exact ⟨hv.1, fun j hj => hv.2 j (by simp only [Fin.val_succ, Fin.val_castSucc] at hj ⊢; omega)⟩

/-- Product Bernoulli(`q`) distribution over coin matrices `V × Fin (k - 1) → Bool`. -/
private noncomputable def hierarchyPMF [Fintype V] (k : ℕ) (q : ℝ≥0) (hq : q ≤ 1) :
    PMF (V × Fin (k - 1) → Bool) :=
  Cslib.Probability.PMF.pi fun _ : V × Fin (k - 1) => coinPMF q hq

private lemma sum_pmf_toReal_eq_one {α : Type*} [Fintype α] (μ : PMF α) :
    ∑ x : α, (μ x).toReal = 1 := by
  have h1 := Cslib.Probability.PMF.toOuterMeasure_apply_toReal μ Set.univ
  have h2 := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ Set.univ
  have h3 : (μ.toOuterMeasure ∅).toReal = 0 := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    simp
  simp only [Set.mem_univ, ↓reduceIte] at h1
  simp only [Set.compl_univ] at h2
  linarith

/-- Key conditional-expectation step: for fixed `S : Finset V` and vertex `u`, if we subsample
`S' ⊆ S` by independent Bernoulli(`q`) coins (`0 < q ≤ 1`), then the expected number of vertices
in `S` strictly closer to `u` than `levelEDist G w S' u` is at most `1 / q`. -/
private lemma expected_closer_than_subsample_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (S : Finset V) (u : V) {q : ℝ≥0} (hq0 : 0 < (q : ℝ)) (hq1 : q ≤ 1) :
    ∑ ω : V → Bool, (pivotSamplePMF q hq1 ω).toReal *
      (((S.filter fun x =>
          graphEDist G w u x < levelEDist G w (S.filter fun y => ω y = true) u).card : ℕ) : ℝ) ≤
      1 / (q : ℝ) := by
  classical
  let R := S.filter fun x => G.Reachable u x
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let leR : V → V → Prop := fun a b =>
    vertexDist G w u a < vertexDist G w u b ∨
    (vertexDist G w u a = vertexDist G w u b ∧ (e a).val ≤ (e b).val)
  let Pre : V → Finset V := fun x => R.filter fun y => leR y x
  have hPre_mem : ∀ x ∈ R, x ∈ Pre x := fun x hx =>
    Finset.mem_filter.mpr ⟨hx, Or.inr ⟨rfl, le_rfl⟩⟩
  have hPre_pos : ∀ x ∈ R, 1 ≤ (Pre x).card := fun x hx =>
    Finset.card_pos.mpr ⟨x, hPre_mem x hx⟩
  have hPre_le : ∀ x ∈ R, (Pre x).card ≤ R.card := fun x _ =>
    Finset.card_le_card (Finset.filter_subset _ _)
  have hPre_inj : Set.InjOn (fun x => (Pre x).card) (R : Set V) := by
    intro a ha b hb hcard
    by_contra hne
    have hlt_or : (leR a b ∧ ¬leR b a) ∨ (leR b a ∧ ¬leR a b) := by
      rcases lt_trichotomy (vertexDist G w u a) (vertexDist G w u b) with hlt | heq | hgt
      · exact Or.inl ⟨Or.inl hlt, fun h => by rcases h with h1 | ⟨h1, _⟩ <;> linarith⟩
      · have he_ne : (e a).val ≠ (e b).val := fun h => hne (e.injective (Fin.ext h))
        rcases lt_or_gt_of_ne he_ne with hlt | hgt
        · exact Or.inl ⟨Or.inr ⟨heq, hlt.le⟩, fun h => by
            rcases h with h1 | ⟨_, h2⟩
            · linarith
            · omega⟩
        · exact Or.inr ⟨Or.inr ⟨heq.symm, hgt.le⟩, fun h => by
            rcases h with h1 | ⟨_, h2⟩
            · linarith
            · omega⟩
      · exact Or.inr ⟨Or.inl hgt, fun h => by rcases h with h1 | ⟨h1, _⟩ <;> linarith⟩
    have htrans : ∀ x y z, leR x y → leR y z → leR x z := by
      intro x y z h1 h2
      rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
      · exact Or.inl (lt_trans h1 h2)
      · exact Or.inl (by linarith)
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨h1a.trans h2a, le_trans h1b h2b⟩
    rcases hlt_or with ⟨hab, hba⟩ | ⟨hba, hab⟩
    · have hssub : Pre a ⊂ Pre b := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun z hz => ?_, fun heq => hba ?_⟩
        · rw [Finset.mem_filter] at hz ⊢
          exact ⟨hz.1, htrans z a b hz.2 hab⟩
        · have hb_in : b ∈ Pre a := heq ▸ hPre_mem b hb
          exact (Finset.mem_filter.mp hb_in).2
      have hlt : (Pre a).card < (Pre b).card := Finset.card_lt_card hssub
      exact hlt.ne hcard
    · have hssub : Pre b ⊂ Pre a := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun z hz => ?_, fun heq => hab ?_⟩
        · rw [Finset.mem_filter] at hz ⊢
          exact ⟨hz.1, htrans z b a hz.2 hba⟩
        · have ha_in : a ∈ Pre b := heq ▸ hPre_mem a ha
          exact (Finset.mem_filter.mp ha_in).2
      have hlt : (Pre b).card < (Pre a).card := Finset.card_lt_card hssub
      exact hlt.ne hcard.symm
  have hsub_ev : ∀ (ω : V → Bool) (x : V),
      x ∈ S.filter (fun x => graphEDist G w u x < levelEDist G w (S.filter fun y => ω y = true) u) →
      x ∈ R ∧ ∀ y ∈ Pre x, ω y = false := by
    intro ω x hx
    rcases Finset.mem_filter.mp hx with ⟨hxS, hx_lt⟩
    have hx_reach : G.Reachable u x := by
      by_contra hnr
      rw [graphEDist_of_not_reachable hnr] at hx_lt
      exact not_top_lt hx_lt
    refine ⟨Finset.mem_filter.mpr ⟨hxS, hx_reach⟩, fun y hy => ?_⟩
    rcases Finset.mem_filter.mp hy with ⟨hyR, hle_yx⟩
    rcases Finset.mem_filter.mp hyR with ⟨hyS, hy_reach⟩
    have hdist_le : graphEDist G w u y ≤ graphEDist G w u x := by
      rw [graphEDist_of_reachable hy_reach, graphEDist_of_reachable hx_reach]
      apply WithTop.coe_le_coe.mpr
      rcases hle_yx with hlt | ⟨heq, _⟩
      · exact hlt.le
      · exact heq.le
    by_contra hne
    have hy_true : ω y = true := by cases h : ω y <;> simp_all
    have hy_in : y ∈ S.filter fun z => ω z = true := Finset.mem_filter.mpr ⟨hyS, hy_true⟩
    have hlev_le : levelEDist G w (S.filter fun z => ω z = true) u ≤ graphEDist G w u y :=
      levelEDist_le_of_mem G w hy_in
    exact not_lt_of_ge (hlev_le.trans hdist_le) hx_lt
  have hcard_le : ∀ ω : V → Bool,
      (((S.filter fun x =>
          graphEDist G w u x < levelEDist G w (S.filter fun y => ω y = true) u).card : ℕ) : ℝ) ≤
      ∑ x ∈ R, if (∀ y ∈ Pre x, ω y = false) then (1 : ℝ) else 0 := by
    intro ω
    have hboole : (∑ x ∈ R, if (∀ y ∈ Pre x, ω y = false) then (1 : ℝ) else 0) =
        ((R.filter fun x => ∀ y ∈ Pre x, ω y = false).card : ℝ) := by
      simp [Finset.sum_boole]
    rw [hboole]
    have hsub : (S.filter fun x =>
          graphEDist G w u x < levelEDist G w (S.filter fun y => ω y = true) u) ⊆
        R.filter fun x => ∀ y ∈ Pre x, ω y = false := by
      intro x hx
      have h := hsub_ev ω x hx
      exact Finset.mem_filter.mpr ⟨h.1, h.2⟩
    exact_mod_cast Finset.card_le_card hsub
  have hexp_x : ∀ x ∈ R,
      ∑ ω : V → Bool,
        (pivotSamplePMF q hq1 ω).toReal * (if (∀ y ∈ Pre x, ω y = false) then (1 : ℝ) else 0) =
      (1 - (q : ℝ)) ^ (Pre x).card := by
    intro x _
    rw [← prob_miss_finset_eq q hq1 (Pre x),
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp
  calc ∑ ω : V → Bool, (pivotSamplePMF q hq1 ω).toReal *
        (((S.filter fun x =>
            graphEDist G w u x < levelEDist G w (S.filter fun y => ω y = true) u).card : ℕ) : ℝ)
      ≤ ∑ ω : V → Bool, (pivotSamplePMF q hq1 ω).toReal *
          ∑ x ∈ R, (if (∀ y ∈ Pre x, ω y = false) then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hcard_le ω)
          ENNReal.toReal_nonneg
    _ = ∑ x ∈ R, ∑ ω : V → Bool, (pivotSamplePMF q hq1 ω).toReal *
          (if (∀ y ∈ Pre x, ω y = false) then (1 : ℝ) else 0) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
    _ = ∑ x ∈ R, (1 - (q : ℝ)) ^ (Pre x).card := Finset.sum_congr rfl hexp_x
    _ = ∑ t ∈ R.image (fun x => (Pre x).card), (1 - (q : ℝ)) ^ t := by
        rw [Finset.sum_image (fun a ha b hb h => hPre_inj ha hb h)]
    _ ≤ ∑ t ∈ (Finset.range R.card).image (· + 1), (1 - (q : ℝ)) ^ t := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun t _ _ =>
          pow_nonneg (sub_nonneg.mpr (by exact_mod_cast hq1)) t)
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨x, hxR, rfl⟩
        refine Finset.mem_image.mpr ⟨(Pre x).card - 1, Finset.mem_range.mpr ?_, ?_⟩
        · have h1 := hPre_pos x hxR
          have h2 := hPre_le x hxR
          omega
        · have h1 := hPre_pos x hxR
          omega
    _ = ∑ t ∈ Finset.range R.card, (1 - (q : ℝ)) ^ (t + 1) := by
        rw [Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
    _ ≤ 1 / (q : ℝ) := sum_one_sub_pow_succ_le_inv hq0 (by exact_mod_cast hq1) R.card

/-- Exact survival probability of a vertex `v ∈ B` into `sampleLevels B k ω (k - 1)` equals
`q ^ (k - 1)`. -/
private lemma sum_prob_mem_top_level [Fintype V] [DecidableEq V] (B : Finset V) {k : ℕ}
    (hk : 1 ≤ k) {q : ℝ≥0} (hq1 : q ≤ 1) {v : V} (hv : v ∈ B) :
    ∑ ω : V × Fin (k - 1) → Bool, (hierarchyPMF k q hq1 ω).toReal *
      (if v ∈ sampleLevels B k ω ⟨k - 1, by omega⟩ then (1 : ℝ) else 0) =
    (q : ℝ) ^ (k - 1) := by
  classical
  let f : V × Fin (k - 1) → Bool → ℝ := fun p b =>
    if p.1 = v then (if b = true then (coinPMF q hq1 b).toReal else 0)
    else (coinPMF q hq1 b).toReal
  have hmem_iff : ∀ ω : V × Fin (k - 1) → Bool,
      v ∈ sampleLevels B k ω ⟨k - 1, by omega⟩ ↔ ∀ j : Fin (k - 1), ω (v, j) = true := by
    intro ω
    have hne : (⟨k - 1, by omega⟩ : Fin (k + 1)).val ≠ k := by simp; omega
    simp only [sampleLevels, hne, ↓reduceIte, Finset.mem_filter, hv, true_and]
    exact ⟨fun h j => h j j.isLt, fun h j _ => h j⟩
  have hterm : ∀ ω : V × Fin (k - 1) → Bool,
      (hierarchyPMF k q hq1 ω).toReal *
        (if v ∈ sampleLevels B k ω ⟨k - 1, by omega⟩ then (1 : ℝ) else 0) =
      ∏ p : V × Fin (k - 1), f p (ω p) := by
    intro ω
    have hpi : (hierarchyPMF k q hq1 ω).toReal =
        ∏ p : V × Fin (k - 1), (coinPMF q hq1 (ω p)).toReal := by
      rw [hierarchyPMF, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
    by_cases hω : ∀ j : Fin (k - 1), ω (v, j) = true
    · have hv_mem : v ∈ sampleLevels B k ω ⟨k - 1, by omega⟩ := (hmem_iff ω).mpr hω
      simp only [hv_mem, ↓reduceIte, mul_one, hpi]
      refine Finset.prod_congr rfl fun p _ => ?_
      by_cases hp : p.1 = v
      · have htrue : ω p = true := by
          rcases p with ⟨x, j⟩
          dsimp only at hp
          subst hp
          exact hω j
        simp [f, hp, htrue]
      · simp [f, hp]
    · have hv_nmem : v ∉ sampleLevels B k ω ⟨k - 1, by omega⟩ :=
        fun h => hω ((hmem_iff ω).mp h)
      simp only [hv_nmem, ↓reduceIte, mul_zero]
      push Not at hω
      obtain ⟨j₀, hj₀⟩ := hω
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ (v, j₀)) ?_
      simp [f, hj₀]
  calc ∑ ω : V × Fin (k - 1) → Bool, (hierarchyPMF k q hq1 ω).toReal *
        (if v ∈ sampleLevels B k ω ⟨k - 1, by omega⟩ then (1 : ℝ) else 0)
      = ∑ ω : V × Fin (k - 1) → Bool, ∏ p : V × Fin (k - 1), f p (ω p) :=
        Finset.sum_congr rfl fun ω _ => hterm ω
    _ = ∏ p : V × Fin (k - 1), ∑ b : Bool, f p b := (Fintype.prod_sum f).symm
    _ = ∏ p : V × Fin (k - 1), if p.1 = v then (q : ℝ) else 1 := by
        refine Finset.prod_congr rfl fun p _ => ?_
        by_cases hp : p.1 = v
        · simp [f, hp, coinPMF_true_toReal]
        · simp [f, hp, coinPMF_true_toReal, coinPMF_false_toReal]
    _ = (q : ℝ) ^ (k - 1) := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        congr 1
        have hcard : (Finset.univ.filter fun p : V × Fin (k - 1) => p.1 = v).card = k - 1 := by
          have heq : (Finset.univ.filter fun p : V × Fin (k - 1) => p.1 = v) =
              Finset.univ.image (fun j : Fin (k - 1) => (v, j)) := by
            ext ⟨x, j⟩
            simp [eq_comm]
          rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
            Finset.card_univ, Fintype.card_fin]
        exact hcard

/-- Expected size of `tzBunchLayer G w (sampleLevels B k ω) u i` for `i.val < k - 1` is at most
`1 / q`. -/
private lemma expected_tzBunchLayer_le_inv [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (B : Finset V) {k : ℕ} {q : ℝ≥0} (hq0 : 0 < (q : ℝ)) (hq1 : q ≤ 1)
    (u : V) (i : Fin k) (hi : i.val < k - 1) :
    ∑ ω : V × Fin (k - 1) → Bool, (hierarchyPMF k q hq1 ω).toReal *
      (((tzBunchLayer G w (sampleLevels B k ω) u i).card : ℕ) : ℝ) ≤ 1 / (q : ℝ) := by
  classical
  let i' : Fin (k - 1) := ⟨i.val, hi⟩
  let Rest := { p : V × Fin (k - 1) // p.2 ≠ i' }
  let splitEquiv : (V × Fin (k - 1) → Bool) ≃ ((Rest → Bool) × (V → Bool)) :=
    { toFun := fun ω => (fun r => ω r.1, fun v => ω (v, i'))
      invFun := fun pair p => if h : p.2 = i' then pair.2 p.1 else pair.1 ⟨p, h⟩
      left_inv := fun ω => by
        funext ⟨v, j⟩
        by_cases hj : j = i'
        · subst hj; simp
        · simp [hj]
      right_inv := fun ⟨ωR, ωV⟩ => by
        ext r
        · simp [r.2]
        · simp }
  let S : (Rest → Bool) → Finset V := fun ωR =>
    B.filter fun v => ∀ (j : Fin (k - 1)) (hj : j.val < i.val),
      ωR ⟨(v, j), fun heq => by have := congrArg Fin.val heq; dsimp [i'] at this; omega⟩ = true
  have hlev_i : ∀ ωR ωV,
      sampleLevels B k (splitEquiv.symm (ωR, ωV)) i.castSucc = S ωR := by
    intro ωR ωV
    have hne : i.castSucc.val ≠ k := by
      have := i.isLt
      simp only [Fin.val_castSucc]
      omega
    ext v
    simp only [sampleLevels, hne, ↓reduceIte, Finset.mem_filter, S, splitEquiv,
      Equiv.coe_fn_symm_mk]
    constructor
    · rintro ⟨hvB, hall⟩
      refine ⟨hvB, fun j hj => ?_⟩
      have hj_ne : j ≠ i' := fun heq => by
        have := congrArg Fin.val heq; dsimp [i'] at this; omega
      simpa [hj_ne] using hall j hj
    · rintro ⟨hvB, hall⟩
      refine ⟨hvB, fun j hj => ?_⟩
      have hj_lt : j.val < i.val := by simpa only [Fin.val_castSucc] using hj
      have hj_ne : j ≠ i' := fun heq => by
        have := congrArg Fin.val heq; dsimp [i'] at this; omega
      simpa [hj_ne] using hall j hj_lt
  have hlev_succ : ∀ ωR ωV,
      sampleLevels B k (splitEquiv.symm (ωR, ωV)) i.succ =
      (S ωR).filter fun y => ωV y = true := by
    intro ωR ωV
    have hne : i.succ.val ≠ k := by
      simp only [Fin.val_succ]
      omega
    ext v
    simp only [sampleLevels, hne, ↓reduceIte, Finset.mem_filter, S, splitEquiv,
      Equiv.coe_fn_symm_mk]
    constructor
    · rintro ⟨hvB, hall⟩
      refine ⟨⟨hvB, fun j hj => ?_⟩, ?_⟩
      · have hj_ne : j ≠ i' := fun heq => by
          have := congrArg Fin.val heq; dsimp [i'] at this; omega
        have hj' : j.val < i.succ.val := by simp only [Fin.val_succ]; omega
        simpa [hj_ne] using hall j hj'
      · have hi_lt : i'.val < i.succ.val := by simp [i']
        simpa using hall i' hi_lt
    · rintro ⟨⟨hvB, hall⟩, hvi⟩
      refine ⟨hvB, fun j hj => ?_⟩
      by_cases hj_eq : j = i'
      · simp [hj_eq, hvi]
      · have hj_lt : j.val < i.val := by
          have hne_val : j.val ≠ i.val := fun h => hj_eq (Fin.ext h)
          simp only [Fin.val_succ] at hj
          omega
        simpa [hj_eq] using hall j hj_lt
  let μR : PMF (Rest → Bool) := Cslib.Probability.PMF.pi fun _ : Rest => coinPMF q hq1
  have hprob_split : ∀ ωR ωV,
      (hierarchyPMF k q hq1 (splitEquiv.symm (ωR, ωV))).toReal =
      (μR ωR).toReal * (pivotSamplePMF q hq1 ωV).toReal := by
    intro ωR ωV
    dsimp only [μR]
    rw [hierarchyPMF, Cslib.Probability.PMF.pi_apply, Cslib.Probability.PMF.pi_apply,
      ENNReal.toReal_prod, ENNReal.toReal_prod, pivotSamplePMF_apply_toReal]
    let eIdx : (V × Fin (k - 1)) ≃ Rest ⊕ V :=
      { toFun := fun p => if h : p.2 = i' then Sum.inr p.1 else Sum.inl ⟨p, h⟩
        invFun := fun s => match s with | Sum.inl r => r.1 | Sum.inr v => (v, i')
        left_inv := fun ⟨v, j⟩ => by by_cases hj : j = i' <;> simp [hj]
        right_inv := fun s => by cases s with | inl r => simp [r.2] | inr v => simp }
    rw [← Equiv.prod_comp eIdx.symm]
    rw [Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun r _ => ?_
      simp [eIdx, splitEquiv, r.2]
    · refine Finset.prod_congr rfl fun v _ => ?_
      simp [eIdx, splitEquiv]
  have hsum_R : ∑ ωR : Rest → Bool, (μR ωR).toReal = 1 := sum_pmf_toReal_eq_one μR
  calc ∑ ω : V × Fin (k - 1) → Bool, (hierarchyPMF k q hq1 ω).toReal *
        (((tzBunchLayer G w (sampleLevels B k ω) u i).card : ℕ) : ℝ)
      = ∑ pair : (Rest → Bool) × (V → Bool),
          (hierarchyPMF k q hq1 (splitEquiv.symm pair)).toReal *
            (((tzBunchLayer G w (sampleLevels B k (splitEquiv.symm pair)) u i).card : ℕ) : ℝ) :=
        (Equiv.sum_comp splitEquiv.symm _).symm
    _ = ∑ ωR : Rest → Bool, (μR ωR).toReal *
          ∑ ωV : V → Bool, (pivotSamplePMF q hq1 ωV).toReal *
            ((((S ωR).filter fun x =>
              graphEDist G w u x <
                levelEDist G w ((S ωR).filter fun y => ωV y = true) u).card : ℕ) : ℝ) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun ωR _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ωV _ => ?_
        rw [hprob_split ωR ωV, mul_assoc]
        congr 2
        dsimp only [tzBunchLayer]
        rw [hlev_i ωR ωV, hlev_succ ωR ωV]
    _ ≤ ∑ ωR : Rest → Bool, (μR ωR).toReal * (1 / (q : ℝ)) := by
        refine Finset.sum_le_sum fun ωR _ =>
          mul_le_mul_of_nonneg_left
            (expected_closer_than_subsample_le G w (S ωR) u hq0 hq1)
            ENNReal.toReal_nonneg
    _ = 1 / (q : ℝ) := by
        rw [← Finset.sum_mul, hsum_R, one_mul]

/-- **Probabilistic-method existence of a Thorup–Zwick hierarchy with small bunches**:
For any finite weighted graph `(G, w)`, any vertex subset `B : Finset V`, and any `k ≥ 1`, there
exists a decreasing hierarchy `B = A₀ ⊇ A₁ ⊇ ⋯ ⊇ A_k = ∅` such that
`∑_{u ∈ B} |tzBunch G w A u| ≤ k * |B| ^ (1 + 1 / k)`. -/
theorem exists_hierarchy_bunch_sum_le [Finite V] [DecidableEq V] (G : SimpleGraph V)
    (w : Sym2 V → ℝ) (B : Finset V) {k : ℕ} (hk : 1 ≤ k) :
    ∃ A : Fin (k + 1) → Finset V,
      A 0 = B ∧ A (Fin.last k) = ∅ ∧ (∀ i : Fin k, A i.succ ⊆ A i.castSucc) ∧
      ((∑ u ∈ B, (tzBunch G w A u).card : ℕ) : ℝ) ≤
        (k : ℝ) * (B.card : ℝ) ^ (1 + 1 / (k : ℝ)) := by
  let : Fintype V := Fintype.ofFinite V
  by_cases hB0 : B.card = 0
  · have hBe : B = ∅ := Finset.card_eq_zero.mp hB0
    subst hBe
    refine ⟨fun _ => ∅, rfl, rfl, fun _ => Finset.Subset.rfl, ?_⟩
    simp only [Finset.sum_empty, Nat.cast_zero, Finset.card_empty]
    positivity
  · have hb_pos : 0 < B.card := Nat.pos_of_ne_zero hB0
    have hb_ge1 : (1 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hb_pos
    have hb_posR : (0 : ℝ) < (B.card : ℝ) := by positivity
    have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    set q_real : ℝ := (B.card : ℝ) ^ (-(1 : ℝ) / (k : ℝ))
    have hq_pos : 0 < q_real := Real.rpow_pos_of_pos hb_posR _
    have hq_le1 : q_real ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb_ge1
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hk_posR.le)
    set q : ℝ≥0 := ⟨q_real, hq_pos.le⟩
    have hq_pos' : 0 < (q : ℝ) := hq_pos
    have hq1 : q ≤ 1 := by exact_mod_cast hq_le1
    have hinv_q : 1 / (q : ℝ) = (B.card : ℝ) ^ (1 / (k : ℝ)) := by
      change 1 / (B.card : ℝ) ^ (-(1 : ℝ) / (k : ℝ)) = _
      rw [neg_div, Real.rpow_neg hb_posR.le, one_div, inv_inv]
    have htop_exp : (B.card : ℝ) * (q : ℝ) ^ (k - 1) = (B.card : ℝ) ^ (1 / (k : ℝ)) := by
      change (B.card : ℝ) * ((B.card : ℝ) ^ (-(1 : ℝ) / (k : ℝ))) ^ (k - 1) = _
      rw [← Real.rpow_natCast, ← Real.rpow_mul hb_posR.le]
      conv_lhs => arg 1; rw [← Real.rpow_one (B.card : ℝ)]
      rw [← Real.rpow_add hb_posR]
      congr 1
      have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hk
      rw [hk1]
      field_simp [hk_posR.ne']
      ring
    have hexp_u : ∀ u ∈ B,
        ∑ ω : V × Fin (k - 1) → Bool, (hierarchyPMF k q hq1 ω).toReal *
          (((tzBunch G w (sampleLevels B k ω) u).card : ℕ) : ℝ) ≤
        (k : ℝ) * (B.card : ℝ) ^ (1 / (k : ℝ)) := by
      intro u _
      have hcard_union : ∀ ω, (((tzBunch G w (sampleLevels B k ω) u).card : ℕ) : ℝ) ≤
          ∑ i : Fin k, (((tzBunchLayer G w (sampleLevels B k ω) u i).card : ℕ) : ℝ) := by
        intro ω
        exact_mod_cast (Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin k)))
          (t := fun i => tzBunchLayer G w (sampleLevels B k ω) u i))
      have hlayer_bound : ∀ i : Fin k,
          ∑ ω : V × Fin (k - 1) → Bool, (hierarchyPMF k q hq1 ω).toReal *
            (((tzBunchLayer G w (sampleLevels B k ω) u i).card : ℕ) : ℝ) ≤
          (B.card : ℝ) ^ (1 / (k : ℝ)) := by
        intro i
        by_cases hi : i.val < k - 1
        · exact (expected_tzBunchLayer_le_inv G w B hq_pos' hq1 u i hi).trans_eq hinv_q
        · have hi_eq : i.val = k - 1 := by omega
          have hsub_top : ∀ ω,
              (((tzBunchLayer G w (sampleLevels B k ω) u i).card : ℕ) : ℝ) ≤
              ∑ v ∈ B, if v ∈ sampleLevels B k ω ⟨k - 1, by omega⟩ then (1 : ℝ) else 0 := by
            intro ω
            have hboole :
                (∑ v ∈ B, if v ∈ sampleLevels B k ω ⟨k - 1, by omega⟩ then (1 : ℝ) else 0) =
                ((B ∩ sampleLevels B k ω ⟨k - 1, by omega⟩).card : ℝ) := by
              rw [Finset.sum_boole, Finset.filter_mem_eq_inter]
            rw [hboole]
            have h1 : tzBunchLayer G w (sampleLevels B k ω) u i ⊆
                B ∩ sampleLevels B k ω ⟨k - 1, by omega⟩ := by
              intro x hx
              have hxA : x ∈ sampleLevels B k ω i.castSucc := (mem_tzBunchLayer_iff.mp hx).1
              have heq_idx : i.castSucc = ⟨k - 1, by omega⟩ := by ext; simp [hi_eq]
              rw [heq_idx] at hxA
              have hne : (⟨k - 1, by omega⟩ : Fin (k + 1)).val ≠ k := by simp; omega
              have hxB : x ∈ B := by
                simp only [sampleLevels, hne, ↓reduceIte, Finset.mem_filter] at hxA
                exact hxA.1
              exact Finset.mem_inter.mpr ⟨hxB, hxA⟩
            exact_mod_cast Finset.card_le_card h1
          calc ∑ ω : V × Fin (k - 1) → Bool, (hierarchyPMF k q hq1 ω).toReal *
                (((tzBunchLayer G w (sampleLevels B k ω) u i).card : ℕ) : ℝ)
              ≤ ∑ ω : V × Fin (k - 1) → Bool, (hierarchyPMF k q hq1 ω).toReal *
                  ∑ v ∈ B, (if v ∈ sampleLevels B k ω ⟨k - 1, by omega⟩ then (1 : ℝ) else 0) :=
                Finset.sum_le_sum fun ω _ =>
                  mul_le_mul_of_nonneg_left (hsub_top ω) ENNReal.toReal_nonneg
            _ = ∑ v ∈ B, ∑ ω : V × Fin (k - 1) → Bool, (hierarchyPMF k q hq1 ω).toReal *
                  (if v ∈ sampleLevels B k ω ⟨k - 1, by omega⟩ then (1 : ℝ) else 0) := by
                simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            _ = ∑ _v ∈ B, (q : ℝ) ^ (k - 1) :=
                Finset.sum_congr rfl fun v hv => sum_prob_mem_top_level B hk hq1 hv
            _ = (B.card : ℝ) * (q : ℝ) ^ (k - 1) := by simp
            _ = (B.card : ℝ) ^ (1 / (k : ℝ)) := htop_exp
      calc ∑ ω : V × Fin (k - 1) → Bool, (hierarchyPMF k q hq1 ω).toReal *
            (((tzBunch G w (sampleLevels B k ω) u).card : ℕ) : ℝ)
          ≤ ∑ ω : V × Fin (k - 1) → Bool, (hierarchyPMF k q hq1 ω).toReal *
              ∑ i : Fin k, (((tzBunchLayer G w (sampleLevels B k ω) u i).card : ℕ) : ℝ) :=
            Finset.sum_le_sum fun ω _ =>
              mul_le_mul_of_nonneg_left (hcard_union ω) ENNReal.toReal_nonneg
        _ = ∑ i : Fin k, ∑ ω : V × Fin (k - 1) → Bool, (hierarchyPMF k q hq1 ω).toReal *
              (((tzBunchLayer G w (sampleLevels B k ω) u i).card : ℕ) : ℝ) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        _ ≤ ∑ _i : Fin k, (B.card : ℝ) ^ (1 / (k : ℝ)) :=
            Finset.sum_le_sum fun i _ => hlayer_bound i
        _ = (k : ℝ) * (B.card : ℝ) ^ (1 / (k : ℝ)) := by simp
    set bound : ℝ := (k : ℝ) * (B.card : ℝ) ^ (1 + 1 / (k : ℝ))
    have hexp_total :
        ∑ ω : V × Fin (k - 1) → Bool, (hierarchyPMF k q hq1 ω).toReal *
          ((∑ u ∈ B, (tzBunch G w (sampleLevels B k ω) u).card : ℕ) : ℝ) ≤ bound := by
      have hpow_add : (B.card : ℝ) * ((k : ℝ) * (B.card : ℝ) ^ (1 / (k : ℝ))) = bound := by
        dsimp only [bound]
        rw [Real.rpow_add hb_posR, Real.rpow_one]
        ring
      calc ∑ ω : V × Fin (k - 1) → Bool, (hierarchyPMF k q hq1 ω).toReal *
            ((∑ u ∈ B, (tzBunch G w (sampleLevels B k ω) u).card : ℕ) : ℝ)
          = ∑ u ∈ B, ∑ ω : V × Fin (k - 1) → Bool, (hierarchyPMF k q hq1 ω).toReal *
              (((tzBunch G w (sampleLevels B k ω) u).card : ℕ) : ℝ) := by
            simp_rw [Nat.cast_sum, Finset.mul_sum]
            rw [Finset.sum_comm]
        _ ≤ ∑ _u ∈ B, (k : ℝ) * (B.card : ℝ) ^ (1 / (k : ℝ)) :=
            Finset.sum_le_sum hexp_u
        _ = (B.card : ℝ) * ((k : ℝ) * (B.card : ℝ) ^ (1 / (k : ℝ))) := by simp
        _ = bound := hpow_add
    have hsum_prob : ∑ ω : V × Fin (k - 1) → Bool, (hierarchyPMF k q hq1 ω).toReal = 1 :=
      sum_pmf_toReal_eq_one (hierarchyPMF k q hq1)
    have hex_ω : ∃ ω : V × Fin (k - 1) → Bool,
        ((∑ u ∈ B, (tzBunch G w (sampleLevels B k ω) u).card : ℕ) : ℝ) ≤ bound := by
      by_contra hnone
      push Not at hnone
      have hpos_ex : ∃ ω : V × Fin (k - 1) → Bool, 0 < (hierarchyPMF k q hq1 ω).toReal := by
        by_contra hall0
        push Not at hall0
        have hzero : ∑ ω : V × Fin (k - 1) → Bool, (hierarchyPMF k q hq1 ω).toReal = 0 :=
          Finset.sum_eq_zero fun ω _ => le_antisymm (hall0 ω) ENNReal.toReal_nonneg
        linarith
      obtain ⟨ω₁, hω₁⟩ := hpos_ex
      have hlt : bound < ∑ ω : V × Fin (k - 1) → Bool, (hierarchyPMF k q hq1 ω).toReal *
          ((∑ u ∈ B, (tzBunch G w (sampleLevels B k ω) u).card : ℕ) : ℝ) := by
        calc bound = ∑ ω : V × Fin (k - 1) → Bool, (hierarchyPMF k q hq1 ω).toReal * bound := by
              rw [← Finset.sum_mul, hsum_prob, one_mul]
          _ < ∑ ω : V × Fin (k - 1) → Bool, (hierarchyPMF k q hq1 ω).toReal *
                ((∑ u ∈ B, (tzBunch G w (sampleLevels B k ω) u).card : ℕ) : ℝ) := by
              refine Finset.sum_lt_sum (fun ω _ =>
                mul_le_mul_of_nonneg_left (hnone ω).le ENNReal.toReal_nonneg)
                ⟨ω₁, Finset.mem_univ ω₁, mul_lt_mul_of_pos_left (hnone ω₁) hω₁⟩
      linarith
    obtain ⟨ω₀, hω₀⟩ := hex_ω
    exact ⟨sampleLevels B k ω₀, sampleLevels_zero B k hk ω₀, sampleLevels_last B k ω₀,
      sampleLevels_anti B k ω₀, hω₀⟩

/-- **Theorem 7 (`thm:lean_ThorupZwick`, `main.tex:709-716`, proved unconditionally under standard
Lean axioms)**:
For every finite undirected weighted graph `(G, w)` with `BoundedPosWeights G w W`, every
positive integer `k ≥ 1`, and every vertex subset `B ⊆ V`, there exists a `(B × B)`-subset
distance oracle `O : SubsetThorupZwickOracle G w B k` such that:
1. `HasSubsetMultStretch G w B (2k - 1) O.query` (exact multiplicative stretch `2k - 1` on
   `B × B`, returning `⊤` on disconnected pairs);
2. Space `(O.wordSpace : ℝ) ≤ (4 * k + 1) * (B.card : ℝ) ^ (1 + 1 / (k : ℝ))` (hence
   `O_k(|B|^{1 + 1/k})` machine words);
3. Query steps `O.querySteps u v ≤ k` (`O_k(1)` query time). -/
theorem theorem_lean_thorupZwick [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {w : Sym2 V → ℝ} {W : ℝ}
    (hw : BoundedPosWeights G w W) {k : ℕ} (hk : 1 ≤ k) (B : Finset V) :
    ∃ O : SubsetThorupZwickOracle G w B k,
      HasSubsetMultStretch G w B ((2 * k - 1 : ℕ) : ℝ) O.query ∧
      (O.wordSpace : ℝ) ≤ (4 * (k : ℝ) + 1) * (B.card : ℝ) ^ (1 + 1 / (k : ℝ)) ∧
      (∀ u v : V, O.querySteps u v ≤ k) := by
  obtain ⟨A, h0, hlast, hanti, hsum⟩ := exists_hierarchy_bunch_sum_le G w B hk
  obtain ⟨O, _, hO_bunch⟩ := exists_subsetThorupZwickOracle_of_levels (G := G) (w := w)
    A h0 hlast hanti
  refine ⟨O, O.hasSubsetMultStretch hw hk, ?_, fun u v => O.querySteps_le u v⟩
  have hsum_O : ((∑ u ∈ B, (O.bunch u).card : ℕ) : ℝ) ≤
      (k : ℝ) * (B.card : ℝ) ^ (1 + 1 / (k : ℝ)) := by
    have heq : ∑ u ∈ B, (O.bunch u).card = ∑ u ∈ B, (tzBunch G w A u).card :=
      Finset.sum_congr rfl fun u hu => by rw [hO_bunch u hu]
    rw [heq]; exact hsum
  have hws : (O.wordSpace : ℝ) =
      (2 * (k : ℝ) + 1) * (B.card : ℝ) + 2 * ((∑ u ∈ B, (O.bunch u).card : ℕ) : ℝ) := by
    dsimp only [SubsetThorupZwickOracle.wordSpace]
    push_cast
    ring
  rw [hws]
  by_cases hB0 : B.card = 0
  · have hBe : B = ∅ := Finset.card_eq_zero.mp hB0
    subst hBe
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, Finset.sum_empty, add_zero]
    positivity
  · have hb_ge1 : (1 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hB0
    have hB_le_pow : (B.card : ℝ) ≤ (B.card : ℝ) ^ (1 + 1 / (k : ℝ)) := by
      conv_lhs => rw [← Real.rpow_one (B.card : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hb_ge1 (by
        have : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
        linarith)
    have hk_nn : (0 : ℝ) ≤ 2 * (k : ℝ) + 1 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hB_le_pow hk_nn
    linarith

end ProbabilisticHierarchyExistence

end Papers.arxiv_2307_11677
