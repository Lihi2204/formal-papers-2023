module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Fraigniaud, Maël Luce, Ioan Todinca,
   "On the Power of Threshold-Based Algorithms for Detecting Cycles in the CONGEST Model",
   arXiv:2304.02360, https://arxiv.org/abs/2304.02360. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02360.Defs
public import Papers.arxiv_2304_02360.PathBounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bad-Neighbor Bounds for `{C_{12}, C_{14}}`-Freeness (Section 4 & Appendices C–D)

This module formalizes the complete combinatorial analysis of Section 4 and Appendices C–D of
Fraigniaud, Luce, and Todinca (`arXiv:2304.02360`) bounding the sets `B(i)` (`i = 1, ..., 6`) of
bad neighbors of `u_0` on a well-colored `14`-cycle `C* = (u_0, ..., u_{13})`:
* **Lemma 5** (`lem_i1`): `f(1) ≥ 60 → |B(1)| ≤ (1 / 4) deg(u_0)` (and the colored-neighbor
  refinement `4 * |B(1)| ≤ |N_0(u_1) \ {u_0}|`).
* **Claim 1** (`i2_color1`), **Claim 2** (`i2_color0`), and **Lemma 7** (`lem_i2`):
  `f(2) ≥ 10 → |B(2)| ≤ (1 / 9) deg(u_0) + 2` (and `9 * (|B(2)| - 2) ≤ |N_1(u_2)|`).
* **Claim 3** (`i3_color2`), **Claim 4** (`i3_color1`), **Claim 5** (`i3_color0`), and the
  **sharp repaired Lemma 8** (`lem_i3`): when `|B(3)| ≥ 3` (or `deg(u_0) ≥ 16`),
  `|B(3)| ≤ (1 / 8) deg(u_0)` (and `8 * |B(3)| ≤ |N_2(u_3)|`); unconditionally,
  `|B(3)| ≤ max 2 ((1 / 8) deg(u_0))` and `|B(3)| ≤ (1 / 8) deg(u_0) + 1 / 2`.
  (The literal bound `|B(3)| ≤ (1 / 8) deg(u_0)` can fail when `|B(3)| = 2` and `deg(u_0) < 16`;
  see `LemmaI3Counterexample.lean` for a compiling counterexample at `deg(u_0) = 12`.)
* **Claims 6–8** (`lem_i4`, `lem_i5`, `lem_i6`) and **Lemma 9** (`lem_i456`):
  `|B(4)| ≤ 1`, `B(5) = ∅`, and `B(6) = ∅`.
* **Proposition 1** (`prop_res_1214`): unconditionally (for all degrees `deg(u_0)`),
  `|⋃_{i=1}^6 B(i)| ≤ (35 / 72) deg(u_0) + 3`, together with the two-sided bound
  `≤ (35 / 36) deg(u_0) + 6` and the colored-neighbor refinement used in `C12C14Algo.lean`.

## Main results

* `Papers.arxiv_2304_02360.lemma_i1` (Lemma 5)
* `Papers.arxiv_2304_02360.claim_i2_color1`, `claim_i2_color0`, `lemma_i2` (Claims 1–2, Lemma 7)
* `Papers.arxiv_2304_02360.claim_i3_color2`, `claim_i3_color1`, `claim_i3_color0`,
  `lemma_i3_of_deg_ge_sixteen`, `lemma_i3_repaired` (Claims 3–5, repaired Lemma 8)
* `Papers.arxiv_2304_02360.claim_lem_i4`, `claim_lem_i5`, `claim_lem_i6`, `lemma_i456`
  (Claims 6–8, Lemma 9)
* `Papers.arxiv_2304_02360.prop_res_1214` (Proposition 1)
-/

public section

namespace Papers.arxiv_2304_02360

open SimpleGraph Finset

section BadSetDefs

variable {V : Type*} [Fintype V]

/-- The set `B(i)` of bad neighbors of `u_0` at layer `i` (`1 ≤ i ≤ 6`) for a `14`-cycle `u`,
coloring `col : V → Option (Fin 14)`, and path-count threshold function `f : ℕ → ℕ` (Section 4
of `arXiv:2304.02360`). -/
noncomputable def badSet14 (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : V → Option (Fin 14)) (u : SimpleGraph.Copy (SimpleGraph.cycleGraph 14) G)
    (f : ℕ → ℕ) (i : ℕ) (hi : i < 14) : Finset V := by
  classical
  exact (G.neighborFinset (u ⟨0, by omega⟩)).filter fun s ↦
    col s = none ∧ ¬ InCycle G 12 s ∧ ¬ InCycle G 14 s ∧
      f i < maxDisjointPaths G (leftLayer 7 col) i s (u ⟨i, hi⟩)

/-- Neighbors of `v` colored `some j` under `col : V → Option (Fin m)`. -/
def coloredNeighbors {m : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : V → Option (Fin m)) (j : Fin m) (v : V) : Finset V :=
  (G.neighborFinset v).filter fun w ↦ col w = some j

lemma mem_coloredNeighbors_iff {m : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {col : V → Option (Fin m)} {j : Fin m} {v w : V} :
    w ∈ coloredNeighbors G col j v ↔ G.Adj v w ∧ col w = some j := by
  simp [coloredNeighbors]

lemma mem_badSet14_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {col : V → Option (Fin 14)} {u : SimpleGraph.Copy (SimpleGraph.cycleGraph 14) G}
    {f : ℕ → ℕ} {i : ℕ} {hi : i < 14} {s : V} :
    s ∈ badSet14 G col u f i hi ↔
      G.Adj (u ⟨0, by omega⟩) s ∧ col s = none ∧ ¬ InCycle G 12 s ∧ ¬ InCycle G 14 s ∧
        f i < maxDisjointPaths G (leftLayer 7 col) i s (u ⟨i, hi⟩) := by
  classical
  simp [badSet14]

lemma card_coloredNeighbors_le_degree {m : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : V → Option (Fin m)) (j : Fin m) (v : V) :
    (coloredNeighbors G col j v).card ≤ G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_filter_le _ _

/-- Threshold multiplier function `f` from Proposition 1 (`prop_res_1214`):
`f(1) = 60, f(2) = f(3) = 10, f(4) = f(5) = 5, f(6) = 6`. -/
def f1214 : ℕ → ℕ
  | 1 => 60
  | 2 => 10
  | 3 => 10
  | 4 => 5
  | 5 => 5
  | 6 => 6
  | _ => 1

lemma f1214_values :
    f1214 1 = 60 ∧ f1214 2 = 10 ∧ f1214 3 = 10 ∧ f1214 4 = 5 ∧ f1214 5 = 5 ∧ f1214 6 = 6 := by
  decide

/-- Inductive thresholds `T_7(0) = 1`, `T_7(i) = f1214 i * T_7(i - 1)` from Section 4:
`T_7(1)=60, T_7(2)=600, T_7(3)=6000, T_7(4)=30000, T_7(5)=150000, T_7(6)=900000`. -/
def T1214 : ℕ → ℕ
  | 0 => 1
  | i + 1 => f1214 (i + 1) * T1214 i

lemma T1214_zero : T1214 0 = 1 := by rfl

lemma T1214_succ (i : ℕ) : T1214 (i + 1) = f1214 (i + 1) * T1214 i := by rfl

lemma T1214_values :
    T1214 0 = 1 ∧ T1214 1 = 60 ∧ T1214 2 = 600 ∧ T1214 3 = 6000 ∧
    T1214 4 = 30000 ∧ T1214 5 = 150000 ∧ T1214 6 = 900000 := by
  decide

end BadSetDefs

/-! ### Private cycle and finset helpers -/

section ExplicitCycles

variable {V : Type*}

private lemma inCycle_twelve_of_verts {G : SimpleGraph V}
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : V)
    (hnodup : [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11].Nodup)
    (e0 : G.Adj v0 v1) (e1 : G.Adj v1 v2) (e2 : G.Adj v2 v3) (e3 : G.Adj v3 v4)
    (e4 : G.Adj v4 v5) (e5 : G.Adj v5 v6) (e6 : G.Adj v6 v7) (e7 : G.Adj v7 v8)
    (e8 : G.Adj v8 v9) (e9 : G.Adj v9 v10) (e10 : G.Adj v10 v11) (e11 : G.Adj v11 v0) :
    InCycle G 12 v1 := by
  refine inCycle_of_list [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]
    (by simp) rfl hnodup (fun i ↦ ?_) (by simp)
  fin_cases i <;> simpa

private lemma inCycle_fourteen_of_verts {G : SimpleGraph V}
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : V)
    (hnodup : [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13].Nodup)
    (e0 : G.Adj v0 v1) (e1 : G.Adj v1 v2) (e2 : G.Adj v2 v3) (e3 : G.Adj v3 v4)
    (e4 : G.Adj v4 v5) (e5 : G.Adj v5 v6) (e6 : G.Adj v6 v7) (e7 : G.Adj v7 v8)
    (e8 : G.Adj v8 v9) (e9 : G.Adj v9 v10) (e10 : G.Adj v10 v11) (e11 : G.Adj v11 v12)
    (e12 : G.Adj v12 v13) (e13 : G.Adj v13 v0) :
    InCycle G 14 v1 := by
  refine inCycle_of_list [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
    (by simp) rfl hnodup (fun i ↦ ?_) (by simp)
  fin_cases i <;> simpa

private lemma col_eq_of_leftLayer_eq {col : V → Option (Fin 14)} {v : V} {j : ℕ} (hj : j ≤ 7)
    (h : leftLayer 7 col v = some j) : col v = some ⟨j, by omega⟩ := by
  obtain ⟨j', hj', hval⟩ := (leftLayer_eq_some_iff hj).mp h
  have : j' = ⟨j, by omega⟩ := Fin.ext hval
  rwa [this] at hj'

private lemma card_four_le [DecidableEq V] (a b c d : V) :
    ({a, b, c, d} : Finset V).card ≤ 4 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_three 1)

private lemma vert_ne_of_disjoint [DecidableEq V] {G : SimpleGraph V} {layer : V → Option ℕ}
    {i : ℕ} {s t v : V} {F : Finset V} {p : WellColoredPath G layer i s t}
    (hp : Disjoint p.internalFinset F) (hv : v ∈ F) (r : Fin i) : p.vert r ≠ v := fun h ↦
  Finset.disjoint_left.mp hp ((WellColoredPath.mem_internalFinset_iff p _).mpr ⟨r, rfl⟩) (h ▸ hv)

private lemma exists_third_of_card_ge_three {S : Finset V} {s₁ s₂ : V}
    (hcard : 3 ≤ S.card) : ∃ s₃ ∈ S, s₃ ≠ s₁ ∧ s₃ ≠ s₂ := by
  classical
  have hne : (S \ {s₁, s₂}).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : S ⊆ {s₁, s₂} := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hc : S.card ≤ ({s₁, s₂} : Finset V).card := Finset.card_le_card hsub
    have h2 : ({s₁, s₂} : Finset V).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨s₃, hs₃⟩ := hne
  obtain ⟨hs₃S, hs₃not⟩ := Finset.mem_sdiff.mp hs₃
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs₃not
  exact ⟨s₃, hs₃S, hs₃not.1, hs₃not.2⟩

end ExplicitCycles

/-! ### Section 4.1: Case `i = 1` (Lemma 5, `lem_i1`) -/

section CaseOne

variable {V : Type*} [Fintype V]

/-- Colored-neighbor refinement of Lemma 5 (`lem_i1`): if `f(1) ≥ 60`, then
`4 * |B(1)| ≤ |(N_0(u_1)).erase u_0|` and any nonempty `B(1)` implies `60 ≤ |N_0(u_1) \ {u_0}|`. -/
theorem card_badSet14_one_colored [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {col : V → Option (Fin 14)} {u : SimpleGraph.Copy (SimpleGraph.cycleGraph 14) G}
    (hcol : ∀ j : Fin 14, col (u j) = some j)
    {f : ℕ → ℕ} (hf1 : 60 ≤ f 1) :
    4 * (badSet14 G col u f 1 (by omega)).card ≤
      ((coloredNeighbors G col ⟨0, by omega⟩ (u ⟨1, by omega⟩)).erase (u ⟨0, by omega⟩)).card ∧
    ((badSet14 G col u f 1 (by omega)).Nonempty →
      60 ≤ ((coloredNeighbors G col ⟨0, by omega⟩
        (u ⟨1, by omega⟩)).erase (u ⟨0, by omega⟩)).card) := by
  let A := badSet14 G col u f 1 (by omega)
  let W0 := (coloredNeighbors G col ⟨0, by omega⟩ (u ⟨1, by omega⟩)).erase (u ⟨0, by omega⟩)
  have hAW0 : Disjoint A W0 := by
    rw [Finset.disjoint_left]
    intro x hxA hxW0
    have h1 := (mem_badSet14_iff.mp hxA).2.1
    have h2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxW0)).2
    rw [h1] at h2; cases h2
  have hu0A : u ⟨0, by omega⟩ ∉ A := by
    intro h; have h1 := (mem_badSet14_iff.mp h).2.1; rw [hcol ⟨0, by omega⟩] at h1; cases h1
  have hu0W0 : u ⟨0, by omega⟩ ∉ W0 := Finset.notMem_erase _ _
  have hdeg_s : ∀ s ∈ A, f 1 ≤ (W0.filter (G.Adj s)).card := by
    intro s hs
    have hlt : f 1 < maxDisjointPaths G (leftLayer 7 col) 1 s (u ⟨1, by omega⟩) :=
      (mem_badSet14_iff.mp hs).2.2.2.2
    obtain ⟨P, hP⟩ := (hasDisjointWellColoredPaths_iff G (leftLayer 7 col) 1 s
      (u ⟨1, by omega⟩) (f 1 + 1)).mp ((lt_maxDisjointPaths_iff (by omega)).mp hlt)
    let img : Finset V := Finset.univ.image fun a : Fin (f 1 + 1) ↦ (P a).vert ⟨0, by omega⟩
    have hinj : Function.Injective (fun a : Fin (f 1 + 1) ↦ (P a).vert ⟨0, by omega⟩) := by
      intro a b hab
      by_contra hne
      exact (WellColoredPath.internallyDisjoint_iff (P a) (P b)).mp (hP a b hne) ⟨0, by omega⟩ hab
    have himg_card : img.card = f 1 + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hsub : img.erase (u ⟨0, by omega⟩) ⊆ W0.filter (G.Adj s) := by
      intro x hx
      obtain ⟨hxne, hximg⟩ := Finset.mem_erase.mp hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hximg
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxne, Finset.mem_filter.mpr
        ⟨(G.mem_neighborFinset _ _).mpr ((P a).adj_end (by omega)).symm, ?_⟩⟩,
        (P a).adj_start (by omega)⟩
      exact col_eq_of_leftLayer_eq (by omega) ((P a).color_vert ⟨0, by omega⟩)
    have her : f 1 ≤ (img.erase (u ⟨0, by omega⟩)).card := by
      have := Finset.pred_card_le_card_erase (s := img) (a := u ⟨0, by omega⟩); omega
    exact her.trans (Finset.card_le_card hsub)
  have hedge_lo : 60 * A.card ≤ ∑ s ∈ A, (W0.filter (G.Adj s)).card := by
    calc 60 * A.card = ∑ _s ∈ A, 60 := by simp [mul_comm]
      _ ≤ ∑ s ∈ A, (W0.filter (G.Adj s)).card :=
          Finset.sum_le_sum fun s hs ↦ hf1.trans (hdeg_s s hs)
  have hedge_hi : ∑ s ∈ A, (W0.filter (G.Adj s)).card ≤ 9 * (A.card + W0.card) :=
    bipartite_edges_le_of_no_apex_cycle hAW0 hu0A hu0W0
      (fun s hs ↦ (mem_badSet14_iff.mp hs).1) (m := 5) (by omega)
      (fun s hs ↦ (mem_badSet14_iff.mp hs).2.2.1)
  constructor
  · change 4 * A.card ≤ W0.card; omega
  · rintro ⟨s, hs⟩
    change 60 ≤ W0.card
    have h1 := hf1.trans (hdeg_s s hs)
    have h2 : (W0.filter (G.Adj s)).card ≤ W0.card := Finset.card_filter_le _ _
    omega

/-- **Lemma 5** (`lem_i1`, Section 4.1 of `arXiv:2304.02360`):
If `f(1) ≥ 60`, then `|B(1)| ≤ (1 / 4) deg(u_0)`. -/
theorem lemma_i1 {G : SimpleGraph V} [DecidableRel G.Adj]
    {col : V → Option (Fin 14)} {u : SimpleGraph.Copy (SimpleGraph.cycleGraph 14) G}
    (hcol : ∀ j : Fin 14, col (u j) = some j)
    (hdeg1 : G.degree (u ⟨1, by omega⟩) ≤ G.degree (u ⟨0, by omega⟩))
    {f : ℕ → ℕ} (hf1 : 60 ≤ f 1) :
    ((badSet14 G col u f 1 (by omega)).card : ℝ) ≤
      (1 / 4 : ℝ) * (G.degree (u ⟨0, by omega⟩) : ℝ) := by
  classical
  have h1 := (card_badSet14_one_colored hcol hf1).1
  have h2 : ((coloredNeighbors G col ⟨0, by omega⟩
      (u ⟨1, by omega⟩)).erase (u ⟨0, by omega⟩)).card ≤ G.degree (u ⟨1, by omega⟩) :=
    (Finset.card_erase_le).trans (card_coloredNeighbors_le_degree G col _ _)
  have hnat : 4 * (badSet14 G col u f 1 (by omega)).card ≤ G.degree (u ⟨0, by omega⟩) :=
    h1.trans (h2.trans hdeg1)
  have hreal : (4 : ℝ) * ((badSet14 G col u f 1 (by omega)).card : ℝ) ≤
      (G.degree (u ⟨0, by omega⟩) : ℝ) := by exact_mod_cast hnat
  linarith

end CaseOne

/-! ### Section 4.2: Case `i = 2` (Claims 1–2 and Lemma 7, `lem_i2`) -/

section CaseTwo

variable {V : Type*} [Fintype V]

/-- **Claim 1** (`i2_color1`, Section 4.2 of `arXiv:2304.02360`):
If `f(2) ≥ 6`, `|B(2)| ≥ 3`, and two distinct nodes `s₁, s₂ ∈ B(2)` have well-colored paths
to `u_2` merging at color `1`, then one of those paths goes through `u_0`. -/
theorem claim_i2_color1 {G : SimpleGraph V} [DecidableRel G.Adj]
    {col : V → Option (Fin 14)} {u : SimpleGraph.Copy (SimpleGraph.cycleGraph 14) G}
    (hcol : ∀ j : Fin 14, col (u j) = some j)
    {f : ℕ → ℕ} (hf2 : 6 ≤ f 2)
    (hcard : 3 ≤ (badSet14 G col u f 2 (by omega)).card)
    {s₁ s₂ : V} (hs₁ : s₁ ∈ badSet14 G col u f 2 (by omega))
    (hs₂ : s₂ ∈ badSet14 G col u f 2 (by omega)) (hs12 : s₁ ≠ s₂)
    (p₁ : WellColoredPath G (leftLayer 7 col) 2 s₁ (u ⟨2, by omega⟩))
    (p₂ : WellColoredPath G (leftLayer 7 col) 2 s₂ (u ⟨2, by omega⟩))
    (hmerge : p₁.MergesAt p₂ ⟨1, by omega⟩) :
    p₁.vert ⟨0, by omega⟩ = u ⟨0, by omega⟩ ∨ p₂.vert ⟨0, by omega⟩ = u ⟨0, by omega⟩ := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨hp1_ne_u0, hp2_ne_u0⟩ := hnot
  obtain ⟨hdisj_lt, hx1_eq⟩ := (WellColoredPath.mergesAt_iff p₁ p₂ ⟨1, by omega⟩).mp hmerge
  have hw01_ne_z0 : p₁.vert ⟨0, by omega⟩ ≠ p₂.vert ⟨0, by omega⟩ :=
    hdisj_lt ⟨0, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
  let u0 := u ⟨0, by omega⟩; let u2 := u ⟨2, by omega⟩
  let w01 := p₁.vert ⟨0, by omega⟩; let x1 := p₁.vert ⟨1, by omega⟩
  let z0 := p₂.vert ⟨0, by omega⟩
  let F2 : Finset V := {u0, z0, w01, x1}
  have hF2_card : F2.card ≤ 4 := card_four_le u0 z0 w01 x1
  have hF2 : F2.card < maxDisjointPaths G (leftLayer 7 col) 2 s₂ u2 := by
    have hgt : f 2 < maxDisjointPaths G (leftLayer 7 col) 2 s₂ u2 :=
      (mem_badSet14_iff.mp hs₂).2.2.2.2
    omega
  obtain ⟨q2, hq2⟩ := exists_wellColoredPath_disjoint_of_lt_maxDisjointPaths (by omega) hF2
  obtain ⟨s₃, hs₃, hs31, hs32⟩ := exists_third_of_card_ge_three (s₁ := s₁) (s₂ := s₂) hcard
  let w02 := q2.vert ⟨0, by omega⟩; let w12 := q2.vert ⟨1, by omega⟩
  let F3 : Finset V := F2 ∪ {w02, w12}
  have hF3 : F3.card < maxDisjointPaths G (leftLayer 7 col) 2 s₃ u2 := by
    have hc : F3.card ≤ 6 :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add hF2_card Finset.card_le_two)
    have hgt : f 2 < maxDisjointPaths G (leftLayer 7 col) 2 s₃ u2 :=
      (mem_badSet14_iff.mp hs₃).2.2.2.2
    omega
  obtain ⟨q3, hq3⟩ := exists_wellColoredPath_disjoint_of_lt_maxDisjointPaths (by omega) hF3
  let w03 := q3.vert ⟨0, by omega⟩; let w13 := q3.vert ⟨1, by omega⟩
  have hc_u0 : col u0 = some ⟨0, by omega⟩ := hcol ⟨0, by omega⟩
  have hc_u2 : col u2 = some ⟨2, by omega⟩ := hcol ⟨2, by omega⟩
  have hc_s1 : col s₁ = none := (mem_badSet14_iff.mp hs₁).2.1
  have hc_s2 : col s₂ = none := (mem_badSet14_iff.mp hs₂).2.1
  have hc_s3 : col s₃ = none := (mem_badSet14_iff.mp hs₃).2.1
  have hc_w01 : col w01 = some ⟨0, by omega⟩ :=
    col_eq_of_leftLayer_eq (by omega) (p₁.color_vert ⟨0, by omega⟩)
  have hc_x1 : col x1 = some ⟨1, by omega⟩ :=
    col_eq_of_leftLayer_eq (by omega) (p₁.color_vert ⟨1, by omega⟩)
  have hc_z0 : col z0 = some ⟨0, by omega⟩ :=
    col_eq_of_leftLayer_eq (by omega) (p₂.color_vert ⟨0, by omega⟩)
  have hc_w02 : col w02 = some ⟨0, by omega⟩ :=
    col_eq_of_leftLayer_eq (by omega) (q2.color_vert ⟨0, by omega⟩)
  have hc_w12 : col w12 = some ⟨1, by omega⟩ :=
    col_eq_of_leftLayer_eq (by omega) (q2.color_vert ⟨1, by omega⟩)
  have hc_w03 : col w03 = some ⟨0, by omega⟩ :=
    col_eq_of_leftLayer_eq (by omega) (q3.color_vert ⟨0, by omega⟩)
  have hc_w13 : col w13 = some ⟨1, by omega⟩ :=
    col_eq_of_leftLayer_eq (by omega) (q3.color_vert ⟨1, by omega⟩)
  have hnodup : [u0, s₁, w01, x1, z0, s₂, w02, w12, u2, w13, w03, s₃].Nodup := by
    have hw02_u0 : w02 ≠ u0 := vert_ne_of_disjoint hq2 (by simp [F2]) ⟨0, by omega⟩
    have hw02_z0 : w02 ≠ z0 := vert_ne_of_disjoint hq2 (by simp [F2]) ⟨0, by omega⟩
    have hw02_w01 : w02 ≠ w01 := vert_ne_of_disjoint hq2 (by simp [F2]) ⟨0, by omega⟩
    have hw12_x1 : w12 ≠ x1 := vert_ne_of_disjoint hq2 (by simp [F2]) ⟨1, by omega⟩
    have hw03_u0 : w03 ≠ u0 := vert_ne_of_disjoint hq3 (by simp [F3, F2]) ⟨0, by omega⟩
    have hw03_z0 : w03 ≠ z0 := vert_ne_of_disjoint hq3 (by simp [F3, F2]) ⟨0, by omega⟩
    have hw03_w01 : w03 ≠ w01 := vert_ne_of_disjoint hq3 (by simp [F3, F2]) ⟨0, by omega⟩
    have hw03_w02 : w03 ≠ w02 := vert_ne_of_disjoint hq3 (by simp [F3]) ⟨0, by omega⟩
    have hw13_x1 : w13 ≠ x1 := vert_ne_of_disjoint hq3 (by simp [F3, F2]) ⟨1, by omega⟩
    have hw13_w12 : w13 ≠ w12 := vert_ne_of_disjoint hq3 (by simp [F3]) ⟨1, by omega⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    repeat' constructor
    all_goals
      intro h
      first
      | exact absurd h (by assumption)
      | exact absurd h.symm (by assumption)
      | (have := congrArg col h
         simp [hc_u0, hc_u2, hc_s1, hc_s2, hc_s3, hc_w01, hc_x1, hc_z0,
           hc_w02, hc_w12, hc_w03, hc_w13] at this)
  have hcyc : InCycle G 12 s₁ := inCycle_twelve_of_verts
    u0 s₁ w01 x1 z0 s₂ w02 w12 u2 w13 w03 s₃ hnodup
    (mem_badSet14_iff.mp hs₁).1 (p₁.adj_start (by omega)) (p₁.adj_step 0 (by omega))
    (by dsimp only [x1]; rw [hx1_eq]; exact (p₂.adj_step 0 (by omega)).symm)
    ((p₂.adj_start (by omega)).symm) (q2.adj_start (by omega)) (q2.adj_step 0 (by omega))
    (q2.adj_end (by omega)) ((q3.adj_end (by omega)).symm) ((q3.adj_step 0 (by omega)).symm)
    ((q3.adj_start (by omega)).symm) ((mem_badSet14_iff.mp hs₃).1).symm
  exact (mem_badSet14_iff.mp hs₁).2.2.1 hcyc

/-- **Claim 2** (`i2_color0`, Section 4.2 of `arXiv:2304.02360`):
Let `s₁, s₂ ∈ B(2)` be distinct and let `x₀ ≠ u₀` be a color-0 neighbor of both `s₁` and `s₂`
(e.g., `s₁` has a well-colored path through `x₀` and `s₂ ∈ N(x₀)`). If `f(2) ≥ 8` (in fact
`f(2) ≥ 5`), then no two distinct `s₃, s₄ ∈ B(2) \ {s₁, s₂}` have well-colored paths merging at a
color-0 node `y₀ ∉ {u₀, x₀}`. -/
theorem claim_i2_color0 {G : SimpleGraph V} [DecidableRel G.Adj]
    {col : V → Option (Fin 14)} {u : SimpleGraph.Copy (SimpleGraph.cycleGraph 14) G}
    (hcol : ∀ j : Fin 14, col (u j) = some j)
    {f : ℕ → ℕ} (hf2 : 8 ≤ f 2)
    {s₁ s₂ x0 : V} (hs₁ : s₁ ∈ badSet14 G col u f 2 (by omega))
    (hs₂ : s₂ ∈ badSet14 G col u f 2 (by omega)) (hs12 : s₁ ≠ s₂)
    (hx0_col : col x0 = some ⟨0, by omega⟩) (hx0_ne : x0 ≠ u ⟨0, by omega⟩)
    (hx0_adj1 : G.Adj s₁ x0) (hx0_adj2 : G.Adj s₂ x0)
    {s₃ s₄ : V} (hs₃ : s₃ ∈ badSet14 G col u f 2 (by omega))
    (hs₄ : s₄ ∈ badSet14 G col u f 2 (by omega))
    (hs34 : s₃ ≠ s₄) (hs31 : s₃ ≠ s₁) (hs32 : s₃ ≠ s₂) (hs41 : s₄ ≠ s₁) (hs42 : s₄ ≠ s₂)
    (p₃ : WellColoredPath G (leftLayer 7 col) 2 s₃ (u ⟨2, by omega⟩))
    (p₄ : WellColoredPath G (leftLayer 7 col) 2 s₄ (u ⟨2, by omega⟩))
    (hmerge : p₃.vert ⟨0, by omega⟩ = p₄.vert ⟨0, by omega⟩)
    (hy0_ne_u0 : p₃.vert ⟨0, by omega⟩ ≠ u ⟨0, by omega⟩)
    (hy0_ne_x0 : p₃.vert ⟨0, by omega⟩ ≠ x0) :
    False := by
  classical
  let u0 := u ⟨0, by omega⟩; let u2 := u ⟨2, by omega⟩
  let y0 := p₃.vert ⟨0, by omega⟩
  let F2 : Finset V := {u0, x0, y0}
  have hF2 : F2.card < maxDisjointPaths G (leftLayer 7 col) 2 s₂ u2 := by
    have hc : F2.card ≤ 3 := Finset.card_le_three
    have hgt : f 2 < maxDisjointPaths G (leftLayer 7 col) 2 s₂ u2 :=
      (mem_badSet14_iff.mp hs₂).2.2.2.2
    omega
  obtain ⟨q2, hq2⟩ := exists_wellColoredPath_disjoint_of_lt_maxDisjointPaths (by omega) hF2
  let w02 := q2.vert ⟨0, by omega⟩; let w12 := q2.vert ⟨1, by omega⟩
  let F4 : Finset V := F2 ∪ {w02, w12}
  have hF4 : F4.card < maxDisjointPaths G (leftLayer 7 col) 2 s₄ u2 := by
    have hc : F4.card ≤ 5 :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_le_three Finset.card_le_two)
    have hgt : f 2 < maxDisjointPaths G (leftLayer 7 col) 2 s₄ u2 :=
      (mem_badSet14_iff.mp hs₄).2.2.2.2
    omega
  obtain ⟨q4, hq4⟩ := exists_wellColoredPath_disjoint_of_lt_maxDisjointPaths (by omega) hF4
  let w04 := q4.vert ⟨0, by omega⟩; let w14 := q4.vert ⟨1, by omega⟩
  have hc_u0 : col u0 = some ⟨0, by omega⟩ := hcol ⟨0, by omega⟩
  have hc_u2 : col u2 = some ⟨2, by omega⟩ := hcol ⟨2, by omega⟩
  have hc_s1 : col s₁ = none := (mem_badSet14_iff.mp hs₁).2.1
  have hc_s2 : col s₂ = none := (mem_badSet14_iff.mp hs₂).2.1
  have hc_s3 : col s₃ = none := (mem_badSet14_iff.mp hs₃).2.1
  have hc_s4 : col s₄ = none := (mem_badSet14_iff.mp hs₄).2.1
  have hc_y0 : col y0 = some ⟨0, by omega⟩ :=
    col_eq_of_leftLayer_eq (by omega) (p₃.color_vert ⟨0, by omega⟩)
  have hc_w02 : col w02 = some ⟨0, by omega⟩ :=
    col_eq_of_leftLayer_eq (by omega) (q2.color_vert ⟨0, by omega⟩)
  have hc_w12 : col w12 = some ⟨1, by omega⟩ :=
    col_eq_of_leftLayer_eq (by omega) (q2.color_vert ⟨1, by omega⟩)
  have hc_w04 : col w04 = some ⟨0, by omega⟩ :=
    col_eq_of_leftLayer_eq (by omega) (q4.color_vert ⟨0, by omega⟩)
  have hc_w14 : col w14 = some ⟨1, by omega⟩ :=
    col_eq_of_leftLayer_eq (by omega) (q4.color_vert ⟨1, by omega⟩)
  have hnodup : [u0, s₁, x0, s₂, w02, w12, u2, w14, w04, s₄, y0, s₃].Nodup := by
    have hw02_u0 : w02 ≠ u0 := vert_ne_of_disjoint hq2 (by simp [F2]) ⟨0, by omega⟩
    have hw02_x0 : w02 ≠ x0 := vert_ne_of_disjoint hq2 (by simp [F2]) ⟨0, by omega⟩
    have hw02_y0 : w02 ≠ y0 := vert_ne_of_disjoint hq2 (by simp [F2]) ⟨0, by omega⟩
    have hw04_u0 : w04 ≠ u0 := vert_ne_of_disjoint hq4 (by simp [F4, F2]) ⟨0, by omega⟩
    have hw04_x0 : w04 ≠ x0 := vert_ne_of_disjoint hq4 (by simp [F4, F2]) ⟨0, by omega⟩
    have hw04_y0 : w04 ≠ y0 := vert_ne_of_disjoint hq4 (by simp [F4, F2]) ⟨0, by omega⟩
    have hw04_w02 : w04 ≠ w02 := vert_ne_of_disjoint hq4 (by simp [F4]) ⟨0, by omega⟩
    have hw14_w12 : w14 ≠ w12 := vert_ne_of_disjoint hq4 (by simp [F4]) ⟨1, by omega⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    repeat' constructor
    all_goals
      intro h
      first
      | exact absurd h (by assumption)
      | exact absurd h.symm (by assumption)
      | (have := congrArg col h
         simp [hc_u0, hc_u2, hc_s1, hc_s2, hc_s3, hc_s4, hx0_col, hc_y0,
           hc_w02, hc_w12, hc_w04, hc_w14] at this)
  have hcyc : InCycle G 12 s₁ := inCycle_twelve_of_verts
    u0 s₁ x0 s₂ w02 w12 u2 w14 w04 s₄ y0 s₃ hnodup
    (mem_badSet14_iff.mp hs₁).1 hx0_adj1 hx0_adj2.symm
    (q2.adj_start (by omega)) (q2.adj_step 0 (by omega)) (q2.adj_end (by omega))
    ((q4.adj_end (by omega)).symm) ((q4.adj_step 0 (by omega)).symm)
    ((q4.adj_start (by omega)).symm)
    (by dsimp only [y0]; rw [hmerge]; exact p₄.adj_start (by omega))
    ((p₃.adj_start (by omega)).symm) ((mem_badSet14_iff.mp hs₃).1).symm
  exact (mem_badSet14_iff.mp hs₁).2.2.1 hcyc

/-- Counting helper: if every `s ∈ S` has a family of `k` internally disjoint well-colored paths
of depth `i` to `t` avoiding a forbidden set `U`, and no two paths from distinct `s, s' ∈ S`
avoiding `U` share their last vertex `vert (i - 1)`, then `k * |S| ≤ |N_{i-1}(t)|`. -/
private lemma mul_card_le_coloredNeighbors_of_disjoint_ends [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {col : V → Option (Fin 14)} {i : ℕ} (hi1 : 1 ≤ i) (hi7 : i ≤ 7)
    {t : V} {S U : Finset V} {k : ℕ}
    (hpaths : ∀ s ∈ S, ∃ P : Fin k → WellColoredPath G (leftLayer 7 col) i s t,
      (∀ a, Disjoint (P a).internalFinset U) ∧
      (∀ a b, a ≠ b → (P a).InternallyDisjoint (P b)))
    (hno_share : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ →
      ∀ (p₁ : WellColoredPath G (leftLayer 7 col) i s₁ t)
        (p₂ : WellColoredPath G (leftLayer 7 col) i s₂ t),
        Disjoint p₁.internalFinset U → Disjoint p₂.internalFinset U →
        p₁.vert ⟨i - 1, by omega⟩ ≠ p₂.vert ⟨i - 1, by omega⟩) :
    k * S.card ≤ (coloredNeighbors G col ⟨i - 1, by omega⟩ t).card := by
  choose P hPU hPdisj using hpaths
  let g : (Σ s : S, Fin k) → coloredNeighbors G col ⟨i - 1, by omega⟩ t := fun ⟨s, a⟩ ↦
    ⟨(P s.1 s.2 a).vert ⟨i - 1, by omega⟩, Finset.mem_filter.mpr
      ⟨(G.mem_neighborFinset t _).mpr ((P s.1 s.2 a).adj_end (by omega)).symm,
       col_eq_of_leftLayer_eq (by omega) ((P s.1 s.2 a).color_vert ⟨i - 1, by omega⟩)⟩⟩
  have hginj : Function.Injective g := by
    rintro ⟨⟨s₁, hs₁⟩, a⟩ ⟨⟨s₂, hs₂⟩, b⟩ hab
    have hval : (P s₁ hs₁ a).vert ⟨i - 1, by omega⟩ = (P s₂ hs₂ b).vert ⟨i - 1, by omega⟩ :=
      congrArg Subtype.val hab
    by_cases hs : s₁ = s₂
    · subst hs
      have ha : a = b := by
        by_contra hne
        exact (WellColoredPath.internallyDisjoint_iff _ _).mp (hPdisj s₁ hs₁ a b hne)
          ⟨i - 1, by omega⟩ hval
      subst ha; rfl
    · exact absurd hval (hno_share s₁ hs₁ s₂ hs₂ hs _ _ (hPU s₁ hs₁ a) (hPU s₂ hs₂ b))
  have hcard := Fintype.card_le_of_injective g hginj
  simp only [Fintype.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    Fintype.card_fin, smul_eq_mul, mul_comm] at hcard
  exact hcard

omit [Fintype V] in
/-- Extracting `m - |U|` paths avoiding `U` from `m` internally disjoint paths. -/
private lemma exists_subfamily_avoiding_finset [DecidableEq V] {G : SimpleGraph V}
    {layer : V → Option ℕ} {i m : ℕ} {s t : V} (U : Finset V)
    (P : Fin m → WellColoredPath G layer i s t)
    (hP : ∀ a b, a ≠ b → (P a).InternallyDisjoint (P b)) :
    ∃ Q : Fin (m - U.card) → WellColoredPath G layer i s t,
      (∀ a, Disjoint (Q a).internalFinset U) ∧
      (∀ a b, a ≠ b → (Q a).InternallyDisjoint (Q b)) := by
  let badIdx : Finset (Fin m) := Finset.univ.filter fun a ↦ ¬ Disjoint (P a).internalFinset U
  have hbad_le : badIdx.card ≤ U.card := by
    have hpick : ∀ a : badIdx, ∃ v : V, v ∈ (P a.1).internalFinset ∧ v ∈ U := fun a ↦
      Finset.not_disjoint_iff.mp (Finset.mem_filter.mp a.2).2
    choose f hfP hfU using hpick
    let g : badIdx → U := fun a ↦ ⟨f a, hfU a⟩
    have hginj : Function.Injective g := by
      intro a b hab
      by_contra hne
      have hne1 : a.1 ≠ b.1 := fun h ↦ hne (Subtype.ext h)
      have hfa : f a = f b := congrArg Subtype.val hab
      have hdisj := (WellColoredPath.disjoint_internalFinset_iff (P a.1) (P b.1)).mpr (hP _ _ hne1)
      exact Finset.disjoint_left.mp hdisj (hfP a) (hfa ▸ hfP b)
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective g hginj
  let goodIdx : Finset (Fin m) := Finset.univ.filter fun a ↦ Disjoint (P a).internalFinset U
  have hgood_ge : m - U.card ≤ goodIdx.card := by
    have hdisj_gb : Disjoint goodIdx badIdx := by
      rw [Finset.disjoint_left]
      intro a ha hb
      exact (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2
    have hunion : goodIdx ∪ badIdx = Finset.univ := by
      ext a; simp only [goodIdx, badIdx, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; exact em _
    have hsum : goodIdx.card + badIdx.card = m := by
      rw [← Finset.card_union_of_disjoint hdisj_gb, hunion, Finset.card_fin]
    omega
  let e : Fin goodIdx.card ≃ goodIdx := (Fintype.equivFinOfCardEq (Fintype.card_coe goodIdx)).symm
  refine ⟨fun a ↦ P (e (Fin.castLE hgood_ge a)).1, ?_, ?_⟩
  · intro a
    exact (Finset.mem_filter.mp (e (Fin.castLE hgood_ge a)).2).2
  · intro a b hab
    refine hP _ _ fun heq ↦ hab ?_
    have heq' := e.injective (Subtype.ext heq)
    exact Fin.ext (by simpa using congrArg Fin.val heq')

/-- Colored-neighbor refinement of Lemma 7 (`lem_i2`): if `f(2) ≥ 10`, then
`9 * (|B(2)| - 2) ≤ |N_1(u_2)|`. -/
theorem card_badSet14_two_colored {G : SimpleGraph V} [DecidableRel G.Adj]
    {col : V → Option (Fin 14)} {u : SimpleGraph.Copy (SimpleGraph.cycleGraph 14) G}
    (hcol : ∀ j : Fin 14, col (u j) = some j)
    {f : ℕ → ℕ} (hf2 : 10 ≤ f 2) :
    9 * ((badSet14 G col u f 2 (by omega)).card - 2) ≤
      (coloredNeighbors G col ⟨1, by omega⟩ (u ⟨2, by omega⟩)).card := by
  classical
  let B2 := badSet14 G col u f 2 (by omega)
  let u0 := u ⟨0, by omega⟩; let u2 := u ⟨2, by omega⟩
  by_cases hcard : B2.card ≤ 2
  · have : B2.card - 2 = 0 := by omega
    change 9 * (B2.card - 2) ≤ _; simp [this]
  · push Not at hcard
    have hcard3 : 3 ≤ B2.card := by omega
    by_cases hpair : ∃ s₁ ∈ B2, ∃ s₂ ∈ B2, s₁ ≠ s₂ ∧
        ∃ (p₁ : WellColoredPath G (leftLayer 7 col) 2 s₁ u2)
          (p₂ : WellColoredPath G (leftLayer 7 col) 2 s₂ u2),
          p₁.vert ⟨0, by omega⟩ = p₂.vert ⟨0, by omega⟩ ∧ p₁.vert ⟨0, by omega⟩ ≠ u0
    · obtain ⟨s₁, hs₁, s₂, hs₂, hs12, p₁, p₂, hmerge0, hx0_ne⟩ := hpair
      let x0 := p₁.vert ⟨0, by omega⟩
      let S := (B2.erase s₁).erase s₂
      have hScard : B2.card - 2 ≤ S.card := by
        have h1 : (B2.erase s₁).card = B2.card - 1 := Finset.card_erase_of_mem hs₁
        have h2 : s₂ ∈ B2.erase s₁ := Finset.mem_erase.mpr ⟨hs12.symm, hs₂⟩
        have h3 : S.card = (B2.erase s₁).card - 1 := Finset.card_erase_of_mem h2
        omega
      let U : Finset V := {u0, x0}
      have hUcard : U.card ≤ 2 := Finset.card_le_two
      have hmul : 9 * S.card ≤ (coloredNeighbors G col ⟨1, by omega⟩ u2).card := by
        refine mul_card_le_coloredNeighbors_of_disjoint_ends (i := 2) (by omega) (by omega)
          (U := U) ?_ ?_
        · intro s hs
          have hsB : s ∈ B2 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs)
          have hgt : 10 < maxDisjointPaths G (leftLayer 7 col) 2 s u2 :=
            lt_of_le_of_lt hf2 (mem_badSet14_iff.mp hsB).2.2.2.2
          obtain ⟨P, hP⟩ := (hasDisjointWellColoredPaths_iff G (leftLayer 7 col) 2 s u2 11).mp
            ((lt_maxDisjointPaths_iff (by omega)).mp hgt)
          obtain ⟨Q, hQU, hQdisj⟩ := exists_subfamily_avoiding_finset U P hP
          have h9 : 9 ≤ 11 - U.card := by omega
          exact ⟨fun a ↦ Q (Fin.castLE h9 a), fun a ↦ hQU _, fun a b hab ↦
            hQdisj _ _ fun heq ↦ hab (Fin.ext (by simpa using congrArg Fin.val heq))⟩
        · intro sa hsa sb hsb hsab pa pb hpaU hpbU hshare
          have hsaB : sa ∈ B2 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hsa)
          have hsbB : sb ∈ B2 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hsb)
          have hsa1 : sa ≠ s₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hsa)).1
          have hsa2 : sa ≠ s₂ := (Finset.mem_erase.mp hsa).1
          have hsb1 : sb ≠ s₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hsb)).1
          have hsb2 : sb ≠ s₂ := (Finset.mem_erase.mp hsb).1
          have hpa_ne_u0 : pa.vert ⟨0, by omega⟩ ≠ u0 :=
            vert_ne_of_disjoint hpaU (by simp [U]) ⟨0, by omega⟩
          have hpb_ne_u0 : pb.vert ⟨0, by omega⟩ ≠ u0 :=
            vert_ne_of_disjoint hpbU (by simp [U]) ⟨0, by omega⟩
          have hpa_ne_x0 : pa.vert ⟨0, by omega⟩ ≠ x0 :=
            vert_ne_of_disjoint hpaU (by simp [U]) ⟨0, by omega⟩
          by_cases h0 : pa.vert ⟨0, by omega⟩ = pb.vert ⟨0, by omega⟩
          · exact claim_i2_color0 hcol (by omega) hs₁ hs₂ hs12
              (col_eq_of_leftLayer_eq (by omega) (p₁.color_vert ⟨0, by omega⟩)) hx0_ne
              (p₁.adj_start (by omega)) (by rw [hmerge0]; exact p₂.adj_start (by omega))
              hsaB hsbB hsab hsa1 hsa2 hsb1 hsb2 pa pb h0 hpa_ne_u0 hpa_ne_x0
          · have hm : pa.MergesAt pb ⟨1, by omega⟩ := by
              rw [WellColoredPath.mergesAt_iff]
              refine ⟨fun r hr ↦ ?_, hshare⟩
              have hr0 : r = ⟨0, by omega⟩ := by
                have hlt : r.val < 1 := hr
                exact Fin.ext (by dsimp only; omega)
              rwa [hr0]
            rcases claim_i2_color1 hcol (by omega) hcard3 hsaB hsbB hsab pa pb hm with h | h
            · exact hpa_ne_u0 h
            · exact hpb_ne_u0 h
      exact (Nat.mul_le_mul_left 9 hScard).trans hmul
    · push Not at hpair
      let U : Finset V := {u0}
      have hmul : 10 * B2.card ≤ (coloredNeighbors G col ⟨1, by omega⟩ u2).card := by
        refine mul_card_le_coloredNeighbors_of_disjoint_ends (i := 2) (by omega) (by omega)
          (U := U) ?_ ?_
        · intro s hs
          have hgt : 10 < maxDisjointPaths G (leftLayer 7 col) 2 s u2 :=
            lt_of_le_of_lt hf2 (mem_badSet14_iff.mp hs).2.2.2.2
          obtain ⟨P, hP⟩ := (hasDisjointWellColoredPaths_iff G (leftLayer 7 col) 2 s u2 11).mp
            ((lt_maxDisjointPaths_iff (by omega)).mp hgt)
          obtain ⟨Q, hQU, hQdisj⟩ := exists_subfamily_avoiding_finset U P hP
          have h10 : 10 ≤ 11 - U.card := by simp [U]
          exact ⟨fun a ↦ Q (Fin.castLE h10 a), fun a ↦ hQU _, fun a b hab ↦
            hQdisj _ _ fun heq ↦ hab (Fin.ext (by simpa using congrArg Fin.val heq))⟩
        · intro sa hsa sb hsb hsab pa pb hpaU hpbU hshare
          have hpa_ne_u0 : pa.vert ⟨0, by omega⟩ ≠ u0 :=
            vert_ne_of_disjoint hpaU (by simp [U]) ⟨0, by omega⟩
          have hpb_ne_u0 : pb.vert ⟨0, by omega⟩ ≠ u0 :=
            vert_ne_of_disjoint hpbU (by simp [U]) ⟨0, by omega⟩
          by_cases h0 : pa.vert ⟨0, by omega⟩ = pb.vert ⟨0, by omega⟩
          · exact hpa_ne_u0 (hpair sa hsa sb hsb hsab pa pb h0)
          · have hm : pa.MergesAt pb ⟨1, by omega⟩ := by
              rw [WellColoredPath.mergesAt_iff]
              refine ⟨fun r hr ↦ ?_, hshare⟩
              have hr0 : r = ⟨0, by omega⟩ := by
                have hlt : r.val < 1 := hr
                exact Fin.ext (by dsimp only; omega)
              rwa [hr0]
            rcases claim_i2_color1 hcol (by omega) hcard3 hsa hsb hsab pa pb hm with h | h
            · exact hpa_ne_u0 h
            · exact hpb_ne_u0 h
      have h9le10 : 9 * (B2.card - 2) ≤ 10 * B2.card := by omega
      exact h9le10.trans hmul

/-- **Lemma 7** (`lem_i2`, Section 4.2 of `arXiv:2304.02360`):
If `f(2) ≥ 10`, then `|B(2)| ≤ (1 / 9) deg(u_0) + 2`. -/
theorem lemma_i2 {G : SimpleGraph V} [DecidableRel G.Adj]
    {col : V → Option (Fin 14)} {u : SimpleGraph.Copy (SimpleGraph.cycleGraph 14) G}
    (hcol : ∀ j : Fin 14, col (u j) = some j)
    (hdeg2 : G.degree (u ⟨2, by omega⟩) ≤ G.degree (u ⟨0, by omega⟩))
    {f : ℕ → ℕ} (hf2 : 10 ≤ f 2) :
    ((badSet14 G col u f 2 (by omega)).card : ℝ) ≤
      (1 / 9 : ℝ) * (G.degree (u ⟨0, by omega⟩) : ℝ) + 2 := by
  have h1 := card_badSet14_two_colored hcol hf2
  have h2 := (card_coloredNeighbors_le_degree G col ⟨1, by omega⟩ (u ⟨2, by omega⟩)).trans hdeg2
  have hnat : 9 * ((badSet14 G col u f 2 (by omega)).card - 2) ≤ G.degree (u ⟨0, by omega⟩) :=
    h1.trans h2
  by_cases hc : (badSet14 G col u f 2 (by omega)).card ≤ 2
  · have : ((badSet14 G col u f 2 (by omega)).card : ℝ) ≤ 2 := by exact_mod_cast hc
    have hnn : (0 : ℝ) ≤ (G.degree (u ⟨0, by omega⟩) : ℝ) := Nat.cast_nonneg _
    linarith
  · have hge : 2 ≤ (badSet14 G col u f 2 (by omega)).card := by omega
    have hr : (9 : ℝ) * (((badSet14 G col u f 2 (by omega)).card - 2 : ℕ) : ℝ) ≤
        (G.degree (u ⟨0, by omega⟩) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub hge, Nat.cast_ofNat] at hr
    linarith

end CaseTwo

/-! ### Section 4.3 & Appendix C: Case `i = 3` (Claims 3–5 and repaired Lemma 8, `lem_i3`) -/

section CaseThree

variable {V : Type*} [Fintype V]

private lemma leftLayer_three_colors {V : Type*} {G : SimpleGraph V} {col : V → Option (Fin 14)}
    {s t : V} (p : WellColoredPath G (leftLayer 7 col) 3 s t) :
    col (p.vert ⟨0, by omega⟩) = some ⟨0, by omega⟩ ∧
    col (p.vert ⟨1, by omega⟩) = some ⟨1, by omega⟩ ∧
    col (p.vert ⟨2, by omega⟩) = some ⟨2, by omega⟩ :=
  ⟨col_eq_of_leftLayer_eq (by omega) (p.color_vert ⟨0, by omega⟩),
   col_eq_of_leftLayer_eq (by omega) (p.color_vert ⟨1, by omega⟩),
   col_eq_of_leftLayer_eq (by omega) (p.color_vert ⟨2, by omega⟩)⟩

/-- **Claim 3** (`i3_color2`, Appendix C of `arXiv:2304.02360`):
If `f(3) ≥ 8` and two distinct nodes `s₁, s₂ ∈ B(3)` have well-colored paths to `u_3` merging at
a color-2 node `x₂ ≠ u₂`, then one of those paths goes through `u_0` or `u_1`. -/
theorem claim_i3_color2 {G : SimpleGraph V} [DecidableRel G.Adj]
    {col : V → Option (Fin 14)} {u : SimpleGraph.Copy (SimpleGraph.cycleGraph 14) G}
    (hcol : ∀ j : Fin 14, col (u j) = some j)
    {f : ℕ → ℕ} (hf3 : 8 ≤ f 3)
    {s₁ s₂ : V} (hs₁ : s₁ ∈ badSet14 G col u f 3 (by omega))
    (hs₂ : s₂ ∈ badSet14 G col u f 3 (by omega)) (hs12 : s₁ ≠ s₂)
    (p₁ : WellColoredPath G (leftLayer 7 col) 3 s₁ (u ⟨3, by omega⟩))
    (p₂ : WellColoredPath G (leftLayer 7 col) 3 s₂ (u ⟨3, by omega⟩))
    (hmerge : p₁.MergesAt p₂ ⟨2, by omega⟩)
    (hx2_ne : p₁.vert ⟨2, by omega⟩ ≠ u ⟨2, by omega⟩) :
    p₁.vert ⟨0, by omega⟩ = u ⟨0, by omega⟩ ∨ p₂.vert ⟨0, by omega⟩ = u ⟨0, by omega⟩ ∨
    p₁.vert ⟨1, by omega⟩ = u ⟨1, by omega⟩ ∨ p₂.vert ⟨1, by omega⟩ = u ⟨1, by omega⟩ := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨hw01_u0, hz0_u0, hw11_u1, hz1_u1⟩ := hnot
  obtain ⟨hdisj_lt, hx2_eq⟩ := (WellColoredPath.mergesAt_iff p₁ p₂ ⟨2, by omega⟩).mp hmerge
  have hw01_z0 : p₁.vert ⟨0, by omega⟩ ≠ p₂.vert ⟨0, by omega⟩ :=
    hdisj_lt ⟨0, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
  have hw11_z1 : p₁.vert ⟨1, by omega⟩ ≠ p₂.vert ⟨1, by omega⟩ :=
    hdisj_lt ⟨1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
  let u0 := u ⟨0, by omega⟩; let u1 := u ⟨1, by omega⟩
  let u2 := u ⟨2, by omega⟩; let u3 := u ⟨3, by omega⟩
  let w01 := p₁.vert ⟨0, by omega⟩; let w11 := p₁.vert ⟨1, by omega⟩
  let x2 := p₁.vert ⟨2, by omega⟩; let z0 := p₂.vert ⟨0, by omega⟩
  let z1 := p₂.vert ⟨1, by omega⟩
  let F2 : Finset V := {u0, u1, u2, z0} ∪ {z1, w01, w11, x2}
  have hF2 : F2.card < maxDisjointPaths G (leftLayer 7 col) 3 s₂ u3 := by
    have hc : F2.card ≤ 8 :=
      (Finset.card_union_le _ _).trans
        (Nat.add_le_add (card_four_le _ _ _ _) (card_four_le _ _ _ _))
    have hgt : f 3 < maxDisjointPaths G (leftLayer 7 col) 3 s₂ u3 :=
      (mem_badSet14_iff.mp hs₂).2.2.2.2
    omega
  obtain ⟨q2, hq2⟩ := exists_wellColoredPath_disjoint_of_lt_maxDisjointPaths (by omega) hF2
  let w02 := q2.vert ⟨0, by omega⟩; let w12 := q2.vert ⟨1, by omega⟩
  let w22 := q2.vert ⟨2, by omega⟩
  have hc_u0 : col u0 = some ⟨0, by omega⟩ := hcol ⟨0, by omega⟩
  have hc_u1 : col u1 = some ⟨1, by omega⟩ := hcol ⟨1, by omega⟩
  have hc_u2 : col u2 = some ⟨2, by omega⟩ := hcol ⟨2, by omega⟩
  have hc_u3 : col u3 = some ⟨3, by omega⟩ := hcol ⟨3, by omega⟩
  have hc_s1 : col s₁ = none := (mem_badSet14_iff.mp hs₁).2.1
  have hc_s2 : col s₂ = none := (mem_badSet14_iff.mp hs₂).2.1
  obtain ⟨(hc_w01 : col w01 = _), (hc_w11 : col w11 = _), (hc_x2 : col x2 = _)⟩ :=
    leftLayer_three_colors p₁
  have hc_z0 : col z0 = some ⟨0, by omega⟩ :=
    col_eq_of_leftLayer_eq (by omega) (p₂.color_vert ⟨0, by omega⟩)
  have hc_z1 : col z1 = some ⟨1, by omega⟩ :=
    col_eq_of_leftLayer_eq (by omega) (p₂.color_vert ⟨1, by omega⟩)
  obtain ⟨(hc_w02 : col w02 = _), (hc_w12 : col w12 = _), (hc_w22 : col w22 = _)⟩ :=
    leftLayer_three_colors q2
  have hnodup : [u0, s₁, w01, w11, x2, z1, z0, s₂, w02, w12, w22, u3, u2, u1].Nodup := by
    have hw02_u0 : w02 ≠ u0 := vert_ne_of_disjoint hq2 (by simp [F2]) ⟨0, by omega⟩
    have hw02_z0 : w02 ≠ z0 := vert_ne_of_disjoint hq2 (by simp [F2]) ⟨0, by omega⟩
    have hw02_w01 : w02 ≠ w01 := vert_ne_of_disjoint hq2 (by simp [F2]) ⟨0, by omega⟩
    have hw12_u1 : w12 ≠ u1 := vert_ne_of_disjoint hq2 (by simp [F2]) ⟨1, by omega⟩
    have hw12_z1 : w12 ≠ z1 := vert_ne_of_disjoint hq2 (by simp [F2]) ⟨1, by omega⟩
    have hw12_w11 : w12 ≠ w11 := vert_ne_of_disjoint hq2 (by simp [F2]) ⟨1, by omega⟩
    have hw22_u2 : w22 ≠ u2 := vert_ne_of_disjoint hq2 (by simp [F2]) ⟨2, by omega⟩
    have hw22_x2 : w22 ≠ x2 := vert_ne_of_disjoint hq2 (by simp [F2]) ⟨2, by omega⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    repeat' constructor
    all_goals
      intro h
      first
      | exact absurd h (by assumption)
      | exact absurd h.symm (by assumption)
      | (have := congrArg col h
         simp [hc_u0, hc_u1, hc_u2, hc_u3, hc_s1, hc_s2, hc_w01, hc_w11, hc_x2,
           hc_z0, hc_z1, hc_w02, hc_w12, hc_w22] at this)
  have hcyc : InCycle G 14 s₁ := inCycle_fourteen_of_verts
    u0 s₁ w01 w11 x2 z1 z0 s₂ w02 w12 w22 u3 u2 u1 hnodup
    (mem_badSet14_iff.mp hs₁).1 (p₁.adj_start (by omega)) (p₁.adj_step 0 (by omega))
    (p₁.adj_step 1 (by omega))
    (by dsimp only [x2]; rw [hx2_eq]; exact (p₂.adj_step 1 (by omega)).symm)
    ((p₂.adj_step 0 (by omega)).symm) ((p₂.adj_start (by omega)).symm)
    (q2.adj_start (by omega)) (q2.adj_step 0 (by omega)) (q2.adj_step 1 (by omega))
    (q2.adj_end (by omega))
    ((u.toHom.map_rel (cycleGraph_adj_succ (m := 14) (j := 2) (by omega) (by omega))).symm)
    ((u.toHom.map_rel (cycleGraph_adj_succ (m := 14) (j := 1) (by omega) (by omega))).symm)
    ((u.toHom.map_rel (cycleGraph_adj_succ (m := 14) (j := 0) (by omega) (by omega))).symm)
  exact (mem_badSet14_iff.mp hs₁).2.2.2.1 hcyc

/-- **Claim 4** (`i3_color1`, Appendix C of `arXiv:2304.02360`, correcting the `B(2)` typo in the
source statement to `B(3)` matching its proof):
If `f(3) ≥ 7` and two distinct nodes `s₁, s₂ ∈ B(3)` have well-colored paths to `u_3` merging at
a color-1 node `x₁ ≠ u₁`, then one of those paths goes through `u_0`. -/
theorem claim_i3_color1 {G : SimpleGraph V} [DecidableRel G.Adj]
    {col : V → Option (Fin 14)} {u : SimpleGraph.Copy (SimpleGraph.cycleGraph 14) G}
    (hcol : ∀ j : Fin 14, col (u j) = some j)
    {f : ℕ → ℕ} (hf3 : 7 ≤ f 3)
    {s₁ s₂ : V} (hs₁ : s₁ ∈ badSet14 G col u f 3 (by omega))
    (hs₂ : s₂ ∈ badSet14 G col u f 3 (by omega)) (hs12 : s₁ ≠ s₂)
    (p₁ : WellColoredPath G (leftLayer 7 col) 3 s₁ (u ⟨3, by omega⟩))
    (p₂ : WellColoredPath G (leftLayer 7 col) 3 s₂ (u ⟨3, by omega⟩))
    (hmerge : p₁.MergesAt p₂ ⟨1, by omega⟩)
    (hx1_ne : p₁.vert ⟨1, by omega⟩ ≠ u ⟨1, by omega⟩) :
    p₁.vert ⟨0, by omega⟩ = u ⟨0, by omega⟩ ∨ p₂.vert ⟨0, by omega⟩ = u ⟨0, by omega⟩ := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨hw01_u0, hz0_u0⟩ := hnot
  obtain ⟨hdisj_lt, hx1_eq⟩ := (WellColoredPath.mergesAt_iff p₁ p₂ ⟨1, by omega⟩).mp hmerge
  have hw01_z0 : p₁.vert ⟨0, by omega⟩ ≠ p₂.vert ⟨0, by omega⟩ :=
    hdisj_lt ⟨0, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
  let u0 := u ⟨0, by omega⟩; let u1 := u ⟨1, by omega⟩
  let u2 := u ⟨2, by omega⟩; let u3 := u ⟨3, by omega⟩
  let w01 := p₁.vert ⟨0, by omega⟩; let x1 := p₁.vert ⟨1, by omega⟩
  let z0 := p₂.vert ⟨0, by omega⟩
  let F2 : Finset V := {u0, u1, u2} ∪ {w01, z0, x1}
  have hF2 : F2.card < maxDisjointPaths G (leftLayer 7 col) 3 s₂ u3 := by
    have hc : F2.card ≤ 6 :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_le_three Finset.card_le_three)
    have hgt : f 3 < maxDisjointPaths G (leftLayer 7 col) 3 s₂ u3 :=
      (mem_badSet14_iff.mp hs₂).2.2.2.2
    omega
  obtain ⟨q2, hq2⟩ := exists_wellColoredPath_disjoint_of_lt_maxDisjointPaths (by omega) hF2
  let w02 := q2.vert ⟨0, by omega⟩; let w12 := q2.vert ⟨1, by omega⟩
  let w22 := q2.vert ⟨2, by omega⟩
  have hc_u0 : col u0 = some ⟨0, by omega⟩ := hcol ⟨0, by omega⟩
  have hc_u1 : col u1 = some ⟨1, by omega⟩ := hcol ⟨1, by omega⟩
  have hc_u2 : col u2 = some ⟨2, by omega⟩ := hcol ⟨2, by omega⟩
  have hc_u3 : col u3 = some ⟨3, by omega⟩ := hcol ⟨3, by omega⟩
  have hc_s1 : col s₁ = none := (mem_badSet14_iff.mp hs₁).2.1
  have hc_s2 : col s₂ = none := (mem_badSet14_iff.mp hs₂).2.1
  have hc_w01 : col w01 = some ⟨0, by omega⟩ :=
    col_eq_of_leftLayer_eq (by omega) (p₁.color_vert ⟨0, by omega⟩)
  have hc_x1 : col x1 = some ⟨1, by omega⟩ :=
    col_eq_of_leftLayer_eq (by omega) (p₁.color_vert ⟨1, by omega⟩)
  have hc_z0 : col z0 = some ⟨0, by omega⟩ :=
    col_eq_of_leftLayer_eq (by omega) (p₂.color_vert ⟨0, by omega⟩)
  obtain ⟨(hc_w02 : col w02 = _), (hc_w12 : col w12 = _), (hc_w22 : col w22 = _)⟩ :=
    leftLayer_three_colors q2
  have hnodup : [u0, s₁, w01, x1, z0, s₂, w02, w12, w22, u3, u2, u1].Nodup := by
    have hw02_u0 : w02 ≠ u0 := vert_ne_of_disjoint hq2 (by simp [F2]) ⟨0, by omega⟩
    have hw02_w01 : w02 ≠ w01 := vert_ne_of_disjoint hq2 (by simp [F2]) ⟨0, by omega⟩
    have hw02_z0 : w02 ≠ z0 := vert_ne_of_disjoint hq2 (by simp [F2]) ⟨0, by omega⟩
    have hw12_u1 : w12 ≠ u1 := vert_ne_of_disjoint hq2 (by simp [F2]) ⟨1, by omega⟩
    have hw12_x1 : w12 ≠ x1 := vert_ne_of_disjoint hq2 (by simp [F2]) ⟨1, by omega⟩
    have hw22_u2 : w22 ≠ u2 := vert_ne_of_disjoint hq2 (by simp [F2]) ⟨2, by omega⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    repeat' constructor
    all_goals
      intro h
      first
      | exact absurd h (by assumption)
      | exact absurd h.symm (by assumption)
      | (have := congrArg col h
         simp [hc_u0, hc_u1, hc_u2, hc_u3, hc_s1, hc_s2, hc_w01, hc_x1, hc_z0,
           hc_w02, hc_w12, hc_w22] at this)
  have hcyc : InCycle G 12 s₁ := inCycle_twelve_of_verts
    u0 s₁ w01 x1 z0 s₂ w02 w12 w22 u3 u2 u1 hnodup
    (mem_badSet14_iff.mp hs₁).1 (p₁.adj_start (by omega)) (p₁.adj_step 0 (by omega))
    (by dsimp only [x1]; rw [hx1_eq]; exact (p₂.adj_step 0 (by omega)).symm)
    ((p₂.adj_start (by omega)).symm) (q2.adj_start (by omega)) (q2.adj_step 0 (by omega))
    (q2.adj_step 1 (by omega)) (q2.adj_end (by omega))
    ((u.toHom.map_rel (cycleGraph_adj_succ (m := 14) (j := 2) (by omega) (by omega))).symm)
    ((u.toHom.map_rel (cycleGraph_adj_succ (m := 14) (j := 1) (by omega) (by omega))).symm)
    ((u.toHom.map_rel (cycleGraph_adj_succ (m := 14) (j := 0) (by omega) (by omega))).symm)
  exact (mem_badSet14_iff.mp hs₁).2.2.1 hcyc

/-- **Claim 5** (`i3_color0`, Appendix C of `arXiv:2304.02360`, correcting the `B(2)` typo in the
source statement to `B(3)` matching its proof):
If `f(3) ≥ 8` and `|B(3)| ≥ 3`, then no two distinct nodes `s₁, s₂ ∈ B(3)` have well-colored paths
to `u_3` merging at a color-0 node `x₀ ≠ u₀`. -/
theorem claim_i3_color0 {G : SimpleGraph V} [DecidableRel G.Adj]
    {col : V → Option (Fin 14)} {u : SimpleGraph.Copy (SimpleGraph.cycleGraph 14) G}
    (hcol : ∀ j : Fin 14, col (u j) = some j)
    {f : ℕ → ℕ} (hf3 : 8 ≤ f 3)
    (hcard : 3 ≤ (badSet14 G col u f 3 (by omega)).card)
    {s₁ s₂ : V} (hs₁ : s₁ ∈ badSet14 G col u f 3 (by omega))
    (hs₂ : s₂ ∈ badSet14 G col u f 3 (by omega)) (hs12 : s₁ ≠ s₂)
    (p₁ : WellColoredPath G (leftLayer 7 col) 3 s₁ (u ⟨3, by omega⟩))
    (p₂ : WellColoredPath G (leftLayer 7 col) 3 s₂ (u ⟨3, by omega⟩))
    (hmerge : p₁.vert ⟨0, by omega⟩ = p₂.vert ⟨0, by omega⟩)
    (hx0_ne : p₁.vert ⟨0, by omega⟩ ≠ u ⟨0, by omega⟩) :
    False := by
  classical
  let u0 := u ⟨0, by omega⟩; let u3 := u ⟨3, by omega⟩
  let x0 := p₁.vert ⟨0, by omega⟩
  let F2 : Finset V := {u0, x0}
  have hF2 : F2.card < maxDisjointPaths G (leftLayer 7 col) 3 s₂ u3 := by
    have hc : F2.card ≤ 2 := Finset.card_le_two
    have hgt : f 3 < maxDisjointPaths G (leftLayer 7 col) 3 s₂ u3 :=
      (mem_badSet14_iff.mp hs₂).2.2.2.2
    omega
  obtain ⟨q2, hq2⟩ := exists_wellColoredPath_disjoint_of_lt_maxDisjointPaths (by omega) hF2
  obtain ⟨s₃, hs₃, hs31, hs32⟩ := exists_third_of_card_ge_three (s₁ := s₁) (s₂ := s₂) hcard
  let w02 := q2.vert ⟨0, by omega⟩; let w12 := q2.vert ⟨1, by omega⟩
  let w22 := q2.vert ⟨2, by omega⟩
  let F3 : Finset V := F2 ∪ {w02, w12, w22}
  have hF3 : F3.card < maxDisjointPaths G (leftLayer 7 col) 3 s₃ u3 := by
    have hc : F3.card ≤ 5 :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_le_two Finset.card_le_three)
    have hgt : f 3 < maxDisjointPaths G (leftLayer 7 col) 3 s₃ u3 :=
      (mem_badSet14_iff.mp hs₃).2.2.2.2
    omega
  obtain ⟨q3, hq3⟩ := exists_wellColoredPath_disjoint_of_lt_maxDisjointPaths (by omega) hF3
  let w03 := q3.vert ⟨0, by omega⟩; let w13 := q3.vert ⟨1, by omega⟩
  let w23 := q3.vert ⟨2, by omega⟩
  have hc_u0 : col u0 = some ⟨0, by omega⟩ := hcol ⟨0, by omega⟩
  have hc_u3 : col u3 = some ⟨3, by omega⟩ := hcol ⟨3, by omega⟩
  have hc_s1 : col s₁ = none := (mem_badSet14_iff.mp hs₁).2.1
  have hc_s2 : col s₂ = none := (mem_badSet14_iff.mp hs₂).2.1
  have hc_s3 : col s₃ = none := (mem_badSet14_iff.mp hs₃).2.1
  have hc_x0 : col x0 = some ⟨0, by omega⟩ :=
    col_eq_of_leftLayer_eq (by omega) (p₁.color_vert ⟨0, by omega⟩)
  obtain ⟨(hc_w02 : col w02 = _), (hc_w12 : col w12 = _), (hc_w22 : col w22 = _)⟩ :=
    leftLayer_three_colors q2
  obtain ⟨(hc_w03 : col w03 = _), (hc_w13 : col w13 = _), (hc_w23 : col w23 = _)⟩ :=
    leftLayer_three_colors q3
  have hnodup : [u0, s₁, x0, s₂, w02, w12, w22, u3, w23, w13, w03, s₃].Nodup := by
    have hw02_u0 : w02 ≠ u0 := vert_ne_of_disjoint hq2 (by simp [F2]) ⟨0, by omega⟩
    have hw02_x0 : w02 ≠ x0 := vert_ne_of_disjoint hq2 (by simp [F2]) ⟨0, by omega⟩
    have hw03_u0 : w03 ≠ u0 := vert_ne_of_disjoint hq3 (by simp [F3, F2]) ⟨0, by omega⟩
    have hw03_x0 : w03 ≠ x0 := vert_ne_of_disjoint hq3 (by simp [F3, F2]) ⟨0, by omega⟩
    have hw03_w02 : w03 ≠ w02 := vert_ne_of_disjoint hq3 (by simp [F3]) ⟨0, by omega⟩
    have hw13_w12 : w13 ≠ w12 := vert_ne_of_disjoint hq3 (by simp [F3]) ⟨1, by omega⟩
    have hw23_w22 : w23 ≠ w22 := vert_ne_of_disjoint hq3 (by simp [F3]) ⟨2, by omega⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    repeat' constructor
    all_goals
      intro h
      first
      | exact absurd h (by assumption)
      | exact absurd h.symm (by assumption)
      | (have := congrArg col h
         simp [hc_u0, hc_u3, hc_s1, hc_s2, hc_s3, hc_x0,
           hc_w02, hc_w12, hc_w22, hc_w03, hc_w13, hc_w23] at this)
  have hcyc : InCycle G 12 s₁ := inCycle_twelve_of_verts
    u0 s₁ x0 s₂ w02 w12 w22 u3 w23 w13 w03 s₃ hnodup
    (mem_badSet14_iff.mp hs₁).1 (p₁.adj_start (by omega))
    (by dsimp only [x0]; rw [hmerge]; exact (p₂.adj_start (by omega)).symm)
    (q2.adj_start (by omega)) (q2.adj_step 0 (by omega)) (q2.adj_step 1 (by omega))
    (q2.adj_end (by omega)) ((q3.adj_end (by omega)).symm) ((q3.adj_step 1 (by omega)).symm)
    ((q3.adj_step 0 (by omega)).symm) ((q3.adj_start (by omega)).symm)
    ((mem_badSet14_iff.mp hs₃).1).symm
  exact (mem_badSet14_iff.mp hs₁).2.2.1 hcyc

/-- Colored-neighbor bound for `B(3)` when `|B(3)| ≥ 3`: `8 * |B(3)| ≤ |N_2(u_3)|`. -/
theorem card_badSet14_three_colored_of_ge_three {G : SimpleGraph V} [DecidableRel G.Adj]
    {col : V → Option (Fin 14)} {u : SimpleGraph.Copy (SimpleGraph.cycleGraph 14) G}
    (hcol : ∀ j : Fin 14, col (u j) = some j)
    {f : ℕ → ℕ} (hf3 : 10 ≤ f 3)
    (hcard3 : 3 ≤ (badSet14 G col u f 3 (by omega)).card) :
    8 * (badSet14 G col u f 3 (by omega)).card ≤
      (coloredNeighbors G col ⟨2, by omega⟩ (u ⟨3, by omega⟩)).card := by
  classical
  let u0 := u ⟨0, by omega⟩; let u1 := u ⟨1, by omega⟩
  let u2 := u ⟨2, by omega⟩; let u3 := u ⟨3, by omega⟩
  let U : Finset V := {u0, u1, u2}
  refine mul_card_le_coloredNeighbors_of_disjoint_ends (i := 3) (by omega) (by omega)
    (U := U) ?_ ?_
  · intro s hs
    have hgt : 10 < maxDisjointPaths G (leftLayer 7 col) 3 s u3 :=
      lt_of_le_of_lt hf3 (mem_badSet14_iff.mp hs).2.2.2.2
    obtain ⟨P, hP⟩ := (hasDisjointWellColoredPaths_iff G (leftLayer 7 col) 3 s u3 11).mp
      ((lt_maxDisjointPaths_iff (by omega)).mp hgt)
    obtain ⟨Q, hQU, hQdisj⟩ := exists_subfamily_avoiding_finset U P hP
    have h8 : 8 ≤ 11 - U.card := by
      have : U.card ≤ 3 := Finset.card_le_three; omega
    exact ⟨fun a ↦ Q (Fin.castLE h8 a), fun a ↦ hQU _, fun a b hab ↦
      hQdisj _ _ fun heq ↦ hab (Fin.ext (by simpa using congrArg Fin.val heq))⟩
  · intro sa hsa sb hsb hsab pa pb hpaU hpbU hshare
    have hnot : ¬ pa.InternallyDisjoint pb := fun h ↦
      (WellColoredPath.internallyDisjoint_iff pa pb).mp h ⟨2, by omega⟩ hshare
    obtain ⟨j, hj⟩ := WellColoredPath.exists_mergesAt_of_not_internallyDisjoint hnot
    fin_cases j
    · have h0 := ((WellColoredPath.mergesAt_iff pa pb ⟨0, by omega⟩).mp hj).2
      exact claim_i3_color0 hcol (by omega) hcard3 hsa hsb hsab pa pb h0
        (vert_ne_of_disjoint hpaU (by simp [U, u0]) ⟨0, by omega⟩)
    · rcases claim_i3_color1 hcol (by omega) hsa hsb hsab pa pb hj
          (vert_ne_of_disjoint hpaU (by simp [U, u1]) ⟨1, by omega⟩) with h | h
      · exact vert_ne_of_disjoint hpaU (by simp [U, u0]) ⟨0, by omega⟩ h
      · exact vert_ne_of_disjoint hpbU (by simp [U, u0]) ⟨0, by omega⟩ h
    · rcases claim_i3_color2 hcol (by omega) hsa hsb hsab pa pb hj
          (vert_ne_of_disjoint hpaU (by simp [U, u2]) ⟨2, by omega⟩) with h | h | h | h
      · exact vert_ne_of_disjoint hpaU (by simp [U, u0]) ⟨0, by omega⟩ h
      · exact vert_ne_of_disjoint hpbU (by simp [U, u0]) ⟨0, by omega⟩ h
      · exact vert_ne_of_disjoint hpaU (by simp [U, u1]) ⟨1, by omega⟩ h
      · exact vert_ne_of_disjoint hpbU (by simp [U, u1]) ⟨1, by omega⟩ h

/-- Whenever `B(3)` is nonempty and `f(3) ≥ 10`, `u_3` has at least `11` color-2 neighbors plus
its cycle neighbor `u_4` (color 4), so `12 ≤ deg(u_3)`. -/
lemma twelve_le_degree_u3_of_badSet14_three_nonempty {G : SimpleGraph V} [DecidableRel G.Adj]
    {col : V → Option (Fin 14)} {u : SimpleGraph.Copy (SimpleGraph.cycleGraph 14) G}
    (hcol : ∀ j : Fin 14, col (u j) = some j)
    {f : ℕ → ℕ} (hf3 : 10 ≤ f 3)
    (hne : (badSet14 G col u f 3 (by omega)).Nonempty) :
    12 ≤ G.degree (u ⟨3, by omega⟩) := by
  classical
  obtain ⟨s, hs⟩ := hne
  have hgt : 10 < maxDisjointPaths G (leftLayer 7 col) 3 s (u ⟨3, by omega⟩) :=
    lt_of_le_of_lt hf3 (mem_badSet14_iff.mp hs).2.2.2.2
  obtain ⟨P, hP⟩ := (hasDisjointWellColoredPaths_iff G (leftLayer 7 col) 3 s
    (u ⟨3, by omega⟩) 11).mp ((lt_maxDisjointPaths_iff (by omega)).mp hgt)
  have h11 : 11 ≤ (coloredNeighbors G col ⟨2, by omega⟩ (u ⟨3, by omega⟩)).card := by
    let g : Fin 11 → coloredNeighbors G col ⟨2, by omega⟩ (u ⟨3, by omega⟩) := fun a ↦
      ⟨(P a).vert ⟨2, by omega⟩, Finset.mem_filter.mpr
        ⟨(G.mem_neighborFinset _ _).mpr ((P a).adj_end (by omega)).symm,
         col_eq_of_leftLayer_eq (by omega) ((P a).color_vert ⟨2, by omega⟩)⟩⟩
    have hginj : Function.Injective g := by
      intro a b hab
      by_contra hne
      exact (WellColoredPath.internallyDisjoint_iff (P a) (P b)).mp (hP a b hne)
        ⟨2, by omega⟩ (congrArg Subtype.val hab)
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective g hginj
  have hu4_adj : u ⟨4, by omega⟩ ∈ G.neighborFinset (u ⟨3, by omega⟩) :=
    (G.mem_neighborFinset _ _).mpr
      (u.toHom.map_rel (cycleGraph_adj_succ (m := 14) (j := 3) (by omega) (by omega)))
  have hu4_not : u ⟨4, by omega⟩ ∉ coloredNeighbors G col ⟨2, by omega⟩ (u ⟨3, by omega⟩) := by
    intro h; have hc := (Finset.mem_filter.mp h).2; rw [hcol ⟨4, by omega⟩] at hc; cases hc
  have hsub : insert (u ⟨4, by omega⟩) (coloredNeighbors G col ⟨2, by omega⟩ (u ⟨3, by omega⟩)) ⊆
      G.neighborFinset (u ⟨3, by omega⟩) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hu4_adj
    · exact (Finset.mem_filter.mp hx').1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hu4_not, SimpleGraph.card_neighborFinset_eq_degree] at hcard
  omega

/-- **Repaired Lemma 8** (`lem_i3`, Section 4.3 & Appendix C of `arXiv:2304.02360`, degree-≥-16
regime): if `f(3) ≥ 10` and `16 ≤ deg(u_0)`, then `|B(3)| ≤ (1 / 8) deg(u_0)`. -/
theorem lemma_i3_of_deg_ge_sixteen {G : SimpleGraph V} [DecidableRel G.Adj]
    {col : V → Option (Fin 14)} {u : SimpleGraph.Copy (SimpleGraph.cycleGraph 14) G}
    (hcol : ∀ j : Fin 14, col (u j) = some j)
    (hdeg3 : G.degree (u ⟨3, by omega⟩) ≤ G.degree (u ⟨0, by omega⟩))
    {f : ℕ → ℕ} (hf3 : 10 ≤ f 3)
    (hdeg16 : 16 ≤ G.degree (u ⟨0, by omega⟩)) :
    ((badSet14 G col u f 3 (by omega)).card : ℝ) ≤
      (1 / 8 : ℝ) * (G.degree (u ⟨0, by omega⟩) : ℝ) := by
  by_cases hc : 3 ≤ (badSet14 G col u f 3 (by omega)).card
  · have h1 := card_badSet14_three_colored_of_ge_three hcol hf3 hc
    have h2 := (card_coloredNeighbors_le_degree G col ⟨2, by omega⟩ (u ⟨3, by omega⟩)).trans hdeg3
    have hnat : 8 * (badSet14 G col u f 3 (by omega)).card ≤ G.degree (u ⟨0, by omega⟩) :=
      h1.trans h2
    have hreal : (8 : ℝ) * ((badSet14 G col u f 3 (by omega)).card : ℝ) ≤
        (G.degree (u ⟨0, by omega⟩) : ℝ) := by exact_mod_cast hnat
    linarith
  · have hle2 : ((badSet14 G col u f 3 (by omega)).card : ℝ) ≤ 2 := by
      exact_mod_cast (show (badSet14 G col u f 3 (by omega)).card ≤ 2 by omega)
    have h16 : (16 : ℝ) ≤ (G.degree (u ⟨0, by omega⟩) : ℝ) := by exact_mod_cast hdeg16
    linarith

/-- **Sharp unconditional repair of Lemma 8** (`lem_i3`): for every graph and every degree
`deg(u_0)`, if `f(3) ≥ 10`, then `|B(3)| ≤ max 2 ((1 / 8) deg(u_0))` and
`|B(3)| ≤ (1 / 8) deg(u_0) + 1 / 2` (tight at `deg(u_0) = 12, |B(3)| = 2`). -/
theorem lemma_i3_repaired {G : SimpleGraph V} [DecidableRel G.Adj]
    {col : V → Option (Fin 14)} {u : SimpleGraph.Copy (SimpleGraph.cycleGraph 14) G}
    (hcol : ∀ j : Fin 14, col (u j) = some j)
    (hdeg3 : G.degree (u ⟨3, by omega⟩) ≤ G.degree (u ⟨0, by omega⟩))
    {f : ℕ → ℕ} (hf3 : 10 ≤ f 3) :
    ((badSet14 G col u f 3 (by omega)).card : ℝ) ≤
      max 2 ((1 / 8 : ℝ) * (G.degree (u ⟨0, by omega⟩) : ℝ)) ∧
    ((badSet14 G col u f 3 (by omega)).card : ℝ) ≤
      (1 / 8 : ℝ) * (G.degree (u ⟨0, by omega⟩) : ℝ) + 1 / 2 := by
  by_cases hc : 3 ≤ (badSet14 G col u f 3 (by omega)).card
  · have h1 := card_badSet14_three_colored_of_ge_three hcol hf3 hc
    have h2 := (card_coloredNeighbors_le_degree G col ⟨2, by omega⟩ (u ⟨3, by omega⟩)).trans hdeg3
    have hnat : 8 * (badSet14 G col u f 3 (by omega)).card ≤ G.degree (u ⟨0, by omega⟩) :=
      h1.trans h2
    have hreal : ((badSet14 G col u f 3 (by omega)).card : ℝ) ≤
        (1 / 8 : ℝ) * (G.degree (u ⟨0, by omega⟩) : ℝ) := by
      have : (8 : ℝ) * ((badSet14 G col u f 3 (by omega)).card : ℝ) ≤
          (G.degree (u ⟨0, by omega⟩) : ℝ) := by exact_mod_cast hnat
      linarith
    exact ⟨hreal.trans (le_max_right _ _), by linarith⟩
  · have hle2 : ((badSet14 G col u f 3 (by omega)).card : ℝ) ≤ 2 := by
      exact_mod_cast (show (badSet14 G col u f 3 (by omega)).card ≤ 2 by omega)
    refine ⟨hle2.trans (le_max_left _ _), ?_⟩
    by_cases hne : (badSet14 G col u f 3 (by omega)).Nonempty
    · have h12 : (12 : ℝ) ≤ (G.degree (u ⟨0, by omega⟩) : ℝ) := by
        exact_mod_cast (twelve_le_degree_u3_of_badSet14_three_nonempty hcol hf3 hne).trans hdeg3
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      have hnn : (0 : ℝ) ≤ (G.degree (u ⟨0, by omega⟩) : ℝ) := Nat.cast_nonneg _
      simp only [Finset.card_empty, Nat.cast_zero]
      linarith

end CaseThree

/-! ### Section 4.4 & Appendix D: Cases `i ∈ {4, 5, 6}` (Claims 6–8 and Lemma 9, `lem_i456`) -/

section CasesFourFiveSix

variable {V : Type*} [Fintype V]

/-- **Claim 6** (`lem_i4`, Appendix D of `arXiv:2304.02360`):
If `f(4) ≥ 5`, then `|B(4)| ≤ 1`. -/
theorem claim_lem_i4 {G : SimpleGraph V} [DecidableRel G.Adj]
    {col : V → Option (Fin 14)} {u : SimpleGraph.Copy (SimpleGraph.cycleGraph 14) G}
    (hcol : ∀ j : Fin 14, col (u j) = some j)
    {f : ℕ → ℕ} (hf4 : 5 ≤ f 4) :
    (badSet14 G col u f 4 (by omega)).card ≤ 1 := by
  classical
  by_contra hgt
  have h2 : 1 < (badSet14 G col u f 4 (by omega)).card := by omega
  obtain ⟨s₁, hs₁, s₂, hs₂, hs12⟩ := Finset.one_lt_card.mp h2
  let u0 := u ⟨0, by omega⟩; let u4 := u ⟨4, by omega⟩
  have hF1 : ({u0} : Finset V).card < maxDisjointPaths G (leftLayer 7 col) 4 s₁ u4 := by
    have hgt1 : f 4 < maxDisjointPaths G (leftLayer 7 col) 4 s₁ u4 :=
      (mem_badSet14_iff.mp hs₁).2.2.2.2
    simp only [Finset.card_singleton]; omega
  obtain ⟨p₁, hp₁⟩ := exists_wellColoredPath_disjoint_of_lt_maxDisjointPaths (by omega) hF1
  let F2 : Finset V := insert u0 p₁.internalFinset
  have hF2 : F2.card < maxDisjointPaths G (leftLayer 7 col) 4 s₂ u4 := by
    have hc : F2.card ≤ 5 := by
      have := Finset.card_insert_le u0 p₁.internalFinset; rw [p₁.card_internalFinset] at this
      exact this
    have hgt2 : f 4 < maxDisjointPaths G (leftLayer 7 col) 4 s₂ u4 :=
      (mem_badSet14_iff.mp hs₂).2.2.2.2
    omega
  obtain ⟨p₂, hp₂⟩ := exists_wellColoredPath_disjoint_of_lt_maxDisjointPaths (by omega) hF2
  have hdisj : p₁.InternallyDisjoint p₂ := by
    rw [← WellColoredPath.disjoint_internalFinset_iff]
    exact (Disjoint.mono_right (Finset.subset_insert u0 p₁.internalFinset) hp₂).symm
  have hp1_u0 : p₁.vert ⟨0, by omega⟩ ≠ u0 :=
    vert_ne_of_disjoint hp₁ (Finset.mem_singleton_self u0) ⟨0, by omega⟩
  have hp2_u0 : p₂.vert ⟨0, by omega⟩ ≠ u0 :=
    vert_ne_of_disjoint hp₂ (Finset.mem_insert_self u0 _) ⟨0, by omega⟩
  have hcyc : InCycle G 12 s₁ := inCycle_two_sources_disjoint_paths (i := 4) (by omega) hs12
    ((leftLayer_eq_some_iff (by omega)).mpr ⟨⟨0, by omega⟩, hcol _, rfl⟩)
    (leftLayer_eq_none_of_col_none (mem_badSet14_iff.mp hs₁).2.1)
    (leftLayer_eq_none_of_col_none (mem_badSet14_iff.mp hs₂).2.1)
    ((leftLayer_eq_some_iff (by omega)).mpr ⟨⟨4, by omega⟩, hcol _, rfl⟩)
    (mem_badSet14_iff.mp hs₁).1 (mem_badSet14_iff.mp hs₂).1 p₁ p₂ hdisj hp1_u0 hp2_u0
  exact (mem_badSet14_iff.mp hs₁).2.2.1 hcyc

/-- **Claim 7** (`lem_i5`, Appendix D of `arXiv:2304.02360`):
If `f(5) ≥ 5`, then `B(5) = ∅`. -/
theorem claim_lem_i5 {G : SimpleGraph V} [DecidableRel G.Adj]
    {col : V → Option (Fin 14)} {u : SimpleGraph.Copy (SimpleGraph.cycleGraph 14) G}
    (hcol : ∀ j : Fin 14, col (u j) = some j)
    {f : ℕ → ℕ} (hf5 : 5 ≤ f 5) :
    badSet14 G col u f 5 (by omega) = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro s hs
  let U : Finset V := Finset.univ.image fun j : Fin 5 ↦ u ⟨j.val, by omega⟩
  have hUcard : U.card < maxDisjointPaths G (leftLayer 7 col) 5 s (u ⟨5, by omega⟩) := by
    have hc : U.card ≤ 5 := by
      calc U.card ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_image_le
        _ = 5 := Finset.card_fin 5
    have hgt := (mem_badSet14_iff.mp hs).2.2.2.2; omega
  obtain ⟨p, hp⟩ := exists_wellColoredPath_disjoint_of_lt_maxDisjointPaths (by omega) hUcard
  have hcyc : InCycle G 12 s := inCycle_single_path_and_cycle_arc (i := 5) (by omega)
    (leftLayer_eq_none_of_col_none (mem_badSet14_iff.mp hs).2.1)
    (fun j : Fin 6 ↦ u ⟨j.val, by omega⟩)
    (fun j ↦ (leftLayer_eq_some_iff (by omega)).mpr ⟨⟨j.val, by omega⟩, hcol _, rfl⟩)
    (fun j hj ↦ u.toHom.map_rel (cycleGraph_adj_succ (m := 14) (by omega) (by omega)))
    ((mem_badSet14_iff.mp hs).1).symm p
    (fun j ↦ vert_ne_of_disjoint hp (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩) j)
  exact (mem_badSet14_iff.mp hs).2.2.1 hcyc

/-- **Claim 8** (`lem_i6`, Appendix D of `arXiv:2304.02360`):
If `f(6) ≥ 6`, then `B(6) = ∅`. -/
theorem claim_lem_i6 {G : SimpleGraph V} [DecidableRel G.Adj]
    {col : V → Option (Fin 14)} {u : SimpleGraph.Copy (SimpleGraph.cycleGraph 14) G}
    (hcol : ∀ j : Fin 14, col (u j) = some j)
    {f : ℕ → ℕ} (hf6 : 6 ≤ f 6) :
    badSet14 G col u f 6 (by omega) = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro s hs
  let U : Finset V := Finset.univ.image fun j : Fin 6 ↦ u ⟨j.val, by omega⟩
  have hUcard : U.card < maxDisjointPaths G (leftLayer 7 col) 6 s (u ⟨6, by omega⟩) := by
    have hc : U.card ≤ 6 := by
      calc U.card ≤ (Finset.univ : Finset (Fin 6)).card := Finset.card_image_le
        _ = 6 := Finset.card_fin 6
    have hgt := (mem_badSet14_iff.mp hs).2.2.2.2; omega
  obtain ⟨p, hp⟩ := exists_wellColoredPath_disjoint_of_lt_maxDisjointPaths (by omega) hUcard
  have hcyc : InCycle G 14 s := inCycle_single_path_and_cycle_arc (i := 6) (by omega)
    (leftLayer_eq_none_of_col_none (mem_badSet14_iff.mp hs).2.1)
    (fun j : Fin 7 ↦ u ⟨j.val, by omega⟩)
    (fun j ↦ (leftLayer_eq_some_iff (by omega)).mpr ⟨⟨j.val, by omega⟩, hcol _, rfl⟩)
    (fun j hj ↦ u.toHom.map_rel (cycleGraph_adj_succ (m := 14) (by omega) (by omega)))
    ((mem_badSet14_iff.mp hs).1).symm p
    (fun j ↦ vert_ne_of_disjoint hp (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩) j)
  exact (mem_badSet14_iff.mp hs).2.2.2.1 hcyc

/-- **Lemma 9** (`lem_i456`, Section 4.4 of `arXiv:2304.02360`):
Combining Claims 6–8: `f(4) ≥ 5 → |B(4)| ≤ 1`, `f(5) ≥ 5 → B(5) = ∅`, and
`f(6) ≥ 6 → B(6) = ∅`. -/
theorem lemma_i456 {G : SimpleGraph V} [DecidableRel G.Adj]
    {col : V → Option (Fin 14)} {u : SimpleGraph.Copy (SimpleGraph.cycleGraph 14) G}
    (hcol : ∀ j : Fin 14, col (u j) = some j) {f : ℕ → ℕ} :
    (5 ≤ f 4 → (badSet14 G col u f 4 (by omega)).card ≤ 1) ∧
    (5 ≤ f 5 → badSet14 G col u f 5 (by omega) = ∅) ∧
    (6 ≤ f 6 → badSet14 G col u f 6 (by omega) = ∅) :=
  ⟨claim_lem_i4 hcol, claim_lem_i5 hcol, claim_lem_i6 hcol⟩

end CasesFourFiveSix

/-! ### Proposition 1 (`prop_res_1214`) and two-sided / colored-degree bounds -/

section PropositionOne

variable {V : Type*} [Fintype V]

/-- Union of the left-half bad neighbor sets `⋃_{i=1}^6 B(i)` for `f1214`. -/
noncomputable def badUnion14Left (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : V → Option (Fin 14)) (u : SimpleGraph.Copy (SimpleGraph.cycleGraph 14) G) :
    Finset V := by
  classical
  exact badSet14 G col u f1214 1 (by omega) ∪
    badSet14 G col u f1214 2 (by omega) ∪
    badSet14 G col u f1214 3 (by omega) ∪
    badSet14 G col u f1214 4 (by omega) ∪
    badSet14 G col u f1214 5 (by omega) ∪
    badSet14 G col u f1214 6 (by omega)

lemma mem_badUnion14Left_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {col : V → Option (Fin 14)} {u : SimpleGraph.Copy (SimpleGraph.cycleGraph 14) G} {s : V} :
    s ∈ badUnion14Left G col u ↔
      s ∈ badSet14 G col u f1214 1 (by omega) ∨
      s ∈ badSet14 G col u f1214 2 (by omega) ∨
      s ∈ badSet14 G col u f1214 3 (by omega) ∨
      s ∈ badSet14 G col u f1214 4 (by omega) ∨
      s ∈ badSet14 G col u f1214 5 (by omega) ∨
      s ∈ badSet14 G col u f1214 6 (by omega) := by
  classical
  simp only [badUnion14Left, Finset.mem_union]; tauto

private lemma card_badUnion14Left_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {col : V → Option (Fin 14)} {u : SimpleGraph.Copy (SimpleGraph.cycleGraph 14) G}
    (hcol : ∀ j : Fin 14, col (u j) = some j) :
    (badUnion14Left G col u).card ≤
      (badSet14 G col u f1214 1 (by omega)).card +
      (badSet14 G col u f1214 2 (by omega)).card +
      (badSet14 G col u f1214 3 (by omega)).card +
      (badSet14 G col u f1214 4 (by omega)).card := by
  classical
  have h5 : badSet14 G col u f1214 5 (by omega) = ∅ := claim_lem_i5 hcol (by decide)
  have h6 : badSet14 G col u f1214 6 (by omega) = ∅ := claim_lem_i6 hcol (by decide)
  unfold badUnion14Left
  rw [h5, h6, Finset.union_empty, Finset.union_empty]
  have h1 := Finset.card_union_le
    (badSet14 G col u f1214 1 (by omega) ∪ badSet14 G col u f1214 2 (by omega) ∪
      badSet14 G col u f1214 3 (by omega)) (badSet14 G col u f1214 4 (by omega))
  have h2 := Finset.card_union_le
    (badSet14 G col u f1214 1 (by omega) ∪ badSet14 G col u f1214 2 (by omega))
    (badSet14 G col u f1214 3 (by omega))
  have h3 := Finset.card_union_le
    (badSet14 G col u f1214 1 (by omega)) (badSet14 G col u f1214 2 (by omega))
  omega

/-- **Proposition 1** (`prop_res_1214`, Section 4 of `arXiv:2304.02360`):
With `f(1) = 60, f(2) = f(3) = 10, f(4) = f(5) = 5, f(6) = 6`, unconditionally for every graph
and every well-colored `14`-cycle `C*` with `u_0` of maximum degree in `C*`,
`|⋃_{i=1}^6 B(i)| ≤ (35 / 72) deg(u_0) + 3`. -/
theorem prop_res_1214 {G : SimpleGraph V} [DecidableRel G.Adj]
    {col : V → Option (Fin 14)} {u : SimpleGraph.Copy (SimpleGraph.cycleGraph 14) G}
    (hcol : ∀ j : Fin 14, col (u j) = some j)
    (hmaxdeg : ∀ j : Fin 14, G.degree (u j) ≤ G.degree (u ⟨0, by omega⟩)) :
    ((badUnion14Left G col u).card : ℝ) ≤
      (35 / 72 : ℝ) * (G.degree (u ⟨0, by omega⟩) : ℝ) + 3 := by
  classical
  have h4 : ((badSet14 G col u f1214 4 (by omega)).card : ℝ) ≤ 1 := by
    exact_mod_cast claim_lem_i4 hcol (f := f1214) (by decide)
  have h2 : ((badSet14 G col u f1214 2 (by omega)).card : ℝ) ≤
      (1 / 9 : ℝ) * (G.degree (u ⟨0, by omega⟩) : ℝ) + 2 :=
    lemma_i2 hcol (hmaxdeg ⟨2, by omega⟩) (f := f1214) (by decide)
  have hunionR : ((badUnion14Left G col u).card : ℝ) ≤
      ((badSet14 G col u f1214 1 (by omega)).card : ℝ) +
      ((badSet14 G col u f1214 2 (by omega)).card : ℝ) +
      ((badSet14 G col u f1214 3 (by omega)).card : ℝ) +
      ((badSet14 G col u f1214 4 (by omega)).card : ℝ) := by
    exact_mod_cast card_badUnion14Left_le hcol
  by_cases hdeg16 : 16 ≤ G.degree (u ⟨0, by omega⟩)
  · have h1 := lemma_i1 hcol (hmaxdeg ⟨1, by omega⟩) (f := f1214) (by decide)
    have h3 := lemma_i3_of_deg_ge_sixteen hcol (hmaxdeg ⟨3, by omega⟩) (f := f1214)
      (by decide) hdeg16
    linarith
  · have h1_empty : badSet14 G col u f1214 1 (by omega) = ∅ := by
      by_contra hne
      have h60 := (card_badSet14_one_colored hcol (f := f1214) (by decide)).2
        (Finset.nonempty_iff_ne_empty.mpr hne)
      have hle := (Finset.card_erase_le (a := u ⟨0, by omega⟩)).trans
        ((card_coloredNeighbors_le_degree G col ⟨0, by omega⟩ (u ⟨1, by omega⟩)).trans
          (hmaxdeg ⟨1, by omega⟩))
      omega
    have h1R : ((badSet14 G col u f1214 1 (by omega)).card : ℝ) = 0 := by simp [h1_empty]
    have h3R := (lemma_i3_repaired hcol (hmaxdeg ⟨3, by omega⟩) (f := f1214) (by decide)).2
    by_cases h3ne : (badSet14 G col u f1214 3 (by omega)).Nonempty
    · have h12 : (12 : ℝ) ≤ (G.degree (u ⟨0, by omega⟩) : ℝ) := by
        exact_mod_cast
          (twelve_le_degree_u3_of_badSet14_three_nonempty hcol (f := f1214) (by decide) h3ne).trans
            (hmaxdeg ⟨3, by omega⟩)
      linarith
    · have h30 : ((badSet14 G col u f1214 3 (by omega)).card : ℝ) = 0 := by
        simp [Finset.not_nonempty_iff_eq_empty.mp h3ne]
      have hnn : (0 : ℝ) ≤ (G.degree (u ⟨0, by omega⟩) : ℝ) := Nat.cast_nonneg _
      linarith

/-- Colored-neighbor refinement of Proposition 1 (`prop_res_1214`), used in `C12C14Algo.lean`
to prove Theorem 2 under exact uniform `(2k + 1)`-coloring. -/
theorem prop_res_1214_colored {G : SimpleGraph V} [DecidableRel G.Adj]
    {col : V → Option (Fin 14)} {u : SimpleGraph.Copy (SimpleGraph.cycleGraph 14) G}
    (hcol : ∀ j : Fin 14, col (u j) = some j) :
    ((badUnion14Left G col u).card : ℝ) ≤
      (1 / 4 : ℝ) * ((coloredNeighbors G col ⟨0, by omega⟩ (u ⟨1, by omega⟩)).card : ℝ) +
      (1 / 9 : ℝ) * ((coloredNeighbors G col ⟨1, by omega⟩ (u ⟨2, by omega⟩)).card : ℝ) +
      (1 / 8 : ℝ) * ((coloredNeighbors G col ⟨2, by omega⟩ (u ⟨3, by omega⟩)).card : ℝ) + 5 := by
  classical
  have h4 : ((badSet14 G col u f1214 4 (by omega)).card : ℝ) ≤ 1 := by
    exact_mod_cast claim_lem_i4 hcol (f := f1214) (by decide)
  have h1 : ((badSet14 G col u f1214 1 (by omega)).card : ℝ) ≤
      (1 / 4 : ℝ) * ((coloredNeighbors G col ⟨0, by omega⟩ (u ⟨1, by omega⟩)).card : ℝ) := by
    have h := (card_badSet14_one_colored hcol (f := f1214) (by decide)).1.trans Finset.card_erase_le
    have hr : (4 : ℝ) * ((badSet14 G col u f1214 1 (by omega)).card : ℝ) ≤
        ((coloredNeighbors G col ⟨0, by omega⟩ (u ⟨1, by omega⟩)).card : ℝ) := by exact_mod_cast h
    linarith
  have h2 : ((badSet14 G col u f1214 2 (by omega)).card : ℝ) ≤
      (1 / 9 : ℝ) * ((coloredNeighbors G col ⟨1, by omega⟩ (u ⟨2, by omega⟩)).card : ℝ) + 2 := by
    have h := card_badSet14_two_colored hcol (f := f1214) (by decide)
    by_cases hc : (badSet14 G col u f1214 2 (by omega)).card ≤ 2
    · have : ((badSet14 G col u f1214 2 (by omega)).card : ℝ) ≤ 2 := by exact_mod_cast hc
      have hnn : (0 : ℝ) ≤ ((coloredNeighbors G col ⟨1, by omega⟩ (u ⟨2, by omega⟩)).card : ℝ) :=
        Nat.cast_nonneg _
      linarith
    · have hge : 2 ≤ (badSet14 G col u f1214 2 (by omega)).card := by omega
      have hr : (9 : ℝ) * (((badSet14 G col u f1214 2 (by omega)).card - 2 : ℕ) : ℝ) ≤
          ((coloredNeighbors G col ⟨1, by omega⟩ (u ⟨2, by omega⟩)).card : ℝ) := by
        exact_mod_cast h
      rw [Nat.cast_sub hge, Nat.cast_ofNat] at hr
      linarith
  have h3 : ((badSet14 G col u f1214 3 (by omega)).card : ℝ) ≤
      (1 / 8 : ℝ) * ((coloredNeighbors G col ⟨2, by omega⟩ (u ⟨3, by omega⟩)).card : ℝ) + 2 := by
    by_cases hc : 3 ≤ (badSet14 G col u f1214 3 (by omega)).card
    · have h := card_badSet14_three_colored_of_ge_three hcol (f := f1214) (by decide) hc
      have hr : (8 : ℝ) * ((badSet14 G col u f1214 3 (by omega)).card : ℝ) ≤
          ((coloredNeighbors G col ⟨2, by omega⟩ (u ⟨3, by omega⟩)).card : ℝ) := by
        exact_mod_cast h
      linarith
    · have : ((badSet14 G col u f1214 3 (by omega)).card : ℝ) ≤ 2 := by
        exact_mod_cast (show (badSet14 G col u f1214 3 (by omega)).card ≤ 2 by omega)
      have hnn : (0 : ℝ) ≤ ((coloredNeighbors G col ⟨2, by omega⟩ (u ⟨3, by omega⟩)).card : ℝ) :=
        Nat.cast_nonneg _
      linarith
  have hunionR : ((badUnion14Left G col u).card : ℝ) ≤
      ((badSet14 G col u f1214 1 (by omega)).card : ℝ) +
      ((badSet14 G col u f1214 2 (by omega)).card : ℝ) +
      ((badSet14 G col u f1214 3 (by omega)).card : ℝ) +
      ((badSet14 G col u f1214 4 (by omega)).card : ℝ) := by
    exact_mod_cast card_badUnion14Left_le hcol
  linarith

/-- Reflected `14`-cycle `u'(j) = u(-j)` fixing `u_0` and swapping left and right halves. -/
def reflectCycle14 {G : SimpleGraph V}
    (u : SimpleGraph.Copy (SimpleGraph.cycleGraph 14) G) :
    SimpleGraph.Copy (SimpleGraph.cycleGraph 14) G :=
  u.comp (cycleGraphReflect 14).toCopy

omit [Fintype V] in
lemma reflectCycle14_apply {G : SimpleGraph V}
    (u : SimpleGraph.Copy (SimpleGraph.cycleGraph 14) G) (j : Fin 14) :
    reflectCycle14 u j = u (-j) :=
  congrArg u (cycleGraphReflect_apply j)

omit [Fintype V] in
lemma reflectCycle14_wellColored {G : SimpleGraph V} {col : V → Option (Fin 14)}
    {u : SimpleGraph.Copy (SimpleGraph.cycleGraph 14) G}
    (hcol : ∀ j : Fin 14, col (u j) = some j) (j : Fin 14) :
    reflectColor (k := 7) col (reflectCycle14 u j) = some j := by
  rw [reflectColor_apply, reflectCycle14_apply, hcol (-j)]
  exact reflectColorVal_some_neg (k := 7) j

/-- Union of all bad neighbors `⋃_{i ∈ {1..13} \ {7}} B(i)` on both halves of the `14`-cycle. -/
noncomputable def badUnion14Both (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : V → Option (Fin 14)) (u : SimpleGraph.Copy (SimpleGraph.cycleGraph 14) G) :
    Finset V := by
  classical
  exact badUnion14Left G col u ∪ badUnion14Left G (reflectColor (k := 7) col) (reflectCycle14 u)

lemma mem_badUnion14Both_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {col : V → Option (Fin 14)} {u : SimpleGraph.Copy (SimpleGraph.cycleGraph 14) G} {s : V} :
    s ∈ badUnion14Both G col u ↔
      s ∈ badUnion14Left G col u ∨
      s ∈ badUnion14Left G (reflectColor (k := 7) col) (reflectCycle14 u) := by
  classical
  simp only [badUnion14Both, Finset.mem_union]

/-- Two-sided bad-neighbor bound (Section 4, line 491 of `arXiv:2304.02360`):
`|⋃_{i ∈ {1..13} \ {7}} B(i)| ≤ (35 / 36) deg(u_0) + 6`. -/
theorem prop_res_1214_both_halves {G : SimpleGraph V} [DecidableRel G.Adj]
    {col : V → Option (Fin 14)} {u : SimpleGraph.Copy (SimpleGraph.cycleGraph 14) G}
    (hcol : ∀ j : Fin 14, col (u j) = some j)
    (hmaxdeg : ∀ j : Fin 14, G.degree (u j) ≤ G.degree (u ⟨0, by omega⟩)) :
    ((badUnion14Both G col u).card : ℝ) ≤
      (35 / 36 : ℝ) * (G.degree (u ⟨0, by omega⟩) : ℝ) + 6 := by
  classical
  have hL := prop_res_1214 hcol hmaxdeg
  have hu0_eq : reflectCycle14 u ⟨0, by omega⟩ = u ⟨0, by omega⟩ := by
    rw [reflectCycle14_apply]; congr 1
  have hR := prop_res_1214 (reflectCycle14_wellColored hcol) (fun j ↦ by
    rw [reflectCycle14_apply, hu0_eq]; exact hmaxdeg (-j))
  rw [hu0_eq] at hR
  have hunion : ((badUnion14Both G col u).card : ℝ) ≤
      ((badUnion14Left G col u).card : ℝ) +
      ((badUnion14Left G (reflectColor (k := 7) col) (reflectCycle14 u)).card : ℝ) := by
    exact_mod_cast Finset.card_union_le _ _
  linarith

end PropositionOne

end Papers.arxiv_2304_02360
