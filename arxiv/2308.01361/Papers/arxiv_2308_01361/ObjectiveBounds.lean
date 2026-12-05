module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ramin Fakhimi, Hamidreza Validi,
Illya V. Hicks, Tamás Terlaky, Luis F. Zuluaga,
"On relaxations of the max k-cut problem formulations", arXiv:2308.01361 (v1),
https://arxiv.org/abs/2308.01361v1. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2308_01361.BQORelaxation
public import Papers.arxiv_2308_01361.LinearRelaxations
public import Papers.arxiv_2308_01361.SemidefiniteRelaxations

import Mathlib.Data.Finset.Card
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Sym2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Objective-Bound Hierarchy and Strict Separation of Max $k$-Cut Relaxations

Formalization of the optimal-value equivalences across the discrete max $k$-cut formulations,
nonemptiness and upper-boundedness guards for all continuous relaxation objective images, the
continuous relaxation upper-bound hierarchy synthesized across the Abstract and Sections 1–3 of
Fakhimi, Validi, Hicks, Terlaky, and Zuluaga (`arXiv:2308.01361v1`), and concrete closed-form
strict bound-separation witnesses on complete graphs $K_5$ and $K_3$ for $k = 2$, proved under
standard Lean axioms.

## Main declarations

- **Discrete optimal-value equivalences and lifted $\mathrm{BQO}$ objective images**:
  `vmiloObj_eq_bqoObj_of_mem_bqoYRelaxation`, `image_vmiloObj_vmiloFeasible_eq_bqoFeasible`,
  `image_emiloObj_emiloFeasible_eq_bqoFeasible`, `image_misdoIObj_misdoIFeasible_eq_bqoFeasible`,
  `image_misdoIIObj_misdoIIFeasible_eq_bqoFeasible`,
  `sSup_image_vmiloObj_vmiloFeasible_eq_bqoFeasible`,
  `sSup_image_emiloObj_emiloFeasible_eq_bqoFeasible`,
  `sSup_image_misdoIObj_misdoIFeasible_eq_bqoFeasible`,
  `sSup_image_misdoIIObj_misdoIIFeasible_eq_bqoFeasible`, `image_vmiloObj_bqoYRelaxation`,
  `image_emiloObj_snd_bqoZPairRelaxation`, `image_misdoIObj_snd_bqoZLift`,
  `image_misdoIIObj_snd_bqoZBarLift`, `image_misdoIIObj_misdoIIRelaxation_eq_misdoIRelaxation`.
- **Nonemptiness and boundedness guards**: `bqoYRelaxation_nonempty`, `vmiloRelaxation_nonempty`,
  `emiloRelaxation_nonempty`, `misdoIRelaxation_nonempty`, `misdoIIRelaxation_nonempty`,
  `image_vmiloObj_vmiloRelaxation_nonempty`, `image_emiloObj_emiloRelaxation_nonempty`,
  `image_misdoIObj_misdoIRelaxation_nonempty`, `image_misdoIIObj_misdoIIRelaxation_nonempty`,
  `bddAbove_image_vmiloObj_vmiloRelaxation`, `bddAbove_image_emiloObj_emiloRelaxation`,
  `bddAbove_image_misdoIObj_misdoIRelaxation`, `bddAbove_image_misdoIIObj_misdoIIRelaxation`.
- **Continuous relaxation upper-bound hierarchy**: `sSup_bqoRelaxation_le_sSup_vmiloRelaxation`,
  `sSup_bqoRelaxation_le_sSup_emiloRelaxation`, `sSup_bqoRelaxation_le_sSup_misdoIRelaxation`,
  `sSup_misdoIIRelaxation_eq_sSup_misdoIRelaxation`, `sSup_bqoRelaxation_le_sSup_misdoIIRelaxation`.
- **Closed-form relaxation optima and strict separation on $K_5$ and $K_3$ ($k = 2$)**:
  `card_edgeFinset_top_fin`, `card_edgeFinset_top_fin5`, `card_edgeFinset_top_fin3`,
  `fin5BalancedCut`, `bqoObj_partitionToBQO_fin5BalancedCut`,
  `isGreatest_bqoObj_bqoRelaxation_top_fin5_two`, `sSup_bqoRelaxation_top_fin5_two`,
  `emiloObj_emiloStrictWitness_top_fin5_two`,
  `twenty_div_three_le_sSup_emiloRelaxation_top_fin5_two`, `sSup_emiloRelaxation_top_fin5_two`,
  `sSup_vmiloRelaxation_top_fin5_two`, `misdoUniformWitness`,
  `sSup_misdoIRelaxation_top_fin_two`, `sSup_misdoIRelaxation_top_fin5_two`,
  `strict_relaxation_hierarchy_top_fin5_two`, `fin3BalancedCut`,
  `sSup_bqoRelaxation_top_fin3_two`, `misdoIObj_misdoIStrictWitnessFin3_top`,
  `nine_div_four_le_sSup_misdoIRelaxation_top_fin3_two`, `sSup_misdoIRelaxation_top_fin3_two`,
  `sSup_emiloRelaxation_top_fin3_two`, `sSup_bqoRelaxation_lt_sSup_misdoIRelaxation_top_fin3_two`,
  `strict_relaxation_separation_top_fin3_two`.

## Source correspondence

- Abstract and Section 1 (`article.tex`, lines 205–234 and
  273–287): synthesis that the continuous relaxation of $\mathrm{BQO}$ provides an upper bound at
  least as tight as the continuous relaxations of $\mathrm{MISDO\text{-}I}$ and
  $\mathrm{MISDO\text{-}II}$ and tighter than the continuous relaxations of
  $\mathrm{V\text{-}MILO}$ and $\mathrm{E\text{-}MILO}$.
- Section 2 (`article.tex`, lines 289–458): equivalence of the discrete formulations
  $\mathrm{BQO}$ (`\label{eq: maxKcut_qp}`), $\mathrm{V\text{-}MILO}$ (`\label{eq:maxKcut}`),
  $\mathrm{E\text{-}MILO}$ (`\label{eq:E-MILO}`), $\mathrm{MISDO\text{-}I}$ (`\label{eq:MI-SDO}`),
  and $\mathrm{MISDO\text{-}II}$ (`\label{remark: misdo2}`, `\label{eq:MI-SDO2}`).
- Section 3 (`\label{section: theoretical comparison}`, lines 465–934): objective-bound
  consequences of `\label{theorem: BQO vs its relxation}`,
  `\label{proposition: bqo relaxation vs milo}`, `\label{remark: optimal_obj_vmilo}`,
  `\label{proposition: bqo relaxation vs E-MILO}`, and
  `\label{proposition: bqo relaxation vs misdo}`.
-/

@[expose] public section

namespace Papers.«arxiv_2308_01361»

namespace SimpleGraph.MaxKCut

/-! ### 1. Discrete Optimal-Value Equivalences and Lifted $\mathrm{BQO}$ Objective Images -/

/-- On any point `p ∈ bqoYRelaxation G k`, `vmiloObj G w p` coincides with `bqoObj G w p.1`. -/
lemma vmiloObj_eq_bqoObj_of_mem_bqoYRelaxation {V : Type*} [Fintype V] {G : SimpleGraph V}
    (w : G.edgeSet → ℝ) {k : ℕ} {p : (V → Fin k → ℝ) × (G.edgeSet → ℝ)}
    (hp : p ∈ bqoYRelaxation G k) : vmiloObj G w p = bqoObj G w p.1 := by
  rw [vmiloObj_def, bqoObj_def]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [(mem_bqoYRelaxation_iff.mp hp).2 e]

/-- The discrete $\mathrm{V\text{-}MILO}$ and $\mathrm{BQO}$ formulations achieve the exact same
set of feasible objective values. -/
theorem image_vmiloObj_vmiloFeasible_eq_bqoFeasible {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) (k : ℕ) :
    vmiloObj G w '' vmiloFeasible G k = bqoObj G w '' bqoFeasible V k := by
  ext val; simp only [Set.mem_image]; constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.1, (mem_vmiloFeasible_iff_bqoFeasible.mp hp).1,
      (vmiloObj_eq_bqoObj_of_mem_vmiloFeasible w hp).symm⟩
  · rintro ⟨x, hx, rfl⟩
    have hp : (x, fun e : G.edgeSet ↦ 1 - edgeInner x e.1) ∈ vmiloFeasible G k :=
      mem_vmiloFeasible_iff_bqoFeasible.mpr ⟨hx, fun _ ↦ rfl⟩
    exact ⟨_, hp, vmiloObj_eq_bqoObj_of_mem_vmiloFeasible w hp⟩

/-- The discrete $\mathrm{E\text{-}MILO}$ and $\mathrm{BQO}$ formulations achieve the exact same
set of feasible objective values. -/
theorem image_emiloObj_emiloFeasible_eq_bqoFeasible {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) (k : ℕ) :
    emiloObj G w '' emiloFeasible V k = bqoObj G w '' bqoFeasible V k := by
  ext val; simp only [Set.mem_image]; constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := exists_mem_bqoFeasible_bqoZPairVec_eq_of_mem_emiloFeasible hz
    exact ⟨x, hx, (emiloObj_bqoZPairVec G w x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨bqoZPairVec x, bqoZPairVec_mem_emiloFeasible_of_mem_bqoFeasible hx,
      emiloObj_bqoZPairVec G w x⟩

/-- When `1 ≤ k`, the discrete $\mathrm{MISDO\text{-}I}$ and $\mathrm{BQO}$ formulations achieve
the exact same set of feasible objective values. -/
theorem image_misdoIObj_misdoIFeasible_eq_bqoFeasible {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    misdoIObj G w '' misdoIFeasible V k = bqoObj G w '' bqoFeasible V k := by
  ext val; simp only [Set.mem_image]; constructor
  · rintro ⟨Z, hZ, rfl⟩
    obtain ⟨x, hx, rfl⟩ := exists_mem_bqoFeasible_bqoZMatrix_eq_of_mem_misdoIFeasible hk hZ
    exact ⟨x, hx, (misdoIObj_bqoZMatrix G w x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨bqoZMatrix x, bqoZMatrix_mem_misdoIFeasible_of_mem_bqoFeasible hx,
      misdoIObj_bqoZMatrix G w x⟩

/-- When `2 ≤ k`, the discrete $\mathrm{MISDO\text{-}II}$ and $\mathrm{BQO}$ formulations achieve
the exact same set of feasible objective values. -/
theorem image_misdoIIObj_misdoIIFeasible_eq_bqoFeasible {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) {k : ℕ} (hk : 2 ≤ k) :
    misdoIIObj G w k '' misdoIIFeasible V k = bqoObj G w '' bqoFeasible V k := by
  rw [← image_misdoIObj_misdoIFeasible_eq_bqoFeasible G w (by omega : 1 ≤ k)]
  ext val; simp only [Set.mem_image]; constructor
  · rintro ⟨ZBar, hZBar, rfl⟩
    exact ⟨misdoIIToI k ZBar, (mem_misdoIFeasible_misdoIIToI_iff hk).mpr hZBar,
      misdoIObj_misdoIIToI G w hk ZBar⟩
  · rintro ⟨Z, hZ, rfl⟩
    exact ⟨misdoIToII k Z, (mem_misdoIIFeasible_misdoIToII_iff hk).mpr hZ,
      misdoIIObj_misdoIToII G w hk Z⟩

/-- Discrete $\mathrm{V\text{-}MILO}$ and $\mathrm{BQO}$ have the same optimal objective value. -/
theorem sSup_image_vmiloObj_vmiloFeasible_eq_bqoFeasible {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) (k : ℕ) :
    sSup (vmiloObj G w '' vmiloFeasible G k) = sSup (bqoObj G w '' bqoFeasible V k) := by
  rw [image_vmiloObj_vmiloFeasible_eq_bqoFeasible]

/-- Discrete $\mathrm{E\text{-}MILO}$ and $\mathrm{BQO}$ have the same optimal objective value. -/
theorem sSup_image_emiloObj_emiloFeasible_eq_bqoFeasible {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) (k : ℕ) :
    sSup (emiloObj G w '' emiloFeasible V k) = sSup (bqoObj G w '' bqoFeasible V k) := by
  rw [image_emiloObj_emiloFeasible_eq_bqoFeasible]

/-- When `1 ≤ k`, discrete $\mathrm{MISDO\text{-}I}$ and $\mathrm{BQO}$ have the same optimal
objective value. -/
theorem sSup_image_misdoIObj_misdoIFeasible_eq_bqoFeasible {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    sSup (misdoIObj G w '' misdoIFeasible V k) = sSup (bqoObj G w '' bqoFeasible V k) := by
  rw [image_misdoIObj_misdoIFeasible_eq_bqoFeasible G w hk]

/-- When `2 ≤ k`, discrete $\mathrm{MISDO\text{-}II}$ and $\mathrm{BQO}$ have the same optimal
objective value. -/
theorem sSup_image_misdoIIObj_misdoIIFeasible_eq_bqoFeasible {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) {k : ℕ} (hk : 2 ≤ k) :
    sSup (misdoIIObj G w k '' misdoIIFeasible V k) = sSup (bqoObj G w '' bqoFeasible V k) := by
  rw [image_misdoIIObj_misdoIIFeasible_eq_bqoFeasible G w hk]

/-- Evaluating `vmiloObj G w` over the lifted relaxation `bqoYRelaxation G k` yields
`bqoObj G w '' bqoRelaxation V k`. -/
theorem image_vmiloObj_bqoYRelaxation {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) (k : ℕ) :
    vmiloObj G w '' bqoYRelaxation G k = bqoObj G w '' bqoRelaxation V k := by
  ext val; simp only [Set.mem_image]; constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.1, (mem_bqoYRelaxation_iff.mp hp).1,
      (vmiloObj_eq_bqoObj_of_mem_bqoYRelaxation w hp).symm⟩
  · rintro ⟨x, hx, rfl⟩
    have hp : (x, fun e : G.edgeSet ↦ 1 - edgeInner x e.1) ∈ bqoYRelaxation G k :=
      mem_bqoYRelaxation_iff.mpr ⟨hx, fun _ ↦ rfl⟩
    exact ⟨_, hp, vmiloObj_eq_bqoObj_of_mem_bqoYRelaxation w hp⟩

/-- Evaluating `emiloObj G w` over `Prod.snd '' bqoZPairRelaxation V k` yields
`bqoObj G w '' bqoRelaxation V k`. -/
theorem image_emiloObj_snd_bqoZPairRelaxation {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) (k : ℕ) :
    emiloObj G w '' (Prod.snd '' bqoZPairRelaxation V k) = bqoObj G w '' bqoRelaxation V k := by
  rw [image_snd_bqoZPairRelaxation, ← Set.image_comp]
  ext val; simp only [Set.mem_image, Function.comp_apply, emiloObj_bqoZPairVec]

/-- Evaluating `misdoIObj G w` over `Prod.snd '' bqoZLift V k` yields
`bqoObj G w '' bqoRelaxation V k`. -/
theorem image_misdoIObj_snd_bqoZLift {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) (k : ℕ) :
    misdoIObj G w '' (Prod.snd '' bqoZLift V k) = bqoObj G w '' bqoRelaxation V k := by
  rw [image_snd_bqoZLift, ← Set.image_comp]
  ext val; simp only [Set.mem_image, Function.comp_apply, misdoIObj_bqoZMatrix]

/-- When `2 ≤ k`, evaluating `misdoIIObj G w k` over `Prod.snd '' bqoZBarLift V k` yields
`bqoObj G w '' bqoRelaxation V k`. -/
theorem image_misdoIIObj_snd_bqoZBarLift {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) {k : ℕ} (hk : 2 ≤ k) :
    misdoIIObj G w k '' (Prod.snd '' bqoZBarLift V k) = bqoObj G w '' bqoRelaxation V k := by
  rw [image_snd_bqoZBarLift, ← Set.image_comp]
  ext val; simp only [Set.mem_image, Function.comp_apply, misdoIIObj_bqoZBarMatrix G w hk]

/-- When `2 ≤ k`, `misdoIIRelaxation V k` and `misdoIRelaxation V k` achieve the exact same image
of objective values. -/
theorem image_misdoIIObj_misdoIIRelaxation_eq_misdoIRelaxation {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) {k : ℕ} (hk : 2 ≤ k) :
    misdoIIObj G w k '' misdoIIRelaxation V k = misdoIObj G w '' misdoIRelaxation V k := by
  ext val; simp only [Set.mem_image]; constructor
  · rintro ⟨ZBar, hZBar, rfl⟩
    have hinv : misdoIToII k (misdoIIToI k ZBar) = ZBar := (misdoEquiv hk).right_inv ZBar
    have hmem : misdoIIToI k ZBar ∈ misdoIRelaxation V k := by
      rwa [← mem_misdoIIRelaxation_misdoIToII_iff hk, hinv]
    exact ⟨misdoIIToI k ZBar, hmem, misdoIObj_misdoIIToI G w hk ZBar⟩
  · rintro ⟨Z, hZ, rfl⟩
    exact ⟨misdoIToII k Z, (mem_misdoIIRelaxation_misdoIToII_iff hk).mpr hZ,
      misdoIIObj_misdoIToII G w hk Z⟩

/-! ### 2. Nonemptiness and Boundedness Guards for Relaxation Objective Images -/

/-- When `1 ≤ k`, the lifted continuous relaxation `bqoYRelaxation G k` is nonempty. -/
theorem bqoYRelaxation_nonempty {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    (bqoYRelaxation G k).Nonempty := by
  obtain ⟨x, hx⟩ := bqoRelaxation_nonempty V hk
  exact ⟨(x, fun e ↦ 1 - edgeInner x e.1), mem_bqoYRelaxation_iff.mpr ⟨hx, fun _ ↦ rfl⟩⟩

/-- When `1 ≤ k`, the continuous relaxation `vmiloRelaxation G k` is nonempty. -/
theorem vmiloRelaxation_nonempty {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    (vmiloRelaxation G k).Nonempty :=
  (bqoYRelaxation_nonempty G hk).mono (bqoYRelaxation_subset_vmiloRelaxation G k)

/-- When `1 ≤ k`, the continuous relaxation `emiloRelaxation V k` is nonempty. -/
theorem emiloRelaxation_nonempty (V : Type*) {k : ℕ} (hk : 1 ≤ k) :
    (emiloRelaxation V k).Nonempty := by
  have hne : (Prod.snd '' bqoZPairRelaxation V k).Nonempty := by
    rw [image_snd_bqoZPairRelaxation]; exact (bqoRelaxation_nonempty V hk).image bqoZPairVec
  exact hne.mono (snd_image_bqoZPairRelaxation_subset_emiloRelaxation V k)

/-- When `1 ≤ k`, the continuous relaxation `misdoIRelaxation V k` is nonempty. -/
theorem misdoIRelaxation_nonempty (V : Type*) {k : ℕ} (hk : 1 ≤ k) :
    (misdoIRelaxation V k).Nonempty := by
  have hne : (Prod.snd '' bqoZLift V k).Nonempty := by
    rw [image_snd_bqoZLift]; exact (bqoRelaxation_nonempty V hk).image bqoZMatrix
  exact hne.mono (snd_image_bqoZLift_subset_misdoIRelaxation V k)

/-- When `2 ≤ k`, the continuous relaxation `misdoIIRelaxation V k` is nonempty. -/
theorem misdoIIRelaxation_nonempty (V : Type*) {k : ℕ} (hk : 2 ≤ k) :
    (misdoIIRelaxation V k).Nonempty := by
  have hne : (Prod.snd '' bqoZBarLift V k).Nonempty := by
    rw [image_snd_bqoZBarLift]; exact (bqoRelaxation_nonempty V (by omega)).image bqoZBarMatrix
  exact hne.mono (snd_image_bqoZBarLift_subset_misdoIIRelaxation hk)

/-- When `1 ≤ k`, `vmiloObj G w '' vmiloRelaxation G k` is nonempty. -/
theorem image_vmiloObj_vmiloRelaxation_nonempty {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (vmiloObj G w '' vmiloRelaxation G k).Nonempty :=
  (vmiloRelaxation_nonempty G hk).image (vmiloObj G w)

/-- When `1 ≤ k`, `emiloObj G w '' emiloRelaxation V k` is nonempty. -/
theorem image_emiloObj_emiloRelaxation_nonempty {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (emiloObj G w '' emiloRelaxation V k).Nonempty :=
  (emiloRelaxation_nonempty V hk).image (emiloObj G w)

/-- When `1 ≤ k`, `misdoIObj G w '' misdoIRelaxation V k` is nonempty. -/
theorem image_misdoIObj_misdoIRelaxation_nonempty {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (misdoIObj G w '' misdoIRelaxation V k).Nonempty :=
  (misdoIRelaxation_nonempty V hk).image (misdoIObj G w)

/-- When `2 ≤ k`, `misdoIIObj G w k '' misdoIIRelaxation V k` is nonempty. -/
theorem image_misdoIIObj_misdoIIRelaxation_nonempty {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) {k : ℕ} (hk : 2 ≤ k) :
    (misdoIIObj G w k '' misdoIIRelaxation V k).Nonempty :=
  (misdoIIRelaxation_nonempty V hk).image (misdoIIObj G w k)

private lemma mul_le_max_zero_of_mem_Icc {c t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    c * t ≤ max c 0 := by
  by_cases hc : 0 ≤ c
  · calc c * t ≤ c * 1 := mul_le_mul_of_nonneg_left ht.2 hc
      _ = max c 0 := by rw [mul_one, max_eq_left hc]
  · calc c * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc) ht.1
      _ = max c 0 := (max_eq_right (le_of_not_ge hc)).symm

private lemma one_sub_mem_Icc_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- For any finite graph `G`, edge weights `w`, and `k : ℕ`, the set of $\mathrm{V\text{-}MILO}$
objective values on `vmiloRelaxation G k` is bounded above. -/
theorem bddAbove_image_vmiloObj_vmiloRelaxation {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) (k : ℕ) :
    BddAbove (vmiloObj G w '' vmiloRelaxation G k) := by
  refine ⟨∑ e ∈ (Set.toFinite (Set.univ : Set G.edgeSet)).toFinset, max (w e) 0, ?_⟩
  rintro _ ⟨p, hp, rfl⟩; rw [vmiloObj_def]
  exact Finset.sum_le_sum fun e _ ↦
    mul_le_max_zero_of_mem_Icc ((mem_vmiloRelaxation_iff.mp hp).2.1 e)

/-- For any finite graph `G`, edge weights `w`, and `k : ℕ`, the set of $\mathrm{E\text{-}MILO}$
objective values on `emiloRelaxation V k` is bounded above. -/
theorem bddAbove_image_emiloObj_emiloRelaxation {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) (k : ℕ) :
    BddAbove (emiloObj G w '' emiloRelaxation V k) := by
  refine ⟨∑ e ∈ (Set.toFinite (Set.univ : Set G.edgeSet)).toFinset, max (w e) 0, ?_⟩
  rintro _ ⟨z, hz, rfl⟩; rw [emiloObj_def]
  exact Finset.sum_le_sum fun e _ ↦ mul_le_max_zero_of_mem_Icc
    (one_sub_mem_Icc_of_mem_Icc ((mem_emiloRelaxation_iff.mp hz).1 (edgeToOffDiag e)))

/-- For any finite graph `G`, edge weights `w`, and `k : ℕ`, the set of $\mathrm{MISDO\text{-}I}$
objective values on `misdoIRelaxation V k` is bounded above. -/
theorem bddAbove_image_misdoIObj_misdoIRelaxation {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) (k : ℕ) :
    BddAbove (misdoIObj G w '' misdoIRelaxation V k) := by
  refine ⟨∑ e ∈ (Set.toFinite (Set.univ : Set G.edgeSet)).toFinset, max (w e) 0, ?_⟩
  rintro _ ⟨Z, hZ, rfl⟩
  have hIcc := (mem_misdoIRelaxation_iff.mp hZ).1
  rw [misdoIObj_def]
  refine Finset.sum_le_sum fun ⟨e, _⟩ _ ↦ mul_le_max_zero_of_mem_Icc
    (one_sub_mem_Icc_of_mem_Icc ?_)
  induction e using Sym2.ind with
  | _ u v =>
    rw [symmEdgeEntry_mk]
    exact ⟨by linarith [(hIcc u v).1, (hIcc v u).1], by linarith [(hIcc u v).2, (hIcc v u).2]⟩

/-- For any finite graph `G`, edge weights `w`, and `2 ≤ k`, the set of $\mathrm{MISDO\text{-}II}$
objective values on `misdoIIRelaxation V k` is bounded above. -/
theorem bddAbove_image_misdoIIObj_misdoIIRelaxation {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) {k : ℕ} (hk : 2 ≤ k) :
    BddAbove (misdoIIObj G w k '' misdoIIRelaxation V k) := by
  rw [image_misdoIIObj_misdoIIRelaxation_eq_misdoIRelaxation G w hk]
  exact bddAbove_image_misdoIObj_misdoIRelaxation G w k

/-! ### 3. Continuous Relaxation Upper-Bound Hierarchy -/

/-- When `1 ≤ k`, the optimal value of `bqoRelaxation V k` is at most that of
`vmiloRelaxation G k`. -/
theorem sSup_bqoRelaxation_le_sSup_vmiloRelaxation {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    sSup (bqoObj G w '' bqoRelaxation V k) ≤ sSup (vmiloObj G w '' vmiloRelaxation G k) := by
  rw [← image_vmiloObj_bqoYRelaxation G w k]
  exact csSup_le_csSup (bddAbove_image_vmiloObj_vmiloRelaxation G w k)
    ((bqoYRelaxation_nonempty G hk).image _)
    (Set.image_mono (bqoYRelaxation_subset_vmiloRelaxation G k))

/-- When `1 ≤ k`, the optimal value of `bqoRelaxation V k` is at most that of
`emiloRelaxation V k`. -/
theorem sSup_bqoRelaxation_le_sSup_emiloRelaxation {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    sSup (bqoObj G w '' bqoRelaxation V k) ≤ sSup (emiloObj G w '' emiloRelaxation V k) := by
  have hne : (Prod.snd '' bqoZPairRelaxation V k).Nonempty := by
    rw [image_snd_bqoZPairRelaxation]; exact (bqoRelaxation_nonempty V hk).image bqoZPairVec
  rw [← image_emiloObj_snd_bqoZPairRelaxation G w k]
  exact csSup_le_csSup (bddAbove_image_emiloObj_emiloRelaxation G w k) (hne.image _)
    (Set.image_mono (snd_image_bqoZPairRelaxation_subset_emiloRelaxation V k))

/-- When `1 ≤ k`, the optimal value of `bqoRelaxation V k` is at most that of
`misdoIRelaxation V k`. -/
theorem sSup_bqoRelaxation_le_sSup_misdoIRelaxation {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    sSup (bqoObj G w '' bqoRelaxation V k) ≤ sSup (misdoIObj G w '' misdoIRelaxation V k) := by
  have hne : (Prod.snd '' bqoZLift V k).Nonempty := by
    rw [image_snd_bqoZLift]; exact (bqoRelaxation_nonempty V hk).image bqoZMatrix
  rw [← image_misdoIObj_snd_bqoZLift G w k]
  exact csSup_le_csSup (bddAbove_image_misdoIObj_misdoIRelaxation G w k) (hne.image _)
    (Set.image_mono (snd_image_bqoZLift_subset_misdoIRelaxation V k))

/-- When `2 ≤ k`, `misdoIIRelaxation V k` and `misdoIRelaxation V k` have identical optimal
objective values. -/
theorem sSup_misdoIIRelaxation_eq_sSup_misdoIRelaxation {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) {k : ℕ} (hk : 2 ≤ k) :
    sSup (misdoIIObj G w k '' misdoIIRelaxation V k) =
      sSup (misdoIObj G w '' misdoIRelaxation V k) := by
  rw [image_misdoIIObj_misdoIIRelaxation_eq_misdoIRelaxation G w hk]

/-- When `2 ≤ k`, the optimal value of `bqoRelaxation V k` is at most that of
`misdoIIRelaxation V k`. -/
theorem sSup_bqoRelaxation_le_sSup_misdoIIRelaxation {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) {k : ℕ} (hk : 2 ≤ k) :
    sSup (bqoObj G w '' bqoRelaxation V k) ≤
      sSup (misdoIIObj G w k '' misdoIIRelaxation V k) := by
  rw [sSup_misdoIIRelaxation_eq_sSup_misdoIRelaxation G w hk]
  exact sSup_bqoRelaxation_le_sSup_misdoIRelaxation G w (by omega)

/-! ### 4. Complete-Graph Closed-Form Optima and Strict Separation Witnesses -/

private noncomputable def offDiagVal {V : Type*} (f : OffDiagSym2 V → ℝ) (u v : V) : ℝ := by
  classical exact if h : u ≠ v then f (offDiagMk h) else 0
private lemma offDiagVal_of_ne {V : Type*} (f : OffDiagSym2 V → ℝ) {u v : V} (h : u ≠ v) :
    offDiagVal f u v = f (offDiagMk h) := by classical simp [offDiagVal, h]
private lemma offDiagVal_self {V : Type*} (f : OffDiagSym2 V → ℝ) (u : V) :
    offDiagVal f u u = 0 := by classical simp [offDiagVal]
private lemma offDiagVal_swap {V : Type*} (f : OffDiagSym2 V → ℝ) (u v : V) :
    offDiagVal f v u = offDiagVal f u v := by
  by_cases h : u = v
  · subst h; rfl
  · rw [offDiagVal_of_ne f (Ne.symm h), offDiagVal_of_ne f h, offDiagMk_swap h]

private lemma two_mul_choose_two_succ_nat (m : ℕ) : 2 * (m + 1).choose 2 = m * (m + 1) := by
  induction m with
  | zero => rfl
  | succ k ih => rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]; ring

private lemma two_mul_choose_two_cast (n : ℕ) :
    2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    have hc : 2 * (((m + 1).choose 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) + 1) := by
      exact_mod_cast two_mul_choose_two_succ_nat m
    rw [hc]; push_cast; ring

private def topEdgeSetEquivOffDiag (V : Type*) :
    (⊤ : SimpleGraph V).edgeSet ≃ OffDiagSym2 V where
  toFun := edgeToOffDiag
  invFun p := ⟨p.1, by
    rcases p with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      exact (⊤ : SimpleGraph V).mem_edgeSet.mpr
        (show (⊤ : SimpleGraph V).Adj u v from Sym2.mk_isDiag_iff.not.mp hs)⟩
  left_inv _ := Subtype.ext (edgeToOffDiag_coe _)
  right_inv _ := Subtype.ext (edgeToOffDiag_coe _)

private def offDiagInFinsetEquivLt {n : ℕ} (Q : Finset (Fin n)) :
    {p : OffDiagSym2 (Fin n) // ∀ v ∈ p.1, v ∈ Q} ≃
      {p : Fin n × Fin n // p.1 ∈ Q ∧ p.2 ∈ Q ∧ p.1 < p.2} where
  toFun e := ⟨(e.1.1.inf, e.1.1.sup), by
    rcases e with ⟨⟨s, hs⟩, hQ⟩; induction s using Sym2.ind with
    | _ i j =>
      have hi : i ∈ Q := hQ i (Sym2.mem_mk_left i j)
      have hj : j ∈ Q := hQ j (Sym2.mem_mk_right i j)
      rcases lt_or_gt_of_ne (Sym2.mk_isDiag_iff.not.mp hs) with hlt | hgt
      · simpa only [Sym2.inf_mk, Sym2.sup_mk, inf_eq_left.mpr hlt.le, sup_eq_right.mpr hlt.le]
          using ⟨hi, hj, hlt⟩
      · simpa only [Sym2.inf_mk, Sym2.sup_mk, inf_eq_right.mpr hgt.le, sup_eq_left.mpr hgt.le]
          using ⟨hj, hi, hgt⟩⟩
  invFun p := ⟨offDiagMk p.2.2.2.ne, fun w hw ↦ by
    rw [offDiagMk_val] at hw
    rcases Sym2.mem_iff.mp hw with rfl | rfl <;> [exact p.2.1; exact p.2.2.1]⟩
  left_inv e := Subtype.ext (Subtype.ext ((Sym2.sortEquiv (α := Fin n)).left_inv e.1.1))
  right_inv := fun ⟨⟨_, _⟩, _, _, hij⟩ ↦
    Subtype.ext (Prod.ext (by simp [hij.le]) (by simp [hij.le]))

private lemma two_mul_finsum_offDiagInFinset_eq {n : ℕ} (Q : Finset (Fin n))
    (f : OffDiagSym2 (Fin n) → ℝ) :
    2 * (∑ᶠ e : {p : OffDiagSym2 (Fin n) // ∀ v ∈ p.1, v ∈ Q}, f e.1) =
      ∑ u ∈ Q, ∑ v ∈ Q, offDiagVal f u v := by
  let eqv := offDiagInFinsetEquivLt Q
  let _ : Fintype {p : OffDiagSym2 (Fin n) // ∀ v ∈ p.1, v ∈ Q} := Fintype.ofEquiv _ eqv.symm
  rw [finsum_eq_sum_of_fintype, ← eqv.symm.sum_comp (fun e ↦ f e.1)]
  have hlt_sum : (∑ p : {p : Fin n × Fin n // p.1 ∈ Q ∧ p.2 ∈ Q ∧ p.1 < p.2}, f (eqv.symm p).1) =
      ∑ u ∈ Q, ∑ v ∈ Q, if u < v then offDiagVal f u v else 0 := by
    calc (∑ p : {p : Fin n × Fin n // p.1 ∈ Q ∧ p.2 ∈ Q ∧ p.1 < p.2}, f (eqv.symm p).1)
      _ = ∑ p : {p : Fin n × Fin n // p.1 ∈ Q ∧ p.2 ∈ Q ∧ p.1 < p.2}, offDiagVal f p.1.1 p.1.2 :=
          Finset.sum_congr rfl fun p _ ↦ (offDiagVal_of_ne f p.2.2.2.ne).symm
      _ = ∑ p ∈ (Q ×ˢ Q).filter (fun p : Fin n × Fin n ↦ p.1 < p.2), offDiagVal f p.1 p.2 :=
          (Finset.sum_subtype ((Q ×ˢ Q).filter fun p : Fin n × Fin n ↦ p.1 < p.2)
            (fun p ↦ by simp [and_assoc]) (fun p ↦ offDiagVal f p.1 p.2)).symm
      _ = ∑ u ∈ Q, ∑ v ∈ Q, if u < v then offDiagVal f u v else 0 := by
          rw [Finset.sum_filter, ← Finset.sum_product']
  have hswap : (∑ u ∈ Q, ∑ v ∈ Q, if v < u then offDiagVal f u v else 0) =
      ∑ u ∈ Q, ∑ v ∈ Q, if u < v then offDiagVal f u v else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
      by_cases h : u < v
      · rw [ite_eq_left h, ite_eq_left h, offDiagVal_swap]
      · rw [ite_eq_right h, ite_eq_right h]
  calc 2 * ∑ x : {p : Fin n × Fin n // p.1 ∈ Q ∧ p.2 ∈ Q ∧ p.1 < p.2}, f (eqv.symm x).1
    _ = (∑ u ∈ Q, ∑ v ∈ Q, if u < v then offDiagVal f u v else 0) +
          ∑ u ∈ Q, ∑ v ∈ Q, if v < u then offDiagVal f u v else 0 := by
        rw [two_mul, hlt_sum, hswap]
    _ = ∑ u ∈ Q, ∑ v ∈ Q, offDiagVal f u v := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ ↦ ?_
        rcases lt_trichotomy u v with huv | rfl | hvu
        · rw [ite_eq_left huv, ite_eq_right (asymm huv), add_zero]
        · rw [ite_eq_right (lt_irrefl u), add_zero, offDiagVal_self]
        · rw [ite_eq_right (asymm hvu), ite_eq_left hvu, zero_add]

private lemma two_mul_sum_top_edgeSet_eq {n : ℕ} (f : OffDiagSym2 (Fin n) → ℝ) :
    2 * (∑ e ∈ (Set.toFinite (Set.univ : Set (⊤ : SimpleGraph (Fin n)).edgeSet)).toFinset,
        f (edgeToOffDiag e)) = ∑ u : Fin n, ∑ v : Fin n, offDiagVal f u v := by
  classical
  let eqvUniv : OffDiagSym2 (Fin n) ≃
      {p : OffDiagSym2 (Fin n) // ∀ v ∈ p.1, v ∈ (Finset.univ : Finset (Fin n))} :=
    ⟨fun e ↦ ⟨e, fun _ _ ↦ Finset.mem_univ _⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eqv := ((topEdgeSetEquivOffDiag (Fin n)).trans eqvUniv).trans
    (offDiagInFinsetEquivLt Finset.univ)
  let _ : Fintype (⊤ : SimpleGraph (Fin n)).edgeSet := Fintype.ofEquiv _ eqv.symm
  let _ : Fintype {p : OffDiagSym2 (Fin n) // ∀ v ∈ p.1, v ∈ (Finset.univ : Finset (Fin n))} :=
    Fintype.ofEquiv _ (offDiagInFinsetEquivLt Finset.univ).symm
  have hfin : (Set.toFinite (Set.univ : Set (⊤ : SimpleGraph (Fin n)).edgeSet)).toFinset =
      Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun x ↦ (Set.toFinite _).mem_toFinset.mpr (Set.mem_univ x)
  rw [hfin, ← two_mul_finsum_offDiagInFinset_eq Finset.univ f, finsum_eq_sum_of_fintype]; congr 1
  exact ((topEdgeSetEquivOffDiag (Fin n)).trans eqvUniv).sum_comp (fun e ↦ f e.1)

/-- The edge Finset of the complete simple graph on `Fin n` has cardinality `n.choose 2`. -/
theorem card_edgeFinset_top_fin (n : ℕ) :
    (Set.toFinite (Set.univ : Set (⊤ : SimpleGraph (Fin n)).edgeSet)).toFinset.card =
      n.choose 2 := by
  have hsum := two_mul_sum_top_edgeSet_eq (n := n) (fun _ ↦ 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  have hrhs : (∑ u : Fin n, ∑ v : Fin n, offDiagVal (fun _ ↦ (1 : ℝ)) u v) =
      2 * (n.choose 2 : ℝ) := by
    rw [two_mul_choose_two_cast]; cases n with
    | zero => simp
    | succ m =>
      have hinner : ∀ u : Fin (m + 1),
          (∑ v : Fin (m + 1), offDiagVal (fun _ ↦ (1 : ℝ)) u v) = m := fun u ↦ by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u), offDiagVal_self, zero_add]
        have h1 : ∀ v ∈ (Finset.univ : Finset (Fin (m + 1))).erase u,
            offDiagVal (fun _ ↦ (1 : ℝ)) u v = 1 := fun v hv ↦
          offDiagVal_of_ne _ (Finset.mem_erase.mp hv).1.symm
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcard := Finset.card_erase_add_one (Finset.mem_univ u)
        rw [Finset.card_univ, Fintype.card_fin] at hcard
        exact_mod_cast Nat.add_right_cancel hcard
      simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
  have heq : ((Set.toFinite (Set.univ : Set (⊤ : SimpleGraph (Fin n)).edgeSet)).toFinset.card :
      ℝ) = (n.choose 2 : ℝ) := by linarith
  exact_mod_cast heq

/-- The complete graph $K_5$ on `Fin 5` has `10` edges. -/
theorem card_edgeFinset_top_fin5 :
    (Set.toFinite (Set.univ : Set (⊤ : SimpleGraph (Fin 5)).edgeSet)).toFinset.card = 10 := by
  rw [card_edgeFinset_top_fin]; decide

/-- The complete graph $K_3$ on `Fin 3` has `3` edges. -/
theorem card_edgeFinset_top_fin3 :
    (Set.toFinite (Set.univ : Set (⊤ : SimpleGraph (Fin 3)).edgeSet)).toFinset.card = 3 := by
  rw [card_edgeFinset_top_fin]; decide

private lemma eq_zero_or_eq_one_fin2 (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases (by omega : x.1 = 0 ∨ x.1 = 1) with h | h <;> [exact Or.inl (Fin.ext h);
    exact Or.inr (Fin.ext h)]

private lemma maxKCutWeight_top_fin_two {n : ℕ} (c : Fin n → Fin 2) :
    maxKCutWeight (⊤ : SimpleGraph (Fin n)) (fun _ ↦ 1) c =
      ((Finset.univ.filter fun u : Fin n ↦ c u = 0).card : ℝ) *
        ((n : ℝ) - ((Finset.univ.filter fun u : Fin n ↦ c u = 0).card : ℝ)) := by
  let S₀ : Finset (Fin n) := Finset.univ.filter fun u ↦ c u = 0
  let S₁ : Finset (Fin n) := Finset.univ.filter fun u ↦ c u ≠ 0
  have hS₁ : (S₁.card : ℝ) = (n : ℝ) - (S₀.card : ℝ) := by
    have hcard := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin n)) (fun u ↦ c u = 0) (fun _ ↦ (1 : ℝ))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at hcard
    change (S₀.card : ℝ) + (S₁.card : ℝ) = n at hcard; linarith
  have h2 := two_mul_sum_top_edgeSet_eq (n := n) (fun p ↦ partitionCutInd c p.1)
  have hlhs : (∑ e ∈ (Set.toFinite (Set.univ : Set (⊤ : SimpleGraph (Fin n)).edgeSet)).toFinset,
        partitionCutInd c (edgeToOffDiag e).1) =
      maxKCutWeight (⊤ : SimpleGraph (Fin n)) (fun _ ↦ 1) c := by
    rw [maxKCutWeight_def]; exact Finset.sum_congr rfl fun e _ ↦ by rw [edgeToOffDiag_coe, one_mul]
  rw [hlhs] at h2
  have hterm : ∀ u v : Fin n, offDiagVal (fun p ↦ partitionCutInd c p.1) u v =
      if c u ≠ c v then (1 : ℝ) else 0 := fun u v ↦ by
    by_cases huv : u = v
    · subst huv; rw [offDiagVal_self]; simp
    · rw [offDiagVal_of_ne _ huv, offDiagMk_val, partitionCutInd_mk]
  simp_rw [hterm] at h2
  have hrow : ∀ u : Fin n, (∑ v : Fin n, if c u ≠ c v then (1 : ℝ) else 0) =
      if c u = 0 then (S₁.card : ℝ) else (S₀.card : ℝ) := fun u ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rcases eq_zero_or_eq_one_fin2 (c u) with h0 | h1
    · rw [ite_eq_left h0]; congr 2; ext v; simp [S₁, h0, eq_comm]
    · rw [ite_eq_right (by rw [h1]; decide)]; congr 2; ext v
      rw [Finset.mem_filter, Finset.mem_filter, h1]
      rcases eq_zero_or_eq_one_fin2 (c v) with hv0 | hv1 <;> [rw [hv0]; rw [hv1]] <;> simp
  simp_rw [hrow] at h2
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : Fin n ↦ c u = 0)] at h2
  have hs0 : (∑ x ∈ S₀, if c x = 0 then (S₁.card : ℝ) else (S₀.card : ℝ)) =
      (S₀.card : ℝ) * (S₁.card : ℝ) := by
    rw [Finset.sum_congr rfl fun u hu ↦ ite_eq_left (Finset.mem_filter.mp hu).2,
      Finset.sum_const, nsmul_eq_mul]
  have hs1 : (∑ x ∈ S₁, if c x = 0 then (S₁.card : ℝ) else (S₀.card : ℝ)) =
      (S₁.card : ℝ) * (S₀.card : ℝ) := by
    rw [Finset.sum_congr rfl fun u hu ↦ ite_eq_right (Finset.mem_filter.mp hu).2,
      Finset.sum_const, nsmul_eq_mul]
  change 2 * maxKCutWeight (⊤ : SimpleGraph (Fin n)) (fun _ ↦ 1) c =
      (∑ x ∈ S₀, _) + ∑ x ∈ S₁, _ at h2
  rw [hs0, hs1, hS₁] at h2
  change maxKCutWeight (⊤ : SimpleGraph (Fin n)) (fun _ ↦ 1) c =
      (S₀.card : ℝ) * ((n : ℝ) - (S₀.card : ℝ))
  linarith

/-- Balanced 2-partition of `Fin 5` assigning `{0, 1, 2}` to part `0` and `{3, 4}` to part `1`. -/
def fin5BalancedCut (i : Fin 5) : Fin 2 := if i.1 < 3 then 0 else 1
lemma fin5BalancedCut_def :
    fin5BalancedCut = fun i : Fin 5 ↦ if i.1 < 3 then (0 : Fin 2) else 1 := rfl
@[simp, grind =] lemma fin5BalancedCut_apply (i : Fin 5) :
    fin5BalancedCut i = if i.1 < 3 then 0 else 1 := rfl

/-- Balanced 2-partition of `Fin 3` assigning `{0, 1}` to part `0` and `{2}` to part `1`. -/
def fin3BalancedCut (i : Fin 3) : Fin 2 := if i.1 < 2 then 0 else 1
lemma fin3BalancedCut_def :
    fin3BalancedCut = fun i : Fin 3 ↦ if i.1 < 2 then (0 : Fin 2) else 1 := rfl
@[simp, grind =] lemma fin3BalancedCut_apply (i : Fin 3) :
    fin3BalancedCut i = if i.1 < 2 then 0 else 1 := rfl

/-- `fin5BalancedCut` cuts `6` edges on the unweighted complete graph $K_5$. -/
theorem bqoObj_partitionToBQO_fin5BalancedCut :
    bqoObj (⊤ : SimpleGraph (Fin 5)) (fun _ ↦ 1) (partitionToBQO fin5BalancedCut) = 6 := by
  rw [bqoObj_partitionToBQO_eq_maxKCutWeight, maxKCutWeight_top_fin_two]
  have hcard : (Finset.univ.filter fun u : Fin 5 ↦ fin5BalancedCut u = 0).card = 3 := by decide
  rw [hcard]; norm_num

/-- The greatest $\mathrm{BQO}$ continuous-relaxation objective value on unweighted $K_5$ for
$k = 2$ equals `6`. -/
theorem isGreatest_bqoObj_bqoRelaxation_top_fin5_two :
    IsGreatest (bqoObj (⊤ : SimpleGraph (Fin 5)) (fun _ ↦ 1) '' bqoRelaxation (Fin 5) 2) 6 := by
  rw [isGreatest_bqoObj_bqoRelaxation_iff_bqoFeasible,
    image_bqoObj_bqoFeasible_eq_range_maxKCutWeight]
  refine ⟨⟨fin5BalancedCut, by
    rw [← bqoObj_partitionToBQO_eq_maxKCutWeight, bqoObj_partitionToBQO_fin5BalancedCut]⟩, ?_⟩
  rintro _ ⟨c, rfl⟩; rw [maxKCutWeight_top_fin_two]
  let a := (Finset.univ.filter fun u : Fin 5 ↦ c u = 0).card
  have ha_le : a ≤ 5 := (Finset.card_filter_le Finset.univ _).trans (by simp)
  change (a : ℝ) * ((5 : ℕ) - (a : ℝ)) ≤ 6
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5) with
    h | h | h | h | h | h <;> rw [h] <;> norm_num

/-- On unweighted $K_5$ with $k = 2$, the optimal value of `bqoRelaxation (Fin 5) 2` is `6`. -/
theorem sSup_bqoRelaxation_top_fin5_two :
    sSup (bqoObj (⊤ : SimpleGraph (Fin 5)) (fun _ ↦ 1) '' bqoRelaxation (Fin 5) 2) = 6 :=
  isGreatest_bqoObj_bqoRelaxation_top_fin5_two.csSup_eq

/-- On unweighted $K_3$ with $k = 2$, the optimal value of `bqoRelaxation (Fin 3) 2` is `2`. -/
theorem sSup_bqoRelaxation_top_fin3_two :
    sSup (bqoObj (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1) '' bqoRelaxation (Fin 3) 2) = 2 := by
  suffices hG :
      IsGreatest (bqoObj (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1) '' bqoRelaxation (Fin 3) 2) 2 from
    hG.csSup_eq
  rw [isGreatest_bqoObj_bqoRelaxation_iff_bqoFeasible,
    image_bqoObj_bqoFeasible_eq_range_maxKCutWeight]
  refine ⟨⟨fin3BalancedCut, ?_⟩, ?_⟩
  · rw [maxKCutWeight_top_fin_two]
    have hcard : (Finset.univ.filter fun u : Fin 3 ↦ fin3BalancedCut u = 0).card = 2 := by decide
    rw [hcard]; norm_num
  · rintro _ ⟨c, rfl⟩; rw [maxKCutWeight_top_fin_two]
    let a := (Finset.univ.filter fun u : Fin 3 ↦ c u = 0).card
    have ha_le : a ≤ 3 := (Finset.card_filter_le Finset.univ _).trans (by simp)
    change (a : ℝ) * ((3 : ℕ) - (a : ℝ)) ≤ 2
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with h | h | h | h <;> rw [h] <;> norm_num

/-- On unweighted $K_5$ with $k = 2$, `emiloStrictWitness (Fin 5) 2` achieves objective value
`20 / 3`. -/
theorem emiloObj_emiloStrictWitness_top_fin5_two :
    emiloObj (⊤ : SimpleGraph (Fin 5)) (fun _ ↦ 1) (emiloStrictWitness (Fin 5) 2) = 20 / 3 := by
  rw [emiloObj_def]
  simp only [emiloStrictWitness_apply, one_mul, Finset.sum_const, card_edgeFinset_top_fin5,
    nsmul_eq_mul]; norm_num

/-- On unweighted $K_5$ with $k = 2$, the optimal value of `emiloRelaxation (Fin 5) 2` is at least
`20 / 3`. -/
theorem twenty_div_three_le_sSup_emiloRelaxation_top_fin5_two :
    20 / 3 ≤
      sSup (emiloObj (⊤ : SimpleGraph (Fin 5)) (fun _ ↦ 1) '' emiloRelaxation (Fin 5) 2) := by
  rw [← emiloObj_emiloStrictWitness_top_fin5_two]
  exact le_csSup (bddAbove_image_emiloObj_emiloRelaxation _ _ 2)
    ⟨_, emiloStrictWitness_mem_emiloRelaxation (Fin 5) (by decide : 2 ≤ 2), rfl⟩

private lemma card_powersetCard_three_filter_pair_fin5 {u v : Fin 5} (huv : u ≠ v) :
    (((Finset.univ : Finset (Fin 5)).powersetCard 3).filter fun Q ↦ u ∈ Q ∧ v ∈ Q).card = 3 := by
  let R : Finset (Fin 5) := (Finset.univ.erase u).erase v
  have hRcard : R.card = 3 := by
    have h1 := Finset.card_erase_of_mem (Finset.mem_univ u)
    have h2 := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)
    rw [Finset.card_univ, Fintype.card_fin] at h1; change R.card = _ at h2; rw [h2, h1]
  have hinj : Set.InjOn (fun w : Fin 5 ↦ ({u, v, w} : Finset (Fin 5))) R := by
    intro w₁ hw₁ w₂ _ heq; dsimp only at heq
    have hw₁v : w₁ ≠ v := (Finset.mem_erase.mp hw₁).1
    have hw₁u : w₁ ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw₁).2).1
    have hmem : w₁ ∈ ({u, v, w₂} : Finset (Fin 5)) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact False.elim (hw₁u rfl)
    · exact False.elim (hw₁v rfl)
    · rfl
  have himg : R.image (fun w ↦ ({u, v, w} : Finset (Fin 5))) =
      ((Finset.univ : Finset (Fin 5)).powersetCard 3).filter (fun Q ↦ u ∈ Q ∧ v ∈ Q) := by
    ext Q; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]; constructor
    · rintro ⟨w, hw, rfl⟩
      have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
      have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
      refine ⟨?_, by simp, by simp⟩
      rw [Finset.card_insert_of_notMem (by simp [huv, hwu.symm]),
        Finset.card_insert_of_notMem (by simp [hwv.symm]), Finset.card_singleton]
    · rintro ⟨hQcard, huQ, hvQ⟩
      have hv_erase : v ∈ Q.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvQ⟩
      have hcard1 : ((Q.erase u).erase v).card = 1 := by
        have c1 := Finset.card_erase_of_mem huQ; have c2 := Finset.card_erase_of_mem hv_erase; omega
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard1
      have hw_mem : w ∈ (Q.erase u).erase v := hw_eq ▸ Finset.mem_singleton_self w
      have hwv : w ≠ v := (Finset.mem_erase.mp hw_mem).1
      have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw_mem).2).1
      refine ⟨w, Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩⟩, ?_⟩
      rw [show ({u, v, w} : Finset (Fin 5)) = insert u (insert v ((Q.erase u).erase v)) by
        rw [hw_eq], Finset.insert_erase hv_erase, Finset.insert_erase huQ]
  rw [← himg, Finset.card_image_of_injOn hinj, hRcard]

/-- On unweighted $K_5$ with $k = 2$, the optimal value of `emiloRelaxation (Fin 5) 2` equals
`20 / 3`. -/
theorem sSup_emiloRelaxation_top_fin5_two :
    sSup (emiloObj (⊤ : SimpleGraph (Fin 5)) (fun _ ↦ 1) '' emiloRelaxation (Fin 5) 2) =
      20 / 3 := by
  refine le_antisymm (csSup_le (image_emiloObj_emiloRelaxation_nonempty _ _ (by decide : 1 ≤ 2)) ?_)
    twenty_div_three_le_sSup_emiloRelaxation_top_fin5_two
  rintro _ ⟨z, hz, rfl⟩
  have hcliq := (mem_emiloRelaxation_iff.mp hz).2.2
  let P3 : Finset (Finset (Fin 5)) := (Finset.univ : Finset (Fin 5)).powersetCard 3
  have hP3card : P3.card = 10 := by decide
  have h20 : (20 : ℝ) ≤ ∑ Q ∈ P3, ∑ u ∈ Q, ∑ v ∈ Q, offDiagVal z u v := by
    calc (20 : ℝ) = ∑ _ ∈ P3, (2 : ℝ) := by simp [hP3card]; norm_num
      _ ≤ ∑ Q ∈ P3, (∑ u ∈ Q, ∑ v ∈ Q, offDiagVal z u v) :=
          Finset.sum_le_sum fun Q hQ ↦ by
            rw [← two_mul_finsum_offDiagInFinset_eq Q z]
            linarith [hcliq Q (Finset.mem_powersetCard.mp hQ).2]
  have hdouble : (∑ Q ∈ P3, ∑ u ∈ Q, ∑ v ∈ Q, offDiagVal z u v) =
      3 * (∑ u : Fin 5, ∑ v : Fin 5, offDiagVal z u v) := by
    have hexp : ∀ Q : Finset (Fin 5), (∑ u ∈ Q, ∑ v ∈ Q, offDiagVal z u v) =
        ∑ u : Fin 5, ∑ v : Fin 5, if u ∈ Q ∧ v ∈ Q then offDiagVal z u v else 0 := fun Q ↦ by
      rw [← Finset.sum_subset (Finset.subset_univ Q)]
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [← Finset.sum_subset (Finset.subset_univ Q)]
        · exact Finset.sum_congr rfl fun v hv ↦ by simp [hu, hv]
        · intro v _ hv; simp [hv]
      · intro u _ hu; simp [hu]
    simp_rw [hexp]; rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := P3), Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : u = v
    · subst huv; rw [offDiagVal_self]; simp
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        card_powersetCard_three_filter_pair_fin5 huv, Nat.cast_ofNat]; simp
  have hedge := two_mul_sum_top_edgeSet_eq (n := 5) z
  have hobj : emiloObj (⊤ : SimpleGraph (Fin 5)) (fun _ ↦ 1) z =
      10 - ∑ e ∈ (Set.toFinite (Set.univ : Set (⊤ : SimpleGraph (Fin 5)).edgeSet)).toFinset,
        z (edgeToOffDiag e) := by
    rw [emiloObj_def]
    simp only [one_mul, Finset.sum_sub_distrib, Finset.sum_const, card_edgeFinset_top_fin5,
      nsmul_eq_mul]; ring
  linarith

/-- On unweighted $K_3$ with $k = 2$, the optimal value of `emiloRelaxation (Fin 3) 2` equals
`2`. -/
theorem sSup_emiloRelaxation_top_fin3_two :
    sSup (emiloObj (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1) '' emiloRelaxation (Fin 3) 2) = 2 := by
  refine le_antisymm (csSup_le (image_emiloObj_emiloRelaxation_nonempty _ _ (by decide : 1 ≤ 2)) ?_)
    ?_
  · rintro _ ⟨z, hz, rfl⟩
    have hcliq := (mem_emiloRelaxation_iff.mp hz).2.2 Finset.univ (by simp)
    have h2 := two_mul_finsum_offDiagInFinset_eq (Finset.univ : Finset (Fin 3)) z
    have hedge := two_mul_sum_top_edgeSet_eq (n := 3) z
    have hobj : emiloObj (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1) z =
        3 - ∑ e ∈ (Set.toFinite (Set.univ : Set (⊤ : SimpleGraph (Fin 3)).edgeSet)).toFinset,
          z (edgeToOffDiag e) := by
      rw [emiloObj_def]
      simp only [one_mul, Finset.sum_sub_distrib, Finset.sum_const, card_edgeFinset_top_fin3,
        nsmul_eq_mul]; ring
    linarith
  · have hle := sSup_bqoRelaxation_le_sSup_emiloRelaxation (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1)
      (by decide : 1 ≤ 2)
    rwa [sSup_bqoRelaxation_top_fin3_two] at hle

/-- On unweighted $K_5$ with $k = 2$, the optimal value of `vmiloRelaxation` equals `10`. -/
theorem sSup_vmiloRelaxation_top_fin5_two :
    sSup (vmiloObj (⊤ : SimpleGraph (Fin 5)) (fun _ ↦ 1) ''
        vmiloRelaxation (⊤ : SimpleGraph (Fin 5)) 2) = 10 := by
  rw [sSup_image_vmiloObj_vmiloRelaxation _ _ (by decide : 2 ≤ 2)]
  simp only [(by norm_num : max (1 : ℝ) 0 = 1), Finset.sum_const, card_edgeFinset_top_fin5,
    nsmul_eq_mul, mul_one]
  norm_num

/-- Uniform symmetric matrix on `Fin n` with diagonal `1` and off-diagonal entries
$(n - 2) / (2 (n - 1))$, maximizing `misdoIObj` over `misdoIRelaxation (Fin n) 2` on $K_n$. -/
noncomputable def misdoUniformWitness (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun u v ↦ if u = v then 1 else ((n : ℝ) - 2) / (2 * ((n : ℝ) - 1))
lemma misdoUniformWitness_def (n : ℕ) : misdoUniformWitness n =
    Matrix.of fun u v ↦ if u = v then 1 else ((n : ℝ) - 2) / (2 * ((n : ℝ) - 1)) := rfl
@[simp, grind =] lemma misdoUniformWitness_apply (n : ℕ) (u v : Fin n) :
    misdoUniformWitness n u v =
      if u = v then 1 else ((n : ℝ) - 2) / (2 * ((n : ℝ) - 1)) := rfl

private lemma misdoUniformWitness_mem_misdoIRelaxation {n : ℕ} (hn : 2 ≤ n) :
    misdoUniformWitness n ∈ misdoIRelaxation (Fin n) 2 := by
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
  have hc0 : 0 ≤ ((n : ℝ) - 2) / (2 * ((n : ℝ) - 1)) := div_nonneg (by linarith) (by positivity)
  have hc1 : ((n : ℝ) - 2) / (2 * ((n : ℝ) - 1)) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith)
  rw [mem_misdoIRelaxation_iff]
  refine ⟨fun u v ↦ by by_cases h : u = v <;> simp [h, hc0, hc1], fun _ ↦ by simp, ?_⟩
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr ?_)
    fun b ↦ ?_
  · ext u v; by_cases h : u = v
    · subst h; rfl
    · simp [Matrix.transpose_apply, h, Ne.symm h]
  · have hentry : ∀ u v : Fin n, ((n : ℝ) - 1) * (2 * misdoUniformWitness n u v - 1) =
        if u = v then (n : ℝ) - 1 else -1 := fun u v ↦ by
      by_cases h : u = v
      · simp only [misdoUniformWitness_apply, h, ↓reduceIte]; ring
      · simp only [misdoUniformWitness_apply, h, ↓reduceIte]
        have hne : (n : ℝ) - 1 ≠ 0 := hn1_pos.ne'; field_simp; ring
    have hquad : ((n : ℝ) - 1) *
        (star b ⬝ᵥ ((((2 : ℕ) : ℝ) • misdoUniformWitness n - allOnesMatrix (Fin n)).mulVec b)) =
        (n : ℝ) * (∑ u : Fin n, (b u) ^ 2) - (∑ u : Fin n, b u) ^ 2 := by
      calc ((n : ℝ) - 1) *
            (star b ⬝ᵥ ((((2 : ℕ) : ℝ) • misdoUniformWitness n - allOnesMatrix (Fin n)).mulVec b))
        _ = ∑ u : Fin n, ∑ v : Fin n,
              b u * (((n : ℝ) - 1) * (2 * misdoUniformWitness n u v - 1)) * b v := by
            simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.sub_apply,
              Matrix.smul_apply, smul_eq_mul, Nat.cast_ofNat, allOnesMatrix_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ u : Fin n, ∑ v : Fin n,
              ((if u = v then (n : ℝ) * (b u * b v) else 0) - b u * b v) :=
            Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
              rw [hentry u v]; by_cases h : u = v <;> simp only [h, ↓reduceIte] <;> ring
        _ = (n : ℝ) * (∑ u : Fin n, (b u) ^ 2) - (∑ u : Fin n, b u) ^ 2 := by
            simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
              ← sq, ← Finset.mul_sum]; congr 1; rw [sq, Finset.sum_mul]
    have hnonneg : 0 ≤ (n : ℝ) * (∑ u : Fin n, (b u) ^ 2) - (∑ u : Fin n, b u) ^ 2 := by
      rw [mul_sum_sq_sub_sq_sum_eq_sum_offDiagSym2]
      exact Finset.sum_nonneg fun e _ ↦ sym2SqDiff_nonneg b e.1
    exact nonneg_of_mul_nonneg_right (by linarith) hn1_pos

private lemma misdoIObj_misdoUniformWitness_top {n : ℕ} (hn : 2 ≤ n) :
    misdoIObj (⊤ : SimpleGraph (Fin n)) (fun _ ↦ 1) (misdoUniformWitness n) = (n : ℝ) ^ 2 / 4 := by
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ n from Nat.ofNat_le_cast.mpr hn]
  rw [misdoIObj_def]
  have hterm : ∀ e : (⊤ : SimpleGraph (Fin n)).edgeSet,
      (1 : ℝ) * (1 - symmEdgeEntry (misdoUniformWitness n) e.1) =
        (n : ℝ) / (2 * ((n : ℝ) - 1)) := by
    rintro ⟨s, hs⟩; induction s using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := (⊤ : SimpleGraph (Fin n)).ne_of_adj hs
      rw [one_mul, symmEdgeEntry_mk, misdoUniformWitness_apply, misdoUniformWitness_apply,
        ite_eq_right huv, ite_eq_right huv.symm]; field_simp; ring
  rw [Finset.sum_congr rfl fun e _ ↦ hterm e, Finset.sum_const, card_edgeFinset_top_fin,
    nsmul_eq_mul]
  have hmul : 4 * ((n.choose 2 : ℝ) * ((n : ℝ) / (2 * ((n : ℝ) - 1)))) = (n : ℝ) ^ 2 := by
    calc 4 * ((n.choose 2 : ℝ) * ((n : ℝ) / (2 * ((n : ℝ) - 1))))
      _ = ((2 * (n.choose 2 : ℝ)) * (n : ℝ)) / ((n : ℝ) - 1) := by field_simp; ring
      _ = (((n : ℝ) * ((n : ℝ) - 1)) * (n : ℝ)) / ((n : ℝ) - 1) := by rw [two_mul_choose_two_cast]
      _ = (n : ℝ) ^ 2 := by field_simp
  linarith

/-- For `2 ≤ n`, the optimal objective value of `misdoIRelaxation (Fin n) 2` on unweighted $K_n$
equals $n^2 / 4$. -/
theorem sSup_misdoIRelaxation_top_fin_two {n : ℕ} (hn : 2 ≤ n) :
    sSup (misdoIObj (⊤ : SimpleGraph (Fin n)) (fun _ ↦ 1) '' misdoIRelaxation (Fin n) 2) =
      (n : ℝ) ^ 2 / 4 := by
  have hchoose := two_mul_choose_two_cast n
  let E : Finset (⊤ : SimpleGraph (Fin n)).edgeSet :=
    (Set.toFinite (Set.univ : Set (⊤ : SimpleGraph (Fin n)).edgeSet)).toFinset
  refine le_antisymm (csSup_le (image_misdoIObj_misdoIRelaxation_nonempty _ _ (by decide : 1 ≤ 2))
    ?_) (by
      rw [← misdoIObj_misdoUniformWitness_top hn]
      exact le_csSup (bddAbove_image_misdoIObj_misdoIRelaxation _ _ 2)
        ⟨misdoUniformWitness n, misdoUniformWitness_mem_misdoIRelaxation hn, rfl⟩)
  rintro _ ⟨Z, hZ, rfl⟩
  have hsymm : Z.IsSymm := isSymm_of_mem_misdoIRelaxation (by decide : 1 ≤ 2) hZ
  obtain ⟨-, hdiag, hpsd⟩ := mem_misdoIRelaxation_iff.mp hZ
  have hones := hpsd.dotProduct_mulVec_nonneg (fun _ : Fin n ↦ (1 : ℝ))
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Nat.cast_ofNat, allOnesMatrix_apply, one_mul, mul_one, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hones
  have hsplitZ : (∑ u : Fin n, ∑ v : Fin n, Z u v) =
      (n : ℝ) + 2 * ∑ e ∈ E, symmEdgeEntry Z e.1 := by
    have hedge := two_mul_sum_top_edgeSet_eq (n := n) (fun p ↦ symmEdgeEntry Z p.1)
    have hlhs : (∑ e ∈ E, symmEdgeEntry Z (edgeToOffDiag e).1) = ∑ e ∈ E, symmEdgeEntry Z e.1 :=
      Finset.sum_congr rfl fun e _ ↦ by rw [edgeToOffDiag_coe]
    rw [hlhs] at hedge; rw [hedge]
    have hrow : ∀ u : Fin n, (∑ v : Fin n, Z u v) =
        1 + ∑ v : Fin n, offDiagVal (fun p ↦ symmEdgeEntry Z p.1) u v := fun u ↦ by
      rw [← Finset.add_sum_erase Finset.univ (fun v ↦ Z u v) (Finset.mem_univ u), hdiag u,
        ← Finset.add_sum_erase Finset.univ
          (fun v ↦ offDiagVal (fun p ↦ symmEdgeEntry Z p.1) u v) (Finset.mem_univ u),
        offDiagVal_self, zero_add]
      congr 1; refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [offDiagVal_of_ne _ (Finset.mem_erase.mp hv).1.symm, offDiagMk_val,
        symmEdgeEntry_mk_of_isSymm hsymm]
    simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have hobj : misdoIObj (⊤ : SimpleGraph (Fin n)) (fun _ ↦ 1) Z =
      (n.choose 2 : ℝ) - ∑ e ∈ E, symmEdgeEntry Z e.1 := by
    rw [misdoIObj_def]
    simp only [one_mul, Finset.sum_sub_distrib, Finset.sum_const, card_edgeFinset_top_fin,
      nsmul_eq_mul]; ring
  linarith

/-- On unweighted $K_5$ with $k = 2$, the optimal value of `misdoIRelaxation (Fin 5) 2` equals
`25 / 4`. -/
theorem sSup_misdoIRelaxation_top_fin5_two :
    sSup (misdoIObj (⊤ : SimpleGraph (Fin 5)) (fun _ ↦ 1) '' misdoIRelaxation (Fin 5) 2) =
      25 / 4 := by
  rw [sSup_misdoIRelaxation_top_fin_two (by decide : 2 ≤ 5)]; norm_num

/-- On unweighted $K_3$, `misdoIStrictWitnessFin3` achieves $\mathrm{MISDO\text{-}I}$ objective
value `9 / 4`. -/
theorem misdoIObj_misdoIStrictWitnessFin3_top :
    misdoIObj (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1) misdoIStrictWitnessFin3 = 9 / 4 := by
  have heq : misdoIStrictWitnessFin3 = misdoUniformWitness 3 := by
    ext u v; by_cases h : u = v <;> simp [h]; norm_num
  rw [heq, misdoIObj_misdoUniformWitness_top (by decide : 2 ≤ 3)]; norm_num

/-- On unweighted $K_3$ with $k = 2$, the optimal value of `misdoIRelaxation (Fin 3) 2` is at
least `9 / 4`. -/
theorem nine_div_four_le_sSup_misdoIRelaxation_top_fin3_two :
    9 / 4 ≤ sSup (misdoIObj (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1) '' misdoIRelaxation (Fin 3) 2) :=
  misdoIObj_misdoIStrictWitnessFin3_top ▸ le_csSup (bddAbove_image_misdoIObj_misdoIRelaxation _ _ 2)
    ⟨misdoIStrictWitnessFin3, misdoIStrictWitnessFin3_mem_misdoIRelaxation, rfl⟩

/-- On unweighted $K_3$ with $k = 2$, the optimal value of `misdoIRelaxation (Fin 3) 2` is
`9 / 4`. -/
theorem sSup_misdoIRelaxation_top_fin3_two :
    sSup (misdoIObj (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1) '' misdoIRelaxation (Fin 3) 2) = 9 / 4 :=
  by rw [sSup_misdoIRelaxation_top_fin_two (by decide : 2 ≤ 3)]; norm_num

/-- On unweighted $K_3$ with $k = 2$, `bqoRelaxation` (`2`) is strictly tighter than
`misdoIRelaxation` (`9 / 4`). -/
theorem sSup_bqoRelaxation_lt_sSup_misdoIRelaxation_top_fin3_two :
    sSup (bqoObj (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1) '' bqoRelaxation (Fin 3) 2) <
      sSup (misdoIObj (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1) '' misdoIRelaxation (Fin 3) 2) := by
  rw [sSup_bqoRelaxation_top_fin3_two]
  exact lt_of_lt_of_le (by norm_num : (2 : ℝ) < 9 / 4)
    nine_div_four_le_sSup_misdoIRelaxation_top_fin3_two

/-- Joint non-vacuity and strict bound-separation theorem on unweighted $K_5$ for $k = 2$:
all standing hypotheses hold, both linear-relaxation set inclusions are strict, and the optimal
relaxation values satisfy $6 < 25 / 4 < 20 / 3 < 10$ across $\mathcal{R}_{\mathrm{BQO}}$,
$\mathcal{R}_{\mathrm{MISDO\text{-}I}}$, $\mathcal{R}_{\mathrm{E\text{-}MILO}}$, and
$\mathcal{R}_{\mathrm{V\text{-}MILO}}$. -/
theorem strict_relaxation_hierarchy_top_fin5_two :
    2 ≤ 2 ∧ 2 < Fintype.card (Fin 5) ∧ (⊤ : SimpleGraph (Fin 5)).edgeSet.Nonempty ∧
      bqoYRelaxation (⊤ : SimpleGraph (Fin 5)) 2 ⊂ vmiloRelaxation (⊤ : SimpleGraph (Fin 5)) 2 ∧
      Prod.snd '' bqoZPairRelaxation (Fin 5) 2 ⊂ emiloRelaxation (Fin 5) 2 ∧
      sSup (bqoObj (⊤ : SimpleGraph (Fin 5)) (fun _ ↦ 1) '' bqoRelaxation (Fin 5) 2) <
        sSup (misdoIObj (⊤ : SimpleGraph (Fin 5)) (fun _ ↦ 1) '' misdoIRelaxation (Fin 5) 2) ∧
      sSup (misdoIObj (⊤ : SimpleGraph (Fin 5)) (fun _ ↦ 1) '' misdoIRelaxation (Fin 5) 2) <
        sSup (emiloObj (⊤ : SimpleGraph (Fin 5)) (fun _ ↦ 1) '' emiloRelaxation (Fin 5) 2) ∧
      sSup (bqoObj (⊤ : SimpleGraph (Fin 5)) (fun _ ↦ 1) '' bqoRelaxation (Fin 5) 2) <
        sSup (emiloObj (⊤ : SimpleGraph (Fin 5)) (fun _ ↦ 1) '' emiloRelaxation (Fin 5) 2) ∧
      sSup (emiloObj (⊤ : SimpleGraph (Fin 5)) (fun _ ↦ 1) '' emiloRelaxation (Fin 5) 2) <
        sSup (vmiloObj (⊤ : SimpleGraph (Fin 5)) (fun _ ↦ 1) ''
          vmiloRelaxation (⊤ : SimpleGraph (Fin 5)) 2) := by
  have hE : (⊤ : SimpleGraph (Fin 5)).edgeSet.Nonempty :=
    ⟨s(0, 1), (⊤ : SimpleGraph (Fin 5)).mem_edgeSet.mpr
      (show (⊤ : SimpleGraph (Fin 5)).Adj 0 1 by decide)⟩
  refine ⟨le_rfl, by simp, hE, bqoYRelaxation_ssubset_vmiloRelaxation (by decide) hE,
    snd_image_bqoZPairRelaxation_ssubset_emiloRelaxation (by decide) (by simp), ?_, ?_, ?_, ?_⟩
  · rw [sSup_bqoRelaxation_top_fin5_two, sSup_misdoIRelaxation_top_fin5_two]; norm_num
  · rw [sSup_misdoIRelaxation_top_fin5_two, sSup_emiloRelaxation_top_fin5_two]; norm_num
  · rw [sSup_bqoRelaxation_top_fin5_two, sSup_emiloRelaxation_top_fin5_two]; norm_num
  · rw [sSup_emiloRelaxation_top_fin5_two, sSup_vmiloRelaxation_top_fin5_two]; norm_num

/-- Joint semidefinite strict-separation theorem on unweighted $K_3$ for $k = 2$: both
$\mathrm{MISDO\text{-}I}$ and $\mathrm{MISDO\text{-}II}$ relaxation inclusions are strict, both
strictly exceed `bqoRelaxation` (`2 < 9 / 4`), and `emiloRelaxation` (`2`) is strictly tighter
than `misdoIRelaxation` (`9 / 4`) on $K_3$ (whereas the reverse inequality holds on $K_5$). -/
theorem strict_relaxation_separation_top_fin3_two :
    Prod.snd '' bqoZLift (Fin 3) 2 ⊂ misdoIRelaxation (Fin 3) 2 ∧
      Prod.snd '' bqoZBarLift (Fin 3) 2 ⊂ misdoIIRelaxation (Fin 3) 2 ∧
      sSup (bqoObj (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1) '' bqoRelaxation (Fin 3) 2) <
        sSup (misdoIObj (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1) '' misdoIRelaxation (Fin 3) 2) ∧
      sSup (bqoObj (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1) '' bqoRelaxation (Fin 3) 2) <
        sSup (misdoIIObj (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1) 2 ''
          misdoIIRelaxation (Fin 3) 2) ∧
      sSup (emiloObj (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1) '' emiloRelaxation (Fin 3) 2) <
        sSup (misdoIObj (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1) '' misdoIRelaxation (Fin 3) 2) := by
  refine ⟨snd_image_bqoZLift_ssubset_misdoIRelaxation_fin3_two,
    snd_image_bqoZBarLift_ssubset_misdoIIRelaxation_fin3_two,
    sSup_bqoRelaxation_lt_sSup_misdoIRelaxation_top_fin3_two, ?_, ?_⟩
  · rw [sSup_misdoIIRelaxation_eq_sSup_misdoIRelaxation _ _ (by decide : 2 ≤ 2)]
    exact sSup_bqoRelaxation_lt_sSup_misdoIRelaxation_top_fin3_two
  · rw [sSup_emiloRelaxation_top_fin3_two, sSup_misdoIRelaxation_top_fin3_two]; norm_num

end SimpleGraph.MaxKCut

end Papers.«arxiv_2308_01361»
