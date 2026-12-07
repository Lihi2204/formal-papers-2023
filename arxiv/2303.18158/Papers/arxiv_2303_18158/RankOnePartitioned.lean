/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soroosh Shafiee, Fatma Kılınç-Karzan,
   "Constrained Optimization of Rank-One Functions with Indicator Variables", arXiv:2303.18158
   (v2), https://arxiv.org/abs/2303.18158. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_18158.PartitionedBinaryPolyhedra
public import Papers.arxiv_2303_18158.ProblemSets

import Papers.arxiv_2303_18158.RankOneConnected

/-!
# Closed Convex Hulls of Unconstrained Rank-One Sets with Partitioned Co-Occurrence Graphs

This module formalizes Section 3.2.2 of Shafiee and Kılınç-Karzan (`arxiv-2303.18158`), giving a
compact extended formulation for the closed convex hull of the unconstrained rank-one mixed-binary
epigraph set `rankOneSet Set.univ Z a h` when the co-occurrence graph `cooccurrenceGraph Z`
partitions into connected components indexed by `κ`:

1. **Partitioned co-occurrence graph**: modeling coordinates as `Σ i : κ, d i` with block-disjoint
   supports in `Z`, the rank-one objective decouples across blocks on `rankOneSet Set.univ Z a h`,
   every blockwise orthogonal perturbation `xbar` is a recession direction, and the lifted set
   `rankOneGeneralExt Z a h` yields the compact extended formulation over
   `convexHull ℝ (deltaPartition Z)` after projecting out auxiliary epigraph variables via
   `exists_sum_eq_of_ereal_le_iff`.
2. **Positive witness**: on `κ = Fin 2`, `d = fun _ ↦ Fin 2`, with block-disjoint
   `Z = {0, zBlock0, zBlock1}` having two connected components, `a = 1`, and `h(s) = s ^ 2`, all
   hypotheses of `closure_convexHull_rankOneSet_of_partitioned` hold jointly and yield an explicit
   fractional point with nonzero entries in both blocks.

## Main declarations

* `Papers.arxiv_2303_18158.rankOne_eval_eq_sum_blocks`: blockwise decoupling of
  `h (∑ u, a u * x u)` on `rankOneSet Set.univ Z a h` under block-disjoint supports.
* `Papers.arxiv_2303_18158.add_mem_closure_convexHull_rankOneSet_of_partitioned`: blockwise
  recession invariance when each induced block subgraph of `cooccurrenceGraph Z` is connected.
* `Papers.arxiv_2303_18158.rankOneGeneralExt`,
  `Papers.arxiv_2303_18158.rankOneGeneralExt_def`,
  `Papers.arxiv_2303_18158.mem_rankOneGeneralExt_iff`: multi-block extended set for partitioned
  graphs.
* `Papers.arxiv_2303_18158.closure_convexHull_rankOneSet_eq_proj_generalExt`,
  `Papers.arxiv_2303_18158.closure_convexHull_rankOneGeneralExt`,
  `Papers.arxiv_2303_18158.closure_convexHull_rankOneSet_of_partitioned`: closed convex hull
  characterization for partitioned graphs.
* `Papers.arxiv_2303_18158.exists_rankOne_partitioned_witness`: unconditional non-degenerate
  positive joint-hypothesis witness instantiating `closure_convexHull_rankOneSet_of_partitioned`.

## Source correspondence

Read against `sections/{application,appendix}.tex`:
* `\eqref{eq:indexing}` (`application.tex` 340–343):
  `Papers.arxiv_2303_18158.rankOne_eval_eq_sum_blocks`.
* `\label{asmp:general}` and `\label{lem:rec:T:general}` (`application.tex` 346–349, 391–394):
  `Papers.arxiv_2303_18158.add_mem_closure_convexHull_rankOneSet_of_partitioned`.
* `\eqref{eq:T:tilde}` (`application.tex` 380–388):
  `Papers.arxiv_2303_18158.rankOneGeneralExt`.
* `\label{prop:general}` (`application.tex` 396–404):
  `Papers.arxiv_2303_18158.closure_convexHull_rankOneSet_eq_proj_generalExt`.
* `\label{thm:general}` (`application.tex` 351–363, `appendix.tex` 107–159):
  `Papers.arxiv_2303_18158.closure_convexHull_rankOneSet_of_partitioned`.

## Formalization Notes

1. `sections/appendix.tex` (ll. 143–152) evaluates the recession condition of `\label{lem:cl}` on
   the zero-slice `{η ∈ cl(U) | A η = 0, B η = b}` and asserts it equals `{0}`, which requires
   `0 ∈ Z` (otherwise the zero-slice is empty). Checking the recession kernel condition
   `rec(cl(U)) ∩ ker(A) = {0}` directly via `Convex.closure_linear_image_eq_image_closure` proves
   the theorem as stated without requiring `0 ∈ Z`.
-/

public section
noncomputable section

namespace Papers.arxiv_2303_18158

open Filter Set Topology
open scoped BigOperators

/-! ### Local Binary-Box and Recession Helpers -/

section Helpers

private lemma eq_zero_of_forall_nonneg_mem_Icc {x d : ℝ}
    (hIcc : ∀ r : ℝ, 0 ≤ r → 0 ≤ x + r * d ∧ x + r * d ≤ 1) : d = 0 := by
  rcases lt_trichotomy d 0 with hneg | rfl | hpos
  · have hpos' : 0 < -d := neg_pos.mpr hneg
    have h0 := (hIcc ((|x| + 1) / (-d)) (by positivity)).1
    have hmul : (|x| + 1) / (-d) * d = -(|x| + 1) := by
      have hd : d ≠ 0 := hneg.ne
      field_simp [hd]
    rw [hmul] at h0
    linarith [le_abs_self x]
  · rfl
  · have h1 := (hIcc ((|x| + 2) / d) (by positivity)).2
    have hmul : (|x| + 2) / d * d = |x| + 2 := by field_simp [hpos.ne']
    rw [hmul] at h1
    linarith [neg_le_abs x]

private lemma mem_Icc_fst_of_mem_convexHull_deltaPartition {κ : Type*} {d : κ → Type*}
    [∀ i, Fintype (d i)] {Z : Set ((Σ i, d i) → ℝ)} {q : (κ → ℝ) × ((Σ i, d i) → ℝ)}
    (hq : q ∈ convexHull ℝ (deltaPartition Z)) (i : κ) :
    0 ≤ q.1 i ∧ q.1 i ≤ 1 := by
  have hsub : convexHull ℝ (deltaPartition Z) ⊆
      {r : (κ → ℝ) × ((Σ i, d i) → ℝ) | ∀ k, 0 ≤ r.1 k ∧ r.1 k ≤ 1} := by
    refine convexHull_min (fun r hr k ↦ ?_) (fun r₁ hr₁ r₂ hr₂ a b ha hb hab k ↦ ?_)
    · rcases (mem_deltaPartition_iff.mp hr).1 k with h0 | h1
      · simp [h0]
      · simp [h1]
    · simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at hr₁ hr₂ ⊢
      exact ⟨add_nonneg (mul_nonneg ha (hr₁ k).1) (mul_nonneg hb (hr₂ k).1),
        by nlinarith [(hr₁ k).2, (hr₂ k).2]⟩
  exact hsub hq i

private lemma exists_coord_eq_one_of_ne_zero {ι : Type*} {Z : Set (ι → ℝ)}
    (hZ_sub : Z ⊆ binaryCube ι) {z : ι → ℝ} (hz : z ∈ Z) (hz_ne : z ≠ 0) :
    ∃ i : ι, z i = 1 := by
  by_contra hall
  push Not at hall
  exact hz_ne (funext fun i ↦ (mem_binaryCube_iff.mp (hZ_sub hz) i).resolve_right (hall i))

private lemma nonneg_of_mem_binaryCube {ι : Type*} {z : ι → ℝ}
    (hz : z ∈ binaryCube ι) (i : ι) : 0 ≤ z i := by
  rcases mem_binaryCube_iff.mp hz i with h0 | h1 <;> linarith

end Helpers

/-! ### Partitioned Co-Occurrence Graph -/

section PartitionedGraph

/-- **Blockwise decoupling of rank-one evaluation.** Under block-disjoint supports in `Z` and
`h 0 = 0`, every point `(τ, x, z) ∈ rankOneSet Set.univ Z a h` satisfies
`h (∑ u, a u * x u) = ∑ i, h (∑ j, a ⟨i, j⟩ * x ⟨i, j⟩)`. -/
theorem rankOne_eval_eq_sum_blocks
    {κ : Type*} {d : κ → Type*} [Fintype κ] [∀ i, Fintype (d i)]
    {Z : Set ((Σ i, d i) → ℝ)} {a : (Σ i, d i) → ℝ} {h : ℝ → EReal}
    (hdisj : ∀ z ∈ Z, ∀ i₁ i₂ : κ, i₁ ≠ i₂ → (∃ j₁, z ⟨i₁, j₁⟩ ≠ 0) → ∀ j₂, z ⟨i₂, j₂⟩ = 0)
    (hh0 : h 0 = 0)
    {p : ℝ × ((Σ i, d i) → ℝ) × ((Σ i, d i) → ℝ)}
    (hp : p ∈ rankOneSet Set.univ Z a h) :
    h (∑ u, a u * p.2.1 u) = ∑ i : κ, h (∑ j : d i, a ⟨i, j⟩ * p.2.1 ⟨i, j⟩) := by
  classical
  rcases p with ⟨τ, x, z⟩
  rw [mem_rankOneSet_iff] at hp; dsimp only at hp
  obtain ⟨-, hzZ, -, hcomp⟩ := hp
  by_cases hx0 : ∀ u, x u = 0
  · simp [hx0, hh0]
  · push Not at hx0
    obtain ⟨⟨i₀, j₀⟩, hx_ne⟩ := hx0
    have hz_ne : z ⟨i₀, j₀⟩ ≠ 0 := by
      intro hz0
      exact hx_ne (by simpa [hz0] using hcomp ⟨i₀, j₀⟩)
    have hx_other : ∀ i ≠ i₀, ∀ j : d i, x ⟨i, j⟩ = 0 := fun i hi j ↦ by
      have hzij : z ⟨i, j⟩ = 0 := hdisj z hzZ i₀ i hi.symm ⟨j₀, hz_ne⟩ j
      simpa [hzij] using hcomp ⟨i, j⟩
    rw [Fintype.sum_sigma]
    have hinner : ∑ i : κ, ∑ j : d i, a ⟨i, j⟩ * x ⟨i, j⟩ =
        ∑ j : d i₀, a ⟨i₀, j⟩ * x ⟨i₀, j⟩ := by
      rw [Finset.sum_eq_single i₀]
      · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hx_other i hi j]
      · intro hi; exact (hi (Finset.mem_univ i₀)).elim
    rw [hinner, Finset.sum_eq_single i₀]
    · intro i _ hi
      have h0 : ∑ j : d i, a ⟨i, j⟩ * x ⟨i, j⟩ = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [hx_other i hi j]
      rw [h0, hh0]
    · intro hi; exact (hi (Finset.mem_univ i₀)).elim

/-- **Blockwise recession invariance for partitioned co-occurrence graphs.** When every induced
block subgraph of `cooccurrenceGraph Z` is connected, `∀ u, a u ≠ 0`, and `h 0 = 0`, any vector
`xbar` satisfying `∑ j, a ⟨i, j⟩ * xbar ⟨i, j⟩ = 0` for every block `i : κ` preserves membership
in `closure (convexHull ℝ (rankOneSet Set.univ Z a h))`. -/
theorem add_mem_closure_convexHull_rankOneSet_of_partitioned
    {κ : Type*} {d : κ → Type*} [Fintype κ] [∀ i, Fintype (d i)]
    {Z : Set ((Σ i, d i) → ℝ)} {a : (Σ i, d i) → ℝ} {h : ℝ → EReal}
    (hconn : ∀ i : κ, ((cooccurrenceGraph Z).induce {u : Σ k, d k | u.1 = i}).Connected)
    (ha : ∀ u, a u ≠ 0) (hh0 : h 0 = 0)
    {p : ℝ × ((Σ i, d i) → ℝ) × ((Σ i, d i) → ℝ)}
    (hp : p ∈ closure (convexHull ℝ (rankOneSet Set.univ Z a h)))
    {xbar : (Σ i, d i) → ℝ} (hxbar : ∀ i : κ, ∑ j : d i, a ⟨i, j⟩ * xbar ⟨i, j⟩ = 0) :
    (p.1, p.2.1 + xbar, p.2.2) ∈ closure (convexHull ℝ (rankOneSet Set.univ Z a h)) := by
  classical
  let C := closure (convexHull ℝ (rankOneSet Set.univ Z a h))
  let blockVec : κ → (Σ i, d i) → ℝ := fun i u ↦ if u.1 = i then xbar u else 0
  have hblock_rec : ∀ i : κ,
      ((0 : ℝ), blockVec i, (0 : (Σ k, d k) → ℝ)) ∈ Set.recessionCone ℝ C := by
    intro i
    obtain ⟨⟨⟨i', j₀⟩, hi'⟩⟩ := (hconn i).nonempty
    dsimp only [mem_ofPred_eq] at hi'
    subst hi'
    let term : d i' → ℝ × ((Σ k, d k) → ℝ) × ((Σ k, d k) → ℝ) := fun j ↦
      ((0 : ℝ), (a ⟨i', j⟩ * xbar ⟨i', j⟩) •
        ((a ⟨i', j⟩)⁻¹ • (Pi.single (⟨i', j⟩ : Σ k, d k) (1 : ℝ) : (Σ k, d k) → ℝ) -
          (a ⟨i', j₀⟩)⁻¹ • (Pi.single (⟨i', j₀⟩ : Σ k, d k) (1 : ℝ) : (Σ k, d k) → ℝ)),
        (0 : (Σ k, d k) → ℝ))
    have hsum_mem : ∑ j : d i', term j ∈ Set.recessionCone ℝ C := by
      refine (Set.recessionCone ℝ C).sum_mem fun j _ ↦ ?_
      have hreach_ind : ((cooccurrenceGraph Z).induce {u : Σ k, d k | u.1 = i'}).Reachable
          ⟨⟨i', j⟩, rfl⟩ ⟨⟨i', j₀⟩, rfl⟩ := hconn i' _ _
      have hreach : (cooccurrenceGraph Z).Reachable ⟨i', j⟩ ⟨i', j₀⟩ :=
        hreach_ind.map (SimpleGraph.Embedding.induce _).toHom
      exact reachable_dir_mem_recessionCone_rankOneSet ha hh0 hreach (a ⟨i', j⟩ * xbar ⟨i', j⟩)
    have hsum_eq : ∑ j : d i', term j = ((0 : ℝ), blockVec i', (0 : (Σ k, d k) → ℝ)) := by
      ext u
      · simp [term, Prod.fst_sum]
      · rcases u with ⟨k, l⟩
        simp only [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, term, Pi.smul_apply, Pi.sub_apply,
          smul_eq_mul, mul_sub, Finset.sum_sub_distrib, blockVec]
        have hsecond : ∑ j : d i', a ⟨i', j⟩ * xbar ⟨i', j⟩ *
            ((a ⟨i', j₀⟩)⁻¹ *
              (Pi.single (⟨i', j₀⟩ : Σ k', d k') (1 : ℝ) : (Σ k', d k') → ℝ) ⟨k, l⟩) = 0 := by
          rw [← Finset.sum_mul, hxbar i', zero_mul]
        rw [hsecond, sub_zero]
        by_cases hki : k = i'
        · subst hki
          simp only [↓reduceIte]
          rw [Finset.sum_eq_single l]
          · simp only [Pi.single_eq_same, mul_one]
            have : a ⟨k, l⟩ * xbar ⟨k, l⟩ * (a ⟨k, l⟩)⁻¹ =
                (a ⟨k, l⟩ * (a ⟨k, l⟩)⁻¹) * xbar ⟨k, l⟩ := by ring
            rw [this, mul_inv_cancel₀ (ha ⟨k, l⟩), one_mul]
          · intro j _ hjl
            have hne : (⟨k, j⟩ : Σ k', d k') ≠ ⟨k, l⟩ := fun heq ↦ by
              cases heq; exact hjl rfl
            simp [Pi.single_eq_of_ne (Ne.symm hne)]
          · intro hl; exact (hl (Finset.mem_univ l)).elim
        · simp only [ite_eq_right_iff.mpr fun h ↦ (hki h).elim]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hne : (⟨k, l⟩ : Σ k', d k') ≠ ⟨i', j⟩ := fun heq ↦ hki (congrArg Sigma.fst heq)
          simp [Pi.single_eq_of_ne hne]
      · simp [term, Prod.snd_sum]
    rwa [← hsum_eq]
  have htotal_mem : ∑ i : κ, ((0 : ℝ), blockVec i, (0 : (Σ k, d k) → ℝ)) ∈
      Set.recessionCone ℝ C :=
    (Set.recessionCone ℝ C).sum_mem fun i _ ↦ hblock_rec i
  have htotal_eq : ∑ i : κ, ((0 : ℝ), blockVec i, (0 : (Σ k, d k) → ℝ)) =
      ((0 : ℝ), xbar, (0 : (Σ k, d k) → ℝ)) := by
    ext u
    · simp [Prod.fst_sum]
    · rcases u with ⟨k, l⟩
      simp only [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, blockVec]
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [Ne.symm hik]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    · simp [Prod.snd_sum]
  rw [htotal_eq] at htotal_mem
  have hstep := Set.mem_recessionCone.mp htotal_mem p hp 1 zero_le_one
  have hp_eq :
      p + (1 : ℝ) • ((0 : ℝ), xbar, (0 : (Σ k, d k) → ℝ)) = (p.1, p.2.1 + xbar, p.2.2) := by
    rcases p with ⟨τ, x, z⟩; simp
  rwa [hp_eq] at hstep

/-- **Multi-block extended set for partitioned co-occurrence graphs.** Tuples `(x, z, s, w, t)`
with `h (s i) ≤ (t i : EReal)`, `∑ j, a ⟨i, j⟩ * x ⟨i, j⟩ = s i`, `s i * (1 - w i) = 0` for all
`i : κ`, and `(w, z) ∈ deltaPartition Z`. -/
def rankOneGeneralExt {κ : Type*} {d : κ → Type*} [∀ i, Fintype (d i)]
    (Z : Set ((Σ i, d i) → ℝ)) (a : (Σ i, d i) → ℝ) (h : ℝ → EReal) :
    Set (((Σ i, d i) → ℝ) × ((Σ i, d i) → ℝ) × (κ → ℝ) × (κ → ℝ) × (κ → ℝ)) :=
  {q | (∀ i, h (q.2.2.1 i) ≤ (q.2.2.2.2 i : EReal)) ∧
    (∀ i, ∑ j : d i, a ⟨i, j⟩ * q.1 ⟨i, j⟩ = q.2.2.1 i) ∧
    (∀ i, q.2.2.1 i * (1 - q.2.2.2.1 i) = 0) ∧
    (q.2.2.2.1, q.2.1) ∈ deltaPartition Z}

/-- Defining set presentation of `rankOneGeneralExt`. -/
theorem rankOneGeneralExt_def {κ : Type*} {d : κ → Type*} [∀ i, Fintype (d i)]
    (Z : Set ((Σ i, d i) → ℝ)) (a : (Σ i, d i) → ℝ) (h : ℝ → EReal) :
    rankOneGeneralExt Z a h =
      {q | (∀ i, h (q.2.2.1 i) ≤ (q.2.2.2.2 i : EReal)) ∧
        (∀ i, ∑ j : d i, a ⟨i, j⟩ * q.1 ⟨i, j⟩ = q.2.2.1 i) ∧
        (∀ i, q.2.2.1 i * (1 - q.2.2.2.1 i) = 0) ∧
        (q.2.2.2.1, q.2.1) ∈ deltaPartition Z} := by
  rfl

/-- Membership characterization for `rankOneGeneralExt`. -/
@[simp, grind =]
theorem mem_rankOneGeneralExt_iff {κ : Type*} {d : κ → Type*} [∀ i, Fintype (d i)]
    {Z : Set ((Σ i, d i) → ℝ)} {a : (Σ i, d i) → ℝ} {h : ℝ → EReal}
    {q : ((Σ i, d i) → ℝ) × ((Σ i, d i) → ℝ) × (κ → ℝ) × (κ → ℝ) × (κ → ℝ)} :
    q ∈ rankOneGeneralExt Z a h ↔
      (∀ i, h (q.2.2.1 i) ≤ (q.2.2.2.2 i : EReal)) ∧
        (∀ i, ∑ j : d i, a ⟨i, j⟩ * q.1 ⟨i, j⟩ = q.2.2.1 i) ∧
        (∀ i, q.2.2.1 i * (1 - q.2.2.2.1 i) = 0) ∧
        (q.2.2.2.1, q.2.1) ∈ deltaPartition Z :=
  Iff.rfl

private lemma mem_proj_generalExt_of_mem_rankOneSet
    {κ : Type*} {d : κ → Type*} [Fintype κ] [Nonempty κ] [∀ i, Fintype (d i)]
    {Z : Set ((Σ i, d i) → ℝ)} {a : (Σ i, d i) → ℝ} {h : ℝ → EReal}
    (hZ_sub : Z ⊆ binaryCube (Σ i, d i))
    (hdisj : ∀ z ∈ Z, ∀ i₁ i₂ : κ, i₁ ≠ i₂ → (∃ j₁, z ⟨i₁, j₁⟩ ≠ 0) → ∀ j₂, z ⟨i₂, j₂⟩ = 0)
    (hh0 : h 0 = 0) {p : ℝ × ((Σ i, d i) → ℝ) × ((Σ i, d i) → ℝ)}
    (hp : p ∈ rankOneSet Set.univ Z a h) :
    ∃ s w t, (p.2.1, p.2.2, s, w, t) ∈ rankOneGeneralExt Z a h ∧ ∑ i, t i = p.1 := by
  classical
  rcases p with ⟨τ, x, z⟩
  rw [mem_rankOneSet_iff] at hp; dsimp only at hp
  obtain ⟨-, hzZ, hle, hcomp⟩ := hp
  let s : κ → ℝ := fun i ↦ ∑ j : d i, a ⟨i, j⟩ * x ⟨i, j⟩
  let w : κ → ℝ := fun i ↦ if ∃ j : d i, z ⟨i, j⟩ = 1 then 1 else 0
  have hwz : (w, z) ∈ deltaPartition Z := by
    rw [mem_deltaPartition_iff]; dsimp only
    refine ⟨fun i ↦ by dsimp only [w]; split_ifs <;> simp, hzZ, fun i ↦ ?_⟩
    dsimp only [w]
    split_ifs with hex
    · obtain ⟨j₀, hj₀⟩ := hex
      rw [← hj₀]
      exact Finset.single_le_sum (fun j _ ↦ nonneg_of_mem_binaryCube (hZ_sub hzZ) ⟨i, j⟩)
        (Finset.mem_univ j₀)
    · exact Finset.sum_nonneg fun j _ ↦ nonneg_of_mem_binaryCube (hZ_sub hzZ) ⟨i, j⟩
  have hsw : ∀ i, s i * (1 - w i) = 0 := fun i ↦ by
    dsimp only [w]
    split_ifs with hex
    · simp
    · push Not at hex
      have hs0 : s i = 0 := Finset.sum_eq_zero fun j _ ↦ by
        have hzij : z ⟨i, j⟩ = 0 :=
          (mem_binaryCube_iff.mp (hZ_sub hzZ) ⟨i, j⟩).resolve_right (hex j)
        have hxij : x ⟨i, j⟩ = 0 := by simpa [hzij] using hcomp ⟨i, j⟩
        simp [hxij]
      simp [hs0]
  by_cases hx0 : ∀ u, x u = 0
  · obtain ⟨i₀⟩ := ‹Nonempty κ›
    refine ⟨s, w, Pi.single i₀ τ, ?_, by simp⟩
    rw [mem_rankOneGeneralExt_iff]; dsimp only
    refine ⟨fun i ↦ ?_, fun _ ↦ rfl, hsw, hwz⟩
    have hsi : s i = 0 := Finset.sum_eq_zero fun j _ ↦ by simp [hx0]
    rw [hsi, hh0]
    by_cases hi : i = i₀
    · subst hi
      simp only [Pi.single_eq_same]
      simpa [hx0, hh0] using hle
    · simp [Pi.single_eq_of_ne hi]
  · push Not at hx0
    obtain ⟨⟨i₀, j₀⟩, hx_ne⟩ := hx0
    have hz_ne : z ⟨i₀, j₀⟩ ≠ 0 := fun hz0 ↦ hx_ne (by simpa [hz0] using hcomp ⟨i₀, j₀⟩)
    have hx_other : ∀ i ≠ i₀, ∀ j : d i, x ⟨i, j⟩ = 0 := fun i hi j ↦ by
      have hzij : z ⟨i, j⟩ = 0 := hdisj z hzZ i₀ i hi.symm ⟨j₀, hz_ne⟩ j
      simpa [hzij] using hcomp ⟨i, j⟩
    have hsum_eq : ∑ u, a u * x u = s i₀ := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single i₀]
      · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hx_other i hi j]
      · intro hi; exact (hi (Finset.mem_univ i₀)).elim
    refine ⟨s, w, Pi.single i₀ τ, ?_, by simp⟩
    rw [mem_rankOneGeneralExt_iff]; dsimp only
    refine ⟨fun i ↦ ?_, fun _ ↦ rfl, hsw, hwz⟩
    by_cases hi : i = i₀
    · subst hi
      simp only [Pi.single_eq_same]
      rwa [← hsum_eq]
    · have hsi : s i = 0 := Finset.sum_eq_zero fun j _ ↦ by simp [hx_other i hi j]
      simp [hsi, hh0, Pi.single_eq_of_ne hi]

private lemma mem_closure_convexHull_rankOneSet_of_mem_proj_generalExt
    {κ : Type*} {d : κ → Type*} [Fintype κ] [∀ i, Fintype (d i)]
    {Z : Set ((Σ i, d i) → ℝ)} {a : (Σ i, d i) → ℝ} {h : ℝ → EReal}
    (hZ_sub : Z ⊆ binaryCube (Σ i, d i))
    (hdisj : ∀ z ∈ Z, ∀ i₁ i₂ : κ, i₁ ≠ i₂ → (∃ j₁, z ⟨i₁, j₁⟩ ≠ 0) → ∀ j₂, z ⟨i₂, j₂⟩ = 0)
    (hconn : ∀ i : κ, ((cooccurrenceGraph Z).induce {u : Σ k, d k | u.1 = i}).Connected)
    (ha : ∀ u, a u ≠ 0) (hh0 : h 0 = 0)
    {p : ℝ × ((Σ i, d i) → ℝ) × ((Σ i, d i) → ℝ)}
    (hp : ∃ s w t, (p.2.1, p.2.2, s, w, t) ∈ rankOneGeneralExt Z a h ∧ ∑ i, t i = p.1) :
    p ∈ closure (convexHull ℝ (rankOneSet Set.univ Z a h)) := by
  classical
  rcases p with ⟨τ, x, z⟩
  rcases hp with ⟨s, w, t, hq, htsum⟩
  dsimp only at hq htsum
  rw [mem_rankOneGeneralExt_iff] at hq; dsimp only at hq
  obtain ⟨hle, hsum, hsw, hwz⟩ := hq
  rw [mem_deltaPartition_iff] at hwz; dsimp only at hwz
  obtain ⟨hw01, hzZ, hw_le⟩ := hwz
  by_cases hz0 : z = 0
  · have hs0 : ∀ i, s i = 0 := fun i ↦ by
      have hwi0 : w i = 0 := by
        have hle0 : w i ≤ 0 := by simpa [hz0] using hw_le i
        rcases hw01 i with h | h
        · exact h
        · linarith
      simpa [hwi0] using hsw i
    have ht_nonneg : ∀ i, 0 ≤ t i := fun i ↦ by
      have hi := hle i
      rw [hs0 i, hh0] at hi
      exact EReal.coe_nonneg.mp hi
    have hτ_nonneg : 0 ≤ τ := by rw [← htsum]; exact Finset.sum_nonneg fun i _ ↦ ht_nonneg i
    have hbase : (τ, (0 : (Σ i, d i) → ℝ), z) ∈
        closure (convexHull ℝ (rankOneSet Set.univ Z a h)) := by
      apply subset_closure; apply subset_convexHull ℝ; rw [mem_rankOneSet_iff]
      exact ⟨mem_univ _, hzZ, by simp [hh0, EReal.coe_nonneg.mpr hτ_nonneg], fun u ↦ by simp⟩
    simpa using add_mem_closure_convexHull_rankOneSet_of_partitioned hconn ha hh0 hbase
      (xbar := x) (fun i ↦ by simpa [hs0 i] using hsum i)
  · obtain ⟨⟨i₀, j₀⟩, hi₀j₀⟩ := exists_coord_eq_one_of_ne_zero hZ_sub hzZ hz0
    have hz_other : ∀ i ≠ i₀, ∀ j : d i, z ⟨i, j⟩ = 0 := fun i hi j ↦
      hdisj z hzZ i₀ i hi.symm ⟨j₀, by simp [hi₀j₀]⟩ j
    have hs_other : ∀ i ≠ i₀, s i = 0 := fun i hi ↦ by
      have hwi0 : w i = 0 := by
        have hle0 : w i ≤ 0 := by
          have := hw_le i
          simpa [hz_other i hi] using this
        rcases hw01 i with h | h
        · exact h
        · linarith
      simpa [hwi0] using hsw i
    have ht_other : ∀ i ≠ i₀, 0 ≤ t i := fun i hi ↦ by
      have hti := hle i
      rw [hs_other i hi, hh0] at hti
      exact EReal.coe_nonneg.mp hti
    have hti₀_le_τ : t i₀ ≤ τ := by
      rw [← htsum, ← Finset.add_sum_erase Finset.univ t (Finset.mem_univ i₀)]
      linarith [Finset.sum_nonneg fun i (hi : i ∈ Finset.univ.erase i₀) ↦
        ht_other i (Finset.ne_of_mem_erase hi)]
    let x₀ : (Σ i, d i) → ℝ :=
      (s i₀ / a ⟨i₀, j₀⟩) • (Pi.single (⟨i₀, j₀⟩ : Σ i, d i) (1 : ℝ) : (Σ i, d i) → ℝ)
    have hx₀_block : ∀ i : κ, ∑ j : d i, a ⟨i, j⟩ * x₀ ⟨i, j⟩ = s i := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi
        rw [Finset.sum_eq_single j₀]
        · simp only [x₀, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
          exact mul_div_cancel₀ (s i) (ha ⟨i, j₀⟩)
        · intro j _ hjj₀
          have hne : (⟨i, j⟩ : Σ k, d k) ≠ ⟨i, j₀⟩ := fun heq ↦ by cases heq; exact hjj₀ rfl
          simp [x₀, Pi.single_eq_of_ne hne]
        · intro hj; exact (hj (Finset.mem_univ j₀)).elim
      · rw [hs_other i hi]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : (⟨i, j⟩ : Σ k, d k) ≠ ⟨i₀, j₀⟩ := fun heq ↦ hi (congrArg Sigma.fst heq)
        simp [x₀, Pi.single_eq_of_ne hne]
    have hx₀_total : ∑ u, a u * x₀ u = s i₀ := by
      rw [Fintype.sum_sigma]
      simp_rw [hx₀_block]
      rw [Finset.sum_eq_single i₀]
      · intro i _ hi; exact hs_other i hi
      · intro hi; exact (hi (Finset.mem_univ i₀)).elim
    have hbase : (τ, x₀, z) ∈ closure (convexHull ℝ (rankOneSet Set.univ Z a h)) := by
      apply subset_closure; apply subset_convexHull ℝ; rw [mem_rankOneSet_iff]; dsimp only
      refine ⟨mem_univ _, hzZ, ?_, fun u ↦ ?_⟩
      · rw [hx₀_total]
        exact (hle i₀).trans (EReal.coe_le_coe_iff.mpr hti₀_le_τ)
      · by_cases hu : u = ⟨i₀, j₀⟩
        · subst hu; simp [hi₀j₀]
        · simp [x₀, Pi.single_eq_of_ne hu]
    have hxbar : ∀ i : κ, ∑ j : d i, a ⟨i, j⟩ * (x - x₀) ⟨i, j⟩ = 0 := fun i ↦ by
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hsum i, hx₀_block i, sub_self]
    simpa [add_sub_cancel] using
      add_mem_closure_convexHull_rankOneSet_of_partitioned hconn ha hh0 hbase hxbar

/-- **Relaxation of individual complementarity for partitioned graphs.** Under block-disjoint
supports in `Z ⊆ binaryCube (Σ i, d i)`, connected induced block subgraphs of
`cooccurrenceGraph Z`, `∀ u, a u ≠ 0`, and `h 0 = 0`, `rankOneSet Set.univ Z a h` has the same
closed convex hull as the sum-projected image of `rankOneGeneralExt Z a h`. -/
theorem closure_convexHull_rankOneSet_eq_proj_generalExt
    {κ : Type*} {d : κ → Type*} [Fintype κ] [Nonempty κ] [∀ i, Fintype (d i)]
    {Z : Set ((Σ i, d i) → ℝ)} {a : (Σ i, d i) → ℝ} {h : ℝ → EReal}
    (hZ_sub : Z ⊆ binaryCube (Σ i, d i))
    (hdisj : ∀ z ∈ Z, ∀ i₁ i₂ : κ, i₁ ≠ i₂ → (∃ j₁, z ⟨i₁, j₁⟩ ≠ 0) → ∀ j₂, z ⟨i₂, j₂⟩ = 0)
    (hconn : ∀ i : κ, ((cooccurrenceGraph Z).induce {u : Σ k, d k | u.1 = i}).Connected)
    (ha : ∀ u, a u ≠ 0) (hh0 : h 0 = 0) :
    closure (convexHull ℝ (rankOneSet Set.univ Z a h)) =
      closure (convexHull ℝ {p : ℝ × ((Σ i, d i) → ℝ) × ((Σ i, d i) → ℝ) |
        ∃ s w t, (p.2.1, p.2.2, s, w, t) ∈ rankOneGeneralExt Z a h ∧ ∑ i, t i = p.1}) :=
  Subset.antisymm
    (closure_mono (convexHull_mono fun _ hp ↦
      mem_proj_generalExt_of_mem_rankOneSet hZ_sub hdisj hh0 hp))
    (closure_minimal
      (convexHull_min (fun _ hp ↦
        mem_closure_convexHull_rankOneSet_of_mem_proj_generalExt hZ_sub hdisj hconn ha hh0 hp)
        (convex_convexHull ℝ _).closure)
      isClosed_closure)

/-- **Closed convex hull of the multi-block extended set `rankOneGeneralExt`.** When
`Z ⊆ binaryCube (Σ i, d i)`, every block `i : κ` is activated by some `z ∈ Z`, and `h` is proper,
lower semicontinuous, and convex with `h 0 = 0`, `closure (convexHull ℝ (rankOneGeneralExt Z a h))`
replaces each block epigraph and complementarity constraint by `closedPerspective h (s i, w i)` and
replaces `deltaPartition Z` by `convexHull ℝ (deltaPartition Z)`. -/
theorem closure_convexHull_rankOneGeneralExt
    {κ : Type*} {d : κ → Type*} [Finite κ] [∀ i, Fintype (d i)]
    {Z : Set ((Σ i, d i) → ℝ)} {a : (Σ i, d i) → ℝ} {h : ℝ → EReal}
    (hZ_sub : Z ⊆ binaryCube (Σ i, d i))
    (hactive : ∀ i : κ, ∃ z ∈ Z, ∃ j : d i, z ⟨i, j⟩ = 1)
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ (realEpigraph h)) (hh0 : h 0 = 0) :
    closure (convexHull ℝ (rankOneGeneralExt Z a h)) =
      {q : ((Σ i, d i) → ℝ) × ((Σ i, d i) → ℝ) × (κ → ℝ) × (κ → ℝ) × (κ → ℝ) |
        (∀ i, closedPerspective h (q.2.2.1 i, q.2.2.2.1 i) ≤ (q.2.2.2.2 i : EReal)) ∧
        (∀ i, ∑ j : d i, a ⟨i, j⟩ * q.1 ⟨i, j⟩ = q.2.2.1 i) ∧
        (q.2.2.2.1, q.2.1) ∈ convexHull ℝ (deltaPartition Z)} := by
  classical
  cases nonempty_fintype κ
  let eΔLin : ((κ → ℝ) × ((Σ i, d i) → ℝ)) ≃ₗ[ℝ] (κ ⊕ (Σ i, d i) → ℝ) :=
    { toFun := fun q ↦ Sum.elim q.1 q.2
      invFun := fun δ ↦ (fun i ↦ δ (Sum.inl i), fun u ↦ δ (Sum.inr u))
      left_inv := fun _ ↦ rfl
      right_inv := fun δ ↦ by ext (i | u) <;> rfl
      map_add' := fun _ _ ↦ by ext (i | u) <;> rfl
      map_smul' := fun _ _ ↦ by ext (i | u) <;> rfl }
  let φLin : (((Σ i, d i) → ℝ) × ((Σ i, d i) → ℝ) × (κ → ℝ) × (κ → ℝ) × (κ → ℝ)) ≃ₗ[ℝ]
      ((Π i : κ, ℝ × (d i → ℝ)) × (κ → ℝ) × (κ ⊕ (Σ i, d i) → ℝ)) :=
    { toFun := fun q ↦
        (fun i ↦ (q.2.2.1 i, fun j ↦ q.1 ⟨i, j⟩), q.2.2.2.2, eΔLin (q.2.2.2.1, q.2.1))
      invFun := fun r ↦
        (fun u ↦ (r.1 u.1).2 u.2, fun u ↦ r.2.2 (Sum.inr u),
          fun i ↦ (r.1 i).1, fun i ↦ r.2.2 (Sum.inl i), r.2.1)
      left_inv := fun _ ↦ rfl
      right_inv := fun r ↦ by
        refine Prod.ext (funext fun _ ↦ rfl) (Prod.ext rfl ?_)
        ext (i | u) <;> rfl
      map_add' := fun _ _ ↦ by
        refine Prod.ext (funext fun _ ↦ rfl) (Prod.ext rfl ?_)
        ext (i | u) <;> rfl
      map_smul' := fun _ _ ↦ by
        refine Prod.ext (funext fun _ ↦ rfl) (Prod.ext rfl ?_)
        ext (i | u) <;> rfl }
  let φ : (((Σ i, d i) → ℝ) × ((Σ i, d i) → ℝ) × (κ → ℝ) × (κ → ℝ) × (κ → ℝ)) ≃L[ℝ]
      ((Π i : κ, ℝ × (d i → ℝ)) × (κ → ℝ) × (κ ⊕ (Σ i, d i) → ℝ)) :=
    { φLin with
      continuous_toFun := φLin.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := φLin.symm.toLinearMap.continuous_of_finiteDimensional }
  have hφ_apply : ∀ q,
      φ q = (fun i ↦ (q.2.2.1 i, fun j ↦ q.1 ⟨i, j⟩), q.2.2.2.2, eΔLin (q.2.2.2.1, q.2.1)) :=
    fun _ ↦ rfl
  have hφ_symm_apply : ∀ r,
      φ.symm r =
        (fun u ↦ (r.1 u.1).2 u.2, fun u ↦ r.2.2 (Sum.inr u),
          fun i ↦ (r.1 i).1, fun i ↦ r.2.2 (Sum.inl i), r.2.1) :=
    fun _ ↦ rfl
  let π₁ : ∀ i : κ, (ℝ × (d i → ℝ)) →ₗ[ℝ] ℝ := fun i ↦ LinearMap.fst ℝ ℝ (d i → ℝ)
  let C_map : ∀ i : κ, (ℝ × (d i → ℝ)) →ₗ[ℝ] ℝ := fun i ↦
    { toFun := fun sx ↦ (∑ j : d i, a ⟨i, j⟩ * sx.2 j) - sx.1
      map_add' := fun u v ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun c u ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_sub, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring }
  let C_cone : ∀ _ : κ, PointedCone ℝ ℝ := fun _ ↦ ⊥
  let Δ : Set (κ ⊕ (Σ i, d i) → ℝ) := eΔLin '' deltaPartition Z
  have hΔ_sub : Δ ⊆ binaryCube (κ ⊕ (Σ i, d i)) := by
    rintro _ ⟨⟨w, z⟩, hwz, rfl⟩
    rw [mem_binaryCube_iff]
    rw [mem_deltaPartition_iff] at hwz
    rintro (i | u)
    · exact hwz.1 i
    · exact mem_binaryCube_iff.mp (hZ_sub hwz.2.1) u
  have hΔ_act : ∀ i : κ, ∃ δ ∈ Δ, δ (Sum.inl i) = 1 := by
    intro i
    obtain ⟨z, hzZ, j₀, hj₀⟩ := hactive i
    have hmem : ((Pi.single i (1 : ℝ) : κ → ℝ), z) ∈ deltaPartition Z := by
      rw [mem_deltaPartition_iff]; dsimp only
      refine ⟨fun k ↦ by by_cases hk : k = i <;> simp [hk], hzZ, fun k ↦ ?_⟩
      by_cases hk : k = i
      · subst hk
        simp only [Pi.single_eq_same]
        rw [← hj₀]
        exact Finset.single_le_sum (fun j _ ↦ nonneg_of_mem_binaryCube (hZ_sub hzZ) ⟨k, j⟩)
          (Finset.mem_univ j₀)
      · rw [Pi.single_eq_of_ne hk]
        exact Finset.sum_nonneg fun j _ ↦ nonneg_of_mem_binaryCube (hZ_sub hzZ) ⟨k, j⟩
    have heval : (eΔLin ((Pi.single i (1 : ℝ) : κ → ℝ), z)) (Sum.inl i) = 1 := by
      change (Pi.single i (1 : ℝ) : κ → ℝ) i = 1
      simp
    exact ⟨eΔLin ((Pi.single i 1 : κ → ℝ), z), ⟨((Pi.single i 1 : κ → ℝ), z), hmem, rfl⟩, heval⟩
  have hC_closed : ∀ i : κ, IsClosed ((C_cone i : Set ℝ)) := fun _ ↦ by
    have hbot : ((⊥ : PointedCone ℝ ℝ) : Set ℝ) = {0} := by ext r; simp
    rw [hbot]; exact isClosed_singleton
  have himg_ext : φ '' rankOneGeneralExt Z a h =
      auxSetW Sum.inl π₁ C_map C_cone (fun _ ↦ h) Δ := by
    ext r
    have hmem : r ∈ φ '' rankOneGeneralExt Z a h ↔ φ.symm r ∈ rankOneGeneralExt Z a h :=
      ⟨fun ⟨q, hq, hqr⟩ ↦ hqr ▸ (φ.symm_apply_apply q).symm ▸ hq,
        fun hr ↦ ⟨φ.symm r, hr, φ.apply_symm_apply r⟩⟩
    rw [hmem, mem_rankOneGeneralExt_iff, mem_auxSetW_iff, hφ_symm_apply]
    have hΔ_iff : r.2.2 ∈ Δ ↔
        (fun i ↦ r.2.2 (Sum.inl i), fun u ↦ r.2.2 (Sum.inr u)) ∈ deltaPartition Z := by
      change r.2.2 ∈ eΔLin '' deltaPartition Z ↔ eΔLin.symm r.2.2 ∈ deltaPartition Z
      exact ⟨fun ⟨p, hp, hpr⟩ ↦ hpr ▸ (eΔLin.symm_apply_apply p).symm ▸ hp,
        fun hr ↦ ⟨eΔLin.symm r.2.2, hr, eΔLin.apply_symm_apply r.2.2⟩⟩
    simp only [hΔ_iff, π₁, C_map, C_cone, LinearMap.fst_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.mem_bot, sub_eq_zero]
    tauto
  have hcl_img : φ '' closure (convexHull ℝ (rankOneGeneralExt Z a h)) =
      {r | r.2.2 ∈ convexHull ℝ Δ ∧
        (∀ i : κ, closedPerspective h (π₁ i (r.1 i), r.2.2 (Sum.inl i)) ≤ (r.2.1 i : EReal)) ∧
        (∀ i : κ, C_map i (r.1 i) ∈ C_cone i)} := by
    rw [show (φ : _ → _) = φ.toHomeomorph from rfl, φ.toHomeomorph.image_closure,
      show (φ.toHomeomorph : _ → _) = φLin.toLinearMap from rfl,
      LinearMap.image_convexHull,
      show (φLin.toLinearMap : _ → _) = φ from rfl, himg_ext]
    exact closure_convexHull_auxSetW Sum.inl π₁ C_map C_cone hC_closed
      (fun _ ↦ hh) (fun _ ↦ hlsc) (fun _ ↦ hconv) (fun _ ↦ hh0) hΔ_sub hΔ_act
  have hΔ_hull : ∀ p : (κ → ℝ) × ((Σ i, d i) → ℝ),
      eΔLin p ∈ convexHull ℝ Δ ↔ p ∈ convexHull ℝ (deltaPartition Z) := by
    intro p
    change eΔLin p ∈ convexHull ℝ (eΔLin.toLinearMap '' deltaPartition Z) ↔
      p ∈ convexHull ℝ (deltaPartition Z)
    rw [← eΔLin.toLinearMap.image_convexHull]
    exact eΔLin.injective.mem_set_image
  ext q
  rw [← φ.injective.mem_set_image, hcl_img, hφ_apply]
  have heΔ_inl : ∀ i : κ, (eΔLin (q.2.2.2.1, q.2.1)) (Sum.inl i) = q.2.2.2.1 i := fun _ ↦ rfl
  simp only [mem_ofPred_eq, hΔ_hull, heΔ_inl, π₁, C_map, C_cone, LinearMap.fst_apply,
    LinearMap.coe_mk, AddHom.coe_mk, Submodule.mem_bot, sub_eq_zero]
  tauto

/-- **Extended formulation for unconstrained rank-one sets with partitioned co-occurrence graph.**
When `Z ⊆ binaryCube (Σ i, d i)` has block-disjoint supports, each induced block subgraph of
`cooccurrenceGraph Z` is connected, every block is activated by some `z ∈ Z`, `∀ u, a u ≠ 0`, and
`h : ℝ → EReal` is proper, lower semicontinuous, and convex with `h 0 = 0`, the closed convex hull
of `rankOneSet Set.univ Z a h` is described by introducing block indicator variables `w : κ → ℝ`
with `∑ i, closedPerspective h (∑ j, a ⟨i, j⟩ * x ⟨i, j⟩, w i) ≤ (τ : EReal)` and
`(w, z) ∈ convexHull ℝ (deltaPartition Z)`. -/
theorem closure_convexHull_rankOneSet_of_partitioned
    {κ : Type*} {d : κ → Type*} [Fintype κ] [Nonempty κ] [∀ i, Fintype (d i)]
    {Z : Set ((Σ i, d i) → ℝ)} {a : (Σ i, d i) → ℝ} {h : ℝ → EReal}
    (hZ_sub : Z ⊆ binaryCube (Σ i, d i))
    (hdisj : ∀ z ∈ Z, ∀ i₁ i₂ : κ, i₁ ≠ i₂ → (∃ j₁, z ⟨i₁, j₁⟩ ≠ 0) → ∀ j₂, z ⟨i₂, j₂⟩ = 0)
    (hconn : ∀ i : κ, ((cooccurrenceGraph Z).induce {u : Σ k, d k | u.1 = i}).Connected)
    (hactive : ∀ i : κ, ∃ z ∈ Z, ∃ j : d i, z ⟨i, j⟩ = 1)
    (ha : ∀ u, a u ≠ 0) (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ (realEpigraph h)) (hh0 : h 0 = 0) :
    closure (convexHull ℝ (rankOneSet Set.univ Z a h)) =
      {p : ℝ × ((Σ i, d i) → ℝ) × ((Σ i, d i) → ℝ) | ∃ w : κ → ℝ,
        ∑ i : κ, closedPerspective h (∑ j : d i, a ⟨i, j⟩ * p.2.1 ⟨i, j⟩, w i) ≤ (p.1 : EReal) ∧
        (w, p.2.2) ∈ convexHull ℝ (deltaPartition Z)} := by
  rw [closure_convexHull_rankOneSet_eq_proj_generalExt hZ_sub hdisj hconn ha hh0]
  let L : (((Σ i, d i) → ℝ) × ((Σ i, d i) → ℝ) × (κ → ℝ) × (κ → ℝ) × (κ → ℝ)) →ₗ[ℝ]
      (ℝ × ((Σ i, d i) → ℝ) × ((Σ i, d i) → ℝ)) :=
    { toFun := fun q ↦ (∑ i : κ, q.2.2.2.2 i, q.1, q.2.1)
      map_add' := fun u v ↦ by
        exact Prod.ext (by simp [Finset.sum_add_distrib]) (Prod.ext rfl rfl)
      map_smul' := fun c u ↦ by
        exact Prod.ext (by simp [Finset.mul_sum]) (Prod.ext rfl rfl) }
  have hproj_eq : {p : ℝ × ((Σ i, d i) → ℝ) × ((Σ i, d i) → ℝ) |
      ∃ s w t, (p.2.1, p.2.2, s, w, t) ∈ rankOneGeneralExt Z a h ∧ ∑ i, t i = p.1} =
      L '' rankOneGeneralExt Z a h := by
    ext ⟨τ, x, z⟩
    simp only [mem_ofPred_eq, mem_image, Prod.exists, L, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨s, w, t, hq, hsum⟩
      exact ⟨x, z, s, w, t, hq, Prod.ext hsum rfl⟩
    · rintro ⟨x', z', s, w, t, hq, heq⟩
      cases heq
      exact ⟨s, w, t, hq, rfl⟩
  rw [hproj_eq, ← L.image_convexHull]
  have hcl_ext :=
    closure_convexHull_rankOneGeneralExt (a := a) hZ_sub hactive hh hlsc hconv hh0
  have hrec : (convexHull ℝ (rankOneGeneralExt Z a h)).Nonempty →
      ∀ η ∈ Set.recessionCone ℝ (closure (convexHull ℝ (rankOneGeneralExt Z a h))),
        L η = 0 → η = 0 := by
    rintro _ ⟨dx, dz, ds, dw, dt⟩ hη hLη
    have hL_eq : ∑ i : κ, dt i = 0 ∧ dx = 0 ∧ dz = 0 := by
      simpa [L, Prod.ext_iff] using hLη
    obtain ⟨hdtsum, rfl, rfl⟩ := hL_eq
    obtain ⟨i_any⟩ := ‹Nonempty κ›
    obtain ⟨z₀, hz₀Z, -, -⟩ := hactive i_any
    let q₀ : ((Σ i, d i) → ℝ) × ((Σ i, d i) → ℝ) × (κ → ℝ) × (κ → ℝ) × (κ → ℝ) :=
      (0, z₀, 0, 0, 0)
    have hq₀_mem : q₀ ∈ closure (convexHull ℝ (rankOneGeneralExt Z a h)) := by
      apply subset_closure; apply subset_convexHull ℝ; rw [mem_rankOneGeneralExt_iff]
      refine ⟨fun _ ↦ by simp [q₀, hh0], fun _ ↦ by simp [q₀], fun _ ↦ by simp [q₀], ?_⟩
      rw [mem_deltaPartition_iff]
      exact ⟨fun _ ↦ Or.inl rfl, hz₀Z,
        fun i ↦ Finset.sum_nonneg fun j _ ↦ nonneg_of_mem_binaryCube (hZ_sub hz₀Z) ⟨i, j⟩⟩
    have hstep : ∀ r : ℝ, 0 ≤ r →
        q₀ + r • ((0 : (Σ i, d i) → ℝ), (0 : (Σ i, d i) → ℝ), ds, dw, dt) ∈
          closure (convexHull ℝ (rankOneGeneralExt Z a h)) :=
      fun r hr ↦ Set.mem_recessionCone.mp hη q₀ hq₀_mem r hr
    have hds : ds = 0 := by
      have h1 := hstep 1 zero_le_one
      rw [hcl_ext] at h1
      ext i
      have h1i := h1.2.1 i
      simpa [q₀] using h1i.symm
    have hdw : dw = 0 := by
      ext i
      refine eq_zero_of_forall_nonneg_mem_Icc (x := 0) fun r hr ↦ ?_
      have hr_mem := hstep r hr
      rw [hcl_ext] at hr_mem
      simpa [q₀] using mem_Icc_fst_of_mem_convexHull_deltaPartition hr_mem.2.2 i
    have hdt_nonneg : ∀ i : κ, 0 ≤ dt i := fun i ↦ by
      have h1 := hstep 1 zero_le_one
      rw [hcl_ext] at h1
      have h1i := h1.1 i
      simp only [q₀, one_smul, Prod.fst_add, Prod.snd_add, zero_add, hds, hdw, Pi.zero_apply] at h1i
      have h0 := closedPerspective_zero hh
      change closedPerspective h (0, 0) = 0 at h0
      rw [h0] at h1i
      exact EReal.coe_nonneg.mp h1i
    have hdt : dt = 0 := funext fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hdt_nonneg k).mp hdtsum i (Finset.mem_univ i)
    simp [hds, hdw, hdt]
  rw [(convex_convexHull ℝ _).closure_linear_image_eq_image_closure L hrec, hcl_ext]
  ext ⟨τ, x, z⟩
  simp only [mem_image, Prod.exists, mem_ofPred_eq, L, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · rintro ⟨x', z', s, w, t, ⟨hpersp, hsum, hwz⟩, heq⟩
    have hτ : ∑ i : κ, t i = τ := congrArg Prod.fst heq
    have hx : x' = x := congrArg (Prod.fst ∘ Prod.snd) heq
    have hz : z' = z := congrArg (Prod.snd ∘ Prod.snd) heq
    subst hx; subst hz
    refine ⟨w, ?_, hwz⟩
    rw [← exists_sum_eq_of_ereal_le_iff (fun i ↦ (isProper_closedPerspective hh).ne_bot _) τ]
    exact ⟨t, fun i ↦ by simpa [hsum i] using hpersp i, hτ⟩
  · rintro ⟨w, hle, hwz⟩
    rw [← exists_sum_eq_of_ereal_le_iff (fun i ↦ (isProper_closedPerspective hh).ne_bot _) τ] at hle
    obtain ⟨t, ht_le, ht_sum⟩ := hle
    exact ⟨x, z, fun i ↦ ∑ j : d i, a ⟨i, j⟩ * x ⟨i, j⟩, w, t, ⟨ht_le, fun _ ↦ rfl, hwz⟩,
      Prod.ext ht_sum rfl⟩

end PartitionedGraph

/-! ### Positive Joint-Hypothesis Witness -/

section Witnesses

private lemma convex_realEpigraph_sq_real_part :
    Convex ℝ (realEpigraph fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  simp only [mem_realEpigraph_iff, EReal.coe_le_coe_iff, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
    Prod.smul_snd, smul_eq_mul] at hq₁ hq₂ ⊢
  have hdiff : 0 ≤ a * b * (q₁.2 - q₂.2) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  have hid : (a * q₁.2 + b * q₂.2) ^ 2 + a * b * (q₁.2 - q₂.2) ^ 2 =
      (a + b) * (a * q₁.2 ^ 2 + b * q₂.2 ^ 2) := by ring
  rw [hab, one_mul] at hid
  linarith [mul_le_mul_of_nonneg_left hq₁ ha, mul_le_mul_of_nonneg_left hq₂ hb]

/-- **Positive joint-hypothesis witness for the partitioned co-occurrence graph formulation.**
On `κ = Fin 2` and `d = fun _ ↦ Fin 2`, with the block-disjoint set `Z = {0, zBlock0, zBlock1}`
having two connected components, `a = 1`, and `h(s) = s ^ 2`, all hypotheses of
`closure_convexHull_rankOneSet_of_partitioned` hold simultaneously, its closed convex hull identity
is instantiated, and the fractional point `(4, fun _ ↦ 1 / 2, fun _ ↦ 1 / 2)` belongs to
`closure (convexHull ℝ (rankOneSet Set.univ Z a h))`. -/
theorem exists_rankOne_partitioned_witness :
    ∃ (Z : Set ((Σ _ : Fin 2, Fin 2) → ℝ)) (a : (Σ _ : Fin 2, Fin 2) → ℝ) (h : ℝ → EReal),
      Z ⊆ binaryCube (Σ _ : Fin 2, Fin 2) ∧
      (∀ z ∈ Z, ∀ i₁ i₂ : Fin 2, i₁ ≠ i₂ → (∃ j₁, z ⟨i₁, j₁⟩ ≠ 0) → ∀ j₂, z ⟨i₂, j₂⟩ = 0) ∧
      (∀ i : Fin 2,
        ((cooccurrenceGraph Z).induce {u : Σ _ : Fin 2, Fin 2 | u.1 = i}).Connected) ∧
      (∀ i : Fin 2, ∃ z ∈ Z, ∃ j : Fin 2, z ⟨i, j⟩ = 1) ∧
      (∀ u, a u ≠ 0) ∧ TauCeti.IsProper h ∧ LowerSemicontinuous h ∧
      Convex ℝ (realEpigraph h) ∧ h 0 = 0 ∧
      closure (convexHull ℝ (rankOneSet Set.univ Z a h)) =
        {p : ℝ × ((Σ _ : Fin 2, Fin 2) → ℝ) × ((Σ _ : Fin 2, Fin 2) → ℝ) | ∃ w : Fin 2 → ℝ,
          ∑ i : Fin 2,
            closedPerspective h (∑ j : Fin 2, a ⟨i, j⟩ * p.2.1 ⟨i, j⟩, w i) ≤ (p.1 : EReal) ∧
          (w, p.2.2) ∈ convexHull ℝ (deltaPartition Z)} ∧
      ((4 : ℝ), (fun _ : Σ _ : Fin 2, Fin 2 ↦ (1 / 2 : ℝ)),
          (fun _ : Σ _ : Fin 2, Fin 2 ↦ (1 / 2 : ℝ))) ∈
        closure (convexHull ℝ (rankOneSet Set.univ Z a h)) := by
  let zBlock0 : (Σ _ : Fin 2, Fin 2) → ℝ := fun u ↦ if u.1 = 0 then 1 else 0
  let zBlock1 : (Σ _ : Fin 2, Fin 2) → ℝ := fun u ↦ if u.1 = 1 then 1 else 0
  let Z : Set ((Σ _ : Fin 2, Fin 2) → ℝ) := {0, zBlock0, zBlock1}
  let a : (Σ _ : Fin 2, Fin 2) → ℝ := fun _ ↦ 1
  let h : ℝ → EReal := fun s ↦ ((s ^ 2 : ℝ) : EReal)
  have hZ_sub : Z ⊆ binaryCube (Σ _ : Fin 2, Fin 2) := by
    rintro z (rfl | rfl | rfl)
    · rw [mem_binaryCube_iff]; intro _; exact Or.inl rfl
    · rw [mem_binaryCube_iff]; rintro ⟨i, j⟩; fin_cases i <;> simp [zBlock0]
    · rw [mem_binaryCube_iff]; rintro ⟨i, j⟩; fin_cases i <;> simp [zBlock1]
  have hdisj : ∀ z ∈ Z, ∀ i₁ i₂ : Fin 2, i₁ ≠ i₂ →
      (∃ j₁, z ⟨i₁, j₁⟩ ≠ 0) → ∀ j₂, z ⟨i₂, j₂⟩ = 0 := by
    rintro z (rfl | rfl | rfl) i₁ i₂ hne ⟨j₁, hj₁⟩ j₂
    · exact False.elim (hj₁ rfl)
    · fin_cases i₁ <;> fin_cases i₂ <;> simp [zBlock0] at hne hj₁ ⊢
    · fin_cases i₁ <;> fin_cases i₂ <;> simp [zBlock1] at hne hj₁ ⊢
  have hconn : ∀ i : Fin 2,
      ((cooccurrenceGraph Z).induce {u : Σ _ : Fin 2, Fin 2 | u.1 = i}).Connected := by
    intro i
    have : Nonempty {u : Σ _ : Fin 2, Fin 2 | u.1 = i} := ⟨⟨⟨i, 0⟩, rfl⟩⟩
    refine ⟨fun u v ↦ ?_⟩
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl _
    · refine SimpleGraph.Adj.reachable ?_
      change (cooccurrenceGraph Z).Adj u.1 v.1
      rw [cooccurrenceGraph_adj]
      refine ⟨fun hEq ↦ huv (Subtype.ext hEq), ?_⟩
      rcases u with ⟨⟨i₁, j₁⟩, hi₁⟩
      rcases v with ⟨⟨i₂, j₂⟩, hi₂⟩
      dsimp only [mem_ofPred_eq] at hi₁ hi₂
      cases hi₁; cases hi₂
      fin_cases i
      · exact ⟨zBlock0, Or.inr (Or.inl rfl), by simp [zBlock0], by simp [zBlock0]⟩
      · exact ⟨zBlock1, Or.inr (Or.inr rfl), by simp [zBlock1], by simp [zBlock1]⟩
  have hactive : ∀ i : Fin 2, ∃ z ∈ Z, ∃ j : Fin 2, z ⟨i, j⟩ = 1 := by
    intro i
    fin_cases i
    · exact ⟨zBlock0, Or.inr (Or.inl rfl), 0, by simp [zBlock0]⟩
    · exact ⟨zBlock1, Or.inr (Or.inr rfl), 0, by simp [zBlock1]⟩
  have ha : ∀ u, a u ≠ 0 := fun _ ↦ one_ne_zero
  have hh : TauCeti.IsProper h := TauCeti.isProper_coe _
  have hlsc : LowerSemicontinuous h :=
    (continuous_coe_real_ereal.comp (continuous_pow 2)).lowerSemicontinuous
  have hconv : Convex ℝ (realEpigraph h) := convex_realEpigraph_sq_real_part
  have hh0 : h 0 = 0 := by simp [h]
  have heq := closure_convexHull_rankOneSet_of_partitioned
    hZ_sub hdisj hconn hactive ha hh hlsc hconv hh0
  refine ⟨Z, a, h, hZ_sub, hdisj, hconn, hactive, ha, hh, hlsc, hconv, hh0, heq, ?_⟩
  rw [heq]
  refine ⟨fun _ ↦ (1 / 2 : ℝ), ?_, ?_⟩
  · have hblock : ∀ i : Fin 2, ∑ j : Fin 2, a ⟨i, j⟩ * (1 / 2 : ℝ) = 1 := fun _ ↦ by
      simp only [Fin.sum_univ_two, a, one_mul]; norm_num
    rw [Fin.sum_univ_two, hblock 0]
    dsimp only
    rw [closedPerspective_of_pos h (by norm_num : (0 : ℝ) < 1 / 2)]
    simp only [h, smul_eq_mul, mul_one, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    norm_num
  · have h0d : ((Pi.single 0 (1 : ℝ) : Fin 2 → ℝ), zBlock0) ∈ deltaPartition Z := by
      rw [mem_deltaPartition_iff]
      refine ⟨fun i ↦ by fin_cases i <;> simp, Or.inr (Or.inl rfl), fun i ↦ ?_⟩
      fin_cases i <;> simp [zBlock0]
    have h1d : ((Pi.single 1 (1 : ℝ) : Fin 2 → ℝ), zBlock1) ∈ deltaPartition Z := by
      rw [mem_deltaPartition_iff]
      refine ⟨fun i ↦ by fin_cases i <;> simp, Or.inr (Or.inr rfl), fun i ↦ ?_⟩
      fin_cases i <;> simp [zBlock1]
    have hcomb : ((fun _ : Fin 2 ↦ (1 / 2 : ℝ)), (fun _ : Σ _ : Fin 2, Fin 2 ↦ (1 / 2 : ℝ))) =
        (1 / 2 : ℝ) • ((Pi.single 0 (1 : ℝ) : Fin 2 → ℝ), zBlock0) +
        (1 / 2 : ℝ) • ((Pi.single 1 (1 : ℝ) : Fin 2 → ℝ), zBlock1) := by
      ext i
      · fin_cases i <;> simp
      · rcases i with ⟨k, j⟩
        fin_cases k <;> simp [zBlock0, zBlock1]
    rw [hcomb]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ h0d) (subset_convexHull ℝ _ h1d)
      (by norm_num) (by norm_num) (by norm_num)

end Witnesses

end Papers.arxiv_2303_18158

end
end
