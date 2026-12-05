module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Michael J. Carley, "A Fast Multipole Method for axisymmetric
domains", arXiv:2301.01179 (2023), https://arxiv.org/abs/2301.01179v1. Original
paper copyright (c) 2023 Michael J. Carley, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2301_01179.Derivatives
public import Papers.arxiv_2301_01179.Moments
public import Papers.arxiv_2301_01179.Taylor

import Mathlib.Tactic

/-!
# Axisymmetric Fast Multipole Algorithm, Analytic Error Bounds, and Convergence

Formalization of Section 3 (, Algorithm 1 , lines 691–765)
and Section 4 (, , lines 766–893) of
Michael J. Carley, *A Fast Multipole Method for axisymmetric domains* (`arXiv:2301.01179`).

## Main declarations

- **Quadtree source partitioning**: `Papers.arxiv_2301_01179.sourcesInBox`,
  `Papers.arxiv_2301_01179.mem_sourcesInBox_iff`,
  `Papers.arxiv_2301_01179.ancestorBox_assignBox`,
  `Papers.arxiv_2301_01179.sourcesInBox_eq_biUnion_ancestorBox`,
  `Papers.arxiv_2301_01179.sourcesInBox_biUnion_childBoxes`,
  `Papers.arxiv_2301_01179.pairwiseDisjoint_sourcesInBox_childBoxes`,
  `Papers.arxiv_2301_01179.sourcesInBox_biUnion_univ`,
  `Papers.arxiv_2301_01179.pairwiseDisjoint_sourcesInBox_univ`.
- **Upward pass (`M2M`)**: `Papers.arxiv_2301_01179.leafBoxMoments`,
  `Papers.arxiv_2301_01179.upwardMoments`,
  `Papers.arxiv_2301_01179.upwardMoments_eq_sourceMoments`.
- **Downward pass (`S2L` and `L2L`)**: `Papers.arxiv_2301_01179.canonicalGnbarTable`,
  `Papers.arxiv_2301_01179.evalLocal_s2lShift_canonicalGnbarTable`,
  `Papers.arxiv_2301_01179.downwardLocal`,
  `Papers.arxiv_2301_01179.evalLocal_downwardLocal_eq_sum_s2l`,
  `Papers.arxiv_2301_01179.evalLocal_downwardLocal_eq_sum_trivariateTaylor`.
- **Final evaluation, analytic error bounds, and convergence**:
  `Papers.arxiv_2301_01179.fmmModalField`,
  `Papers.arxiv_2301_01179.farSources`,
  `Papers.arxiv_2301_01179.fmmModalField_sub_directModalField_eq`,
  `Papers.arxiv_2301_01179.fmmModalField_eq_directModalField_of_taylorExact`,
  `Papers.arxiv_2301_01179.norm_fmmModalField_sub_directModalField_le`,
  `Papers.arxiv_2301_01179.norm_fmmModalField_sub_directModalField_le_analytic`,
  `Papers.arxiv_2301_01179.tendsto_fmmModalField_atTop`.
- **Relative modal error and intended-domain witnesses**:
  `Papers.arxiv_2301_01179.maxModalAbsError`,
  `Papers.arxiv_2301_01179.maxDirectModalNorm`,
  `Papers.arxiv_2301_01179.relativeModalError`,
  `Papers.arxiv_2301_01179.relativeModalError_nonneg`,
  `Papers.arxiv_2301_01179.relativeModalError_eq_zero_of_eq`,
  `Papers.arxiv_2301_01179.relativeModalError_le`,
  `Papers.arxiv_2301_01179.relativeModalError_le_analytic`,
  `Papers.arxiv_2301_01179.tendsto_relativeModalError_atTop`,
  `Papers.arxiv_2301_01179.concrete_fmm_end_to_end_witness`,
  `Papers.arxiv_2301_01179.concrete_fmm_off_center_witness`.

## Source correspondence

Corresponds to `carley2023.tex` (`arXiv:2301.01179`):
- Section 3 (, Algorithm 1 , lines 691–765): leaf source
  assignment (`sourcesInBox`), leaf moment initialization (`leafBoxMoments`), upward `M2M` pass
  from level `d - 1` down to `2` (`upwardMoments`, `upwardMoments_eq_sourceMoments`), downward
  `L2L` and four-quadrant `S2L` pass from level `2` up to `d` (`canonicalGnbarTable`,
  `downwardLocal`, `evalLocal_downwardLocal_eq_sum_s2l`,
  `evalLocal_downwardLocal_eq_sum_trivariateTaylor`), and leaf field evaluation combining local
  expansion with direct neighbor interactions (`fmmModalField`,
  `fmmModalField_sub_directModalField_eq`).
- Section 4 (, , lines 766–893): convergence and
  analytic geometric truncation error bounds (`fmmModalField_eq_directModalField_of_taylorExact`,
  `norm_fmmModalField_sub_directModalField_le`,
  `norm_fmmModalField_sub_directModalField_le_analytic`, `tendsto_fmmModalField_atTop`) and
  maximum relative modal error `ε^{(n)} = max |Φ^{(n)}_{FMM} - Φ^{(n)}_D| / max |Φ^{(n)}_D|`
  (`relativeModalError`, `relativeModalError_nonneg`, `relativeModalError_eq_zero_of_eq`,
  `relativeModalError_le`, `relativeModalError_le_analytic`,
  `tendsto_relativeModalError_atTop`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_01179

open PaperLib
open scoped Topology

/-! ### Quadtree source assignment and partition lemmas -/

section SourcePartition

/-- Finite subset of `sources` assigned to box `b : Quadtree.Box ℓ` inside `[0, L] × [0, L]`. -/
noncomputable def sourcesInBox {ι : Type*} (L : ℝ) (ℓ : ℕ) (b : Quadtree.Box ℓ)
    (sources : Finset ι) (r_s z_s : ι → ℝ) : Finset ι :=
  @Finset.filter ι
    (fun q ↦ (r_s q ∈ Set.Icc 0 L ∧ z_s q ∈ Set.Icc 0 L) ∧ assignBox L ℓ (r_s q, z_s q) = b)
    (Classical.decPred _) sources

/-- Unfolding identity for `Papers.arxiv_2301_01179.sourcesInBox`. -/
lemma sourcesInBox_def {ι : Type*} (L : ℝ) (ℓ : ℕ) (b : Quadtree.Box ℓ)
    (sources : Finset ι) (r_s z_s : ι → ℝ) :
    sourcesInBox L ℓ b sources r_s z_s =
      @Finset.filter ι
        (fun q ↦ (r_s q ∈ Set.Icc 0 L ∧ z_s q ∈ Set.Icc 0 L) ∧ assignBox L ℓ (r_s q, z_s q) = b)
        (Classical.decPred _) sources := rfl

/-- Membership characterization for `Papers.arxiv_2301_01179.sourcesInBox`. -/
@[simp, grind =]
theorem mem_sourcesInBox_iff {ι : Type*} (L : ℝ) (ℓ : ℕ) (b : Quadtree.Box ℓ)
    (sources : Finset ι) (r_s z_s : ι → ℝ) (q : ι) :
    q ∈ sourcesInBox L ℓ b sources r_s z_s ↔
      q ∈ sources ∧
        (r_s q ∈ Set.Icc 0 L ∧ z_s q ∈ Set.Icc 0 L) ∧ assignBox L ℓ (r_s q, z_s q) = b := by
  simp [sourcesInBox_def]

@[simp, grind =]
theorem sourcesInBox_empty {ι : Type*} (L : ℝ) (ℓ : ℕ) (b : Quadtree.Box ℓ)
    (r_s z_s : ι → ℝ) :
    sourcesInBox L ℓ b (∅ : Finset ι) r_s z_s = ∅ := by
  ext q; simp

/-- Passing to the level-`k` ancestor box commutes with `assignBox` on `[0, L] × [0, L]`. -/
theorem ancestorBox_assignBox {L : ℝ} (hL : 0 < L) {k m : ℕ} (h : k ≤ m) (p : ℝ × ℝ)
    (hp : p.1 ∈ Set.Icc 0 L ∧ p.2 ∈ Set.Icc 0 L) :
    ancestorBox k m h (assignBox L m p) = assignBox L k p := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hanc := (ancestorBox_trans hn (Nat.le_succ n) (assignBox L (n + 1) p)).symm
    rw [ancestorBox_succ_right, parent_assignBox hL n p hp] at hanc
    rw [hanc, ih]

/-- Every coarse-box source set `sourcesInBox L k c` equals the disjoint union of
`sourcesInBox L d a` over all level-`d` descendant boxes `a` with `ancestorBox k d hk a = c`. -/
theorem sourcesInBox_eq_biUnion_ancestorBox {ι : Type*} [DecidableEq ι] {L : ℝ} (hL : 0 < L)
    {k d : ℕ} (hk : k ≤ d) (c : Quadtree.Box k)
    (sources : Finset ι) (r_s z_s : ι → ℝ) :
    sourcesInBox L k c sources r_s z_s =
      (Finset.univ.filter fun a : Quadtree.Box d ↦ ancestorBox k d hk a = c).biUnion
        (fun a ↦ sourcesInBox L d a sources r_s z_s) := by
  ext q
  simp only [mem_sourcesInBox_iff, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨hq_mem, hq_dom, rfl⟩
    exact ⟨assignBox L d (r_s q, z_s q),
      ancestorBox_assignBox hL hk (r_s q, z_s q) hq_dom, hq_mem, hq_dom, rfl⟩
  · rintro ⟨a, rfl, hq_mem, hq_dom, rfl⟩
    exact ⟨hq_mem, hq_dom, (ancestorBox_assignBox hL hk (r_s q, z_s q) hq_dom).symm⟩

/-- The union of `sourcesInBox` over the four children `b.childrenFinset` equals `sourcesInBox` of
`b`. -/
theorem sourcesInBox_biUnion_childBoxes {ι : Type*} [DecidableEq ι] {L : ℝ} (hL : 0 < L) (ℓ : ℕ)
    (b : Quadtree.Box ℓ) (sources : Finset ι) (r_s z_s : ι → ℝ) :
    b.childrenFinset.biUnion (fun c ↦ sourcesInBox L (ℓ + 1) c sources r_s z_s) =
      sourcesInBox L ℓ b sources r_s z_s := by
  ext q
  simp only [Finset.mem_biUnion, Quadtree.mem_childrenFinset, mem_sourcesInBox_iff]
  constructor
  · rintro ⟨_, rfl, hq_mem, hq_dom, rfl⟩
    exact ⟨hq_mem, hq_dom, (parent_assignBox hL ℓ (r_s q, z_s q) hq_dom).symm⟩
  · rintro ⟨hq_mem, hq_dom, rfl⟩
    exact ⟨assignBox L (ℓ + 1) (r_s q, z_s q),
      parent_assignBox hL ℓ (r_s q, z_s q) hq_dom, hq_mem, hq_dom, rfl⟩

/-- Distinct children of `b` have pairwise disjoint `sourcesInBox` sets. -/
theorem pairwiseDisjoint_sourcesInBox_childBoxes {ι : Type*} (L : ℝ) (ℓ : ℕ)
    (b : Quadtree.Box ℓ) (sources : Finset ι) (r_s z_s : ι → ℝ) :
    ((b.childrenFinset : Set (Quadtree.Box (ℓ + 1)))).PairwiseDisjoint
      (fun c ↦ sourcesInBox L (ℓ + 1) c sources r_s z_s) := by
  intro c₁ _ c₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro q hq₁ hq₂
  rw [mem_sourcesInBox_iff] at hq₁ hq₂
  obtain ⟨_, _, rfl⟩ := hq₁
  obtain ⟨_, _, rfl⟩ := hq₂
  exact hne rfl

/-- All sources lying in `[0, L] × [0, L]` are partitioned across the `4 ^ ℓ` boxes at level `ℓ`.
-/
theorem sourcesInBox_biUnion_univ {ι : Type*} [DecidableEq ι] (L : ℝ) (ℓ : ℕ)
    (sources : Finset ι) (r_s z_s : ι → ℝ)
    (hdom : ∀ q ∈ sources, r_s q ∈ Set.Icc 0 L ∧ z_s q ∈ Set.Icc 0 L) :
    (Finset.univ : Finset (Quadtree.Box ℓ)).biUnion
      (fun b ↦ sourcesInBox L ℓ b sources r_s z_s) = sources := by
  ext q
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_sourcesInBox_iff]
  constructor
  · rintro ⟨_, hq_mem, _⟩; exact hq_mem
  · intro hq_mem
    exact ⟨assignBox L ℓ (r_s q, z_s q), hq_mem, hdom q hq_mem, rfl⟩

/-- Distinct boxes at level `ℓ` have pairwise disjoint `sourcesInBox` sets. -/
theorem pairwiseDisjoint_sourcesInBox_univ {ι : Type*} (L : ℝ) (ℓ : ℕ)
    (sources : Finset ι) (r_s z_s : ι → ℝ) :
    ((Finset.univ : Finset (Quadtree.Box ℓ)) : Set (Quadtree.Box ℓ)).PairwiseDisjoint
      (fun b ↦ sourcesInBox L ℓ b sources r_s z_s) := by
  intro b₁ _ b₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro q hq₁ hq₂
  rw [mem_sourcesInBox_iff] at hq₁ hq₂
  obtain ⟨_, _, rfl⟩ := hq₁
  obtain ⟨_, _, rfl⟩ := hq₂
  exact hne rfl

/-- Child-to-parent `M2M` moment summation identity phrased directly in terms of `sourcesInBox`. -/
theorem m2mShift_sum_sourcesInBox_childBoxes {ι : Type*} {L : ℝ} (hL : 0 < L)
    (ℓ : ℕ) (b : Quadtree.Box ℓ) (sources : Finset ι) (r_s z_s : ι → ℝ)
    (S_n : ι → ℂ) (i j : ℕ) :
    (∑ c ∈ b.childrenFinset,
      m2mShift ((boxCenter L ℓ b).1 - (boxCenter L (ℓ + 1) c).1)
        ((boxCenter L ℓ b).2 - (boxCenter L (ℓ + 1) c).2)
        (sourceMoments (sourcesInBox L (ℓ + 1) c sources r_s z_s) r_s z_s S_n
          (boxCenter L (ℓ + 1) c)) i j) =
      sourceMoments (sourcesInBox L ℓ b sources r_s z_s) r_s z_s S_n (boxCenter L ℓ b) i j := by
  classical
  exact m2mShift_sum_children (sourcesInBox L ℓ b sources r_s z_s) b.childrenFinset
    (fun c ↦ sourcesInBox L (ℓ + 1) c sources r_s z_s)
    (sourcesInBox_biUnion_childBoxes hL ℓ b sources r_s z_s).symm
    (pairwiseDisjoint_sourcesInBox_childBoxes L ℓ b sources r_s z_s)
    r_s z_s S_n (boxCenter L (ℓ + 1)) (boxCenter L ℓ b) i j

/-- Decomposition of `directModalField` over all boxes at subdivision level `ℓ`. -/
theorem directModalField_eq_sum_sourcesInBox {ι : Type*} (L : ℝ) (ℓ : ℕ)
    (sources : Finset ι) (r_s z_s : ι → ℝ)
    (hdom : ∀ q ∈ sources, r_s q ∈ Set.Icc 0 L ∧ z_s q ∈ Set.Icc 0 L)
    (S_n : ι → ℂ) (n : ℤ) (r z : ℝ) :
    directModalField sources r_s z_s S_n n r z =
      ∑ a ∈ (Finset.univ : Finset (Quadtree.Box ℓ)),
        directModalField (sourcesInBox L ℓ a sources r_s z_s) r_s z_s S_n n r z := by
  classical
  have hpart := (sourcesInBox_biUnion_univ L ℓ sources r_s z_s hdom).symm
  have hdisj := pairwiseDisjoint_sourcesInBox_univ L ℓ sources r_s z_s
  conv_lhs => rw [directModalField_def, hpart, Finset.sum_biUnion hdisj]
  rfl

end SourcePartition

/-! ### Algorithm 1 upward pass (`M2M`) -/

section UpwardPass

/-- Leaf-level (`d`) multipole moments for box `b : Quadtree.Box d` about `boxCenter L d b`
(Algorithm 1, line 3). -/
noncomputable def leafBoxMoments {ι : Type*} (L : ℝ) (d : ℕ)
    (sources : Finset ι) (r_s z_s : ι → ℝ) (S_n : ι → ℂ)
    (b : Quadtree.Box d) (i j : ℕ) : ℂ :=
  sourceMoments (sourcesInBox L d b sources r_s z_s) r_s z_s S_n (boxCenter L d b) i j

/-- Unfolding identity for `Papers.arxiv_2301_01179.leafBoxMoments`. -/
lemma leafBoxMoments_def {ι : Type*} (L : ℝ) (d : ℕ)
    (sources : Finset ι) (r_s z_s : ι → ℝ) (S_n : ι → ℂ)
    (b : Quadtree.Box d) (i j : ℕ) :
    leafBoxMoments L d sources r_s z_s S_n b i j =
      sourceMoments (sourcesInBox L d b sources r_s z_s) r_s z_s S_n (boxCenter L d b) i j := rfl

/-- Upward-pass multipole moments at tree level `ℓ ≤ d` computed recursively from child box
moments at level `ℓ + 1` via `m2mShift` (Algorithm 1, lines 5–7). -/
noncomputable def upwardMoments {ι : Type*} (L : ℝ) (d : ℕ)
    (sources : Finset ι) (r_s z_s : ι → ℝ) (S_n : ι → ℂ)
    (ℓ : ℕ) (b : Quadtree.Box ℓ) (i j : ℕ) : ℂ :=
  if ℓ < d then
    ∑ c ∈ b.childrenFinset,
      m2mShift ((boxCenter L ℓ b).1 - (boxCenter L (ℓ + 1) c).1)
        ((boxCenter L ℓ b).2 - (boxCenter L (ℓ + 1) c).2)
        (upwardMoments L d sources r_s z_s S_n (ℓ + 1) c) i j
  else
    sourceMoments (sourcesInBox L ℓ b sources r_s z_s) r_s z_s S_n (boxCenter L ℓ b) i j
termination_by d - ℓ
decreasing_by omega

/-- At leaf depth `ℓ = d`, `upwardMoments` reduces to `leafBoxMoments`. -/
@[simp]
theorem upwardMoments_eq_leafBoxMoments {ι : Type*} (L : ℝ) (d : ℕ)
    (sources : Finset ι) (r_s z_s : ι → ℝ) (S_n : ι → ℂ)
    (b : Quadtree.Box d) (i j : ℕ) :
    upwardMoments L d sources r_s z_s S_n d b i j =
      leafBoxMoments L d sources r_s z_s S_n b i j := by
  rw [upwardMoments]; simp [leafBoxMoments_def]

/-- Upward recursion step for `ℓ < d`. -/
theorem upwardMoments_step_of_lt {ι : Type*} (L : ℝ) {d ℓ : ℕ} (hlt : ℓ < d)
    (sources : Finset ι) (r_s z_s : ι → ℝ) (S_n : ι → ℂ)
    (b : Quadtree.Box ℓ) (i j : ℕ) :
    upwardMoments L d sources r_s z_s S_n ℓ b i j =
      ∑ c ∈ b.childrenFinset,
        m2mShift ((boxCenter L ℓ b).1 - (boxCenter L (ℓ + 1) c).1)
          ((boxCenter L ℓ b).2 - (boxCenter L (ℓ + 1) c).2)
          (upwardMoments L d sources r_s z_s S_n (ℓ + 1) c) i j := by
  rw [upwardMoments, ite_eq_left hlt]

/-- Exactness of the Algorithm 1 upward pass: for every `ℓ ≤ d` and `b : Quadtree.Box ℓ`,
`upwardMoments` equals `sourceMoments` of `sourcesInBox L ℓ b` about `boxCenter L ℓ b`. -/
theorem upwardMoments_eq_sourceMoments {ι : Type*} {L : ℝ} (hL : 0 < L) (d : ℕ)
    (sources : Finset ι) (r_s z_s : ι → ℝ) (S_n : ι → ℂ)
    {ℓ : ℕ} (hℓ : ℓ ≤ d) (b : Quadtree.Box ℓ) (i j : ℕ) :
    upwardMoments L d sources r_s z_s S_n ℓ b i j =
      sourceMoments (sourcesInBox L ℓ b sources r_s z_s) r_s z_s S_n (boxCenter L ℓ b) i j := by
  induction h : d - ℓ generalizing ℓ b i j with
  | zero =>
    have hld : ℓ = d := by omega
    subst hld
    rw [upwardMoments_eq_leafBoxMoments, leafBoxMoments_def]
  | succ k ih =>
    have hlt : ℓ < d := by omega
    rw [upwardMoments_step_of_lt L hlt]
    have hcongr : (∑ c ∈ b.childrenFinset,
        m2mShift ((boxCenter L ℓ b).1 - (boxCenter L (ℓ + 1) c).1)
          ((boxCenter L ℓ b).2 - (boxCenter L (ℓ + 1) c).2)
          (upwardMoments L d sources r_s z_s S_n (ℓ + 1) c) i j) =
        ∑ c ∈ b.childrenFinset,
          m2mShift ((boxCenter L ℓ b).1 - (boxCenter L (ℓ + 1) c).1)
            ((boxCenter L ℓ b).2 - (boxCenter L (ℓ + 1) c).2)
            (sourceMoments (sourcesInBox L (ℓ + 1) c sources r_s z_s) r_s z_s S_n
              (boxCenter L (ℓ + 1) c)) i j := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hsub : upwardMoments L d sources r_s z_s S_n (ℓ + 1) c =
          sourceMoments (sourcesInBox L (ℓ + 1) c sources r_s z_s) r_s z_s S_n
            (boxCenter L (ℓ + 1) c) :=
        funext fun i' ↦ funext fun j' ↦ ih (by omega) c i' j' (by omega)
      rw [hsub]
    rw [hcongr]
    exact m2mShift_sum_sourcesInBox_childBoxes hL ℓ b sources r_s z_s S_n i j

end UpwardPass

/-! ### Algorithm 1 downward pass (`S2L` and `L2L`) -/

section DownwardPass

/-- Canonical total-order-`M` truncated Green's function Taylor derivative table
`\bar{g}^{(n)}_{a,b,m}(r, r₁, x)` for `a + b + m ≤ M` and `0` above order `M`. -/
noncomputable def canonicalGnbarTable (n : ℤ) (M : ℕ) (r r₁ x : ℝ) (a b m : ℕ) : ℝ :=
  if a + b + m ≤ M then gnbar n a b m r r₁ x else 0

/-- Unfolding identity for `Papers.arxiv_2301_01179.canonicalGnbarTable`. -/
lemma canonicalGnbarTable_def (n : ℤ) (M : ℕ) (r r₁ x : ℝ) (a b m : ℕ) :
    canonicalGnbarTable n M r r₁ x a b m =
      if a + b + m ≤ M then gnbar n a b m r r₁ x else 0 := rfl

lemma canonicalGnbarTable_of_le (n : ℤ) {M a b m : ℕ} (h : a + b + m ≤ M) (r r₁ x : ℝ) :
    canonicalGnbarTable n M r r₁ x a b m = gnbar n a b m r r₁ x := by
  simp [canonicalGnbarTable_def, h]

@[simp, grind =]
lemma canonicalGnbarTable_of_gt (n : ℤ) {M a b m : ℕ} (h : M < a + b + m) (r r₁ x : ℝ) :
    canonicalGnbarTable n M r r₁ x a b m = 0 := by
  simp [canonicalGnbarTable_def, not_le_of_gt h]

/-- Four-quadrant `S2L` evaluation of `sourceMoments` against `canonicalGnbarTable` yields the
exact multi-source order-`M` trivariate Taylor polynomial of `gnbar n` about
`(c_tgt.1, c_src.1, c_tgt.2 - c_src.2)` whenever `0 < c_tgt.1`, `0 < c_src.1`, and the centers
are separated. -/
theorem evalLocal_s2lShift_canonicalGnbarTable {ι : Type*} (M : ℕ) (n : ℤ)
    (sources : Finset ι) (r_s z_s : ι → ℝ) (S_n : ι → ℂ)
    {c_src c_tgt : ℝ × ℝ} (hr_tgt : 0 < c_tgt.1) (hr_src : 0 < c_src.1)
    (hsep : 0 < (c_tgt.1 - c_src.1) ^ 2 + (c_tgt.2 - c_src.2) ^ 2)
    (p_tgt : ℝ × ℝ) :
    evalLocal M
      (s2lShift M c_tgt.1 c_tgt.2 c_src.1 c_src.2
        (sourceMoments sources r_s z_s S_n c_src)
        (canonicalGnbarTable n M (max c_tgt.1 c_src.1) (min c_tgt.1 c_src.1)
          |c_tgt.2 - c_src.2|)) c_tgt p_tgt =
      ∑ q ∈ sources, S_n q *
        evalTrivariateTaylor M
          (fun a b m ↦ gnbar n a b m c_tgt.1 c_src.1 (c_tgt.2 - c_src.2))
          (p_tgt.1 - c_tgt.1) (r_s q - c_src.1)
          ((p_tgt.2 - c_tgt.2) - (z_s q - c_src.2)) := by
  have hsep_abs : 0 < (c_tgt.1 - c_src.1) ^ 2 + |c_tgt.2 - c_src.2| ^ 2 := by
    simpa [sq_abs] using hsep
  have hshift :
      s2lShift M c_tgt.1 c_tgt.2 c_src.1 c_src.2
        (sourceMoments sources r_s z_s S_n c_src)
        (canonicalGnbarTable n M (max c_tgt.1 c_src.1) (min c_tgt.1 c_src.1)
          |c_tgt.2 - c_src.2|) =
      s2lFO M (sourceMoments sources r_s z_s S_n c_src)
        (canonicalGnbarTable n M c_tgt.1 c_src.1 (c_tgt.2 - c_src.2)) := by
    ext k l
    refine s2lShift_eq_s2lFO_of_symm M c_tgt.1 c_tgt.2 c_src.1 c_src.2
      (sourceMoments sources r_s z_s S_n c_src) (canonicalGnbarTable n M)
      (fun _ a b m ↦ ?_) (fun hz a b m ↦ ?_) k l
    · by_cases hm : a + b + m ≤ M
      · have hm' : b + a + m ≤ M := by omega
        rw [canonicalGnbarTable_of_le n hm, canonicalGnbarTable_of_le n hm',
          gnbar_swap_r n a b m hr_tgt hr_src hsep_abs]
      · rw [canonicalGnbarTable_of_gt n (by omega), canonicalGnbarTable_of_gt n (by omega)]
    · by_cases hm : a + b + m ≤ M
      · have hneg : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        rw [canonicalGnbarTable_of_le n hm, canonicalGnbarTable_of_le n hm,
          abs_of_neg (sub_neg.mpr hz),
          gnbar_neg_x n a b m c_tgt.1 c_src.1 (c_tgt.2 - c_src.2),
          ← mul_assoc, hneg, one_mul]
      · rw [canonicalGnbarTable_of_gt n (by omega), canonicalGnbarTable_of_gt n (by omega),
          mul_zero]
  rw [hshift]
  exact evalLocal_s2lFO_trunc_eq_trivariateTaylor M sources r_s z_s S_n c_src c_tgt p_tgt
    (fun a b m ↦ gnbar n a b m c_tgt.1 c_src.1 (c_tgt.2 - c_src.2))

/-- Downward-pass local expansion coefficients at level `m` (`0` for `m ≤ 1`, and for `m = ℓ + 2`
shifting `b.parent` via `l2lShift` and accumulating four-quadrant `s2lShift` contributions from
`a ∈ Quadtree.interactionList b`; Algorithm 1, lines 9–18). -/
noncomputable def downwardLocal {ι : Type*} (L : ℝ) (d M : ℕ) (n : ℤ)
    (sources : Finset ι) (r_s z_s : ι → ℝ) (S_n : ι → ℂ) :
    (m : ℕ) → Quadtree.Box m → ℕ → ℕ → ℂ
  | 0, _, _, _ => 0
  | 1, _, _, _ => 0
  | ℓ + 2, b, k, l =>
    l2lShift M
      ((boxCenter L (ℓ + 1) b.parent).1 - (boxCenter L (ℓ + 2) b).1)
      ((boxCenter L (ℓ + 1) b.parent).2 - (boxCenter L (ℓ + 2) b).2)
      (downwardLocal L d M n sources r_s z_s S_n (ℓ + 1) b.parent) k l +
    ∑ a ∈ Quadtree.interactionList b,
      s2lShift M (boxCenter L (ℓ + 2) b).1 (boxCenter L (ℓ + 2) b).2
        (boxCenter L (ℓ + 2) a).1 (boxCenter L (ℓ + 2) a).2
        (upwardMoments L d sources r_s z_s S_n (ℓ + 2) a)
        (canonicalGnbarTable n M
          (max (boxCenter L (ℓ + 2) b).1 (boxCenter L (ℓ + 2) a).1)
          (min (boxCenter L (ℓ + 2) b).1 (boxCenter L (ℓ + 2) a).1)
          |(boxCenter L (ℓ + 2) b).2 - (boxCenter L (ℓ + 2) a).2|) k l

@[simp]
lemma downwardLocal_zero {ι : Type*} (L : ℝ) (d M : ℕ) (n : ℤ)
    (sources : Finset ι) (r_s z_s : ι → ℝ) (S_n : ι → ℂ)
    (b : Quadtree.Box 0) (k l : ℕ) :
    downwardLocal L d M n sources r_s z_s S_n 0 b k l = 0 := rfl

@[simp]
lemma downwardLocal_one {ι : Type*} (L : ℝ) (d M : ℕ) (n : ℤ)
    (sources : Finset ι) (r_s z_s : ι → ℝ) (S_n : ι → ℂ)
    (b : Quadtree.Box 1) (k l : ℕ) :
    downwardLocal L d M n sources r_s z_s S_n 1 b k l = 0 := rfl

lemma downwardLocal_succ_succ {ι : Type*} (L : ℝ) (d M : ℕ) (n : ℤ)
    (sources : Finset ι) (r_s z_s : ι → ℝ) (S_n : ι → ℂ)
    (ℓ : ℕ) (b : Quadtree.Box (ℓ + 2)) (k l : ℕ) :
    downwardLocal L d M n sources r_s z_s S_n (ℓ + 2) b k l =
      l2lShift M
        ((boxCenter L (ℓ + 1) b.parent).1 - (boxCenter L (ℓ + 2) b).1)
        ((boxCenter L (ℓ + 1) b.parent).2 - (boxCenter L (ℓ + 2) b).2)
        (downwardLocal L d M n sources r_s z_s S_n (ℓ + 1) b.parent) k l +
      ∑ a ∈ Quadtree.interactionList b,
        s2lShift M (boxCenter L (ℓ + 2) b).1 (boxCenter L (ℓ + 2) b).2
          (boxCenter L (ℓ + 2) a).1 (boxCenter L (ℓ + 2) a).2
          (upwardMoments L d sources r_s z_s S_n (ℓ + 2) a)
          (canonicalGnbarTable n M
            (max (boxCenter L (ℓ + 2) b).1 (boxCenter L (ℓ + 2) a).1)
            (min (boxCenter L (ℓ + 2) b).1 (boxCenter L (ℓ + 2) a).1)
            |(boxCenter L (ℓ + 2) b).2 - (boxCenter L (ℓ + 2) a).2|) k l := rfl

/-- Evaluating `downwardLocal` at level `m` unpacks the recursive `L2L` shifts into the sum of
all ancestor-level `S2L` local evaluations over `ℓ ∈ [1, m - 1]`. -/
theorem evalLocal_downwardLocal_eq_sum_s2l {ι : Type*} (L : ℝ) (d M : ℕ) (n : ℤ)
    (sources : Finset ι) (r_s z_s : ι → ℝ) (S_n : ι → ℂ)
    (m : ℕ) (b : Quadtree.Box m) (p : ℝ × ℝ) :
    evalLocal M (downwardLocal L d M n sources r_s z_s S_n m b) (boxCenter L m b) p =
      ∑ x ∈ (Finset.Icc 1 (m - 1)).attach,
        let hx : x.1 + 1 ≤ m := by have := Finset.mem_Icc.mp x.2; omega
        let b' := ancestorBox (x.1 + 1) m hx b
        ∑ a ∈ Quadtree.interactionList b',
          evalLocal M
            (s2lShift M (boxCenter L (x.1 + 1) b').1 (boxCenter L (x.1 + 1) b').2
              (boxCenter L (x.1 + 1) a).1 (boxCenter L (x.1 + 1) a).2
              (upwardMoments L d sources r_s z_s S_n (x.1 + 1) a)
              (canonicalGnbarTable n M
                (max (boxCenter L (x.1 + 1) b').1 (boxCenter L (x.1 + 1) a).1)
                (min (boxCenter L (x.1 + 1) b').1 (boxCenter L (x.1 + 1) a).1)
                |(boxCenter L (x.1 + 1) b').2 - (boxCenter L (x.1 + 1) a).2|))
            (boxCenter L (x.1 + 1) b') p := by
  induction m with
  | zero =>
    have h0 : downwardLocal L d M n sources r_s z_s S_n 0 b = 0 := rfl
    rw [h0, evalLocal_zero]
    exact (Finset.sum_eq_zero fun x _ ↦ by have := Finset.mem_Icc.mp x.2; omega).symm
  | succ s ih =>
    cases s with
    | zero =>
      have h1 : downwardLocal L d M n sources r_s z_s S_n 1 b = 0 := rfl
      rw [h1, evalLocal_zero]
      exact (Finset.sum_eq_zero fun x _ ↦ by have := Finset.mem_Icc.mp x.2; omega).symm
    | succ ℓ =>
      have hfn : downwardLocal L d M n sources r_s z_s S_n (ℓ + 2) b = fun k l ↦
          l2lShift M
            ((boxCenter L (ℓ + 1) b.parent).1 - (boxCenter L (ℓ + 2) b).1)
            ((boxCenter L (ℓ + 1) b.parent).2 - (boxCenter L (ℓ + 2) b).2)
            (downwardLocal L d M n sources r_s z_s S_n (ℓ + 1) b.parent) k l +
          ∑ a ∈ Quadtree.interactionList b,
            s2lShift M (boxCenter L (ℓ + 2) b).1 (boxCenter L (ℓ + 2) b).2
              (boxCenter L (ℓ + 2) a).1 (boxCenter L (ℓ + 2) a).2
              (upwardMoments L d sources r_s z_s S_n (ℓ + 2) a)
              (canonicalGnbarTable n M
                (max (boxCenter L (ℓ + 2) b).1 (boxCenter L (ℓ + 2) a).1)
                (min (boxCenter L (ℓ + 2) b).1 (boxCenter L (ℓ + 2) a).1)
                |(boxCenter L (ℓ + 2) b).2 - (boxCenter L (ℓ + 2) a).2|) k l := rfl
      rw [hfn, evalLocal_add, evalLocal_l2lShift_boxCenter, evalLocal_sum, ih b.parent]
      let F : ℕ → ℂ := fun m' ↦
        if hm : m' + 1 ≤ ℓ + 2 then
          let b' := ancestorBox (m' + 1) (ℓ + 2) hm b
          ∑ a ∈ Quadtree.interactionList b',
            evalLocal M
              (s2lShift M (boxCenter L (m' + 1) b').1 (boxCenter L (m' + 1) b').2
                (boxCenter L (m' + 1) a).1 (boxCenter L (m' + 1) a).2
                (upwardMoments L d sources r_s z_s S_n (m' + 1) a)
                (canonicalGnbarTable n M
                  (max (boxCenter L (m' + 1) b').1 (boxCenter L (m' + 1) a).1)
                  (min (boxCenter L (m' + 1) b').1 (boxCenter L (m' + 1) a).1)
                  |(boxCenter L (m' + 1) b').2 - (boxCenter L (m' + 1) a).2|))
              (boxCenter L (m' + 1) b') p
        else 0
      have hlhs :
          (∑ x ∈ (Finset.Icc 1 (ℓ + 1 - 1)).attach,
            let hx : x.1 + 1 ≤ ℓ + 1 := by have := Finset.mem_Icc.mp x.2; omega
            let b' := ancestorBox (x.1 + 1) (ℓ + 1) hx b.parent
            ∑ a ∈ Quadtree.interactionList b',
              evalLocal M
                (s2lShift M (boxCenter L (x.1 + 1) b').1 (boxCenter L (x.1 + 1) b').2
                  (boxCenter L (x.1 + 1) a).1 (boxCenter L (x.1 + 1) a).2
                  (upwardMoments L d sources r_s z_s S_n (x.1 + 1) a)
                  (canonicalGnbarTable n M
                    (max (boxCenter L (x.1 + 1) b').1 (boxCenter L (x.1 + 1) a).1)
                    (min (boxCenter L (x.1 + 1) b').1 (boxCenter L (x.1 + 1) a).1)
                    |(boxCenter L (x.1 + 1) b').2 - (boxCenter L (x.1 + 1) a).2|))
                (boxCenter L (x.1 + 1) b') p) =
            ∑ m' ∈ Finset.Icc 1 ℓ, F m' := by
        have hIcc1 : Finset.Icc 1 ℓ = Finset.Icc 1 (ℓ + 1 - 1) := rfl
        conv_rhs => rw [hIcc1, ← Finset.sum_attach (Finset.Icc 1 (ℓ + 1 - 1)) F]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hx : x.1 + 1 ≤ ℓ + 1 := by have := Finset.mem_Icc.mp x.2; omega
        have hx2 : x.1 + 1 ≤ ℓ + 2 := Nat.le_succ_of_le hx
        have hanc : ancestorBox (x.1 + 1) (ℓ + 1) hx b.parent =
            ancestorBox (x.1 + 1) (ℓ + 2) hx2 b := by
          rw [← ancestorBox_succ_right, ancestorBox_trans hx (Nat.le_succ (ℓ + 1)) b]
        dsimp only [F]; rw [dite_eq_left hx2, hanc]
      have hrhs :
          (∑ x ∈ (Finset.Icc 1 (ℓ + 2 - 1)).attach,
            let hx : x.1 + 1 ≤ ℓ + 2 := by have := Finset.mem_Icc.mp x.2; omega
            let b' := ancestorBox (x.1 + 1) (ℓ + 2) hx b
            ∑ a ∈ Quadtree.interactionList b',
              evalLocal M
                (s2lShift M (boxCenter L (x.1 + 1) b').1 (boxCenter L (x.1 + 1) b').2
                  (boxCenter L (x.1 + 1) a).1 (boxCenter L (x.1 + 1) a).2
                  (upwardMoments L d sources r_s z_s S_n (x.1 + 1) a)
                  (canonicalGnbarTable n M
                    (max (boxCenter L (x.1 + 1) b').1 (boxCenter L (x.1 + 1) a).1)
                    (min (boxCenter L (x.1 + 1) b').1 (boxCenter L (x.1 + 1) a).1)
                    |(boxCenter L (x.1 + 1) b').2 - (boxCenter L (x.1 + 1) a).2|))
                (boxCenter L (x.1 + 1) b') p) =
            ∑ m' ∈ Finset.Icc 1 (ℓ + 1), F m' := by
        have hIcc2 : Finset.Icc 1 (ℓ + 1) = Finset.Icc 1 (ℓ + 2 - 1) := rfl
        conv_rhs => rw [hIcc2, ← Finset.sum_attach (Finset.Icc 1 (ℓ + 2 - 1)) F]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hx : x.1 + 1 ≤ ℓ + 2 := by have := Finset.mem_Icc.mp x.2; omega
        dsimp only [F]; rw [dite_eq_left hx]
      have htop : F (ℓ + 1) =
          ∑ a ∈ Quadtree.interactionList b,
            evalLocal M
              (s2lShift M (boxCenter L (ℓ + 2) b).1 (boxCenter L (ℓ + 2) b).2
                (boxCenter L (ℓ + 2) a).1 (boxCenter L (ℓ + 2) a).2
                (upwardMoments L d sources r_s z_s S_n (ℓ + 2) a)
                (canonicalGnbarTable n M
                  (max (boxCenter L (ℓ + 2) b).1 (boxCenter L (ℓ + 2) a).1)
                  (min (boxCenter L (ℓ + 2) b).1 (boxCenter L (ℓ + 2) a).1)
                  |(boxCenter L (ℓ + 2) b).2 - (boxCenter L (ℓ + 2) a).2|))
              (boxCenter L (ℓ + 2) b) p := by
        dsimp only [F]; rw [dite_eq_left le_rfl, ancestorBox_self]
      rw [hlhs, hrhs, ← htop, Finset.sum_Icc_succ_top (by omega : 1 ≤ ℓ + 1)]

private lemma boxCenter_fst_pos {L : ℝ} (hL : 0 < L) (ℓ : ℕ) (b : Quadtree.Box ℓ) :
    0 < (boxCenter L ℓ b).1 := by
  rw [boxCenter_fst]
  have hw := boxWidth_pos hL ℓ
  have hi : (0 : ℝ) < (b.row.val : ℝ) + 1 / 2 := by positivity
  exact mul_pos hi hw

/-- Full downward-pass trivariate Taylor expansion theorem: at leaf depth `d`, evaluating
`downwardLocal` at `p` equals the double sum over well-separated ancestor pairs `(b', a)` of
each source's order-`M` trivariate Green's function Taylor polynomial. -/
theorem evalLocal_downwardLocal_eq_sum_trivariateTaylor {ι : Type*} {L : ℝ} (hL : 0 < L)
    (d M : ℕ) (n : ℤ) (sources : Finset ι) (r_s z_s : ι → ℝ) (S_n : ι → ℂ)
    (b : Quadtree.Box d) (p : ℝ × ℝ) :
    evalLocal M (downwardLocal L d M n sources r_s z_s S_n d b) (boxCenter L d b) p =
      ∑ x ∈ (Finset.Icc 1 (d - 1)).attach,
        let hx : x.1 + 1 ≤ d := by have := Finset.mem_Icc.mp x.2; omega
        let b' := ancestorBox (x.1 + 1) d hx b
        ∑ a ∈ Quadtree.interactionList b',
          ∑ q ∈ sourcesInBox L (x.1 + 1) a sources r_s z_s,
            S_n q *
              evalTrivariateTaylor M
                (fun i' j' m' ↦
                  gnbar n i' j' m' (boxCenter L (x.1 + 1) b').1 (boxCenter L (x.1 + 1) a).1
                    ((boxCenter L (x.1 + 1) b').2 - (boxCenter L (x.1 + 1) a).2))
                (p.1 - (boxCenter L (x.1 + 1) b').1)
                (r_s q - (boxCenter L (x.1 + 1) a).1)
                ((p.2 - (boxCenter L (x.1 + 1) b').2) - (z_s q - (boxCenter L (x.1 + 1) a).2)) := by
  rw [evalLocal_downwardLocal_eq_sum_s2l]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  dsimp only
  set hx : x.1 + 1 ≤ d := by have := Finset.mem_Icc.mp x.2; omega
  set b' := ancestorBox (x.1 + 1) d hx b
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hup : upwardMoments L d sources r_s z_s S_n (x.1 + 1) a =
      sourceMoments (sourcesInBox L (x.1 + 1) a sources r_s z_s) r_s z_s S_n
        (boxCenter L (x.1 + 1) a) :=
    funext fun i ↦ funext fun j ↦ upwardMoments_eq_sourceMoments hL d sources r_s z_s S_n hx a i j
  rw [hup]
  have hsep := (s2lList_sep_boxCenter hL ha).2
  have hw_pos : 0 < boxWidth L (x.1 + 1) ^ 2 := sq_pos_of_pos (boxWidth_pos hL (x.1 + 1))
  have hsep' : 0 <
      ((boxCenter L (x.1 + 1) b').1 - (boxCenter L (x.1 + 1) a).1) ^ 2 +
        ((boxCenter L (x.1 + 1) b').2 - (boxCenter L (x.1 + 1) a).2) ^ 2 := by
    linarith [show ((boxCenter L (x.1 + 1) b').1 - (boxCenter L (x.1 + 1) a).1) ^ 2 +
        ((boxCenter L (x.1 + 1) b').2 - (boxCenter L (x.1 + 1) a).2) ^ 2 =
      ((boxCenter L (x.1 + 1) a).1 - (boxCenter L (x.1 + 1) b').1) ^ 2 +
        ((boxCenter L (x.1 + 1) a).2 - (boxCenter L (x.1 + 1) b').2) ^ 2 by ring]
  exact evalLocal_s2lShift_canonicalGnbarTable M n
    (sourcesInBox L (x.1 + 1) a sources r_s z_s) r_s z_s S_n
    (boxCenter_fst_pos hL (x.1 + 1) b') (boxCenter_fst_pos hL (x.1 + 1) a) hsep' p

end DownwardPass

/-! ### Final evaluation, near-field cancellation, and analytic Taylor error bounds -/

section FinalEvaluation

/-- Total FMM modal field amplitude `\Phi^{(n)}_{FMM}(p)` at field point `p`,
combining the leaf local expansion `downwardLocal` in `b = assignBox L d p` with direct
interactions from neighbor boxes `a ∈ Quadtree.nearField b` (Algorithm 1, lines 19–21). -/
noncomputable def fmmModalField {ι : Type*} (L : ℝ) (d M : ℕ) (n : ℤ)
    (sources : Finset ι) (r_s z_s : ι → ℝ) (S_n : ι → ℂ) (p : ℝ × ℝ) : ℂ :=
  let b := assignBox L d p
  evalLocal M (downwardLocal L d M n sources r_s z_s S_n d b) (boxCenter L d b) p +
    ∑ a ∈ Quadtree.nearField b,
      directModalField (sourcesInBox L d a sources r_s z_s) r_s z_s S_n n p.1 p.2

/-- Unfolding identity for `Papers.arxiv_2301_01179.fmmModalField`. -/
lemma fmmModalField_def {ι : Type*} (L : ℝ) (d M : ℕ) (n : ℤ)
    (sources : Finset ι) (r_s z_s : ι → ℝ) (S_n : ι → ℂ) (p : ℝ × ℝ) :
    fmmModalField L d M n sources r_s z_s S_n p =
      let b := assignBox L d p
      evalLocal M (downwardLocal L d M n sources r_s z_s S_n d b) (boxCenter L d b) p +
        ∑ a ∈ Quadtree.nearField b,
          directModalField (sourcesInBox L d a sources r_s z_s) r_s z_s S_n n p.1 p.2 := rfl

/-- Far-field sources relative to target leaf box `b : Quadtree.Box d`, consisting of all sources
in `[0, L] × [0, L]` assigned to leaf boxes outside `Quadtree.nearField b`. -/
noncomputable def farSources {ι : Type*} (L : ℝ) (d : ℕ)
    (sources : Finset ι) (r_s z_s : ι → ℝ) (b : Quadtree.Box d) : Finset ι :=
  @Finset.filter ι
    (fun q ↦ (r_s q ∈ Set.Icc 0 L ∧ z_s q ∈ Set.Icc 0 L) ∧
      assignBox L d (r_s q, z_s q) ∉ Quadtree.nearField b)
    (Classical.decPred _) sources

/-- Unfolding identity for `Papers.arxiv_2301_01179.farSources`. -/
lemma farSources_def {ι : Type*} (L : ℝ) (d : ℕ)
    (sources : Finset ι) (r_s z_s : ι → ℝ) (b : Quadtree.Box d) :
    farSources L d sources r_s z_s b =
      @Finset.filter ι
        (fun q ↦ (r_s q ∈ Set.Icc 0 L ∧ z_s q ∈ Set.Icc 0 L) ∧
          assignBox L d (r_s q, z_s q) ∉ Quadtree.nearField b)
        (Classical.decPred _) sources := rfl

/-- Membership characterization for `Papers.arxiv_2301_01179.farSources`. -/
@[simp, grind =]
theorem mem_farSources_iff {ι : Type*} (L : ℝ) (d : ℕ)
    (sources : Finset ι) (r_s z_s : ι → ℝ) (b : Quadtree.Box d) (q : ι) :
    q ∈ farSources L d sources r_s z_s b ↔
      q ∈ sources ∧
        (r_s q ∈ Set.Icc 0 L ∧ z_s q ∈ Set.Icc 0 L) ∧
          assignBox L d (r_s q, z_s q) ∉ Quadtree.nearField b := by
  simp [farSources_def]

private lemma farSources_subset_sources {ι : Type*} (L : ℝ) (d : ℕ)
    (sources : Finset ι) (r_s z_s : ι → ℝ) (b : Quadtree.Box d) :
    farSources L d sources r_s z_s b ⊆ sources := fun q hq ↦
  (mem_farSources_iff L d sources r_s z_s b q).mp hq |>.1

private lemma farSources_eq_biUnion {ι : Type*} [DecidableEq ι] (L : ℝ) (d : ℕ)
    (sources : Finset ι) (r_s z_s : ι → ℝ) (b : Quadtree.Box d) :
    farSources L d sources r_s z_s b =
      (Finset.univ \ Quadtree.nearField b).biUnion
        (fun a ↦ sourcesInBox L d a sources r_s z_s) := by
  ext q
  simp only [mem_farSources_iff, Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ, true_and,
    mem_sourcesInBox_iff]
  constructor
  · rintro ⟨hq_mem, hq_dom, ha⟩
    exact ⟨assignBox L d (r_s q, z_s q), ha, hq_mem, hq_dom, rfl⟩
  · rintro ⟨_, ha, hq_mem, hq_dom, rfl⟩
    exact ⟨hq_mem, hq_dom, ha⟩

private lemma sum_sdiff_directList_eq_sum_s2lList {α : Type*} [AddCommMonoid α]
    {d : ℕ} (hd : 2 ≤ d) (b : Quadtree.Box d) (f : Quadtree.Box d → α) :
    (∑ a ∈ Finset.univ \ Quadtree.nearField b, f a) =
      ∑ x ∈ (Finset.Icc 1 (d - 1)).attach,
        let hx : x.1 + 1 ≤ d := by have := Finset.mem_Icc.mp x.2; omega
        let b' := ancestorBox (x.1 + 1) d hx b
        ∑ c ∈ Quadtree.interactionList b',
          ∑ a ∈ Finset.univ.filter (fun a : Quadtree.Box d ↦ ancestorBox (x.1 + 1) d hx a = c),
            f a := by
  classical
  have hcollapse : ∀ x ∈ (Finset.Icc 1 (d - 1)).attach,
      (let hx : x.1 + 1 ≤ d := by have := Finset.mem_Icc.mp x.2; omega
       let b' := ancestorBox (x.1 + 1) d hx b
       ∑ c ∈ Quadtree.interactionList b',
         ∑ a ∈ Finset.univ.filter (fun a : Quadtree.Box d ↦ ancestorBox (x.1 + 1) d hx a = c),
           f a) =
        ∑ a ∈ (Finset.univ : Finset (Quadtree.Box d)),
          if h : x.1 + 1 ≤ d then
            if ancestorBox (x.1 + 1) d h a ∈
                Quadtree.interactionList (ancestorBox (x.1 + 1) d h b)
            then f a else 0
          else 0 := by
    intro x _
    dsimp only
    set hx : x.1 + 1 ≤ d := by have := Finset.mem_Icc.mp x.2; omega
    set b' := ancestorBox (x.1 + 1) d hx b
    have hfib : (∑ c ∈ Quadtree.interactionList b',
        ∑ a ∈ Finset.univ.filter (fun a : Quadtree.Box d ↦ ancestorBox (x.1 + 1) d hx a = c),
          f a) =
        ∑ a ∈ Finset.univ.filter (fun a : Quadtree.Box d ↦
          ancestorBox (x.1 + 1) d hx a ∈ Quadtree.interactionList b'), f a := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter (fun a : Quadtree.Box d ↦
          ancestorBox (x.1 + 1) d hx a ∈ Quadtree.interactionList b'))
        (g := fun a : Quadtree.Box d ↦ ancestorBox (x.1 + 1) d hx a)
        (t := Quadtree.interactionList b') (fun _ ha ↦ (Finset.mem_filter.mp ha).2) f]
      refine Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ ⟨h ▸ hc, h⟩, fun h ↦ h.2⟩
    rw [hfib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [dite_eq_left hx]
  rw [Finset.sum_congr rfl hcollapse, Finset.sum_comm]
  have hinner : ∀ a ∈ (Finset.univ : Finset (Quadtree.Box d)),
      (∑ x ∈ (Finset.Icc 1 (d - 1)).attach,
        if h : x.1 + 1 ≤ d then
          if ancestorBox (x.1 + 1) d h a ∈ Quadtree.interactionList (ancestorBox (x.1 + 1) d h b)
          then f a else 0
        else 0) =
      if a ∈ Finset.univ \ Quadtree.nearField b then f a else 0 := by
    intro a _
    rcases fmm_tree_partition hd a b with ⟨had, hno⟩ | ⟨hnodir, huniq⟩
    · have hnot_mem : a ∉ Finset.univ \ Quadtree.nearField b := by simp [had]
      rw [ite_eq_right_iff.mpr (fun h ↦ (hnot_mem h).elim)]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      split_ifs with hx hs2l
      · exfalso
        exact hno ⟨x.1, hx, (Finset.mem_Icc.mp x.2).1, hs2l⟩
      · rfl
      · rfl
    · have hmem : a ∈ Finset.univ \ Quadtree.nearField b := by simp [hnodir]
      rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot hmem).elim)]
      obtain ⟨ℓ, ⟨hℓ_le, hℓ_ge, hs2l⟩, hℓ_uniq⟩ := huniq
      let x₀ : {m // m ∈ Finset.Icc 1 (d - 1)} := ⟨ℓ, Finset.mem_Icc.mpr ⟨hℓ_ge, by omega⟩⟩
      rw [Finset.sum_eq_single x₀]
      · dsimp only [x₀]
        rw [dite_eq_left hℓ_le, ite_eq_left hs2l]
      · intro x _ hx_ne
        split_ifs with hx hs2l_x
        · exfalso
          exact hx_ne (Subtype.ext (hℓ_uniq x.1 ⟨hx, (Finset.mem_Icc.mp x.2).1, hs2l_x⟩))
        · rfl
        · rfl
      · intro hx₀
        exact (hx₀ (Finset.mem_attach _ _)).elim
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  congr 1; ext a; simp

private lemma sum_sdiff_directList_sourcesInBox_eq {ι α : Type*} [AddCommMonoid α]
    {L : ℝ} (hL : 0 < L) {d : ℕ} (hd : 2 ≤ d)
    (sources : Finset ι) (r_s z_s : ι → ℝ) (b : Quadtree.Box d) (g : ι → α) :
    (∑ a ∈ Finset.univ \ Quadtree.nearField b,
      ∑ q ∈ sourcesInBox L d a sources r_s z_s, g q) =
      ∑ x ∈ (Finset.Icc 1 (d - 1)).attach,
        let hx : x.1 + 1 ≤ d := by have := Finset.mem_Icc.mp x.2; omega
        let b' := ancestorBox (x.1 + 1) d hx b
        ∑ c ∈ Quadtree.interactionList b',
          ∑ q ∈ sourcesInBox L (x.1 + 1) c sources r_s z_s, g q := by
  classical
  rw [sum_sdiff_directList_eq_sum_s2lList hd b
    (fun a ↦ ∑ q ∈ sourcesInBox L d a sources r_s z_s, g q)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  dsimp only
  set hx : x.1 + 1 ≤ d := by have := Finset.mem_Icc.mp x.2; omega
  set b' := ancestorBox (x.1 + 1) d hx b
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hpart := sourcesInBox_eq_biUnion_ancestorBox hL hx c sources r_s z_s
  have hdisj :
      ((Finset.univ.filter fun a : Quadtree.Box d ↦ ancestorBox (x.1 + 1) d hx a = c) :
        Set (Quadtree.Box d)).PairwiseDisjoint
        (fun a ↦ sourcesInBox L d a sources r_s z_s) :=
    (pairwiseDisjoint_sourcesInBox_univ L d sources r_s z_s).subset
      (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
  rw [hpart, Finset.sum_biUnion hdisj]

/-- Near-field cancellation and exact far-field Taylor remainder identity for `fmmModalField`
at tree depth `d ≥ 2`: direct interactions in `Quadtree.nearField b` cancel identically, leaving
the exact sum of order-`M` trivariate Taylor remainders across all well-separated ancestor boxes. -/
theorem fmmModalField_sub_directModalField_eq {ι : Type*} {L : ℝ} (hL : 0 < L)
    {d : ℕ} (hd : 2 ≤ d) (M : ℕ) (n : ℤ)
    (sources : Finset ι) (r_s z_s : ι → ℝ)
    (hdom : ∀ q ∈ sources, r_s q ∈ Set.Icc 0 L ∧ z_s q ∈ Set.Icc 0 L)
    (S_n : ι → ℂ) (p : ℝ × ℝ) :
    let b := assignBox L d p
    fmmModalField L d M n sources r_s z_s S_n p -
        directModalField sources r_s z_s S_n n p.1 p.2 =
      ∑ x ∈ (Finset.Icc 1 (d - 1)).attach,
        let hx : x.1 + 1 ≤ d := by have := Finset.mem_Icc.mp x.2; omega
        let b' := ancestorBox (x.1 + 1) d hx b
        ∑ c ∈ Quadtree.interactionList b',
          ∑ q ∈ sourcesInBox L (x.1 + 1) c sources r_s z_s,
            S_n q *
              (evalTrivariateTaylor M
                  (fun a b m ↦
                    gnbar n a b m (boxCenter L (x.1 + 1) b').1 (boxCenter L (x.1 + 1) c).1
                      ((boxCenter L (x.1 + 1) b').2 - (boxCenter L (x.1 + 1) c).2))
                  (p.1 - (boxCenter L (x.1 + 1) b').1)
                  (r_s q - (boxCenter L (x.1 + 1) c).1)
                  ((p.2 - (boxCenter L (x.1 + 1) b').2) - (z_s q - (boxCenter L (x.1 + 1) c).2)) -
                (modalGreens n p.1 (r_s q) (p.2 - z_s q) : ℂ)) := by
  dsimp only
  set b := assignBox L d p with hb
  rw [fmmModalField_def]
  dsimp only
  rw [← hb, directModalField_eq_sum_sourcesInBox L d sources r_s z_s hdom,
    ← Finset.sum_sdiff (Finset.subset_univ (Quadtree.nearField b)),
    sub_add_eq_sub_sub, sub_right_comm, add_sub_cancel_right,
    evalLocal_downwardLocal_eq_sum_trivariateTaylor hL]
  have hfar :
      (∑ a ∈ Finset.univ \ Quadtree.nearField b,
        directModalField (sourcesInBox L d a sources r_s z_s) r_s z_s S_n n p.1 p.2) =
      ∑ x ∈ (Finset.Icc 1 (d - 1)).attach,
        let hx : x.1 + 1 ≤ d := by have := Finset.mem_Icc.mp x.2; omega
        let b' := ancestorBox (x.1 + 1) d hx b
        ∑ c ∈ Quadtree.interactionList b',
          ∑ q ∈ sourcesInBox L (x.1 + 1) c sources r_s z_s,
            S_n q * (modalGreens n p.1 (r_s q) (p.2 - z_s q) : ℂ) := by
    simp only [directModalField_def]
    exact sum_sdiff_directList_sourcesInBox_eq hL hd sources r_s z_s b
      (fun q ↦ S_n q * (modalGreens n p.1 (r_s q) (p.2 - z_s q) : ℂ))
  rw [hfar, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  dsimp only
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  ring

/-- Exactness when every far-field order-`M` trivariate Taylor polynomial reproduces the exact
modal Green's function value. -/
theorem fmmModalField_eq_directModalField_of_taylorExact {ι : Type*} {L : ℝ} (hL : 0 < L)
    {d : ℕ} (hd : 2 ≤ d) (M : ℕ) (n : ℤ)
    (sources : Finset ι) (r_s z_s : ι → ℝ)
    (hdom : ∀ q ∈ sources, r_s q ∈ Set.Icc 0 L ∧ z_s q ∈ Set.Icc 0 L)
    (S_n : ι → ℂ) (p : ℝ × ℝ)
    (hexact : ∀ x ∈ (Finset.Icc 1 (d - 1)).attach,
      let hx : x.1 + 1 ≤ d := by have := Finset.mem_Icc.mp x.2; omega
      let b' := ancestorBox (x.1 + 1) d hx (assignBox L d p)
      ∀ c ∈ Quadtree.interactionList b', ∀ q ∈ sourcesInBox L (x.1 + 1) c sources r_s z_s,
        evalTrivariateTaylor M
            (fun a b m ↦
              gnbar n a b m (boxCenter L (x.1 + 1) b').1 (boxCenter L (x.1 + 1) c).1
                ((boxCenter L (x.1 + 1) b').2 - (boxCenter L (x.1 + 1) c).2))
            (p.1 - (boxCenter L (x.1 + 1) b').1)
            (r_s q - (boxCenter L (x.1 + 1) c).1)
            ((p.2 - (boxCenter L (x.1 + 1) b').2) - (z_s q - (boxCenter L (x.1 + 1) c).2)) =
          (modalGreens n p.1 (r_s q) (p.2 - z_s q) : ℂ)) :
    fmmModalField L d M n sources r_s z_s S_n p =
      directModalField sources r_s z_s S_n n p.1 p.2 := by
  apply sub_eq_zero.mp
  rw [fmmModalField_sub_directModalField_eq hL hd M n sources r_s z_s hdom S_n p]
  refine Finset.sum_eq_zero fun x hx_mem ↦ Finset.sum_eq_zero fun c hc_mem ↦ ?_
  refine Finset.sum_eq_zero fun q hq_mem ↦ ?_
  have hq := hexact x hx_mem c hc_mem q hq_mem
  rw [hq, sub_self, mul_zero]

/-- Pointwise truncation error bound for `fmmModalField`: if every far-field order-`M` trivariate
Taylor remainder has norm at most `ε_T`, then
`‖Φ^{(n)}_{FMM}(p) - Φ^{(n)}_D(p)‖ ≤ ε_T * ∑ q ∈ farSources, ‖S_n q‖`. -/
theorem norm_fmmModalField_sub_directModalField_le {ι : Type*} {L : ℝ} (hL : 0 < L)
    {d : ℕ} (hd : 2 ≤ d) (M : ℕ) (n : ℤ)
    (sources : Finset ι) (r_s z_s : ι → ℝ)
    (hdom : ∀ q ∈ sources, r_s q ∈ Set.Icc 0 L ∧ z_s q ∈ Set.Icc 0 L)
    (S_n : ι → ℂ) (p : ℝ × ℝ)
    {ε_T : ℝ}
    (hbound : ∀ x ∈ (Finset.Icc 1 (d - 1)).attach,
      let hx : x.1 + 1 ≤ d := by have := Finset.mem_Icc.mp x.2; omega
      let b' := ancestorBox (x.1 + 1) d hx (assignBox L d p)
      ∀ c ∈ Quadtree.interactionList b', ∀ q ∈ sourcesInBox L (x.1 + 1) c sources r_s z_s,
        ‖evalTrivariateTaylor M
            (fun a b m ↦
              gnbar n a b m (boxCenter L (x.1 + 1) b').1 (boxCenter L (x.1 + 1) c).1
                ((boxCenter L (x.1 + 1) b').2 - (boxCenter L (x.1 + 1) c).2))
            (p.1 - (boxCenter L (x.1 + 1) b').1)
            (r_s q - (boxCenter L (x.1 + 1) c).1)
            ((p.2 - (boxCenter L (x.1 + 1) b').2) - (z_s q - (boxCenter L (x.1 + 1) c).2)) -
          (modalGreens n p.1 (r_s q) (p.2 - z_s q) : ℂ)‖ ≤ ε_T) :
    ‖fmmModalField L d M n sources r_s z_s S_n p -
        directModalField sources r_s z_s S_n n p.1 p.2‖ ≤
      ε_T * ∑ q ∈ farSources L d sources r_s z_s (assignBox L d p), ‖S_n q‖ := by
  classical
  set b := assignBox L d p
  rw [fmmModalField_sub_directModalField_eq hL hd M n sources r_s z_s hdom S_n p]
  have hsum_le :
      ‖∑ x ∈ (Finset.Icc 1 (d - 1)).attach,
          let hx : x.1 + 1 ≤ d := by have := Finset.mem_Icc.mp x.2; omega
          let b' := ancestorBox (x.1 + 1) d hx b
          ∑ c ∈ Quadtree.interactionList b',
            ∑ q ∈ sourcesInBox L (x.1 + 1) c sources r_s z_s,
              S_n q *
                (evalTrivariateTaylor M
                    (fun a b m ↦
                      gnbar n a b m (boxCenter L (x.1 + 1) b').1 (boxCenter L (x.1 + 1) c).1
                        ((boxCenter L (x.1 + 1) b').2 - (boxCenter L (x.1 + 1) c).2))
                    (p.1 - (boxCenter L (x.1 + 1) b').1)
                    (r_s q - (boxCenter L (x.1 + 1) c).1)
                    ((p.2 - (boxCenter L (x.1 + 1) b').2) - (z_s q - (boxCenter L (x.1 + 1) c).2)) -
                  (modalGreens n p.1 (r_s q) (p.2 - z_s q) : ℂ))‖ ≤
        ∑ x ∈ (Finset.Icc 1 (d - 1)).attach,
          let hx : x.1 + 1 ≤ d := by have := Finset.mem_Icc.mp x.2; omega
          let b' := ancestorBox (x.1 + 1) d hx b
          ∑ c ∈ Quadtree.interactionList b',
            ∑ q ∈ sourcesInBox L (x.1 + 1) c sources r_s z_s, ‖S_n q‖ * ε_T := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx_mem ↦ ?_)
    dsimp only
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c hc_mem ↦ ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq_mem ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hbound x hx_mem c hc_mem q hq_mem) (norm_nonneg _)
  have hfar_amp :
      (∑ x ∈ (Finset.Icc 1 (d - 1)).attach,
        let hx : x.1 + 1 ≤ d := by have := Finset.mem_Icc.mp x.2; omega
        let b' := ancestorBox (x.1 + 1) d hx b
        ∑ c ∈ Quadtree.interactionList b',
          ∑ q ∈ sourcesInBox L (x.1 + 1) c sources r_s z_s, ‖S_n q‖ * ε_T) =
      ε_T * ∑ q ∈ farSources L d sources r_s z_s b, ‖S_n q‖ := by
    rw [← sum_sdiff_directList_sourcesInBox_eq hL hd sources r_s z_s b (fun q ↦ ‖S_n q‖ * ε_T),
      farSources_eq_biUnion, Finset.sum_biUnion]
    · simp only [mul_comm, ← Finset.mul_sum]
    · exact (pairwiseDisjoint_sourcesInBox_univ L d sources r_s z_s).subset
        (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
  exact hsum_le.trans_eq hfar_amp

private lemma abs_sub_boxCenter_le_of_inBox {L : ℝ} {ℓ : ℕ} {b : Quadtree.Box ℓ} {p : ℝ × ℝ}
    (hp : inBox L ℓ b p) :
    |p.1 - (boxCenter L ℓ b).1| ≤ boxWidth L ℓ / 2 ∧
      |p.2 - (boxCenter L ℓ b).2| ≤ boxWidth L ℓ / 2 := by
  rw [inBox_iff] at hp
  simp only [boxCenter_fst, boxCenter_snd]
  constructor <;> rw [abs_le] <;> constructor <;> linarith

private lemma boxCenter_fst_ge_half_width {L : ℝ} (hL : 0 < L) (ℓ : ℕ) (b : Quadtree.Box ℓ) :
    boxWidth L ℓ / 2 ≤ (boxCenter L ℓ b).1 := by
  rw [boxCenter_fst]
  have hw : 0 ≤ boxWidth L ℓ := (boxWidth_pos hL ℓ).le
  have hrow : (0 : ℝ) ≤ (b.row.val : ℝ) := Nat.cast_nonneg _
  nlinarith

private lemma two_le_abs_cast_sub_of_far {a b : ℕ} (h : a + 2 ≤ b ∨ b + 2 ≤ a) :
    (2 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
  rcases h with h | h
  · have hr : (a : ℝ) + 2 ≤ (b : ℝ) := by exact_mod_cast h
    rw [abs_sub_comm]; exact (show (2 : ℝ) ≤ (b : ℝ) - (a : ℝ) by linarith).trans (le_abs_self _)
  · have hr : (b : ℝ) + 2 ≤ (a : ℝ) := by exact_mod_cast h
    exact (show (2 : ℝ) ≤ (a : ℝ) - (b : ℝ) by linarith).trans (le_abs_self _)

private lemma two_mul_width_le_max_boxCenter_of_interactionList {L : ℝ} (hL : 0 < L) {ℓ : ℕ}
    {a b : Quadtree.Box (ℓ + 1)} (ha : a ∈ Quadtree.interactionList b) :
    2 * boxWidth L (ℓ + 1) ≤
      max |(boxCenter L (ℓ + 1) b).1 - (boxCenter L (ℓ + 1) a).1|
        |(boxCenter L (ℓ + 1) b).2 - (boxCenter L (ℓ + 1) a).2| := by
  rw [Quadtree.mem_interactionList] at ha
  have hw : 0 < boxWidth L (ℓ + 1) := boxWidth_pos hL (ℓ + 1)
  have hnot := ha.2
  simp_rw [Quadtree.isNeighbor_iff, abs_le] at hnot
  have hfar : (b.row.val + 2 ≤ a.row.val ∨ a.row.val + 2 ≤ b.row.val) ∨
      (b.col.val + 2 ≤ a.col.val ∨ a.col.val + 2 ≤ b.col.val) := by omega
  rcases hfar with hrow | hcol
  · have hdiff : (boxCenter L (ℓ + 1) b).1 - (boxCenter L (ℓ + 1) a).1 =
        ((b.row.val : ℝ) - (a.row.val : ℝ)) * boxWidth L (ℓ + 1) := by
      simp only [boxCenter_fst]; ring
    rw [hdiff, abs_mul, abs_of_pos hw]
    exact (mul_le_mul_of_nonneg_right (two_le_abs_cast_sub_of_far hrow) hw.le).trans
      (le_max_left _ _)
  · have hdiff : (boxCenter L (ℓ + 1) b).2 - (boxCenter L (ℓ + 1) a).2 =
        ((b.col.val : ℝ) - (a.col.val : ℝ)) * boxWidth L (ℓ + 1) := by
      simp only [boxCenter_snd]; ring
    rw [hdiff, abs_mul, abs_of_pos hw]
    exact (mul_le_mul_of_nonneg_right (two_le_abs_cast_sub_of_far hcol) hw.le).trans
      (le_max_right _ _)

private lemma evalTrivariateTaylor_eq_ofReal_trivariateTaylorReal
    (M : ℕ) (G : ℕ → ℕ → ℕ → ℝ) (Δr Δr₁ Δx : ℝ) :
    evalTrivariateTaylor M G Δr Δr₁ Δx = (trivariateTaylorReal M G Δr Δr₁ Δx : ℂ) := by
  rw [evalTrivariateTaylor_def, trivariateTaylorReal_def]
  push_cast
  rfl

private lemma boxWidth_le_boxWidth_of_le {L : ℝ} (hL : 0 < L) {k d : ℕ} (hk : k ≤ d) :
    boxWidth L d ≤ boxWidth L k := by
  rw [boxWidth_def, boxWidth_def]
  have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
  exact div_le_div_of_nonneg_left hL.le (by positivity) hpow

/-- Self-contained analytic FMM truncation error bound on `[0, L] × [0, L]`: for any `L > 0`,
`d ≥ 2`, truncation order `M : ℕ`, azimuthal mode `n : ℤ`, sources in `[0, L] × [0, L]`, and
target `p ∈ [0, L] × [0, L]`, the FMM error converges geometrically with rate `20 / 21` and
explicit constant `(21 / (2 * √((74 / 300) * (boxWidth L d)^2))) * ∑ q ∈ farSources, ‖S_n q‖`. -/
theorem norm_fmmModalField_sub_directModalField_le_analytic {ι : Type*} {L : ℝ} (hL : 0 < L)
    {d : ℕ} (hd : 2 ≤ d) (M : ℕ) (n : ℤ)
    (sources : Finset ι) (r_s z_s : ι → ℝ)
    (hdom : ∀ q ∈ sources, r_s q ∈ Set.Icc 0 L ∧ z_s q ∈ Set.Icc 0 L)
    (S_n : ι → ℂ) {p : ℝ × ℝ} (hp : p.1 ∈ Set.Icc 0 L ∧ p.2 ∈ Set.Icc 0 L) :
    ‖fmmModalField L d M n sources r_s z_s S_n p -
        directModalField sources r_s z_s S_n n p.1 p.2‖ ≤
      (21 / (2 * Real.sqrt ((74 / 300) * (boxWidth L d) ^ 2))) * (20 / 21 : ℝ) ^ (M + 1) *
        ∑ q ∈ farSources L d sources r_s z_s (assignBox L d p), ‖S_n q‖ := by
  refine norm_fmmModalField_sub_directModalField_le hL hd M n sources r_s z_s hdom S_n p ?_
  intro x _ hx b' c hc_mem q hq_mem
  set h := boxWidth L (x.1 + 1)
  have hh : 0 < h := boxWidth_pos hL (x.1 + 1)
  have hr₀ : h / 2 ≤ (boxCenter L (x.1 + 1) b').1 := boxCenter_fst_ge_half_width hL (x.1 + 1) b'
  have hr₁₀ : h / 2 ≤ (boxCenter L (x.1 + 1) c).1 := boxCenter_fst_ge_half_width hL (x.1 + 1) c
  have hsep : 2 * h ≤
      max |(boxCenter L (x.1 + 1) b').1 - (boxCenter L (x.1 + 1) c).1|
        |(boxCenter L (x.1 + 1) b').2 - (boxCenter L (x.1 + 1) c).2| :=
    two_mul_width_le_max_boxCenter_of_interactionList hL hc_mem
  have hp_box : inBox L (x.1 + 1) b' p :=
    inBox_ancestorBox_of_inBox hL.le hx (inBox_assignBox hL d p hp)
  have hq_mem' := (mem_sourcesInBox_iff L (x.1 + 1) c sources r_s z_s q).mp hq_mem
  have hq_box : inBox L (x.1 + 1) c (r_s q, z_s q) := by
    rw [← hq_mem'.2.2]
    exact inBox_assignBox hL (x.1 + 1) (r_s q, z_s q) hq_mem'.2.1
  have hΔp := abs_sub_boxCenter_le_of_inBox hp_box
  have hΔq := abs_sub_boxCenter_le_of_inBox hq_box
  have hΔx : |(p.2 - (boxCenter L (x.1 + 1) b').2) - (z_s q - (boxCenter L (x.1 + 1) c).2)| ≤ h :=
    (abs_sub _ _).trans (by linarith [hΔp.2, hΔq.2])
  have hsep_x : 2 * h ≤
      max |(boxCenter L (x.1 + 1) b').1 - (boxCenter L (x.1 + 1) c).1|
        |(boxCenter L (x.1 + 1) b').2 - (boxCenter L (x.1 + 1) c).2| := hsep
  have hbd := abs_trivariateTaylorReal_sub_modalGreens_le_of_fmm_sep
    hh hr₀ hr₁₀ hsep_x hΔp.1 hΔq.1 hΔx n M
  have hadd1 : (boxCenter L (x.1 + 1) b').1 + (p.1 - (boxCenter L (x.1 + 1) b').1) = p.1 := by
    ring
  have hadd2 : (boxCenter L (x.1 + 1) c).1 + (r_s q - (boxCenter L (x.1 + 1) c).1) = r_s q := by
    ring
  have hadd3 :
      ((boxCenter L (x.1 + 1) b').2 - (boxCenter L (x.1 + 1) c).2) +
        ((p.2 - (boxCenter L (x.1 + 1) b').2) - (z_s q - (boxCenter L (x.1 + 1) c).2)) =
      p.2 - z_s q := by
    ring
  rw [hadd1, hadd2, hadd3] at hbd
  rw [evalTrivariateTaylor_eq_ofReal_trivariateTaylorReal, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  have hw_le : boxWidth L d ≤ h := boxWidth_le_boxWidth_of_le hL hx
  have hwd_pos : 0 < boxWidth L d := boxWidth_pos hL d
  have hsqrt_le : Real.sqrt ((74 / 300) * (boxWidth L d) ^ 2) ≤ Real.sqrt ((74 / 300) * h ^ 2) := by
    apply Real.sqrt_le_sqrt
    nlinarith
  have hsqrt_pos : 0 < Real.sqrt ((74 / 300) * (boxWidth L d) ^ 2) := by positivity
  have hpref_le :
      21 / (2 * Real.sqrt ((74 / 300) * h ^ 2)) ≤
        21 / (2 * Real.sqrt ((74 / 300) * (boxWidth L d) ^ 2)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  exact hbd.trans (mul_le_mul_of_nonneg_right hpref_le (by positivity))

/-- Geometric convergence of the FMM modal field `fmmModalField L d M` to `directModalField` as
the Taylor truncation order `M → ∞` for every `p ∈ [0, L] × [0, L]`. -/
theorem tendsto_fmmModalField_atTop {ι : Type*} {L : ℝ} (hL : 0 < L)
    {d : ℕ} (hd : 2 ≤ d) (n : ℤ)
    (sources : Finset ι) (r_s z_s : ι → ℝ)
    (hdom : ∀ q ∈ sources, r_s q ∈ Set.Icc 0 L ∧ z_s q ∈ Set.Icc 0 L)
    (S_n : ι → ℂ) {p : ℝ × ℝ} (hp : p.1 ∈ Set.Icc 0 L ∧ p.2 ∈ Set.Icc 0 L) :
    Filter.Tendsto (fun M ↦ fmmModalField L d M n sources r_s z_s S_n p)
      Filter.atTop (𝓝 (directModalField sources r_s z_s S_n n p.1 p.2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let C : ℝ :=
    (21 / (2 * Real.sqrt ((74 / 300) * (boxWidth L d) ^ 2))) *
      ∑ q ∈ farSources L d sources r_s z_s (assignBox L d p), ‖S_n q‖
  have hlim : Filter.Tendsto (fun M : ℕ ↦ C * (20 / 21 : ℝ) ^ (M + 1)) Filter.atTop (𝓝 0) := by
    have hpow : Filter.Tendsto (fun M : ℕ ↦ (20 / 21 : ℝ) ^ M) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hpow1 : Filter.Tendsto (fun M : ℕ ↦ (20 / 21 : ℝ) ^ (M + 1)) Filter.atTop (𝓝 0) := by
      simpa [pow_succ, mul_zero] using hpow.mul_const (20 / 21 : ℝ)
    simpa [mul_zero] using hpow1.const_mul C
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun M ↦ ?_) hlim
  exact (norm_fmmModalField_sub_directModalField_le_analytic hL hd M n sources r_s z_s hdom S_n
    hp).trans_eq (by dsimp [C]; ring)

end FinalEvaluation

/-! ### Section 4 relative modal error -/

section RelativeError

/-- Maximum pointwise modal error `max |Φ^{(n)}_{FMM} - Φ^{(n)}_D|` over a nonempty finite set of
target points `targets`. -/
noncomputable def maxModalAbsError {ι κ : Type*} (L : ℝ) (d M : ℕ) (n : ℤ)
    (sources : Finset ι) (r_s z_s : ι → ℝ) (S_n : ι → ℂ)
    (targets : Finset κ) (htargets : targets.Nonempty) (r_f z_f : κ → ℝ) : ℝ :=
  targets.sup' htargets fun j ↦
    ‖fmmModalField L d M n sources r_s z_s S_n (r_f j, z_f j) -
      directModalField sources r_s z_s S_n n (r_f j) (z_f j)‖

/-- Unfolding identity for `Papers.arxiv_2301_01179.maxModalAbsError`. -/
lemma maxModalAbsError_def {ι κ : Type*} (L : ℝ) (d M : ℕ) (n : ℤ)
    (sources : Finset ι) (r_s z_s : ι → ℝ) (S_n : ι → ℂ)
    (targets : Finset κ) (htargets : targets.Nonempty) (r_f z_f : κ → ℝ) :
    maxModalAbsError L d M n sources r_s z_s S_n targets htargets r_f z_f =
      targets.sup' htargets fun j ↦
        ‖fmmModalField L d M n sources r_s z_s S_n (r_f j, z_f j) -
          directModalField sources r_s z_s S_n n (r_f j) (z_f j)‖ := rfl

/-- Maximum direct modal amplitude `max |Φ^{(n)}_D|` over a nonempty finite set of target points
`targets`. -/
noncomputable def maxDirectModalNorm {ι κ : Type*} (n : ℤ)
    (sources : Finset ι) (r_s z_s : ι → ℝ) (S_n : ι → ℂ)
    (targets : Finset κ) (htargets : targets.Nonempty) (r_f z_f : κ → ℝ) : ℝ :=
  targets.sup' htargets fun j ↦ ‖directModalField sources r_s z_s S_n n (r_f j) (z_f j)‖

/-- Unfolding identity for `Papers.arxiv_2301_01179.maxDirectModalNorm`. -/
lemma maxDirectModalNorm_def {ι κ : Type*} (n : ℤ)
    (sources : Finset ι) (r_s z_s : ι → ℝ) (S_n : ι → ℂ)
    (targets : Finset κ) (htargets : targets.Nonempty) (r_f z_f : κ → ℝ) :
    maxDirectModalNorm n sources r_s z_s S_n targets htargets r_f z_f =
      targets.sup' htargets fun j ↦ ‖directModalField sources r_s z_s S_n n (r_f j) (z_f j)‖ :=
  rfl

/-- Relative modal error `ε^{(n)} = max |Φ^{(n)}_{FMM} - Φ^{(n)}_D| / max |Φ^{(n)}_D|` from
Equation. -/
noncomputable def relativeModalError {ι κ : Type*} (L : ℝ) (d M : ℕ) (n : ℤ)
    (sources : Finset ι) (r_s z_s : ι → ℝ) (S_n : ι → ℂ)
    (targets : Finset κ) (htargets : targets.Nonempty) (r_f z_f : κ → ℝ) : ℝ :=
  maxModalAbsError L d M n sources r_s z_s S_n targets htargets r_f z_f /
    maxDirectModalNorm n sources r_s z_s S_n targets htargets r_f z_f

/-- Unfolding identity for `Papers.arxiv_2301_01179.relativeModalError`. -/
lemma relativeModalError_def {ι κ : Type*} (L : ℝ) (d M : ℕ) (n : ℤ)
    (sources : Finset ι) (r_s z_s : ι → ℝ) (S_n : ι → ℂ)
    (targets : Finset κ) (htargets : targets.Nonempty) (r_f z_f : κ → ℝ) :
    relativeModalError L d M n sources r_s z_s S_n targets htargets r_f z_f =
      maxModalAbsError L d M n sources r_s z_s S_n targets htargets r_f z_f /
        maxDirectModalNorm n sources r_s z_s S_n targets htargets r_f z_f := rfl

/-- Nonnegativity of `Papers.arxiv_2301_01179.maxModalAbsError`. -/
theorem maxModalAbsError_nonneg {ι κ : Type*} (L : ℝ) (d M : ℕ) (n : ℤ)
    (sources : Finset ι) (r_s z_s : ι → ℝ) (S_n : ι → ℂ)
    (targets : Finset κ) (htargets : targets.Nonempty) (r_f z_f : κ → ℝ) :
    0 ≤ maxModalAbsError L d M n sources r_s z_s S_n targets htargets r_f z_f := by
  obtain ⟨j₀, hj₀⟩ := htargets
  exact (norm_nonneg _).trans
    (Finset.le_sup' (f := fun j ↦
      ‖fmmModalField L d M n sources r_s z_s S_n (r_f j, z_f j) -
        directModalField sources r_s z_s S_n n (r_f j) (z_f j)‖) hj₀)

/-- Nonnegativity of `Papers.arxiv_2301_01179.maxDirectModalNorm`. -/
theorem maxDirectModalNorm_nonneg {ι κ : Type*} (n : ℤ)
    (sources : Finset ι) (r_s z_s : ι → ℝ) (S_n : ι → ℂ)
    (targets : Finset κ) (htargets : targets.Nonempty) (r_f z_f : κ → ℝ) :
    0 ≤ maxDirectModalNorm n sources r_s z_s S_n targets htargets r_f z_f := by
  obtain ⟨j₀, hj₀⟩ := htargets
  exact (norm_nonneg _).trans
    (Finset.le_sup' (f := fun j ↦ ‖directModalField sources r_s z_s S_n n (r_f j) (z_f j)‖) hj₀)

/-- Nonnegativity of `Papers.arxiv_2301_01179.relativeModalError`. -/
theorem relativeModalError_nonneg {ι κ : Type*} (L : ℝ) (d M : ℕ) (n : ℤ)
    (sources : Finset ι) (r_s z_s : ι → ℝ) (S_n : ι → ℂ)
    (targets : Finset κ) (htargets : targets.Nonempty) (r_f z_f : κ → ℝ) :
    0 ≤ relativeModalError L d M n sources r_s z_s S_n targets htargets r_f z_f :=
  div_nonneg
    (maxModalAbsError_nonneg L d M n sources r_s z_s S_n targets htargets r_f z_f)
    (maxDirectModalNorm_nonneg n sources r_s z_s S_n targets htargets r_f z_f)

/-- Vanishing of `Papers.arxiv_2301_01179.relativeModalError` when `fmmModalField` agrees
with `directModalField` at every target point. -/
theorem relativeModalError_eq_zero_of_eq {ι κ : Type*} (L : ℝ) (d M : ℕ) (n : ℤ)
    (sources : Finset ι) (r_s z_s : ι → ℝ) (S_n : ι → ℂ)
    (targets : Finset κ) (htargets : targets.Nonempty) (r_f z_f : κ → ℝ)
    (heq : ∀ j ∈ targets,
      fmmModalField L d M n sources r_s z_s S_n (r_f j, z_f j) =
        directModalField sources r_s z_s S_n n (r_f j) (z_f j)) :
    relativeModalError L d M n sources r_s z_s S_n targets htargets r_f z_f = 0 := by
  have hnum : maxModalAbsError L d M n sources r_s z_s S_n targets htargets r_f z_f = 0 := by
    refine le_antisymm ?_
      (maxModalAbsError_nonneg L d M n sources r_s z_s S_n targets htargets r_f z_f)
    refine Finset.sup'_le _ _ fun j hj ↦ ?_
    rw [heq j hj, sub_self, norm_zero]
  rw [relativeModalError_def, hnum, zero_div]

/-- Uniform upper bound on `Papers.arxiv_2301_01179.relativeModalError` from a uniform pointwise
absolute error bound `ε` across `targets` when `0 < maxDirectModalNorm`. -/
theorem relativeModalError_le {ι κ : Type*} (L : ℝ) (d M : ℕ) (n : ℤ)
    (sources : Finset ι) (r_s z_s : ι → ℝ) (S_n : ι → ℂ)
    (targets : Finset κ) (htargets : targets.Nonempty) (r_f z_f : κ → ℝ)
    (hmax : 0 < maxDirectModalNorm n sources r_s z_s S_n targets htargets r_f z_f)
    {ε : ℝ}
    (herr : ∀ j ∈ targets,
      ‖fmmModalField L d M n sources r_s z_s S_n (r_f j, z_f j) -
        directModalField sources r_s z_s S_n n (r_f j) (z_f j)‖ ≤ ε) :
    relativeModalError L d M n sources r_s z_s S_n targets htargets r_f z_f ≤
      ε / maxDirectModalNorm n sources r_s z_s S_n targets htargets r_f z_f := by
  rw [relativeModalError_def]
  refine div_le_div_of_nonneg_right ?_ hmax.le
  exact Finset.sup'_le _ _ fun j hj ↦ herr j hj

/-- Analytic geometric relative modal error bound on `[0, L] × [0, L]` with `0 < L`, `2 ≤ d`, and
`0 < maxDirectModalNorm`. -/
theorem relativeModalError_le_analytic {ι κ : Type*} {L : ℝ} (hL : 0 < L)
    {d : ℕ} (hd : 2 ≤ d) (M : ℕ) (n : ℤ)
    (sources : Finset ι) (r_s z_s : ι → ℝ)
    (hdom : ∀ q ∈ sources, r_s q ∈ Set.Icc 0 L ∧ z_s q ∈ Set.Icc 0 L)
    (S_n : ι → ℂ) (targets : Finset κ) (htargets : targets.Nonempty) (r_f z_f : κ → ℝ)
    (htdom : ∀ j ∈ targets, r_f j ∈ Set.Icc 0 L ∧ z_f j ∈ Set.Icc 0 L)
    (hmax : 0 < maxDirectModalNorm n sources r_s z_s S_n targets htargets r_f z_f) :
    relativeModalError L d M n sources r_s z_s S_n targets htargets r_f z_f ≤
      ((21 / (2 * Real.sqrt ((74 / 300) * (boxWidth L d) ^ 2))) *
        (20 / 21 : ℝ) ^ (M + 1) * ∑ q ∈ sources, ‖S_n q‖) /
        maxDirectModalNorm n sources r_s z_s S_n targets htargets r_f z_f := by
  refine relativeModalError_le L d M n sources r_s z_s S_n targets htargets r_f z_f hmax ?_
  intro j hj
  have hpt := norm_fmmModalField_sub_directModalField_le_analytic hL hd M n sources r_s z_s hdom
    S_n (p := (r_f j, z_f j)) (htdom j hj)
  have hsum : (∑ q ∈ farSources L d sources r_s z_s (assignBox L d (r_f j, z_f j)), ‖S_n q‖) ≤
      ∑ q ∈ sources, ‖S_n q‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg (farSources_subset_sources L d sources r_s z_s _)
      (fun _ _ _ ↦ norm_nonneg _)
  have hpref : 0 ≤ (21 / (2 * Real.sqrt ((74 / 300) * (boxWidth L d) ^ 2))) *
      (20 / 21 : ℝ) ^ (M + 1) := by positivity
  exact hpt.trans (mul_le_mul_of_nonneg_left hsum hpref)

/-- Geometric convergence of `relativeModalError` to `0` as the Taylor truncation order `M → ∞`
whenever sources and targets lie in `[0, L] × [0, L]` and `0 < maxDirectModalNorm`. -/
theorem tendsto_relativeModalError_atTop {ι κ : Type*} {L : ℝ} (hL : 0 < L)
    {d : ℕ} (hd : 2 ≤ d) (n : ℤ)
    (sources : Finset ι) (r_s z_s : ι → ℝ)
    (hdom : ∀ q ∈ sources, r_s q ∈ Set.Icc 0 L ∧ z_s q ∈ Set.Icc 0 L)
    (S_n : ι → ℂ) (targets : Finset κ) (htargets : targets.Nonempty) (r_f z_f : κ → ℝ)
    (htdom : ∀ j ∈ targets, r_f j ∈ Set.Icc 0 L ∧ z_f j ∈ Set.Icc 0 L)
    (hmax : 0 < maxDirectModalNorm n sources r_s z_s S_n targets htargets r_f z_f) :
    Filter.Tendsto
      (fun M ↦ relativeModalError L d M n sources r_s z_s S_n targets htargets r_f z_f)
      Filter.atTop (𝓝 0) := by
  let C : ℝ :=
    ((21 / (2 * Real.sqrt ((74 / 300) * (boxWidth L d) ^ 2))) * ∑ q ∈ sources, ‖S_n q‖) /
      maxDirectModalNorm n sources r_s z_s S_n targets htargets r_f z_f
  have hlim : Filter.Tendsto (fun M : ℕ ↦ C * (20 / 21 : ℝ) ^ (M + 1)) Filter.atTop (𝓝 0) := by
    have hpow : Filter.Tendsto (fun M : ℕ ↦ (20 / 21 : ℝ) ^ M) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hpow1 : Filter.Tendsto (fun M : ℕ ↦ (20 / 21 : ℝ) ^ (M + 1)) Filter.atTop (𝓝 0) := by
      simpa [pow_succ, mul_zero] using hpow.mul_const (20 / 21 : ℝ)
    simpa [mul_zero] using hpow1.const_mul C
  refine squeeze_zero
    (fun M ↦ relativeModalError_nonneg L d M n sources r_s z_s S_n targets htargets r_f z_f)
    (fun M ↦ ?_) hlim
  exact (relativeModalError_le_analytic hL hd M n sources r_s z_s hdom S_n targets htargets r_f z_f
    htdom hmax).trans_eq (by dsimp [C]; ring)

end RelativeError

/-! ### Concrete end-to-end and off-center intended-domain witnesses -/

section NonVacuity

/-- Concrete depth-`2`, order-`1`, mode-`0` non-vacuity witness on `[0, 8] × [0, 8]` with positive
ring radius `r_q = 1 > 0` and positive target radius `r = 5 > 0`, verifying `fmmModalField`,
`fmmModalField_sub_directModalField_eq`, `relativeModalError_nonneg`, and
`directModalField ≠ 0`. -/
theorem concrete_fmm_end_to_end_witness :
    let sources : Finset (Fin 1) := Finset.univ
    let targets : Finset (Fin 1) := Finset.univ
    let r_s : Fin 1 → ℝ := fun _ ↦ 1
    let z_s : Fin 1 → ℝ := fun _ ↦ 1
    let S_n : Fin 1 → ℂ := fun _ ↦ 1
    let r_f : Fin 1 → ℝ := fun _ ↦ 5
    let z_f : Fin 1 → ℝ := fun _ ↦ 5
    fmmModalField 8 2 1 0 sources r_s z_s S_n (5, 5) =
        (modalGreens 0 5 1 (5 - 1) : ℂ) ∧
      fmmModalField 8 2 1 0 sources r_s z_s S_n (5, 5) -
        directModalField sources r_s z_s S_n 0 5 5 = 0 ∧
      0 ≤ relativeModalError 8 2 1 0 sources r_s z_s S_n targets
        ⟨0, Finset.mem_univ 0⟩ r_f z_f ∧
      directModalField sources r_s z_s S_n 0 5 5 ≠ 0 := by
  intro sources targets r_s z_s S_n r_f z_f
  have hL : (0 : ℝ) < 8 := by norm_num
  have hbw : boxWidth 8 2 = 2 := by rw [boxWidth_def]; norm_num
  let b_src : Quadtree.Box 2 := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
  let b_tgt : Quadtree.Box 2 := ⟨⟨2, by decide⟩, ⟨2, by decide⟩⟩
  have hassign_src : assignBox 8 2 (1, 1) = b_src := by
    ext <;> simp [b_src, assignBox_row, assignBox_col, hbw] <;> norm_num
  have hassign_tgt : assignBox 8 2 (5, 5) = b_tgt := by
    have hfl : ⌊(5 : ℝ) / 2⌋₊ = 2 := by rw [Nat.floor_eq_iff (by norm_num)]; norm_num
    ext <;> simp [b_tgt, assignBox_row, assignBox_col, hbw, hfl]
  have hcenter_src : boxCenter 8 2 b_src = (1, 1) := by
    ext <;> simp [b_src, boxCenter_fst, boxCenter_snd, hbw]
  have hcenter_tgt : boxCenter 8 2 b_tgt = (5, 5) := by
    ext <;> simp [b_tgt, boxCenter_fst, boxCenter_snd, hbw] <;> norm_num
  have hsrc_box : ∀ a : Quadtree.Box 2,
      sourcesInBox 8 2 a sources r_s z_s = if a = b_src then sources else ∅ := by
    intro a; ext q
    simp only [mem_sourcesInBox_iff, sources, r_s, z_s, Finset.mem_univ, true_and]
    split_ifs with ha
    · subst ha; simp only [Finset.mem_univ, iff_true]
      exact ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, hassign_src⟩
    · simp only [Finset.notMem_empty, iff_false, not_and]
      intro _ heq; exact ha (heq.symm.trans hassign_src)
  have hdir : directModalField sources r_s z_s S_n 0 5 5 = (modalGreens 0 5 1 (5 - 1) : ℂ) := by
    simp [directModalField_def, sources, r_s, z_s, S_n]
  have hfmm : fmmModalField 8 2 1 0 sources r_s z_s S_n (5, 5) =
      (modalGreens 0 5 1 (5 - 1) : ℂ) := by
    rw [fmmModalField_def]; dsimp only; rw [hassign_tgt]
    have hnear : (∑ a ∈ Quadtree.nearField b_tgt,
        directModalField (sourcesInBox 8 2 a sources r_s z_s) r_s z_s S_n 0 5 5) = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have hne : a ≠ b_src := by
        rintro rfl; rw [Quadtree.mem_nearField, Quadtree.isNeighbor_iff] at ha; revert ha; decide
      rw [hsrc_box a, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), directModalField_empty]
    have hdown2 : downwardLocal 8 2 1 0 sources r_s z_s S_n 2 b_tgt = fun k l ↦
        l2lShift 1
          ((boxCenter 8 1 b_tgt.parent).1 - (boxCenter 8 2 b_tgt).1)
          ((boxCenter 8 1 b_tgt.parent).2 - (boxCenter 8 2 b_tgt).2)
          (downwardLocal 8 2 1 0 sources r_s z_s S_n 1 b_tgt.parent) k l +
        ∑ a ∈ Quadtree.interactionList b_tgt,
          s2lShift 1 (boxCenter 8 2 b_tgt).1 (boxCenter 8 2 b_tgt).2
            (boxCenter 8 2 a).1 (boxCenter 8 2 a).2
            (upwardMoments 8 2 sources r_s z_s S_n 2 a)
            (canonicalGnbarTable 0 1
              (max (boxCenter 8 2 b_tgt).1 (boxCenter 8 2 a).1)
              (min (boxCenter 8 2 b_tgt).1 (boxCenter 8 2 a).1)
              |(boxCenter 8 2 b_tgt).2 - (boxCenter 8 2 a).2|) k l := rfl
    have hdown1 : downwardLocal 8 2 1 0 sources r_s z_s S_n 1 b_tgt.parent = 0 := rfl
    rw [hnear, add_zero, hdown2, evalLocal_add, evalLocal_l2lShift_boxCenter,
      hdown1, evalLocal_zero, zero_add, evalLocal_sum]
    have hs2l_mem : b_src ∈ Quadtree.interactionList b_tgt := by
      rw [Quadtree.mem_interactionList, Quadtree.isNeighbor_iff, Quadtree.isNeighbor_iff]
      simp only [Quadtree.row_parent, Quadtree.col_parent]; decide
    rw [Finset.sum_eq_single b_src]
    · have hup : upwardMoments 8 2 sources r_s z_s S_n 2 b_src =
          sourceMoments (sourcesInBox 8 2 b_src sources r_s z_s) r_s z_s S_n
            (boxCenter 8 2 b_src) :=
        funext fun i ↦ funext fun j ↦ upwardMoments_eq_sourceMoments hL 2 sources r_s z_s S_n
          le_rfl b_src i j
      rw [hup]
      have hsep : 0 < ((boxCenter 8 2 b_tgt).1 - (boxCenter 8 2 b_src).1) ^ 2 +
          ((boxCenter 8 2 b_tgt).2 - (boxCenter 8 2 b_src).2) ^ 2 := by
        rw [hcenter_tgt, hcenter_src]; norm_num
      rw [evalLocal_s2lShift_canonicalGnbarTable 1 0
        (sourcesInBox 8 2 b_src sources r_s z_s) r_s z_s S_n
        (boxCenter_fst_pos hL 2 b_tgt) (boxCenter_fst_pos hL 2 b_src) hsep (5, 5),
        hsrc_box b_src, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), hcenter_tgt, hcenter_src]
      simp [sources, r_s, z_s, S_n, evalTrivariateTaylor_def, Finset.sum_range_succ,
        gnbar_zero_zero_zero]
    · intro a _ hne
      have hup : upwardMoments 8 2 sources r_s z_s S_n 2 a = 0 := by
        ext i j
        rw [upwardMoments_eq_sourceMoments hL 2 sources r_s z_s S_n le_rfl a i j,
          hsrc_box a, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), sourceMoments_empty]
        rfl
      rw [hup]; simp [evalLocal_def, s2lShift_zero]
    · intro hnot; exact (hnot hs2l_mem).elim
  have hne_zero : directModalField sources r_s z_s S_n 0 5 5 ≠ 0 := by
    rw [hdir]
    exact Complex.ofReal_ne_zero.mpr
      (modalGreens_pos 0 (by norm_num) (by norm_num) (by norm_num)).ne'
  exact ⟨hfmm, by rw [hfmm, hdir, sub_self],
    relativeModalError_nonneg 8 2 1 0 sources r_s z_s S_n targets ⟨0, Finset.mem_univ 0⟩
      r_f z_f,
    hne_zero⟩

/-- Concrete depth-`3`, order-`1`, mode-`0` off-center witness on `[0, 8] × [0, 8]` where neither
the source `(1/4, 3/4)` nor the target `(21/4, 23/4)` sits at a box center, exercising nontrivial
`M2M`, `S2L`, and `L2L` shifting along with the unconditional analytic error bounds. -/
theorem concrete_fmm_off_center_witness :
    let sources : Finset (Fin 1) := Finset.univ
    let targets : Finset (Fin 1) := Finset.univ
    let r_s : Fin 1 → ℝ := fun _ ↦ 1 / 4
    let z_s : Fin 1 → ℝ := fun _ ↦ 3 / 4
    let S_n : Fin 1 → ℂ := fun _ ↦ 1
    let r_f : Fin 1 → ℝ := fun _ ↦ 21 / 4
    let z_f : Fin 1 → ℝ := fun _ ↦ 23 / 4
    let b_src3 : Quadtree.Box 3 := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
    let b_src2 : Quadtree.Box 2 := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
    let b_tgt3 : Quadtree.Box 3 := ⟨⟨5, by decide⟩, ⟨5, by decide⟩⟩
    (r_s 0, z_s 0) ≠ boxCenter 8 3 b_src3 ∧
      (r_f 0, z_f 0) ≠ boxCenter 8 3 b_tgt3 ∧
      upwardMoments 8 3 sources r_s z_s S_n 2 b_src2 1 0 ≠ 0 ∧
      0 < maxDirectModalNorm 0 sources r_s z_s S_n targets ⟨0, Finset.mem_univ 0⟩ r_f z_f ∧
      ‖fmmModalField 8 3 1 0 sources r_s z_s S_n (r_f 0, z_f 0) -
          directModalField sources r_s z_s S_n 0 (r_f 0) (z_f 0)‖ ≤
        (21 / (2 * Real.sqrt ((74 / 300) * (boxWidth 8 3) ^ 2))) * (20 / 21 : ℝ) ^ 2 * 1 ∧
      relativeModalError 8 3 1 0 sources r_s z_s S_n targets ⟨0, Finset.mem_univ 0⟩ r_f z_f ≤
        ((21 / (2 * Real.sqrt ((74 / 300) * (boxWidth 8 3) ^ 2))) * (20 / 21 : ℝ) ^ 2 * 1) /
          maxDirectModalNorm 0 sources r_s z_s S_n targets ⟨0, Finset.mem_univ 0⟩ r_f z_f := by
  intro sources targets r_s z_s S_n r_f z_f b_src3 b_src2 b_tgt3
  have hL : (0 : ℝ) < 8 := by norm_num
  have hbw3 : boxWidth 8 3 = 1 := by rw [boxWidth_def]; norm_num
  have hbw2 : boxWidth 8 2 = 2 := by rw [boxWidth_def]; norm_num
  have hc_src3 : boxCenter 8 3 b_src3 = (1 / 2, 1 / 2) := by
    ext <;> simp [b_src3, boxCenter_fst, boxCenter_snd, hbw3]
  have hc_tgt3 : boxCenter 8 3 b_tgt3 = (11 / 2, 11 / 2) := by
    ext <;> simp [b_tgt3, boxCenter_fst, boxCenter_snd, hbw3] <;> norm_num
  have hc_src2 : boxCenter 8 2 b_src2 = (1, 1) := by
    ext <;> simp [b_src2, boxCenter_fst, boxCenter_snd, hbw2]
  have hne_src : (r_s 0, z_s 0) ≠ boxCenter 8 3 b_src3 := by
    rw [hc_src3]; intro h; have h1 := congrArg Prod.fst h; norm_num [r_s] at h1
  have hne_tgt : (r_f 0, z_f 0) ≠ boxCenter 8 3 b_tgt3 := by
    rw [hc_tgt3]; intro h; have h1 := congrArg Prod.fst h; norm_num [r_f] at h1
  have hassign_src2 : assignBox 8 2 (1 / 4, 3 / 4) = b_src2 := by
    ext <;> simp [b_src2, assignBox_row, assignBox_col, hbw2, Nat.floor_eq_zero] <;> norm_num
  have hup_ne : upwardMoments 8 3 sources r_s z_s S_n 2 b_src2 1 0 ≠ 0 := by
    rw [upwardMoments_eq_sourceMoments hL 3 sources r_s z_s S_n (by decide) b_src2 1 0,
      sourceMoments_def, hc_src2]
    have hmem : (0 : Fin 1) ∈ sourcesInBox 8 2 b_src2 sources r_s z_s := by
      rw [mem_sourcesInBox_iff]
      exact ⟨Finset.mem_univ 0, ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
        hassign_src2⟩
    have hsub : sourcesInBox 8 2 b_src2 sources r_s z_s = Finset.univ :=
      Finset.eq_univ_of_forall fun q ↦ by fin_cases q; exact hmem
    rw [hsub]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, S_n, r_s, z_s,
      pow_one, pow_zero, mul_one, one_mul]
    intro h; have hre := congrArg Complex.re h; norm_num at hre
  have hdom : ∀ q ∈ sources, r_s q ∈ Set.Icc 0 8 ∧ z_s q ∈ Set.Icc 0 8 := by
    intro q _; exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have htdom : ∀ j ∈ targets, r_f j ∈ Set.Icc 0 8 ∧ z_f j ∈ Set.Icc 0 8 := by
    intro j _; exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hmax_pos : 0 < maxDirectModalNorm 0 sources r_s z_s S_n targets
      ⟨0, Finset.mem_univ 0⟩ r_f z_f := by
    have hval : maxDirectModalNorm 0 sources r_s z_s S_n targets ⟨0, Finset.mem_univ 0⟩ r_f z_f =
        ‖directModalField sources r_s z_s S_n 0 (r_f 0) (z_f 0)‖ := by
      simp [maxDirectModalNorm_def, targets]
    rw [hval, directModalField_def]
    simp only [sources, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, S_n,
      one_mul, Complex.norm_real, Real.norm_eq_abs, abs_pos]
    exact (modalGreens_pos 0 (by norm_num) (by norm_num) (by norm_num)).ne'
  have hpt := norm_fmmModalField_sub_directModalField_le_analytic hL (by decide : 2 ≤ 3) 1 0
    sources r_s z_s hdom S_n (p := (r_f 0, z_f 0)) (htdom 0 (Finset.mem_univ 0))
  have hfar_le : (∑ q ∈ farSources 8 3 sources r_s z_s (assignBox 8 3 (r_f 0, z_f 0)), ‖S_n q‖) ≤
      1 := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (farSources_subset_sources 8 3 sources r_s z_s (assignBox 8 3 (r_f 0, z_f 0)))
      (fun q _ _ ↦ norm_nonneg (S_n q))
    simpa [sources, S_n] using hsub
  have hpt' := hpt.trans (mul_le_mul_of_nonneg_left hfar_le (by positivity))
  have hrel := relativeModalError_le_analytic hL (by decide : 2 ≤ 3) 1 0 sources r_s z_s hdom S_n
    targets ⟨0, Finset.mem_univ 0⟩ r_f z_f htdom hmax_pos
  have hsum_src : (∑ q ∈ sources, ‖S_n q‖) = 1 := by simp [sources, S_n]
  rw [hsum_src] at hrel
  exact ⟨hne_src, hne_tgt, hup_ne, hmax_pos, hpt', hrel⟩

end NonVacuity

end Papers.arxiv_2301_01179
