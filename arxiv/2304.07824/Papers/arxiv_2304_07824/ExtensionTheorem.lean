module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Balcerzak, Lubica Hola, Dusan Holy,
   "Properties of equi-Baire 1 and equi-Lebesgue families of functions", arXiv:2304.07824,
   https://arxiv.org/abs/2304.07824v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_07824.BaireCharacterizations

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Extension of Equicontinuous Families to Equi-Baire 1 Families

This module formalizes the Kuratowski-type extension theorem concluding Section 6 of Marek
Balcerzak, Ľubica Holá, and Dušan Holý, *Properties of equi-Baire 1 and equi-Lebesgue families
of functions* (`arXiv:2304.07824`, `main.tex`, L609–646), proved
from first principles under standard Lean axioms.

Given a separable pseudometric space `X`, a complete metric space `Y`, a nonempty subset
`H ⊆ X`, and an equicontinuous family `ℱ : Set (H → Y)`, we construct a simultaneous extension
operator `ext : (H → Y) → (X → Y)` via a coherent `Nat.rec` / `Nat.pair` tower of pairwise
disjoint $F_\sigma$-partitions of `X` and Baire-class-1 step approximations converging uniformly
on `X`. The extended family `ext '' ℱ` is shown to be equi-Lebesgue and therefore equi-Baire 1.

## Main declarations

- `Papers.arxiv_2304_07824.exists_extension_isEquiLebesgue_of_equicontinuous`: every
  equicontinuous family `ℱ : Set (H → Y)` on a nonempty subset `H` of a separable pseudometric
  space `X` into a complete metric space `Y` extends simultaneously to an equi-Lebesgue family
  on `X`.
- `Papers.arxiv_2304_07824.exists_extension_isEquiBaireOne_of_equicontinuous`: every
  equicontinuous family `ℱ : Set (H → Y)` on a nonempty subset `H` of a separable pseudometric
  space `X` into a complete metric space `Y` extends simultaneously to an equi-Baire 1 family
  on `X`.

## Source correspondence

- `main.tex` (Section 6, L609–646):
  - `Theorem \ref{Last}` (`main.tex:609-613`, proof `main.tex:614-646`):
    `exists_extension_isEquiLebesgue_of_equicontinuous` (`main.tex:642-645`) and
    `exists_extension_isEquiBaireOne_of_equicontinuous` (`main.tex:609-613`).

## Formalization Notes

- Generalization note on `Theorem \ref{Last}` (`main.tex:609-613`): the paper assumes that `H`
  is a $G_\delta$ subset of `X` and that `Y` is separable (inherited from Kuratowski's general
  Baire-class-$\alpha$ extension theorem `[Ku, pp. 434–435]`). Because `ℱ` is equicontinuous on
  `H`, open neighborhoods in `H` lift directly to open subsets of the separable space `X`, and
  coherent sample points in `F_i^n ∩ H` avoid discretizing `Y`. Both `IsGδ H` and
  `[SeparableSpace Y]` are therefore omitted as unnecessary hypotheses, while
  `PseudoMetricSpace X` generalizes `MetricSpace X`.
- Minor clerical note on display equation `(\ref{equa2})` (`main.tex:635`): the text writes
  `for each x \in H if n \ge k` where `for each x \in X if n \ge k` is intended and immediately
  used in `main.tex:639-640` to take the uniform Cauchy limit across `X`.
-/

public section

open Filter Metric Set TopologicalSpace Topology
open PaperLib

namespace Papers.arxiv_2304_07824

section KuratowskiExtension

private noncomputable def kuratowskiScale (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) / 2 / 2 ^ n

private lemma kuratowskiScale_pos (n : ℕ) : 0 < kuratowskiScale n := by
  dsimp only [kuratowskiScale]
  positivity

private lemma tendsto_kuratowskiScale : Tendsto kuratowskiScale atTop (𝓝 0) := by
  have heq : kuratowskiScale = fun n : ℕ ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n := by
    ext n
    dsimp only [kuratowskiScale]
    rw [one_div_pow]
    ring
  rw [heq, ← mul_zero (1 / 4 : ℝ)]
  exact tendsto_const_nhds.mul
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))

private lemma isBoldfaceSigma0_two_of_isClosed {X : Type*} [TopologicalSpace X] {C : Set X}
    (hC : IsClosed C) : Descriptive.IsBoldfaceSigma0 2 C :=
  (Descriptive.isBoldfacePi0_one_iff.mpr hC).isBoldfaceSigma0_succ

private lemma exists_countable_open_cover_of_equicontinuous {X Y : Type*}
    [PseudoMetricSpace X] [SeparableSpace X] [PseudoMetricSpace Y] {H : Set X}
    (hHne : H.Nonempty) {ℱ : Set (H → Y)} (hℱ : ℱ.Equicontinuous) {ε : ℝ} (hε : 0 < ε) :
    ∃ O : ℕ → Set X, (∀ k : ℕ, IsOpen (O k)) ∧ H ⊆ ⋃ k : ℕ, O k ∧
      ∀ k : ℕ, ∀ f ∈ ℱ, ∀ y z : H, y.1 ∈ O k → z.1 ∈ O k → dist (f y) (f z) ≤ ε := by
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  obtain ⟨ℬ, hℬc, -, hℬ_basis⟩ := TopologicalSpace.exists_countable_basis X
  let 𝒮 : Set (Set X) :=
    {B ∈ ℬ | ∀ f ∈ ℱ, ∀ y z : H, y.1 ∈ B → z.1 ∈ B → dist (f y) (f z) ≤ ε}
  have h𝒮c : 𝒮.Countable := hℬc.mono (sep_subset _ _)
  have hmem_𝒮 (x : H) : ∃ B ∈ 𝒮, x.1 ∈ B := by
    obtain ⟨U, hUnhds, hUosc⟩ :=
      (Metric.equicontinuousAt_iff_pair (F := ((↑) : ℱ → H → Y)) (x₀ := x)).mp (hℱ x) ε hε
    obtain ⟨δ, hδpos, hδsub⟩ := Metric.mem_nhds_iff.mp hUnhds
    obtain ⟨B, hBℬ, hxB, hBball⟩ :=
      hℬ_basis.exists_subset_of_mem_open (mem_ball_self hδpos) isOpen_ball
    refine ⟨B, ⟨hBℬ, fun f hf y z hyB hzB ↦ ?_⟩, hxB⟩
    have hyU : y ∈ U := hδsub (by simpa only [mem_ball, Subtype.dist_eq] using hBball hyB)
    have hzU : z ∈ U := hδsub (by simpa only [mem_ball, Subtype.dist_eq] using hBball hzB)
    exact (hUosc y hyU z hzU ⟨f, hf⟩).le
  obtain ⟨B₀, hB₀𝒮, -⟩ := hmem_𝒮 ⟨hHne.some, hHne.some_mem⟩
  obtain ⟨O, hO_eq⟩ := h𝒮c.exists_eq_range ⟨B₀, hB₀𝒮⟩
  have hO𝒮 (k : ℕ) : O k ∈ 𝒮 := hO_eq ▸ mem_range_self k
  refine ⟨O, fun k ↦ hℬ_basis.isOpen (hO𝒮 k).1, fun x hxH ↦ ?_, fun k ↦ (hO𝒮 k).2⟩
  obtain ⟨B, hB𝒮, hxB⟩ := hmem_𝒮 ⟨x, hxH⟩
  obtain ⟨k, rfl⟩ := mem_range.mp (hO_eq.symm ▸ hB𝒮)
  exact mem_iUnion.mpr ⟨k, hxB⟩

private lemma exists_disjoint_fSigma_partition_of_equicontinuous {X Y : Type*}
    [PseudoMetricSpace X] [SeparableSpace X] [PseudoMetricSpace Y] {H : Set X}
    (hHne : H.Nonempty) {ℱ : Set (H → Y)} (hℱ : ℱ.Equicontinuous) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ → Set X,
      (∀ i : ℕ, Descriptive.IsBoldfaceSigma0 2 (D i)) ∧
      Pairwise (fun i j ↦ Disjoint (D i) (D j)) ∧
      (⋃ i : ℕ, D i) = Set.univ ∧
      ∀ i : ℕ, ∀ f ∈ ℱ, ∀ y z : H, y.1 ∈ D i → z.1 ∈ D i → dist (f y) (f z) ≤ ε := by
  classical
  obtain ⟨O, hOo, hHO, hOosc⟩ := exists_countable_open_cover_of_equicontinuous hHne hℱ hε
  let D : ℕ → Set X := fun i ↦
    match i with
    | 0 => (⋃ k : ℕ, O k)ᶜ
    | k + 1 => O k ∩ (⋃ j ∈ Finset.range k, O j)ᶜ
  have hDFσ (i : ℕ) : Descriptive.IsBoldfaceSigma0 2 (D i) := by
    cases i with
    | zero =>
      exact isBoldfaceSigma0_two_of_isClosed (isOpen_iUnion hOo).isClosed_compl
    | succ k =>
      exact (hOo k).isBoldfaceSigma0_two.inter
        (isBoldfaceSigma0_two_of_isClosed (isOpen_biUnion fun j _ ↦ hOo j).isClosed_compl)
  have hdisj_lt {i j : ℕ} (hij : i < j) : Disjoint (D i) (D j) := by
    cases j with
    | zero => exact (Nat.not_lt_zero i hij).elim
    | succ b =>
      cases i with
      | zero =>
        exact Set.disjoint_left.mpr fun x hx0 hxb ↦ hx0 (mem_iUnion.mpr ⟨b, hxb.1⟩)
      | succ a =>
        have hab : a < b := Nat.succ_lt_succ_iff.mp hij
        exact Set.disjoint_left.mpr fun x hxa hxb ↦
          hxb.2 (mem_iUnion₂.mpr ⟨a, Finset.mem_range.mpr hab, hxa.1⟩)
  have hDdisj : Pairwise (fun i j ↦ Disjoint (D i) (D j)) := fun i j hne ↦
    (lt_or_gt_of_ne hne).elim hdisj_lt fun hji ↦ (hdisj_lt hji).symm
  have hDcov : (⋃ i : ℕ, D i) = Set.univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    by_cases hex : ∃ k : ℕ, x ∈ O k
    · let k : ℕ := Nat.find hex
      refine mem_iUnion.mpr ⟨k + 1, Nat.find_spec hex, fun hxlt ↦ ?_⟩
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hxlt
      exact Nat.find_min hex (Finset.mem_range.mp hj) hxj
    · exact mem_iUnion.mpr ⟨0, fun hxu ↦ hex (mem_iUnion.mp hxu)⟩
  have hDosc (i : ℕ) :
      ∀ f ∈ ℱ, ∀ y z : H, y.1 ∈ D i → z.1 ∈ D i → dist (f y) (f z) ≤ ε := by
    cases i with
    | zero =>
      exact fun _ _ y _ hy0 _ ↦ (hy0 (hHO y.2)).elim
    | succ k =>
      exact fun f hf y z hy hz ↦ hOosc k f hf y z hy.1 hz.1
  exact ⟨D, hDFσ, hDdisj, hDcov, hDosc⟩

private noncomputable def kuratowskiCellValue {X Y : Type*} {H : Set X} (xBase : H)
    (F : ℕ → ℕ → Set X) : ℕ → ℕ → (H → Y) → Y
  | 0, i, f => by
    classical
    exact if hne : ∃ z : H, z.1 ∈ F 0 i then f hne.choose else f xBase
  | n + 1, p, f => by
    classical
    exact if hne : ∃ z : H, z.1 ∈ F (n + 1) p then
      f hne.choose
    else
      kuratowskiCellValue xBase F n (Nat.unpair p).1 f

private lemma exists_coherent_fSigma_tower_of_equicontinuous {X Y : Type*}
    [PseudoMetricSpace X] [SeparableSpace X] [PseudoMetricSpace Y] {H : Set X}
    (hHne : H.Nonempty) {ℱ : Set (H → Y)} (hℱ : ℱ.Equicontinuous) :
    ∃ (F : ℕ → ℕ → Set X) (h : ℕ → (H → Y) → X → Y),
      (∀ n i : ℕ, Descriptive.IsBoldfaceSigma0 2 (F n i)) ∧
      (∀ n : ℕ, (⋃ i : ℕ, F n i) = Set.univ) ∧
      (∀ (n i : ℕ) (f : H → Y), ∀ x ∈ F n i, ∀ x' ∈ F n i, h n f x = h n f x') ∧
      (∀ (n : ℕ) (f : H → Y), Descriptive.IsBaireOne (h n f)) ∧
      (∀ n : ℕ, ∀ f ∈ ℱ, ∀ x : H, dist (h n f x.1) (f x) ≤ kuratowskiScale n) ∧
      ∀ n : ℕ, ∀ f ∈ ℱ, ∀ x : X,
        dist (h n f x) (h (n + 1) f x) ≤ kuratowskiScale n := by
  classical
  choose D hDFσ hDdisj hDcov hDosc using fun n : ℕ ↦
    exists_disjoint_fSigma_partition_of_equicontinuous hHne hℱ (kuratowskiScale_pos n)
  let F : ℕ → ℕ → Set X :=
    Nat.rec (D 0) fun n Fn p ↦ Fn (Nat.unpair p).1 ∩ D (n + 1) (Nat.unpair p).2
  have hFFσ (n : ℕ) : ∀ i : ℕ, Descriptive.IsBoldfaceSigma0 2 (F n i) := by
    induction n with
    | zero => exact hDFσ 0
    | succ n ih =>
      exact fun p ↦ (ih (Nat.unpair p).1).inter (hDFσ (n + 1) (Nat.unpair p).2)
  have hFdisj (n : ℕ) : Pairwise (fun i j ↦ Disjoint (F n i) (F n j)) := by
    induction n with
    | zero => exact hDdisj 0
    | succ n ih =>
      intro p q hpq
      by_cases h1 : (Nat.unpair p).1 = (Nat.unpair q).1
      · have h2 : (Nat.unpair p).2 ≠ (Nat.unpair q).2 := fun h2 ↦
          hpq (by rw [← Nat.pair_unpair p, ← Nat.pair_unpair q, h1, h2])
        exact (hDdisj (n + 1) h2).mono inter_subset_right inter_subset_right
      · exact (ih h1).mono inter_subset_left inter_subset_left
  have hFcov (n : ℕ) : (⋃ i : ℕ, F n i) = Set.univ := by
    induction n with
    | zero => exact hDcov 0
    | succ n ih =>
      refine eq_univ_of_forall fun x ↦ ?_
      obtain ⟨i, hxi⟩ := mem_iUnion.mp ((ih).ge (mem_univ x))
      obtain ⟨j, hxj⟩ := mem_iUnion.mp ((hDcov (n + 1)).ge (mem_univ x))
      exact mem_iUnion.mpr ⟨Nat.pair i j, by simpa [F, Nat.unpair_pair] using ⟨hxi, hxj⟩⟩
  have hFosc (n i : ℕ) :
      ∀ f ∈ ℱ, ∀ y z : H, y.1 ∈ F n i → z.1 ∈ F n i →
        dist (f y) (f z) ≤ kuratowskiScale n := by
    cases n with
    | zero => exact hDosc 0 i
    | succ n =>
      exact fun f hf y z hy hz ↦ hDosc (n + 1) (Nat.unpair i).2 f hf y z hy.2 hz.2
  let xBase : H := ⟨hHne.some, hHne.some_mem⟩
  let c : ℕ → ℕ → (H → Y) → Y := kuratowskiCellValue xBase F
  have hc_dist_self (n i : ℕ) {f : H → Y} (hf : f ∈ ℱ) (y : H) (hy : y.1 ∈ F n i) :
      dist (c n i f) (f y) ≤ kuratowskiScale n := by
    have hne : ∃ z : H, z.1 ∈ F n i := ⟨y, hy⟩
    cases n with
    | zero =>
      simp only [c, kuratowskiCellValue, hne, ↓reduceDIte]
      exact hFosc 0 i f hf hne.choose y hne.choose_spec hy
    | succ n =>
      simp only [c, kuratowskiCellValue, hne, ↓reduceDIte]
      exact hFosc (n + 1) i f hf hne.choose y hne.choose_spec hy
  have hc_dist_succ (n p : ℕ) {f : H → Y} (hf : f ∈ ℱ) :
      dist (c n (Nat.unpair p).1 f) (c (n + 1) p f) ≤ kuratowskiScale n := by
    rcases Classical.em (∃ z : H, z.1 ∈ F (n + 1) p) with hne | hne
    · simp only [c, kuratowskiCellValue, hne, ↓reduceDIte]
      exact hc_dist_self n (Nat.unpair p).1 hf hne.choose hne.choose_spec.1
    · simp only [c, kuratowskiCellValue, hne, ↓reduceDIte, dist_self]
      exact (kuratowskiScale_pos n).le
  have hex_idx (n : ℕ) (x : X) : ∃ i : ℕ, x ∈ F n i :=
    mem_iUnion.mp ((hFcov n).ge (mem_univ x))
  let idx (n : ℕ) (x : X) : ℕ := by
    classical
    exact Nat.find (hex_idx n x)
  let h (n : ℕ) (f : H → Y) (x : X) : Y := c n (idx n x) f
  have hidx_spec (n : ℕ) (x : X) : x ∈ F n (idx n x) := by
    dsimp only [idx]
    exact @Nat.find_spec _ (Classical.decPred _) (hex_idx n x)
  have hidx_eq (n i : ℕ) {x : X} (hx : x ∈ F n i) : idx n x = i := by
    by_contra hne
    exact Set.disjoint_left.mp (hFdisj n hne) (hidx_spec n x) hx
  have hh_eq_c (n i : ℕ) (f : H → Y) {x : X} (hx : x ∈ F n i) : h n f x = c n i f := by
    dsimp only [h]
    rw [hidx_eq n i hx]
  refine ⟨F, h, hFFσ, hFcov, ?_, ?_, ?_, ?_⟩
  · intro n i f x hx x' hx'
    rw [hh_eq_c n i f hx, hh_eq_c n i f hx']
  · intro n f
    refine Descriptive.isBaireOne_iff.mpr fun V hVo ↦ ?_
    have hpre : h n f ⁻¹' V = ⋃ i : ℕ, if c n i f ∈ V then F n i else ∅ := by
      ext x
      simp only [mem_preimage, mem_iUnion]
      constructor
      · intro hxV
        refine ⟨idx n x, ?_⟩
        have hcV : c n (idx n x) f ∈ V := hxV
        simp only [hcV, ↓reduceIte]
        exact hidx_spec n x
      · rintro ⟨i, hxi⟩
        split_ifs at hxi with hcV
        · rw [hh_eq_c n i f hxi]
          exact hcV
        · exact hxi.elim
    rw [hpre]
    exact Descriptive.IsBoldfaceSigma0.iUnion_nat fun i ↦ by
      split_ifs
      exacts [hFFσ n i, Descriptive.IsBoldfaceSigma0.empty]
  · intro n f hf x
    have hx : x.1 ∈ F n (idx n x.1) := hidx_spec n x.1
    rw [hh_eq_c n (idx n x.1) f hx]
    exact hc_dist_self n (idx n x.1) hf x hx
  · intro n f hf x
    let p : ℕ := idx (n + 1) x
    have hxp : x ∈ F (n + 1) p := hidx_spec (n + 1) x
    have hxn : x ∈ F n (Nat.unpair p).1 := hxp.1
    rw [hh_eq_c n (Nat.unpair p).1 f hxn, hh_eq_c (n + 1) p f hxp]
    exact hc_dist_succ n p hf

/-- Every equicontinuous family `ℱ : Set (H → Y)` of maps from a nonempty subset `H` of a
separable pseudometric space `X` into a complete metric space `Y` admits a simultaneous
extension operator `ext : (H → Y) → (X → Y)` such that `ext f` agrees with `f` on `H` for every
`f ∈ ℱ` and the extended family `ext '' ℱ` is equi-Lebesgue on `X` (requiring neither `IsGδ H`
nor `SeparableSpace Y`). -/
theorem exists_extension_isEquiLebesgue_of_equicontinuous {X Y : Type*}
    [PseudoMetricSpace X] [SeparableSpace X] [MetricSpace Y] [CompleteSpace Y]
    {H : Set X} (hHne : H.Nonempty) {ℱ : Set (H → Y)} (hℱ : ℱ.Equicontinuous) :
    ∃ ext : (H → Y) → (X → Y),
      (∀ f ∈ ℱ, ∀ x : H, ext f x.1 = f x) ∧ IsEquiLebesgue (ext '' ℱ) := by
  classical
  obtain ⟨F, h, hFFσ, hFcov, hh_const, -, hh_on_H, hh_step⟩ :=
    exists_coherent_fSigma_tower_of_equicontinuous hHne hℱ
  have hcau {f : H → Y} (hf : f ∈ ℱ) (x : X) : CauchySeq (fun n : ℕ ↦ h n f x) :=
    cauchySeq_of_le_geometric_two (C := 1 / 2) fun n ↦ hh_step n f hf x
  let xBase : H := ⟨hHne.some, hHne.some_mem⟩
  let ext (f : H → Y) (x : X) : Y :=
    if hf : f ∈ ℱ then (cauchySeq_tendsto_of_complete (hcau hf x)).choose else f xBase
  have htend {f : H → Y} (hf : f ∈ ℱ) (x : X) :
      Tendsto (fun n : ℕ ↦ h n f x) atTop (𝓝 (ext f x)) := by
    simp only [ext, hf, ↓reduceDIte]
    exact (cauchySeq_tendsto_of_complete (hcau hf x)).choose_spec
  have htail {f : H → Y} (hf : f ∈ ℱ) (k : ℕ) (x : X) :
      dist (h k f x) (ext f x) ≤ (1 / 2 : ℝ) / 2 ^ k :=
    dist_le_of_le_geometric_two_of_tendsto (C := 1 / 2) (fun n ↦ hh_step n f hf x)
      (htend hf x) k
  refine ⟨ext, fun f hf x ↦ ?_, isEquiLebesgue_iff_forall_dist_le.mpr fun ε hε ↦ ?_⟩
  · have htend_fx : Tendsto (fun n : ℕ ↦ h n f x.1) atTop (𝓝 (f x)) :=
      tendsto_iff_dist_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ hh_on_H n f hf x) tendsto_kuratowskiScale)
    exact tendsto_nhds_unique (htend hf x.1) htend_fx
  · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    have hk_pow : 1 / (2 : ℝ) ^ k ≤ ε := by
      have hnat : k + 1 ≤ 2 ^ k := Nat.succ_le_of_lt Nat.lt_two_pow_self
      have hreal : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast hnat
      have hdiv : 1 / (2 : ℝ) ^ k ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hreal
      exact hdiv.trans hk.le
    choose K hKc hKeq using fun i : ℕ ↦
      Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mp (hFFσ k i)
    refine ⟨fun q ↦ K (Nat.unpair q).1 (Nat.unpair q).2, fun q ↦ hKc _ _,
      eq_univ_of_forall fun x ↦ ?_, fun q g hg x hx y hy ↦ ?_⟩
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp ((hFcov k).ge (mem_univ x))
      obtain ⟨m, hxm⟩ := mem_iUnion.mp ((hKeq i).subset hxi)
      exact mem_iUnion.mpr ⟨Nat.pair i m, by simpa [Nat.unpair_pair] using hxm⟩
    · rcases hg with ⟨f, hf, rfl⟩
      set i : ℕ := (Nat.unpair q).1
      set m : ℕ := (Nat.unpair q).2
      have hxF : x ∈ F k i := (hKeq i).symm.subset (mem_iUnion.mpr ⟨m, hx⟩)
      have hyF : y ∈ F k i := (hKeq i).symm.subset (mem_iUnion.mpr ⟨m, hy⟩)
      have hconst : h k f x = h k f y := hh_const k i f x hxF y hyF
      have hdx : dist (h k f x) (ext f x) ≤ (1 / 2 : ℝ) / 2 ^ k := htail hf k x
      have hdy : dist (h k f y) (ext f y) ≤ (1 / 2 : ℝ) / 2 ^ k := htail hf k y
      have hsum : (1 / 2 : ℝ) / 2 ^ k + (1 / 2 : ℝ) / 2 ^ k = 1 / (2 : ℝ) ^ k := by ring
      have htri :
          dist (ext f x) (ext f y) ≤ dist (h k f x) (ext f x) + dist (h k f y) (ext f y) := by
        rw [hconst]
        exact dist_triangle_left (ext f x) (ext f y) (h k f y)
      linarith

/-- Every equicontinuous family `ℱ : Set (H → Y)` of maps from a nonempty subset `H` of a
separable pseudometric space `X` into a complete metric space `Y` admits a simultaneous
extension operator `ext : (H → Y) → (X → Y)` such that `ext f` agrees with `f` on `H` for every
`f ∈ ℱ` and the extended family `ext '' ℱ` is equi-Baire 1 on `X` (requiring neither `IsGδ H`
nor `SeparableSpace Y`). -/
theorem exists_extension_isEquiBaireOne_of_equicontinuous {X Y : Type*}
    [PseudoMetricSpace X] [SeparableSpace X] [MetricSpace Y] [CompleteSpace Y]
    {H : Set X} (hHne : H.Nonempty) {ℱ : Set (H → Y)} (hℱ : ℱ.Equicontinuous) :
    ∃ ext : (H → Y) → (X → Y),
      (∀ f ∈ ℱ, ∀ x : H, ext f x.1 = f x) ∧ IsEquiBaireOne (ext '' ℱ) := by
  obtain ⟨ext, hext, hleb⟩ := exists_extension_isEquiLebesgue_of_equicontinuous hHne hℱ
  exact ⟨ext, hext, isEquiBaireOne_of_isEquiLebesgue hleb⟩

end KuratowskiExtension

end Papers.arxiv_2304_07824
