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

import Mathlib.Topology.Sequences

/-!
# Pointwise Convergence of Equi-Baire 1 and Equi-Lebesgue Families

This module formalizes Section 4 of Marek Balcerzak, Ľubica Holá, and Dušan Holý,
*Properties of equi-Baire 1 and equi-Lebesgue families of functions* (`arXiv:2304.07824`,
`main.tex`, L253–360).

## Main declarations

- `Papers.arxiv_2304_07824.equicontinuousAt_closure_pi`,
  `Papers.arxiv_2304_07824.continuous_of_tendsto_pi_of_equicontinuous`,
  `Papers.arxiv_2304_07824.continuous_of_tendsto_pi_atTop_of_equicontinuous`: Kelley's
  closure theorem for equicontinuous families (`[Ke, Ch. 7, Thm 14]`) and its net consequence.
- `Papers.arxiv_2304_07824.isEquiLebesgue_closure_pi`: closure of an equi-Lebesgue family in
  the topology of pointwise convergence (`Proposition lu`).
- `Papers.arxiv_2304_07824.isBaireOne_of_tendsto_pi_of_isEquiLebesgue`,
  `Papers.arxiv_2304_07824.isBaireOne_of_tendsto_pi_atTop_of_isEquiLebesgue`: pointwise limits
  of equi-Lebesgue nets are Baire 1 (`Corollary lh1`).
- `Papers.arxiv_2304_07824.isBaireOne_of_tendsto_pi_of_isEquiBaireOne`,
  `Papers.arxiv_2304_07824.isBaireOne_of_tendsto_pi_atTop_of_isEquiBaireOne`: pointwise limits
  of equi-Baire 1 nets on separable domains are Baire 1 (`Corollary lhh`).
- `Papers.arxiv_2304_07824.ratIndicatorSeq_tendsto_zero_not_isEquiBaireOne`: the rational
  singleton indicator sequence example (`Example 4.1` in `[BKS]`).
- `Papers.arxiv_2304_07824.isEquiLebesgue_indicator_iff`: characterization of when a pairwise
  disjoint family of indicator functions is equi-Lebesgue (`Proposition HL7`).
- `Papers.arxiv_2304_07824.exists_subseq_tendsto_pi_isBaireOne_of_isEquiLebesgue`,
  `Papers.arxiv_2304_07824.exists_subseq_tendsto_pi_isBaireOne_of_isEquiBaireOne`: Helly-type
  pointwise convergent subsequence extraction for equi-Lebesgue and equi-Baire 1 sequences with
  pointwise relatively compact images (`Proposition h15` and its corollary).
- `Papers.arxiv_2304_07824.isEquiLebesgue_of_continuous_tendsto_pi`: every pointwise
  convergent sequence of continuous functions into a separable metric space is equi-Lebesgue
  (`main.tex:357-359`).

## Source correspondence

- `main.tex` (Section 4, L271–360):
  - `main.tex:271-275`: `equicontinuousAt_closure_pi`,
    `continuous_of_tendsto_pi_of_equicontinuous`,
    `continuous_of_tendsto_pi_atTop_of_equicontinuous`.
  - `Proposition \ref{lu}` (`main.tex:279-282`): `isEquiLebesgue_closure_pi`.
  - `Corollary \ref{lh1}` (`main.tex:286-288`): `isBaireOne_of_tendsto_pi_of_isEquiLebesgue`,
    `isBaireOne_of_tendsto_pi_atTop_of_isEquiLebesgue`.
  - `Corollary \ref{lhh}` (`main.tex:294-296`): `isBaireOne_of_tendsto_pi_of_isEquiBaireOne`,
    `isBaireOne_of_tendsto_pi_atTop_of_isEquiBaireOne`.
  - `Example 4.1` (`main.tex:302-304`): `ratIndicatorSeq_tendsto_zero_not_isEquiBaireOne`.
  - `Proposition \ref{HL7}` (`main.tex:308-309`): `isEquiLebesgue_indicator_iff`.
  - `Proposition \ref{h15}` (`main.tex:325-329`):
    `exists_subseq_tendsto_pi_isBaireOne_of_isEquiLebesgue`.
  - `Corollary` (`main.tex:346-348`): `exists_subseq_tendsto_pi_isBaireOne_of_isEquiBaireOne`.
  - `Proposition` (`main.tex:357-359`): `isEquiLebesgue_of_continuous_tendsto_pi`.

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set TopologicalSpace Topology
open PaperLib
open scoped ENNReal

namespace Papers.arxiv_2304_07824

section KelleyAndPointwiseLimits

/-- **Kelley's closure theorem for equicontinuous families**: if `ℱ : Set (X → Y)` is
equicontinuous at `x : X`, then its closure in the topology of pointwise convergence
(`Pi.topologicalSpace`) is also equicontinuous at `x`. -/
theorem equicontinuousAt_closure_pi {X Y : Type*} [TopologicalSpace X] [UniformSpace Y]
    {ℱ : Set (X → Y)} {x : X} (hℱ : ℱ.EquicontinuousAt x) :
    (closure ℱ).EquicontinuousAt x :=
  hℱ.closure

/-- If an equicontinuous net `f : ι → X → Y` converges pointwise along a nontrivial filter `l` to
`g : X → Y`, then `g` is continuous. -/
theorem continuous_of_tendsto_pi_of_equicontinuous {ι X Y : Type*} [TopologicalSpace X]
    [UniformSpace Y] {l : Filter ι} [l.NeBot] {f : ι → X → Y} {g : X → Y}
    (heq : Equicontinuous f) (htend : ∀ x : X, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) :
    Continuous g := by
  have hg_tend : Tendsto f l (𝓝 g) := tendsto_pi_nhds.mpr htend
  have hg_cl : g ∈ closure (Set.range f) :=
    mem_closure_of_tendsto hg_tend (Eventually.of_forall Set.mem_range_self)
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  exact (equicontinuousAt_closure_pi (equicontinuous_iff_range.mp heq x)).continuousAt ⟨g, hg_cl⟩

/-- Directed-net specialization of `continuous_of_tendsto_pi_of_equicontinuous` along `atTop`. -/
theorem continuous_of_tendsto_pi_atTop_of_equicontinuous {ι X Y : Type*} [Nonempty ι]
    [Preorder ι] [IsDirectedOrder ι] [TopologicalSpace X] [UniformSpace Y]
    {f : ι → X → Y} {g : X → Y} (heq : Equicontinuous f)
    (htend : ∀ x : X, Tendsto (fun i ↦ f i x) atTop (𝓝 (g x))) : Continuous g :=
  continuous_of_tendsto_pi_of_equicontinuous heq htend

/-- The closure of an equi-Lebesgue family `ℱ : Set (X → Y)` in the topology of pointwise
convergence is equi-Lebesgue. -/
theorem isEquiLebesgue_closure_pi {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {ℱ : Set (X → Y)} (hℱ : IsEquiLebesgue ℱ) : IsEquiLebesgue (closure ℱ) := by
  refine isEquiLebesgue_iff_forall_dist_le.mpr fun ε hε ↦ ?_
  obtain ⟨C, hCc, hcov, hdist⟩ := isEquiLebesgue_iff_forall_dist_le.mp hℱ ε hε
  refine ⟨C, hCc, hcov, fun i g hg x hx y hy ↦ ?_⟩
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hnhds : (eval x ⁻¹' Metric.ball (g x) (δ / 2)) ∩
      (eval y ⁻¹' Metric.ball (g y) (δ / 2)) ∈ 𝓝 g :=
    inter_mem ((continuous_apply x).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _
      (half_pos hδ)))
      ((continuous_apply y).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _
        (half_pos hδ)))
  obtain ⟨f, ⟨hfx, hfy⟩, hfℱ⟩ := mem_closure_iff_nhds.mp hg _ hnhds
  rw [mem_preimage, Metric.mem_ball, dist_comm] at hfx
  rw [mem_preimage, Metric.mem_ball] at hfy
  have htri1 : dist (g x) (g y) ≤ dist (g x) (f x) + dist (f x) (g y) :=
    dist_triangle (g x) (f x) (g y)
  have htri2 : dist (f x) (g y) ≤ dist (f x) (f y) + dist (f y) (g y) :=
    dist_triangle (f x) (f y) (g y)
  have hfg : dist (f x) (f y) ≤ ε := hdist i f hfℱ x hx y hy
  linarith

/-- If an equi-Lebesgue net `f : ι → X → Y` converges pointwise along a nontrivial filter `l` to
`g : X → Y`, then `g` is `Descriptive.IsBaireOne`. -/
theorem isBaireOne_of_tendsto_pi_of_isEquiLebesgue {ι X Y : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] {l : Filter ι} [l.NeBot] {f : ι → X → Y} {g : X → Y}
    (hℱ : IsEquiLebesgue (Set.range f))
    (htend : ∀ x : X, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) : Descriptive.IsBaireOne g := by
  have hg_tend : Tendsto f l (𝓝 g) := tendsto_pi_nhds.mpr htend
  have hg_cl : g ∈ closure (Set.range f) :=
    mem_closure_of_tendsto hg_tend (Eventually.of_forall Set.mem_range_self)
  exact isBaireOne_of_mem_of_isEquiLebesgue (isEquiLebesgue_closure_pi hℱ) hg_cl

/-- Directed-net specialization of `isBaireOne_of_tendsto_pi_of_isEquiLebesgue` along `atTop`. -/
theorem isBaireOne_of_tendsto_pi_atTop_of_isEquiLebesgue {ι X Y : Type*} [Nonempty ι]
    [Preorder ι] [IsDirectedOrder ι] [TopologicalSpace X] [PseudoMetricSpace Y]
    {f : ι → X → Y} {g : X → Y} (hℱ : IsEquiLebesgue (Set.range f))
    (htend : ∀ x : X, Tendsto (fun i ↦ f i x) atTop (𝓝 (g x))) : Descriptive.IsBaireOne g :=
  isBaireOne_of_tendsto_pi_of_isEquiLebesgue hℱ htend

/-- If `X` is a separable pseudometric space and an equi-Baire 1 net `f : ι → X → Y` converges
pointwise along a nontrivial filter `l` to `g : X → Y`, then `g` is `Descriptive.IsBaireOne`. -/
theorem isBaireOne_of_tendsto_pi_of_isEquiBaireOne {ι X Y : Type*} [PseudoMetricSpace X]
    [SeparableSpace X] [PseudoMetricSpace Y] {l : Filter ι} [l.NeBot] {f : ι → X → Y}
    {g : X → Y} (hℱ : IsEquiBaireOne (Set.range f))
    (htend : ∀ x : X, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) : Descriptive.IsBaireOne g :=
  isBaireOne_of_tendsto_pi_of_isEquiLebesgue (isEquiLebesgue_of_isEquiBaireOne_of_separable hℱ)
    htend

/-- Directed-net specialization of `isBaireOne_of_tendsto_pi_of_isEquiBaireOne` along `atTop`. -/
theorem isBaireOne_of_tendsto_pi_atTop_of_isEquiBaireOne {ι X Y : Type*} [Nonempty ι]
    [Preorder ι] [IsDirectedOrder ι] [PseudoMetricSpace X] [SeparableSpace X]
    [PseudoMetricSpace Y] {f : ι → X → Y} {g : X → Y} (hℱ : IsEquiBaireOne (Set.range f))
    (htend : ∀ x : X, Tendsto (fun i ↦ f i x) atTop (𝓝 (g x))) : Descriptive.IsBaireOne g :=
  isBaireOne_of_tendsto_pi_of_isEquiBaireOne hℱ htend

end KelleyAndPointwiseLimits

section PairwiseDisjointIndicatorsAndExample

/-- For a family `𝒜 : Set (Set X)` of pairwise disjoint subsets of a topological space `X`, the
indicator family `{A.indicator (1 : X → ℝ) | A ∈ 𝒜}` is equi-Lebesgue if and only if `𝒜` is
countable, every `A ∈ 𝒜` belongs to $\boldsymbol{\Sigma}^0_2(X)$, and `⋃₀ 𝒜` is a $G_\delta$ set.
-/
theorem isEquiLebesgue_indicator_iff {X : Type*} [TopologicalSpace X] {𝒜 : Set (Set X)}
    (h𝒜 : 𝒜.PairwiseDisjoint id) :
    IsEquiLebesgue ((fun A ↦ A.indicator (1 : X → ℝ)) '' 𝒜) ↔
      𝒜.Countable ∧ (∀ A ∈ 𝒜, Descriptive.IsBoldfaceSigma0 2 A) ∧ IsGδ (⋃₀ 𝒜) := by
  classical
  refine ⟨fun hEL ↦ ?_, fun ⟨h𝒜c, h𝒜Fσ, hUGδ⟩ ↦ ?_⟩
  · have hAFσ : ∀ A ∈ 𝒜, Descriptive.IsBoldfaceSigma0 2 A := by
      intro A hA
      have hb1 : Descriptive.IsBaireOne (A.indicator (1 : X → ℝ)) :=
        isBaireOne_of_mem_of_isEquiLebesgue hEL ⟨A, hA, rfl⟩
      have hpre : (A.indicator (1 : X → ℝ)) ⁻¹' Set.Ioi (1 / 2 : ℝ) = A := by
        ext x
        by_cases hx : x ∈ A <;> simp [hx]
        norm_num
      rw [← hpre]
      exact Descriptive.isBaireOne_iff.mp hb1 _ isOpen_Ioi
    obtain ⟨C, hCc, hcov, hdist⟩ :=
      isEquiLebesgue_iff_forall_dist_le.mp hEL (1 / 2) (by positivity)
    have hdich (i : ℕ) {A : Set X} (hA : A ∈ 𝒜) : C i ⊆ A ∨ Disjoint (C i) A := by
      by_cases hdis : Disjoint (C i) A
      · exact Or.inr hdis
      · left
        obtain ⟨x₀, hx₀C, hx₀A⟩ := Set.not_disjoint_iff.mp hdis
        intro x hxC
        by_contra hxA
        have hle := hdist i (A.indicator 1) ⟨A, hA, rfl⟩ x₀ hx₀C x hxC
        simp [hx₀A, hxA] at hle
        norm_num at hle
    have h𝒜c : 𝒜.Countable := by
      let 𝒜₀ : Set (Set X) := {A ∈ 𝒜 | A = ∅}
      let 𝒜₁ : Set (Set X) := {A ∈ 𝒜 | A.Nonempty}
      have h𝒜₀c : 𝒜₀.Countable := Set.Subsingleton.countable fun A hA B hB ↦ hA.2.trans hB.2.symm
      have hex_idx (A : 𝒜₁) : ∃ i : ℕ, (C i ∩ A.1).Nonempty := by
        obtain ⟨x, hxA⟩ := A.2.2
        obtain ⟨i, hxC⟩ := mem_iUnion.mp (hcov.ge (mem_univ x))
        exact ⟨i, x, hxC, hxA⟩
      let idx : 𝒜₁ → ℕ := fun A ↦ (hex_idx A).choose
      have hinj : Injective idx := fun A B heq ↦ by
        obtain ⟨x₁, hx₁C, hx₁A⟩ := (hex_idx A).choose_spec
        obtain ⟨x₂, hx₂C, hx₂B⟩ := (hex_idx B).choose_spec
        have hidxB : (hex_idx B).choose = idx A := heq.symm
        rw [hidxB] at hx₂C
        have hsubA : C (idx A) ⊆ A.1 :=
          (hdich (idx A) A.2.1).resolve_right (Set.not_disjoint_iff.mpr ⟨x₁, hx₁C, hx₁A⟩)
        have hsubB : C (idx A) ⊆ B.1 :=
          (hdich (idx A) B.2.1).resolve_right (Set.not_disjoint_iff.mpr ⟨x₂, hx₂C, hx₂B⟩)
        exact Subtype.ext (h𝒜.eq A.2.1 B.2.1
          (Set.not_disjoint_iff.mpr ⟨x₁, hsubA hx₁C, hsubB hx₁C⟩))
      have : Countable 𝒜₁ := hinj.countable
      have h𝒜₁c : 𝒜₁.Countable := Set.countable_coe_iff.mp inferInstance
      have h𝒜eq : 𝒜 = 𝒜₀ ∪ 𝒜₁ := by
        ext A
        simp only [𝒜₀, 𝒜₁, mem_union, mem_sep_iff]
        rcases A.eq_empty_or_nonempty with hemp | hne <;> tauto
      exact h𝒜eq ▸ h𝒜₀c.union h𝒜₁c
    have hUGδ : IsGδ (⋃₀ 𝒜) := by
      let J : Set ℕ := {i : ℕ | ∀ A ∈ 𝒜, Disjoint (C i) A}
      have hcomp_eq : (⋃₀ 𝒜)ᶜ = ⋃ i : J, C i.1 := by
        ext x
        simp only [mem_compl_iff, mem_sUnion, not_exists, not_and, mem_iUnion]
        refine ⟨fun hx ↦ ?_, fun ⟨i, hxC⟩ A hA hxA ↦ Set.disjoint_left.mp (i.2 A hA) hxC hxA⟩
        obtain ⟨i, hxC⟩ := mem_iUnion.mp (hcov.ge (mem_univ x))
        refine ⟨⟨i, fun A hA ↦ (hdich i hA).resolve_left fun hsub ↦ hx A hA (hsub hxC)⟩, hxC⟩
      have hFσ_comp : Descriptive.IsBoldfaceSigma0 2 (⋃₀ 𝒜)ᶜ := by
        rw [hcomp_eq]
        exact Descriptive.IsBoldfaceSigma0.iUnion fun i ↦
          (Descriptive.isBoldfacePi0_one_iff.mpr (hCc i.1)).isBoldfaceSigma0_succ
      rw [← Descriptive.isBoldfacePi0_two_iff_isGδ, ← Descriptive.isBoldfaceSigma0_compl_iff]
      exact hFσ_comp
    exact ⟨h𝒜c, hAFσ, hUGδ⟩
  · refine isEquiLebesgue_iff_forall_dist_le.mpr fun ε hε ↦ ?_
    have hFσ_comp : Descriptive.IsBoldfaceSigma0 2 (⋃₀ 𝒜)ᶜ := by
      rw [Descriptive.isBoldfaceSigma0_compl_iff, Descriptive.isBoldfacePi0_two_iff_isGδ]
      exact hUGδ
    obtain ⟨F₀, hF₀c, hF₀eq⟩ :=
      Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mp hFσ_comp
    choose FA hFAc hFAeq using fun A : 𝒜 ↦
      Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mp (h𝒜Fσ A.1 A.2)
    have : Countable 𝒜 := h𝒜c.to_subtype
    let E : Option 𝒜 × ℕ → Set X := fun p ↦
      match p.1 with
      | none => F₀ p.2
      | some A => FA A p.2
    obtain ⟨g, hg⟩ := exists_surjective_nat (Option 𝒜 × ℕ)
    refine ⟨fun i ↦ E (g i), fun i ↦ ?_, eq_univ_of_forall fun x ↦ ?_, fun i f hf x hx y hy ↦ ?_⟩
    · dsimp only
      rcases g i with ⟨_ | A, k⟩
      exacts [hF₀c k, hFAc A k]
    · by_cases hxU : x ∈ ⋃₀ 𝒜
      · obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hxU
        obtain ⟨k, hxk⟩ := mem_iUnion.mp ((hFAeq ⟨A, hA⟩).subset hxA)
        obtain ⟨i, hi⟩ := hg (some ⟨A, hA⟩, k)
        exact mem_iUnion.mpr ⟨i, by simpa [E, hi] using hxk⟩
      · obtain ⟨k, hxk⟩ := mem_iUnion.mp (hF₀eq.subset hxU)
        obtain ⟨i, hi⟩ := hg (none, k)
        exact mem_iUnion.mpr ⟨i, by simpa [E, hi] using hxk⟩
    · obtain ⟨B, hB, rfl⟩ := hf
      have hconst : B.indicator (1 : X → ℝ) x = B.indicator (1 : X → ℝ) y := by
        dsimp only at hx hy
        rcases hgi : g i with ⟨_ | A, k⟩
        · rw [hgi] at hx hy
          have hx_not : x ∉ B := fun hxB ↦ (hF₀eq.symm.subset (mem_iUnion.mpr ⟨k, hx⟩))
            (mem_sUnion.mpr ⟨B, hB, hxB⟩)
          have hy_not : y ∉ B := fun hyB ↦ (hF₀eq.symm.subset (mem_iUnion.mpr ⟨k, hy⟩))
            (mem_sUnion.mpr ⟨B, hB, hyB⟩)
          simp [hx_not, hy_not]
        · rw [hgi] at hx hy
          have hxA : x ∈ A.1 := (hFAeq A).symm.subset (mem_iUnion.mpr ⟨k, hx⟩)
          have hyA : y ∈ A.1 := (hFAeq A).symm.subset (mem_iUnion.mpr ⟨k, hy⟩)
          by_cases hBA : B = A.1
          · subst hBA; simp [hxA, hyA]
          · have hdis : Disjoint B A.1 := h𝒜 hB A.2 hBA
            simp [Set.disjoint_right.mp hdis hxA, Set.disjoint_right.mp hdis hyA]
      dsimp only
      rw [hconst, dist_self]
      exact hε.le

/-- The set of rationals in `ℝ` is not a $G_\delta$ set. -/
private lemma not_isGδ_rat_range : ¬ IsGδ (Set.range ((↑) : ℚ → ℝ)) := by
  intro hGδ
  let Q : Set ℝ := Set.range ((↑) : ℚ → ℝ)
  have hQeq : Q = ⋃ r : ℚ, ({(r : ℝ)} : Set ℝ) := by
    ext x
    simp [Q, eq_comm]
  have hQFσ : Descriptive.IsBoldfaceSigma0 2 Q := by
    rw [hQeq]
    exact Descriptive.IsBoldfaceSigma0.iUnion fun r ↦
      (Descriptive.isBoldfacePi0_one_iff.mpr isClosed_singleton).isBoldfaceSigma0_succ
  have hQcompFσ : Descriptive.IsBoldfaceSigma0 2 Qᶜ := by
    rw [Descriptive.isBoldfaceSigma0_compl_iff, Descriptive.isBoldfacePi0_two_iff_isGδ]
    exact hGδ
  refine Descriptive.not_isBaireOne_indicator_rat_range fun V hVo ↦ ?_
  by_cases h1 : (1 : ℝ) ∈ V <;> by_cases h0 : (0 : ℝ) ∈ V
  · have hpre : (Q.indicator (1 : ℝ → ℝ)) ⁻¹' V = Set.univ := by
      ext x; by_cases hx : x ∈ Q <;> simp [hx, h1, h0]
    rw [hpre]; exact Descriptive.IsBoldfaceSigma0.univ
  · have hpre : (Q.indicator (1 : ℝ → ℝ)) ⁻¹' V = Q := by
      ext x; by_cases hx : x ∈ Q <;> simp [hx, h1, h0]
    rw [hpre]; exact hQFσ
  · have hpre : (Q.indicator (1 : ℝ → ℝ)) ⁻¹' V = Qᶜ := by
      ext x; by_cases hx : x ∈ Q <;> simp [hx, h1, h0]
    rw [hpre]; exact hQcompFσ
  · have hpre : (Q.indicator (1 : ℝ → ℝ)) ⁻¹' V = ∅ := by
      ext x; by_cases hx : x ∈ Q <;> simp [hx, h1, h0]
    rw [hpre]; exact Descriptive.IsBoldfaceSigma0.empty

/-- For any enumeration `q : ℕ ≃ ℚ`, the sequence `f n := Set.indicator {(q n : ℝ)} (1 : ℝ → ℝ)`
converges pointwise to `0` on `ℝ`, yet `Set.range f` is neither equi-Baire 1 nor equi-Lebesgue. -/
theorem ratIndicatorSeq_tendsto_zero_not_isEquiBaireOne (q : ℕ ≃ ℚ) :
    let f : ℕ → ℝ → ℝ := fun n ↦ Set.indicator {(q n : ℝ)} (1 : ℝ → ℝ)
    (∀ x : ℝ, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) ∧
      ¬ IsEquiBaireOne (Set.range f) ∧ ¬ IsEquiLebesgue (Set.range f) := by
  intro f
  have htend : ∀ x : ℝ, Tendsto (fun n ↦ f n x) atTop (𝓝 0) := by
    intro x
    by_cases hrat : ∃ r : ℚ, (r : ℝ) = x
    · obtain ⟨r, rfl⟩ := hrat
      refine tendsto_atTop_of_eventually_const (i₀ := q.symm r + 1) fun n hn ↦ ?_
      have hne : q n ≠ r := fun h ↦ by
        have hidx : n = q.symm r := by rw [← h, Equiv.symm_apply_apply]
        omega
      simp [f, Rat.cast_injective.ne hne]
    · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ ↦ ?_
      have hne : (q n : ℝ) ≠ x := fun h ↦ hrat ⟨q n, h⟩
      simp [f, hne.symm]
  have hnotEL : ¬ IsEquiLebesgue (Set.range f) := by
    intro hEL
    let 𝒜 : Set (Set ℝ) := Set.range (fun n : ℕ ↦ ({(q n : ℝ)} : Set ℝ))
    have h𝒜disj : 𝒜.PairwiseDisjoint id := by
      rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩ hne
      change Disjoint {(q n : ℝ)} {(q m : ℝ)}
      rw [Set.disjoint_singleton]
      exact fun h ↦ hne (congrArg (fun z : ℝ ↦ ({z} : Set ℝ)) h)
    have himg : (fun A ↦ A.indicator (1 : ℝ → ℝ)) '' 𝒜 = Set.range f := by
      ext g
      simp only [𝒜, f, mem_image, mem_range, exists_exists_eq_and]
    have hsU : ⋃₀ 𝒜 = Set.range ((↑) : ℚ → ℝ) := by
      ext x
      simp only [𝒜, mem_sUnion, mem_range, exists_exists_eq_and, mem_singleton_iff]
      refine ⟨fun ⟨n, hn⟩ ↦ ⟨q n, hn.symm⟩, fun ⟨r, hr⟩ ↦ ⟨q.symm r, ?_⟩⟩
      simp [hr]
    have hGδ : IsGδ (⋃₀ 𝒜) :=
      ((isEquiLebesgue_indicator_iff h𝒜disj).mp (himg ▸ hEL)).2.2
    rw [hsU] at hGδ
    exact not_isGδ_rat_range hGδ
  have hnotEB1 : ¬ IsEquiBaireOne (Set.range f) :=
    fun hEB1 ↦ hnotEL (isEquiLebesgue_of_isEquiBaireOne_of_separable hEB1)
  exact ⟨htend, hnotEB1, hnotEL⟩

end PairwiseDisjointIndicatorsAndExample

section SubsequenceExtractionAndContinuousLimits

/-- If `f : ℕ → X → Y` forms an equi-Lebesgue sequence and `closure (Set.range (fun n ↦ f n x))`
is compact for every `x : X`, then there exists a strictly increasing subsequence `φ : ℕ → ℕ` and
a Baire 1 function `g : X → Y` (`Descriptive.IsBaireOne g`) such that `f (φ k) x → g x` as
`k → ∞` for every `x : X`. -/
theorem exists_subseq_tendsto_pi_isBaireOne_of_isEquiLebesgue {X Y : Type*}
    [TopologicalSpace X] [PseudoMetricSpace Y] {f : ℕ → X → Y}
    (hℱ : IsEquiLebesgue (Set.range f))
    (hcomp : ∀ x : X, IsCompact (closure (Set.range (fun n ↦ f n x)))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : X → Y, Descriptive.IsBaireOne g ∧
      ∀ x : X, Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (g x)) := by
  classical
  let K : X → Set Y := fun x ↦ closure (Set.range (fun n ↦ f n x))
  let P : Set (X → Y) := Set.pi Set.univ K
  have hPcomp : IsCompact P := isCompact_univ_pi hcomp
  have hfP : ∀ n : ℕ, f n ∈ P := fun n x _ ↦ subset_closure (mem_range_self n)
  obtain ⟨g, -, hgcl⟩ :=
    hPcomp.exists_clusterPt (f := Filter.map f atTop)
      (Filter.le_principal_iff.mpr (Filter.eventually_map.mpr (Eventually.of_forall hfP)))
  have hg_cl_range : g ∈ closure (Set.range f) :=
    mem_closure_iff_clusterPt.mpr (hgcl.mono (Filter.le_principal_iff.mpr
      (Filter.eventually_map.mpr (Eventually.of_forall Set.mem_range_self))))
  have hcl_EL : IsEquiLebesgue (closure (Set.range f)) := isEquiLebesgue_closure_pi hℱ
  have hg_b1 : Descriptive.IsBaireOne g := isBaireOne_of_mem_of_isEquiLebesgue hcl_EL hg_cl_range
  have hunion_EL : IsEquiLebesgue (Set.range f ∪ {g}) :=
    hcl_EL.mono (union_subset subset_closure (singleton_subset_iff.mpr hg_cl_range))
  choose C _ hcov hdist using fun k : ℕ ↦
    isEquiLebesgue_iff_forall_dist_le.mp hunion_EL (1 / ((k : ℝ) + 1)) (by positivity)
  let S : ℕ → ℕ → Set X := fun k i ↦ if h : (C k i).Nonempty then {h.choose} else ∅
  let H : Set X := ⋃ (k : ℕ) (i : ℕ), S k i
  have hHc : H.Countable := by
    refine countable_iUnion fun k ↦ countable_iUnion fun i ↦ ?_
    dsimp only [S]
    split_ifs
    exacts [countable_singleton _, countable_empty]
  have hH_hit (k i : ℕ) (hne : (C k i).Nonempty) : ∃ z : H, z.1 ∈ C k i := by
    refine ⟨⟨hne.choose, mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨i, ?_⟩⟩⟩, hne.choose_spec⟩
    simp [S, hne]
  have : Countable H := hHc.to_subtype
  let fH : ℕ → H → Y := fun n z ↦ f n z.1
  let gH : H → Y := fun z ↦ g z.1
  have hres_cont : Continuous (fun (h : X → Y) (z : H) ↦ h z.1) :=
    continuous_pi fun z ↦ continuous_apply z.1
  have hgH_cl : MapClusterPt gH atTop fH := hgcl.map hres_cont.continuousAt (tendsto_map' le_rfl)
  obtain ⟨φ, hφ_mono, hφ_tend⟩ := hgH_cl.tendsto_subseq
  refine ⟨φ, hφ_mono, g, hg_b1, fun x ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 3)
  obtain ⟨i, hxi⟩ := mem_iUnion.mp ((hcov k).ge (mem_univ x))
  obtain ⟨z, hzi⟩ := hH_hit k i ⟨x, hxi⟩
  have htz : Tendsto (fun m ↦ f (φ m) z.1) atTop (𝓝 (g z.1)) :=
    (tendsto_pi_nhds.mp hφ_tend) z
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htz (ε / 3) (by positivity)
  refine ⟨N, fun m hm ↦ ?_⟩
  have h1 : dist (f (φ m) x) (f (φ m) z.1) ≤ 1 / ((k : ℝ) + 1) :=
    hdist k i (f (φ m)) (Or.inl (mem_range_self _)) x hxi z.1 hzi
  have h2 : dist (f (φ m) z.1) (g z.1) < ε / 3 := hN m hm
  have h3 : dist (g z.1) (g x) ≤ 1 / ((k : ℝ) + 1) :=
    hdist k i g (Or.inr rfl) z.1 hzi x hxi
  linarith [dist_triangle (f (φ m) x) (f (φ m) z.1) (g x),
    dist_triangle (f (φ m) z.1) (g z.1) (g x)]

/-- If `X` is a separable pseudometric space, `f : ℕ → X → Y` forms an equi-Baire 1 sequence, and
`closure (Set.range (fun n ↦ f n x))` is compact for every `x : X`, then there exists a strictly
increasing subsequence `φ : ℕ → ℕ` and a Baire 1 function `g : X → Y` such that `f (φ k) x → g x`
as `k → ∞` for every `x : X`. -/
theorem exists_subseq_tendsto_pi_isBaireOne_of_isEquiBaireOne {X Y : Type*}
    [PseudoMetricSpace X] [SeparableSpace X] [PseudoMetricSpace Y] {f : ℕ → X → Y}
    (hℱ : IsEquiBaireOne (Set.range f))
    (hcomp : ∀ x : X, IsCompact (closure (Set.range (fun n ↦ f n x)))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : X → Y, Descriptive.IsBaireOne g ∧
      ∀ x : X, Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (g x)) :=
  exists_subseq_tendsto_pi_isBaireOne_of_isEquiLebesgue
    (isEquiLebesgue_of_isEquiBaireOne_of_separable hℱ) hcomp

/-- If `X` is a topological space, `Y` is a separable pseudometric space, and `f : ℕ → X → Y` is
a pointwise convergent sequence of continuous functions, then `Set.range f` is equi-Lebesgue. -/
theorem isEquiLebesgue_of_continuous_tendsto_pi {X Y : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] [SeparableSpace Y] {f : ℕ → X → Y}
    (hcont : ∀ n : ℕ, Continuous (f n))
    (hconv : ∀ x : X, ∃ y : Y, Tendsto (fun n ↦ f n x) atTop (𝓝 y)) :
    IsEquiLebesgue (Set.range f) := by
  refine isEquiLebesgue_iff_forall_dist_le.mpr fun ε hε ↦ ?_
  rcases isEmpty_or_nonempty Y with hY | hY
  · refine ⟨fun _ ↦ ∅, fun _ ↦ isClosed_empty, eq_univ_of_forall fun x ↦ (hY.false (f 0 x)).elim,
      fun _ _ _ x hx ↦ hx.elim⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq Y
  let Idx := Σ m : ℕ, Σ N : ℕ, (Fin N → ℕ)
  let C : Idx → Set X := fun ⟨m, N, σ⟩ ↦
    (⋂ n ≥ N, f n ⁻¹' Metric.closedBall (d m) (ε / 2)) ∩
      (⋂ j : Fin N, f j.1 ⁻¹' Metric.closedBall (d (σ j)) (ε / 2))
  obtain ⟨e, he⟩ := exists_surjective_nat Idx
  refine ⟨fun i ↦ C (e i), fun i ↦ ?_, eq_univ_of_forall fun x ↦ ?_, fun i g hg x hx y hy ↦ ?_⟩
  · rcases e i with ⟨m, N, σ⟩
    refine (isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦ ?_).inter
      (isClosed_iInter fun j ↦ ?_)
    · exact Metric.isClosed_closedBall.preimage (hcont n)
    · exact Metric.isClosed_closedBall.preimage (hcont j.1)
  · obtain ⟨y, hty⟩ := hconv x
    obtain ⟨m, hm⟩ := hd.exists_dist_lt y (by positivity : 0 < ε / 4)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hty (ε / 4) (by positivity)
    choose σ hσ using fun j : Fin N ↦ hd.exists_dist_lt (f j.1 x) (half_pos hε)
    obtain ⟨i, hi⟩ := he ⟨m, N, σ⟩
    refine mem_iUnion.mpr ⟨i, ?_⟩
    rw [hi]
    refine ⟨mem_iInter.mpr fun n ↦ mem_iInter.mpr fun hn ↦ ?_, mem_iInter.mpr fun j ↦ ?_⟩
    · rw [mem_preimage, Metric.mem_closedBall]
      linarith [dist_triangle (f n x) y (d m), hN n hn]
    · rw [mem_preimage, Metric.mem_closedBall]
      exact (hσ j).le
  · obtain ⟨n, rfl⟩ := hg
    rcases hei : e i with ⟨m, N, σ⟩
    dsimp only at hx hy
    rw [hei] at hx hy
    dsimp only [C] at hx hy
    by_cases hn : N ≤ n
    · have hxn : dist (f n x) (d m) ≤ ε / 2 :=
        Metric.mem_closedBall.mp (mem_iInter.mp (mem_iInter.mp hx.1 n) hn)
      have hyn : dist (f n y) (d m) ≤ ε / 2 :=
        Metric.mem_closedBall.mp (mem_iInter.mp (mem_iInter.mp hy.1 n) hn)
      linarith [dist_triangle_right (f n x) (f n y) (d m)]
    · push Not at hn
      let j : Fin N := ⟨n, hn⟩
      have hxj : dist (f n x) (d (σ j)) ≤ ε / 2 :=
        Metric.mem_closedBall.mp (mem_iInter.mp hx.2 j)
      have hyj : dist (f n y) (d (σ j)) ≤ ε / 2 :=
        Metric.mem_closedBall.mp (mem_iInter.mp hy.2 j)
      linarith [dist_triangle_right (f n x) (f n y) (d (σ j))]

end SubsequenceExtractionAndContinuousLimits

end Papers.arxiv_2304_07824
