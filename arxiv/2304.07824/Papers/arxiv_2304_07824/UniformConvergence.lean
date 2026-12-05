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
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

import PaperLib.Topology.Baire.BaireClassOne

/-!
# Uniform Convergence, Finite Covers, and Equi-Lebesgue Sequences

This module formalizes Section 5 of Marek Balcerzak, Ľubica Holá, and Dušan Holý,
*Properties of equi-Baire 1 and equi-Lebesgue families of functions* (`arXiv:2304.07824`,
`main.tex`, L390–502).

## Main declarations

- `Papers.arxiv_2304_07824.exists_finite_fSigma_cover_of_tendstoUniformly`: a uniformly convergent
  sequence of bounded real-valued Baire 1 functions admits, for every `ε > 0`, a finite cover by
  $F_\sigma$ sets on each of which every `f n` has diameter at most `ε` (`Proposition`,
  `main.tex:390-392`).
- `Papers.arxiv_2304_07824.exists_finite_open_or_fSigma_nowhereDense_cover_of_tendstoUniformly`:
  on a Baire metric space, the cover members can be chosen to be either open or $F_\sigma$ nowhere
  dense (`Theorem \ref{HH}`, `main.tex:406-408`).
- `Papers.arxiv_2304_07824.exists_subseq_tendstoUniformly_of_finite_cover_isCompact`,
  `Papers.arxiv_2304_07824.exists_subseq_tendsto_uniformFun_of_finite_cover_isCompact`,
  `Papers.arxiv_2304_07824.exists_subseq_tendstoUniformly_of_finite_cover_pointwise_bounded`:
  subsequence extraction under finite small-oscillation covers for pointwise relatively compact
  and pointwise bounded sequences (`Theorem \ref{lh}` and `Remark`, `main.tex:441-461`).
- `exists_subseq_tendstoUniformly_iff_finite_open_or_fSigma_nowhereDense_cover`:
  characterization of the existence of a uniformly convergent subsequence for uniformly bounded
  sequences of real-valued Baire 1 functions on a Baire metric space, answering Question 4.3 of
  Balcerzak, Karlova, and Szuca.
- `Papers.arxiv_2304_07824.isEquiLebesgue_and_isEquiBaireOne_of_tendstoUniformlyOn_isBounded`,
  `Papers.arxiv_2304_07824.isEquiLebesgue_and_isEquiBaireOne_of_tendsto_uniformOnFun_isBounded`:
  a sequence of Baire 1 functions into a separable metric space converging uniformly on bounded
  sets forms an equi-Lebesgue and equi-Baire 1 family.

## Source correspondence

- `main.tex` (Section 5, L390–502):
  - `Proposition` (`main.tex:390-392`): `exists_finite_fSigma_cover_of_tendstoUniformly`.
  - `Theorem \ref{HH}` (`main.tex:406-408`):
    `exists_finite_open_or_fSigma_nowhereDense_cover_of_tendstoUniformly`.
  - `Theorem \ref{lh}` and remark (`main.tex:441-461`):
    `exists_subseq_tendstoUniformly_of_finite_cover_isCompact`,
    `exists_subseq_tendsto_uniformFun_of_finite_cover_isCompact`,
    `exists_subseq_tendstoUniformly_of_finite_cover_pointwise_bounded`.
  - `Theorem` (`main.tex:469-475`, answering Question 4.3 of Balcerzak–Karlova–Szuca):
    `exists_subseq_tendstoUniformly_iff_finite_open_or_fSigma_nowhereDense_cover`.
  - `Proposition` (`main.tex:485-489`):
    `isEquiLebesgue_and_isEquiBaireOne_of_tendstoUniformlyOn_isBounded`,
    `isEquiLebesgue_and_isEquiBaireOne_of_tendsto_uniformOnFun_isBounded`.

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set TopologicalSpace Topology
open PaperLib
open scoped ENNReal UniformConvergence

namespace Papers.arxiv_2304_07824

section FiniteCovers

private lemma isBoldfaceSigma0_biInter_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {A : ι → Set X} (hA : ∀ j ∈ s, Descriptive.IsBoldfaceSigma0 2 (A j)) :
    Descriptive.IsBoldfaceSigma0 2 (⋂ j ∈ s, A j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [Descriptive.IsBoldfaceSigma0.univ]
  | @insert a s ha ih =>
    rw [Finset.set_biInter_insert]
    exact (hA a (Finset.mem_insert_self a s)).inter
      (ih fun j hj ↦ hA j (Finset.mem_insert_of_mem hj))

private lemma isBoldfaceSigma0_iInter_fin {X : Type*} [TopologicalSpace X] {k : ℕ}
    {A : Fin k → Set X} (hA : ∀ j : Fin k, Descriptive.IsBoldfaceSigma0 2 (A j)) :
    Descriptive.IsBoldfaceSigma0 2 (⋂ j : Fin k, A j) := by
  have heq : (⋂ j : Fin k, A j) = ⋂ j ∈ (Finset.univ : Finset (Fin k)), A j := by simp
  rw [heq]
  exact isBoldfaceSigma0_biInter_finset Finset.univ fun j _ ↦ hA j

private lemma exists_finite_net_and_ball_cover_of_tendstoUniformly {X : Type*}
    {f : ℕ → X → ℝ} {g : X → ℝ}
    (hbdd : ∀ n : ℕ, Bornology.IsBounded (Set.range (f n)))
    (hunif : TendstoUniformly f g atTop) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (C : Finset ℝ),
      (∀ n : ℕ, ∃ j : Fin (N + 1), ∀ x : X, dist (f n x) (f j x) < ε / 3) ∧
      (∀ (j : Fin (N + 1)) (x : X), ∃ c ∈ C, f j x ∈ Metric.ball c (ε / 6)) := by
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hunif (ε / 6) (by positivity))
  have hnet (n : ℕ) : ∃ j : Fin (N + 1), ∀ x : X, dist (f n x) (f j x) < ε / 3 := by
    refine ⟨⟨min n N, Nat.lt_succ_of_le (min_le_right n N)⟩, fun x ↦ ?_⟩
    rcases le_total n N with hnN | hNn
    · have hmin : (⟨min n N, Nat.lt_succ_of_le (min_le_right n N)⟩ : Fin (N + 1)).1 = n :=
        min_eq_left hnN
      rw [hmin, dist_self]
      positivity
    · have hmin : (⟨min n N, Nat.lt_succ_of_le (min_le_right n N)⟩ : Fin (N + 1)).1 = N :=
        min_eq_right hNn
      rw [hmin]
      have h1 : dist (g x) (f n x) < ε / 6 := hN n hNn x
      have h2 : dist (g x) (f N x) < ε / 6 := hN N le_rfl x
      linarith [dist_triangle_left (f n x) (f N x) (g x)]
  have hb_union : Bornology.IsBounded (⋃ j : Fin (N + 1), Set.range (f j)) :=
    Bornology.isBounded_iUnion.mpr fun j ↦ hbdd j
  obtain ⟨R, hR⟩ := hb_union.subset_closedBall (0 : ℝ)
  let M : ℝ := max R 1
  have hsub_Icc : (⋃ j : Fin (N + 1), Set.range (f j)) ⊆ Set.Icc (-M) M := by
    intro y hy
    have hyR : |y| ≤ R := by simpa [Real.dist_eq] using hR hy
    exact abs_le.mp (hyR.trans (le_max_left R 1))
  obtain ⟨C, -, hCcov⟩ := isCompact_Icc.elim_nhds_subcover (fun c : ℝ ↦ Metric.ball c (ε / 6))
    fun c _ ↦ Metric.ball_mem_nhds c (by positivity)
  refine ⟨N, C, hnet, fun j x ↦ ?_⟩
  have hmem : f j x ∈ Set.Icc (-M) M :=
    hsub_Icc (mem_iUnion.mpr ⟨j, mem_range_self x⟩)
  obtain ⟨c, hcC, hfc⟩ := mem_iUnion₂.mp (hCcov hmem)
  exact ⟨c, hcC, hfc⟩

private lemma ediam_le_of_net_ball {X Y : Type*} [PseudoMetricSpace Y] {f : ℕ → X → Y}
    {k : ℕ} {C : Finset Y} {σ : Fin k → C} {B : Set X} {ε : ℝ} (hε : 0 < ε)
    (hnet : ∀ n : ℕ, ∃ j : Fin k, ∀ x : X, dist (f n x) (f j x) < ε / 3)
    (hB : ∀ j : Fin k, ∀ x ∈ B, f j x ∈ Metric.ball (σ j).1 (ε / 6)) :
    ∀ n : ℕ, Metric.ediam (f n '' B) ≤ ENNReal.ofReal ε := by
  intro n
  obtain ⟨j, hj⟩ := hnet n
  refine (ediam_le_ofReal_iff hε.le).mpr ?_
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  have hjp : dist (f j p) (σ j).1 < ε / 6 := mem_ball.mp (hB j p hp)
  have hjq : dist (f j q) (σ j).1 < ε / 6 := mem_ball.mp (hB j q hq)
  have hjpq : dist (f j p) (f j q) < ε / 3 := by
    linarith [dist_triangle_right (f j p) (f j q) (σ j).1]
  have hnp : dist (f n p) (f j p) < ε / 3 := hj p
  have hnq : dist (f n q) (f j q) < ε / 3 := hj q
  linarith [dist_triangle (f n p) (f j p) (f n q), dist_triangle (f j p) (f j q) (f n q),
    dist_comm (f n q) (f j q)]

/-- If `(f n)` is a uniformly convergent sequence of bounded real-valued Baire 1 functions on a
topological space `X`, then for every `ε > 0` there is a finite cover `ℬ` of `X` by $F_\sigma$
sets (`Descriptive.IsBoldfaceSigma0 2`) such that `Metric.ediam (f n '' B) ≤ ENNReal.ofReal ε`
for every `B ∈ ℬ` and `n : ℕ`. -/
theorem exists_finite_fSigma_cover_of_tendstoUniformly {X : Type*} [TopologicalSpace X]
    {f : ℕ → X → ℝ} {g : X → ℝ} (hbdd : ∀ n : ℕ, Bornology.IsBounded (Set.range (f n)))
    (hb1 : ∀ n : ℕ, Descriptive.IsBaireOne (f n)) (hunif : TendstoUniformly f g atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ℬ : Finset (Set X),
      (∀ B ∈ ℬ, Descriptive.IsBoldfaceSigma0 2 B) ∧
      (⋃ B ∈ ℬ, B) = Set.univ ∧
      ∀ B ∈ ℬ, ∀ n : ℕ, Metric.ediam (f n '' B) ≤ ENNReal.ofReal ε := by
  classical
  obtain ⟨N, C, hnet, hcovC⟩ := exists_finite_net_and_ball_cover_of_tendstoUniformly hbdd hunif hε
  let cell (σ : Fin (N + 1) → C) : Set X :=
    ⋂ j : Fin (N + 1), f j ⁻¹' Metric.ball (σ j).1 (ε / 6)
  let ℬ : Finset (Set X) :=
    ((Finset.univ : Finset (Fin (N + 1) → C)).image cell).filter Set.Nonempty
  refine ⟨ℬ, ?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨hBimg, -⟩ := Finset.mem_filter.mp hB
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hBimg
    exact isBoldfaceSigma0_iInter_fin fun j ↦
      Descriptive.isBaireOne_iff.mp (hb1 j) _ Metric.isOpen_ball
  · refine eq_univ_of_forall fun x ↦ ?_
    choose c hcC hfc using fun j : Fin (N + 1) ↦ hcovC j x
    let σ : Fin (N + 1) → C := fun j ↦ ⟨c j, hcC j⟩
    have hx : x ∈ cell σ := mem_iInter.mpr fun j ↦ hfc j
    have hmem : cell σ ∈ ℬ := Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, rfl⟩, ⟨x, hx⟩⟩
    exact mem_iUnion₂.mpr ⟨cell σ, hmem, hx⟩
  · intro B hB n
    obtain ⟨hBimg, -⟩ := Finset.mem_filter.mp hB
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hBimg
    exact ediam_le_of_net_ball hε hnet (fun j x hx ↦ mem_iInter.mp hx j) n

private lemma isNowhereDense_closure_diff_of_isOpen {X : Type*} [TopologicalSpace X]
    {U : Set X} (hUo : IsOpen U) : IsNowhereDense (closure U \ U) := by
  have hcl : IsClosed (closure U \ U) := isClosed_closure.inter hUo.isClosed_compl
  rw [hcl.isNowhereDense_iff, eq_empty_iff_forall_notMem]
  intro x hx
  have hxcl : x ∈ closure U := (interior_subset hx).1
  obtain ⟨y, hy_int, hyU⟩ := mem_closure_iff.mp hxcl (interior (closure U \ U)) isOpen_interior hx
  exact (interior_subset hy_int).2 hyU

/-- If `(f n)` is a uniformly convergent sequence of bounded real-valued Baire 1 functions on a
Baire pseudometric space `X`, then for every `ε > 0` there is a finite cover `ℬ` of `X`
consisting of sets which are either open or $F_\sigma$ nowhere dense such that
`Metric.ediam (f n '' B) ≤ ENNReal.ofReal ε` for every `B ∈ ℬ` and `n : ℕ`. -/
theorem exists_finite_open_or_fSigma_nowhereDense_cover_of_tendstoUniformly
    {X : Type*} [PseudoMetricSpace X] [BaireSpace X] {f : ℕ → X → ℝ} {g : X → ℝ}
    (hbdd : ∀ n : ℕ, Bornology.IsBounded (Set.range (f n)))
    (hb1 : ∀ n : ℕ, Descriptive.IsBaireOne (f n)) (hunif : TendstoUniformly f g atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ℬ : Finset (Set X),
      (∀ B ∈ ℬ, IsOpen B ∨ (Descriptive.IsBoldfaceSigma0 2 B ∧ IsNowhereDense B)) ∧
      (⋃ B ∈ ℬ, B) = Set.univ ∧
      ∀ B ∈ ℬ, ∀ n : ℕ, Metric.ediam (f n '' B) ≤ ENNReal.ofReal ε := by
  classical
  obtain ⟨N, C, hnet, hcovC⟩ := exists_finite_net_and_ball_cover_of_tendstoUniformly hbdd hunif hε
  let W (c : C) (j : Fin (N + 1)) : Set X :=
    ⋃₀ {O : Set X | IsOpen O ∧ f j '' O ⊆ Metric.ball c.1 (ε / 6)}
  have hWo (c : C) (j : Fin (N + 1)) : IsOpen (W c j) :=
    isOpen_sUnion fun _ hO ↦ hO.1
  have hW_im (c : C) (j : Fin (N + 1)) : f j '' W c j ⊆ Metric.ball c.1 (ε / 6) := by
    rintro _ ⟨x, hxW, rfl⟩
    obtain ⟨O, ⟨-, hOsub⟩, hxO⟩ := mem_sUnion.mp hxW
    exact hOsub (mem_image_of_mem (f j) hxO)
  have hW_of_cont {c : C} {j : Fin (N + 1)} {z : X} (hcont : ContinuousAt (f j) z)
      (hz : f j z ∈ Metric.ball c.1 (ε / 6)) : z ∈ W c j := by
    obtain ⟨O, hOpre, hOo, hzO⟩ :=
      _root_.mem_nhds_iff.mp (hcont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hz))
    exact mem_sUnion.mpr ⟨O, ⟨hOo, image_subset_iff.mpr hOpre⟩, hzO⟩
  let U_of (σ : Fin (N + 1) → C) : Set X := ⋂ j : Fin (N + 1), W (σ j) j
  have hUo (σ : Fin (N + 1) → C) : IsOpen (U_of σ) :=
    isOpen_iInter_of_finite fun j ↦ hWo (σ j) j
  have hU_dense : Dense (⋃ σ : Fin (N + 1) → C, U_of σ) := by
    refine dense_iff_inter_open.mpr fun G hGo hGne ↦ ?_
    have hres : (⋂ j : Fin (N + 1), {z : X | ContinuousAt (f j) z}) ∈ residual X :=
      iInter_mem.mpr fun j ↦
        (Descriptive.isBaireOne_iff_isBaireClassOne_real.mp (hb1 j)).mem_residual_continuousAt
    obtain ⟨u, huG, hucont⟩ := (dense_of_mem_residual hres).inter_open_nonempty G hGo hGne
    choose c hcC hfc using fun j : Fin (N + 1) ↦ hcovC j u
    let σ : Fin (N + 1) → C := fun j ↦ ⟨c j, hcC j⟩
    have huU : u ∈ U_of σ :=
      mem_iInter.mpr fun j ↦ hW_of_cont (mem_iInter.mp hucont j) (hfc j)
    exact ⟨u, huG, mem_iUnion.mpr ⟨σ, huU⟩⟩
  let P_of (p : (Fin (N + 1) → C) × (Fin (N + 1) → C)) : Set X :=
    (closure (U_of p.1) \ U_of p.1) ∩ ⋂ j : Fin (N + 1), f j ⁻¹' Metric.ball (p.2 j).1 (ε / 6)
  have hP_Fσ (p : (Fin (N + 1) → C) × (Fin (N + 1) → C)) :
      Descriptive.IsBoldfaceSigma0 2 (P_of p) := by
    have hfr_cl : IsClosed (closure (U_of p.1) \ U_of p.1) :=
      isClosed_closure.inter (hUo p.1).isClosed_compl
    have hfr_Fσ : Descriptive.IsBoldfaceSigma0 2 (closure (U_of p.1) \ U_of p.1) :=
      (Descriptive.isBoldfacePi0_one_iff.mpr hfr_cl).isBoldfaceSigma0_succ
    exact hfr_Fσ.inter (isBoldfaceSigma0_iInter_fin fun j ↦
      Descriptive.isBaireOne_iff.mp (hb1 j) _ Metric.isOpen_ball)
  have hP_nd (p : (Fin (N + 1) → C) × (Fin (N + 1) → C)) : IsNowhereDense (P_of p) :=
    (isNowhereDense_closure_diff_of_isOpen (hUo p.1)).mono inter_subset_left
  let ℬU : Finset (Set X) :=
    ((Finset.univ : Finset (Fin (N + 1) → C)).image U_of).filter Set.Nonempty
  let ℬP : Finset (Set X) :=
    ((Finset.univ : Finset ((Fin (N + 1) → C) × (Fin (N + 1) → C))).image P_of).filter Set.Nonempty
  refine ⟨ℬU ∪ ℬP, ?_, ?_, ?_⟩
  · intro B hB
    rcases Finset.mem_union.mp hB with hBU | hBP
    · obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hBU).1
      exact Or.inl (hUo σ)
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hBP).1
      exact Or.inr ⟨hP_Fσ p, hP_nd p⟩
  · refine eq_univ_of_forall fun z ↦ ?_
    by_cases hzU : z ∈ ⋃ σ : Fin (N + 1) → C, U_of σ
    · obtain ⟨σ, hzσ⟩ := mem_iUnion.mp hzU
      have hmem : U_of σ ∈ ℬU ∪ ℬP := Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, rfl⟩, ⟨z, hzσ⟩⟩)
      exact mem_iUnion₂.mpr ⟨U_of σ, hmem, hzσ⟩
    · have hcl_sub :
          closure (⋃ σ : Fin (N + 1) → C, U_of σ) ⊆ ⋃ σ : Fin (N + 1) → C, closure (U_of σ) :=
        closure_minimal (iUnion_mono fun _ ↦ subset_closure)
          (isClosed_iUnion_of_finite fun _ ↦ isClosed_closure)
      obtain ⟨σ₀, hz_cl₀⟩ := mem_iUnion.mp (hcl_sub (hU_dense z))
      have hz_not₀ : z ∉ U_of σ₀ := fun h ↦ hzU (mem_iUnion.mpr ⟨σ₀, h⟩)
      choose c hcC hfc using fun j : Fin (N + 1) ↦ hcovC j z
      let τ : Fin (N + 1) → C := fun j ↦ ⟨c j, hcC j⟩
      have hzP : z ∈ P_of (σ₀, τ) := ⟨⟨hz_cl₀, hz_not₀⟩, mem_iInter.mpr fun j ↦ hfc j⟩
      have hmem : P_of (σ₀, τ) ∈ ℬU ∪ ℬP := Finset.mem_union_right _
        (Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨(σ₀, τ), Finset.mem_univ (σ₀, τ), rfl⟩, ⟨z, hzP⟩⟩)
      exact mem_iUnion₂.mpr ⟨P_of (σ₀, τ), hmem, hzP⟩
  · intro B hB n
    rcases Finset.mem_union.mp hB with hBU | hBP
    · obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hBU).1
      exact ediam_le_of_net_ball hε hnet
        (fun j x hx ↦ hW_im (σ j) j (mem_image_of_mem (f j) (mem_iInter.mp hx j))) n
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hBP).1
      refine ediam_le_of_net_ball (σ := p.2) hε hnet (fun j x (hx : x ∈ P_of p) ↦ ?_) n
      exact mem_iInter.mp hx.2 j

end FiniteCovers

section SubsequenceExtraction

/-- If `f : ℕ → X → Y` takes pointwise relatively compact values in a pseudometric space `Y` and
for every `ε > 0` admits a finite cover `ℬ` of `X` on each member of which every `f n` has
extended diameter at most `ENNReal.ofReal ε`, then `(f n)` admits a uniformly convergent
subsequence. -/
theorem exists_subseq_tendstoUniformly_of_finite_cover_isCompact
    {X Y : Type*} [PseudoMetricSpace Y] {f : ℕ → X → Y}
    (hcomp : ∀ x : X, IsCompact (closure (Set.range (fun n ↦ f n x))))
    (hcov : ∀ ε : ℝ, 0 < ε → ∃ ℬ : Finset (Set X),
      (⋃ B ∈ ℬ, B) = Set.univ ∧ ∀ B ∈ ℬ, ∀ n : ℕ, Metric.ediam (f n '' B) ≤ ENNReal.ofReal ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : X → Y, TendstoUniformly (fun k ↦ f (φ k)) g atTop := by
  classical
  let K : X → Set Y := fun x ↦ closure (Set.range (fun n ↦ f n x))
  have hKcomp : IsCompact (Set.pi Set.univ K) := isCompact_univ_pi hcomp
  have hf_mem : Filter.map f atTop ≤ 𝓟 (Set.pi Set.univ K) :=
    Filter.le_principal_iff.mpr <| Filter.eventually_map.mpr <|
      Filter.Eventually.of_forall fun n x _ ↦ subset_closure ⟨n, rfl⟩
  obtain ⟨g, -, hg_cl⟩ := hKcomp.exists_clusterPt hf_mem
  have hstep (k M : ℕ) : ∃ n ≥ M, ∀ x : X, dist (f n x) (g x) < 1 / ((k : ℝ) + 1) := by
    let ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    obtain ⟨ℬ, hℬcov, hℬdiam⟩ := hcov (ε / 3) (by positivity)
    let ℬ_ne : Finset (Set X) := ℬ.filter Set.Nonempty
    choose xB hxB using fun B : ℬ_ne ↦ (Finset.mem_filter.mp B.2).2
    have hg_diam (B : ℬ_ne) {x y : X} (hx : x ∈ B.1) (hy : y ∈ B.1) :
        dist (g x) (g y) ≤ ε / 3 := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      let U : Set (X → Y) := {h : X → Y | dist (h x) (g x) < δ / 2 ∧ dist (h y) (g y) < δ / 2}
      have hUo : IsOpen U :=
        (isOpen_lt ((continuous_apply x).dist continuous_const) continuous_const).inter
          (isOpen_lt ((continuous_apply y).dist continuous_const) continuous_const)
      have hgU : g ∈ U := ⟨by simpa using half_pos hδ, by simpa using half_pos hδ⟩
      have hmap_mem : f '' Set.Ici M ∈ Filter.map f atTop :=
        Filter.mem_map.mpr (Filter.mem_of_superset (Filter.Ici_mem_atTop M) fun n hn ↦ ⟨n, hn, rfl⟩)
      obtain ⟨_, ⟨hxδ, hyδ⟩, n, hnM, rfl⟩ :=
        Filter.inf_neBot_iff.mp hg_cl (hUo.mem_nhds hgU) hmap_mem
      have hfnxy : dist (f n x) (f n y) ≤ ε / 3 :=
        (ediam_le_ofReal_iff (by positivity)).mp
          (hℬdiam B.1 (Finset.mem_filter.mp B.2).1 n)
          (f n x) (mem_image_of_mem (f n) hx) (f n y) (mem_image_of_mem (f n) hy)
      linarith [dist_triangle (g x) (f n x) (g y), dist_triangle (f n x) (f n y) (g y),
        dist_comm (g x) (f n x)]
    let V : Set (X → Y) :=
      ⋂ B : ℬ_ne, {h : X → Y | dist (h (xB B)) (g (xB B)) < ε / 3}
    have hVo : IsOpen V := isOpen_iInter_of_finite fun B ↦
      isOpen_lt ((continuous_apply (xB B)).dist continuous_const) continuous_const
    have hgV : g ∈ V := mem_iInter.mpr fun B ↦ by simp [hε]
    have hmap_mem : f '' Set.Ici M ∈ Filter.map f atTop :=
      Filter.mem_map.mpr (Filter.mem_of_superset (Filter.Ici_mem_atTop M) fun n hn ↦ ⟨n, hn, rfl⟩)
    obtain ⟨_, hfnV, n, hnM, rfl⟩ :=
      Filter.inf_neBot_iff.mp hg_cl (hVo.mem_nhds hgV) hmap_mem
    refine ⟨n, hnM, fun x ↦ ?_⟩
    obtain ⟨B₀, hB₀⟩ := mem_iUnion.mp (hℬcov.ge (mem_univ x))
    obtain ⟨hB₀ℬ, hxB₀⟩ := mem_iUnion.mp hB₀
    have hB₀ne : B₀ ∈ ℬ_ne := Finset.mem_filter.mpr ⟨hB₀ℬ, ⟨x, hxB₀⟩⟩
    let B : ℬ_ne := ⟨B₀, hB₀ne⟩
    have h1 : dist (f n x) (f n (xB B)) ≤ ε / 3 :=
      (ediam_le_ofReal_iff (by positivity)).mp (hℬdiam B₀ hB₀ℬ n)
        (f n x) (mem_image_of_mem (f n) hxB₀) (f n (xB B)) (mem_image_of_mem (f n) (hxB B))
    have h2 : dist (f n (xB B)) (g (xB B)) < ε / 3 := mem_iInter.mp hfnV B
    have h3 : dist (g (xB B)) (g x) ≤ ε / 3 := hg_diam B (hxB B) hxB₀
    linarith [dist_triangle (f n x) (f n (xB B)) (g x),
      dist_triangle (f n (xB B)) (g (xB B)) (g x)]
  let φ : ℕ → ℕ := Nat.rec (hstep 0 0).choose fun k prev ↦ (hstep (k + 1) (prev + 1)).choose
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hstep (k + 1) (φ k + 1)).choose_spec.1
  have hφ_dist (k : ℕ) (x : X) : dist (g x) (f (φ k) x) < 1 / ((k : ℝ) + 1) := by
    rw [dist_comm]
    cases k with
    | zero => exact (hstep 0 0).choose_spec.2 x
    | succ k => exact (hstep (k + 1) (φ k + 1)).choose_spec.2 x
  refine ⟨φ, hφ_mono, g, Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt hε
  refine Filter.eventually_atTop.mpr ⟨K₀, fun k hk x ↦ ?_⟩
  have hle : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((K₀ : ℝ) + 1) := by gcongr
  exact (hφ_dist k x).trans (hle.trans_lt hK₀)

/-- `UniformFun X Y` convergence formulation of
`exists_subseq_tendstoUniformly_of_finite_cover_isCompact`. -/
theorem exists_subseq_tendsto_uniformFun_of_finite_cover_isCompact
    {X Y : Type*} [PseudoMetricSpace Y] {f : ℕ → X → Y}
    (hcomp : ∀ x : X, IsCompact (closure (Set.range (fun n ↦ f n x))))
    (hcov : ∀ ε : ℝ, 0 < ε → ∃ ℬ : Finset (Set X),
      (⋃ B ∈ ℬ, B) = Set.univ ∧ ∀ B ∈ ℬ, ∀ n : ℕ, Metric.ediam (f n '' B) ≤ ENNReal.ofReal ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : X →ᵤ Y,
      Tendsto (fun k ↦ UniformFun.ofFun (f (φ k))) atTop (𝓝 g) := by
  obtain ⟨φ, hφ, g, hunif⟩ :=
    exists_subseq_tendstoUniformly_of_finite_cover_isCompact hcomp hcov
  exact ⟨φ, hφ, UniformFun.ofFun g, UniformFun.tendsto_iff_tendstoUniformly.mpr hunif⟩

/-- If `f : ℕ → X → ℝ` is a pointwise bounded sequence of real-valued functions on a type `X` that
admits, for every `ε > 0`, a finite cover `ℬ` of `X` with
`Metric.ediam (f n '' B) ≤ ENNReal.ofReal ε` for all `B ∈ ℬ` and `n : ℕ`, then `(f n)` has a
uniformly convergent subsequence. -/
theorem exists_subseq_tendstoUniformly_of_finite_cover_pointwise_bounded
    {X : Type*} {f : ℕ → X → ℝ}
    (hpb : ∀ x : X, ∃ M : ℝ, ∀ n : ℕ, |f n x| ≤ M)
    (hcov : ∀ ε : ℝ, 0 < ε → ∃ ℬ : Finset (Set X),
      (⋃ B ∈ ℬ, B) = Set.univ ∧ ∀ B ∈ ℬ, ∀ n : ℕ, Metric.ediam (f n '' B) ≤ ENNReal.ofReal ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : X → ℝ, TendstoUniformly (fun k ↦ f (φ k)) g atTop := by
  refine exists_subseq_tendstoUniformly_of_finite_cover_isCompact (fun x ↦ ?_) hcov
  obtain ⟨M, hM⟩ := hpb x
  have hsub : closure (Set.range (fun n ↦ f n x)) ⊆ Set.Icc (-M) M :=
    isClosed_Icc.closure_subset_iff.mpr <| range_subset_iff.mpr fun n ↦ abs_le.mp (hM n)
  exact isCompact_Icc.of_isClosed_subset isClosed_closure hsub

end SubsequenceExtraction

section BKSQuestion

/-- For a uniformly bounded sequence `(f n)` of real-valued Baire 1 functions on a Baire
pseudometric space `X`, `(f n)` admits a uniformly convergent subsequence if and only if some
subsequence `(f (φ k))` admits, for every `ε > 0`, a finite cover of `X` by sets that are either
open or $F_\sigma$ nowhere dense on each of which every `f (φ k)` has extended diameter at most
`ENNReal.ofReal ε`. -/
theorem exists_subseq_tendstoUniformly_iff_finite_open_or_fSigma_nowhereDense_cover
    {X : Type*} [PseudoMetricSpace X] [BaireSpace X] {f : ℕ → X → ℝ}
    (hunifbdd : Bornology.IsBounded (⋃ n : ℕ, Set.range (f n)))
    (hb1 : ∀ n : ℕ, Descriptive.IsBaireOne (f n)) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : X → ℝ, TendstoUniformly (fun k ↦ f (φ k)) g atTop) ↔
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε : ℝ, 0 < ε →
        ∃ ℬ : Finset (Set X),
          (∀ B ∈ ℬ, IsOpen B ∨ (Descriptive.IsBoldfaceSigma0 2 B ∧ IsNowhereDense B)) ∧
          (⋃ B ∈ ℬ, B) = Set.univ ∧
          ∀ B ∈ ℬ, ∀ k : ℕ, Metric.ediam (f (φ k) '' B) ≤ ENNReal.ofReal ε) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, hφ, g, hunif⟩
    refine ⟨φ, hφ, fun ε hε ↦ ?_⟩
    exact exists_finite_open_or_fSigma_nowhereDense_cover_of_tendstoUniformly
      (fun k ↦ hunifbdd.subset (subset_iUnion (fun n ↦ Set.range (f n)) (φ k)))
      (fun k ↦ hb1 (φ k)) hunif hε
  · rintro ⟨φ, hφ, hcov⟩
    have hcomp (x : X) : IsCompact (closure (Set.range (fun k ↦ f (φ k) x))) := by
      have hsub : Set.range (fun k ↦ f (φ k) x) ⊆ ⋃ n : ℕ, Set.range (f n) :=
        range_subset_iff.mpr fun k ↦ mem_iUnion.mpr ⟨φ k, mem_range_self x⟩
      exact (hunifbdd.subset hsub).isCompact_closure
    obtain ⟨ψ, hψ, g, hunif⟩ := exists_subseq_tendstoUniformly_of_finite_cover_isCompact hcomp
      fun ε hε ↦ by
        obtain ⟨ℬ, -, hℬcov, hℬdiam⟩ := hcov ε hε
        exact ⟨ℬ, hℬcov, hℬdiam⟩
    exact ⟨φ ∘ ψ, hφ.comp hψ, g, hunif⟩

end BKSQuestion

section UniformOnBoundedSets

/-- If `(f n)` is a sequence of Baire 1 functions from a pseudometric space `X` to a separable
pseudometric space `Y` that converges uniformly on bounded subsets of `X` to `g : X → Y`, then the
family `Set.range f` is equi-Lebesgue and hence equi-Baire 1. -/
theorem isEquiLebesgue_and_isEquiBaireOne_of_tendstoUniformlyOn_isBounded
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [SeparableSpace Y]
    {f : ℕ → X → Y} {g : X → Y}
    (hb1 : ∀ n : ℕ, Descriptive.IsBaireOne (f n))
    (htend : ∀ B : Set X, Bornology.IsBounded B → TendstoUniformlyOn f g atTop B) :
    IsEquiLebesgue (Set.range f) ∧ IsEquiBaireOne (Set.range f) := by
  classical
  have hleb : IsEquiLebesgue (Set.range f) := by
    refine isEquiLebesgue_iff_forall_dist_le.mpr fun ε hε ↦ ?_
    rcases isEmpty_or_nonempty X with hX | hX
    · exact ⟨fun _ ↦ ∅, fun _ ↦ isClosed_empty, eq_univ_of_forall fun x ↦ hX.elim x,
        fun _ _ _ x hx ↦ hx.elim⟩
    let x₀ : X := Classical.arbitrary X
    have hY : Nonempty Y := ⟨f 0 x₀⟩
    obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq Y
    have hball_cover (l : ℕ) :
        ∃ D : ℕ → Set X, (∀ k : ℕ, IsClosed (D k)) ∧
          Metric.closedBall x₀ (l : ℝ) ⊆ ⋃ k : ℕ, D k ∧
          ∀ k : ℕ, ∀ n : ℕ, ∀ x ∈ D k, ∀ y ∈ D k, dist (f n x) (f n y) ≤ ε := by
      let B : Set X := Metric.closedBall x₀ (l : ℝ)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp (htend B Metric.isBounded_closedBall)
          (ε / 6) (by positivity))
      have hnet (n : ℕ) :
          ∃ j : Fin (N + 1), ∀ x ∈ B, dist (f n x) (f j x) < ε / 3 := by
        refine ⟨⟨min n N, Nat.lt_succ_of_le (min_le_right n N)⟩, fun x hxB ↦ ?_⟩
        rcases le_total n N with hnN | hNn
        · have hmin : (⟨min n N, Nat.lt_succ_of_le (min_le_right n N)⟩ : Fin (N + 1)).1 = n :=
            min_eq_left hnN
          rw [hmin, dist_self]
          positivity
        · have hmin : (⟨min n N, Nat.lt_succ_of_le (min_le_right n N)⟩ : Fin (N + 1)).1 = N :=
            min_eq_right hNn
          rw [hmin]
          have h1 : dist (g x) (f n x) < ε / 6 := hN n hNn x hxB
          have h2 : dist (g x) (f N x) < ε / 6 := hN N le_rfl x hxB
          linarith [dist_triangle_left (f n x) (f N x) (g x)]
      choose F hFc hFeq using fun (m : ℕ) (j : Fin (N + 1)) ↦
        Descriptive.isBaireOne_iff_exists_isClosed_iUnion.mp (hb1 j)
          (Metric.ball (d m) (ε / 6)) Metric.isOpen_ball
      have hidx_nonempty : Nonempty (Fin (N + 1) → ℕ × ℕ) := ⟨fun _ ↦ (0, 0)⟩
      obtain ⟨e, he_surj⟩ := exists_surjective_nat (Fin (N + 1) → ℕ × ℕ)
      let E (σ : Fin (N + 1) → ℕ × ℕ) : Set X :=
        B ∩ ⋂ j : Fin (N + 1), F (σ j).1 j (σ j).2
      refine ⟨fun k ↦ E (e k), fun k ↦ Metric.isClosed_closedBall.inter
        (isClosed_iInter fun j ↦ hFc (e k j).1 j (e k j).2), fun x hxB ↦ ?_,
        fun k n x hxE y hyE ↦ ?_⟩
      · choose m hm using fun j : Fin (N + 1) ↦
          hd.exists_dist_lt (f j x) (by positivity : 0 < ε / 6)
        choose r hr using fun j : Fin (N + 1) ↦
          mem_iUnion.mp ((hFeq (m j) j).subset (mem_ball.mpr (hm j)))
        obtain ⟨k, hk⟩ := he_surj (fun j ↦ (m j, r j))
        refine mem_iUnion.mpr ⟨k, hxB, mem_iInter.mpr fun j ↦ ?_⟩
        rw [hk]
        exact hr j
      · obtain ⟨j, hj⟩ := hnet n
        have hfx : dist (f j x) (d (e k j).1) < ε / 6 := by
          have hmem : x ∈ F (e k j).1 j (e k j).2 := mem_iInter.mp hxE.2 j
          exact mem_ball.mp ((hFeq (e k j).1 j).ge (mem_iUnion.mpr ⟨(e k j).2, hmem⟩))
        have hfy : dist (f j y) (d (e k j).1) < ε / 6 := by
          have hmem : y ∈ F (e k j).1 j (e k j).2 := mem_iInter.mp hyE.2 j
          exact mem_ball.mp ((hFeq (e k j).1 j).ge (mem_iUnion.mpr ⟨(e k j).2, hmem⟩))
        have hjxy : dist (f j x) (f j y) < ε / 3 := by
          linarith [dist_triangle_right (f j x) (f j y) (d (e k j).1)]
        have hnx : dist (f n x) (f j x) < ε / 3 := hj x hxE.1
        have hny : dist (f n y) (f j y) < ε / 3 := hj y hyE.1
        linarith [dist_triangle (f n x) (f j x) (f n y), dist_triangle (f j x) (f j y) (f n y),
          dist_comm (f n y) (f j y)]
    choose D hDc hDcov hDdist using hball_cover
    refine ⟨fun p ↦ D (Nat.unpair p).1 (Nat.unpair p).2, fun p ↦ hDc _ _,
      eq_univ_of_forall fun x ↦ ?_, ?_⟩
    · obtain ⟨l, hl⟩ := exists_nat_ge (dist x x₀)
      obtain ⟨k, hxk⟩ := mem_iUnion.mp (hDcov l (mem_closedBall.mpr hl))
      exact mem_iUnion.mpr ⟨Nat.pair l k, by simpa [Nat.unpair_pair] using hxk⟩
    · rintro p _ ⟨n, rfl⟩ x hx y hy
      exact hDdist (Nat.unpair p).1 (Nat.unpair p).2 n x hx y hy
  exact ⟨hleb, isEquiBaireOne_of_isEquiLebesgue hleb⟩

/-- Topology-of-uniform-convergence-on-bounded-sets (`UniformOnFun`) formulation of
`isEquiLebesgue_and_isEquiBaireOne_of_tendstoUniformlyOn_isBounded`. -/
theorem isEquiLebesgue_and_isEquiBaireOne_of_tendsto_uniformOnFun_isBounded
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [SeparableSpace Y]
    {f : ℕ → X → Y} {g : X → Y}
    (hb1 : ∀ n : ℕ, Descriptive.IsBaireOne (f n))
    (htend : Tendsto (fun n ↦ UniformOnFun.ofFun {B : Set X | Bornology.IsBounded B} (f n))
      atTop (𝓝 (UniformOnFun.ofFun {B : Set X | Bornology.IsBounded B} g))) :
    IsEquiLebesgue (Set.range f) ∧ IsEquiBaireOne (Set.range f) :=
  isEquiLebesgue_and_isEquiBaireOne_of_tendstoUniformlyOn_isBounded hb1
    (UniformOnFun.tendsto_iff_tendstoUniformlyOn.mp htend)

end UniformOnBoundedSets

end Papers.arxiv_2304_07824
