module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Bobrowski, Primoz Skraba,
   "Cluster-Persistence for Weighted Graphs", arXiv:2310.00350v1,
   https://arxiv.org/abs/2310.00350v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Torus.HausdorffDimension
public import PaperLib.Probability.PointProcess.PoissonConfigMeasure
public import PaperLib.Probability.StochasticGeometry.BooleanPercolation.Subcritical
public import Papers.arxiv_2310_00350.Basic

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Measurable Enumeration of Finite Point Configurations and Graph-Invariant Measurability

Canonical measurable enumeration of finite windowed point configurations on proper metric Borel
spaces (specialized to bounded boxes in `EuclideanSpace ℝ (Fin d)` and the compact flat torus
`Dynamics.FlatTorus d`), general measurability transfer for finite graph invariants, and concrete
measurability results for geometric graph connectivity, component counts, and $k$-cluster
connectivity on `FlatTorus d`.

## Main declarations

- `Papers.arxiv_2310_00350.measurablePointConfigEnum`,
  `Papers.arxiv_2310_00350.measurable_measurablePointConfigEnum`,
  `Papers.arxiv_2310_00350.measurablePointConfigEnum_bijective`: general measurable enumeration
  on proper metric Borel spaces.
- `Papers.arxiv_2310_00350.measurableBoxEnum`,
  `Papers.arxiv_2310_00350.measurable_measurableBoxEnum`,
  `Papers.arxiv_2310_00350.measurableBoxEnum_bijective`: measurable enumeration in Euclidean
  windows.
- `Papers.arxiv_2310_00350.measurableTorusEnum`,
  `Papers.arxiv_2310_00350.measurable_measurableTorusEnum`,
  `Papers.arxiv_2310_00350.measurableTorusEnum_bijective`: measurable enumeration on
  `Dynamics.FlatTorus d`.
- `Papers.arxiv_2310_00350.measurable_of_finGraphInvariant_box`,
  `Papers.arxiv_2310_00350.measurable_of_finGraphInvariant_torus`,
  `Papers.arxiv_2310_00350.measurable_geometricGraph_invariant`: general measurability transfer.
- `Papers.arxiv_2310_00350.torusNumComponents`,
  `Papers.arxiv_2310_00350.torusKClusterGraph`,
  `Papers.arxiv_2310_00350.torusKClusterGraph_connected_iff`,
  `Papers.arxiv_2310_00350.measurable_torusGraph_connected`,
  `Papers.arxiv_2310_00350.measurable_torusNumComponents`,
  `Papers.arxiv_2310_00350.measurable_torus_kCluster_connected`: torus graph measurability.

## Source correspondence

- `main.tex` Section 6.1–6.3 (lines 475–576): measurability of random geometric graph and
  $k$-cluster filtration events on $\mathbb{T}^d$ and bounded Euclidean windows $Q_L$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_00350

open Bornology Dynamics Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal

section MeasurableEnumeration

section GeneralProperBorel

variable {S : Type*} [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S]

/-- Tuples in `Fin m → S` strictly increasing under the Borel embedding `embeddingReal S`. -/
private def sortedTuples (m : ℕ) : Set (Fin m → S) :=
  {x | StrictMono (embeddingReal S ∘ x)}

private lemma measurableSet_sortedTuples (m : ℕ) : MeasurableSet (sortedTuples (S := S) m) := by
  have heq : sortedTuples (S := S) m =
      ⋂ (i : Fin m) (j : Fin m),
        {x : Fin m → S | i < j → embeddingReal S (x i) < embeddingReal S (x j)} := by
    ext x
    simp [sortedTuples, StrictMono]
  rw [heq]
  have hf := (measurableEmbedding_embeddingReal S).measurable
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  exact MeasurableSet.imp (MeasurableSet.const (i < j))
    (measurableSet_lt (hf.comp (measurable_pi_apply i)) (hf.comp (measurable_pi_apply j)))

private lemma injective_of_mem_sortedTuples {m : ℕ} {x : Fin m → S}
    (hx : x ∈ sortedTuples (S := S) m) :
    Function.Injective x := fun _ _ hij ↦
  hx.injective (congrArg (embeddingReal S) hij)

/-- Encoding a sorted `m`-tuple as a finite point configuration. -/
private def sortedTupleEncode (m : ℕ) (x : sortedTuples (S := S) m) : PointConfig S :=
  ⟨Set.range x.1, IsLocallyFiniteSet.of_finite (Set.finite_range x.1)⟩

private lemma measurable_sortedTupleEncode (m : ℕ) :
    Measurable (sortedTupleEncode (S := S) m) := by
  rw [measurable_pointConfig_iff]
  intro Λ _ hΛm
  have heq : (fun x : sortedTuples (S := S) m ↦ ((sortedTupleEncode m x).pts ∩ Λ).ncard) =
      fun x ↦ ∑ i : Fin m, Λ.indicator (1 : S → ℕ) (x.1 i) := by
    funext x
    have hinj := injective_of_mem_sortedTuples x.2
    have hset : Set.range x.1 ∩ Λ = x.1 '' {i : Fin m | x.1 i ∈ Λ} := by
      ext y
      simp only [mem_inter_iff, mem_range, mem_image, mem_ofPred_eq]
      exact ⟨fun ⟨⟨i, hi⟩, hy⟩ ↦ ⟨i, hi.symm ▸ hy, hi⟩, fun ⟨i, hi, hy⟩ ↦ ⟨⟨i, hy⟩, hy ▸ hi⟩⟩
    change (Set.range x.1 ∩ Λ).ncard = _
    rw [hset, hinj.injOn.ncard_image]
    classical
    rw [show {i : Fin m | x.1 i ∈ Λ} = (Finset.univ.filter fun i : Fin m ↦ x.1 i ∈ Λ : Set (Fin m))
        by ext i; simp, Set.ncard_coe_finset, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hmem : x.1 i ∈ Λ <;> simp [hmem]
  rw [heq]
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  exact (measurable_const.indicator hΛm).comp
    ((measurable_pi_apply i).comp measurable_subtype_coe)

private lemma injective_sortedTupleEncode (m : ℕ) :
    Function.Injective (sortedTupleEncode (S := S) m) := by
  intro x₁ x₂ heq
  apply Subtype.ext
  have hrange : Set.range x₁.1 = Set.range x₂.1 := congrArg PointConfig.pts heq
  have hf := measurableEmbedding_embeddingReal S
  have hfrange : Set.range (embeddingReal S ∘ x₁.1) = Set.range (embeddingReal S ∘ x₂.1) := by
    rw [Set.range_comp, Set.range_comp, hrange]
  have hfeq : embeddingReal S ∘ x₁.1 = embeddingReal S ∘ x₂.1 :=
    (StrictMono.range_inj_of_wellFoundedLT x₁.2 x₂.2).mp hfrange
  funext i
  exact hf.injective (congrFun hfeq i)

private lemma measurableEmbedding_sortedTupleEncode (m : ℕ) :
    MeasurableEmbedding (sortedTupleEncode (S := S) m) := by
  have : StandardBorelSpace (sortedTuples (S := S) m) :=
    (measurableSet_sortedTuples m).standardBorel
  exact (measurable_sortedTupleEncode m).measurableEmbedding (injective_sortedTupleEncode m)

private lemma range_sortedTupleEncode (m : ℕ) :
    Set.range (sortedTupleEncode (S := S) m) =
      {ω : PointConfig S | ω.pts.Finite ∧ ω.pts.ncard = m} := by
  ext ω
  simp only [mem_range, mem_ofPred_eq]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨Set.finite_range x.1, ?_⟩
    have hinj := injective_of_mem_sortedTuples x.2
    change (Set.range x.1).ncard = m
    rw [show Set.range x.1 = x.1 '' (Set.univ : Set (Fin m)) from image_univ.symm,
      hinj.injOn.ncard_image, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  · rintro ⟨hfin, hcard⟩
    classical
    let F : Finset S := hfin.toFinset
    have hFcard : F.card = m := by
      rw [← Set.ncard_coe_finset]
      simpa [F] using hcard
    let f := embeddingReal S
    have hfinj := (measurableEmbedding_embeddingReal S).injective
    let R : Finset ℝ := F.image f
    have hRcard : R.card = m := by
      rw [Finset.card_image_of_injective F hfinj, hFcard]
    let eR : Fin m ≃o R := R.orderIsoOfFin hRcard
    let x : Fin m → S := fun i ↦ (Finset.mem_image.mp (eR i).2).choose
    have hx_spec (i : Fin m) : x i ∈ F ∧ f (x i) = (eR i).1 :=
      (Finset.mem_image.mp (eR i).2).choose_spec
    have hx_mono : x ∈ sortedTuples (S := S) m := by
      intro i j hij
      change f (x i) < f (x j)
      rw [(hx_spec i).2, (hx_spec j).2]
      exact eR.strictMono hij
    refine ⟨⟨x, hx_mono⟩, PointConfig.ext (Set.ext fun y ↦ ?_)⟩
    simp only [sortedTupleEncode, PointConfig.pts_mk, mem_range]
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ hfin.mem_toFinset.mp (hx_spec i).1, fun hy ↦ ?_⟩
    have hfyR : f y ∈ R := Finset.mem_image_of_mem f (hfin.mem_toFinset.mpr hy)
    let i : Fin m := eR.symm ⟨f y, hfyR⟩
    refine ⟨i, hfinj ?_⟩
    change f (x i) = f y
    rw [(hx_spec i).2]
    exact congrArg Subtype.val (eR.apply_symm_apply ⟨f y, hfyR⟩)

/-- Canonical measurable decoder returning the `embeddingReal`-sorted enumeration of a finite
`m`-point configuration (and a constant fallback otherwise). -/
private noncomputable def decodeFinConfig [Nonempty S] (m : ℕ) (ω : PointConfig S) : Fin m → S := by
  classical
  exact if h : ω ∈ Set.range (sortedTupleEncode (S := S) m) then
    ((Equiv.ofInjective (sortedTupleEncode (S := S) m) (injective_sortedTupleEncode m)).symm
      ⟨ω, h⟩).1
  else fun _ ↦ Classical.arbitrary S

private lemma measurable_decodeFinConfig [Nonempty S] (m : ℕ) :
    Measurable (decodeFinConfig (S := S) m) := by
  classical
  have hemb := measurableEmbedding_sortedTupleEncode (S := S) m
  let R := Set.range (sortedTupleEncode (S := S) m)
  have hRm : MeasurableSet R := hemb.measurableSet_range
  intro B hB
  let pre₁ : Set (PointConfig S) :=
    sortedTupleEncode (S := S) m '' {x : sortedTuples (S := S) m | x.1 ∈ B}
  have hpre₁_m : MeasurableSet pre₁ :=
    hemb.measurableSet_image.mpr (measurable_subtype_coe hB)
  have hpre_eq : decodeFinConfig (S := S) m ⁻¹' B =
      pre₁ ∪ (Rᶜ ∩ {ω : PointConfig S | (fun _ : Fin m ↦ Classical.arbitrary S) ∈ B}) := by
    ext ω
    simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, pre₁, R]
    by_cases hω : ω ∈ Set.range (sortedTupleEncode (S := S) m)
    · simp only [decodeFinConfig, hω, ↓reduceDIte, not_true_eq_false, false_and, or_false,
        mem_image]
      let e := Equiv.ofInjective (sortedTupleEncode (S := S) m) (injective_sortedTupleEncode m)
      constructor
      · intro hmem
        refine ⟨e.symm ⟨ω, hω⟩, hmem, ?_⟩
        exact congrArg Subtype.val (e.apply_symm_apply ⟨ω, hω⟩)
      · rintro ⟨x, hxB, hxω⟩
        have hxeq : e.symm ⟨ω, hω⟩ = x := by
          apply e.injective
          exact Subtype.ext ((congrArg Subtype.val (e.apply_symm_apply ⟨ω, hω⟩)).trans hxω.symm)
        rwa [hxeq]
    · have hnot : ¬ ∃ x : sortedTuples (S := S) m,
          x.1 ∈ B ∧ sortedTupleEncode (S := S) m x = ω := by
        rintro ⟨x, _, rfl⟩
        exact hω ⟨x, rfl⟩
      simp [decodeFinConfig, hω, hnot]
  rw [hpre_eq]
  exact hpre₁_m.union (hRm.compl.inter (MeasurableSet.const _))

/-- Measurable enumeration of `ω.pts ∩ Q` as an `m`-tuple in `S` whenever `ω.pts ∩ Q` is finite of
cardinality `m`. -/
noncomputable def measurablePointConfigEnum [Nonempty S] (Q : Set S) (m : ℕ)
    (ω : PointConfig S) : Fin m → S :=
  decodeFinConfig m (ω.window Q)

/-- `measurablePointConfigEnum Q m` is measurable for every Borel set `Q`. -/
theorem measurable_measurablePointConfigEnum [Nonempty S] {Q : Set S} (hQm : MeasurableSet Q)
    (m : ℕ) : Measurable (measurablePointConfigEnum Q m) :=
  (measurable_decodeFinConfig m).comp (measurable_window_of_measurableSet hQm)

/-- Whenever `(ω.pts ∩ Q).Finite` and `(ω.pts ∩ Q).ncard = m`, `measurablePointConfigEnum Q m ω`
is an injective enumeration of `ω.pts ∩ Q`. -/
theorem measurablePointConfigEnum_bijective [Nonempty S] {Q : Set S} {m : ℕ} {ω : PointConfig S}
    (hfin : (ω.pts ∩ Q).Finite) (hcard : (ω.pts ∩ Q).ncard = m) :
    Function.Injective (measurablePointConfigEnum Q m ω) ∧
      Set.range (measurablePointConfigEnum Q m ω) = ω.pts ∩ Q := by
  classical
  have hmem : ω.window Q ∈ Set.range (sortedTupleEncode (S := S) m) := by
    rw [range_sortedTupleEncode, mem_ofPred_eq, PointConfig.pts_window]
    exact ⟨hfin, hcard⟩
  let e := Equiv.ofInjective (sortedTupleEncode (S := S) m) (injective_sortedTupleEncode m)
  let x : sortedTuples (S := S) m := e.symm ⟨ω.window Q, hmem⟩
  have heq : measurablePointConfigEnum Q m ω = x.1 := by
    simp [measurablePointConfigEnum, decodeFinConfig, hmem, e, x]
  rw [heq]
  refine ⟨injective_of_mem_sortedTuples x.2, ?_⟩
  have hpts : (sortedTupleEncode (S := S) m x).pts = (ω.window Q).pts :=
    congrArg PointConfig.pts (congrArg Subtype.val (e.apply_symm_apply ⟨ω.window Q, hmem⟩))
  exact hpts.trans (PointConfig.pts_window Q ω)

/-- General measurability transfer: any function `F : PointConfig S → α` depending on `ω` through a
bounded Borel window `Q` via measurable cardinality-indexed functions on bijective enumerations is
measurable. -/
theorem measurable_of_finGraphInvariant [Nonempty S] {Q : Set S} (hQb : IsBounded Q)
    (hQm : MeasurableSet Q) {α : Type*} [MeasurableSpace α] {F : PointConfig S → α}
    (hF : ∀ m : ℕ, ∃ f : (Fin m → S) → α, Measurable f ∧
      ∀ (ω : PointConfig S) (x : Fin m → S),
        (ω.pts ∩ Q).ncard = m → Function.Injective x → Set.range x = ω.pts ∩ Q → F ω = f x) :
    Measurable F := by
  choose f hf_meas hf_eq using hF
  intro s hs
  have hpre : F ⁻¹' s =
      ⋃ m : ℕ, {ω : PointConfig S | (ω.pts ∩ Q).ncard = m} ∩
        ((f m ∘ measurablePointConfigEnum Q m) ⁻¹' s) := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq, Function.comp_apply]
    constructor
    · intro hω
      refine ⟨(ω.pts ∩ Q).ncard, rfl, ?_⟩
      have hbij := measurablePointConfigEnum_bijective (ω.finite_inter hQb) rfl
      rwa [← hf_eq _ ω _ rfl hbij.1 hbij.2]
    · rintro ⟨m, hm, hfm⟩
      have hbij := measurablePointConfigEnum_bijective (ω.finite_inter hQb) hm
      rwa [hf_eq m ω _ hm hbij.1 hbij.2]
  rw [hpre]
  refine MeasurableSet.iUnion fun m ↦ ?_
  exact ((measurable_ncard_inter_of_isBounded hQb hQm) (measurableSet_singleton m)).inter
    (((hf_meas m).comp (measurable_measurablePointConfigEnum hQm m)) hs)

/-- Set version of `measurable_of_finGraphInvariant`. -/
theorem measurableSet_of_finGraphInvariant [Nonempty S] {Q : Set S} (hQb : IsBounded Q)
    (hQm : MeasurableSet Q) {P : PointConfig S → Prop}
    (hP : ∀ m : ℕ, ∃ A : Set (Fin m → S), MeasurableSet A ∧
      ∀ (ω : PointConfig S) (x : Fin m → S),
        (ω.pts ∩ Q).ncard = m → Function.Injective x → Set.range x = ω.pts ∩ Q → (P ω ↔ x ∈ A)) :
    MeasurableSet {ω : PointConfig S | P ω} := by
  classical
  have hmeas : Measurable (fun ω : PointConfig S ↦ if P ω then (1 : ℕ) else 0) := by
    refine measurable_of_finGraphInvariant hQb hQm fun m ↦ ?_
    obtain ⟨A, hAm, hAeq⟩ := hP m
    refine ⟨fun x ↦ if x ∈ A then (1 : ℕ) else 0,
      Measurable.ite hAm measurable_const measurable_const, fun ω x hcard hinj hrange ↦ ?_⟩
    simp [hAeq ω x hcard hinj hrange]
  have heq : {ω : PointConfig S | P ω} =
      (fun ω : PointConfig S ↦ if P ω then (1 : ℕ) else 0) ⁻¹' {1} := by
    ext ω
    by_cases h : P ω <;> simp [h]
  rw [heq]
  exact hmeas (measurableSet_singleton 1)

end GeneralProperBorel

/-- Measurable enumeration of points of `ω : PointConfig (EuclideanSpace ℝ (Fin d))` inside a
window `Q`. -/
noncomputable def measurableBoxEnum {d : ℕ} (Q : Set (EuclideanSpace ℝ (Fin d))) (m : ℕ) :
    PointConfig (EuclideanSpace ℝ (Fin d)) → (Fin m → EuclideanSpace ℝ (Fin d)) :=
  measurablePointConfigEnum Q m

/-- `measurableBoxEnum Q m` is measurable for every Borel set `Q`. -/
theorem measurable_measurableBoxEnum {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQm : MeasurableSet Q) (m : ℕ) : Measurable (measurableBoxEnum Q m) :=
  measurable_measurablePointConfigEnum hQm m

/-- Whenever `Q` is bounded and `(ω.pts ∩ Q).ncard = m`, `measurableBoxEnum Q m ω` is an injective
enumeration of `ω.pts ∩ Q`. -/
theorem measurableBoxEnum_bijective {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQb : IsBounded Q) {m : ℕ} {ω : PointConfig (EuclideanSpace ℝ (Fin d))}
    (hcard : (ω.pts ∩ Q).ncard = m) :
    Function.Injective (measurableBoxEnum Q m ω) ∧
      Set.range (measurableBoxEnum Q m ω) = ω.pts ∩ Q :=
  measurablePointConfigEnum_bijective (ω.finite_inter hQb) hcard

/-- Measurability transfer on `PointConfig (EuclideanSpace ℝ (Fin d))` for a bounded Borel
window `Q`. -/
theorem measurable_of_finGraphInvariant_box {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQb : IsBounded Q) (hQm : MeasurableSet Q) {α : Type*} [MeasurableSpace α]
    {F : PointConfig (EuclideanSpace ℝ (Fin d)) → α}
    (hF : ∀ m : ℕ, ∃ f : (Fin m → EuclideanSpace ℝ (Fin d)) → α, Measurable f ∧
      ∀ (ω : PointConfig (EuclideanSpace ℝ (Fin d))) (x : Fin m → EuclideanSpace ℝ (Fin d)),
        (ω.pts ∩ Q).ncard = m → Function.Injective x → Set.range x = ω.pts ∩ Q → F ω = f x) :
    Measurable F :=
  measurable_of_finGraphInvariant hQb hQm hF

/-- Every point configuration on the compact flat torus `FlatTorus d` has a finite point set. -/
theorem torusConfig_pts_finite {d : ℕ} (ω : PointConfig (FlatTorus d)) : ω.pts.Finite := by
  simpa using ω.finite_inter (isCompact_univ.isBounded (α := FlatTorus d))

/-- Measurable enumeration of all points of `ω : PointConfig (FlatTorus d)`. -/
noncomputable def measurableTorusEnum (d m : ℕ) :
    PointConfig (FlatTorus d) → (Fin m → FlatTorus d) :=
  measurablePointConfigEnum (Set.univ : Set (FlatTorus d)) m

/-- `measurableTorusEnum d m` is measurable. -/
theorem measurable_measurableTorusEnum (d m : ℕ) : Measurable (measurableTorusEnum d m) :=
  measurable_measurablePointConfigEnum MeasurableSet.univ m

/-- Whenever `ω.pts.ncard = m`, `measurableTorusEnum d m ω` is an injective enumeration of
`ω.pts`. -/
theorem measurableTorusEnum_bijective {d m : ℕ} {ω : PointConfig (FlatTorus d)}
    (hcard : ω.pts.ncard = m) :
    Function.Injective (measurableTorusEnum d m ω) ∧
      Set.range (measurableTorusEnum d m ω) = ω.pts := by
  rw [measurableTorusEnum]
  simpa using measurablePointConfigEnum_bijective (Q := Set.univ)
    (by simpa using torusConfig_pts_finite ω) (by simpa using hcard)

/-- General measurability transfer on `PointConfig (FlatTorus d)`. -/
theorem measurable_of_finGraphInvariant_torus {d : ℕ} {α : Type*} [MeasurableSpace α]
    {F : PointConfig (FlatTorus d) → α}
    (hF : ∀ m : ℕ, ∃ f : (Fin m → FlatTorus d) → α, Measurable f ∧
      ∀ (ω : PointConfig (FlatTorus d)) (x : Fin m → FlatTorus d),
        ω.pts.ncard = m → Function.Injective x → Set.range x = ω.pts → F ω = f x) :
    Measurable F :=
  measurable_of_finGraphInvariant (Q := Set.univ) isCompact_univ.isBounded MeasurableSet.univ
    (fun m ↦ by
      obtain ⟨f, hfm, hfeq⟩ := hF m
      exact ⟨f, hfm, fun ω x hc hinj hr ↦ hfeq ω x (by simpa using hc) hinj (by simpa using hr)⟩)

/-- Set version of `measurable_of_finGraphInvariant_torus`. -/
theorem measurableSet_of_finGraphInvariant_torus {d : ℕ} {P : PointConfig (FlatTorus d) → Prop}
    (hP : ∀ m : ℕ, ∃ A : Set (Fin m → FlatTorus d), MeasurableSet A ∧
      ∀ (ω : PointConfig (FlatTorus d)) (x : Fin m → FlatTorus d),
        ω.pts.ncard = m → Function.Injective x → Set.range x = ω.pts → (P ω ↔ x ∈ A)) :
    MeasurableSet {ω : PointConfig (FlatTorus d) | P ω} :=
  measurableSet_of_finGraphInvariant (Q := Set.univ) isCompact_univ.isBounded MeasurableSet.univ
    (fun m ↦ by
      obtain ⟨A, hAm, hAeq⟩ := hP m
      exact ⟨A, hAm, fun ω x hc hinj hr ↦ hAeq ω x (by simpa using hc) hinj (by simpa using hr)⟩)

/-- Every function of the finite geometric graph `SimpleGraph.geometricGraph x r` on `Fin m` is
Borel measurable in `x : Fin m → S`. -/
theorem measurable_geometricGraph_invariant {S : Type*} [MetricSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] {α : Type*} [MeasurableSpace α] (m : ℕ) (r : ℝ)
    (Φ : SimpleGraph (Fin m) → α) :
    Measurable fun x : Fin m → S ↦ Φ (SimpleGraph.geometricGraph x r) := by
  classical
  have hfiber (G : SimpleGraph (Fin m)) :
      MeasurableSet {x : Fin m → S | SimpleGraph.geometricGraph x r = G} := by
    have heq : {x : Fin m → S | SimpleGraph.geometricGraph x r = G} =
        ⋂ (i : Fin m) (j : Fin m),
          if i = j then Set.univ
          else if G.Adj i j then {x : Fin m → S | dist (x i) (x j) ≤ r}
          else {x : Fin m → S | r < dist (x i) (x j)} := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter]
      constructor
      · intro hG i j
        by_cases hij : i = j
        · simp [hij]
        · simp only [hij, ↓reduceIte]
          by_cases hadj : G.Adj i j
          · simp only [hadj, ↓reduceIte, mem_ofPred_eq]
            rw [← hG, SimpleGraph.geometricGraph_adj] at hadj
            exact hadj.2
          · simp only [hadj, ↓reduceIte, mem_ofPred_eq]
            rw [← hG, SimpleGraph.geometricGraph_adj] at hadj
            push Not at hadj
            exact hadj hij
      · intro hall
        ext i j
        have hij := hall i j
        by_cases he : i = j
        · subst he
          simp
        · simp only [he, ↓reduceIte] at hij
          by_cases hadj : G.Adj i j
          · simp only [hadj, ↓reduceIte, mem_ofPred_eq] at hij
            simp [SimpleGraph.geometricGraph_adj, he, hadj, hij]
          · simp only [hadj, ↓reduceIte, mem_ofPred_eq] at hij
            simp [SimpleGraph.geometricGraph_adj, he, hadj, not_le.mpr hij]
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    split_ifs
    · exact MeasurableSet.univ
    · exact measurableSet_le
        (measurable_dist.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j)))
        measurable_const
    · exact measurableSet_lt measurable_const
        (measurable_dist.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j)))
  intro s _
  have hpre : (fun x : Fin m → S ↦ Φ (SimpleGraph.geometricGraph x r)) ⁻¹' s =
      ⋃ G : SimpleGraph (Fin m),
        if Φ G ∈ s then {x : Fin m → S | SimpleGraph.geometricGraph x r = G} else ∅ := by
    ext x
    simp only [mem_preimage, mem_iUnion]
    constructor
    · intro hx
      exact ⟨SimpleGraph.geometricGraph x r, by simp [hx]⟩
    · rintro ⟨G, hG⟩
      by_cases hGs : Φ G ∈ s
      · simp only [hGs, ↓reduceIte, mem_ofPred_eq] at hG
        rwa [hG]
      · simp [hGs] at hG
  rw [hpre]
  refine MeasurableSet.iUnion fun G ↦ ?_
  split_ifs
  · exact hfiber G
  · exact MeasurableSet.empty

/-- Every graph predicate on `SimpleGraph.geometricGraph x r` defines a Borel measurable subset of
`Fin m → S`. -/
theorem measurableSet_geometricGraph_invariant {S : Type*} [MetricSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] (m : ℕ) (r : ℝ)
    (P : SimpleGraph (Fin m) → Prop) :
    MeasurableSet {x : Fin m → S | P (SimpleGraph.geometricGraph x r)} := by
  classical
  have hmeas :=
    measurable_geometricGraph_invariant (S := S) m r (fun G ↦ if P G then (1 : ℕ) else 0)
  have heq : {x : Fin m → S | P (SimpleGraph.geometricGraph x r)} =
      (fun x : Fin m → S ↦ if P (SimpleGraph.geometricGraph x r) then (1 : ℕ) else 0) ⁻¹' {1} := by
    ext x
    by_cases h : P (SimpleGraph.geometricGraph x r) <;> simp [h]
  rw [heq]
  exact hmeas (measurableSet_singleton 1)

/-- Graph isomorphism between `SimpleGraph.geometricGraph x r` and `gilbertConfigGraph r ω`
induced by a bijective enumeration `x : Fin m → S` of `ω.pts`. -/
private noncomputable def geometricGraphIsoGilbert {S : Type*} [PseudoMetricSpace S] {m : ℕ}
    {ω : PointConfig S} {x : Fin m → S} (hinj : Function.Injective x) (hrange : Set.range x = ω.pts)
    (r : ℝ) : SimpleGraph.geometricGraph x r ≃g gilbertConfigGraph r ω := by
  have hinv_ex (u : ω.pts) : ∃ i : Fin m, x i = u.1 := mem_range.mp (hrange.symm ▸ u.2)
  let e : Fin m ≃ ω.pts :=
    { toFun := fun i ↦ ⟨x i, hrange ▸ mem_range_self i⟩
      invFun := fun u ↦ (hinv_ex u).choose
      left_inv := fun i ↦ hinj (hinv_ex ⟨x i, hrange ▸ mem_range_self i⟩).choose_spec
      right_inv := fun u ↦ Subtype.ext (hinv_ex u).choose_spec }
  refine ⟨e, ?_⟩
  intro i j
  rw [gilbertConfigGraph_adj_iff, SimpleGraph.geometricGraph_adj]
  exact and_congr_left' e.injective.ne_iff

/-- Number of connected components of `gilbertConfigGraph r ω` of cardinality `k` on
`FlatTorus d`. -/
noncomputable def torusNumComponents {d : ℕ} (r : ℝ) (k : ℕ) (ω : PointConfig (FlatTorus d)) : ℕ :=
  {C : (gilbertConfigGraph r ω).ConnectedComponent | C.supp.ncard = k}.ncard

/-- Definitional formula for `torusNumComponents`. -/
theorem torusNumComponents_def {d : ℕ} (r : ℝ) (k : ℕ) (ω : PointConfig (FlatTorus d)) :
    torusNumComponents r k ω =
      {C : (gilbertConfigGraph r ω).ConnectedComponent | C.supp.ncard = k}.ncard := by
  rfl

/-- Graph isomorphism preserves the count of connected components satisfying a cardinality
predicate. -/
private lemma ncard_connectedComponent_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (p : ℕ → Prop) :
    {C : G.ConnectedComponent | p C.supp.ncard}.ncard =
      {C : H.ConnectedComponent | p C.supp.ncard}.ncard := by
  let eC : G.ConnectedComponent ≃ H.ConnectedComponent := e.connectedComponentEquiv
  have hsupp (C : G.ConnectedComponent) : (eC C).supp = e '' C.supp := by
    induction C using SimpleGraph.ConnectedComponent.ind with
    | h v =>
      ext w
      simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, mem_image]
      constructor
      · intro hw
        refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
        have h1 : eC (G.connectedComponentMk (e.symm w)) = eC (G.connectedComponentMk v) := by
          simpa [eC] using hw
        exact eC.injective h1
      · rintro ⟨u, hu, rfl⟩
        simpa [eC] using congrArg eC hu
  have himg : eC '' {C : G.ConnectedComponent | p C.supp.ncard} =
      {C : H.ConnectedComponent | p C.supp.ncard} := by
    ext D
    simp only [mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨C, hC, rfl⟩
      rw [hsupp C, e.injective.injOn.ncard_image]
      exact hC
    · intro hD
      refine ⟨eC.symm D, ?_, eC.apply_symm_apply D⟩
      have h1 : (eC (eC.symm D)).supp.ncard = (eC.symm D).supp.ncard := by
        rw [hsupp, e.injective.injOn.ncard_image]
      rw [eC.apply_symm_apply] at h1
      rwa [← h1]
  rw [← himg, eC.injective.injOn.ncard_image]

/-- Measurability of `{ω : PointConfig (FlatTorus d) | (gilbertConfigGraph r ω).Connected}`. -/
theorem measurable_torusGraph_connected (d : ℕ) (r : ℝ) :
    MeasurableSet {ω : PointConfig (FlatTorus d) | (gilbertConfigGraph r ω).Connected} := by
  refine measurableSet_of_finGraphInvariant_torus fun m ↦ ?_
  refine ⟨{x : Fin m → FlatTorus d | (SimpleGraph.geometricGraph x r).Connected},
    measurableSet_geometricGraph_invariant m r SimpleGraph.Connected, fun ω x _ hinj hrange ↦ ?_⟩
  let iso := geometricGraphIsoGilbert hinj hrange r
  exact ⟨fun h ↦ iso.symm.connected_iff.mp h, fun h ↦ iso.connected_iff.mp h⟩

/-- Measurability of `torusNumComponents r k` on `PointConfig (FlatTorus d)`. -/
theorem measurable_torusNumComponents (d : ℕ) (r : ℝ) (k : ℕ) :
    Measurable (torusNumComponents (d := d) r k) := by
  refine measurable_of_finGraphInvariant_torus fun m ↦ ?_
  refine ⟨fun x ↦
      {C : (SimpleGraph.geometricGraph x r).ConnectedComponent | C.supp.ncard = k}.ncard,
    measurable_geometricGraph_invariant m r
      (fun G ↦ {C : G.ConnectedComponent | C.supp.ncard = k}.ncard),
    fun ω x _ hinj hrange ↦ ?_⟩
  exact (ncard_connectedComponent_congr (geometricGraphIsoGilbert hinj hrange r) (· = k)).symm

/-- Pairwise torus distance edge-weight function on a finite torus configuration `ω`. -/
noncomputable def torusDistWeight {d : ℕ} (ω : PointConfig (FlatTorus d)) : Sym2 ω.pts → ℝ≥0 :=
  Sym2.lift ⟨fun u v ↦ ⟨dist u.1 v.1, dist_nonneg⟩,
    fun u v ↦ Subtype.ext (dist_comm u.1 v.1)⟩

/-- Evaluation of `torusDistWeight` on `s(u, v)`. -/
@[simp]
theorem torusDistWeight_mk {d : ℕ} (ω : PointConfig (FlatTorus d)) (u v : ω.pts) :
    (torusDistWeight ω s(u, v) : ℝ) = dist u.1 v.1 := by
  rfl

/-- The $k$-cluster sublevel graph $\mathcal{G}^{(k)}_r$ of the complete distance-weighted graph
on `ω : PointConfig (FlatTorus d)` at radius `r : ℝ≥0`. -/
noncomputable def torusKClusterGraph {d : ℕ} (r : ℝ≥0) (k : ℕ) (ω : PointConfig (FlatTorus d)) :
    SimpleGraph {v : ω.pts //
      @kClusterFiltration ω.pts (torusConfig_pts_finite ω).fintype ⊤
        (torusDistWeight ω) k (.inl v) ≤ (r : WithTop ℝ≥0)} :=
  @filtrationSublevel ω.pts ⊤
    (@kClusterFiltration ω.pts (torusConfig_pts_finite ω).fintype ⊤ (torusDistWeight ω) k) r

private lemma walk_lift_to_kCluster {d : ℕ} {r : ℝ≥0} {k : ℕ} {ω : PointConfig (FlatTorus d)}
    (hact : ∀ v : ω.pts,
      (@kClusterFiltration ω.pts (torusConfig_pts_finite ω).fintype ⊤
        (torusDistWeight ω) k (.inl v) ≤ (r : WithTop ℝ≥0)) ↔
        k ≤ ((gilbertConfigGraph (r : ℝ) ω).connectedComponentMk v).supp.ncard)
    (hadj : ∀ u v : {v : ω.pts //
      @kClusterFiltration ω.pts (torusConfig_pts_finite ω).fintype ⊤
        (torusDistWeight ω) k (.inl v) ≤ (r : WithTop ℝ≥0)},
      (torusKClusterGraph r k ω).Adj u v ↔ (gilbertConfigGraph (r : ℝ) ω).Adj u.1 v.1)
    {a b : ω.pts} (w : (gilbertConfigGraph (r : ℝ) ω).Walk a b)
    (ha : @kClusterFiltration ω.pts (torusConfig_pts_finite ω).fintype ⊤
      (torusDistWeight ω) k (.inl a) ≤ (r : WithTop ℝ≥0))
    (hb : @kClusterFiltration ω.pts (torusConfig_pts_finite ω).fintype ⊤
      (torusDistWeight ω) k (.inl b) ≤ (r : WithTop ℝ≥0)) :
    (torusKClusterGraph r k ω).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a₁ a₂ b₁ h₁₂ w' ih =>
    have ha₂ : @kClusterFiltration ω.pts (torusConfig_pts_finite ω).fintype ⊤
        (torusDistWeight ω) k (.inl a₂) ≤ (r : WithTop ℝ≥0) := by
      rw [hact]
      have hcomp : (gilbertConfigGraph (r : ℝ) ω).connectedComponentMk a₂ =
          (gilbertConfigGraph (r : ℝ) ω).connectedComponentMk a₁ :=
        SimpleGraph.ConnectedComponent.eq.mpr h₁₂.symm.reachable
      rw [hcomp]
      exact (hact a₁).mp ha
    exact ((hadj ⟨a₁, ha⟩ ⟨a₂, ha₂⟩).mpr h₁₂).reachable.trans (ih ha₂ hb)

/-- Exact graph-theoretic characterization: `torusKClusterGraph r k ω` is connected if and only if
`gilbertConfigGraph r ω` has exactly one connected component of size at least `k`. -/
theorem torusKClusterGraph_connected_iff {d : ℕ} (r : ℝ≥0) (k : ℕ)
    (ω : PointConfig (FlatTorus d)) :
    (torusKClusterGraph r k ω).Connected ↔
      {C : (gilbertConfigGraph (r : ℝ) ω).ConnectedComponent | k ≤ C.supp.ncard}.ncard = 1 := by
  let _inst : Fintype ω.pts := (torusConfig_pts_finite ω).fintype
  have hstd : standardSublevel (⊤ : SimpleGraph ω.pts) (torusDistWeight ω) r =
      gilbertConfigGraph (r : ℝ) ω := by
    ext u v
    simp only [standardSublevel_adj, SimpleGraph.top_adj, gilbertConfigGraph_adj_iff]
    exact and_congr_right fun _ ↦ NNReal.coe_le_coe.symm
  have hact (v : ω.pts) :
      kClusterFiltration (⊤ : SimpleGraph ω.pts) (torusDistWeight ω) k (.inl v) ≤
        (r : WithTop ℝ≥0) ↔
        k ≤ ((gilbertConfigGraph (r : ℝ) ω).connectedComponentMk v).supp.ncard := by
    rw [kClusterFiltration_inl, kClusterVertexTime_le_coe_iff, clusterSize_eq_ncard_supp, hstd]
  have hadj_iff (u v : {v : ω.pts //
      kClusterFiltration (⊤ : SimpleGraph ω.pts) (torusDistWeight ω) k (.inl v) ≤
        (r : WithTop ℝ≥0)}) :
      (torusKClusterGraph r k ω).Adj u v ↔ (gilbertConfigGraph (r : ℝ) ω).Adj u.1 v.1 := by
    simp only [torusKClusterGraph, filtrationSublevel_adj, SimpleGraph.top_adj,
      kClusterFiltration_inr, kClusterEdgeTime_mk_le_coe_iff, clusterSize_eq_ncard_supp,
      gilbertConfigGraph_adj_iff]
    rw [hstd]
    have hu := (hact u.1).mp u.2
    have hv := (hact v.1).mp v.2
    exact ⟨fun ⟨hne, _, _, hw⟩ ↦ ⟨hne, NNReal.coe_le_coe.mpr hw⟩,
      fun ⟨hne, hd⟩ ↦ ⟨hne, hu, hv, NNReal.coe_le_coe.mp hd⟩⟩
  have hreach_iff (u v : {v : ω.pts //
      kClusterFiltration (⊤ : SimpleGraph ω.pts) (torusDistWeight ω) k (.inl v) ≤
        (r : WithTop ℝ≥0)}) :
      (torusKClusterGraph r k ω).Reachable u v ↔
        (gilbertConfigGraph (r : ℝ) ω).Reachable u.1 v.1 := by
    constructor
    · rintro ⟨w⟩
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | cons h _ ih => exact ((hadj_iff _ _).mp h).reachable.trans ih
    · rintro ⟨w⟩
      exact walk_lift_to_kCluster hact hadj_iff w u.2 v.2
  rw [Set.ncard_eq_one]
  constructor
  · intro hconn
    obtain ⟨v₀⟩ := hconn.nonempty
    refine ⟨(gilbertConfigGraph (r : ℝ) ω).connectedComponentMk v₀.1, Set.ext fun C ↦ ?_⟩
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · intro hCk
      induction C using SimpleGraph.ConnectedComponent.ind with
      | h u =>
        have hu : kClusterFiltration (⊤ : SimpleGraph ω.pts) (torusDistWeight ω) k (.inl u) ≤
            (r : WithTop ℝ≥0) := (hact u).mpr hCk
        exact SimpleGraph.ConnectedComponent.eq.mpr
          ((hreach_iff ⟨u, hu⟩ v₀).mp (hconn.preconnected ⟨u, hu⟩ v₀))
    · rintro rfl
      exact (hact v₀.1).mp v₀.2
  · rintro ⟨C₀, hC₀⟩
    have hC₀_mem : k ≤ C₀.supp.ncard := by
      have hm : C₀ ∈ {C : (gilbertConfigGraph (r : ℝ) ω).ConnectedComponent | k ≤ C.supp.ncard} :=
        by rw [hC₀]; exact mem_singleton C₀
      exact hm
    induction C₀ using SimpleGraph.ConnectedComponent.ind with
    | h v₀ =>
      have hv₀ : kClusterFiltration (⊤ : SimpleGraph ω.pts) (torusDistWeight ω) k (.inl v₀) ≤
          (r : WithTop ℝ≥0) := (hact v₀).mpr hC₀_mem
      have : Nonempty {v : ω.pts //
          kClusterFiltration (⊤ : SimpleGraph ω.pts) (torusDistWeight ω) k (.inl v) ≤
            (r : WithTop ℝ≥0)} := ⟨⟨v₀, hv₀⟩⟩
      refine ⟨fun u v ↦ (hreach_iff u v).mpr ?_⟩
      have huC : (gilbertConfigGraph (r : ℝ) ω).connectedComponentMk u.1 =
          (gilbertConfigGraph (r : ℝ) ω).connectedComponentMk v₀ := by
        have hmem : (gilbertConfigGraph (r : ℝ) ω).connectedComponentMk u.1 ∈
            {C : (gilbertConfigGraph (r : ℝ) ω).ConnectedComponent | k ≤ C.supp.ncard} :=
          (hact u.1).mp u.2
        rw [hC₀] at hmem
        exact mem_singleton_iff.mp hmem
      have hvC : (gilbertConfigGraph (r : ℝ) ω).connectedComponentMk v.1 =
          (gilbertConfigGraph (r : ℝ) ω).connectedComponentMk v₀ := by
        have hmem : (gilbertConfigGraph (r : ℝ) ω).connectedComponentMk v.1 ∈
            {C : (gilbertConfigGraph (r : ℝ) ω).ConnectedComponent | k ≤ C.supp.ncard} :=
          (hact v.1).mp v.2
        rw [hC₀] at hmem
        exact mem_singleton_iff.mp hmem
      exact SimpleGraph.ConnectedComponent.eq.mp (huC.trans hvC.symm)

/-- Measurability of the $k$-cluster connectivity event on `FlatTorus d`. -/
theorem measurable_torus_kCluster_connected (d : ℕ) (r : ℝ≥0) (k : ℕ) :
    MeasurableSet {ω : PointConfig (FlatTorus d) | (torusKClusterGraph r k ω).Connected} := by
  refine measurableSet_of_finGraphInvariant_torus fun m ↦ ?_
  refine ⟨{x : Fin m → FlatTorus d |
      {C : (SimpleGraph.geometricGraph x (r : ℝ)).ConnectedComponent | k ≤ C.supp.ncard}.ncard = 1},
    measurableSet_geometricGraph_invariant m (r : ℝ)
      (fun G ↦ {C : G.ConnectedComponent | k ≤ C.supp.ncard}.ncard = 1),
    fun ω x _ hinj hrange ↦ ?_⟩
  rw [torusKClusterGraph_connected_iff]
  have hcongr :=
    ncard_connectedComponent_congr (geometricGraphIsoGilbert hinj hrange (r : ℝ)) (k ≤ ·)
  simp only [mem_ofPred_eq, hcongr]

end MeasurableEnumeration

end Papers.arxiv_2310_00350
