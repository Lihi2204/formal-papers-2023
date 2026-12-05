module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Pikhurko, "On the Limit of the
   Positive $\ell$-Degree Turán Problem", arXiv:2302.08123, https://arxiv.org/abs/2302.08123v1,
   DOI: https://doi.org/10.37236/11912. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.HypergraphonLimit
public import Papers.arxiv_2302_08123.Defs

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypergraphon `ℓ`-Degree, Minimum Positive `ℓ`-Degree, and Extremal Limit Sets

Formalizes the hypergraphon degree definitions and basic identities from Section 3 and Section 5
of Oleg Pikhurko, *On the Limit of the Positive $\ell$-Degree Turán Problem* (`arXiv:2302.08123`):

1. **Hypergraphon `ℓ`-degree (`hypergraphonSubDegree`)**: for `0 ≤ ℓ < k` and `x ∈ [0,1]^{r([ℓ])}`,
   `deg_W(x) := ∫ W(x_{r([k])}) dx_{r([k]) \ r([ℓ])}`.
2. **Step-hypergraphon degree formula (`hypergraphonSubDegree_toHypergraphon`)**: for a finite
   `k`-graph `G` on `Fin n`, `deg_{W^G}(x)` equals `deg_G({v_{i_1}, ..., v_{i_ℓ}}) (k - ℓ)! /
   n^{k - ℓ}` when `i_1, ..., i_ℓ` are pairwise distinct, and `0` otherwise.
3. **Minimum positive `ℓ`-degree (`hypergraphonMinPosCodegree`) and minimum `ℓ`-degree
   (`hypergraphonMinCodegree`)**: `δ_ℓ^+(W)` and `δ_ℓ(W)` defined as essential infima over
   `[0,1]^{r([ℓ])}`, together with `δ_ℓ^+(G) = ((k - ℓ)! / |V(G)|^{k - ℓ}) δ_ℓ^+(W^G)`.
4. **Almost-extremal limit classes (`IsHypergraphonFree`, `AlmostExtremalLimits`,
   `AlmostExtremalCodegreeLimits`)**: `ℱ`-freeness `t(F, W) = 0` for all `F ∈ ℱ`, `𝒲_ℓ^+(ℱ)`,
   and `𝒲_ℓ(ℱ)`.

## Main declarations

* `Papers.arxiv_2302_08123.hypergraphonSubDegree`
* `Papers.arxiv_2302_08123.hypergraphonMinPosCodegree`
* `Papers.arxiv_2302_08123.hypergraphonMinCodegree`
* `Papers.arxiv_2302_08123.IsHypergraphonFree`
* `Papers.arxiv_2302_08123.AlmostExtremalLimits`
* `Papers.arxiv_2302_08123.AlmostExtremalCodegreeLimits`

## Source correspondence

* `LimitPositiveCodegreeDensity.tex` (`arXiv:2302.08123`):
  - Section 3 (lines 361–396), eqs. (9)–(12): `hypergraphonSubDegree`,
    `hypergraphonSubDegree_toHypergraphon`, `hypergraphonMinPosCodegree`,
    `hypergraphonMinPosCodegree_toHypergraphon`, `IsHypergraphonFree`, `AlmostExtremalLimits`.
  - Section 5 (lines 646–652): `AlmostExtremalCodegreeLimits`, `hypergraphonMinCodegree`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set TauCeti TauCeti.UniformHypergraph UniformHypergraphon
open scoped ENNReal Topology

namespace Papers.arxiv_2302_08123

/-! ### Cube measures and coordinate extensions for hypergraphon `ℓ`-degree -/

section SubDegree

/-- Canonical product Lebesgue measure on `[0,1]^{r([ℓ])}`. -/
noncomputable abbrev rootCubeMeasure (ℓ : ℕ) : Measure (BoundedSubIdx (Fin ℓ) ℓ → ℝ) :=
  Measure.pi fun _ : BoundedSubIdx (Fin ℓ) ℓ ↦ unitIntervalMeasure

/-- Definitional unfolding of `rootCubeMeasure`. -/
lemma rootCubeMeasure_def (ℓ : ℕ) :
    rootCubeMeasure ℓ = Measure.pi fun _ : BoundedSubIdx (Fin ℓ) ℓ ↦ unitIntervalMeasure := rfl

/-- Canonical product Lebesgue measure on `[0,1]^{r_<([k])}`. -/
noncomputable abbrev edgeCubeMeasure (k : ℕ) : Measure (ProperSubIdx k → ℝ) :=
  Measure.pi fun _ : ProperSubIdx k ↦ unitIntervalMeasure

/-- Definitional unfolding of `edgeCubeMeasure`. -/
lemma edgeCubeMeasure_def (k : ℕ) :
    edgeCubeMeasure k = Measure.pi fun _ : ProperSubIdx k ↦ unitIntervalMeasure := rfl

/-- Embedding `r([ℓ])` into `r_<([k])` via `Fin.castLE` when `ℓ < k`. -/
def embedRootIdx {k ℓ : ℕ} (hℓk : ℓ < k) (T : BoundedSubIdx (Fin ℓ) ℓ) : ProperSubIdx k :=
  ⟨T.1.map ⟨Fin.castLE hℓk.le, Fin.castLE_injective hℓk.le⟩,
    by simp [T.2.1],
    by
      have h1 : #(T.1.map ⟨Fin.castLE hℓk.le, Fin.castLE_injective hℓk.le⟩) = #T.1 :=
        Finset.card_map _
      have h2 := T.2.2
      omega⟩

/-- Definitional unfolding of `embedRootIdx`. -/
lemma embedRootIdx_def {k ℓ : ℕ} (hℓk : ℓ < k) (T : BoundedSubIdx (Fin ℓ) ℓ) :
    (embedRootIdx hℓk T).1 = T.1.map ⟨Fin.castLE hℓk.le, Fin.castLE_injective hℓk.le⟩ := rfl

lemma embedRootIdx_injective {k ℓ : ℕ} (hℓk : ℓ < k) :
    Function.Injective (embedRootIdx hℓk) := by
  intro T₁ T₂ h
  apply Subtype.ext
  exact Finset.map_injective ⟨Fin.castLE hℓk.le, Fin.castLE_injective hℓk.le⟩
    (congrArg Subtype.val h)

/-- Extension `x_{r_<([k])}` of `x ∈ [0,1]^{r([ℓ])}` using `y ∈ [0,1]^{r_<([k])}` on all
coordinates outside `r([ℓ])`. -/
noncomputable def mergeRootCoord {k ℓ : ℕ} (hℓk : ℓ < k)
    (x : BoundedSubIdx (Fin ℓ) ℓ → ℝ) (y : ProperSubIdx k → ℝ) : ProperSubIdx k → ℝ :=
  fun S ↦
    if h : ∃ T : BoundedSubIdx (Fin ℓ) ℓ, embedRootIdx hℓk T = S then x (Classical.choose h)
    else y S

/-- Definitional unfolding of `mergeRootCoord`. -/
lemma mergeRootCoord_apply {k ℓ : ℕ} (hℓk : ℓ < k)
    (x : BoundedSubIdx (Fin ℓ) ℓ → ℝ) (y : ProperSubIdx k → ℝ) (S : ProperSubIdx k) :
    mergeRootCoord hℓk x y S =
      if h : ∃ T : BoundedSubIdx (Fin ℓ) ℓ, embedRootIdx hℓk T = S then x (Classical.choose h)
      else y S := rfl

lemma mergeRootCoord_embedRootIdx {k ℓ : ℕ} (hℓk : ℓ < k)
    (x : BoundedSubIdx (Fin ℓ) ℓ → ℝ) (y : ProperSubIdx k → ℝ) (T : BoundedSubIdx (Fin ℓ) ℓ) :
    mergeRootCoord hℓk x y (embedRootIdx hℓk T) = x T := by
  dsimp only [mergeRootCoord]
  split_ifs with h
  · rw [embedRootIdx_injective hℓk (Classical.choose_spec h)]
  · exact absurd ⟨T, rfl⟩ h

lemma measurable_mergeRootCoord {k ℓ : ℕ} (hℓk : ℓ < k) :
    Measurable (fun p : (BoundedSubIdx (Fin ℓ) ℓ → ℝ) × (ProperSubIdx k → ℝ) ↦
      mergeRootCoord hℓk p.1 p.2) := by
  refine measurable_pi_iff.mpr fun S ↦ ?_
  dsimp only [mergeRootCoord]
  split_ifs with h
  · exact (measurable_pi_apply (Classical.choose h)).comp measurable_fst
  · exact (measurable_pi_apply S).comp measurable_snd

/-- Restricting a finite i.i.d. product probability measure along an injective map of index types
is measure-preserving. -/
lemma measurePreserving_pi_comp_emb {α ι β : Type*} [Fintype α] [Fintype ι] [MeasurableSpace β]
    (ν : Measure β) [IsProbabilityMeasure ν] {emb : α → ι} (hemb : Function.Injective emb) :
    MeasurePreserving (fun (x : ι → β) (a : α) ↦ x (emb a))
      (Measure.pi fun _ : ι ↦ ν) (Measure.pi fun _ : α ↦ ν) := by
  classical
  have hmeas : Measurable (fun (x : ι → β) (a : α) ↦ x (emb a)) :=
    measurable_pi_iff.mpr fun a ↦ measurable_pi_apply (emb a)
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let sI : ι → Set β := fun i ↦
    if h : ∃ a : α, emb a = i then s (Classical.choose h) else Set.univ
  have hpre : (fun (x : ι → β) (a : α) ↦ x (emb a)) ⁻¹' Set.univ.pi s = Set.univ.pi sI := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, sI]
    constructor
    · intro hx i
      split_ifs with h
      · obtain ⟨a, rfl⟩ := h
        have hch : Classical.choose (⟨a, rfl⟩ : ∃ a', emb a' = emb a) = a :=
          hemb (Classical.choose_spec (⟨a, rfl⟩ : ∃ a', emb a' = emb a))
        rw [hch]
        exact hx a
      · trivial
    · intro hx a
      have ha := hx (emb a)
      have hex : ∃ a', emb a' = emb a := ⟨a, rfl⟩
      simp only [hex, ↓reduceDIte] at ha
      have hch : Classical.choose hex = a := hemb (Classical.choose_spec hex)
      rwa [hch] at ha
  rw [hpre, Measure.pi_pi _ sI]
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image emb))]
  · rw [Finset.prod_image fun a _ b _ h ↦ hemb h]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    have hex : ∃ a', emb a' = emb a := ⟨a, rfl⟩
    have hch : Classical.choose hex = a := hemb (Classical.choose_spec hex)
    simp [sI, hex, hch]
  · intro i _ hnot
    have hnot' : ¬ ∃ a, emb a = i := fun ⟨a, ha⟩ ↦
      hnot (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)
    simp [sI, hnot']

/-- The **`ℓ`-degree** `deg_W(x)` of `x ∈ [0,1]^{r([ℓ])}` in a `k`-hypergraphon `W` for
`0 ≤ ℓ < k`, defined as the average of `W` over all extensions `x_{r_<([k])}` of `x` (and `0`
for `ℓ ≥ k`). -/
noncomputable def hypergraphonSubDegree (k ℓ : ℕ) (W : Hypergraphon k)
    (x : BoundedSubIdx (Fin ℓ) ℓ → ℝ) : ℝ :=
  if hℓk : ℓ < k then
    ∫ y : ProperSubIdx k → ℝ, W (mergeRootCoord hℓk x y) ∂edgeCubeMeasure k
  else 0

/-- Definitional unfolding of `hypergraphonSubDegree`. -/
lemma hypergraphonSubDegree_def (k ℓ : ℕ) (W : Hypergraphon k)
    (x : BoundedSubIdx (Fin ℓ) ℓ → ℝ) :
    hypergraphonSubDegree k ℓ W x =
      if hℓk : ℓ < k then
        ∫ y : ProperSubIdx k → ℝ, W (mergeRootCoord hℓk x y) ∂edgeCubeMeasure k
      else 0 := rfl

lemma measurable_hypergraphonSubDegree (k ℓ : ℕ) (W : Hypergraphon k) :
    Measurable (hypergraphonSubDegree k ℓ W) := by
  change Measurable fun x ↦ hypergraphonSubDegree k ℓ W x
  simp_rw [hypergraphonSubDegree_def]
  split_ifs with hℓk
  · have hcomp : Measurable
        (fun p : (BoundedSubIdx (Fin ℓ) ℓ → ℝ) × (ProperSubIdx k → ℝ) ↦
          W (mergeRootCoord hℓk p.1 p.2)) :=
      W.measurable_toFun.comp (measurable_mergeRootCoord hℓk)
    exact hcomp.stronglyMeasurable.integral_prod_right'.measurable
  · exact measurable_const

lemma hypergraphonSubDegree_nonneg (k ℓ : ℕ) (W : Hypergraphon k)
    (x : BoundedSubIdx (Fin ℓ) ℓ → ℝ) :
    0 ≤ hypergraphonSubDegree k ℓ W x := by
  dsimp only [hypergraphonSubDegree]
  split_ifs with hℓk
  · exact integral_nonneg fun y ↦ W.nonneg _
  · exact le_rfl

lemma hypergraphonSubDegree_le_one (k ℓ : ℕ) (W : Hypergraphon k)
    (x : BoundedSubIdx (Fin ℓ) ℓ → ℝ) :
    hypergraphonSubDegree k ℓ W x ≤ 1 := by
  dsimp only [hypergraphonSubDegree]
  split_ifs with hℓk
  · calc ∫ y : ProperSubIdx k → ℝ, W (mergeRootCoord hℓk x y) ∂edgeCubeMeasure k
        ≤ ∫ _y : ProperSubIdx k → ℝ, (1 : ℝ) ∂edgeCubeMeasure k := by
          refine integral_mono_of_nonneg
            (Eventually.of_forall fun y ↦ W.nonneg _) (integrable_const (1 : ℝ))
            (Eventually.of_forall fun y ↦ W.le_one _)
      _ = 1 := by simp [edgeCubeMeasure]
  · exact zero_le_one

@[simp]
lemma hypergraphonSubDegree_zero (k ℓ : ℕ) (x : BoundedSubIdx (Fin ℓ) ℓ → ℝ) :
    hypergraphonSubDegree k ℓ (Hypergraphon.zero k) x = 0 := by
  dsimp only [hypergraphonSubDegree]
  split_ifs <;> simp [Hypergraphon.zero_apply]

end SubDegree

/-! ### Minimum positive `ℓ`-degree and minimum `ℓ`-degree of a hypergraphon -/

section MinCodegree

/-- Set of root tuples `x ∈ [0,1]^{r([ℓ])}` with positive `ℓ`-degree in `W`. -/
def posDegRootSet (k ℓ : ℕ) (W : Hypergraphon k) : Set (BoundedSubIdx (Fin ℓ) ℓ → ℝ) :=
  {x | 0 < hypergraphonSubDegree k ℓ W x}

/-- Definitional unfolding of `posDegRootSet`. -/
@[simp]
lemma mem_posDegRootSet_iff (k ℓ : ℕ) (W : Hypergraphon k) (x : BoundedSubIdx (Fin ℓ) ℓ → ℝ) :
    x ∈ posDegRootSet k ℓ W ↔ 0 < hypergraphonSubDegree k ℓ W x := Iff.rfl

/-- Definitional equality for `posDegRootSet`. -/
lemma posDegRootSet_def (k ℓ : ℕ) (W : Hypergraphon k) :
    posDegRootSet k ℓ W = {x | 0 < hypergraphonSubDegree k ℓ W x} := rfl

lemma measurableSet_posDegRootSet (k ℓ : ℕ) (W : Hypergraphon k) :
    MeasurableSet (posDegRootSet k ℓ W) :=
  (measurable_hypergraphonSubDegree k ℓ W) measurableSet_Ioi

/-- The **minimum positive `ℓ`-degree** `δ_ℓ^+(W)` of a `k`-hypergraphon `W`: the essential
infimum of `deg_W(x)` over `x ∈ [0,1]^{r([ℓ])}` with `deg_W(x) > 0`, and `0` if `deg_W(x) = 0`
almost everywhere. -/
noncomputable def hypergraphonMinPosCodegree (k ℓ : ℕ) (W : Hypergraphon k) : ℝ :=
  if rootCubeMeasure ℓ (posDegRootSet k ℓ W) = 0 then 0
  else sSup {c : ℝ | rootCubeMeasure ℓ
    {x | 0 < hypergraphonSubDegree k ℓ W x ∧ hypergraphonSubDegree k ℓ W x < c} = 0}

/-- Definitional unfolding of `hypergraphonMinPosCodegree`. -/
lemma hypergraphonMinPosCodegree_def (k ℓ : ℕ) (W : Hypergraphon k) :
    hypergraphonMinPosCodegree k ℓ W =
      if rootCubeMeasure ℓ (posDegRootSet k ℓ W) = 0 then 0
      else sSup {c : ℝ | rootCubeMeasure ℓ
        {x | 0 < hypergraphonSubDegree k ℓ W x ∧ hypergraphonSubDegree k ℓ W x < c} = 0} := rfl

lemma hypergraphonMinPosCodegree_bddAbove (k ℓ : ℕ) (W : Hypergraphon k)
    (hne : rootCubeMeasure ℓ (posDegRootSet k ℓ W) ≠ 0) :
    BddAbove {c : ℝ | rootCubeMeasure ℓ
      {x | 0 < hypergraphonSubDegree k ℓ W x ∧ hypergraphonSubDegree k ℓ W x < c} = 0} := by
  refine ⟨1, fun c hc ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  have heq : {x | 0 < hypergraphonSubDegree k ℓ W x ∧ hypergraphonSubDegree k ℓ W x < c} =
      posDegRootSet k ℓ W := by
    ext x
    simp only [posDegRootSet, Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro _
    exact (hypergraphonSubDegree_le_one k ℓ W x).trans_lt hgt
  dsimp only [Set.mem_ofPred_eq] at hc
  rw [heq] at hc
  exact hne hc

lemma hypergraphonMinPosCodegree_nonneg (k ℓ : ℕ) (W : Hypergraphon k) :
    0 ≤ hypergraphonMinPosCodegree k ℓ W := by
  dsimp only [hypergraphonMinPosCodegree]
  split_ifs with hzero
  · exact le_rfl
  · refine le_csSup (hypergraphonMinPosCodegree_bddAbove k ℓ W hzero) ?_
    have hemp : {x | 0 < hypergraphonSubDegree k ℓ W x ∧ hypergraphonSubDegree k ℓ W x < 0} =
        ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; intro h; linarith
    simp [hemp]

lemma hypergraphonMinPosCodegree_le_one (k ℓ : ℕ) (W : Hypergraphon k) :
    hypergraphonMinPosCodegree k ℓ W ≤ 1 := by
  dsimp only [hypergraphonMinPosCodegree]
  split_ifs with hzero
  · exact zero_le_one
  · refine csSup_le ?_ (fun c hc ↦ ?_)
    · refine ⟨0, ?_⟩
      have hemp : {x | 0 < hypergraphonSubDegree k ℓ W x ∧ hypergraphonSubDegree k ℓ W x < 0} =
          ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; intro h; linarith
      simp [hemp]
    · by_contra hgt
      push Not at hgt
      have heq : {x | 0 < hypergraphonSubDegree k ℓ W x ∧ hypergraphonSubDegree k ℓ W x < c} =
          posDegRootSet k ℓ W := by
        ext x
        simp only [posDegRootSet, Set.mem_ofPred_eq, and_iff_left_iff_imp]
        intro _
        exact (hypergraphonSubDegree_le_one k ℓ W x).trans_lt hgt
      dsimp only [Set.mem_ofPred_eq] at hc
      rw [heq] at hc
      exact hzero hc

@[simp]
lemma hypergraphonMinPosCodegree_zero (k ℓ : ℕ) :
    hypergraphonMinPosCodegree k ℓ (Hypergraphon.zero k) = 0 := by
  have hemp : posDegRootSet k ℓ (Hypergraphon.zero k) = ∅ := by
    ext x; simp [posDegRootSet]
  simp [hypergraphonMinPosCodegree, hemp]

/-- Almost everywhere on `[0,1]^{r([ℓ])}`, either `deg_W(x) = 0` or `δ_ℓ^+(W) ≤ deg_W(x)`. -/
lemma ae_hypergraphonMinPosCodegree_le (k ℓ : ℕ) (W : Hypergraphon k) :
    ∀ᵐ x ∂rootCubeMeasure ℓ,
      hypergraphonSubDegree k ℓ W x = 0 ∨
        hypergraphonMinPosCodegree k ℓ W ≤ hypergraphonSubDegree k ℓ W x := by
  by_cases hzero : rootCubeMeasure ℓ (posDegRootSet k ℓ W) = 0
  · filter_upwards [ae_iff.mpr (by
      have hcomp : {x | ¬ (hypergraphonSubDegree k ℓ W x = 0 ∨
          hypergraphonMinPosCodegree k ℓ W ≤ hypergraphonSubDegree k ℓ W x)} ⊆
          posDegRootSet k ℓ W := by
        intro x hx
        simp only [Set.mem_ofPred_eq, not_or] at hx
        exact lt_of_le_of_ne (hypergraphonSubDegree_nonneg k ℓ W x) (Ne.symm hx.1)
      exact measure_mono_null hcomp hzero)] with x hx
    exact hx
  · have hdef : hypergraphonMinPosCodegree k ℓ W =
        sSup {c : ℝ | rootCubeMeasure ℓ
          {x | 0 < hypergraphonSubDegree k ℓ W x ∧ hypergraphonSubDegree k ℓ W x < c} = 0} := by
      simp [hypergraphonMinPosCodegree, hzero]
    let S := {c : ℝ | rootCubeMeasure ℓ
      {x | 0 < hypergraphonSubDegree k ℓ W x ∧ hypergraphonSubDegree k ℓ W x < c} = 0}
    have hS_ne : S.Nonempty := ⟨0, by
      have hemp : {x | 0 < hypergraphonSubDegree k ℓ W x ∧ hypergraphonSubDegree k ℓ W x < 0} =
          ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; intro h; linarith
      dsimp only [S, Set.mem_ofPred_eq]; rw [hemp, measure_empty]⟩
    have hstep : ∀ m : ℕ, rootCubeMeasure ℓ
        {x | 0 < hypergraphonSubDegree k ℓ W x ∧
          hypergraphonSubDegree k ℓ W x <
            hypergraphonMinPosCodegree k ℓ W - 1 / ((m + 1 : ℕ) : ℝ)} =
        0 := fun m ↦ by
      have hlt : hypergraphonMinPosCodegree k ℓ W - 1 / ((m + 1 : ℕ) : ℝ) < sSup S := by
        rw [← hdef]
        have : (0 : ℝ) < 1 / ((m + 1 : ℕ) : ℝ) := by positivity
        linarith
      obtain ⟨c, hcS, hltc⟩ := exists_lt_of_lt_csSup hS_ne hlt
      refine measure_mono_null (fun x hx ↦ ?_) hcS
      exact ⟨hx.1, hx.2.trans hltc⟩
    have hunion : rootCubeMeasure ℓ
        {x | 0 < hypergraphonSubDegree k ℓ W x ∧
          hypergraphonSubDegree k ℓ W x < hypergraphonMinPosCodegree k ℓ W} = 0 := by
      have hsub : {x | 0 < hypergraphonSubDegree k ℓ W x ∧
            hypergraphonSubDegree k ℓ W x < hypergraphonMinPosCodegree k ℓ W} ⊆
          ⋃ m : ℕ, {x | 0 < hypergraphonSubDegree k ℓ W x ∧
            hypergraphonSubDegree k ℓ W x <
              hypergraphonMinPosCodegree k ℓ W - 1 / ((m + 1 : ℕ) : ℝ)} := by
        intro x hx
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
        obtain ⟨m, hm⟩ := exists_nat_gt (1 / (hypergraphonMinPosCodegree k ℓ W -
          hypergraphonSubDegree k ℓ W x))
        have hdiff : 0 < hypergraphonMinPosCodegree k ℓ W - hypergraphonSubDegree k ℓ W x := by
          linarith [hx.2]
        refine ⟨m, hx.1, ?_⟩
        have hm1 : 1 / ((m + 1 : ℕ) : ℝ) <
            hypergraphonMinPosCodegree k ℓ W - hypergraphonSubDegree k ℓ W x := by
          have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          rw [div_lt_iff₀ hm_pos]
          have h1 : 1 < (m : ℝ) *
              (hypergraphonMinPosCodegree k ℓ W - hypergraphonSubDegree k ℓ W x) :=
            (div_lt_iff₀ hdiff).mp hm
          push_cast
          nlinarith
        linarith
      exact measure_mono_null hsub (measure_iUnion_null hstep)
    filter_upwards [ae_iff.mpr (by
      have hsub : {x | ¬ (hypergraphonSubDegree k ℓ W x = 0 ∨
          hypergraphonMinPosCodegree k ℓ W ≤ hypergraphonSubDegree k ℓ W x)} ⊆
          {x | 0 < hypergraphonSubDegree k ℓ W x ∧
            hypergraphonSubDegree k ℓ W x < hypergraphonMinPosCodegree k ℓ W} := by
        intro x hx
        simp only [Set.mem_ofPred_eq, not_or, not_le] at hx ⊢
        exact ⟨lt_of_le_of_ne (hypergraphonSubDegree_nonneg k ℓ W x) (Ne.symm hx.1), hx.2⟩
      exact measure_mono_null hsub hunion)] with x hx
    exact hx

/-- When `deg_W(x) > 0` on a set of positive measure, for every `ε > 0`, the set of `x` with
`0 < deg_W(x) < δ_ℓ^+(W) + ε` has positive measure. -/
lemma measure_pos_hypergraphonSubDegree_lt (k ℓ : ℕ) (W : Hypergraphon k)
    (hpos : rootCubeMeasure ℓ (posDegRootSet k ℓ W) ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    0 < rootCubeMeasure ℓ
      {x | 0 < hypergraphonSubDegree k ℓ W x ∧
        hypergraphonSubDegree k ℓ W x < hypergraphonMinPosCodegree k ℓ W + ε} := by
  rw [pos_iff_ne_zero]
  intro hzero
  have hmem : hypergraphonMinPosCodegree k ℓ W + ε ∈
      {c : ℝ | rootCubeMeasure ℓ
        {x | 0 < hypergraphonSubDegree k ℓ W x ∧ hypergraphonSubDegree k ℓ W x < c} = 0} :=
    hzero
  have hle : hypergraphonMinPosCodegree k ℓ W + ε ≤ hypergraphonMinPosCodegree k ℓ W := by
    have hdef : hypergraphonMinPosCodegree k ℓ W =
        sSup {c : ℝ | rootCubeMeasure ℓ
          {x | 0 < hypergraphonSubDegree k ℓ W x ∧ hypergraphonSubDegree k ℓ W x < c} = 0} := by
      simp [hypergraphonMinPosCodegree, hpos]
    rw [hdef] at hmem ⊢
    exact le_csSup (hypergraphonMinPosCodegree_bddAbove k ℓ W hpos) hmem
  linarith

/-- The **minimum `ℓ`-degree** `δ_ℓ(W) := ess-inf_{x ∈ [0,1]^{r([ℓ])}} deg_W(x)` of a
`k`-hypergraphon `W` (Section 5). -/
noncomputable def hypergraphonMinCodegree (k ℓ : ℕ) (W : Hypergraphon k) : ℝ :=
  sSup {c : ℝ | rootCubeMeasure ℓ {x | hypergraphonSubDegree k ℓ W x < c} = 0}

/-- Definitional unfolding of `hypergraphonMinCodegree`. -/
lemma hypergraphonMinCodegree_def (k ℓ : ℕ) (W : Hypergraphon k) :
    hypergraphonMinCodegree k ℓ W =
      sSup {c : ℝ | rootCubeMeasure ℓ {x | hypergraphonSubDegree k ℓ W x < c} = 0} := rfl

lemma hypergraphonMinCodegree_bddAbove (k ℓ : ℕ) (W : Hypergraphon k) :
    BddAbove {c : ℝ | rootCubeMeasure ℓ {x | hypergraphonSubDegree k ℓ W x < c} = 0} := by
  refine ⟨1, fun c hc ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  have huniv : {x | hypergraphonSubDegree k ℓ W x < c} = Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact (hypergraphonSubDegree_le_one k ℓ W x).trans_lt hgt
  dsimp only [Set.mem_ofPred_eq] at hc
  rw [huniv] at hc
  simp [rootCubeMeasure] at hc

lemma hypergraphonMinCodegree_nonneg (k ℓ : ℕ) (W : Hypergraphon k) :
    0 ≤ hypergraphonMinCodegree k ℓ W := by
  refine le_csSup (hypergraphonMinCodegree_bddAbove k ℓ W) ?_
  have hemp : {x | hypergraphonSubDegree k ℓ W x < 0} = ∅ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact not_lt.mpr (hypergraphonSubDegree_nonneg k ℓ W x)
  simp [hemp]

lemma hypergraphonMinCodegree_le_one (k ℓ : ℕ) (W : Hypergraphon k) :
    hypergraphonMinCodegree k ℓ W ≤ 1 := by
  refine csSup_le ⟨0, ?_⟩ (fun c hc ↦ ?_)
  · have hemp : {x | hypergraphonSubDegree k ℓ W x < 0} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact not_lt.mpr (hypergraphonSubDegree_nonneg k ℓ W x)
    simp [hemp]
  · by_contra hgt
    push Not at hgt
    have huniv : {x | hypergraphonSubDegree k ℓ W x < c} = Set.univ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact (hypergraphonSubDegree_le_one k ℓ W x).trans_lt hgt
    dsimp only [Set.mem_ofPred_eq] at hc
    rw [huniv] at hc
    simp [rootCubeMeasure] at hc

lemma ae_hypergraphonMinCodegree_le (k ℓ : ℕ) (W : Hypergraphon k) :
    ∀ᵐ x ∂rootCubeMeasure ℓ, hypergraphonMinCodegree k ℓ W ≤ hypergraphonSubDegree k ℓ W x := by
  let S := {c : ℝ | rootCubeMeasure ℓ {x | hypergraphonSubDegree k ℓ W x < c} = 0}
  have hS_ne : S.Nonempty := ⟨0, by
    have hemp : {x | hypergraphonSubDegree k ℓ W x < 0} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact not_lt.mpr (hypergraphonSubDegree_nonneg k ℓ W x)
    dsimp only [S, Set.mem_ofPred_eq]; rw [hemp, measure_empty]⟩
  have hstep : ∀ m : ℕ, rootCubeMeasure ℓ
      {x | hypergraphonSubDegree k ℓ W x <
        hypergraphonMinCodegree k ℓ W - 1 / ((m + 1 : ℕ) : ℝ)} = 0 := fun m ↦ by
    have hlt : hypergraphonMinCodegree k ℓ W - 1 / ((m + 1 : ℕ) : ℝ) < sSup S := by
      change hypergraphonMinCodegree k ℓ W - 1 / ((m + 1 : ℕ) : ℝ) < hypergraphonMinCodegree k ℓ W
      have : (0 : ℝ) < 1 / ((m + 1 : ℕ) : ℝ) := by positivity
      linarith
    obtain ⟨c, hcS, hltc⟩ := exists_lt_of_lt_csSup hS_ne hlt
    exact measure_mono_null (fun _ hx ↦ hx.trans hltc) hcS
  have hunion : rootCubeMeasure ℓ
      {x | hypergraphonSubDegree k ℓ W x < hypergraphonMinCodegree k ℓ W} = 0 := by
    have hsub : {x | hypergraphonSubDegree k ℓ W x < hypergraphonMinCodegree k ℓ W} ⊆
        ⋃ m : ℕ, {x | hypergraphonSubDegree k ℓ W x <
          hypergraphonMinCodegree k ℓ W - 1 / ((m + 1 : ℕ) : ℝ)} := by
      intro x hx
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hx ⊢
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / (hypergraphonMinCodegree k ℓ W -
        hypergraphonSubDegree k ℓ W x))
      have hdiff : 0 < hypergraphonMinCodegree k ℓ W - hypergraphonSubDegree k ℓ W x := by
        linarith [hx]
      refine ⟨m, ?_⟩
      have hm1 : 1 / ((m + 1 : ℕ) : ℝ) <
          hypergraphonMinCodegree k ℓ W - hypergraphonSubDegree k ℓ W x := by
        have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        rw [div_lt_iff₀ hm_pos]
        have h1 : 1 < (m : ℝ) *
            (hypergraphonMinCodegree k ℓ W - hypergraphonSubDegree k ℓ W x) :=
          (div_lt_iff₀ hdiff).mp hm
        push_cast
        nlinarith
      linarith
    exact measure_mono_null hsub (measure_iUnion_null hstep)
  filter_upwards [ae_iff.mpr (by
    have heq : {x | ¬ (hypergraphonMinCodegree k ℓ W ≤ hypergraphonSubDegree k ℓ W x)} =
        {x | hypergraphonSubDegree k ℓ W x < hypergraphonMinCodegree k ℓ W} := by
      ext x; simp
    rw [heq]; exact hunion)] with x hx
  exact hx

lemma measure_pos_hypergraphonMinCodegree_lt (k ℓ : ℕ) (W : Hypergraphon k)
    {ε : ℝ} (hε : 0 < ε) :
    0 < rootCubeMeasure ℓ
      {x | hypergraphonSubDegree k ℓ W x < hypergraphonMinCodegree k ℓ W + ε} := by
  rw [pos_iff_ne_zero]
  intro hzero
  have hle : hypergraphonMinCodegree k ℓ W + ε ≤ hypergraphonMinCodegree k ℓ W :=
    le_csSup (hypergraphonMinCodegree_bddAbove k ℓ W) hzero
  linarith

end MinCodegree

/-! ### `ℱ`-free hypergraphons and almost-extremal limit classes -/

section ExtremalClasses

/-- A `k`-hypergraphon `W` is **`ℱ`-free** if `t(F, W) = 0` for every `F ∈ ℱ`. -/
def IsHypergraphonFree {k : ℕ}
    (ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))) (W : Hypergraphon k) : Prop :=
  ∀ F ∈ ℱ, W.homDensity F.2 = 0

/-- The set `𝒲_ℓ^+(ℱ)` of **almost extremal `k`-hypergraphon limits** for the positive
`ℓ`-degree Turán problem: hypergraphons `W` that are limits of some sequence `(G_m)_{m ≥ 0}` of
`ℱ`-free `k`-graphs with `|V(G_m)| → ∞` and
`δ_ℓ^+(G_m) / (|V(G_m)| - ℓ).choose (k - ℓ) → γ_ℓ^+(ℱ)`. -/
def AlmostExtremalLimits (k ℓ : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))) : Set (Hypergraphon k) :=
  {W | ∃ (n : ℕ → ℕ) (G : ∀ m, UniformHypergraph k (Fin (n m))),
    Tendsto n atTop atTop ∧
    (∀ m, (G m).IsFree ℱ) ∧
    TendstoGraphs G W ∧
    Tendsto (fun m : ℕ ↦ (minPosCodegree ℓ (G m) : ℝ) / ((n m - ℓ).choose (k - ℓ) : ℝ))
      atTop (𝓝 (posCodegreeDensity k ℓ ℱ))}

/-- The set `𝒲_ℓ(ℱ)` of **almost extremal `k`-hypergraphon limits** for the minimum
`ℓ`-degree Turán problem (Section 5, line 646). -/
def AlmostExtremalCodegreeLimits (k ℓ : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))) : Set (Hypergraphon k) :=
  {W | ∃ (n : ℕ → ℕ) (G : ∀ m, UniformHypergraph k (Fin (n m))),
    Tendsto n atTop atTop ∧
    (∀ m, (G m).IsFree ℱ) ∧
    TendstoGraphs G W ∧
    Tendsto (fun m : ℕ ↦ (minCodegree ℓ (G m) : ℝ) / ((n m - ℓ).choose (k - ℓ) : ℝ))
      atTop (𝓝 (codegreeDensity k ℓ ℱ))}

end ExtremalClasses

end Papers.arxiv_2302_08123
