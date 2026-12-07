module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Pikhurko, "On the Limit of the
   Positive $\ell$-Degree Turán Problem", arXiv:2302.08123, https://arxiv.org/abs/2302.08123v2,
   DOI: https://doi.org/10.37236/11912. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08123.SeqPermSample

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2302_08123.Concentration
import Papers.arxiv_2302_08123.KruskalKatonaBound

/-!
# Existence of the Positive `ℓ`-Degree Turán Density Limit (Proposition 1)

This module formalizes Section 2 (Claims 3 & 4 and Proposition 1) of Oleg Pikhurko,
*On the Limit of the Positive $\ell$-Degree Turán Problem* (`arXiv:2302.08123`), building on the
sequential random permutation sampling model in `Papers.arxiv_2302_08123.SeqPermSample`:

1. **Concentration claims (`claim_small_deg`, `claim_empty`)**: for `0 ≤ ℓ < k`, `0 < ε < γ`, and
   sufficiently large `n`, a uniformly random `n`-vertex induced subhypergraph `H` of a `k`-graph
   `G` on `N ≥ n` vertices with `δ_ℓ^+(G) ≥ (γ - ε / 2) * (N - ℓ).choose (k - ℓ)` has probability
   `< 1 / 2` of containing an `ℓ`-set with `0 < deg_L(H) ≤ ⌊(γ - ε) * (n - ℓ).choose (k - ℓ)⌋`
   and probability `< 1 / 2` of having no edges.
2. **Existence of the limit (`prop_lim_exists`)**: for every family `ℱ` of `k`-graphs and every
   `0 ≤ ℓ < k`, `co^+ex_ℓ(n, ℱ) / (n - ℓ).choose (k - ℓ) → γ_ℓ^+(ℱ)` as `n → ∞`.

## Main declarations

* `Papers.arxiv_2302_08123.claim_small_deg`, `Papers.arxiv_2302_08123.claim_empty`
* `Papers.arxiv_2302_08123.prop_lim_exists`

## Source correspondence

* `LimitPositiveCodegreeDensity.tex` (`arXiv:2302.08123`):
  - Section 2, Claim 3: `claim_small_deg`.
  - Section 2, Claim 4: `claim_empty`.
  - Section 1 & Section 2, Proposition 1: `prop_lim_exists`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.UniformHypergraph
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2302_08123

/-- Local discrete measurable space on `Equiv.Perm (Fin N)` for sequential sampling. -/
local instance instMeasurableSpacePermLE (N : ℕ) : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤
local instance instDiscreteMeasurableSpacePermLE (N : ℕ) :
    DiscreteMeasurableSpace (Equiv.Perm (Fin N)) := ⟨fun _ ↦ trivial⟩
/-- Local discrete measurable space on `Fin n ↪ Fin N` for sequential sampling. -/
local instance instMeasurableSpaceFinEmbedLE (n N : ℕ) : MeasurableSpace (Fin n ↪ Fin N) := ⊤
local instance instDiscreteMeasurableSpaceFinEmbedLE (n N : ℕ) :
    DiscreteMeasurableSpace (Fin n ↪ Fin N) := ⟨fun _ ↦ trivial⟩
/-- Local discrete measurable space on `Finset (Fin N)` for sequential sampling. -/
local instance instMeasurableSpaceFinsetFinLE (N : ℕ) : MeasurableSpace (Finset (Fin N)) := ⊤
local instance instDiscreteMeasurableSpaceFinsetFinLE (N : ℕ) :
    DiscreteMeasurableSpace (Finset (Fin N)) := ⟨fun _ ↦ trivial⟩

/-! ### Conditional distribution on the tail of sequential sampling -/

section TailConditioning

/-- Canonical initial `ℓ`-subset `{0, 1, ..., ℓ - 1}` of `Fin n`. -/
def initSegment (n ℓ : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i.1 < ℓ

lemma card_initSegment {n ℓ : ℕ} (hℓn : ℓ ≤ n) : #(initSegment n ℓ) = ℓ := by
  have hbij : #(initSegment n ℓ) = #(Finset.range ℓ) :=
    Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h) fun r hr ↦ ⟨⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) hℓn⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩
  rwa [Finset.card_range] at hbij

/-- Concatenate a head tuple of `ℓ` permutations and a tail tuple of `n - ℓ` permutations. -/
def joinPerm {n ℓ N : ℕ} (hℓn : ℓ ≤ n)
    (π₁ : Fin ℓ → Equiv.Perm (Fin N)) (π₂ : Fin (n - ℓ) → Equiv.Perm (Fin N))
    (i : Fin n) : Equiv.Perm (Fin N) :=
  if hi : i.1 < ℓ then π₁ ⟨i.1, hi⟩ else π₂ ⟨i.1 - ℓ, by omega⟩

lemma measurePreserving_joinPerm {n ℓ N : ℕ} (hℓn : ℓ ≤ n) :
    MeasurePreserving (fun p : (Fin ℓ → Equiv.Perm (Fin N)) × (Fin (n - ℓ) → Equiv.Perm (Fin N)) ↦
      joinPerm hℓn p.1 p.2)
      ((permPiMeasure ℓ N).prod (permPiMeasure (n - ℓ) N)) (permPiMeasure n N) := by
  classical
  let e : (Fin ℓ → Equiv.Perm (Fin N)) × (Fin (n - ℓ) → Equiv.Perm (Fin N)) ≃
      (Fin n → Equiv.Perm (Fin N)) :=
    { toFun := fun p ↦ joinPerm hℓn p.1 p.2
      invFun := fun π ↦ (fun i ↦ π ⟨i.1, lt_of_lt_of_le i.isLt hℓn⟩, fun j ↦ π ⟨ℓ + j.1, by omega⟩)
      left_inv := fun ⟨π₁, π₂⟩ ↦ Prod.ext
        (funext fun i ↦ by
          dsimp only [joinPerm]
          split_ifs with h
          · rfl
          · exact absurd i.isLt h)
        (funext fun i ↦ by
          dsimp only [joinPerm]
          split_ifs with h
          · omega
          · congr 2; omega)
      right_inv := fun π ↦ funext fun i ↦ by
        dsimp only [joinPerm]
        split_ifs with hi
        · rfl
        · congr 2; omega }
  refine ⟨Measurable.of_discrete, Measure.ext fun s _ ↦ ?_⟩
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    permPiMeasure_eq_uniformOfFinset, permPiMeasure_eq_uniformOfFinset,
    permPiMeasure_eq_uniformOfFinset]
  have hsingle : ∀ p : (Fin ℓ → Equiv.Perm (Fin N)) × (Fin (n - ℓ) → Equiv.Perm (Fin N)),
      ((Measure.uniformOfFinset (Finset.univ : Finset (Fin ℓ → Equiv.Perm (Fin N)))).prod
        (Measure.uniformOfFinset (Finset.univ : Finset (Fin (n - ℓ) → Equiv.Perm (Fin N))))) {p} =
      (Fintype.card (Fin n → Equiv.Perm (Fin N)) : ℝ≥0∞)⁻¹ := fun ⟨π₁, π₂⟩ ↦ by
    rw [show ({(π₁, π₂)} : Set _) = ({π₁} : Set _) ×ˢ ({π₂} : Set _) by ext ⟨x, y⟩; simp,
      Measure.prod_prod]
    simp only [Measure.uniformOfFinset_apply_singleton, Finset.mem_univ, ↓reduceIte,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    rw [← ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (by positivity)))
      (Or.inr (Nat.cast_ne_zero.mpr (by positivity)))]
    congr 1; norm_cast; rw [← pow_add, Nat.add_sub_of_le hℓn]
  conv_lhs => rw [show (fun p : (Fin ℓ → Equiv.Perm (Fin N)) ×
      (Fin (n - ℓ) → Equiv.Perm (Fin N)) ↦ joinPerm hℓn p.1 p.2) ⁻¹' s =
      ⋃ p ∈ Finset.univ.filter (fun p : (Fin ℓ → Equiv.Perm (Fin N)) ×
        (Fin (n - ℓ) → Equiv.Perm (Fin N)) ↦ joinPerm hℓn p.1 p.2 ∈ s), ({p} : Set _) by
      ext p; simp]
  rw [measure_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
    (fun _ _ ↦ MeasurableSet.of_discrete)]
  simp only [hsingle, Finset.sum_const, nsmul_eq_mul, Measure.uniformOfFinset_apply,
    Finset.card_univ, div_eq_mul_inv]
  congr 1; norm_cast; exact Finset.card_bij (fun p _ ↦ e p)
    (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
    (fun _ _ _ _ h ↦ e.injective h)
    fun π hπ ↦ ⟨e.symm π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change e (e.symm π) ∈ s; rw [e.apply_symm_apply]; exact (Finset.mem_filter.mp hπ).2⟩,
      e.apply_symm_apply π⟩

private lemma seqSampleAux_joinPerm_prefix {n ℓ N : ℕ} (hN : 0 < N) (hℓn : ℓ ≤ n)
    (π₁ : Fin ℓ → Equiv.Perm (Fin N)) (π₂ : Fin (n - ℓ) → Equiv.Perm (Fin N)) :
    seqSampleAux hN (extPermSeq (joinPerm hℓn π₁ π₂)) ℓ = seqSampleAux hN (extPermSeq π₁) ℓ := by
  have hind : ∀ m ≤ ℓ,
      seqSampleAux hN (extPermSeq (joinPerm hℓn π₁ π₂)) m = seqSampleAux hN (extPermSeq π₁) m := by
    intro m hm; induction m with
    | zero => rfl
    | succ m ih =>
        rw [seqSampleAux_succ, seqSampleAux_succ, ih (by omega)]
        simp [extPermSeq_apply, joinPerm, show m < ℓ by omega,
          lt_of_lt_of_le (show m < ℓ by omega) hℓn]
  exact hind ℓ le_rfl

lemma initSegment_map_seqSampleEmbed {n ℓ N : ℕ} (hN : 0 < N) (hℓn : ℓ ≤ n) (hnN : n ≤ N)
    (π₁ : Fin ℓ → Equiv.Perm (Fin N)) (π₂ : Fin (n - ℓ) → Equiv.Perm (Fin N)) :
    (initSegment n ℓ).map (seqSampleEmbed hnN (joinPerm hℓn π₁ π₂)) =
      (seqSampleAux hN (extPermSeq π₁) ℓ).1 := by
  rw [seqSampleAux_fst_eq_image]
  ext v; simp only [initSegment, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_range]
  refine ⟨fun ⟨i, hi, hEq⟩ ↦ ⟨i.1, hi,
    (congrFun (congrArg Prod.snd (seqSampleAux_joinPerm_prefix hN hℓn π₁ π₂)) i.1).symm.trans
      ((seqSampleAux_snd_eq_of_le hN (extPermSeq (joinPerm hℓn π₁ π₂)) hi hℓn).symm.trans
        hEq)⟩, ?_⟩
  rintro ⟨r, hr, hEq⟩; have hiLt : r < n := lt_of_lt_of_le hr hℓn
  refine ⟨⟨r, hiLt⟩, hr, ?_⟩
  change (seqSampleAux _ (extPermSeq (joinPerm hℓn π₁ π₂)) n).2 r = v
  exact (seqSampleAux_snd_eq_of_le _ _ hr hℓn).trans
    ((congrFun (congrArg Prod.snd (seqSampleAux_joinPerm_prefix hN hℓn π₁ π₂)) r).trans hEq)

lemma map_tail_sdiff_permPiMeasure {n ℓ N : ℕ} (hN : 0 < N) (hℓn : ℓ ≤ n) (hnN : n ≤ N)
    (π₁ : Fin ℓ → Equiv.Perm (Fin N)) :
    let A := (seqSampleAux hN (extPermSeq π₁) ℓ).1
    Measure.map
      (fun π₂ : Fin (n - ℓ) → Equiv.Perm (Fin N) ↦
        (Finset.univ \ initSegment n ℓ).map (seqSampleEmbed hnN (joinPerm hℓn π₁ π₂)))
      (permPiMeasure (n - ℓ) N) =
    Measure.uniformOfFinset ((Finset.univ \ A).powersetCard (n - ℓ)) := by
  intro A
  let tailSet : (Fin (n - ℓ) → Equiv.Perm (Fin N)) → Finset (Fin N) := fun π₂ ↦
    (Finset.univ \ initSegment n ℓ).map (seqSampleEmbed hnN (joinPerm hℓn π₁ π₂))
  have hA_card : #A = ℓ := card_seqSampleAux_fst hN (extPermSeq π₁) (hℓn.trans hnN)
  have htail_mem : ∀ π₂, tailSet π₂ ∈ (Finset.univ \ A).powersetCard (n - ℓ) := fun π₂ ↦
    Finset.mem_powersetCard.mpr ⟨fun v hv ↦ by
      rcases Finset.mem_map.mp hv with ⟨i, hi, rfl⟩
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hvA ↦ ?_⟩
      dsimp only [A] at hvA; rw [← initSegment_map_seqSampleEmbed hN hℓn hnN π₁ π₂] at hvA
      rcases Finset.mem_map.mp hvA with ⟨j, hj, hEq⟩
      exact (Finset.mem_sdiff.mp hi).2 ((seqSampleEmbed hnN _).injective hEq ▸ hj),
      by rw [Finset.card_map, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, card_initSegment hℓn]⟩
  have hequiv_fix : ∀ (τ : Equiv.Perm (Fin N)), (∀ a ∈ A, τ a = a) →
      ∀ π₂, tailSet (fun j ↦ τ * π₂ j) = (tailSet π₂).map τ.toEmbedding := by
    intro τ hτ π₂
    have hA_fix : A.map τ.toEmbedding = A := by
      ext v; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨a, ha, hEq⟩ ↦ hEq ▸ (hτ a ha).symm ▸ ha, fun hv ↦ ⟨v, hv, hτ v hv⟩⟩
    have hind : ∀ m, ℓ ≤ m → m ≤ n →
        (seqSampleAux hN (extPermSeq (joinPerm hℓn π₁ (fun j ↦ τ * π₂ j))) m).1 =
          (seqSampleAux hN (extPermSeq (joinPerm hℓn π₁ π₂)) m).1.map τ.toEmbedding := by
      intro m hlm hmn; induction m with
      | zero => simp [seqSampleAux_zero]
      | succ m ih =>
          rcases eq_or_lt_of_le hlm with rfl | hlt
          · rw [seqSampleAux_joinPerm_prefix, seqSampleAux_joinPerm_prefix, hA_fix]
          · rw [seqSampleAux_succ, seqSampleAux_succ]; dsimp only; rw [ih (by omega) (by omega)]
            have hstep_perm : extPermSeq (joinPerm hℓn π₁ (fun j ↦ τ * π₂ j)) m =
                  τ * extPermSeq (joinPerm hℓn π₁ π₂) m := by
              simp [extPermSeq_apply, joinPerm, show m < n by omega, show ¬ (m < ℓ) by omega]
            rw [hstep_perm, pickNext_equivariant]; ext v; simp
    have hfull := hind n hℓn le_rfl
    rw [← univ_map_seqSampleEmbed hN hnN, ← univ_map_seqSampleEmbed hN hnN] at hfull
    have hsplit_set : ∀ (φ : Fin n ↪ Fin N), (Finset.univ \ initSegment n ℓ).map φ =
          (Finset.univ.map φ) \ ((initSegment n ℓ).map φ) := fun φ ↦ by
      ext v; simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi, hEq⟩ ↦ ⟨⟨i, hEq⟩,
        fun ⟨j, hj, hEq'⟩ ↦ hi (φ.injective (hEq'.trans hEq.symm) ▸ hj)⟩,
        fun ⟨⟨i, hEq⟩, hnot⟩ ↦ ⟨i, fun hi ↦ hnot ⟨i, hi, hEq⟩, hEq⟩⟩
    dsimp only [tailSet]; rw [hsplit_set, hsplit_set, initSegment_map_seqSampleEmbed hN,
      initSegment_map_seqSampleEmbed hN, hfull]
    ext v; simp only [Finset.mem_sdiff, Finset.mem_map, Equiv.coe_toEmbedding]
    refine ⟨fun ⟨⟨u, hu, hEq⟩, hnotA⟩ ↦
        ⟨u, ⟨hu, fun huA ↦ hnotA (hEq ▸ (hτ u huA).symm ▸ huA)⟩, hEq⟩,
      fun ⟨u, ⟨hu1, huA⟩, hEq⟩ ↦ ⟨⟨u, hu1, hEq⟩, fun hτuA ↦ huA ?_⟩⟩
    have hτuA' : τ u ∈ A := hEq ▸ hτuA
    rw [← hA_fix] at hτuA'
    rcases Finset.mem_map.mp hτuA' with ⟨a, ha, hEq'⟩; exact τ.injective hEq' ▸ ha
  have hsub_le : n - ℓ ≤ #(Finset.univ \ A) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hA_card]; omega
  obtain ⟨U₀, hU₀sub, hU₀card⟩ := Finset.exists_subset_card_eq hsub_le
  rw [permPiMeasure_eq_uniformOfFinset]
  refine map_uniformOfFinset_of_const_fiber Finset.univ_nonempty
    ⟨U₀, Finset.mem_powersetCard.mpr ⟨hU₀sub, hU₀card⟩⟩ tailSet
    (fun π₂ _ ↦ htail_mem π₂) (fun U₁ hU₁ U₂ hU₂ ↦ ?_)
  obtain ⟨hU₁sub, hU₁card⟩ := Finset.mem_powersetCard.mp hU₁
  obtain ⟨hU₂sub, hU₂card⟩ := Finset.mem_powersetCard.mp hU₂
  obtain ⟨τ, hτ, hUmap⟩ := exists_perm_fixing_subset A U₁ U₂
    (Finset.disjoint_left.mpr fun a ha hu ↦ (Finset.mem_sdiff.mp (hU₁sub hu)).2 ha)
    (Finset.disjoint_left.mpr fun a ha hu ↦ (Finset.mem_sdiff.mp (hU₂sub hu)).2 ha) hU₁card hU₂card
  refine Finset.card_bij (fun π₂ _ j ↦ τ * π₂ j)
    (fun π₂ hπ₂ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [hequiv_fix τ hτ π₂, (Finset.mem_filter.mp hπ₂).2, hUmap]⟩)
    (fun _ _ _ _ hEq ↦ funext fun j ↦ mul_left_cancel (congrFun hEq j))
    (fun π₂' hπ₂' ↦ ⟨fun j ↦ τ⁻¹ * π₂' j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      funext fun j ↦ mul_inv_cancel_left τ (π₂' j)⟩)
  have heq := hequiv_fix τ hτ (fun j ↦ τ⁻¹ * π₂' j)
  have hcancel : (fun j ↦ τ * (τ⁻¹ * π₂' j)) = π₂' := funext fun j ↦ mul_inv_cancel_left τ (π₂' j)
  rw [hcancel, (Finset.mem_filter.mp hπ₂').2, ← hUmap] at heq
  exact Finset.map_injective τ.toEmbedding heq.symm

lemma integral_degGiven_uniformPowersetCard {k ℓ n N : ℕ} (hℓk : ℓ ≤ k) (hkn : k ≤ n) (hnN : n ≤ N)
    (G : UniformHypergraph k (Fin N)) (A : Finset (Fin N)) (hA : #A = ℓ) :
    (∫ U, (degGiven G A U : ℝ) ∂Measure.uniformOfFinset ((Finset.univ \ A).powersetCard (n - ℓ))) =
      (subDegree G A : ℝ) * (((n - ℓ).choose (k - ℓ) : ℕ) : ℝ) /
        (((N - ℓ).choose (k - ℓ) : ℕ) : ℝ) := by
  classical
  have hcomp_card : #(Finset.univ \ A) = N - ℓ := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hA]
  rw [integral_uniformOfFinset, Finset.card_powersetCard, hcomp_card]
  have hsum : (∑ U ∈ (Finset.univ \ A).powersetCard (n - ℓ), degGiven G A U) =
        subDegree G A * ((N - ℓ - (k - ℓ)).choose (n - ℓ - (k - ℓ))) := by
    have h1 : (∑ U ∈ (Finset.univ \ A).powersetCard (n - ℓ), degGiven G A U) =
        ∑ U ∈ (Finset.univ \ A).powersetCard (n - ℓ),
          ∑ e ∈ G.edges.filter (A ⊆ ·), if e \ A ⊆ U then 1 else 0 :=
      Finset.sum_congr rfl fun U _ ↦ by
        rw [degGiven_def, Finset.card_filter, Finset.sum_filter]
        exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp_all
    rw [h1, Finset.sum_comm]
    have h2 : ∀ e ∈ G.edges.filter (A ⊆ ·),
        (∑ U ∈ (Finset.univ \ A).powersetCard (n - ℓ), if e \ A ⊆ U then 1 else 0) =
          (N - ℓ - (k - ℓ)).choose (n - ℓ - (k - ℓ)) := by
      intro e he; rcases Finset.mem_filter.mp he with ⟨heG, hAe⟩; rw [← Finset.card_filter]
      have heA_sub : e \ A ⊆ Finset.univ \ A :=
        Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl
      have heA_card : #(e \ A) = k - ℓ := by
        rw [Finset.card_sdiff_of_subset hAe, G.edge_card e heG, hA]
      have hbij : #(((Finset.univ \ A).powersetCard (n - ℓ)).filter (e \ A ⊆ ·)) =
            #(((Finset.univ \ A) \ (e \ A)).powersetCard (n - ℓ - (k - ℓ))) :=
        Finset.card_bij (fun U _ ↦ U \ (e \ A)) (fun U hU ↦ by
            rcases Finset.mem_filter.mp hU with ⟨hUm, heAU⟩
            rcases Finset.mem_powersetCard.mp hUm with ⟨hUsub, hUcard⟩
            refine Finset.mem_powersetCard.mpr
              ⟨Finset.sdiff_subset_sdiff hUsub Finset.Subset.rfl, ?_⟩
            rw [Finset.card_sdiff_of_subset heAU, hUcard, heA_card]) (fun U₁ hU₁ U₂ hU₂ hEq ↦ by
            rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hU₁).2,
              ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hU₂).2, hEq]) (fun W hW ↦ by
            rcases Finset.mem_powersetCard.mp hW with ⟨hWsub, hWcard⟩
            have hdisj : Disjoint (e \ A) W :=
              Finset.disjoint_left.mpr fun x hxE hxW ↦ (Finset.mem_sdiff.mp (hWsub hxW)).2 hxE
            refine ⟨(e \ A) ∪ W, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
              ⟨Finset.union_subset heA_sub (hWsub.trans Finset.sdiff_subset), ?_⟩,
                Finset.subset_union_left⟩, Finset.union_sdiff_cancel_left hdisj⟩
            rw [Finset.card_union_of_disjoint hdisj, heA_card, hWcard,
              Nat.add_sub_of_le (by omega)])
      rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset heA_sub, hcomp_card, heA_card]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, subDegree_def]
  have hsum_cast : (∑ U ∈ (Finset.univ \ A).powersetCard (n - ℓ), (degGiven G A U : ℝ)) =
        (subDegree G A : ℝ) * (((N - ℓ - (k - ℓ)).choose (n - ℓ - (k - ℓ)) : ℕ) : ℝ) := by
    exact_mod_cast hsum
  have hbinom_cast : (((N - ℓ).choose (n - ℓ) : ℕ) : ℝ) * (((n - ℓ).choose (k - ℓ) : ℕ) : ℝ) =
        (((N - ℓ).choose (k - ℓ) : ℕ) : ℝ) *
          (((N - ℓ - (k - ℓ)).choose (n - ℓ - (k - ℓ)) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.choose_mul (by omega) : (N - ℓ).choose (n - ℓ) * (n - ℓ).choose (k - ℓ) =
        (N - ℓ).choose (k - ℓ) * (N - ℓ - (k - ℓ)).choose (n - ℓ - (k - ℓ)))
  rw [hsum_cast, div_eq_div_iff (by exact_mod_cast (Nat.choose_pos (by omega)).ne')
    (by exact_mod_cast (Nat.choose_pos (by omega)).ne')]
  linear_combination (subDegree G A : ℝ) * hbinom_cast.symm

end TailConditioning

/-! ### Claims 3 & 4 and Proposition 1 (`claim_small_deg`, `claim_empty`, `prop_lim_exists`) -/

section MainClaims

private lemma tendsto_choose_mul_exp_atTop {ℓ : ℕ} {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ ((n.choose ℓ : ℕ) : ℝ) * Real.exp (-c * (n : ℝ))) atTop (nhds 0) := by
  have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero ℓ).comp
    (Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop)).const_mul (c⁻¹ ^ ℓ)
  rw [mul_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun _ ↦ by positivity) (fun n ↦ ?_)
  have hchoose_le : ((n.choose ℓ : ℕ) : ℝ) ≤ (n : ℝ) ^ ℓ := by
    exact_mod_cast Nat.choose_le_pow n ℓ
  have hpow_eq : (n : ℝ) ^ ℓ = c⁻¹ ^ ℓ * (c * (n : ℝ)) ^ ℓ := by
    rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc.ne', one_pow, one_mul]
  dsimp only [Function.comp_apply]
  calc ((n.choose ℓ : ℕ) : ℝ) * Real.exp (-c * (n : ℝ))
      ≤ (n : ℝ) ^ ℓ * Real.exp (-(c * (n : ℝ))) := by
        rw [neg_mul]; exact mul_le_mul_of_nonneg_right hchoose_le (Real.exp_nonneg _)
    _ = c⁻¹ ^ ℓ * ((c * (n : ℝ)) ^ ℓ * Real.exp (-(c * (n : ℝ)))) := by rw [hpow_eq]; ring

private lemma one_sub_mul_le_pow_real {x : ℝ} (hx1 : x ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Nat.cast_succ, pow_succ]
      have hnonneg : 0 ≤ (m : ℝ) * x ^ 2 := by positivity
      have h1 : (1 - (m : ℝ) * x) * (1 - x) ≤ (1 - x) ^ m * (1 - x) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      nlinarith

/-- **Claim 3 (`\label{cl:SmallDeg}` in Pikhurko, `arXiv:2302.08123`)**: for `0 ≤ ℓ < k`,
`0 < ε < γ`, and sufficiently large `n`, for every `N ≥ n` and every `k`-graph `G` on `Fin N` with
`δ_ℓ^+(G) ≥ (γ - ε / 2) * (N - ℓ).choose (k - ℓ)`, the probability under uniform `φ : Fin n ↪ Fin N`
that some `ℓ`-subset `L ⊆ Fin n` satisfies `0 < deg_L(H) ≤ ⌊(γ - ε) * (n - ℓ).choose (k - ℓ)⌋`
for `H = inducedEmbed G φ` is strictly less than `1 / 2`. -/
theorem claim_small_deg {k ℓ : ℕ} (hℓk : ℓ < k) {γ ε : ℝ} (hε : 0 < ε) (hεγ : ε < γ) :
    ∀ᶠ n in atTop, ∀ (N : ℕ), n ≤ N → ∀ (G : UniformHypergraph k (Fin N)),
      (γ - ε / 2) * (((N - ℓ).choose (k - ℓ) : ℕ) : ℝ) ≤ (minPosCodegree ℓ G : ℝ) →
      (uniformEmbedMeasure n N).real {φ : Fin n ↪ Fin N | ∃ L : Finset (Fin n),
          #L = ℓ ∧ 0 < subDegree (inducedEmbed G φ) L ∧ subDegree (inducedEmbed G φ) L ≤
            Nat.floor ((γ - ε) * (((n - ℓ).choose (k - ℓ) : ℕ) : ℝ))} < 1 / 2 := by
  let c₁ : ℝ := ε ^ 2 / (4 * (k : ℝ) ^ 2)
  have hk_pos : 0 < k := by omega
  have hc₁ : 0 < c₁ := by positivity
  have hlim := ((tendsto_order.mp (tendsto_choose_mul_exp_atTop (ℓ := ℓ) hc₁)).2
    (1 / 2) (by norm_num))
  filter_upwards [hlim, eventually_ge_atTop (max (2 * ℓ + 1) (k + 1))] with n hn_exp hn_ge
  have h2ln : 2 * ℓ + 1 ≤ n := le_trans (le_max_left _ _) hn_ge
  have hkn : k + 1 ≤ n := le_trans (le_max_right _ _) hn_ge
  have hℓn : ℓ ≤ n := by omega
  intro N hnN G hdegG
  have hN_pos : 0 < N := by omega
  have : IsProbabilityMeasure (uniformEmbedMeasure n N) :=
    isProbabilityMeasure_uniformEmbedMeasure hnN
  let g : ℕ := Nat.floor ((γ - ε) * (((n - ℓ).choose (k - ℓ) : ℕ) : ℝ))
  let badL : Finset (Fin n) → Set (Fin n ↪ Fin N) := fun L ↦
    {φ | 0 < subDegree (inducedEmbed G φ) L ∧ subDegree (inducedEmbed G φ) L ≤ g}
  have hsymm_L : ∀ L : Finset (Fin n), #L = ℓ → (uniformEmbedMeasure n N).real (badL L) =
        (uniformEmbedMeasure n N).real (badL (initSegment n ℓ)) := by
    intro L hL
    obtain ⟨τ, _, hL_map⟩ := exists_perm_fixing_subset ∅ L (initSegment n ℓ)
      (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) hL (card_initSegment hℓn)
    have hL_iff : ∀ x : Fin n, x ∈ initSegment n ℓ ↔ ∃ u ∈ L, τ u = x := fun x ↦ by
      rw [← hL_map, Finset.mem_map, Equiv.coe_toEmbedding]
    have hdeg_eq : ∀ φ : Fin n ↪ Fin N, subDegree (inducedEmbed G (τ.toEmbedding.trans φ)) L =
          subDegree (inducedEmbed G φ) (initSegment n ℓ) := fun φ ↦ by
      rw [subDegree_inducedEmbed_eq_degGiven, subDegree_inducedEmbed_eq_degGiven]
      have h1 : L.map (τ.toEmbedding.trans φ) = (initSegment n ℓ).map φ := by
        rw [← hL_map]; ext v
        simp only [Finset.mem_map, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨a, ha, hEq⟩ ↦ ⟨τ a, ⟨a, ha, rfl⟩, hEq⟩,
          fun ⟨_, ⟨a, ha, rfl⟩, hEq⟩ ↦ ⟨a, ha, hEq⟩⟩
      have h2 : (Finset.univ \ L).map (τ.toEmbedding.trans φ) =
          (Finset.univ \ initSegment n ℓ).map φ := by
        ext v; simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
        refine ⟨fun ⟨u, huL, hEq⟩ ↦ ⟨τ u, fun hmem ↦ huL (by
            rcases (hL_iff (τ u)).mp hmem with ⟨w, hwL, hEq'⟩
            exact τ.injective hEq' ▸ hwL), hEq⟩,
          fun ⟨w, hnot, hEq⟩ ↦ ⟨τ.symm w, fun hwL ↦ hnot ((hL_iff w).mpr ⟨τ.symm w, hwL, by simp⟩),
            by simp [hEq]⟩⟩
      rw [h1, h2]
    have hbij_card : #((Finset.univ : Finset (Fin n ↪ Fin N)).filter (· ∈ badL (initSegment n ℓ))) =
          #((Finset.univ : Finset (Fin n ↪ Fin N)).filter (· ∈ badL L)) :=
      Finset.card_bij (fun φ _ ↦ τ.toEmbedding.trans φ)
        (fun φ hφ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hmem : φ ∈ badL (initSegment n ℓ) := (Finset.mem_filter.mp hφ).2
          dsimp only [badL, Set.mem_ofPred_eq] at hmem ⊢; rwa [hdeg_eq]⟩)
        (fun _ _ _ _ hEq ↦ DFunLike.ext _ _ fun i ↦ by
          simpa using DFunLike.congr_fun hEq (τ.symm i))
        fun ψ hψ ↦ ⟨τ.symm.toEmbedding.trans ψ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hmem : ψ ∈ badL L := (Finset.mem_filter.mp hψ).2
          dsimp only [badL, Set.mem_ofPred_eq] at hmem ⊢
          have hcomp : τ.toEmbedding.trans (τ.symm.toEmbedding.trans ψ) = ψ :=
            DFunLike.ext _ _ fun i ↦ by simp
          rw [← hcomp, hdeg_eq] at hmem; exact hmem⟩, DFunLike.ext _ _ fun i ↦ by simp⟩
    simp only [Measure.real, uniformEmbedMeasure_def, Measure.uniformOfFinset_apply,
      Finset.card_univ, ENNReal.toReal_div, ENNReal.toReal_natCast]
    congr 1; norm_cast; convert hbij_card.symm
  let ch_n : ℝ := ((n - ℓ).choose (k - ℓ) : ℕ)
  let ch_N : ℝ := ((N - ℓ).choose (k - ℓ) : ℕ)
  have hL₀_bound :
      (uniformEmbedMeasure n N).real (badL (initSegment n ℓ)) ≤ Real.exp (-c₁ * (n : ℝ)) := by
    rw [← map_seqSampleEmbed_permPiMeasure hnN]; dsimp only [Measure.real]
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    let E : Set (Fin n → Equiv.Perm (Fin N)) := seqSampleEmbed hnN ⁻¹' badL (initSegment n ℓ)
    rw [← (measurePreserving_joinPerm (N := N) hℓn).measure_preimage
        (MeasurableSet.of_discrete (s := E)).nullMeasurableSet,
      Measure.prod_apply MeasurableSet.of_discrete]
    have hfiber_le : ∀ π₁ : Fin ℓ → Equiv.Perm (Fin N),
        (permPiMeasure (n - ℓ) N) (Prod.mk π₁ ⁻¹' ((fun p ↦ joinPerm hℓn p.1 p.2) ⁻¹' E)) ≤
          ENNReal.ofReal (Real.exp (-c₁ * (n : ℝ))) := by
      intro π₁
      let A : Finset (Fin N) := (seqSampleAux hN_pos (extPermSeq π₁) ℓ).1
      have hA_card : #A = ℓ := card_seqSampleAux_fst hN_pos (extPermSeq π₁) (hℓn.trans hnN)
      by_cases hA_deg0 : subDegree G A = 0
      · have hemp : Prod.mk π₁ ⁻¹' ((fun p ↦ joinPerm hℓn p.1 p.2) ⁻¹' E) = ∅ := by
          ext π₂; simp only [Set.mem_preimage, E, badL, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false, not_and]
          intro _; exfalso
          have h0 := subDegree_inducedEmbed_eq_zero_of_subDegree_eq_zero
            (φ := seqSampleEmbed hnN (joinPerm hℓn π₁ π₂)) (L := initSegment n ℓ)
            (by rw [initSegment_map_seqSampleEmbed hN_pos]; exact hA_deg0)
          omega
        rw [hemp, measure_empty]; simp
      · have hA_deg_ge : (γ - ε / 2) * ch_N ≤ (subDegree G A : ℝ) := hdegG.trans
          (by exact_mod_cast minPosCodegree_le_subDegree hA_card (Nat.pos_of_ne_zero hA_deg0))
        let fTail : (Fin (n - ℓ) → Equiv.Perm (Fin N)) → ℝ := fun π₂ ↦
          (subDegree (inducedEmbed G (seqSampleEmbed hnN (joinPerm hℓn π₁ π₂)))
            (initSegment n ℓ) : ℝ)
        have hfTail_eq : ∀ π₂, fTail π₂ = (degGiven G A ((Finset.univ \ initSegment n ℓ).map
              (seqSampleEmbed hnN (joinPerm hℓn π₁ π₂))) : ℝ) := fun π₂ ↦ by
          dsimp only [fTail]
          rw [subDegree_inducedEmbed_eq_degGiven, initSegment_map_seqSampleEmbed hN_pos]
        have hfTail_bd : ∀ (j : Fin (n - ℓ)) (π₂ π₂' : Fin (n - ℓ) → Equiv.Perm (Fin N)),
            (∀ l, l ≠ j → π₂ l = π₂' l) →
              |fTail π₂ - fTail π₂'| ≤ (((n - ℓ - 1).choose (k - ℓ - 1) : ℕ) : ℝ) := by
          intro j π₂ π₂' hdiff; rw [hfTail_eq, hfTail_eq]
          have hjoin_diff : ∀ i ≠ (⟨ℓ + j.1, by omega⟩ : Fin n),
              joinPerm hℓn π₁ π₂ i = joinPerm hℓn π₁ π₂' i := fun i hi ↦ by
            dsimp only [joinPerm]; split_ifs with hil
            · rfl
            · refine hdiff ⟨i.1 - ℓ, by omega⟩ fun hEq ↦ hi ?_
              ext; dsimp only; have := congrArg Fin.val hEq; dsimp only at this; omega
          have hS_sdiff := seqSampleEmbed_step_sdiff hnN hjoin_diff
          have hB_sdiff : ∀ (ψ : Fin (n - ℓ) → Equiv.Perm (Fin N)),
              (Finset.univ \ initSegment n ℓ).map (seqSampleEmbed hnN (joinPerm hℓn π₁ ψ)) =
                (Finset.univ.map (seqSampleEmbed hnN (joinPerm hℓn π₁ ψ))) \ A := fun ψ ↦ by
            dsimp only [A]; rw [← initSegment_map_seqSampleEmbed hN_pos hℓn hnN π₁ ψ]
            ext v; simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and]
            exact ⟨fun ⟨i, hi, hEq⟩ ↦ ⟨⟨i, hEq⟩, fun ⟨m, hm, hEq'⟩ ↦
              hi ((seqSampleEmbed hnN _).injective (hEq'.trans hEq.symm) ▸ hm)⟩,
              fun ⟨⟨i, hEq⟩, hnot⟩ ↦ ⟨i, fun hi ↦ hnot ⟨i, hi, hEq⟩, hEq⟩⟩
          rw [hB_sdiff π₂, hB_sdiff π₂']
          have hcard : ∀ (ψ : Fin (n - ℓ) → Equiv.Perm (Fin N)),
              #(Finset.univ.map (seqSampleEmbed hnN (joinPerm hℓn π₁ ψ)) \ A) = n - ℓ := fun ψ ↦ by
            rw [← hB_sdiff, Finset.card_map, Finset.card_sdiff_of_subset (Finset.subset_univ _),
              Finset.card_univ, Fintype.card_fin, card_initSegment hℓn]
          have hsub : ∀ (ψ₁ ψ₂ : Fin (n - ℓ) → Equiv.Perm (Fin N)),
              ((Finset.univ.map (seqSampleEmbed hnN (joinPerm hℓn π₁ ψ₁))) \ A) \
                ((Finset.univ.map (seqSampleEmbed hnN (joinPerm hℓn π₁ ψ₂))) \ A) ⊆
              (Finset.univ.map (seqSampleEmbed hnN (joinPerm hℓn π₁ ψ₁))) \
                (Finset.univ.map (seqSampleEmbed hnN (joinPerm hℓn π₁ ψ₂))) := fun ψ₁ ψ₂ v hv ↦ by
            simp only [Finset.mem_sdiff] at hv ⊢; exact ⟨hv.1.1, fun h ↦ hv.2 ⟨h, hv.1.2⟩⟩
          have habs := abs_degGiven_sub_le G A _ _ ((hcard π₂').trans (hcard π₂).symm)
            ((Finset.card_le_card (hsub π₂ π₂')).trans hS_sdiff.1)
            ((Finset.card_le_card (hsub π₂' π₂)).trans hS_sdiff.2)
          rwa [hA_card, hcard π₂] at habs
        have hfTail_int : (γ - ε / 2) * ch_n ≤ ∫ π₂, fTail π₂ ∂permPiMeasure (n - ℓ) N := by
          have hmap_tail := map_tail_sdiff_permPiMeasure hN_pos hℓn hnN π₁
          dsimp only at hmap_tail
          rw [show (∫ π₂, fTail π₂ ∂permPiMeasure (n - ℓ) N) = ∫ U, (degGiven G A U : ℝ)
                ∂Measure.uniformOfFinset ((Finset.univ \ A).powersetCard (n - ℓ)) by
              rw [← hmap_tail, integral_map Measurable.of_discrete.aemeasurable
                  Measurable.of_discrete.aestronglyMeasurable]
              exact integral_congr_ae (Filter.Eventually.of_forall hfTail_eq),
            integral_degGiven_uniformPowersetCard hℓk.le (by omega) hnN G A hA_card,
            le_div_iff₀ (show (0 : ℝ) < ch_N by
              dsimp only [ch_N]; exact_mod_cast Nat.choose_pos (by omega))]
          calc (γ - ε / 2) * ch_n * ch_N = ((γ - ε / 2) * ch_N) * ch_n := by ring
            _ ≤ (subDegree G A : ℝ) * ch_n := mul_le_mul_of_nonneg_right hA_deg_ge (by positivity)
        have : IsProbabilityMeasure (uniformPermMeasure N) :=
          isProbabilityMeasure_uniformPermMeasure N
        let t : ℝ := (ε / 2) * ch_n
        have haz := azuma_bounded_diff_lower (uniformPermMeasure N) fTail Measurable.of_discrete
          (fun _ ↦ (((n - ℓ - 1).choose (k - ℓ - 1) : ℕ) : ℝ)) hfTail_bd (t := t) (by positivity)
        have hsub_event : Prod.mk π₁ ⁻¹' ((fun p ↦ joinPerm hℓn p.1 p.2) ⁻¹' E) ⊆
              {π₂ | fTail π₂ ≤ (∫ y, fTail y ∂permPiMeasure (n - ℓ) N) - t} := by
          intro π₂ hπ₂; simp only [Set.mem_preimage, E, badL, Set.mem_ofPred_eq] at hπ₂ ⊢
          have hg_le : (g : ℝ) ≤ (γ - ε) * ch_n :=
            Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg _))
          have hft_le : fTail π₂ ≤ (g : ℝ) := by dsimp only [fTail]; exact_mod_cast hπ₂.2
          dsimp only [t]; linarith
        have hmeas_le : (permPiMeasure (n - ℓ) N).real
              (Prod.mk π₁ ⁻¹' ((fun p ↦ joinPerm hℓn p.1 p.2) ⁻¹' E)) ≤
              Real.exp (-c₁ * (n : ℝ)) := by
          rw [permPiMeasure_def] at hsub_event ⊢
          refine (measureReal_mono hsub_event (measure_ne_top _ _)).trans
            (haz.trans (Real.exp_le_exp.mpr ?_))
          have hbinom_cast : ((n - ℓ : ℕ) : ℝ) * (((n - ℓ - 1).choose (k - ℓ - 1) : ℕ) : ℝ) =
                ch_n * ((k - ℓ : ℕ) : ℝ) := by
            dsimp only [ch_n]
            have hcm := Nat.choose_mul (n := n - ℓ) (k := k - ℓ) (s := 1) (by omega)
            exact_mod_cast (by simpa [Nat.choose_one_right, mul_comm] using hcm.symm :
              (n - ℓ) * (n - ℓ - 1).choose (k - ℓ - 1) = (n - ℓ).choose (k - ℓ) * (k - ℓ))
          have hnl_pos : (0 : ℝ) < ((n - ℓ : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - ℓ by omega)
          have hkl_pos : (0 : ℝ) < ((k - ℓ : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - ℓ by omega)
          have hch_pos : (0 : ℝ) < (((n - ℓ - 1).choose (k - ℓ - 1) : ℕ) : ℝ) := by
            exact_mod_cast Nat.choose_pos (by omega)
          have hch_eq : ch_n = ((n - ℓ : ℕ) : ℝ) *
              (((n - ℓ - 1).choose (k - ℓ - 1) : ℕ) : ℝ) / ((k - ℓ : ℕ) : ℝ) := by
            rw [eq_div_iff hkl_pos.ne', hbinom_cast]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            show -2 * t ^ 2 / (((n - ℓ : ℕ) : ℝ) *
              (((n - ℓ - 1).choose (k - ℓ - 1) : ℕ) : ℝ) ^ 2) =
              -(ε ^ 2 / (2 * ((k - ℓ : ℕ) : ℝ) ^ 2)) * ((n - ℓ : ℕ) : ℝ) by
              dsimp only [t]; rw [hch_eq]; field_simp [hnl_pos.ne', hkl_pos.ne', hch_pos.ne']]
          have hkl_le_k : ((k - ℓ : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show k - ℓ ≤ k by omega)
          have hnl_ge_half : (n : ℝ) ≤ 2 * ((n - ℓ : ℕ) : ℝ) := by
            exact_mod_cast (show n ≤ 2 * (n - ℓ) by omega)
          have h2c_le : 2 * c₁ ≤ ε ^ 2 / (2 * ((k - ℓ : ℕ) : ℝ) ^ 2) := by
            rw [show 2 * c₁ = ε ^ 2 / (2 * (k : ℝ) ^ 2) by dsimp only [c₁]; ring]
            exact div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity) (by nlinarith)
          nlinarith
        have : IsFiniteMeasure (permPiMeasure (n - ℓ) N) := by
          rw [permPiMeasure_def]; infer_instance
        rw [← ENNReal.ofReal_toReal (measure_ne_top (permPiMeasure (n - ℓ) N) _)]
        exact ENNReal.ofReal_le_ofReal hmeas_le
    have : IsProbabilityMeasure (uniformPermMeasure N) := isProbabilityMeasure_uniformPermMeasure N
    have : IsProbabilityMeasure (permPiMeasure ℓ N) := by rw [permPiMeasure_def]; infer_instance
    exact ENNReal.toReal_le_of_le_ofReal (Real.exp_nonneg _)
      ((lintegral_mono hfiber_le).trans (by simp [lintegral_const]))
  rw [show {φ : Fin n ↪ Fin N | ∃ L : Finset (Fin n), #L = ℓ ∧
        0 < subDegree (inducedEmbed G φ) L ∧ subDegree (inducedEmbed G φ) L ≤
          Nat.floor ((γ - ε) * (((n - ℓ).choose (k - ℓ) : ℕ) : ℝ))} =
      ⋃ L ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ, badL L by
    ext φ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, exists_prop, badL, g]]
  calc (uniformEmbedMeasure n N).real (⋃ L ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ, badL L)
      ≤ ∑ L ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ,
          (uniformEmbedMeasure n N).real (badL L) := measureReal_biUnion_finset_le _ _
    _ = ((n.choose ℓ : ℕ) : ℝ) * (uniformEmbedMeasure n N).real (badL (initSegment n ℓ)) := by
        rw [Finset.sum_congr rfl fun L hL ↦ hsymm_L L (Finset.mem_powersetCard.mp hL).2,
          Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
    _ ≤ ((n.choose ℓ : ℕ) : ℝ) * Real.exp (-c₁ * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hL₀_bound (by positivity)
    _ < 1 / 2 := hn_exp

/-- **Claim 4 (`\label{cl:Empty}` in Pikhurko, `arXiv:2302.08123`)**: under the same hypotheses as
`claim_small_deg`, the probability under uniform `φ : Fin n ↪ Fin N` that `(inducedEmbed G φ).edges`
is empty is strictly less than `1 / 2`. -/
theorem claim_empty {k ℓ : ℕ} (hℓk : ℓ < k) {γ ε : ℝ} (hε : 0 < ε) (hεγ : ε < γ) :
    ∀ᶠ n in atTop, ∀ (N : ℕ), n ≤ N → ∀ (G : UniformHypergraph k (Fin N)),
      (γ - ε / 2) * (((N - ℓ).choose (k - ℓ) : ℕ) : ℝ) ≤ (minPosCodegree ℓ G : ℝ) →
      (uniformEmbedMeasure n N).real
        {φ : Fin n ↪ Fin N | (inducedEmbed G φ).edges = ∅} < 1 / 2 := by
  let γ₁ : ℝ := γ - 3 * ε / 4
  have hγ₁_pos : 0 < γ₁ := by dsimp only [γ₁]; linarith
  have hγ₁_lt : γ₁ < γ - ε / 2 := by dsimp only [γ₁]; linarith
  let expPow : ℝ := (k : ℝ) / ((k - ℓ : ℕ) : ℝ)
  have hk_pos : 0 < k := by omega
  have hexpPow_pos : 0 < expPow :=
    div_pos (by exact_mod_cast hk_pos) (by exact_mod_cast (show 0 < k - ℓ by omega))
  let β : ℝ := (γ - ε) ^ expPow
  have hβ_pos : 0 < β := Real.rpow_pos_of_pos (by linarith) _
  have hβ_lt : β < γ₁ ^ expPow :=
    Real.rpow_lt_rpow (by linarith) (by dsimp only [γ₁]; linarith) hexpPow_pos
  let c₂ : ℝ := 2 * β ^ 2 / (k : ℝ) ^ 2
  have hc₂ : 0 < c₂ := by positivity
  have hlim_exp := (tendsto_order.mp (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (Tendsto.const_mul_atTop hc₂ tendsto_natCast_atTop_atTop))).2 (1 / 2) (by norm_num)
  have hlim_pow :
      Tendsto (fun n : ℕ ↦ 1 - ((k - ℓ : ℕ) : ℝ) * ((k : ℝ) / (n : ℝ))) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := ((k - ℓ : ℕ) : ℝ))).mul
        ((tendsto_const_nhds (x := (k : ℝ))).div_atTop tendsto_natCast_atTop_atTop))
  have hlim_fac := (tendsto_order.mp hlim_pow).1 (γ₁ / (γ - ε / 2))
    (by rw [div_lt_one (by linarith)]; exact hγ₁_lt)
  filter_upwards [hlim_exp, hlim_fac, eventually_ge_atTop (k + 1)] with n hn_exp hn_fac hn_ge
  intro N hnN G hdegG
  have : IsProbabilityMeasure (uniformEmbedMeasure n N) :=
    isProbabilityMeasure_uniformEmbedMeasure hnN
  have hN_ge : k + 1 ≤ N := hn_ge.trans hnN
  let ch_N : ℝ := ((N - ℓ).choose (k - ℓ) : ℕ)
  let fac_kl : ℝ := ((k - ℓ).factorial : ℕ)
  have hmin_pos : 0 < (minPosCodegree ℓ G : ℝ) := by
    have : 0 < (γ - ε / 2) * ch_N :=
      mul_pos (by linarith) (by dsimp only [ch_N]; exact_mod_cast Nat.choose_pos (by omega))
    linarith
  have hG_edges_pos : 0 < #G.edges := by
    by_contra h0
    have hG_emp : G = UniformHypergraph.empty k (Fin N) := by
      ext; simp [Finset.card_eq_zero.mp (by omega : #G.edges = 0)]
    have hmin0 : minPosCodegree ℓ G = 0 := by rw [hG_emp]; exact minPosCodegree_empty ℓ
    rw [hmin0, Nat.cast_zero] at hmin_pos; linarith
  have hfac_N : γ₁ / (γ - ε / 2) ≤ fac_kl * ch_N / (N : ℝ) ^ (k - ℓ) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hkn_r : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show k ≤ n by omega)
    have hprod_eq : fac_kl * ch_N / (N : ℝ) ^ (k - ℓ) =
        ∏ j ∈ Finset.range (k - ℓ), (1 - ((ℓ + j : ℕ) : ℝ) / (N : ℝ)) := by
      have hdf : (((N - ℓ).descFactorial (k - ℓ) : ℕ) : ℝ) =
          ∏ j ∈ Finset.range (k - ℓ), ((N : ℝ) - ((ℓ + j : ℕ) : ℝ)) := by
        have h1 : (N - ℓ).descFactorial (k - ℓ) = ∏ j ∈ Finset.range (k - ℓ), (N - ℓ - j) := by
          set r := k - ℓ; induction r with
          | zero => simp
          | succ r ih => rw [Nat.descFactorial_succ, Finset.prod_range_succ, ih, mul_comm]
        rw [h1, Nat.cast_prod]; refine Finset.prod_congr rfl fun j hj ↦ ?_
        have := Finset.mem_range.mp hj
        simpa [Nat.sub_sub] using (Nat.cast_sub (by omega : ℓ + j ≤ N) :
          ((N - (ℓ + j) : ℕ) : ℝ) = (N : ℝ) - ((ℓ + j : ℕ) : ℝ))
      have hfac_eq : fac_kl * ch_N = (((N - ℓ).descFactorial (k - ℓ) : ℕ) : ℝ) := by
        dsimp only [fac_kl, ch_N]
        exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (N - ℓ) (k - ℓ)).symm
      rw [hfac_eq, hdf, show (N : ℝ) ^ (k - ℓ) = ∏ _j ∈ Finset.range (k - ℓ), (N : ℝ) by
        rw [Finset.prod_const, Finset.card_range], ← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [sub_div, div_self hN_pos.ne']
    rw [hprod_eq]
    have hpow_ge : (1 - (k : ℝ) / (n : ℝ)) ^ (k - ℓ) ≤
          ∏ j ∈ Finset.range (k - ℓ), (1 - ((ℓ + j : ℕ) : ℝ) / (N : ℝ)) := by
      rw [show (1 - (k : ℝ) / (n : ℝ)) ^ (k - ℓ) =
        ∏ _j ∈ Finset.range (k - ℓ), (1 - (k : ℝ) / (n : ℝ)) by
        rw [Finset.prod_const, Finset.card_range]]
      refine prod_le_prod_nonneg (Finset.range (k - ℓ)) (fun _ _ ↦ ?_) (fun j hj ↦ ?_)
      · have hle : (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hkn_r; linarith
      · have hj_le : ((ℓ + j : ℕ) : ℝ) ≤ (k : ℝ) := by
          exact_mod_cast (show ℓ + j ≤ k by have := Finset.mem_range.mp hj; omega)
        have h1 := div_le_div_of_nonneg_right hj_le hN_pos.le
        have h2 := div_le_div_of_nonneg_left (Nat.cast_nonneg k) hn_pos
          (show (n : ℝ) ≤ (N : ℝ) by exact_mod_cast hnN)
        linarith
    have hbern := one_sub_mul_le_pow_real ((div_le_one hn_pos).mpr hkn_r) (k - ℓ)
    linarith
  have hdeg_kk : γ₁ * ((N : ℝ) ^ (k - ℓ)) / fac_kl ≤ (minPosCodegree ℓ G : ℝ) := by
    have hfac_pos : (0 : ℝ) < fac_kl := by
      dsimp only [fac_kl]; exact_mod_cast Nat.factorial_pos (k - ℓ)
    have hN_pow_pos : (0 : ℝ) < (N : ℝ) ^ (k - ℓ) :=
      pow_pos (by exact_mod_cast (show 0 < N by omega)) _
    rw [div_le_iff₀ hfac_pos]
    have h := (div_le_div_iff₀ (show (0 : ℝ) < γ - ε / 2 by linarith) hN_pow_pos).mp hfac_N
    calc γ₁ * ((N : ℝ) ^ (k - ℓ)) ≤ fac_kl * ch_N * (γ - ε / 2) := h
      _ = ((γ - ε / 2) * ch_N) * fac_kl := by ring
      _ ≤ (minPosCodegree ℓ G : ℝ) * fac_kl := mul_le_mul_of_nonneg_right hdegG hfac_pos.le
  have hkk := lemma_kk hℓk hγ₁_pos.le G hG_edges_pos (by simpa using hdeg_kk)
  simp only [Fintype.card_fin] at hkk
  let f : (Fin n → Equiv.Perm (Fin N)) → ℝ := fun π ↦
    (#(inducedEmbed G (seqSampleEmbed hnN π)).edges : ℝ)
  have hf_bd : ∀ (i : Fin n) (π π' : Fin n → Equiv.Perm (Fin N)),
      (∀ l, l ≠ i → π l = π' l) → |f π - f π'| ≤ (((n - 1).choose (k - 1) : ℕ) : ℝ) := by
    intro i π π' hdiff; dsimp only [f]
    rw [card_edges_inducedEmbed_eq_degGiven, card_edges_inducedEmbed_eq_degGiven]
    have hsdiff := seqSampleEmbed_step_sdiff hnN hdiff
    simpa using abs_degGiven_sub_le G ∅ _ _ (by simp) hsdiff.1 hsdiff.2
  have hf_int : β * ((n.choose k : ℕ) : ℝ) ≤ ∫ π, f π ∂permPiMeasure n N := by
    have hcard_ind : ∀ φ : Fin n ↪ Fin N,
        #(inducedEmbed G φ).edges = #(G.induce (Finset.univ.map φ)).edges := fun φ ↦ by
      classical
      rw [card_edges_inducedEmbed_eq_degGiven, degGiven_def]
      congr 1; ext e; simp only [Finset.mem_filter, mem_induce_edges_iff, Finset.empty_subset,
        Finset.sdiff_empty, true_and]
    have h_int_pow : (∫ U, (#(G.induce U).edges : ℝ)
          ∂Measure.map (fun φ : Fin n ↪ Fin N ↦ Finset.univ.map φ) (uniformEmbedMeasure n N)) =
        ∫ π, f π ∂permPiMeasure n N := by
      rw [← map_seqSampleEmbed_permPiMeasure hnN,
        integral_map Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aestronglyMeasurable,
        integral_map Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aestronglyMeasurable]
      exact integral_congr_ae (Filter.Eventually.of_forall fun π ↦ by
        dsimp only [f]; exact_mod_cast (hcard_ind (seqSampleEmbed hnN π)).symm)
    rw [map_univ_image_uniformEmbedMeasure hnN, integral_uniformOfFinset,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at h_int_pow
    rw [← h_int_pow]
    have hsum_cast : (∑ U ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
        (#(G.induce U).edges : ℝ)) = (#G.edges : ℝ) * (((N - k).choose (n - k) : ℕ) : ℝ) := by
      have h := G.sum_card_edges_induce_powersetCard
        (Finset.univ : Finset (Fin N)) (show k ≤ n by omega)
      rw [G.induce_univ, Finset.card_univ, Fintype.card_fin] at h; exact_mod_cast h hnN
    have hbinom_cast : ((N.choose n : ℕ) : ℝ) * ((n.choose k : ℕ) : ℝ) =
        ((N.choose k : ℕ) : ℝ) * (((N - k).choose (n - k) : ℕ) : ℝ) := by
      exact_mod_cast (Nat.choose_mul (show k ≤ n by omega) :
        N.choose n * n.choose k = N.choose k * (N - k).choose (n - k))
    have hkN : k ≤ N := by omega
    rw [hsum_cast, show (#G.edges : ℝ) * (((N - k).choose (n - k) : ℕ) : ℝ) /
        ((N.choose n : ℕ) : ℝ) = (#G.edges : ℝ) * ((n.choose k : ℕ) : ℝ) /
        ((N.choose k : ℕ) : ℝ) by
      rw [div_eq_div_iff (by exact_mod_cast (Nat.choose_pos hnN).ne')
        (by exact_mod_cast (Nat.choose_pos hkN).ne')]
      linear_combination (#G.edges : ℝ) * hbinom_cast.symm]
    have hdesc_le : ((k.factorial : ℕ) : ℝ) * ((N.choose k : ℕ) : ℝ) ≤ (N : ℝ) ^ k := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose N k ▸ Nat.descFactorial_le_pow N k
    have hNk_pos : (0 : ℝ) < ((N.choose k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkN)
    have hfac_pos : (0 : ℝ) < ((k.factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos k
    rw [le_div_iff₀ hNk_pos]
    calc β * ((n.choose k : ℕ) : ℝ) * ((N.choose k : ℕ) : ℝ)
        ≤ (γ₁ ^ expPow) * ((n.choose k : ℕ) : ℝ) * ((N.choose k : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hβ_lt.le (by positivity)) hNk_pos.le
      _ = (γ₁ ^ expPow * (((k.factorial : ℕ) : ℝ) * ((N.choose k : ℕ) : ℝ)) /
            ((k.factorial : ℕ) : ℝ)) * ((n.choose k : ℕ) : ℝ) := by field_simp [hfac_pos.ne']
      _ ≤ (γ₁ ^ expPow * (N : ℝ) ^ k / ((k.factorial : ℕ) : ℝ)) * ((n.choose k : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdesc_le (by positivity)) hfac_pos.le) (by positivity)
      _ ≤ (#G.edges : ℝ) * ((n.choose k : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hkk (by positivity)
  have : IsProbabilityMeasure (uniformPermMeasure N) :=
    isProbabilityMeasure_uniformPermMeasure N
  let t : ℝ := β * ((n.choose k : ℕ) : ℝ)
  have haz := azuma_bounded_diff_lower (uniformPermMeasure N) f Measurable.of_discrete
    (fun _ ↦ (((n - 1).choose (k - 1) : ℕ) : ℝ)) hf_bd (t := t) (by positivity)
  rw [← map_seqSampleEmbed_permPiMeasure hnN]; dsimp only [Measure.real]
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  have hsub_event : seqSampleEmbed hnN ⁻¹' {φ : Fin n ↪ Fin N | (inducedEmbed G φ).edges = ∅} ⊆
        {π | f π ≤ (∫ y, f y ∂permPiMeasure n N) - t} := by
    intro π hπ; simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hπ ⊢
    dsimp only [f, t]; rw [hπ, Finset.card_empty, Nat.cast_zero]; linarith
  have hmeas_le : (permPiMeasure n N).real
        (seqSampleEmbed hnN ⁻¹' {φ : Fin n ↪ Fin N | (inducedEmbed G φ).edges = ∅}) ≤
        Real.exp (-c₂ * (n : ℝ)) := by
    rw [permPiMeasure_def] at hsub_event ⊢
    refine (measureReal_mono hsub_event (measure_ne_top _ _)).trans
      (haz.trans (Real.exp_le_exp.mpr ?_))
    have hbinom_cast :
        (n : ℝ) * (((n - 1).choose (k - 1) : ℕ) : ℝ) = ((n.choose k : ℕ) : ℝ) * (k : ℝ) := by
      have hcm := Nat.choose_mul (n := n) (k := k) (s := 1) (by omega)
      exact_mod_cast (by simpa [Nat.choose_one_right, mul_comm] using hcm.symm :
        n * (n - 1).choose (k - 1) = n.choose k * k)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hk_rpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    have hch_pos : (0 : ℝ) < (((n - 1).choose (k - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    dsimp only [t, c₂]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      show ((n.choose k : ℕ) : ℝ) = (n : ℝ) * (((n - 1).choose (k - 1) : ℕ) : ℝ) / (k : ℝ) by
        rw [eq_div_iff hk_rpos.ne', hbinom_cast]]
    field_simp [hn_pos.ne', hk_rpos.ne', hch_pos.ne']; exact le_rfl
  exact hmeas_le.trans_lt (by rw [neg_mul]; exact hn_exp)

/-- **Proposition 1 (`\label{pr:LimExists}` in Pikhurko, `arXiv:2302.08123`)**: for every
`0 ≤ ℓ < k` and every family `ℱ` of `k`-uniform hypergraphs, the normalized positive `ℓ`-degree
Turán numbers `co^+ex_ℓ(n, ℱ) / (n - ℓ).choose (k - ℓ)` converge to `γ_ℓ^+(ℱ)` as `n → ∞`. -/
theorem prop_lim_exists {k ℓ : ℕ} (hℓk : ℓ < k) (ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))) :
    Tendsto (fun n : ℕ ↦ (posCodegreeTuran k ℓ n ℱ : ℝ) / ((n - ℓ).choose (k - ℓ) : ℝ))
      atTop (𝓝 (posCodegreeDensity k ℓ ℱ)) := by
  let ratio : ℕ → ℝ := fun n ↦ (posCodegreeTuran k ℓ n ℱ : ℝ) / ((n - ℓ).choose (k - ℓ) : ℝ)
  let γ : ℝ := posCodegreeDensity k ℓ ℱ
  have hratio_nonneg : ∀ n : ℕ, 0 ≤ ratio n := fun _ ↦ by dsimp only [ratio]; positivity
  have hbdd_above : IsBoundedUnder (· ≤ ·) atTop ratio :=
    ⟨1, eventually_map.mpr (Eventually.of_forall fun n ↦ by
      dsimp only [ratio]
      by_cases h0 : (((n - ℓ).choose (k - ℓ) : ℕ) : ℝ) = 0
      · simp [h0]
      · rw [div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm h0))]
        exact_mod_cast posCodegreeTuran_le_choose k ℓ n ℱ)⟩
  have hcobdd_le : IsCoboundedUnder (· ≤ ·) atTop ratio := ⟨0, fun a ha ↦ by
    rcases (eventually_map.mp ha).exists with ⟨n, hn⟩; exact (hratio_nonneg n).trans hn⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  rcases eq_or_lt_of_le (posCodegreeDensity_nonneg k ℓ ℱ) with hγ0 | hγ_pos
  · rcases eventually_atTop.mp (eventually_lt_of_limsup_lt (show Filter.limsup ratio atTop < ε by
      change γ < ε; linarith) hbdd_above) with ⟨n₀, hn₀⟩
    exact ⟨n₀, fun n hn ↦ by
      rw [Real.dist_eq, ← hγ0, sub_zero, abs_of_nonneg (hratio_nonneg n)]; exact hn₀ n hn⟩
  · let ε' : ℝ := min (ε / 2) (γ / 2)
    have hε' : 0 < ε' := lt_min (by linarith) (by linarith)
    have hε'γ : ε' < γ := (min_le_right _ _).trans_lt (by linarith)
    have hε'ε : ε' < ε := (min_le_left _ _).trans_lt (by linarith)
    have hup := eventually_lt_of_limsup_lt (show Filter.limsup ratio atTop < γ + ε by
      change γ < γ + ε; linarith) hbdd_above
    have hfreq := frequently_lt_of_lt_limsup hcobdd_le
      (show γ - ε' / 2 < Filter.limsup ratio atTop by change γ - ε' / 2 < γ; linarith)
    rcases eventually_atTop.mp (hup.and ((claim_small_deg hℓk hε' hε'γ).and
      ((claim_empty hℓk hε' hε'γ).and (eventually_ge_atTop (k + 1))))) with ⟨n₀, hn₀⟩
    refine ⟨n₀, fun n hn ↦ ?_⟩
    rcases hn₀ n hn with ⟨hn_up, h3, h4, hn_k1⟩
    rcases (frequently_atTop.mp hfreq n) with ⟨N, hnN, hN_gt⟩
    let ch_N : ℝ := ((N - ℓ).choose (k - ℓ) : ℕ)
    let ch_n : ℝ := ((n - ℓ).choose (k - ℓ) : ℕ)
    have hN_choose_pos : (0 : ℝ) < ch_N := by
      dsimp only [ch_N]; exact_mod_cast Nat.choose_pos (by omega)
    have hN_turan_ge : (γ - ε' / 2) * ch_N ≤ (posCodegreeTuran k ℓ N ℱ : ℝ) := by
      dsimp only [ratio] at hN_gt; exact ((lt_div_iff₀ hN_choose_pos).mp hN_gt).le
    have hN_turan_pos : 0 < posCodegreeTuran k ℓ N ℱ := Nat.cast_pos.mp
      (lt_of_lt_of_le (mul_pos (by dsimp only [γ, ε']; linarith) hN_choose_pos) hN_turan_ge)
    have hfree_ne : (freeHypergraphs k ℱ N).Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      change (freeHypergraphs k ℱ N).sup (minPosCodegree ℓ) > 0 at hN_turan_pos
      rw [hempty, Finset.sup_empty, bot_eq_zero] at hN_turan_pos; omega
    obtain ⟨G, hG_mem, hG_eq⟩ :=
      Finset.exists_mem_eq_sup (freeHypergraphs k ℱ N) hfree_ne (minPosCodegree ℓ)
    have hG_deg : (γ - ε' / 2) * ch_N ≤ (minPosCodegree ℓ G : ℝ) := by
      rw [← hG_eq]; exact hN_turan_ge
    have : IsProbabilityMeasure (uniformEmbedMeasure n N) :=
      isProbabilityMeasure_uniformEmbedMeasure hnN
    let Bad₁ : Set (Fin n ↪ Fin N) := {φ : Fin n ↪ Fin N | ∃ L : Finset (Fin n),
      #L = ℓ ∧ 0 < subDegree (inducedEmbed G φ) L ∧ subDegree (inducedEmbed G φ) L ≤
        Nat.floor ((γ - ε') * (((n - ℓ).choose (k - ℓ) : ℕ) : ℝ))}
    let Bad₂ : Set (Fin n ↪ Fin N) := {φ : Fin n ↪ Fin N | (inducedEmbed G φ).edges = ∅}
    have hbad_lt_one : (uniformEmbedMeasure n N).real (Bad₁ ∪ Bad₂) < 1 :=
      (measureReal_union_le Bad₁ Bad₂).trans_lt (by linarith [h3 N hnN G hG_deg, h4 N hnN G hG_deg])
    obtain ⟨φ, hφ⟩ : (Bad₁ ∪ Bad₂)ᶜ.Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
      rw [hempty, probReal_univ] at hbad_lt_one; linarith
    rw [Set.mem_compl_iff, Set.mem_union, not_or] at hφ
    let H : UniformHypergraph k (Fin n) := inducedEmbed G φ
    let g : ℕ := Nat.floor ((γ - ε') * ch_n)
    have hn_turan_ge : g + 1 ≤ posCodegreeTuran k ℓ n ℱ := by
      have hH_min_ge : g + 1 ≤ minPosCodegree ℓ H := by
        rw [le_minPosCodegree_iff hℓk.le (Finset.nonempty_iff_ne_empty.mpr hφ.2)]
        intro L hL; by_cases h0 : subDegree H L = 0
        · exact Or.inl h0
        · right; by_contra hlt; dsimp only [H, g, ch_n] at h0 hlt
          exact hφ.1 ⟨L, hL, Nat.pos_of_ne_zero h0, by omega⟩
      exact hH_min_ge.trans (by
        simpa using minPosCodegree_le_posCodegreeTuran (ℓ := ℓ)
          (inducedEmbed_isFree (mem_freeHypergraphs_iff.mp hG_mem) φ))
    have hn_choose_pos : (0 : ℝ) < ch_n := by
      dsimp only [ch_n]; exact_mod_cast Nat.choose_pos (by omega)
    have hlow : γ - ε < ratio n := by
      dsimp only [ratio]; rw [lt_div_iff₀ hn_choose_pos]
      have hfloor_lt : (γ - ε') * ch_n < (g : ℝ) + 1 := Nat.lt_floor_add_one _
      have hcast : ((g : ℝ) + 1) ≤ (posCodegreeTuran k ℓ n ℱ : ℝ) := by exact_mod_cast hn_turan_ge
      nlinarith [mul_lt_mul_of_pos_right (show γ - ε < γ - ε' by linarith) hn_choose_pos]
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

end MainClaims

end Papers.arxiv_2302_08123
