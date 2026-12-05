module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Candida Bowtell, Patrick Morris, Yanitsa
   Pehova, Katherine Staden, "Universality for transversal Hamilton cycles", arXiv:2310.04138,
   https://arxiv.org/abs/2310.04138, DOI: https://doi.org/10.1112/blms.13223. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PatternCollection
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.UniformOn
public import TauCeti.Probability.Distributions.Hypergeometric.Basic

import Papers.arxiv_2310_04138.ChernoffHall
import TauCeti.Probability.Distributions.Hypergeometric.Sampling

/-!
# Path-Builder Bite Process and Uniform Residual Marginals

This module formalizes the single-bite random greedy path-builder algorithm and its exact uniform
and hypergeometric marginal distributions from *Universality for transversal Hamilton cycles* under
standard Lean axioms:

1. **Combinatorial and probabilistic nibble helpers**:
   - Relative degree comparisons (`crossDegree_eq_card_inter_neighborFinset`,
     `crossDegree_le_add_card_sdiff`, `crossDegree_real_ge_sub_card_diff`), Bernoulli-type power
     lower bound (`one_sub_mul_le_one_sub_pow`), finite union bound on real-valued measures
     (`measureReal_biUnion_finset_le`), exponential decay dominance (`mul_sq_mul_exp_neg_lt_one`),
     and uniform pushforward from constant fiber cardinalities (`hasLaw_uniformOn_of_fiber_card`).
2. **Deterministic `b`-step path-builder bite process (`BiteChoices`, `HasBiteDeg`, `bitePaths`,
   `biteRem`)**:
   - Given `M + 1` pairwise disjoint vertex parts `Q : Fin (M + 1) → Finset V` of equal size
     `m' + b` satisfying the consecutive bipartite cross-degree threshold
     `HasBiteDeg G χ Q (m' + b)`, iterating the bipartite Hall–Dirac matching criterion `b` times
     yields `b` vertex-disjoint pattern paths `bitePaths` realizing `χ 0, …, χ (b - 1)` inside
     `Q r \ biteRem r`, leaving residual subsets `biteRem` of cardinality `m'` in every part.
3. **Uniform subset and hypergeometric cross-degree marginals**:
   - Every `m'`-subset `U ∈ (Q r).powersetCard m'` has fiber size `b!` under `biteRem`
     (`card_filter_biteRem_eq_factorial`), so under the uniform distribution on `BiteChoices m' b`,
     `biteRem · r` has exact law `uniformOn ((Q r).powersetCard m')` (`hasLaw_biteRem_uniformOn`)
     and every residual cross-degree `(G c).crossDegree (biteRem ω r) v` has hypergeometric law
     `hypergeometricMeasure (m' + b) ((G c).crossDegree (Q r) v) m'`
     (`hasLaw_crossDegree_biteRem_hypergeometric`).
   - Includes a concrete non-complete two-step (`b = 2`) two-color witness on `Fin 8`
     (`exists_nontrivial_bitePaths_fin_eight`).

## Main declarations

- `Papers.arxiv_2310_04138.HasBiteDeg`
- `Papers.arxiv_2310_04138.BiteChoices`
- `Papers.arxiv_2310_04138.biteRem`
- `Papers.arxiv_2310_04138.bitePaths`
- `Papers.arxiv_2310_04138.biteRem_subset`
- `Papers.arxiv_2310_04138.biteRem_card`
- `Papers.arxiv_2310_04138.bitePaths_mem_sdiff_biteRem`
- `Papers.arxiv_2310_04138.bitePaths_isPatternPath`
- `Papers.arxiv_2310_04138.bitePaths_disjoint`
- `Papers.arxiv_2310_04138.card_filter_biteRem_eq_factorial`
- `Papers.arxiv_2310_04138.hasLaw_biteRem_uniformOn`
- `Papers.arxiv_2310_04138.hasLaw_crossDegree_biteRem_hypergeometric`

## Source correspondence

Corresponds to `colour_patterns_arxiv.tex`:

- Algorithm `Path builder` (`\label{alg:path}`, lines 555–606):
  `HasBiteDeg`, `BiteChoices`, `biteRem`, `bitePaths`, `bitePaths_isPatternPath`,
  `bitePaths_disjoint`, `bitePaths_mem_sdiff_biteRem`, `card_filter_biteRem_eq_factorial`,
  `hasLaw_biteRem_uniformOn`, `hasLaw_crossDegree_biteRem_hypergeometric`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_04138

open SimpleGraph MeasureTheory ProbabilityTheory Real Set
open scoped ProbabilityTheory ENNReal

/-! ### 1. Combinatorial and probabilistic nibble helper lemmas -/

section Helpers

/-- Expresses `H.crossDegree W v` as the cardinality of `W ∩ H.neighborFinset v`. -/
lemma crossDegree_eq_card_inter_neighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (W : Finset V) (v : V) :
    H.crossDegree W v = (W ∩ H.neighborFinset v).card := by
  rw [SimpleGraph.crossDegree_def]
  congr 1
  ext u
  simp only [SimpleGraph.mem_crossNeighbors_iff, Finset.mem_inter, SimpleGraph.mem_neighborFinset]

/-- Moving from target set `A` to `B` decreases `H.crossDegree · v` by at most `(A \ B).card`. -/
lemma crossDegree_le_add_card_sdiff {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A B : Finset V) (v : V) :
    H.crossDegree A v ≤ H.crossDegree B v + (A \ B).card := by
  have hsub : H.crossNeighbors A v ⊆ H.crossNeighbors B v ∪ (A \ B) := fun u hu ↦ by
    rw [SimpleGraph.mem_crossNeighbors_iff] at hu
    rw [Finset.mem_union, SimpleGraph.mem_crossNeighbors_iff, Finset.mem_sdiff]
    exact if huB : u ∈ B then Or.inl ⟨huB, hu.2⟩ else Or.inr ⟨hu.1, huB⟩
  rw [SimpleGraph.crossDegree_def, SimpleGraph.crossDegree_def]
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Real-valued cross-degree lower bound when shrinking a vertex subset `B ⊆ A`. -/
lemma crossDegree_real_ge_sub_card_diff {V : Type*}
    (H : SimpleGraph V) [DecidableRel H.Adj] {A B : Finset V} (hBA : B ⊆ A) (v : V) :
    (H.crossDegree A v : ℝ) - ((A.card - B.card : ℕ) : ℝ) ≤ H.crossDegree B v := by
  classical
  have hle := crossDegree_le_add_card_sdiff H A B v
  rw [show (A \ B).card = A.card - B.card by
    have := Finset.card_sdiff_add_card_eq_card hBA; omega] at hle
  linarith [show (H.crossDegree A v : ℝ) ≤
    (H.crossDegree B v : ℝ) + ((A.card - B.card : ℕ) : ℝ) by exact_mod_cast hle]

/-- Bernoulli-type lower bound `1 - k * δ ≤ (1 - δ) ^ k` for `δ ∈ [0, 1]`. -/
lemma one_sub_mul_le_one_sub_pow {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∀ k : ℕ, 1 - (k : ℝ) * δ ≤ (1 - δ) ^ k
  | 0 => by simp
  | k + 1 => by
    have h := mul_le_mul_of_nonneg_right (one_sub_mul_le_one_sub_pow hδ0 hδ1 k)
      (by linarith : 0 ≤ 1 - δ)
    rw [pow_succ, Nat.cast_succ]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg δ)]

/-- Finite union bound for `Measure.real` over a `Finset` index set with uniform bound `c`. -/
lemma measureReal_biUnion_finset_le {Ω α : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (s : Finset α) (f : α → Set Ω) {c : ℝ} (hf : ∀ a ∈ s, P.real (f a) ≤ c) :
    P.real (⋃ a ∈ s, f a) ≤ s.card * c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_mul, one_mul]
    linarith [measureReal_union_le (μ := P) (f a) (⋃ b ∈ s, f b),
      hf a (Finset.mem_insert_self a s), ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

/-- Cubic Taylor bound showing `C * n ^ 2 * exp (-c * n) < 1` whenever `6 * C < c ^ 3 * n`. -/
lemma mul_sq_mul_exp_neg_lt_one {C c : ℝ} (hc : 0 < c)
    {n : ℕ} (hn1 : 1 ≤ n) (hn : 6 * C < c ^ 3 * n) :
    C * (n : ℝ) ^ 2 * Real.exp (-c * n) < 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsum_le := Real.sum_le_exp_of_nonneg (mul_nonneg hc.le hn_pos.le) 4
  have hterm_le : (c * n) ^ 3 / 6 ≤ ∑ k ∈ Finset.range 4, (c * n) ^ k / (k.factorial : ℝ) := by
    have hle := Finset.single_le_sum (f := fun k : ℕ ↦ (c * n) ^ k / (k.factorial : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by omega : 3 < 4))
    norm_num [Nat.factorial] at hle
    exact hle
  have hlt_pow : C * (n : ℝ) ^ 2 < (c * n) ^ 3 / 6 := by
    have hmul := mul_lt_mul_of_pos_right hn (sq_pos_of_pos hn_pos)
    linarith [show (c * n) ^ 3 / 6 = (c ^ 3 * n) * (n : ℝ) ^ 2 / 6 by ring]
  rw [show -c * (n : ℝ) = -(c * (n : ℝ)) by ring, Real.exp_neg, ← div_eq_mul_inv,
    div_lt_one (Real.exp_pos (c * n))]
  exact hlt_pow.trans_le (hterm_le.trans hsum_le)

/-- A map `f : Ω → β` from a finite type into a `Finset` `t` whose fibers all have constant positive
cardinality `C` pushes `uniformOn Set.univ` forward to `uniformOn t`. -/
lemma hasLaw_uniformOn_of_fiber_card {Ω β : Type*}
    [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Countable β] [DecidableEq β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {f : Ω → β} {t : Finset β} {C : ℕ} (hC : 0 < C) (hmem : ∀ ω : Ω, f ω ∈ t)
    (hfiber : ∀ b ∈ t, (Finset.univ.filter (fun ω : Ω ↦ f ω = b)).card = C) :
    HasLaw f (uniformOn (t : Set β)) (uniformOn (Set.univ : Set Ω)) := by
  have hcard_Ω : Fintype.card Ω = t.card * C := by
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := f) (s := (Finset.univ : Finset Ω)) (t := t) fun ω _ ↦ hmem ω
    rw [Finset.card_univ] at hsum
    rw [hsum, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  have hae : AEMeasurable f (uniformOn (Set.univ : Set Ω)) := by
    rw [← Finset.coe_univ]
    exact Finset.aemeasurable_uniformOn_finset _ _
  refine ⟨hae, Measure.ext_of_singleton fun b ↦ ?_⟩
  rw [Measure.map_apply_of_aemeasurable hae (measurableSet_singleton b)]
  by_cases hb : b ∈ t
  · have hpre : f ⁻¹' {b} = ((Finset.univ.filter (fun ω : Ω ↦ f ω = b) : Finset Ω) : Set Ω) := by
      ext ω
      simp
    rw [hpre, uniformOn_univ, Measure.count_apply_finset, hfiber b hb, hcard_Ω,
      Finset.uniformOn_coe_finset_apply_singleton]
    simp only [hb, ↓reduceIte, Nat.cast_mul]
    rw [← one_div, ← ENNReal.mul_div_mul_right (1 : ℝ≥0∞) (t.card : ℝ≥0∞)
      (Nat.cast_pos.mpr hC).ne' (ENNReal.natCast_ne_top C), one_mul]
  · have hpre : f ⁻¹' {b} = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact fun heq ↦ hb (heq ▸ hmem ω)
    rw [hpre, measure_empty, Finset.uniformOn_coe_finset_apply_singleton]
    simp only [hb, ↓reduceIte]

end Helpers

/-! ### 2. Single-step path factor and deterministic `b`-step bite process -/

section BiteProcess

private def HasStepHall {V ι : Type*} {M : ℕ} (G : ι → SimpleGraph V)
    [∀ c, DecidableRel (G c).Adj] (c : Fin M → ι) (S : Fin (M + 1) → Finset V) : Prop :=
  ∀ j : Fin M,
    (∀ x ∈ S j.castSucc, ((S j.castSucc).card : ℝ) / 2 ≤ (G (c j)).crossDegree (S j.succ) x) ∧
    (∀ y ∈ S j.succ, ((S j.succ).card : ℝ) / 2 ≤ (G (c j)).crossDegree (S j.castSucc) y)

private noncomputable def stepMatching {V ι : Type*} {M m : ℕ} (G : ι → SimpleGraph V)
    [∀ c, DecidableRel (G c).Adj] {c : Fin M → ι} {S : Fin (M + 1) → Finset V}
    (hcard : ∀ r, (S r).card = m) (hhall : HasStepHall G c S) (j : Fin M) :
    S j.castSucc ≃ S j.succ :=
  (exists_bipartite_perfectMatching_of_half_card_le_crossDegree (G (c j)) (S j.castSucc) (S j.succ)
    ((hcard j.castSucc).trans (hcard j.succ).symm) (hhall j).1 (hhall j).2).choose

private lemma stepMatching_adj {V ι : Type*} {M m : ℕ} (G : ι → SimpleGraph V)
    [∀ c, DecidableRel (G c).Adj] {c : Fin M → ι} {S : Fin (M + 1) → Finset V}
    (hcard : ∀ r, (S r).card = m) (hhall : HasStepHall G c S) (j : Fin M) (x : S j.castSucc) :
    (G (c j)).Adj x.1 (stepMatching G hcard hhall j x).1 :=
  (exists_bipartite_perfectMatching_of_half_card_le_crossDegree (G (c j)) (S j.castSucc) (S j.succ)
    ((hcard j.castSucc).trans (hcard j.succ).symm) (hhall j).1 (hhall j).2).choose_spec x

private noncomputable def firstPartEquiv {V : Type*} {M m : ℕ} {S : Fin (M + 1) → Finset V}
    (hcard : ∀ r, (S r).card = m) : Fin m ≃ S 0 :=
  (finCongr ((Fintype.card_coe (S 0)).trans (hcard 0)).symm).trans (Fintype.equivFin (S 0)).symm

private noncomputable def stepPartEquiv {V ι : Type*} {M m : ℕ} (G : ι → SimpleGraph V)
    [∀ c, DecidableRel (G c).Adj] {c : Fin M → ι} {S : Fin (M + 1) → Finset V}
    (hcard : ∀ r, (S r).card = m) (hhall : HasStepHall G c S) :
    (r : Fin (M + 1)) → (Fin m ≃ S r) :=
  Fin.induction (firstPartEquiv hcard) (fun j eqv ↦ eqv.trans (stepMatching G hcard hhall j))

private noncomputable def stepPath {V ι : Type*} {M m : ℕ} (G : ι → SimpleGraph V)
    [∀ c, DecidableRel (G c).Adj] {c : Fin M → ι} {S : Fin (M + 1) → Finset V}
    (hcard : ∀ r, (S r).card = m) (hhall : HasStepHall G c S) (u : Fin m) : Fin (M + 1) → V :=
  fun r ↦ (stepPartEquiv G hcard hhall r u).1

private lemma stepPath_mem {V ι : Type*} {M m : ℕ} (G : ι → SimpleGraph V)
    [∀ c, DecidableRel (G c).Adj] {c : Fin M → ι} {S : Fin (M + 1) → Finset V}
    (hcard : ∀ r, (S r).card = m) (hhall : HasStepHall G c S) (u : Fin m) (r : Fin (M + 1)) :
    stepPath G hcard hhall u r ∈ S r := (stepPartEquiv G hcard hhall r u).2

private lemma stepPath_isPatternPath {V ι : Type*} {M m : ℕ} (G : ι → SimpleGraph V)
    [∀ c, DecidableRel (G c).Adj] {c : Fin M → ι} {S : Fin (M + 1) → Finset V}
    (hdisj : ∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (S r₁) (S r₂))
    (hcard : ∀ r, (S r).card = m) (hhall : HasStepHall G c S) (u : Fin m) :
    IsPatternPath G c (stepPath G hcard hhall u) := by
  rw [isPatternPath_iff]
  refine ⟨fun r₁ r₂ heq ↦ ?_, fun j ↦ ?_⟩
  · by_contra hne
    exact Finset.disjoint_left.mp (hdisj r₁ r₂ hne)
      (stepPath_mem G hcard hhall u r₁) (heq ▸ stepPath_mem G hcard hhall u r₂)
  · have hsucc : stepPartEquiv G hcard hhall j.succ =
        (stepPartEquiv G hcard hhall j.castSucc).trans (stepMatching G hcard hhall j) :=
      Fin.induction_succ _ _ j
    dsimp only [stepPath]
    rw [hsucc]
    exact stepMatching_adj G hcard hhall j (stepPartEquiv G hcard hhall j.castSucc u)

private noncomputable def stepErase {V ι : Type*} [DecidableEq V] {M m : ℕ}
    (G : ι → SimpleGraph V) [∀ c, DecidableRel (G c).Adj] {c : Fin M → ι}
    {S : Fin (M + 1) → Finset V} (hcard : ∀ r, (S r).card = m) (hhall : HasStepHall G c S)
    (u : Fin m) : Fin (M + 1) → Finset V := fun r ↦ (S r).erase (stepPath G hcard hhall u r)

private lemma stepErase_subset {V ι : Type*} [DecidableEq V] {M m : ℕ}
    (G : ι → SimpleGraph V) [∀ c, DecidableRel (G c).Adj] {c : Fin M → ι}
    {S : Fin (M + 1) → Finset V} (hcard : ∀ r, (S r).card = m) (hhall : HasStepHall G c S)
    (u : Fin m) (r : Fin (M + 1)) : stepErase G hcard hhall u r ⊆ S r := Finset.erase_subset _ _

private lemma stepErase_card {V ι : Type*} [DecidableEq V] {M m : ℕ}
    (G : ι → SimpleGraph V) [∀ c, DecidableRel (G c).Adj] {c : Fin M → ι}
    {S : Fin (M + 1) → Finset V} (hcard : ∀ r, (S r).card = m + 1) (hhall : HasStepHall G c S)
    (u : Fin (m + 1)) (r : Fin (M + 1)) : (stepErase G hcard hhall u r).card = m := by
  rw [stepErase, Finset.card_erase_of_mem (stepPath_mem G hcard hhall u r), hcard r]
  rfl

private lemma stepErase_disjoint {V ι : Type*} [DecidableEq V] {M m : ℕ}
    (G : ι → SimpleGraph V) [∀ c, DecidableRel (G c).Adj] {c : Fin M → ι}
    {S : Fin (M + 1) → Finset V} (hdisj : ∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (S r₁) (S r₂))
    (hcard : ∀ r, (S r).card = m) (hhall : HasStepHall G c S) (u : Fin m) :
    ∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (stepErase G hcard hhall u r₁) (stepErase G hcard hhall u r₂) :=
  fun r₁ r₂ hne ↦ (hdisj r₁ r₂ hne).mono (stepErase_subset G hcard hhall u r₁)
    (stepErase_subset G hcard hhall u r₂)

/-- Minimum consecutive cross-degree condition guaranteeing that `b` steps of the greedy
path-builder algorithm never abort when starting from `M + 1` vertex parts `Q` of size `N`:
for every step `i : Fin b` and consecutive part pair `(Q j.castSucc, Q j.succ)`, every vertex in
either part has cross-degree at least `N / 2 + b - 1` into the adjacent part in color `χ i j`. -/
def HasBiteDeg {V ι : Type*} {M b : ℕ} (G : ι → SimpleGraph V)
    [∀ c, DecidableRel (G c).Adj] (χ : Fin b → Fin M → ι)
    (Q : Fin (M + 1) → Finset V) (N : ℕ) : Prop :=
  ∀ (i : Fin b) (j : Fin M),
    (∀ x ∈ Q j.castSucc,
      (N : ℝ) / 2 + (b : ℝ) - 1 ≤ (G (χ i j)).crossDegree (Q j.succ) x) ∧
    (∀ y ∈ Q j.succ,
      (N : ℝ) / 2 + (b : ℝ) - 1 ≤ (G (χ i j)).crossDegree (Q j.castSucc) y)

/-- Definitional unfolding of `HasBiteDeg`. -/
lemma hasBiteDeg_def {V ι : Type*} {M b : ℕ} (G : ι → SimpleGraph V)
    [∀ c, DecidableRel (G c).Adj] (χ : Fin b → Fin M → ι)
    (Q : Fin (M + 1) → Finset V) (N : ℕ) :
    HasBiteDeg G χ Q N ↔
      ∀ (i : Fin b) (j : Fin M),
        (∀ x ∈ Q j.castSucc,
          (N : ℝ) / 2 + (b : ℝ) - 1 ≤ (G (χ i j)).crossDegree (Q j.succ) x) ∧
        (∀ y ∈ Q j.succ,
          (N : ℝ) / 2 + (b : ℝ) - 1 ≤ (G (χ i j)).crossDegree (Q j.castSucc) y) := Iff.rfl

/-- Characterization of `HasBiteDeg`. -/
@[simp, grind =]
lemma hasBiteDeg_iff {V ι : Type*} {M b : ℕ} (G : ι → SimpleGraph V)
    [∀ c, DecidableRel (G c).Adj] (χ : Fin b → Fin M → ι)
    (Q : Fin (M + 1) → Finset V) (N : ℕ) :
    HasBiteDeg G χ Q N ↔
      ∀ (i : Fin b) (j : Fin M),
        (∀ x ∈ Q j.castSucc,
          (N : ℝ) / 2 + (b : ℝ) - 1 ≤ (G (χ i j)).crossDegree (Q j.succ) x) ∧
        (∀ y ∈ Q j.succ,
          (N : ℝ) / 2 + (b : ℝ) - 1 ≤ (G (χ i j)).crossDegree (Q j.castSucc) y) := Iff.rfl

private lemma hasBiteDeg_zero {V ι : Type*} {M m b : ℕ} {G : ι → SimpleGraph V}
    [∀ c, DecidableRel (G c).Adj] {χ : Fin (b + 1) → Fin M → ι} {Q : Fin (M + 1) → Finset V}
    (hcard : ∀ r, (Q r).card = m + 1) (hdeg : HasBiteDeg G χ Q (m + 1)) :
    HasStepHall G (χ 0) Q := fun j ↦ by
  have hb0 : (0 : ℝ) ≤ ((b + 1 : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_succ]
    linarith [Nat.cast_nonneg (α := ℝ) b]
  exact ⟨fun x hx ↦ by rw [hcard j.castSucc]; linarith [(hdeg 0 j).1 x hx],
    fun y hy ↦ by rw [hcard j.succ]; linarith [(hdeg 0 j).2 y hy]⟩

private lemma hasBiteDeg_succ {V ι : Type*} [DecidableEq V] {M m b : ℕ}
    {G : ι → SimpleGraph V} [∀ c, DecidableRel (G c).Adj]
    {χ : Fin (b + 1) → Fin M → ι} {Q : Fin (M + 1) → Finset V}
    (hcard : ∀ r, (Q r).card = m + 1) (hdeg : HasBiteDeg G χ Q (m + 1)) (u : Fin (m + 1)) :
    HasBiteDeg G (fun i : Fin b ↦ χ i.succ)
      (stepErase G hcard (hasBiteDeg_zero hcard hdeg) u) m := by
  let hhall := hasBiteDeg_zero hcard hdeg
  have hstep : ∀ (c : ι) (r : Fin (M + 1)) (v : V),
      ((m + 1 : ℕ) : ℝ) / 2 + ((b + 1 : ℕ) : ℝ) - 1 ≤ (G c).crossDegree (Q r) v →
      (m : ℝ) / 2 + (b : ℝ) - 1 ≤ (G c).crossDegree (stepErase G hcard hhall u r) v := by
    intro c r v h1
    have h2 := crossDegree_real_ge_sub_card_diff (G c) (stepErase_subset G hcard hhall u r) v
    have hdiff : ((Q r).card - (stepErase G hcard hhall u r).card : ℕ) = 1 := by
      rw [hcard r, stepErase_card G hcard hhall u r]
      omega
    rw [hdiff] at h2
    push_cast at h1 h2
    linarith
  exact fun i j ↦
    ⟨fun x hx ↦ hstep _ j.succ x
      ((hdeg i.succ j).1 x (stepErase_subset G hcard hhall u j.castSucc hx)),
     fun y hy ↦ hstep _ j.castSucc y
      ((hdeg i.succ j).2 y (stepErase_subset G hcard hhall u j.succ hy))⟩

/-- Choice-sequence carrier for `b` steps of the path-builder algorithm starting from parts of
cardinality `m' + b` and ending with parts of cardinality `m'`. -/
@[expose] def BiteChoices (m' : ℕ) : ℕ → Type
  | 0 => Unit
  | b + 1 => Fin (m' + b + 1) × BiteChoices m' b

/-- Finite-type instance on `BiteChoices m' b`. -/
instance instFintypeBiteChoices (m' : ℕ) : ∀ b, Fintype (BiteChoices m' b)
  | 0 => inferInstanceAs (Fintype Unit)
  | b + 1 => by
    let _ := instFintypeBiteChoices m' b
    exact inferInstanceAs (Fintype (Fin (m' + b + 1) × BiteChoices m' b))

/-- Decidable equality on `BiteChoices m' b`. -/
instance instDecidableEqBiteChoices (m' : ℕ) : ∀ b, DecidableEq (BiteChoices m' b)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | b + 1 => by
    let _ := instDecidableEqBiteChoices m' b
    exact inferInstanceAs (DecidableEq (Fin (m' + b + 1) × BiteChoices m' b))

/-- Every choice space `BiteChoices m' b` is nonempty. -/
instance instNonemptyBiteChoices (m' : ℕ) : ∀ b, Nonempty (BiteChoices m' b)
  | 0 => ⟨()⟩
  | b + 1 => by
    obtain ⟨ω⟩ := instNonemptyBiteChoices m' b
    exact ⟨(⟨0, Nat.succ_pos _⟩, ω)⟩

/-- Residual vertex subsets in each of the `M + 1` parts after running `b` steps of the
path-builder algorithm along choice sequence `ω : BiteChoices m' b`. -/
noncomputable def biteRem {V ι : Type*} [DecidableEq V] {M m' : ℕ}
    (G : ι → SimpleGraph V) [∀ c, DecidableRel (G c).Adj] :
    ∀ {b : ℕ} {χ : Fin b → Fin M → ι} {Q : Fin (M + 1) → Finset V},
      (∀ r, (Q r).card = m' + b) → HasBiteDeg G χ Q (m' + b) →
      BiteChoices m' b → (Fin (M + 1) → Finset V)
  | 0, _, Q, _, _, _ => Q
  | _ + 1, _, _, hcard, hdeg, (u, ω') =>
    biteRem G (stepErase_card G hcard (hasBiteDeg_zero hcard hdeg) u)
      (hasBiteDeg_succ hcard hdeg u) ω'

/-- Family of `b` pattern paths of length `M` extracted by running `b` steps of the path-builder
algorithm along choice sequence `ω : BiteChoices m' b`. -/
noncomputable def bitePaths {V ι : Type*} [DecidableEq V] {M m' : ℕ}
    (G : ι → SimpleGraph V) [∀ c, DecidableRel (G c).Adj] :
    ∀ {b : ℕ} {χ : Fin b → Fin M → ι} {Q : Fin (M + 1) → Finset V},
      (∀ r, (Q r).card = m' + b) → HasBiteDeg G χ Q (m' + b) →
      BiteChoices m' b → (Fin b → Fin (M + 1) → V)
  | 0, _, _, _, _, _ => Fin.elim0
  | _ + 1, _, _, hcard, hdeg, (u, ω') =>
    Fin.cons (stepPath G hcard (hasBiteDeg_zero hcard hdeg) u)
      (bitePaths G (stepErase_card G hcard (hasBiteDeg_zero hcard hdeg) u)
        (hasBiteDeg_succ hcard hdeg u) ω')

/-- Every residual part `biteRem G hcard hdeg ω r` is a subset of `Q r`. -/
lemma biteRem_subset {V ι : Type*} [DecidableEq V] {M m' : ℕ}
    (G : ι → SimpleGraph V) [∀ c, DecidableRel (G c).Adj] :
    ∀ {b : ℕ} {χ : Fin b → Fin M → ι} {Q : Fin (M + 1) → Finset V}
      (hcard : ∀ r, (Q r).card = m' + b) (hdeg : HasBiteDeg G χ Q (m' + b))
      (ω : BiteChoices m' b) (r : Fin (M + 1)), biteRem G hcard hdeg ω r ⊆ Q r
  | 0, _, _, _, _, _, _ => Finset.Subset.refl _
  | _ + 1, _, _, hcard, hdeg, (u, ω'), r =>
    (biteRem_subset G (stepErase_card G hcard (hasBiteDeg_zero hcard hdeg) u)
      (hasBiteDeg_succ hcard hdeg u) ω' r).trans
      (stepErase_subset G hcard (hasBiteDeg_zero hcard hdeg) u r)

/-- Every residual part `biteRem G hcard hdeg ω r` has exact cardinality `m'`. -/
lemma biteRem_card {V ι : Type*} [DecidableEq V] {M m' : ℕ}
    (G : ι → SimpleGraph V) [∀ c, DecidableRel (G c).Adj] :
    ∀ {b : ℕ} {χ : Fin b → Fin M → ι} {Q : Fin (M + 1) → Finset V}
      (hcard : ∀ r, (Q r).card = m' + b) (hdeg : HasBiteDeg G χ Q (m' + b))
      (ω : BiteChoices m' b) (r : Fin (M + 1)), (biteRem G hcard hdeg ω r).card = m'
  | 0, _, _, hcard, _, _, r => hcard r
  | _ + 1, _, _, hcard, hdeg, (u, ω'), r =>
    biteRem_card G (stepErase_card G hcard (hasBiteDeg_zero hcard hdeg) u)
      (hasBiteDeg_succ hcard hdeg u) ω' r

/-- Every vertex `bitePaths G hcard hdeg ω i r` lies in the removed slice `Q r \ biteRem … r`. -/
lemma bitePaths_mem_sdiff_biteRem {V ι : Type*} [DecidableEq V] {M m' : ℕ}
    (G : ι → SimpleGraph V) [∀ c, DecidableRel (G c).Adj] :
    ∀ {b : ℕ} {χ : Fin b → Fin M → ι} {Q : Fin (M + 1) → Finset V}
      (hcard : ∀ r, (Q r).card = m' + b) (hdeg : HasBiteDeg G χ Q (m' + b))
      (ω : BiteChoices m' b) (i : Fin b) (r : Fin (M + 1)),
      bitePaths G hcard hdeg ω i r ∈ Q r \ biteRem G hcard hdeg ω r
  | 0, _, _, _, _, _, i, _ => i.elim0
  | _ + 1, _, _, hcard, hdeg, (u, ω'), i, r => by
    let hhall := hasBiteDeg_zero hcard hdeg
    cases i using Fin.cases with
    | zero =>
      dsimp only [bitePaths, biteRem]
      rw [Fin.cons_zero, Finset.mem_sdiff]
      refine ⟨stepPath_mem G hcard hhall u r, fun hmem ↦ ?_⟩
      have hsub := biteRem_subset G (stepErase_card G hcard hhall u)
        (hasBiteDeg_succ hcard hdeg u) ω' r hmem
      exact (Finset.mem_erase.mp hsub).1 rfl
    | succ j =>
      dsimp only [bitePaths, biteRem]
      rw [Fin.cons_succ]
      have hj := bitePaths_mem_sdiff_biteRem G
        (stepErase_card G hcard hhall u) (hasBiteDeg_succ hcard hdeg u) ω' j r
      rw [Finset.mem_sdiff] at hj ⊢
      exact ⟨stepErase_subset G hcard hhall u r hj.1, hj.2⟩

/-- When the parts `Q` are pairwise disjoint, each `bitePaths G hcard hdeg ω i` is a pattern path
for `χ i`. -/
theorem bitePaths_isPatternPath {V ι : Type*} [DecidableEq V] {M m' : ℕ}
    (G : ι → SimpleGraph V) [∀ c, DecidableRel (G c).Adj] :
    ∀ {b : ℕ} {χ : Fin b → Fin M → ι} {Q : Fin (M + 1) → Finset V},
      (∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (Q r₁) (Q r₂)) →
      ∀ (hcard : ∀ r, (Q r).card = m' + b) (hdeg : HasBiteDeg G χ Q (m' + b))
        (ω : BiteChoices m' b) (i : Fin b),
        IsPatternPath G (χ i) (bitePaths G hcard hdeg ω i)
  | 0, _, _, _, _, _, _, i => i.elim0
  | _ + 1, _, _, hdisj, hcard, hdeg, (u, ω'), i => by
    let hhall := hasBiteDeg_zero hcard hdeg
    cases i using Fin.cases with
    | zero =>
      dsimp only [bitePaths]
      rw [Fin.cons_zero]
      exact stepPath_isPatternPath G hdisj hcard hhall u
    | succ j =>
      dsimp only [bitePaths]
      rw [Fin.cons_succ]
      exact bitePaths_isPatternPath G (stepErase_disjoint G hdisj hcard hhall u)
        (stepErase_card G hcard hhall u) (hasBiteDeg_succ hcard hdeg u) ω' j

/-- When the parts `Q` are pairwise disjoint, distinct paths extracted in `bitePaths` are
vertex-disjoint. -/
theorem bitePaths_disjoint {V ι : Type*} [DecidableEq V] {M m' : ℕ}
    (G : ι → SimpleGraph V) [∀ c, DecidableRel (G c).Adj] :
    ∀ {b : ℕ} {χ : Fin b → Fin M → ι} {Q : Fin (M + 1) → Finset V},
      (∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (Q r₁) (Q r₂)) →
      ∀ (hcard : ∀ r, (Q r).card = m' + b) (hdeg : HasBiteDeg G χ Q (m' + b))
        (ω : BiteChoices m' b) {i₁ i₂ : Fin b},
        i₁ ≠ i₂ →
        Disjoint (patternPathVerts (bitePaths G hcard hdeg ω i₁))
          (patternPathVerts (bitePaths G hcard hdeg ω i₂))
  | 0, _, _, _, _, _, _, i₁, _, _ => i₁.elim0
  | _ + 1, _, _, hdisj, hcard, hdeg, (u, ω'), i₁, i₂, hne => by
    let hhall := hasBiteDeg_zero hcard hdeg
    have hzero_disj : ∀ j,
        Disjoint (patternPathVerts (stepPath G hcard hhall u))
          (patternPathVerts (bitePaths G
            (stepErase_card G hcard hhall u) (hasBiteDeg_succ hcard hdeg u) ω' j)) := by
      intro j
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      obtain ⟨r₁, rfl⟩ := (mem_patternPathVerts_iff _ v).mp hv₁
      obtain ⟨r₂, heq⟩ := (mem_patternPathVerts_iff _ _).mp hv₂
      have hj_mem := (Finset.mem_sdiff.mp (bitePaths_mem_sdiff_biteRem G
        (stepErase_card G hcard hhall u) (hasBiteDeg_succ hcard hdeg u) ω' j r₂)).1
      rw [heq] at hj_mem
      by_cases hr : r₁ = r₂
      · subst hr
        exact (Finset.mem_erase.mp hj_mem).1 rfl
      · exact Finset.disjoint_left.mp (hdisj r₁ r₂ hr)
          (stepPath_mem G hcard hhall u r₁) (stepErase_subset G hcard hhall u r₂ hj_mem)
    cases i₁ using Fin.cases with
    | zero =>
      cases i₂ using Fin.cases with
      | zero => exact absurd rfl hne
      | succ j₂ =>
        dsimp only [bitePaths]
        rw [Fin.cons_zero, Fin.cons_succ]
        exact hzero_disj j₂
    | succ j₁ =>
      cases i₂ using Fin.cases with
      | zero =>
        dsimp only [bitePaths]
        rw [Fin.cons_succ, Fin.cons_zero]
        exact (hzero_disj j₁).symm
      | succ j₂ =>
        dsimp only [bitePaths]
        rw [Fin.cons_succ, Fin.cons_succ]
        exact bitePaths_disjoint G (stepErase_disjoint G hdisj hcard hhall u)
          (stepErase_card G hcard hhall u) (hasBiteDeg_succ hcard hdeg u) ω'
          (fun h ↦ hne (congrArg Fin.succ h))

private lemma card_filter_biteChoices_succ {m' b : ℕ}
    (p : Fin (m' + b + 1) → BiteChoices m' b → Prop) [∀ u ω, Decidable (p u ω)] :
    ((Finset.univ : Finset (BiteChoices m' (b + 1))).filter (fun ω ↦ p ω.1 ω.2)).card =
      ∑ u : Fin (m' + b + 1), ((Finset.univ : Finset (BiteChoices m' b)).filter (p u)).card := by
  have hbij :
      ((Finset.univ : Finset (BiteChoices m' (b + 1))).filter (fun ω ↦ p ω.1 ω.2)).card =
      (((Finset.univ : Finset (Fin (m' + b + 1))) ×ˢ
        (Finset.univ : Finset (BiteChoices m' b))).filter (fun x ↦ p x.1 x.2)).card :=
    Finset.card_bij (fun ω _ ↦ (ω.1, ω.2))
      (fun ω hω ↦ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_univ _⟩, (Finset.mem_filter.mp hω).2⟩)
      (fun _ _ _ _ h ↦ h)
      (fun x hx ↦ ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩)
  rw [hbij]
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]

/-- Exact fiber-counting identity for `biteRem`: for every part `r` and every `m'`-element subset
`U ∈ (Q r).powersetCard m'`, exactly `b!` choice sequences `ω : BiteChoices m' b` leave `U` as the
residual vertex set `biteRem G hcard hdeg ω r`. -/
theorem card_filter_biteRem_eq_factorial {V ι : Type*} [DecidableEq V] {M m' : ℕ}
    (G : ι → SimpleGraph V) [∀ c, DecidableRel (G c).Adj] :
    ∀ {b : ℕ} {χ : Fin b → Fin M → ι} {Q : Fin (M + 1) → Finset V}
      (hcard : ∀ r, (Q r).card = m' + b) (hdeg : HasBiteDeg G χ Q (m' + b))
      (r : Fin (M + 1)) {U : Finset V}, U ∈ (Q r).powersetCard m' →
      ((Finset.univ : Finset (BiteChoices m' b)).filter
        (fun ω ↦ biteRem G hcard hdeg ω r = U)).card = b.factorial
  | 0, _, Q, hcard, hdeg, r, U, hU => by
    rw [Finset.mem_powersetCard] at hU
    have hUQ : U = Q r := Finset.eq_of_subset_of_card_le hU.1 (by have := hcard r; omega)
    subst hUQ
    have hfilt : (Finset.univ : Finset (BiteChoices m' 0)).filter
        (fun ω ↦ biteRem G hcard hdeg ω r = Q r) = Finset.univ :=
      Finset.filter_true_of_mem fun _ _ ↦ rfl
    rw [hfilt, Finset.card_univ]
    rfl
  | b + 1, _, Q, hcard, hdeg, r, U, hU => by
    let hhall := hasBiteDeg_zero hcard hdeg
    rw [Finset.mem_powersetCard] at hU
    have hprod := card_filter_biteChoices_succ (m' := m') (b := b)
      (fun u ω' ↦ biteRem G (stepErase_card G hcard hhall u)
        (hasBiteDeg_succ hcard hdeg u) ω' r = U)
    have hfilt_eq :
        (Finset.univ : Finset (BiteChoices m' (b + 1))).filter
          (fun ω ↦ biteRem G hcard hdeg ω r = U) =
        (Finset.univ : Finset (BiteChoices m' (b + 1))).filter
          (fun ω ↦ biteRem G (stepErase_card G hcard hhall ω.1)
            (hasBiteDeg_succ hcard hdeg ω.1) ω.2 r = U) := rfl
    rw [hfilt_eq, hprod]
    have hinner : ∀ u : Fin (m' + b + 1),
        ((Finset.univ : Finset (BiteChoices m' b)).filter
          (fun ω' ↦ biteRem G (stepErase_card G hcard hhall u)
            (hasBiteDeg_succ hcard hdeg u) ω' r = U)).card =
        if stepPath G hcard hhall u r ∈ U then 0 else b.factorial := fun u ↦ by
      split_ifs with huU
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ω' _ heq
        have hsub := biteRem_subset G (stepErase_card G hcard hhall u)
          (hasBiteDeg_succ hcard hdeg u) ω' r
        rw [heq] at hsub
        exact (Finset.mem_erase.mp (hsub huU)).1 rfl
      · refine card_filter_biteRem_eq_factorial G (stepErase_card G hcard hhall u)
          (hasBiteDeg_succ hcard hdeg u) r ?_
        rw [Finset.mem_powersetCard]
        exact ⟨fun v hv ↦ Finset.mem_erase.mpr ⟨fun hv_eq ↦ huU (hv_eq ▸ hv), hU.1 hv⟩, hU.2⟩
    simp_rw [hinner]
    let goodU : Finset (Fin (m' + b + 1)) :=
      Finset.univ.filter (fun u : Fin (m' + b + 1) ↦ stepPath G hcard hhall u r ∉ U)
    have hsum_eq :
        (∑ u : Fin (m' + b + 1), if stepPath G hcard hhall u r ∈ U then 0 else b.factorial) =
          goodU.card * b.factorial := by
      have hite : ∀ u : Fin (m' + b + 1),
          (if stepPath G hcard hhall u r ∈ U then 0 else b.factorial) =
          if stepPath G hcard hhall u r ∉ U then b.factorial else 0 := fun u ↦ by
        by_cases h : stepPath G hcard hhall u r ∈ U <;> simp [h]
      simp_rw [hite]
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hgood_card : goodU.card = (Q r \ U).card := by
      let eqv := stepPartEquiv G hcard hhall r
      refine Finset.card_bij (fun u _ ↦ (eqv u).1)
        (fun u hu ↦ Finset.mem_sdiff.mpr ⟨(eqv u).2, (Finset.mem_filter.mp hu).2⟩)
        (fun _ _ _ _ h ↦ eqv.injective (Subtype.ext h)) (fun v hv ↦ ?_)
      rw [Finset.mem_sdiff] at hv
      refine ⟨eqv.symm ⟨v, hv.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      simpa only [stepPath, eqv, Equiv.apply_symm_apply] using hv.2
    have hsdiff_card : (Q r \ U).card = b + 1 := by
      have hs := Finset.card_sdiff_add_card_eq_card hU.1
      rw [hcard r, hU.2] at hs
      omega
    rw [hsum_eq, hgood_card, hsdiff_card, Nat.factorial_succ]

/-- Under the uniform probability measure on `BiteChoices m' b`, the residual part `biteRem · r`
is uniformly distributed on `(Q r).powersetCard m'` for every part index `r`. -/
theorem hasLaw_biteRem_uniformOn {V ι : Type*} [Countable V] [DecidableEq V] {M m' b : ℕ}
    (G : ι → SimpleGraph V) [∀ c, DecidableRel (G c).Adj]
    {χ : Fin b → Fin M → ι} {Q : Fin (M + 1) → Finset V}
    (hcard : ∀ r, (Q r).card = m' + b) (hdeg : HasBiteDeg G χ Q (m' + b))
    [MeasurableSpace (Finset V)] [MeasurableSingletonClass (Finset V)]
    [MeasurableSpace (BiteChoices m' b)] [MeasurableSingletonClass (BiteChoices m' b)]
    (r : Fin (M + 1)) :
    HasLaw (fun ω : BiteChoices m' b ↦ biteRem G hcard hdeg ω r)
      (uniformOn (((Q r).powersetCard m') : Set (Finset V)))
      (uniformOn (Set.univ : Set (BiteChoices m' b))) :=
  hasLaw_uniformOn_of_fiber_card (Nat.factorial_pos b)
    (fun ω ↦ Finset.mem_powersetCard.mpr ⟨biteRem_subset G hcard hdeg ω r,
      biteRem_card G hcard hdeg ω r⟩)
    (fun _ hU ↦ card_filter_biteRem_eq_factorial G hcard hdeg r hU)

/-- Under the uniform probability measure on `BiteChoices m' b`, for every color `c`, part `r`,
and vertex `v`, the residual cross-degree `(G c).crossDegree (biteRem G hcard hdeg ω r) v` has
hypergeometric distribution `hypergeometricMeasure (m' + b) ((G c).crossDegree (Q r) v) m'`. -/
theorem hasLaw_crossDegree_biteRem_hypergeometric {V ι : Type*} [Countable V] [DecidableEq V]
    {M m' b : ℕ} (G : ι → SimpleGraph V) [∀ c, DecidableRel (G c).Adj]
    {χ : Fin b → Fin M → ι} {Q : Fin (M + 1) → Finset V}
    (hcard : ∀ r, (Q r).card = m' + b) (hdeg : HasBiteDeg G χ Q (m' + b))
    [MeasurableSpace (Finset V)] [MeasurableSingletonClass (Finset V)]
    [MeasurableSpace (BiteChoices m' b)] [MeasurableSingletonClass (BiteChoices m' b)]
    (c : ι) (r : Fin (M + 1)) (v : V) :
    HasLaw (fun ω : BiteChoices m' b ↦ (G c).crossDegree (biteRem G hcard hdeg ω r) v)
      (TauCeti.Probability.hypergeometricMeasure (m' + b) ((G c).crossDegree (Q r) v) m')
      (uniformOn (Set.univ : Set (BiteChoices m' b))) := by
  let t : Finset V := (G c).crossNeighbors (Q r) v
  have hinter := ProbabilityTheory.HasLaw.card_inter_hypergeometricMeasure
    (t := t) (hasLaw_biteRem_uniformOn G hcard hdeg r)
  have hQt : (Q r ∩ t).card = (G c).crossDegree (Q r) v := by
    rw [(G c).crossDegree_def]
    congr 1
    ext u
    simp only [t, Finset.mem_inter, SimpleGraph.mem_crossNeighbors_iff]
    tauto
  rw [hcard r, hQt] at hinter
  have hfun : (fun ω : BiteChoices m' b ↦ (biteRem G hcard hdeg ω r ∩ t).card) =
      (fun ω ↦ (G c).crossDegree (biteRem G hcard hdeg ω r) v) := by
    ext ω
    rw [(G c).crossDegree_def]
    congr 1
    ext u
    simp only [t, Finset.mem_inter, SimpleGraph.mem_crossNeighbors_iff]
    exact ⟨fun ⟨hu_rem, _, hadj⟩ ↦ ⟨hu_rem, hadj⟩,
      fun ⟨hu_rem, hadj⟩ ↦ ⟨hu_rem, biteRem_subset G hcard hdeg ω r hu_rem, hadj⟩⟩
  rwa [hfun] at hinter

end BiteProcess

/-! ### 3. Concrete two-step non-complete witness on `Fin 8` -/

section Witness

/-- Non-complete two-color bipartite graph collection on `Fin 8` across `{0, 1, 2, 3}` and
`{4, 5, 6, 7}`: color `0` deletes the parallel matching `u.val + 4 = v.val`, and color `1` deletes
the shifted matching `(u.val + 1) % 4 + 4 = v.val`, giving every vertex cross-degree `3`. -/
def biteWitnessCollection (c : Fin 2) : SimpleGraph (Fin 8) where
  Adj u v :=
    if c = 0 then
      (u.val < 4 ∧ 4 ≤ v.val ∧ u.val + 4 ≠ v.val) ∨
      (v.val < 4 ∧ 4 ≤ u.val ∧ v.val + 4 ≠ u.val)
    else
      (u.val < 4 ∧ 4 ≤ v.val ∧ (u.val + 1) % 4 + 4 ≠ v.val) ∨
      (v.val < 4 ∧ 4 ≤ u.val ∧ (v.val + 1) % 4 + 4 ≠ u.val)
  symm := ⟨fun u v h ↦ by
    split_ifs at h ⊢
    · exact h.elim Or.inr Or.inl
    · exact h.elim Or.inr Or.inl⟩
  loopless := ⟨fun v h ↦ by
    split_ifs at h <;> rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega⟩

/-- Adjacency characterization for `biteWitnessCollection`. -/
@[simp, grind =]
lemma biteWitnessCollection_adj (c : Fin 2) (u v : Fin 8) :
    (biteWitnessCollection c).Adj u v ↔
      if c = 0 then
        (u.val < 4 ∧ 4 ≤ v.val ∧ u.val + 4 ≠ v.val) ∨
        (v.val < 4 ∧ 4 ≤ u.val ∧ v.val + 4 ≠ u.val)
      else
        (u.val < 4 ∧ 4 ≤ v.val ∧ (u.val + 1) % 4 + 4 ≠ v.val) ∨
        (v.val < 4 ∧ 4 ≤ u.val ∧ (v.val + 1) % 4 + 4 ≠ u.val) := Iff.rfl

/-- Computable `DecidableRel` instance on `(biteWitnessCollection c).Adj`. -/
scoped instance instDecidableRelBiteWitnessCollection (c : Fin 2) :
    DecidableRel (biteWitnessCollection c).Adj :=
  fun u v ↦ decidable_of_iff _ (biteWitnessCollection_adj c u v).symm

/-- Balanced two-part partition `{0, 1, 2, 3}`, `{4, 5, 6, 7}` of `Fin 8`. -/
def finEightBiteParts : Fin 2 → Finset (Fin 8) := fun r ↦
  if r = 0 then {0, 1, 2, 3} else {4, 5, 6, 7}

/-- Evaluation of `finEightBiteParts` at part `r`. -/
@[simp, grind =]
lemma finEightBiteParts_apply (r : Fin 2) :
    finEightBiteParts r = if r = 0 then {0, 1, 2, 3} else {4, 5, 6, 7} := by rfl

/-- Concrete non-vacuity witness on `Fin 8` (`M = 1, m' = 2, b = 2`): `biteWitnessCollection`
consists of two distinct non-complete graphs satisfying `HasBiteDeg` for `b = 2` distinct edge
colors, yielding two vertex-disjoint pattern paths and residual fiber size `2! = 2`. -/
theorem exists_nontrivial_bitePaths_fin_eight :
    biteWitnessCollection 0 ≠ biteWitnessCollection 1 ∧
    biteWitnessCollection 0 ≠ ⊤ ∧
    (∀ r₁ r₂ : Fin 2, r₁ ≠ r₂ → Disjoint (finEightBiteParts r₁) (finEightBiteParts r₂)) ∧
    (∃ (hcard : ∀ r : Fin 2, (finEightBiteParts r).card = 2 + 2)
       (hdeg : HasBiteDeg biteWitnessCollection ![![0], ![1]] finEightBiteParts (2 + 2)),
      (∀ (ω : BiteChoices 2 2) (i : Fin 2),
        IsPatternPath biteWitnessCollection (![![0], ![1]] i)
          (bitePaths biteWitnessCollection hcard hdeg ω i)) ∧
      (∀ ω : BiteChoices 2 2,
        Disjoint (patternPathVerts (bitePaths biteWitnessCollection hcard hdeg ω 0))
          (patternPathVerts (bitePaths biteWitnessCollection hcard hdeg ω 1)))) := by
  have hdisj : ∀ r₁ r₂ : Fin 2, r₁ ≠ r₂ →
      Disjoint (finEightBiteParts r₁) (finEightBiteParts r₂) := by
    simp only [finEightBiteParts_apply]; decide
  have hcard : ∀ r : Fin 2, (finEightBiteParts r).card = 2 + 2 := by
    simp only [finEightBiteParts_apply]; decide
  have hdeg : HasBiteDeg biteWitnessCollection ![![0], ![1]] finEightBiteParts (2 + 2) := by
    rw [hasBiteDeg_iff]
    intro i j
    have hj : j = 0 := Fin.ext (by omega)
    subst hj
    have hval : ((2 + 2 : ℕ) : ℝ) / 2 + ((2 : ℕ) : ℝ) - 1 = 3 := by norm_num
    rw [hval, show (0 : Fin 1).castSucc = (0 : Fin 2) from rfl,
      show (0 : Fin 1).succ = (1 : Fin 2) from rfl]
    simp only [finEightBiteParts_apply, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    have hchk : ∀ c : Fin 2,
        (∀ x ∈ ({0, 1, 2, 3} : Finset (Fin 8)),
          (3 : ℝ) ≤ (biteWitnessCollection c).crossDegree {4, 5, 6, 7} x) ∧
        (∀ y ∈ ({4, 5, 6, 7} : Finset (Fin 8)),
          (3 : ℝ) ≤ (biteWitnessCollection c).crossDegree {0, 1, 2, 3} y) := fun c ↦
      ⟨fun x hx ↦ by
        rw [SimpleGraph.crossDegree_def, SimpleGraph.crossNeighbors_def]
        exact_mod_cast (show 3 ≤ (({4, 5, 6, 7} : Finset (Fin 8)).filter
          (fun u ↦ (biteWitnessCollection c).Adj x u)).card by
          simp only [biteWitnessCollection_adj]; revert c x hx; decide),
       fun y hy ↦ by
        rw [SimpleGraph.crossDegree_def, SimpleGraph.crossNeighbors_def]
        exact_mod_cast (show 3 ≤ (({0, 1, 2, 3} : Finset (Fin 8)).filter
          (fun u ↦ (biteWitnessCollection c).Adj y u)).card by
          simp only [biteWitnessCollection_adj]; revert c y hy; decide)⟩
    exact hchk _
  refine ⟨fun heq ↦ ?_, fun htop ↦ ?_, hdisj, hcard, hdeg,
    fun ω i ↦ bitePaths_isPatternPath biteWitnessCollection hdisj hcard hdeg ω i,
    fun ω ↦ bitePaths_disjoint biteWitnessCollection hdisj hcard hdeg ω (by decide)⟩
  · have h05 : (biteWitnessCollection 0).Adj 0 5 := by rw [biteWitnessCollection_adj]; decide
    rw [heq, biteWitnessCollection_adj] at h05
    exact absurd h05 (by decide)
  · have h04 : (⊤ : SimpleGraph (Fin 8)).Adj 0 4 := by decide
    rw [← htop, biteWitnessCollection_adj] at h04
    exact absurd h04 (by decide)

end Witness

end Papers.arxiv_2310_04138
