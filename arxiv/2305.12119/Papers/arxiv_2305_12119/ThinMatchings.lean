module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nima Anari, Moses Charikar, Prasanna
   Ramakrishnan, "Distortion in metric matching with ordinal preferences", arXiv:2305.12119,
   https://arxiv.org/abs/2305.12119, DOI: https://doi.org/10.1145/3580507.3597740. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2305_12119.Bourgain
public import Papers.arxiv_2305_12119.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rounding Randomized Mechanisms and Thin Matchings

Formalizes Section 6 (`sec:thin`, `main.tex:449-535`) of Nima Anari, Moses Charikar, and
Prasanna Ramakrishnan, *Distortion in metric matching with ordinal preferences*
(`arXiv:2305.12119`).

## Main definitions

- `IsMetricRoundingFactor` & `optMetricRoundingFactor`: metric rounding factor `α(n)`
  (`q:rtod`, `main.tex:452-455`).
- `IsThinMatching`, `IsThinMatchingFactor` & `optThinMatchingFactor`: `β`-thin perfect matchings
  and optimal thinness `β(n)` (`q:thin-mts`, `main.tex:465-469`).
- `IsThinTree`: `β`-thin spanning trees (`main.tex:503-506`).
- `ThinMatchingsConjecture`: open conjecture that `β(n) = O(1)` (`conj:thin-matchings`,
  `main.tex:517-519`).

## Main results

- `rounding_distortion_transfer`: any metric rounding factor `α` converts a distortion-`D`
  randomized mechanism into a distortion-`α D` deterministic mechanism (`main.tex:457`).
- `hall_metric_rounding_sq`: `α(n) ≤ n^2` via Hall's marriage theorem on edges of weight
  `≥ 1 / n^2` (`main.tex:459-460`).
- `thin_matching_rounding_log_factors`: `β(n) ≤ α(n) ≤ O(log n) · β(n)` (`prop:log-factors`,
  `main.tex:472-495`), proved unconditionally using `bourgain_cut_embedding`.
- `cycle_non_concentration`: the `4k`-cycle counterexample showing non-concentration of
  distributions over perfect matchings (`fig:non-concentration`, `main.tex:526-534`).

## References

- N. Anari, M. Charikar, P. Ramakrishnan, *Distortion in metric matching with ordinal preferences*,
  EC 2023 / `arXiv:2305.12119`, Section 6 (`sec:thin`).
-/

public section

namespace Papers.arxiv_2305_12119

open Finset
open Cslib.GameTheory.RandomAssignment (Profile)
open Cslib.Algorithms.Lean.StableMatching (Matching)

/-! ### Metric rounding (`q:rtod`) and thin matchings (`q:thin-mts`) -/

/-- Question `q:rtod` (`main.tex:452-455`): `α ≥ 0` is a valid metric rounding factor on `n`
agents if every fractional perfect matching `p ∈ doublyStochastic ℝ (Fin n)` admits a perfect
matching `M` whose cost is at most `α` times `fracCost d p` simultaneously for *all*
pseudometrics `d` on `Fin n ⊕ Fin n`. -/
def IsMetricRoundingFactor (n : ℕ) (α : ℝ) : Prop :=
  0 ≤ α ∧ ∀ p : Matrix (Fin n) (Fin n) ℝ, p ∈ doublyStochastic ℝ (Fin n) →
    ∃ M : Matching n, ∀ d : PseudoMetricSpace (Fin n ⊕ Fin n),
      matchingCost d M ≤ α * fracCost d p

/-- Optimal metric rounding factor `α(n)` for Question `q:rtod`. -/
noncomputable def optMetricRoundingFactor (n : ℕ) : ℝ :=
  sInf { α : ℝ | IsMetricRoundingFactor n α }

/-- Question `q:thin-mts` (`main.tex:465-469`): a perfect matching `M` is `β`-thin with respect to
a fractional matching `p` if every cut `(S, Sᶜ)` of `Fin n ⊕ Fin n` satisfies
`|M ∩ (S × Sᶜ)| ≤ β * cutWeight p S`. -/
def IsThinMatching {n : ℕ} (p : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) (M : Matching n) : Prop :=
  ∀ S : Finset (Fin n ⊕ Fin n), matchingCutCount M S ≤ β * cutWeight p S

/-- `β ≥ 0` is a valid thin-matching factor on `n` agents if every fractional perfect matching
admits a `β`-thin perfect matching (`q:thin-mts`, `main.tex:465-469`). -/
def IsThinMatchingFactor (n : ℕ) (β : ℝ) : Prop :=
  0 ≤ β ∧ ∀ p : Matrix (Fin n) (Fin n) ℝ, p ∈ doublyStochastic ℝ (Fin n) →
    ∃ M : Matching n, IsThinMatching p β M

/-- Optimal thin-matching factor `β(n)` for Question `q:thin-mts`. -/
noncomputable def optThinMatchingFactor (n : ℕ) : ℝ :=
  sInf { β : ℝ | IsThinMatchingFactor n β }

/-- Rounding transfer (`main.tex:457`): if `α` is a metric rounding factor and a randomized
mechanism `φ` guarantees distortion `D` on all consistent metrics, then there exists a
deterministic mechanism guaranteeing distortion `α * D`. -/
theorem rounding_distortion_transfer {n : ℕ} {α D : ℝ}
    (hα : IsMetricRoundingFactor n α) {φ : RandMechanism n}
    (hφ_feas : ∀ P : Profile n, φ P ∈ doublyStochastic ℝ (Fin n))
    (hφ_dist : ∀ (P : Profile n) (d : PseudoMetricSpace (Fin n ⊕ Fin n)),
      ConsistentMetric P d → fracCost d (φ P) ≤ D * optCost d) :
    ∃ mech : DetMechanism n,
      ∀ (P : Profile n) (d : PseudoMetricSpace (Fin n ⊕ Fin n)),
        ConsistentMetric P d → matchingCost d (mech P) ≤ (α * D) * optCost d := by
  have hex : ∀ P : Profile n, ∃ M : Matching n,
      ∀ d : PseudoMetricSpace (Fin n ⊕ Fin n), matchingCost d M ≤ α * fracCost d (φ P) :=
    fun P ↦ hα.2 (φ P) (hφ_feas P)
  choose mech hmech using hex
  refine ⟨mech, fun P d hcon ↦ ?_⟩
  calc
    matchingCost d (mech P) ≤ α * fracCost d (φ P) := hmech P d
    _ ≤ α * (D * optCost d) := mul_le_mul_of_nonneg_left (hφ_dist P d hcon) hα.1
    _ = (α * D) * optCost d := by ring

/-- Hall's theorem upper bound (`main.tex:459-460`): for every `n : ℕ`, `α = n^2` is a valid metric
rounding factor. The subgraph of edges with `p a b ≥ 1 / n^2` satisfies Hall's marriage condition
and thus contains a perfect matching `M`, which satisfies `matchingCost d M ≤ n^2 * fracCost d p`
for every pseudometric `d`. -/
theorem hall_metric_rounding_sq (n : ℕ) : IsMetricRoundingFactor n ((n : ℝ) ^ 2) := by
  classical
  refine ⟨by positivity, fun p hp ↦ ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨Equiv.refl (Fin 0), fun d ↦ ?_⟩
    simp [matchingCost_eq, fracCost_eq]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hnsq_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    let nbr : Fin n → Finset (Fin n) := fun a ↦
      Finset.univ.filter fun b : Fin n ↦ (1 : ℝ) / ((n : ℝ) ^ 2) ≤ p a b
    have hHall : ∀ S : Finset (Fin n), S.card ≤ (S.biUnion nbr).card := by
      intro S
      by_contra hlt
      push Not at hlt
      have hcard_le : (S.biUnion nbr).card + 1 ≤ S.card := hlt
      have hp_nn : ∀ a b, 0 ≤ p a b := (mem_doublyStochastic.1 hp).1
      have hrow : ∀ a : Fin n, ∑ b : Fin n, p a b = 1 := by
        intro a; have h := congr_fun (mem_doublyStochastic.1 hp).2.1 a
        simpa [Matrix.mulVec, dotProduct] using h
      have hcol : ∀ b : Fin n, ∑ a : Fin n, p a b = 1 := by
        intro b; have h := congr_fun (mem_doublyStochastic.1 hp).2.2 b
        simpa [Matrix.vecMul, dotProduct] using h
      let N := S.biUnion nbr
      have htotal : ∑ a ∈ S, ∑ b : Fin n, p a b = (S.card : ℝ) := by simp [hrow]
      have hinside : ∑ a ∈ S, ∑ b ∈ N, p a b ≤ (N.card : ℝ) := by
        have hcomm : ∑ a ∈ S, ∑ b ∈ N, p a b = ∑ b ∈ N, ∑ a ∈ S, p a b := Finset.sum_comm
        rw [hcomm]
        calc
          ∑ b ∈ N, ∑ a ∈ S, p a b
              ≤ ∑ b ∈ N, ∑ a : Fin n, p a b :=
                Finset.sum_le_sum fun b _ ↦
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ ↦ hp_nn a b
          _ = (N.card : ℝ) := by simp [hcol]
      have hsplit : ∑ a ∈ S, ∑ b : Fin n, p a b =
          (∑ a ∈ S, ∑ b ∈ N, p a b) + (∑ a ∈ S, ∑ b ∈ Nᶜ, p a b) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ (Finset.sum_add_sum_compl N (fun b ↦ p a b)).symm
      have hesc_ge : (1 : ℝ) ≤ ∑ a ∈ S, ∑ b ∈ Nᶜ, p a b := by
        have hcardR : (N.card : ℝ) + 1 ≤ (S.card : ℝ) := by exact_mod_cast hcard_le
        linarith
      -- Every pair `(a, b) ∈ S × Nᶜ` has `p a b < 1 / n^2`!
      have hsmall : ∀ a ∈ S, ∀ b ∈ Nᶜ, p a b < 1 / ((n : ℝ) ^ 2) := by
        intro a ha b hb
        by_contra hge
        push Not at hge
        have hb_nbr : b ∈ nbr a := Finset.mem_filter.2 ⟨Finset.mem_univ _, hge⟩
        have hb_N : b ∈ N := Finset.mem_biUnion.2 ⟨a, ha, hb_nbr⟩
        exact (Finset.mem_compl.1 hb) hb_N
      -- Since `S` is nonempty (card ≥ N.card + 1 ≥ 1) and `Nᶜ` is nonempty (card = n - N.card ≥ 1),
      -- the sum over `S × Nᶜ` is strictly less than `|S| * |Nᶜ| / n^2 ≤ 1`.
      have hN_lt : N.card < S.card := hlt
      have hS_ne : S.Nonempty := Finset.card_pos.1 (by omega)
      have hNc_ne : Nᶜ.Nonempty := by
        rw [← Finset.card_pos]
        have hleS : S.card ≤ n := by
          calc S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
            _ = n := Fintype.card_fin n
        have hadd := Finset.card_add_card_compl N
        rw [Fintype.card_fin] at hadd
        omega
      have hesc_lt : ∑ a ∈ S, ∑ b ∈ Nᶜ, p a b <
          ∑ _a ∈ S, ∑ _b ∈ Nᶜ, (1 : ℝ) / ((n : ℝ) ^ 2) :=
        Finset.sum_lt_sum_of_nonempty hS_ne fun a ha ↦
          Finset.sum_lt_sum_of_nonempty hNc_ne fun b hb ↦ hsmall a ha b hb
      have hbound : ∑ _a ∈ S, ∑ _b ∈ Nᶜ, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        have hSc : (S.card : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (show S.card ≤ n from
            le_trans (Finset.card_le_univ S) (by rw [Fintype.card_fin]))
        have hNc : (Nᶜ.card : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (show Nᶜ.card ≤ n from
            le_trans (Finset.card_le_univ Nᶜ) (by rw [Fintype.card_fin]))
        have hprod : (S.card : ℝ) * (Nᶜ.card : ℝ) ≤ (n : ℝ) ^ 2 := by
          have : (S.card : ℝ) * (Nᶜ.card : ℝ) ≤ (n : ℝ) * (n : ℝ) :=
            mul_le_mul hSc hNc (by positivity) (by positivity)
          linarith [sq (n : ℝ)]
        have hrew : (S.card : ℝ) * ((Nᶜ.card : ℝ) * (1 / (n : ℝ) ^ 2)) =
            ((S.card : ℝ) * (Nᶜ.card : ℝ)) / (n : ℝ) ^ 2 := by ring
        rw [hrew, div_le_one hnsq_pos]
        exact hprod
      linarith
    obtain ⟨f, hf_inj, hf_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective nbr).1 hHall
    let M : Matching n := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf_inj)
    refine ⟨M, fun d ↦ ?_⟩
    rw [matchingCost_eq, fracCost_eq]
    have hM_ge : ∀ a : Fin n, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ p a (M a) := fun a ↦
      (Finset.mem_filter.1 (hf_mem a)).2
    have hp_nn : ∀ a b, 0 ≤ p a b := (mem_doublyStochastic.1 hp).1
    have hfrac_ge : (1 : ℝ) / ((n : ℝ) ^ 2) * ∑ a : Fin n, abDist d a (M a) ≤
        ∑ a : Fin n, ∑ b : Fin n, p a b * abDist d a b := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      calc
        (1 : ℝ) / ((n : ℝ) ^ 2) * abDist d a (M a)
            ≤ p a (M a) * abDist d a (M a) :=
              mul_le_mul_of_nonneg_right (hM_ge a) (abDist_nonneg d a (M a))
        _ ≤ ∑ b : Fin n, p a b * abDist d a b :=
              Finset.single_le_sum (f := fun b ↦ p a b * abDist d a b)
                (fun b _ ↦ mul_nonneg (hp_nn a b) (abDist_nonneg d a b)) (Finset.mem_univ (M a))
    have hmul := mul_le_mul_of_nonneg_left hfrac_ge (le_of_lt hnsq_pos)
    have hcancel : (n : ℝ) ^ 2 * ((1 : ℝ) / ((n : ℝ) ^ 2) * ∑ a : Fin n, abDist d a (M a)) =
        ∑ a : Fin n, abDist d a (M a) := by
      field_simp [ne_of_gt hnsq_pos]
    linarith

/-! ### Proposition `prop:log-factors`: equivalence up to `O(log n)` via Bourgain -/

/-- First direction of Proposition `prop:log-factors` (`main.tex:479-480`): any metric rounding
factor `α` is also a thin-matching factor, by applying the metric rounding guarantee to every
cut metric `cutMetric S`. -/
theorem thinMatching_of_metricRounding {n : ℕ} {α : ℝ} (hα : IsMetricRoundingFactor n α) :
    IsThinMatchingFactor n α := by
  refine ⟨hα.1, fun p hp ↦ ?_⟩
  obtain ⟨M, hM⟩ := hα.2 p hp
  refine ⟨M, fun S ↦ ?_⟩
  rw [matchingCutCount_eq, cutWeight_eq]
  exact hM (cutMetric S)

/-- Core lifting lemma used in both Section 6 (`prop:log-factors`) and Section 7 (`thm:high-prob`):
if a matching `M` (or partial matching) is `β`-thin for `p` across all cuts of `Fin n ⊕ Fin n`,
then for *every* pseudometric `d` on `Fin n ⊕ Fin n`,
`matchingCost d M ≤ 72 * (⌊log₂(2n)⌋ + 1) * β * fracCost d p`. -/
theorem matchingCost_le_bourgain_of_thin {n : ℕ} {p : Matrix (Fin n) (Fin n) ℝ}
    (hp0 : ∀ a b, 0 ≤ p a b) {β : ℝ} (hβ : 0 ≤ β) {M : Matching n}
    (hthin : IsThinMatching p β M) (d : PseudoMetricSpace (Fin n ⊕ Fin n)) :
    matchingCost d M ≤ 72 * ((Nat.log 2 (2 * n) : ℝ) + 1) * β * fracCost d p := by
  obtain ⟨γ, hγ_nn, hγ_bd⟩ := bourgain_cut_embedding d
  have hcard : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  set C : ℝ := 72 * ((Nat.log 2 (2 * n) : ℝ) + 1)
  have hC_nn : 0 ≤ C := by positivity
  have hupper_ab : ∀ a b : Fin n,
      abDist d a b ≤ C * ∑ S : Finset (Fin n ⊕ Fin n), γ S * abDist (cutMetric S) a b := by
    intro a b
    have h2 := (hγ_bd (.inl a) (.inr b)).2
    rw [hcard] at h2
    simp only [abDist_eq, cutMetric_dist]
    exact h2
  have hlower_ab : ∀ a b : Fin n,
      ∑ S : Finset (Fin n ⊕ Fin n), γ S * abDist (cutMetric S) a b ≤ abDist d a b := by
    intro a b
    simp only [abDist_eq, cutMetric_dist]
    exact (hγ_bd (.inl a) (.inr b)).1
  rw [matchingCost_eq, fracCost_eq]
  calc
    ∑ a : Fin n, abDist d a (M a)
        ≤ ∑ a : Fin n, C * ∑ S : Finset (Fin n ⊕ Fin n), γ S * abDist (cutMetric S) a (M a) :=
          Finset.sum_le_sum fun a _ ↦ hupper_ab a (M a)
    _ = C * ∑ S : Finset (Fin n ⊕ Fin n), γ S * matchingCutCount M S := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [matchingCutCount_eq, matchingCost_eq, Finset.mul_sum]
    _ ≤ C * ∑ S : Finset (Fin n ⊕ Fin n), γ S * (β * cutWeight p S) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S _ ↦ ?_) hC_nn
          exact mul_le_mul_of_nonneg_left (hthin S) (hγ_nn S)
    _ = (C * β) * ∑ S : Finset (Fin n ⊕ Fin n), γ S * cutWeight p S := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ ↦ by ring
    _ = (C * β) * ∑ a : Fin n, ∑ b : Fin n,
          p a b * ∑ S : Finset (Fin n ⊕ Fin n), γ S * abDist (cutMetric S) a b := by
          congr 1
          have hstep : ∀ S : Finset (Fin n ⊕ Fin n),
              γ S * cutWeight p S =
                ∑ a : Fin n, ∑ b : Fin n, p a b * (γ S * abDist (cutMetric S) a b) := by
            intro S
            rw [cutWeight_eq, fracCost_eq, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ by ring
          simp_rw [hstep]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← Finset.mul_sum]
    _ ≤ (C * β) * ∑ a : Fin n, ∑ b : Fin n, p a b * abDist d a b := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦
            Finset.sum_le_sum fun b _ ↦ ?_) (mul_nonneg hC_nn hβ)
          exact mul_le_mul_of_nonneg_left (hlower_ab a b) (hp0 a b)

/-- Partial-matching version of `matchingCost_le_bourgain_of_thin` (used in Section 7
`thm:high-prob`): if a partial matching `M` satisfies
`partialMatchingCutCount M S ≤ β * cutWeight p S` for every cut `S`, then
`partialMatchingCost d M ≤ 72 * (⌊log₂(2n)⌋ + 1) * β * fracCost d p`
simultaneously for every pseudometric `d`. -/
theorem partialMatchingCost_le_bourgain_of_thin {n : ℕ} {p : Matrix (Fin n) (Fin n) ℝ}
    (hp0 : ∀ a b, 0 ≤ p a b) {β : ℝ} (hβ : 0 ≤ β) {M : Finset (Fin n × Fin n)}
    (hthin : ∀ S : Finset (Fin n ⊕ Fin n), partialMatchingCutCount M S ≤ β * cutWeight p S)
    (d : PseudoMetricSpace (Fin n ⊕ Fin n)) :
    partialMatchingCost d M ≤ 72 * ((Nat.log 2 (2 * n) : ℝ) + 1) * β * fracCost d p := by
  obtain ⟨γ, hγ_nn, hγ_bd⟩ := bourgain_cut_embedding d
  have hcard : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  set C : ℝ := 72 * ((Nat.log 2 (2 * n) : ℝ) + 1)
  have hC_nn : 0 ≤ C := by positivity
  have hupper_ab : ∀ a b : Fin n,
      abDist d a b ≤ C * ∑ S : Finset (Fin n ⊕ Fin n), γ S * abDist (cutMetric S) a b := by
    intro a b
    have h2 := (hγ_bd (.inl a) (.inr b)).2
    rw [hcard] at h2
    simp only [abDist_eq, cutMetric_dist]
    exact h2
  have hlower_ab : ∀ a b : Fin n,
      ∑ S : Finset (Fin n ⊕ Fin n), γ S * abDist (cutMetric S) a b ≤ abDist d a b := by
    intro a b
    simp only [abDist_eq, cutMetric_dist]
    exact (hγ_bd (.inl a) (.inr b)).1
  rw [partialMatchingCost_eq, fracCost_eq]
  calc
    ∑ e ∈ M, abDist d e.1 e.2
        ≤ ∑ e ∈ M, C * ∑ S : Finset (Fin n ⊕ Fin n), γ S * abDist (cutMetric S) e.1 e.2 :=
          Finset.sum_le_sum fun e _ ↦ hupper_ab e.1 e.2
    _ = C * ∑ S : Finset (Fin n ⊕ Fin n), γ S * partialMatchingCutCount M S := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [partialMatchingCutCount_eq, partialMatchingCost_eq, Finset.mul_sum]
    _ ≤ C * ∑ S : Finset (Fin n ⊕ Fin n), γ S * (β * cutWeight p S) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S _ ↦ ?_) hC_nn
          exact mul_le_mul_of_nonneg_left (hthin S) (hγ_nn S)
    _ = (C * β) * ∑ S : Finset (Fin n ⊕ Fin n), γ S * cutWeight p S := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ ↦ by ring
    _ = (C * β) * ∑ a : Fin n, ∑ b : Fin n,
          p a b * ∑ S : Finset (Fin n ⊕ Fin n), γ S * abDist (cutMetric S) a b := by
          congr 1
          have hstep : ∀ S : Finset (Fin n ⊕ Fin n),
              γ S * cutWeight p S =
                ∑ a : Fin n, ∑ b : Fin n, p a b * (γ S * abDist (cutMetric S) a b) := by
            intro S
            rw [cutWeight_eq, fracCost_eq, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ by ring
          simp_rw [hstep]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← Finset.mul_sum]
    _ ≤ (C * β) * ∑ a : Fin n, ∑ b : Fin n, p a b * abDist d a b := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦
            Finset.sum_le_sum fun b _ ↦ ?_) (mul_nonneg hC_nn hβ)
          exact mul_le_mul_of_nonneg_left (hlower_ab a b) (hp0 a b)

/-- Second direction of Proposition `prop:log-factors` (`main.tex:482-494`): any thin-matching
factor `β` yields a metric rounding factor `72 * (⌊log₂(2n)⌋ + 1) * β`. -/
theorem metricRounding_of_thinMatching {n : ℕ} {β : ℝ} (hβ : IsThinMatchingFactor n β) :
    IsMetricRoundingFactor n (72 * ((Nat.log 2 (2 * n) : ℝ) + 1) * β) := by
  refine ⟨by have := hβ.1; positivity, fun p hp ↦ ?_⟩
  obtain ⟨M, hM⟩ := hβ.2 p hp
  exact ⟨M, fun d ↦ matchingCost_le_bourgain_of_thin (mem_doublyStochastic.1 hp).1 hβ.1 hM d⟩

/-- Proposition `prop:log-factors` (`main.tex:472-495`): the optimal thin-matching factor `β(n)`
and optimal metric rounding factor `α(n)` satisfy
`β(n) ≤ α(n) ≤ 72 * (⌊log₂(2n)⌋ + 1) * β(n)`. -/
theorem thin_matching_rounding_log_factors (n : ℕ) :
    optThinMatchingFactor n ≤ optMetricRoundingFactor n ∧
    optMetricRoundingFactor n ≤
      72 * ((Nat.log 2 (2 * n) : ℝ) + 1) * optThinMatchingFactor n := by
  have hA_ne : ({ α : ℝ | IsMetricRoundingFactor n α }).Nonempty :=
    ⟨(n : ℝ) ^ 2, hall_metric_rounding_sq n⟩
  have hB_ne : ({ β : ℝ | IsThinMatchingFactor n β }).Nonempty :=
    ⟨(n : ℝ) ^ 2, thinMatching_of_metricRounding (hall_metric_rounding_sq n)⟩
  have hA_bdd : BddBelow { α : ℝ | IsMetricRoundingFactor n α } :=
    ⟨0, fun _ h ↦ h.1⟩
  have hB_bdd : BddBelow { β : ℝ | IsThinMatchingFactor n β } :=
    ⟨0, fun _ h ↦ h.1⟩
  constructor
  · refine le_csInf hA_ne fun α hα ↦ ?_
    exact csInf_le hB_bdd (thinMatching_of_metricRounding hα)
  · set C : ℝ := 72 * ((Nat.log 2 (2 * n) : ℝ) + 1)
    have hC_pos : 0 < C := by positivity
    have hdiv : optMetricRoundingFactor n / C ≤ optThinMatchingFactor n := by
      refine le_csInf hB_ne fun β hβ ↦ ?_
      have hle : optMetricRoundingFactor n ≤ C * β :=
        csInf_le hA_bdd (metricRounding_of_thinMatching hβ)
      exact (div_le_iff₀ hC_pos).2 (by linarith)
    exact (div_le_iff₀ hC_pos).1 hdiv |> fun h ↦ by linarith

/-! ### Thin trees (`main.tex:503-506`) and Thin Matchings Conjecture (`conj:thin-matchings`) -/

/-- Definition of a `β`-thin spanning tree (`sec:thin`, `main.tex:503-506`): for a finite
weighted simple graph `(G, w)` with symmetric edge weight `w`, a spanning tree `T ≤ G`
(`T.IsTree`) is `β`-thin if for every cut `(S, Sᶜ)`, the number of edges of `T` crossing
`(S, Sᶜ)` is at most `β` times the total weight of edges of `G` crossing `(S, Sᶜ)`. -/
def IsThinTree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (β : ℝ)
    (T : SimpleGraph V) [DecidableRel T.Adj] : Prop :=
  T ≤ G ∧ T.IsTree ∧
    ∀ S : Finset V,
      ((Finset.univ.filter fun p : V × V ↦ T.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S).card : ℝ) ≤
        β * ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S),
          w p.1 p.2

/-- Conjecture `conj:thin-matchings` (`main.tex:517-519`): there exists a universal constant
`β` such that every fractional perfect matching of every size `n` admits a `β`-thin perfect
matching. -/
def ThinMatchingsConjecture : Prop :=
  ∃ β : ℝ, ∀ n : ℕ, IsThinMatchingFactor n β

/-! ### Non-concentration counterexample on the `4k`-cycle (`fig:non-concentration`) -/

/-- Odd-edge perfect matching on the bipartite `4k`-cycle (`Fin (2*k)` agents and items):
agent `i` matches to item `i` (representing cycle edges `(2i+1, 2i+2)`). -/
def cycleModd (k : ℕ) : Matching (2 * k) :=
  Equiv.refl (Fin (2 * k))

/-- Even-edge perfect matching on the bipartite `4k`-cycle (`Fin (2*k)` agents and items):
agent `i` matches to item `(i - 1) mod (2k)` (representing cycle edges `(2i+1, 2i)`). -/
def cycleMeven (k : ℕ) : Matching (2 * k) where
  toFun i := if h : i.val = 0 then ⟨2 * k - 1, by omega⟩ else ⟨i.val - 1, by omega⟩
  invFun j := if h : j.val + 1 < 2 * k then ⟨j.val + 1, h⟩ else ⟨0, by omega⟩
  left_inv i := by
    by_cases h : i.val = 0
    · have h1 : ¬ ((2 * k - 1) + 1 < 2 * k) := by omega
      simp only [h, ↓reduceDIte, h1]
      exact Fin.ext h.symm
    · have h1 : (i.val - 1) + 1 < 2 * k := by omega
      simp only [h, ↓reduceDIte, h1]
      exact Fin.ext (by dsimp only; omega)
  right_inv j := by
    by_cases h : j.val + 1 < 2 * k
    · have h1 : ¬ (j.val + 1 = 0) := by omega
      simp only [h, ↓reduceDIte, h1]
      exact Fin.ext (by dsimp only; omega)
    · simp only [h, ↓reduceDIte]
      exact Fin.ext (by dsimp only; omega)

/-- Convex combination `q · M_odd + (1 - q) · M_even` on the bipartite `4k`-cycle
(`main.tex:526-534`). -/
def cycleFractional (k : ℕ) (q : ℝ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ :=
  fun a b ↦ (if b = cycleModd k a then q else 0) + (if b = cycleMeven k a then 1 - q else 0)

/-- The alternating cut `S = {1, 2, 5, 6, ...}` on the bipartite `4k`-cycle (`main.tex:526`),
containing all even-indexed agents and all even-indexed items. -/
def cycleAltCut (k : ℕ) : Finset (Fin (2 * k) ⊕ Fin (2 * k)) :=
  (Finset.univ.filter fun a : Fin (2 * k) ↦ a.val % 2 = 0).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
  (Finset.univ.filter fun b : Fin (2 * k) ↦ b.val % 2 = 0).map ⟨Sum.inr, Sum.inr_injective⟩

/-- Section 6 non-concentration example (`fig:non-concentration`, `main.tex:526-534`): for every
`k ≥ 1` and `q ∈ [0, 1]`, on the `4k`-cycle fractional matching `p = q M_odd + (1 - q) M_even`:
1. `p ∈ doublyStochastic ℝ (Fin (2 * k))`;
2. `cycleModd k` and `cycleMeven k` are the *only* two perfect matchings supported on the cycle;
3. Across the alternating cut `cycleAltCut k`, `cycleModd k` has `0` crossing edges,
   `cycleMeven k` has `2k` crossing edges, and `cutWeight p (cycleAltCut k) = (1 - q) * (2k)`. -/
theorem cycle_non_concentration {k : ℕ} (hk : 1 ≤ k) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    cycleFractional k q ∈ doublyStochastic ℝ (Fin (2 * k)) ∧
    (∀ M : Matching (2 * k),
      (∀ a : Fin (2 * k), M a = cycleModd k a ∨ M a = cycleMeven k a) →
      M = cycleModd k ∨ M = cycleMeven k) ∧
    matchingCutCount (cycleModd k) (cycleAltCut k) = 0 ∧
    matchingCutCount (cycleMeven k) (cycleAltCut k) = (2 * k : ℝ) ∧
    cutWeight (cycleFractional k q) (cycleAltCut k) = (1 - q) * (2 * k : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_doublyStochastic]
    refine ⟨fun a b ↦ ?_, ?_, ?_⟩
    · dsimp only [cycleFractional]
      split_ifs <;> linarith
    · ext a
      simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, cycleFractional,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    · ext b
      simp only [Matrix.vecMul, dotProduct, Pi.one_apply, one_mul, cycleFractional,
        Finset.sum_add_distrib]
      have h1 : ∑ a : Fin (2 * k), (if b = cycleModd k a then q else 0) = q := by
        rw [Finset.sum_eq_single ((cycleModd k).symm b)]
        · simp
        · intro a _ hne
          have : b ≠ cycleModd k a := fun h ↦ hne (by simp [h])
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : ∑ a : Fin (2 * k), (if b = cycleMeven k a then 1 - q else 0) = 1 - q := by
        rw [Finset.sum_eq_single ((cycleMeven k).symm b)]
        · simp
        · intro a _ hne
          have : b ≠ cycleMeven k a := fun h ↦ hne (by simp [h])
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, h2]
      ring
  · intro M hM
    rcases hM ⟨0, by omega⟩ with h0 | h0
    · left
      ext a
      have hind : ∀ (m : ℕ) (hm : m < 2 * k), M ⟨m, hm⟩ = cycleModd k ⟨m, hm⟩ := by
        intro m
        induction m with
        | zero => intro _; exact h0
        | succ m ih =>
          intro hm
          have hprev := ih (by omega)
          rcases hM ⟨m + 1, hm⟩ with h1 | h2
          · exact h1
          · exfalso
            have heq_even : cycleMeven k ⟨m + 1, hm⟩ = ⟨m, by omega⟩ := by
              apply Fin.ext; simp [cycleMeven]
            have hprev_eq : cycleModd k ⟨m, by omega⟩ = ⟨m, by omega⟩ := rfl
            rw [heq_even] at h2
            rw [hprev_eq] at hprev
            have hinj := M.injective (h2.trans hprev.symm)
            have hv := congrArg Fin.val hinj
            dsimp only at hv; omega
      exact congrArg Fin.val (hind a.val a.isLt)
    · right
      ext a
      have hind : ∀ (m : ℕ) (hm : m < 2 * k), M ⟨m, hm⟩ = cycleMeven k ⟨m, hm⟩ := by
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ih =>
          intro hm
          -- Reverse induction from `0`: if `M 0 = 2k - 1`, then `M (2k - 1) ≠ 2k - 1` so
          -- `M (2k - 1) = 2k - 2`, ..., down to `m`.
          by_cases hm0 : m = 0
          · subst hm0; exact h0
          · -- Prove for all `d < 2 * k`: `M ⟨2*k - 1 - d, _⟩ = cycleMeven k ⟨2*k - 1 - d, _⟩`.
            have hrev : ∀ (d : ℕ) (hd : d < 2 * k),
                M ⟨2 * k - 1 - d, by omega⟩ = cycleMeven k ⟨2 * k - 1 - d, by omega⟩ := by
              intro d
              induction d with
              | zero =>
                intro hd
                rcases hM ⟨2 * k - 1, by omega⟩ with h1 | h2
                · exfalso
                  have h0' : M ⟨0, by omega⟩ = ⟨2 * k - 1, by omega⟩ := by
                    simpa [cycleMeven] using h0
                  have h1' : M ⟨2 * k - 1, by omega⟩ = ⟨2 * k - 1, by omega⟩ := h1
                  have hv := congrArg Fin.val (M.injective (h1'.trans h0'.symm))
                  dsimp only at hv; omega
                · exact h2
              | succ d ihd =>
                intro hd
                have hprev := ihd (by omega)
                rcases hM ⟨2 * k - 1 - (d + 1), by omega⟩ with h1 | h2
                · exfalso
                  have hne0 : 2 * k - 1 - d ≠ 0 := by omega
                  have hprev_eq : cycleMeven k ⟨2 * k - 1 - d, by omega⟩ =
                      ⟨2 * k - 1 - (d + 1), by omega⟩ := by
                    apply Fin.ext; simp [cycleMeven, hne0]; omega
                  rw [hprev_eq] at hprev
                  have h1' : M ⟨2 * k - 1 - (d + 1), by omega⟩ =
                      ⟨2 * k - 1 - (d + 1), by omega⟩ := h1
                  have hv := congrArg Fin.val (M.injective (h1'.trans hprev.symm))
                  dsimp only at hv; omega
                · exact h2
            have hd : 2 * k - 1 - m < 2 * k := by omega
            have hval : (⟨2 * k - 1 - (2 * k - 1 - m), by omega⟩ : Fin (2 * k)) = ⟨m, hm⟩ :=
              Fin.ext (by dsimp only; omega)
            simpa [hval] using hrev (2 * k - 1 - m) hd
      exact congrArg Fin.val (hind a.val a.isLt)
  · have hmem_inl : ∀ a : Fin (2 * k), Sum.inl a ∈ cycleAltCut k ↔ a.val % 2 = 0 := by
      intro a; simp [cycleAltCut]
    have hmem_inr : ∀ b : Fin (2 * k), Sum.inr b ∈ cycleAltCut k ↔ b.val % 2 = 0 := by
      intro b; simp [cycleAltCut]
    rw [matchingCutCount_eq, matchingCost_eq]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [cutMetric_abDist, cutDist_eq_zero_iff, eq_iff_iff, hmem_inl, hmem_inr]
    rfl
  · have hmem_inl : ∀ a : Fin (2 * k), Sum.inl a ∈ cycleAltCut k ↔ a.val % 2 = 0 := by
      intro a; simp [cycleAltCut]
    have hmem_inr : ∀ b : Fin (2 * k), Sum.inr b ∈ cycleAltCut k ↔ b.val % 2 = 0 := by
      intro b; simp [cycleAltCut]
    rw [matchingCutCount_eq, matchingCost_eq]
    have hterm : ∀ a : Fin (2 * k), abDist (cutMetric (cycleAltCut k)) a (cycleMeven k a) = 1 := by
      intro a
      rw [cutMetric_abDist, cutDist_eq_one_iff]
      intro heq
      have hiff : a.val % 2 = 0 ↔ (cycleMeven k a).val % 2 = 0 := by
        simpa [hmem_inl, hmem_inr] using heq
      simp only [cycleMeven, Equiv.coe_fn_mk] at hiff
      split_ifs at hiff with ha0 <;> (dsimp only at hiff; omega)
    simp [hterm]
  · have hmem_inl : ∀ a : Fin (2 * k), Sum.inl a ∈ cycleAltCut k ↔ a.val % 2 = 0 := by
      intro a; simp [cycleAltCut]
    have hmem_inr : ∀ b : Fin (2 * k), Sum.inr b ∈ cycleAltCut k ↔ b.val % 2 = 0 := by
      intro b; simp [cycleAltCut]
    rw [cutWeight_eq, fracCost_eq]
    have hrow : ∀ a : Fin (2 * k),
        ∑ b : Fin (2 * k),
          cycleFractional k q a b * abDist (cutMetric (cycleAltCut k)) a b = 1 - q := by
      intro a
      simp only [cycleFractional, add_mul, Finset.sum_add_distrib]
      have hodd : ∑ b : Fin (2 * k),
          (if b = cycleModd k a then q else 0) * abDist (cutMetric (cycleAltCut k)) a b = 0 := by
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        split_ifs with hb
        · rw [hb]
          have h0 : abDist (cutMetric (cycleAltCut k)) a (cycleModd k a) = 0 := by
            rw [cutMetric_abDist, cutDist_eq_zero_iff, eq_iff_iff, hmem_inl, hmem_inr]
            rfl
          rw [h0, mul_zero]
        · rw [zero_mul]
      have heven : ∑ b : Fin (2 * k),
          (if b = cycleMeven k a then 1 - q else 0) * abDist (cutMetric (cycleAltCut k)) a b =
            1 - q := by
        rw [Finset.sum_eq_single (cycleMeven k a)]
        · have h1 : abDist (cutMetric (cycleAltCut k)) a (cycleMeven k a) = 1 := by
            rw [cutMetric_abDist, cutDist_eq_one_iff]
            intro heq
            have hiff : a.val % 2 = 0 ↔ (cycleMeven k a).val % 2 = 0 := by
              simpa [hmem_inl, hmem_inr] using heq
            simp only [cycleMeven, Equiv.coe_fn_mk] at hiff
            split_ifs at hiff with ha0 <;> (dsimp only at hiff; omega)
          simp [h1]
        · intro b _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hodd, heven, zero_add]
    simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_ofNat]
    ring

end Papers.arxiv_2305_12119

end
