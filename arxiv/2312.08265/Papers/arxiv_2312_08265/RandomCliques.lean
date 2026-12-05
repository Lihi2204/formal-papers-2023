module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Quentin Dubroff, Benjamin Gunby, Bhargav Narayanan, and Sam Spiro, "Clique Supersaturation",
arXiv:2312.08265 (2023), https://arxiv.org/abs/2312.08265, published in SIAM J. Discrete Math.
(2025), DOI https://doi.org/10.1137/24m1642172. Original paper copyright (c) 2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the authors is
implied. See README.md. -/

public import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran
public import Papers.arxiv_2312_08265.Defs
public import Papers.arxiv_2312_08265.RandomCliqueExpectation
public import Papers.arxiv_2312_08265.RandomCliqueModel

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.SimpleGraph.Counting
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Generalized Turán Lower Bound and Random Clique Supersaturation (`arXiv:2312.08265`)

This module proves the two main theorems of Subsection 3.1 of Dubroff–Gunby–Narayanan–Spiro,
*Clique Supersaturation* (`Temp_Clique_Supersaturation.tex`,
`arXiv:2312.08265`, SIAM J. Discrete Math. 2025), isolated inside
`namespace Papers.arxiv_2312_08265`:

1. **Generalized Turán lower bound (`generalizedExtremalNumber_twoBalanced_lower`)**: for every
`2`-balanced graph `F` with `e(F) ≥ 2` and `2 ≤ r < v(F)`,
   `ex(n, K_r, F) = Ω(n ^ (2 - (v(F) - 2) / (e(F) - 1)))`.
2. **Random cliques supersaturation theorem (`exists_graph_twoBalanced_clique_supersat`)**: for
every `2`-balanced graph `F` with `e(F) ≥ 2` and
   `2 ≤ r < v(F)`, and every `1 ≤ N ≤ n.choose r`, there exists an `n`-vertex graph `G` with
   `Ω(N)` copies of `K_r` and `O((N * n ^ (-r)) ^ (e(F) * β_r(F)) * n ^ v(F))` copies of `F`.

## Main declarations

- `generalizedExtremalNumber_twoBalanced_lower`
- `exists_graph_twoBalanced_clique_supersat`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_08265

open Filter Finset SimpleGraph MeasureTheory ProbabilityTheory
open scoped unitInterval ENNReal NNReal Topology Asymptotics

local instance instIsProbabilityMeasureRandomCliqueMain (u : ℝ) (m n : ℕ) :
    IsProbabilityMeasure (randomCliqueMeasure u m n) := by
  unfold randomCliqueMeasure; infer_instance

/-! ### 1. Generalized Turán Lower Bound -/

section GeneralizedTuranLowerBound

private lemma covering_card_ge_two {W : Type*} [Fintype W] {F : SimpleGraph W}
    (hbal : IsTwoBalanced F) (he : 2 ≤ F.edgeSet.ncard)
    {n r : ℕ} (hrF : r < Fintype.card W)
    {Ftilde : (⊤ : SimpleGraph (Fin n)).Subgraph} (hFtilde : Nonempty (F ≃g Ftilde.coe))
    {𝒞 : Finset (Finset (Fin n))} (hcov : IsFCovering r Ftilde 𝒞) :
    2 ≤ #𝒞 := by
  classical
  obtain ⟨φ⟩ := hFtilde; obtain ⟨hcard, hadj_cov, _, _⟩ := hcov
  by_contra hlt2
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : #𝒞 ≤ 1) with h0 | h1
  · obtain ⟨e, heF⟩ := Set.nonempty_of_ncard_ne_zero (by omega : F.edgeSet.ncard ≠ 0)
    induction e using Sym2.ind with | _ a b =>
    obtain ⟨C, hC, _⟩ := hadj_cov (φ.map_rel_iff.mpr heF)
    rw [Finset.card_eq_zero.mp h0] at hC; exact Finset.notMem_empty C hC
  · obtain ⟨C, hC_eq⟩ := Finset.card_eq_one.mp h1
    have hsub : (Ftilde.verts : Set (Fin n)) ⊆ (C : Set (Fin n)) := by
      intro x hx; obtain ⟨w, hw⟩ := φ.surjective ⟨x, hx⟩
      have hdeg := hbal.no_isolated_of_two_le_edges he w
      obtain ⟨w', hww'⟩ := Finset.card_pos.mp
        (Nat.pos_of_ne_zero (by change F.degree w ≠ 0; omega))
      obtain ⟨D, hD, h1D, _⟩ := hadj_cov (φ.map_rel_iff.mpr ((mem_neighborFinset F w w').mp hww'))
      rw [hC_eq, Finset.mem_singleton] at hD; subst hD; rwa [congrArg Subtype.val hw] at h1D
    have hV_card : Fintype.card W = Ftilde.verts.toFinset.card := by
      rw [Set.toFinset_card]; exact Fintype.card_congr φ.toEquiv
    have hcard_le : Fintype.card W ≤ #C := by
      rw [hV_card]; exact Finset.card_le_card fun x hx ↦ hsub (Set.mem_toFinset.mp hx)
    have hCr := hcard C (hC_eq ▸ Finset.mem_singleton_self C); omega

/-- **Generalized Turán lower bound for `2`-balanced graphs**: if `F` is
`2`-balanced with `e(F) ≥ 2` and `2 ≤ r < v(F)`, then there exists `c > 0` such that for all
sufficiently large `n`, `c * n ^ (2 - (v(F) - 2) / (e(F) - 1)) ≤ ex(n, K_r, F)`. -/
theorem generalizedExtremalNumber_twoBalanced_lower {W : Type*} [Fintype W]
    {F : SimpleGraph W} (hbal : IsTwoBalanced F) (he : 2 ≤ F.edgeSet.ncard)
    {r : ℕ} (hr2 : 2 ≤ r) (hrF : r < Fintype.card W) :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        c * (n : ℝ) ^ ((2 : ℝ) - ((Fintype.card W : ℝ) - 2) / ((F.edgeSet.ncard : ℝ) - 1)) ≤
          (generalizedExtremalNumber n (⊤ : SimpleGraph (Fin r)) F : ℝ) := by
  classical
  obtain ⟨v, hv⟩ : ∃ v : ℕ, v = Fintype.card W := ⟨_, rfl⟩
  obtain ⟨e, he_def⟩ : ∃ e : ℕ, e = F.edgeSet.ncard := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = (2 : ℝ) - ((v : ℝ) - 2) / ((e : ℝ) - 1) := ⟨_, rfl⟩
  have hv3 : 3 ≤ v := by rw [← hv] at hrF; omega
  have hv2e : v ≤ 2 * e := by
    simpa [← hv, ← he_def, Nat.card_eq_fintype_card] using hbal.card_le_two_mul_edges he
  have he2R : (2 : ℝ) ≤ (e : ℝ) := by exact_mod_cast (he_def ▸ he)
  have he1 : (0 : ℝ) < (e : ℝ) - 1 := by linarith
  have hv2eR : (v : ℝ) ≤ 2 * (e : ℝ) := by exact_mod_cast hv2e
  have hγ_nn : 0 ≤ γ := by rw [hγ, sub_nonneg, div_le_iff₀ he1]; linarith
  have hv3R : (3 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv3
  have hγ_lt2 : γ < 2 := by rw [hγ]; linarith [div_pos (by linarith : (0 : ℝ) < v - 2) he1]
  have hr2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = (2 : ℝ) ^ (2 ^ v + e - 1) * (r : ℝ) ^ ((e : ℝ) * (2 - γ) + γ) :=
    ⟨_, rfl⟩
  have hC₀_pos : 0 < C₀ := by rw [hC₀]; positivity
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = min 1 (1 / (4 * C₀)) := ⟨_, rfl⟩
  have hα_pos : 0 < α := hα ▸ lt_min zero_lt_one (by positivity)
  have hα_le1 : α ≤ 1 := hα ▸ min_le_left _ _
  have hα_C₀ : α * C₀ ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_right (hα ▸ min_le_right 1 (1 / (4 * C₀))) hC₀_pos.le
    have hid : (1 / (4 * C₀)) * C₀ = 1 / 4 := by field_simp [hC₀_pos.ne']
    linarith
  refine ⟨(3 / 2 : ℝ) * α * (r : ℝ) ^ (-γ), by positivity, ?_⟩
  have htend_quad : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) * (r : ℝ) ^ (2 - γ) * (n : ℝ) ^ (γ - 2))
      Filter.atTop (nhds 0) := by
    have h0 := (tendsto_rpow_neg_atTop (by linarith : 0 < 2 - γ)).comp tendsto_natCast_atTop_atTop
    have hrew : (fun n : ℕ ↦ (2 : ℝ) * (r : ℝ) ^ (2 - γ) * (n : ℝ) ^ (γ - 2)) =
        fun n : ℕ ↦ ((2 : ℝ) * (r : ℝ) ^ (2 - γ)) *
          (((fun x : ℝ ↦ x ^ (-(2 - γ))) ∘ (Nat.cast : ℕ → ℝ)) n) :=
      funext fun n ↦ by dsimp; rw [show γ - 2 = -(2 - γ) by ring]
    rw [hrew]; simpa using h0.const_mul ((2 : ℝ) * (r : ℝ) ^ (2 - γ))
  filter_upwards [Filter.eventually_ge_atTop (max r 1),
    htend_quad.eventually (gt_mem_nhds zero_lt_one)] with n hn_ge hquad_lt
  have hrn : r ≤ n := (le_max_left r 1).trans hn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr ((le_max_right r 1).trans hn_ge)
  obtain ⟨u₁, hu₁⟩ : ∃ u₁ : ℝ, u₁ = 2 * ((n : ℝ) / (r : ℝ)) ^ γ := ⟨_, rfl⟩
  have hu₁_pos : 0 < u₁ := by rw [hu₁]; positivity
  have hu₁_m2 : u₁ * (r : ℝ) ^ 2 < (n : ℝ) ^ 2 := by
    have hrew : u₁ * (r : ℝ) ^ 2 / (n : ℝ) ^ 2 = 2 * (r : ℝ) ^ (2 - γ) * (n : ℝ) ^ (γ - 2) := by
      rw [hu₁, Real.div_rpow hn_pos.le hr_pos.le, Real.rpow_sub hr_pos, Real.rpow_sub hn_pos,
        Real.rpow_two, Real.rpow_two]
      field_simp [hr_pos.ne', hn_pos.ne', (Real.rpow_pos_of_pos hr_pos γ).ne',
        (Real.rpow_pos_of_pos hn_pos γ).ne']
    rw [← hrew, div_lt_one (pow_pos hn_pos 2)] at hquad_lt; exact hquad_lt
  have hu₁_crit : 1 < u₁ * ((r : ℝ) / (n : ℝ)) ^ γ := by
    rw [hu₁, mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
    have : (n : ℝ) / (r : ℝ) * ((r : ℝ) / (n : ℝ)) = 1 := by field_simp [hn_pos.ne', hr_pos.ne']
    rw [this, Real.one_rpow, mul_one]; norm_num
  have hu₁_le_choose : u₁ ≤ (n.choose r : ℝ) := le_choose_of_mul_pow_le hr2 hrn hu₁_m2.le
  have hEZ₁ : ∫ ω, (coveringPairsCard F r ω : ℝ) ∂(randomCliqueMeasure u₁ r n) ≤ C₀ * u₁ := by
    have hbound := expected_coveringPairsCard_bound hbal he hrn hu₁_m2
      (by rw [← hv, ← he_def, ← hγ]; exact hu₁_crit)
    rw [← hv, ← he_def] at hbound
    have halg1 : u₁ * (r : ℝ) ^ 2 * (n : ℝ) ^ (-2 : ℝ) = 2 * ((r : ℝ) / (n : ℝ)) ^ (2 - γ) := by
      rw [hu₁, Real.div_rpow hn_pos.le hr_pos.le, Real.div_rpow hr_pos.le hn_pos.le,
        Real.rpow_sub hr_pos, Real.rpow_sub hn_pos, Real.rpow_neg hn_pos.le,
        Real.rpow_two, Real.rpow_two]
      field_simp [hr_pos.ne', hn_pos.ne', (Real.rpow_pos_of_pos hr_pos γ).ne',
        (Real.rpow_pos_of_pos hn_pos γ).ne']
    have hexp_id : (v : ℝ) - (e : ℝ) * (2 - γ) = γ := by rw [hγ]; field_simp [he1.ne']; ring
    have halg2 : (2 : ℝ) ^ (2 ^ v) * (2 * ((r : ℝ) / (n : ℝ)) ^ (2 - γ)) ^ e * (n : ℝ) ^ v =
        C₀ * u₁ := by
      rw [hC₀, hu₁, mul_pow, ← Real.rpow_natCast (((r : ℝ) / (n : ℝ)) ^ (2 - γ)) e,
        ← Real.rpow_mul (by positivity), Real.div_rpow hr_pos.le hn_pos.le,
        Real.div_rpow hn_pos.le hr_pos.le, ← Real.rpow_natCast (n : ℝ) v]
      have hpow2 : (2 : ℝ) ^ (2 ^ v) * (2 : ℝ) ^ e = (2 : ℝ) ^ (2 ^ v + e - 1) * 2 := by
        rw [← pow_add, ← pow_succ]; congr 1; have : 1 ≤ 2 ^ v := Nat.one_le_two_pow; omega
      have hn_pow : (n : ℝ) ^ (v : ℝ) / (n : ℝ) ^ ((2 - γ) * (e : ℝ)) = (n : ℝ) ^ γ := by
        rw [← Real.rpow_sub hn_pos]; congr 1; linarith [hexp_id]
      have hr_pow : (r : ℝ) ^ ((2 - γ) * (e : ℝ)) =
          (r : ℝ) ^ ((e : ℝ) * (2 - γ) + γ) / (r : ℝ) ^ γ := by
        rw [Real.rpow_add hr_pos]; field_simp [(Real.rpow_pos_of_pos hr_pos γ).ne']
      calc (2 : ℝ) ^ (2 ^ v) * ((2 : ℝ) ^ e * ((r : ℝ) ^ ((2 - γ) * (e : ℝ)) /
              (n : ℝ) ^ ((2 - γ) * (e : ℝ)))) * (n : ℝ) ^ (v : ℝ)
          = ((2 : ℝ) ^ (2 ^ v) * (2 : ℝ) ^ e) * (r : ℝ) ^ ((2 - γ) * (e : ℝ)) *
              ((n : ℝ) ^ (v : ℝ) / (n : ℝ) ^ ((2 - γ) * (e : ℝ))) := by ring
        _ = (2 : ℝ) ^ (2 ^ v + e - 1) * (r : ℝ) ^ ((e : ℝ) * (2 - γ) + γ) *
              (2 * ((n : ℝ) ^ γ / (r : ℝ) ^ γ)) := by rw [hpow2, hr_pow, hn_pow]; ring
    exact hbound.trans (by rw [halg1, halg2])
  obtain ⟨uα, huα⟩ : ∃ uα : ℝ, uα = α * u₁ := ⟨_, rfl⟩
  have huα_pos : 0 < uα := by rw [huα]; exact mul_pos hα_pos hu₁_pos
  have huα_le_choose : uα ≤ (n.choose r : ℝ) := by
    rw [huα]; exact (mul_le_mul_of_nonneg_right hα_le1 hu₁_pos.le).trans (by linarith)
  have hpα_eq : (randomCliqueProb uα r n : ℝ) = α * (randomCliqueProb u₁ r n : ℝ) := by
    rw [randomCliqueProb_eq_div huα_pos.le huα_le_choose,
      randomCliqueProb_eq_div hu₁_pos.le hu₁_le_choose, huα]; ring
  have hEZα : ∫ ω, (coveringPairsCard F r ω : ℝ) ∂(randomCliqueMeasure uα r n) ≤
      (1 / 4 : ℝ) * uα := by
    let AllPairs := Finset.univ.filter
      (fun p : (⊤ : SimpleGraph (Fin n)).Subgraph × Finset (Finset (Fin n)) ↦
        Nonempty (F ≃g p.1.coe) ∧ IsFCovering r p.1 p.2)
    have hZ_eq (u' : ℝ) :
        ∫ ω, (coveringPairsCard F r ω : ℝ) ∂(randomCliqueMeasure u' r n) =
          ∑ p ∈ AllPairs, (randomCliqueProb u' r n : ℝ) ^ #p.2 := by
      have hpt : ∀ ω : CliqueSampleSpace n r, (coveringPairsCard F r ω : ℝ) =
          ∑ p ∈ AllPairs, ({ω' : CliqueSampleSpace n r | AllCliquesSelected r p.2 ω'}.indicator
            (fun _ ↦ (1 : ℝ)) ω) := by
        intro ω
        change (Set.ncard {p : (⊤ : SimpleGraph (Fin n)).Subgraph × Finset (Finset (Fin n)) |
            Nonempty (F ≃g p.1.coe) ∧ IsFCovering r p.1 p.2 ∧
              AllCliquesSelected r p.2 ω} : ℝ) = _
        have hfilt : (Finset.univ.filter
            (fun p : (⊤ : SimpleGraph (Fin n)).Subgraph × Finset (Finset (Fin n)) ↦
              Nonempty (F ≃g p.1.coe) ∧ IsFCovering r p.1 p.2 ∧ AllCliquesSelected r p.2 ω)) =
            AllPairs.filter (fun p ↦ AllCliquesSelected r p.2 ω) := by
          ext p; simp only [AllPairs, Finset.mem_filter]; tauto
        have hset_eq : {p : (⊤ : SimpleGraph (Fin n)).Subgraph × Finset (Finset (Fin n)) |
            Nonempty (F ≃g p.1.coe) ∧ IsFCovering r p.1 p.2 ∧ AllCliquesSelected r p.2 ω} =
            ((AllPairs.filter (fun p ↦ AllCliquesSelected r p.2 ω) : Finset _) : Set _) := by
          rw [← hfilt]; ext p; simp [Set.mem_ofPred_eq]
        rw [hset_eq, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun p _ ↦ by
          by_cases hsel : AllCliquesSelected r p.2 ω <;> simp [hsel]
      simp_rw [hpt]; rw [integral_finset_sum_finite]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [integral_indicator_const (1 : ℝ) MeasurableSet.of_discrete, smul_eq_mul, mul_one]
      obtain ⟨hcard, _, _, _⟩ := (Finset.mem_filter.mp hp).2.2
      exact measureReal_allCliquesSelected_finset u' r n p.2 hcard
    rw [hZ_eq uα]; rw [hZ_eq u₁] at hEZ₁
    have hsum_le : ∑ p ∈ AllPairs, (randomCliqueProb uα r n : ℝ) ^ #p.2 ≤
        α ^ 2 * ∑ p ∈ AllPairs, (randomCliqueProb u₁ r n : ℝ) ^ #p.2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hp ↦ ?_
      obtain ⟨hFtilde, hcov⟩ := (Finset.mem_filter.mp hp).2; rw [hpα_eq, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hα_pos.le hα_le1 (covering_card_ge_two hbal he hrF hFtilde hcov))
        (pow_nonneg (unitInterval.nonneg _) _)
    calc ∑ p ∈ AllPairs, (randomCliqueProb uα r n : ℝ) ^ #p.2
        ≤ α ^ 2 * (C₀ * u₁) := hsum_le.trans (mul_le_mul_of_nonneg_left hEZ₁ (by positivity))
      _ = (α * C₀) * uα := by rw [huα]; ring
      _ ≤ (1 / 4 : ℝ) * uα := mul_le_mul_of_nonneg_right hα_C₀ huα_pos.le
  have hEYα : ∫ ω, (chosenCliqueCount r ω : ℝ) ∂(randomCliqueMeasure uα r n) = uα := by
    have hlaw : HasLaw (fun ω : CliqueSampleSpace n r ↦ (chosenCliqueCount r ω : ℝ))
        Bin(ℝ, n.choose r, randomCliqueProb uα r n) (randomCliqueMeasure uα r n) :=
      (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
        HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n.choose r, randomCliqueProb uα r n)
          Bin(n.choose r, randomCliqueProb uα r n)).fun_comp (hasLaw_chosenCliqueCount uα r n)
    rw [integral_of_hasLaw_binomial hlaw, randomCliqueProb_eq_div huα_pos.le huα_le_choose,
      div_mul_cancel₀ _ (Nat.cast_pos.mpr (Nat.choose_pos hrn)).ne']
  have hex_ω : ∃ ω₀ : CliqueSampleSpace n r,
      (3 / 4 : ℝ) * uα ≤ (chosenCliqueCount r ω₀ : ℝ) - (coveringPairsCard F r ω₀ : ℝ) := by
    by_contra hnot; push Not at hnot
    have hsum1 : ∑ ω : CliqueSampleSpace n r, (randomCliqueMeasure uα r n).real {ω} = 1 := by
      simp [probReal_univ]
    obtain ⟨ω₀, hω₀_pos⟩ : ∃ ω₀ : CliqueSampleSpace n r,
        0 < (randomCliqueMeasure uα r n).real {ω₀} := by
      by_contra hnp; push Not at hnp
      linarith [Finset.sum_nonpos (s := (Finset.univ : Finset (CliqueSampleSpace n r)))
        fun ω _ ↦ hnp ω]
    have hlt : ∫ ω, ((chosenCliqueCount r ω : ℝ) - (coveringPairsCard F r ω : ℝ))
        ∂(randomCliqueMeasure uα r n) < (3 / 4 : ℝ) * uα := by
      rw [integral_fintype Integrable.of_finite]
      have hsum_lt := Finset.sum_lt_sum (s := Finset.univ)
        (fun ω _ ↦ mul_le_mul_of_nonneg_left (hnot ω).le measureReal_nonneg)
        ⟨ω₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hnot ω₀) hω₀_pos⟩
      rwa [← Finset.sum_mul, hsum1, one_mul] at hsum_lt
    rw [integral_sub Integrable.of_finite Integrable.of_finite, hEYα] at hlt; linarith
  obtain ⟨ω₀, hω₀⟩ := hex_ω
  let 𝒮₀ : Finset {C : Finset (Fin n) // C.card = r} := Finset.univ.filter (fun C ↦ ω₀ C = true)
  have h𝒮₀_card : #𝒮₀ = chosenCliqueCount r ω₀ := by
    change #𝒮₀ = ∑ C : {C : Finset (Fin n) // C.card = r}, (ω₀ C).toNat
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun C _ ↦ by cases ω₀ C <;> simp
  let ActivePairs := Finset.univ.filter
    (fun p : (⊤ : SimpleGraph (Fin n)).Subgraph × Finset (Finset (Fin n)) ↦
      Nonempty (F ≃g p.1.coe) ∧ IsFCovering r p.1 p.2 ∧ AllCliquesSelected r p.2 ω₀)
  have hp_ne (p : ActivePairs) : p.1.2.Nonempty := by
    obtain ⟨⟨φ⟩, ⟨_, hadj_cov, _, _⟩, _⟩ := (Finset.mem_filter.mp p.2).2
    obtain ⟨e, heF⟩ := Set.nonempty_of_ncard_ne_zero (by omega : F.edgeSet.ncard ≠ 0)
    induction e using Sym2.ind with | _ a b =>
    obtain ⟨C, hC, _⟩ := hadj_cov (φ.map_rel_iff.mpr heF); exact ⟨C, hC⟩
  let delClique (p : ActivePairs) : {C : Finset (Fin n) // C.card = r} :=
    ⟨(hp_ne p).choose, (Finset.mem_filter.mp p.2).2.2.1.1 _ (hp_ne p).choose_spec⟩
  let 𝒮₁ : Finset {C : Finset (Fin n) // C.card = r} := 𝒮₀ \ (Finset.univ.image delClique)
  have h𝒮₁_card : (3 / 4 : ℝ) * uα ≤ (#𝒮₁ : ℝ) := by
    have hsub : #𝒮₀ ≤ #𝒮₁ + #(Finset.univ.image delClique) := by
      have : 𝒮₀ ⊆ 𝒮₁ ∪ Finset.univ.image delClique := fun x hx ↦ by
        by_cases h : x ∈ Finset.univ.image delClique <;> simp [𝒮₁, hx]
      exact (Finset.card_le_card this).trans (Finset.card_union_le _ _)
    have himg_le : #(Finset.univ.image delClique) ≤ #ActivePairs :=
      Finset.card_image_le.trans_eq (Fintype.card_coe ActivePairs)
    have hnatR : (#𝒮₀ : ℝ) ≤ (#𝒮₁ : ℝ) + (#ActivePairs : ℝ) := by
      exact_mod_cast (by omega : #𝒮₀ ≤ #𝒮₁ + #ActivePairs)
    have hcov_eq : coveringPairsCard F r ω₀ = #ActivePairs := by
      change Set.ncard {p : (⊤ : SimpleGraph (Fin n)).Subgraph × Finset (Finset (Fin n)) |
          Nonempty (F ≃g p.1.coe) ∧ IsFCovering r p.1 p.2 ∧ AllCliquesSelected r p.2 ω₀} =
        #ActivePairs
      have hset : {p : (⊤ : SimpleGraph (Fin n)).Subgraph × Finset (Finset (Fin n)) |
          Nonempty (F ≃g p.1.coe) ∧ IsFCovering r p.1 p.2 ∧ AllCliquesSelected r p.2 ω₀} =
          ((Finset.univ.filter fun p :
            (⊤ : SimpleGraph (Fin n)).Subgraph × Finset (Finset (Fin n)) ↦
            Nonempty (F ≃g p.1.coe) ∧ IsFCovering r p.1 p.2 ∧
              AllCliquesSelected r p.2 ω₀ : Finset _) : Set _) := by
        ext p; simp [Set.mem_ofPred_eq]
      rw [hset, Set.ncard_coe_finset]
    rw [h𝒮₀_card] at hnatR; rw [hcov_eq] at hω₀; linarith
  let G'' : SimpleGraph (Fin n) :=
    { Adj := fun x y ↦ x ≠ y ∧ ∃ C ∈ 𝒮₁, x ∈ C.1 ∧ y ∈ C.1
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨C, hC, hx, hy⟩ := h.2; ⟨C, hC, hy, hx⟩⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have hG''_free : F.Free G'' := by
    rintro ⟨ψ⟩
    let ω₁ : CliqueSampleSpace n r := fun C ↦ decide (C ∈ 𝒮₁)
    have hG''_eq : G'' = randomCliqueGraph r ω₁ := by ext x y; simp [G'', ω₁]
    rw [hG''_eq] at ψ
    let H : (randomCliqueGraph r ω₁).Subgraph := ψ.toSubgraph
    let ι : randomCliqueGraph r ω₁ →g (⊤ : SimpleGraph (Fin n)) := Hom.ofLE le_top
    let Ftilde : (⊤ : SimpleGraph (Fin n)).Subgraph := H.map ι
    have hFtilde_iso : Nonempty (F ≃g Ftilde.coe) :=
      ⟨ψ.isoToSubgraph.trans (Copy.isoSubgraphMap ⟨ι, Function.injective_id⟩ H)⟩
    obtain ⟨𝒞, h𝒞_cov, h𝒞_sel₁⟩ :=
      exists_covering_of_subgraph_le_randomCliqueGraph (n := n) (m := r) (ω := ω₁) H
    have h𝒞_sel₀ : AllCliquesSelected r 𝒞 ω₀ := fun C hC ↦ by
      obtain ⟨hCr, hω₁C⟩ := h𝒞_sel₁ C hC
      exact ⟨hCr, (Finset.mem_filter.mp (Finset.mem_sdiff.mp (of_decide_eq_true hω₁C)).1).2⟩
    let p : ActivePairs := ⟨(Ftilde, 𝒞), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hFtilde_iso, h𝒞_cov, h𝒞_sel₀⟩⟩
    obtain ⟨hCr, hω₁_del⟩ := h𝒞_sel₁ (delClique p).1 (hp_ne p).choose_spec
    rw [show (⟨(delClique p).1, hCr⟩ : {C : Finset (Fin n) // C.card = r}) = delClique p from
      Subtype.ext rfl] at hω₁_del
    exact (Finset.mem_sdiff.mp (of_decide_eq_true hω₁_del)).2
      (Finset.mem_image_of_mem _ (Finset.mem_univ p))
  have hG''_cliques : (#𝒮₁ : ℝ) ≤ (cliqueCount G'' r : ℝ) := by
    have hnat : #𝒮₁ ≤ cliqueCount G'' r := by
      rw [cliqueCount_eq_card_cliqueFinset,
        ← Finset.card_image_of_injective _ Subtype.val_injective]
      refine Finset.card_le_card fun s hs ↦ ?_
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hs
      rw [mem_cliqueFinset_iff, isNClique_iff]
      exact ⟨fun x hx y hy hxy ↦ ⟨hxy, C, hC, hx, hy⟩, C.2⟩
    exact_mod_cast hnat
  have hex_ge : (cliqueCount G'' r : ℝ) ≤
      (generalizedExtremalNumber n (⊤ : SimpleGraph (Fin r)) F : ℝ) := by
    rw [cliqueCount_def]
    exact Nat.cast_le.mpr (copyCount_le_generalizedExtremalNumber (Fintype.card_fin n) hG''_free)
  have hrpow_id : (3 / 2 : ℝ) * α * (r : ℝ) ^ (-γ) * (n : ℝ) ^ γ = (3 / 4 : ℝ) * uα := by
    rw [huα, hu₁, Real.div_rpow hn_pos.le hr_pos.le, Real.rpow_neg hr_pos.le]; ring
  rw [← hv, ← he_def, ← hγ, hrpow_id]; linarith

end GeneralizedTuranLowerBound

/-! ### 2. Random Cliques Supersaturation Theorem -/

section RandomCliquesSupersat

private theorem exists_graph_twoBalanced_clique_supersat_of_card_eq_two_mul_edges
    {W : Type*} [Fintype W] {F : SimpleGraph W}
    (hbal : IsTwoBalanced F) (he : 2 ≤ F.edgeSet.ncard)
    {r : ℕ} (hr2 : 2 ≤ r) (hv2e : Fintype.card W = 2 * F.edgeSet.ncard) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ n N : ℕ, 1 ≤ N → N ≤ n.choose r →
        ∃ G : SimpleGraph (Fin n),
          c₁ * (N : ℝ) ≤ (cliqueCount G r : ℝ) ∧
          (G.copyCount F : ℝ) ≤
            c₂ * ((N : ℝ) * (n : ℝ) ^ (-(r : ℝ))) ^ ((F.edgeSet.ncard : ℝ) * betaParam r F) *
              (n : ℝ) ^ Fintype.card W := by
  classical
  let v : ℕ := Fintype.card W; let e : ℕ := F.edgeSet.ncard
  have hr2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have he2R : (2 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
  refine ⟨1 / (2 * (r : ℝ) ^ 2) ^ r, by positivity, (r : ℝ) ^ v, by positivity, ?_⟩
  intro n N hN1 hNn
  have hrn : r ≤ n := by by_contra hlt; rw [Nat.choose_eq_zero_of_lt (by omega)] at hNn; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  let x : ℝ := (N : ℝ) ^ (1 / (r : ℝ))
  have hx1 : 1 ≤ x := Real.one_le_rpow hN1R (by positivity)
  have hxr : x ^ r = (N : ℝ) := by
    dsimp only [x]; rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / (r : ℝ))),
      ← Real.rpow_mul (by positivity), one_div_mul_cancel hr_pos.ne', Real.rpow_one]
  have hxn : x ≤ (n : ℝ) := by
    have hN_le_nr : (N : ℝ) ≤ (n : ℝ) ^ r :=
      (by exact_mod_cast hNn : (N : ℝ) ≤ (n.choose r : ℝ)).trans
        (by exact_mod_cast Nat.choose_le_pow n r)
    rw [← hxr] at hN_le_nr
    exact (pow_le_pow_iff_left₀ (by positivity) hn_pos.le (by omega : r ≠ 0)).mp hN_le_nr
  let k : ℕ := max r (Nat.ceil x)
  have hkr : r ≤ k := le_max_left _ _; have hkn : k ≤ n := max_le hrn (Nat.ceil_le.mpr hxn)
  let G : SimpleGraph (Fin n) :=
    { Adj := fun i j ↦ i ≠ j ∧ i.val < k ∧ j.val < k
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val < k)
  have hS_card : #S = k := by
    have e_fin : S ≃ Fin k :=
      { toFun := fun i ↦ ⟨i.1.val, (Finset.mem_filter.mp i.2).2⟩
        invFun := fun i ↦ ⟨⟨i.1, lt_of_lt_of_le i.2 hkn⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_coe S, Fintype.card_congr e_fin, Fintype.card_fin]
  refine ⟨G, ?_, ?_⟩
  · have hclq_eq : cliqueCount G r = k.choose r := by
      rw [cliqueCount_eq_card_cliqueFinset]
      have hset : G.cliqueFinset r = S.powersetCard r := by
        ext s; simp only [G, S, mem_cliqueFinset_iff, isNClique_iff, IsClique, Set.Pairwise,
          Finset.mem_coe, Finset.mem_powersetCard]
        refine ⟨fun ⟨hclq, hcard⟩ ↦ ⟨fun i hi ↦ ?_, hcard⟩,
          fun ⟨hsub, hcard⟩ ↦ ⟨fun i hi j hj hij ↦ ⟨hij,
            (Finset.mem_filter.mp (hsub hi)).2, (Finset.mem_filter.mp (hsub hj)).2⟩, hcard⟩⟩
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
        by_cases hai : a = i
        · subst hai; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hclq ha hb hab).2.1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hclq hi ha (Ne.symm hai)).2.1⟩
      rw [hset, Finset.card_powersetCard, hS_card]
    rw [hclq_eq]
    have hkr_pow : (k : ℝ) ^ r ≤ (k.choose r : ℝ) * (2 * (r : ℝ) ^ 2) ^ r := by
      have hnat : k ^ r ≤ k.choose r * (2 * r ^ 2) ^ r := by
        have h1 : k ^ r ≤ (2 * r) ^ r * k.descFactorial r := by
          by_cases hk2r : k ≤ 2 * r
          · exact (Nat.pow_le_pow_left hk2r r).trans
              (Nat.le_mul_of_pos_right _ (Nat.descFactorial_pos.mpr hkr))
          · have hprod_eq : ∀ m : ℕ, k.descFactorial m = ∏ i ∈ Finset.range m, (k - i) := by
              intro m
              induction m with
              | zero => simp
              | succ m ih => rw [Nat.descFactorial_succ, ih, Finset.prod_range_succ, mul_comm]
            rw [hprod_eq r]
            calc k ^ r = ∏ _i ∈ Finset.range r, k := by simp
              _ ≤ ∏ i ∈ Finset.range r, 2 * (k - i) :=
                  Finset.prod_le_prod fun i hi ↦ by rw [Finset.mem_range] at hi; omega
              _ = 2 ^ r * ∏ i ∈ Finset.range r, (k - i) := by simp [Finset.prod_mul_distrib]
              _ ≤ (2 * r) ^ r * ∏ i ∈ Finset.range r, (k - i) :=
                  Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) r)
        rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
        have h2 := Nat.mul_le_mul_right (k.choose r) (Nat.factorial_le_pow r)
        have h3 : (2 * r) ^ r * (r.factorial * k.choose r) ≤
            (2 * r) ^ r * (r ^ r * k.choose r) := Nat.mul_le_mul_left _ h2
        have h4 : (2 * r) ^ r * (r ^ r * k.choose r) = k.choose r * (2 * r ^ 2) ^ r := by
          rw [← mul_assoc, ← Nat.mul_pow, show 2 * r * r = 2 * r ^ 2 by ring, mul_comm]
        exact h1.trans (h3.trans_eq h4)
      exact_mod_cast hnat
    have hN_le_kr : (N : ℝ) ≤ (k : ℝ) ^ r := by
      rw [← hxr]; exact pow_le_pow_left₀ (by positivity)
        ((Nat.le_ceil x).trans (by exact_mod_cast le_max_right r (Nat.ceil x))) r
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
  · have hcopy_le : G.copyCount F ≤ k ^ v := by
      rw [← hS_card]
      refine copyCount_le_pow_of_verts_subset F G S fun H hH u hu ↦ ?_
      obtain ⟨w, hw⟩ := hH.some.surjective ⟨u, hu⟩
      have hdeg := hbal.no_isolated_of_two_le_edges he w
      obtain ⟨w', hww'⟩ := Finset.card_pos.mp
        (Nat.pos_of_ne_zero (by change F.degree w ≠ 0; omega))
      have hadj : G.Adj (hH.some w).1 (hH.some w').1 :=
        H.adj_sub (hH.some.map_rel_iff.mpr ((mem_neighborFinset F w w').mp hww'))
      have hwu : (hH.some w).1 = u := congrArg Subtype.val hw
      rw [← hwu]; exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.2.1⟩)
    have hk_le_rx : (k : ℝ) ≤ (r : ℝ) * x := by
      dsimp only [k]; rcases max_choice r (Nat.ceil x) with hk_eq | hk_eq
      · rw [hk_eq]; nlinarith
      · have hceil : (Nat.ceil x : ℝ) < x + 1 := Nat.ceil_lt_add_one (by positivity)
        rw [hk_eq]; nlinarith
    have hexp_beta : (e : ℝ) * betaParam r F = (v : ℝ) / (r : ℝ) := by
      rw [betaParam_def, Nat.card_eq_fintype_card]
      have hv2eR : (v : ℝ) = 2 * (e : ℝ) := by exact_mod_cast hv2e
      rw [show ((r : ℝ) - 2) * ((e : ℝ) - 1) + ((v : ℝ) - 2) = (r : ℝ) * ((e : ℝ) - 1) by linarith]
      field_simp [show ((e : ℝ) - 1) ≠ 0 by linarith, hr_pos.ne']; linarith
    have hrhs_eq : (r : ℝ) ^ v * ((N : ℝ) * (n : ℝ) ^ (-(r : ℝ))) ^ ((e : ℝ) * betaParam r F) *
        (n : ℝ) ^ v = ((r : ℝ) * x) ^ v := by
      rw [hexp_beta, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn_pos.le,
        mul_pow]
      have hN_term : (N : ℝ) ^ ((v : ℝ) / (r : ℝ)) = x ^ v := by
        dsimp only [x]; rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / (r : ℝ))) v,
          ← Real.rpow_mul (by positivity)]; congr 1; ring
      have hn_term : (n : ℝ) ^ (-(r : ℝ) * ((v : ℝ) / (r : ℝ))) * (n : ℝ) ^ v = 1 := by
        rw [show -(r : ℝ) * ((v : ℝ) / (r : ℝ)) = -(v : ℝ) by field_simp [hr_pos.ne'],
          ← Real.rpow_natCast (n : ℝ) v, ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]
      rw [hN_term]; calc (r : ℝ) ^ v * (x ^ v * (n : ℝ) ^ (-(r : ℝ) * ((v : ℝ) / (r : ℝ)))) *
          (n : ℝ) ^ v = (r : ℝ) ^ v * x ^ v * ((n : ℝ) ^ (-(r : ℝ) * ((v : ℝ) / (r : ℝ))) *
            (n : ℝ) ^ v) := by ring
        _ = (r : ℝ) ^ v * x ^ v := by rw [hn_term, mul_one]
    calc (G.copyCount F : ℝ) ≤ (k : ℝ) ^ v := by exact_mod_cast hcopy_le
      _ ≤ ((r : ℝ) * x) ^ v := pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le_rx v
      _ = (r : ℝ) ^ v * ((N : ℝ) * (n : ℝ) ^ (-(r : ℝ))) ^ ((e : ℝ) * betaParam r F) *
            (n : ℝ) ^ v := hrhs_eq.symm

private lemma exists_intermediate_random_clique_graph {W : Type*} [Fintype W] {F : SimpleGraph W}
    (hbal : IsTwoBalanced F) (he : 2 ≤ F.edgeSet.ncard)
    {r : ℕ} (hr2 : 2 ≤ r) (hrF : r < Fintype.card W)
    (hv_lt_2e : Fintype.card W < 2 * F.edgeSet.ncard)
    {c γ : ℝ} (hc_pos : 0 < c) (hγ_pos : 0 < γ)
    (hγ_def : γ = (2 : ℝ) - ((Fintype.card W : ℝ) - 2) / ((F.edgeSet.ncard : ℝ) - 1)) :
    ∃ η c₁ c₂ : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n N : ℕ, 1 ≤ N → N ≤ n.choose r →
        c * (n : ℝ) ^ γ ≤ (N : ℝ) → (N : ℝ) < η * (n : ℝ) ^ r →
        ∃ G : SimpleGraph (Fin n),
          c₁ * (N : ℝ) ≤ (cliqueCount G r : ℝ) ∧
          (G.copyCount F : ℝ) ≤
            c₂ * ((N : ℝ) * (n : ℝ) ^ (-(r : ℝ))) ^ ((F.edgeSet.ncard : ℝ) * betaParam r F) *
              (n : ℝ) ^ Fintype.card W := by
  classical
  obtain ⟨v, hv⟩ : ∃ v : ℕ, v = Fintype.card W := ⟨_, rfl⟩
  obtain ⟨e, he_def⟩ : ∃ e : ℕ, e = F.edgeSet.ncard := ⟨_, rfl⟩
  have hv3 : 3 ≤ v := by rw [← hv] at hrF; omega
  have hr2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have he2R : (2 : ℝ) ≤ (e : ℝ) := by exact_mod_cast (he_def ▸ he)
  have he1_pos : (0 : ℝ) < (e : ℝ) - 1 := by linarith
  have hv_lt_2eR : (v : ℝ) < 2 * (e : ℝ) := by exact_mod_cast (hv ▸ he_def ▸ hv_lt_2e)
  have hv3R : (3 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv3
  have hv2_pos : (0 : ℝ) < (v : ℝ) - 2 := by linarith
  have hγ_eq : γ = (2 : ℝ) - ((v : ℝ) - 2) / ((e : ℝ) - 1) := by rw [hγ_def, hv, he_def]
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = betaParam r F := ⟨_, rfl⟩
  have hβ_pos : 0 < β :=
    hβ ▸ betaParam_pos hr2 (by rw [Nat.card_eq_fintype_card]; omega) (by omega)
  obtain ⟨den, hden⟩ : ∃ den : ℝ, den = ((r : ℝ) - 2) * ((e : ℝ) - 1) + ((v : ℝ) - 2) := ⟨_, rfl⟩
  have hden_pos : 0 < den := by rw [hden]; nlinarith
  obtain ⟨p_u, hpu⟩ : ∃ p_u : ℝ, p_u = ((v : ℝ) - 2 * (e : ℝ)) / den := ⟨_, rfl⟩
  obtain ⟨p_m, hpm⟩ : ∃ p_m : ℝ, p_m = ((e : ℝ) - 1) / den := ⟨_, rfl⟩
  have hpu_neg : p_u < 0 := hpu ▸ div_neg_of_neg_of_pos (by linarith) hden_pos
  have hpm_pos : 0 < p_m := hpm ▸ div_pos he1_pos hden_pos
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 2 * (r : ℝ) * (min (1 / 2 : ℝ) c) ^ (-p_m) := ⟨_, rfl⟩
  have hC_ge_2r : 2 * (r : ℝ) ≤ C := by
    have hmc : 0 < min (1 / 2 : ℝ) c := lt_min (by norm_num) hc_pos
    have h1 := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hmc
      ((min_le_left (1 / 2 : ℝ) c).trans (by norm_num)) (by linarith : -p_m ≤ 0)
    rw [hC]; nlinarith
  have hC_pos : 0 < C := by linarith
  obtain ⟨δ, hδ_pos, hδ_kr⟩ := randomCliqueGraph_cliqueCount_lower hr2
  have hrγ_pos : 0 < (r : ℝ) - γ := by linarith [hγ_eq, div_pos hv2_pos he1_pos]
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min 1 (min (1 / ((2 : ℝ) ^ (r + 1) * C ^ r))
    (min ((1 / (16 * C ^ 2)) ^ (1 / β))
      (min ((1 / (2 * C)) ^ (1 / p_m)) ((min (1 / 2 : ℝ) c) / (4 : ℝ) ^ ((r : ℝ) - γ))))) :=
    ⟨_, rfl⟩
  have hη_pos : 0 < η := by
    rw [hη]; have hmc : 0 < min (1 / 2 : ℝ) c := lt_min (by norm_num) hc_pos
    exact lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity))))
  have hη_le1 : η ≤ 1 := hη ▸ min_le_left _ _
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = 2 * δ * C ^ r := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ, c₂ = (2 / δ) * (2 : ℝ) ^ (2 ^ v) * (8 * C ^ 2) ^ e := ⟨_, rfl⟩
  refine ⟨η, c₁, c₂, hη_pos, hη_le1, by rw [hc₁]; positivity, by rw [hc₂]; positivity, ?_⟩
  intro n N hN1 hNn hN_lower hN_large
  have hrn : r ≤ n := by by_contra hlt; rw [Nat.choose_eq_zero_of_lt (by omega)] at hNn; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hNn_lt_η : (N : ℝ) * (n : ℝ) ^ (-(r : ℝ)) < η := by
    rw [Real.rpow_neg hn_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
      div_lt_iff₀ (pow_pos hn_pos r)]; exact hN_large
  have hn4 : 4 ≤ n := by
    by_contra hlt4
    have hη_c : (4 : ℝ) ^ ((r : ℝ) - γ) * η ≤ min (1 / 2) c := by
      have h1 : η ≤ (min (1 / 2 : ℝ) c) / (4 : ℝ) ^ ((r : ℝ) - γ) := by
        rw [hη]; exact (min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _)))
      rw [le_div_iff₀ (by positivity)] at h1; linarith
    have hpow_le4 : (n : ℝ) ^ ((r : ℝ) - γ) ≤ (4 : ℝ) ^ ((r : ℝ) - γ) :=
      Real.rpow_le_rpow hn_pos.le (by exact_mod_cast (by omega : n ≤ 4)) hrγ_pos.le
    have hnr_eq : (n : ℝ) ^ r = (n : ℝ) ^ γ * (n : ℝ) ^ ((r : ℝ) - γ) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_natCast]; ring_nf
    have h1 : (min (1 / 2 : ℝ) c) * (n : ℝ) ^ γ <
        η * ((n : ℝ) ^ γ * (n : ℝ) ^ ((r : ℝ) - γ)) := by
      have := mul_le_mul_of_nonneg_right (min_le_right (1 / 2 : ℝ) c)
        (by positivity : 0 ≤ (n : ℝ) ^ γ)
      rw [← hnr_eq]; linarith
    have h2 : η * ((n : ℝ) ^ γ * (n : ℝ) ^ ((r : ℝ) - γ)) ≤ (min (1 / 2 : ℝ) c) * (n : ℝ) ^ γ := by
      nlinarith [mul_le_mul_of_nonneg_left hpow_le4 hη_pos.le,
        show (0 : ℝ) ≤ (n : ℝ) ^ γ by positivity]
    linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (N : ℝ) * (n : ℝ) ^ (-(r : ℝ)) := ⟨_, rfl⟩
  have hq_pos : 0 < q := by rw [hq]; positivity
  have hq_lt_η : q < η := hq ▸ hNn_lt_η
  have hq_le1 : q ≤ 1 := hq_lt_η.le.trans hη_le1
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 2 * q ^ p_u := ⟨_, rfl⟩
  obtain ⟨m_real, hm_real⟩ : ∃ m_real : ℝ, m_real = C * q ^ p_m * (n : ℝ) := ⟨_, rfl⟩
  have hm_real_pos : 0 < m_real := by rw [hm_real]; positivity
  obtain ⟨m, hm_def⟩ : ∃ m : ℕ, m = Nat.ceil m_real := ⟨_, rfl⟩
  have hu_ge2 : 2 ≤ u := by
    have := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hq_pos hq_le1 hpu_neg.le
    rw [hu]; linarith
  have hmreal_ge_2r : 2 * (r : ℝ) ≤ m_real := by
    have hq_ge : (min (1 / 2 : ℝ) c) * (n : ℝ) ^ (γ - (r : ℝ)) ≤ q := by
      rw [hq, show (n : ℝ) ^ (γ - (r : ℝ)) = (n : ℝ) ^ γ * (n : ℝ) ^ (-(r : ℝ)) by
        rw [← Real.rpow_add hn_pos, sub_eq_add_neg], ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (min_le_right _ _)
        (by positivity)).trans hN_lower) (by positivity)
    have hpow_q := Real.rpow_le_rpow (mul_nonneg (le_min (by norm_num) hc_pos.le)
      (Real.rpow_nonneg hn_pos.le _)) hq_ge hpm_pos.le
    have hexp_n : (γ - (r : ℝ)) * p_m = -1 := by
      have h1 : (γ - (r : ℝ)) * ((e : ℝ) - 1) = -den := by
        rw [hγ_eq, hden]; field_simp [he1_pos.ne']; ring
      rw [hpm, ← mul_div_assoc, h1, neg_div, div_self hden_pos.ne']
    have hc'_pos : 0 < min (1 / 2 : ℝ) c := lt_min (by norm_num) hc_pos
    have halg : C * ((min (1 / 2 : ℝ) c) * (n : ℝ) ^ (γ - (r : ℝ))) ^ p_m * (n : ℝ) =
        2 * (r : ℝ) := by
      rw [hC, Real.mul_rpow hc'_pos.le (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le,
        hexp_n, Real.rpow_neg hn_pos.le, Real.rpow_one]
      have hc_id : (min (1 / 2 : ℝ) c) ^ (-p_m) * (min (1 / 2 : ℝ) c) ^ p_m = 1 := by
        rw [← Real.rpow_add hc'_pos, neg_add_cancel, Real.rpow_zero]
      calc 2 * (r : ℝ) * (min (1 / 2 : ℝ) c) ^ (-p_m) *
              ((min (1 / 2 : ℝ) c) ^ p_m * (n : ℝ)⁻¹) * (n : ℝ)
          = 2 * (r : ℝ) * ((min (1 / 2 : ℝ) c) ^ (-p_m) * (min (1 / 2 : ℝ) c) ^ p_m) *
              ((n : ℝ)⁻¹ * (n : ℝ)) := by ring
        _ = 2 * (r : ℝ) := by rw [hc_id, inv_mul_cancel₀ hn_pos.ne']; ring
    rw [hm_real, ← halg]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_q hC_pos.le) hn_pos.le
  have hm_ge_mreal : m_real ≤ (m : ℝ) := hm_def ▸ Nat.le_ceil m_real
  have hmr : 2 * r ≤ m := by rw [hm_def]; exact_mod_cast hmreal_ge_2r.trans (Nat.le_ceil m_real)
  have hm_le_2mreal : (m : ℝ) ≤ 2 * m_real := by
    rw [hm_def]; have := Nat.ceil_lt_add_one hm_real_pos.le; linarith
  have hmreal_le_half_n : m_real ≤ (n : ℝ) / 2 := by
    have hη_pm : C * η ^ p_m ≤ 1 / 2 := by
      have h1 : η ≤ (1 / (2 * C)) ^ (1 / p_m) := by
        rw [hη]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          (min_le_left _ _)))
      have h2 := Real.rpow_le_rpow hη_pos.le h1 hpm_pos.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hpm_pos.ne', Real.rpow_one] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 hC_pos.le
      rwa [mul_one_div, show C / (2 * C) = 1 / 2 by field_simp [hC_pos.ne']] at h3
    have h1 := (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hq_pos.le hq_lt_η.le hpm_pos.le) hC_pos.le).trans hη_pm
    rw [hm_real]; linarith [mul_le_mul_of_nonneg_right h1 hn_pos.le]
  have hmn : m ≤ n := by
    have hn4R : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have := hm_def ▸ Nat.ceil_lt_add_one hm_real_pos.le
    exact_mod_cast (by linarith : (m : ℝ) ≤ (n : ℝ))
  have humreal_r : u * m_real ^ r = 2 * C ^ r * (N : ℝ) := by
    rw [hu, hm_real, mul_pow, mul_pow, ← Real.rpow_natCast (q ^ p_m) r,
      ← Real.rpow_mul hq_pos.le, ← Real.rpow_natCast (n : ℝ) r]
    have hexp_q : p_u + p_m * (r : ℝ) = 1 := by
      have h1 : ((v : ℝ) - 2 * (e : ℝ)) + ((e : ℝ) - 1) * (r : ℝ) = den := by rw [hden]; ring
      rw [hpu, hpm, div_mul_eq_mul_div, ← add_div, h1, div_self hden_pos.ne']
    have hq_comb : q ^ p_u * q ^ (p_m * (r : ℝ)) = q := by
      rw [← Real.rpow_add hq_pos, hexp_q, Real.rpow_one]
    have hn_cancel : (n : ℝ) ^ (-(r : ℝ)) * (n : ℝ) ^ (r : ℝ) = 1 := by
      rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]
    calc 2 * q ^ p_u * (C ^ r * q ^ (p_m * (r : ℝ)) * (n : ℝ) ^ (r : ℝ))
        = 2 * C ^ r * (q ^ p_u * q ^ (p_m * (r : ℝ))) * (n : ℝ) ^ (r : ℝ) := by ring
      _ = 2 * C ^ r * (N : ℝ) * ((n : ℝ) ^ (-(r : ℝ)) * (n : ℝ) ^ (r : ℝ)) := by
          rw [hq_comb, hq]; ring
      _ = 2 * C ^ r * (N : ℝ) := by rw [hn_cancel, mul_one]
  have hum_r_le : u * (m : ℝ) ^ r ≤ (n : ℝ) ^ r := by
    have hη_r : (2 : ℝ) ^ (r + 1) * C ^ r * η ≤ 1 := by
      have h1 : η ≤ 1 / ((2 : ℝ) ^ (r + 1) * C ^ r) := by
        rw [hη]; exact (min_le_right _ _).trans (min_le_left _ _)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2 : ℝ) ^ (r + 1) * C ^ r)
      rwa [mul_one_div, div_self (by positivity : (2 : ℝ) ^ (r + 1) * C ^ r ≠ 0)] at h2
    calc u * (m : ℝ) ^ r ≤ u * (2 * m_real) ^ r :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_2mreal r)
            (by positivity)
      _ = (2 : ℝ) ^ r * (u * m_real ^ r) := by rw [mul_pow]; ring
      _ = (2 : ℝ) ^ (r + 1) * C ^ r * (N : ℝ) := by rw [humreal_r, pow_succ]; ring
      _ ≤ (2 : ℝ) ^ (r + 1) * C ^ r * (η * (n : ℝ) ^ r) :=
          mul_le_mul_of_nonneg_left hN_large.le (by positivity)
      _ = ((2 : ℝ) ^ (r + 1) * C ^ r * η) * (n : ℝ) ^ r := by ring
      _ ≤ 1 * (n : ℝ) ^ r := mul_le_mul_of_nonneg_right hη_r (pow_nonneg hn_pos.le r)
      _ = (n : ℝ) ^ r := one_mul _
  have hum2_bound : u * (m : ℝ) ^ 2 * (n : ℝ) ^ (-2 : ℝ) ≤ 8 * C ^ 2 * q ^ β := by
    have hexp_2 : p_u + p_m * 2 = β := by
      have h1 : ((v : ℝ) - 2 * (e : ℝ)) + ((e : ℝ) - 1) * 2 = (v : ℝ) - 2 := by ring
      rw [hpu, hpm, div_mul_eq_mul_div, ← add_div, h1, hβ, betaParam_def, Nat.card_eq_fintype_card,
        ← hv, ← he_def, ← hden]
    have halg_mreal : u * m_real ^ 2 * (n : ℝ) ^ (-2 : ℝ) = 2 * C ^ 2 * q ^ β := by
      rw [hu, hm_real, mul_pow, mul_pow, ← Real.rpow_natCast (q ^ p_m) 2, ← Real.rpow_mul hq_pos.le,
        ← Real.rpow_natCast (n : ℝ) 2]
      have hn2 : (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-2 : ℝ) = 1 := by
        rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
      have hq2 : q ^ p_u * q ^ (p_m * 2) = q ^ β := by rw [← Real.rpow_add hq_pos, hexp_2]
      calc 2 * q ^ p_u * (C ^ 2 * q ^ (p_m * 2) * (n : ℝ) ^ (2 : ℝ)) * (n : ℝ) ^ (-2 : ℝ)
          = 2 * C ^ 2 * (q ^ p_u * q ^ (p_m * 2)) * ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-2 : ℝ)) := by
              ring
        _ = 2 * C ^ 2 * q ^ β := by rw [hq2, hn2, mul_one]
    calc u * (m : ℝ) ^ 2 * (n : ℝ) ^ (-2 : ℝ) ≤ u * (2 * m_real) ^ 2 * (n : ℝ) ^ (-2 : ℝ) := by
          have := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_2mreal 2; gcongr
      _ = 8 * C ^ 2 * q ^ β := by linarith [halg_mreal]
  have hum2_lt : u * (m : ℝ) ^ 2 < (n : ℝ) ^ 2 := by
    have hη_β : 8 * C ^ 2 * η ^ β ≤ 1 / 2 := by
      have h1 : η ≤ (1 / (16 * C ^ 2)) ^ (1 / β) := by
        rw [hη]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have h2 := Real.rpow_le_rpow hη_pos.le h1 hβ_pos.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ_pos.ne', Real.rpow_one] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 8 * C ^ 2)
      have h4 : 8 * C ^ 2 * (1 / (16 * C ^ 2)) = 1 / 2 := by field_simp [hC_pos.ne']; ring
      linarith
    have hq_β := Real.rpow_le_rpow hq_pos.le hq_lt_η.le hβ_pos.le
    have hlt1 : u * (m : ℝ) ^ 2 * (n : ℝ) ^ (-2 : ℝ) < 1 := by
      have := mul_le_mul_of_nonneg_left hq_β (by positivity : 0 ≤ 8 * C ^ 2); linarith
    rwa [Real.rpow_neg hn_pos.le, Real.rpow_two, ← div_eq_mul_inv,
      div_lt_one (pow_pos hn_pos 2)] at hlt1
  have hcrit_m : 1 < u * ((m : ℝ) / (n : ℝ)) ^ γ := by
    have hexp_γ : p_u + p_m * γ = 0 := by
      have h1 : ((v : ℝ) - 2 * (e : ℝ)) + ((e : ℝ) - 1) * γ = 0 := by
        rw [hγ_eq]; field_simp [he1_pos.ne']; ring
      rw [hpu, hpm, div_mul_eq_mul_div, ← add_div, h1, zero_div]
    have hrpow_le := Real.rpow_le_rpow (div_nonneg hm_real_pos.le hn_pos.le)
      (div_le_div_of_nonneg_right hm_ge_mreal hn_pos.le) hγ_pos.le
    have hCγ : 1 ≤ C ^ γ := Real.one_le_rpow (by linarith : (1 : ℝ) ≤ C) hγ_pos.le
    have hval : u * (m_real / (n : ℝ)) ^ γ = 2 * C ^ γ := by
      rw [hu, hm_real, mul_div_cancel_right₀ _ hn_pos.ne', Real.mul_rpow hC_pos.le (by positivity),
        ← Real.rpow_mul hq_pos.le]
      calc 2 * q ^ p_u * (C ^ γ * q ^ (p_m * γ))
          = 2 * C ^ γ * (q ^ p_u * q ^ (p_m * γ)) := by ring
        _ = 2 * C ^ γ := by rw [← Real.rpow_add hq_pos, hexp_γ, Real.rpow_zero, mul_one]
    have hmul := mul_le_mul_of_nonneg_left hrpow_le (by positivity : 0 ≤ u)
    linarith
  have hprob_clq : δ < (randomCliqueMeasure u m n).real
      {ω | δ * u * (m : ℝ) ^ r < (cliqueCount (randomCliqueGraph m ω) r : ℝ)} :=
    hδ_kr (by linarith) hmr hum_r_le
  have hexp_F : ∫ ω, ((randomCliqueGraph m ω).copyCount F : ℝ) ∂(randomCliqueMeasure u m n) ≤
      (2 : ℝ) ^ (2 ^ v) * (8 * C ^ 2 * q ^ β) ^ e * (n : ℝ) ^ v := by
    have h1 := expected_copyCount_randomCliqueGraph_bound hbal (he_def ▸ he) hmn hum2_lt
      (by rw [← hv, ← he_def, ← hγ_eq]; exact hcrit_m)
    rw [← hv, ← he_def] at h1
    have hpow := pow_le_pow_left₀ (by positivity) hum2_bound e
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity))
  obtain ⟨B, hB⟩ : ∃ B : ℝ,
      B = (2 / δ) * ((2 : ℝ) ^ (2 ^ v) * (8 * C ^ 2 * q ^ β) ^ e * (n : ℝ) ^ v) := ⟨_, rfl⟩
  have hB_pos : 0 < B := by rw [hB]; positivity
  have hprob_F_bad : (randomCliqueMeasure u m n).real
      {ω | B ≤ ((randomCliqueGraph m ω).copyCount F : ℝ)} ≤ δ / 2 := by
    have hnn : 0 ≤ᵐ[randomCliqueMeasure u m n]
        (fun ω : CliqueSampleSpace n m ↦ ((randomCliqueGraph m ω).copyCount F : ℝ)) :=
      Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _
    have hm := mul_meas_ge_le_integral_of_nonneg hnn Integrable.of_finite B
    have hB_eq : B * (δ / 2) =
        (2 : ℝ) ^ (2 ^ v) * (8 * C ^ 2 * q ^ β) ^ e * (n : ℝ) ^ v := by
      rw [hB]; field_simp [hδ_pos.ne']
    exact le_of_mul_le_mul_left (by linarith) hB_pos
  let Good₁ : Set (CliqueSampleSpace n m) :=
    {ω | δ * u * (m : ℝ) ^ r < (cliqueCount (randomCliqueGraph m ω) r : ℝ)}
  let Good₂ : Set (CliqueSampleSpace n m) :=
    {ω | ((randomCliqueGraph m ω).copyCount F : ℝ) < B}
  have hGood₂_ge : 1 - δ / 2 ≤ (randomCliqueMeasure u m n).real Good₂ := by
    have hcompl_eq : Good₂ᶜ = {ω | B ≤ ((randomCliqueGraph m ω).copyCount F : ℝ)} := by
      ext ω; simp only [Good₂, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    have hc := measureReal_compl (μ := randomCliqueMeasure u m n) (s := Good₂)
      MeasurableSet.of_discrete
    rw [hcompl_eq, probReal_univ] at hc; linarith
  have hinter_pos : 0 < (randomCliqueMeasure u m n).real (Good₁ ∩ Good₂) := by
    have hunion_le1 : (randomCliqueMeasure u m n).real (Good₁ ∪ Good₂) ≤ 1 :=
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
    have hadd := measureReal_union_add_inter (μ := randomCliqueMeasure u m n)
      (s := Good₁) (t := Good₂) MeasurableSet.of_discrete
    linarith
  have hinter_ne : (Good₁ ∩ Good₂).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measureReal_empty] at hinter_pos; exact lt_irrefl 0 hinter_pos
  obtain ⟨ω, hω₁, hω₂⟩ := hinter_ne
  simp only [Good₁, Good₂, Set.mem_ofPred_eq] at hω₁ hω₂
  refine ⟨randomCliqueGraph m ω, ?_, ?_⟩
  · have hmr_pow := pow_le_pow_left₀ hm_real_pos.le hm_ge_mreal r
    calc c₁ * (N : ℝ) = δ * (u * m_real ^ r) := by rw [hc₁, humreal_r]; ring
      _ ≤ δ * (u * (m : ℝ) ^ r) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmr_pow (by positivity)) hδ_pos.le
      _ = δ * u * (m : ℝ) ^ r := by ring
      _ ≤ (cliqueCount (randomCliqueGraph m ω) r : ℝ) := hω₁.le
  · have hB_eq : B = c₂ * q ^ ((e : ℝ) * β) * (n : ℝ) ^ v := by
      rw [hB, hc₂, mul_pow, ← Real.rpow_natCast (q ^ β) e, ← Real.rpow_mul hq_pos.le, mul_comm β]
      ring
    rw [← hv, ← he_def, ← hβ, ← hq, ← hB_eq]; exact hω₂.le

private theorem exists_graph_twoBalanced_clique_supersat_of_card_lt_two_mul_edges
    {W : Type*} [Fintype W] {F : SimpleGraph W}
    (hbal : IsTwoBalanced F) (he : 2 ≤ F.edgeSet.ncard)
    {r : ℕ} (hr2 : 2 ≤ r) (hrF : r < Fintype.card W)
    (hv_lt_2e : Fintype.card W < 2 * F.edgeSet.ncard) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ n N : ℕ, 1 ≤ N → N ≤ n.choose r →
        ∃ G : SimpleGraph (Fin n),
          c₁ * (N : ℝ) ≤ (cliqueCount G r : ℝ) ∧
          (G.copyCount F : ℝ) ≤
            c₂ * ((N : ℝ) * (n : ℝ) ^ (-(r : ℝ))) ^ ((F.edgeSet.ncard : ℝ) * betaParam r F) *
              (n : ℝ) ^ Fintype.card W := by
  classical
  obtain ⟨v, hv⟩ : ∃ v : ℕ, v = Fintype.card W := ⟨_, rfl⟩
  obtain ⟨e, he_def⟩ : ∃ e : ℕ, e = F.edgeSet.ncard := ⟨_, rfl⟩
  have hv3 : 3 ≤ v := by rw [← hv] at hrF; omega
  have he2R : (2 : ℝ) ≤ (e : ℝ) := by exact_mod_cast (he_def ▸ he)
  have he1_pos : (0 : ℝ) < (e : ℝ) - 1 := by linarith
  have hv_lt_2eR : (v : ℝ) < 2 * (e : ℝ) := by exact_mod_cast (hv ▸ he_def ▸ hv_lt_2e)
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = (2 : ℝ) - ((v : ℝ) - 2) / ((e : ℝ) - 1) := ⟨_, rfl⟩
  have hv3R : (3 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv3
  have hv2_pos : (0 : ℝ) < (v : ℝ) - 2 := by linarith
  have hγ_pos : 0 < γ := by rw [hγ, sub_pos, div_lt_iff₀ he1_pos]; linarith
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = betaParam r F := ⟨_, rfl⟩
  have hβ_pos : 0 < β :=
    hβ ▸ betaParam_pos hr2 (by rw [Nat.card_eq_fintype_card]; omega) (by omega)
  obtain ⟨c₀, hc₀_pos, hev⟩ := generalizedExtremalNumber_twoBalanced_lower hbal he hr2 hrF
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  let M₀ : ℕ := max N₀ 1
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min c₀ (1 / (M₀ : ℝ) ^ γ) := ⟨_, rfl⟩
  have hc_pos : 0 < c := hc ▸ lt_min hc₀_pos (by positivity)
  have hc_le_c₀ : c ≤ c₀ := hc ▸ min_le_left _ _
  have hc_le_M₀ : c ≤ 1 / (M₀ : ℝ) ^ γ := hc ▸ min_le_right _ _
  obtain ⟨η, c₁_mid, c₂_mid, hη_pos, _, hc₁_mid_pos, hc₂_mid_pos, hmid⟩ :=
    exists_intermediate_random_clique_graph hbal he hr2 hrF hv_lt_2e hc_pos hγ_pos
      (by rw [hγ, hv, he_def])
  refine ⟨min 1 c₁_mid, lt_min zero_lt_one hc₁_mid_pos,
    max (η ^ (-((e : ℝ) * β))) c₂_mid, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro n N hN1 hNn
  have hrn : r ≤ n := by by_contra hlt; rw [Nat.choose_eq_zero_of_lt (by omega)] at hNn; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hrhs_nonneg : 0 ≤ (max (η ^ (-((e : ℝ) * β))) c₂_mid) *
      ((N : ℝ) * (n : ℝ) ^ (-(r : ℝ))) ^ ((F.edgeSet.ncard : ℝ) * betaParam r F) *
        (n : ℝ) ^ Fintype.card W := by
    have : 0 < max (η ^ (-((e : ℝ) * β))) c₂_mid :=
      lt_of_lt_of_le (by positivity) (le_max_left _ _)
    positivity
  by_cases hN_ex : N ≤ generalizedExtremalNumber n (⊤ : SimpleGraph (Fin r)) F
  · have hex_free : ∃ G₀ : SimpleGraph (Fin n), F.Free G₀ := by
      refine ⟨⊥, fun ⟨φ⟩ ↦ ?_⟩
      obtain ⟨edge, hedge⟩ := Set.nonempty_of_ncard_ne_zero (by omega : F.edgeSet.ncard ≠ 0)
      induction edge using Sym2.ind with | _ a b =>
      exact φ.toHom.map_rel (F.mem_edgeSet.mp hedge)
    obtain ⟨G, hG_free, hG_clq⟩ :=
      exists_free_copyCount_eq_generalizedExtremalNumber (H := (⊤ : SimpleGraph (Fin r))) hex_free
    refine ⟨G, ?_, ?_⟩
    · have hN_le_clq : (N : ℝ) ≤ (cliqueCount G r : ℝ) := by
        rw [cliqueCount_def, hG_clq]; exact_mod_cast hN_ex
      exact (mul_le_mul_of_nonneg_right (min_le_left 1 c₁_mid) hN_pos.le).trans (by linarith)
    · rw [copyCount_eq_zero.mpr hG_free, Nat.cast_zero]; exact hrhs_nonneg
  push Not at hN_ex
  have hN_lower : c * (n : ℝ) ^ γ ≤ (N : ℝ) := by
    by_cases hn_big : N₀ ≤ n
    · have h1 := hN₀ n hn_big; rw [← hv, ← he_def, ← hγ] at h1
      have h2 : (generalizedExtremalNumber n (⊤ : SimpleGraph (Fin r)) F : ℝ) < (N : ℝ) := by
        exact_mod_cast hN_ex
      have := mul_le_mul_of_nonneg_right hc_le_c₀ (by positivity : 0 ≤ (n : ℝ) ^ γ); linarith
    · have hpow_le := Real.rpow_le_rpow hn_pos.le
        (by exact_mod_cast (by omega : n ≤ M₀) : (n : ℝ) ≤ (M₀ : ℝ)) hγ_pos.le
      have h1 := mul_le_mul hc_le_M₀ hpow_le (by positivity) (by positivity)
      rw [one_div_mul_cancel (by positivity)] at h1
      have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      linarith
  by_cases hN_large : η * (n : ℝ) ^ r ≤ (N : ℝ)
  · refine ⟨(⊤ : SimpleGraph (Fin n)), ?_, ?_⟩
    · rw [cliqueCount_top]
      have hNnR : (N : ℝ) ≤ (n.choose r : ℝ) := by exact_mod_cast hNn
      exact (mul_le_mul_of_nonneg_right (min_le_left 1 c₁_mid) hN_pos.le).trans (by linarith)
    · have htop_le : ((⊤ : SimpleGraph (Fin n)).copyCount F : ℝ) ≤ (n : ℝ) ^ v := by
        have hnat := copyCount_le_pow_of_verts_subset F (⊤ : SimpleGraph (Fin n)) Finset.univ
          (fun _ _ _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
        rw [Finset.card_univ, Fintype.card_fin, ← hv] at hnat; exact_mod_cast hnat
      have hη_le_Nn : η ≤ (N : ℝ) * (n : ℝ) ^ (-(r : ℝ)) := by
        rw [Real.rpow_neg hn_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
          le_div_iff₀ (pow_pos hn_pos r)]; exact hN_large
      have hpow_le := Real.rpow_le_rpow hη_pos.le hη_le_Nn (by positivity : 0 ≤ (e : ℝ) * β)
      have h1 : (1 : ℝ) ≤ (max (η ^ (-((e : ℝ) * β))) c₂_mid) *
          ((N : ℝ) * (n : ℝ) ^ (-(r : ℝ))) ^ ((e : ℝ) * β) := by
        calc (1 : ℝ) = η ^ (-((e : ℝ) * β)) * η ^ ((e : ℝ) * β) := by
              rw [← Real.rpow_add hη_pos, neg_add_cancel, Real.rpow_zero]
          _ ≤ (max (η ^ (-((e : ℝ) * β))) c₂_mid) *
                ((N : ℝ) * (n : ℝ) ^ (-(r : ℝ))) ^ ((e : ℝ) * β) :=
              mul_le_mul (le_max_left _ _) hpow_le (by positivity) (by positivity)
      rw [← hv, ← he_def, ← hβ]
      nlinarith [show (0 : ℝ) ≤ (n : ℝ) ^ v by positivity]
  push Not at hN_large
  obtain ⟨G, hG_clq, hG_copy⟩ := hmid n N hN1 hNn hN_lower hN_large
  exact ⟨G, (mul_le_mul_of_nonneg_right (min_le_right 1 c₁_mid) hN_pos.le).trans hG_clq,
    hG_copy.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))⟩

/-- **Random cliques supersaturation theorem**: for every
`2`-balanced graph `F` with `e(F) ≥ 2` and `2 ≤ r < v(F)`, there exist `c₁ > 0` and `c₂ > 0`
such that for all `1 ≤ N ≤ n.choose r`, there exists an `n`-vertex graph `G` with `c₁ * N`
`r`-cliques and at most `c₂ * (N * n ^ (-r)) ^ (e(F) * β_r(F)) * n ^ v(F)` copies of `F`. -/
theorem exists_graph_twoBalanced_clique_supersat {W : Type*} [Fintype W]
    {F : SimpleGraph W} (hbal : IsTwoBalanced F) (he : 2 ≤ F.edgeSet.ncard)
    {r : ℕ} (hr2 : 2 ≤ r) (hrF : r < Fintype.card W) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ n N : ℕ, 1 ≤ N → N ≤ n.choose r →
        ∃ G : SimpleGraph (Fin n),
          c₁ * (N : ℝ) ≤ (cliqueCount G r : ℝ) ∧
          (G.copyCount F : ℝ) ≤
            c₂ * ((N : ℝ) * (n : ℝ) ^ (-(r : ℝ))) ^ ((F.edgeSet.ncard : ℝ) * betaParam r F) *
              (n : ℝ) ^ Fintype.card W := by
  have hv_le_2e : Fintype.card W ≤ 2 * F.edgeSet.ncard := by
    simpa [Nat.card_eq_fintype_card] using hbal.card_le_two_mul_edges he
  rcases Nat.lt_or_eq_of_le hv_le_2e with hv_lt | hv_eq
  · exact exists_graph_twoBalanced_clique_supersat_of_card_lt_two_mul_edges hbal he hr2 hrF hv_lt
  · exact exists_graph_twoBalanced_clique_supersat_of_card_eq_two_mul_edges hbal he hr2 hv_eq

end RandomCliquesSupersat

end Papers.arxiv_2312_08265
