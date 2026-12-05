module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsin-Lun Li, "Application of the Deffuant
   model in money exchange", arXiv:2307.02512 (v1), https://arxiv.org/abs/2307.02512. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import Papers.arxiv_2307_02512.Basic

import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Asymptotic Component Triviality and Equal-Wealth Convergence

This module formalizes the asymptotic componentwise `δ`-triviality of update graphs and the
almost-sure equal-wealth convergence theorems of Hsin-Lun Li, *Application of the Deffuant model in
money exchange* (`arXiv:2307.02512v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_02512.bddAbove_and_ciSup_abs_sub_half_lt_half_iff` and
  `Papers.arxiv_2307_02512.bounds_of_forall_abs_sub_half_le`: guarded supremum characterization
  `sup_{t ≥ 0} |μ(t) - 1 / 2| < 1 / 2` and uniform `(0, 1)` / dispersion-factor bounds.
* `Papers.arxiv_2307_02512.summable_sum_sq_sub_of_sup_lt_half`,
  `Papers.arxiv_2307_02512.eventually_allComponentsDeltaTrivial_of_sup_lt_half`, and
  `Papers.arxiv_2307_02512.ae_eventually_allComponentsDeltaTrivial`: square-summability of step
  increments and deterministic/almost-sure eventual `δ`-triviality of update-graph components.
* `Papers.arxiv_2307_02512.majorizedBy_moneyStep_of_mem_Icc`,
  `Papers.arxiv_2307_02512.exists_tendsto_incSort_of_majorizedBy_succ_left`, and
  `Papers.arxiv_2307_02512.exists_tendsto_coord_of_tendsto_incSort_of_sub_tendsto_zero`:
  majorization contraction, sorted-profile convergence, and coordinatewise trajectory convergence.
* `Papers.arxiv_2307_02512.exists_connected_and_frequently_eq`,
  `Papers.arxiv_2307_02512.ae_frequently_U_eq_of_mem_candidateSupport`,
  `Papers.arxiv_2307_02512.ae_tendsto_average_wealth`, and
  `Papers.arxiv_2307_02512.ae_tendsto_average_wealth_of_const_connected`: finite-graph pigeonhole,
  second Borel–Cantelli recurrence, and almost-sure convergence to `(∑ j, m₀ j ω) / n`.
* `Papers.arxiv_2307_02512.equalWealthGraph` and
  `Papers.arxiv_2307_02512.equalWealth_threeAgent_nonvacuous`: time-varying non-complete
  three-agent witness verifying all hypotheses and equal-wealth convergence simultaneously.

## Source correspondence

* `\label{lemma:asymptotic stability}`: `eventually_allComponentsDeltaTrivial_of_sup_lt_half`,
  `ae_eventually_allComponentsDeltaTrivial`, `eventually_allComponentsDeltaTrivial_ae`.
* `\label{thm: equal wealth}`: `ae_tendsto_average_wealth_of_frequently_eq_connected`,
  `ae_tendsto_average_wealth`.
* Section 2 constant-connected social graph consequence:
  `ae_tendsto_average_wealth_of_const_connected`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Sym2 unitInterval

namespace Papers.arxiv_2307_02512

/-! ### Guarded Supremum Bounds for Transaction Rates -/

section SupremumBounds

/-- Because `⨆` on `ℝ` is totalized to `0` on unbounded sets, the uniform strict bound
`sup_{t ≥ 0} |μ(t) - 1 / 2| < 1 / 2` is expressed by pairing `BddAbove` with `(⨆ t, ...) < 1 / 2`,
which is equivalent to the existence of `R < 1 / 2` uniformly bounding `|μ t - 1 / 2|`. -/
theorem bddAbove_and_ciSup_abs_sub_half_lt_half_iff {μ : ℕ → ℝ} :
    (BddAbove (Set.range fun t : ℕ ↦ |μ t - 1 / 2|) ∧ (⨆ t : ℕ, |μ t - 1 / 2|) < 1 / 2) ↔
      ∃ R < (1 / 2 : ℝ), ∀ t : ℕ, |μ t - 1 / 2| ≤ R := by
  refine ⟨fun ⟨hbdd, hlt⟩ ↦ ⟨⨆ t : ℕ, |μ t - 1 / 2|, hlt, fun t ↦ le_ciSup hbdd t⟩, ?_⟩
  rintro ⟨R, hRlt, hle⟩
  have hbdd : BddAbove (Set.range fun t : ℕ ↦ |μ t - 1 / 2|) :=
    ⟨R, by rintro _ ⟨t, rfl⟩; exact hle t⟩
  exact ⟨hbdd, (ciSup_le hle).trans_lt hRlt⟩

/-- Any uniform upper bound `R` on `|μ t - 1 / 2|` over `t : ℕ` is nonnegative. -/
theorem nonneg_of_forall_abs_sub_half_le {μ : ℕ → ℝ} {R : ℝ} (h : ∀ t : ℕ, |μ t - 1 / 2| ≤ R) :
    0 ≤ R := (abs_nonneg _).trans (h 0)

/-- Two-sided interval bounds on `x` from `|x - 1 / 2| ≤ R`. -/
theorem mem_Icc_of_abs_sub_half_le {x R : ℝ} (h : |x - 1 / 2| ≤ R) :
    1 / 2 - R ≤ x ∧ x ≤ 1 / 2 + R := by
  rcases abs_le.mp h with ⟨hl, hr⟩; exact ⟨by linarith, by linarith⟩

/-- Strict containment `x ∈ (0, 1)` whenever `|x - 1 / 2| ≤ R` and `R < 1 / 2`. -/
theorem mem_Ioo_zero_one_of_abs_sub_half_le {x R : ℝ} (hR : R < 1 / 2) (h : |x - 1 / 2| ≤ R) :
    x ∈ Set.Ioo 0 1 := by
  rcases mem_Icc_of_abs_sub_half_le h with ⟨hl, hr⟩; exact ⟨by linarith, by linarith⟩

/-- Uniform positive lower bound `(1 / 2 - R) / (1 / 2 + R) ≤ 1 / x - 1` whenever
`|x - 1 / 2| ≤ R` and `R < 1 / 2`. -/
theorem div_le_one_div_sub_one_of_abs_sub_half_le {x R : ℝ} (hR : R < 1 / 2)
    (h : |x - 1 / 2| ≤ R) : (1 / 2 - R) / (1 / 2 + R) ≤ 1 / x - 1 := by
  have hR0 : 0 ≤ R := (abs_nonneg _).trans h
  rcases mem_Icc_of_abs_sub_half_le h with ⟨hl, hr⟩
  have hden : 0 < 1 / 2 + R := by linarith
  have hinv : 1 / (1 / 2 + R) ≤ 1 / x := one_div_le_one_div_of_le (by linarith) hr
  have heq : (1 / 2 - R) / (1 / 2 + R) = 1 / (1 / 2 + R) - 1 := by field_simp [hden.ne']; ring
  linarith

/-- Sequence-level consequences of `|μ t - 1 / 2| ≤ R` with `R < 1 / 2`: nonnegativity of `R`,
two-sided bounds `[1 / 2 - R, 1 / 2 + R]`, containment in `(0, 1)`, and uniform positive lower
bound on `1 / μ t - 1`. -/
theorem bounds_of_forall_abs_sub_half_le {μ : ℕ → ℝ} {R : ℝ} (hR : R < 1 / 2)
    (h : ∀ t : ℕ, |μ t - 1 / 2| ≤ R) :
    0 ≤ R ∧ (∀ t : ℕ, 1 / 2 - R ≤ μ t ∧ μ t ≤ 1 / 2 + R) ∧
      (∀ t : ℕ, μ t ∈ Set.Ioo 0 1) ∧
      (∀ t : ℕ, (1 / 2 - R) / (1 / 2 + R) ≤ 1 / μ t - 1) :=
  ⟨nonneg_of_forall_abs_sub_half_le h, fun t ↦ mem_Icc_of_abs_sub_half_le (h t),
    fun t ↦ mem_Ioo_zero_one_of_abs_sub_half_le hR (h t),
    fun t ↦ div_le_one_div_sub_one_of_abs_sub_half_le hR (h t)⟩

end SupremumBounds

/-! ### Deterministic and Almost-Sure Componentwise `δ`-Triviality -/

section AsymptoticStability

private lemma dispersion_sub_succ_ge_of_abs_sub_half_le {n : ℕ}
    {H : SimpleGraph (Fin n)} {U : Finset (Sym2 (Fin n))}
    (hcard : U.card ≤ 1) (hdiag : ∀ e ∈ U, ¬ e.IsDiag)
    {μ R : ℝ} (hR : R < 1 / 2) (hμ : |μ - 1 / 2| ≤ R) (m : Fin n → ℝ) :
    2 * (n : ℝ) * ((1 / 2 - R) / (1 / 2 + R)) * (∑ i : Fin n, (m i - moneyStep H U μ m i) ^ 2) ≤
      pairwiseSqDispersion m - pairwiseSqDispersion (moneyStep H U μ m) := by
  have hstep := pairwiseSqDispersion_sub_moneyStep H hcard hdiag μ m
  have hμ_ne : μ ≠ 0 := (mem_Ioo_zero_one_of_abs_sub_half_le hR hμ).1.ne'
  have hfac := div_le_one_div_sub_one_of_abs_sub_half_le hR hμ
  simp only [hμ_ne, ne_eq, not_false_eq_true, ↓reduceIte, mul_one] at hstep
  rw [hstep]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hfac (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ)))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma sum_range_dispersion_sub_le {n : ℕ} (m : ℕ → Fin n → ℝ) (s : ℕ) :
    ∑ t ∈ Finset.range s, (pairwiseSqDispersion (m t) - pairwiseSqDispersion (m (t + 1))) ≤
      pairwiseSqDispersion (m 0) := by
  rw [Finset.sum_range_sub' (fun t ↦ pairwiseSqDispersion (m t)) s]
  linarith [pairwiseSqDispersion_nonneg (m s)]

private lemma dispersion_drop_of_not_allComponentsDeltaTrivial {n : ℕ}
    {H : SimpleGraph (Fin n)} {U : Finset (Sym2 (Fin n))}
    (hcard : U.card ≤ 1) {μ R δ : ℝ} (hR : R < 1 / 2) (hμ : |μ - 1 / 2| ≤ R)
    (hδ : 0 < δ) {m : Fin n → ℝ}
    (hnot : ¬ AllComponentsDeltaTrivial (updateGraph H U) m δ) :
    0 < n ∧
      4 * (n : ℝ) * (1 / 2 - R) ^ 3 / (1 / 2 + R) * δ ^ 2 ≤
        pairwiseSqDispersion m - pairwiseSqDispersion (moneyStep H U μ m) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · rw [Finset.card_eq_zero.mp h0, updateGraph_empty] at hnot
    exact False.elim (hnot (allComponentsDeltaTrivial_bot m hδ.le))
  · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1
    induction e using Sym2.ind with
    | _ p q =>
      rw [allComponentsDeltaTrivial_updateGraph_singleton_iff hδ.le, not_imp, not_le] at hnot
      rcases hnot with ⟨hadj, hgt⟩
      have hR0 : 0 ≤ R := (abs_nonneg _).trans hμ
      rcases mem_Icc_of_abs_sub_half_le hμ with ⟨hμ_lo, _⟩
      have hlo_pos : 0 < 1 / 2 - R := by linarith
      have hhi_pos : 0 < 1 / 2 + R := by linarith
      have hμ_pos : 0 < μ := lt_of_lt_of_le hlo_pos hμ_lo
      have hfac := div_le_one_div_sub_one_of_abs_sub_half_le hR hμ
      have hstep := pairwiseSqDispersion_sub_moneyStep_singleton hadj hμ_pos.ne' m
      have hp_diff : (m p - moneyStep H {s(p, q)} μ m p) ^ 2 = μ ^ 2 * (m p - m q) ^ 2 := by
        rw [moneyStep_singleton_left hadj]; ring
      have hδ_sq : δ ^ 2 ≤ (m p - m q) ^ 2 := by
        rw [← sq_abs (m p - m q)]; exact sq_le_sq' (by linarith) hgt.le
      have hprod1 : (1 / 2 - R) ^ 2 * δ ^ 2 ≤ μ ^ 2 * (m p - m q) ^ 2 :=
        mul_le_mul (sq_le_sq' (by linarith) hμ_lo) hδ_sq (sq_nonneg δ) (sq_nonneg μ)
      have hprod2 := mul_le_mul hfac hprod1 (by positivity) (le_trans (by positivity) hfac)
      have hscaled := mul_le_mul_of_nonneg_left hprod2 (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ))
      refine ⟨Fin.pos p, ?_⟩
      rw [hstep, hp_diff]
      have hrewL : 4 * (n : ℝ) * (1 / 2 - R) ^ 3 / (1 / 2 + R) * δ ^ 2 =
          4 * (n : ℝ) * (((1 / 2 - R) / (1 / 2 + R)) * ((1 / 2 - R) ^ 2 * δ ^ 2)) := by
        field_simp [hhi_pos.ne']
      rw [hrewL, mul_assoc (4 * (n : ℝ))]
      exact hscaled

/-- Under `sup_{t ≥ 0} |μ(t) - 1 / 2| < 1 / 2`, the one-step squared wealth changes
`∑ i, (m t i - m (t + 1) i) ^ 2` are summable over `t : ℕ`. -/
theorem summable_sum_sq_sub_of_sup_lt_half {n : ℕ} {G : ℕ → SimpleGraph (Fin n)}
    {U : ℕ → Finset (Sym2 (Fin n))} {μ : ℕ → ℝ} {m : ℕ → Fin n → ℝ}
    (hm : ∀ t, m (t + 1) = moneyStep (G t) (U t) (μ t) (m t))
    (hcard : ∀ t, (U t).card ≤ 1) (hdiag : ∀ t e, e ∈ U t → ¬ e.IsDiag)
    (hμ : BddAbove (Set.range fun t : ℕ ↦ |μ t - 1 / 2|) ∧ (⨆ t : ℕ, |μ t - 1 / 2|) < 1 / 2) :
    Summable (fun t : ℕ ↦ ∑ i : Fin n, (m t i - m (t + 1) i) ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · convert summable_zero with t; simp
  · rcases bddAbove_and_ciSup_abs_sub_half_lt_half_iff.mp hμ with ⟨R, hR, hμR⟩
    have hR0 : 0 ≤ R := nonneg_of_forall_abs_sub_half_le hμR
    have hlo_pos : 0 < 1 / 2 - R := by linarith
    have hhi_pos : 0 < 1 / 2 + R := by linarith
    have hn_real : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    let c : ℝ := 2 * (n : ℝ) * ((1 / 2 - R) / (1 / 2 + R))
    have hc_pos : 0 < c := by positivity
    refine summable_of_sum_range_le (c := pairwiseSqDispersion (m 0) / c)
      (fun t ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun s ↦ ?_
    rw [le_div_iff₀' hc_pos, Finset.mul_sum]
    refine (Finset.sum_le_sum fun t _ ↦ ?_).trans (sum_range_dispersion_sub_le m s)
    have hstep := dispersion_sub_succ_ge_of_abs_sub_half_le
      (H := G t) (hcard t) (hdiag t) hR (hμR t) (m t)
    rwa [← hm t] at hstep

/-- Under `sup_{t ≥ 0} |μ(t) - 1 / 2| < 1 / 2`, every agent's one-step wealth increment
`m (t + 1) i - m t i` converges to `0` as `t → ∞`. -/
theorem tendsto_sub_succ_zero_of_sup_lt_half {n : ℕ} {G : ℕ → SimpleGraph (Fin n)}
    {U : ℕ → Finset (Sym2 (Fin n))} {μ : ℕ → ℝ} {m : ℕ → Fin n → ℝ}
    (hm : ∀ t, m (t + 1) = moneyStep (G t) (U t) (μ t) (m t))
    (hcard : ∀ t, (U t).card ≤ 1) (hdiag : ∀ t e, e ∈ U t → ¬ e.IsDiag)
    (hμ : BddAbove (Set.range fun t : ℕ ↦ |μ t - 1 / 2|) ∧ (⨆ t : ℕ, |μ t - 1 / 2|) < 1 / 2)
    (i : Fin n) :
    Filter.Tendsto (fun t ↦ m (t + 1) i - m t i) Filter.atTop (nhds 0) := by
  have hsum_zero := (summable_sum_sq_sub_of_sup_lt_half hm hcard hdiag hμ).tendsto_atTop_zero
  have hsq_zero : Filter.Tendsto (fun t ↦ (m (t + 1) i - m t i) ^ 2) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_zero
      (fun _ ↦ sq_nonneg _) fun t ↦ ?_
    have hcomm : (m (t + 1) i - m t i) ^ 2 = (m t i - m (t + 1) i) ^ 2 := by ring
    rw [hcomm]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (m t j - m (t + 1) j)) (Finset.mem_univ i)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
  have habs_zero : Filter.Tendsto (fun t ↦ |m (t + 1) i - m t i|) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hsqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr habs_zero

/-- Deterministic sample-path eventual `δ`-triviality: if `sup_{t ≥ 0} |μ(t) - 1 / 2| < 1 / 2`,
then for every `δ > 0`, all connected components of `updateGraph (G t) (U t)` are `δ`-trivial with
respect to `m t` for all sufficiently large `t`. -/
theorem eventually_allComponentsDeltaTrivial_of_sup_lt_half {n : ℕ}
    {G : ℕ → SimpleGraph (Fin n)} {U : ℕ → Finset (Sym2 (Fin n))}
    {μ : ℕ → ℝ} {m : ℕ → Fin n → ℝ}
    (hm : ∀ t, m (t + 1) = moneyStep (G t) (U t) (μ t) (m t))
    (hcard : ∀ t, (U t).card ≤ 1) (hdiag : ∀ t e, e ∈ U t → ¬ e.IsDiag)
    (hμ : BddAbove (Set.range fun t : ℕ ↦ |μ t - 1 / 2|) ∧ (⨆ t : ℕ, |μ t - 1 / 2|) < 1 / 2)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in Filter.atTop, AllComponentsDeltaTrivial (updateGraph (G t) (U t)) (m t) δ := by
  by_contra hnot_ev
  obtain ⟨φ, hφ, hnot⟩ := Filter.extraction_of_frequently_atTop (Filter.not_eventually.mp hnot_ev)
  rcases bddAbove_and_ciSup_abs_sub_half_lt_half_iff.mp hμ with ⟨R, hR, hμR⟩
  have hR0 : 0 ≤ R := nonneg_of_forall_abs_sub_half_le hμR
  have hlo_pos : 0 < 1 / 2 - R := by linarith
  have hhi_pos : 0 < 1 / 2 + R := by linarith
  have hstep_drop : ∀ k : ℕ, 0 < n ∧
      4 * (n : ℝ) * (1 / 2 - R) ^ 3 / (1 / 2 + R) * δ ^ 2 ≤
        pairwiseSqDispersion (m (φ k)) - pairwiseSqDispersion (m (φ k + 1)) := fun k ↦ by
    have hd := dispersion_drop_of_not_allComponentsDeltaTrivial
      (H := G (φ k)) (hcard (φ k)) hR (hμR (φ k)) hδ (hnot k)
    rwa [← hm (φ k)] at hd
  have hn_real : 0 < (n : ℝ) := Nat.cast_pos.mpr (hstep_drop 0).1
  let c : ℝ := 4 * (n : ℝ) * (1 / 2 - R) ^ 3 / (1 / 2 + R) * δ ^ 2
  have hc_pos : 0 < c := by positivity
  have hnonneg_diff : ∀ t : ℕ,
      0 ≤ pairwiseSqDispersion (m t) - pairwiseSqDispersion (m (t + 1)) := fun t ↦ by
    have hge := dispersion_sub_succ_ge_of_abs_sub_half_le
      (H := G t) (hcard t) (hdiag t) hR (hμR t) (m t)
    rw [← hm t] at hge
    have hsum_nn : 0 ≤ ∑ i : Fin n, (m t i - m (t + 1) i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact le_trans (by positivity) hge
  obtain ⟨K, hK⟩ := exists_nat_gt (pairwiseSqDispersion (m 0) / c)
  have hK_mul : pairwiseSqDispersion (m 0) < (K : ℝ) * c := (div_lt_iff₀ hc_pos).mp hK
  have hsub : (Finset.range K).map ⟨φ, hφ.injective⟩ ⊆ Finset.range (φ K) := by
    intro t ht
    rcases Finset.mem_map.mp ht with ⟨k, hk, rfl⟩
    exact Finset.mem_range.mpr (hφ (Finset.mem_range.mp hk))
  have hsum_le : (K : ℝ) * c ≤ pairwiseSqDispersion (m 0) := by
    calc
      (K : ℝ) * c = ∑ _k ∈ Finset.range K, c := by simp
      _ ≤ ∑ k ∈ Finset.range K,
            (pairwiseSqDispersion (m (φ k)) - pairwiseSqDispersion (m (φ k + 1))) :=
          Finset.sum_le_sum fun k _ ↦ (hstep_drop k).2
      _ = ∑ t ∈ (Finset.range K).map ⟨φ, hφ.injective⟩,
            (pairwiseSqDispersion (m t) - pairwiseSqDispersion (m (t + 1))) := by
          rw [Finset.sum_map]; rfl
      _ ≤ ∑ t ∈ Finset.range (φ K),
            (pairwiseSqDispersion (m t) - pairwiseSqDispersion (m (t + 1))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦ hnonneg_diff t
      _ ≤ pairwiseSqDispersion (m 0) := sum_range_dispersion_sub_le m (φ K)
  linarith

/-- Almost surely under `sup_{t ≥ 0} |μ(t) - 1 / 2| < 1 / 2`, for every `δ > 0` all connected
components of the update graph `updateGraph (G t) (U t ω)` are `δ`-trivial after some finite
time. -/
theorem ae_eventually_allComponentsDeltaTrivial {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {G : ℕ → SimpleGraph (Fin n)} {U : ℕ → Ω → Finset (Sym2 (Fin n))}
    {μ : ℕ → Ω → ℝ} {m₀ : Fin n → Ω → ℝ} {d : Fin n → ℝ} {P : Measure Ω}
    [inst : IsMoneyExchange G U μ m₀ d P]
    (hμ : ∀ᵐ ω ∂P, BddAbove (Set.range fun t : ℕ ↦ |μ t ω - 1 / 2|) ∧
      (⨆ t : ℕ, |μ t ω - 1 / 2|) < 1 / 2) :
    ∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ → ∀ᶠ t in Filter.atTop,
      AllComponentsDeltaTrivial (updateGraph (G t) (U t ω))
        (fun i ↦ moneyTrajectory G U μ m₀ t i ω) δ := by
  filter_upwards [hμ] with ω hω δ hδ
  exact eventually_allComponentsDeltaTrivial_of_sup_lt_half
    (fun t ↦ funext fun i ↦ moneyTrajectory_succ G U μ m₀ t i ω)
    (fun t ↦ inst.card_U_le_one t ω) (fun t _ he ↦ inst.not_isDiag_of_mem_U t ω he) hω hδ

/-- Fixed-`δ` corollary of `ae_eventually_allComponentsDeltaTrivial`: for any `δ > 0`, almost
surely all connected components of `updateGraph (G t) (U t ω)` are eventually `δ`-trivial. -/
theorem eventually_allComponentsDeltaTrivial_ae {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {G : ℕ → SimpleGraph (Fin n)} {U : ℕ → Ω → Finset (Sym2 (Fin n))}
    {μ : ℕ → Ω → ℝ} {m₀ : Fin n → Ω → ℝ} {d : Fin n → ℝ} {P : Measure Ω}
    [IsMoneyExchange G U μ m₀ d P]
    (hμ : ∀ᵐ ω ∂P, BddAbove (Set.range fun t : ℕ ↦ |μ t ω - 1 / 2|) ∧
      (⨆ t : ℕ, |μ t ω - 1 / 2|) < 1 / 2)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∀ᶠ t in Filter.atTop,
      AllComponentsDeltaTrivial (updateGraph (G t) (U t ω))
        (fun i ↦ moneyTrajectory G U μ m₀ t i ω) δ := by
  filter_upwards [ae_eventually_allComponentsDeltaTrivial
    (G := G) (U := U) (μ := μ) (m₀ := m₀) (d := d) (P := P) hμ] with ω hω
  exact hω δ hδ

end AsymptoticStability

/-! ### Majorization Contraction and Coordinatewise Trajectory Convergence -/

section MajorizationConvergence

private lemma card_filter_val_lt_eq {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ j.val < k).card = k := by
  have hbij :
      (Finset.univ.filter fun j : Fin n ↦ j.val < k) = Finset.univ.map (Fin.castLEEmb hk) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hj ↦ ⟨⟨j, hj⟩, rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.isLt⟩
  rw [hbij, Finset.card_map, Finset.card_fin]

/-- When `U.card ≤ 1` and `μ ∈ [0, 1]`, a single money update step contracts the wealth profile in
the majorization order: `moneyStep H U μ m ≺ m`. -/
theorem majorizedBy_moneyStep_of_mem_Icc {n : ℕ} (H : SimpleGraph (Fin n))
    {U : Finset (Sym2 (Fin n))} (hcard : U.card ≤ 1)
    {μ : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (m : Fin n → ℝ) :
    TauCeti.MajorizedBy (moneyStep H U μ m) m := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · rw [Finset.card_eq_zero.mp h0, moneyStep_empty]; exact TauCeti.MajorizedBy.refl m
  · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1
    induction e using Sym2.ind with
    | _ p q =>
      by_cases hadj : H.Adj p q
      · rcases hμ with ⟨hμ0, hμ1⟩
        have hconv : ∀ i : Fin n,
            moneyStep H {s(p, q)} μ m i = (1 - μ) * m i + μ * m (Equiv.swap p q i) := by
          intro i
          by_cases hip : i = p
          · subst hip; rw [moneyStep_singleton_left hadj, Equiv.swap_apply_left]; ring
          · by_cases hiq : i = q
            · subst hiq; rw [moneyStep_singleton_right hadj, Equiv.swap_apply_right]; ring
            · rw [moneyStep_singleton_of_ne H μ m hip hiq, Equiv.swap_apply_of_ne_of_ne hip hiq]
              ring
        let m' : Fin n → ℝ := moneyStep H {s(p, q)} μ m
        rw [TauCeti.majorizedBy_iff]
        refine ⟨fun k ↦ ?_, sum_moneyStep H {s(p, q)} μ m⟩
        rw [← TauCeti.prefixSum_min k (TauCeti.incSort m),
          ← TauCeti.prefixSum_min k (TauCeti.incSort m')]
        let k' : ℕ := min k n
        let S : Finset (Fin n) :=
          (Finset.univ.filter fun j : Fin n ↦ j.val < k').map (Tuple.sort m').toEmbedding
        have hScard : S.card = k' := by
          rw [Finset.card_map, card_filter_val_lt_eq (min_le_right k n)]
        have hpref_m' : TauCeti.prefixSum k' (TauCeti.incSort m') = ∑ i ∈ S, m' i := by
          rw [TauCeti.prefixSum_def, Finset.sum_map]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [TauCeti.incSort_def]; rfl
        have hsum_split :
            ∑ i ∈ S, m' i =
              (1 - μ) * (∑ i ∈ S, m i) + μ * ∑ i ∈ S, (m ∘ Equiv.swap p q) i := by
          simp_rw [m', hconv, Function.comp_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hle1 : TauCeti.prefixSum k' (TauCeti.incSort m) ≤ ∑ i ∈ S, m i := by
          simpa only [hScard] using TauCeti.prefixSum_incSort_le_sum m S
        have hle2 :
            TauCeti.prefixSum k' (TauCeti.incSort m) ≤ ∑ i ∈ S, (m ∘ Equiv.swap p q) i := by
          simpa only [hScard, TauCeti.incSort_comp_perm] using
            TauCeti.prefixSum_incSort_le_sum (m ∘ Equiv.swap p q) S
        rw [hpref_m', hsum_split]; nlinarith
      · rw [moneyStep_singleton_of_not_adj hadj]; exact TauCeti.MajorizedBy.refl m

/-- If a sequence of tuples contracts in majorization at every step (`m (t + 1) ≺ m t`), then each
sorted coordinate `TauCeti.incSort (m t) i` converges as `t → ∞`. -/
theorem exists_tendsto_incSort_of_majorizedBy_succ_left {n : ℕ} {m : ℕ → Fin n → ℝ}
    (hmaj : ∀ t : ℕ, TauCeti.MajorizedBy (m (t + 1)) (m t)) (i : Fin n) :
    ∃ u : ℝ, Filter.Tendsto (fun t ↦ TauCeti.incSort (m t) i) Filter.atTop (nhds u) := by
  have hmaj0 : ∀ t : ℕ, TauCeti.MajorizedBy (m t) (m 0) := fun t ↦ by
    induction t with
    | zero => exact TauCeti.MajorizedBy.refl (m 0)
    | succ t ih => exact (hmaj t).trans ih
  let B : ℝ := ∑ j : Fin n, |m 0 j|
  have hm0_le : ∀ j : Fin n, m 0 j ∈ Set.Iic B := fun j ↦
    (le_abs_self (m 0 j)).trans
      (Finset.single_le_sum (fun r _ ↦ abs_nonneg (m 0 r)) (Finset.mem_univ j))
  have hinc_le : ∀ (t : ℕ) (j : Fin n), TauCeti.incSort (m t) j ≤ B := fun t j ↦ by
    rw [TauCeti.incSort_def, Function.comp_apply]
    exact (hmaj0 t).mem_of_convex (convex_Iic B) hm0_le (Tuple.sort (m t) j)
  have hpref_conv : ∀ k : ℕ,
      ∃ s : ℝ, Filter.Tendsto (fun t ↦ TauCeti.prefixSum k (TauCeti.incSort (m t)))
        Filter.atTop (nhds s) := fun k ↦ by
    have hmono : Monotone (fun t ↦ TauCeti.prefixSum k (TauCeti.incSort (m t))) :=
      monotone_nat_of_le_succ fun t ↦ (TauCeti.majorizedBy_iff.mp (hmaj t)).1 k
    have hbdd : BddAbove (Set.range fun t ↦ TauCeti.prefixSum k (TauCeti.incSort (m t))) := by
      refine ⟨∑ _j : Fin n with _j.val < k, B, ?_⟩
      rintro _ ⟨t, rfl⟩; dsimp only; rw [TauCeti.prefixSum_def]
      exact Finset.sum_le_sum fun j _ ↦ hinc_le t j
    exact ⟨_, tendsto_atTop_ciSup hmono hbdd⟩
  rcases hpref_conv (i.val + 1) with ⟨s₁, hs₁⟩
  rcases hpref_conv i.val with ⟨s₀, hs₀⟩
  refine ⟨s₁ - s₀, ?_⟩
  have hdiff : (fun t ↦ TauCeti.incSort (m t) i) =
      fun t ↦ TauCeti.prefixSum (i.val + 1) (TauCeti.incSort (m t)) -
        TauCeti.prefixSum i.val (TauCeti.incSort (m t)) :=
    funext fun t ↦ by linarith [TauCeti.prefixSum_succ i.isLt (TauCeti.incSort (m t))]
  rw [hdiff]; exact hs₁.sub hs₀

/-- If every sorted coordinate `TauCeti.incSort (m t) k` converges to `u k` and every coordinate's
one-step increment `m (t + 1) j - m t j` tends to `0`, then each unsorted coordinate `m t i`
converges to one of the limit values `u k`. -/
theorem exists_tendsto_coord_of_tendsto_incSort_of_sub_tendsto_zero {n : ℕ}
    {m : ℕ → Fin n → ℝ} {u : Fin n → ℝ}
    (hsort : ∀ k : Fin n,
      Filter.Tendsto (fun t ↦ TauCeti.incSort (m t) k) Filter.atTop (nhds (u k)))
    (hstep : ∀ j : Fin n, Filter.Tendsto (fun t ↦ m (t + 1) j - m t j) Filter.atTop (nhds 0))
    (i : Fin n) :
    ∃ L : ℝ, Filter.Tendsto (fun t ↦ m t i) Filter.atTop (nhds L) := by
  classical
  let D : Finset (Fin n × Fin n) := (Finset.univ ×ˢ Finset.univ).filter fun p ↦ u p.1 ≠ u p.2
  let η : ℝ := if hD : D.Nonempty then (D.image fun p ↦ |u p.1 - u p.2|).min' (hD.image _) / 4
    else 1
  have hη_pos : 0 < η := by
    dsimp [η]; split_ifs with hD
    · rcases Finset.mem_image.mp
        (Finset.min'_mem (D.image fun p ↦ |u p.1 - u p.2|) (hD.image _)) with ⟨p, hp, hval⟩
      linarith [abs_sub_pos.mpr (Finset.mem_filter.mp hp).2]
    · norm_num
  have hsep : ∀ a b : Fin n, u a ≠ u b → 3 * η < |u a - u b| := fun a b hab ↦ by
    have habD : (a, b) ∈ D :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ a, Finset.mem_univ b⟩, hab⟩
    have hD : D.Nonempty := ⟨(a, b), habD⟩
    have hη_eq : η = (D.image fun p ↦ |u p.1 - u p.2|).min' (hD.image _) / 4 := by
      dsimp [η]; split_ifs; rfl
    have hmin_le := Finset.min'_le (D.image fun p ↦ |u p.1 - u p.2|) _
      (Finset.mem_image_of_mem _ habD)
    linarith
  have hex_near : ∀ δ : ℝ, 0 < δ → ∃ T : ℕ, ∀ t ≥ T, ∃ k : Fin n, |m t i - u k| < δ := by
    intro δ hδ
    have hall : ∀ᶠ t in Filter.atTop, ∀ k : Fin n, |TauCeti.incSort (m t) k - u k| < δ :=
      Filter.eventually_all.mpr fun k ↦ by
        simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (hsort k) δ hδ
    rcases Filter.eventually_atTop.mp hall with ⟨T, hT⟩
    refine ⟨T, fun t ht ↦ ?_⟩
    obtain ⟨π, hπ⟩ := TauCeti.exists_perm_incSort (m t)
    have hval : TauCeti.incSort (m t) (π.symm i) = m t i := by
      simpa [Function.comp_apply] using congr_fun hπ (π.symm i)
    exact ⟨π.symm i, by simpa only [hval] using hT t ht (π.symm i)⟩
  obtain ⟨T₁, hT₁⟩ := hex_near η hη_pos
  have hstep_ev : ∀ᶠ t in Filter.atTop, |m (t + 1) i - m t i| < η := by
    simpa only [Real.dist_eq, sub_zero] using Metric.tendsto_nhds.mp (hstep i) η hη_pos
  obtain ⟨T₂, hT₂⟩ := Filter.eventually_atTop.mp hstep_ev
  let T₀ : ℕ := max T₁ T₂
  obtain ⟨k₀, hk₀⟩ := hT₁ T₀ (le_max_left T₁ T₂)
  have hlock : ∀ t ≥ T₀, |m t i - u k₀| < η := by
    refine Nat.le_induction hk₀ fun t ht ih ↦ ?_
    obtain ⟨k₁, hk₁⟩ := hT₁ (t + 1) ((le_max_left T₁ T₂).trans (ht.trans (Nat.le_succ t)))
    have hst : |m (t + 1) i - m t i| < η := hT₂ t ((le_max_right T₁ T₂).trans ht)
    have heq_u : u k₀ = u k₁ := by
      by_contra hne
      have hgt := hsep k₀ k₁ hne
      have h1 : u k₀ - u k₁ =
          -(m t i - u k₀) - (m (t + 1) i - m t i) + (m (t + 1) i - u k₁) := by ring
      have ha := abs_add_le (-(m t i - u k₀) - (m (t + 1) i - m t i)) (m (t + 1) i - u k₁)
      have hb := abs_sub (-(m t i - u k₀)) (m (t + 1) i - m t i)
      rw [abs_neg] at hb; rw [← h1] at ha
      linarith
    rwa [heq_u]
  refine ⟨u k₀, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨Tδ, hTδ⟩ := hex_near (min ε η) (lt_min hε hη_pos)
  refine ⟨max T₀ Tδ, fun t ht ↦ ?_⟩
  obtain ⟨k, hk⟩ := hTδ t ((le_max_right T₀ Tδ).trans ht)
  have hk_η : |m t i - u k| < η := hk.trans_le (min_le_right ε η)
  have hk0_η : |m t i - u k₀| < η := hlock t ((le_max_left T₀ Tδ).trans ht)
  have heq_u : u k₀ = u k := by
    by_contra hne
    have hgt := hsep k₀ k hne
    have h1 : u k₀ - u k = -(m t i - u k₀) + (m t i - u k) := by ring
    have ha := abs_add_le (-(m t i - u k₀)) (m t i - u k)
    rw [abs_neg, ← h1] at ha
    linarith
  rw [Real.dist_eq, heq_u]
  exact hk.trans_le (min_le_left ε η)

/-- Deterministic coordinatewise convergence under `sup_{t ≥ 0} |μ(t) - 1 / 2| < 1 / 2`: every
agent's wealth `m t i` converges as `t → ∞`. -/
theorem exists_tendsto_coord_of_sup_lt_half {n : ℕ} {G : ℕ → SimpleGraph (Fin n)}
    {U : ℕ → Finset (Sym2 (Fin n))} {μ : ℕ → ℝ} {m : ℕ → Fin n → ℝ}
    (hm : ∀ t, m (t + 1) = moneyStep (G t) (U t) (μ t) (m t))
    (hcard : ∀ t, (U t).card ≤ 1) (hdiag : ∀ t e, e ∈ U t → ¬ e.IsDiag)
    (hμ : BddAbove (Set.range fun t : ℕ ↦ |μ t - 1 / 2|) ∧ (⨆ t : ℕ, |μ t - 1 / 2|) < 1 / 2)
    (i : Fin n) :
    ∃ L : ℝ, Filter.Tendsto (fun t ↦ m t i) Filter.atTop (nhds L) := by
  rcases bddAbove_and_ciSup_abs_sub_half_lt_half_iff.mp hμ with ⟨R, hR, hμR⟩
  have hmaj : ∀ t : ℕ, TauCeti.MajorizedBy (m (t + 1)) (m t) := fun t ↦ by
    rw [hm t]
    have hIoo := mem_Ioo_zero_one_of_abs_sub_half_le hR (hμR t)
    exact majorizedBy_moneyStep_of_mem_Icc (G t) (hcard t) ⟨hIoo.1.le, hIoo.2.le⟩ (m t)
  choose u hu using fun k : Fin n ↦ exists_tendsto_incSort_of_majorizedBy_succ_left hmaj k
  exact exists_tendsto_coord_of_tendsto_incSort_of_sub_tendsto_zero hu
    (tendsto_sub_succ_zero_of_sup_lt_half hm hcard hdiag hμ) i

end MajorizationConvergence

/-! ### Finite-Graph Pigeonhole, Second Borel–Cantelli, and Equal-Wealth Convergence -/

section EqualWealthTheorem

/-- Finite-graph pigeonhole principle: if `(G t).Connected` holds for infinitely many `t : ℕ`, then
some fixed connected graph `H : SimpleGraph (Fin n)` satisfies `G t = H` for infinitely many `t`. -/
theorem exists_connected_and_frequently_eq {n : ℕ} {G : ℕ → SimpleGraph (Fin n)}
    (hconn : ∃ᶠ t in Filter.atTop, (G t).Connected) :
    ∃ H : SimpleGraph (Fin n), H.Connected ∧ ∃ᶠ t in Filter.atTop, G t = H := by
  by_contra! h
  have hall : ∀ᶠ t in Filter.atTop, ∀ H : SimpleGraph (Fin n), G t = H → ¬ H.Connected :=
    Filter.eventually_all.mpr fun H ↦ by
      by_cases hH : H.Connected
      · exact (h H hH).mono fun _ ht heq ↦ False.elim (ht heq)
      · exact Filter.Eventually.of_forall fun _ _ ↦ hH
  exact hconn (hall.mono fun t ht ↦ ht (G t) rfl)

/-- Second Borel–Cantelli recurrence along any strictly increasing deterministic time sequence `τ`:
every finset `a ∈ candidateSupport U P` is realized infinitely often by `U (τ k) ω` almost
surely. -/
theorem ae_frequently_U_eq_of_mem_candidateSupport {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {G : ℕ → SimpleGraph (Fin n)} {U : ℕ → Ω → Finset (Sym2 (Fin n))}
    {μ : ℕ → Ω → ℝ} {m₀ : Fin n → Ω → ℝ} {d : Fin n → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [inst : IsMoneyExchange G U μ m₀ d P]
    {a : Finset (Sym2 (Fin n))} (ha : a ∈ candidateSupport U P)
    {τ : ℕ → ℕ} (hτ : StrictMono τ) : ∀ᵐ ω ∂P, ∃ᶠ k in Filter.atTop, U (τ k) ω = a := by
  let B : ℕ → Set Ω := fun k ↦ U (τ k) ⁻¹' {a}
  have hB_meas : ∀ k : ℕ, MeasurableSet (B k) :=
    fun k ↦ inst.measurable_U (τ k) (measurableSet_singleton a)
  have hU_sub := inst.iIndepFun_U.precomp hτ.injective
  have hB_indep : ProbabilityTheory.iIndepSet B P :=
    (ProbabilityTheory.iIndepSet_iff_meas_biInter hB_meas).mpr fun s ↦
      hU_sub.measure_inter_preimage_eq_mul s fun _ _ ↦ measurableSet_singleton a
  have hB_prob : ∀ k : ℕ, P (B k) = P {ω | U 0 ω = a} := fun k ↦
    IsMoneyExchange.measure_U_eq (G := G) (U := U) (μ := μ) (m₀ := m₀) (d := d) (P := P) (τ k) a
  have htsum : (∑' k : ℕ, P (B k)) = ∞ := by
    simp_rw [hB_prob]; exact ENNReal.tsum_const_eq_top_of_ne_zero (mem_candidateSupport_iff.mp ha)
  have hlim := ProbabilityTheory.measure_limsup_eq_one hB_meas hB_indep htsum
  have hmeas_lim : MeasurableSet (Filter.limsup B Filter.atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat']
    exact MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun i ↦ hB_meas (i + m)
  filter_upwards [(MeasureTheory.mem_ae_iff_prob_eq_one hmeas_lim).mpr hlim] with ω hω
  simpa only [B, Set.mem_preimage, Set.mem_singleton_iff,
    Filter.mem_limsup_iff_frequently_mem] using hω

/-- Almost-sure convergence to the average initial wealth `(∑ j, m₀ j ω) / n` whenever a fixed
connected graph `H` appears infinitely often in `G` and every edge of `H` lies in the union of
`candidateSupport U P`. -/
theorem ae_tendsto_average_wealth_of_frequently_eq_connected {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {G : ℕ → SimpleGraph (Fin n)} {U : ℕ → Ω → Finset (Sym2 (Fin n))}
    {μ : ℕ → Ω → ℝ} {m₀ : Fin n → Ω → ℝ} {d : Fin n → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [inst : IsMoneyExchange G U μ m₀ d P]
    (hμ : ∀ᵐ ω ∂P, BddAbove (Set.range fun t : ℕ ↦ |μ t ω - 1 / 2|) ∧
      (⨆ t : ℕ, |μ t ω - 1 / 2|) < 1 / 2)
    {H : SimpleGraph (Fin n)} (hH : H.Connected) (hfreq : ∃ᶠ t in Filter.atTop, G t = H)
    (hsupp : H.edgeSet ⊆ ⋃ a ∈ candidateSupport U P, (a : Set (Sym2 (Fin n)))) :
    ∀ᵐ ω ∂P, ∀ i : Fin n, Filter.Tendsto (fun t ↦ moneyTrajectory G U μ m₀ t i ω) Filter.atTop
      (nhds ((∑ j : Fin n, m₀ j ω) / (n : ℝ))) := by
  obtain ⟨τ, hτ, hGτ⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos hH.nonempty.some).ne'
  have hsing_supp : ∀ {p q : Fin n}, H.Adj p q → {s(p, q)} ∈ candidateSupport U P := by
    intro p q hadj
    rcases Set.mem_iUnion₂.mp (hsupp (H.mem_edgeSet.mpr hadj)) with ⟨a, ha, hmem⟩
    rcases IsMoneyExchange.candidateSupport_subset_singleton_offDiag
      (G := G) (U := U) (μ := μ) (m₀ := m₀) (d := d) (P := P) ha with ⟨_, _, rfl⟩
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hmem; rwa [hmem]
  have hBC : ∀ᵐ ω ∂P, ∀ p q : Fin n, H.Adj p q →
      ∃ᶠ k in Filter.atTop, U (τ k) ω = {s(p, q)} := by
    refine MeasureTheory.ae_all_iff.mpr fun p ↦ MeasureTheory.ae_all_iff.mpr fun q ↦ ?_
    by_cases hadj : H.Adj p q
    · filter_upwards [ae_frequently_U_eq_of_mem_candidateSupport
        (G := G) (U := U) (μ := μ) (m₀ := m₀) (d := d) (P := P) (hsing_supp hadj) hτ] with _ hω
      exact fun _ ↦ hω
    · exact Filter.Eventually.of_forall fun _ h ↦ False.elim (hadj h)
  filter_upwards [hμ, ae_eventually_allComponentsDeltaTrivial
    (G := G) (U := U) (μ := μ) (m₀ := m₀) (d := d) (P := P) hμ, hBC] with ω hμω hL6ω hBCω
  let m : ℕ → Fin n → ℝ := fun t j ↦ moneyTrajectory G U μ m₀ t j ω
  have hm_step : ∀ t : ℕ, m (t + 1) = moneyStep (G t) (U t ω) (μ t ω) (m t) :=
    fun t ↦ funext fun j ↦ moneyTrajectory_succ G U μ m₀ t j ω
  choose L hL using fun j : Fin n ↦ exists_tendsto_coord_of_sup_lt_half hm_step
    (fun t ↦ inst.card_U_le_one t ω) (fun t _ he ↦ inst.not_isDiag_of_mem_U t ω he) hμω j
  have hadj_eq : ∀ {p q : Fin n}, H.Adj p q → L p = L q := by
    intro p q hadj; by_contra hne
    let ε : ℝ := |L p - L q| / 3
    have hε_pos : 0 < ε := div_pos (abs_sub_pos.mpr hne) (by norm_num)
    have hdiff_ev : ∀ᶠ t in Filter.atTop, |(m t p - m t q) - (L p - L q)| < ε := by
      simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp ((hL p).sub (hL q)) ε hε_pos
    obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp hdiff_ev
    obtain ⟨T₂, hT₂⟩ := Filter.eventually_atTop.mp (hL6ω ε hε_pos)
    have hτ_ev := hτ.tendsto_atTop.eventually (Filter.eventually_ge_atTop (max T₁ T₂))
    obtain ⟨k, hUk, hk_ge⟩ := ((hBCω p q hadj).and_eventually hτ_ev).exists
    have hclose := hT₁ (τ k) ((le_max_left T₁ T₂).trans hk_ge)
    have hadj_upd : (updateGraph (G (τ k)) (U (τ k) ω)).Adj p q := by
      rw [updateGraph_adj, hUk, hGτ k]; exact ⟨Finset.mem_singleton_self _, hadj⟩
    have hle_ε := (hT₂ (τ k) ((le_max_right T₁ T₂).trans hk_ge)).abs_sub_le_of_adj hadj_upd
    have htri := abs_sub_le (L p - L q) (m (τ k) p - m (τ k) q) 0
    rw [sub_zero, sub_zero] at htri; rw [abs_sub_comm] at hclose
    have h3 : |L p - L q| = 3 * ε := by dsimp [ε]; ring
    linarith
  have hall_eq : ∀ i j : Fin n, L i = L j := fun i j ↦ by
    have hreach := hH i j; rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
    induction hreach using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hadj _ ih => exact (hadj_eq hadj).trans ih
  have hsum_tendsto :
      Filter.Tendsto (fun t ↦ ∑ j : Fin n, m t j) Filter.atTop (nhds (∑ j : Fin n, L j)) := by
    suffices ∀ S : Finset (Fin n),
        Filter.Tendsto (fun t ↦ ∑ j ∈ S, m t j) Filter.atTop (nhds (∑ j ∈ S, L j)) from
      this Finset.univ
    intro S; induction S using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih => simpa only [Finset.sum_cons] using (hL a).add ih
  have hsum_const : Filter.Tendsto (fun t ↦ ∑ j : Fin n, m t j) Filter.atTop
      (nhds (∑ j : Fin n, m₀ j ω)) := by
    rw [funext fun t ↦ sum_moneyTrajectory G U μ m₀ t ω]; exact tendsto_const_nhds
  have hsum_eq := tendsto_nhds_unique hsum_tendsto hsum_const
  intro i
  have hconst : ∑ j : Fin n, L j = (n : ℝ) * L i := by
    rw [Finset.sum_congr rfl fun j _ ↦ hall_eq j i]; simp
  rw [← (eq_div_iff hn_ne).mpr (by linarith : L i * (n : ℝ) = ∑ j : Fin n, m₀ j ω)]; exact hL i

/-- Equal-wealth convergence theorem: if `sup_{t ≥ 0} |μ(t) - 1 / 2| < 1 / 2` almost surely, the
social graph `G t` is connected infinitely often, and the union of the candidate support covers all
off-diagonal pairs `(⊤ : SimpleGraph (Fin n)).edgeSet`, then almost surely every agent's wealth
converges to the average initial wealth `(∑ j, m₀ j ω) / n`. -/
theorem ae_tendsto_average_wealth {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {G : ℕ → SimpleGraph (Fin n)} {U : ℕ → Ω → Finset (Sym2 (Fin n))}
    {μ : ℕ → Ω → ℝ} {m₀ : Fin n → Ω → ℝ} {d : Fin n → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [IsMoneyExchange G U μ m₀ d P]
    (hμ : ∀ᵐ ω ∂P, BddAbove (Set.range fun t : ℕ ↦ |μ t ω - 1 / 2|) ∧
      (⨆ t : ℕ, |μ t ω - 1 / 2|) < 1 / 2)
    (hconn : ∃ᶠ t in Filter.atTop, (G t).Connected)
    (hsupp : (⊤ : SimpleGraph (Fin n)).edgeSet ⊆
      ⋃ a ∈ candidateSupport U P, (a : Set (Sym2 (Fin n)))) :
    ∀ᵐ ω ∂P, ∀ i : Fin n, Filter.Tendsto (fun t ↦ moneyTrajectory G U μ m₀ t i ω) Filter.atTop
      (nhds ((∑ j : Fin n, m₀ j ω) / (n : ℝ))) := by
  obtain ⟨H, hH, hfreq⟩ := exists_connected_and_frequently_eq hconn
  exact ae_tendsto_average_wealth_of_frequently_eq_connected
    (d := d) hμ hH hfreq ((SimpleGraph.edgeSet_mono le_top).trans hsupp)

/-- Equal-wealth convergence for a constant connected social graph `H`: if every edge of `H` lies
in the union of `candidateSupport U P` and `sup_{t ≥ 0} |μ(t) - 1 / 2| < 1 / 2` almost surely, then
almost surely every agent's wealth converges to `(∑ j, m₀ j ω) / n`. -/
theorem ae_tendsto_average_wealth_of_const_connected {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {H : SimpleGraph (Fin n)} {U : ℕ → Ω → Finset (Sym2 (Fin n))}
    {μ : ℕ → Ω → ℝ} {m₀ : Fin n → Ω → ℝ} {d : Fin n → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [IsMoneyExchange (fun _ ↦ H) U μ m₀ d P]
    (hμ : ∀ᵐ ω ∂P, BddAbove (Set.range fun t : ℕ ↦ |μ t ω - 1 / 2|) ∧
      (⨆ t : ℕ, |μ t ω - 1 / 2|) < 1 / 2)
    (hconn : H.Connected)
    (hsupp : H.edgeSet ⊆ ⋃ a ∈ candidateSupport U P, (a : Set (Sym2 (Fin n)))) :
    ∀ᵐ ω ∂P, ∀ i : Fin n,
      Filter.Tendsto (fun t ↦ moneyTrajectory (fun _ ↦ H) U μ m₀ t i ω) Filter.atTop
        (nhds ((∑ j : Fin n, m₀ j ω) / (n : ℝ))) :=
  ae_tendsto_average_wealth_of_frequently_eq_connected
    (d := d) hμ hconn (Filter.Frequently.of_forall fun _ ↦ rfl) hsupp

end EqualWealthTheorem

/-! ### Non-Degenerate Three-Agent Time-Varying Social Graph Witness -/

section EqualWealthWitness

/-- Path graph `0 — 1 — 2` on three agents (`Fin 3`). -/
def equalWealthPathGraph : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2)}

/-- Explicit formula for `equalWealthPathGraph`. -/
theorem equalWealthPathGraph_def :
    equalWealthPathGraph = SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2)} := by rfl

/-- The path graph `0 — 1 — 2` on `Fin 3` is connected. -/
theorem equalWealthPathGraph_connected : equalWealthPathGraph.Connected := by
  have h1 : ∀ u : Fin 3, equalWealthPathGraph.Reachable 1 u := fun u ↦ by
    fin_cases u <;> first
      | exact SimpleGraph.Reachable.refl 1
      | exact SimpleGraph.Adj.reachable (by simp [equalWealthPathGraph])
  exact ⟨fun u v ↦ (h1 u).symm.trans (h1 v)⟩

/-- The path graph `0 — 1 — 2` on `Fin 3` is not complete because `0` and `2` are non-adjacent. -/
theorem equalWealthPathGraph_ne_top : equalWealthPathGraph ≠ ⊤ := by
  intro h; have hadj : equalWealthPathGraph.Adj 0 2 := by rw [h]; simp
  simp [equalWealthPathGraph] at hadj

/-- Time-varying social graph alternating between `equalWealthPathGraph` at even steps and `⊥` at
odd steps. -/
def equalWealthGraph (t : ℕ) : SimpleGraph (Fin 3) :=
  if t % 2 = 0 then equalWealthPathGraph else ⊥

/-- Explicit formula for `equalWealthGraph`. -/
theorem equalWealthGraph_def (t : ℕ) :
    equalWealthGraph t = if t % 2 = 0 then equalWealthPathGraph else ⊥ := by rfl

@[simp, grind =]
theorem equalWealthGraph_mul_two (k : ℕ) : equalWealthGraph (2 * k) = equalWealthPathGraph := by
  simp [equalWealthGraph]

@[simp, grind =]
theorem equalWealthGraph_mul_two_add_one (k : ℕ) : equalWealthGraph (2 * k + 1) = ⊥ := by
  simp [equalWealthGraph, (by omega : (2 * k + 1) % 2 = 1)]

/-- Product probability measure on `ThreeAgentSample` for the equal-wealth witness. -/
noncomputable def equalWealthMeasure : Measure ThreeAgentSample :=
  Measure.infinitePi fun _ ↦ (volume : Measure I)

/-- `equalWealthMeasure` is a probability measure. -/
instance instIsProbabilityMeasureEqualWealth : IsProbabilityMeasure equalWealthMeasure := by
  unfold equalWealthMeasure; infer_instance

private noncomputable def equalWealthEdgeChoice (x : I) : Finset (Sym2 (Fin 3)) :=
  if (x : ℝ) < 1 / 3 then {s(0, 1)} else if (x : ℝ) < 2 / 3 then {s(1, 2)} else {s(0, 2)}

/-- I.i.d. candidate-pair process assigning probability `1 / 3` to each off-diagonal pair. -/
noncomputable def equalWealthCandidates (t : ℕ) (ω : ThreeAgentSample) : Finset (Sym2 (Fin 3)) :=
  equalWealthEdgeChoice (ω (Sum.inr t))

/-- Explicit formula for `equalWealthCandidates`. -/
theorem equalWealthCandidates_def (t : ℕ) (ω : ThreeAgentSample) :
    equalWealthCandidates t ω =
      if (ω (Sum.inr t) : ℝ) < 1 / 3 then {s(0, 1)}
      else if (ω (Sum.inr t) : ℝ) < 2 / 3 then {s(1, 2)} else {s(0, 2)} := by rfl

/-- Independent continuous transaction-rate process supported on `[1 / 4, 3 / 4]`. -/
noncomputable def equalWealthRate (t : ℕ) (ω : ThreeAgentSample) : ℝ :=
  1 / 4 + (1 / 2) * (ω (Sum.inl (Sum.inr t)) : ℝ)

/-- Explicit formula for `equalWealthRate`. -/
theorem equalWealthRate_def (t : ℕ) (ω : ThreeAgentSample) :
    equalWealthRate t ω = 1 / 4 + (1 / 2) * (ω (Sum.inl (Sum.inr t)) : ℝ) := by rfl

/-- Independent continuous initial wealths supported on `[0, 1]`, `[2, 3]`, and `[4, 5]`. -/
noncomputable def equalWealthInitialMoney (i : Fin 3) (ω : ThreeAgentSample) : ℝ :=
  2 * (i.1 : ℝ) + 1 * (ω (Sum.inl (Sum.inl i)) : ℝ)

/-- Explicit formula for `equalWealthInitialMoney`. -/
theorem equalWealthInitialMoney_def (i : Fin 3) (ω : ThreeAgentSample) :
    equalWealthInitialMoney i ω = 2 * (i.1 : ℝ) + 1 * (ω (Sum.inl (Sum.inl i)) : ℝ) := by rfl

/-- Positive credibility vector `d = (20, 20, 20)`. -/
def equalWealthCredibility : Fin 3 → ℝ := fun _ ↦ 20

/-- Explicit formula for `equalWealthCredibility`. -/
theorem equalWealthCredibility_def (i : Fin 3) : equalWealthCredibility i = 20 := by rfl

private lemma measurable_equalWealthEdgeChoice : Measurable equalWealthEdgeChoice := by
  unfold equalWealthEdgeChoice; have hm : Measurable (fun x : I ↦ (x : ℝ)) := measurable_subtype_coe
  exact Measurable.ite (measurableSet_lt hm measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt hm measurable_const) measurable_const measurable_const)

private lemma nullSingleton_equalWealth_affine (idx : (Fin 3 ⊕ ℕ) ⊕ ℕ) {a b : ℝ} (hb : b ≠ 0) :
    NullSingletonClass
      (Measure.map (fun ω : ThreeAgentSample ↦ a + b * (ω idx : ℝ)) equalWealthMeasure) := by
  let f : I → ℝ := fun x ↦ a + b * (x : ℝ)
  have hf : Measurable f := measurable_const.add (measurable_const.mul measurable_subtype_coe)
  have hcomp : Measure.map (fun ω : ThreeAgentSample ↦ a + b * (ω idx : ℝ)) equalWealthMeasure =
      Measure.map f (volume : Measure I) := by
    change Measure.map (f ∘ fun ω : ThreeAgentSample ↦ ω idx) equalWealthMeasure = _
    rw [← Measure.map_map hf (measurable_pi_apply idx), equalWealthMeasure,
      Measure.infinitePi_map_eval (fun _ : (Fin 3 ⊕ ℕ) ⊕ ℕ ↦ (volume : Measure I)) idx]
  rw [hcomp]; refine ⟨fun c ↦ ?_⟩; rw [Measure.map_apply hf (measurableSet_singleton c)]
  refine Set.Subsingleton.measure_zero (fun x hx y hy ↦ ?_) _
  simp only [Set.mem_preimage, Set.mem_singleton_iff, f] at hx hy
  exact Subtype.ext (mul_left_cancel₀ hb (by linarith))

private lemma equalWealthCandidates_card_le_one (t : ℕ) (ω : ThreeAgentSample) :
    (equalWealthCandidates t ω).card ≤ 1 := by rw [equalWealthCandidates_def]; split_ifs <;> simp

private lemma equalWealthCandidates_not_isDiag (t : ℕ) (ω : ThreeAgentSample)
    {e : Sym2 (Fin 3)} (he : e ∈ equalWealthCandidates t ω) : ¬ e.IsDiag := by
  rw [equalWealthCandidates_def] at he
  split_ifs at he <;> (rw [Finset.mem_singleton] at he; subst he; decide)

private lemma equalWealthRate_abs_sub_half_le (t : ℕ) (ω : ThreeAgentSample) :
    |equalWealthRate t ω - 1 / 2| ≤ 1 / 4 := by
  rw [equalWealthRate_def]; rcases (ω (Sum.inl (Sum.inr t))).2 with ⟨hx0, hx1⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma equalWealthTrajectory_mem_Icc (t : ℕ) (ω : ThreeAgentSample) (i : Fin 3) :
    moneyTrajectory equalWealthGraph equalWealthCandidates equalWealthRate
      equalWealthInitialMoney t i ω ∈ Set.Icc (0 : ℝ) 5 := by
  induction t generalizing i with
  | zero =>
    rw [moneyTrajectory_zero, equalWealthInitialMoney_def]
    rcases (ω (Sum.inl (Sum.inl i))).2 with ⟨hx0, hx1⟩
    have hi : (i.1 : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ i.2
    exact ⟨by linarith [(Nat.cast_nonneg i.1 : (0 : ℝ) ≤ i.1)], by linarith⟩
  | succ t ih =>
    rw [moneyTrajectory_succ]
    rcases mem_Ioo_zero_one_of_abs_sub_half_le (by norm_num : (1 / 4 : ℝ) < 1 / 2)
      (equalWealthRate_abs_sub_half_le t ω) with ⟨hμ0, hμ1⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (equalWealthCandidates_card_le_one t ω) with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, moneyStep_empty]; exact ih i
    · obtain ⟨e, heq⟩ := Finset.card_eq_one.mp h1; rw [heq]; induction e using Sym2.ind with
      | _ p q =>
        by_cases hadj : (equalWealthGraph t).Adj p q
        · rcases ih p with ⟨hp0, hp5⟩; rcases ih q with ⟨hq0, hq5⟩
          by_cases hip : i = p
          · subst hip; rw [moneyStep_singleton_left hadj]; exact ⟨by nlinarith, by nlinarith⟩
          · by_cases hiq : i = q
            · subst hiq; rw [moneyStep_singleton_right hadj]; exact ⟨by nlinarith, by nlinarith⟩
            · rw [moneyStep_singleton_of_ne _ _ _ hip hiq]; exact ih i
        · rw [moneyStep_singleton_of_not_adj hadj]; exact ih i

/-- The time-varying three-agent equal-wealth witness satisfies all `IsMoneyExchange`
assumptions. -/
instance instIsMoneyExchangeEqualWealth :
    IsMoneyExchange equalWealthGraph equalWealthCandidates equalWealthRate
      equalWealthInitialMoney equalWealthCredibility equalWealthMeasure where
  measurable_m0 i := measurable_const.add (measurable_const.mul
    (measurable_subtype_coe.comp (measurable_pi_apply (Sum.inl (Sum.inl i)))))
  measurable_μ t := measurable_const.add (measurable_const.mul
    (measurable_subtype_coe.comp (measurable_pi_apply (Sum.inl (Sum.inr t)))))
  indep_m0_μ := by
    let hcoord : ((Fin 3 ⊕ ℕ) ⊕ ℕ) → I → ℝ := fun idx x ↦ match idx with
      | Sum.inl (Sum.inl i) => 2 * (i.1 : ℝ) + 1 * (x : ℝ)
      | Sum.inl (Sum.inr _) => 1 / 4 + (1 / 2) * (x : ℝ) | Sum.inr _ => 0
    have hh : ∀ idx, Measurable (hcoord idx) := by
      rintro ((_ | _) | _) <;> first
        | exact measurable_const.add (measurable_const.mul measurable_subtype_coe)
        | exact measurable_const
    have hpre := iIndepFun.precomp
      (f := fun idx (ω : ThreeAgentSample) ↦ hcoord idx (ω idx)) Sum.inl_injective
      (iIndepFun_infinitePi (P := fun _ : (Fin 3 ⊕ ℕ) ⊕ ℕ ↦ (volume : Measure I)) hh)
    have heq : (fun k (ω : ThreeAgentSample) ↦ hcoord (Sum.inl k) (ω (Sum.inl k))) =
        Sum.elim equalWealthInitialMoney equalWealthRate := by ext (i | t) ω <;> rfl
    simpa only [equalWealthMeasure, heq] using hpre
  nullSingleton_m0 i := nullSingleton_equalWealth_affine (Sum.inl (Sum.inl i)) one_ne_zero
  nullSingleton_μ t :=
    nullSingleton_equalWealth_affine (Sum.inl (Sum.inr t)) (by norm_num : (1 / 2 : ℝ) ≠ 0)
  d_pos _ := by norm_num [equalWealthCredibility]
  credibility_le t i ω := by
    linarith [(equalWealthTrajectory_mem_Icc t ω i).1, equalWealthCredibility_def i]
  measurable_U t := measurable_equalWealthEdgeChoice.comp (measurable_pi_apply (Sum.inr t))
  iIndepFun_U := iIndepFun.precomp
    (f := fun _ (ω : ThreeAgentSample) ↦ equalWealthEdgeChoice (ω _)) Sum.inr_injective
    (iIndepFun_infinitePi (P := fun _ : (Fin 3 ⊕ ℕ) ⊕ ℕ ↦ (volume : Measure I))
      fun _ ↦ measurable_equalWealthEdgeChoice)
  identDistrib_U t := by
    have hmt : Measurable (fun ω : ThreeAgentSample ↦ ω (Sum.inr t)) :=
      measurable_pi_apply (Sum.inr t)
    have hm0 : Measurable (fun ω : ThreeAgentSample ↦ ω (Sum.inr 0)) :=
      measurable_pi_apply (Sum.inr 0)
    refine ⟨(measurable_equalWealthEdgeChoice.comp hmt).aemeasurable,
      (measurable_equalWealthEdgeChoice.comp hm0).aemeasurable, ?_⟩
    change Measure.map (equalWealthEdgeChoice ∘ fun ω : ThreeAgentSample ↦ ω (Sum.inr t))
        equalWealthMeasure =
      Measure.map (equalWealthEdgeChoice ∘ fun ω : ThreeAgentSample ↦ ω (Sum.inr 0))
        equalWealthMeasure
    rw [← Measure.map_map measurable_equalWealthEdgeChoice hmt,
      ← Measure.map_map measurable_equalWealthEdgeChoice hm0, equalWealthMeasure,
      Measure.infinitePi_map_eval (fun _ : (Fin 3 ⊕ ℕ) ⊕ ℕ ↦ (volume : Measure I)) (Sum.inr t),
      Measure.infinitePi_map_eval (fun _ : (Fin 3 ⊕ ℕ) ⊕ ℕ ↦ (volume : Measure I)) (Sum.inr 0)]
  card_U_le_one := equalWealthCandidates_card_le_one
  not_isDiag_of_mem_U t ω _ he := equalWealthCandidates_not_isDiag t ω he
  U_eq_empty_iff_μ_eq_zero t ω := by
    have hU : equalWealthCandidates t ω ≠ ∅ := by rw [equalWealthCandidates_def]; split_ifs <;> simp
    have hμ := (mem_Ioo_zero_one_of_abs_sub_half_le (by norm_num : (1 / 4 : ℝ) < 1 / 2)
      (equalWealthRate_abs_sub_half_le t ω)).1.ne'
    exact ⟨fun h ↦ False.elim (hU h), fun h ↦ False.elim (hμ h)⟩

private lemma mem_candidateSupport_of_preimage {S : Set I} (hS : MeasurableSet S)
    (hvol : (volume : Measure I) S ≠ 0) {a : Finset (Sym2 (Fin 3))}
    (ha : ∀ x ∈ S, equalWealthEdgeChoice x = a) :
    a ∈ candidateSupport equalWealthCandidates equalWealthMeasure := by
  rw [mem_candidateSupport_iff]
  have hsub : (fun ω : ThreeAgentSample ↦ ω (Sum.inr 0)) ⁻¹' S ⊆
      {ω | equalWealthCandidates 0 ω = a} := fun ω hω ↦ ha (ω (Sum.inr 0)) hω
  intro h0; have hpre := measure_mono_null hsub h0
  rw [← Measure.map_apply (measurable_pi_apply (Sum.inr 0)) hS, equalWealthMeasure,
    Measure.infinitePi_map_eval (fun _ : (Fin 3 ⊕ ℕ) ⊕ ℕ ↦ (volume : Measure I))
      (Sum.inr 0)] at hpre
  exact hvol hpre

private lemma edgeSet_top_subset_equalWealthCandidates :
    (⊤ : SimpleGraph (Fin 3)).edgeSet ⊆
      ⋃ a ∈ candidateSupport equalWealthCandidates equalWealthMeasure,
        (a : Set (Sym2 (Fin 3))) := by
  let aThird : I := ⟨1 / 3, by constructor <;> norm_num⟩
  let twoThirds : I := ⟨2 / 3, by constructor <;> norm_num⟩
  have h01 := mem_candidateSupport_of_preimage (S := Set.Iio aThird) measurableSet_Iio
    (by rw [unitInterval.volume_Iio]; norm_num [aThird]) (a := {s(0, 1)}) fun x hx ↦ by
      have hlt : (x : ℝ) < 1 / 3 := hx; simp only [equalWealthEdgeChoice, hlt, ↓reduceIte]
  have h12 := mem_candidateSupport_of_preimage (S := Set.Ico aThird twoThirds) measurableSet_Ico
    (by rw [unitInterval.volume_Ico]; norm_num [aThird, twoThirds]) (a := {s(1, 2)})
    fun x ⟨hge, hlt⟩ ↦ by
      have h1 : ¬ ((x : ℝ) < 1 / 3) := not_lt.mpr hge; have h2 : (x : ℝ) < 2 / 3 := hlt
      simp only [equalWealthEdgeChoice, h1, h2, ↓reduceIte]
  have h02 := mem_candidateSupport_of_preimage (S := Set.Ici twoThirds) measurableSet_Ici
    (by rw [unitInterval.volume_Ici]; norm_num [twoThirds]) (a := {s(0, 2)}) fun x hx ↦ by
      have hge2 : (2 / 3 : ℝ) ≤ (x : ℝ) := hx
      have h1 : ¬ ((x : ℝ) < 1 / 3) := by linarith
      simp only [equalWealthEdgeChoice, h1, not_lt.mpr hge2, ↓reduceIte]
  intro e he; induction e using Sym2.ind with
  | _ i j =>
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he
    rcases (by fin_cases i <;> fin_cases j <;> first | exact False.elim (he rfl) | decide :
      s(i, j) = s(0, 1) ∨ s(i, j) = s(1, 2) ∨ s(i, j) = s(0, 2)) with h | h | h
    · rw [h]; exact Set.mem_iUnion₂.mpr ⟨{s(0, 1)}, h01, by simp⟩
    · rw [h]; exact Set.mem_iUnion₂.mpr ⟨{s(1, 2)}, h12, by simp⟩
    · rw [h]; exact Set.mem_iUnion₂.mpr ⟨{s(0, 2)}, h02, by simp⟩

/-- Joint intended-domain non-vacuity witness on three agents: `equalWealthGraph` is genuinely
time-varying (connected infinitely often, disconnected infinitely often, and never complete), all
standing `IsMoneyExchange` and equal-wealth hypotheses hold simultaneously, and almost surely every
agent's wealth converges to `(∑ j, equalWealthInitialMoney j ω) / 3`. -/
theorem equalWealth_threeAgent_nonvacuous :
    (∀ᵐ ω ∂equalWealthMeasure, BddAbove (Set.range fun t : ℕ ↦ |equalWealthRate t ω - 1 / 2|) ∧
        (⨆ t : ℕ, |equalWealthRate t ω - 1 / 2|) < 1 / 2) ∧
      (∃ᶠ t in Filter.atTop, (equalWealthGraph t).Connected) ∧
      (∃ᶠ t in Filter.atTop, ¬ (equalWealthGraph t).Connected) ∧
      (∀ t : ℕ, equalWealthGraph t ≠ ⊤) ∧
      ((⊤ : SimpleGraph (Fin 3)).edgeSet ⊆
        ⋃ a ∈ candidateSupport equalWealthCandidates equalWealthMeasure,
          (a : Set (Sym2 (Fin 3)))) ∧
      (∀ᵐ ω ∂equalWealthMeasure, ∀ i : Fin 3, Filter.Tendsto
        (fun t ↦ moneyTrajectory equalWealthGraph equalWealthCandidates equalWealthRate
          equalWealthInitialMoney t i ω)
        Filter.atTop (nhds ((∑ j : Fin 3, equalWealthInitialMoney j ω) / 3))) := by
  have hμ : ∀ᵐ ω ∂equalWealthMeasure,
      BddAbove (Set.range fun t : ℕ ↦ |equalWealthRate t ω - 1 / 2|) ∧
        (⨆ t : ℕ, |equalWealthRate t ω - 1 / 2|) < 1 / 2 :=
    Filter.Eventually.of_forall fun ω ↦ bddAbove_and_ciSup_abs_sub_half_lt_half_iff.mpr
      ⟨1 / 4, by norm_num, fun t ↦ equalWealthRate_abs_sub_half_le t ω⟩
  have hconn : ∃ᶠ t in Filter.atTop, (equalWealthGraph t).Connected :=
    Filter.frequently_atTop.mpr fun N ↦
      ⟨2 * N, by omega, by simpa using equalWealthPathGraph_connected⟩
  have hnot_conn : ∃ᶠ t in Filter.atTop, ¬ (equalWealthGraph t).Connected := by
    refine Filter.frequently_atTop.mpr fun N ↦ ⟨2 * N + 1, by omega, ?_⟩
    rw [equalWealthGraph_mul_two_add_one]; intro hbot
    have h01 : (⊥ : SimpleGraph (Fin 3)).Reachable 0 1 := hbot 0 1
    rw [SimpleGraph.reachable_bot] at h01; exact absurd h01 (by decide)
  have hne_top : ∀ t : ℕ, equalWealthGraph t ≠ ⊤ := fun t ↦ by
    rw [equalWealthGraph_def]; split_ifs
    · exact equalWealthPathGraph_ne_top
    · intro hbot; have hadj : (⊥ : SimpleGraph (Fin 3)).Adj 0 1 := by rw [hbot]; simp
      simp at hadj
  have hconv := ae_tendsto_average_wealth
    (G := equalWealthGraph) (U := equalWealthCandidates) (μ := equalWealthRate)
    (m₀ := equalWealthInitialMoney) (d := equalWealthCredibility) (P := equalWealthMeasure)
    hμ hconn edgeSet_top_subset_equalWealthCandidates
  exact ⟨hμ, hconn, hnot_conn, hne_top, edgeSet_top_subset_equalWealthCandidates,
    by simpa using hconv⟩

end EqualWealthWitness

end Papers.arxiv_2307_02512
