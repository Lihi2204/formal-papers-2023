module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Weighted Domination
   and Colouring in Random Graphs", arXiv:2301.05385, https://arxiv.org/abs/2301.05385. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05385.WeightedColoringRandom

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Pareto Edge-Weight and Inhomogeneous Random Graph Witnesses

This module constructs concrete, non-degenerate edge-weight probability measures and inhomogeneous
edge-probability laws witnessing that the hypotheses of Theorem 2 (`\label{thm_col}`) and
Theorem 3(a)–(b) (`\label{thm_grl}`) of Ghurumuruhan Ganesan, *Weighted Domination and Colouring
in Random Graphs* (`arXiv:2301.05385v1`), are jointly satisfiable:

1. **Pareto(r) edge-weight probability measure on `[1, ∞)`**:
   - `paretoWeightDensity` and `paretoWeightMeasure` defining the density
     $r x^{-r-1} \mathbf{1}_{(1, \infty)}(x)$ for $r > 0$.
   - `paretoWeightMeasure_isProbabilityMeasure`: total mass equals $1$ for every $r > 0$.
   - `ae_one_le_paretoWeightMeasure`: weights satisfy $x \ge 1$ almost surely.
   - `memLp_id_paretoWeightMeasure` and `memLp_id_two_mul_paretoWeightMeasure`: finiteness of
     $p$-th moments for $0 \le p < r$ and $2s$-th moments for $2s < r$.
2. **Inhomogeneous parity edge-probability law**:
   - `inhomogeneousParityEdgeProb`: assigns $p(u, v) = (2\sqrt{n})^{-1}$ when $u \equiv v \pmod{2}$
     and $(\sqrt{n})^{-1}$ otherwise (for $n \ge 3$).
   - `inhomogeneousParityEdgeProb_ne_const`: proves genuine inhomogeneity ($p(0, 2) \ne p(0, 1)$).
   - `inhomogeneousParityEdgeProb_bounds`, `subsetAvgEdgeProb_inhomogeneousParityEdgeProb`,
     `vertexAvgEdgeProb_inhomogeneousParityEdgeProb`, and
     `graphAvgEdgeProb_inhomogeneousParityEdgeProb`: two-sided $\Theta(n^{-1/2})$ bounds on edge,
     subset-averaged, vertex-averaged, and global averaged edge probabilities.
3. **Joint non-vacuity theorems**:
   - `nonvacuity_theorem2`, `nonvacuity_theorem3a`, and `nonvacuity_theorem3b`: instantiate
     `inhomogeneous_chromaticNumber_bounds`, `randomWeightedColoringNumber_local_bound_pi`, and
     `randomWeightedColoringNumber_global_bound_pi` on these witnesses.

## Main declarations

- `paretoWeightDensity`, `paretoWeightMeasure`
- `paretoWeightMeasure_isProbabilityMeasure`, `ae_one_le_paretoWeightMeasure`,
  `memLp_id_paretoWeightMeasure`, `memLp_id_two_mul_paretoWeightMeasure`
- `inhomogeneousParityEdgeProb`, `inhomogeneousParityEdgeProb_ne_const`,
  `inhomogeneousParityEdgeProb_bounds`, `subsetAvgEdgeProb_inhomogeneousParityEdgeProb`,
  `vertexAvgEdgeProb_inhomogeneousParityEdgeProb`, `graphAvgEdgeProb_inhomogeneousParityEdgeProb`
- `nonvacuity_theorem2`, `nonvacuity_theorem3a`, `nonvacuity_theorem3b`

## Source correspondence

Witnesses joint satisfiability of the hypotheses of Section 3 (`\label{sec_col}`, Theorem 2
`\label{thm_col}` and Theorem 3 `\label{thm_grl}`) of `main.tex`.
-/

public section

namespace Papers.arxiv_2301_05385

open MeasureTheory _root_.ProbabilityTheory
open scoped ENNReal Finset _root_.ProbabilityTheory unitInterval

/-! ### 1. Pareto(r) Edge-Weight Probability Measure -/

section ParetoWeights

/-- Pareto(r) edge-weight probability density `f(x) = r * x ^ (-r - 1)` supported on `(1, ∞)`. -/
noncomputable def paretoWeightDensity (r x : ℝ) : ℝ :=
  Set.Ioi (1 : ℝ) |>.indicator (fun t ↦ r * t ^ (-r - 1)) x

/-- Pareto(r) edge-weight probability measure on `ℝ`, supported on `[1, ∞)`. -/
noncomputable def paretoWeightMeasure (r : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (paretoWeightDensity r x))

private lemma measurable_paretoWeightDensity (r : ℝ) :
    Measurable (paretoWeightDensity r) :=
  (measurable_const.mul (measurable_id.pow_const (-r - 1))).indicator measurableSet_Ioi

private lemma measurable_ofReal_paretoWeightDensity (r : ℝ) :
    Measurable (fun x ↦ ENNReal.ofReal (paretoWeightDensity r x)) :=
  ENNReal.measurable_ofReal.comp (measurable_paretoWeightDensity r)

/-- For every `r > 0`, `paretoWeightMeasure r` is a probability measure on `ℝ`. -/
theorem paretoWeightMeasure_isProbabilityMeasure {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (paretoWeightMeasure r) := by
  refine ⟨?_⟩
  rw [paretoWeightMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h_ind : (fun x ↦ ENNReal.ofReal (paretoWeightDensity r x)) =
      (Set.Ioi (1 : ℝ)).indicator (fun t ↦ ENNReal.ofReal (r * t ^ (-r - 1))) := by
    ext x
    by_cases hx : x ∈ Set.Ioi (1 : ℝ) <;> simp [paretoWeightDensity, hx]
  rw [h_ind, lintegral_indicator measurableSet_Ioi]
  have hint : IntegrableOn (fun t : ℝ ↦ r * t ^ (-r - 1)) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -r - 1 < -1) zero_lt_one).const_mul r
  have hnn : ∀ᵐ t ∂volume.restrict (Set.Ioi (1 : ℝ)), 0 ≤ r * t ^ (-r - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg hr.le (Real.rpow_nonneg (zero_le_one.trans ht.le) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    MeasureTheory.integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith : -r - 1 < -1) zero_lt_one]
  have hval : r * (-(1 : ℝ) ^ (-r - 1 + 1) / (-r - 1 + 1)) = 1 := by
    rw [Real.one_rpow]
    have hsub : -r - 1 + 1 = -r := by ring
    rw [hsub, neg_div_neg_eq, mul_one_div_cancel hr.ne']
  rw [hval, ENNReal.ofReal_one]

/-- Almost every weight drawn from `paretoWeightMeasure r` (`r > 0`) satisfies `1 ≤ x`. -/
theorem ae_one_le_paretoWeightMeasure {r : ℝ} (hr : 0 < r) :
    ∀ᵐ x ∂paretoWeightMeasure r, 1 ≤ x := by
  have _ := hr
  rw [paretoWeightMeasure, ae_withDensity_iff (measurable_ofReal_paretoWeightDensity r)]
  refine Filter.Eventually.of_forall fun x hx ↦ ?_
  by_contra hlt
  push Not at hlt
  have hzero : paretoWeightDensity r x = 0 :=
    Set.indicator_of_notMem (not_lt.mpr hlt.le) _
  simp [hzero] at hx

/-- For `0 ≤ p < r`, the identity function belongs to `L^p(paretoWeightMeasure r)`. -/
theorem memLp_id_paretoWeightMeasure {r p : ℝ} (hp0 : 0 ≤ p) (hpr : p < r) :
    MemLp (id : ℝ → ℝ) (ENNReal.ofReal p) (paretoWeightMeasure r) := by
  rcases hp0.eq_or_lt with rfl | hp
  · rw [ENNReal.ofReal_zero]
    exact memLp_zero_iff_aestronglyMeasurable.mpr measurable_id.aestronglyMeasurable
  · have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
    have hp_netop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp_ne0 hp_netop,
      ENNReal.toReal_ofReal hp0, paretoWeightMeasure,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_ofReal_paretoWeightDensity r)
        (measurable_id.eNorm.pow_const p)]
    swap
    · exact measurable_id.aestronglyMeasurable
    have hr : 0 < r := lt_of_le_of_lt hp0 hpr
    have h_ind :
        (fun x : ℝ ↦ ENNReal.ofReal (paretoWeightDensity r x) * ‖(id : ℝ → ℝ) x‖ₑ ^ p) =
          (Set.Ioi (1 : ℝ)).indicator (fun t ↦ ENNReal.ofReal (r * t ^ (p - r - 1))) := by
      ext x
      by_cases hx : x ∈ Set.Ioi (1 : ℝ)
      · have hx_pos : 0 < x := zero_lt_one.trans hx
        simp only [id_eq, paretoWeightDensity, Set.indicator_of_mem hx,
          Real.eNorm_eq_ofReal hx_pos.le]
        rw [ENNReal.ofReal_rpow_of_pos hx_pos,
          ← ENNReal.ofReal_mul (mul_nonneg hr.le (Real.rpow_nonneg hx_pos.le _))]
        congr 1
        calc r * x ^ (-r - 1) * x ^ p
            = r * (x ^ (-r - 1) * x ^ p) := by ring
          _ = r * x ^ (-r - 1 + p) := by rw [← Real.rpow_add hx_pos]
          _ = r * x ^ (p - r - 1) := by ring_nf
      · simp [paretoWeightDensity, hx]
    simp only [Pi.mul_apply, h_ind]
    rw [lintegral_indicator measurableSet_Ioi]
    have hint : IntegrableOn (fun t : ℝ ↦ r * t ^ (p - r - 1)) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : p - r - 1 < -1) zero_lt_one).const_mul r
    have hnn : ∀ᵐ t ∂volume.restrict (Set.Ioi (1 : ℝ)), 0 ≤ r * t ^ (p - r - 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg hr.le (Real.rpow_nonneg (zero_le_one.trans ht.le) _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    exact ENNReal.ofReal_lt_top

/-- For `2 * s < r`, the identity function belongs to `L^{2s}(paretoWeightMeasure r)`. -/
theorem memLp_id_two_mul_paretoWeightMeasure {r : ℝ} {s : ℕ} (hs : 2 * (s : ℝ) < r) :
    MemLp (id : ℝ → ℝ) (2 * s : ℝ≥0∞) (paretoWeightMeasure r) := by
  have hcast : (2 * s : ℝ≥0∞) = ENNReal.ofReal (2 * (s : ℝ)) := by
    have h1 : (2 * (s : ℝ)) = ((2 * s : ℕ) : ℝ) := by push_cast; ring
    rw [h1, ENNReal.ofReal_natCast, Nat.cast_mul, Nat.cast_ofNat]
  rw [hcast]
  exact memLp_id_paretoWeightMeasure (by positivity) hs

end ParetoWeights

/-! ### 2. Inhomogeneous Parity Edge-Probability Law -/

section ParityEdgeProb

private noncomputable def parityEdgeProbAux (n : ℕ) (u v : Fin n) : unitInterval :=
  if hn : 3 ≤ n then
    if u.val % 2 = v.val % 2 then
      ⟨1 / (2 * Real.sqrt n), by positivity, by
        have h1 : (1 : ℝ) ≤ Real.sqrt n := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ n by omega))
        have hpos : 0 < 2 * Real.sqrt n := by positivity
        exact (div_le_one hpos).mpr (by linarith)⟩
    else
      ⟨1 / Real.sqrt n, by positivity, by
        have h1 : (1 : ℝ) ≤ Real.sqrt n := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ n by omega))
        have hpos : 0 < Real.sqrt n := by positivity
        exact (div_le_one hpos).mpr h1⟩
  else
    ⟨0, le_rfl, zero_le_one⟩

private lemma parityEdgeProbAux_symm (n : ℕ) (u v : Fin n) :
    parityEdgeProbAux n u v = parityEdgeProbAux n v u := by
  by_cases hn : 3 ≤ n
  · by_cases h : u.val % 2 = v.val % 2 <;>
      simp [parityEdgeProbAux, hn, h, eq_comm]
  · simp [parityEdgeProbAux, hn]

/-- Inhomogeneous edge-probability law on `Fin n` (`n ≥ 3`): assigns `(2 √n)⁻¹` to pairs of
vertices of the same parity and `(√n)⁻¹` to pairs of opposite parity. -/
noncomputable def inhomogeneousParityEdgeProb (n : ℕ) (e : Sym2 (Fin n)) : unitInterval :=
  Sym2.lift ⟨parityEdgeProbAux n, parityEdgeProbAux_symm n⟩ e

private lemma inhomogeneousParityEdgeProb_mk {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    (inhomogeneousParityEdgeProb n s(u, v) : ℝ) =
      if u.val % 2 = v.val % 2 then 1 / (2 * Real.sqrt n) else 1 / Real.sqrt n := by
  simp only [inhomogeneousParityEdgeProb, Sym2.lift_mk, parityEdgeProbAux, hn, ↓reduceDIte]
  split_ifs <;> rfl

/-- `inhomogeneousParityEdgeProb n` is genuinely inhomogeneous for every `n ≥ 3`: the pairs
`{0, 2}` and `{0, 1}` receive distinct edge probabilities. -/
theorem inhomogeneousParityEdgeProb_ne_const {n : ℕ} (hn : 3 ≤ n) :
    inhomogeneousParityEdgeProb n s(⟨0, by omega⟩, ⟨2, by omega⟩) ≠
      inhomogeneousParityEdgeProb n s(⟨0, by omega⟩, ⟨1, by omega⟩) := by
  intro h
  have hval := congrArg Subtype.val h
  rw [inhomogeneousParityEdgeProb_mk hn, inhomogeneousParityEdgeProb_mk hn] at hval
  simp only [Nat.zero_mod, Nat.mod_self, ↓reduceIte, Nat.one_mod, zero_ne_one] at hval
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
  have hlt : 1 / (2 * Real.sqrt n) < 1 / Real.sqrt n := by
    rw [div_lt_div_iff₀ (by positivity) hsqrt]
    nlinarith
  linarith

private lemma rpow_neg_half_eq_inv_sqrt {n : ℕ} (hn : 3 ≤ n) :
    (n : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, one_div]

/-- Every non-diagonal pair under `inhomogeneousParityEdgeProb n` (`n ≥ 3`) has edge probability
bounded between `(1 / 2) * n ^ (-1 / 2)` and `1 * n ^ (-1 / 2)`. -/
theorem inhomogeneousParityEdgeProb_bounds {n : ℕ} (hn : 3 ≤ n) {e : Sym2 (Fin n)}
    (_he : e ∈ SimpleGraph.nonDiagSym2Finset (Fin n)) :
    (1 / 2) * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (inhomogeneousParityEdgeProb n e : ℝ) ∧
      (inhomogeneousParityEdgeProb n e : ℝ) ≤ 1 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  induction e using Sym2.ind with | _ u v =>
  rw [inhomogeneousParityEdgeProb_mk hn, rpow_neg_half_eq_inv_sqrt hn]
  have hnn : 0 ≤ 1 / Real.sqrt n := by positivity
  split_ifs
  · constructor
    · linarith [show (1 / 2 : ℝ) * (1 / Real.sqrt n) = 1 / (2 * Real.sqrt n) by ring]
    · linarith [show (1 / 2 : ℝ) * (1 / Real.sqrt n) = 1 / (2 * Real.sqrt n) by ring]
  · constructor
    · linarith
    · linarith

private lemma avg_inhomogeneousParityEdgeProb_bounds {n : ℕ} (hn : 3 ≤ n)
    {S : Finset (Sym2 (Fin n))} (hS : S ⊆ SimpleGraph.nonDiagSym2Finset (Fin n))
    (hScard : 0 < S.card) :
    (1 / 2) / (n : ℝ) ^ (1 / 2 : ℝ) ≤ (∑ e ∈ S, (inhomogeneousParityEdgeProb n e : ℝ)) / S.card ∧
      (∑ e ∈ S, (inhomogeneousParityEdgeProb n e : ℝ)) / S.card ≤
        1 / (n : ℝ) ^ (1 / 2 : ℝ) := by
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hScard
  have hlo_eq : (1 / 2) / (n : ℝ) ^ (1 / 2 : ℝ) = (1 / 2) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n)]
  have hhi_eq : 1 / (n : ℝ) ^ (1 / 2 : ℝ) = 1 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [one_mul, one_div, ← Real.rpow_neg (Nat.cast_nonneg n)]
  rw [hlo_eq, hhi_eq, le_div_iff₀ hcard_pos, div_le_iff₀ hcard_pos]
  have hsum_lo : (S.card : ℝ) * ((1 / 2) * (n : ℝ) ^ (-(1 / 2 : ℝ))) ≤
      ∑ e ∈ S, (inhomogeneousParityEdgeProb n e : ℝ) := by
    calc (S.card : ℝ) * ((1 / 2) * (n : ℝ) ^ (-(1 / 2 : ℝ)))
        = ∑ _e ∈ S, ((1 / 2) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ e ∈ S, (inhomogeneousParityEdgeProb n e : ℝ) :=
            Finset.sum_le_sum fun e he ↦ (inhomogeneousParityEdgeProb_bounds hn (hS he)).1
  have hsum_hi : ∑ e ∈ S, (inhomogeneousParityEdgeProb n e : ℝ) ≤
      (S.card : ℝ) * (1 * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
    calc ∑ e ∈ S, (inhomogeneousParityEdgeProb n e : ℝ)
        ≤ ∑ _e ∈ S, (1 * (n : ℝ) ^ (-(1 / 2 : ℝ))) :=
            Finset.sum_le_sum fun e he ↦ (inhomogeneousParityEdgeProb_bounds hn (hS he)).2
      _ = (S.card : ℝ) * (1 * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  exact ⟨by linarith, by linarith⟩

/-- For `n ≥ 3` and any vertex subset `U` of size at least `2`, `subsetAvgEdgeProb` under
`inhomogeneousParityEdgeProb n` lies in `[(1/2) n^{-1/2}, n^{-1/2}]`. -/
theorem subsetAvgEdgeProb_inhomogeneousParityEdgeProb {n : ℕ} (hn : 3 ≤ n)
    {U : Finset (Fin n)} (hU : 2 ≤ U.card) :
    (1 / 2) / (n : ℝ) ^ (1 / 2 : ℝ) ≤ subsetAvgEdgeProb (inhomogeneousParityEdgeProb n) U ∧
      subsetAvgEdgeProb (inhomogeneousParityEdgeProb n) U ≤ 1 / (n : ℝ) ^ (1 / 2 : ℝ) := by
  rw [subsetAvgEdgeProb_def, ← SimpleGraph.card_inducedPairs U]
  exact avg_inhomogeneousParityEdgeProb_bounds hn
    (SimpleGraph.inducedPairs_subset_nonDiagSym2Finset U)
    (by rw [SimpleGraph.card_inducedPairs]; exact Nat.choose_pos hU)

/-- For `n ≥ 3` and every vertex `u : Fin n`, `vertexAvgEdgeProb` under
`inhomogeneousParityEdgeProb n` lies in `[(1/2) n^{-1/2}, n^{-1/2}]`. -/
theorem vertexAvgEdgeProb_inhomogeneousParityEdgeProb {n : ℕ} (hn : 3 ≤ n) (u : Fin n) :
    (1 / 2) / (n : ℝ) ^ (1 / 2 : ℝ) ≤ vertexAvgEdgeProb (inhomogeneousParityEdgeProb n) u ∧
      vertexAvgEdgeProb (inhomogeneousParityEdgeProb n) u ≤ 1 / (n : ℝ) ^ (1 / 2 : ℝ) := by
  have hcard : (SimpleGraph.incidentPairs u).card = Fintype.card (Fin n) - 1 :=
    SimpleGraph.card_incidentPairs u
  rw [vertexAvgEdgeProb_def, ← hcard]
  exact avg_inhomogeneousParityEdgeProb_bounds hn
    (SimpleGraph.incidentPairs_subset_nonDiagSym2Finset u)
    (by rw [hcard, Fintype.card_fin]; omega)

/-- For `n ≥ 3`, `graphAvgEdgeProb` under `inhomogeneousParityEdgeProb n` lies in
`[(1/2) n^{-1/2}, n^{-1/2}]`. -/
theorem graphAvgEdgeProb_inhomogeneousParityEdgeProb {n : ℕ} (hn : 3 ≤ n) :
    (1 / 2) / (n : ℝ) ^ (1 / 2 : ℝ) ≤ graphAvgEdgeProb (inhomogeneousParityEdgeProb n) ∧
      graphAvgEdgeProb (inhomogeneousParityEdgeProb n) ≤ 1 / (n : ℝ) ^ (1 / 2 : ℝ) := by
  have hcard : (SimpleGraph.nonDiagSym2Finset (Fin n)).card = (Fintype.card (Fin n)).choose 2 :=
    SimpleGraph.card_nonDiagSym2Finset (Fin n)
  rw [graphAvgEdgeProb_def, ← hcard]
  exact avg_inhomogeneousParityEdgeProb_bounds hn (Finset.Subset.refl _)
    (by rw [hcard, Fintype.card_fin]; exact Nat.choose_pos (by omega))

end ParityEdgeProb

/-! ### 3. Joint Non-Vacuity Witnesses for Theorems 2, 3(a), and 3(b) -/

section NonVacuity

/-- Joint non-vacuity of Theorem 2 (`\label{thm_col}`): instantiating
`inhomogeneous_chromaticNumber_bounds` with `α = 1/2`, `β_up = 1/2`, `β_low = 1/2`, `C₁ = 1/2`,
`C₂ = 1` on `p = inhomogeneousParityEdgeProb n` yields positive constants `D₂, D₃, D₄` and an
explicit threshold `N₀ ≥ 3` above which both chromatic-number concentration bounds hold. -/
theorem nonvacuity_theorem2 :
    ∃ D₂ > (0 : ℝ), ∃ D₃ > (0 : ℝ), ∃ D₄ > (0 : ℝ), ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n →
        (1 - Real.exp (-D₂ * (n : ℝ) ^ (2 * (1 / 2 : ℝ) - (1 / 2 : ℝ)) * (Real.log n) ^ 6) ≤
          (SimpleGraph.inhomogeneousRandomMeasure (Fin n) (inhomogeneousParityEdgeProb n)).real
            {G : SimpleGraph (Fin n) |
              (n : ℝ) ^ (1 - (1 / 2 : ℝ)) / (Real.log n) ^ 3 ≤ (G.chromaticNumber.toNat : ℝ)}) ∧
        (1 - Real.exp (-D₄ * (n : ℝ) ^ (2 * (1 / 2 : ℝ) - (1 / 2 : ℝ)) * (Real.log n) ^ 5) ≤
          (SimpleGraph.inhomogeneousRandomMeasure (Fin n) (inhomogeneousParityEdgeProb n)).real
            {G : SimpleGraph (Fin n) |
              (G.chromaticNumber.toNat : ℝ) ≤
                D₃ * (n : ℝ) ^ max (1 / 2 : ℝ) (1 - (1 / 2 : ℝ)) * (Real.log n) ^ 4}) := by
  obtain ⟨D₂, hD₂, D₃, hD₃, D₄, hD₄, hev⟩ :=
    inhomogeneous_chromaticNumber_bounds (α := 1 / 2) (β_up := 1 / 2) (β_low := 1 / 2)
      (C₁ := 1 / 2) (C₂ := 1) (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num)
  have hcard_ev : ∀ᶠ n : ℕ in Filter.atTop,
      2 ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (Real.log n) ^ 3 := by
    refine (eventually_const_mul_log_pow_le_rpow_mul_log_pow (δ := 2) (a := 1 / 2)
      (by norm_num) (by norm_num) 0 3).mono fun n hn ↦ ?_
    simpa [Real.rpow_zero] using hn
  obtain ⟨N₀, hN₀⟩ :=
    Filter.eventually_atTop.mp (hev.and (hcard_ev.and (Filter.eventually_ge_atTop 3)))
  refine ⟨D₂, hD₂, D₃, hD₃, D₄, hD₄, N₀, (hN₀ N₀ le_rfl).2.2, fun n hn ↦ ?_⟩
  obtain ⟨hmain, hcard2, hn3⟩ := hN₀ n hn
  refine hmain (inhomogeneousParityEdgeProb n) fun U hU ↦ ?_
  have hU_card : 2 ≤ U.card := by
    have hle : (2 : ℝ) ≤ (U.card : ℝ) := hcard2.trans hU
    exact_mod_cast hle
  exact subsetAvgEdgeProb_inhomogeneousParityEdgeProb hn3 hU_card

/-- Joint non-vacuity of Theorem 3(a) (`\label{thm_grl}`(a)): instantiating
`randomWeightedColoringNumber_local_bound_pi` with `ν = paretoWeightMeasure 7`, `s = 3`, `β = 1/2`,
`C₁ = 1/2`, `C₂ = 1` on `p = inhomogeneousParityEdgeProb n` yields `C > 0` and `N₀ ≥ 3` above
which the stretched-exponential probability bound holds. -/
theorem nonvacuity_theorem3a :
    ∃ C > (0 : ℝ), ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n →
        1 - Real.exp (-C⁻¹ * (n : ℝ) ^ (1 - (1 / 2 : ℝ))) ≤
          (SimpleGraph.inhomogeneousRandomMeasure (Fin n) (inhomogeneousParityEdgeProb n)).real
            (weightedColoringGoodEvent
              (Measure.pi (fun _ : Sym2 (Fin n) ↦ paretoWeightMeasure 7))
              (fun e ωw ↦ ωw e)
              C (1 - (1 / 2 : ℝ)) ((3 : ℕ) * (1 - (1 / 2 : ℝ)) - 1)) := by
  have : IsProbabilityMeasure (paretoWeightMeasure 7) :=
    paretoWeightMeasure_isProbabilityMeasure (by norm_num)
  obtain ⟨C, hC, hev⟩ :=
    randomWeightedColoringNumber_local_bound_pi (ν := paretoWeightMeasure 7) (s := 3)
      (by omega) (memLp_id_two_mul_paretoWeightMeasure (by norm_num))
      (ae_one_le_paretoWeightMeasure (by norm_num))
      (C₁ := 1 / 2) (C₂ := 1) (β := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hev.and (Filter.eventually_ge_atTop 3))
  refine ⟨C, hC, N₀, (hN₀ N₀ le_rfl).2, fun n hn ↦ ?_⟩
  obtain ⟨hmain, hn3⟩ := hN₀ n hn
  exact hmain (inhomogeneousParityEdgeProb n) (vertexAvgEdgeProb_inhomogeneousParityEdgeProb hn3)

/-- Joint non-vacuity of Theorem 3(b) (`\label{thm_grl}`(b)): instantiating
`randomWeightedColoringNumber_global_bound_pi` with `ν = paretoWeightMeasure 11`, `s = 5`,
`β = 1/2`, `γ = 1/40`, `C₁ = 1/2`, `C₂ = 1` on `p = inhomogeneousParityEdgeProb n` yields `D > 0`
and `N₀ ≥ 3` above which the stretched-exponential probability bound holds. -/
theorem nonvacuity_theorem3b :
    ∃ D > (0 : ℝ), ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n →
        1 - Real.exp (-D⁻¹ * (n : ℝ) ^ (2 - (1 / 2 : ℝ))) ≤
          (SimpleGraph.inhomogeneousRandomMeasure (Fin n) (inhomogeneousParityEdgeProb n)).real
            (weightedColoringGoodEvent
              (Measure.pi (fun _ : Sym2 (Fin n) ↦ paretoWeightMeasure 11))
              (fun e ωw ↦ ωw e)
              D (1 - (1 / 40 : ℝ)) (1 / 2 : ℝ)) := by
  have : IsProbabilityMeasure (paretoWeightMeasure 11) :=
    paretoWeightMeasure_isProbabilityMeasure (by norm_num)
  obtain ⟨D, hD, hev⟩ :=
    randomWeightedColoringNumber_global_bound_pi (ν := paretoWeightMeasure 11) (s := 5)
      (by omega) (memLp_id_two_mul_paretoWeightMeasure (by norm_num))
      (ae_one_le_paretoWeightMeasure (by norm_num))
      (C₁ := 1 / 2) (C₂ := 1) (β := 1 / 2) (γ := 1 / 40)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hev.and (Filter.eventually_ge_atTop 3))
  refine ⟨D, hD, N₀, (hN₀ N₀ le_rfl).2, fun n hn ↦ ?_⟩
  obtain ⟨hmain, hn3⟩ := hN₀ n hn
  exact hmain (inhomogeneousParityEdgeProb n) (graphAvgEdgeProb_inhomogeneousParityEdgeProb hn3)

end NonVacuity

end Papers.arxiv_2301_05385
