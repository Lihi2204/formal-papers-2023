module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Yanxi Chen, Yu Huang, Yuejie Chi,
   H. Vincent Poor, Yuxin Chen, "Fast Computation of Optimal Transport via Entropy-Regularized
   Extragradient Methods", arXiv:2301.13006, https://arxiv.org/abs/2301.13006v2, DOI:
   https://doi.org/10.1137/23m1581443. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13006.Contraction
public import Papers.arxiv_2301_13006.ParamVerify

/-!
# End-to-End Convergence Guarantees for Entropy-Regularized Extragradient OT

Formalization under standard Lean axioms of the main convergence theorems, degenerate `n = 1`
optimality, scaling-threshold counterexample lift,
and concrete witnesses for Li, Chen, Huang, Chi, Poor, and Chen, *Fast Computation of Optimal
Transport via Entropy-Regularized Extragradient Methods* (`arXiv:2301.13006`,
`arXiv:2301.13006`):

1. **Degenerate `n = 1` (`Subsingleton κ`) exact optimality**: `otExtragradPlan_eq_of_subsingleton`
   shows that when the target column index is a subsingleton, `otExtragradPlan` matches every
   feasible plan in `Matrix.transportPolytope r c`, and `theory_OT_subsingleton` packages polytope
   membership and exact optimality for arbitrary `tMax : ℕ` without invoking `otParamEta`.
2. **Main convergence theorems**: for all finite types
   with `2 ≤ Fintype.card ...`, `theory_OT_rect_explicit`, `theory_OT_rect_explicit_otMinCost`,
   `theory_OT_explicit`, `theory_OT_rect`, `theory_OT`, and `theory_OT_normalized` establish
   feasibility in `Matrix.transportPolytope r c` and $\varepsilon$-optimality for `0 < ε < ‖W‖`
   under the verified universal constants `(C₁, C₂, C₃, C₄) = (60, 1 / 200, 1, 12)`.
3. **Algorithm-level counterexample and witnesses**:
   `exists_main_result_tMax_threshold_counterexample_plan` lifts the universal scaling-threshold
   counterexample (`∀ C₁ > 0, ∀ C₂ > 0, ∀ C₃ ∈ Set.Ioc 0 1, ∀ C₄ > 0`) directly to
   `otExtragradPlan`, while `exists_nontrivial_theory_OT_witness_fin_two` and
   `exists_theory_OT_witness_fin_one` exercise `theory_OT_explicit` (`n ≥ 2`) and
   `theory_OT_subsingleton` (`n = 1`).

## Main declarations

* `Papers.arxiv_2301_13006.otExtragradPlan_eq_of_subsingleton`,
  `Papers.arxiv_2301_13006.theory_OT_subsingleton`
* `Papers.arxiv_2301_13006.theory_OT_rect_explicit`,
  `Papers.arxiv_2301_13006.theory_OT_rect_explicit_otMinCost`,
  `Papers.arxiv_2301_13006.theory_OT_explicit`,
  `Papers.arxiv_2301_13006.theory_OT_rect`,
  `Papers.arxiv_2301_13006.theory_OT`,
  `Papers.arxiv_2301_13006.theory_OT_normalized`
* `Papers.arxiv_2301_13006.exists_main_result_tMax_threshold_counterexample_plan`,
  `Papers.arxiv_2301_13006.exists_nontrivial_theory_OT_witness_fin_two`,
  `Papers.arxiv_2301_13006.exists_theory_OT_witness_fin_one`

## Source correspondence

Anchored to `arXiv:2301.13006`:
* `main_result.tex` (, , lines 11–35):
  `otExtragradPlan_eq_of_subsingleton`, `theory_OT_subsingleton`, `theory_OT_rect_explicit`,
  `theory_OT_rect_explicit_otMinCost`, `theory_OT_explicit`, `theory_OT_rect`, `theory_OT`,
  `theory_OT_normalized`, `exists_main_result_tMax_threshold_counterexample_plan`,
  `exists_nontrivial_theory_OT_witness_fin_two`, `exists_theory_OT_witness_fin_one`.

## Formalization Notes

* `main_result.tex`, lines 32–35: the suggested constants
  `(C₁, C₂, C₃, C₄) = (124, 0.024, 1, 2)` fail `analysis.tex:204`
  (`exists_remark_one_first_term_gt_sq_eps`) and `analysis_part2.tex:192`
  (`exists_remark_one_tau0_ratio_lt_two_mul_B`). The verified universal constants
  `(60, 1 / 200, 1, 12)` from `explicitParams_valid_of_ge_two` repair all inequalities for `n ≥ 2`
  and `0 < ε < 1`.
* `main_result.tex`, lines 24–26: the iteration threshold writes
  `C₄ * (‖W‖ / η) * log (n * ‖W‖ / ε)`, whereas `algorithm.tex:445` rescales `W ← W / ‖W‖_∞` and
  `ε ← ε / ‖W‖_∞` before setting `η = otParamEta C₁ C₂ n (ε / ‖W‖)`. Multiplying by `‖W‖` fails
  for EVERY universal constant tuple `(C₁, C₂, C₃, C₄)` at sufficiently small `‖W‖`
  (`exists_main_result_tMax_threshold_counterexample_plan`). In addition, `otParamEta` degenerates
  to `0` at `n = 1` (`log 1 = 0`), so the `η`-threshold theorems require `2 ≤ Fintype.card` while
  `theory_OT_subsingleton` handles `n = 1` cleanly for all `tMax : ℕ`. Under `‖W‖ = 1` and
  `2 ≤ n`, `theory_OT_normalized` matches `main_result.tex:25` identically.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.Elementwise

namespace Papers.arxiv_2301_13006

/-! ### 1. Degenerate `n = 1` exact feasibility and optimality -/

section SubsingletonColumn

/-- When the target column space `κ` is a subsingleton (`n = 1`), `otExtragradPlan` equals every
feasible plan `PStar ∈ Matrix.transportPolytope r c`, since balanced nonnegative marginals
determine the unique column uniquely from the row sums `r`. -/
theorem otExtragradPlan_eq_of_subsingleton {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Subsingleton κ] (W : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j) (hmass : ∑ i, r i = ∑ j, c j)
    (C₁ C₂ C₃ ε : ℝ) (tMax : ℕ) {PStar : Matrix ι κ ℝ}
    (hPStar : PStar ∈ Matrix.transportPolytope r c) :
    otExtragradPlan W r c C₁ C₂ C₃ ε tMax = PStar := by
  have hQ_marg := otExtragradPlan_hasMarginals W hr hc hmass C₁ C₂ C₃ ε tMax
  have hP_marg := (Matrix.mem_transportPolytope.mp hPStar).2
  have hQ_row := ((Matrix.hasMarginals_def _ r c).mp hQ_marg).1
  have hP_row := ((Matrix.hasMarginals_def _ r c).mp hP_marg).1
  ext i j
  have hj_univ : (Finset.univ : Finset κ) = {j} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ j, fun j' _hj' ↦ Subsingleton.elim j' j⟩
  have hQ_ij := hQ_row i
  have hP_ij := hP_row i
  simp only [hj_univ, Finset.sum_singleton] at hQ_ij hP_ij
  exact hQ_ij.trans hP_ij.symm

/-- Exact `n = 1` (`Subsingleton κ`) OT convergence without invoking degenerate `otParamEta`: for
any balanced nonnegative marginals `r, c`, any `C₁, C₂, C₃, ε : ℝ` with `0 ≤ ε`, and every
`tMax : ℕ`, `otExtragradPlan` returns an optimal feasible transport plan. -/
theorem theory_OT_subsingleton {ι κ : Type*} [Fintype ι] [Fintype κ] [Subsingleton κ]
    (W : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j) (hmass : ∑ i, r i = ∑ j, c j)
    (C₁ C₂ C₃ ε : ℝ) (hε0 : 0 ≤ ε) (tMax : ℕ) :
    otExtragradPlan W r c C₁ C₂ C₃ ε tMax ∈ Matrix.transportPolytope r c ∧
      ∀ PStar ∈ Matrix.transportPolytope r c,
        otCost W (otExtragradPlan W r c C₁ C₂ C₃ ε tMax) ≤ otCost W PStar + ε := by
  refine ⟨otExtragradPlan_mem_transportPolytope W hr hc hmass C₁ C₂ C₃ ε tMax,
    fun PStar hPStar ↦ ?_⟩
  rw [otExtragradPlan_eq_of_subsingleton W hr hc hmass C₁ C₂ C₃ ε tMax hPStar]
  exact le_add_of_nonneg_right hε0

end SubsingletonColumn

/-! ### 2. Main end-to-end OT convergence theorems -/

section MainTheorems

/-- **Explicit rectangular OT convergence**: with
verified universal constants `(C₁, C₂, C₃, C₄) = (60, 1 / 200, 1, 12)`, for any finite index
types `ι, κ` with `2 ≤ Fintype.card κ`, real cost matrix `W : Matrix ι κ ℝ`, probability marginals
`r, c`, `0 < ε < ‖W‖`, and `tMax ≥ (12 / η) * log (|κ| * ‖W‖ / ε)`, `otExtragradPlan` returns a
feasible plan within `ε` of every plan in `Matrix.transportPolytope r c`. -/
theorem theory_OT_rect_explicit {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ} {ε : ℝ} {tMax : ℕ}
    (hn : 2 ≤ Fintype.card κ)
    (hr : ProbabilityTheory.IsProbDist r) (hc : ProbabilityTheory.IsProbDist c)
    (hε0 : 0 < ε) (hεW : ε < ‖W‖)
    (htMax : 12 / otParamEta 60 (1 / 200) (Fintype.card κ) (ε / ‖W‖) *
      Real.log ((Fintype.card κ : ℝ) * ‖W‖ / ε) ≤ tMax) :
    otExtragradPlan W r c 60 (1 / 200) 1 ε tMax ∈ Matrix.transportPolytope r c ∧
      ∀ PStar ∈ Matrix.transportPolytope r c,
        otCost W (otExtragradPlan W r c 60 (1 / 200) 1 ε tMax) ≤ otCost W PStar + ε := by
  have hW_pos : 0 < ‖W‖ := hε0.trans hεW
  have hε0' : 0 < ε / ‖W‖ := div_pos hε0 hW_pos
  have hε1' : ε / ‖W‖ < 1 := (div_lt_one hW_pos).mpr hεW
  obtain ⟨-, hB_ge, -, -, hη_le, -, -, hS_log2, hC_eta, hB_exp, hMadj, hgeom, hΔ_nn, -, hτ₀Δ,
    hfirst, hsecond, hPinsker, hC_tau⟩ := explicitParams_valid_of_ge_two hn hε0' hε1'
  have htMax' : (12 : ℝ) / otParamEta 60 (1 / 200) (Fintype.card κ) (ε / ‖W‖) *
      Real.log ((Fintype.card κ : ℝ) / (ε / ‖W‖)) ≤ tMax := by
    rwa [div_div_eq_mul_div]
  exact otExtragradPlan_mem_and_otCost_le_of_params rfl hn hr hc hε0 hεW (by norm_num)
    (by norm_num) (by norm_num) le_rfl hη_le hC_eta hS_log2 hB_exp hMadj hgeom hΔ_nn hτ₀Δ
    hB_ge htMax' hfirst hsecond hPinsker hC_tau

/-- **Explicit rectangular OT convergence wrt `otMinCost`**:
`otCost W (otExtragradPlan W r c 60 (1 / 200) 1 ε tMax) ≤ otMinCost W r c + ε`
under the hypotheses of `theory_OT_rect_explicit`. -/
theorem theory_OT_rect_explicit_otMinCost {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ} {ε : ℝ} {tMax : ℕ}
    (hn : 2 ≤ Fintype.card κ)
    (hr : ProbabilityTheory.IsProbDist r) (hc : ProbabilityTheory.IsProbDist c)
    (hε0 : 0 < ε) (hεW : ε < ‖W‖)
    (htMax : 12 / otParamEta 60 (1 / 200) (Fintype.card κ) (ε / ‖W‖) *
      Real.log ((Fintype.card κ : ℝ) * ‖W‖ / ε) ≤ tMax) :
    otCost W (otExtragradPlan W r c 60 (1 / 200) 1 ε tMax) ≤ otMinCost W r c + ε := by
  have hmass : ∑ i, r i = ∑ j, c j := hr.sum_eq_one.trans hc.sum_eq_one.symm
  obtain ⟨PStar, hPStar, hmin⟩ := exists_isMinOn_otCost W hr.nonneg hc.nonneg hmass
  have hopt := (theory_OT_rect_explicit W hn hr hc hε0 hεW htMax).2 PStar hPStar
  rwa [← otMinCost_eq_of_isMinOn hPStar hmin] at hopt

/-- **Explicit square OT convergence**:
square specialization of `theory_OT_rect_explicit` on `Matrix ι ι ℝ` for `2 ≤ Fintype.card ι`. -/
theorem theory_OT_explicit {ι : Type*} [Fintype ι]
    (W : Matrix ι ι ℝ) {r c : ι → ℝ} {ε : ℝ} {tMax : ℕ}
    (hn : 2 ≤ Fintype.card ι)
    (hr : ProbabilityTheory.IsProbDist r) (hc : ProbabilityTheory.IsProbDist c)
    (hε0 : 0 < ε) (hεW : ε < ‖W‖)
    (htMax : 12 / otParamEta 60 (1 / 200) (Fintype.card ι) (ε / ‖W‖) *
      Real.log ((Fintype.card ι : ℝ) * ‖W‖ / ε) ≤ tMax) :
    otExtragradPlan W r c 60 (1 / 200) 1 ε tMax ∈ Matrix.transportPolytope r c ∧
      ∀ PStar ∈ Matrix.transportPolytope r c,
        otCost W (otExtragradPlan W r c 60 (1 / 200) 1 ε tMax) ≤ otCost W PStar + ε :=
  theory_OT_rect_explicit W hn hr hc hε0 hεW htMax

/-- **Existential rectangular OT convergence**:
there exist universal constants `C₁ > 0, C₂ > 0, C₃ ∈ (0, 1], C₄ > 0` such that for all finite
types `ι : Type u, κ : Type v` with `2 ≤ Fintype.card κ`, cost matrices `W : Matrix ι κ ℝ`,
probability marginals `r, c`, `0 < ε < ‖W‖`, and `tMax ≥ (C₄ / η) * log (|κ| * ‖W‖ / ε)`,
`otExtragradPlan` returns an `ε`-optimal feasible transport plan. -/
theorem theory_OT_rect.{u, v} :
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ ∈ Set.Ioc (0 : ℝ) 1, ∃ C₄ > 0,
      ∀ {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
        (W : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ} {ε : ℝ} {tMax : ℕ},
        2 ≤ Fintype.card κ →
        ProbabilityTheory.IsProbDist r → ProbabilityTheory.IsProbDist c →
        0 < ε → ε < ‖W‖ →
        C₄ / otParamEta C₁ C₂ (Fintype.card κ) (ε / ‖W‖) *
          Real.log ((Fintype.card κ : ℝ) * ‖W‖ / ε) ≤ tMax →
        otExtragradPlan W r c C₁ C₂ C₃ ε tMax ∈ Matrix.transportPolytope r c ∧
          ∀ PStar ∈ Matrix.transportPolytope r c,
            otCost W (otExtragradPlan W r c C₁ C₂ C₃ ε tMax) ≤ otCost W PStar + ε := by
  refine ⟨60, by norm_num, 1 / 200, by norm_num, 1, ⟨by norm_num, le_rfl⟩, 12, by norm_num, ?_⟩
  intro ι κ instI instK W r c ε tMax hn hr hc hε0 hεW htMax
  exact theory_OT_rect_explicit W hn hr hc hε0 hεW htMax

/-- **Main OT convergence theorem**:
there exist universal constants `C₁ > 0, C₂ > 0, C₃ ∈ (0, 1], C₄ > 0` such that for all finite
index types `ι : Type u` with `2 ≤ Fintype.card ι`, cost matrices `W : Matrix ι ι ℝ`, probability
marginals `r, c`, `0 < ε < ‖W‖`, and `tMax ≥ (C₄ / η) * log (|ι| * ‖W‖ / ε)`, `otExtragradPlan`
returns an `ε`-optimal feasible transport plan. -/
theorem theory_OT.{u} :
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ ∈ Set.Ioc (0 : ℝ) 1, ∃ C₄ > 0,
      ∀ {ι : Type u} [Fintype ι]
        (W : Matrix ι ι ℝ) {r c : ι → ℝ} {ε : ℝ} {tMax : ℕ},
        2 ≤ Fintype.card ι →
        ProbabilityTheory.IsProbDist r → ProbabilityTheory.IsProbDist c →
        0 < ε → ε < ‖W‖ →
        C₄ / otParamEta C₁ C₂ (Fintype.card ι) (ε / ‖W‖) *
          Real.log ((Fintype.card ι : ℝ) * ‖W‖ / ε) ≤ tMax →
        otExtragradPlan W r c C₁ C₂ C₃ ε tMax ∈ Matrix.transportPolytope r c ∧
          ∀ PStar ∈ Matrix.transportPolytope r c,
            otCost W (otExtragradPlan W r c C₁ C₂ C₃ ε tMax) ≤ otCost W PStar + ε := by
  refine ⟨60, by norm_num, 1 / 200, by norm_num, 1, ⟨by norm_num, le_rfl⟩, 12, by norm_num, ?_⟩
  intro ι instI W r c ε tMax hn hr hc hε0 hεW htMax
  exact theory_OT_explicit W hn hr hc hε0 hεW htMax

/-- **Normalized OT convergence theorem**:
under `‖W‖ = 1` and `2 ≤ Fintype.card ι`, the threshold
`C₄ * (‖W‖ / otParamEta C₁ C₂ |ι| (ε / ‖W‖)) * log (|ι| * ‖W‖ / ε)` coincides identically with
the rescaled threshold of `theory_OT`. -/
theorem theory_OT_normalized.{u} :
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ ∈ Set.Ioc (0 : ℝ) 1, ∃ C₄ > 0,
      ∀ {ι : Type u} [Fintype ι]
        (W : Matrix ι ι ℝ) {r c : ι → ℝ} {ε : ℝ} {tMax : ℕ},
        2 ≤ Fintype.card ι →
        ‖W‖ = 1 →
        ProbabilityTheory.IsProbDist r → ProbabilityTheory.IsProbDist c →
        0 < ε → ε < ‖W‖ →
        C₄ * (‖W‖ / otParamEta C₁ C₂ (Fintype.card ι) (ε / ‖W‖)) *
          Real.log ((Fintype.card ι : ℝ) * ‖W‖ / ε) ≤ tMax →
        otExtragradPlan W r c C₁ C₂ C₃ ε tMax ∈ Matrix.transportPolytope r c ∧
          ∀ PStar ∈ Matrix.transportPolytope r c,
            otCost W (otExtragradPlan W r c C₁ C₂ C₃ ε tMax) ≤ otCost W PStar + ε := by
  obtain ⟨C₁, hC₁, C₂, hC₂, C₃, hC₃, C₄, hC₄, hmain⟩ := theory_OT.{u}
  refine ⟨C₁, hC₁, C₂, hC₂, C₃, hC₃, C₄, hC₄, ?_⟩
  intro ι instI W r c ε tMax hn hW hr hc hε0 hεW htMax
  refine hmain W hn hr hc hε0 hεW ?_
  calc C₄ / otParamEta C₁ C₂ (Fintype.card ι) (ε / ‖W‖) *
          Real.log ((Fintype.card ι : ℝ) * ‖W‖ / ε)
      = C₄ * (‖W‖ / otParamEta C₁ C₂ (Fintype.card ι) (ε / ‖W‖)) *
          Real.log ((Fintype.card ι : ℝ) * ‖W‖ / ε) := by rw [hW, one_div, div_eq_mul_inv]
    _ ≤ tMax := htMax

end MainTheorems

/-! ### 3. Algorithm-level scaling counterexample and concrete witnesses -/

section CounterexamplesAndWitnesses

/-- Universal algorithm-level lift of `exists_main_result_tMax_threshold_counterexample`: for
every choice of universal constants `C₁ > 0, C₂ > 0, C₃ ∈ Set.Ioc 0 1, C₄ > 0`, under the
threshold `C₄ * (‖W‖ / η) * log (2 * ‖W‖ / ε)`, there exist entrywise nonnegative `W`, probability
marginals `r, c`, `0 < ε < ‖W‖`, and `tMax` where `otExtragradPlan W r c C₁ C₂ C₃ ε tMax` is
feasible yet strictly exceeds `otMinCost W r c + ε`. -/
theorem exists_main_result_tMax_threshold_counterexample_plan :
    ∀ C₁ > 0, ∀ C₂ > 0, ∀ C₃ ∈ Set.Ioc (0 : ℝ) 1, ∀ C₄ > 0,
      ∃ (W : Matrix (Fin 2) (Fin 2) ℝ) (r c : Fin 2 → ℝ) (ε : ℝ) (tMax : ℕ),
        (∀ i j, 0 ≤ W i j) ∧ 0 < ε ∧ ε < ‖W‖ ∧
        ProbabilityTheory.IsProbDist r ∧ ProbabilityTheory.IsProbDist c ∧
        C₄ * (‖W‖ / otParamEta C₁ C₂ (Fintype.card (Fin 2)) (ε / ‖W‖)) *
          Real.log ((Fintype.card (Fin 2) : ℝ) * ‖W‖ / ε) ≤ tMax ∧
        otExtragradPlan W r c C₁ C₂ C₃ ε tMax ∈ Matrix.transportPolytope r c ∧
        otMinCost W r c + ε < otCost W (otExtragradPlan W r c C₁ C₂ C₃ ε tMax) ∧
        ∃ PStar ∈ Matrix.transportPolytope r c,
          otCost W PStar + ε < otCost W (otExtragradPlan W r c C₁ C₂ C₃ ε tMax) := by
  intro C₁ hC₁ C₂ hC₂ C₃ hC₃ C₄ hC₄
  obtain ⟨W, r, c, ε, tMax, hW_nn, hε0, hεW, hr, hc, htMax, -,
      hPScaled_mem, -, hPScaled_cost⟩ :=
    exists_main_result_tMax_threshold_counterexample.2 C₁ hC₁ C₂ hC₂ C₃ hC₃ C₄ hC₄
  have hPScaled_marg : (otPHat (‖W‖⁻¹ • W) r c (otParamB C₁ 2 (ε / ‖W‖))
      (otParamEta C₁ C₂ 2 (ε / ‖W‖))
      (otParamEtaMu C₁ C₂ C₃ 2 (ε / ‖W‖) c)
      (otParamEtaPR C₁ C₂ 2 (ε / ‖W‖)) tMax).HasMarginals r c :=
    (Matrix.mem_transportPolytope.mp hPScaled_mem).2
  have hplan_eq : otExtragradPlan W r c C₁ C₂ C₃ ε tMax =
      otPHat (‖W‖⁻¹ • W) r c (otParamB C₁ 2 (ε / ‖W‖))
        (otParamEta C₁ C₂ 2 (ε / ‖W‖))
        (otParamEtaMu C₁ C₂ C₃ 2 (ε / ‖W‖) c)
        (otParamEtaPR C₁ C₂ 2 (ε / ‖W‖)) tMax := by
    rw [otExtragradPlan_def]
    simpa only [Fintype.card_fin] using Matrix.altschulerRound_eq_of_hasMarginals hPScaled_marg
  have hmass : ∑ i, r i = ∑ j, c j := hr.sum_eq_one.trans hc.sum_eq_one.symm
  obtain ⟨PStar, hPStar, hmin⟩ := exists_isMinOn_otCost W hr.nonneg hc.nonneg hmass
  have hmin_eq : otMinCost W r c = otCost W PStar := otMinCost_eq_of_isMinOn hPStar hmin
  refine ⟨W, r, c, ε, tMax, hW_nn, hε0, hεW, hr, hc, ?_, ?_, ?_, PStar, hPStar, ?_⟩
  · simpa only [Fintype.card_fin, Nat.cast_ofNat] using htMax
  · rwa [hplan_eq]
  · rwa [hplan_eq]
  · rw [hplan_eq, ← hmin_eq]; exact hPScaled_cost

/-- Concrete nontrivial `Fin 2 × Fin 2` witness with non-uniform marginals `r 0 = 1 / 3`,
`r 1 = 2 / 3`, `c 0 = 3 / 4`, `c 1 = 1 / 4`, unit cost `W i j = if i = j then 0 else 1`, and
accuracy `ε = 1 / 2`, instantiating `theory_OT_explicit` and
`theory_OT_rect_explicit_otMinCost`. -/
theorem exists_nontrivial_theory_OT_witness_fin_two :
    ∃ (W : Matrix (Fin 2) (Fin 2) ℝ) (r c : Fin 2 → ℝ) (ε : ℝ) (tMax : ℕ),
      Nontrivial (Fin 2) ∧ (∀ i j, 0 ≤ W i j) ∧ ‖W‖ = 1 ∧ 0 < ε ∧ ε < ‖W‖ ∧
      ProbabilityTheory.IsProbDist r ∧ ProbabilityTheory.IsProbDist c ∧
      r 0 ≠ r 1 ∧ c 0 ≠ c 1 ∧
      12 / otParamEta 60 (1 / 200) (Fintype.card (Fin 2)) (ε / ‖W‖) *
        Real.log ((Fintype.card (Fin 2) : ℝ) * ‖W‖ / ε) ≤ tMax ∧
      otExtragradPlan W r c 60 (1 / 200) 1 ε tMax ∈ Matrix.transportPolytope r c ∧
      (∀ PStar ∈ Matrix.transportPolytope r c,
        otCost W (otExtragradPlan W r c 60 (1 / 200) 1 ε tMax) ≤ otCost W PStar + ε) ∧
      otCost W (otExtragradPlan W r c 60 (1 / 200) 1 ε tMax) ≤ otMinCost W r c + ε := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (0 : ℝ) else 1
  let r : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 3 else 2 / 3
  let c : Fin 2 → ℝ := fun j ↦ if j = 0 then 3 / 4 else 1 / 4
  let ε : ℝ := 1 / 2
  have hW : ‖W‖ = 1 := by
    refine le_antisymm ?_ ?_
    · exact (Matrix.norm_le_iff zero_le_one).mpr fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [W]
    · simpa [W] using (Matrix.norm_apply_le_norm W (i := 0) (j := 1))
  have hr : ProbabilityTheory.IsProbDist r :=
    ProbabilityTheory.isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [r],
      by norm_num [Fin.sum_univ_two, r]⟩
  have hc : ProbabilityTheory.IsProbDist c :=
    ProbabilityTheory.isProbDist_iff.mpr ⟨fun j ↦ by fin_cases j <;> norm_num [c],
      by norm_num [Fin.sum_univ_two, c]⟩
  have hε0 : 0 < ε := by norm_num [ε]
  have hεW : ε < ‖W‖ := by rw [hW]; norm_num [ε]
  let tMax : ℕ := Nat.ceil
    (12 / otParamEta 60 (1 / 200) (Fintype.card (Fin 2)) (ε / ‖W‖) *
      Real.log ((Fintype.card (Fin 2) : ℝ) * ‖W‖ / ε))
  have htMax : 12 / otParamEta 60 (1 / 200) (Fintype.card (Fin 2)) (ε / ‖W‖) *
      Real.log ((Fintype.card (Fin 2) : ℝ) * ‖W‖ / ε) ≤ tMax := Nat.le_ceil _
  have hmain := theory_OT_explicit W le_rfl hr hc hε0 hεW htMax
  have hmin := theory_OT_rect_explicit_otMinCost W le_rfl hr hc hε0 hεW htMax
  have hW_nn : ∀ i j, 0 ≤ W i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [W]
  exact ⟨W, r, c, ε, tMax, inferInstance, hW_nn, hW, hε0, hεW, hr, hc,
    by norm_num [r], by norm_num [c], htMax, hmain.1, hmain.2, hmin⟩

/-- Concrete `Fin 1` witness exercising the degenerate `n = 1` exact optimality theorem
`theory_OT_subsingleton` cleanly at `tMax = 0` without dividing by zero. -/
theorem exists_theory_OT_witness_fin_one :
    ∃ (W : Matrix (Fin 1) (Fin 1) ℝ) (r c : Fin 1 → ℝ) (ε : ℝ),
      (∀ i j, 0 ≤ W i j) ∧ ‖W‖ = 1 ∧ 0 < ε ∧ ε < ‖W‖ ∧
      ProbabilityTheory.IsProbDist r ∧ ProbabilityTheory.IsProbDist c ∧
      otExtragradPlan W r c 60 (1 / 200) 1 ε 0 ∈ Matrix.transportPolytope r c ∧
      (∀ PStar ∈ Matrix.transportPolytope r c,
        otCost W (otExtragradPlan W r c 60 (1 / 200) 1 ε 0) ≤ otCost W PStar + ε) ∧
      otCost W (otExtragradPlan W r c 60 (1 / 200) 1 ε 0) ≤ otMinCost W r c + ε := by
  let W : Matrix (Fin 1) (Fin 1) ℝ := 1
  let r : Fin 1 → ℝ := fun _i ↦ 1
  let c : Fin 1 → ℝ := fun _j ↦ 1
  let ε : ℝ := 1 / 2
  have hW : ‖W‖ = 1 := by simp [W]
  have hr : ProbabilityTheory.IsProbDist r :=
    ProbabilityTheory.isProbDist_iff.mpr ⟨fun _i ↦ zero_le_one, by simp [r]⟩
  have hc : ProbabilityTheory.IsProbDist c := hr
  have hε0 : 0 < ε := by norm_num [ε]
  have hεW : ε < ‖W‖ := by rw [hW]; norm_num [ε]
  have hmass : ∑ i, r i = ∑ j, c j := hr.sum_eq_one.trans hc.sum_eq_one.symm
  have hmain := theory_OT_subsingleton W hr.nonneg hc.nonneg hmass 60 (1 / 200) 1 ε hε0.le 0
  obtain ⟨PStar, hPStar, hmin_on⟩ := exists_isMinOn_otCost W hr.nonneg hc.nonneg hmass
  have hmin : otCost W (otExtragradPlan W r c 60 (1 / 200) 1 ε 0) ≤ otMinCost W r c + ε := by
    rw [otMinCost_eq_of_isMinOn hPStar hmin_on]
    exact hmain.2 PStar hPStar
  have hW_nn : ∀ i j, 0 ≤ W i j := fun i j ↦ by fin_cases i; fin_cases j; simp [W]
  exact ⟨W, r, c, ε, hW_nn, hW, hε0, hεW, hr, hc, hmain.1, hmain.2, hmin⟩

end CounterexamplesAndWitnesses

end Papers.arxiv_2301_13006
end
