/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Balla, Eero Räty, Benny Sudakov,
   István Tomon, "Note on the second eigenvalue of regular graphs", arXiv:2311.07629,
   https://arxiv.org/abs/2311.07629v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum
public import Papers.arxiv_2311_07629.HadamardMatrixBound

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Main Theorem: Second Largest Eigenvalue of Regular Graphs

This module completes the formalization of Theorem 1.1 and the `d = n / 2`
complete-bipartite sharpness remark from Balla, Räty, Sudakov, and Tomon (*Note on the second
eigenvalue of regular graphs*, `arXiv:2311.07629v2`).

## Main declarations

- **Explicit error term and regime bounds**:
  `Papers.arxiv_2311_07629.secondEigenvalueErrorTerm`,
  `Papers.arxiv_2311_07629.secondEigenvalueErrorTerm_def`,
  `Papers.arxiv_2311_07629.tendsto_secondEigenvalueErrorTerm`,
  `Papers.arxiv_2311_07629.second_eigenvalue_case_one_of_ge`,
  `Papers.arxiv_2311_07629.second_eigenvalue_case_one`,
  `Papers.arxiv_2311_07629.second_eigenvalue_case_two`,
  `Papers.arxiv_2311_07629.second_eigenvalue_case_three`.
- **Main Theorem (`thm:main`)**:
  `Papers.arxiv_2311_07629.second_eigenvalue_regular_graph`,
  `Papers.arxiv_2311_07629.second_eigenvalue_regular_graph_piecewise`.
- **Sharpness at `d = n / 2` and non-vacuity witnesses across all three regimes**:
  `Papers.arxiv_2311_07629.completeEquipartiteGraph_two_isRegularOfDegree`,
  `Papers.arxiv_2311_07629.completeEquipartiteGraph_two_second_eigenvalue`,
  `Papers.arxiv_2311_07629.disjointCliqueGraph`,
  `Papers.arxiv_2311_07629.disjointCliqueGraph_def`,
  `Papers.arxiv_2311_07629.disjointCliqueGraph_isRegularOfDegree`,
  `Papers.arxiv_2311_07629.regime_one_witness`,
  `Papers.arxiv_2311_07629.regime_two_witness`,
  `Papers.arxiv_2311_07629.regime_three_witness`.

## Source correspondence

Corresponds to Theorem 1.1 and the `d = n / 2` complete-bipartite remark in
Section 1 of `arXiv:2311.07629v2`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2311_07629

/-! ### 1. Error Term and Three-Regime Lower Bounds -/

section RegimeBounds

/-- Explicit `o(1)` error term `n ↦ o(n)` tending to `0` as `n → ∞` for the sparse regime
`1 ≤ d ≤ n^{2/3}` of `second_eigenvalue_regular_graph`. -/
noncomputable def secondEigenvalueErrorTerm (n : ℕ) : ℝ :=
  if n < 27 then 3
  else max (4 / (n : ℝ) ^ ((1 : ℝ) / 3))
    (1 - Real.sqrt (1 - 2 / (n : ℝ) ^ ((1 : ℝ) / 3)))

/-- Definitional unfolding of `secondEigenvalueErrorTerm`. -/
theorem secondEigenvalueErrorTerm_def (n : ℕ) :
    secondEigenvalueErrorTerm n =
      if n < 27 then 3
      else max (4 / (n : ℝ) ^ ((1 : ℝ) / 3))
        (1 - Real.sqrt (1 - 2 / (n : ℝ) ^ ((1 : ℝ) / 3))) :=
  rfl

/-- The error term `secondEigenvalueErrorTerm n` tends to `0` as `n → ∞`. -/
theorem tendsto_secondEigenvalueErrorTerm :
    Filter.Tendsto secondEigenvalueErrorTerm Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 3)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  have h4 : Filter.Tendsto (fun n : ℕ ↦ 4 / (n : ℝ) ^ ((1 : ℝ) / 3)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hpow
  have h2 : Filter.Tendsto (fun n : ℕ ↦ 2 / (n : ℝ) ^ ((1 : ℝ) / 3)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hpow
  have hsqrt : Filter.Tendsto
      (fun n : ℕ ↦ 1 - Real.sqrt (1 - 2 / (n : ℝ) ^ ((1 : ℝ) / 3)))
      Filter.atTop (nhds 0) := by
    have hsub : Filter.Tendsto (fun n : ℕ ↦ 1 - 2 / (n : ℝ) ^ ((1 : ℝ) / 3))
        Filter.atTop (nhds (1 - 0)) := tendsto_const_nhds.sub h2
    have hcont : Filter.Tendsto
        (fun n : ℕ ↦ 1 - Real.sqrt (1 - 2 / (n : ℝ) ^ ((1 : ℝ) / 3)))
        Filter.atTop (nhds (1 - Real.sqrt (1 - 0))) :=
      tendsto_const_nhds.sub (hsub.sqrt)
    simpa using hcont
  have hmax : Filter.Tendsto
      (fun n : ℕ ↦ max (4 / (n : ℝ) ^ ((1 : ℝ) / 3))
        (1 - Real.sqrt (1 - 2 / (n : ℝ) ^ ((1 : ℝ) / 3))))
      Filter.atTop (nhds (max 0 0)) := h4.max hsqrt
  rw [max_self] at hmax
  refine hmax.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 27] with n hn
  simp [secondEigenvalueErrorTerm_def, show ¬ n < 27 by omega]

private lemma rpow_one_third_ge_three {n : ℕ} (hn : 27 ≤ n) :
    (3 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
  have h27 : (27 : ℝ) ≤ n := by exact_mod_cast hn
  have hr := Real.rpow_le_rpow (by norm_num) h27 (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have h3 : (27 : ℝ) ^ ((1 : ℝ) / 3) = 3 := by
    rw [show (27 : ℝ) = (3 : ℝ) ^ 3 by norm_num, ← Real.rpow_natCast (3 : ℝ) 3,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  linarith

private lemma rpow_two_thirds_mul_one_third (x : ℝ) (hx : 0 ≤ x) :
    x ^ ((2 : ℝ) / 3) * x ^ ((1 : ℝ) / 3) = x := by
  rw [← Real.rpow_add' hx (by norm_num)]
  norm_num

private lemma rpow_one_third_sq (x : ℝ) (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 3)) ^ 2 = x ^ ((2 : ℝ) / 3) := by
  rw [← Real.rpow_natCast (x ^ ((1 : ℝ) / 3)) 2, ← Real.rpow_mul hx]
  norm_num

private lemma rpow_two_thirds_cube (x : ℝ) (hx : 0 ≤ x) :
    (x ^ ((2 : ℝ) / 3)) ^ 3 = x ^ 2 := by
  rw [← Real.rpow_natCast (x ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul hx]
  norm_num

private lemma rpow_three_fourths_pow_four (x : ℝ) (hx : 0 ≤ x) :
    (x ^ ((3 : ℝ) / 4)) ^ 4 = x ^ 3 := by
  rw [← Real.rpow_natCast (x ^ ((3 : ℝ) / 4)) 4, ← Real.rpow_mul hx]
  norm_num

/-- **Regime 1 (`1 ≤ d ≤ n^{2/3}`) for `n ≥ 27`**: explicit non-asymptotic lower bound
`λ_2 ≥ (√d / 2) * (1 - secondEigenvalueErrorTerm n)`. -/
theorem second_eigenvalue_case_one_of_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d)
    (hd1 : 1 ≤ d) (hcard27 : 27 ≤ Fintype.card V)
    (hd_le : (d : ℝ) ≤ (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3)) :
    (Real.sqrt d / 2) * (1 - secondEigenvalueErrorTerm (Fintype.card V)) ≤
      G.adjEigenvalues ⟨1, by omega⟩ := by
  let n : ℝ := Fintype.card V
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hn13_ge3 : (3 : ℝ) ≤ n ^ ((1 : ℝ) / 3) := rpow_one_third_ge_three hcard27
  have hn13_pos : 0 < n ^ ((1 : ℝ) / 3) := by linarith
  have hn_split : n = n ^ ((2 : ℝ) / 3) * n ^ ((1 : ℝ) / 3) :=
    (rpow_two_thirds_mul_one_third n hn_pos.le).symm
  have h2dn_lt : 2 * d < Fintype.card V := by
    have h1 : (2 * d : ℝ) ≤ 2 * n ^ ((2 : ℝ) / 3) := by linarith
    have h2 : 2 * n ^ ((2 : ℝ) / 3) < n := by
      have hn23_pos : 0 < n ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hn_pos _
      calc 2 * n ^ ((2 : ℝ) / 3)
          < 3 * n ^ ((2 : ℝ) / 3) := by linarith
        _ ≤ n ^ ((1 : ℝ) / 3) * n ^ ((2 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right hn13_ge3 hn23_pos.le
        _ = n := by rw [mul_comm]; exact rpow_two_thirds_mul_one_third n hn_pos.le
    have hcast : ((2 * d : ℕ) : ℝ) < (Fintype.card V : ℝ) := by
      push_cast
      exact h1.trans_lt h2
    exact Nat.cast_lt.mp hcast
  have hne : G ≠ ⊤ := ne_top_of_isRegularOfDegree_lt hd (by omega)
  have hmin := second_eigenvalue_ge_min_bound hd hd1 (by omega) hne h2dn_lt.le
  change min (n / (2 * (d : ℝ)) - 1) ((Real.sqrt d / 2) * Real.sqrt (1 - 2 * (d : ℝ) / n)) ≤
    G.adjEigenvalues ⟨1, by omega⟩ at hmin
  refine le_trans ?_ hmin
  have herr_eq : secondEigenvalueErrorTerm (Fintype.card V) =
      max (4 / n ^ ((1 : ℝ) / 3)) (1 - Real.sqrt (1 - 2 / n ^ ((1 : ℝ) / 3))) := by
    simp only [secondEigenvalueErrorTerm_def, show ¬ Fintype.card V < 27 by omega, ite_false]
    rfl
  rw [herr_eq]
  refine le_min ?_ ?_
  · have hle_left : 1 - max (4 / n ^ ((1 : ℝ) / 3))
        (1 - Real.sqrt (1 - 2 / n ^ ((1 : ℝ) / 3))) ≤ 1 - 4 / n ^ ((1 : ℝ) / 3) := by
      linarith [le_max_left (4 / n ^ ((1 : ℝ) / 3))
        (1 - Real.sqrt (1 - 2 / n ^ ((1 : ℝ) / 3)))]
    have hstep1 : (Real.sqrt d / 2) * (1 - max (4 / n ^ ((1 : ℝ) / 3))
        (1 - Real.sqrt (1 - 2 / n ^ ((1 : ℝ) / 3)))) ≤
        (Real.sqrt d / 2) * (1 - 4 / n ^ ((1 : ℝ) / 3)) :=
      mul_le_mul_of_nonneg_left hle_left (by positivity)
    refine hstep1.trans ?_
    have hsqrtd_le : Real.sqrt d ≤ n ^ ((1 : ℝ) / 3) := by
      rw [← Real.sqrt_sq hn13_pos.le, rpow_one_third_sq n hn_pos.le]
      exact Real.sqrt_le_sqrt hd_le
    rcases le_total (d : ℝ) (n ^ ((2 : ℝ) / 3) / 4) with hd_small | hd_large
    · have hnd_ge : 2 * n ^ ((1 : ℝ) / 3) ≤ n / (2 * (d : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        calc 2 * n ^ ((1 : ℝ) / 3) * (2 * (d : ℝ))
            = 4 * (d : ℝ) * n ^ ((1 : ℝ) / 3) := by ring
          _ ≤ n ^ ((2 : ℝ) / 3) * n ^ ((1 : ℝ) / 3) :=
              mul_le_mul_of_nonneg_right (by linarith) hn13_pos.le
          _ = n := rpow_two_thirds_mul_one_third n hn_pos.le
      have hfactor_le : 1 - 4 / n ^ ((1 : ℝ) / 3) ≤ 1 := sub_le_self _ (by positivity)
      calc (Real.sqrt d / 2) * (1 - 4 / n ^ ((1 : ℝ) / 3))
          ≤ Real.sqrt d / 2 := mul_le_of_le_one_right (by positivity) hfactor_le
        _ ≤ n ^ ((1 : ℝ) / 3) / 2 := by linarith
        _ ≤ 2 * n ^ ((1 : ℝ) / 3) - 1 := by linarith
        _ ≤ n / (2 * (d : ℝ)) - 1 := by linarith
    · have hsqrtd_ge : n ^ ((1 : ℝ) / 3) / 2 ≤ Real.sqrt d := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ n ^ ((1 : ℝ) / 3) / 2)]
        refine Real.sqrt_le_sqrt ?_
        rw [div_pow, rpow_one_third_sq n hn_pos.le]
        norm_num
        linarith
      have hdiv_le : 2 / Real.sqrt d ≤ 4 / n ^ ((1 : ℝ) / 3) := by
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hd_pos) hn13_pos]
        linarith
      have hsub_le : 1 - 4 / n ^ ((1 : ℝ) / 3) ≤ 1 - 2 / Real.sqrt d := by linarith
      have hprod_le : (Real.sqrt d / 2) * (1 - 4 / n ^ ((1 : ℝ) / 3)) ≤
          Real.sqrt d / 2 - 1 := by
        calc (Real.sqrt d / 2) * (1 - 4 / n ^ ((1 : ℝ) / 3))
            ≤ (Real.sqrt d / 2) * (1 - 2 / Real.sqrt d) :=
                mul_le_mul_of_nonneg_left hsub_le (by positivity)
          _ = Real.sqrt d / 2 - 1 := by
                field_simp [(Real.sqrt_pos.mpr hd_pos).ne']
      have hsqrtd_nd : Real.sqrt d ≤ n / (d : ℝ) := by
        rw [le_div_iff₀ hd_pos]
        calc Real.sqrt d * (d : ℝ)
            ≤ n ^ ((1 : ℝ) / 3) * n ^ ((2 : ℝ) / 3) :=
                mul_le_mul hsqrtd_le hd_le hd_pos.le hn13_pos.le
          _ = n := by rw [mul_comm]; exact rpow_two_thirds_mul_one_third n hn_pos.le
      have hdiv_eq : (n / (d : ℝ)) / 2 = n / (2 * (d : ℝ)) := by ring
      linarith
  · have hle_right : 1 - max (4 / n ^ ((1 : ℝ) / 3))
        (1 - Real.sqrt (1 - 2 / n ^ ((1 : ℝ) / 3))) ≤
        Real.sqrt (1 - 2 / n ^ ((1 : ℝ) / 3)) := by
      have h1 := le_max_right (4 / n ^ ((1 : ℝ) / 3))
        (1 - Real.sqrt (1 - 2 / n ^ ((1 : ℝ) / 3)))
      linarith
    have hdn_le : (d : ℝ) / n ≤ 1 / n ^ ((1 : ℝ) / 3) := by
      rw [div_le_div_iff₀ hn_pos hn13_pos, one_mul]
      calc (d : ℝ) * n ^ ((1 : ℝ) / 3)
          ≤ n ^ ((2 : ℝ) / 3) * n ^ ((1 : ℝ) / 3) :=
              mul_le_mul_of_nonneg_right hd_le hn13_pos.le
        _ = n := rpow_two_thirds_mul_one_third n hn_pos.le
    have hinside : 1 - 2 / n ^ ((1 : ℝ) / 3) ≤ 1 - 2 * (d : ℝ) / n := by
      have h2 : 2 * (d : ℝ) / n ≤ 2 / n ^ ((1 : ℝ) / 3) := by
        rw [show 2 * (d : ℝ) / n = 2 * ((d : ℝ) / n) by ring,
          show 2 / n ^ ((1 : ℝ) / 3) = 2 * (1 / n ^ ((1 : ℝ) / 3)) by ring]
        exact mul_le_mul_of_nonneg_left hdn_le (by norm_num)
      linarith
    have hsqrt_le : Real.sqrt (1 - 2 / n ^ ((1 : ℝ) / 3)) ≤ Real.sqrt (1 - 2 * (d : ℝ) / n) :=
      Real.sqrt_le_sqrt hinside
    exact mul_le_mul_of_nonneg_left (hle_right.trans hsqrt_le) (by positivity)

/-- **Regime 1 (`1 ≤ d ≤ n^{2/3}`)** for all `n ≥ 2`. -/
theorem second_eigenvalue_case_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d)
    (hd1 : 1 ≤ d) (hcard : 2 ≤ Fintype.card V)
    (hd_le : (d : ℝ) ≤ (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3)) :
    (Real.sqrt d / 2) * (1 - secondEigenvalueErrorTerm (Fintype.card V)) ≤
      G.adjEigenvalues ⟨1, by omega⟩ := by
  by_cases h27 : 27 ≤ Fintype.card V
  · exact second_eigenvalue_case_one_of_ge G hd hd1 h27 hd_le
  · have hlt27 : Fintype.card V < 27 := Nat.lt_of_not_ge h27
    have herr : secondEigenvalueErrorTerm (Fintype.card V) = 3 := by
      simp [secondEigenvalueErrorTerm_def, hlt27]
    rw [herr]
    have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt d := by
      have hd1r : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      simpa using Real.sqrt_le_sqrt hd1r
    have hlhs : (Real.sqrt d / 2) * (1 - 3 : ℝ) = -Real.sqrt d := by ring
    rw [hlhs]
    by_cases htop : G = ⊤
    · subst htop
      rw [SimpleGraph.adjEigenvalues_top_of_pos (V := V) (i := ⟨1, by omega⟩) Nat.one_pos]
      linarith
    · have hnn : 0 ≤ G.adjEigenvalues ⟨1, by omega⟩ :=
        G.adjEigenvalues_one_nonneg_of_ne_top hcard htop
      linarith

/-- **Regime 2 (`n^{2/3} < d ≤ n^{3/4}`)** for all `n ≥ 2` and `d`:
`λ_2 ≥ n / (2 * d) - 1`. -/
theorem second_eigenvalue_case_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d)
    (hcard : 2 ≤ Fintype.card V)
    (hd_gt : (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) < d)
    (hd_le : (d : ℝ) ≤ (Fintype.card V : ℝ) ^ ((3 : ℝ) / 4)) :
    (Fintype.card V : ℝ) / (2 * (d : ℝ)) - 1 ≤ G.adjEigenvalues ⟨1, by omega⟩ := by
  let n : ℝ := Fintype.card V
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn2_lt_d3 : Fintype.card V ^ 2 < d ^ 3 := by
    have h1 : (n ^ ((2 : ℝ) / 3)) ^ 3 < (d : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hd_gt (by positivity) (by norm_num)
    rw [rpow_two_thirds_cube n hn_pos.le] at h1
    have hcast : ((Fintype.card V ^ 2 : ℕ) : ℝ) < ((d ^ 3 : ℕ) : ℝ) := by
      push_cast
      exact h1
    exact Nat.cast_lt.mp hcast
  have hd4_le_n3 : d ^ 4 ≤ Fintype.card V ^ 3 := by
    have h1 : (d : ℝ) ^ 4 ≤ (n ^ ((3 : ℝ) / 4)) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg d) hd_le 4
    rw [rpow_three_fourths_pow_four n hn_pos.le] at h1
    have hcast : ((d ^ 4 : ℕ) : ℝ) ≤ ((Fintype.card V ^ 3 : ℕ) : ℝ) := by
      push_cast
      exact h1
    exact Nat.cast_le.mp hcast
  have hd1 : 1 ≤ d := by
    by_contra! hd0
    have hd_eq0 : d = 0 := by omega
    subst hd_eq0
    simp at hn2_lt_d3
  have h5_le : 5 ≤ Fintype.card V := by
    by_contra! hlt5
    have hd_le2 : d ≤ 2 := by
      by_contra! hd3
      have h1 : 3 ^ 4 ≤ d ^ 4 := Nat.pow_le_pow_left hd3 4
      have h2 : Fintype.card V ^ 3 ≤ 4 ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    interval_cases d
    · have h1 : 2 ^ 2 ≤ Fintype.card V ^ 2 := Nat.pow_le_pow_left hcard 2
      omega
    · have h1 : Fintype.card V ≤ 2 := by nlinarith
      have h2 : Fintype.card V ^ 3 ≤ 2 ^ 3 := Nat.pow_le_pow_left h1 3
      omega
  have hd_add_one_lt : d + 1 < Fintype.card V := by
    by_contra! hle
    have h1 : (Fintype.card V - 1) ^ 4 ≤ d ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h2 : (Fintype.card V - 1) ^ 4 ≤ Fintype.card V ^ 3 := h1.trans hd4_le_n3
    have h3 : (Fintype.card V : ℤ) ^ 3 < ((Fintype.card V : ℤ) - 1) ^ 4 := by
      have hN : (5 : ℤ) ≤ Fintype.card V := by exact_mod_cast h5_le
      nlinarith [sq_nonneg ((Fintype.card V : ℤ) - 5)]
    zify [show 1 ≤ Fintype.card V by omega] at h2
    linarith
  have hne : G ≠ ⊤ := ne_top_of_isRegularOfDegree_lt hd hd_add_one_lt
  have hlam2_nn : 0 ≤ G.adjEigenvalues ⟨1, by omega⟩ :=
    G.adjEigenvalues_one_nonneg_of_ne_top hcard hne
  by_cases h2d : 2 * d ≤ Fintype.card V
  · have hmin := second_eigenvalue_ge_min_bound hd hd1 hcard hne h2d
    change min (n / (2 * (d : ℝ)) - 1) ((Real.sqrt d / 2) * Real.sqrt (1 - 2 * (d : ℝ) / n)) ≤
      G.adjEigenvalues ⟨1, by omega⟩ at hmin
    refine le_trans ?_ hmin
    refine le_min le_rfl ?_
    rcases le_total (n / (2 * (d : ℝ)) - 1) 0 with hnonpos | _
    · exact hnonpos.trans (by positivity)
    · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
      have h2dr_le : 2 * (d : ℝ) ≤ n := by
        have hcast : ((2 * d : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr h2d
        push_cast at hcast
        exact hcast
      have hn2_lt_d3_r : n ^ 2 < (d : ℝ) ^ 3 := by
        have hcast : ((Fintype.card V ^ 2 : ℕ) : ℝ) < ((d ^ 3 : ℕ) : ℝ) :=
          Nat.cast_lt.mpr hn2_lt_d3
        push_cast at hcast
        exact hcast
      have hsq_le : (n / (2 * (d : ℝ)) - 1) ^ 2 ≤
          ((Real.sqrt d / 2) * Real.sqrt (1 - 2 * (d : ℝ) / n)) ^ 2 := by
        have hrhs_sq : ((Real.sqrt d / 2) * Real.sqrt (1 - 2 * (d : ℝ) / n)) ^ 2 =
            (d : ℝ) * (n - 2 * (d : ℝ)) / (4 * n) := by
          rw [mul_pow, div_pow, Real.sq_sqrt hd_pos.le,
            Real.sq_sqrt (sub_nonneg.mpr ((div_le_one hn_pos).mpr h2dr_le))]
          field_simp [hn_pos.ne']
          ring
        rw [hrhs_sq, ← sub_nonneg]
        have hdiff : (d : ℝ) * (n - 2 * (d : ℝ)) / (4 * n) - (n / (2 * (d : ℝ)) - 1) ^ 2 =
            (n - 2 * (d : ℝ)) * (((d : ℝ) ^ 3 - n ^ 2) + 2 * (d : ℝ) * n) /
              (4 * n * (d : ℝ) ^ 2) := by
          field_simp [hn_pos.ne', hd_pos.ne']
          ring
        rw [hdiff]
        positivity
      have hsqrt_le := Real.le_sqrt_of_sq_le hsq_le
      rwa [Real.sqrt_sq (by positivity)] at hsqrt_le
  · have hlt : Fintype.card V < 2 * d := Nat.lt_of_not_ge h2d
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
    have hlt_r : n < 2 * (d : ℝ) := by
      have hcast : n < ((2 * d : ℕ) : ℝ) := Nat.cast_lt.mpr hlt
      push_cast at hcast
      exact hcast
    have hnonpos : n / (2 * (d : ℝ)) - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one (by positivity)]
      exact hlt_r.le
    exact hnonpos.trans hlam2_nn

/-- **Regime 3 (`n^{3/4} < d ≤ (1/2 - ε) n`)**:
`λ_2 ≥ (ε / 4)^{1/3} * d^{1/3} - 1`. -/
theorem second_eigenvalue_case_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d)
    (hcard : 2 ≤ Fintype.card V) {ε : ℝ} (hε : 0 < ε)
    (hd_gt : (Fintype.card V : ℝ) ^ ((3 : ℝ) / 4) < d)
    (hd_le : (d : ℝ) ≤ (1 / 2 - ε) * Fintype.card V) :
    (ε / 4) ^ ((1 : ℝ) / 3) * (d : ℝ) ^ ((1 : ℝ) / 3) - 1 ≤
      G.adjEigenvalues ⟨1, by omega⟩ := by
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  have h1_le_rpow : (1 : ℝ) ≤ (Fintype.card V : ℝ) ^ ((3 : ℝ) / 4) := by
    have h1n : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast (by omega : 1 ≤ Fintype.card V)
    simpa using Real.rpow_le_rpow (by norm_num) h1n (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have hd1 : 1 ≤ d := by
    have : (1 : ℝ) < d := h1_le_rpow.trans_lt hd_gt
    exact_mod_cast this.le
  exact second_eigenvalue_ge_of_le_half_sub_eps hd hd1 hcard hε hd_le

end RegimeBounds

/-! ### 2. Main Theorem (`thm:main`) -/

section MainTheoremSection

/-- **Main Theorem**: Let `G` be a `d`-regular `n`-vertex graph (`n ≥ 2`), and let
`λ_2` be the second largest eigenvalue of the adjacency matrix of `G`. Then there is a universal
sequence `o(n) → 0` as `n → ∞` such that for every `ε > 0`:
- if `1 ≤ d ≤ n^{2/3}`, then `λ_2 ≥ (√d / 2) * (1 - o(n))`;
- if `n^{2/3} < d ≤ n^{3/4}`, then `λ_2 ≥ n / (2 * d) - 1`;
- if `n^{3/4} < d ≤ (1/2 - ε) * n`, then `λ_2 ≥ (ε / 4)^{1/3} * d^{1/3} - 1`. -/
theorem second_eigenvalue_regular_graph :
    ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
        [DecidableRel G.Adj] (d : ℕ),
        G.IsRegularOfDegree d → (hcard : 2 ≤ Fintype.card V) →
        ∀ ε : ℝ, 0 < ε →
          (1 ≤ d → (d : ℝ) ≤ (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) →
            (Real.sqrt d / 2) * (1 - o (Fintype.card V)) ≤
              G.adjEigenvalues ⟨1, by omega⟩) ∧
          ((Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) < d →
            (d : ℝ) ≤ (Fintype.card V : ℝ) ^ ((3 : ℝ) / 4) →
            (Fintype.card V : ℝ) / (2 * (d : ℝ)) - 1 ≤
              G.adjEigenvalues ⟨1, by omega⟩) ∧
          ((Fintype.card V : ℝ) ^ ((3 : ℝ) / 4) < d →
            (d : ℝ) ≤ (1 / 2 - ε) * Fintype.card V →
            (ε / 4) ^ ((1 : ℝ) / 3) * (d : ℝ) ^ ((1 : ℝ) / 3) - 1 ≤
              G.adjEigenvalues ⟨1, by omega⟩) := by
  refine ⟨secondEigenvalueErrorTerm, tendsto_secondEigenvalueErrorTerm, ?_⟩
  intro V _ _ G _ d hd hcard ε hε
  exact ⟨fun hd1 hle ↦ second_eigenvalue_case_one G hd hd1 hcard hle,
    fun hgt hle ↦ second_eigenvalue_case_two G hd hcard hgt hle,
    fun hgt hle ↦ second_eigenvalue_case_three G hd hcard hε hgt hle⟩

/-- Piecewise formulation of `second_eigenvalue_regular_graph` matching the three-regime lower
bound whenever `1 ≤ d` and either `d ≤ n^{3/4}` or `d ≤ (1/2 - ε) * n`. -/
theorem second_eigenvalue_regular_graph_piecewise :
    ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
        [DecidableRel G.Adj] (d : ℕ),
        G.IsRegularOfDegree d → (hcard : 2 ≤ Fintype.card V) →
        ∀ ε : ℝ, 0 < ε →
          1 ≤ d →
          ((d : ℝ) ≤ (Fintype.card V : ℝ) ^ ((3 : ℝ) / 4) ∨
            (d : ℝ) ≤ (1 / 2 - ε) * Fintype.card V) →
          (if (d : ℝ) ≤ (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) then
            (Real.sqrt d / 2) * (1 - o (Fintype.card V))
          else if (d : ℝ) ≤ (Fintype.card V : ℝ) ^ ((3 : ℝ) / 4) then
            (Fintype.card V : ℝ) / (2 * (d : ℝ)) - 1
          else
            (ε / 4) ^ ((1 : ℝ) / 3) * (d : ℝ) ^ ((1 : ℝ) / 3) - 1) ≤
            G.adjEigenvalues ⟨1, by omega⟩ := by
  refine ⟨secondEigenvalueErrorTerm, tendsto_secondEigenvalueErrorTerm, ?_⟩
  intro V _ _ G _ d hd hcard ε hε hd1 hdom
  split_ifs with h1 h2
  · exact second_eigenvalue_case_one G hd hd1 hcard h1
  · exact second_eigenvalue_case_two G hd hcard (lt_of_not_ge h1) h2
  · have h3 : (d : ℝ) ≤ (1 / 2 - ε) * Fintype.card V := hdom.resolve_left h2
    exact second_eigenvalue_case_three G hd hcard hε (lt_of_not_ge h2) h3

end MainTheoremSection

/-! ### 3. Sharpness at `d = n / 2` and Non-Vacuity Witnesses -/

section SharpnessAndWitnesses

/-- The balanced complete bipartite graph `K_{m, m}` (`completeEquipartiteGraph 2 m`) is
`m`-regular on `2 * m` vertices (so `d = n / 2`). -/
theorem completeEquipartiteGraph_two_isRegularOfDegree (m : ℕ) :
    (SimpleGraph.completeEquipartiteGraph 2 m).IsRegularOfDegree m := by
  intro v
  rw [SimpleGraph.degree]
  have hfilt : (SimpleGraph.completeEquipartiteGraph 2 m).neighborFinset v =
      ({⟨1 - v.1.1, by omega⟩} : Finset (Fin 2)) ×ˢ (Finset.univ : Finset (Fin m)) := by
    ext w
    rcases v with ⟨v1, v2⟩
    rcases w with ⟨w1, w2⟩
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.completeEquipartiteGraph,
      Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, and_true]
    fin_cases v1 <;> fin_cases w1 <;> simp
  rw [hfilt, Finset.card_product, Finset.card_singleton, Finset.card_univ, Fintype.card_fin,
    one_mul]

/-- Sharpness remark at `d = n / 2`: for `m ≥ 2`, the balanced complete bipartite graph `K_{m, m}`
has `2 * m` vertices, is `m`-regular (`d = n / 2`), and has second largest eigenvalue `λ_2 = 0`. -/
theorem completeEquipartiteGraph_two_second_eigenvalue {m : ℕ} (hm : 2 ≤ m) :
    (SimpleGraph.completeEquipartiteGraph 2 m).adjEigenvalues
      ⟨1, by simp; omega⟩ = 0 := by
  have h1 : 1 ≤ m := by omega
  have hspec := SimpleGraph.adjEigenvalues_completeEquipartiteGraph_two h1
    ⟨1, by simp; omega⟩
  have hle : 1 ≤ 2 * (m - 1) := by omega
  simp [hspec, hle]

/-- Disjoint union of `k` cliques of size `d + 1`, giving a `d`-regular graph on `k * (d + 1)`
vertices. -/
def disjointCliqueGraph (k d : ℕ) : SimpleGraph (Fin k × Fin (d + 1)) where
  Adj u v := u.1 = v.1 ∧ u.2 ≠ v.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

/-- Definitional unfolding of `disjointCliqueGraph`. -/
theorem disjointCliqueGraph_def (k d : ℕ) :
    disjointCliqueGraph k d =
      { Adj := fun u v ↦ u.1 = v.1 ∧ u.2 ≠ v.2
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.2 rfl⟩ } :=
  rfl

/-- Decidability of adjacency in `disjointCliqueGraph k d`. -/
instance instDecidableRelDisjointCliqueGraphAdj (k d : ℕ) :
    DecidableRel (disjointCliqueGraph k d).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 = v.1 ∧ u.2 ≠ v.2))

/-- `disjointCliqueGraph k d` is `d`-regular on `k * (d + 1)` vertices. -/
theorem disjointCliqueGraph_isRegularOfDegree (k d : ℕ) :
    (disjointCliqueGraph k d).IsRegularOfDegree d := by
  intro v
  rw [SimpleGraph.degree]
  have hfilt : (disjointCliqueGraph k d).neighborFinset v =
      ({v.1} : Finset (Fin k)) ×ˢ (Finset.univ.erase v.2) := by
    ext w
    rcases v with ⟨v1, v2⟩
    rcases w with ⟨w1, w2⟩
    rw [SimpleGraph.mem_neighborFinset]
    simp [disjointCliqueGraph_def, eq_comm]
    tauto
  rw [hfilt, Finset.card_product, Finset.card_singleton,
    Finset.card_erase_of_mem (Finset.mem_univ v.2), Finset.card_univ, Fintype.card_fin]
  omega

/-- Joint satisfiability witness in Regime 1 (`1 ≤ d ≤ n^{2/3}`): `2` disjoint cliques of size `5`
(`n = 10`, `d = 4 ≤ 10^{2/3}`). -/
theorem regime_one_witness :
    let G := disjointCliqueGraph 2 4
    G.IsRegularOfDegree 4 ∧ 2 ≤ Fintype.card (Fin 2 × Fin 5) ∧
      1 ≤ 4 ∧ (4 : ℝ) ≤ (Fintype.card (Fin 2 × Fin 5) : ℝ) ^ ((2 : ℝ) / 3) := by
  refine ⟨disjointCliqueGraph_isRegularOfDegree 2 4, by simp, by omega, ?_⟩
  have hcard : (Fintype.card (Fin 2 × Fin 5) : ℝ) = 10 := by norm_num
  rw [hcard]
  have h4 : (4 : ℝ) ^ 3 ≤ (10 : ℝ) ^ 2 := by norm_num
  have hr := Real.rpow_le_rpow (by positivity) h4 (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [← Real.rpow_natCast (4 : ℝ) 3, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast (10 : ℝ) 2, ← Real.rpow_mul (by norm_num)] at hr
  norm_num at hr
  exact hr

/-- Joint satisfiability witness in Regime 2 (`n^{2/3} < d ≤ n^{3/4}`): `3` disjoint cliques of
size `29` (`n = 87`, `d = 28`). -/
theorem regime_two_witness :
    let G := disjointCliqueGraph 3 28
    G.IsRegularOfDegree 28 ∧ 2 ≤ Fintype.card (Fin 3 × Fin 29) ∧
      (Fintype.card (Fin 3 × Fin 29) : ℝ) ^ ((2 : ℝ) / 3) < 28 ∧
      (28 : ℝ) ≤ (Fintype.card (Fin 3 × Fin 29) : ℝ) ^ ((3 : ℝ) / 4) := by
  refine ⟨disjointCliqueGraph_isRegularOfDegree 3 28, by simp, ?_, ?_⟩
  · have hcard : (Fintype.card (Fin 3 × Fin 29) : ℝ) = 87 := by norm_num
    rw [hcard]
    have hlt : (87 : ℝ) ^ 2 < (28 : ℝ) ^ 3 := by norm_num
    have hr := Real.rpow_lt_rpow (by positivity) hlt (by norm_num : (0 : ℝ) < 1 / 3)
    rw [← Real.rpow_natCast (87 : ℝ) 2, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (28 : ℝ) 3, ← Real.rpow_mul (by norm_num)] at hr
    norm_num at hr
    exact hr
  · have hcard : (Fintype.card (Fin 3 × Fin 29) : ℝ) = 87 := by norm_num
    rw [hcard]
    have hle : (28 : ℝ) ^ 4 ≤ (87 : ℝ) ^ 3 := by norm_num
    have hr := Real.rpow_le_rpow (by positivity) hle (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast (28 : ℝ) 4, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (87 : ℝ) 3, ← Real.rpow_mul (by norm_num)] at hr
    norm_num at hr
    exact hr

/-- Joint satisfiability witness in Regime 3 (`n^{3/4} < d ≤ (1/2 - ε) n`): `3` disjoint cliques of
size `101` (`n = 303`, `d = 100`, `ε = 1 / 10`). -/
theorem regime_three_witness :
    let G := disjointCliqueGraph 3 100
    G.IsRegularOfDegree 100 ∧ 2 ≤ Fintype.card (Fin 3 × Fin 101) ∧
      (0 : ℝ) < 1 / 10 ∧
      (Fintype.card (Fin 3 × Fin 101) : ℝ) ^ ((3 : ℝ) / 4) < 100 ∧
      (100 : ℝ) ≤ (1 / 2 - (1 : ℝ) / 10) * Fintype.card (Fin 3 × Fin 101) := by
  refine ⟨disjointCliqueGraph_isRegularOfDegree 3 100, by simp, by norm_num, ?_, ?_⟩
  · have hcard : (Fintype.card (Fin 3 × Fin 101) : ℝ) = 303 := by norm_num
    rw [hcard]
    have hlt : (303 : ℝ) ^ 3 < (100 : ℝ) ^ 4 := by norm_num
    have hr := Real.rpow_lt_rpow (by positivity) hlt (by norm_num : (0 : ℝ) < 1 / 4)
    rw [← Real.rpow_natCast (303 : ℝ) 3, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (100 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at hr
    norm_num at hr
    exact hr
  · have hcard : (Fintype.card (Fin 3 × Fin 101) : ℝ) = 303 := by norm_num
    rw [hcard]
    norm_num

end SharpnessAndWitnesses

end Papers.arxiv_2311_07629
