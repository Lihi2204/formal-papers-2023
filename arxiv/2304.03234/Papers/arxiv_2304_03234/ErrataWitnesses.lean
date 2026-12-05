module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jop Briët, Davi Castro-Silva, "On the
   Threshold for Szemerédi's Theorem with Random Differences", arXiv:2304.03234 (v2),
   https://arxiv.org/abs/2304.03234v2, DOI: https://doi.org/10.37236/12415. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph
public import PaperLib.Probability.Concentration.HypergraphPolynomial.Basic
public import PaperLib.Probability.Concentration.HypergraphPolynomial.UniformSubset
public import Papers.arxiv_2304_03234.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.ZMod.Basic

import PaperLib.Combinatorics.Additive.CoprimeProgressionRemoval
import PaperLib.Probability.RandomMatrix.RademacherKhintchine
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Errata Counterexample Witnesses for `arXiv:2304.03234v2`

Formal counterexamples proved under standard Lean axioms for four statement discrepancies identified
in the compiled TeX source (`random_szemeredi.tex`,
`arXiv:2304.03234v2`):

1. **Noncommutative Khintchine at `d = 1`** (`thm_Khintchine_card_one_counterexample`): for
   `1 × 1` matrices (`A 0 = 1`), `log (card (Fin 1)) = 0` so the `10 * √(log d)` upper bound
   vanishes while the Rademacher average equals `1`.
2. **Kim–Vu polynomial concentration exponent `λ^(k - 1/2)`**
   (`kimVu_rpow_sub_half_counterexample_k1`, `kimVu_rpow_sub_half_counterexample_k2`): explicit
   multi-hypergraph counterexamples refuting the stated exponent `k - 1/2` for both `k = 1`
   (exponent `1/2`, via `r` disjoint singleton edges at `p = 1/r`) and `k = 2` (exponent `3/2`,
   via all `r^2` vertex pairs at `p = 1/r` with `r = t^6`).
3. **Uniform-subset vs. Bernoulli expectation factor `1/2`**
   (`prop_set_bern_half_counterexample`): refutation of the `1/2` factor on monotone nonnegative
   observables (where the valid factor is `2`).
4. **Main theorem small-group edge cases** (`thm_main_card_one_counterexample`,
   `thm_main_nontrivial_zmod_three_counterexample`): failure of the `(log |G|)^(2t+3)` bound at
   `|G| = 1` (`ZMod 1`, where `m^* = 1` and `log 1 = 0`) and non-existence of nontrivially
   `(2, 2/3)`-intersective subsets in `ZMod 3` (where `gcd(3, 2!) = 1` and `A = {0, 1}` contains
   no nonzero-difference `3`-AP).

## Main declarations

* `thm_Khintchine_card_one_counterexample`
* `kimVu_rpow_sub_half_counterexample_k1`
* `kimVu_rpow_sub_half_counterexample_k2`
* `prop_set_bern_half_counterexample`
* `thm_main_card_one_counterexample`
* `thm_main_nontrivial_zmod_three_counterexample`

## Source correspondence

* Jop Briët and Davi Castro-Silva, *On the Threshold for Szemerédi's Theorem with Random
  Differences*, `arXiv:2304.03234v2` (`random_szemeredi.tex`):
  * Lines 402–408 (noncommutative Khintchine bound): `thm_Khintchine_card_one_counterexample`.
  * Lines 441–448 (Kim–Vu polynomial concentration bound):
    `kimVu_rpow_sub_half_counterexample_k1`, `kimVu_rpow_sub_half_counterexample_k2`.
  * Lines 452–458 (uniform subset vs. Bernoulli expectation bound):
    `prop_set_bern_half_counterexample`.
  * Lines 271–277 (main intersectivity critical-size bound):
    `thm_main_card_one_counterexample`, `thm_main_nontrivial_zmod_three_counterexample`.

## Formalization Notes

All declarations in this module witness the four compiled-source discrepancies summarized above and
documented in `README.md#formalization-notes`.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.L2Operator

namespace Papers.arxiv_2304_03234

/-! ### 1. Noncommutative Khintchine at `d = 1` -/

/-- Counterexample to the `10 * √(log d)` noncommutative Khintchine bound at `d = 1`: taking
`n = 1`, `d = 1`, and `A 0 = 1 : Matrix (Fin 1) (Fin 1) ℝ`, the Rademacher average equals `1` while
the right-hand side vanishes because `log 1 = 0`. -/
theorem thm_Khintchine_card_one_counterexample :
    let A : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    ((2 : ℝ) ^ Fintype.card (Fin 1))⁻¹ *
        ∑ σ : Fin 1 → Bool, ‖∑ i : Fin 1, (if σ i then (1 : ℝ) else -1) • A i‖ = 1 ∧
      10 * Real.sqrt (Real.log (Fintype.card (Fin 1) : ℝ)) *
          Real.sqrt (∑ i : Fin 1, ‖A i‖ ^ 2) = 0 ∧
      ¬ (((2 : ℝ) ^ Fintype.card (Fin 1))⁻¹ *
          ∑ σ : Fin 1 → Bool, ‖∑ i : Fin 1, (if σ i then (1 : ℝ) else -1) • A i‖ ≤
        10 * Real.sqrt (Real.log (Fintype.card (Fin 1) : ℝ)) *
          Real.sqrt (∑ i : Fin 1, ‖A i‖ ^ 2)) :=
  Matrix.not_rademacher_khintchine_card_one

/-! ### 2. Kim–Vu Exponent `λ^(k - 1/2)` at `k = 1` and `k = 2` -/

private lemma bernoulliPi_all_ones_measureReal {r : ℕ} (p : unitInterval) :
    (Measure.pi fun _ : Fin r ↦ Ber((1 : ℕ), 0, p)).real {fun _ : Fin r ↦ (1 : ℕ)} =
      (p : ℝ) ^ r := by
  have hsing : ({fun _ : Fin r ↦ (1 : ℕ)} : Set (Fin r → ℕ)) =
      Set.univ.pi (fun _ ↦ ({1} : Set ℕ)) := by
    ext x
    simp [Set.mem_pi, funext_iff]
  rw [hsing, measureReal_def, Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_fin]
  have h1 : (Ber((1 : ℕ), 0, p) ({1} : Set ℕ)).toReal = (p : ℝ) := by
    rw [← measureReal_def, bernoulliMeasure_real_apply_of_mem_of_notMem p
      (measurableSet_singleton 1) rfl (by simp)]
  rw [ENNReal.toReal_pow, h1]

private lemma inv_nat_pow_eq_exp {r : ℕ} (hr : 0 < r) :
    ((1 / (r : ℝ)) ^ r : ℝ) = Real.exp (-(r : ℝ) * Real.log r) := by
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  rw [one_div, inv_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos hr0, ← Real.exp_neg]
  congr 1
  ring

/-- Counterexample to the literal Kim–Vu exponent `λ^(k - 1/2)` at `k = 1`: for any `C, C' > 0`,
the `r`-edge `1`-uniform hypergraph on `Fin r` (`inc i = {i}`, `w ≡ 1`) at `p = 1 / r` with
`r = s ^ 2` sufficiently large and `lam = ((r - 2) / C) ^ 2` violates the `lam ^ (1 - 1/2)` tail
bound. -/
theorem kimVu_rpow_sub_half_counterexample_k1 {C C' : ℝ} (hC : 0 < C) (hC' : 0 < C') :
    ¬ ∀ {V E : Type} [Fintype V] [DecidableEq V]
      (H : MultiHypergraph V E) (w : E → ℝ),
      (∀ e ∈ H.edges, 0 ≤ w e) → (∀ e ∈ H.edges, #(H.inc e) ≤ 1) →
      ∀ (p : unitInterval) {lam : ℝ}, 1 < lam →
      (Measure.pi fun _ : V ↦ Ber((1 : ℕ), 0, p)).real
        {x | C * lam ^ ((1 : ℝ) - 1 / 2) * Real.sqrt (maxPolyExp H w p * maxDerivExp H w p) <
          |hypergraphPoly H w (fun v ↦ (x v : ℝ)) - hypergraphPolyPartialExp H w p ∅|} ≤
        C' * Real.exp (-lam + ((1 : ℝ) - 1) * Real.log #(H.verts)) := by
  intro hbad
  let M : ℕ := Nat.ceil (8 * C ^ 2 + 4 * C ^ 2 * Real.log (max 1 C') + C + 4)
  let s : ℕ := max 3 M
  let r : ℕ := s ^ 2
  have hs3 : (3 : ℝ) ≤ s := by exact_mod_cast le_max_left 3 M
  have hsM : 8 * C ^ 2 + 4 * C ^ 2 * Real.log (max 1 C') + C + 4 ≤ s :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 3 M)
  have hr_eq : (r : ℝ) = (s : ℝ) ^ 2 := by push_cast [r]; rfl
  have hr9 : 9 ≤ r := by
    have : 3 ≤ s := le_max_left 3 M
    dsimp [r]
    nlinarith
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hlog_r : Real.log r ≤ 2 * (s : ℝ) := by
    rw [hr_eq, Real.log_pow]
    have hls : Real.log s ≤ (s : ℝ) - 1 := Real.log_le_sub_one_of_pos (by linarith)
    push_cast
    linarith
  have hlog_m : 0 ≤ Real.log (max 1 C') := Real.log_nonneg (le_max_left _ _)
  have hC_lt : C + 2 < (r : ℝ) := by
    have hCs : C + 4 ≤ (s : ℝ) := by
      have h1 : 0 ≤ 8 * C ^ 2 := by positivity
      have h2 : 0 ≤ 4 * C ^ 2 * Real.log (max 1 C') := by positivity
      linarith
    rw [hr_eq]
    nlinarith
  let lam : ℝ := (((r : ℝ) - 2) / C) ^ 2
  have hlam_base : 1 < ((r : ℝ) - 2) / C := (one_lt_div hC).mpr (by linarith)
  have hlam : 1 < lam := by
    dsimp [lam]
    nlinarith
  have hlam_rpow : lam ^ ((1 : ℝ) - 1 / 2) = ((r : ℝ) - 2) / C := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    dsimp [lam]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hr_exp : (r : ℝ) * Real.log r + Real.log (max 1 C') < lam := by
    have h1 : (r : ℝ) * Real.log r ≤ 2 * (s : ℝ) ^ 3 := by
      calc (r : ℝ) * Real.log r ≤ (r : ℝ) * (2 * (s : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_r hr0.le
        _ = 2 * (s : ℝ) ^ 3 := by rw [hr_eq]; ring
    have hs3_ge1 : (1 : ℝ) ≤ (s : ℝ) ^ 3 := by nlinarith
    have hlog_mul : Real.log (max 1 C') ≤ Real.log (max 1 C') * (s : ℝ) ^ 3 :=
      le_mul_of_one_le_right hlog_m hs3_ge1
    have h2 : 4 * C ^ 2 * ((r : ℝ) * Real.log r + Real.log (max 1 C')) < (r : ℝ) ^ 2 := by
      calc 4 * C ^ 2 * ((r : ℝ) * Real.log r + Real.log (max 1 C'))
          ≤ 4 * C ^ 2 * (2 * (s : ℝ) ^ 3 + Real.log (max 1 C') * (s : ℝ) ^ 3) := by gcongr
        _ = (8 * C ^ 2 + 4 * C ^ 2 * Real.log (max 1 C')) * (s : ℝ) ^ 3 := by ring
        _ < (s : ℝ) * (s : ℝ) ^ 3 := by
            apply mul_lt_mul_of_pos_right _ (by positivity)
            linarith
        _ = (r : ℝ) ^ 2 := by rw [hr_eq]; ring
    have hdiv : (r : ℝ) * Real.log r + Real.log (max 1 C') < (r : ℝ) ^ 2 / (4 * C ^ 2) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hhalf_le : (r : ℝ) / (2 * C) ≤ ((r : ℝ) - 2) / C := by
      rw [div_le_div_iff₀ (by positivity) hC]
      have : (9 : ℝ) ≤ r := by exact_mod_cast hr9
      nlinarith
    have hsq_le : (r : ℝ) ^ 2 / (4 * C ^ 2) ≤ lam := by
      have hsq := pow_le_pow_left₀ (by positivity) hhalf_le 2
      have hlhs : ((r : ℝ) / (2 * C)) ^ 2 = (r : ℝ) ^ 2 / (4 * C ^ 2) := by ring
      rwa [hlhs] at hsq
    exact lt_of_lt_of_le hdiv hsq_le
  let H : MultiHypergraph (Fin r) (Fin r) :=
    { verts := Finset.univ
      edges := Finset.univ
      inc := fun i ↦ {i}
      inc_subset_verts := fun _ _ ↦ Finset.subset_univ _
      inc_eq_empty_of_notMem := fun _ h ↦ absurd (Finset.mem_univ _) h }
  let w : Fin r → ℝ := fun _ ↦ 1
  let p : unitInterval := ⟨1 / (r : ℝ), by positivity,
    div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ r)) hr0.le⟩
  have hw : ∀ e ∈ H.edges, 0 ≤ w e := fun _ _ ↦ zero_le_one
  have hk : ∀ e ∈ H.edges, #(H.inc e) ≤ 1 := fun e _ ↦ by
    simp [H]
  have hpart0 : hypergraphPolyPartialExp H w p ∅ = 1 := by
    rw [hypergraphPolyPartialExp_def, Finset.filter_true_of_mem (fun _ _ ↦ Finset.empty_subset _)]
    simp only [H, w, p, Finset.sdiff_empty, Finset.card_singleton, pow_one, one_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hr0.ne']
  have hpart_le : ∀ A : Finset (Fin r), hypergraphPolyPartialExp H w p A ≤ 1 := fun A ↦ by
    by_cases hA0 : A = ∅
    · subst hA0; exact hpart0.le
    · have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA0
      rcases Nat.lt_trichotomy #A 1 with h0 | h1 | h2
      · exact absurd (Finset.card_pos.mpr hAne) (by omega)
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
        have hfilt : H.edges.filter (fun e ↦ ({v} : Finset (Fin r)) ⊆ H.inc e) = {v} := by
          ext e
          simp [H, eq_comm]
        rw [hypergraphPolyPartialExp_def, hfilt, Finset.sum_singleton]
        simp [H, w]
      · have hfilt : H.edges.filter (fun e ↦ A ⊆ H.inc e) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          have hle := Finset.card_le_card (Finset.mem_filter.mp he).2
          have hcard1 : #(H.inc e) = 1 := by simp [H]
          omega
        rw [hypergraphPolyPartialExp_def, hfilt, Finset.sum_empty]
        norm_num
  have hμ_le : maxPolyExp H w p ≤ 1 := by
    rw [maxPolyExp_def]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [maxPartialExp_def]
    split_ifs
    · exact Finset.sup'_le _ _ fun A _ ↦ hpart_le A
    · norm_num
  have hμ'_le : maxDerivExp H w p ≤ 1 := (maxDerivExp_le_maxPolyExp p hw).trans hμ_le
  have hsqrt_le : Real.sqrt (maxPolyExp H w p * maxDerivExp H w p) ≤ 1 := by
    calc Real.sqrt (maxPolyExp H w p * maxDerivExp H w p) ≤ Real.sqrt (1 * 1) :=
          Real.sqrt_le_sqrt (mul_le_mul hμ_le hμ'_le (maxDerivExp_nonneg p hw) zero_le_one)
      _ = 1 := by norm_num
  have hres := hbad H w hw hk p hlam
  have hsub : ({fun _ : Fin r ↦ (1 : ℕ)} : Set (Fin r → ℕ)) ⊆
      {x : Fin r → ℕ | C * lam ^ ((1 : ℝ) - 1 / 2) *
        Real.sqrt (maxPolyExp H w p * maxDerivExp H w p) <
          |hypergraphPoly H w (fun v ↦ (x v : ℝ)) - hypergraphPolyPartialExp H w p ∅|} := by
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    rw [Set.mem_ofPred_eq]
    have hf1 : hypergraphPoly H w (fun _ ↦ ((1 : ℕ) : ℝ)) = (r : ℝ) := by
      rw [hypergraphPoly_def]
      simp [H, w]
    have hthr : C * lam ^ ((1 : ℝ) - 1 / 2) *
        Real.sqrt (maxPolyExp H w p * maxDerivExp H w p) ≤ (r : ℝ) - 2 := by
      rw [hlam_rpow]
      calc C * (((r : ℝ) - 2) / C) * Real.sqrt (maxPolyExp H w p * maxDerivExp H w p)
          ≤ C * (((r : ℝ) - 2) / C) * 1 :=
            mul_le_mul_of_nonneg_left hsqrt_le (mul_nonneg hC.le (by linarith))
        _ = (r : ℝ) - 2 := by field_simp [hC.ne']
    have hgt : (r : ℝ) - 2 < |hypergraphPoly H w (fun _ ↦ ((1 : ℕ) : ℝ)) -
        hypergraphPolyPartialExp H w p ∅| := by
      rw [hf1, hpart0]
      exact (by linarith : (r : ℝ) - 2 < (r : ℝ) - 1).trans_le (le_abs_self _)
    exact lt_of_le_of_lt hthr hgt
  have hLHS_eq : (Measure.pi fun _ : Fin r ↦ Ber((1 : ℕ), 0, p)).real
      {fun _ : Fin r ↦ (1 : ℕ)} = Real.exp (-(r : ℝ) * Real.log r) := by
    rw [bernoulliPi_all_ones_measureReal p]
    exact inv_nat_pow_eq_exp (by omega)
  have hle := (measureReal_mono hsub).trans hres
  rw [hLHS_eq, show ((1 : ℝ) - 1) = 0 by norm_num, zero_mul, add_zero] at hle
  have hcontr : C' * Real.exp (-lam) < Real.exp (-(r : ℝ) * Real.log r) := by
    have hC'_le : C' ≤ Real.exp (Real.log (max 1 C')) := by
      rw [Real.exp_log (lt_of_lt_of_le hC' (le_max_right 1 C'))]
      exact le_max_right _ _
    calc C' * Real.exp (-lam)
        ≤ Real.exp (Real.log (max 1 C')) * Real.exp (-lam) :=
          mul_le_mul_of_nonneg_right hC'_le (Real.exp_pos _).le
      _ = Real.exp (Real.log (max 1 C') - lam) := by rw [← Real.exp_add]; ring_nf
      _ < Real.exp (-(r : ℝ) * Real.log r) := Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- Counterexample to the literal Kim–Vu exponent `λ^(k - 1/2)` at `k = 2`: for any `C, C' > 0`,
taking `r = t ^ 6` sufficiently large, the `r^2`-edge multi-hypergraph on `Fin r` with `inc (i, j)
= {i, j}`, `w ≡ 1`, `p = 1 / r`, and `lam = ((r^2 - 3) / (3 * C)) ^ (2 / 3)` violates the
`lam ^ (2 - 1/2)` tail bound. -/
theorem kimVu_rpow_sub_half_counterexample_k2 {C C' : ℝ} (hC : 0 < C) (hC' : 0 < C') :
    ¬ ∀ {V E : Type} [Fintype V] [DecidableEq V]
      (H : MultiHypergraph V E) (w : E → ℝ),
      (∀ e ∈ H.edges, 0 ≤ w e) → (∀ e ∈ H.edges, #(H.inc e) ≤ 2) →
      ∀ (p : unitInterval) {lam : ℝ}, 1 < lam →
      (Measure.pi fun _ : V ↦ Ber((1 : ℕ), 0, p)).real
        {x | C * lam ^ ((2 : ℝ) - 1 / 2) * Real.sqrt (maxPolyExp H w p * maxDerivExp H w p) <
          |hypergraphPoly H w (fun v ↦ (x v : ℝ)) - hypergraphPolyPartialExp H w p ∅|} ≤
        C' * Real.exp (-lam + ((2 : ℝ) - 1) * Real.log #(H.verts)) := by
  intro hbad
  let D : ℝ := max 1 (6 * C)
  have hD1 : 1 ≤ D := le_max_left _ _
  have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  have h6CD : 6 * C ≤ D := le_max_right _ _
  have hlog_m : 0 ≤ Real.log (max 1 C') := Real.log_nonneg (le_max_left _ _)
  let M : ℕ := Nat.ceil (D * (12 + Real.log (max 1 C')) + 1)
  let t : ℕ := max 2 M
  let r : ℕ := t ^ 6
  have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast le_max_left 2 M
  have htM : D * (12 + Real.log (max 1 C')) + 1 ≤ t :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 M)
  have hr_eq : (r : ℝ) = (t : ℝ) ^ 6 := by push_cast [r]; rfl
  have hr64 : 64 ≤ r := by
    have : 2 ≤ t := le_max_left 2 M
    dsimp [r]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℕ) ≤ 2) this 6]
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hlog_r : Real.log r ≤ 6 * (t : ℝ) := by
    rw [hr_eq, Real.log_pow]
    have hlt : Real.log t ≤ (t : ℝ) - 1 := Real.log_le_sub_one_of_pos (by linarith)
    push_cast
    linarith
  have hbase_gt : 1 < ((r : ℝ) ^ 2 - 3) / (3 * C) := by
    rw [one_lt_div (by positivity)]
    have h6Ct : 6 * C < (t : ℝ) := by
      have : 6 * C ≤ D * (12 + Real.log (max 1 C')) := by nlinarith
      linarith
    have ht_le_r2 : 2048 * (t : ℝ) ≤ (r : ℝ) ^ 2 := by
      rw [hr_eq]
      have ht11 : (2048 : ℝ) ≤ (t : ℝ) ^ 11 := by
        have h211 : (2 : ℝ) ^ 11 = 2048 := by norm_num
        rw [← h211]
        exact pow_le_pow_left₀ (by norm_num) ht2 11
      calc 2048 * (t : ℝ) ≤ (t : ℝ) ^ 11 * (t : ℝ) := mul_le_mul_of_nonneg_right ht11 (by linarith)
        _ = ((t : ℝ) ^ 6) ^ 2 := by ring
    nlinarith
  let lam : ℝ := (((r : ℝ) ^ 2 - 3) / (3 * C)) ^ ((2 : ℝ) / 3)
  have hlam : 1 < lam := Real.one_lt_rpow hbase_gt (by norm_num)
  have hlam_rpow : lam ^ ((2 : ℝ) - 1 / 2) = ((r : ℝ) ^ 2 - 3) / (3 * C) := by
    dsimp [lam]
    rw [← Real.rpow_mul (by linarith)]
    norm_num
  have hlam_ge : (t : ℝ) ^ 8 / D ≤ lam := by
    have hr2_ge6 : (6 : ℝ) ≤ (r : ℝ) ^ 2 := by
      have : (64 : ℝ) ≤ r := by exact_mod_cast hr64
      nlinarith
    have hfrac_le : (t : ℝ) ^ 12 / D ≤ ((r : ℝ) ^ 2 - 3) / (3 * C) := by
      have h1 : (t : ℝ) ^ 12 / D ≤ (r : ℝ) ^ 2 / (6 * C) := by
        rw [hr_eq, show ((t : ℝ) ^ 6) ^ 2 = (t : ℝ) ^ 12 by ring]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) h6CD
      have h2 : (r : ℝ) ^ 2 / (6 * C) ≤ ((r : ℝ) ^ 2 - 3) / (3 * C) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact h1.trans h2
    have hrpow_le : ((t : ℝ) ^ 12 / D) ^ ((2 : ℝ) / 3) ≤ lam :=
      Real.rpow_le_rpow (by positivity) hfrac_le (by norm_num)
    have hsplit : ((t : ℝ) ^ 12 / D) ^ ((2 : ℝ) / 3) = (t : ℝ) ^ 8 / D ^ ((2 : ℝ) / 3) := by
      rw [Real.div_rpow (by positivity) hD0.le]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    have hD_le : D ^ ((2 : ℝ) / 3) ≤ D := by
      simpa [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num : (2 : ℝ) / 3 ≤ 1)
    have hdiv_le : (t : ℝ) ^ 8 / D ≤ (t : ℝ) ^ 8 / D ^ ((2 : ℝ) / 3) :=
      div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hD0 _) hD_le
    exact hdiv_le.trans (hsplit ▸ hrpow_le)
  have hr_exp : (r : ℝ) * Real.log r + Real.log (max 1 C') + Real.log r < lam := by
    have ht7_ge1 : (1 : ℝ) ≤ (t : ℝ) ^ 7 := by
      have : (1 : ℝ) ≤ (t : ℝ) := by linarith
      exact one_le_pow₀ this
    have ht_le_t7 : (t : ℝ) ≤ (t : ℝ) ^ 7 := by
      have : (1 : ℝ) ≤ (t : ℝ) ^ 6 := one_le_pow₀ (by linarith)
      nlinarith
    have h1 : (r : ℝ) * Real.log r ≤ 6 * (t : ℝ) ^ 7 := by
      calc (r : ℝ) * Real.log r ≤ (r : ℝ) * (6 * (t : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_r hr0.le
        _ = 6 * (t : ℝ) ^ 7 := by rw [hr_eq]; ring
    have h2 : Real.log r ≤ 6 * (t : ℝ) ^ 7 := by linarith
    have h3 : Real.log (max 1 C') ≤ Real.log (max 1 C') * (t : ℝ) ^ 7 :=
      le_mul_of_one_le_right hlog_m ht7_ge1
    have h4 : (12 + Real.log (max 1 C')) * (t : ℝ) ^ 7 < (t : ℝ) ^ 8 / D := by
      rw [lt_div_iff₀ hD0]
      have hmul : D * (12 + Real.log (max 1 C')) < (t : ℝ) := by linarith
      calc (12 + Real.log (max 1 C')) * (t : ℝ) ^ 7 * D
          = (D * (12 + Real.log (max 1 C'))) * (t : ℝ) ^ 7 := by ring
        _ < (t : ℝ) * (t : ℝ) ^ 7 := mul_lt_mul_of_pos_right hmul (by positivity)
        _ = (t : ℝ) ^ 8 := by ring
    linarith
  let H : MultiHypergraph (Fin r) (Fin r × Fin r) :=
    { verts := Finset.univ
      edges := Finset.univ
      inc := fun ij ↦ {ij.1, ij.2}
      inc_subset_verts := fun _ _ ↦ Finset.subset_univ _
      inc_eq_empty_of_notMem := fun _ h ↦ absurd (Finset.mem_univ _) h }
  let w : Fin r × Fin r → ℝ := fun _ ↦ 1
  let p : unitInterval := ⟨1 / (r : ℝ), by positivity,
    div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ r)) hr0.le⟩
  have hw : ∀ e ∈ H.edges, 0 ≤ w e := fun _ _ ↦ zero_le_one
  have hk : ∀ e ∈ H.edges, #(H.inc e) ≤ 2 := fun e _ ↦
    (Finset.card_insert_le _ _).trans (by simp)
  have hpart0_le : hypergraphPolyPartialExp H w p ∅ ≤ 2 := by
    rw [hypergraphPolyPartialExp_def, Finset.filter_true_of_mem (fun _ _ ↦ Finset.empty_subset _),
      Fintype.sum_prod_type]
    calc ∑ i : Fin r, ∑ j : Fin r, w (i, j) * (p : ℝ) ^ #(H.inc (i, j) \ ∅)
        ≤ ∑ i : Fin r, ∑ j : Fin r, ((if i = j then (p : ℝ) else 0) + (p : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          dsimp [w, H]
          rw [Finset.sdiff_empty, one_mul]
          by_cases hij : i = j
          · subst hij
            simp only [Finset.mem_singleton, Finset.insert_eq_of_mem, Finset.card_singleton,
              pow_one, ↓reduceIte, le_add_iff_nonneg_right]
            positivity
          · rw [Finset.card_pair hij, ite_eq_right hij, zero_add]
      _ = (r : ℝ) * (p : ℝ) + (r : ℝ) ^ 2 * (p : ℝ) ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
            Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          ring
      _ = 2 := by
          have hp_eq : (p : ℝ) = 1 / (r : ℝ) := rfl
          rw [hp_eq]
          field_simp [hr0.ne']
          norm_num
  have hpart_le : ∀ A : Finset (Fin r), hypergraphPolyPartialExp H w p A ≤ 3 := fun A ↦ by
    by_cases hA0 : A = ∅
    · subst hA0; linarith
    · rw [hypergraphPolyPartialExp_def]
      have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA0
      rcases Nat.lt_trichotomy #A 2 with h1 | h2 | h3
      · have hcard1 : #A = 1 := by
          have := Finset.card_pos.mpr hAne
          omega
        obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard1
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        calc ∑ i : Fin r, ∑ j : Fin r,
              (if {v} ⊆ H.inc (i, j) then w (i, j) * (p : ℝ) ^ #(H.inc (i, j) \ {v}) else 0)
            ≤ ∑ i : Fin r, ∑ j : Fin r,
                ((if i = v ∧ j = v then (1 : ℝ) else 0) +
                  (if i = v then (p : ℝ) else 0) + (if j = v then (p : ℝ) else 0)) := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              dsimp [w, H]
              by_cases hiv : i = v <;> by_cases hjv : j = v
              · simp [hiv, hjv]
                linarith [unitInterval.nonneg p]
              · have hs : ({v, j} : Finset (Fin r)) \ {v} = {j} := by
                  ext u
                  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                  exact ⟨fun ⟨h, hn⟩ ↦ h.resolve_left hn, fun h ↦ ⟨Or.inr h, h ▸ hjv⟩⟩
                rw [hiv, ite_eq_left (by simp), one_mul, hs, Finset.card_singleton, pow_one]
                simp [hjv]
              · have hs : ({i, v} : Finset (Fin r)) \ {v} = {i} := by
                  ext u
                  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                  exact ⟨fun ⟨h, hn⟩ ↦ h.resolve_right hn, fun h ↦ ⟨Or.inl h, h ▸ hiv⟩⟩
                rw [hjv, ite_eq_left (by simp), one_mul, hs, Finset.card_singleton, pow_one]
                simp [hiv]
              · have hns : ¬ ({v} ⊆ ({i, j} : Finset (Fin r))) := by
                  simp [Finset.singleton_subset_iff, Ne.symm hiv, Ne.symm hjv]
                rw [ite_eq_right hns]
                simp [hiv, hjv]
          _ = 1 + (r : ℝ) * (p : ℝ) + (r : ℝ) * (p : ℝ) := by
              simp_rw [Finset.sum_add_distrib]
              have hdiag : ∑ i : Fin r, ∑ j : Fin r,
                  (if i = v ∧ j = v then (1 : ℝ) else 0) = 1 := by
                have h1 : ∀ i : Fin r, (∑ j : Fin r, if i = v ∧ j = v then (1 : ℝ) else 0) =
                    if i = v then 1 else 0 := fun i ↦ by by_cases hi : i = v <;> simp [hi]
                simp [h1]
              have hr2 : ∑ i : Fin r, ∑ _j : Fin r, (if i = v then (p : ℝ) else 0) =
                  (r : ℝ) * (p : ℝ) := by
                have hrow : ∀ i : Fin r, ∑ _j : Fin r, (if i = v then (p : ℝ) else 0) =
                    if i = v then (r : ℝ) * (p : ℝ) else 0 := fun i ↦ by
                  by_cases hi : i = v <;> simp [hi]
                simp [hrow]
              have hr3 : ∑ _i : Fin r, ∑ j : Fin r, (if j = v then (p : ℝ) else 0) =
                  (r : ℝ) * (p : ℝ) := by
                simp
              rw [hdiag, hr2, hr3]
          _ ≤ 3 := by
              have hp_eq : (p : ℝ) = 1 / (r : ℝ) := rfl
              rw [hp_eq]
              field_simp [hr0.ne']
              norm_num
      · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp h2
        have hsub : H.edges.filter (fun ij ↦ ({u, v} : Finset (Fin r)) ⊆ H.inc ij) ⊆
            {(u, v), (v, u)} := fun ij hij ↦ by
          have hinc := (Finset.mem_filter.mp hij).2
          have hu := hinc (Finset.mem_insert_self u {v})
          have hv := hinc (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
          simp only [H, Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact absurd rfl huv
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd rfl huv
        calc ∑ ij ∈ H.edges.filter (fun ij ↦ ({u, v} : Finset (Fin r)) ⊆ H.inc ij),
              w ij * (p : ℝ) ^ #(H.inc ij \ {u, v})
            ≤ ∑ _ij ∈ H.edges.filter (fun ij ↦ ({u, v} : Finset (Fin r)) ⊆ H.inc ij), (1 : ℝ) := by
              refine Finset.sum_le_sum fun _ _ ↦ ?_
              dsimp [w]
              rw [one_mul]
              exact pow_le_one₀ (unitInterval.nonneg p) (unitInterval.le_one p)
          _ ≤ (#({(u, v), (v, u)} : Finset (Fin r × Fin r)) : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
              exact_mod_cast Finset.card_le_card hsub
          _ ≤ 2 := by exact_mod_cast Finset.card_insert_le _ _
          _ ≤ 3 := by norm_num
      · have hempty : H.edges.filter (fun ij ↦ A ⊆ H.inc ij) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro ij hij
          have hle := Finset.card_le_card (Finset.mem_filter.mp hij).2
          have hpair : #(H.inc ij) ≤ 2 := hk ij (Finset.mem_univ ij)
          omega
        rw [hempty, Finset.sum_empty]
        norm_num
  have hμ_le : maxPolyExp H w p ≤ 3 := by
    rw [maxPolyExp_def]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [maxPartialExp_def]
    split_ifs
    · exact Finset.sup'_le _ _ fun A _ ↦ hpart_le A
    · norm_num
  have hμ'_le : maxDerivExp H w p ≤ 3 := (maxDerivExp_le_maxPolyExp p hw).trans hμ_le
  have hsqrt_le : Real.sqrt (maxPolyExp H w p * maxDerivExp H w p) ≤ 3 := by
    calc Real.sqrt (maxPolyExp H w p * maxDerivExp H w p) ≤ Real.sqrt (3 * 3) :=
          Real.sqrt_le_sqrt (mul_le_mul hμ_le hμ'_le (maxDerivExp_nonneg p hw) (by norm_num))
      _ = 3 := by rw [← sq, Real.sqrt_sq (by norm_num)]
  have hres := hbad H w hw hk p hlam
  have hsub : ({fun _ : Fin r ↦ (1 : ℕ)} : Set (Fin r → ℕ)) ⊆
      {x : Fin r → ℕ | C * lam ^ ((2 : ℝ) - 1 / 2) *
        Real.sqrt (maxPolyExp H w p * maxDerivExp H w p) <
          |hypergraphPoly H w (fun v ↦ (x v : ℝ)) - hypergraphPolyPartialExp H w p ∅|} := by
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    rw [Set.mem_ofPred_eq]
    have hf1 : hypergraphPoly H w (fun _ ↦ ((1 : ℕ) : ℝ)) = (r : ℝ) ^ 2 := by
      rw [hypergraphPoly_def]
      simp [H, w, sq]
    have hthr : C * lam ^ ((2 : ℝ) - 1 / 2) *
        Real.sqrt (maxPolyExp H w p * maxDerivExp H w p) ≤ (r : ℝ) ^ 2 - 3 := by
      have hr64_r : (64 : ℝ) ≤ r := by exact_mod_cast hr64
      rw [hlam_rpow]
      calc C * (((r : ℝ) ^ 2 - 3) / (3 * C)) *
              Real.sqrt (maxPolyExp H w p * maxDerivExp H w p)
          ≤ C * (((r : ℝ) ^ 2 - 3) / (3 * C)) * 3 :=
            mul_le_mul_of_nonneg_left hsqrt_le
              (mul_nonneg hC.le (div_nonneg (by nlinarith) (by positivity)))
        _ = (r : ℝ) ^ 2 - 3 := by field_simp [hC.ne']
    have hgt : (r : ℝ) ^ 2 - 3 < |hypergraphPoly H w (fun _ ↦ ((1 : ℕ) : ℝ)) -
        hypergraphPolyPartialExp H w p ∅| := by
      rw [hf1]
      exact (by linarith : (r : ℝ) ^ 2 - 3 <
        (r : ℝ) ^ 2 - hypergraphPolyPartialExp H w p ∅).trans_le (le_abs_self _)
    exact lt_of_le_of_lt hthr hgt
  have hLHS_eq : (Measure.pi fun _ : Fin r ↦ Ber((1 : ℕ), 0, p)).real
      {fun _ : Fin r ↦ (1 : ℕ)} = Real.exp (-(r : ℝ) * Real.log r) := by
    rw [bernoulliPi_all_ones_measureReal p]
    exact inv_nat_pow_eq_exp (by omega)
  have hle := (measureReal_mono hsub).trans hres
  rw [hLHS_eq] at hle
  have hcard : #(H.verts) = r := Finset.card_fin r
  rw [hcard, show ((2 : ℝ) - 1) = 1 by norm_num, one_mul] at hle
  have hcontr : C' * Real.exp (-lam + Real.log r) < Real.exp (-(r : ℝ) * Real.log r) := by
    have hC'_le : C' ≤ Real.exp (Real.log (max 1 C')) := by
      rw [Real.exp_log (lt_of_lt_of_le hC' (le_max_right 1 C'))]
      exact le_max_right _ _
    calc C' * Real.exp (-lam + Real.log r)
        ≤ Real.exp (Real.log (max 1 C')) * Real.exp (-lam + Real.log r) :=
          mul_le_mul_of_nonneg_right hC'_le (Real.exp_pos _).le
      _ = Real.exp (Real.log (max 1 C') - lam + Real.log r) := by rw [← Real.exp_add]; congr 1; ring
      _ < Real.exp (-(r : ℝ) * Real.log r) := Real.exp_lt_exp.mpr (by linarith)
  linarith

/-! ### 3. Set-vs-Bernoulli Constant `1 / 2` -/

/-- Counterexample to the `1 / 2` factor in the uniform-subset vs. Bernoulli expectation bound:
no constant `c ≤ 1` (in particular `c = 1 / 2`) holds for all monotone nonnegative set functions
under `16 / n < p < 1` and `t ≤ p * n / 2`. -/
theorem prop_set_bern_half_counterexample :
    ¬ ∀ {V : Type} [Fintype V]
      {f : Finset V → ℝ}, (∀ S, 0 ≤ f S) → Monotone f →
      ∀ (p : unitInterval), 16 / (Fintype.card V : ℝ) < (p : ℝ) → (p : ℝ) < 1 →
      ∀ {t : ℕ}, (t : ℝ) ≤ (p : ℝ) * (Fintype.card V : ℝ) / 2 → t ≤ Fintype.card V →
      ((Nat.choose (Fintype.card V) t : ℝ)⁻¹ *
          ∑ S ∈ (Finset.univ : Finset V).powersetCard t, f S) ≤
        (1 / 2 : ℝ) * ∫ x : V → ℕ, f (Finset.univ.filter fun v ↦ x v = 1)
          ∂Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p)) :=
  ProbabilityTheory.not_setBern_half_const (by norm_num : (1 / 2 : ℝ) ≤ 1)

/-! ### 4. Main Intersectivity Bound on Small Groups -/

/-- Counterexample to the main intersectivity critical-size bound at `|G| = 1`: in `ZMod 1`,
`gcd(1, 2!) = 1` and `m^*_{2, 1/2}(ZMod 1) = 1`, whereas the right-hand side vanishes because
`log 1 = 0`. -/
theorem thm_main_card_one_counterexample :
    Nat.Coprime (Fintype.card (ZMod 1)) (Nat.factorial 2) ∧
      criticalSize (ZMod 1) 2 (1 / 2) = 1 ∧
      ∀ C > 0, ¬ ((criticalSize (ZMod 1) 2 (1 / 2) : ℝ) ≤
        C * (Real.log (Fintype.card (ZMod 1) : ℝ)) ^ (2 * 2 + 3) *
          (Fintype.card (ZMod 1) : ℝ) ^ (1 - 2 / ((2 : ℝ) + 1))) := by
  have hcop : Nat.Coprime (Fintype.card (ZMod 1)) (Nat.factorial 2) := by
    rw [ZMod.card]
    exact Nat.coprime_one_left _
  have hcrit : criticalSize (ZMod 1) 2 (1 / 2) = 1 := by
    have hle : criticalSize (ZMod 1) 2 (1 / 2) ≤ 1 := by
      simpa only [ZMod.card] using criticalSize_le_card (ZMod 1) 2 (by norm_num : (0 : ℝ) < 1 / 2)
    have hspec : (1 / 2 : ℝ) ≤ subsetProb (IsIntersective (ZMod 1) 2 (1 / 2))
        (criticalSize (ZMod 1) 2 (1 / 2)) :=
      criticalSize_spec (ZMod 1) 2 (by norm_num)
    have hzero : subsetProb (IsIntersective (ZMod 1) 2 (1 / 2)) 0 = 0 := by
      classical
      rw [subsetProb_def, subsetProbOn_def]
      have hnone : ¬ IsIntersective (ZMod 1) 2 (1 / 2) (∅ : Finset (ZMod 1)) := by
        intro h
        have hden : (1 / 2 : ℝ) * (Fintype.card (ZMod 1) : ℝ) ≤
            (#(Finset.univ : Finset (ZMod 1)) : ℝ) := by
          rw [Finset.card_univ, ZMod.card]
          norm_num
        rcases h Finset.univ hden with ⟨d, hd, _⟩
        exact Finset.notMem_empty d hd
      have hfilt : @Finset.filter (Finset (ZMod 1)) (IsIntersective (ZMod 1) 2 (1 / 2))
          (Classical.decPred _) ((Finset.univ : Finset (ZMod 1)).powersetCard 0) = ∅ := by
        rw [Finset.filter_congr_decidable, Finset.filter_eq_empty_iff]
        intro S hS
        have hS0 : S = ∅ := Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp hS).2
        rwa [hS0]
      rw [hfilt, Finset.card_empty, Nat.cast_zero, mul_zero]
    have hne0 : criticalSize (ZMod 1) 2 (1 / 2) ≠ 0 := by
      intro h0
      rw [h0, hzero] at hspec
      norm_num at hspec
    omega
  refine ⟨hcop, hcrit, fun C _ hle ↦ ?_⟩
  rw [hcrit, ZMod.card] at hle
  norm_num at hle

/-- Small-group obstruction under nonzero-difference intersectivity: `ZMod 3` is nontrivial with
`gcd(3, 2!) = 1`, yet no subset `S ⊆ ZMod 3` is nontrivially `(2, 2/3)`-intersective because
`{0, 1} ⊆ ZMod 3` has density `2 / 3` and no nonzero-difference `3`-AP, so `subsetProb` is
identically `0`. -/
theorem thm_main_nontrivial_zmod_three_counterexample :
    Nontrivial (ZMod 3) ∧
      Nat.Coprime (Fintype.card (ZMod 3)) (Nat.factorial 2) ∧
      (∀ S : Finset (ZMod 3), ¬ IsNontrivialIntersective (ZMod 3) 2 (2 / 3) S) ∧
      ∀ m : ℕ, subsetProb (IsNontrivialIntersective (ZMod 3) 2 (2 / 3)) m = 0 := by
  have hnt : Nontrivial (ZMod 3) := ⟨⟨0, 1, by decide⟩⟩
  have hcop : Nat.Coprime (Fintype.card (ZMod 3)) (Nat.factorial 2) := by
    rw [ZMod.card]
    decide
  have hnone : ∀ S : Finset (ZMod 3), ¬ IsNontrivialIntersective (ZMod 3) 2 (2 / 3) S := by
    intro S hS
    obtain ⟨hden, hzero⟩ := AddCommGroup.no_nontrivial_arithProg_zmod_three
    rcases hS ({0, 1} : Finset (ZMod 3)) hden with ⟨d, _, hd0, x, hx⟩
    have hmem : (x, d) ∈ Finset.univ.filter (fun p : ZMod 3 × ZMod 3 ↦
        p.2 ≠ 0 ∧ ∀ ℓ : Fin 3, p.1 + (ℓ : ℕ) • p.2 ∈ ({0, 1} : Finset (ZMod 3))) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd0, hx⟩
    have hpos : 0 < #{p : ZMod 3 × ZMod 3 | p.2 ≠ 0 ∧
        ∀ ℓ : Fin 3, p.1 + (ℓ : ℕ) • p.2 ∈ ({0, 1} : Finset (ZMod 3))} :=
      Finset.card_pos.mpr ⟨(x, d), hmem⟩
    omega
  refine ⟨hnt, hcop, hnone, fun m ↦ ?_⟩
  classical
  rw [subsetProb_def, subsetProbOn_def]
  have hfilt : @Finset.filter (Finset (ZMod 3)) (IsNontrivialIntersective (ZMod 3) 2 (2 / 3))
      (Classical.decPred _) ((Finset.univ : Finset (ZMod 3)).powersetCard m) = ∅ := by
    rw [Finset.filter_congr_decidable, Finset.filter_eq_empty_iff]
    intro S _
    exact hnone S
  rw [hfilt, Finset.card_empty, Nat.cast_zero, mul_zero]

end Papers.arxiv_2304_03234
