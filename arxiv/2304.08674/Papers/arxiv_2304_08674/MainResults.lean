module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Y. Wang, "Prime Hasse principles via
   Diophantine second moments", arXiv:2304.08674, https://arxiv.org/abs/2304.08674, DOI:
   https://doi.org/10.56994/JAMR.003.001.001. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08674.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Papers.arxiv_2304_08674.CuspidalWeights
import Papers.arxiv_2304_08674.PrimeChebyshevLocalSums
import Papers.arxiv_2304_08674.PrimeLowerBound
import Papers.arxiv_2304_08674.VarianceEstimates

/-!
# Prime Values of Sums of Three Cubes (Theorem 1.2 and Remark 1.3 H3)

Formalization of the prime-value main results from Sections 1 and 4 of Victor Y. Wang,
*Prime Hasse principles via Diophantine second moments* (`arXiv:2304.08674v1`,
`main.tex`), proved under standard Lean axioms. Both results invoke
the cuspidal weight scale $R = X^{\delta' / (100 k')}$ with the sharp Sobolev bound
$\|\nu^\star\|_{k', \infty} \ll_{k'} R^{2 k'}$ proved in `CuspidalWeights`.

## Main declarations

- `Papers.arxiv_2304_08674.exists_pos_card_primes_hasseExceptionalSet_le`:
  Theorem 1.2 (`THM:main-result-on-prime-values`, `main.tex:328--335`), proving
  $|\mathcal{E} \cap \mathbb{P} \cap [1, A]| \ll_\varepsilon A / (\log A)^{2 - \varepsilon}$ for
  all integers $A \ge 2$ and all $\varepsilon > 0$ under `SixCubesQuantitativeHLHConjecture 1 δ k`.
- `Papers.arxiv_2304_08674.card_solutions_ge_mul_log_almost_every_prime`:
  Remark 1.3, H3 (`main.tex:376`), proving that for any $g : \mathbb{Z} \to \mathbb{R}$ with
  $g(a) \to 0$ as $|a| \to \infty$, almost all primes $p \not\equiv \pm 4 \pmod 9$ have at least
  $g(p) \log(1 + p)$ representations as a sum of three integer cubes.

## Source correspondence

* `arXiv:2304.08674v1` (`main.tex`):
  - `\label{THM:main-result-on-prime-values}` (`main.tex:328--335, 2066--2069`):
    `exists_pos_card_primes_hasseExceptionalSet_le`.
  - Remark 1.3, H3 (`main.tex:376`): `card_solutions_ge_mul_log_almost_every_prime`.

## Formalization Notes

None (uses the repaired Sobolev bound $\|\nu^\star\|_{k, \infty} \ll_k R^{2 k}$ from
`CuspidalWeights`).
-/

public section

open Diophantine Filter Finset Function
open scoped ContDiff Topology

namespace Papers.arxiv_2304_08674

attribute [local instance] Classical.propDecidable

/-! ### 1. Cuspidal Weight Helpers and Elementary Asymptotics -/

private noncomputable def nuStar (R : ℝ) : (Fin 3 → ℝ) → ℝ :=
  cuspidalWeight stdCuspidalW0 stdCuspidalW2 R

private lemma nuStar_regularity (R : ℝ) :
    ContDiff ℝ ∞ (nuStar R) ∧ HasCompactSupport (nuStar R) ∧
      IsVeryCleanWeight (nuStar R) ∧ IsPermSymmetricWeight (nuStar R) :=
  ⟨contDiff_cuspidalWeight contDiff_stdCuspidalW0 contDiff_stdCuspidalW2
      hasCompactSupport_stdCuspidalW2 tsupport_stdCuspidalW2_subset_Ioi R,
    hasCompactSupport_cuspidalWeight stdCuspidalW0 hasCompactSupport_stdCuspidalW2
      tsupport_stdCuspidalW2_subset_Ioi R,
    isVeryCleanWeight_cuspidalWeight stdCuspidalW0 hasCompactSupport_stdCuspidalW2
      tsupport_stdCuspidalW2_subset_Ioi R,
    isPermSymmetricWeight_cuspidalWeight stdCuspidalW0 stdCuspidalW2 R⟩

private lemma isAnnularSupportBound_nuStar (R : ℝ) :
    IsAnnularSupportBound (nuStar R) (annularSupportBound (nuStar R)) :=
  isAnnularSupportBound_annularSupportBound (nuStar_regularity R).2.1
    (nuStar_regularity R).2.2.1.zero_notMem_tsupport

private lemma exists_nuStar_constants :
    ∃ c_lb C_l2 C_inf : ℝ, ∃ C_B : ℕ, 0 < c_lb ∧ 0 ≤ C_l2 ∧ 0 < C_inf ∧ 1 ≤ C_B ∧
      (∀ {R : ℝ}, 2 ≤ R → ∀ {X : ℝ}, 0 < X → ∀ {a : ℝ}, |a| ≤ X ^ 3 →
        c_lb * Real.log R ≤ fiberRealDensity a (nuStar R) X) ∧
      (∀ {R : ℝ}, 2 ≤ R → l2NormSq (nuStar R) ≤ C_l2 * Real.log R) ∧
      (∀ {R : ℝ}, 2 ≤ R → ∀ y : Fin 3 → ℝ, nuStar R y ≤ C_inf) ∧
      (∀ {R : ℝ}, 2 ≤ R → annularSupportBound (nuStar R) ≤ C_B * Nat.ceil R) := by
  obtain ⟨c_lb, hc_lb, hfib⟩ := exists_mul_log_le_fiberRealDensity_cuspidalWeight
    contDiff_stdCuspidalW0.continuous (fun _ ↦ stdCuspidalW0_ge_one)
    contDiff_stdCuspidalW2.continuous hasCompactSupport_stdCuspidalW2 stdCuspidalW2_nonneg
    (fun _ ↦ stdCuspidalW2_ge_one) tsupport_stdCuspidalW2_subset_Ioi
  obtain ⟨C_l2, hC_l2, hl2⟩ := exists_l2NormSq_cuspidalWeight_le
    contDiff_stdCuspidalW0.continuous hasCompactSupport_stdCuspidalW0
    contDiff_stdCuspidalW2.continuous hasCompactSupport_stdCuspidalW2
    tsupport_stdCuspidalW2_subset_Ioi
  obtain ⟨C₀, _, hC₀⟩ := exists_sobolevSupNorm_zero_cuspidalWeight_le
    contDiff_stdCuspidalW0.continuous hasCompactSupport_stdCuspidalW0
    contDiff_stdCuspidalW2.continuous hasCompactSupport_stdCuspidalW2
    tsupport_stdCuspidalW2_subset_Ioi
  obtain ⟨C_B, hC_B, hB⟩ := exists_annularSupportBound_cuspidalWeight_le stdCuspidalW0
    hasCompactSupport_stdCuspidalW2 tsupport_stdCuspidalW2_subset_Ioi
  exact ⟨c_lb, C_l2, max C₀ 1, C_B, hc_lb, hC_l2, by positivity, hC_B, hfib, hl2,
    fun hR y ↦ (le_abs_self _).trans ((abs_apply_le_sobolevSupNorm_zero
      (nuStar_regularity _).1.continuous (nuStar_regularity _).2.1 y).trans
      ((hC₀ hR).trans (le_max_left _ _))), hB⟩

private lemma repCountWeighted_eq_zero_of_hasseExceptionalSet {a : ℤ}
    (ha : a ∈ hasseExceptionalSet) (R X : ℝ) : repCountWeighted a (nuStar R) X = 0 := by
  obtain ⟨_, hno⟩ := mem_hasseExceptionalSet_iff.mp ha
  rw [repCountWeighted_def]
  exact (tsum_congr fun y ↦ ite_eq_right_iff.mpr fun hya ↦ (hno ⟨y, hya⟩).elim).trans tsum_zero

private lemma filter_primes_hasseExceptionalSet_subset (A : ℕ) {R X t : ℝ} (ht : 0 < t) :
    ((Finset.Icc 1 A).filter Nat.Prime).filter (fun p : ℕ ↦ (p : ℤ) ∈ hasseExceptionalSet) ⊆
      ((Finset.Icc 1 A).filter Nat.Prime).filter fun p : ℕ ↦
        ¬ ((p : ℤ) ≡ 4 [ZMOD 9] ∨ (p : ℤ) ≡ -4 [ZMOD 9]) ∧
          repCountWeighted (p : ℤ) (nuStar R) X < t := fun p hp ↦ by
  obtain ⟨hp_icc, hp_exc⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hp_icc, (mem_hasseExceptionalSet_iff.mp hp_exc).1, by
    rwa [repCountWeighted_eq_zero_of_hasseExceptionalSet hp_exc]⟩

private lemma repCountWeighted_le_card_box_mul {a : ℤ} {R : ℝ} (hR : 2 ≤ R) {X : ℕ}
    (hX : 1 ≤ X) {C_inf : ℝ} (hInf : ∀ {R' : ℝ}, 2 ≤ R' → ∀ y, nuStar R' y ≤ C_inf) :
    let B := annularSupportBound (nuStar R)
    let Box := Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-((B * X : ℕ) : ℤ)) (B * X : ℕ)
    repCountWeighted a (nuStar R) (X : ℝ) ≤
      ((Box.filter fun y ↦ sumThreeCubes y = a).card : ℝ) * C_inf := by
  intro B Box
  rw [repCountWeighted_eq_sum_Icc_of_isAnnularSupportBound a (isAnnularSupportBound_nuStar R)
    (by exact_mod_cast hX) (M := ((B * X : ℕ) : ℤ)) (by push_cast; exact le_rfl),
    ← Finset.sum_filter]
  exact (Finset.sum_le_sum fun _ _ ↦ hInf hR _).trans (by rw [Finset.sum_const, nsmul_eq_mul])

private lemma ceil_cbrt_bounds {A : ℕ} (hA : 1 ≤ A) :
    let X := Nat.ceil ((A : ℝ) ^ ((1 : ℝ) / 3))
    1 ≤ X ∧ (A : ℝ) ≤ (X : ℝ) ^ 3 ∧ (X : ℝ) ^ 3 ≤ 8 * (A : ℝ) ∧
      (X : ℝ) ≤ 2 * (A : ℝ) ^ ((1 : ℝ) / 3) := by
  dsimp only; set X := Nat.ceil ((A : ℝ) ^ ((1 : ℝ) / 3))
  have hcbrt3 : ((A : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = (A : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg A)]; norm_num
  have h1 : (1 : ℝ) ≤ (A : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.one_le_rpow (by exact_mod_cast hA) (by norm_num)
  have hX_le : (X : ℝ) ≤ 2 * (A : ℝ) ^ ((1 : ℝ) / 3) := by
    linarith [Nat.ceil_lt_add_one (a := (A : ℝ) ^ ((1 : ℝ) / 3)) (by positivity)]
  exact ⟨Nat.ceil_pos.mpr (by positivity),
    hcbrt3 ▸ pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) 3,
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hX_le 3).trans_eq (by rw [mul_pow, hcbrt3]; norm_num),
    hX_le⟩

private lemma floor_rpow_bounds {A : ℕ} {γ : ℝ} (h2 : 2 ≤ (A : ℝ) ^ γ) :
    let K := Nat.floor ((A : ℝ) ^ γ)
    2 ≤ K ∧ (K : ℝ) ≤ (A : ℝ) ^ γ ∧ (A : ℝ) ^ γ / 2 ≤ (K : ℝ) ∧
      ∀ {c : ℝ}, 0 ≤ c → (K : ℝ) ^ (-c) ≤ 2 ^ c * (A : ℝ) ^ (-(γ * c)) := by
  intro K
  have hK2 : 2 ≤ K := Nat.le_floor (by simpa using h2)
  have hK_lb : (A : ℝ) ^ γ / 2 ≤ (K : ℝ) := by linarith [Nat.lt_floor_add_one ((A : ℝ) ^ γ)]
  refine ⟨hK2, Nat.floor_le (by positivity), hK_lb, fun {c} hc ↦ ?_⟩
  exact (Real.rpow_le_rpow_of_nonpos (by positivity) hK_lb (by linarith)).trans_eq (by
    rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul (Nat.cast_nonneg A),
      div_eq_mul_inv, Real.rpow_neg (by norm_num), inv_inv, mul_comm]; congr 2; ring)

private lemma tendsto_const_mul_zero {α : Type*} {l : Filter α} {f : α → ℝ} (c : ℝ)
    (hf : Tendsto f l (nhds 0)) : Tendsto (fun x ↦ c * f x) l (nhds 0) := by
  simpa only [mul_zero] using tendsto_const_nhds.mul hf

private lemma tendsto_rpow_natCast_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun A : ℕ ↦ (A : ℝ) ^ α) atTop atTop :=
  (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop

private lemma tendsto_ceil_cbrt_nat_atTop :
    Tendsto (fun A : ℕ ↦ Nat.ceil ((A : ℝ) ^ ((1 : ℝ) / 3))) atTop atTop :=
  tendsto_atTop_atTop.mpr fun N ↦ ⟨N ^ 3, fun A hA ↦ by
    have hN : (N : ℝ) ≤ (A : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [show (N : ℝ) = ((N : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]; norm_num]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hA) (by norm_num)
    exact_mod_cast hN.trans (Nat.le_ceil _)⟩

private lemma tendsto_const_mul_log_pow_rpow_neg (C : ℝ) (m : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun A : ℕ ↦ C * (Real.log (A : ℝ)) ^ m * (A : ℝ) ^ (-c)) atTop (nhds 0) := by
  set α : ℝ := c / (2 * max (m : ℝ) 1)
  have hα : 0 < α := by positivity
  have h0 : Tendsto (fun A : ℕ ↦ (Real.log (A : ℝ)) ^ m * (A : ℝ) ^ (-c)) atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_const_mul_zero ((α⁻¹) ^ m)
      ((tendsto_rpow_neg_atTop (half_pos hc)).comp tendsto_natCast_atTop_atTop))
    · filter_upwards [eventually_ge_atTop 1] with A hA
      exact mul_nonneg (pow_nonneg (Real.log_nonneg (by exact_mod_cast hA)) m) (by positivity)
    · filter_upwards [eventually_ge_atTop 1] with A hA
      have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
      have hApos : (0 : ℝ) < (A : ℝ) := by linarith
      have hlog : Real.log (A : ℝ) ≤ α⁻¹ * (A : ℝ) ^ α := (le_inv_mul_iff₀ hα).mpr
        ((Real.log_rpow hApos α).symm ▸ (Real.log_le_sub_one_of_pos (by positivity)).trans
          (by linarith))
      have hpow : (Real.log (A : ℝ)) ^ m ≤ (α⁻¹) ^ m * ((A : ℝ) ^ α) ^ m := by
        simpa [mul_pow] using pow_le_pow_left₀ (Real.log_nonneg hA1) hlog m
      have hAm : ((A : ℝ) ^ α) ^ m ≤ (A : ℝ) ^ (c / 2) := by
        rw [← Real.rpow_natCast ((A : ℝ) ^ α) m, ← Real.rpow_mul hApos.le]
        refine Real.rpow_le_rpow_of_exponent_le hA1 ?_
        have hM0 : max (m : ℝ) 1 ≠ 0 := by positivity
        exact (mul_le_mul_of_nonneg_left (le_max_left (m : ℝ) 1) hα.le).trans_eq
          (by dsimp only [α]; field_simp)
      exact (mul_le_mul_of_nonneg_right
        (hpow.trans (mul_le_mul_of_nonneg_left hAm (by positivity))) (by positivity)).trans_eq
        (by rw [mul_assoc, ← Real.rpow_add hApos]; congr 2; ring)
  exact (tendsto_const_mul_zero C h0).congr fun _ ↦ by ring

private lemma tendsto_floor_rpow_neg {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) :
    Tendsto (fun A : ℕ ↦ (Nat.floor ((A : ℝ) ^ γ) : ℝ) ^ (-c)) atTop (nhds 0) :=
  (tendsto_rpow_neg_atTop hc).comp <| tendsto_atTop_atTop.mpr fun B ↦ by
    obtain ⟨A₁, hA₁⟩ := tendsto_atTop_atTop.mp (tendsto_rpow_natCast_atTop hγ) (max B 0 + 1)
    exact ⟨A₁, fun A hA ↦ by
      linarith [hA₁ A hA, Nat.lt_floor_add_one ((A : ℝ) ^ γ), le_max_left B 0]⟩

private lemma tendsto_typ_err {α γ : ℝ} (hγ : 0 < γ) (hα : α < γ * 60) (η : ℝ) :
    Tendsto (fun A : ℕ ↦
      (A : ℝ) ^ α * (Nat.floor ((A : ℝ) ^ γ) : ℝ) ^ (-(60 : ℝ)) +
      η ^ (-(8 : ℝ)) * (Nat.floor ((A : ℝ) ^ γ) : ℝ) ^ (-(32 : ℝ)) +
      (Nat.floor ((A : ℝ) ^ γ) : ℝ) ^ (-(1 : ℝ) / 24)) atTop (nhds 0) := by
  have h1 : Tendsto (fun A : ℕ ↦ (A : ℝ) ^ α * (Nat.floor ((A : ℝ) ^ γ) : ℝ) ^ (-(60 : ℝ)))
      atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
      (tendsto_const_mul_zero ((2 : ℝ) ^ (60 : ℝ))
        ((tendsto_rpow_neg_atTop (sub_pos.mpr hα)).comp tendsto_natCast_atTop_atTop))
    filter_upwards [((tendsto_rpow_natCast_atTop hγ).eventually (eventually_ge_atTop 2)).and
      (eventually_ge_atTop 1)] with A ⟨h2, hA1⟩
    have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA1
    have hK := (floor_rpow_bounds h2).2.2.2 (c := (60 : ℝ)) (by norm_num)
    exact (mul_le_mul_of_nonneg_left hK (by positivity)).trans_eq
      (by rw [mul_left_comm, ← Real.rpow_add hApos]; congr 2; ring)
  have h2 := tendsto_const_mul_zero (η ^ (-(8 : ℝ)))
    (tendsto_floor_rpow_neg hγ (by norm_num : (0 : ℝ) < 32))
  have h3 := tendsto_floor_rpow_neg hγ (by norm_num : (0 : ℝ) < 1 / 24)
  simpa only [add_zero, neg_div] using (h1.add h2).add h3

private lemma le_log_rpow_neg_of_mul_log_le {x y ε : ℝ} (hx1 : 1 ≤ Real.log x) (hε : 0 < ε)
    (h : y * Real.log x ≤ 1) : y ≤ (Real.log x) ^ (-(1 - ε)) :=
  (by rw [Real.rpow_neg_one, ← one_div]; exact (le_div_iff₀ (by linarith)).mpr h :
    y ≤ (Real.log x) ^ (-(1 : ℝ))).trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))

/-! ### 2. Quantitative Prime Variance Markov Lemma -/

private lemma exists_quant_prime_small_repCount_density_le (j : ℕ) (hj : 1 ≤ j) {δ : ℝ}
    (hδ0 : 0 < δ) (hδj : δ ≤ 1 / (16 * (j : ℝ))) {k : ℕ} (hk : 5000 ≤ k)
    (hHLH : SixCubesQuantitativeHLHConjecture 1 δ k) :
    ∃ c_lb : ℝ, 0 < c_lb ∧ ∃ C_typ : ℝ, 0 < C_typ ∧ ∃ C_qvar : ℝ, 0 < C_qvar ∧
      ∃ A₀ : ℕ, 2 ≤ A₀ ∧ ∀ {A : ℕ}, A₀ ≤ A →
        let X := Nat.ceil ((A : ℝ) ^ ((1 : ℝ) / 3))
        let K := Nat.floor ((A : ℝ) ^ (2 * δ))
        let R := (X : ℝ) ^ (δ / (100 * (k : ℝ)))
        2 ≤ K ∧ 2 ≤ R ∧ 1 ≤ Real.log R ∧ R ≤ (A : ℝ) ∧ (A : ℝ) ^ (δ / (300 * (k : ℝ))) ≤ R ∧
          ∀ {η : ℝ}, 0 < η →
            ((((Finset.Icc 1 A).filter Nat.Prime).filter fun p : ℕ ↦
                ¬ ((p : ℤ) ≡ 4 [ZMOD 9] ∨ (p : ℤ) ≡ -4 [ZMOD 9]) ∧
                  repCountWeighted (p : ℤ) (nuStar R) (X : ℝ) <
                    (c_lb / 2) * η * Real.log R).card : ℝ) /
                ((A : ℝ) / Real.log (A : ℝ)) ≤
              C_typ * (η ^ ((1.8 : ℝ) * j) + (A : ℝ) ^ δ * (K : ℝ) ^ (-(1.5 : ℝ) * j) +
                η ^ (-(0.2 : ℝ) * j) * (K : ℝ) ^ (-(0.8 : ℝ) * j) +
                (K : ℝ) ^ (-(1 : ℝ) / 24)) +
              C_qvar / (η ^ 2 * Real.log R) := by
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hδ_le_16 : δ ≤ 1 / 16 :=
    hδj.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hδ9 : δ < 9 / 10 := by linarith
  obtain ⟨c_lb, C_l2, _, C_B, hc_lb, hC_l2, _, _, hfib, hl2, _, hB_bd⟩ := exists_nuStar_constants
  obtain ⟨C_k, hC_k, hSob_bd⟩ := exists_sobolevSupNorm_cuspidalWeight_le contDiff_stdCuspidalW0
    hasCompactSupport_stdCuspidalW0 contDiff_stdCuspidalW2 hasCompactSupport_stdCuspidalW2
    tsupport_stdCuspidalW2_subset_Ioi k
  obtain ⟨C_t, hC_t, hTyp⟩ :=
    exists_pos_card_primes_smallSingularSeriesSet_le j hj (ε := δ) hδ0
  obtain ⟨C_v, hC_v, hVar⟩ := exists_pos_sum_coprime_sq_le (ξ := 1) (Or.inr rfl) hδ0 hδ9 hk hHLH
    (hbar := 9 * δ / 20) (by positivity) le_rfl
  set C_typ : ℝ := C_t + 1
  set C_sob : ℝ := C_k ^ 2 * (2 * (C_B : ℝ)) ^ k
  set α_s : ℝ := 9 * δ / 440
  have hα_s : 0 < α_s := by positivity
  set c_K : ℝ := ((1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (2 * δ)) ^ ((2 : ℝ) / 3)
  have hc_K : 0 < c_K := by positivity
  set C_qvar : ℝ := (96 * C_v * (C_l2 + 1)) / c_lb ^ 2
  have hX_tend : Tendsto (fun A : ℕ ↦ (Nat.ceil ((A : ℝ) ^ ((1 : ℝ) / 3)) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_ceil_cbrt_nat_atTop
  have hsob_tend : Tendsto (fun A : ℕ ↦
      (C_sob * α_s⁻¹) * (Nat.ceil ((A : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) ^ (-(9 : ℝ) * δ / 440))
      atTop (nhds 0) := by
    simpa only [Function.comp_apply, neg_mul, neg_div] using
      tendsto_const_mul_zero (C_sob * α_s⁻¹)
        ((tendsto_rpow_neg_atTop (by positivity : 0 < 9 * δ / 440)).comp hX_tend)
  have hP_tend : Tendsto (fun A : ℕ ↦
      4 * Real.log (A : ℝ) * (A : ℝ) ^ (-(1 - (7 : ℝ) / 30 * δ))) atTop (nhds 0) := by
    simpa only [pow_one] using
      tendsto_const_mul_log_pow_rpow_neg 4 1 (by linarith : 0 < 1 - (7 : ℝ) / 30 * δ)
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.mp <| (eventually_ge_atTop 8).and
    (((tendsto_rpow_natCast_atTop (by positivity : 0 < 2 * δ)).eventually
        (eventually_ge_atTop 2)).and
      (((tendsto_rpow_natCast_atTop (by positivity : 0 < δ / (300 * (k : ℝ)))).eventually
          (eventually_ge_atTop (max (Real.exp 1) 2))).and
        ((((tendsto_rpow_atTop (by positivity : 0 < 10 / 11 * δ)).comp hX_tend).eventually
            (eventually_ge_atTop c_K⁻¹)).and
          ((hsob_tend.eventually (Iic_mem_nhds zero_lt_one)).and
            (hP_tend.eventually (Iic_mem_nhds zero_lt_one))))))
  refine ⟨c_lb, hc_lb, C_typ, by positivity, C_qvar, by positivity, max A₀ 8, by omega,
    fun {A} hA ↦ ?_⟩
  obtain ⟨hA8, hA2δ, hA_exp, hX_cK, hX_err, hA_P⟩ := hA₀ A ((le_max_left A₀ 8).trans hA)
  have hA1 : 1 ≤ A := by omega
  have hA2 : 2 ≤ A := by omega
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA1
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast hA2)
  set X := Nat.ceil ((A : ℝ) ^ ((1 : ℝ) / 3))
  set K := Nat.floor ((A : ℝ) ^ (2 * δ))
  set R : ℝ := (X : ℝ) ^ (δ / (100 * (k : ℝ)))
  obtain ⟨hX1, hX_lb, hX_ub, hX_le2⟩ := ceil_cbrt_bounds hA1
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hA_cbrt : (2 : ℝ) ≤ (A : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [show (2 : ℝ) = ((2 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num]
    exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hA8) (by norm_num)
  have hX2 : 2 ≤ X := (Nat.le_floor hA_cbrt).trans (Nat.floor_le_ceil _)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast hX2)
  obtain ⟨hK2, hK_le, hK_lb, _⟩ := floor_rpow_bounds hA2δ
  have hR_lb : (A : ℝ) ^ (δ / (300 * (k : ℝ))) ≤ R := by
    rw [show (A : ℝ) ^ (δ / (300 * (k : ℝ))) = ((A : ℝ) ^ ((1 : ℝ) / 3)) ^ (δ / (100 * (k : ℝ))) by
      rw [← Real.rpow_mul (Nat.cast_nonneg A)]; congr 1; ring]
    exact Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) (by positivity)
  have hR2 : 2 ≤ R := (le_max_right (Real.exp 1) 2).trans (hA_exp.trans hR_lb)
  have hlogR1 : 1 ≤ Real.log R := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) ((le_max_left _ 2).trans (hA_exp.trans hR_lb))
  have hlogR_pos : 0 < Real.log R := by linarith
  have hR_le_A : R ≤ (A : ℝ) := by
    have hX_le_A : (X : ℝ) ≤ (A : ℝ) := by
      calc (X : ℝ) ≤ 2 * (A : ℝ) ^ ((1 : ℝ) / 3) := hX_le2
        _ ≤ (A : ℝ) ^ ((2 : ℝ) / 3) * (A : ℝ) ^ ((1 : ℝ) / 3) := by
            gcongr; exact hA_cbrt.trans
              (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hA1) (by norm_num))
        _ = (A : ℝ) := by rw [← Real.rpow_add (by exact_mod_cast hA1)]; norm_num
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hexp1 : δ / (100 * (k : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    exact ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1) hexp1).trans_eq
      (Real.rpow_one _)).trans hX_le_A
  refine ⟨hK2, hR2, hlogR1, hR_le_A, hR_lb, fun {η} hη ↦ ?_⟩
  have hK8j : K ^ (8 * j) ≤ A := by
    have h16 : 16 * (j : ℝ) * δ ≤ 1 := by
      have : (j : ℝ) ≠ 0 := by positivity
      exact (mul_le_mul_of_nonneg_left hδj (by positivity)).trans_eq (by field_simp)
    have h1 : (K : ℝ) ^ (8 * j) ≤ (A : ℝ) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hK_le (8 * j)).trans <|
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg A)]; congr 1
            push_cast; ring : ((A : ℝ) ^ (2 * δ)) ^ (8 * j) = (A : ℝ) ^ (16 * (j : ℝ) * δ)).le.trans
          ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hA1) h16).trans_eq
            (Real.rpow_one _))
    exact_mod_cast h1
  have hKX : (K : ℝ) ≤ (X : ℝ) ^ ((9 : ℝ) / 10 - δ) := by
    calc (K : ℝ) ≤ ((X : ℝ) ^ (3 : ℕ)) ^ (2 * δ) :=
          hK_le.trans (Real.rpow_le_rpow (Nat.cast_nonneg A) hX_lb (by positivity))
      _ = (X : ℝ) ^ (6 * δ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg X)]; congr 1; ring
      _ ≤ (X : ℝ) ^ ((9 : ℝ) / 10 - δ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1) (by linarith)
  have hmin_eq : (X : ℝ) ^ (δ / 11) ≤ (K : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ (-3 * δ) := by
    have hK_X : ((1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (2 * δ)) * (X : ℝ) ^ (6 * δ) ≤ (K : ℝ) := by
      have hA_X : (X : ℝ) ^ 3 * (1 / 8 : ℝ) ≤ (A : ℝ) := by linarith
      calc _ = ((X : ℝ) ^ 3 * (1 / 8 : ℝ)) ^ (2 * δ) / 2 := by
            rw [Real.mul_rpow (by positivity) (by norm_num), ← Real.rpow_natCast,
              ← Real.rpow_mul hXpos.le]; ring_nf
        _ ≤ (A : ℝ) ^ (2 * δ) / 2 := by gcongr
        _ ≤ (K : ℝ) := hK_lb
    have hK_23 : c_K * (X : ℝ) ^ (4 * δ) ≤ (K : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [show c_K * (X : ℝ) ^ (4 * δ) =
          (((1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (2 * δ)) * (X : ℝ) ^ (6 * δ)) ^ ((2 : ℝ) / 3) by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hXpos.le]
        dsimp only [c_K]; congr 2; ring]
      exact Real.rpow_le_rpow (by positivity) hK_X (by norm_num)
    have hcKX : 1 ≤ c_K * (X : ℝ) ^ ((10 : ℝ) / 11 * δ) := by
      have h := mul_le_mul_of_nonneg_left hX_cK hc_K.le
      rwa [mul_inv_cancel₀ hc_K.ne'] at h
    calc (X : ℝ) ^ (δ / 11) ≤ (c_K * (X : ℝ) ^ ((10 : ℝ) / 11 * δ)) * (X : ℝ) ^ (δ / 11) :=
          le_mul_of_one_le_left (by positivity) hcKX
      _ = (c_K * (X : ℝ) ^ (4 * δ)) * (X : ℝ) ^ (-3 * δ) := by
          rw [mul_assoc, ← Real.rpow_add hXpos, mul_assoc, ← Real.rpow_add hXpos]; congr 2; ring
      _ ≤ (K : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ (-3 * δ) := by gcongr
  set Z_P : ℕ := Nat.ceil ((X : ℝ) ^ (((1 : ℕ) : ℝ) * (9 * δ / 20)))
  set P : ℕ := ∏ q ∈ (Finset.range Z_P).filter Nat.Prime, q
  have hvar_bd_cop : (∑' a : ℤ,
      if Nat.Coprime a.natAbs P then
        (repCountWeighted a (nuStar R) (X : ℝ) -
          truncatedSingularSeries a K * fiberRealDensity (a : ℝ) (nuStar R) (X : ℝ)) ^ 2
      else 0) ≤
      C_v * (C_l2 + 1) * ((X : ℝ) ^ 3 / Real.log (X : ℝ)) * Real.log R := by
    have hreg := nuStar_regularity R
    have hV := hVar (nuStar R) hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 hX2 hK2 hKX
    dsimp only at hV
    rw [pow_one] at hV
    have hB_le : (annularSupportBound (nuStar R) : ℝ) ≤ 2 * (C_B : ℝ) * R := by
      have hceil : (Nat.ceil R : ℝ) ≤ 2 * R := by
        linarith [Nat.ceil_lt_add_one (a := R) (by linarith)]
      have h1 : (annularSupportBound (nuStar R) : ℝ) ≤ (C_B : ℝ) * (Nat.ceil R : ℝ) := by
        exact_mod_cast hB_bd hR2
      nlinarith
    have hsob_div : sobolevSupNorm k (nuStar R) ^ 2 * (annularSupportBound (nuStar R) : ℝ) ^ k /
        min ((X : ℝ) ^ (δ / 11)) ((K : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ (-3 * δ)) ≤
        Real.log R / Real.log (X : ℝ) := by
      have hR5k : R ^ (5 * k) = (X : ℝ) ^ (δ / 20) := by
        dsimp only [R]; rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
        congr 1; push_cast; field_simp; ring
      have hsob_num : sobolevSupNorm k (nuStar R) ^ 2 * (annularSupportBound (nuStar R) : ℝ) ^ k ≤
          C_sob * (X : ℝ) ^ (δ / 20) := by
        calc _ ≤ (C_k * R ^ (2 * k)) ^ 2 * (2 * (C_B : ℝ) * R) ^ k :=
              mul_le_mul (pow_le_pow_left₀ (sobolevSupNorm_nonneg _ _) (hSob_bd hR2) 2)
                (pow_le_pow_left₀ (Nat.cast_nonneg _) hB_le k) (by positivity) (by positivity)
          _ = C_sob * R ^ (5 * k) := by
              dsimp only [C_sob]; rw [mul_pow, mul_pow, ← pow_mul, show 2 * k * 2 = 4 * k by omega,
                mul_mul_mul_comm, ← pow_add, show 4 * k + k = 5 * k by omega]
          _ = C_sob * (X : ℝ) ^ (δ / 20) := by rw [hR5k]
      have hlogX_le : Real.log (X : ℝ) ≤ α_s⁻¹ * (X : ℝ) ^ α_s := (le_inv_mul_iff₀ hα_s).mpr
        ((Real.log_rpow hXpos α_s).symm ▸ (Real.log_le_sub_one_of_pos (by positivity)).trans
          (by linarith))
      have hlogX_err : C_sob * (X : ℝ) ^ (-(9 : ℝ) * δ / 220) * Real.log (X : ℝ) ≤ 1 := by
        have hCsob0 : 0 ≤ C_sob := by dsimp only [C_sob]; positivity
        calc C_sob * (X : ℝ) ^ (-(9 : ℝ) * δ / 220) * Real.log (X : ℝ)
            ≤ C_sob * (X : ℝ) ^ (-(9 : ℝ) * δ / 220) * (α_s⁻¹ * (X : ℝ) ^ α_s) := by gcongr
          _ = (C_sob * α_s⁻¹) * ((X : ℝ) ^ (-(9 : ℝ) * δ / 220) * (X : ℝ) ^ α_s) := by ring
          _ = (C_sob * α_s⁻¹) * (X : ℝ) ^ (-(9 : ℝ) * δ / 440) := by
              rw [← Real.rpow_add hXpos]; congr 2; dsimp only [α_s]; ring
          _ ≤ 1 := hX_err
      have hinv_le : C_sob * (X : ℝ) ^ (-(9 : ℝ) * δ / 220) ≤ (Real.log (X : ℝ))⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ hlogX_pos]
        exact hlogX_err
      rw [min_eq_left hmin_eq]
      calc sobolevSupNorm k (nuStar R) ^ 2 * (annularSupportBound (nuStar R) : ℝ) ^ k /
              (X : ℝ) ^ (δ / 11)
          ≤ (C_sob * (X : ℝ) ^ (δ / 20)) / (X : ℝ) ^ (δ / 11) :=
            div_le_div_of_nonneg_right hsob_num (by positivity)
        _ = C_sob * (X : ℝ) ^ (-(9 : ℝ) * δ / 220) := by
            rw [mul_div_assoc, ← Real.rpow_sub hXpos]; congr 2; ring
        _ ≤ (Real.log (X : ℝ))⁻¹ := hinv_le
        _ ≤ Real.log R / Real.log (X : ℝ) := by
            rw [div_eq_mul_inv]; exact le_mul_of_one_le_left (by positivity) hlogR1
    have hrhs1 : (X : ℝ) ^ 3 * l2NormSq (nuStar R) / Real.log (X : ℝ) ≤
        C_l2 * ((X : ℝ) ^ 3 / Real.log (X : ℝ)) * Real.log R := by
      have h1 : (X : ℝ) ^ 3 * l2NormSq (nuStar R) ≤ (X : ℝ) ^ 3 * (C_l2 * Real.log R) :=
        mul_le_mul_of_nonneg_left (hl2 hR2) (by positivity)
      exact (div_le_div_of_nonneg_right h1 hlogX_pos.le).trans_eq (by ring)
    have hrhs2 : (X : ℝ) ^ 3 * sobolevSupNorm k (nuStar R) ^ 2 *
          (annularSupportBound (nuStar R) : ℝ) ^ k /
          min ((X : ℝ) ^ (δ / 11)) ((K : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ (-3 * δ)) ≤
        ((X : ℝ) ^ 3 / Real.log (X : ℝ)) * Real.log R := by
      have h1 := mul_le_mul_of_nonneg_left hsob_div (by positivity : 0 ≤ (X : ℝ) ^ 3)
      rw [mul_assoc ((X : ℝ) ^ 3), mul_div_assoc]
      exact h1.trans_eq (by ring)
    exact hV.trans ((mul_le_mul_of_nonneg_left (add_le_add hrhs1 hrhs2) hC_v.le).trans_eq
      (by ring))
  set T : ℝ := (c_lb / 2) * η * Real.log R
  have hT : 0 < T := by positivity
  set S_P := (Finset.Icc 1 A).filter Nat.Prime
  set E_bad := S_P.filter fun p : ℕ ↦
    ¬ ((p : ℤ) ≡ 4 [ZMOD 9] ∨ (p : ℤ) ≡ -4 [ZMOD 9]) ∧ repCountWeighted (p : ℤ) (nuStar R) X < T
  set E_small := S_P.filter fun p : ℕ ↦ (p : ℤ) ∈ smallSingularSeriesSet K η
  set E_P := S_P.filter fun p : ℕ ↦ ¬ Nat.Coprime ((p : ℤ).natAbs) P
  set E_var := (E_bad.filter fun p : ℕ ↦ (p : ℤ) ∉ smallSingularSeriesSet K η).filter
    fun p : ℕ ↦ Nat.Coprime ((p : ℤ).natAbs) P
  have hcover : E_bad ⊆ E_small ∪ E_P ∪ E_var := fun p hp ↦ by
    have hp_sp : p ∈ S_P := (Finset.mem_filter.mp hp).1
    by_cases hs : (p : ℤ) ∈ smallSingularSeriesSet K η
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp_sp, hs⟩))
    · by_cases hcop : Nat.Coprime ((p : ℤ).natAbs) P
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp, hs⟩, hcop⟩)
      · exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp_sp, hcop⟩))
  have hEP_bd : (E_P.card : ℝ) / ((A : ℝ) / Real.log (A : ℝ)) ≤ (K : ℝ) ^ (-(1 : ℝ) / 24) := by
    have hE_sub : E_P ⊆ Finset.range Z_P := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hp_sp, hncop⟩
      have hp_pr : p.Prime := (Finset.mem_filter.mp hp_sp).2
      have hp_dvd : p ∣ P := by
        simpa [Nat.coprime_comm] using hp_pr.coprime_iff_not_dvd.not.mp hncop
      obtain ⟨q, hq, hpq⟩ := (hp_pr.prime.dvd_finsetProd_iff id).mp hp_dvd
      have hq_mem := Finset.mem_filter.mp hq
      dsimp only [id] at hpq
      rw [((hq_mem.2).eq_one_or_self_of_dvd p hpq).resolve_left hp_pr.ne_one]
      exact hq_mem.1
    have hZP_bd : (Z_P : ℝ) ≤ 4 * (A : ℝ) ^ ((3 : ℝ) / 20 * δ) := by
      have hX_pow_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ (((1 : ℕ) : ℝ) * (9 * δ / 20)) :=
        Real.one_le_rpow (by exact_mod_cast hX1) (by positivity)
      have hZP_lt : (Z_P : ℝ) ≤ 2 * (X : ℝ) ^ (9 * δ / 20) := by
        have h1 :=
          Nat.ceil_lt_add_one (a := (X : ℝ) ^ (((1 : ℕ) : ℝ) * (9 * δ / 20))) (by positivity)
        have h2 : (X : ℝ) ^ (((1 : ℕ) : ℝ) * (9 * δ / 20)) = (X : ℝ) ^ (9 * δ / 20) := by simp
        dsimp only [Z_P]
        rw [h2] at h1 hX_pow_ge1 ⊢
        linarith
      have h2pow : (2 : ℝ) ^ (9 * δ / 20) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one 2)
      have hX_rpow : (X : ℝ) ^ (9 * δ / 20) ≤ 2 * (A : ℝ) ^ ((3 : ℝ) / 20 * δ) := by
        calc (X : ℝ) ^ (9 * δ / 20)
            ≤ (2 * (A : ℝ) ^ ((1 : ℝ) / 3)) ^ (9 * δ / 20) :=
              Real.rpow_le_rpow hXpos.le hX_le2 (by positivity)
          _ = (2 : ℝ) ^ (9 * δ / 20) * ((A : ℝ) ^ ((1 : ℝ) / 3)) ^ (9 * δ / 20) :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ = (2 : ℝ) ^ (9 * δ / 20) * (A : ℝ) ^ ((3 : ℝ) / 20 * δ) := by
              rw [← Real.rpow_mul hApos.le]; congr 2; ring
          _ ≤ 2 * (A : ℝ) ^ ((3 : ℝ) / 20 * δ) := by gcongr
      linarith
    have hE_card_le : (E_P.card : ℝ) ≤ 4 * (A : ℝ) ^ ((3 : ℝ) / 20 * δ) := by
      have hc : (E_P.card : ℝ) ≤ (Z_P : ℝ) := by
        exact_mod_cast (Finset.card_le_card hE_sub).trans_eq (Finset.card_range Z_P)
      exact hc.trans hZP_bd
    have hK_inv : (A : ℝ) ^ (-(δ / 12)) ≤ (K : ℝ) ^ (-(1 : ℝ) / 24) := by
      have h1 : ((A : ℝ) ^ (2 * δ)) ^ (-(1 : ℝ) / 24) ≤ (K : ℝ) ^ (-(1 : ℝ) / 24) :=
        Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (by omega : 0 < K)) hK_le (by norm_num)
      refine h1.trans_eq' ?_
      rw [← Real.rpow_mul hApos.le]; congr 1; ring
    have hdiv : (4 * (A : ℝ) ^ ((3 : ℝ) / 20 * δ)) / ((A : ℝ) / Real.log (A : ℝ)) ≤
        (A : ℝ) ^ (-(δ / 12)) := by
      have h1 : (4 * (A : ℝ) ^ ((3 : ℝ) / 20 * δ)) / ((A : ℝ) / Real.log (A : ℝ)) =
          (4 * Real.log (A : ℝ) * (A : ℝ) ^ (-(1 - (7 : ℝ) / 30 * δ))) * (A : ℝ) ^ (-(δ / 12)) := by
        rw [div_div_eq_mul_div, div_eq_mul_inv, ← Real.rpow_neg_one,
          mul_assoc (4 * Real.log (A : ℝ)), ← Real.rpow_add hApos,
          show -(1 - (7 : ℝ) / 30 * δ) + -(δ / 12) = (3 : ℝ) / 20 * δ + -(1 : ℝ) by ring,
          Real.rpow_add hApos]
        ring
      rw [h1]
      exact (mul_le_mul_of_nonneg_right hA_P (by positivity)).trans_eq (one_mul _)
    exact (div_le_div_of_nonneg_right hE_card_le (by positivity)).trans (hdiv.trans hK_inv)
  have hvar_bd : (E_var.card : ℝ) * T ^ 2 ≤
      C_v * (C_l2 + 1) * ((X : ℝ) ^ 3 / Real.log (X : ℝ)) * Real.log R := by
    have hsumm : Summable fun a : ℤ ↦
        if Nat.Coprime a.natAbs P then
          (repCountWeighted a (nuStar R) (X : ℝ) -
            truncatedSingularSeries a K * fiberRealDensity (a : ℝ) (nuStar R) (X : ℝ)) ^ 2
        else 0 := by
      set B_ν := annularSupportBound (nuStar R)
      set M_s : ℕ := Nat.ceil (3 * ((B_ν : ℝ) * (X : ℝ)) ^ 3)
      refine summable_of_ne_finset_zero (s := Finset.Icc (-(M_s : ℤ)) M_s) fun a ha ↦ ?_
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at ha
      have hgt_int : (M_s : ℤ) < |a| := by
        rcases ha with h | h <;>
          [rw [abs_of_neg (by omega)]; rw [abs_of_nonneg (by omega)]] <;> omega
      have hgt : 3 * ((B_ν : ℝ) * (X : ℝ)) ^ 3 < |(a : ℝ)| :=
        (Nat.le_ceil _).trans_lt (show (M_s : ℝ) < |(a : ℝ)| by exact_mod_cast hgt_int)
      have hB_ν := isAnnularSupportBound_nuStar R
      have hf : fiberRealDensity (a : ℝ) (nuStar R) (X : ℝ) = 0 :=
        fiberRealDensity_eq_zero_of_abs_gt hB_ν hXpos (by
          rw [abs_div, abs_of_pos (pow_pos hXpos 3), lt_div_iff₀ (pow_pos hXpos 3)]
          linarith [show 3 * (B_ν : ℝ) ^ 3 * (X : ℝ) ^ 3 = 3 * ((B_ν : ℝ) * (X : ℝ)) ^ 3 by ring])
      simp [repCountWeighted_eq_zero_of_abs_gt hB_ν hXpos hgt, hf]
    set S_im : Finset ℤ := E_var.image (Int.ofNat : ℕ → ℤ)
    have hS_card : S_im.card = E_var.card :=
      Finset.card_image_of_injective E_var fun _ _ h ↦ Int.ofNat.inj h
    have hsum_T : (E_var.card : ℝ) * T ^ 2 ≤ ∑ a ∈ S_im,
        if Nat.Coprime a.natAbs P then
          (repCountWeighted a (nuStar R) (X : ℝ) -
            truncatedSingularSeries a K * fiberRealDensity (a : ℝ) (nuStar R) (X : ℝ)) ^ 2
        else 0 := by
      rw [← hS_card, show (S_im.card : ℝ) * T ^ 2 = ∑ _a ∈ S_im, T ^ 2 by
        rw [Finset.sum_const, nsmul_eq_mul]]
      refine Finset.sum_le_sum fun a ha ↦ ?_
      obtain ⟨p, hp_var, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hp_filt, hcop⟩ := Finset.mem_filter.mp hp_var
      obtain ⟨hp_bad, ha_nots⟩ := Finset.mem_filter.mp hp_filt
      obtain ⟨hp_sp, hmod, hN_lt⟩ := Finset.mem_filter.mp hp_bad
      have hp_leA : p ≤ A := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_sp).1).2
      have hσ := hfib hR2 hXpos (a := ((p : ℤ) : ℝ)) (by
        rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg p)]
        exact (Nat.cast_le.mpr hp_leA).trans hX_lb)
      have hs_gt : η < |truncatedSingularSeries (p : ℤ) K| := by
        by_contra! hle; exact ha_nots (mem_smallSingularSeriesSet_iff.mpr ⟨hmod, hle⟩)
      have hN_nn : 0 ≤ repCountWeighted (p : ℤ) (nuStar R) (X : ℝ) := by
        rw [repCountWeighted_def]; exact tsum_nonneg fun y ↦ by
          split_ifs
          exacts [cuspidalWeight_nonneg stdCuspidalW0_nonneg stdCuspidalW2_nonneg R _, le_rfl]
      have hdiff : T ≤ |repCountWeighted (p : ℤ) (nuStar R) (X : ℝ) -
          truncatedSingularSeries (p : ℤ) K *
            fiberRealDensity ((p : ℤ) : ℝ) (nuStar R) (X : ℝ)| := by
        rcases lt_abs.mp hs_gt with hs1 | hs2
        · have hprod : c_lb * η * Real.log R ≤
              truncatedSingularSeries (p : ℤ) K *
                fiberRealDensity ((p : ℤ) : ℝ) (nuStar R) (X : ℝ) :=
            (by ring : c_lb * η * Real.log R = η * (c_lb * Real.log R)).le.trans
              (mul_le_mul hs1.le hσ (by positivity) (by linarith))
          exact (by dsimp only [T] at hN_lt ⊢; linarith :
              T ≤ truncatedSingularSeries (p : ℤ) K *
                fiberRealDensity ((p : ℤ) : ℝ) (nuStar R) (X : ℝ) -
                repCountWeighted (p : ℤ) (nuStar R) (X : ℝ)).trans
            (by rw [abs_sub_comm]; exact le_abs_self _)
        · have hprod : c_lb * η * Real.log R ≤
              -(truncatedSingularSeries (p : ℤ) K *
                fiberRealDensity ((p : ℤ) : ℝ) (nuStar R) (X : ℝ)) :=
            (by ring : c_lb * η * Real.log R = η * (c_lb * Real.log R)).le.trans
              ((mul_le_mul hs2.le hσ (by positivity) (by linarith)).trans_eq (by ring))
          exact (by dsimp only [T] at hN_lt ⊢; linarith :
              T ≤ repCountWeighted (p : ℤ) (nuStar R) (X : ℝ) -
                truncatedSingularSeries (p : ℤ) K *
                  fiberRealDensity ((p : ℤ) : ℝ) (nuStar R) (X : ℝ)).trans
            (le_abs_self _)
      split_ifs with hc
      · exact (pow_le_pow_left₀ hT.le hdiff 2).trans_eq (sq_abs _)
      · exact absurd hcop hc
    exact (hsum_T.trans (hsumm.sum_le_tsum S_im fun _ _ ↦ by
      split_ifs <;> [exact sq_nonneg _; exact le_rfl])).trans hvar_bd_cop
  have hvar_div : (E_var.card : ℝ) / ((A : ℝ) / Real.log (A : ℝ)) ≤
      C_qvar / (η ^ 2 * Real.log R) := by
    have hlogXA : (1 : ℝ) / 3 * Real.log (A : ℝ) ≤ Real.log (X : ℝ) := by
      have h1 : ((A : ℝ) ^ ((1 : ℝ) / 3)) ≤ (X : ℝ) := Nat.le_ceil _
      exact ((Real.log_rpow hApos ((1 : ℝ) / 3)).symm.trans_le
        (Real.log_le_log (by positivity) h1))
    have hX3_log : (X : ℝ) ^ 3 / Real.log (X : ℝ) ≤ 24 * ((A : ℝ) / Real.log (A : ℝ)) := by
      have h1 : (X : ℝ) ^ 3 / Real.log (X : ℝ) ≤ (8 * (A : ℝ)) / ((1 : ℝ) / 3 * Real.log (A : ℝ)) :=
        div_le_div₀ (by positivity) hX_ub (by positivity) hlogXA
      exact h1.trans_eq (by ring)
    have hE_le : (E_var.card : ℝ) * T ^ 2 ≤
        24 * C_v * (C_l2 + 1) * ((A : ℝ) / Real.log (A : ℝ)) * Real.log R :=
      hvar_bd.trans (by
        calc C_v * (C_l2 + 1) * ((X : ℝ) ^ 3 / Real.log (X : ℝ)) * Real.log R
            ≤ C_v * (C_l2 + 1) * (24 * ((A : ℝ) / Real.log (A : ℝ))) * Real.log R := by gcongr
          _ = _ := by ring)
    have h1 : (E_var.card : ℝ) ≤ (24 * C_v * (C_l2 + 1) * Real.log R / T ^ 2) *
        ((A : ℝ) / Real.log (A : ℝ)) := by
      refine (le_div_iff₀ (pow_pos hT 2)).mpr hE_le |>.trans_eq (by ring)
    refine (div_le_iff₀ (by positivity : 0 < (A : ℝ) / Real.log (A : ℝ))).mpr (h1.trans_eq ?_)
    have : c_lb ≠ 0 := hc_lb.ne'; have : η ≠ 0 := hη.ne'; have : Real.log R ≠ 0 := hlogR_pos.ne'
    dsimp only [T, C_qvar]; field_simp; ring
  have htyp_bd := hTyp hA2 (by omega : 1 ≤ K) hK8j hη
  have hcard_bd : (E_bad.card : ℝ) / ((A : ℝ) / Real.log (A : ℝ)) ≤
      (E_small.card : ℝ) / ((A : ℝ) / Real.log (A : ℝ)) +
        (E_P.card : ℝ) / ((A : ℝ) / Real.log (A : ℝ)) +
        (E_var.card : ℝ) / ((A : ℝ) / Real.log (A : ℝ)) := by
    rw [← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hc : E_bad.card ≤ E_small.card + E_P.card + E_var.card :=
      (Finset.card_le_card hcover).trans ((Finset.card_union_le (E_small ∪ E_P) E_var).trans
        (Nat.add_le_add (Finset.card_union_le E_small E_P) le_rfl))
    exact_mod_cast hc
  have hK_absorb : (K : ℝ) ^ (-(1 : ℝ) / 24) ≤
      1 * (η ^ ((1.8 : ℝ) * j) + (A : ℝ) ^ δ * (K : ℝ) ^ (-(1.5 : ℝ) * j) +
        η ^ (-(0.2 : ℝ) * j) * (K : ℝ) ^ (-(0.8 : ℝ) * j) + (K : ℝ) ^ (-(1 : ℝ) / 24)) := by
    rw [one_mul]
    exact le_add_of_nonneg_of_le (by positivity) le_rfl
  have hE_small_eq : E_small = ((Finset.Icc 1 A).filter Nat.Prime).filter
      (fun p : ℕ ↦ (p : ℤ) ∈ smallSingularSeriesSet K η) := by
    ext p; simp only [E_small, S_P, Finset.mem_filter]
  have htyp_bd' : (E_small.card : ℝ) / ((A : ℝ) / Real.log (A : ℝ)) ≤
      C_t * (η ^ ((1.8 : ℝ) * j) + (A : ℝ) ^ δ * (K : ℝ) ^ (-(1.5 : ℝ) * j) +
        η ^ (-(0.2 : ℝ) * j) * (K : ℝ) ^ (-(0.8 : ℝ) * j) + (K : ℝ) ^ (-(1 : ℝ) / 24)) := by
    rw [hE_small_eq]; exact htyp_bd
  dsimp only [C_typ, R]
  calc (E_bad.card : ℝ) / ((A : ℝ) / Real.log (A : ℝ))
      ≤ (E_small.card : ℝ) / ((A : ℝ) / Real.log (A : ℝ)) +
          (E_P.card : ℝ) / ((A : ℝ) / Real.log (A : ℝ)) +
          (E_var.card : ℝ) / ((A : ℝ) / Real.log (A : ℝ)) := hcard_bd
    _ ≤ C_t * (η ^ ((1.8 : ℝ) * j) + (A : ℝ) ^ δ * (K : ℝ) ^ (-(1.5 : ℝ) * j) +
            η ^ (-(0.2 : ℝ) * j) * (K : ℝ) ^ (-(0.8 : ℝ) * j) + (K : ℝ) ^ (-(1 : ℝ) / 24)) +
          1 * (η ^ ((1.8 : ℝ) * j) + (A : ℝ) ^ δ * (K : ℝ) ^ (-(1.5 : ℝ) * j) +
            η ^ (-(0.2 : ℝ) * j) * (K : ℝ) ^ (-(0.8 : ℝ) * j) + (K : ℝ) ^ (-(1 : ℝ) / 24)) +
          C_qvar / (η ^ 2 * Real.log R) :=
        add_le_add (add_le_add htyp_bd' (hEP_bd.trans hK_absorb)) hvar_div
    _ = (C_t + 1) * (η ^ ((1.8 : ℝ) * j) + (A : ℝ) ^ δ * (K : ℝ) ^ (-(1.5 : ℝ) * j) +
            η ^ (-(0.2 : ℝ) * j) * (K : ℝ) ^ (-(0.8 : ℝ) * j) + (K : ℝ) ^ (-(1 : ℝ) / 24)) +
          C_qvar / (η ^ 2 * Real.log R) := by ring

/-! ### 3. Main Prime-Value Results (Theorem 1.2 and Remark 1.3 H3) -/

/-- Under `SixCubesQuantitativeHLHConjecture 1 δ k`, for every $\varepsilon > 0$ there exists
$C > 0$ such that the number of primes $p \le A$ in `hasseExceptionalSet` is at most
$C A / (\log A)^{2 - \varepsilon}$ for all integers $A \ge 2$ (`THM:main-result-on-prime-values`,
`main.tex:328--335`). -/
theorem exists_pos_card_primes_hasseExceptionalSet_le {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k)
    (hHLH : SixCubesQuantitativeHLHConjecture 1 δ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : ℕ}, 2 ≤ A →
      ((((Finset.Icc 1 A).filter Nat.Prime).filter
          (fun p : ℕ ↦ (p : ℤ) ∈ hasseExceptionalSet)).card : ℝ) ≤
        C * (A : ℝ) / (Real.log (A : ℝ)) ^ (2 - ε) := by
  set j : ℕ := Nat.ceil (20 / min ε 1) + 1
  have hj1 : 1 ≤ j := by omega
  have h20j_min : 20 / (j : ℝ) < min ε 1 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (j : ℝ))]
    have hm : 0 < min ε 1 := lt_min hε zero_lt_one
    have hj_gt : (20 : ℝ) / min ε 1 < (j : ℝ) := by
      have := Nat.le_ceil (20 / min ε 1); push_cast [j]; linarith
    nlinarith [(div_lt_iff₀ hm).mp hj_gt]
  set k' : ℕ := max k 5000
  set δ' : ℝ := min δ (1 / (16 * (j : ℝ)))
  have hδ'0 : 0 < δ' := lt_min hδ (by positivity)
  obtain ⟨c_lb, _, C_typ, hC_typ, C_qvar, hC_qvar, A₀, _, hquant⟩ :=
    exists_quant_prime_small_repCount_density_le j hj1 hδ'0 (min_le_right _ _) (le_max_right _ _)
      (hHLH.mono (min_le_left _ _) (le_max_left _ _))
  set α : ℝ := δ' / (300 * (k' : ℝ))
  have hα : 0 < α := by positivity
  set e_j : ℝ := -(1 : ℝ) + 20 / (j : ℝ)
  have he_j_neg : e_j < 0 := by dsimp only [e_j]; linarith [h20j_min.trans_le (min_le_right _ _)]
  have he_j_le : e_j ≤ -(1 - ε) := by
    dsimp only [e_j]; linarith [h20j_min.trans_le (min_le_left _ _)]
  have hc2 : 0 < (3 * (j : ℝ) - 1) * δ' := by
    have : (21 : ℝ) ≤ (j : ℝ) := by
      have := Nat.le_ceil (20 / min ε 1)
      have := le_div_self (by norm_num : (0 : ℝ) ≤ 20) (by positivity) (min_le_right ε 1)
      push_cast [j]; linarith
    nlinarith
  have hT2 : Tendsto
      (fun A : ℕ ↦ 2 ^ ((1.5 : ℝ) * j) * Real.log (A : ℝ) * (A : ℝ) ^ (-((3 * (j : ℝ) - 1) * δ')))
      atTop (nhds 0) := by
    simpa only [pow_one] using tendsto_const_mul_log_pow_rpow_neg (2 ^ ((1.5 : ℝ) * j)) 1 hc2
  have hT3 : Tendsto
      (fun A : ℕ ↦ 2 ^ ((0.8 : ℝ) * j) * (Real.log (A : ℝ)) ^ 3 *
        (A : ℝ) ^ (-(1.6 : ℝ) * j * δ'))
      atTop (nhds 0) := by
    simpa only [neg_mul] using tendsto_const_mul_log_pow_rpow_neg (2 ^ ((0.8 : ℝ) * j)) 3
      (by positivity : 0 < (1.6 : ℝ) * (j : ℝ) * δ')
  have hT4 : Tendsto
      (fun A : ℕ ↦ 2 ^ ((1 : ℝ) / 24) * Real.log (A : ℝ) * (A : ℝ) ^ (-(δ' / 12)))
      atTop (nhds 0) := by
    simpa only [pow_one] using
      tendsto_const_mul_log_pow_rpow_neg (2 ^ ((1 : ℝ) / 24)) 1 (by positivity : 0 < δ' / 12)
  obtain ⟨A₁, hA₁⟩ := eventually_atTop.mp <| (hT2.eventually (Iic_mem_nhds zero_lt_one)).and
    ((hT3.eventually (Iic_mem_nhds zero_lt_one)).and (hT4.eventually (Iic_mem_nhds zero_lt_one)))
  set A_thr : ℕ := max (max A₀ A₁) 4
  set C_big : ℝ := (C_typ + C_qvar) * α ^ e_j + 3 * C_typ
  set C_small : ℝ := max ((Real.log 2) ^ (2 - ε)) ((Real.log (A_thr : ℝ)) ^ (2 - ε))
  refine ⟨max C_big C_small, by positivity, fun {A} hA2 ↦ ?_⟩
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast hA2)
  have hrpow_pos : 0 < (Real.log (A : ℝ)) ^ (2 - ε) := Real.rpow_pos_of_pos hlogA_pos _
  by_cases hA_thr : A_thr ≤ A
  · obtain ⟨hK2, _, hlogR1, hR_le_A, hR_lb, hdens_A⟩ :=
      hquant ((le_max_left A₀ A₁ |>.trans (le_max_left _ 4)).trans hA_thr)
    obtain ⟨hbd2, hbd3, hbd4⟩ :=
      hA₁ A ((le_max_right A₀ A₁ |>.trans (le_max_left _ 4)).trans hA_thr)
    have hlog4 : 1 ≤ Real.log 4 := by
      have h1 : Real.log (2⁻¹ : ℝ) ≤ (2⁻¹ : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      rw [Real.log_inv] at h1
      have h2 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith
    have hlogA1 : 1 ≤ Real.log (A : ℝ) := hlog4.trans (Real.log_le_log (by norm_num)
      (by exact_mod_cast (le_max_right _ 4).trans hA_thr))
    set X := Nat.ceil ((A : ℝ) ^ ((1 : ℝ) / 3))
    set K := Nat.floor ((A : ℝ) ^ (2 * δ'))
    set R : ℝ := (X : ℝ) ^ (δ' / (100 * (k' : ℝ)))
    set η : ℝ := (Real.log R) ^ (-(10 : ℝ) / (j : ℝ))
    have hlogR_pos : 0 < Real.log R := by linarith
    have hlogR_ej : (Real.log R) ^ e_j ≤ α ^ e_j * (Real.log (A : ℝ)) ^ (-(1 - ε)) := by
      have hlogR_ge : α * Real.log (A : ℝ) ≤ Real.log R :=
        (Real.log_rpow hApos α).symm ▸ Real.log_le_log (by positivity) hR_lb
      calc (Real.log R) ^ e_j ≤ (α * Real.log (A : ℝ)) ^ e_j :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hlogR_ge he_j_neg.le
        _ = α ^ e_j * (Real.log (A : ℝ)) ^ e_j := Real.mul_rpow hα.le hlogA_pos.le
        _ ≤ α ^ e_j * (Real.log (A : ℝ)) ^ (-(1 - ε)) := by gcongr
    have hK_neg_bd : ∀ {c : ℝ}, 0 ≤ c → (K : ℝ) ^ (-c) ≤ 2 ^ c * (A : ℝ) ^ (-(2 * δ' * c)) :=
      fun hc ↦ (floor_rpow_bounds (by
        have hA2K : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
        linarith [Nat.floor_le (by positivity : 0 ≤ (A : ℝ) ^ (2 * δ'))])).2.2.2 hc
    have ht1 : η ^ ((1.8 : ℝ) * j) ≤ α ^ e_j * (Real.log (A : ℝ)) ^ (-(1 - ε)) := by
      have h1 : η ^ ((1.8 : ℝ) * j) = (Real.log R) ^ (-(18 : ℝ)) := by
        dsimp only [η]; rw [← Real.rpow_mul hlogR_pos.le]; congr 1
        have hj0 : (j : ℝ) ≠ 0 := by positivity
        field_simp; ring
      have : (0 : ℝ) < 20 / (j : ℝ) := by positivity
      rw [h1]; exact (Real.rpow_le_rpow_of_exponent_le hlogR1 (by dsimp only [e_j]; linarith)).trans
        hlogR_ej
    have ht2 : (A : ℝ) ^ δ' * (K : ℝ) ^ (-(1.5 : ℝ) * j) ≤ (Real.log (A : ℝ)) ^ (-(1 - ε)) :=
      le_log_rpow_neg_of_mul_log_le hlogA1 hε <| by
        have hK_neg : (K : ℝ) ^ (-(1.5 : ℝ) * j) ≤
            2 ^ ((1.5 : ℝ) * j) * (A : ℝ) ^ (-3 * (j : ℝ) * δ') := by
          simpa only [show -(1.5 : ℝ) * (j : ℝ) = -((1.5 : ℝ) * (j : ℝ)) by ring,
            show -(2 * δ' * ((1.5 : ℝ) * j)) = -3 * (j : ℝ) * δ' by ring] using
            hK_neg_bd (c := (1.5 : ℝ) * j) (by positivity)
        calc _ ≤ ((A : ℝ) ^ δ' * (2 ^ ((1.5 : ℝ) * j) * (A : ℝ) ^ (-3 * (j : ℝ) * δ'))) *
                Real.log (A : ℝ) := by gcongr
          _ = 2 ^ ((1.5 : ℝ) * j) * Real.log (A : ℝ) * (A : ℝ) ^ (-((3 * (j : ℝ) - 1) * δ')) := by
              rw [show (A : ℝ) ^ δ' * (2 ^ ((1.5 : ℝ) * j) * (A : ℝ) ^ (-3 * (j : ℝ) * δ')) *
                  Real.log (A : ℝ) = 2 ^ ((1.5 : ℝ) * j) * Real.log (A : ℝ) *
                  ((A : ℝ) ^ δ' * (A : ℝ) ^ (-3 * (j : ℝ) * δ')) by ring,
                ← Real.rpow_add hApos]; congr 2; ring
          _ ≤ 1 := hbd2
    have ht3 : η ^ (-(0.2 : ℝ) * j) * (K : ℝ) ^ (-(0.8 : ℝ) * j) ≤
        (Real.log (A : ℝ)) ^ (-(1 - ε)) := le_log_rpow_neg_of_mul_log_le hlogA1 hε <| by
      have hη_eq : η ^ (-(0.2 : ℝ) * j) = (Real.log R) ^ 2 := by
        dsimp only [η]; rw [← Real.rpow_mul hlogR_pos.le, ← Real.rpow_natCast (Real.log R) 2]
        congr 1; have hj0 : (j : ℝ) ≠ 0 := by positivity
        field_simp; ring
      have hlogR_A : Real.log R ≤ Real.log (A : ℝ) := Real.log_le_log (by linarith) hR_le_A
      have hK_neg : (K : ℝ) ^ (-(0.8 : ℝ) * j) ≤
          2 ^ ((0.8 : ℝ) * j) * (A : ℝ) ^ (-(1.6 : ℝ) * j * δ') := by
        simpa only [show -(0.8 : ℝ) * (j : ℝ) = -((0.8 : ℝ) * (j : ℝ)) by ring,
          show -(2 * δ' * ((0.8 : ℝ) * j)) = -(1.6 : ℝ) * j * δ' by ring] using
          hK_neg_bd (c := (0.8 : ℝ) * j) (by positivity)
      calc _ ≤ ((Real.log (A : ℝ)) ^ 2 * (2 ^ ((0.8 : ℝ) * j) *
              (A : ℝ) ^ (-(1.6 : ℝ) * j * δ'))) * Real.log (A : ℝ) := by rw [hη_eq]; gcongr
        _ = 2 ^ ((0.8 : ℝ) * j) * (Real.log (A : ℝ)) ^ 3 * (A : ℝ) ^ (-(1.6 : ℝ) * j * δ') := by
            ring
        _ ≤ 1 := hbd3
    have ht4 : (K : ℝ) ^ (-(1 : ℝ) / 24) ≤ (Real.log (A : ℝ)) ^ (-(1 - ε)) :=
      le_log_rpow_neg_of_mul_log_le hlogA1 hε <| by
        have hK_neg : (K : ℝ) ^ (-(1 : ℝ) / 24) ≤
            2 ^ ((1 : ℝ) / 24) * (A : ℝ) ^ (-(δ' / 12)) := by
          simpa only [show -(1 : ℝ) / 24 = -((1 : ℝ) / 24) by ring,
            show -(2 * δ' * ((1 : ℝ) / 24)) = -(δ' / 12) by ring] using
            hK_neg_bd (c := (1 : ℝ) / 24) (by norm_num)
        exact (mul_le_mul_of_nonneg_right hK_neg hlogA_pos.le).trans_eq (by ring) |>.trans hbd4
    have hqvar : C_qvar / (η ^ 2 * Real.log R) ≤
        C_qvar * α ^ e_j * (Real.log (A : ℝ)) ^ (-(1 - ε)) := by
      have h1 : (η ^ 2 * Real.log R)⁻¹ = (Real.log R) ^ e_j := by
        dsimp only [η, e_j]
        rw [← Real.rpow_natCast ((Real.log R) ^ (-(10 : ℝ) / (j : ℝ))) 2,
          ← Real.rpow_mul hlogR_pos.le]
        conv_lhs => arg 1; rhs; rw [← Real.rpow_one (Real.log R)]
        rw [← Real.rpow_add hlogR_pos, ← Real.rpow_neg hlogR_pos.le]; congr 1; ring
      rw [div_eq_mul_inv, h1]
      exact (mul_le_mul_of_nonneg_left hlogR_ej hC_qvar.le).trans_eq (by ring)
    have hsub := filter_primes_hasseExceptionalSet_subset A (R := R) (X := (X : ℝ))
      (t := (c_lb / 2) * η * Real.log R) (by positivity)
    have hratio : ((((Finset.Icc 1 A).filter Nat.Prime).filter
          (fun p : ℕ ↦ (p : ℤ) ∈ hasseExceptionalSet)).card : ℝ) /
          ((A : ℝ) / Real.log (A : ℝ)) ≤ C_big / (Real.log (A : ℝ)) ^ (1 - ε) := by
      have h1 := (div_le_div_of_nonneg_right
        ((Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hsub)) (by positivity)).trans
        (hdens_A (by positivity : 0 < η))
      have hsum := mul_le_mul_of_nonneg_left (show η ^ ((1.8 : ℝ) * j) +
          (A : ℝ) ^ δ' * (K : ℝ) ^ (-(1.5 : ℝ) * j) +
          η ^ (-(0.2 : ℝ) * j) * (K : ℝ) ^ (-(0.8 : ℝ) * j) + (K : ℝ) ^ (-(1 : ℝ) / 24) ≤
          α ^ e_j * (Real.log (A : ℝ)) ^ (-(1 - ε)) +
            3 * (Real.log (A : ℝ)) ^ (-(1 - ε)) by linarith) hC_typ.le
      conv_rhs => rw [div_eq_mul_inv, ← Real.rpow_neg hlogA_pos.le]
      have : C_big * (Real.log (A : ℝ)) ^ (-(1 - ε)) =
          C_typ * (α ^ e_j * (Real.log (A : ℝ)) ^ (-(1 - ε)) +
            3 * (Real.log (A : ℝ)) ^ (-(1 - ε))) +
          C_qvar * α ^ e_j * (Real.log (A : ℝ)) ^ (-(1 - ε)) := by dsimp only [C_big]; ring
      linarith
    have hdiv_eq : ((A : ℝ) / Real.log (A : ℝ)) * (C_big / (Real.log (A : ℝ)) ^ (1 - ε)) =
        C_big * (A : ℝ) / (Real.log (A : ℝ)) ^ (2 - ε) := by
      rw [div_mul_div_comm, mul_comm (A : ℝ) C_big]
      congr 1; conv_lhs => lhs; rw [← Real.rpow_one (Real.log (A : ℝ))]
      rw [← Real.rpow_add hlogA_pos]; congr 1; ring
    have hcard :=
      ((div_le_iff₀ (by positivity : 0 < (A : ℝ) / Real.log (A : ℝ))).mp hratio).trans_eq
        ((mul_comm _ _).trans hdiv_eq)
    exact hcard.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hApos.le) hrpow_pos.le)
  · push Not at hA_thr
    have hlog_le : (Real.log (A : ℝ)) ^ (2 - ε) ≤ C_small := by
      dsimp only [C_small]
      by_cases h2ε : 0 ≤ 2 - ε
      · exact (Real.rpow_le_rpow hlogA_pos.le
          (Real.log_le_log hApos (by exact_mod_cast hA_thr.le)) h2ε).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos (Real.log_pos (by norm_num))
          (Real.log_le_log (by norm_num) (by exact_mod_cast hA2)) (le_of_not_ge h2ε)).trans
          (le_max_left _ _)
    have hcard_le : ((((Finset.Icc 1 A).filter Nat.Prime).filter
          (fun p : ℕ ↦ (p : ℤ) ∈ hasseExceptionalSet)).card : ℝ) ≤ (A : ℝ) := by
      have h1 : (((Finset.Icc 1 A).filter Nat.Prime).filter
            (fun p : ℕ ↦ (p : ℤ) ∈ hasseExceptionalSet)).card ≤ A :=
        ((Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)).trans_eq (Nat.card_Icc 1 A)
      exact_mod_cast h1
    exact (le_div_iff₀ hrpow_pos).mpr <|
      (mul_le_mul hcard_le hlog_le hrpow_pos.le hApos.le).trans <|
        (show (A : ℝ) * C_small = C_small * (A : ℝ) by ring).le.trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hApos.le)

/-- Under `SixCubesQuantitativeHLHConjecture 1 δ k`, for any $g : \mathbb{Z} \to \mathbb{R}$ with
$g(a) \to 0$ as $|a| \to \infty$, almost all locally admissible primes $p \not\equiv \pm 4 \pmod 9$
admit a finite set $S \subset \mathbb{Z}^3$ of solutions to $y_0^3 + y_1^3 + y_2^3 = p$ with
$|S| \ge g(p) \log(1 + p)$ (Remark 1.3, H3, `main.tex:376`). -/
theorem card_solutions_ge_mul_log_almost_every_prime {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k)
    (hHLH : SixCubesQuantitativeHLHConjecture 1 δ k) (g : ℤ → ℝ)
    (hg : Filter.Tendsto g Filter.cofinite (nhds 0)) :
    Filter.Tendsto
      (fun A : ℕ ↦
        ((((Finset.Icc 1 A).filter Nat.Prime).filter fun p : ℕ ↦
          ¬ ((p : ℤ) ≡ 4 [ZMOD 9] ∨ (p : ℤ) ≡ -4 [ZMOD 9]) ∧
            ¬ ∃ S : Finset (Fin 3 → ℤ),
              (∀ y ∈ S, sumThreeCubes y = (p : ℤ)) ∧
                g (p : ℤ) * Real.log (1 + (p : ℝ)) ≤ (S.card : ℝ)).card : ℝ) /
          (((Finset.Icc 1 A).filter Nat.Prime).card : ℝ))
      Filter.atTop (nhds 0) := by
  set k' : ℕ := max k 5000
  set δ' : ℝ := min δ (1 / 640)
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  obtain ⟨c_lb, hc_lb, C_typ, hC_typ, C_qvar, _, A₀, hA₀2, hquant⟩ :=
    exists_quant_prime_small_repCount_density_le 40 (by decide) hδ'0
      ((min_le_right δ (1 / 640)).trans_eq (by norm_num)) (le_max_right _ _)
      (hHLH.mono (min_le_left _ _) (le_max_left _ _))
  obtain ⟨_, _, C_inf, _, _, _, hC_inf, _, _, _, hInf, _⟩ := exists_nuStar_constants
  obtain ⟨c_pi, hc_pi, hpi⟩ := exists_pos_le_card_primes
  set c₂ : ℝ := (c_lb * δ') / (1200 * C_inf * (k' : ℝ))
  have hc₂ : 0 < c₂ := by positivity
  rw [Metric.tendsto_atTop]; intro ε hε
  set ε' : ℝ := ε * c_pi
  have hε' : 0 < ε' := mul_pos hε hc_pi
  set η : ℝ := min (1 / 2) ((ε' / (8 * C_typ)) ^ ((1 : ℝ) / 72))
  have hη : 0 < η := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hη72 : C_typ * η ^ (72 : ℝ) ≤ ε' / 8 := by
    have hpow : η ^ (72 : ℝ) ≤ ε' / (8 * C_typ) :=
      (Real.rpow_le_rpow hη.le (min_le_right _ _) (by norm_num)).trans_eq
        (by rw [← Real.rpow_mul (by positivity)]; norm_num)
    exact (mul_le_mul_of_nonneg_left hpow hC_typ.le).trans_eq (by field_simp)
  have hFg_fin : ({a : ℤ | c₂ * η < g a}).Finite := by
    have hmem : {a : ℤ | g a < c₂ * η} ∈ cofinite := hg (Iio_mem_nhds (by positivity))
    refine (mem_cofinite.mp hmem).subset fun a ha ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at ha ⊢; exact ha.le
  set F_g : Finset ℤ := hFg_fin.toFinset
  have htyp_tend := tendsto_const_mul_zero C_typ
    (tendsto_typ_err (α := δ') (γ := 2 * δ') (by positivity) (by nlinarith) η)
  have hR_tend : Tendsto
      (fun A : ℕ ↦ (Nat.ceil ((A : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) ^ (δ' / (100 * (k' : ℝ))))
      atTop atTop := tendsto_atTop_atTop.mpr fun B ↦ by
    obtain ⟨A₁, hA₁⟩ := tendsto_atTop_atTop.mp
      (tendsto_rpow_natCast_atTop (by positivity : 0 < δ' / (300 * (k' : ℝ)))) B
    exact ⟨max A₁ A₀, fun A hA ↦ (hA₁ A ((le_max_left A₁ A₀).trans hA)).trans
      (hquant ((le_max_right A₁ A₀).trans hA)).2.2.2.2.1⟩
  have hqvar_tend : Tendsto (fun A : ℕ ↦ C_qvar / (η ^ 2 * Real.log
      ((Nat.ceil ((A : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) ^ (δ' / (100 * (k' : ℝ)))))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((Real.tendsto_log_atTop.comp hR_tend).const_mul_atTop (pow_pos hη 2))
  have hFg_tend : Tendsto
      (fun A : ℕ ↦ (F_g.card : ℝ) / ((A : ℝ) / Real.log (A : ℝ))) atTop (nhds 0) :=
    (tendsto_const_mul_log_pow_rpow_neg (F_g.card : ℝ) 1 one_pos).congr fun A ↦ by
      rw [pow_one, Real.rpow_neg_one, div_div_eq_mul_div]; ring
  obtain ⟨A₁, hA₁⟩ := eventually_atTop.mp <| (eventually_ge_atTop A₀).and
    ((htyp_tend.eventually (Iic_mem_nhds (by linarith : 0 < ε' / 8))).and
      ((hqvar_tend.eventually (Iic_mem_nhds (by linarith : 0 < ε' / 4))).and
        (hFg_tend.eventually (Iic_mem_nhds (by linarith : 0 < ε' / 4)))))
  refine ⟨A₁, fun A hA ↦ ?_⟩
  obtain ⟨hA_A₀, htyp_le, hqvar_le, hFg_le⟩ := hA₁ A hA
  obtain ⟨_, hR2, _, _, hR_lb, hdens_A⟩ := hquant hA_A₀
  have hA2 : 2 ≤ A := hA₀2.trans hA_A₀
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast hA2)
  have hpi_A : c_pi * ((A : ℝ) / Real.log (A : ℝ)) ≤
      (((Finset.Icc 1 A).filter Nat.Prime).card : ℝ) :=
    (hpi hA2).trans_eq' (by ring)
  set X := Nat.ceil ((A : ℝ) ^ ((1 : ℝ) / 3))
  set K := Nat.floor ((A : ℝ) ^ (2 * δ'))
  set R : ℝ := (X : ℝ) ^ (δ' / (100 * (k' : ℝ)))
  set S_P := (Finset.Icc 1 A).filter Nat.Prime
  set E_bad := S_P.filter fun p : ℕ ↦
    ¬ ((p : ℤ) ≡ 4 [ZMOD 9] ∨ (p : ℤ) ≡ -4 [ZMOD 9]) ∧ ¬ ∃ S : Finset (Fin 3 → ℤ),
      (∀ y ∈ S, sumThreeCubes y = (p : ℤ)) ∧ g (p : ℤ) * Real.log (1 + (p : ℝ)) ≤ (S.card : ℝ)
  set E_Fg := S_P.filter fun p : ℕ ↦ (p : ℤ) ∈ F_g
  set E_rep := S_P.filter fun p : ℕ ↦
    ¬ ((p : ℤ) ≡ 4 [ZMOD 9] ∨ (p : ℤ) ≡ -4 [ZMOD 9]) ∧
      repCountWeighted (p : ℤ) (nuStar R) (X : ℝ) < (c_lb / 2) * η * Real.log R
  have hcover : E_bad ⊆ E_Fg ∪ E_rep := fun p hp ↦ by
    obtain ⟨hp_sp, hmod, hnoS⟩ := Finset.mem_filter.mp hp
    by_cases hp_Fg : p ∈ E_Fg
    · exact Finset.mem_union_left _ hp_Fg
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp_sp, hmod, ?_⟩)
      by_contra! hrep_ge
      have hg_le : g (p : ℤ) ≤ c₂ * η := by
        by_contra! hgt; exact hp_Fg (Finset.mem_filter.mpr ⟨hp_sp, hFg_fin.mem_toFinset.mpr hgt⟩)
      set B_R := annularSupportBound (nuStar R)
      set Box := Fintype.piFinset fun _ : Fin 3 ↦
        Finset.Icc (-((B_R * X : ℕ) : ℤ)) (B_R * X : ℕ)
      set S := Box.filter fun y ↦ sumThreeCubes y = (p : ℤ)
      have hp_leA : (p : ℝ) ≤ (A : ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_sp).1).2
      have hlog_cmp : Real.log (1 + (p : ℝ)) ≤ (600 * (k' : ℝ) / δ') * Real.log R := by
        have h1p : 1 + (p : ℝ) ≤ (A : ℝ) ^ 2 := by
          have : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2
          nlinarith
        have hlog1 : Real.log (1 + (p : ℝ)) ≤ 2 * Real.log (A : ℝ) :=
          (Real.log_le_log (by positivity) h1p).trans_eq (by rw [Real.log_pow]; norm_num)
        have hlog2 : (δ' / (300 * (k' : ℝ))) * Real.log (A : ℝ) ≤ Real.log R :=
          (Real.log_rpow hApos _).symm ▸ Real.log_le_log (by positivity) hR_lb
        have : (k' : ℝ) ≠ 0 := by positivity
        have : δ' ≠ 0 := hδ'0.ne'
        calc Real.log (1 + (p : ℝ)) ≤ 2 * Real.log (A : ℝ) := hlog1
          _ = (600 * (k' : ℝ) / δ') * ((δ' / (300 * (k' : ℝ))) * Real.log (A : ℝ)) := by
              field_simp; ring
          _ ≤ (600 * (k' : ℝ) / δ') * Real.log R := by gcongr
      have hS_ge : g (p : ℤ) * Real.log (1 + (p : ℝ)) ≤ (S.card : ℝ) := by
        have hlog1p_nn : 0 ≤ Real.log (1 + (p : ℝ)) :=
          Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (p : ℝ) by positivity])
        have : (k' : ℝ) ≠ 0 := by positivity
        have : δ' ≠ 0 := hδ'0.ne'
        have : C_inf ≠ 0 := hC_inf.ne'
        calc g (p : ℤ) * Real.log (1 + (p : ℝ))
            ≤ (c₂ * η) * ((600 * (k' : ℝ) / δ') * Real.log R) :=
              (mul_le_mul_of_nonneg_right hg_le hlog1p_nn).trans (by gcongr)
          _ = ((c_lb / 2) * η * Real.log R) / C_inf := by dsimp only [c₂]; field_simp; ring
          _ ≤ repCountWeighted (p : ℤ) (nuStar R) (X : ℝ) / C_inf := by gcongr
          _ ≤ (S.card : ℝ) := (div_le_iff₀ hC_inf).mpr
              (repCountWeighted_le_card_box_mul hR2 (Nat.ceil_pos.mpr (by positivity)) hInf)
      exact hnoS ⟨S, fun y hy ↦ (Finset.mem_filter.mp hy).2, hS_ge⟩
  have hEFg_card : E_Fg.card ≤ F_g.card := Finset.card_le_card_of_injOn (fun p ↦ (p : ℤ))
    (fun p hp ↦ (Finset.mem_filter.mp hp).2) fun _ _ _ _ h ↦ Int.ofNat.inj h
  have hrep_bd : (E_rep.card : ℝ) / ((A : ℝ) / Real.log (A : ℝ)) ≤ ε' / 2 := by
    have h1 := hdens_A hη
    rw [show (1.8 : ℝ) * ((40 : ℕ) : ℝ) = 72 by norm_num,
      show -(1.5 : ℝ) * ((40 : ℕ) : ℝ) = -(60 : ℝ) by norm_num,
      show -(0.2 : ℝ) * ((40 : ℕ) : ℝ) = -(8 : ℝ) by norm_num,
      show -(0.8 : ℝ) * ((40 : ℕ) : ℝ) = -(32 : ℝ) by norm_num] at h1
    have hmul : C_typ * (η ^ (72 : ℝ) + ((A : ℝ) ^ δ' * (K : ℝ) ^ (-(60 : ℝ)) +
        η ^ (-(8 : ℝ)) * (K : ℝ) ^ (-(32 : ℝ)) + (K : ℝ) ^ (-(1 : ℝ) / 24))) ≤
        ε' / 8 + ε' / 8 := by rw [mul_add]; exact add_le_add hη72 htyp_le
    dsimp only [X, K, R] at h1 hmul ⊢; linarith
  have hE_bad_bd : (E_bad.card : ℝ) ≤ (F_g.card : ℝ) + (E_rep.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcover).trans
      ((Finset.card_union_le E_Fg E_rep).trans (Nat.add_le_add hEFg_card le_rfl))
  have hE_ratio : (E_bad.card : ℝ) / ((A : ℝ) / Real.log (A : ℝ)) ≤ (3 : ℝ) / 4 * ε' := by
    have h1 : (E_bad.card : ℝ) / ((A : ℝ) / Real.log (A : ℝ)) ≤
        (F_g.card : ℝ) / ((A : ℝ) / Real.log (A : ℝ)) +
          (E_rep.card : ℝ) / ((A : ℝ) / Real.log (A : ℝ)) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right hE_bad_bd (by positivity)
    linarith
  have h_final : (E_bad.card : ℝ) / (S_P.card : ℝ) ≤ (3 : ℝ) / 4 * ε := by
    have hdiv := div_le_div_of_nonneg_left (Nat.cast_nonneg E_bad.card) (by positivity) hpi_A
    refine hdiv.trans ?_
    rw [div_mul_eq_div_div_swap, div_le_iff₀ hc_pi]
    exact hE_ratio.trans_eq (by dsimp only [ε']; ring)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  dsimp only [S_P] at h_final
  linarith

end Papers.arxiv_2304_08674
