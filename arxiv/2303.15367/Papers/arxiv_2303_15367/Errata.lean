module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoin Hurley, François Pirot, "Uniformly
   Random Colourings of Sparse Graphs", arXiv:2303.15367 (v1), https://arxiv.org/abs/2303.15367,
   DOI: https://doi.org/10.1145/3564246.3585242. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Papers.arxiv_2303_15367.BernoulliDomination
public import Papers.arxiv_2303_15367.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration

/-!
# Mathematical Counterexamples for Source Discrepancies

This module formalizes four explicit counterexamples to claims or proof steps in Hurley and
Pirot, *Uniformly Random Colourings of Sparse Graphs* (`arXiv:2303.15367v1`), all proved under
standard Lean axioms.

## Main declarations

- `erratum_concentration_six_mul_counterexample`: disproves the linear-regime specialization
  `P(X ≥ σ) ≤ exp (-σ)` for `σ ≥ 6 μ` in Theorem 3.3 (`thm:concentration`, HuPi23.tex:669-671)
  via `Bin(30000, 1 / 1000)` at `σ = 180 = 6 μ`.
- `erratum_percolation_six_mul_counterexample`: disproves Lemma 3.9 (`lem:percolation`,
  HuPi23.tex:811-819) under the stated threshold `s ≥ max {6 p Δ, 3 ln Δ}` at depth `f = 1`,
  `Δ = 30000`, `p = 1 / 1000`, `s = 180`.
- `erratum_count_missing_min_degree_counterexample`: disproves Theorem 2.12 (`thm:count`,
  HuPi23.tex:530-537, 1297-1324) without a minimum-degree lower bound, using the star graph
  `K_{1, 600}` with `Δ = 600` and `d = 99`.
- `erratum_mol_list_conc_full_graph_pos_corr_counterexample`: disproves the negative-correlation
  and coupling inequalities (`eq:negative-correlation` and `eq:coupling`, HuPi23.tex:1354-1363)
  in the proof of Lemma 3.7 (`lem:MOL-list-conc`) for uniformly random extensions to the full
  graph `G`, using the 5-vertex path `P_5`, `v = 2`, and `k = 3`.
-/

public section

open MeasureTheory ProbabilityTheory Real SimpleGraph Finset
open scoped ProbabilityTheory BigOperators NNReal

namespace Papers.arxiv_2303_15367

/-! ### Errata 1 & 2: Binomial Counterexample for `thm:concentration` and `lem:percolation` -/

section ConcentrationAndPercolationErrata

private lemma factorial_le_mul_pow_div_exp :
    ∀ n : ℕ, 1 ≤ n → (n.factorial : ℝ) ≤ (n : ℝ) * ((n : ℝ) ^ n) / Real.exp ((n - 1 : ℕ) : ℝ)
  | 0, hn => by omega
  | 1, _ => by simp
  | n + 2, _ => by
    have ih := factorial_le_mul_pow_div_exp (n + 1) (by omega)
    have hfac : ((n + 2).factorial : ℝ) = (n + 2 : ℝ) * ((n + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hpos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
    have hdiv_le : ((n + 1 : ℝ) / (n + 2 : ℝ)) ≤ Real.exp (-(1 / (n + 2 : ℝ))) := by
      have h1 : 1 + (-(1 / (n + 2 : ℝ))) ≤ Real.exp (-(1 / (n + 2 : ℝ))) := by
        linarith [Real.add_one_le_exp (-(1 / (n + 2 : ℝ)))]
      have h2 : (n + 1 : ℝ) / (n + 2 : ℝ) = 1 + (-(1 / (n + 2 : ℝ))) := by field_simp; ring
      linarith
    have hpow_le : ((n + 1 : ℝ) / (n + 2 : ℝ)) ^ (n + 2) ≤ Real.exp (-1) := by
      have h1 := pow_le_pow_left₀ (by positivity) hdiv_le (n + 2)
      rw [← Real.exp_nat_mul] at h1
      have h2 : ((n + 2 : ℕ) : ℝ) * -(1 / (n + 2 : ℝ)) = -1 := by
        push_cast; field_simp
      rwa [h2] at h1
    have hpow_mul : (n + 1 : ℝ) ^ (n + 2) ≤ (n + 2 : ℝ) ^ (n + 2) / Real.exp 1 := by
      rw [div_pow, div_le_iff₀ (by positivity)] at hpow_le
      rw [le_div_iff₀ (Real.exp_pos 1), Real.exp_neg] at *
      have h3 : (n + 1 : ℝ) ^ (n + 2) * Real.exp 1 ≤
          (Real.exp 1)⁻¹ * (n + 2 : ℝ) ^ (n + 2) * Real.exp 1 :=
        mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos 1).le
      have h4 : (Real.exp 1)⁻¹ * (n + 2 : ℝ) ^ (n + 2) * Real.exp 1 = (n + 2 : ℝ) ^ (n + 2) := by
        field_simp
      linarith
    have hexp_succ : Real.exp ((n + 1 : ℕ) : ℝ) = Real.exp (n : ℝ) * Real.exp 1 := by
      rw [← Real.exp_add]; push_cast; ring_nf
    rw [hfac]
    calc (n + 2 : ℝ) * ((n + 1).factorial : ℝ)
        ≤ (n + 2 : ℝ) * ((n + 1 : ℝ) * (n + 1 : ℝ) ^ (n + 1) / Real.exp (n : ℝ)) := by
          exact mul_le_mul_of_nonneg_left (by simpa using ih) hpos.le
      _ = (n + 2 : ℝ) * ((n + 1 : ℝ) ^ (n + 2) / Real.exp (n : ℝ)) := by
          ring
      _ ≤ (n + 2 : ℝ) * (((n + 2 : ℝ) ^ (n + 2) / Real.exp 1) / Real.exp (n : ℝ)) := by
          gcongr
      _ = ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) ^ (n + 2)) /
            Real.exp ((n + 2 - 1 : ℕ) : ℝ) := by
          rw [show (n + 2 - 1 : ℕ) = n + 1 by omega, hexp_succ]; push_cast; ring

private lemma descFactorial_ge_pow (n k : ℕ) : (n - k) ^ k ≤ n.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, pow_succ]
    have h1 : (n - (k + 1)) ^ k ≤ (n - k) ^ k := Nat.pow_le_pow_left (by omega) k
    have h2 : n - (k + 1) ≤ n - k := by omega
    calc (n - (k + 1)) ^ k * (n - (k + 1))
        ≤ (n - k) ^ k * (n - k) := Nat.mul_le_mul h1 h2
      _ ≤ n.descFactorial k * (n - k) := Nat.mul_le_mul_right _ ih
      _ = (n - k) * n.descFactorial k := Nat.mul_comm _ _

private lemma binom_tail_lower_bound :
    Real.exp (-180) <
      (Nat.choose 30000 180 : ℝ) * (1 / 1000 : ℝ) ^ 180 * (999 / 1000 : ℝ) ^ 29820 := by
  have hdesc : (29820 : ℝ) ^ 180 ≤ (Nat.descFactorial 30000 180 : ℝ) := by
    exact_mod_cast descFactorial_ge_pow 30000 180
  have hchoose_mul :
      (Nat.descFactorial 30000 180 : ℝ) =
        ((180 : ℕ).factorial : ℝ) * (Nat.choose 30000 180 : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose 30000 180
  have hfac_pos : (0 : ℝ) < ((180 : ℕ).factorial : ℝ) := by positivity
  have hchoose : (29820 : ℝ) ^ 180 / ((180 : ℕ).factorial : ℝ) ≤ (Nat.choose 30000 180 : ℝ) := by
    rw [div_le_iff₀ hfac_pos]; linarith
  have hfac_le : ((180 : ℕ).factorial : ℝ) ≤ (180 : ℝ) * (180 : ℝ) ^ 180 / Real.exp 179 := by
    have h := factorial_le_mul_pow_div_exp 180 (by omega)
    have hsub : ((180 - 1 : ℕ) : ℝ) = 179 := by norm_num
    have h180 : ((180 : ℕ) : ℝ) = 180 := by norm_num
    rwa [hsub, h180] at h
  have h999_base : Real.exp (-(1 / 999 : ℝ)) ≤ (999 / 1000 : ℝ) := by
    have h1 : (1000 / 999 : ℝ) ≤ Real.exp (1 / 999 : ℝ) := by
      have h := Real.add_one_le_exp (1 / 999 : ℝ)
      linarith
    rw [Real.exp_neg]
    have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 1000 / 999) h1
    simpa using h2
  have h999 : Real.exp (-30) ≤ (999 / 1000 : ℝ) ^ 29820 := by
    have h1 := pow_le_pow_left₀ (Real.exp_pos _).le h999_base 29820
    rw [← Real.exp_nat_mul] at h1
    exact (Real.exp_le_exp.mpr (by norm_num)).trans h1
  have he_gt : (271828 / 100000 : ℝ) < Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have he_lt : Real.exp 1 < (271829 / 100000 : ℝ) := by
    linarith [Real.exp_one_lt_d9]
  have hchunk : (1235 / 1000 : ℝ) < Real.exp 11 * (497 / 3000 : ℝ) ^ 6 := by
    have h11 : (271828 / 100000 : ℝ) ^ 11 < Real.exp 11 := by
      have h := pow_lt_pow_left₀ he_gt (by norm_num) (show (11 : ℕ) ≠ 0 by norm_num)
      rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h
    have hnum : (1235 / 1000 : ℝ) < (271828 / 100000 : ℝ) ^ 11 * (497 / 3000 : ℝ) ^ 6 := by
      norm_num
    nlinarith [show (0 : ℝ) < (497 / 3000 : ℝ) ^ 6 by positivity]
  have hpow30 : (180 : ℝ) * Real.exp 1 < (Real.exp 11 * (497 / 3000 : ℝ) ^ 6) ^ 30 := by
    have h1 : (1235 / 1000 : ℝ) ^ 30 < (Real.exp 11 * (497 / 3000 : ℝ) ^ 6) ^ 30 :=
      pow_lt_pow_left₀ hchunk (by norm_num) (show (30 : ℕ) ≠ 0 by norm_num)
    have h2 : (287 / 100 : ℝ) < (1235 / 1000 : ℝ) ^ 5 := by norm_num
    have h3 : (287 / 100 : ℝ) ^ 6 < (1235 / 1000 : ℝ) ^ 30 := by
      have h := pow_lt_pow_left₀ h2 (by norm_num) (show (6 : ℕ) ≠ 0 by norm_num)
      rwa [← pow_mul] at h
    have h4 : (180 : ℝ) * (271829 / 100000 : ℝ) < (287 / 100 : ℝ) ^ 6 := by norm_num
    nlinarith
  have hmain : (180 : ℝ) < Real.exp 329 * (497 / 3000 : ℝ) ^ 180 := by
    have hrew : (Real.exp 11 * (497 / 3000 : ℝ) ^ 6) ^ 30 =
        (Real.exp 329 * (497 / 3000 : ℝ) ^ 180) * Real.exp 1 := by
      rw [mul_pow, ← Real.exp_nat_mul, ← pow_mul]
      have hexp : Real.exp ((30 : ℕ) * (11 : ℝ)) = Real.exp 329 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      rw [hexp]; ring
    rw [hrew] at hpow30
    exact lt_of_mul_lt_mul_right hpow30 (Real.exp_pos 1).le
  have hratio : (29820 : ℝ) ^ 180 / ((180 : ℕ).factorial : ℝ) * (1 / 1000 : ℝ) ^ 180 *
      Real.exp (-30) > Real.exp (-180) := by
    have hstep1 :
        Real.exp 179 / ((180 : ℝ) * (180 : ℝ) ^ 180) ≤ 1 / ((180 : ℕ).factorial : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hfac_pos, one_mul]
      rw [le_div_iff₀ (Real.exp_pos 179)] at hfac_le
      linarith
    have hstep2 :
        (29820 : ℝ) ^ 180 * (Real.exp 179 / ((180 : ℝ) * (180 : ℝ) ^ 180)) *
            (1 / 1000 : ℝ) ^ 180 * Real.exp (-30) ≤
          (29820 : ℝ) ^ 180 / ((180 : ℕ).factorial : ℝ) * (1 / 1000 : ℝ) ^ 180 *
            Real.exp (-30) := by
      have h := mul_le_mul_of_nonneg_left hstep1 (by positivity : (0 : ℝ) ≤ (29820 : ℝ) ^ 180)
      have h' := mul_le_mul_of_nonneg_right h
        (by positivity : (0 : ℝ) ≤ (1 / 1000 : ℝ) ^ 180 * Real.exp (-30))
      linarith
    have hsimp :
        (29820 : ℝ) ^ 180 * (Real.exp 179 / ((180 : ℝ) * (180 : ℝ) ^ 180)) *
            (1 / 1000 : ℝ) ^ 180 * Real.exp (-30) =
          Real.exp (-180) * (Real.exp 329 * (497 / 3000 : ℝ) ^ 180 / 180) := by
      have hbase : (497 / 3000 : ℝ) ^ 180 =
          (29820 : ℝ) ^ 180 * (1 / 1000 : ℝ) ^ 180 / (180 : ℝ) ^ 180 := by
        rw [← mul_pow, ← div_pow]; congr 1; norm_num
      have hexp : Real.exp (-180) * Real.exp 329 = Real.exp 179 * Real.exp (-30) := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      rw [hbase]; linear_combination
        (29820 : ℝ) ^ 180 * (1 / 1000 : ℝ) ^ 180 / (180 * (180 : ℝ) ^ 180) * hexp.symm
    have hgt1 : (1 : ℝ) < Real.exp 329 * (497 / 3000 : ℝ) ^ 180 / 180 := by
      rw [lt_div_iff₀ (by norm_num)]; linarith
    have hgt_exp : Real.exp (-180) <
        Real.exp (-180) * (Real.exp 329 * (497 / 3000 : ℝ) ^ 180 / 180) := by
      nlinarith [Real.exp_pos (-180)]
    linarith
  have hcombine :
      (29820 : ℝ) ^ 180 / ((180 : ℕ).factorial : ℝ) * (1 / 1000 : ℝ) ^ 180 * Real.exp (-30) ≤
        (Nat.choose 30000 180 : ℝ) * (1 / 1000 : ℝ) ^ 180 * (999 / 1000 : ℝ) ^ 29820 := by
    have h1 : (29820 : ℝ) ^ 180 / ((180 : ℕ).factorial : ℝ) * (1 / 1000 : ℝ) ^ 180 ≤
        (Nat.choose 30000 180 : ℝ) * (1 / 1000 : ℝ) ^ 180 :=
      mul_le_mul_of_nonneg_right hchoose (by positivity)
    exact mul_le_mul h1 h999 (Real.exp_pos _).le (by positivity)
  exact lt_of_lt_of_le hratio hcombine

private noncomputable def bernoulliStepMeasure : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 1000, by norm_num, by norm_num⟩

private lemma isProbabilityMeasure_bernoulliStep : IsProbabilityMeasure bernoulliStepMeasure :=
  ProbabilityTheory.instIsProbabilityMeasureBernoulliMeasure

private lemma bernoulliStep_real_true :
    bernoulliStepMeasure.real ({true} : Set Bool) = 1 / 1000 := by
  rw [bernoulliStepMeasure, measureReal_def,
    ProbabilityTheory.bernoulliMeasure_apply _ (measurableSet_singleton _)]
  simp

private lemma bernoulliStep_real_false :
    bernoulliStepMeasure.real ({false} : Set Bool) = 999 / 1000 := by
  rw [bernoulliStepMeasure, measureReal_def,
    ProbabilityTheory.bernoulliMeasure_apply _ (measurableSet_singleton _)]
  simp
  norm_num

private noncomputable def binomProdMeasure : Measure (Fin 30000 → Bool) :=
  Measure.pi (fun _ : Fin 30000 ↦ bernoulliStepMeasure)

private lemma isProbabilityMeasure_binomProd : IsProbabilityMeasure binomProdMeasure := by
  have := isProbabilityMeasure_bernoulliStep
  exact Measure.pi.instIsProbabilityMeasure _

private def binomCoord (i : Fin 30000) (ω : Fin 30000 → Bool) : ℝ :=
  if ω i then 1 else 0

private lemma measurable_binomCoord (i : Fin 30000) : Measurable (binomCoord i) := by
  have hcomp : binomCoord i = (fun b : Bool ↦ if b then (1 : ℝ) else 0) ∘ (fun ω ↦ ω i) := rfl
  rw [hcomp]
  exact measurable_of_finite _ |>.comp (measurable_pi_apply i)

private lemma binomCoord_zero_one (i : Fin 30000) (ω : Fin 30000 → Bool) :
    binomCoord i ω = 0 ∨ binomCoord i ω = 1 := by
  dsimp only [binomCoord]; cases ω i <;> simp

private lemma iIndepFun_binomCoord : iIndepFun binomCoord binomProdMeasure := by
  have := isProbabilityMeasure_bernoulliStep
  exact ProbabilityTheory.iIndepFun_pi (X := fun (_ : Fin 30000) (b : Bool) ↦
    if b then (1 : ℝ) else 0) (fun _ ↦ (measurable_of_finite _).aemeasurable)

private lemma integral_binomCoord (i : Fin 30000) :
    binomProdMeasure[binomCoord i] = 1 / 1000 := by
  have := isProbabilityMeasure_bernoulliStep
  have := isProbabilityMeasure_binomProd
  have hind : binomCoord i =
      ((fun ω : Fin 30000 → Bool ↦ ω i) ⁻¹' {true}).indicator
        (1 : (Fin 30000 → Bool) → ℝ) := by
    ext ω; dsimp only [binomCoord]; cases h : ω i <;> simp [h]
  rw [hind, integral_indicator_one (measurable_pi_apply i (measurableSet_singleton true)),
    measureReal_def, binomProdMeasure,
    (MeasureTheory.measurePreserving_eval
      (fun _ : Fin 30000 ↦ bernoulliStepMeasure) i).measure_preimage
      (measurableSet_singleton true).nullMeasurableSet,
    ← measureReal_def, bernoulliStep_real_true]

private lemma isBernoulliDominated_binomCoord :
    IsBernoulliDominated binomProdMeasure binomCoord (1 / 1000) := by
  have := isProbabilityMeasure_binomProd
  rw [isBernoulliDominated_iff]
  intro J
  have hind :=
    (iIndepFun_binomCoord.precomp (g := (Subtype.val : J → Fin 30000))
      Subtype.val_injective).integral_fun_prod_eq_prod_integral
      (fun i ↦ (measurable_binomCoord i.1).aestronglyMeasurable)
  have hprod_eq : (∏ i ∈ J, binomCoord i) = fun ω ↦ ∏ i : J, binomCoord i.1 ω := by
    ext ω; rw [Finset.prod_apply, ← Finset.prod_coe_sort]
  rw [hprod_eq, hind]
  simp [integral_binomCoord]

private lemma binomProd_tail_gt :
    Real.exp (-180) <
      binomProdMeasure.real {ω | (180 : ℝ) ≤ ∑ i : Fin 30000, binomCoord i ω} := by
  have := isProbabilityMeasure_bernoulliStep
  have := isProbabilityMeasure_binomProd
  let enc : Finset (Fin 30000) → (Fin 30000 → Bool) := fun S i ↦ decide (i ∈ S)
  have henc_inj : Function.Injective enc := by
    intro S₁ S₂ h
    ext i
    have hi := congrFun h i
    simpa [enc] using hi
  let A : Finset (Fin 30000 → Bool) :=
    (Finset.powersetCard 180 (Finset.univ : Finset (Fin 30000))).image enc
  have hsub : (A : Set (Fin 30000 → Bool)) ⊆
      {ω | (180 : ℝ) ≤ ∑ i : Fin 30000, binomCoord i ω} := by
    intro ω hω
    rcases mem_image.mp (Finset.mem_coe.mp hω) with ⟨S, hS, rfl⟩
    have hcard : S.card = 180 := (Finset.mem_powersetCard.mp hS).2
    have hsum : ∑ i : Fin 30000, binomCoord i (enc S) = (S.card : ℝ) := by
      simp [binomCoord, enc]
    simp only [Set.mem_ofPred_eq, hsum, hcard]
    norm_num
  have hpt : ∀ ω ∈ A,
      binomProdMeasure.real {ω} = (1 / 1000 : ℝ) ^ 180 * (999 / 1000 : ℝ) ^ 29820 := by
    intro ω hω
    rcases mem_image.mp (Finset.mem_coe.mp hω) with ⟨S, hS, rfl⟩
    have hcard : S.card = 180 := (Finset.mem_powersetCard.mp hS).2
    have hcard_compl : Sᶜ.card = 29820 := by
      rw [Finset.card_compl, Fintype.card_fin, hcard]
    have hpi : ({enc S} : Set (Fin 30000 → Bool)) =
        Set.univ.pi (fun i : Fin 30000 ↦ {enc S i}) := by
      ext f; simp [funext_iff]
    rw [measureReal_def, hpi, binomProdMeasure, Measure.pi_pi, ENNReal.toReal_prod]
    have hterm : ∀ i : Fin 30000,
        (bernoulliStepMeasure {enc S i}).toReal =
          if i ∈ S then (1 / 1000 : ℝ) else (999 / 1000 : ℝ) := fun i ↦ by
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte, enc, decide_true]
        rw [← measureReal_def, bernoulliStep_real_true]
      · simp only [hi, ↓reduceIte, enc, decide_false]
        rw [← measureReal_def, bernoulliStep_real_false]
    simp_rw [hterm]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have hf1 : (Finset.univ.filter (fun i : Fin 30000 ↦ i ∈ S)).card = 180 := by
      have heq : Finset.univ.filter (fun i : Fin 30000 ↦ i ∈ S) = S := by ext i; simp
      rw [heq, hcard]
    have hf2 : (Finset.univ.filter (fun i : Fin 30000 ↦ i ∉ S)).card = 29820 := by
      have heq : Finset.univ.filter (fun i : Fin 30000 ↦ i ∉ S) = Sᶜ := by ext i; simp
      rw [heq, hcard_compl]
    rw [hf1, hf2]
  have hmeas_A :
      binomProdMeasure.real (A : Set (Fin 30000 → Bool)) =
        (Nat.choose 30000 180 : ℝ) * (1 / 1000 : ℝ) ^ 180 * (999 / 1000 : ℝ) ^ 29820 := by
    have hunion : (A : Set (Fin 30000 → Bool)) = ⋃ ω ∈ A, ({ω} : Set (Fin 30000 → Bool)) := by
      ext ω; simp
    rw [hunion, measureReal_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun _ _ ↦ measurableSet_singleton _)]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    have hcardA : A.card = Nat.choose 30000 180 := by
      dsimp only [A]
      rw [Finset.card_image_of_injective _ henc_inj, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin]
    rw [hcardA, ← mul_assoc]
  calc Real.exp (-180)
      < (Nat.choose 30000 180 : ℝ) * (1 / 1000 : ℝ) ^ 180 * (999 / 1000 : ℝ) ^ 29820 :=
        binom_tail_lower_bound
    _ = binomProdMeasure.real (A : Set (Fin 30000 → Bool)) := hmeas_A.symm
    _ ≤ binomProdMeasure.real {ω | (180 : ℝ) ≤ ∑ i : Fin 30000, binomCoord i ω} :=
        measureReal_mono hsub

/-- **Counterexample to Erratum 1 (`thm:concentration`, HuPi23.tex:669-671)**:
the linear-regime specialization claiming `P(X ≥ σ) ≤ exp (-σ)` for all `σ ≥ 6 μ` fails for
`X = ∑ i : Fin 30000, X_i ~ Bin(30000, 1 / 1000)` with `μ = 30` and `σ = 180 = 6 μ`. -/
theorem erratum_concentration_six_mul_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Fin 30000 → Ω → ℝ),
      (∀ i, Measurable (X i)) ∧
      (∀ i ω, X i ω = 0 ∨ X i ω = 1) ∧
      iIndepFun X P ∧
      IsBernoulliDominated P X (1 / 1000) ∧
      (∑ i : Fin 30000, P[X i]) = 30 ∧
      6 * (∑ i : Fin 30000, P[X i]) ≤ (180 : ℝ) ∧
      Real.exp (-180) < P.real {ω | (180 : ℝ) ≤ ∑ i : Fin 30000, X i ω} := by
  refine ⟨Fin 30000 → Bool, inferInstance, binomProdMeasure, isProbabilityMeasure_binomProd,
    binomCoord, measurable_binomCoord, binomCoord_zero_one, iIndepFun_binomCoord,
    isBernoulliDominated_binomCoord, ?_, ?_, binomProd_tail_gt⟩
  · simp [integral_binomCoord]; norm_num
  · simp [integral_binomCoord]; norm_num

/-- **Counterexample to Erratum 2 (`lem:percolation`, HuPi23.tex:811-819)**:
under the stated threshold `s ≥ max {6 p Δ, 3 ln Δ}`, the bound `P(root activated) ≤ exp (-s^⌈f/2⌉)`
fails at `f = 1`, `Δ = 30000`, `p = 1 / 1000`, `s = 180` for independent `Ber(1 / 1000)` leaves. -/
theorem erratum_percolation_six_mul_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (leaf : (Fin 1 → Fin 30000) → Ω → ℝ),
      (0 : ℝ) < 1 / 1000 ∧ (1 / 1000 : ℝ) < 1 ∧
      2 ≤ (30000 : ℕ) ∧ 0 < (1 : ℕ) ∧
      6 * (1 / 1000 : ℝ) * (30000 : ℝ) ≤ (180 : ℝ) ∧
      3 * Real.log (30000 : ℝ) ≤ (180 : ℝ) ∧
      (∀ u, Measurable (leaf u)) ∧
      (∀ u ω, leaf u ω = 0 ∨ leaf u ω = 1) ∧
      IsBernoulliDominated P leaf (1 / 1000) ∧
      Real.exp (-((180 : ℝ) ^ ((1 + 1) / 2))) <
        P.real {ω | upwardActive 30000 180 1 (fun u ↦ decide (leaf u ω = 1)) = true} := by
  let leaf : (Fin 1 → Fin 30000) → (Fin 30000 → Bool) → ℝ := fun u ω ↦ binomCoord (u 0) ω
  have hinj : Function.Injective (fun u : Fin 1 → Fin 30000 ↦ u 0) := by
    intro u₁ u₂ h; funext k; fin_cases k; exact h
  have hlog : 3 * Real.log (30000 : ℝ) ≤ (180 : ℝ) := by
    have hlt : (30000 : ℝ) < Real.exp 11 := by
      have he : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h11 : (2718 / 1000 : ℝ) ^ 11 < Real.exp 11 := by
        have h := pow_lt_pow_left₀ he (by norm_num) (show (11 : ℕ) ≠ 0 by norm_num)
        rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h
      have hnum : (30000 : ℝ) < (2718 / 1000 : ℝ) ^ 11 := by norm_num
      linarith
    have hlog11 : Real.log (30000 : ℝ) < 11 := by
      rw [← Real.log_exp 11]
      exact Real.log_lt_log (by norm_num) hlt
    linarith
  have hset :
      {ω : Fin 30000 → Bool | upwardActive 30000 180 1 (fun u ↦ decide (leaf u ω = 1)) = true} =
        {ω : Fin 30000 → Bool | (180 : ℝ) ≤ ∑ i : Fin 30000, binomCoord i ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, upwardActive_succ, upwardActive_zero, decide_eq_true_eq]
    have hsum : ∑ i : Fin 30000, binomCoord i ω =
        ((Finset.univ.filter fun c : Fin 30000 ↦
          decide (leaf (Fin.cons c Fin.elim0) ω = 1) = true).card : ℝ) := by
      have hterm : ∀ c : Fin 30000,
          binomCoord c ω = if decide (leaf (Fin.cons c Fin.elim0) ω = 1) = true then 1 else 0 :=
        fun c ↦ by
          dsimp only [leaf, binomCoord]
          cases h : ω c <;> simp [h]
      simp_rw [hterm]
      rw [Finset.sum_boole]
    rw [hsum]
    exact_mod_cast Iff.rfl
  refine ⟨Fin 30000 → Bool, inferInstance, binomProdMeasure, isProbabilityMeasure_binomProd,
    leaf, by norm_num, by norm_num, by omega, by omega, by norm_num, hlog,
    fun u ↦ measurable_binomCoord (u 0), fun u ω ↦ binomCoord_zero_one (u 0) ω,
    isBernoulliDominated_binomCoord.comp_injective hinj, ?_⟩
  rw [hset]
  simpa using binomProd_tail_gt

end ConcentrationAndPercolationErrata

/-! ### Erratum 3: Star-Graph Counterexample for `thm:count` -/

section CountErratum

private def starGraph600 : SimpleGraph (Fin 601) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (u ≠ 0 ∧ v = 0)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨h, rfl⟩ <;> exact h rfl⟩

private lemma starGraph600_adj_iff (u v : Fin 601) :
    starGraph600.Adj u v ↔ (u = 0 ∧ v ≠ 0) ∨ (u ≠ 0 ∧ v = 0) := Iff.rfl

private lemma starGraph600_cliqueFree_three : starGraph600.CliqueFree 3 := by
  intro s hs
  rw [SimpleGraph.isNClique_iff] at hs
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < s.card)
  have h1 := (starGraph600_adj_iff a b).mp (hs.1 ha hb hab)
  have h2 := (starGraph600_adj_iff a c).mp (hs.1 ha hc hac)
  have h3 := (starGraph600_adj_iff b c).mp (hs.1 hb hc hbc)
  rcases h1 with ⟨rfl, hb0⟩ | ⟨ha0, rfl⟩
  · rcases h3 with ⟨h3a, _⟩ | ⟨_, h3b⟩
    · exact hb0 h3a
    · exact hac h3b.symm
  · rcases h2 with ⟨h2a, _⟩ | ⟨_, h2b⟩
    · exact ha0 h2a
    · exact hbc h2b.symm

private lemma starGraph600_degree_zero [DecidableRel starGraph600.Adj] :
    starGraph600.degree 0 = 600 := by
  have hnf : starGraph600.neighborFinset 0 = Finset.univ.erase 0 := by
    ext v
    rw [SimpleGraph.mem_neighborFinset, starGraph600_adj_iff]
    simp
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_erase_of_mem (mem_univ _),
    Finset.card_univ, Fintype.card_fin]

private lemma starGraph600_degree_ne_zero [DecidableRel starGraph600.Adj] {v : Fin 601}
    (hv : v ≠ 0) : starGraph600.degree v = 1 := by
  have hnf : starGraph600.neighborFinset v = {0} := by
    ext u
    rw [SimpleGraph.mem_neighborFinset, starGraph600_adj_iff, Finset.mem_singleton]
    constructor
    · rintro (⟨h0, _⟩ | ⟨_, rfl⟩)
      · exact (hv h0).elim
      · rfl
    · rintro rfl; exact Or.inr ⟨hv, rfl⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_singleton]

/-- **Counterexample to Erratum 3 (`thm:count`, HuPi23.tex:530-537, 1297-1324)**:
without a minimum-degree lower bound, the stated partition-function lower bound
`(q / √(D / (d + 1)))^n ≤ |C_L(G)|` fails on the star graph `K_{1, 600}` (`n = 601`, `Δ = 600`,
`d = 99`, `ρ = 6`). -/
theorem erratum_count_missing_min_degree_counterexample :
    ∃ (G : SimpleGraph (Fin 601)) (_ : DecidableRel G.Adj)
      (q : Fin 601 → ℝ) (L : Fin 601 → Finset ℕ),
      G.CliqueFree 3 ∧
      (∀ v, 1 ≤ G.degree v ∧ G.degree v ≤ 600) ∧
      HasNeighborhoodAvgDegreeAtMost G 99 ∧
      (99 : ℝ) ≤ (600 : ℝ) / 6 - 1 ∧
      (∀ v, (1 + 1 / Real.log 6) * (G.degree v : ℝ) /
          Real.lambertW ((G.degree v : ℝ) / ((99 + 1) * (Real.log 6) ^ 3)) ≤ q v) ∧
      (∀ v, (1 + 1 / Real.log 6) * q v ≤ ((L v).card : ℝ)) ∧
      ((listColoringSet G L).card : ℝ) <
        (((∏ v : Fin 601, q v) ^ ((1 : ℝ) / 601)) /
          Real.sqrt (((∏ v : Fin 601, (G.degree v : ℝ)) ^ ((1 : ℝ) / 601)) / (99 + 1))) ^ 601 := by
  let : DecidableRel starGraph600.Adj := fun u v ↦
    inferInstanceAs (Decidable ((u = 0 ∧ v ≠ 0) ∨ (u ≠ 0 ∧ v = 0)))
  let ℓ : ℝ := (99 + 1 : ℝ) * (Real.log 6) ^ 3
  let q : Fin 601 → ℝ := fun v ↦
    (1 + 1 / Real.log 6) * (starGraph600.degree v : ℝ) /
      Real.lambertW ((starGraph600.degree v : ℝ) / ℓ)
  let L : Fin 601 → Finset ℕ := fun v ↦
    Finset.range (Nat.ceil ((1 + 1 / Real.log 6) * q v))
  have hlog6 : (7 / 4 : ℝ) < Real.log 6 := by
    have hexp7 : Real.exp 7 < (6 : ℝ) ^ 4 := by
      have he : Real.exp 1 < (271829 / 100000 : ℝ) := by linarith [Real.exp_one_lt_d9]
      have h7 : Real.exp 7 < (271829 / 100000 : ℝ) ^ 7 := by
        have h := pow_lt_pow_left₀ he (Real.exp_pos 1).le (show (7 : ℕ) ≠ 0 by norm_num)
        rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h
      have hnum : (271829 / 100000 : ℝ) ^ 7 < (6 : ℝ) ^ 4 := by norm_num
      linarith
    have hexp : Real.exp (7 / 4 : ℝ) < 6 := by
      by_contra hge; push Not at hge
      have h4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6) hge 4
      rw [← Real.exp_nat_mul] at h4
      have harg : (4 : ℕ) * (7 / 4 : ℝ) = 7 := by norm_num
      rw [harg] at h4
      linarith
    rw [← Real.log_exp (7 / 4 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) hexp
  have hlog6_pos : (0 : ℝ) < Real.log 6 := by linarith
  have hℓ_gt : (500 : ℝ) < ℓ := by
    have hcube : (7 / 4 : ℝ) ^ 3 < (Real.log 6) ^ 3 :=
      pow_lt_pow_left₀ hlog6 (by norm_num) (show (3 : ℕ) ≠ 0 by norm_num)
    have hnum : (500 : ℝ) < 100 * (7 / 4 : ℝ) ^ 3 := by norm_num
    dsimp only [ℓ]; linarith
  have hℓ_pos : (0 : ℝ) < ℓ := by linarith
  have hdeg : ∀ v : Fin 601, 1 ≤ starGraph600.degree v ∧ starGraph600.degree v ≤ 600 := fun v ↦ by
    by_cases hv : v = 0
    · subst hv; rw [starGraph600_degree_zero]; omega
    · rw [starGraph600_degree_ne_zero hv]; omega
  have hq_gt : ∀ v : Fin 601, (500 : ℝ) < q v := fun v ↦ by
    have hd_pos : (0 : ℝ) < (starGraph600.degree v : ℝ) := by
      exact_mod_cast (hdeg v).1
    have hx_pos : (0 : ℝ) < (starGraph600.degree v : ℝ) / ℓ := div_pos hd_pos hℓ_pos
    have hW_pos : (0 : ℝ) < Real.lambertW ((starGraph600.degree v : ℝ) / ℓ) :=
      Real.lambertW_pos hx_pos
    have h1 : (1 : ℝ) < ((starGraph600.degree v : ℝ) / ℓ) /
        Real.lambertW ((starGraph600.degree v : ℝ) / ℓ) := Real.one_lt_div_lambertW hx_pos
    have h2 : ℓ < (starGraph600.degree v : ℝ) /
        Real.lambertW ((starGraph600.degree v : ℝ) / ℓ) := by
      rw [div_div, lt_div_iff₀ (mul_pos hℓ_pos hW_pos)] at h1
      rw [lt_div_iff₀ hW_pos]
      linarith
    have hfac : (1 : ℝ) < 1 + 1 / Real.log 6 := by
      have : (0 : ℝ) < 1 / Real.log 6 := div_pos one_pos hlog6_pos
      linarith
    dsimp only [q]
    rw [mul_div_assoc]
    nlinarith
  have hq_pos : ∀ v : Fin 601, (0 : ℝ) < q v := fun v ↦ by linarith [hq_gt v]
  have hL_le : ∀ v : Fin 601, ((L v).card : ℝ) ≤ 2 * q v := fun v ↦ by
    have hinv : 1 / Real.log 6 < 4 / 7 := by
      rw [div_lt_div_iff₀ hlog6_pos (by norm_num)]; linarith
    have hnn : (0 : ℝ) ≤ (1 + 1 / Real.log 6) * q v := by
      have : (0 : ℝ) < 1 + 1 / Real.log 6 := by positivity
      exact mul_nonneg this.le (hq_pos v).le
    have hceil : ((Nat.ceil ((1 + 1 / Real.log 6) * q v) : ℕ) : ℝ) <
        (1 + 1 / Real.log 6) * q v + 1 := Nat.ceil_lt_add_one hnn
    have hcard : ((L v).card : ℝ) = (Nat.ceil ((1 + 1 / Real.log 6) * q v) : ℝ) := by
      dsimp only [L]; rw [Finset.card_range]
    rw [hcard]
    nlinarith [hq_gt v]
  have hprod_deg : ∏ v : Fin 601, (starGraph600.degree v : ℝ) = 600 := by
    rw [Finset.prod_eq_mul_prod_sdiff_singleton (0 : Fin 601)
      (fun v ↦ (starGraph600.degree v : ℝ)) (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [starGraph600_degree_zero]
    have hrest : ∀ v ∈ (Finset.univ : Finset (Fin 601)) \ {0},
        (starGraph600.degree v : ℝ) = 1 := fun v hv ↦ by
      have hne : v ≠ 0 := by simpa using (Finset.mem_sdiff.mp hv).2
      rw [starGraph600_degree_ne_zero hne]; simp
    rw [Finset.prod_congr rfl hrest, Finset.prod_const_one, mul_one]; norm_num
  have hprod_q_pos : (0 : ℝ) < ∏ v : Fin 601, q v :=
    Finset.prod_pos fun v _ ↦ hq_pos v
  set qGeom : ℝ := (∏ v : Fin 601, q v) ^ ((1 : ℝ) / 601)
  set DGeom : ℝ := (∏ v : Fin 601, (starGraph600.degree v : ℝ)) ^ ((1 : ℝ) / 601)
  have hqGeom_pos : (0 : ℝ) < qGeom := Real.rpow_pos_of_pos hprod_q_pos _
  have hqGeom_pow : qGeom ^ 601 = ∏ v : Fin 601, q v := by
    dsimp only [qGeom]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_q_pos.le]
    norm_num
  have hDGeom_pos : (0 : ℝ) < DGeom := by
    dsimp only [DGeom]; rw [hprod_deg]; positivity
  have hDGeom_pow : DGeom ^ 601 = 600 := by
    dsimp only [DGeom]; rw [hprod_deg, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hD_lt : DGeom < 25 / 4 := by
    by_contra hge; push Not at hge
    have h1 : (25 / 4 : ℝ) ^ 4 ≤ (25 / 4 : ℝ) ^ 601 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (25 / 4 : ℝ) ^ 601 ≤ DGeom ^ 601 :=
      pow_le_pow_left₀ (by norm_num) hge 601
    have hnum : (600 : ℝ) < (25 / 4 : ℝ) ^ 4 := by norm_num
    exact not_lt_of_ge ((h1.trans h2).trans hDGeom_pow.le) hnum
  have hsqrt_lt : Real.sqrt (DGeom / (99 + 1)) < 1 / 4 := by
    have h1 : DGeom / (99 + 1) < (1 / 4 : ℝ) ^ 2 := by linarith
    have h2 : Real.sqrt (DGeom / (99 + 1)) < Real.sqrt ((1 / 4 : ℝ) ^ 2) :=
      Real.sqrt_lt_sqrt (by positivity) h1
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)] using h2
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (DGeom / (99 + 1)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hcol_le : ((listColoringSet starGraph600 L).card : ℝ) ≤ (2 * qGeom) ^ 601 := by
    have hsub : listColoringSet starGraph600 L ⊆ Fintype.piFinset L := fun c hc ↦ by
      rw [Fintype.mem_piFinset]
      exact (SimpleGraph.isListColoring_iff.mp (mem_listColoringSet.mp hc)).1
    have hcard_le : ((listColoringSet starGraph600 L).card : ℝ) ≤
        ∏ v : Fin 601, ((L v).card : ℝ) := by
      have h1 : (listColoringSet starGraph600 L).card ≤ (Fintype.piFinset L).card :=
        Finset.card_le_card hsub
      rw [Fintype.card_piFinset] at h1
      exact_mod_cast h1
    have hprod_le : ∏ v : Fin 601, ((L v).card : ℝ) ≤ ∏ v : Fin 601, (2 * q v) :=
      Finset.prod_le_prod₀ (fun v _ ↦ Nat.cast_nonneg _) (fun v _ ↦ hL_le v)
    have hprod_eq : ∏ v : Fin 601, (2 * q v) = (2 * qGeom) ^ 601 := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        mul_pow, hqGeom_pow]
    exact (hcard_le.trans hprod_le).trans_eq hprod_eq
  have hbase_lt : 2 * qGeom < qGeom / Real.sqrt (DGeom / (99 + 1)) := by
    rw [lt_div_iff₀ hsqrt_pos]
    nlinarith
  have hstrict : (2 * qGeom) ^ 601 < (qGeom / Real.sqrt (DGeom / (99 + 1))) ^ 601 :=
    pow_lt_pow_left₀ hbase_lt (by positivity) (show (601 : ℕ) ≠ 0 by norm_num)
  refine ⟨starGraph600, inferInstance, q, L, starGraph600_cliqueFree_three, hdeg, ?_,
    by norm_num, fun _ ↦ le_rfl, fun v ↦ by
      dsimp only [L]; rw [Finset.card_range]; exact Nat.le_ceil _, lt_of_le_of_lt hcol_le hstrict⟩
  have h0 := hasNeighborhoodAvgDegreeAtMost_zero_of_cliqueFree_three starGraph600_cliqueFree_three
  rw [hasNeighborhoodAvgDegreeAtMost_iff] at h0 ⊢
  intro v
  have hv0 := h0 v
  have hnn : (0 : ℝ) ≤ (vertexDegree starGraph600 v : ℝ) := Nat.cast_nonneg _
  linarith

end CountErratum

/-! ### Erratum 4: Path-Graph Counterexample for `lem:MOL-list-conc` Proof Steps -/

section MolListConcErratum

private def pathGraph5 : SimpleGraph (Fin 5) where
  Adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with h | h <;> omega⟩

private lemma pathGraph5_cliqueFree_three : pathGraph5.CliqueFree 3 := by
  intro s hs
  rw [SimpleGraph.isNClique_iff] at hs
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < s.card)
  have h1 := hs.1 ha hb hab
  have h2 := hs.1 ha hc hac
  have h3 := hs.1 hb hc hbc
  dsimp only [pathGraph5] at h1 h2 h3
  omega

private def extC1 : Fin 5 → Fin 3 := ![2, 0, 2, 1, 0]
private def extC2 : Fin 5 → Fin 3 := ![2, 0, 1, 2, 0]
private def extC3 : Fin 5 → Fin 3 := ![2, 1, 0, 1, 0]
private def extC4 : Fin 5 → Fin 3 := ![2, 1, 2, 1, 0]
private def extC5 : Fin 5 → Fin 3 := ![2, 1, 0, 2, 0]

private lemma pathGraph5_adj_iff (u v : Fin 5) :
    pathGraph5.Adj u v ↔ u.val + 1 = v.val ∨ v.val + 1 = u.val := Iff.rfl

private lemma mem_kColoringSet_pathGraph5 {c : Fin 5 → Fin 3} :
    c ∈ kColoringSet pathGraph5 3 ↔
      c 0 ≠ c 1 ∧ c 1 ≠ c 2 ∧ c 2 ≠ c 3 ∧ c 3 ≠ c 4 := by
  rw [mem_kColoringSet]
  constructor
  · intro h
    exact ⟨h (by simp [pathGraph5]), h (by simp [pathGraph5]),
      h (by simp [pathGraph5]), h (by simp [pathGraph5])⟩
  · rintro ⟨h01, h12, h23, h34⟩ u v huv
    fin_cases u <;> fin_cases v <;> simp [pathGraph5] at huv <;> dsimp only
    · exact h01
    · exact h01.symm
    · exact h12
    · exact h12.symm
    · exact h23
    · exact h23.symm
    · exact h34
    · exact h34.symm

private lemma not_mem_availColorsK_pathGraph5_two {c : Fin 5 → Fin 3} {x : Fin 3} :
    x ∉ availColorsK pathGraph5 3 c 2 ↔ c 1 = x ∨ c 3 = x := by
  rw [mem_availColorsK]
  push Not
  constructor
  · rintro ⟨u, hu, hux⟩
    fin_cases u <;> simp [pathGraph5] at hu
    · exact Or.inl hux
    · exact Or.inr hux
  · rintro (h1 | h3)
    · exact ⟨1, by simp [pathGraph5], h1⟩
    · exact ⟨3, by simp [pathGraph5], h3⟩

/-- **Counterexample to Erratum 4 (`eq:negative-correlation` and `eq:coupling` in the proof of
`lem:MOL-list-conc`, HuPi23.tex:741-749, 1352-1370)**:
on the triangle-free 5-vertex path `P_5` with `v = 2`, `k = 3`, and boundary colouring
`σ₀(0) = 2, σ₀(4) = 0` on `V \ N[2] = {0, 4}`, there are exactly 5 proper `3`-colouring extensions
to `P_5`. Under the uniform measure `P` on these extensions, the colour-exclusion events
`E_0 = {0 ∉ L_σ(2)}` and `E_2 = {2 ∉ L_σ(2)}` satisfy `P(E_0) = P(E_2) = 2 / 5` and
`P(E_0 ∩ E_2) = 1 / 5 > 4 / 25 = P(E_0) * P(E_2)`, and `P(E_2 ∩ E_0ᶜ) / P(E_0ᶜ) = 1 / 3 < 2 / 5`. -/
theorem erratum_mol_list_conc_full_graph_pos_corr_counterexample :
    ∃ (G : SimpleGraph (Fin 5)) (v : Fin 5)
      (σ₀ : (({u : Fin 5 | u = v ∨ G.Adj v u})ᶜ : Set (Fin 5)) → Fin 3)
      (extG : Finset (Fin 5 → Fin 3)),
      G.CliqueFree 3 ∧
      σ₀ ∈ kColoringSet (G.induce (({u : Fin 5 | u = v ∨ G.Adj v u})ᶜ : Set (Fin 5))) 3 ∧
      (∀ σ, σ ∈ extG ↔ σ ∈ kColoringSet G 3 ∧ ∀ u, σ u.1 = σ₀ u) ∧
      let P : Measure (Fin 5 → Fin 3) := uniformOn (extG : Set (Fin 5 → Fin 3))
      extG.card = 5 ∧
      IsProbabilityMeasure P ∧
      ∃ x y : Fin 3, x ≠ y ∧
        0 < P.real {σ | x ∉ availColorsK G 3 σ v} ∧
        P.real {σ | x ∉ availColorsK G 3 σ v} < 1 ∧
        P.real {σ | x ∉ availColorsK G 3 σ v} * P.real {σ | y ∉ availColorsK G 3 σ v} <
          P.real {σ | x ∉ availColorsK G 3 σ v ∧ y ∉ availColorsK G 3 σ v} ∧
        P.real {σ | y ∉ availColorsK G 3 σ v ∧ x ∈ availColorsK G 3 σ v} /
            P.real {σ | x ∈ availColorsK G 3 σ v} <
          P.real {σ | y ∉ availColorsK G 3 σ v} := by
  classical
  let U : Set (Fin 5) := ({u : Fin 5 | u = 2 ∨ pathGraph5.Adj 2 u})ᶜ
  let σ₀ : U → Fin 3 := fun u ↦ if u.1 = 0 then 2 else 0
  have hU_mem : ∀ u : Fin 5, u ∈ U ↔ u = 0 ∨ u = 4 := fun u ↦ by
    dsimp only [U]
    fin_cases u <;> simp [pathGraph5]
  have hσ₀_proper : σ₀ ∈ kColoringSet (pathGraph5.induce U) 3 := by
    rw [mem_kColoringSet]
    intro u w huw
    have hu := (hU_mem u.1).mp u.2
    have hw := (hU_mem w.1).mp w.2
    rcases hu with hu | hu <;> rcases hw with hw | hw
    all_goals simp [SimpleGraph.induce, pathGraph5, hu, hw] at huw
  let extG : Finset (Fin 5 → Fin 3) :=
    (kColoringSet pathGraph5 3).filter (fun σ ↦ ∀ u : U, σ u.1 = σ₀ u)
  have hext_mem : ∀ σ, σ ∈ extG ↔ σ ∈ kColoringSet pathGraph5 3 ∧ ∀ u : U, σ u.1 = σ₀ u := by
    intro σ; simp [extG]
  have hext_eq : extG = {extC1, extC2, extC3, extC4, extC5} := by
    ext σ
    simp only [extG, mem_filter, mem_kColoringSet_pathGraph5, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨h01, h12, h23, h34⟩, hbd⟩
      have h0 : σ 0 = 2 := by
        simpa [σ₀] using hbd ⟨0, (hU_mem 0).mpr (Or.inl rfl)⟩
      have h4 : σ 4 = 0 := by
        simpa [σ₀] using hbd ⟨4, (hU_mem 4).mpr (Or.inr rfl)⟩
      rw [h0] at h01
      rw [h4] at h34
      have hσ_eq : ∀ c : Fin 5 → Fin 3,
          σ 0 = c 0 → σ 1 = c 1 → σ 2 = c 2 → σ 3 = c 3 → σ 4 = c 4 → σ = c := by
        intro c hc0 hc1 hc2 hc3 hc4
        funext i; fin_cases i <;> assumption
      generalize h1 : σ 1 = c1
      generalize h2 : σ 2 = c2
      generalize h3 : σ 3 = c3
      rw [h1] at h01 h12
      rw [h2] at h12 h23
      rw [h3] at h23 h34
      fin_cases c1 <;> fin_cases c2 <;> fin_cases c3
      all_goals dsimp only at *
      all_goals try exact absurd rfl h01
      all_goals try exact absurd rfl h12
      all_goals try exact absurd rfl h23
      all_goals try exact absurd rfl h34
      · exact Or.inr (Or.inl (hσ_eq extC2 h0 h1 h2 h3 h4))
      · exact Or.inl (hσ_eq extC1 h0 h1 h2 h3 h4)
      · exact Or.inr (Or.inr (Or.inl (hσ_eq extC3 h0 h1 h2 h3 h4)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (hσ_eq extC5 h0 h1 h2 h3 h4))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (hσ_eq extC4 h0 h1 h2 h3 h4))))
    · rintro (rfl | rfl | rfl | rfl | rfl)
      all_goals
        refine ⟨by decide, fun u ↦ ?_⟩
        rcases (hU_mem u.1).mp u.2 with hu | hu <;>
          simp [σ₀, hu, extC1, extC2, extC3, extC4, extC5]
  have h12 : extC1 ≠ extC2 := by intro h; have := congrFun h 2; simp [extC1, extC2] at this
  have h13 : extC1 ≠ extC3 := by intro h; have := congrFun h 1; simp [extC1, extC3] at this
  have h14 : extC1 ≠ extC4 := by intro h; have := congrFun h 1; simp [extC1, extC4] at this
  have h15 : extC1 ≠ extC5 := by intro h; have := congrFun h 1; simp [extC1, extC5] at this
  have h23 : extC2 ≠ extC3 := by intro h; have := congrFun h 1; simp [extC2, extC3] at this
  have h24 : extC2 ≠ extC4 := by intro h; have := congrFun h 1; simp [extC2, extC4] at this
  have h25 : extC2 ≠ extC5 := by intro h; have := congrFun h 1; simp [extC2, extC5] at this
  have h34 : extC3 ≠ extC4 := by intro h; have := congrFun h 2; simp [extC3, extC4] at this
  have h35 : extC3 ≠ extC5 := by intro h; have := congrFun h 3; simp [extC3, extC5] at this
  have h45 : extC4 ≠ extC5 := by intro h; have := congrFun h 2; simp [extC4, extC5] at this
  have hcard : extG.card = 5 := by
    rw [hext_eq]
    simp [h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]
  have hprob : IsProbabilityMeasure (uniformOn (extG : Set (Fin 5 → Fin 3))) :=
    isProbabilityMeasure_uniformOn extG.finite_toSet
      (Finset.coe_nonempty.mpr (Finset.card_pos.mp (by omega)))
  let P : Measure (Fin 5 → Fin 3) := uniformOn (extG : Set (Fin 5 → Fin 3))
  have hE0 : P.real {σ | (0 : Fin 3) ∉ availColorsK pathGraph5 3 σ 2} = 2 / 5 := by
    rw [uniformOn_finset_real_setOf, hcard]
    have hfilt : (extG.filter fun σ ↦ (0 : Fin 3) ∉ availColorsK pathGraph5 3 σ 2) =
        {extC1, extC2} := by
      ext σ
      rw [mem_filter, hext_eq, not_mem_availColorsK_pathGraph5_two]
      simp only [mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl, h⟩ <;>
          simp [extC1, extC2, extC3, extC4, extC5] at h ⊢
      · rintro (rfl | rfl) <;> simp [extC1, extC2]
    rw [hfilt, Finset.card_pair h12]; norm_num
  have hE2 : P.real {σ | (2 : Fin 3) ∉ availColorsK pathGraph5 3 σ 2} = 2 / 5 := by
    rw [uniformOn_finset_real_setOf, hcard]
    have hfilt : (extG.filter fun σ ↦ (2 : Fin 3) ∉ availColorsK pathGraph5 3 σ 2) =
        {extC2, extC5} := by
      ext σ
      rw [mem_filter, hext_eq, not_mem_availColorsK_pathGraph5_two]
      simp only [mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl, h⟩ <;>
          simp [extC1, extC2, extC3, extC4, extC5] at h ⊢
      · rintro (rfl | rfl) <;> simp [extC2, extC5]
    rw [hfilt, Finset.card_pair h25]; norm_num
  have hE02 : P.real {σ | (0 : Fin 3) ∉ availColorsK pathGraph5 3 σ 2 ∧
      (2 : Fin 3) ∉ availColorsK pathGraph5 3 σ 2} = 1 / 5 := by
    rw [uniformOn_finset_real_setOf, hcard]
    have hfilt : (extG.filter fun σ ↦ (0 : Fin 3) ∉ availColorsK pathGraph5 3 σ 2 ∧
        (2 : Fin 3) ∉ availColorsK pathGraph5 3 σ 2) = {extC2} := by
      ext σ
      rw [mem_filter, hext_eq, not_mem_availColorsK_pathGraph5_two,
        not_mem_availColorsK_pathGraph5_two]
      simp only [mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl, h⟩ <;>
          simp [extC1, extC2, extC3, extC4, extC5] at h ⊢
      · rintro rfl; simp [extC2]
    rw [hfilt, Finset.card_singleton]; norm_num
  have hE0c : P.real {σ | (0 : Fin 3) ∈ availColorsK pathGraph5 3 σ 2} = 3 / 5 := by
    rw [uniformOn_finset_real_setOf, hcard]
    have hfilt : (extG.filter fun σ ↦ (0 : Fin 3) ∈ availColorsK pathGraph5 3 σ 2) =
        {extC3, extC4, extC5} := by
      ext σ
      have hiff : (0 : Fin 3) ∈ availColorsK pathGraph5 3 σ 2 ↔ ¬ (σ 1 = 0 ∨ σ 3 = 0) := by
        rw [← not_mem_availColorsK_pathGraph5_two]; exact not_not.symm
      rw [mem_filter, hext_eq, hiff]
      simp only [mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl, h⟩ <;>
          simp [extC1, extC2, extC3, extC4, extC5] at h ⊢
      · rintro (rfl | rfl | rfl) <;> simp [extC3, extC4, extC5]
    rw [hfilt]
    simp [h34, h35, h45]
  have hE2_E0c : P.real {σ | (2 : Fin 3) ∉ availColorsK pathGraph5 3 σ 2 ∧
      (0 : Fin 3) ∈ availColorsK pathGraph5 3 σ 2} = 1 / 5 := by
    rw [uniformOn_finset_real_setOf, hcard]
    have hfilt : (extG.filter fun σ ↦ (2 : Fin 3) ∉ availColorsK pathGraph5 3 σ 2 ∧
        (0 : Fin 3) ∈ availColorsK pathGraph5 3 σ 2) = {extC5} := by
      ext σ
      have hiff : (0 : Fin 3) ∈ availColorsK pathGraph5 3 σ 2 ↔ ¬ (σ 1 = 0 ∨ σ 3 = 0) := by
        rw [← not_mem_availColorsK_pathGraph5_two]; exact not_not.symm
      rw [mem_filter, hext_eq, not_mem_availColorsK_pathGraph5_two, hiff]
      simp only [mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl, h⟩ <;>
          simp [extC1, extC2, extC3, extC4, extC5] at h ⊢
      · rintro rfl; simp [extC5]
    rw [hfilt, Finset.card_singleton]; norm_num
  refine ⟨pathGraph5, 2, σ₀, extG, pathGraph5_cliqueFree_three, hσ₀_proper, hext_mem,
    hcard, hprob, 0, 2, by decide, ?_, ?_, ?_, ?_⟩
  · dsimp only [P] at hE0; rw [hE0]; norm_num
  · dsimp only [P] at hE0; rw [hE0]; norm_num
  · dsimp only [P] at hE0 hE2 hE02; rw [hE0, hE2, hE02]; norm_num
  · dsimp only [P] at hE2 hE0c hE2_E0c; rw [hE2, hE0c, hE2_E0c]; norm_num

end MolListConcErratum

end Papers.arxiv_2303_15367
