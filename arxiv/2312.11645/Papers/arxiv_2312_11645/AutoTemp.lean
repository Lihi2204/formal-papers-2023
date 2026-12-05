module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Münch, Fritz Schinkel, Sebastian
   Zielinski, Stefan Walter, "Transformation-Dependent Performance-Enhancement of Digital
   Annealer for 3-SAT", arXiv:2312.11645, https://arxiv.org/abs/2312.11645. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2312_11645.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Automatic Temperature Determination (Appendix A)

This module formalizes Appendix A ("Automatic Temperature Determination", Eqs. (A1)–(A9),
`main.tex:772–852`) of `arXiv:2312.11645`, including a public counterexample and sharp repair for
the sign error in the end-temperature exponent of Eq. (A8) (`eqn:app8`, `main.tex:838, 841`).

## Main definitions

* `Papers.arxiv_2312_11645.bitFlip`: single-bit flip state `Xⁱ` from Eq. (A1) (`eqn:app1`).
* `Papers.arxiv_2312_11645.IsLocalMin`, `Papers.arxiv_2312_11645.flipProb`,
  `Papers.arxiv_2312_11645.meanEnergyDiff`: exact local-minimum flip probability Eq. (A2) and
  mean energy difference `ΔE(X)` Eq. (A3).
* `Papers.arxiv_2312_11645.approxFlipProb`, `Papers.arxiv_2312_11645.estimatedTemp`:
  mean-field approximation Eq. (A4) and temperature formula Eq. (A5) (instantiated at `p_start`
  and `p_trans` in Eqs. (A6)–(A7)).
* `Papers.arxiv_2312_11645.dynOffset`: dynamic energy offset `E_dyn_off := μ / k` Eq. (A9).

## Main results

* `Papers.arxiv_2312_11645.bitVal_bitFlip_apply`, `Papers.arxiv_2312_11645.hammingDist_bitFlip`:
  Eq. (A1) characterization and unit Hamming distance.
* `Papers.arxiv_2312_11645.flipProb_mem_Icc_of_isLocalMin`: at any local minimum with `T > 0`,
  `p_flip ∈ [0, 1]`.
* `Papers.arxiv_2312_11645.estimatedTemp_pos`,
  `Papers.arxiv_2312_11645.approxFlipProb_eq_iff_temp_eq`,
  `Papers.arxiv_2312_11645.estimatedTemp_strictMono_p`: exact inversion of Eq. (A4) to Eq. (A5)
  and strict monotonicity (`p_trans < p_start → T_trans < T_start`).
* `Papers.arxiv_2312_11645.expSchedule_trans_eq`,
  `Papers.arxiv_2312_11645.expSchedule_endTemp_eq`,
  `Papers.arxiv_2312_11645.expSchedule_eq_app8_counterexample`: verification of the intermediate
  exponential schedule relation `main.tex:837`, public counterexample showing the literal negative
  exponent `T_trans^(-1/ν)` in Eq. (A8) (`main.tex:838, 841`) fails under all standing hypotheses,
  and proof of the sharp repair `T_end = T_start^(1 - 1/ν) * T_trans^(1/ν)`.
-/

public section

namespace Papers.arxiv_2312_11645

/-! ### Bit-Flip State, Local Minima, and Flip Probability (Eqs. (A1)–(A3)) -/

/-- State `Xⁱ` obtained from `X` by flipping bit `i` (Eq. (A1), `eqn:app1`, `main.tex:781–787`). -/
def bitFlip {N : ℕ} (x : Fin N → Bool) (i : Fin N) : Fin N → Bool :=
  Function.update x i (!x i)

/-- Bit-flip evaluation at the flipped index `i`. -/
@[simp] theorem bitFlip_apply_self {N : ℕ} (x : Fin N → Bool) (i : Fin N) :
    bitFlip x i i = !x i := by
  simp [bitFlip]

/-- Bit-flip evaluation at any unflipped index `j ≠ i`. -/
@[simp] theorem bitFlip_apply_ne {N : ℕ} (x : Fin N → Bool) {i j : Fin N} (h : j ≠ i) :
    bitFlip x i j = x j := by
  simp [bitFlip, h]

/-- Real `{0, 1}` coordinate formula for `bitFlip`, matching Eq. (A1) (`main.tex:782–786`)
verbatim: `xⁱⱼ = 1 - xⱼ` for `i = j` and `xⱼ` for `i ≠ j`. -/
theorem bitVal_bitFlip_apply {N : ℕ} (x : Fin N → Bool) (i j : Fin N) :
    bitVal (bitFlip x i j) = if i = j then 1 - bitVal (x j) else bitVal (x j) := by
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte, bitFlip_apply_self, bitVal_not]
  · simp only [h, ↓reduceIte, bitFlip_apply_ne x (Ne.symm h)]

/-- Flipping bit `i` twice recovers `x`. -/
theorem bitFlip_involutive {N : ℕ} (x : Fin N → Bool) (i : Fin N) :
    bitFlip (bitFlip x i) i = x := by
  funext j
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

/-- A single bit flip changes the state by Hamming distance `1`. -/
theorem hammingDist_bitFlip {N : ℕ} (x : Fin N → Bool) (i : Fin N) :
    hammingDist x (bitFlip x i) = 1 := by
  simp only [hammingDist]
  have hset : (Finset.univ.filter fun j : Fin N ↦ x j ≠ bitFlip x i j) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases h : j = i
    · subst h
      simp
    · simp [h]
  rw [hset, Finset.card_singleton]

/-- `x` is a local minimum of energy function `E` if no single bit flip lowers energy. -/
def IsLocalMin {N : ℕ} (E : (Fin N → Bool) → ℝ) (x : Fin N → Bool) : Prop :=
  ∀ i : Fin N, E x ≤ E (bitFlip x i)

/-- Exact escape flip probability at temperature `T` from Eq. (A2) (`eqn:app2`,
`main.tex:792–794`): `p_flip = 1 - ∏ᵢ (1 - exp(-(E(Xⁱ) - E(X)) / T))`. -/
noncomputable def flipProb {N : ℕ} (E : (Fin N → Bool) → ℝ) (x : Fin N → Bool) (T : ℝ) : ℝ :=
  1 - ∏ i : Fin N, (1 - Real.exp (-(E (bitFlip x i) - E x) / T))

/-- Mean single-flip energy difference `ΔE(X) = (1/N) ∑ᵢ (E(Xⁱ) - E(X))` from Eq. (A3)
(`eqn:app3`, `main.tex:798–800`). -/
noncomputable def meanEnergyDiff {N : ℕ} (E : (Fin N → Bool) → ℝ) (x : Fin N → Bool) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, (E (bitFlip x i) - E x)

/-- At any local minimum `x` and positive temperature `T > 0`, the escape flip probability
Eq. (A2) lies in `[0, 1]`. -/
theorem flipProb_mem_Icc_of_isLocalMin {N : ℕ} {E : (Fin N → Bool) → ℝ} {x : Fin N → Bool}
    (hmin : IsLocalMin E x) {T : ℝ} (hT : 0 < T) :
    0 ≤ flipProb E x T ∧ flipProb E x T ≤ 1 := by
  have hfac : ∀ i : Fin N,
      0 ≤ 1 - Real.exp (-(E (bitFlip x i) - E x) / T) ∧
        1 - Real.exp (-(E (bitFlip x i) - E x) / T) ≤ 1 := by
    intro i
    have hdiff : 0 ≤ E (bitFlip x i) - E x := sub_nonneg.mpr (hmin i)
    have harg : -(E (bitFlip x i) - E x) / T ≤ 0 := by
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hdiff) hT.le
    have hexp_le : Real.exp (-(E (bitFlip x i) - E x) / T) ≤ 1 := Real.exp_le_one_iff.mpr harg
    have hexp_pos : 0 < Real.exp (-(E (bitFlip x i) - E x) / T) := Real.exp_pos _
    exact ⟨by linarith, by linarith⟩
  have hprod_nn : 0 ≤ ∏ i : Fin N, (1 - Real.exp (-(E (bitFlip x i) - E x) / T)) :=
    Finset.prod_nonneg fun i _ ↦ (hfac i).1
  have hprod_le : ∏ i : Fin N, (1 - Real.exp (-(E (bitFlip x i) - E x) / T)) ≤ 1 := by
    have haux : ∀ s : Finset (Fin N),
        ∏ i ∈ s, (1 - Real.exp (-(E (bitFlip x i) - E x) / T)) ≤ 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have hnn : 0 ≤ ∏ i ∈ s, (1 - Real.exp (-(E (bitFlip x i) - E x) / T)) :=
          Finset.prod_nonneg fun i _ ↦ (hfac i).1
        nlinarith [(hfac a).1, (hfac a).2]
    exact haux Finset.univ
  rw [flipProb]
  exact ⟨by linarith, by linarith⟩

/-- At any local minimum `x`, `meanEnergyDiff E x ≥ 0`. -/
theorem meanEnergyDiff_nonneg_of_isLocalMin {N : ℕ} {E : (Fin N → Bool) → ℝ} {x : Fin N → Bool}
    (hmin : IsLocalMin E x) : 0 ≤ meanEnergyDiff E x := by
  rw [meanEnergyDiff]
  have hsum : 0 ≤ ∑ i : Fin N, (E (bitFlip x i) - E x) :=
    Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hmin i)
  have hinv : 0 ≤ (1 : ℝ) / (N : ℝ) := by positivity
  exact mul_nonneg hinv hsum

/-! ### Mean-Field Flip Probability and Temperature Inversion (Eqs. (A4)–(A7)) -/

/-- Mean-field approximation `1 - ∏ᵢ (1 - exp(-μ / T))` from Eq. (A4) (`eqn:app4`,
`main.tex:804–806`), where `μ = 𝔼(ΔE(X))`. -/
noncomputable def approxFlipProb (N : ℕ) (μ T : ℝ) : ℝ :=
  1 - ∏ _i : Fin N, (1 - Real.exp (-μ / T))

/-- Closed-form power expression `1 - (1 - exp(-μ / T))^N` for Eq. (A4). -/
theorem approxFlipProb_eq_one_sub_pow (N : ℕ) (μ T : ℝ) :
    approxFlipProb N μ T = 1 - (1 - Real.exp (-μ / T)) ^ N := by
  simp [approxFlipProb]

/-- Estimated temperature `T = -μ / ln(1 - (1 - p)^(1/N))` from Eq. (A5) (`eqn:app5`,
`main.tex:811`), instantiated at `p_start` in Eq. (A6) (`eqn:app6`) and `p_trans` in Eq. (A7)
(`eqn:app7`). -/
noncomputable def estimatedTemp (N : ℕ) (μ p : ℝ) : ℝ :=
  -μ / Real.log (1 - (1 - p) ^ ((1 : ℝ) / N))

private theorem rpow_inv_nat_mem_Ioo {N : ℕ} (hN : 0 < N) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < (1 - p) ^ ((1 : ℝ) / N) ∧ (1 - p) ^ ((1 : ℝ) / N) < 1 := by
  have h1p0 : 0 < 1 - p := by linarith
  have h1p1 : 1 - p < 1 := by linarith
  have hexp_pos : (0 : ℝ) < (1 : ℝ) / N := by positivity
  refine ⟨Real.rpow_pos_of_pos h1p0 _, ?_⟩
  exact Real.rpow_lt_one h1p0.le h1p1 hexp_pos

/-- For `N > 0`, `μ > 0`, and `p ∈ (0, 1)`, the estimated temperature Eq. (A5) is strictly
positive. -/
theorem estimatedTemp_pos {N : ℕ} (hN : 0 < N) {μ p : ℝ} (hμ : 0 < μ) (hp0 : 0 < p)
    (hp1 : p < 1) : 0 < estimatedTemp N μ p := by
  have hq := rpow_inv_nat_mem_Ioo hN hp0 hp1
  have harg0 : 0 < 1 - (1 - p) ^ ((1 : ℝ) / N) := by linarith
  have harg1 : 1 - (1 - p) ^ ((1 : ℝ) / N) < 1 := by linarith
  have hlog_neg : Real.log (1 - (1 - p) ^ ((1 : ℝ) / N)) < 0 := Real.log_neg harg0 harg1
  rw [estimatedTemp]
  exact div_pos_of_neg_of_neg (by linarith) hlog_neg

/-- **Temperature Inversion Theorem (Eq. (A4) ↔ Eq. (A5), `main.tex:804–812`)**: For `N > 0`,
`μ > 0`, `p ∈ (0, 1)`, and `T > 0`, `1 - (1 - exp(-μ / T))^N = p` holds if and only if
`T = -μ / ln(1 - (1 - p)^(1/N))`. -/
theorem approxFlipProb_eq_iff_temp_eq {N : ℕ} (hN : 0 < N) {μ p T : ℝ} (hμ : 0 < μ)
    (hp0 : 0 < p) (hp1 : p < 1) (hT : 0 < T) :
    approxFlipProb N μ T = p ↔ T = estimatedTemp N μ p := by
  rw [approxFlipProb_eq_one_sub_pow, estimatedTemp]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hq := rpow_inv_nat_mem_Ioo hN hp0 hp1
  have harg0 : 0 < 1 - (1 - p) ^ ((1 : ℝ) / N) := by linarith
  have harg1 : 1 - (1 - p) ^ ((1 : ℝ) / N) < 1 := by linarith
  have hlog_neg : Real.log (1 - (1 - p) ^ ((1 : ℝ) / N)) < 0 := Real.log_neg harg0 harg1
  have hlog_ne : Real.log (1 - (1 - p) ^ ((1 : ℝ) / N)) ≠ 0 := hlog_neg.ne
  have hexp_lt1 : Real.exp (-μ / T) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hT)
  have hbase_nn : 0 ≤ 1 - Real.exp (-μ / T) := by linarith
  constructor
  · intro hp_eq
    have hpow : (1 - Real.exp (-μ / T)) ^ N = 1 - p := by linarith
    have hrpow : 1 - Real.exp (-μ / T) = (1 - p) ^ ((1 : ℝ) / N) := by
      calc
        1 - Real.exp (-μ / T) = ((1 - Real.exp (-μ / T)) ^ (N : ℝ)) ^ ((1 : ℝ) / N) := by
          rw [← Real.rpow_mul hbase_nn, mul_one_div_cancel hN_ne, Real.rpow_one]
        _ = ((1 - Real.exp (-μ / T)) ^ N) ^ ((1 : ℝ) / N) := by rw [Real.rpow_natCast]
        _ = (1 - p) ^ ((1 : ℝ) / N) := by rw [hpow]
    have hexp_eq : Real.exp (-μ / T) = 1 - (1 - p) ^ ((1 : ℝ) / N) := by linarith
    have hlog_eq : -μ / T = Real.log (1 - (1 - p) ^ ((1 : ℝ) / N)) := by
      rw [← hexp_eq, Real.log_exp]
    have hT_ne : T ≠ 0 := hT.ne'
    field_simp [hT_ne, hlog_ne] at hlog_eq ⊢
    linarith
  · intro hT_eq
    have hlog_eq : -μ / T = Real.log (1 - (1 - p) ^ ((1 : ℝ) / N)) := by
      have hT_ne : T ≠ 0 := hT.ne'
      rw [hT_eq]
      field_simp [hlog_ne]
    have hexp_eq : Real.exp (-μ / T) = 1 - (1 - p) ^ ((1 : ℝ) / N) := by
      rw [hlog_eq, Real.exp_log harg0]
    have hbase_eq : 1 - Real.exp (-μ / T) = (1 - p) ^ ((1 : ℝ) / N) := by linarith
    have hpow : (1 - Real.exp (-μ / T)) ^ N = 1 - p := by
      rw [hbase_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ 1 - p),
        one_div_mul_cancel hN_ne, Real.rpow_one]
    linarith

/-- Higher target flip probability requires a strictly higher temperature (so in particular
`p_trans = 0.5 < p_start = 0.99` yields `T_trans < T_start`, Eqs. (A6)–(A7)). -/
theorem estimatedTemp_strictMono_p {N : ℕ} (hN : 0 < N) {μ p₁ p₂ : ℝ} (hμ : 0 < μ)
    (hp₁ : 0 < p₁) (hlt : p₁ < p₂) (hp₂ : p₂ < 1) :
    estimatedTemp N μ p₁ < estimatedTemp N μ p₂ := by
  have hexp_pos : (0 : ℝ) < (1 : ℝ) / N := by positivity
  have hq₁ := rpow_inv_nat_mem_Ioo hN hp₁ (lt_trans hlt hp₂)
  have hq₂ := rpow_inv_nat_mem_Ioo hN (lt_trans hp₁ hlt) hp₂
  have hrpow_lt : (1 - p₂) ^ ((1 : ℝ) / N) < (1 - p₁) ^ ((1 : ℝ) / N) :=
    Real.rpow_lt_rpow (by linarith) (by linarith) hexp_pos
  have harg₁_pos : 0 < 1 - (1 - p₁) ^ ((1 : ℝ) / N) := by linarith
  have harg₂_lt1 : 1 - (1 - p₂) ^ ((1 : ℝ) / N) < 1 := by linarith
  have hlog_lt : Real.log (1 - (1 - p₁) ^ ((1 : ℝ) / N)) <
      Real.log (1 - (1 - p₂) ^ ((1 : ℝ) / N)) :=
    Real.log_lt_log harg₁_pos (by linarith)
  have hlog₂_neg : Real.log (1 - (1 - p₂) ^ ((1 : ℝ) / N)) < 0 :=
    Real.log_neg (by linarith) harg₂_lt1
  have hlog₁_neg : Real.log (1 - (1 - p₁) ^ ((1 : ℝ) / N)) < 0 := lt_trans hlog_lt hlog₂_neg
  have hneg_lt : -Real.log (1 - (1 - p₂) ^ ((1 : ℝ) / N)) <
      -Real.log (1 - (1 - p₁) ^ ((1 : ℝ) / N)) := by linarith
  have hpos₂ : 0 < -Real.log (1 - (1 - p₂) ^ ((1 : ℝ) / N)) := by linarith
  have hdiv : μ / (-Real.log (1 - (1 - p₁) ^ ((1 : ℝ) / N))) <
      μ / (-Real.log (1 - (1 - p₂) ^ ((1 : ℝ) / N))) :=
    div_lt_div_of_pos_left hμ hpos₂ hneg_lt
  rw [estimatedTemp, estimatedTemp, neg_div, neg_div, ← div_neg, ← div_neg]
  exact hdiv

/-! ### Exponential Schedule End Temperature: Counterexample and Sharp Repair for Eq. (A8) -/

/-- Verification of the intermediate exponential-schedule identity (`main.tex:837`): from
`T_start * d^I = T_end` and `T_start * d^(ν I) = T_trans`, we have
`T_start * T_start^(-ν) * T_end^ν = T_trans`. -/
theorem expSchedule_trans_eq {T_start T_trans T_end d I ν : ℝ}
    (hTs : 0 < T_start) (hd : 0 < d)
    (hend : T_start * d ^ I = T_end) (htrans : T_start * d ^ (ν * I) = T_trans) :
    T_start * T_start ^ (-ν) * T_end ^ ν = T_trans := by
  have hdI : d ^ I = T_start⁻¹ * T_end := by
    have hTs_ne : T_start ≠ 0 := hTs.ne'
    calc
      d ^ I = T_start⁻¹ * (T_start * d ^ I) := by field_simp [hTs_ne]
      _ = T_start⁻¹ * T_end := by rw [hend]
  have hdI_pos : 0 < d ^ I := Real.rpow_pos_of_pos hd I
  have hpow : d ^ (ν * I) = T_start ^ (-ν) * T_end ^ ν := by
    rw [mul_comm ν I, Real.rpow_mul hd.le, hdI,
      Real.mul_rpow (inv_nonneg.mpr hTs.le) (by linarith [mul_pos hTs hdI_pos] : 0 ≤ T_end),
      Real.inv_rpow hTs.le, Real.rpow_neg hTs.le]
  rw [← htrans, hpow]
  ring

/-- **Sharp Repair of Eq. (A8) (`eqn:app8`, `main.tex:838, 841`)**: Under the standing
exponential-decay hypotheses (`T_start, T_trans, T_end, d > 0`, `0 < ν ≤ 1`,
`T_start * d^I = T_end`, `T_start * d^(ν I) = T_trans`), the exact end temperature is
`T_end = T_start^(1 - 1/ν) * T_trans^(1/ν)` (with positive exponent `+1/ν` on `T_trans`,
not `-1/ν`). -/
theorem expSchedule_endTemp_eq {T_start T_trans T_end d I ν : ℝ}
    (hTs : 0 < T_start) (hd : 0 < d) (hν : 0 < ν)
    (hend : T_start * d ^ I = T_end) (htrans : T_start * d ^ (ν * I) = T_trans) :
    T_end = T_start ^ (1 - 1 / ν) * T_trans ^ (1 / ν) := by
  have hTe : 0 < T_end := by
    rw [← hend]
    positivity
  have hmid := expSchedule_trans_eq hTs hd hend htrans
  have hν_ne : ν ≠ 0 := hν.ne'
  have hTs_pow_pos : 0 < T_start ^ (1 - ν) := Real.rpow_pos_of_pos hTs _
  have hTtr_eq : T_trans = T_start ^ (1 - ν) * T_end ^ ν := by
    rw [← hmid, sub_eq_add_neg, Real.rpow_add hTs, Real.rpow_one]
  rw [hTtr_eq, Real.mul_rpow hTs_pow_pos.le (Real.rpow_pos_of_pos hTe _).le,
    ← Real.rpow_mul hTs.le, ← Real.rpow_mul hTe.le, mul_one_div_cancel hν_ne, Real.rpow_one,
    ← mul_assoc, ← Real.rpow_add hTs]
  have hexp : 1 - 1 / ν + (1 - ν) * (1 / ν) = 0 := by
    field_simp [hν_ne]
    ring
  rw [hexp, Real.rpow_zero, one_mul]

/-- Substitution of Eq. (A7) into the repaired Eq. (A8):
`T_end = T_start^(1 - 1/ν) * (-μ / ln(1 - (1 - p_trans)^(1/N)))^(1/ν)`. -/
theorem expSchedule_endTemp_eq_estimatedTemp {N : ℕ} {μ p_trans T_start T_trans T_end d I ν : ℝ}
    (hTs : 0 < T_start) (hd : 0 < d) (hν : 0 < ν)
    (hend : T_start * d ^ I = T_end) (htrans : T_start * d ^ (ν * I) = T_trans)
    (hTt_est : T_trans = estimatedTemp N μ p_trans) :
    T_end = T_start ^ (1 - 1 / ν) * (estimatedTemp N μ p_trans) ^ (1 / ν) := by
  rw [← hTt_est]
  exact expSchedule_endTemp_eq hTs hd hν hend htrans

/-- **Public Counterexample to Literal Eq. (A8) (`eqn:app8`, `main.tex:838, 841`)**: Under all
standing hypotheses of Appendix A (with `N = 1`, `I = 4`, `p_trans = 1/2`, `μ = 2 ln 2`,
`T_start = 8`, `d = 1/2`, `ν = 1/2`, giving `T_trans = 2` and `T_end = 1/2`), the literal
formula `T_start^(1 - 1/ν) * T_trans^(-1/ν)` evaluates to `1/32 ≠ 1/2 = T_end`. -/
theorem expSchedule_eq_app8_counterexample :
    ∃ (N I : ℕ) (μ p_trans T_start T_trans T_end d ν : ℝ),
      0 < N ∧ 0 < I ∧ 0 < μ ∧ p_trans = 1 / 2 ∧
      0 < d ∧ d < 1 ∧ 0 < ν ∧ ν ≤ 1 ∧
      0 < T_end ∧ T_end < T_trans ∧ T_trans < T_start ∧
      T_trans = estimatedTemp N μ p_trans ∧
      T_start * d ^ (I : ℝ) = T_end ∧
      T_start * d ^ (ν * (I : ℝ)) = T_trans ∧
      T_end ≠ T_start ^ (1 - 1 / ν) * T_trans ^ (-1 / ν) ∧
      T_end = T_start ^ (1 - 1 / ν) * T_trans ^ (1 / ν) := by
  refine ⟨1, 4, 2 * Real.log 2, 1 / 2, 8, 2, 1 / 2, 1 / 2, 1 / 2, ?_⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  have hTt_est : (2 : ℝ) = estimatedTemp 1 (2 * Real.log 2) (1 / 2) := by
    unfold estimatedTemp
    have harg : (1 : ℝ) - (1 - 1 / 2 : ℝ) ^ ((1 : ℝ) / (1 : ℕ)) = 1 / 2 := by norm_num
    rw [harg, hlog_half]
    have hne : Real.log 2 ≠ 0 := hlog2_pos.ne'
    field_simp [hne]
  have hend : (8 : ℝ) * (1 / 2 : ℝ) ^ ((4 : ℕ) : ℝ) = 1 / 2 := by
    rw [Real.rpow_natCast]
    norm_num
  have htrans : (8 : ℝ) * (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) * ((4 : ℕ) : ℝ)) = 2 := by
    have hexp : (1 / 2 : ℝ) * ((4 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    norm_num
  have hlit : (8 : ℝ) ^ (1 - 1 / (1 / 2 : ℝ)) * (2 : ℝ) ^ (-1 / (1 / 2 : ℝ)) = 1 / 32 := by
    have he1 : (1 : ℝ) - 1 / (1 / 2 : ℝ) = (-1 : ℤ) := by norm_num
    have he2 : (-1 : ℝ) / (1 / 2 : ℝ) = (-2 : ℤ) := by norm_num
    rw [he1, he2, Real.rpow_intCast, Real.rpow_intCast]
    norm_num
  have hrep : (8 : ℝ) ^ (1 - 1 / (1 / 2 : ℝ)) * (2 : ℝ) ^ (1 / (1 / 2 : ℝ)) = 1 / 2 := by
    have he1 : (1 : ℝ) - 1 / (1 / 2 : ℝ) = (-1 : ℤ) := by norm_num
    have he2 : (1 : ℝ) / (1 / 2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [he1, he2, Real.rpow_intCast, Real.rpow_natCast]
    norm_num
  refine ⟨by norm_num, by norm_num, by linarith, rfl, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, hTt_est, hend, htrans, ?_, hrep.symm⟩
  rw [hlit]
  norm_num

/-! ### Dynamic Energy Offset Parameter (Eq. (A9), `main.tex:845–851`) -/

/-- Dynamic energy offset `E_dyn_off := μ / k` from Eq. (A9) (`eqn:app9`, `main.tex:850`),
designed to climb out of a local minimum of expected depth `μ` in `k` steps. -/
noncomputable def dynOffset (μ : ℝ) (k : ℕ) : ℝ :=
  μ / k

/-- Adding `dynOffset μ k` over `k` steps recovers the expected depth `μ` (`main.tex:847–850`). -/
theorem mul_dynOffset_eq (μ : ℝ) {k : ℕ} (hk : 0 < k) : (k : ℝ) * dynOffset μ k = μ := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [dynOffset, mul_div_cancel₀ _ hk_ne]

/-- For `μ > 0` and `k > 0`, `dynOffset μ k > 0`. -/
theorem dynOffset_pos {μ : ℝ} (hμ : 0 < μ) {k : ℕ} (hk : 0 < k) : 0 < dynOffset μ k := by
  rw [dynOffset]
  exact div_pos hμ (Nat.cast_pos.mpr hk)

end Papers.arxiv_2312_11645
