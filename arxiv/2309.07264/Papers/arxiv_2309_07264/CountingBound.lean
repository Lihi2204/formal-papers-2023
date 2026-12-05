module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivekanand Paligadu, Oliver Johnson,
   Matthew Aldridge, "Small Error Algorithms for Tropical Group Testing", arXiv:2309.07264 (v2),
   https://arxiv.org/abs/2309.07264v2 (arXiv:2309.07264v2), DOI:
   https://doi.org/10.1109/tit.2024.3445271. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2309_07264.Model

import PaperLib.Combinatorics.Enumerative.Multinomial.StirlingEntropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Tropical Counting Bound (`arXiv:2309.07264v2`, Section 3.2 & Appendix A)

Formalization of the magic numbers, Shannon-entropy multinomial expansion `\eqref{eq:tropmag}`,
fiber-counting optimality argument, and information-theoretic counting bound `\label{thm:counting}`
from Section 3.2 and Appendix A of *Small Error Algorithms for Tropical Group Testing* by Paligadu,
Johnson, and Aldridge (`arXiv:2309.07264v2`, `revised.tex`,
lines 292–318 and 1280–1315).

## Main declarations

- **Magic numbers & Shannon entropy**: `classicalMagicNumber`, `classicalMagicNumber_def`,
  `tropicalMagicNumber`, `tropicalMagicNumber_def`, `tropicalMagicNumber_zero_right`,
  `tropicalMagicNumber_eq_zero_of_card_eq_one`,
  `tropicalMagicNumber_eq_zero_of_deficientMultinomial_eq_one`, `tropicalMagicNumber_one`,
  `shannonEntropy`, `shannonEntropy_def`, `shannonEntropy_nonneg`.
- **Magic-number expansion**: `tropicalMagicNumber_eq`,
  `le_logb_multinomial`, `logb_multinomial_le`, `tendsto_logb_multinomial_div`.
- **Outcome fibers & counting optimality**: `outcomeFiber`, `outcomeFiber_def`, `mem_outcomeFiber`,
  `sum_card_outcomeFiber_eq_deficientMultinomial`, `sum_subProb_le_card_image`,
  `countingBound_fiber_sum_le`, `combinatorialPriorMeasure_randomized_decoder_success_le`,
  `combinatorialPriorMeasure_real_decoder_success_le`.
- **Counting bound**: `countingBound_prod_measure_le`,
  `countingBound_prod_measure_randomized_le`, `countingBound_jointTestMeasure_le`,
  `pow_div_deficientMultinomial_eq_rpow`, `countingBound_prod_measure_rpow_le`,
  `countingBound_jointTestMeasure_rpow_le`, `countingBound_classical_eq`,
  `two_rpow_neg_classicalMagicNumber_sub`, `countingBound_classical_jointTestMeasure_le`,
  `countingBound_benchmark_witness`.

## Source correspondence

- `revised.tex` lines 294–297: `classicalMagicNumber`,
  `countingBound_classical_eq`, `two_rpow_neg_classicalMagicNumber_sub`,
  `countingBound_classical_jointTestMeasure_le`.
- `revised.tex` lines 303–311:
  `tropicalMagicNumber`, `countingBound_prod_measure_le`, `countingBound_jointTestMeasure_le`,
  `pow_div_deficientMultinomial_eq_rpow`, `countingBound_prod_measure_rpow_le`,
  `countingBound_jointTestMeasure_rpow_le`.
- `revised.tex` lines 313–316: `shannonEntropy`,
  `tropicalMagicNumber_eq`, `le_logb_multinomial`, `logb_multinomial_le`,
  `tendsto_logb_multinomial_div`.
- `revised.tex` lines 1284–1314 (`Appendix \ref{sec:counting}`): `outcomeFiber`,
  `sum_card_outcomeFiber_eq_deficientMultinomial`, `sum_subProb_le_card_image`,
  `countingBound_fiber_sum_le`, `combinatorialPriorMeasure_randomized_decoder_success_le`,
  `combinatorialPriorMeasure_real_decoder_success_le`.

## Formalization Notes

- **`revised.tex` line 1304**: The proof writes $\mathbb{P}(\mathrm{suc} \mid \mathcal{U} =
  \mathbf{u}) \le 1 / |\mathcal{A}_{\mathbf{y}}|$ pointwise inside the sum over $\mathbf{u} \in
  \Sigma_{N,\mathbf{K}}$. That pointwise bound is false for biased or deterministic decoders (if a
  deterministic decoder outputs $\mathbf{u}_0 \in \mathcal{A}_{\mathbf{y}}$, then
  $\mathbb{P}(\mathrm{suc} \mid \mathcal{U} = \mathbf{u}_0) = 1 > 1 / |\mathcal{A}_{\mathbf{y}}|$
  whenever $|\mathcal{A}_{\mathbf{y}}| \ge 2$). The sound invariant is the fiber sum inequality
  $\sum_{\mathbf{u} \in \mathcal{A}_{\mathbf{y}}} \mathbb{P}(\mathrm{suc} \mid \mathcal{U} =
  \mathbf{u}) \le 1$ (`countingBound_fiber_sum_le`), which yields the same conclusion via the
  double-sum fiber swap.
- **`revised.tex` lines 304–316**: Standing assumptions $d \ge 1$ (`0 < d` / `[NeZero d]`) and
  $\sum_r K_r \le N$ are made explicit to guard `Real.logb (d + 1)` and division by
  `Nat.deficientMultinomial N K` against Lean's `Real.logb 1 _ = 0` and `x / 0 = 0` defaults.
-/

namespace Papers.arxiv_2309_07264

open MeasureTheory ProbabilityTheory Filter PaperLib
open scoped BigOperators ENNReal Topology

@[expose] public section

/-! ### Magic numbers and Shannon entropy -/

/-- Classical group-testing magic number $T^*_{\mathrm{class}} = \log_2 \binom{N}{K}$. -/
noncomputable def classicalMagicNumber (N K : ℕ) : ℝ :=
  Real.logb 2 (N.choose K : ℝ)

/-- Definitional unfolding of `classicalMagicNumber`. -/
theorem classicalMagicNumber_def (N K : ℕ) :
    classicalMagicNumber N K = Real.logb 2 (N.choose K : ℝ) := rfl

/-- At `K = 0`, `classicalMagicNumber N 0 = 0`. -/
@[simp] theorem classicalMagicNumber_zero_right (N : ℕ) : classicalMagicNumber N 0 = 0 := by
  simp [classicalMagicNumber_def]

/-- At `K = N`, `classicalMagicNumber N N = 0`. -/
@[simp] theorem classicalMagicNumber_self (N : ℕ) : classicalMagicNumber N N = 0 := by
  simp [classicalMagicNumber_def]

/-- Nonnegativity of `classicalMagicNumber`. -/
theorem classicalMagicNumber_nonneg (N K : ℕ) : 0 ≤ classicalMagicNumber N K := by
  rw [classicalMagicNumber_def]
  rcases Nat.eq_zero_or_pos (N.choose K) with h0 | hpos
  · simp [h0]
  · exact Real.logb_nonneg one_lt_two (by exact_mod_cast hpos)

/-- Tropical group-testing magic number
$T^*_{\mathrm{trop}} = \log_{d+1} \binom{N}{K_1, \dots, K_d, N - K}$. -/
noncomputable def tropicalMagicNumber (d N : ℕ) (K : Fin d → ℕ) : ℝ :=
  Real.logb (d + 1) (Nat.deficientMultinomial N K : ℝ)

/-- Definitional unfolding of `tropicalMagicNumber`. -/
theorem tropicalMagicNumber_def (d N : ℕ) (K : Fin d → ℕ) :
    tropicalMagicNumber d N K = Real.logb (d + 1) (Nat.deficientMultinomial N K : ℝ) := rfl

/-- At `K = 0`, `tropicalMagicNumber d N 0 = 0`. -/
@[simp] theorem tropicalMagicNumber_zero_right (d N : ℕ) :
    tropicalMagicNumber d N (0 : Fin d → ℕ) = 0 := by
  simp [tropicalMagicNumber_def]

/-- At `N = 0`, `tropicalMagicNumber d 0 K = 0`. -/
@[simp] theorem tropicalMagicNumber_zero_left (d : ℕ) (K : Fin d → ℕ) :
    tropicalMagicNumber d 0 K = 0 := by
  rw [tropicalMagicNumber_def, Nat.deficientMultinomial_zero_left]
  split_ifs <;> simp

/-- At `d = 0`, `tropicalMagicNumber 0 N K = 0`. -/
@[simp] theorem tropicalMagicNumber_zero_dim (N : ℕ) (K : Fin 0 → ℕ) :
    tropicalMagicNumber 0 N K = 0 := by
  simp [tropicalMagicNumber_def]

/-- Whenever `(defectiveVectors d N K).card = 1`, `tropicalMagicNumber d N K = 0`. -/
theorem tropicalMagicNumber_eq_zero_of_card_eq_one {d N : ℕ} {K : Fin d → ℕ}
    (hcard : (defectiveVectors d N K).card = 1) : tropicalMagicNumber d N K = 0 := by
  rw [tropicalMagicNumber_def, ← card_defectiveVectors, hcard, Nat.cast_one, Real.logb_one]

/-- Whenever `Nat.deficientMultinomial N K = 1`, `tropicalMagicNumber d N K = 0`. -/
theorem tropicalMagicNumber_eq_zero_of_deficientMultinomial_eq_one {d N : ℕ} {K : Fin d → ℕ}
    (h : Nat.deficientMultinomial N K = 1) : tropicalMagicNumber d N K = 0 := by
  simp [tropicalMagicNumber_def, h]

/-- Classical `d = 1` specialization of `tropicalMagicNumber`. -/
@[simp] theorem tropicalMagicNumber_one (N : ℕ) (K : Fin 1 → ℕ) :
    tropicalMagicNumber 1 N K = classicalMagicNumber N (K 0) := by
  rw [tropicalMagicNumber_def, classicalMagicNumber_def, Nat.deficientMultinomial_unique]
  norm_num

/-- Nonnegativity of `tropicalMagicNumber`. -/
theorem tropicalMagicNumber_nonneg (d N : ℕ) (K : Fin d → ℕ) : 0 ≤ tropicalMagicNumber d N K := by
  rw [tropicalMagicNumber_def]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rcases Nat.eq_zero_or_pos (Nat.deficientMultinomial N K) with h0 | hpos
    · simp [h0]
    · refine Real.logb_nonneg ?_ (by exact_mod_cast hpos)
      exact_mod_cast Nat.succ_lt_succ hd

/-- Base-2 Shannon entropy $H(\theta) = -\sum_{r} \theta_r \log_2 \theta_r$ on `Fin d → ℝ`,
using the convention $0 \log_2 0 = 0$ inherited from `Real.logb 2 0 = 0`. -/
noncomputable def shannonEntropy {d : ℕ} (θ : Fin d → ℝ) : ℝ :=
  -∑ r : Fin d, θ r * Real.logb 2 (θ r)

/-- Definitional unfolding of `shannonEntropy`. -/
theorem shannonEntropy_def {d : ℕ} (θ : Fin d → ℝ) :
    shannonEntropy θ = -∑ r : Fin d, θ r * Real.logb 2 (θ r) := rfl

/-- Zero vector has zero Shannon entropy. -/
@[simp] theorem shannonEntropy_zero (d : ℕ) : shannonEntropy (0 : Fin d → ℝ) = 0 := by
  simp [shannonEntropy_def]

/-- Nonnegativity of `shannonEntropy` on the probability simplex. -/
theorem shannonEntropy_nonneg {d : ℕ} {θ : Fin d → ℝ} (h0 : ∀ r, 0 ≤ θ r) (h1 : ∑ r, θ r = 1) :
    0 ≤ shannonEntropy θ := by
  rw [shannonEntropy_def, neg_nonneg]
  refine Finset.sum_nonpos fun r _ ↦ mul_nonpos_of_nonneg_of_nonpos (h0 r) ?_
  refine Real.logb_nonpos one_lt_two (h0 r) ?_
  calc θ r ≤ ∑ s : Fin d, θ s := Finset.single_le_sum (fun s _ ↦ h0 s) (Finset.mem_univ r)
    _ = 1 := h1

/-! ### Magic-number decomposition and Csiszár–Shields entropy bounds -/

private lemma log_add_one_pos {d : ℕ} (hd : 0 < d) : 0 < Real.log ((d : ℝ) + 1) :=
  Real.log_pos (by exact_mod_cast Nat.succ_lt_succ hd)

private lemma sum_mul_log_eq_sum_mul_shannonEntropy {d : ℕ} (K : Fin d → ℕ) :
    ∑ r : Fin d, (K r : ℝ) * Real.log (((∑ s, K s : ℕ) : ℝ) / K r) =
      ((∑ r, K r : ℕ) : ℝ) * shannonEntropy (fun r ↦ (K r : ℝ) / ((∑ s, K s : ℕ) : ℝ)) *
        Real.log 2 := by
  set Ksum : ℕ := ∑ s, K s
  rw [shannonEntropy_def, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rcases Nat.eq_zero_or_pos (K r) with hKr | hKr
  · simp [hKr]
  · have hKsum_pos : 0 < Ksum :=
      lt_of_lt_of_le hKr (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r))
    have hKr_r : (0 : ℝ) < K r := Nat.cast_pos.mpr hKr
    have hKsum_r : (0 : ℝ) < Ksum := Nat.cast_pos.mpr hKsum_pos
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    rw [Real.logb, Real.log_div hKsum_r.ne' hKr_r.ne', Real.log_div hKr_r.ne' hKsum_r.ne']
    field_simp [hKsum_r.ne', hlog2_ne]
    ring

/-- Exact magic-number decomposition: for `0 < d` and `∑ r, K r ≤ N`,
`tropicalMagicNumber d N K` splits into the scaled classical magic number and the base-`(d + 1)`
logarithm of the multinomial coefficient `Nat.multinomial Finset.univ K`. -/
theorem tropicalMagicNumber_eq {d N : ℕ} (hd : 0 < d) {K : Fin d → ℕ} (hK : ∑ r, K r ≤ N) :
    tropicalMagicNumber d N K =
      classicalMagicNumber N (∑ r, K r) / Real.logb 2 (d + 1) +
        Real.logb (d + 1) (Nat.multinomial Finset.univ K : ℝ) := by
  have hchoose_ne : (N.choose (∑ r, K r) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hK).ne'
  have hmult_ne : (Nat.multinomial Finset.univ K : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.multinomial_pos Finset.univ K).ne'
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hlogd_ne : Real.log ((d : ℝ) + 1) ≠ 0 := (log_add_one_pos hd).ne'
  rw [tropicalMagicNumber_def, Nat.deficientMultinomial_of_le hK, Nat.cast_mul,
    Real.logb_mul hchoose_ne hmult_ne, classicalMagicNumber_def]
  congr 1
  simp only [Real.logb]
  field_simp [hlog2_ne, hlogd_ne]

/-- Non-asymptotic Csiszár–Shields Shannon-entropy lower bound on the multinomial term in
`tropicalMagicNumber_eq` for `0 < d`. -/
theorem le_logb_multinomial {d : ℕ} (hd : 0 < d) (K : Fin d → ℕ) :
    (((∑ r, K r : ℕ) : ℝ) * shannonEntropy (fun r ↦ (K r : ℝ) / ((∑ s, K s : ℕ) : ℝ)) -
      (d : ℝ) * Real.logb 2 (((∑ r, K r : ℕ) : ℝ) + 1)) / Real.logb 2 (d + 1) ≤
      Real.logb (d + 1) (Nat.multinomial Finset.univ K : ℝ) := by
  set Ksum : ℕ := ∑ r, K r
  set S : ℝ := ∑ r : Fin d, (K r : ℝ) * Real.log ((Ksum : ℝ) / K r)
  have hexp := Nat.exp_le_mul_choose_multinomial (s := Finset.univ) (a := K) (n := Ksum) rfl
  have hmult_pos : (0 : ℝ) < Nat.multinomial Finset.univ K :=
    Nat.cast_pos.mpr (Nat.multinomial_pos Finset.univ K)
  have hKsum1_pos : (0 : ℝ) < (Ksum : ℝ) + 1 := by positivity
  have hlog := Real.log_le_log (Real.exp_pos S) hexp
  rw [Real.log_exp, Finset.card_fin, Real.log_mul (pow_pos hKsum1_pos d).ne' hmult_pos.ne',
    Real.log_pow] at hlog
  have hS_eq : S = (Ksum : ℝ) * shannonEntropy (fun r ↦ (K r : ℝ) / (Ksum : ℝ)) * Real.log 2 :=
    sum_mul_log_eq_sum_mul_shannonEntropy K
  have hlogd_pos : 0 < Real.log ((d : ℝ) + 1) := log_add_one_pos hd
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdiv : (S - (d : ℝ) * Real.log ((Ksum : ℝ) + 1)) / Real.log ((d : ℝ) + 1) ≤
      Real.logb (d + 1) (Nat.multinomial Finset.univ K : ℝ) := by
    rw [Real.logb, div_le_div_iff_of_pos_right hlogd_pos]
    linarith
  refine le_of_eq_of_le ?_ hdiv
  rw [hS_eq]
  simp only [Real.logb]
  field_simp [hlog2_pos.ne', hlogd_pos.ne']

/-- Non-asymptotic Csiszár–Shields Shannon-entropy upper bound on the multinomial term in
`tropicalMagicNumber_eq` for `0 < d`. -/
theorem logb_multinomial_le {d : ℕ} (hd : 0 < d) (K : Fin d → ℕ) :
    Real.logb (d + 1) (Nat.multinomial Finset.univ K : ℝ) ≤
      (((∑ r, K r : ℕ) : ℝ) * shannonEntropy (fun r ↦ (K r : ℝ) / ((∑ s, K s : ℕ) : ℝ))) /
        Real.logb 2 (d + 1) := by
  set Ksum : ℕ := ∑ r, K r
  set S : ℝ := ∑ r : Fin d, (K r : ℝ) * Real.log ((Ksum : ℝ) / K r)
  have hexp := Nat.choose_multinomial_le_exp (s := Finset.univ) (a := K) (n := Ksum) rfl
  have hmult_pos : (0 : ℝ) < Nat.multinomial Finset.univ K :=
    Nat.cast_pos.mpr (Nat.multinomial_pos Finset.univ K)
  have hlog := Real.log_le_log hmult_pos hexp
  rw [Real.log_exp] at hlog
  have hS_eq : S = (Ksum : ℝ) * shannonEntropy (fun r ↦ (K r : ℝ) / (Ksum : ℝ)) * Real.log 2 :=
    sum_mul_log_eq_sum_mul_shannonEntropy K
  have hlogd_pos : 0 < Real.log ((d : ℝ) + 1) := log_add_one_pos hd
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdiv :
      Real.logb (d + 1) (Nat.multinomial Finset.univ K : ℝ) ≤ S / Real.log ((d : ℝ) + 1) := by
    rw [Real.logb]
    exact div_le_div_of_nonneg_right hlog hlogd_pos.le
  refine hdiv.trans_eq ?_
  rw [hS_eq]
  simp only [Real.logb]
  field_simp [hlog2_pos.ne', hlogd_pos.ne']

/-- Asymptotic Shannon-entropy limit: for `0 < d`, along any sequence `Kₙ : ℕ → Fin d → ℕ`
with `∑ r, Kₙ n r → ∞` and `(Kₙ n r : ℝ) / ∑ s, Kₙ n s → θ r`,
`log_{d+1} (Nat.multinomial Finset.univ (Kₙ n)) / ∑ r, Kₙ n r → H(θ) / log₂(d + 1)`. -/
theorem tendsto_logb_multinomial_div {d : ℕ} (hd : 0 < d) (Kₙ : ℕ → Fin d → ℕ) (θ : Fin d → ℝ)
    (hKsum : Tendsto (fun n ↦ ∑ r, Kₙ n r) atTop atTop)
    (hθ : ∀ r : Fin d,
      Tendsto (fun n ↦ (Kₙ n r : ℝ) / ((∑ s, Kₙ n s : ℕ) : ℝ)) atTop (𝓝 (θ r))) :
    Tendsto
      (fun n ↦ Real.logb (d + 1) (Nat.multinomial Finset.univ (Kₙ n) : ℝ) /
        ((∑ r, Kₙ n r : ℕ) : ℝ))
      atTop (𝓝 (shannonEntropy θ / Real.logb 2 (d + 1))) := by
  let Ksum : ℕ → ℕ := fun n ↦ ∑ r, Kₙ n r
  let empFreq : ℕ → Fin d → ℝ := fun n r ↦ (Kₙ n r : ℝ) / (Ksum n : ℝ)
  have hKsum_r : Tendsto (fun n ↦ (Ksum n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hKsum
  have hH_eq : ∀ ψ : Fin d → ℝ,
      shannonEntropy ψ = (∑ r : Fin d, Real.negMulLog (ψ r)) / Real.log 2 := fun ψ ↦ by
    rw [shannonEntropy_def, ← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Real.negMulLog, Real.logb]; ring
  have hH_lim : Tendsto (fun n ↦ shannonEntropy (empFreq n)) atTop (𝓝 (shannonEntropy θ)) := by
    simp_rw [hH_eq]
    refine (tendsto_finsetSum Finset.univ fun r _ ↦ ?_).div_const (Real.log 2)
    exact Real.continuous_negMulLog.continuousAt.tendsto.comp (hθ r)
  have hupper_lim : Tendsto (fun n ↦ shannonEntropy (empFreq n) / Real.logb 2 (d + 1)) atTop
      (𝓝 (shannonEntropy θ / Real.logb 2 (d + 1))) :=
    hH_lim.div_const (Real.logb 2 (d + 1))
  have hlog_div :
      Tendsto (fun n ↦ Real.logb 2 ((Ksum n : ℝ) + 1) / (Ksum n : ℝ)) atTop (𝓝 0) := by
    have h1 :
        Tendsto (fun n ↦ Real.logb 2 ((Ksum n : ℝ) + 1) / ((Ksum n : ℝ) + 1)) atTop (𝓝 0) :=
      (Real.isLittleO_logb_id_atTop (b := 2)).tendsto_div_nhds_zero.comp
        (hKsum_r.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun n ↦ ((Ksum n : ℝ) + 1) / (Ksum n : ℝ)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun n ↦ (1 : ℝ) + (Ksum n : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp hKsum_r)
      rw [add_zero] at hinv
      refine hinv.congr' ?_
      filter_upwards [hKsum_r.eventually_gt_atTop 0] with n hn
      field_simp [hn.ne']
    have hmul := h1.mul h2
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [hKsum_r.eventually_gt_atTop 0] with n hn
    have hn1 : (Ksum n : ℝ) + 1 ≠ 0 := by linarith
    field_simp [hn.ne', hn1]
  have hlower_lim : Tendsto
      (fun n ↦ (shannonEntropy (empFreq n) - (d : ℝ) * (Real.logb 2 ((Ksum n : ℝ) + 1) /
        (Ksum n : ℝ))) / Real.logb 2 (d + 1))
      atTop (𝓝 (shannonEntropy θ / Real.logb 2 (d + 1))) := by
    simpa using (hH_lim.sub (tendsto_const_nhds.mul hlog_div)).div_const (Real.logb 2 (d + 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim hupper_lim ?_ ?_
  · filter_upwards [hKsum.eventually_gt_atTop 0] with n hn
    have hn_r : (0 : ℝ) < ∑ r, Kₙ n r := Nat.cast_pos.mpr hn
    have hlo := div_le_div_of_nonneg_right (le_logb_multinomial hd (Kₙ n)) hn_r.le
    dsimp only [Ksum, empFreq]
    refine le_of_eq_of_le ?_ hlo
    field_simp [hn_r.ne']
  · filter_upwards [hKsum.eventually_gt_atTop 0] with n hn
    have hn_r : (0 : ℝ) < ∑ r, Kₙ n r := Nat.cast_pos.mpr hn
    have hhi := div_le_div_of_nonneg_right (logb_multinomial_le hd (Kₙ n)) hn_r.le
    dsimp only [Ksum, empFreq]
    refine hhi.trans_eq ?_
    field_simp [hn_r.ne']

/-! ### Outcome fibers and counting optimality (Appendix A) -/

section FiberCounting

variable {d T N : ℕ} [NeZero d]

/-- Outcome fiber $\mathcal{A}_{\mathbf{y}} \subseteq \Sigma_{N,\mathbf{K}}$ of defectivity vectors
mapping to `y` under `testOutcome x`. -/
def outcomeFiber (K : Fin d → ℕ) (x : TestMatrix T N)
    (y : Fin T → DefectivityLevel d) : Finset (Fin N → DefectivityLevel d) :=
  (defectiveVectors d N K).filter fun u ↦ testOutcome x u = y

/-- Definitional unfolding of `outcomeFiber`. -/
theorem outcomeFiber_def (K : Fin d → ℕ) (x : TestMatrix T N)
    (y : Fin T → DefectivityLevel d) :
    outcomeFiber K x y = (defectiveVectors d N K).filter fun u ↦ testOutcome x u = y := rfl

/-- Membership characterization for `outcomeFiber`. -/
@[simp, grind =] theorem mem_outcomeFiber {K : Fin d → ℕ} {x : TestMatrix T N}
    {y : Fin T → DefectivityLevel d} {u : Fin N → DefectivityLevel d} :
    u ∈ outcomeFiber K x y ↔ u ∈ defectiveVectors d N K ∧ testOutcome x u = y := by
  simp [outcomeFiber_def]

/-- Nonemptiness of `outcomeFiber K x y` characterizes membership of `y` in the outcome image. -/
theorem mem_image_testOutcome_iff {K : Fin d → ℕ} {x : TestMatrix T N}
    {y : Fin T → DefectivityLevel d} :
    y ∈ (defectiveVectors d N K).image (testOutcome x) ↔ (outcomeFiber K x y).Nonempty := by
  simp [Finset.Nonempty, mem_outcomeFiber]

/-- Outcome fibers for distinct outcome vectors are disjoint. -/
theorem outcomeFiber_disjoint (K : Fin d → ℕ) (x : TestMatrix T N)
    {y₁ y₂ : Fin T → DefectivityLevel d} (hne : y₁ ≠ y₂) :
    Disjoint (outcomeFiber K x y₁) (outcomeFiber K x y₂) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((mem_outcomeFiber.mp h₁).2.symm.trans (mem_outcomeFiber.mp h₂).2)

/-- The cardinalities of outcome fibers `outcomeFiber K x y` sum to
`Nat.deficientMultinomial N K`. -/
theorem sum_card_outcomeFiber_eq_deficientMultinomial (K : Fin d → ℕ) (x : TestMatrix T N) :
    ∑ y : Fin T → DefectivityLevel d, (outcomeFiber K x y).card = Nat.deficientMultinomial N K := by
  rw [← card_defectiveVectors d N K]
  have hpart : defectiveVectors d N K = Finset.univ.biUnion fun y ↦ outcomeFiber K x y := by
    ext u
    simp [mem_outcomeFiber]
  rw [hpart, Finset.card_biUnion fun y₁ _ y₂ _ hne ↦ outcomeFiber_disjoint K x hne]

/-- **Double-sum fiber swap inequality**: any real weight `subProb` summing to at most `1` on every
nonempty fiber `outcomeFiber K x y` sums over `defectiveVectors d N K` to at most the number of
realizable outcome vectors. -/
theorem sum_subProb_le_card_image {K : Fin d → ℕ} (x : TestMatrix T N)
    (subProb : (Fin N → DefectivityLevel d) → ℝ)
    (hsub : ∀ y ∈ (defectiveVectors d N K).image (testOutcome x),
      ∑ u ∈ outcomeFiber K x y, subProb u ≤ 1) :
    ∑ u ∈ defectiveVectors d N K, subProb u ≤
      (((defectiveVectors d N K).image (testOutcome x)).card : ℝ) := by
  have hswap : ∑ u ∈ defectiveVectors d N K, subProb u =
      ∑ y : Fin T → DefectivityLevel d, ∑ u ∈ outcomeFiber K x y, subProb u := by
    calc ∑ u ∈ defectiveVectors d N K, subProb u
        = ∑ u ∈ defectiveVectors d N K,
            ∑ y : Fin T → DefectivityLevel d, if testOutcome x u = y then subProb u else 0 := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp
      _ = ∑ y : Fin T → DefectivityLevel d,
            ∑ u ∈ defectiveVectors d N K, if testOutcome x u = y then subProb u else 0 :=
          Finset.sum_comm
      _ = ∑ y : Fin T → DefectivityLevel d, ∑ u ∈ outcomeFiber K x y, subProb u := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [outcomeFiber_def, Finset.sum_filter]
  have hrestrict : ∑ y : Fin T → DefectivityLevel d, ∑ u ∈ outcomeFiber K x y, subProb u =
      ∑ y ∈ (defectiveVectors d N K).image (testOutcome x),
        ∑ u ∈ outcomeFiber K x y, subProb u := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_
    have hemp : outcomeFiber K x y = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp (mt mem_image_testOutcome_iff.mpr hy)
    simp [hemp]
  rw [hswap, hrestrict]
  calc ∑ y ∈ (defectiveVectors d N K).image (testOutcome x), ∑ u ∈ outcomeFiber K x y, subProb u
      ≤ ∑ _y ∈ (defectiveVectors d N K).image (testOutcome x), (1 : ℝ) :=
        Finset.sum_le_sum hsub
    _ = (((defectiveVectors d N K).image (testOutcome x)).card : ℝ) := by simp

/-- **Fiber-inversion counting optimality bound**: for `∑ r, K r ≤ N` and any `subProb` whose
sum on every nonempty outcome fiber is at most `1`, its uniform average over
`defectiveVectors d N K` is at most `(d + 1) ^ T / Nat.deficientMultinomial N K`. -/
theorem countingBound_fiber_sum_le {K : Fin d → ℕ} (hK : ∑ r, K r ≤ N)
    (x : TestMatrix T N) (subProb : (Fin N → DefectivityLevel d) → ℝ)
    (hsub : ∀ y ∈ (defectiveVectors d N K).image (testOutcome x),
      ∑ u ∈ outcomeFiber K x y, subProb u ≤ 1) :
    (Nat.deficientMultinomial N K : ℝ)⁻¹ * ∑ u ∈ defectiveVectors d N K, subProb u ≤
      ((d + 1 : ℝ) ^ T) / (Nat.deficientMultinomial N K : ℝ) := by
  have hpos : (0 : ℝ) < Nat.deficientMultinomial N K :=
    Nat.cast_pos.mpr (Nat.deficientMultinomial_pos_of_le hK)
  have hcard : (((defectiveVectors d N K).image (testOutcome x)).card : ℝ) ≤ (d + 1 : ℝ) ^ T := by
    exact_mod_cast (Finset.card_le_univ ((defectiveVectors d N K).image (testOutcome x))).trans_eq
      (card_outcomeVectors T d)
  rw [← inv_mul_eq_div]
  exact mul_le_mul_of_nonneg_left ((sum_subProb_le_card_image x subProb hsub).trans hcard)
    (inv_nonneg.mpr hpos.le)

/-- **Fixed-design counting bound for randomized decoders**: for any `∑ r, K r ≤ N`, any fixed
test matrix `x`, and any sub-probability decoding kernel `randAlg` (`∀ y, randAlg y Set.univ ≤ 1`),
the prior-averaged recovery probability is at most `(d + 1) ^ T / Nat.deficientMultinomial N K`. -/
theorem combinatorialPriorMeasure_randomized_decoder_success_le {K : Fin d → ℕ} (hK : ∑ r, K r ≤ N)
    (x : TestMatrix T N)
    (randAlg : (Fin T → DefectivityLevel d) → Measure (Fin N → DefectivityLevel d))
    (hprob : ∀ y, randAlg y Set.univ ≤ 1) :
    (Nat.deficientMultinomial N K : ℝ)⁻¹ *
        ∑ u ∈ defectiveVectors d N K, (randAlg (testOutcome x u)).real {u} ≤
      ((d + 1 : ℝ) ^ T) / (Nat.deficientMultinomial N K : ℝ) := by
  refine countingBound_fiber_sum_le hK x (fun u ↦ (randAlg (testOutcome x u)).real {u}) ?_
  intro y _
  have hrewrite : ∑ u ∈ outcomeFiber K x y, (randAlg (testOutcome x u)).real {u} =
      ∑ u ∈ outcomeFiber K x y, (randAlg y).real {u} :=
    Finset.sum_congr rfl fun u hu ↦ by rw [(mem_outcomeFiber.mp hu).2]
  rw [hrewrite]
  have hdisj : ((outcomeFiber K x y : Finset (Fin N → DefectivityLevel d)) :
      Set (Fin N → DefectivityLevel d)).PairwiseDisjoint (fun u ↦ ({u} : Set _)) :=
    fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
  have hmeas : ∑ u ∈ outcomeFiber K x y, (randAlg y) {u} ≤ 1 := by
    rw [← measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_singleton _]
    exact (measure_mono (Set.subset_univ _)).trans (hprob y)
  have hne_top : ∀ u ∈ outcomeFiber K x y, (randAlg y) {u} ≠ ⊤ := fun u _ ↦
    ((measure_mono (Set.subset_univ _)).trans (hprob y)).trans_lt ENNReal.one_lt_top |>.ne
  have htoReal := ENNReal.toReal_mono ENNReal.one_ne_top hmeas
  rw [ENNReal.toReal_sum hne_top, ENNReal.toReal_one] at htoReal
  exact htoReal

omit [NeZero d] in
private lemma combinatorialPriorMeasure_real_pred_eq {K : Fin d → ℕ} (hK : ∑ r, K r ≤ N)
    (p : (Fin N → DefectivityLevel d) → Prop) [DecidablePred p] :
    (combinatorialPriorMeasure hK).real {u | p u} = (Nat.deficientMultinomial N K : ℝ)⁻¹ *
      ∑ u ∈ defectiveVectors d N K, if p u then (1 : ℝ) else 0 := by
  classical
  rw [measureReal_def, combinatorialPriorMeasure_def, Measure.uniformOfFinset_apply,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, card_defectiveVectors,
    div_eq_inv_mul, Finset.card_filter, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : p u <;> simp [hu]

/-- **Fixed-design counting bound for deterministic decoders**: for any `∑ r, K r ≤ N`, any fixed
test matrix `x`, and any deterministic decoder `alg`, the success probability under
`combinatorialPriorMeasure hK` is at most `(d + 1) ^ T / Nat.deficientMultinomial N K`. -/
theorem combinatorialPriorMeasure_real_decoder_success_le {K : Fin d → ℕ} (hK : ∑ r, K r ≤ N)
    (x : TestMatrix T N)
    (alg : TestMatrix T N → (Fin T → DefectivityLevel d) → (Fin N → DefectivityLevel d)) :
    (combinatorialPriorMeasure hK).real {u | alg x (testOutcome x u) = u} ≤
      ((d + 1 : ℝ) ^ T) / (Nat.deficientMultinomial N K : ℝ) := by
  rw [combinatorialPriorMeasure_real_pred_eq hK]
  have hbound := combinatorialPriorMeasure_randomized_decoder_success_le hK x
    (fun y ↦ Measure.dirac (alg x y)) (fun _ ↦ by simp)
  refine le_of_eq_of_le ?_ hbound
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : alg x (testOutcome x u) = u
  · simp [hu]
  · simp [hu, Set.mem_singleton_iff]

/-! ### Joint-design counting bounds -/

omit [NeZero d] in
private lemma prod_combinatorialPriorMeasure_real_eq_sum_design {K : Fin d → ℕ} (hK : ∑ r, K r ≤ N)
    (ρ : Measure (TestMatrix T N)) [IsProbabilityMeasure ρ]
    (E : Set ((Fin N → DefectivityLevel d) × TestMatrix T N)) :
    ((combinatorialPriorMeasure hK).prod ρ).real E =
      ∑ x : TestMatrix T N, ρ.real {x} * (combinatorialPriorMeasure hK).real {u | (u, x) ∈ E} := by
  rw [measureReal_def, Measure.prod_apply_symm MeasurableSet.of_discrete, lintegral_fintype,
    ENNReal.toReal_sum (by simp [ENNReal.mul_ne_top])]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [ENNReal.toReal_mul, mul_comm, ← measureReal_def, ← measureReal_def]; rfl

omit [NeZero d] in
private lemma sum_measureReal_singleton_eq_one (ρ : Measure (TestMatrix T N))
    [IsProbabilityMeasure ρ] :
    ∑ x : TestMatrix T N, ρ.real {x} = 1 := by
  have hdisj : ((Finset.univ : Finset (TestMatrix T N)) :
      Set (TestMatrix T N)).PairwiseDisjoint (fun x ↦ ({x} : Set _)) :=
    fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
  have huniv :
      (⋃ x ∈ (Finset.univ : Finset (TestMatrix T N)), ({x} : Set (TestMatrix T N))) = Set.univ := by
    ext; simp
  rw [← measureReal_biUnion_finset hdisj fun _ _ ↦ measurableSet_singleton _, huniv, probReal_univ]

/-- **Counting bound over an arbitrary test-design probability measure**: for any
`∑ r, K r ≤ N`, any probability measure `ρ` on `TestMatrix T N`, and any decoding algorithm
`alg`, the joint success probability under `(combinatorialPriorMeasure hK).prod ρ` is at most
`(d + 1) ^ T / Nat.deficientMultinomial N K`. -/
theorem countingBound_prod_measure_le {K : Fin d → ℕ} (hK : ∑ r, K r ≤ N)
    (ρ : Measure (TestMatrix T N)) [IsProbabilityMeasure ρ]
    (alg : TestMatrix T N → (Fin T → DefectivityLevel d) → (Fin N → DefectivityLevel d)) :
    ((combinatorialPriorMeasure hK).prod ρ).real {ω | alg ω.2 (testOutcome ω.2 ω.1) = ω.1} ≤
      ((d + 1 : ℝ) ^ T) / (Nat.deficientMultinomial N K : ℝ) := by
  rw [prod_combinatorialPriorMeasure_real_eq_sum_design hK ρ]
  have hterm : ∀ x : TestMatrix T N,
      ρ.real {x} * (combinatorialPriorMeasure hK).real {u | alg x (testOutcome x u) = u} ≤
        ρ.real {x} * (((d + 1 : ℝ) ^ T) / (Nat.deficientMultinomial N K : ℝ)) := fun x ↦
    mul_le_mul_of_nonneg_left (combinatorialPriorMeasure_real_decoder_success_le hK x alg)
      measureReal_nonneg
  calc ∑ x : TestMatrix T N,
        ρ.real {x} * (combinatorialPriorMeasure hK).real {u | alg x (testOutcome x u) = u}
      ≤ ∑ x : TestMatrix T N,
          ρ.real {x} * (((d + 1 : ℝ) ^ T) / (Nat.deficientMultinomial N K : ℝ)) :=
        Finset.sum_le_sum fun x _ ↦ hterm x
    _ = (∑ x : TestMatrix T N, ρ.real {x}) *
          (((d + 1 : ℝ) ^ T) / (Nat.deficientMultinomial N K : ℝ)) :=
        (Finset.sum_mul _ _ _).symm
    _ = ((d + 1 : ℝ) ^ T) / (Nat.deficientMultinomial N K : ℝ) := by
        rw [sum_measureReal_singleton_eq_one ρ, one_mul]

/-- **Counting bound for randomized decoders over an arbitrary test-design measure**: for any
`∑ r, K r ≤ N`, probability measure `ρ` on `TestMatrix T N`, and sub-probability decoding kernel
`randAlg`, the `ρ`-averaged recovery probability is at most
`(d + 1) ^ T / Nat.deficientMultinomial N K`. -/
theorem countingBound_prod_measure_randomized_le {K : Fin d → ℕ} (hK : ∑ r, K r ≤ N)
    (ρ : Measure (TestMatrix T N)) [IsProbabilityMeasure ρ]
    (randAlg : TestMatrix T N → (Fin T → DefectivityLevel d) →
      Measure (Fin N → DefectivityLevel d))
    (hprob : ∀ x y, randAlg x y Set.univ ≤ 1) :
    ∑ x : TestMatrix T N, ρ.real {x} * ((Nat.deficientMultinomial N K : ℝ)⁻¹ *
        ∑ u ∈ defectiveVectors d N K, (randAlg x (testOutcome x u)).real {u}) ≤
      ((d + 1 : ℝ) ^ T) / (Nat.deficientMultinomial N K : ℝ) := by
  have hterm : ∀ x : TestMatrix T N,
      ρ.real {x} * ((Nat.deficientMultinomial N K : ℝ)⁻¹ *
          ∑ u ∈ defectiveVectors d N K, (randAlg x (testOutcome x u)).real {u}) ≤
        ρ.real {x} * (((d + 1 : ℝ) ^ T) / (Nat.deficientMultinomial N K : ℝ)) := fun x ↦
    mul_le_mul_of_nonneg_left
      (combinatorialPriorMeasure_randomized_decoder_success_le hK x (randAlg x) (hprob x))
      measureReal_nonneg
  calc ∑ x : TestMatrix T N, ρ.real {x} * ((Nat.deficientMultinomial N K : ℝ)⁻¹ *
          ∑ u ∈ defectiveVectors d N K, (randAlg x (testOutcome x u)).real {u})
      ≤ ∑ x : TestMatrix T N,
          ρ.real {x} * (((d + 1 : ℝ) ^ T) / (Nat.deficientMultinomial N K : ℝ)) :=
        Finset.sum_le_sum fun x _ ↦ hterm x
    _ = (∑ x : TestMatrix T N, ρ.real {x}) *
          (((d + 1 : ℝ) ^ T) / (Nat.deficientMultinomial N K : ℝ)) :=
        (Finset.sum_mul _ _ _).symm
    _ = ((d + 1 : ℝ) ^ T) / (Nat.deficientMultinomial N K : ℝ) := by
        rw [sum_measureReal_singleton_eq_one ρ, one_mul]

/-- **Counting bound for the i.i.d. Bernoulli joint test measure**: for any `∑ r, K r ≤ N`,
`p : unitInterval`, and decoding algorithm `alg`, the joint success probability under
`jointTestMeasure T hK p` is at most `(d + 1) ^ T / Nat.deficientMultinomial N K`. -/
theorem countingBound_jointTestMeasure_le {K : Fin d → ℕ} (hK : ∑ r, K r ≤ N) (p : unitInterval)
    (alg : TestMatrix T N → (Fin T → DefectivityLevel d) → (Fin N → DefectivityLevel d)) :
    (jointTestMeasure T hK p).real {ω | alg ω.2 (testOutcome ω.2 ω.1) = ω.1} ≤
      ((d + 1 : ℝ) ^ T) / (Nat.deficientMultinomial N K : ℝ) := by
  rw [jointTestMeasure_def]
  exact countingBound_prod_measure_le hK (bernoulliDesignMeasure T N p) alg

/-- Exponential magic-number identity: for `[NeZero d]` and `∑ r, K r ≤ N`,
`(d + 1) ^ T / Nat.deficientMultinomial N K = (d + 1) ^ (-(tropicalMagicNumber d N K - T))`. -/
theorem pow_div_deficientMultinomial_eq_rpow {K : Fin d → ℕ} (hK : ∑ r, K r ≤ N) :
    ((d + 1 : ℝ) ^ T) / (Nat.deficientMultinomial N K : ℝ) =
      ((d : ℝ) + 1) ^ (-(tropicalMagicNumber d N K - T)) := by
  have hd_gt : (1 : ℝ) < (d : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ (NeZero.pos d)
  have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := zero_lt_one.trans hd_gt
  have hmult_pos : (0 : ℝ) < Nat.deficientMultinomial N K :=
    Nat.cast_pos.mpr (Nat.deficientMultinomial_pos_of_le hK)
  rw [show -(tropicalMagicNumber d N K - (T : ℝ)) = (T : ℝ) - tropicalMagicNumber d N K by ring,
    Real.rpow_sub hd_pos, Real.rpow_natCast, tropicalMagicNumber_def,
    Real.rpow_logb hd_pos hd_gt.ne' hmult_pos]

/-- Exponential magic-number counting bound under any test-design probability measure `ρ`. -/
theorem countingBound_prod_measure_rpow_le {K : Fin d → ℕ} (hK : ∑ r, K r ≤ N)
    (ρ : Measure (TestMatrix T N)) [IsProbabilityMeasure ρ]
    (alg : TestMatrix T N → (Fin T → DefectivityLevel d) → (Fin N → DefectivityLevel d)) :
    ((combinatorialPriorMeasure hK).prod ρ).real {ω | alg ω.2 (testOutcome ω.2 ω.1) = ω.1} ≤
      ((d : ℝ) + 1) ^ (-(tropicalMagicNumber d N K - T)) := by
  rw [← pow_div_deficientMultinomial_eq_rpow hK]
  exact countingBound_prod_measure_le hK ρ alg

/-- Exponential magic-number counting bound under `jointTestMeasure T hK p`. -/
theorem countingBound_jointTestMeasure_rpow_le {K : Fin d → ℕ} (hK : ∑ r, K r ≤ N)
    (p : unitInterval)
    (alg : TestMatrix T N → (Fin T → DefectivityLevel d) → (Fin N → DefectivityLevel d)) :
    (jointTestMeasure T hK p).real {ω | alg ω.2 (testOutcome ω.2 ω.1) = ω.1} ≤
      ((d : ℝ) + 1) ^ (-(tropicalMagicNumber d N K - T)) := by
  rw [jointTestMeasure_def]
  exact countingBound_prod_measure_rpow_le hK (bernoulliDesignMeasure T N p) alg

end FiberCounting

/-- Classical `d = 1` specialization equating `(1 + 1)^T / Nat.deficientMultinomial N K` to
`2 ^ (-(classicalMagicNumber N (K 0) - T))`. -/
theorem countingBound_classical_eq {N T : ℕ} (K : Fin 1 → ℕ) (hK : K 0 ≤ N) :
    ((1 + 1 : ℝ) ^ T) / (Nat.deficientMultinomial N K : ℝ) =
      (2 : ℝ) ^ (-(classicalMagicNumber N (K 0) - T)) := by
  have hKsum : ∑ r, K r ≤ N := by simpa using hK
  have h := pow_div_deficientMultinomial_eq_rpow (T := T) hKsum
  norm_num at h ⊢
  simpa [tropicalMagicNumber_one] using h

/-- Classical `d = 1` identity `2 ^ (-(classicalMagicNumber N K₀ - T)) = 2 ^ T / N.choose K₀`. -/
theorem two_rpow_neg_classicalMagicNumber_sub {N T K₀ : ℕ} (hK : K₀ ≤ N) :
    (2 : ℝ) ^ (-(classicalMagicNumber N K₀ - T)) = (2 : ℝ) ^ T / (N.choose K₀ : ℝ) := by
  let K : Fin 1 → ℕ := fun _ ↦ K₀
  have h := (countingBound_classical_eq (T := T) K hK).symm
  norm_num at h
  simpa [K, Nat.deficientMultinomial_unique] using h

/-- Classical `d = 1` counting bound for `jointTestMeasure`. -/
theorem countingBound_classical_jointTestMeasure_le {N T : ℕ} {K : Fin 1 → ℕ} (hK : ∑ r, K r ≤ N)
    (p : unitInterval)
    (alg : TestMatrix T N → (Fin T → DefectivityLevel 1) → (Fin N → DefectivityLevel 1)) :
    (jointTestMeasure T hK p).real {ω | alg ω.2 (testOutcome ω.2 ω.1) = ω.1} ≤
      (2 : ℝ) ^ (-(classicalMagicNumber N (K 0) - T)) := by
  have hK0 : K 0 ≤ N := by simpa using hK
  exact (countingBound_jointTestMeasure_le hK p alg).trans_eq
    (by simpa [one_add_one_eq_two] using countingBound_classical_eq K hK0)

/-! ### Non-vacuity benchmark witness -/

/-- Concrete joint non-vacuity witness on `d = 2`, `N = 5`, `K = ![1, 2]`:
at `T = 2`, the counting bound gives `(2 + 1) ^ 2 / 30 = 3 / 10 < 1` (so every algorithm under
`jointTestMeasure 2 hK p` has exact-recovery probability at most `3 / 10 < 1`), whereas at `T = 4`
the counting bound `(2 + 1) ^ 4 / 30 = 81 / 30 > 1` is vacuous. -/
theorem countingBound_benchmark_witness :
    let K : Fin 2 → ℕ := ![1, 2]
    let hK : ∑ r, K r ≤ 5 := by decide
    Nat.deficientMultinomial 5 K = 30 ∧
      ((2 + 1 : ℝ) ^ 2) / (Nat.deficientMultinomial 5 K : ℝ) = 3 / 10 ∧
      ((2 + 1 : ℝ) ^ 2) / (Nat.deficientMultinomial 5 K : ℝ) < 1 ∧
      1 < ((2 + 1 : ℝ) ^ 4) / (Nat.deficientMultinomial 5 K : ℝ) ∧
      ((2 + 1 : ℝ) ^ 4) / (Nat.deficientMultinomial 5 K : ℝ) = 81 / 30 ∧
      ∀ (p : unitInterval)
        (alg : TestMatrix 2 5 → (Fin 2 → DefectivityLevel 2) → (Fin 5 → DefectivityLevel 2)),
        (jointTestMeasure 2 hK p).real {ω | alg ω.2 (testOutcome ω.2 ω.1) = ω.1} ≤ 3 / 10 := by
  intro K hK
  have hmult : Nat.deficientMultinomial 5 K = 30 := by decide
  have hmult_r : (Nat.deficientMultinomial 5 K : ℝ) = 30 := by exact_mod_cast hmult
  refine ⟨hmult, ?_, ?_, ?_, ?_, fun p alg ↦ ?_⟩
  · rw [hmult_r]; norm_num
  · rw [hmult_r]; norm_num
  · rw [hmult_r]; norm_num
  · rw [hmult_r]; norm_num
  · exact (countingBound_jointTestMeasure_le hK p alg).trans_eq (by rw [hmult_r]; norm_num)

end

end Papers.arxiv_2309_07264
