module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenz Frühwirth, Manuel Hauke, "On the
   metric upper density of Birkhoff sums for irrational rotations", arXiv:2303.15992,
   https://arxiv.org/abs/2303.15992, DOI: https://doi.org/10.1088/1361-6544/ad086f. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
 -/

public import Papers.arxiv_2303_15992.DiscontinuousCases
public import Papers.arxiv_2303_15992.GrowthReduction

import PaperLib.Algebra.GeneralisedGaussKuzmin.KhintchineLevy
import Papers.arxiv_2303_15992.DensityWindows
import Papers.arxiv_2303_15992.OstrowskiComboDensity
import Papers.arxiv_2303_15992.RefinedBorelBernstein

/-!
# Refined Metric Upper-Density and Denjoy–Koksma Sharpness Theorems for Rational Discontinuities

This module formalizes **Theorem 7** (`\label{ThmUpperDensDiscFunctionsRefined}`) and **Theorem 8**
(`\label{ThmKoksRefined}`) of Frühwirth and Hauke (`arXiv:2303.15992`) for piecewise smooth
`1`-periodic observables with rational discontinuities (`HasRatBreakDecomp`,
`IsPiecewiseSmoothRatDisc`):

- **Refined Khintchine upper-density theorem (`\label{ThmUpperDensDiscFunctionsRefined}`)**:
  for `HasRatBreakDecomp f x h`, `q : ℚ`, and monotone `ψ : ℝ → ℝ` positive on `(0, ∞)` with
  `∑ 1 / ψ(k + 1) = ∞`:
  1. When `totalBreakJump f x ≠ 0 ∨ tailJumpMoment (fun t ↦ f (t + q)) (shiftedRatBreaks x q) ≠ 0`
     (which holds for every `q : ℚ` whenever `totalBreakJump f x ≠ 0` or `ν ≤ 2`), both
     `birkhoffPosGeSet f α q (ψ ∘ log)` and `birkhoffNegLeSet f α q (ψ ∘ log)` have upper natural
     density `1` for Lebesgue-almost every `α ∈ [0, 1)`.
  2. When both invariants vanish at phase `q` — and hence unconditionally for every
     `HasRatBreakDecomp f x h` and every `q : ℚ` — both sets have strictly positive upper natural
     density for Lebesgue-almost every `α ∈ [0, 1)`.
- **Refined Denjoy–Koksma sharpness theorem (`\label{ThmKoksRefined}`)**:
  without any auxiliary test function `ψ`, using `iteratedLogBenchmark` internally:
  1. Under `totalBreakJump f x ≠ 0 ∨ tailJumpMoment f_q x_q ≠ 0` (including `q = 0`,
     `totalBreakJump f x ≠ 0`, and `ν ≤ 2`), for every `r ∈ (0, 1)` there exists `C > 0`
     (independent of `α`) such that for almost every `α ∈ [0, 1)`, both
     `birkhoffPosGeSet f α q (fun N ↦ C * cfPartQuotPrefixSum α (cfScaleIndex α N))` and
     `birkhoffNegLeSet` have upper natural density at least `r` (established simultaneously on a
     single full-measure set of `α` across all `r ∈ (0, 1)`).
  2. When both invariants vanish — and hence unconditionally for every `HasRatBreakDecomp f x h`
     and every `IsPiecewiseSmoothRatDisc f` across all `q : ℚ` — there exist `r₀ > 0` and `C > 0`
     (independent of `α`) such that both sets have upper natural density at least `r₀` for almost
     every `α ∈ [0, 1)`.

## Main declarations

- `ae_restrict_Ico_ratDisc_upperNaturalDensity_eq_one_zero`,
  `ae_restrict_Ico_ratDisc_upperNaturalDensity_eq_one_of_shifted`,
  `ae_restrict_Ico_ratDisc_upperNaturalDensity_eq_one_of_totalBreakJump_ne_zero`,
  `ae_restrict_Ico_ratDisc_upperNaturalDensity_eq_one_of_le_two`, plus `_tendsto` and
  `_eventually_le` specializations: upper-density-`1` branch of Theorem 7.
- `ae_restrict_Ico_ratDisc_upperNaturalDensity_pos_zero`,
  `ae_restrict_Ico_ratDisc_upperNaturalDensity_pos_of_shifted_zero`,
  `ae_restrict_Ico_ratDisc_upperNaturalDensity_pos`, plus `_of_tendsto` and `_of_eventually_le`
  specializations: positive-upper-density branch of Theorem 7.
- `forall_Ioo_exists_const_ae_restrict_Ico_ratDisc_koksma_ge_of_shifted`,
  `ae_restrict_Ico_forall_Ioo_exists_const_ratDisc_koksma_ge_of_shifted` (plus `_zero`,
  `_of_totalBreakJump`, `_of_le_two`),
  `exists_pos_ae_restrict_Ico_ratDisc_koksma_ge_zero`,
  `exists_pos_ae_restrict_Ico_ratDisc_koksma_ge_of_shifted_zero`,
  `exists_pos_ae_restrict_Ico_ratDisc_koksma_ge`,
  `ae_restrict_Ico_exists_pos_ratDisc_koksma_ge`,
  `exists_pos_ae_restrict_Ico_piecewiseSmoothRatDisc_koksma_ge`,
  `ae_restrict_Ico_exists_pos_piecewiseSmoothRatDisc_koksma_ge`: Theorem 8.

## Source correspondence

- `main.tex` (`arXiv:2303.15992`):
  - `\label{ThmUpperDensDiscFunctionsRefined}` (Theorem 7, lines 429–439; proof, lines 855–921).
  - `\label{ThmKoksRefined}` (Theorem 8, lines 442–458; proof, lines 890–924).

## Formalization notes

- **Shifted tail-jump moment in Theorems 7 and 8 (`arXiv:2303.15992`, lines 431–458, 857)**:
  the printed condition uses prefix jump sums `c_i = ∑_{j=1}^i A_j` at phase `0` and invokes Lemma
  3.1 to claim rational-shift invariance for all `q ∈ ℚ`. As shown by the counterexamples in
  `RepresentationCounterexamples` and `DiscontinuousMain`, the sharp condition at phase `q ∈ ℚ` is
  `totalBreakJump f x ≠ 0 ∨ tailJumpMoment (fun t ↦ f (t + q)) (shiftedRatBreaks x q) ≠ 0` (which
  holds automatically for all `q ∈ ℚ` when `totalBreakJump f x ≠ 0` or `ν ≤ 2`).
- **Unused `ψ` parameter in Theorem 8 (`arXiv:2303.15992`, line 444)**:
  Theorem 8 carries over `ψ` from Theorem 7 in its preamble even though `ψ` does not appear in the
  conclusion; the proof uses an internal super-`K log K` divergent scale (`iteratedLogBenchmark`),
  so Theorem 8 is stated without `ψ`.
-/

@[expose] public section

open Dynamics Finset Filter Function MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2303_15992

/-! ### 1. Negation, Phase-Shift, and Ostrowski Scale-Window Helpers -/

section Helpers

lemma mem_birkhoffPosGeSet_iff {f : ℝ → ℝ} {α q : ℝ} {Φ : ℕ → ℝ} {N : ℕ} :
    N ∈ birkhoffPosGeSet f α q Φ ↔ 1 ≤ N ∧ Φ N ≤ periodicBirkhoffSum f α q N := Iff.rfl

lemma mem_birkhoffNegLeSet_iff {f : ℝ → ℝ} {α q : ℝ} {Φ : ℕ → ℝ} {N : ℕ} :
    N ∈ birkhoffNegLeSet f α q Φ ↔ 1 ≤ N ∧ periodicBirkhoffSum f α q N ≤ -Φ N := Iff.rfl

lemma cfPartQuotPrefixSum_def (α : ℝ) (K : ℕ) :
    cfPartQuotPrefixSum α K = ∑ i ∈ Finset.Icc 1 K, cfPartQuotNat α i := rfl

private lemma birkhoffNegLeSet_eq_pos_neg (f : ℝ → ℝ) (α q : ℝ) (Φ : ℕ → ℝ) :
    birkhoffNegLeSet f α q Φ = birkhoffPosGeSet (fun t ↦ -f t) α q Φ := by
  ext N
  simp only [mem_birkhoffNegLeSet_iff, mem_birkhoffPosGeSet_iff, periodicBirkhoffSum_neg_fun]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩

lemma birkhoffPosGeSet_translate_rat {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (α : ℝ) (q : ℚ) (Φ : ℕ → ℝ) :
    birkhoffPosGeSet f α (q : ℝ) Φ = birkhoffPosGeSet (fun t ↦ f (t + (q : ℝ))) α 0 Φ := by
  ext N
  simp only [mem_birkhoffPosGeSet_iff, periodicBirkhoffSum_translate hf_per, zero_add]

lemma birkhoffNegLeSet_translate_rat {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (α : ℝ) (q : ℚ) (Φ : ℕ → ℝ) :
    birkhoffNegLeSet f α (q : ℝ) Φ = birkhoffNegLeSet (fun t ↦ f (t + (q : ℝ))) α 0 Φ := by
  ext N
  simp only [mem_birkhoffNegLeSet_iff, periodicBirkhoffSum_translate hf_per, zero_add]

private lemma hasRatBreakDecomp_neg {f : ℝ → ℝ} {ν : ℕ} {x : Fin ν → ℚ} {h : ℝ → ℝ}
    (hf : HasRatBreakDecomp f x h) :
    HasRatBreakDecomp (fun t ↦ -f t) x (fun t ↦ -h t) := by
  obtain ⟨hf_per, hν, hx_mono, hx01, hf_diff, hh_bv, hf_deriv, i₀, L, R, hL, hR, hne⟩ := hf
  have hhd : ∀ t ∈ Set.Ico (0 : ℝ) 1, (∀ i, t ≠ (x i : ℝ)) →
      HasDerivAt (fun u ↦ -f u) (-h t) t := fun t ht htx ↦ by
    have hd : HasDerivAt f (h t) t := by
      rw [← hf_deriv t ht htx]; exact (hf_diff t ht htx).hasDerivAt
    exact hd.neg
  have hneg_bv : BoundedVariationOn (fun t ↦ -h t) (Set.Ico (0 : ℝ) 1) := by
    have heq : eVariationOn (fun t ↦ -h t) (Set.Ico (0 : ℝ) 1) =
        eVariationOn h (Set.Ico (0 : ℝ) 1) := by
      refine iSup_congr fun p ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
        show -h (p.2.1 (k + 1)) - -h (p.2.1 k) = -(h (p.2.1 (k + 1)) - h (p.2.1 k)) by ring,
        abs_neg]
    rwa [BoundedVariationOn, heq]
  exact ⟨fun t ↦ by dsimp only; rw [hf_per t], hν, hx_mono, hx01,
    fun t ht htx ↦ (hhd t ht htx).differentiableAt, hneg_bv,
    fun t ht htx ↦ (hhd t ht htx).deriv,
    i₀, -L, -R, hL.neg, hR.neg, fun heq ↦ hne (by linarith)⟩

private lemma breakJump_neg_of_decomp {f : ℝ → ℝ} {ν : ℕ} {x : Fin ν → ℚ} {h : ℝ → ℝ}
    (hf : HasRatBreakDecomp f x h) (i : Fin ν) :
    breakJump (fun t ↦ -f t) x i = -breakJump f x i := by
  obtain ⟨L, R, hL, hR, hj⟩ := hf.exists_tendsto_left_right i
  rw [hj, breakJump_def, jumpAt_eq_of_tendsto hL.neg hR.neg]
  ring

private lemma totalBreakJump_neg_of_decomp {f : ℝ → ℝ} {ν : ℕ} {x : Fin ν → ℚ} {h : ℝ → ℝ}
    (hf : HasRatBreakDecomp f x h) :
    totalBreakJump (fun t ↦ -f t) x = -totalBreakJump f x := by
  rw [totalBreakJump_def, totalBreakJump_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ breakJump_neg_of_decomp hf i

private lemma tailJumpMoment_neg_of_decomp {f : ℝ → ℝ} {ν : ℕ} {x : Fin ν → ℚ} {h : ℝ → ℝ}
    (hf : HasRatBreakDecomp f x h) :
    tailJumpMoment (fun t ↦ -f t) x = -tailJumpMoment f x := by
  rw [tailJumpMoment_eq_sum_breakJump_mul, tailJumpMoment_eq_sum_breakJump_mul,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [breakJump_neg_of_decomp hf i]; ring

private lemma ae_restrict_Ico_irrational :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)), Irrational α := by
  rw [ae_restrict_iff' measurableSet_Ico, ae_iff]
  have hsub : {α : ℝ | ¬ (α ∈ Set.Ico (0 : ℝ) 1 → Irrational α)} ⊆
      Set.range (Rat.cast : ℚ → ℝ) := fun α hα ↦ by
    push Not at hα; obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hα.2; exact ⟨q, hq.symm⟩
  exact measure_mono_null hsub ((Set.countable_range _).measure_zero volume)

private lemma exists_strictMono_mem_of_infinite {S : Set ℕ} (hS : S.Infinite) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ j, k j ∈ S := by
  have hex : ∀ n : ℕ, ∃ m ∈ S, n < m := fun n ↦ by
    obtain ⟨m, hm_ge, hmS⟩ :=
      Filter.frequently_atTop.mp (Nat.frequently_atTop_iff_infinite.mpr hS) (n + 1)
    exact ⟨m, hmS, by omega⟩
  let k : ℕ → ℕ := Nat.rec (hex 0).choose (fun _ prev ↦ (hex prev).choose)
  refine ⟨k, strictMono_nat_of_lt_succ fun j ↦ (hex (k j)).choose_spec.2, fun j ↦ ?_⟩
  cases j with
  | zero => exact (hex 0).choose_spec.1
  | succ j => exact (hex (k j)).choose_spec.1

private lemma one_le_mul_log_of_four_le {K : ℕ} (hK4 : 4 ≤ K) :
    (1 : ℝ) ≤ (K : ℝ) * Real.log (K : ℝ) := by
  have hK_R : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK4
  have he12 : Real.exp (1 / 2) ≤ 2 := by
    have h := Real.add_one_le_exp (-1 / 2 : ℝ)
    rw [show (1 / 2 : ℝ) = -(-1 / 2) by ring, Real.exp_neg]
    exact inv_le_of_inv_le₀ two_pos (by linarith)
  have he1 : Real.exp 1 ≤ 4 := by
    calc Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
      _ ≤ 2 * 2 := mul_le_mul he12 he12 (Real.exp_nonneg _) two_pos.le
      _ = 4 := by norm_num
  have hlog1 : (1 : ℝ) ≤ Real.log (K : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (he1.trans hK_R)
  nlinarith

private lemma cfPartQuotPrefixSum_cast_split (α : ℝ) {K : ℕ} (hK : 1 ≤ K) :
    (cfPartQuotPrefixSum α K : ℝ) =
      (cfPartQuotNat α K : ℝ) + ∑ i ∈ Finset.Icc 1 (K - 1), (cfPartQuotNat α i : ℝ) := by
  have hins : Finset.Icc 1 K = insert K (Finset.Icc 1 (K - 1)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : K ∉ Finset.Icc 1 (K - 1) := by simp only [Finset.mem_Icc]; omega
  rw [cfPartQuotPrefixSum_def, hins, Finset.sum_insert hnotmem, Nat.cast_add, Nat.cast_sum]

private lemma tendsto_floor_window_atTop {α : ℝ} (hα : Irrational α) {k : ℕ → ℕ}
    (hk : StrictMono k) {c : ℝ} (hc : 0 < c)
    (hA : ∀ᶠ j in atTop, 1 / c ≤ (cfPartQuotNat α (k j) : ℝ)) :
    Tendsto (fun j ↦
      Nat.floor (c * (cfPartQuotNat α (k j) : ℝ) * (convDen α (k j - 1) : ℝ))) atTop atTop := by
  have hk_top : Tendsto (fun j ↦ k j - 1) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b; obtain ⟨J, hJ⟩ := (tendsto_atTop_atTop.mp hk.tendsto_atTop) (b + 1)
    exact ⟨J, fun j hj ↦ by have := hJ j hj; omega⟩
  refine tendsto_atTop_mono' atTop ?_ hk_top
  filter_upwards [hA] with j hjA
  have hcA : 1 ≤ c * (cfPartQuotNat α (k j) : ℝ) := by
    rw [mul_comm]; exact (div_le_iff₀ hc).mp hjA
  have hKL : ((k j - 1 : ℕ) : ℕ∞) ≤ cfLength α := by
    rw [cfLength_eq_top_iff.mpr hα]; exact le_top
  have hq_ge : k j - 1 ≤ convDen α (k j - 1) := le_convDen_of_le_cfLength hKL
  refine hq_ge.trans ((Nat.le_floor_iff (by positivity)).mpr ?_)
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) hcA

private lemma birkhoff_ostrowski_step_lower {f : ℝ → ℝ} {ν : ℕ} {x : Fin ν → ℚ} {h : ℝ → ℝ}
    (hf : HasRatBreakDecomp f x h) {α : ℝ} (hα : Irrational α) {C_α : ℝ}
    (hC_α : ∀ (q : ℚ) (N : ℕ), |periodicBirkhoffSum f α (q : ℝ) N -
      periodicBirkhoffSum (ratDiscModelFun x (breakJump f x)) α (q : ℝ) N| ≤ C_α)
    {K N : ℕ} (hK : 1 ≤ K) {c : ℝ} (hc_lt1 : c < 1)
    (hqN : convDen α (K - 1) ≤ N)
    (hb_hi : ((N / convDen α (K - 1) : ℕ) : ℝ) ≤ c * (cfPartQuotNat α K : ℝ)) :
    1 ≤ N ∧ N < convDen α K ∧ cfScaleIndex α N = K ∧
      periodicBirkhoffSum (ratDiscModelFun x (breakJump f x)) α 0
          ((N / convDen α (K - 1)) * convDen α (K - 1)) - C_α -
        (eVariationOn (ratDiscModelFun x (breakJump f x)) (Set.Icc (0 : ℝ) 1)).toReal *
          (∑ i ∈ Finset.Icc 1 (K - 1), (cfPartQuotNat α i : ℝ)) ≤
        periodicBirkhoffSum f α 0 N := by
  let q_prev : ℕ := convDen α (K - 1)
  let b : ℕ := N / q_prev
  let N' : ℕ := N % q_prev
  have hq_pos : 1 ≤ q_prev := one_le_convDen hα (K - 1)
  have hN1 : 1 ≤ N := hq_pos.trans hqN
  have hN'_lt : N' < q_prev := Nat.mod_lt N hq_pos
  have hN_split : N = b * q_prev + N' := by
    have h := Nat.div_add_mod N q_prev; rw [mul_comm] at h; exact h.symm
  obtain ⟨ℓ, hK_eq⟩ := Nat.exists_eq_add_of_le' hK
  have haK_pos : 1 ≤ cfPartQuotNat α K := by
    rw [hK_eq]; exact one_le_cfPartQuotNat_succ hα ℓ
  have haK_R : (0 : ℝ) < (cfPartQuotNat α K : ℝ) := Nat.cast_pos.mpr haK_pos
  have hb_lt_aK : b < cfPartQuotNat α K := by
    have hltR : (b : ℝ) < (cfPartQuotNat α K : ℝ) :=
      hb_hi.trans_lt ((mul_lt_mul_of_pos_right hc_lt1 haK_R).trans_eq (one_mul _))
    exact_mod_cast hltR
  have hN_lt_qK : N < convDen α K := by
    have h1 : N < (b + 1) * q_prev := by rw [hN_split, Nat.add_mul, one_mul]; omega
    have h2 : (b + 1) * q_prev ≤ cfPartQuotNat α K * q_prev := Nat.mul_le_mul_right q_prev hb_lt_aK
    have h3 : cfPartQuotNat α K * q_prev ≤ convDen α K := by
      have hrec := convDen_succ_eq α ℓ
      have hℓ_eq : ℓ = K - 1 := by omega
      rw [← hK_eq, hℓ_eq] at hrec
      dsimp only [q_prev]
      omega
    exact h1.trans_le (h2.trans h3)
  have hscale : cfScaleIndex α N = K := cfScaleIndex_eq_of_mem hα hK hqN hN_lt_qK
  let g : ℝ → ℝ := ratDiscModelFun x (breakJump f x)
  have hg_per : Function.Periodic g 1 := ratDiscModelFun_periodic x (breakJump f x)
  have hg_bv : BoundedVariationOn g (Set.Icc (0 : ℝ) 1) :=
    boundedVariationOn_ratDiscModelFun_Icc hf.2.2.1 hf.2.2.2.1 (breakJump f x)
  have hdk := abs_periodicBirkhoffSum_le_mul_sum_cfPartQuotNat hg_per hg_bv hα hN'_lt
    (0 + ((b * q_prev : ℕ) : ℝ) * α)
  have hg_split : periodicBirkhoffSum g α 0 N =
      periodicBirkhoffSum g α 0 (b * q_prev) +
        periodicBirkhoffSum g α (0 + ((b * q_prev : ℕ) : ℝ) * α) N' := by
    conv_lhs => rw [hN_split]
    exact periodicBirkhoffSum_add g α 0 (b * q_prev) N'
  have hC0 : |periodicBirkhoffSum f α 0 N - periodicBirkhoffSum g α 0 N| ≤ C_α := by
    simpa only [Rat.cast_zero] using hC_α 0 N
  have hdiff := (abs_le.mp hC0).1
  have hdk_lo := (abs_le.mp hdk).1
  exact ⟨hN1, hN_lt_qK, hscale, by linarith⟩

/-- Any positive function `ψ` on `(0, ∞)` dominated by a function `φ` with divergent reciprocal
series `∑ 1 / φ(k + 1) = ∞` also has `∑ 1 / ψ(k + 1) = ∞`. -/
lemma not_summable_of_super_klogk_majorant {ψ : ℝ → ℝ} (hψ_pos : ∀ u, 0 < u → 0 < ψ u)
    (hψ_dom : ∃ φ : ℝ → ℝ, Monotone φ ∧ (∀ u, 0 < u → ψ u ≤ φ u) ∧
      ¬ Summable (fun k : ℕ ↦ 1 / φ (k + 1)) ∧
      Tendsto (fun K : ℕ ↦ φ K / ((K : ℝ) * Real.log K)) atTop atTop) :
    ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1)) := by
  obtain ⟨φ, _, hψφ, hφ_div, _⟩ := hψ_dom
  exact fun hs ↦ hφ_div <| Summable.of_nonneg_of_le
    (fun k ↦ (one_div_pos.mpr ((hψ_pos _ (by positivity)).trans_le (hψφ _ (by positivity)))).le)
    (fun k ↦ one_div_le_one_div_of_le (hψ_pos _ (by positivity)) (hψφ _ (by positivity))) hs

private lemma le_upperNaturalDensity_of_ostrowski_window {α : ℝ} (hα : Irrational α)
    {k : ℕ → ℕ} (hk : StrictMono k) {δ c : ℝ} (hδ : 0 < δ) (hδc : δ < c)
    (hA_top : Tendsto (fun j ↦ (cfPartQuotNat α (k j) : ℝ)) atTop atTop) {S : Set ℕ}
    (hS : ∀ᶠ j in atTop, ∀ N : ℕ,
      1 ≤ N →
      N ≤ Nat.floor (c * (cfPartQuotNat α (k j) : ℝ) * (convDen α (k j - 1) : ℝ)) →
      δ * (cfPartQuotNat α (k j) : ℝ) ≤ ((N / convDen α (k j - 1) : ℕ) : ℝ) →
      ((N / convDen α (k j - 1) : ℕ) : ℝ) ≤ c * (cfPartQuotNat α (k j) : ℝ) →
      convDen α (k j - 1) ≤ N → N ∈ S) :
    1 - δ / c ≤ upperNaturalDensity S := by
  have hc_pos : 0 < c := hδ.trans hδc
  let A : ℕ → ℝ := fun j ↦ (cfPartQuotNat α (k j) : ℝ)
  let q_j : ℕ → ℕ := fun j ↦ convDen α (k j - 1)
  let M : ℕ → ℕ := fun j ↦ Nat.floor (c * A j * (q_j j : ℝ))
  let B : ℕ → Finset ℕ := fun j ↦
    (Finset.Icc 1 (M j)).filter fun N : ℕ ↦
      δ * A j ≤ ((N / q_j j : ℕ) : ℝ) ∧ ((N / q_j j : ℕ) : ℝ) ≤ c * A j ∧ q_j j ≤ N
  have hA_ge : ∀ᶠ j in atTop, 1 / c ≤ A j := hA_top.eventually_ge_atTop (1 / c)
  have hM_top : Tendsto M atTop atTop := tendsto_floor_window_atTop hα hk hc_pos hA_ge
  have hB_card : ∀ᶠ j in atTop,
      1 - δ / c - 3 / (c * A j) ≤ ((B j).card : ℝ) / (M j : ℝ) := by
    filter_upwards [hA_ge] with j hjA
    exact (ostrowskiTopDigitTail_card_div_ge hδ hδc hjA (one_le_convDen hα (k j - 1))).2
  have hL_lim : Tendsto (fun j ↦ 1 - δ / c - 3 / (c * A j)) atTop (nhds (1 - δ / c)) := by
    have h0 : Tendsto (fun j ↦ 3 / (c * A j)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop hc_pos hA_top)
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  have hB_sub : ∀ᶠ j in atTop, ∀ N ∈ B j, N ∈ Set.Icc 1 (M j) ∧ N ∈ S := by
    filter_upwards [hS] with j hjS N hN
    obtain ⟨hNM_fin, hb_lo, hb_hi, hqN⟩ := Finset.mem_filter.mp hN
    obtain ⟨hN1_fin, hNM⟩ := Finset.mem_Icc.mp hNM_fin
    exact ⟨⟨hN1_fin, hNM⟩, hjS N hN1_fin hNM hb_lo hb_hi hqN⟩
  exact le_upperNaturalDensity_of_card_filter_subseq hM_top hB_sub hL_lim hB_card

private lemma ae_restrict_Ico_infinite_mod_iteratedLogBenchmark
    {α₁ β₁ γ₁ δ₁ : ℕ} (hβ₁ : 1 ≤ β₁) (hδ₁ : 1 ≤ δ₁) (hα₁ : α₁ < β₁) (hγ₁ : γ₁ < δ₁) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      {K : ℕ | 1 ≤ K ∧ K % β₁ = α₁ ∧ convDen α (K - 1) % δ₁ = γ₁ ∧
        iteratedLogBenchmark (K : ℝ) < (cfPartQuotNat α K : ℝ) ∧
        cfPartQuotNat α K < K ^ 2 ∧
        ((∑ i ∈ Finset.Icc 1 (K - 1), cfPartQuotNat α i : ℕ) : ℝ) ≤
          2 * (K : ℝ) * Real.log (K : ℝ)}.Infinite := by
  let ψ_bench : ℕ → ℝ := fun K ↦ iteratedLogBenchmark (K : ℝ)
  have hb_mono : Monotone ψ_bench := fun i j hij ↦
    monotone_iteratedLogBenchmark (Nat.cast_le.mpr hij)
  have hb_nn : ∀ k, 0 ≤ ψ_bench k := fun k ↦ (iteratedLogBenchmark_pos (k : ℝ)).le
  have hb_div : ¬ Summable (fun k : ℕ ↦ 1 / ψ_bench (k + 1)) := by
    simpa only [ψ_bench, Nat.cast_add, Nat.cast_one] using not_summable_inv_iteratedLogBenchmark
  exact ae_restrict_Ico_infinite_mod_cfPartQuotNat_of_one_le hb_mono hb_nn hb_div
    hβ₁ hδ₁ hα₁ hγ₁

private lemma tendsto_iteratedLogBenchmark_subseq {α : ℝ} {k : ℕ → ℕ} (hk_mono : StrictMono k)
    (hk_gt : ∀ j, iteratedLogBenchmark (k j : ℝ) < (cfPartQuotNat α (k j) : ℝ)) :
    Tendsto (fun j ↦ (cfPartQuotNat α (k j) : ℝ) / ((k j : ℝ) * Real.log (k j : ℝ)))
        atTop atTop ∧
      Tendsto (fun j ↦ (cfPartQuotNat α (k j) : ℝ)) atTop atTop := by
  have hk_top : Tendsto k atTop atTop := hk_mono.tendsto_atTop
  have hb_comp_top :
      Tendsto (fun j ↦ iteratedLogBenchmark (k j : ℝ) / ((k j : ℝ) * Real.log (k j : ℝ)))
        atTop atTop := tendsto_iteratedLogBenchmark_div_klogk.comp hk_top
  have hA_ratio_top :
      Tendsto (fun j ↦ (cfPartQuotNat α (k j) : ℝ) / ((k j : ℝ) * Real.log (k j : ℝ)))
        atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hb_comp_top
    filter_upwards [hk_top.eventually_ge_atTop 4] with j hj4
    have hkl_pos : 0 < (k j : ℝ) * Real.log (k j : ℝ) :=
      lt_of_lt_of_le one_pos (one_le_mul_log_of_four_le hj4)
    exact div_le_div_of_nonneg_right (hk_gt j).le hkl_pos.le
  have hA_top : Tendsto (fun j ↦ (cfPartQuotNat α (k j) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hA_ratio_top
    filter_upwards [hk_top.eventually_ge_atTop 4, hA_ratio_top.eventually_ge_atTop 0]
      with j hj4 hj_nn
    have h1 : (1 : ℝ) ≤ (k j : ℝ) * Real.log (k j : ℝ) := one_le_mul_log_of_four_le hj4
    calc (cfPartQuotNat α (k j) : ℝ) / ((k j : ℝ) * Real.log (k j : ℝ))
        ≤ (cfPartQuotNat α (k j) : ℝ) / ((k j : ℝ) * Real.log (k j : ℝ)) *
            ((k j : ℝ) * Real.log (k j : ℝ)) := le_mul_of_one_le_right hj_nn h1
      _ = (cfPartQuotNat α (k j) : ℝ) := div_mul_cancel₀ _ (by linarith)
  exact ⟨hA_ratio_top, hA_top⟩

end Helpers

/-! ### 2. Theorem 7 (`\label{ThmUpperDensDiscFunctionsRefined}`): Upper-Density-`1` and
Positive-Upper-Density Branches -/

section Theorem7

private lemma ratDiscModelFun_eq_shiftedSawtooth_sum {ν : ℕ} {x : Fin ν → ℚ}
    (hx_mono : StrictMono x) (hx_mem : ∀ i, (0 : ℝ) ≤ (x i : ℝ) ∧ (x i : ℝ) < 1)
    (A : Fin ν → ℝ) :
    ratDiscModelFun x A = fun t ↦ ∑ i : Fin ν, A i * shiftedSawtooth (x i : ℝ) t :=
  funext fun t ↦ ratDiscModelFun_eq_sawtooth_sum hx_mono hx_mem A t

private lemma ae_restrict_Ico_ratDisc_sawtooth_diff_zero {f : ℝ → ℝ} {ν : ℕ}
    {x : Fin ν → ℚ} {h : ℝ → ℝ} (hf : HasRatBreakDecomp f x h) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      ∃ C_α : ℝ, 0 ≤ C_α ∧ ∀ N : ℕ,
        |periodicBirkhoffSum f α 0 N -
          periodicBirkhoffSum
            (fun t ↦ ∑ i : Fin ν, breakJump f x i * shiftedSawtooth (x i : ℝ) t)
            α 0 N| ≤ C_α := by
  rw [← ratDiscModelFun_eq_shiftedSawtooth_sum hf.2.2.1 hf.2.2.2.1 (breakJump f x)]
  filter_upwards [exists_abs_periodicBirkhoffSum_sub_ratDiscModel_le_ae hf]
    with α ⟨C_α, hC_pos, hC⟩
  exact ⟨C_α, hC_pos.le, fun N ↦ by simpa only [Rat.cast_zero] using hC 0 N⟩

private lemma ae_restrict_Ico_ratDisc_posGe_eq_one_zero {f : ℝ → ℝ} {ν : ℕ} {x : Fin ν → ℚ}
    {h : ℝ → ℝ} (hf : HasRatBreakDecomp f x h)
    (hne : totalBreakJump f x ≠ 0 ∨ tailJumpMoment f x ≠ 0)
    {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ) (hψ_pos : ∀ u, 0 < u → 0 < ψ u)
    (hψ_div : ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1))) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      upperNaturalDensity
        (birkhoffPosGeSet f α 0 (fun N ↦ ψ (Real.log (N : ℝ)))) = 1 := by
  obtain ⟨c, c', C₀, hc_pos, hc_lt1, hc'_pos, hC₀_nn,
      α₁, β₁, γ₁, δ₁, _, _, _, _, hβ₁, hα₁, hδ₁, hγ₁, _, _, _, _, hpos_blk, _⟩ :=
    ratDiscModelFun_case_ud1 hf hne
  rw [ratDiscModelFun_eq_shiftedSawtooth_sum hf.2.2.1 hf.2.2.2.1 (breakJump f x)] at hpos_blk
  exact ae_restrict_Ico_posGe_eq_one_of_sawtooth_block 0 x (breakJump f x)
    (ae_restrict_Ico_ratDisc_sawtooth_diff_zero hf) hc_pos hc_lt1 hc'_pos hC₀_nn
    (by omega) (by omega) hα₁ hγ₁ hpos_blk hψ_mono hψ_pos hψ_div

/-- When `totalBreakJump f x ≠ 0 ∨ tailJumpMoment f x ≠ 0` and `ψ` is monotone and positive with
`∑ 1 / ψ(k + 1) = ∞`, both `birkhoffPosGeSet` and `birkhoffNegLeSet` at `q = 0` have upper
natural density `1` for almost every `α ∈ [0, 1)`. -/
theorem ae_restrict_Ico_ratDisc_upperNaturalDensity_eq_one_zero {f : ℝ → ℝ} {ν : ℕ}
    {x : Fin ν → ℚ} {h : ℝ → ℝ} (hf : HasRatBreakDecomp f x h)
    (hne : totalBreakJump f x ≠ 0 ∨ tailJumpMoment f x ≠ 0)
    {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ) (hψ_pos : ∀ u, 0 < u → 0 < ψ u)
    (hψ_div : ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1))) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      upperNaturalDensity
        (birkhoffPosGeSet f α 0 (fun N ↦ ψ (Real.log (N : ℝ)))) = 1 ∧
      upperNaturalDensity
        (birkhoffNegLeSet f α 0 (fun N ↦ ψ (Real.log (N : ℝ)))) = 1 := by
  have hne_neg : totalBreakJump (fun t ↦ -f t) x ≠ 0 ∨ tailJumpMoment (fun t ↦ -f t) x ≠ 0 := by
    rw [totalBreakJump_neg_of_decomp hf, tailJumpMoment_neg_of_decomp hf]
    exact hne.imp neg_ne_zero.mpr neg_ne_zero.mpr
  filter_upwards [ae_restrict_Ico_ratDisc_posGe_eq_one_zero hf hne hψ_mono hψ_pos hψ_div,
    ae_restrict_Ico_ratDisc_posGe_eq_one_zero (hasRatBreakDecomp_neg hf) hne_neg
      hψ_mono hψ_pos hψ_div] with α hpos hneg
  rw [birkhoffNegLeSet_eq_pos_neg]
  exact ⟨hpos, hneg⟩

/-- When `totalBreakJump f x ≠ 0` or the shifted tail-jump moment
`tailJumpMoment (fun t ↦ f (t + q)) (shiftedRatBreaks x q) ≠ 0`, and `ψ` is monotone and positive
with `∑ 1 / ψ(k + 1) = ∞`, both `birkhoffPosGeSet` and `birkhoffNegLeSet` at rational phase `q`
have upper natural density `1` for almost every `α ∈ [0, 1)`. -/
theorem ae_restrict_Ico_ratDisc_upperNaturalDensity_eq_one_of_shifted {f : ℝ → ℝ} {ν : ℕ}
    {x : Fin ν → ℚ} {h : ℝ → ℝ} (hf : HasRatBreakDecomp f x h) (q : ℚ)
    (hne : totalBreakJump f x ≠ 0 ∨
      tailJumpMoment (fun t ↦ f (t + (q : ℝ))) (shiftedRatBreaks x q) ≠ 0)
    {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ) (hψ_pos : ∀ u, 0 < u → 0 < ψ u)
    (hψ_div : ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1))) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      upperNaturalDensity
        (birkhoffPosGeSet f α (q : ℝ) (fun N ↦ ψ (Real.log (N : ℝ)))) = 1 ∧
      upperNaturalDensity
        (birkhoffNegLeSet f α (q : ℝ) (fun N ↦ ψ (Real.log (N : ℝ)))) = 1 := by
  have hne_q : totalBreakJump (fun t ↦ f (t + (q : ℝ))) (shiftedRatBreaks x q) ≠ 0 ∨
      tailJumpMoment (fun t ↦ f (t + (q : ℝ))) (shiftedRatBreaks x q) ≠ 0 := by
    rwa [totalBreakJump_translate_rat hf.1 x q]
  filter_upwards [ae_restrict_Ico_ratDisc_upperNaturalDensity_eq_one_zero
    (hf.translate_rat q) hne_q hψ_mono hψ_pos hψ_div] with α hα
  rwa [birkhoffPosGeSet_translate_rat hf.1, birkhoffNegLeSet_translate_rat hf.1]

/-- When `totalBreakJump f x ≠ 0`, both `birkhoffPosGeSet` and `birkhoffNegLeSet` have upper
natural density `1` at every rational phase `q : ℚ` for almost every `α ∈ [0, 1)`. -/
theorem ae_restrict_Ico_ratDisc_upperNaturalDensity_eq_one_of_totalBreakJump_ne_zero
    {f : ℝ → ℝ} {ν : ℕ} {x : Fin ν → ℚ} {h : ℝ → ℝ} (hf : HasRatBreakDecomp f x h)
    (htot : totalBreakJump f x ≠ 0) (q : ℚ)
    {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ) (hψ_pos : ∀ u, 0 < u → 0 < ψ u)
    (hψ_div : ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1))) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      upperNaturalDensity
        (birkhoffPosGeSet f α (q : ℝ) (fun N ↦ ψ (Real.log (N : ℝ)))) = 1 ∧
      upperNaturalDensity
        (birkhoffNegLeSet f α (q : ℝ) (fun N ↦ ψ (Real.log (N : ℝ)))) = 1 :=
  ae_restrict_Ico_ratDisc_upperNaturalDensity_eq_one_of_shifted hf q (Or.inl htot)
    hψ_mono hψ_pos hψ_div

/-- Every piecewise smooth observable with `ν ≤ 2` rational breakpoints on `[0, 1)` automatically
satisfies the shifted jump-moment condition at every `q : ℚ`, so both exceedance sets have upper
natural density `1` for almost every `α ∈ [0, 1)`. -/
theorem ae_restrict_Ico_ratDisc_upperNaturalDensity_eq_one_of_le_two
    {f : ℝ → ℝ} {ν : ℕ} {x : Fin ν → ℚ} {h : ℝ → ℝ} (hf : HasRatBreakDecomp f x h)
    (hν2 : ν ≤ 2) (q : ℚ)
    {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ) (hψ_pos : ∀ u, 0 < u → 0 < ψ u)
    (hψ_div : ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1))) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      upperNaturalDensity
        (birkhoffPosGeSet f α (q : ℝ) (fun N ↦ ψ (Real.log (N : ℝ)))) = 1 ∧
      upperNaturalDensity
        (birkhoffNegLeSet f α (q : ℝ) (fun N ↦ ψ (Real.log (N : ℝ)))) = 1 := by
  have hne_q := (hf.translate_rat q).totalBreakJump_ne_zero_or_tailJumpMoment_ne_zero_of_le_two hν2
  rw [totalBreakJump_translate_rat hf.1 x q] at hne_q
  exact ae_restrict_Ico_ratDisc_upperNaturalDensity_eq_one_of_shifted hf q hne_q
    hψ_mono hψ_pos hψ_div

/-- Upper-density-`1` specialization under non-vanishing shifted jump invariants when
`ψ(K) / (K log K) → ∞`. -/
theorem ae_restrict_Ico_ratDisc_upperNaturalDensity_eq_one_of_shifted_tendsto
    {f : ℝ → ℝ} {ν : ℕ} {x : Fin ν → ℚ} {h : ℝ → ℝ} (hf : HasRatBreakDecomp f x h) (q : ℚ)
    (hne : totalBreakJump f x ≠ 0 ∨
      tailJumpMoment (fun t ↦ f (t + (q : ℝ))) (shiftedRatBreaks x q) ≠ 0)
    {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ) (hψ_pos : ∀ u, 0 < u → 0 < ψ u)
    (hψ_div : ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1)))
    (_hψ_tend : Tendsto (fun K : ℕ ↦ ψ K / ((K : ℝ) * Real.log K)) atTop atTop) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      upperNaturalDensity
        (birkhoffPosGeSet f α (q : ℝ) (fun N ↦ ψ (Real.log (N : ℝ)))) = 1 ∧
      upperNaturalDensity
        (birkhoffNegLeSet f α (q : ℝ) (fun N ↦ ψ (Real.log (N : ℝ)))) = 1 :=
  ae_restrict_Ico_ratDisc_upperNaturalDensity_eq_one_of_shifted hf q hne hψ_mono hψ_pos hψ_div

/-- Upper-density-`1` corollary under non-vanishing shifted jump invariants when `ψ` is monotone,
positive, and eventually bounded above by a constant multiple of `iteratedLogBenchmark`. -/
theorem ae_restrict_Ico_ratDisc_upperNaturalDensity_eq_one_of_shifted_eventually_le
    {f : ℝ → ℝ} {ν : ℕ} {x : Fin ν → ℚ} {h : ℝ → ℝ} (hf : HasRatBreakDecomp f x h) (q : ℚ)
    (hne : totalBreakJump f x ≠ 0 ∨
      tailJumpMoment (fun t ↦ f (t + (q : ℝ))) (shiftedRatBreaks x q) ≠ 0)
    {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ) (hψ_pos : ∀ u, 0 < u → 0 < ψ u)
    (hψ_le : ∃ C > 0, ∀ᶠ u : ℝ in atTop, ψ u ≤ C * iteratedLogBenchmark u) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      upperNaturalDensity
        (birkhoffPosGeSet f α (q : ℝ) (fun N ↦ ψ (Real.log (N : ℝ)))) = 1 ∧
      upperNaturalDensity
        (birkhoffNegLeSet f α (q : ℝ) (fun N ↦ ψ (Real.log (N : ℝ)))) = 1 := by
  obtain ⟨φ, h1, h2, _, h4, h5⟩ := exists_super_klogk_majorant_of_eventually_le hψ_mono hψ_le
  exact ae_restrict_Ico_ratDisc_upperNaturalDensity_eq_one_of_shifted hf q hne
    hψ_mono hψ_pos (not_summable_of_super_klogk_majorant hψ_pos ⟨φ, h1, h2, h4, h5⟩)

/-- Upper-density-`1` specialization for `ν ≤ 2` breakpoints when `ψ(K) / (K log K) → ∞`. -/
theorem ae_restrict_Ico_ratDisc_upperNaturalDensity_eq_one_of_le_two_tendsto
    {f : ℝ → ℝ} {ν : ℕ} {x : Fin ν → ℚ} {h : ℝ → ℝ} (hf : HasRatBreakDecomp f x h)
    (hν2 : ν ≤ 2) (q : ℚ)
    {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ) (hψ_pos : ∀ u, 0 < u → 0 < ψ u)
    (hψ_div : ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1)))
    (_hψ_tend : Tendsto (fun K : ℕ ↦ ψ K / ((K : ℝ) * Real.log K)) atTop atTop) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      upperNaturalDensity
        (birkhoffPosGeSet f α (q : ℝ) (fun N ↦ ψ (Real.log (N : ℝ)))) = 1 ∧
      upperNaturalDensity
        (birkhoffNegLeSet f α (q : ℝ) (fun N ↦ ψ (Real.log (N : ℝ)))) = 1 :=
  ae_restrict_Ico_ratDisc_upperNaturalDensity_eq_one_of_le_two hf hν2 q hψ_mono hψ_pos hψ_div

/-- Upper-density-`1` corollary for `ν ≤ 2` breakpoints when
`ψ(u) = O(iteratedLogBenchmark u)`. -/
theorem ae_restrict_Ico_ratDisc_upperNaturalDensity_eq_one_of_le_two_eventually_le
    {f : ℝ → ℝ} {ν : ℕ} {x : Fin ν → ℚ} {h : ℝ → ℝ} (hf : HasRatBreakDecomp f x h)
    (hν2 : ν ≤ 2) (q : ℚ)
    {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ) (hψ_pos : ∀ u, 0 < u → 0 < ψ u)
    (hψ_le : ∃ C > 0, ∀ᶠ u : ℝ in atTop, ψ u ≤ C * iteratedLogBenchmark u) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      upperNaturalDensity
        (birkhoffPosGeSet f α (q : ℝ) (fun N ↦ ψ (Real.log (N : ℝ)))) = 1 ∧
      upperNaturalDensity
        (birkhoffNegLeSet f α (q : ℝ) (fun N ↦ ψ (Real.log (N : ℝ)))) = 1 := by
  obtain ⟨φ, h1, h2, _, h4, h5⟩ := exists_super_klogk_majorant_of_eventually_le hψ_mono hψ_le
  exact ae_restrict_Ico_ratDisc_upperNaturalDensity_eq_one_of_le_two hf hν2 q
    hψ_mono hψ_pos (not_summable_of_super_klogk_majorant hψ_pos ⟨φ, h1, h2, h4, h5⟩)

private lemma ae_restrict_Ico_ratDisc_posGe_pos_zero {f : ℝ → ℝ} {ν : ℕ} {x : Fin ν → ℚ}
    {h : ℝ → ℝ} (hf : HasRatBreakDecomp f x h)
    (htot : totalBreakJump f x = 0) (hmom : tailJumpMoment f x = 0)
    {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ) (hψ_pos : ∀ u, 0 < u → 0 < ψ u)
    (hψ_div : ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1))) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      0 < upperNaturalDensity
        (birkhoffPosGeSet f α 0 (fun N ↦ ψ (Real.log (N : ℝ)))) := by
  obtain ⟨c, c', d, hc'_pos, hc'_lt_c, hc_lt1, hd_pos, A_min,
      α₁, β₁, γ₁, δ₁, _, _, _, _, hβ₁, hα₁, hδ₁, hγ₁, _, _, _, _, hpos_blk, _⟩ :=
    ratDiscModelFun_case_posud hf htot hmom
  rw [ratDiscModelFun_eq_shiftedSawtooth_sum hf.2.2.1 hf.2.2.2.1 (breakJump f x)] at hpos_blk
  exact ae_restrict_Ico_posGe_pos_of_sawtooth_block 0 x (breakJump f x)
    (ae_restrict_Ico_ratDisc_sawtooth_diff_zero hf) hc'_pos hc'_lt_c hc_lt1 hd_pos A_min
    (by omega) (by omega) hα₁ hγ₁ hpos_blk hψ_mono hψ_pos hψ_div

/-- When `totalBreakJump f x = 0` and `tailJumpMoment f x = 0`, and `ψ` is monotone and positive
with `∑ 1 / ψ(k + 1) = ∞`, both `birkhoffPosGeSet` and `birkhoffNegLeSet` at `q = 0` have strictly
positive upper natural density for almost every `α ∈ [0, 1)`. -/
theorem ae_restrict_Ico_ratDisc_upperNaturalDensity_pos_zero {f : ℝ → ℝ} {ν : ℕ} {x : Fin ν → ℚ}
    {h : ℝ → ℝ} (hf : HasRatBreakDecomp f x h)
    (htot : totalBreakJump f x = 0) (hmom : tailJumpMoment f x = 0)
    {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ) (hψ_pos : ∀ u, 0 < u → 0 < ψ u)
    (hψ_div : ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1))) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      0 < upperNaturalDensity
        (birkhoffPosGeSet f α 0 (fun N ↦ ψ (Real.log (N : ℝ)))) ∧
      0 < upperNaturalDensity
        (birkhoffNegLeSet f α 0 (fun N ↦ ψ (Real.log (N : ℝ)))) := by
  have htot_neg : totalBreakJump (fun t ↦ -f t) x = 0 := by
    rw [totalBreakJump_neg_of_decomp hf, htot, neg_zero]
  have hmom_neg : tailJumpMoment (fun t ↦ -f t) x = 0 := by
    rw [tailJumpMoment_neg_of_decomp hf, hmom, neg_zero]
  filter_upwards [ae_restrict_Ico_ratDisc_posGe_pos_zero hf htot hmom hψ_mono hψ_pos hψ_div,
    ae_restrict_Ico_ratDisc_posGe_pos_zero (hasRatBreakDecomp_neg hf) htot_neg hmom_neg
      hψ_mono hψ_pos hψ_div] with α hpos hneg
  rw [birkhoffNegLeSet_eq_pos_neg]
  exact ⟨hpos, hneg⟩

/-- When `totalBreakJump f x = 0` and the shifted tail-jump moment vanishes at rational phase `q`,
and `ψ` is monotone and positive with `∑ 1 / ψ(k + 1) = ∞`, both exceedance sets have strictly
positive upper natural density for almost every `α ∈ [0, 1)`. -/
theorem ae_restrict_Ico_ratDisc_upperNaturalDensity_pos_of_shifted_zero {f : ℝ → ℝ} {ν : ℕ}
    {x : Fin ν → ℚ} {h : ℝ → ℝ} (hf : HasRatBreakDecomp f x h) (q : ℚ)
    (htot : totalBreakJump f x = 0)
    (hmom : tailJumpMoment (fun t ↦ f (t + (q : ℝ))) (shiftedRatBreaks x q) = 0)
    {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ) (hψ_pos : ∀ u, 0 < u → 0 < ψ u)
    (hψ_div : ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1))) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      0 < upperNaturalDensity
        (birkhoffPosGeSet f α (q : ℝ) (fun N ↦ ψ (Real.log (N : ℝ)))) ∧
      0 < upperNaturalDensity
        (birkhoffNegLeSet f α (q : ℝ) (fun N ↦ ψ (Real.log (N : ℝ)))) := by
  have htot_q : totalBreakJump (fun t ↦ f (t + (q : ℝ))) (shiftedRatBreaks x q) = 0 := by
    rwa [totalBreakJump_translate_rat hf.1 x q]
  filter_upwards [ae_restrict_Ico_ratDisc_upperNaturalDensity_pos_zero (hf.translate_rat q)
    htot_q hmom hψ_mono hψ_pos hψ_div] with α hα
  rwa [birkhoffPosGeSet_translate_rat hf.1, birkhoffNegLeSet_translate_rat hf.1]

/-- For every `HasRatBreakDecomp f x h` and every `q : ℚ` (regardless of whether the total jump or
shifted tail-jump moment vanishes), when `ψ` is monotone and positive with `∑ 1 / ψ(k + 1) = ∞`,
both `birkhoffPosGeSet` and `birkhoffNegLeSet` have strictly positive upper natural density for
almost every `α ∈ [0, 1)`. -/
theorem ae_restrict_Ico_ratDisc_upperNaturalDensity_pos {f : ℝ → ℝ} {ν : ℕ}
    {x : Fin ν → ℚ} {h : ℝ → ℝ} (hf : HasRatBreakDecomp f x h) (q : ℚ)
    {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ) (hψ_pos : ∀ u, 0 < u → 0 < ψ u)
    (hψ_div : ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1))) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      0 < upperNaturalDensity
        (birkhoffPosGeSet f α (q : ℝ) (fun N ↦ ψ (Real.log (N : ℝ)))) ∧
      0 < upperNaturalDensity
        (birkhoffNegLeSet f α (q : ℝ) (fun N ↦ ψ (Real.log (N : ℝ)))) := by
  by_cases hne : totalBreakJump f x ≠ 0 ∨
      tailJumpMoment (fun t ↦ f (t + (q : ℝ))) (shiftedRatBreaks x q) ≠ 0
  · filter_upwards [ae_restrict_Ico_ratDisc_upperNaturalDensity_eq_one_of_shifted
      hf q hne hψ_mono hψ_pos hψ_div] with α ⟨h1, h2⟩
    exact ⟨h1 ▸ one_pos, h2 ▸ one_pos⟩
  · push Not at hne
    exact ae_restrict_Ico_ratDisc_upperNaturalDensity_pos_of_shifted_zero
      hf q hne.1 hne.2 hψ_mono hψ_pos hψ_div

/-- Unconditional positive-upper-density specialization when `ψ(K) / (K log K) → ∞`. -/
theorem ae_restrict_Ico_ratDisc_upperNaturalDensity_pos_of_tendsto {f : ℝ → ℝ} {ν : ℕ}
    {x : Fin ν → ℚ} {h : ℝ → ℝ} (hf : HasRatBreakDecomp f x h) (q : ℚ)
    {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ) (hψ_pos : ∀ u, 0 < u → 0 < ψ u)
    (hψ_div : ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1)))
    (_hψ_tend : Tendsto (fun K : ℕ ↦ ψ K / ((K : ℝ) * Real.log K)) atTop atTop) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      0 < upperNaturalDensity
        (birkhoffPosGeSet f α (q : ℝ) (fun N ↦ ψ (Real.log (N : ℝ)))) ∧
      0 < upperNaturalDensity
        (birkhoffNegLeSet f α (q : ℝ) (fun N ↦ ψ (Real.log (N : ℝ)))) :=
  ae_restrict_Ico_ratDisc_upperNaturalDensity_pos hf q hψ_mono hψ_pos hψ_div

/-- Unconditional positive-upper-density corollary when `ψ` is monotone, positive, and eventually
bounded above by a constant multiple of `iteratedLogBenchmark`. -/
theorem ae_restrict_Ico_ratDisc_upperNaturalDensity_pos_of_eventually_le {f : ℝ → ℝ} {ν : ℕ}
    {x : Fin ν → ℚ} {h : ℝ → ℝ} (hf : HasRatBreakDecomp f x h) (q : ℚ)
    {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ) (hψ_pos : ∀ u, 0 < u → 0 < ψ u)
    (hψ_le : ∃ C > 0, ∀ᶠ u : ℝ in atTop, ψ u ≤ C * iteratedLogBenchmark u) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      0 < upperNaturalDensity
        (birkhoffPosGeSet f α (q : ℝ) (fun N ↦ ψ (Real.log (N : ℝ)))) ∧
      0 < upperNaturalDensity
        (birkhoffNegLeSet f α (q : ℝ) (fun N ↦ ψ (Real.log (N : ℝ)))) := by
  obtain ⟨φ, h1, h2, _, h4, h5⟩ := exists_super_klogk_majorant_of_eventually_le hψ_mono hψ_le
  exact ae_restrict_Ico_ratDisc_upperNaturalDensity_pos hf q hψ_mono hψ_pos
    (not_summable_of_super_klogk_majorant hψ_pos ⟨φ, h1, h2, h4, h5⟩)

end Theorem7

/-! ### 3. Theorem 8 (`\label{ThmKoksRefined}`): Refined Denjoy–Koksma Sharpness (Zero `ψ`
Binders) -/

section Theorem8

private lemma exists_const_fn_ratDisc_koksma_posGe_zero {f : ℝ → ℝ} {ν : ℕ} {x : Fin ν → ℚ}
    {h : ℝ → ℝ} (hf : HasRatBreakDecomp f x h)
    (hne : totalBreakJump f x ≠ 0 ∨ tailJumpMoment f x ≠ 0) :
    ∃ C_fn : ℝ → ℝ, (∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 < C_fn r) ∧
      ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)), ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        r ≤ upperNaturalDensity (birkhoffPosGeSet f α 0
          (fun N ↦ C_fn r * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) := by
  obtain ⟨c, c', C₀, hc_pos, hc_lt1, hc'_pos, hC₀_nn,
      α₁, β₁, γ₁, δ₁, _, _, _, _, hβ₁, hα₁, hδ₁, hγ₁, _, _, _, _, hpos_blk, _⟩ :=
    ratDiscModelFun_case_ud1 hf hne
  let C_fn : ℝ → ℝ := fun r ↦ c' * (c * (1 - r)) / 4
  have hC_pos : ∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 < C_fn r := fun r hr ↦ by
    have : 0 < 1 - r := sub_pos.mpr hr.2
    dsimp only [C_fn]; positivity
  refine ⟨C_fn, hC_pos, ?_⟩
  filter_upwards [ae_restrict_Ico_irrational,
    exists_abs_periodicBirkhoffSum_sub_ratDiscModel_le_ae hf,
    ae_restrict_Ico_infinite_mod_iteratedLogBenchmark (by omega) (by omega) hα₁ hγ₁]
    with α hα ⟨C_α, _hC_α_pos, hC_α⟩ hinf r hr
  let δ : ℝ := c * (1 - r)
  have hδ_pos : 0 < δ := mul_pos hc_pos (sub_pos.mpr hr.2)
  have hδ_lt_c : δ < c := by
    dsimp only [δ]; exact (mul_lt_iff_lt_one_right hc_pos).mpr (by linarith [hr.1])
  have hC_eq : C_fn r = c' * δ / 4 := rfl
  have hCr_pos : 0 < C_fn r := hC_pos r hr
  let V_g : ℝ := (eVariationOn (ratDiscModelFun x (breakJump f x)) (Set.Icc (0 : ℝ) 1)).toReal
  have hVg_nn : 0 ≤ V_g := ENNReal.toReal_nonneg
  obtain ⟨k, hk_mono, hk_mem⟩ := exists_strictMono_mem_of_infinite hinf
  obtain ⟨hA_ratio_top, hA_top⟩ :=
    tendsto_iteratedLogBenchmark_subseq hk_mono fun j ↦ (hk_mem j).2.2.2.1
  have hr_eq : r = 1 - δ / c := by dsimp only [δ]; field_simp [hc_pos.ne']; ring
  refine hr_eq.le.trans
    (le_upperNaturalDensity_of_ostrowski_window hα hk_mono hδ_pos hδ_lt_c hA_top ?_)
  filter_upwards [hk_mono.tendsto_atTop.eventually_ge_atTop 4,
    hA_top.eventually_ge_atTop ((C₀ + C_α) / C_fn r),
    hA_ratio_top.eventually_ge_atTop (max 2 (2 * V_g / C_fn r))]
    with j hj4 hj_const hj_var N _hN1 _hNM hb_lo hb_hi hqN
  obtain ⟨hk1, hk_mod, hq_mod, _, _, hsum_prev⟩ := hk_mem j
  rw [Nat.cast_sum] at hsum_prev
  obtain ⟨hN1, _, hscale, hstep_lo⟩ :=
    birkhoff_ostrowski_step_lower hf hα hC_α hk1 hc_lt1 hqN hb_hi
  have hblk := hpos_blk hα hk1 hk_mod hq_mod hb_hi
  have hkl_pos : 0 < (k j : ℝ) * Real.log (k j : ℝ) :=
    lt_of_lt_of_le one_pos (one_le_mul_log_of_four_le hj4)
  have h2kl_le_A : 2 * (k j : ℝ) * Real.log (k j : ℝ) ≤ (cfPartQuotNat α (k j) : ℝ) := by
    have h2 : (2 : ℝ) ≤ (cfPartQuotNat α (k j) : ℝ) / ((k j : ℝ) * Real.log (k j : ℝ)) :=
      (le_max_left _ _).trans hj_var
    have := (le_div_iff₀ hkl_pos).mp h2
    linarith
  have hpref_le : (cfPartQuotPrefixSum α (k j) : ℝ) ≤ 2 * (cfPartQuotNat α (k j) : ℝ) := by
    rw [cfPartQuotPrefixSum_cast_split α hk1]
    linarith [hsum_prev, h2kl_le_A]
  have hconst_le : C₀ + C_α ≤ C_fn r * (cfPartQuotNat α (k j) : ℝ) := by
    rw [mul_comm]; exact (div_le_iff₀ hCr_pos).mp hj_const
  have hvar_le : V_g * (∑ i ∈ Finset.Icc 1 (k j - 1), (cfPartQuotNat α i : ℝ)) ≤
      C_fn r * (cfPartQuotNat α (k j) : ℝ) := by
    have h2Vg : 2 * V_g / C_fn r ≤
        (cfPartQuotNat α (k j) : ℝ) / ((k j : ℝ) * Real.log (k j : ℝ)) :=
      (le_max_right _ _).trans hj_var
    have h1 := (le_div_iff₀ hkl_pos).mp h2Vg
    have h2 := mul_le_mul_of_nonneg_left h1 hCr_pos.le
    have h3 : C_fn r * (2 * V_g / C_fn r * ((k j : ℝ) * Real.log (k j : ℝ))) =
        2 * V_g * ((k j : ℝ) * Real.log (k j : ℝ)) := by field_simp [hCr_pos.ne']
    calc V_g * (∑ i ∈ Finset.Icc 1 (k j - 1), (cfPartQuotNat α i : ℝ))
        ≤ V_g * (2 * (k j : ℝ) * Real.log (k j : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_prev hVg_nn
      _ = 2 * V_g * ((k j : ℝ) * Real.log (k j : ℝ)) := by ring
      _ ≤ C_fn r * (cfPartQuotNat α (k j) : ℝ) := by linarith
  have hb_c' : 4 * C_fn r * (cfPartQuotNat α (k j) : ℝ) ≤
      ((N / convDen α (k j - 1) : ℕ) : ℝ) * c' := by
    have h4 : 4 * C_fn r = δ * c' := by rw [hC_eq]; ring
    calc 4 * C_fn r * (cfPartQuotNat α (k j) : ℝ)
        = (δ * (cfPartQuotNat α (k j) : ℝ)) * c' := by rw [h4]; ring
      _ ≤ ((N / convDen α (k j - 1) : ℕ) : ℝ) * c' :=
          mul_le_mul_of_nonneg_right hb_lo hc'_pos.le
  have htarget : C_fn r * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ) ≤
      periodicBirkhoffSum f α 0 N := by
    rw [hscale]
    have h1 : C_fn r * (cfPartQuotPrefixSum α (k j) : ℝ) ≤
        2 * C_fn r * (cfPartQuotNat α (k j) : ℝ) := by
      calc C_fn r * (cfPartQuotPrefixSum α (k j) : ℝ)
          ≤ C_fn r * (2 * (cfPartQuotNat α (k j) : ℝ)) :=
            mul_le_mul_of_nonneg_left hpref_le hCr_pos.le
        _ = 2 * C_fn r * (cfPartQuotNat α (k j) : ℝ) := by ring
    linarith [hC₀_nn]
  exact ⟨hN1, htarget⟩

private lemma exists_const_fn_ratDisc_koksma_of_shifted {f : ℝ → ℝ} {ν : ℕ} {x : Fin ν → ℚ}
    {h : ℝ → ℝ} (hf : HasRatBreakDecomp f x h) (q : ℚ)
    (hne : totalBreakJump f x ≠ 0 ∨
      tailJumpMoment (fun t ↦ f (t + (q : ℝ))) (shiftedRatBreaks x q) ≠ 0) :
    ∃ C_fn : ℝ → ℝ, (∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 < C_fn r) ∧
      ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)), ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        r ≤ upperNaturalDensity (birkhoffPosGeSet f α (q : ℝ)
          (fun N ↦ C_fn r * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) ∧
        r ≤ upperNaturalDensity (birkhoffNegLeSet f α (q : ℝ)
          (fun N ↦ C_fn r * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) := by
  let f_q : ℝ → ℝ := fun t ↦ f (t + (q : ℝ))
  let x_q : Fin ν → ℚ := shiftedRatBreaks x q
  have hf_q := hf.translate_rat q
  have hne_q : totalBreakJump f_q x_q ≠ 0 ∨ tailJumpMoment f_q x_q ≠ 0 := by
    rwa [totalBreakJump_translate_rat hf.1 x q]
  have hne_neg : totalBreakJump (fun t ↦ -f_q t) x_q ≠ 0 ∨
      tailJumpMoment (fun t ↦ -f_q t) x_q ≠ 0 := by
    rw [totalBreakJump_neg_of_decomp hf_q, tailJumpMoment_neg_of_decomp hf_q]
    exact hne_q.imp neg_ne_zero.mpr neg_ne_zero.mpr
  obtain ⟨C₁, hC₁_pos, hae₁⟩ := exists_const_fn_ratDisc_koksma_posGe_zero hf_q hne_q
  obtain ⟨C₂, hC₂_pos, hae₂⟩ :=
    exists_const_fn_ratDisc_koksma_posGe_zero (hasRatBreakDecomp_neg hf_q) hne_neg
  refine ⟨fun r ↦ min (C₁ r) (C₂ r), fun r hr ↦ lt_min (hC₁_pos r hr) (hC₂_pos r hr), ?_⟩
  filter_upwards [hae₁, hae₂] with α hα₁ hα₂ r hr
  rw [birkhoffPosGeSet_translate_rat hf.1, birkhoffNegLeSet_translate_rat hf.1,
    birkhoffNegLeSet_eq_pos_neg]
  refine ⟨(hα₁ r hr).trans (upperNaturalDensity_birkhoffPosGeSet_mono ?_),
    (hα₂ r hr).trans (upperNaturalDensity_birkhoffPosGeSet_mono ?_)⟩
  · exact Filter.Eventually.of_forall fun N ↦
      mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
  · exact Filter.Eventually.of_forall fun N ↦
      mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)

/-- Under `totalBreakJump f x ≠ 0` or non-vanishing shifted tail-jump moment at `q : ℚ`, for every
`r ∈ (0, 1)` there exists `C > 0` (independent of `α`) such that for almost every `α ∈ [0, 1)`
both Denjoy–Koksma exceedance sets have upper natural density at least `r`. -/
theorem forall_Ioo_exists_const_ae_restrict_Ico_ratDisc_koksma_ge_of_shifted
    {f : ℝ → ℝ} {ν : ℕ} {x : Fin ν → ℚ} {h : ℝ → ℝ} (hf : HasRatBreakDecomp f x h) (q : ℚ)
    (hne : totalBreakJump f x ≠ 0 ∨
      tailJumpMoment (fun t ↦ f (t + (q : ℝ))) (shiftedRatBreaks x q) ≠ 0) :
    ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ),
      ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
        r ≤ upperNaturalDensity (birkhoffPosGeSet f α (q : ℝ)
          (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) ∧
        r ≤ upperNaturalDensity (birkhoffNegLeSet f α (q : ℝ)
          (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) := by
  obtain ⟨C_fn, hC_pos, hae⟩ := exists_const_fn_ratDisc_koksma_of_shifted hf q hne
  intro r hr
  refine ⟨C_fn r, hC_pos r hr, ?_⟩
  filter_upwards [hae] with α hα
  exact hα r hr

/-- Under `totalBreakJump f x ≠ 0` or non-vanishing shifted tail-jump moment at `q : ℚ`, for
almost every `α ∈ [0, 1)`, simultaneously for every `r ∈ (0, 1)` there exists `C > 0` such that
both Denjoy–Koksma exceedance sets have upper natural density at least `r`. -/
theorem ae_restrict_Ico_forall_Ioo_exists_const_ratDisc_koksma_ge_of_shifted
    {f : ℝ → ℝ} {ν : ℕ} {x : Fin ν → ℚ} {h : ℝ → ℝ} (hf : HasRatBreakDecomp f x h) (q : ℚ)
    (hne : totalBreakJump f x ≠ 0 ∨
      tailJumpMoment (fun t ↦ f (t + (q : ℝ))) (shiftedRatBreaks x q) ≠ 0) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ),
        r ≤ upperNaturalDensity (birkhoffPosGeSet f α (q : ℝ)
          (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) ∧
        r ≤ upperNaturalDensity (birkhoffNegLeSet f α (q : ℝ)
          (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) := by
  obtain ⟨C_fn, hC_pos, hae⟩ := exists_const_fn_ratDisc_koksma_of_shifted hf q hne
  filter_upwards [hae] with α hα r hr
  exact ⟨C_fn r, hC_pos r hr, hα r hr⟩

/-- Uniform-`C(r)` Denjoy–Koksma lower-density bound at phase `q = 0` under
`totalBreakJump f x ≠ 0 ∨ tailJumpMoment f x ≠ 0`. -/
theorem forall_Ioo_exists_const_ae_restrict_Ico_ratDisc_koksma_ge_zero
    {f : ℝ → ℝ} {ν : ℕ} {x : Fin ν → ℚ} {h : ℝ → ℝ} (hf : HasRatBreakDecomp f x h)
    (hne : totalBreakJump f x ≠ 0 ∨ tailJumpMoment f x ≠ 0) :
    ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ),
      ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
        r ≤ upperNaturalDensity (birkhoffPosGeSet f α 0
          (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) ∧
        r ≤ upperNaturalDensity (birkhoffNegLeSet f α 0
          (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) := by
  have hne0 : totalBreakJump f x ≠ 0 ∨
      tailJumpMoment (fun t ↦ f (t + ((0 : ℚ) : ℝ))) (shiftedRatBreaks x 0) ≠ 0 := by
    have h0 := tailJumpMoment_translate_rat hf.1 hf.2.2.2.1 (y := 0)
      (by norm_num) (by norm_num)
    have hsum0 : (∑ i : Fin ν, if (x i : ℝ) < ((0 : ℚ) : ℝ) then breakJump f x i else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun hlt ↦
        absurd hlt (not_lt.mpr (by simpa using (hf.2.2.2.1 i).1))
    rw [h0, hsum0, Rat.cast_zero, zero_mul, sub_zero, add_zero]
    exact hne
  simpa only [Rat.cast_zero] using
    forall_Ioo_exists_const_ae_restrict_Ico_ratDisc_koksma_ge_of_shifted hf 0 hne0

/-- Simultaneous-`α` Denjoy–Koksma lower-density bound at phase `q = 0` under
`totalBreakJump f x ≠ 0 ∨ tailJumpMoment f x ≠ 0`. -/
theorem ae_restrict_Ico_forall_Ioo_exists_const_ratDisc_koksma_ge_zero
    {f : ℝ → ℝ} {ν : ℕ} {x : Fin ν → ℚ} {h : ℝ → ℝ} (hf : HasRatBreakDecomp f x h)
    (hne : totalBreakJump f x ≠ 0 ∨ tailJumpMoment f x ≠ 0) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ),
        r ≤ upperNaturalDensity (birkhoffPosGeSet f α 0
          (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) ∧
        r ≤ upperNaturalDensity (birkhoffNegLeSet f α 0
          (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) := by
  have hne0 : totalBreakJump f x ≠ 0 ∨
      tailJumpMoment (fun t ↦ f (t + ((0 : ℚ) : ℝ))) (shiftedRatBreaks x 0) ≠ 0 := by
    have h0 := tailJumpMoment_translate_rat hf.1 hf.2.2.2.1 (y := 0)
      (by norm_num) (by norm_num)
    have hsum0 : (∑ i : Fin ν, if (x i : ℝ) < ((0 : ℚ) : ℝ) then breakJump f x i else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun hlt ↦
        absurd hlt (not_lt.mpr (by simpa using (hf.2.2.2.1 i).1))
    rw [h0, hsum0, Rat.cast_zero, zero_mul, sub_zero, add_zero]
    exact hne
  simpa only [Rat.cast_zero] using
    ae_restrict_Ico_forall_Ioo_exists_const_ratDisc_koksma_ge_of_shifted hf 0 hne0

/-- Uniform-`C(r)` Denjoy–Koksma lower-density bound across all `q : ℚ` when
`totalBreakJump f x ≠ 0`. -/
theorem forall_Ioo_exists_const_ae_restrict_Ico_ratDisc_koksma_ge_of_totalBreakJump
    {f : ℝ → ℝ} {ν : ℕ} {x : Fin ν → ℚ} {h : ℝ → ℝ} (hf : HasRatBreakDecomp f x h)
    (htot : totalBreakJump f x ≠ 0) (q : ℚ) :
    ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ),
      ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
        r ≤ upperNaturalDensity (birkhoffPosGeSet f α (q : ℝ)
          (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) ∧
        r ≤ upperNaturalDensity (birkhoffNegLeSet f α (q : ℝ)
          (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) :=
  forall_Ioo_exists_const_ae_restrict_Ico_ratDisc_koksma_ge_of_shifted hf q (Or.inl htot)

/-- Simultaneous-`α` Denjoy–Koksma lower-density bound across all `q : ℚ` when
`totalBreakJump f x ≠ 0`. -/
theorem ae_restrict_Ico_forall_Ioo_exists_const_ratDisc_koksma_ge_of_totalBreakJump
    {f : ℝ → ℝ} {ν : ℕ} {x : Fin ν → ℚ} {h : ℝ → ℝ} (hf : HasRatBreakDecomp f x h)
    (htot : totalBreakJump f x ≠ 0) (q : ℚ) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ),
        r ≤ upperNaturalDensity (birkhoffPosGeSet f α (q : ℝ)
          (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) ∧
        r ≤ upperNaturalDensity (birkhoffNegLeSet f α (q : ℝ)
          (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) :=
  ae_restrict_Ico_forall_Ioo_exists_const_ratDisc_koksma_ge_of_shifted hf q (Or.inl htot)

/-- Uniform-`C(r)` Denjoy–Koksma lower-density bound across all `q : ℚ` when `ν ≤ 2`. -/
theorem forall_Ioo_exists_const_ae_restrict_Ico_ratDisc_koksma_ge_of_le_two
    {f : ℝ → ℝ} {ν : ℕ} {x : Fin ν → ℚ} {h : ℝ → ℝ} (hf : HasRatBreakDecomp f x h)
    (hν2 : ν ≤ 2) (q : ℚ) :
    ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ),
      ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
        r ≤ upperNaturalDensity (birkhoffPosGeSet f α (q : ℝ)
          (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) ∧
        r ≤ upperNaturalDensity (birkhoffNegLeSet f α (q : ℝ)
          (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) := by
  have hne_q := (hf.translate_rat q).totalBreakJump_ne_zero_or_tailJumpMoment_ne_zero_of_le_two hν2
  rw [totalBreakJump_translate_rat hf.1 x q] at hne_q
  exact forall_Ioo_exists_const_ae_restrict_Ico_ratDisc_koksma_ge_of_shifted hf q hne_q

/-- Simultaneous-`α` Denjoy–Koksma lower-density bound across all `q : ℚ` when `ν ≤ 2`. -/
theorem ae_restrict_Ico_forall_Ioo_exists_const_ratDisc_koksma_ge_of_le_two
    {f : ℝ → ℝ} {ν : ℕ} {x : Fin ν → ℚ} {h : ℝ → ℝ} (hf : HasRatBreakDecomp f x h)
    (hν2 : ν ≤ 2) (q : ℚ) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ),
        r ≤ upperNaturalDensity (birkhoffPosGeSet f α (q : ℝ)
          (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) ∧
        r ≤ upperNaturalDensity (birkhoffNegLeSet f α (q : ℝ)
          (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) := by
  have hne_q := (hf.translate_rat q).totalBreakJump_ne_zero_or_tailJumpMoment_ne_zero_of_le_two hν2
  rw [totalBreakJump_translate_rat hf.1 x q] at hne_q
  exact ae_restrict_Ico_forall_Ioo_exists_const_ratDisc_koksma_ge_of_shifted hf q hne_q

private lemma exists_pos_ratDisc_koksma_posGe_zero {f : ℝ → ℝ} {ν : ℕ} {x : Fin ν → ℚ}
    {h : ℝ → ℝ} (hf : HasRatBreakDecomp f x h)
    (htot : totalBreakJump f x = 0) (hmom : tailJumpMoment f x = 0) :
    ∃ r₀ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
        r₀ ≤ upperNaturalDensity (birkhoffPosGeSet f α 0
          (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) := by
  obtain ⟨c, c', d, hc'_pos, hc'_lt_c, hc_lt1, hd_pos, A_min,
      α₁, β₁, γ₁, δ₁, _, _, _, _, hβ₁, hα₁, hδ₁, hγ₁, _, _, _, _, hpos_blk, _⟩ :=
    ratDiscModelFun_case_posud hf htot hmom
  have hc_pos : 0 < c := hc'_pos.trans hc'_lt_c
  let r₀ : ℝ := 1 - c' / c
  have hr₀_pos : 0 < r₀ := sub_pos.mpr ((div_lt_one hc_pos).mpr hc'_lt_c)
  let C : ℝ := d / 4
  have hC_pos : 0 < C := div_pos hd_pos (by norm_num)
  refine ⟨r₀, hr₀_pos, C, hC_pos, ?_⟩
  filter_upwards [ae_restrict_Ico_irrational,
    exists_abs_periodicBirkhoffSum_sub_ratDiscModel_le_ae hf,
    ae_restrict_Ico_infinite_mod_iteratedLogBenchmark (by omega) (by omega) hα₁ hγ₁]
    with α hα ⟨C_α, _hC_α_pos, hC_α⟩ hinf
  let V_g : ℝ := (eVariationOn (ratDiscModelFun x (breakJump f x)) (Set.Icc (0 : ℝ) 1)).toReal
  have hVg_nn : 0 ≤ V_g := ENNReal.toReal_nonneg
  obtain ⟨k, hk_mono, hk_mem⟩ := exists_strictMono_mem_of_infinite hinf
  obtain ⟨hA_ratio_top, hA_top⟩ :=
    tendsto_iteratedLogBenchmark_subseq hk_mono fun j ↦ (hk_mem j).2.2.2.1
  refine le_upperNaturalDensity_of_ostrowski_window hα hk_mono hc'_pos hc'_lt_c hA_top ?_
  filter_upwards [hk_mono.tendsto_atTop.eventually_ge_atTop 4,
    hA_top.eventually_ge_atTop (max (A_min : ℝ) (C_α / C)),
    hA_ratio_top.eventually_ge_atTop (max 2 (2 * V_g / C))]
    with j hj4 hj_A hj_var N _hN1 _hNM hb_lo hb_hi hqN
  obtain ⟨hk1, hk_mod, hq_mod, _, _, hsum_prev⟩ := hk_mem j
  rw [Nat.cast_sum] at hsum_prev
  have hAmin_nat : A_min ≤ cfPartQuotNat α (k j) :=
    Nat.cast_le.mp ((le_max_left _ _).trans hj_A)
  obtain ⟨hN1, _, hscale, hstep_lo⟩ :=
    birkhoff_ostrowski_step_lower hf hα hC_α hk1 hc_lt1 hqN hb_hi
  have hblk := hpos_blk hα hk1 hAmin_nat hk_mod hq_mod hb_lo hb_hi
  have hkl_pos : 0 < (k j : ℝ) * Real.log (k j : ℝ) :=
    lt_of_lt_of_le one_pos (one_le_mul_log_of_four_le hj4)
  have h2kl_le_A : 2 * (k j : ℝ) * Real.log (k j : ℝ) ≤ (cfPartQuotNat α (k j) : ℝ) := by
    have h2 : (2 : ℝ) ≤ (cfPartQuotNat α (k j) : ℝ) / ((k j : ℝ) * Real.log (k j : ℝ)) :=
      (le_max_left _ _).trans hj_var
    have := (le_div_iff₀ hkl_pos).mp h2
    linarith
  have hpref_le : (cfPartQuotPrefixSum α (k j) : ℝ) ≤ 2 * (cfPartQuotNat α (k j) : ℝ) := by
    rw [cfPartQuotPrefixSum_cast_split α hk1]
    linarith [hsum_prev, h2kl_le_A]
  have hconst_le : C_α ≤ C * (cfPartQuotNat α (k j) : ℝ) := by
    rw [mul_comm]; exact (div_le_iff₀ hC_pos).mp ((le_max_right _ _).trans hj_A)
  have hvar_le : V_g * (∑ i ∈ Finset.Icc 1 (k j - 1), (cfPartQuotNat α i : ℝ)) ≤
      C * (cfPartQuotNat α (k j) : ℝ) := by
    have h2Vg : 2 * V_g / C ≤
        (cfPartQuotNat α (k j) : ℝ) / ((k j : ℝ) * Real.log (k j : ℝ)) :=
      (le_max_right _ _).trans hj_var
    have h1 := (le_div_iff₀ hkl_pos).mp h2Vg
    have h2 := mul_le_mul_of_nonneg_left h1 hC_pos.le
    have h3 : C * (2 * V_g / C * ((k j : ℝ) * Real.log (k j : ℝ))) =
        2 * V_g * ((k j : ℝ) * Real.log (k j : ℝ)) := by field_simp [hC_pos.ne']
    calc V_g * (∑ i ∈ Finset.Icc 1 (k j - 1), (cfPartQuotNat α i : ℝ))
        ≤ V_g * (2 * (k j : ℝ) * Real.log (k j : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_prev hVg_nn
      _ = 2 * V_g * ((k j : ℝ) * Real.log (k j : ℝ)) := by ring
      _ ≤ C * (cfPartQuotNat α (k j) : ℝ) := by linarith
  have hd_eq : d * (cfPartQuotNat α (k j) : ℝ) = 4 * C * (cfPartQuotNat α (k j) : ℝ) := by
    dsimp only [C]; ring
  have htarget : C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ) ≤
      periodicBirkhoffSum f α 0 N := by
    rw [hscale]
    have h1 : C * (cfPartQuotPrefixSum α (k j) : ℝ) ≤ 2 * C * (cfPartQuotNat α (k j) : ℝ) := by
      calc C * (cfPartQuotPrefixSum α (k j) : ℝ)
          ≤ C * (2 * (cfPartQuotNat α (k j) : ℝ)) :=
            mul_le_mul_of_nonneg_left hpref_le hC_pos.le
        _ = 2 * C * (cfPartQuotNat α (k j) : ℝ) := by ring
    linarith
  exact ⟨hN1, htarget⟩

/-- When `totalBreakJump f x = 0` and `tailJumpMoment f x = 0`, there exist `r₀ > 0` and `C > 0`
(independent of `α`) such that both Denjoy–Koksma exceedance sets at `q = 0` have upper natural
density at least `r₀` for almost every `α ∈ [0, 1)`. -/
theorem exists_pos_ae_restrict_Ico_ratDisc_koksma_ge_zero {f : ℝ → ℝ} {ν : ℕ} {x : Fin ν → ℚ}
    {h : ℝ → ℝ} (hf : HasRatBreakDecomp f x h)
    (htot : totalBreakJump f x = 0) (hmom : tailJumpMoment f x = 0) :
    ∃ r₀ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
        r₀ ≤ upperNaturalDensity (birkhoffPosGeSet f α 0
          (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) ∧
        r₀ ≤ upperNaturalDensity (birkhoffNegLeSet f α 0
          (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) := by
  have htot_neg : totalBreakJump (fun t ↦ -f t) x = 0 := by
    rw [totalBreakJump_neg_of_decomp hf, htot, neg_zero]
  have hmom_neg : tailJumpMoment (fun t ↦ -f t) x = 0 := by
    rw [tailJumpMoment_neg_of_decomp hf, hmom, neg_zero]
  obtain ⟨r₁, hr₁, C₁, hC₁, hae₁⟩ := exists_pos_ratDisc_koksma_posGe_zero hf htot hmom
  obtain ⟨r₂, hr₂, C₂, hC₂, hae₂⟩ :=
    exists_pos_ratDisc_koksma_posGe_zero (hasRatBreakDecomp_neg hf) htot_neg hmom_neg
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, min C₁ C₂, lt_min hC₁ hC₂, ?_⟩
  filter_upwards [hae₁, hae₂] with α hα₁ hα₂
  rw [birkhoffNegLeSet_eq_pos_neg]
  refine ⟨(min_le_left _ _).trans (hα₁.trans (upperNaturalDensity_birkhoffPosGeSet_mono ?_)),
    (min_le_right _ _).trans (hα₂.trans (upperNaturalDensity_birkhoffPosGeSet_mono ?_))⟩
  · exact Filter.Eventually.of_forall fun N ↦
      mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
  · exact Filter.Eventually.of_forall fun N ↦
      mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)

/-- When both `totalBreakJump f x = 0` and the shifted tail-jump moment vanish at rational phase
`q`, there exist `r₀ > 0` and `C > 0` (independent of `α`) such that both Denjoy–Koksma exceedance
sets have upper natural density at least `r₀` for almost every `α ∈ [0, 1)`. -/
theorem exists_pos_ae_restrict_Ico_ratDisc_koksma_ge_of_shifted_zero {f : ℝ → ℝ} {ν : ℕ}
    {x : Fin ν → ℚ} {h : ℝ → ℝ} (hf : HasRatBreakDecomp f x h) (q : ℚ)
    (htot : totalBreakJump f x = 0)
    (hmom : tailJumpMoment (fun t ↦ f (t + (q : ℝ))) (shiftedRatBreaks x q) = 0) :
    ∃ r₀ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
        r₀ ≤ upperNaturalDensity (birkhoffPosGeSet f α (q : ℝ)
          (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) ∧
        r₀ ≤ upperNaturalDensity (birkhoffNegLeSet f α (q : ℝ)
          (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) := by
  have htot_q : totalBreakJump (fun t ↦ f (t + (q : ℝ))) (shiftedRatBreaks x q) = 0 := by
    rwa [totalBreakJump_translate_rat hf.1 x q]
  obtain ⟨r₀, hr₀, C, hC, hae⟩ :=
    exists_pos_ae_restrict_Ico_ratDisc_koksma_ge_zero (hf.translate_rat q) htot_q hmom
  refine ⟨r₀, hr₀, C, hC, ?_⟩
  filter_upwards [hae] with α hα
  rwa [birkhoffPosGeSet_translate_rat hf.1, birkhoffNegLeSet_translate_rat hf.1]

/-- Unconditional uniform-constant Denjoy–Koksma positive-density lower bound for every
`HasRatBreakDecomp f x h` and every `q : ℚ`. -/
theorem exists_pos_ae_restrict_Ico_ratDisc_koksma_ge {f : ℝ → ℝ} {ν : ℕ} {x : Fin ν → ℚ}
    {h : ℝ → ℝ} (hf : HasRatBreakDecomp f x h) (q : ℚ) :
    ∃ r₀ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
        r₀ ≤ upperNaturalDensity (birkhoffPosGeSet f α (q : ℝ)
          (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) ∧
        r₀ ≤ upperNaturalDensity (birkhoffNegLeSet f α (q : ℝ)
          (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) := by
  by_cases hne : totalBreakJump f x ≠ 0 ∨
      tailJumpMoment (fun t ↦ f (t + (q : ℝ))) (shiftedRatBreaks x q) ≠ 0
  · obtain ⟨C, hC, hae⟩ :=
      forall_Ioo_exists_const_ae_restrict_Ico_ratDisc_koksma_ge_of_shifted hf q hne
        (1 / 2) ⟨by norm_num, by norm_num⟩
    exact ⟨1 / 2, by norm_num, C, hC, hae⟩
  · push Not at hne
    exact exists_pos_ae_restrict_Ico_ratDisc_koksma_ge_of_shifted_zero hf q hne.1 hne.2

/-- Pointwise-`α` form of `exists_pos_ae_restrict_Ico_ratDisc_koksma_ge`. -/
theorem ae_restrict_Ico_exists_pos_ratDisc_koksma_ge {f : ℝ → ℝ} {ν : ℕ} {x : Fin ν → ℚ}
    {h : ℝ → ℝ} (hf : HasRatBreakDecomp f x h) (q : ℚ) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      ∃ r₀ > (0 : ℝ), ∃ C > (0 : ℝ),
        r₀ ≤ upperNaturalDensity (birkhoffPosGeSet f α (q : ℝ)
          (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) ∧
        r₀ ≤ upperNaturalDensity (birkhoffNegLeSet f α (q : ℝ)
          (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) := by
  obtain ⟨r₀, hr₀, C, hC, hae⟩ := exists_pos_ae_restrict_Ico_ratDisc_koksma_ge hf q
  filter_upwards [hae] with α hα
  exact ⟨r₀, hr₀, C, hC, hα⟩

/-- **Unconditional Denjoy–Koksma positive-density lower bound (uniform constants)** for every
`IsPiecewiseSmoothRatDisc f` and every `q : ℚ`. -/
theorem exists_pos_ae_restrict_Ico_piecewiseSmoothRatDisc_koksma_ge {f : ℝ → ℝ}
    (hf : IsPiecewiseSmoothRatDisc f) (q : ℚ) :
    ∃ r₀ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
        r₀ ≤ upperNaturalDensity (birkhoffPosGeSet f α (q : ℝ)
          (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) ∧
        r₀ ≤ upperNaturalDensity (birkhoffNegLeSet f α (q : ℝ)
          (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) := by
  obtain ⟨_, _, _, hdecomp⟩ := hf
  exact exists_pos_ae_restrict_Ico_ratDisc_koksma_ge hdecomp q

/-- Pointwise-`α` form of `exists_pos_ae_restrict_Ico_piecewiseSmoothRatDisc_koksma_ge`. -/
theorem ae_restrict_Ico_exists_pos_piecewiseSmoothRatDisc_koksma_ge {f : ℝ → ℝ}
    (hf : IsPiecewiseSmoothRatDisc f) (q : ℚ) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      ∃ r₀ > (0 : ℝ), ∃ C > (0 : ℝ),
        r₀ ≤ upperNaturalDensity (birkhoffPosGeSet f α (q : ℝ)
          (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) ∧
        r₀ ≤ upperNaturalDensity (birkhoffNegLeSet f α (q : ℝ)
          (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) := by
  obtain ⟨_, _, _, hdecomp⟩ := hf
  exact ae_restrict_Ico_exists_pos_ratDisc_koksma_ge hdecomp q

end Theorem8

end Papers.arxiv_2303_15992
