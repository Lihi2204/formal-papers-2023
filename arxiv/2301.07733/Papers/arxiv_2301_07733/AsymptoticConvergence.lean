module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Defazio, Konstantin Mishchenko,
   "Learning-Rate-Free Learning by D-Adaptation", arXiv:2301.07733 (v1),
   https://arxiv.org/abs/2301.07733. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2301_07733.CoreTheory

import PaperLib.Optimization.Convex.NormedConvexDuality
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Asymptotic Convergence, Classical Tightness, and Hyper-Gradient Bounds for D-Adaptation

Formalization of the classical dual-averaging tightness identity, monotone bounded sequence
tail-sum bounds, asymptotic `O(D G / √(n + 1))` convergence of Dual Averaging with D-Adaptation,
the `D / (1 + √3)` asymptotic lower bound on the adapted distance sequence `d_n` under iterate
convergence, and the hyper-gradient lower-bound variant (`\widetilde{d}_{n+1}`) in
`opt2022.tex` (`arXiv:2301.07733v1`). All results in this module
are proved under standard Lean axioms.

## Main declarations

- **Classical bound tightness**:
  `Papers.arxiv_2301_07733.classical_bound_tightness_eq`,
  `Papers.arxiv_2301_07733.classical_bound_tightness_le`,
  `Papers.arxiv_2301_07733.classical_bound_tightness_eq_iff`.
- **Monotone bounded sequence tail-sum bounds**:
  `Papers.arxiv_2301_07733.exists_tail_sum_ge_quarter_succ`,
  `Papers.arxiv_2301_07733.exists_tail_sum_ge_quarter_add_two`.
- **Asymptotic convergence of Dual Averaging with D-Adaptation**:
  `Papers.arxiv_2301_07733.daAvgIterate_suboptimality_eq_zero_of_grad_zero`,
  `Papers.arxiv_2301_07733.exists_daAvgIterate_suboptimality_le`,
  `Papers.arxiv_2301_07733.daAvgIterate_suboptimality_isBigO`,
  `Papers.arxiv_2301_07733.exists_daAvgIterate_suboptimality_isBigO_euclidean`.
- **Asymptotic lower bound on `d_n`**:
  `Papers.arxiv_2301_07733.daRegStepSize_mul_norm_daRegDir_le`,
  `Papers.arxiv_2301_07733.tendsto_daRegDistBound_ge`.
- **Hyper-gradient distance lower bound and Dual Averaging variant**:
  `Papers.arxiv_2301_07733.hyperGradCand`,
  `Papers.arxiv_2301_07733.hyperGrad_num_ge`,
  `Papers.arxiv_2301_07733.distCand_le_hyperGradCand`,
  `Papers.arxiv_2301_07733.hyperGradCand_le_dist`,
  `Papers.arxiv_2301_07733.norm_direction_succ_le_of_hyperGradCand`,
  `Papers.arxiv_2301_07733.daOpt2Iterate`, `Papers.arxiv_2301_07733.daOpt2Grad`,
  `Papers.arxiv_2301_07733.daOpt2Dir`, `Papers.arxiv_2301_07733.daOpt2StepSize`,
  `Papers.arxiv_2301_07733.daOpt2DistCand`, `Papers.arxiv_2301_07733.daOpt2DistBound`,
  `Papers.arxiv_2301_07733.daOpt2AvgIterate`, `Papers.arxiv_2301_07733.norm_daOpt2Dir_succ_le`,
  `Papers.arxiv_2301_07733.daOpt2AvgIterate_suboptimality_isBigO`.

## Source correspondence

- Classical bound comparison (`opt2022.tex:138-141`): `classical_bound_tightness_eq`,
  `classical_bound_tightness_le`, `classical_bound_tightness_eq_iff`.
- Tail-sum criterion (`opt2022.tex:784-787, 804-810, 1041, 1245-1256`):
  `exists_tail_sum_ge_quarter_succ`, `exists_tail_sum_ge_quarter_add_two`.
- `thm:firstthm` (`opt2022.tex:155-163, 772-836`):
  `daAvgIterate_suboptimality_eq_zero_of_grad_zero`, `exists_daAvgIterate_suboptimality_le`,
  `daAvgIterate_suboptimality_isBigO`, `exists_daAvgIterate_suboptimality_isBigO_euclidean`.
- `thm:dasym` (`opt2022.tex:1687-1738`): `daRegStepSize_mul_norm_daRegDir_le`,
  `tendsto_daRegDistBound_ge`.
- Hyper-gradient lower bound (`opt2022.tex:109-111, 127, 280-285, 1740-1760`):
  `hyperGradCand`, `hyperGrad_num_ge`, `distCand_le_hyperGradCand`, `hyperGradCand_le_dist`,
  `norm_direction_succ_le_of_hyperGradCand`, `daOpt2Iterate`, `norm_daOpt2Dir_succ_le`,
  `daOpt2DistBound_le_dist`, `sum_daOpt2DistBound_mul_suboptimality_le`,
  `daOpt2AvgIterate_suboptimality_isBigO`.

## Formalization Notes

None.
-/

public section

open Finset Filter
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2301_07733

/-! ### Classical dual-averaging bound tightness -/

section ClassicalTightness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Classical dual-averaging tightness identity**: when `xNext = x₀ - γNext • sNext` with
`0 < γNext`, the linear-minus-quadratic direction term satisfies
`D * ‖sNext‖ - 2⁻¹ * γNext * ‖sNext‖ ^ 2 = 2⁻¹ * γNext⁻¹ * (D ^ 2 - (D - ‖x₀ - xNext‖) ^ 2)`. -/
theorem classical_bound_tightness_eq {x₀ xNext sNext : E} {D γNext : ℝ}
    (hγ : 0 < γNext) (hx : xNext = x₀ - γNext • sNext) :
    D * ‖sNext‖ - (1 / 2 : ℝ) * γNext * ‖sNext‖ ^ 2 =
      (1 / 2 : ℝ) * γNext⁻¹ * (D ^ 2 - (D - ‖x₀ - xNext‖) ^ 2) := by
  have hdisp : x₀ - xNext = γNext • sNext := by
    rw [hx]
    abel
  have hnorm : ‖x₀ - xNext‖ = γNext * ‖sNext‖ := by
    rw [hdisp, norm_smul, Real.norm_eq_abs, abs_of_pos hγ]
  rw [hnorm]
  field_simp [hγ.ne']
  ring

/-- **Classical dual-averaging upper bound**: for any `sNext`, `D`, and `0 < γNext`,
`D * ‖sNext‖ - 2⁻¹ * γNext * ‖sNext‖ ^ 2 ≤ 2⁻¹ * γNext⁻¹ * D ^ 2`. -/
theorem classical_bound_tightness_le (sNext : E) (D : ℝ) {γNext : ℝ} (hγ : 0 < γNext) :
    D * ‖sNext‖ - (1 / 2 : ℝ) * γNext * ‖sNext‖ ^ 2 ≤ (1 / 2 : ℝ) * γNext⁻¹ * D ^ 2 := by
  rw [classical_bound_tightness_eq (x₀ := (0 : E)) (xNext := (0 : E) - γNext • sNext) hγ rfl]
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * γNext⁻¹ * (D - ‖(0 : E) - ((0 : E) - γNext • sNext)‖) ^ 2 := by
    positivity
  linarith

/-- **Equality characterization for the classical dual-averaging bound**: when
`xNext = x₀ - γNext • sNext` and `0 < γNext`, equality
`D * ‖sNext‖ - 2⁻¹ * γNext * ‖sNext‖ ^ 2 = 2⁻¹ * γNext⁻¹ * D ^ 2` holds if and only if
`‖x₀ - xNext‖ = D`. -/
theorem classical_bound_tightness_eq_iff {x₀ xNext sNext : E} {D γNext : ℝ}
    (hγ : 0 < γNext) (hx : xNext = x₀ - γNext • sNext) :
    D * ‖sNext‖ - (1 / 2 : ℝ) * γNext * ‖sNext‖ ^ 2 = (1 / 2 : ℝ) * γNext⁻¹ * D ^ 2 ↔
      ‖x₀ - xNext‖ = D := by
  rw [classical_bound_tightness_eq hγ hx]
  have hfac_ne : (1 / 2 : ℝ) * γNext⁻¹ ≠ 0 := by positivity
  constructor
  · intro heq
    have hsub : D ^ 2 - (D - ‖x₀ - xNext‖) ^ 2 = D ^ 2 :=
      mul_left_cancel₀ hfac_ne heq
    have hsq : (D - ‖x₀ - xNext‖) ^ 2 = 0 := by linarith
    have hzero : D - ‖x₀ - xNext‖ = 0 := sq_eq_zero_iff.mp hsq
    linarith
  · intro hD
    rw [hD]
    ring

end ClassicalTightness

/-! ### Monotone bounded sequence tail-sum bounds -/

section MonotoneTailSum

/-- Core threshold lemma for a positive monotone bounded sequence `d`: finds an index `nHat` after
which `d k` is at least half of every `d m`, so the partial sum up to `n ≥ 2 * nHat` dominates
`(1 / 4) * (n + 2) * d (n + 1)`. -/
private lemma exists_tail_threshold {d : ℕ → ℝ} {D : ℝ}
    (hmono : Monotone d) (hd0 : 0 < d 0) (hbdd : ∀ k, d k ≤ D) :
    ∃ nHat : ℕ,
      (∀ k ≥ nHat, ∀ m, (1 / 2 : ℝ) * d m ≤ d k) ∧
      (∀ n ≥ 2 * nHat, (1 / 4 : ℝ) * ((n : ℝ) + 2) * d (n + 1) ≤ ∑ k ∈ range (n + 1), d k) := by
  have hBdd : BddAbove (Set.range d) := ⟨D, by rintro _ ⟨k, rfl⟩; exact hbdd k⟩
  set S : ℝ := ⨆ k, d k
  have hd0_le_S : d 0 ≤ S := le_ciSup hBdd 0
  have hS_pos : 0 < S := lt_of_lt_of_le hd0 hd0_le_S
  have hhalf_lt : (1 / 2 : ℝ) * S < S := by linarith
  obtain ⟨nHat, hnHat⟩ := (lt_ciSup_iff hBdd).mp hhalf_lt
  have hhalf_le : ∀ k ≥ nHat, ∀ m, (1 / 2 : ℝ) * d m ≤ d k := by
    intro k hk m
    have hm_le : d m ≤ S := le_ciSup hBdd m
    have hk_ge : d nHat ≤ d k := hmono hk
    linarith
  refine ⟨nHat, hhalf_le, ?_⟩
  intro n hn
  have hnHat_le : nHat ≤ n + 1 := by omega
  have hsub : Ico nHat (n + 1) ⊆ range (n + 1) := by
    intro k hk
    exact mem_range.mpr (mem_Ico.mp hk).2
  have hd_nn : ∀ k, 0 ≤ d k := fun k ↦ (hd0.trans_le (hmono (Nat.zero_le k))).le
  have hsum_sub : ∑ k ∈ Ico nHat (n + 1), d k ≤ ∑ k ∈ range (n + 1), d k :=
    sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hd_nn k
  have hsum_low :
      ∑ k ∈ Ico nHat (n + 1), (1 / 2 : ℝ) * d (n + 1) ≤ ∑ k ∈ Ico nHat (n + 1), d k :=
    sum_le_sum fun k hk ↦ hhalf_le k (mem_Ico.mp hk).1 (n + 1)
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hnHat_le, Nat.cast_add,
    Nat.cast_one] at hsum_low
  have hn_cast : 2 * (nHat : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcoeff : (1 / 4 : ℝ) * ((n : ℝ) + 2) ≤ ((n : ℝ) + 1 - (nHat : ℝ)) * (1 / 2 : ℝ) := by
    linarith
  have hd_succ_nn : 0 ≤ d (n + 1) := hd_nn (n + 1)
  have hmul := mul_le_mul_of_nonneg_right hcoeff hd_succ_nn
  linarith

/-- **Tail-sum lower bound with `(n + 1)` factor**: for any monotone sequence `d : ℕ → ℝ` with
`0 < d 0` and `∀ k, d k ≤ D`, there exists `nHat` such that `(1 / 2) * d m ≤ d k` for all
`k ≥ nHat` and `m`, and `(1 / 4) * (n + 1) * d (n + 1) ≤ ∑ k ≤ n, d k` for all `n ≥ 2 * nHat`. -/
theorem exists_tail_sum_ge_quarter_succ {d : ℕ → ℝ} {D : ℝ}
    (hmono : Monotone d) (hd0 : 0 < d 0) (hbdd : ∀ k, d k ≤ D) :
    ∃ nHat : ℕ,
      (∀ k ≥ nHat, ∀ m, (1 / 2 : ℝ) * d m ≤ d k) ∧
      (∀ n ≥ 2 * nHat, (1 / 4 : ℝ) * ((n : ℝ) + 1) * d (n + 1) ≤ ∑ k ∈ range (n + 1), d k) := by
  obtain ⟨nHat, hhalf, hsum⟩ := exists_tail_threshold hmono hd0 hbdd
  refine ⟨nHat, hhalf, fun n hn ↦ ?_⟩
  have hd_nn : 0 ≤ d (n + 1) := (hd0.trans_le (hmono (Nat.zero_le (n + 1)))).le
  have hstep :
      (1 / 4 : ℝ) * ((n : ℝ) + 1) * d (n + 1) ≤ (1 / 4 : ℝ) * ((n : ℝ) + 2) * d (n + 1) := by
    nlinarith
  exact hstep.trans (hsum n hn)

/-- **Tail-sum lower bound with `(n + 2)` factor**: for any monotone sequence `d : ℕ → ℝ` with
`0 < d 0` and `∀ k, d k ≤ D`, eventually `(1 / 4) * (n + 2) * d (n + 1) ≤ ∑ k ≤ n, d k`. -/
theorem exists_tail_sum_ge_quarter_add_two {d : ℕ → ℝ} {D : ℝ}
    (hmono : Monotone d) (hd0 : 0 < d 0) (hbdd : ∀ k, d k ≤ D) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (1 / 4 : ℝ) * ((n : ℝ) + 2) * d (n + 1) ≤ ∑ k ∈ range (n + 1), d k := by
  obtain ⟨nHat, _, hsum⟩ := exists_tail_threshold hmono hd0 hbdd
  exact ⟨2 * nHat, hsum⟩

end MonotoneTailSum

/-! ### Asymptotic convergence of Dual Averaging with D-Adaptation -/

section AsymptoticConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Early-exit optimality when `g x₀ = 0`**: if the selected initial subgradient at `x₀` is
zero and `xStar` minimizes `f`, then `daAvgIterate g x₀ d₀ n` achieves zero suboptimality for
every iteration `n`. -/
theorem daAvgIterate_suboptimality_eq_zero_of_grad_zero
    {f : E → ℝ} {g : E → E} {x₀ xStar : E} (d₀ : ℝ)
    (hmin : IsMinOn f Set.univ xStar)
    (hg : ∀ x, g x ∈ Optimization.hilbertSubdiff f x)
    (hg₀ : g x₀ = 0) (n : ℕ) :
    f (daAvgIterate g x₀ d₀ n) - f xStar = 0 := by
  have havg : daAvgIterate g x₀ d₀ n = x₀ := by
    rw [daAvgIterate_def]
    simp [hg₀]
  rw [havg]
  have hsub := Optimization.mem_hilbertSubdiff_iff.mp (hg x₀) xStar
  rw [hg₀, inner_zero_left, add_zero] at hsub
  have hlow := isMinOn_iff.mp hmin x₀ (Set.mem_univ x₀)
  linarith

/-- **Quantitative asymptotic tail bound for Dual Averaging with D-Adaptation**: when `g x₀ ≠ 0`,
`0 < d₀ ≤ ‖x₀ - xStar‖`, and `f` is convex and `G`-Lipschitz, there exists `N₀` such that for all
`n ≥ N₀`,
`f (daAvgIterate g x₀ d₀ n) - f xStar
  ≤ 16 * ‖x₀ - xStar‖ * G / √(n + 1) + 8 * ‖x₀ - xStar‖ * G ^ 2 / ((n + 1) * ‖g x₀‖)`. -/
theorem exists_daAvgIterate_suboptimality_le
    {f : E → ℝ} {G : ℝ≥0} {g : E → E} {x₀ xStar : E} {d₀ : ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hlip : LipschitzWith G f)
    (hmin : IsMinOn f Set.univ xStar)
    (hg : ∀ x, g x ∈ Optimization.hilbertSubdiff f x)
    (hg₀ : g x₀ ≠ 0) (hd₀_pos : 0 < d₀) (hd₀ : d₀ ≤ ‖x₀ - xStar‖) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      f (daAvgIterate g x₀ d₀ n) - f xStar ≤
        16 * ‖x₀ - xStar‖ * (G : ℝ) / Real.sqrt ((n : ℝ) + 1) +
          8 * ‖x₀ - xStar‖ * (G : ℝ) ^ 2 / (((n : ℝ) + 1) * ‖g x₀‖) := by
  set d := daDistBound g x₀ d₀
  set D := ‖x₀ - xStar‖
  have hd0 : 0 < d 0 := by simpa [d] using hd₀_pos
  obtain ⟨nHat, _, htail⟩ := exists_tail_sum_ge_quarter_succ (daDistBound_mono g x₀ d₀) hd0
    (daDistBound_le_dist hmin hg hg₀ hd₀_pos hd₀)
  refine ⟨2 * nHat, fun n hn ↦ ?_⟩
  have havg_eq :
      daAvgIterate g x₀ d₀ n =
        (∑ k ∈ range (n + 1), d k)⁻¹ •
          ∑ k ∈ range (n + 1), d k • daIterate g x₀ d₀ k := by
    rw [daAvgIterate_def]
    simp [hg₀, d]
  have hd_pos : ∀ k, 0 < d k := daDistBound_pos g x₀ hd₀_pos
  have hdNext_pos : 0 < d (n + 1) := hd_pos (n + 1)
  have hn1_pos : 0 < (n : ℝ) + 1 := by positivity
  have hlow_pos : 0 < (1 / 4 : ℝ) * ((n : ℝ) + 1) * d (n + 1) := by positivity
  have hsum_d_ge : (1 / 4 : ℝ) * ((n : ℝ) + 1) * d (n + 1) ≤ ∑ k ∈ range (n + 1), d k :=
    htail n hn
  have hsum_d_pos : 0 < ∑ k ∈ range (n + 1), d k := lt_of_lt_of_le hlow_pos hsum_d_ge
  have hjensen :
      f (daAvgIterate g x₀ d₀ n) - f xStar ≤
        (∑ k ∈ range (n + 1), d k)⁻¹ *
          ∑ k ∈ range (n + 1), d k * (f (daIterate g x₀ d₀ k) - f xStar) := by
    rw [havg_eq]
    exact f_weightedAvg_sub_le hf (fun k _ ↦ (hd_pos k).le) hsum_d_pos
  have hput := sum_daDistBound_mul_suboptimality_le hmin hg hg₀ hd₀_pos hd₀ n
  have hg_norm : ∀ k, ‖daGrad g x₀ d₀ k‖ ≤ (G : ℝ) := fun k ↦ by
    rw [daGrad_def]
    exact norm_subgrad_le_of_lipschitzWith hlip (hg _)
  have hgrad_sum := sum_daStepSize_mul_norm_sq_le (d₀ := d₀) hg₀ hg_norm n
  have hsqrt_le :
      Real.sqrt (∑ k ∈ range (n + 1), ‖daGrad g x₀ d₀ k‖ ^ 2) ≤
        Real.sqrt ((n : ℝ) + 1) * (G : ℝ) := by
    have hsq_sum :
        ∑ k ∈ range (n + 1), ‖daGrad g x₀ d₀ k‖ ^ 2 ≤ ((n : ℝ) + 1) * (G : ℝ) ^ 2 := by
      have hle :
          ∑ k ∈ range (n + 1), ‖daGrad g x₀ d₀ k‖ ^ 2 ≤
            ∑ _k ∈ range (n + 1), (G : ℝ) ^ 2 :=
        sum_le_sum fun k _ ↦ by nlinarith [norm_nonneg (daGrad g x₀ d₀ k), hg_norm k]
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hle
      exact hle
    calc Real.sqrt (∑ k ∈ range (n + 1), ‖daGrad g x₀ d₀ k‖ ^ 2)
        ≤ Real.sqrt (((n : ℝ) + 1) * (G : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq_sum
      _ = Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((G : ℝ) ^ 2) := Real.sqrt_mul hn1_pos.le _
      _ = Real.sqrt ((n : ℝ) + 1) * (G : ℝ) := by rw [Real.sqrt_sq (G : ℝ≥0).coe_nonneg]
  have hD_nn : 0 ≤ D := norm_nonneg _
  have hDd_nn : 0 ≤ D * d (n + 1) := mul_nonneg hD_nn hdNext_pos.le
  have hnum_le :
      ∑ k ∈ range (n + 1), d k * (f (daIterate g x₀ d₀ k) - f xStar) ≤
        d (n + 1) *
          (4 * D * (G : ℝ) * Real.sqrt ((n : ℝ) + 1) + 2 * D * (G : ℝ) ^ 2 / ‖g x₀‖) := by
    calc ∑ k ∈ range (n + 1), d k * (f (daIterate g x₀ d₀ k) - f xStar)
        ≤ 2 * D * d (n + 1) * Real.sqrt (∑ k ∈ range (n + 1), ‖daGrad g x₀ d₀ k‖ ^ 2) +
            D * d (n + 1) *
              ∑ k ∈ range (n + 1), daStepSize g x₀ d₀ k * ‖daGrad g x₀ d₀ k‖ ^ 2 := hput
      _ ≤ 2 * D * d (n + 1) * (Real.sqrt ((n : ℝ) + 1) * (G : ℝ)) +
            D * d (n + 1) *
              (2 * Real.sqrt (∑ k ∈ range (n + 1), ‖daGrad g x₀ d₀ k‖ ^ 2) +
                2 * (G : ℝ) ^ 2 / ‖g x₀‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hsqrt_le (by positivity))
            (mul_le_mul_of_nonneg_left hgrad_sum hDd_nn)
      _ ≤ 2 * D * d (n + 1) * (Real.sqrt ((n : ℝ) + 1) * (G : ℝ)) +
            D * d (n + 1) *
              (2 * (Real.sqrt ((n : ℝ) + 1) * (G : ℝ)) + 2 * (G : ℝ) ^ 2 / ‖g x₀‖) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) hDd_nn)
      _ = d (n + 1) *
            (4 * D * (G : ℝ) * Real.sqrt ((n : ℝ) + 1) + 2 * D * (G : ℝ) ^ 2 / ‖g x₀‖) := by
          ring
  have hg₀_pos : 0 < ‖g x₀‖ := norm_pos_iff.mpr hg₀
  have hG_nn : 0 ≤ (G : ℝ) := (G : ℝ≥0).coe_nonneg
  have hrhs_num_nn :
      0 ≤ d (n + 1) *
        (4 * D * (G : ℝ) * Real.sqrt ((n : ℝ) + 1) + 2 * D * (G : ℝ) ^ 2 / ‖g x₀‖) := by
    positivity
  have hinv_le :
      (∑ k ∈ range (n + 1), d k)⁻¹ ≤ (((1 / 4 : ℝ) * ((n : ℝ) + 1) * d (n + 1)))⁻¹ :=
    inv_anti₀ hlow_pos hsum_d_ge
  have hdiv_step :
      f (daAvgIterate g x₀ d₀ n) - f xStar ≤
        (((1 / 4 : ℝ) * ((n : ℝ) + 1) * d (n + 1)))⁻¹ *
          (d (n + 1) *
            (4 * D * (G : ℝ) * Real.sqrt ((n : ℝ) + 1) + 2 * D * (G : ℝ) ^ 2 / ‖g x₀‖)) := by
    refine hjensen.trans ?_
    calc (∑ k ∈ range (n + 1), d k)⁻¹ *
            ∑ k ∈ range (n + 1), d k * (f (daIterate g x₀ d₀ k) - f xStar)
        ≤ (∑ k ∈ range (n + 1), d k)⁻¹ *
            (d (n + 1) *
              (4 * D * (G : ℝ) * Real.sqrt ((n : ℝ) + 1) + 2 * D * (G : ℝ) ^ 2 / ‖g x₀‖)) :=
          mul_le_mul_of_nonneg_left hnum_le (inv_nonneg.mpr hsum_d_pos.le)
      _ ≤ (((1 / 4 : ℝ) * ((n : ℝ) + 1) * d (n + 1)))⁻¹ *
            (d (n + 1) *
              (4 * D * (G : ℝ) * Real.sqrt ((n : ℝ) + 1) + 2 * D * (G : ℝ) ^ 2 / ‖g x₀‖)) :=
          mul_le_mul_of_nonneg_right hinv_le hrhs_num_nn
  have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr hn1_pos
  have hsimp :
      (((1 / 4 : ℝ) * ((n : ℝ) + 1) * d (n + 1)))⁻¹ *
          (d (n + 1) *
            (4 * D * (G : ℝ) * Real.sqrt ((n : ℝ) + 1) + 2 * D * (G : ℝ) ^ 2 / ‖g x₀‖)) =
        16 * D * (G : ℝ) / Real.sqrt ((n : ℝ) + 1) +
          8 * D * (G : ℝ) ^ 2 / (((n : ℝ) + 1) * ‖g x₀‖) := by
    have hsq : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt hn1_pos.le
    field_simp [hdNext_pos.ne', hn1_pos.ne', hsqrt_pos.ne', hg₀_pos.ne']
    linear_combination 16 * D * (G : ℝ) * ‖g x₀‖ * hsq
  rwa [hsimp] at hdiv_step

/-- **Asymptotic convergence of Dual Averaging with D-Adaptation**: for any globally convex
`G`-Lipschitz function `f`, minimizer `xStar`, subgradient selector `g`, and initial lower bound
`0 < d₀ ≤ ‖x₀ - xStar‖`, the suboptimality of `daAvgIterate` satisfies
`f (daAvgIterate g x₀ d₀ n) - f xStar = O(‖x₀ - xStar‖ * G / √(n + 1))` as `n → ∞`. -/
theorem daAvgIterate_suboptimality_isBigO {f : E → ℝ} {G : ℝ≥0} {g : E → E}
    {x₀ xStar : E} {d₀ : ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hlip : LipschitzWith G f)
    (hmin : IsMinOn f Set.univ xStar)
    (hg : ∀ x, g x ∈ Optimization.hilbertSubdiff f x)
    (hd₀_pos : 0 < d₀) (hd₀ : d₀ ≤ ‖x₀ - xStar‖) :
    (fun n : ℕ ↦ f (daAvgIterate g x₀ d₀ n) - f xStar) =O[Filter.atTop]
      (fun n : ℕ ↦ ‖x₀ - xStar‖ * (G : ℝ) / Real.sqrt ((n : ℝ) + 1)) := by
  by_cases hg₀ : g x₀ = 0
  · refine Asymptotics.IsBigO.of_bound 0 (Filter.Eventually.of_forall fun n ↦ ?_)
    rw [daAvgIterate_suboptimality_eq_zero_of_grad_zero d₀ hmin hg hg₀ n, norm_zero, zero_mul]
  · obtain ⟨N₀, hN₀⟩ := exists_daAvgIterate_suboptimality_le hf hlip hmin hg hg₀ hd₀_pos hd₀
    have hg₀_pos : 0 < ‖g x₀‖ := norm_pos_iff.mpr hg₀
    have hG_nn : 0 ≤ (G : ℝ) := (G : ℝ≥0).coe_nonneg
    set C : ℝ := 16 + 8 * (G : ℝ) / ‖g x₀‖
    refine Asymptotics.IsBigO.of_bound C (eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩)
    have hsub_nn : 0 ≤ f (daAvgIterate g x₀ d₀ n) - f xStar :=
      sub_nonneg.mpr (isMinOn_iff.mp hmin (daAvgIterate g x₀ d₀ n) (Set.mem_univ _))
    have hn1_ge_one : 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hn1_pos : 0 < (n : ℝ) + 1 := by positivity
    have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr hn1_pos
    have hsqrt_le : Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
      have h1 : 1 ≤ Real.sqrt ((n : ℝ) + 1) :=
        Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt hn1_ge_one)
      calc Real.sqrt ((n : ℝ) + 1)
          = 1 * Real.sqrt ((n : ℝ) + 1) := (one_mul _).symm
        _ ≤ Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right h1 hsqrt_pos.le
        _ = (n : ℝ) + 1 := Real.mul_self_sqrt hn1_pos.le
    have hterm2_le :
        8 * ‖x₀ - xStar‖ * (G : ℝ) ^ 2 / (((n : ℝ) + 1) * ‖g x₀‖) ≤
          (8 * (G : ℝ) / ‖g x₀‖) * (‖x₀ - xStar‖ * (G : ℝ) / Real.sqrt ((n : ℝ) + 1)) := by
      have hinv : ((n : ℝ) + 1)⁻¹ ≤ (Real.sqrt ((n : ℝ) + 1))⁻¹ := inv_anti₀ hsqrt_pos hsqrt_le
      have hfac_nn : 0 ≤ 8 * ‖x₀ - xStar‖ * (G : ℝ) ^ 2 / ‖g x₀‖ := by positivity
      calc 8 * ‖x₀ - xStar‖ * (G : ℝ) ^ 2 / (((n : ℝ) + 1) * ‖g x₀‖)
          = (8 * ‖x₀ - xStar‖ * (G : ℝ) ^ 2 / ‖g x₀‖) * ((n : ℝ) + 1)⁻¹ := by
              field_simp [hn1_pos.ne', hg₀_pos.ne']
        _ ≤ (8 * ‖x₀ - xStar‖ * (G : ℝ) ^ 2 / ‖g x₀‖) * (Real.sqrt ((n : ℝ) + 1))⁻¹ :=
              mul_le_mul_of_nonneg_left hinv hfac_nn
        _ = (8 * (G : ℝ) / ‖g x₀‖) * (‖x₀ - xStar‖ * (G : ℝ) / Real.sqrt ((n : ℝ) + 1)) := by
              field_simp [hsqrt_pos.ne', hg₀_pos.ne']
    have hrate_nn : 0 ≤ ‖x₀ - xStar‖ * (G : ℝ) / Real.sqrt ((n : ℝ) + 1) := by positivity
    rw [Real.norm_of_nonneg hsub_nn, Real.norm_of_nonneg hrate_nn]
    have hbound := hN₀ n hn
    have hC_dist :
        C * (‖x₀ - xStar‖ * (G : ℝ) / Real.sqrt ((n : ℝ) + 1)) =
          16 * ‖x₀ - xStar‖ * (G : ℝ) / Real.sqrt ((n : ℝ) + 1) +
            (8 * (G : ℝ) / ‖g x₀‖) * (‖x₀ - xStar‖ * (G : ℝ) / Real.sqrt ((n : ℝ) + 1)) := by
      dsimp [C]
      ring
    linarith

/-- **Finite-dimensional Euclidean asymptotic convergence of Dual Averaging with D-Adaptation**: on
`EuclideanSpace ℝ (Fin p)`, any globally convex `G`-Lipschitz function `f` with minimizer `xStar`
and initial lower bound `0 < d₀ ≤ ‖x₀ - xStar‖` admits a subgradient selector whose D-Adapted Dual
Averaging iterates achieve `O(‖x₀ - xStar‖ * G / √(n + 1))` suboptimality. -/
theorem exists_daAvgIterate_suboptimality_isBigO_euclidean {p : ℕ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ} {G : ℝ≥0}
    {x₀ xStar : EuclideanSpace ℝ (Fin p)} {d₀ : ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hlip : LipschitzWith G f)
    (hmin : IsMinOn f Set.univ xStar)
    (hd₀_pos : 0 < d₀) (hd₀ : d₀ ≤ ‖x₀ - xStar‖) :
    ∃ g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p),
      (∀ x, g x ∈ Optimization.hilbertSubdiff f x) ∧
      (fun n : ℕ ↦ f (daAvgIterate g x₀ d₀ n) - f xStar) =O[Filter.atTop]
        (fun n : ℕ ↦ ‖x₀ - xStar‖ * (G : ℝ) / Real.sqrt ((n : ℝ) + 1)) := by
  obtain ⟨g, hg⟩ := exists_subgrad_selector hf
  exact ⟨g, hg, daAvgIterate_suboptimality_isBigO hf hlip hmin hg hd₀_pos hd₀⟩

end AsymptoticConvergence

/-! ### Asymptotic lower bound on the adapted distance estimate `d_n` -/

section AsymptoticDistLowerBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Step displacement bound for regularized D-Adaptation**: whenever `0 < G`, `0 < d₀`, and
all evaluated subgradients have norm at most `G`, the displacement `γ_n * ‖s_n‖ = ‖x_0 - x_n‖`
satisfies
`daRegStepSize g G x₀ d₀ n * ‖daRegDir g G x₀ d₀ n‖ ≤ (1 + √3) * daRegDistBound g G x₀ d₀ n`
for every `n : ℕ`. -/
theorem daRegStepSize_mul_norm_daRegDir_le {g : E → E} {G : ℝ} {x₀ : E} {d₀ : ℝ}
    (hG : 0 < G) (hd₀_pos : 0 < d₀)
    (hg_norm : ∀ k, ‖daRegGrad g G x₀ d₀ k‖ ≤ G) (n : ℕ) :
    daRegStepSize g G x₀ d₀ n * ‖daRegDir g G x₀ d₀ n‖ ≤
      (1 + Real.sqrt 3) * daRegDistBound g G x₀ d₀ n := by
  set d := daRegDistBound g G x₀ d₀
  set γ := daRegStepSize g G x₀ d₀
  set s := daRegDir g G x₀ d₀
  set gk := daRegGrad g G x₀ d₀
  set θ : ℝ := 1 + Real.sqrt 3
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hθ_pos : 0 < θ := by positivity
  cases n with
  | zero =>
    have hd0 : 0 < d 0 := daRegDistBound_pos g G x₀ hd₀_pos 0
    have hs0 : s 0 = 0 := daRegDir_zero g G x₀ d₀
    rw [hs0, norm_zero, mul_zero]
    positivity
  | succ m =>
    have hd_pos : ∀ k, 0 < d k := daRegDistBound_pos g G x₀ hd₀_pos
    have hdNext_pos : 0 < d (m + 1) := hd_pos (m + 1)
    have hγ_pos : ∀ k, 0 < γ k := daRegStepSize_pos g hG x₀ d₀
    have hγNext_pos : 0 < γ (m + 1) := hγ_pos (m + 1)
    have hdCand : distCand s gk γ d m ≤ d (m + 1) := by
      have hsucc := daRegDistBound_succ g G x₀ d₀ m
      rw [daRegDistCand_def] at hsucc
      change d (m + 1) = max (d m) (distCand s gk γ d m) at hsucc
      rw [hsucc]
      exact le_max_right _ _
    have hcand_ineq :
        γ (m + 1) * ‖s (m + 1)‖ ^ 2 ≤
          2 * d (m + 1) * ‖s (m + 1)‖ + ∑ k ∈ range (m + 1), γ k * d k ^ 2 * ‖gk k‖ ^ 2 := by
      by_cases hsZero : ‖s (m + 1)‖ = 0
      · have hsum_nn : 0 ≤ ∑ k ∈ range (m + 1), γ k * d k ^ 2 * ‖gk k‖ ^ 2 :=
          sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (hγ_pos k).le (sq_nonneg _)) (sq_nonneg _)
        rw [hsZero]
        linarith
      · have hsPos : 0 < 2 * ‖s (m + 1)‖ :=
          mul_pos two_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hsZero))
        have hdCand' := hdCand
        rw [distCand_def] at hdCand'
        have hdiv := (div_le_iff₀ hsPos).mp hdCand'
        linarith
    have hd_sum_le :
        ∑ k ∈ range (m + 1), γ k * d k ^ 2 * ‖gk k‖ ^ 2 ≤
          d (m + 1) ^ 2 * ∑ k ∈ range (m + 1), γ k * ‖gk k‖ ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun k hk ↦ ?_
      have hk_le : d k ≤ d (m + 1) :=
        daRegDistBound_mono g G x₀ d₀ (Nat.le_of_lt (mem_range.mp hk))
      have hdk_sq : d k ^ 2 ≤ d (m + 1) ^ 2 := by nlinarith [(hd_pos k).le]
      have hγg_nn : 0 ≤ γ k * ‖gk k‖ ^ 2 := mul_nonneg (hγ_pos k).le (sq_nonneg _)
      calc γ k * d k ^ 2 * ‖gk k‖ ^ 2
          = d k ^ 2 * (γ k * ‖gk k‖ ^ 2) := by ring
        _ ≤ d (m + 1) ^ 2 * (γ k * ‖gk k‖ ^ 2) := mul_le_mul_of_nonneg_right hdk_sq hγg_nn
    have hγ_eq :
        ∀ k, γ k = (Real.sqrt (G ^ 2 + ∑ i ∈ range k, ‖gk i‖ ^ 2))⁻¹ := by
      intro k
      cases k with
      | zero =>
        change daRegStepSize g G x₀ d₀ 0 = _
        rw [daRegStepSize_zero]
        simp [Real.sqrt_sq hG.le]
      | succ r =>
        change daRegStepSize g G x₀ d₀ (r + 1) = _
        rw [daRegStepSize_succ]
    have hreg_sum : ∑ k ∈ range (m + 1), γ k * ‖gk k‖ ^ 2 ≤ 2 / γ (m + 1) := by
      have hhalf := sum_regStepSize_mul_norm_sq_le hG hg_norm m
      have hlhs :
          ∑ k ∈ range (m + 1),
              ((Real.sqrt (G ^ 2 + ∑ i ∈ range k, ‖gk i‖ ^ 2))⁻¹ / 2) * ‖gk k‖ ^ 2 =
            (1 / 2 : ℝ) * ∑ k ∈ range (m + 1), γ k * ‖gk k‖ ^ 2 := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [hγ_eq k]
        ring
      set U := G ^ 2 + ∑ k ∈ range (m + 1), ‖gk k‖ ^ 2
      have hU_pos : 0 < U := by
        have hnn : 0 ≤ ∑ k ∈ range (m + 1), ‖gk k‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
        dsimp [U]
        positivity
      have hrhs : (Real.sqrt U)⁻¹ * U = 1 / γ (m + 1) := by
        rw [hγ_eq (m + 1)]
        change (Real.sqrt U)⁻¹ * U = 1 / (Real.sqrt U)⁻¹
        have hsqrt_ne : Real.sqrt U ≠ 0 := (Real.sqrt_pos.mpr hU_pos).ne'
        field_simp [hsqrt_ne]
        exact (Real.sq_sqrt hU_pos.le).symm
      rw [hlhs, hrhs] at hhalf
      have htwo : 2 * (1 / γ (m + 1)) = 2 / γ (m + 1) := by ring
      linarith
    have hdir_sq_le :
        γ (m + 1) * ‖s (m + 1)‖ ^ 2 ≤
          2 * d (m + 1) * ‖s (m + 1)‖ + 2 * d (m + 1) ^ 2 / γ (m + 1) := by
      have hm1 := mul_le_mul_of_nonneg_left hreg_sum (sq_nonneg (d (m + 1)))
      have hm2 : d (m + 1) ^ 2 * (2 / γ (m + 1)) = 2 * d (m + 1) ^ 2 / γ (m + 1) := by ring
      rw [hm2] at hm1
      linarith
    have hamgm :
        2 * d (m + 1) * ‖s (m + 1)‖ ≤
          θ * d (m + 1) ^ 2 / γ (m + 1) + (γ (m + 1) / θ) * ‖s (m + 1)‖ ^ 2 := by
      have hsq_nn : 0 ≤ (θ * d (m + 1) - γ (m + 1) * ‖s (m + 1)‖) ^ 2 := sq_nonneg _
      have hdiv_nn := div_nonneg hsq_nn (mul_pos hθ_pos hγNext_pos).le
      have hexpand :
          (θ * d (m + 1) - γ (m + 1) * ‖s (m + 1)‖) ^ 2 / (θ * γ (m + 1)) =
            θ * d (m + 1) ^ 2 / γ (m + 1) + (γ (m + 1) / θ) * ‖s (m + 1)‖ ^ 2 -
              2 * d (m + 1) * ‖s (m + 1)‖ := by
        field_simp [hθ_pos.ne', hγNext_pos.ne']
        ring
      linarith
    have hcomb :
        2 * (1 - 1 / θ) * d (m + 1) * ‖s (m + 1)‖ ≤
          (θ + 2 / θ) * d (m + 1) ^ 2 / γ (m + 1) := by
      have hdiv_θ := div_le_div_of_nonneg_right hdir_sq_le hθ_pos.le
      have hrew :
          (2 * d (m + 1) * ‖s (m + 1)‖ + 2 * d (m + 1) ^ 2 / γ (m + 1)) / θ =
            (2 / θ) * d (m + 1) * ‖s (m + 1)‖ + (2 / θ) * d (m + 1) ^ 2 / γ (m + 1) := by
        ring
      have hlhs_rew : γ (m + 1) * ‖s (m + 1)‖ ^ 2 / θ = (γ (m + 1) / θ) * ‖s (m + 1)‖ ^ 2 := by
        ring
      rw [hlhs_rew, hrew] at hdiv_θ
      have hgoal_rew :
          (θ + 2 / θ) * d (m + 1) ^ 2 / γ (m + 1) =
            θ * d (m + 1) ^ 2 / γ (m + 1) + (2 / θ) * d (m + 1) ^ 2 / γ (m + 1) := by
        ring
      have hsub_θ :
          2 * (1 - 1 / θ) * d (m + 1) * ‖s (m + 1)‖ =
            2 * d (m + 1) * ‖s (m + 1)‖ - (2 / θ) * d (m + 1) * ‖s (m + 1)‖ := by
        ring
      rw [hgoal_rew, hsub_θ]
      linarith
    have hmul_clear :
        2 * (θ - 1) * (γ (m + 1) * ‖s (m + 1)‖) ≤ (θ ^ 2 + 2) * d (m + 1) := by
      have hfac_pos : 0 < θ * γ (m + 1) / d (m + 1) := by positivity
      have hm := mul_le_mul_of_nonneg_left hcomb hfac_pos.le
      have hl :
          θ * γ (m + 1) / d (m + 1) * (2 * (1 - 1 / θ) * d (m + 1) * ‖s (m + 1)‖) =
            2 * (θ - 1) * (γ (m + 1) * ‖s (m + 1)‖) := by
        field_simp [hθ_pos.ne', hdNext_pos.ne']
      have hr :
          θ * γ (m + 1) / d (m + 1) * ((θ + 2 / θ) * d (m + 1) ^ 2 / γ (m + 1)) =
            (θ ^ 2 + 2) * d (m + 1) := by
        field_simp [hθ_pos.ne', hdNext_pos.ne', hγNext_pos.ne']
      rwa [hl, hr] at hm
    have hθ_opt : θ ^ 2 + 2 = 2 * (θ - 1) * θ := by
      dsimp [θ]
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      linear_combination -h3
    have hrhs_assoc : (θ ^ 2 + 2) * d (m + 1) = (2 * (θ - 1)) * (θ * d (m + 1)) := by
      rw [hθ_opt]
      ring
    rw [hrhs_assoc] at hmul_clear
    have hθ_sub_pos : 0 < 2 * (θ - 1) := by
      dsimp [θ]
      linarith
    exact le_of_mul_le_mul_left hmul_clear hθ_sub_pos

/-- **Asymptotic lower bound on `d_n` under iterate convergence**: when Dual Averaging is run with
the regularized AdaGrad-Norm stepsize (`0 < G`) on a `G`-Lipschitz function `f` with minimizer
`xStar` and `‖x_n - xStar‖ → 0`, the adapted distance sequence `daRegDistBound` converges to a
limit `dLim ≥ ‖x₀ - xStar‖ / (1 + √3)`. -/
theorem tendsto_daRegDistBound_ge {f : E → ℝ} {G : ℝ≥0} {g : E → E}
    {x₀ xStar : E} {d₀ : ℝ}
    (hlip : LipschitzWith G f) (hG : 0 < (G : ℝ))
    (hmin : IsMinOn f Set.univ xStar)
    (hg : ∀ x, g x ∈ Optimization.hilbertSubdiff f x)
    (hd₀_pos : 0 < d₀)
    (hx_conv : Filter.Tendsto (fun n ↦ ‖daRegIterate g (G : ℝ) x₀ d₀ n - xStar‖)
      Filter.atTop (nhds 0)) :
    ∃ dLim : ℝ,
      Filter.Tendsto (daRegDistBound g (G : ℝ) x₀ d₀) Filter.atTop (nhds dLim) ∧
      ‖x₀ - xStar‖ / (1 + Real.sqrt 3) ≤ dLim := by
  set d := daRegDistBound g (G : ℝ) x₀ d₀
  set x := daRegIterate g (G : ℝ) x₀ d₀
  set s := daRegDir g (G : ℝ) x₀ d₀
  set γ := daRegStepSize g (G : ℝ) x₀ d₀
  have hd_bdd : ∀ k, d k ≤ max d₀ ‖x₀ - xStar‖ := by
    intro k
    induction k with
    | zero =>
      change daRegDistBound g (G : ℝ) x₀ d₀ 0 ≤ _
      rw [daRegDistBound_zero]
      exact le_max_left _ _
    | succ m ih =>
      change daRegDistBound g (G : ℝ) x₀ d₀ (m + 1) ≤ _
      rw [daRegDistBound_succ, daRegDistCand_def]
      refine max_le ih ((distCand_le_dist hmin (daRegDir_zero g (G : ℝ) x₀ d₀)
        (daRegDir_succ g (G : ℝ) x₀ d₀) (daRegIterate_eq g (G : ℝ) x₀ d₀)
        (fun j ↦ by rw [daRegGrad_def]; exact hg _)
        (fun j ↦ (daRegDistBound_pos g (G : ℝ) x₀ hd₀_pos j).le)
        (daRegStepSize_anti g hG x₀ d₀) m).trans (le_max_right _ _))
  have hBdd : BddAbove (Set.range d) :=
    ⟨max d₀ ‖x₀ - xStar‖, by rintro _ ⟨k, rfl⟩; exact hd_bdd k⟩
  set dLim : ℝ := ⨆ n, d n
  have hd_conv : Filter.Tendsto d Filter.atTop (nhds dLim) :=
    tendsto_atTop_ciSup (daRegDistBound_mono g (G : ℝ) x₀ d₀) hBdd
  refine ⟨dLim, hd_conv, ?_⟩
  have hg_norm : ∀ k, ‖daRegGrad g (G : ℝ) x₀ d₀ k‖ ≤ (G : ℝ) := fun k ↦ by
    rw [daRegGrad_def]
    exact norm_subgrad_le_of_lipschitzWith hlip (hg _)
  have hstep_le : ∀ n, ‖x₀ - xStar‖ ≤ ‖x n - xStar‖ + (1 + Real.sqrt 3) * d n := by
    intro n
    have htri : ‖x₀ - xStar‖ ≤ ‖x n - xStar‖ + ‖x₀ - x n‖ := by
      calc ‖x₀ - xStar‖
          = ‖(x n - xStar) + (x₀ - x n)‖ := by congr 1; abel
        _ ≤ ‖x n - xStar‖ + ‖x₀ - x n‖ := norm_add_le _ _
    have hdisp : x₀ - x n = γ n • s n := by
      have heq := daRegIterate_eq g (G : ℝ) x₀ d₀ n
      change x n = x₀ - γ n • s n at heq
      rw [heq]
      abel
    have hγ_pos : 0 < γ n := daRegStepSize_pos g hG x₀ d₀ n
    have hnorm_disp : ‖x₀ - x n‖ = γ n * ‖s n‖ := by
      rw [hdisp, norm_smul, Real.norm_eq_abs, abs_of_pos hγ_pos]
    have hbound := daRegStepSize_mul_norm_daRegDir_le hG hd₀_pos hg_norm n
    linarith
  have hrhs_conv :
      Filter.Tendsto (fun n ↦ ‖x n - xStar‖ + (1 + Real.sqrt 3) * d n)
        Filter.atTop (nhds (0 + (1 + Real.sqrt 3) * dLim)) :=
    hx_conv.add (hd_conv.const_mul (1 + Real.sqrt 3))
  have hlim_le : ‖x₀ - xStar‖ ≤ 0 + (1 + Real.sqrt 3) * dLim :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_conv (Filter.Eventually.of_forall hstep_le)
  have hθ_pos : 0 < 1 + Real.sqrt 3 := by
    have : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  rw [div_le_iff₀ hθ_pos]
  linarith

end AsymptoticDistLowerBound

/-! ### Hyper-gradient lower bound on `D` and Dual Averaging variant -/

section HyperGradientVariant

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Hyper-gradient distance lower-bound candidate
`\widetilde{d}_{n+1} = (∑ k ≤ n, lam k * γ k * ⟪g k, s k⟫) / ‖s (n + 1)‖` for weighted dual
averaging. -/
noncomputable def hyperGradCand (s g : ℕ → E) (γ lam : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ range (n + 1), lam k * γ k * ⟪g k, s k⟫_ℝ) / ‖s (n + 1)‖

/-- Definitional unfolding of `hyperGradCand`. -/
theorem hyperGradCand_def (s g : ℕ → E) (γ lam : ℕ → ℝ) (n : ℕ) :
    hyperGradCand s g γ lam n =
      (∑ k ∈ range (n + 1), lam k * γ k * ⟪g k, s k⟫_ℝ) / ‖s (n + 1)‖ := by
  rw [hyperGradCand]

/-- **Hyper-gradient numerator dominance**: when `s 0 = 0`, `s (k + 1) = s k + lam k • g k`, and
`γ` is nonincreasing, the cumulative hyper-gradient inner product dominates the quadratic-norm
numerator of `distCand`. -/
theorem hyperGrad_num_ge {s g : ℕ → E} {γ lam : ℕ → ℝ}
    (hs0 : s 0 = 0) (hs : ∀ k, s (k + 1) = s k + lam k • g k)
    (hγ : ∀ k, γ (k + 1) ≤ γ k) (n : ℕ) :
    (γ (n + 1) / 2) * ‖s (n + 1)‖ ^ 2 -
        ∑ k ∈ range (n + 1), (γ k / 2) * lam k ^ 2 * ‖g k‖ ^ 2 ≤
      ∑ k ∈ range (n + 1), γ k * lam k * ⟪g k, s k⟫_ℝ := by
  have hip := inner_sum_eq (γ := γ) hs0 hs n
  have hnonpos :
      (1 / 2 : ℝ) * ∑ k ∈ range (n + 1), (γ (k + 1) - γ k) * ‖s (k + 1)‖ ^ 2 ≤ 0 := by
    refine mul_nonpos_of_nonneg_of_nonpos (by norm_num) ?_
    exact sum_nonpos fun k _ ↦ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hγ k)) (sq_nonneg _)
  linarith

/-- **Hyper-gradient candidate dominance**: `distCand s g γ lam n ≤ hyperGradCand s g γ lam n`
whenever `s 0 = 0`, `s (k + 1) = s k + lam k • g k`, and `γ` is nonincreasing. -/
theorem distCand_le_hyperGradCand {s g : ℕ → E} {γ lam : ℕ → ℝ}
    (hs0 : s 0 = 0) (hs : ∀ k, s (k + 1) = s k + lam k • g k)
    (hγ : ∀ k, γ (k + 1) ≤ γ k) (n : ℕ) :
    distCand s g γ lam n ≤ hyperGradCand s g γ lam n := by
  rw [distCand_def, hyperGradCand_def]
  by_cases hsZero : ‖s (n + 1)‖ = 0
  · simp [hsZero]
  · have hsPos : 0 < ‖s (n + 1)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hsZero)
    have hnum := hyperGrad_num_ge (γ := γ) hs0 hs hγ n
    have hlhs :
        (γ (n + 1) * ‖s (n + 1)‖ ^ 2 - ∑ i ∈ range (n + 1), γ i * lam i ^ 2 * ‖g i‖ ^ 2) /
            (2 * ‖s (n + 1)‖) =
          ((γ (n + 1) / 2) * ‖s (n + 1)‖ ^ 2 -
            ∑ k ∈ range (n + 1), (γ k / 2) * lam k ^ 2 * ‖g k‖ ^ 2) / ‖s (n + 1)‖ := by
      have hsum_eq :
          ∑ k ∈ range (n + 1), (γ k / 2) * lam k ^ 2 * ‖g k‖ ^ 2 =
            (1 / 2 : ℝ) * ∑ i ∈ range (n + 1), γ i * lam i ^ 2 * ‖g i‖ ^ 2 := by
        rw [mul_sum]
        exact sum_congr rfl fun k _ ↦ by ring
      rw [hsum_eq]
      field_simp [hsPos.ne']
    have hrhs :
        ∑ k ∈ range (n + 1), lam k * γ k * ⟪g k, s k⟫_ℝ =
          ∑ k ∈ range (n + 1), γ k * lam k * ⟪g k, s k⟫_ℝ :=
      sum_congr rfl fun k _ ↦ by ring
    rw [hlhs, hrhs]
    exact div_le_div_of_nonneg_right hnum hsPos.le

/-- **Initial distance lower bound for `hyperGradCand`**: `hyperGradCand s g γ lam n ≤ ‖x₀ - xStar‖`
whenever `xStar` minimizes `f`, `x k = x₀ - γ k • s k`, `g k ∈ ∂f(x k)`, and `0 ≤ lam k`. -/
theorem hyperGradCand_le_dist {f : E → ℝ} {x s g : ℕ → E} {γ lam : ℕ → ℝ} {x₀ xStar : E}
    (hmin : IsMinOn f Set.univ xStar)
    (hs0 : s 0 = 0) (hs : ∀ k, s (k + 1) = s k + lam k • g k)
    (hx : ∀ k, x k = x₀ - γ k • s k)
    (hg : ∀ k, g k ∈ Optimization.hilbertSubdiff f (x k))
    (hlam : ∀ k, 0 ≤ lam k) (n : ℕ) :
    hyperGradCand s g γ lam n ≤ ‖x₀ - xStar‖ := by
  have hdir_sum : ∀ m, s (m + 1) = ∑ k ∈ range (m + 1), lam k • g k := by
    intro m
    induction m with
    | zero => simp [hs 0, hs0]
    | succ r ih => rw [hs (r + 1), sum_range_succ, ih]
  rw [hyperGradCand_def]
  by_cases hsZero : ‖s (n + 1)‖ = 0
  · simp [hsZero]
  · have hsPos : 0 < ‖s (n + 1)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hsZero)
    rw [div_le_iff₀ hsPos]
    have hnonneg : 0 ≤ ∑ k ∈ range (n + 1), lam k * (f (x k) - f xStar) :=
      sum_nonneg fun k _ ↦
        mul_nonneg (hlam k) (sub_nonneg.mpr (isMinOn_iff.mp hmin (x k) (Set.mem_univ _)))
    have hsub :
        ∑ k ∈ range (n + 1), lam k * (f (x k) - f xStar) ≤
          ∑ k ∈ range (n + 1), lam k * ⟪g k, x k - xStar⟫_ℝ := by
      refine sum_le_sum fun k _ ↦ ?_
      have hk := Optimization.mem_hilbertSubdiff_iff.mp (hg k) xStar
      have hneg : f (x k) - f xStar ≤ ⟪g k, x k - xStar⟫_ℝ := by
        have hsub_inner : ⟪g k, xStar - x k⟫_ℝ = -⟪g k, x k - xStar⟫_ℝ := by
          rw [← neg_sub (x k) xStar, inner_neg_right]
        linarith
      exact mul_le_mul_of_nonneg_left hneg (hlam k)
    have hsplit :
        ∑ k ∈ range (n + 1), lam k * ⟪g k, x k - xStar⟫_ℝ =
          ⟪s (n + 1), x₀ - xStar⟫_ℝ - ∑ k ∈ range (n + 1), lam k * γ k * ⟪g k, s k⟫_ℝ := by
      rw [hdir_sum n, sum_inner]
      have hterm :
          ∀ k ∈ range (n + 1),
            lam k * ⟪g k, x k - xStar⟫_ℝ =
              ⟪lam k • g k, x₀ - xStar⟫_ℝ - lam k * γ k * ⟪g k, s k⟫_ℝ := by
        intro k _
        rw [hx k, show x₀ - γ k • s k - xStar = (x₀ - xStar) - γ k • s k by abel,
          inner_sub_right, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
        ring
      rw [sum_congr rfl hterm, sum_sub_distrib]
    have hcs : ⟪s (n + 1), x₀ - xStar⟫_ℝ ≤ ‖x₀ - xStar‖ * ‖s (n + 1)‖ := by
      rw [real_inner_comm]
      exact real_inner_le_norm (x₀ - xStar) (s (n + 1))
    linarith

/-- **Direction norm bound under `hyperGradCand`**: if `hyperGradCand s g γ lam n ≤ dNext` with
`0 < dNext`, `0 < γ (n + 1)`, and nonincreasing nonnegative stepsizes `γ`, then `‖s (n + 1)‖` obeys
the same upper bound as under `distCand`. -/
theorem norm_direction_succ_le_of_hyperGradCand {s g : ℕ → E} {γ lam : ℕ → ℝ} {dNext : ℝ}
    (n : ℕ) (hdPos : 0 < dNext) (hγPos : 0 < γ (n + 1)) (hγNonneg : ∀ k ≤ n, 0 ≤ γ k)
    (hs0 : s 0 = 0) (hs : ∀ k, s (k + 1) = s k + lam k • g k)
    (hγ : ∀ k, γ (k + 1) ≤ γ k)
    (hdCand : hyperGradCand s g γ lam n ≤ dNext) :
    ‖s (n + 1)‖ ≤
      2 * dNext / γ (n + 1) +
        (∑ k ∈ range (n + 1), γ k * lam k ^ 2 * ‖g k‖ ^ 2) / (2 * dNext) :=
  norm_direction_succ_le n hdPos hγPos hγNonneg
    ((distCand_le_hyperGradCand hs0 hs hγ n).trans hdCand)

/-- Internal state tuple for Dual Averaging with hyper-gradient D-Adaptation. -/
private structure DAOpt2State (E : Type*) where
  x : E
  s : E
  d : ℝ
  gamma : ℝ
  sumGradSq : ℝ
  sumHyperGrad : ℝ

private noncomputable def daOpt2Rec (g : E → E) (x₀ : E) (d₀ : ℝ) : ℕ → DAOpt2State E
  | 0 =>
    let g₀ := g x₀
    let γ₀ := ‖g₀‖⁻¹
    ⟨x₀, 0, d₀, γ₀, ‖g₀‖ ^ 2, d₀ * γ₀ * ⟪g₀, (0 : E)⟫_ℝ⟩
  | k + 1 =>
    let st := daOpt2Rec g x₀ d₀ k
    let gₖ := g st.x
    let sNext := st.s + st.d • gₖ
    let γNext := (Real.sqrt st.sumGradSq)⁻¹
    let dHat := st.sumHyperGrad / ‖sNext‖
    let dNext := max st.d dHat
    let xNext := x₀ - γNext • sNext
    let gNext := g xNext
    ⟨xNext, sNext, dNext, γNext, st.sumGradSq + ‖gNext‖ ^ 2,
      st.sumHyperGrad + dNext * γNext * ⟪gNext, sNext⟫_ℝ⟩

private lemma daOpt2Rec_zero (g : E → E) (x₀ : E) (d₀ : ℝ) :
    daOpt2Rec g x₀ d₀ 0 =
      let g₀ := g x₀
      let γ₀ := ‖g₀‖⁻¹
      ⟨x₀, 0, d₀, γ₀, ‖g₀‖ ^ 2, d₀ * γ₀ * ⟪g₀, (0 : E)⟫_ℝ⟩ := rfl

private lemma daOpt2Rec_succ (g : E → E) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    daOpt2Rec g x₀ d₀ (k + 1) =
      let st := daOpt2Rec g x₀ d₀ k
      let gₖ := g st.x
      let sNext := st.s + st.d • gₖ
      let γNext := (Real.sqrt st.sumGradSq)⁻¹
      let dHat := st.sumHyperGrad / ‖sNext‖
      let dNext := max st.d dHat
      let xNext := x₀ - γNext • sNext
      let gNext := g xNext
      ⟨xNext, sNext, dNext, γNext, st.sumGradSq + ‖gNext‖ ^ 2,
        st.sumHyperGrad + dNext * γNext * ⟪gNext, sNext⟫_ℝ⟩ := rfl

private lemma daOpt2Rec_sumGradSq (g : E → E) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    (daOpt2Rec g x₀ d₀ k).sumGradSq =
      ∑ i ∈ range (k + 1), ‖g (daOpt2Rec g x₀ d₀ i).x‖ ^ 2 := by
  induction k with
  | zero => simp [daOpt2Rec_zero]
  | succ m ih =>
    change (daOpt2Rec g x₀ d₀ m).sumGradSq + ‖g (daOpt2Rec g x₀ d₀ (m + 1)).x‖ ^ 2 = _
    rw [ih, sum_range_succ (n := m + 1)]

private lemma daOpt2Rec_sumHyperGrad (g : E → E) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    (daOpt2Rec g x₀ d₀ k).sumHyperGrad =
      ∑ i ∈ range (k + 1),
        (daOpt2Rec g x₀ d₀ i).d * (daOpt2Rec g x₀ d₀ i).gamma *
          ⟪g (daOpt2Rec g x₀ d₀ i).x, (daOpt2Rec g x₀ d₀ i).s⟫_ℝ := by
  induction k with
  | zero => simp [daOpt2Rec_zero]
  | succ m ih =>
    change (daOpt2Rec g x₀ d₀ m).sumHyperGrad +
      (daOpt2Rec g x₀ d₀ (m + 1)).d * (daOpt2Rec g x₀ d₀ (m + 1)).gamma *
        ⟪g (daOpt2Rec g x₀ d₀ (m + 1)).x, (daOpt2Rec g x₀ d₀ (m + 1)).s⟫_ℝ = _
    rw [ih, sum_range_succ (n := m + 1)]

/-- Iterate `x_k` of Dual Averaging with hyper-gradient D-Adaptation. -/
noncomputable def daOpt2Iterate (g : E → E) (x₀ : E) (d₀ : ℝ) (k : ℕ) : E :=
  (daOpt2Rec g x₀ d₀ k).x

/-- Subgradient `g_k = g (x_k)` evaluated along Dual Averaging with hyper-gradient D-Adaptation. -/
noncomputable def daOpt2Grad (g : E → E) (x₀ : E) (d₀ : ℝ) (k : ℕ) : E :=
  g (daOpt2Iterate g x₀ d₀ k)

/-- Accumulated direction `s_k` of Dual Averaging with hyper-gradient D-Adaptation. -/
noncomputable def daOpt2Dir (g : E → E) (x₀ : E) (d₀ : ℝ) (k : ℕ) : E :=
  (daOpt2Rec g x₀ d₀ k).s

/-- AdaGrad-Norm stepsize `γ_k` of Dual Averaging with hyper-gradient D-Adaptation. -/
noncomputable def daOpt2StepSize (g : E → E) (x₀ : E) (d₀ : ℝ) (k : ℕ) : ℝ :=
  (daOpt2Rec g x₀ d₀ k).gamma

/-- Distance lower-bound estimate `d_k` of Dual Averaging with hyper-gradient D-Adaptation. -/
noncomputable def daOpt2DistBound (g : E → E) (x₀ : E) (d₀ : ℝ) (k : ℕ) : ℝ :=
  (daOpt2Rec g x₀ d₀ k).d

/-- Hyper-gradient distance candidate `\widetilde{d}_{k+1}` of Dual Averaging with hyper-gradient
D-Adaptation. -/
noncomputable def daOpt2DistCand (g : E → E) (x₀ : E) (d₀ : ℝ) (k : ℕ) : ℝ :=
  hyperGradCand (daOpt2Dir g x₀ d₀) (daOpt2Grad g x₀ d₀)
    (daOpt2StepSize g x₀ d₀) (daOpt2DistBound g x₀ d₀) k

/-- Weighted average iterate `xHat_n` returned by Dual Averaging with hyper-gradient
D-Adaptation. -/
noncomputable def daOpt2AvgIterate (g : E → E) (x₀ : E) (d₀ : ℝ) (n : ℕ) : E :=
  by
    classical
    exact if g x₀ = 0 then x₀
    else (∑ k ∈ range (n + 1), daOpt2DistBound g x₀ d₀ k)⁻¹ •
      ∑ k ∈ range (n + 1), daOpt2DistBound g x₀ d₀ k • daOpt2Iterate g x₀ d₀ k

/-- Definitional unfolding of `daOpt2Grad`. -/
theorem daOpt2Grad_def (g : E → E) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    daOpt2Grad g x₀ d₀ k = g (daOpt2Iterate g x₀ d₀ k) := by
  rw [daOpt2Grad]

/-- Definitional unfolding of `daOpt2DistCand`. -/
theorem daOpt2DistCand_def (g : E → E) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    daOpt2DistCand g x₀ d₀ k =
      hyperGradCand (daOpt2Dir g x₀ d₀) (daOpt2Grad g x₀ d₀)
        (daOpt2StepSize g x₀ d₀) (daOpt2DistBound g x₀ d₀) k := by
  rw [daOpt2DistCand]

/-- Definitional unfolding of `daOpt2AvgIterate`. -/
theorem daOpt2AvgIterate_def (g : E → E) (x₀ : E) (d₀ : ℝ) (n : ℕ) :
    daOpt2AvgIterate g x₀ d₀ n =
      by
        classical
        exact if g x₀ = 0 then x₀
        else (∑ k ∈ range (n + 1), daOpt2DistBound g x₀ d₀ k)⁻¹ •
          ∑ k ∈ range (n + 1), daOpt2DistBound g x₀ d₀ k • daOpt2Iterate g x₀ d₀ k := by
  rw [daOpt2AvgIterate]

/-- Initial direction `daOpt2Dir g x₀ d₀ 0 = 0`. -/
@[simp]
theorem daOpt2Dir_zero (g : E → E) (x₀ : E) (d₀ : ℝ) : daOpt2Dir g x₀ d₀ 0 = 0 := by
  rw [daOpt2Dir, daOpt2Rec_zero]

/-- Direction update `daOpt2Dir (k + 1) = daOpt2Dir k + daOpt2DistBound k • daOpt2Grad k`. -/
@[simp]
theorem daOpt2Dir_succ (g : E → E) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    daOpt2Dir g x₀ d₀ (k + 1) =
      daOpt2Dir g x₀ d₀ k + daOpt2DistBound g x₀ d₀ k • daOpt2Grad g x₀ d₀ k := by
  rw [daOpt2Dir, daOpt2Rec_succ]
  rfl

/-- Initial iterate `daOpt2Iterate g x₀ d₀ 0 = x₀`. -/
@[simp]
theorem daOpt2Iterate_zero (g : E → E) (x₀ : E) (d₀ : ℝ) : daOpt2Iterate g x₀ d₀ 0 = x₀ := by
  rw [daOpt2Iterate, daOpt2Rec_zero]

/-- Initial stepsize `daOpt2StepSize g x₀ d₀ 0 = ‖g x₀‖⁻¹`. -/
@[simp]
theorem daOpt2StepSize_zero (g : E → E) (x₀ : E) (d₀ : ℝ) :
    daOpt2StepSize g x₀ d₀ 0 = ‖g x₀‖⁻¹ := by
  simp [daOpt2StepSize, daOpt2Rec_zero]

/-- Subsequent stepsizes `daOpt2StepSize (k + 1) = (√(∑ i ≤ k, ‖daOpt2Grad i‖ ^ 2))⁻¹`. -/
@[simp]
theorem daOpt2StepSize_succ (g : E → E) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    daOpt2StepSize g x₀ d₀ (k + 1) =
      (Real.sqrt (∑ i ∈ range (k + 1), ‖daOpt2Grad g x₀ d₀ i‖ ^ 2))⁻¹ := by
  rw [daOpt2StepSize, daOpt2Rec_succ]
  simp [daOpt2Rec_sumGradSq, daOpt2Grad, daOpt2Iterate]

/-- Iterate update `daOpt2Iterate (k + 1) = x₀ - daOpt2StepSize (k + 1) • daOpt2Dir (k + 1)`. -/
@[simp]
theorem daOpt2Iterate_succ (g : E → E) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    daOpt2Iterate g x₀ d₀ (k + 1) =
      x₀ - daOpt2StepSize g x₀ d₀ (k + 1) • daOpt2Dir g x₀ d₀ (k + 1) := by
  rw [daOpt2Iterate, daOpt2StepSize, daOpt2Dir, daOpt2Rec_succ]

/-- Uniform dual-averaging representation `daOpt2Iterate k = x₀ - daOpt2StepSize k • daOpt2Dir k`
for all `k : ℕ`. -/
theorem daOpt2Iterate_eq (g : E → E) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    daOpt2Iterate g x₀ d₀ k = x₀ - daOpt2StepSize g x₀ d₀ k • daOpt2Dir g x₀ d₀ k := by
  cases k with
  | zero => simp
  | succ m => simp

/-- Initial distance bound `daOpt2DistBound g x₀ d₀ 0 = d₀`. -/
@[simp]
theorem daOpt2DistBound_zero (g : E → E) (x₀ : E) (d₀ : ℝ) :
    daOpt2DistBound g x₀ d₀ 0 = d₀ := by
  rw [daOpt2DistBound, daOpt2Rec_zero]

/-- Distance lower-bound update
`daOpt2DistBound (k + 1) = max (daOpt2DistBound k) (daOpt2DistCand k)`. -/
@[simp]
theorem daOpt2DistBound_succ (g : E → E) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    daOpt2DistBound g x₀ d₀ (k + 1) =
      max (daOpt2DistBound g x₀ d₀ k) (daOpt2DistCand g x₀ d₀ k) := by
  rw [daOpt2DistBound, daOpt2Rec_succ]
  simp [daOpt2DistCand_def, hyperGradCand_def, daOpt2Rec_sumHyperGrad, daOpt2StepSize, daOpt2Dir,
    daOpt2Grad, daOpt2Iterate]
  rfl

/-- Monotonicity of `daOpt2DistBound`. -/
theorem daOpt2DistBound_mono (g : E → E) (x₀ : E) (d₀ : ℝ) :
    Monotone (daOpt2DistBound g x₀ d₀) :=
  monotone_nat_of_le_succ fun k ↦ by rw [daOpt2DistBound_succ]; exact le_max_left _ _

/-- Strict positivity of `daOpt2DistBound` whenever `0 < d₀`. -/
theorem daOpt2DistBound_pos (g : E → E) (x₀ : E) {d₀ : ℝ} (hd₀ : 0 < d₀) (k : ℕ) :
    0 < daOpt2DistBound g x₀ d₀ k :=
  lt_of_lt_of_le hd₀ (daOpt2DistBound_mono g x₀ d₀ (Nat.zero_le k))

private lemma daOpt2StepSize_nonneg (g : E → E) (x₀ : E) (d₀ : ℝ) (k : ℕ) :
    0 ≤ daOpt2StepSize g x₀ d₀ k := by
  cases k with
  | zero => rw [daOpt2StepSize_zero]; positivity
  | succ m => rw [daOpt2StepSize_succ]; positivity

private lemma daOpt2StepSize_pos (g : E → E) (x₀ : E) (d₀ : ℝ) (hg₀ : g x₀ ≠ 0) (k : ℕ) :
    0 < daOpt2StepSize g x₀ d₀ k := by
  have hg₀_pos : 0 < ‖g x₀‖ := norm_pos_iff.mpr hg₀
  cases k with
  | zero => rw [daOpt2StepSize_zero]; exact inv_pos.mpr hg₀_pos
  | succ m =>
    rw [daOpt2StepSize_succ]
    refine inv_pos.mpr (Real.sqrt_pos.mpr ?_)
    have h0_mem : 0 ∈ range (m + 1) := mem_range.mpr (Nat.zero_lt_succ m)
    have h0_le :
        ‖daOpt2Grad g x₀ d₀ 0‖ ^ 2 ≤ ∑ i ∈ range (m + 1), ‖daOpt2Grad g x₀ d₀ i‖ ^ 2 :=
      single_le_sum (f := fun i ↦ ‖daOpt2Grad g x₀ d₀ i‖ ^ 2) (fun i _ ↦ sq_nonneg _) h0_mem
    have h0_eq : daOpt2Grad g x₀ d₀ 0 = g x₀ := by simp [daOpt2Grad_def]
    rw [h0_eq] at h0_le
    nlinarith

private lemma daOpt2StepSize_anti (g : E → E) (x₀ : E) (d₀ : ℝ) (hg₀ : g x₀ ≠ 0) (k : ℕ) :
    daOpt2StepSize g x₀ d₀ (k + 1) ≤ daOpt2StepSize g x₀ d₀ k := by
  cases k with
  | zero =>
    rw [daOpt2StepSize_succ, daOpt2StepSize_zero]
    simp [daOpt2Grad_def, Real.sqrt_sq (norm_nonneg (g x₀))]
  | succ m =>
    rw [daOpt2StepSize_succ, daOpt2StepSize_succ]
    have hpos : 0 < Real.sqrt (∑ i ∈ range (m + 1), ‖daOpt2Grad g x₀ d₀ i‖ ^ 2) :=
      inv_pos.mp (by simpa [daOpt2StepSize_succ] using daOpt2StepSize_pos g x₀ d₀ hg₀ (m + 1))
    refine inv_anti₀ hpos (Real.sqrt_le_sqrt ?_)
    rw [sum_range_succ (f := fun i ↦ ‖daOpt2Grad g x₀ d₀ i‖ ^ 2) (m + 1)]
    linarith [sq_nonneg ‖daOpt2Grad g x₀ d₀ (m + 1)‖]

/-- **Direction norm bound for Dual Averaging with hyper-gradient D-Adaptation**: whenever
`g x₀ ≠ 0` and `0 < d₀`,
`‖s_{n+1}‖ ≤ 2 * d_{n+1} / γ_{n+1} + (∑ k ≤ n, γ_k * d_k ^ 2 * ‖g_k‖ ^ 2) / (2 * d_{n+1})`. -/
theorem norm_daOpt2Dir_succ_le {g : E → E} {x₀ : E} {d₀ : ℝ}
    (hg₀ : g x₀ ≠ 0) (hd₀ : 0 < d₀) (n : ℕ) :
    ‖daOpt2Dir g x₀ d₀ (n + 1)‖ ≤
      2 * daOpt2DistBound g x₀ d₀ (n + 1) / daOpt2StepSize g x₀ d₀ (n + 1) +
        (∑ k ∈ range (n + 1),
          daOpt2StepSize g x₀ d₀ k * daOpt2DistBound g x₀ d₀ k ^ 2 *
            ‖daOpt2Grad g x₀ d₀ k‖ ^ 2) /
          (2 * daOpt2DistBound g x₀ d₀ (n + 1)) :=
  norm_direction_succ_le_of_hyperGradCand n
    (daOpt2DistBound_pos g x₀ hd₀ (n + 1))
    (daOpt2StepSize_pos g x₀ d₀ hg₀ (n + 1))
    (fun k _ ↦ daOpt2StepSize_nonneg g x₀ d₀ k)
    (daOpt2Dir_zero g x₀ d₀) (daOpt2Dir_succ g x₀ d₀)
    (daOpt2StepSize_anti g x₀ d₀ hg₀)
    (by rw [← daOpt2DistCand_def, daOpt2DistBound_succ]; exact le_max_right _ _)

private lemma sum_daOpt2StepSize_mul_norm_sq_le {g : E → E} {x₀ : E} {d₀ G : ℝ}
    (hg₀ : g x₀ ≠ 0) (hg : ∀ k, ‖daOpt2Grad g x₀ d₀ k‖ ≤ G) (n : ℕ) :
    ∑ k ∈ range (n + 1), daOpt2StepSize g x₀ d₀ k * ‖daOpt2Grad g x₀ d₀ k‖ ^ 2 ≤
      2 * Real.sqrt (∑ k ∈ range (n + 1), ‖daOpt2Grad g x₀ d₀ k‖ ^ 2) +
        2 * G ^ 2 / ‖g x₀‖ := by
  set a : ℕ → ℝ := fun k ↦ ‖daOpt2Grad g x₀ d₀ k‖ ^ 2
  set T : ℕ → ℝ := fun k ↦ ∑ i ∈ range (k + 1), a i
  have hg₀_pos : 0 < ‖g x₀‖ := norm_pos_iff.mpr hg₀
  have ha0 : a 0 = ‖g x₀‖ ^ 2 := by simp [a, daOpt2Grad_def]
  have ha_le : ∀ k, a k ≤ G ^ 2 := fun k ↦ by
    dsimp [a]
    nlinarith [norm_nonneg (daOpt2Grad g x₀ d₀ k), hg k]
  have hT0 : Real.sqrt (T 0) = ‖g x₀‖ := by
    simp [T, ha0, Real.sqrt_sq hg₀_pos.le]
  have hT_pos : ∀ k, 0 < T k := fun k ↦ by
    have h0 : a 0 ≤ T k :=
      single_le_sum (f := a) (fun i _ ↦ sq_nonneg _) (mem_range.mpr (Nat.zero_lt_succ k))
    rw [ha0] at h0
    nlinarith
  have hsqrtT_pos : ∀ k, 0 < Real.sqrt (T k) := fun k ↦ Real.sqrt_pos.mpr (hT_pos k)
  have hsplit :
      ∑ k ∈ range (n + 1), daOpt2StepSize g x₀ d₀ k * a k =
        (∑ k ∈ range (n + 1), a k / Real.sqrt (T k)) +
          ∑ k ∈ range n, a (k + 1) * ((Real.sqrt (T k))⁻¹ - (Real.sqrt (T (k + 1)))⁻¹) := by
    rw [sum_range_succ' (fun k ↦ daOpt2StepSize g x₀ d₀ k * a k) n]
    have hzero_term : daOpt2StepSize g x₀ d₀ 0 * a 0 = a 0 / Real.sqrt (T 0) := by
      rw [daOpt2StepSize_zero, hT0, inv_mul_eq_div]
    have hsucc_terms :
        ∑ k ∈ range n, daOpt2StepSize g x₀ d₀ (k + 1) * a (k + 1) =
          (∑ k ∈ range n, a (k + 1) / Real.sqrt (T (k + 1))) +
            ∑ k ∈ range n, a (k + 1) * ((Real.sqrt (T k))⁻¹ - (Real.sqrt (T (k + 1)))⁻¹) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [daOpt2StepSize_succ]
      change (Real.sqrt (T k))⁻¹ * a (k + 1) =
        a (k + 1) / Real.sqrt (T (k + 1)) +
          a (k + 1) * ((Real.sqrt (T k))⁻¹ - (Real.sqrt (T (k + 1)))⁻¹)
      ring
    rw [hzero_term, hsucc_terms,
      show (∑ k ∈ range n, a (k + 1) / Real.sqrt (T (k + 1))) +
          (∑ k ∈ range n, a (k + 1) * ((Real.sqrt (T k))⁻¹ - (Real.sqrt (T (k + 1)))⁻¹)) +
          a 0 / Real.sqrt (T 0) =
        ((∑ k ∈ range n, a (k + 1) / Real.sqrt (T (k + 1))) + a 0 / Real.sqrt (T 0)) +
          ∑ k ∈ range n, a (k + 1) * ((Real.sqrt (T k))⁻¹ - (Real.sqrt (T (k + 1)))⁻¹) by ring,
      ← sum_range_succ' (fun k ↦ a k / Real.sqrt (T k)) n]
  have hsum1 : ∑ k ∈ range (n + 1), a k / Real.sqrt (T k) ≤ 2 * Real.sqrt (T n) :=
    TauCeti.sum_div_sqrt_sum_le_two_sqrt (a := a) (n := n + 1) (fun i _ ↦ sq_nonneg _)
  have htel_eq :
      ∀ m, ∑ k ∈ range m, ((Real.sqrt (T k))⁻¹ - (Real.sqrt (T (k + 1)))⁻¹) =
        (Real.sqrt (T 0))⁻¹ - (Real.sqrt (T m))⁻¹ := by
    intro m
    induction m with
    | zero => simp
    | succ r ih => rw [sum_range_succ, ih]; ring
  have hsum2 :
      ∑ k ∈ range n, a (k + 1) * ((Real.sqrt (T k))⁻¹ - (Real.sqrt (T (k + 1)))⁻¹) ≤
        2 * G ^ 2 / ‖g x₀‖ := by
    have hle :
        ∑ k ∈ range n, a (k + 1) * ((Real.sqrt (T k))⁻¹ - (Real.sqrt (T (k + 1)))⁻¹) ≤
          ∑ k ∈ range n, G ^ 2 * ((Real.sqrt (T k))⁻¹ - (Real.sqrt (T (k + 1)))⁻¹) := by
      refine sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (ha_le (k + 1)) ?_
      have hT_mono : T k ≤ T (k + 1) := by
        dsimp [T]
        rw [sum_range_succ (n := k + 1)]
        linarith [sq_nonneg ‖daOpt2Grad g x₀ d₀ (k + 1)‖]
      exact sub_nonneg.mpr (inv_anti₀ (hsqrtT_pos k) (Real.sqrt_le_sqrt hT_mono))
    rw [← mul_sum, htel_eq n, hT0] at hle
    have hdrop : G ^ 2 * (‖g x₀‖⁻¹ - (Real.sqrt (T n))⁻¹) ≤ G ^ 2 / ‖g x₀‖ := by
      have hinv_nn : 0 ≤ (Real.sqrt (T n))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
      rw [div_eq_mul_inv]
      nlinarith [sq_nonneg G]
    have hdiv_nn : 0 ≤ G ^ 2 / ‖g x₀‖ := div_nonneg (sq_nonneg G) hg₀_pos.le
    rw [mul_div_assoc]
    linarith
  change ∑ k ∈ range (n + 1), daOpt2StepSize g x₀ d₀ k * a k ≤
    2 * Real.sqrt (T n) + 2 * G ^ 2 / ‖g x₀‖
  rw [hsplit]
  linarith

/-- **Initial distance lower bound for hyper-gradient D-Adaptation**: if `xStar` minimizes `f`,
`g` selects subgradients of `f`, and `0 < d₀ ≤ ‖x₀ - xStar‖`, then
`daOpt2DistBound g x₀ d₀ k ≤ ‖x₀ - xStar‖` for all `k`. -/
theorem daOpt2DistBound_le_dist {f : E → ℝ} {g : E → E} {x₀ xStar : E} {d₀ : ℝ}
    (hmin : IsMinOn f Set.univ xStar)
    (hg : ∀ x, g x ∈ Optimization.hilbertSubdiff f x)
    (hd₀_pos : 0 < d₀) (hd₀ : d₀ ≤ ‖x₀ - xStar‖) (k : ℕ) :
    daOpt2DistBound g x₀ d₀ k ≤ ‖x₀ - xStar‖ := by
  induction k with
  | zero => rw [daOpt2DistBound_zero]; exact hd₀
  | succ m ih =>
    rw [daOpt2DistBound_succ, daOpt2DistCand_def]
    refine max_le ih ?_
    exact hyperGradCand_le_dist hmin (daOpt2Dir_zero g x₀ d₀) (daOpt2Dir_succ g x₀ d₀)
      (daOpt2Iterate_eq g x₀ d₀) (fun j ↦ hg _)
      (fun j ↦ (daOpt2DistBound_pos g x₀ hd₀_pos j).le) m

/-- **Combined suboptimality bound for hyper-gradient D-Adaptation**:
`∑ k ≤ n, d_k * (f (x_k) - f xStar)
  ≤ 2 * D * d_{n+1} * √(∑ k ≤ n, ‖g_k‖ ^ 2) + D * d_{n+1} * ∑ k ≤ n, γ_k * ‖g_k‖ ^ 2`. -/
theorem sum_daOpt2DistBound_mul_suboptimality_le {f : E → ℝ} {g : E → E}
    {x₀ xStar : E} {d₀ : ℝ}
    (hmin : IsMinOn f Set.univ xStar)
    (hg : ∀ x, g x ∈ Optimization.hilbertSubdiff f x)
    (hg₀ : g x₀ ≠ 0) (hd₀_pos : 0 < d₀) (hd₀ : d₀ ≤ ‖x₀ - xStar‖) (n : ℕ) :
    ∑ k ∈ range (n + 1), daOpt2DistBound g x₀ d₀ k * (f (daOpt2Iterate g x₀ d₀ k) - f xStar) ≤
      2 * ‖x₀ - xStar‖ * daOpt2DistBound g x₀ d₀ (n + 1) *
          Real.sqrt (∑ k ∈ range (n + 1), ‖daOpt2Grad g x₀ d₀ k‖ ^ 2) +
        ‖x₀ - xStar‖ * daOpt2DistBound g x₀ d₀ (n + 1) *
          ∑ k ∈ range (n + 1), daOpt2StepSize g x₀ d₀ k * ‖daOpt2Grad g x₀ d₀ k‖ ^ 2 := by
  set d := daOpt2DistBound g x₀ d₀
  set γ := daOpt2StepSize g x₀ d₀
  set s := daOpt2Dir g x₀ d₀
  set gk := daOpt2Grad g x₀ d₀
  set D := ‖x₀ - xStar‖
  have hkey := weighted_suboptimality_le (f := f) (x₀ := x₀) (xStar := xStar)
    (daOpt2Dir_zero g x₀ d₀) (daOpt2Dir_succ g x₀ d₀) (daOpt2Iterate_eq g x₀ d₀)
    (fun j ↦ hg (daOpt2Iterate g x₀ d₀ j))
    (fun j ↦ (daOpt2DistBound_pos g x₀ hd₀_pos j).le)
    (daOpt2StepSize_anti g x₀ d₀ hg₀) n
  change ∑ k ∈ range (n + 1), d k * (f (daOpt2Iterate g x₀ d₀ k) - f xStar) ≤
    D * ‖s (n + 1)‖ + (∑ k ∈ range (n + 1), (γ k / 2) * d k ^ 2 * ‖gk k‖ ^ 2) -
      (γ (n + 1) / 2) * ‖s (n + 1)‖ ^ 2 at hkey
  have hs_nonneg : 0 ≤ (γ (n + 1) / 2) * ‖s (n + 1)‖ ^ 2 :=
    mul_nonneg (div_nonneg (daOpt2StepSize_nonneg g x₀ d₀ (n + 1)) (by norm_num)) (sq_nonneg _)
  have hdNext_pos : 0 < d (n + 1) := daOpt2DistBound_pos g x₀ hd₀_pos (n + 1)
  have hγNext_pos : 0 < γ (n + 1) := daOpt2StepSize_pos g x₀ d₀ hg₀ (n + 1)
  have hdCand_le : hyperGradCand s gk γ d n ≤ d (n + 1) := by
    have hsucc := daOpt2DistBound_succ g x₀ d₀ n
    rw [daOpt2DistCand_def] at hsucc
    change d (n + 1) = max (d n) (hyperGradCand s gk γ d n) at hsucc
    rw [hsucc]
    exact le_max_right _ _
  have hdir_bound := norm_direction_succ_le_of_hyperGradCand (s := s) (g := gk) (γ := γ)
    (lam := d) n hdNext_pos hγNext_pos (fun k _ ↦ daOpt2StepSize_nonneg g x₀ d₀ k)
    (daOpt2Dir_zero g x₀ d₀) (daOpt2Dir_succ g x₀ d₀) (daOpt2StepSize_anti g x₀ d₀ hg₀) hdCand_le
  have hD_nonneg : 0 ≤ D := norm_nonneg _
  have hd_le_D : d (n + 1) ≤ D := daOpt2DistBound_le_dist hmin hg hd₀_pos hd₀ (n + 1)
  have hsum_sq_le :
      ∑ k ∈ range (n + 1), γ k * d k ^ 2 * ‖gk k‖ ^ 2 ≤
        d (n + 1) ^ 2 * ∑ k ∈ range (n + 1), γ k * ‖gk k‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun k hk ↦ ?_
    have hk_le : d k ≤ d (n + 1) :=
      daOpt2DistBound_mono g x₀ d₀ (Nat.le_of_lt (mem_range.mp hk))
    have hdk_sq : d k ^ 2 ≤ d (n + 1) ^ 2 := by
      nlinarith [(daOpt2DistBound_pos g x₀ hd₀_pos k).le]
    have hγg_nn : 0 ≤ γ k * ‖gk k‖ ^ 2 :=
      mul_nonneg (daOpt2StepSize_nonneg g x₀ d₀ k) (sq_nonneg _)
    calc γ k * d k ^ 2 * ‖gk k‖ ^ 2
        = d k ^ 2 * (γ k * ‖gk k‖ ^ 2) := by ring
      _ ≤ d (n + 1) ^ 2 * (γ k * ‖gk k‖ ^ 2) := mul_le_mul_of_nonneg_right hdk_sq hγg_nn
  have hinv_γ : 1 / γ (n + 1) = Real.sqrt (∑ k ∈ range (n + 1), ‖gk k‖ ^ 2) := by
    change 1 / daOpt2StepSize g x₀ d₀ (n + 1) =
      Real.sqrt (∑ k ∈ range (n + 1), ‖daOpt2Grad g x₀ d₀ k‖ ^ 2)
    rw [daOpt2StepSize_succ]
    simp
  have hterm1 :
      D * (2 * d (n + 1) / γ (n + 1)) =
        2 * D * d (n + 1) * Real.sqrt (∑ k ∈ range (n + 1), ‖gk k‖ ^ 2) := by
    rw [show 2 * d (n + 1) / γ (n + 1) = 2 * d (n + 1) * (1 / γ (n + 1)) by ring, hinv_γ]
    ring
  have hterm2 :
      D * ((∑ k ∈ range (n + 1), γ k * d k ^ 2 * ‖gk k‖ ^ 2) / (2 * d (n + 1))) ≤
        (1 / 2 : ℝ) * D * d (n + 1) * ∑ k ∈ range (n + 1), γ k * ‖gk k‖ ^ 2 := by
    have h1 :
        (∑ k ∈ range (n + 1), γ k * d k ^ 2 * ‖gk k‖ ^ 2) / (2 * d (n + 1)) ≤
          (d (n + 1) ^ 2 * ∑ k ∈ range (n + 1), γ k * ‖gk k‖ ^ 2) / (2 * d (n + 1)) :=
      div_le_div_of_nonneg_right hsum_sq_le (by linarith)
    have h2 :
        (d (n + 1) ^ 2 * ∑ k ∈ range (n + 1), γ k * ‖gk k‖ ^ 2) / (2 * d (n + 1)) =
          (1 / 2 : ℝ) * d (n + 1) * ∑ k ∈ range (n + 1), γ k * ‖gk k‖ ^ 2 := by
      field_simp [hdNext_pos.ne']
    have h3 := mul_le_mul_of_nonneg_left (h1.trans_eq h2) hD_nonneg
    linarith
  have hterm3 :
      ∑ k ∈ range (n + 1), (γ k / 2) * d k ^ 2 * ‖gk k‖ ^ 2 ≤
        (1 / 2 : ℝ) * D * d (n + 1) * ∑ k ∈ range (n + 1), γ k * ‖gk k‖ ^ 2 := by
    have hrew :
        ∑ k ∈ range (n + 1), (γ k / 2) * d k ^ 2 * ‖gk k‖ ^ 2 =
          (1 / 2 : ℝ) * ∑ k ∈ range (n + 1), γ k * d k ^ 2 * ‖gk k‖ ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun k _ ↦ by ring
    rw [hrew]
    have hsum_nn : 0 ≤ ∑ k ∈ range (n + 1), γ k * ‖gk k‖ ^ 2 :=
      sum_nonneg fun k _ ↦ mul_nonneg (daOpt2StepSize_nonneg g x₀ d₀ k) (sq_nonneg _)
    have h4 :
        d (n + 1) ^ 2 * ∑ k ∈ range (n + 1), γ k * ‖gk k‖ ^ 2 ≤
          D * d (n + 1) * ∑ k ∈ range (n + 1), γ k * ‖gk k‖ ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd_le_D hdNext_pos.le) hsum_nn
    linarith
  have hDdir := mul_le_mul_of_nonneg_left hdir_bound hD_nonneg
  rw [mul_add, hterm1] at hDdir
  linarith

/-- **Asymptotic convergence of Dual Averaging with hyper-gradient D-Adaptation**: the
hyper-gradient candidate variant (`daOpt2AvgIterate`) achieves the same
`O(‖x₀ - xStar‖ * G / √(n + 1))` asymptotic convergence rate as `daAvgIterate`. -/
theorem daOpt2AvgIterate_suboptimality_isBigO {f : E → ℝ} {G : ℝ≥0} {g : E → E}
    {x₀ xStar : E} {d₀ : ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hlip : LipschitzWith G f)
    (hmin : IsMinOn f Set.univ xStar)
    (hg : ∀ x, g x ∈ Optimization.hilbertSubdiff f x)
    (hd₀_pos : 0 < d₀) (hd₀ : d₀ ≤ ‖x₀ - xStar‖) :
    (fun n : ℕ ↦ f (daOpt2AvgIterate g x₀ d₀ n) - f xStar) =O[Filter.atTop]
      (fun n : ℕ ↦ ‖x₀ - xStar‖ * (G : ℝ) / Real.sqrt ((n : ℝ) + 1)) := by
  by_cases hg₀ : g x₀ = 0
  · refine Asymptotics.IsBigO.of_bound 0 (Filter.Eventually.of_forall fun n ↦ ?_)
    have havg : daOpt2AvgIterate g x₀ d₀ n = x₀ := by
      rw [daOpt2AvgIterate_def]
      simp [hg₀]
    have hsub := Optimization.mem_hilbertSubdiff_iff.mp (hg x₀) xStar
    rw [hg₀, inner_zero_left, add_zero] at hsub
    have hlow := isMinOn_iff.mp hmin x₀ (Set.mem_univ x₀)
    have hzero : f (daOpt2AvgIterate g x₀ d₀ n) - f xStar = 0 := by
      rw [havg]
      linarith
    rw [hzero, norm_zero, zero_mul]
  · set d := daOpt2DistBound g x₀ d₀
    set D := ‖x₀ - xStar‖
    have hd0 : 0 < d 0 := by simpa [d] using hd₀_pos
    obtain ⟨nHat, _, htail⟩ := exists_tail_sum_ge_quarter_succ (daOpt2DistBound_mono g x₀ d₀) hd0
      (daOpt2DistBound_le_dist hmin hg hd₀_pos hd₀)
    have hg₀_pos : 0 < ‖g x₀‖ := norm_pos_iff.mpr hg₀
    have hG_nn : 0 ≤ (G : ℝ) := (G : ℝ≥0).coe_nonneg
    set C : ℝ := 16 + 8 * (G : ℝ) / ‖g x₀‖
    refine Asymptotics.IsBigO.of_bound C (eventually_atTop.mpr ⟨2 * nHat, fun n hn ↦ ?_⟩)
    have havg_eq :
        daOpt2AvgIterate g x₀ d₀ n =
          (∑ k ∈ range (n + 1), d k)⁻¹ •
            ∑ k ∈ range (n + 1), d k • daOpt2Iterate g x₀ d₀ k := by
      rw [daOpt2AvgIterate_def]
      simp [hg₀, d]
    have hd_pos : ∀ k, 0 < d k := daOpt2DistBound_pos g x₀ hd₀_pos
    have hdNext_pos : 0 < d (n + 1) := hd_pos (n + 1)
    have hn1_pos : 0 < (n : ℝ) + 1 := by positivity
    have hlow_pos : 0 < (1 / 4 : ℝ) * ((n : ℝ) + 1) * d (n + 1) := by positivity
    have hsum_d_ge : (1 / 4 : ℝ) * ((n : ℝ) + 1) * d (n + 1) ≤ ∑ k ∈ range (n + 1), d k :=
      htail n hn
    have hsum_d_pos : 0 < ∑ k ∈ range (n + 1), d k := lt_of_lt_of_le hlow_pos hsum_d_ge
    have hjensen :
        f (daOpt2AvgIterate g x₀ d₀ n) - f xStar ≤
          (∑ k ∈ range (n + 1), d k)⁻¹ *
            ∑ k ∈ range (n + 1), d k * (f (daOpt2Iterate g x₀ d₀ k) - f xStar) := by
      rw [havg_eq]
      exact f_weightedAvg_sub_le hf (fun k _ ↦ (hd_pos k).le) hsum_d_pos
    have hput := sum_daOpt2DistBound_mul_suboptimality_le hmin hg hg₀ hd₀_pos hd₀ n
    have hg_norm : ∀ k, ‖daOpt2Grad g x₀ d₀ k‖ ≤ (G : ℝ) := fun k ↦ by
      rw [daOpt2Grad_def]
      exact norm_subgrad_le_of_lipschitzWith hlip (hg _)
    have hgrad_sum := sum_daOpt2StepSize_mul_norm_sq_le (d₀ := d₀) hg₀ hg_norm n
    have hsqrt_le :
        Real.sqrt (∑ k ∈ range (n + 1), ‖daOpt2Grad g x₀ d₀ k‖ ^ 2) ≤
          Real.sqrt ((n : ℝ) + 1) * (G : ℝ) := by
      have hsq_sum :
          ∑ k ∈ range (n + 1), ‖daOpt2Grad g x₀ d₀ k‖ ^ 2 ≤ ((n : ℝ) + 1) * (G : ℝ) ^ 2 := by
        have hle :
            ∑ k ∈ range (n + 1), ‖daOpt2Grad g x₀ d₀ k‖ ^ 2 ≤
              ∑ _k ∈ range (n + 1), (G : ℝ) ^ 2 :=
          sum_le_sum fun k _ ↦ by nlinarith [norm_nonneg (daOpt2Grad g x₀ d₀ k), hg_norm k]
        rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hle
        exact hle
      calc Real.sqrt (∑ k ∈ range (n + 1), ‖daOpt2Grad g x₀ d₀ k‖ ^ 2)
          ≤ Real.sqrt (((n : ℝ) + 1) * (G : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq_sum
        _ = Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((G : ℝ) ^ 2) := Real.sqrt_mul hn1_pos.le _
        _ = Real.sqrt ((n : ℝ) + 1) * (G : ℝ) := by rw [Real.sqrt_sq hG_nn]
    have hD_nn : 0 ≤ D := norm_nonneg _
    have hDd_nn : 0 ≤ D * d (n + 1) := mul_nonneg hD_nn hdNext_pos.le
    have hnum_le :
        ∑ k ∈ range (n + 1), d k * (f (daOpt2Iterate g x₀ d₀ k) - f xStar) ≤
          d (n + 1) *
            (4 * D * (G : ℝ) * Real.sqrt ((n : ℝ) + 1) + 2 * D * (G : ℝ) ^ 2 / ‖g x₀‖) := by
      calc ∑ k ∈ range (n + 1), d k * (f (daOpt2Iterate g x₀ d₀ k) - f xStar)
          ≤ 2 * D * d (n + 1) * Real.sqrt (∑ k ∈ range (n + 1), ‖daOpt2Grad g x₀ d₀ k‖ ^ 2) +
              D * d (n + 1) *
                ∑ k ∈ range (n + 1), daOpt2StepSize g x₀ d₀ k * ‖daOpt2Grad g x₀ d₀ k‖ ^ 2 := hput
        _ ≤ 2 * D * d (n + 1) * (Real.sqrt ((n : ℝ) + 1) * (G : ℝ)) +
              D * d (n + 1) *
                (2 * Real.sqrt (∑ k ∈ range (n + 1), ‖daOpt2Grad g x₀ d₀ k‖ ^ 2) +
                  2 * (G : ℝ) ^ 2 / ‖g x₀‖) :=
            add_le_add (mul_le_mul_of_nonneg_left hsqrt_le (by positivity))
              (mul_le_mul_of_nonneg_left hgrad_sum hDd_nn)
        _ ≤ 2 * D * d (n + 1) * (Real.sqrt ((n : ℝ) + 1) * (G : ℝ)) +
              D * d (n + 1) *
                (2 * (Real.sqrt ((n : ℝ) + 1) * (G : ℝ)) + 2 * (G : ℝ) ^ 2 / ‖g x₀‖) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) hDd_nn)
        _ = d (n + 1) *
              (4 * D * (G : ℝ) * Real.sqrt ((n : ℝ) + 1) + 2 * D * (G : ℝ) ^ 2 / ‖g x₀‖) := by
            ring
    have hrhs_num_nn :
        0 ≤ d (n + 1) *
          (4 * D * (G : ℝ) * Real.sqrt ((n : ℝ) + 1) + 2 * D * (G : ℝ) ^ 2 / ‖g x₀‖) := by
      positivity
    have hinv_le :
        (∑ k ∈ range (n + 1), d k)⁻¹ ≤ (((1 / 4 : ℝ) * ((n : ℝ) + 1) * d (n + 1)))⁻¹ :=
      inv_anti₀ hlow_pos hsum_d_ge
    have hdiv_step :
        f (daOpt2AvgIterate g x₀ d₀ n) - f xStar ≤
          (((1 / 4 : ℝ) * ((n : ℝ) + 1) * d (n + 1)))⁻¹ *
            (d (n + 1) *
              (4 * D * (G : ℝ) * Real.sqrt ((n : ℝ) + 1) + 2 * D * (G : ℝ) ^ 2 / ‖g x₀‖)) := by
      refine hjensen.trans ?_
      calc (∑ k ∈ range (n + 1), d k)⁻¹ *
              ∑ k ∈ range (n + 1), d k * (f (daOpt2Iterate g x₀ d₀ k) - f xStar)
          ≤ (∑ k ∈ range (n + 1), d k)⁻¹ *
              (d (n + 1) *
                (4 * D * (G : ℝ) * Real.sqrt ((n : ℝ) + 1) + 2 * D * (G : ℝ) ^ 2 / ‖g x₀‖)) :=
            mul_le_mul_of_nonneg_left hnum_le (inv_nonneg.mpr hsum_d_pos.le)
        _ ≤ (((1 / 4 : ℝ) * ((n : ℝ) + 1) * d (n + 1)))⁻¹ *
              (d (n + 1) *
                (4 * D * (G : ℝ) * Real.sqrt ((n : ℝ) + 1) + 2 * D * (G : ℝ) ^ 2 / ‖g x₀‖)) :=
            mul_le_mul_of_nonneg_right hinv_le hrhs_num_nn
    have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr hn1_pos
    have hsimp :
        (((1 / 4 : ℝ) * ((n : ℝ) + 1) * d (n + 1)))⁻¹ *
            (d (n + 1) *
              (4 * D * (G : ℝ) * Real.sqrt ((n : ℝ) + 1) + 2 * D * (G : ℝ) ^ 2 / ‖g x₀‖)) =
          16 * D * (G : ℝ) / Real.sqrt ((n : ℝ) + 1) +
            8 * D * (G : ℝ) ^ 2 / (((n : ℝ) + 1) * ‖g x₀‖) := by
      have hsq : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt hn1_pos.le
      field_simp [hdNext_pos.ne', hn1_pos.ne', hsqrt_pos.ne', hg₀_pos.ne']
      linear_combination 16 * D * (G : ℝ) * ‖g x₀‖ * hsq
    rw [hsimp] at hdiv_step
    have hn1_ge_one : 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hsqrt_le_n1 : Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
      have h1 : 1 ≤ Real.sqrt ((n : ℝ) + 1) :=
        Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt hn1_ge_one)
      calc Real.sqrt ((n : ℝ) + 1)
          = 1 * Real.sqrt ((n : ℝ) + 1) := (one_mul _).symm
        _ ≤ Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right h1 hsqrt_pos.le
        _ = (n : ℝ) + 1 := Real.mul_self_sqrt hn1_pos.le
    have hterm2_le :
        8 * D * (G : ℝ) ^ 2 / (((n : ℝ) + 1) * ‖g x₀‖) ≤
          (8 * (G : ℝ) / ‖g x₀‖) * (D * (G : ℝ) / Real.sqrt ((n : ℝ) + 1)) := by
      have hinv : ((n : ℝ) + 1)⁻¹ ≤ (Real.sqrt ((n : ℝ) + 1))⁻¹ :=
        inv_anti₀ hsqrt_pos hsqrt_le_n1
      have hfac_nn : 0 ≤ 8 * D * (G : ℝ) ^ 2 / ‖g x₀‖ := by positivity
      calc 8 * D * (G : ℝ) ^ 2 / (((n : ℝ) + 1) * ‖g x₀‖)
          = (8 * D * (G : ℝ) ^ 2 / ‖g x₀‖) * ((n : ℝ) + 1)⁻¹ := by
              field_simp [hn1_pos.ne', hg₀_pos.ne']
        _ ≤ (8 * D * (G : ℝ) ^ 2 / ‖g x₀‖) * (Real.sqrt ((n : ℝ) + 1))⁻¹ :=
              mul_le_mul_of_nonneg_left hinv hfac_nn
        _ = (8 * (G : ℝ) / ‖g x₀‖) * (D * (G : ℝ) / Real.sqrt ((n : ℝ) + 1)) := by
              field_simp [hsqrt_pos.ne', hg₀_pos.ne']
    have hsub_nn : 0 ≤ f (daOpt2AvgIterate g x₀ d₀ n) - f xStar :=
      sub_nonneg.mpr (isMinOn_iff.mp hmin (daOpt2AvgIterate g x₀ d₀ n) (Set.mem_univ _))
    have hrate_nn : 0 ≤ D * (G : ℝ) / Real.sqrt ((n : ℝ) + 1) := by positivity
    rw [Real.norm_of_nonneg hsub_nn, Real.norm_of_nonneg hrate_nn]
    have hC_dist :
        C * (D * (G : ℝ) / Real.sqrt ((n : ℝ) + 1)) =
          16 * D * (G : ℝ) / Real.sqrt ((n : ℝ) + 1) +
            (8 * (G : ℝ) / ‖g x₀‖) * (D * (G : ℝ) / Real.sqrt ((n : ℝ) + 1)) := by
      dsimp [C]
      ring
    linarith

end HyperGradientVariant

end Papers.arxiv_2301_07733
