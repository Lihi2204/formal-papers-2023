module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatoly Serdyuk, Tetiana Stepaniuk,
   "Uniform approximations by Fourier sums on the sets of convolutions of periodic functions of
   high smoothness", arXiv:2301.02017, https://arxiv.org/abs/2301.02017. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02017.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Tail Kernel Norms $I_n^{(1)}, I_n^{(2)}, I_n^{(3)}$ and Lemma `Lemma_norm`

This module proves summability consequences of $\sum_{k=1}^\infty k\psi(k) < \infty$ with
$\psi(k) \ge 0$ and establishes the two-sided estimates `\eqref{f11}` and Lemma `Lemma_norm`
(, `\eqref{Norm_asympt}`) for $I_n^{(1)} = \|\Psi_{\beta, n}\|_C$,
$I_n^{(2)} = \inf_{\lambda \in \mathbb{R}} \|\Psi_{\beta, n} - \lambda\|_C$, and
$I_n^{(3)} = \frac{1}{2}\|\Psi_{\beta, n}(\cdot + \pi/n) - \Psi_{\beta, n}(\cdot)\|_C$.

## Source correspondence

* `main.tex` (`arXiv:2301.02017`, ,
  , –, ).

## Formalization Notes

None (the evaluation point $t_0$ in line 733 of `main.tex` is a typographical slip for
$t_0 - \pi/n$, which yields line 745 and proves `lemma_norm`).
-/

namespace Papers.arxiv_2301_02017

noncomputable section

open Filter Metric Set
open scoped BigOperators Finset Real

public section

local instance instFactTwoPiPosKernelNorms : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Summability Helpers for Nonnegative Sequences -/

/-- If `∀ k ≥ 1, 0 ≤ ψ k` and `∑' k, k * ψ k` converges, then `ψ` is summable. -/
theorem summable_of_nat_mul_summable {ψ : ℕ → ℝ} (hnonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ ψ k)
    (hsum : Summable fun k : ℕ ↦ (k : ℝ) * ψ k) : Summable ψ := by
  have htail : Summable fun k : ℕ ↦ if 1 ≤ k then ψ k else 0 := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ by split_ifs with hk <;> [exact hnonneg k hk; exact le_rfl])
      (fun k ↦ ?_) hsum
    split_ifs with hk
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      calc ψ k = 1 * ψ k := (one_mul _).symm
        _ ≤ (k : ℝ) * ψ k := mul_le_mul_of_nonneg_right hk1 (hnonneg k hk)
    · have hk0 : k = 0 := by omega
      simp [hk0]
  have hfin : (fun k : ℕ ↦ ψ k - if 1 ≤ k then ψ k else 0) =
      fun k : ℕ ↦ if k = 0 then ψ 0 else 0 := by
    ext k
    by_cases hk : k = 0
    · simp [hk]
    · simp [hk, show 1 ≤ k by omega]
  have hdiff : Summable fun k : ℕ ↦ ψ k - if 1 ≤ k then ψ k else 0 := by
    rw [hfin]
    exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      simp only [Finset.mem_singleton] at hk; simp [hk]
  simpa using htail.add hdiff

/-- If `∀ k ≥ 1, 0 ≤ ψ k` and `∑' k, k * ψ k` converges, then `k ↦ |ψ k|` is summable. -/
theorem summable_abs_of_nat_mul_summable {ψ : ℕ → ℝ} (hnonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ ψ k)
    (hsum : Summable fun k : ℕ ↦ (k : ℝ) * ψ k) : Summable fun k : ℕ ↦ |ψ k| :=
  (summable_of_nat_mul_summable hnonneg hsum).abs

/-- Tail summability: `k ↦ k * ψ (k + n)` is summable when `k ↦ k * ψ k` is summable. -/
theorem summable_mul_shift_of_nat_mul_summable {ψ : ℕ → ℝ}
    (hnonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ ψ k)
    (hsum : Summable fun k : ℕ ↦ (k : ℝ) * ψ k) (n : ℕ) :
    Summable fun k : ℕ ↦ (k : ℝ) * ψ (k + n) := by
  have hshift : Summable fun k : ℕ ↦ ((k + n : ℕ) : ℝ) * ψ (k + n) :=
    (summable_nat_add_iff n).mpr hsum
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hshift
  · by_cases hk : k = 0
    · simp [hk]
    · exact mul_nonneg (Nat.cast_nonneg k) (hnonneg (k + n) (by omega))
  · by_cases hk : k = 0
    · simp only [hk, Nat.cast_zero, zero_mul, zero_add]
      by_cases hn : n = 0
      · simp [hn]
      · exact mul_nonneg (Nat.cast_nonneg n) (hnonneg n (Nat.pos_of_ne_zero hn))
    · have hk1 : 1 ≤ k + n := by omega
      have hkn : (k : ℝ) ≤ ((k + n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right k n
      exact mul_le_mul_of_nonneg_right hkn (hnonneg (k + n) hk1)

/-- Tail series identity `∑' k, (if n ≤ k then ψ k else 0) = ∑' k, ψ (k + n)`. -/
theorem tsum_ite_le_eq_tsum_add {ψ : ℕ → ℝ} (hψ : Summable ψ) (n : ℕ) :
    (∑' k : ℕ, if n ≤ k then ψ k else 0) = ∑' k : ℕ, ψ (k + n) := by
  have hshift : Summable fun k : ℕ ↦ ψ (k + n) := (summable_nat_add_iff n).mpr hψ
  have hfin : (∑ k ∈ Finset.range n, if n ≤ k then ψ k else 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    simp [show ¬(n ≤ k) by omega]
  have hite : Summable fun k : ℕ ↦ if n ≤ k then ψ k else 0 := by
    rw [← summable_nat_add_iff n]
    simpa using hshift
  rw [← hite.sum_add_tsum_nat_add n, hfin, zero_add]
  exact tsum_congr fun k ↦ by simp

/-- Shifted series identity `∑' k : ℕ, k * ψ (k + n) = ∑' k : ℕ+, k * ψ (k + n)`. -/
theorem tsum_nat_mul_shift_eq_pnat {ψ : ℕ → ℝ} (n : ℕ) :
    (∑' k : ℕ, (k : ℝ) * ψ (k + n)) = ∑' k : ℕ+, ((k : ℕ) : ℝ) * ψ ((k : ℕ) + n) := by
  let f : ℕ → ℝ := fun k ↦ (k : ℝ) * ψ (k + n)
  have hf0 : f 0 = 0 := by simp [f]
  have hpnat : (∑' k : ℕ+, f (k : ℕ)) = ∑' k : ℕ, f (k + 1) := by
    have he := Equiv.pnatEquivNat.symm.tsum_eq fun k : ℕ+ ↦ f (k : ℕ)
    simpa [f] using he.symm
  rw [hpnat]
  by_cases hsum : Summable f
  · rw [hsum.tsum_eq_zero_add, hf0, zero_add]
  · have hnot : ¬Summable fun k : ℕ ↦ f (k + 1) := fun hs ↦
      hsum ((summable_nat_add_iff 1).mp hs)
    rw [tsum_eq_zero_of_not_summable hsum, tsum_eq_zero_of_not_summable hnot]

/-- Tail split `∑' k, ψ (k + n) = ψ n + ∑' k, ψ (k + (n + 1))`. -/
theorem tsum_psi_add_one {ψ : ℕ → ℝ} (hψ : Summable ψ) (n : ℕ) :
    (∑' k : ℕ, ψ (k + n)) = ψ n + ∑' k : ℕ, ψ (k + (n + 1)) := by
  have hs : Summable fun k : ℕ ↦ ψ (k + n) := (summable_nat_add_iff n).mpr hψ
  rw [hs.tsum_eq_zero_add, zero_add]
  congr 1
  exact tsum_congr fun k ↦ by simp [add_assoc, add_comm 1 n]

/-- Difference identity `∑' k, k * ψ (k + n) = ∑' k, (k + n) * ψ (k + n) - n * ∑' k, ψ (k + n)`. -/
theorem tsum_nat_mul_shift_eq_sub {ψ : ℕ → ℝ} (hnonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ ψ k)
    (hsum : Summable fun k : ℕ ↦ (k : ℝ) * ψ k) (n : ℕ) :
    (∑' k : ℕ, (k : ℝ) * ψ (k + n)) =
      (∑' k : ℕ, ((k + n : ℕ) : ℝ) * ψ (k + n)) - (n : ℝ) * ∑' k : ℕ, ψ (k + n) := by
  have hψ : Summable ψ := summable_of_nat_mul_summable hnonneg hsum
  have hs_shift : Summable fun k : ℕ ↦ ψ (k + n) := (summable_nat_add_iff n).mpr hψ
  have hs_mul : Summable fun k : ℕ ↦ (k : ℝ) * ψ (k + n) :=
    summable_mul_shift_of_nat_mul_summable hnonneg hsum n
  have heq : (fun k : ℕ ↦ ((k + n : ℕ) : ℝ) * ψ (k + n)) =
      fun k : ℕ ↦ (k : ℝ) * ψ (k + n) + (n : ℝ) * ψ (k + n) := by
    ext k; push_cast; ring
  rw [heq, hs_mul.tsum_add (hs_shift.mul_left _), tsum_mul_left]
  ring

/-! ### 2. Kernel Norms $I_n^{(1)}, I_n^{(2)}, I_n^{(3)}$ and Lemma `Lemma_norm` -/

/-- Supremum norm $I_n^{(1)}(\psi, \beta) = \|\Psi_{\beta, n}\|_C$. -/
def kernelI1 (ψ : ℕ → ℝ) (β : ℝ) (n : ℕ) : ℝ :=
  ⨆ t : AddCircle (2 * Real.pi), |psiBetaTailKernel ψ β n t|

/-- Definitional equation for `kernelI1`. -/
theorem kernelI1_def (ψ : ℕ → ℝ) (β : ℝ) (n : ℕ) :
    kernelI1 ψ β n = ⨆ t : AddCircle (2 * Real.pi), |psiBetaTailKernel ψ β n t| := by
  rfl

/-- Best constant approximation $I_n^{(2)}(\psi, \beta) = \inf_{\lambda \in \mathbb{R}}
\|\Psi_{\beta, n} - \lambda\|_C$. -/
def kernelI2 (ψ : ℕ → ℝ) (β : ℝ) (n : ℕ) : ℝ :=
  ⨅ lam : ℝ, ⨆ t : AddCircle (2 * Real.pi), |psiBetaTailKernel ψ β n t - lam|

/-- Definitional equation for `kernelI2`. -/
theorem kernelI2_def (ψ : ℕ → ℝ) (β : ℝ) (n : ℕ) :
    kernelI2 ψ β n =
      ⨅ lam : ℝ, ⨆ t : AddCircle (2 * Real.pi), |psiBetaTailKernel ψ β n t - lam| := by
  rfl

/-- Half-oscillation $I_n^{(3)}(\psi, \beta) =
\frac{1}{2}\|\Psi_{\beta, n}(\cdot + \pi/n) - \Psi_{\beta, n}(\cdot)\|_C$. -/
def kernelI3 (ψ : ℕ → ℝ) (β : ℝ) (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ⨆ t : AddCircle (2 * Real.pi),
    |psiBetaTailKernel ψ β n (t + ((Real.pi / (n : ℝ) : ℝ) : AddCircle (2 * Real.pi))) -
      psiBetaTailKernel ψ β n t|

/-- Definitional equation for `kernelI3`. -/
theorem kernelI3_def (ψ : ℕ → ℝ) (β : ℝ) (n : ℕ) :
    kernelI3 ψ β n = (1 / 2 : ℝ) * ⨆ t : AddCircle (2 * Real.pi),
      |psiBetaTailKernel ψ β n (t + ((Real.pi / (n : ℝ) : ℝ) : AddCircle (2 * Real.pi))) -
        psiBetaTailKernel ψ β n t| := by
  rfl

/-- Nonnegativity of `kernelI1`. -/
theorem kernelI1_nonneg (ψ : ℕ → ℝ) (β : ℝ) (n : ℕ) : 0 ≤ kernelI1 ψ β n := by
  rw [kernelI1_def]
  exact Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-- Nonnegativity of `kernelI2`. -/
theorem kernelI2_nonneg (ψ : ℕ → ℝ) (β : ℝ) (n : ℕ) : 0 ≤ kernelI2 ψ β n := by
  rw [kernelI2_def]
  exact Real.iInf_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-- Nonnegativity of `kernelI3`. -/
theorem kernelI3_nonneg (ψ : ℕ → ℝ) (β : ℝ) (n : ℕ) : 0 ≤ kernelI3 ψ β n := by
  rw [kernelI3_def]
  exact mul_nonneg (by positivity) (Real.iSup_nonneg fun _ ↦ abs_nonneg _)

/-- Reflection symmetry `Ψ_{-β, n}(t) = Ψ_{β, n}(-t)`. -/
theorem psiBetaTailKernel_neg_beta (ψ : ℕ → ℝ) (β : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (t : AddCircle (2 * Real.pi)) :
    psiBetaTailKernel ψ (-β) n t = psiBetaTailKernel ψ β n (-t) := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [← QuotientAddGroup.mk_neg, psiBetaTailKernel_coe ψ (-β) hn s,
    psiBetaTailKernel_coe ψ β hn (-s)]
  refine tsum_congr fun k ↦ ?_
  split_ifs with hk
  · have harg : (k : ℝ) * s - -β * Real.pi / 2 = -((k : ℝ) * (-s) - β * Real.pi / 2) := by ring
    rw [harg, Real.cos_neg]
  · rfl

/-- When `psiBetaTailKernel ψ β n` is continuous, `kernelI1 ψ β n` equals its `ContinuousMap`
supremum norm. -/
theorem kernelI1_eq_norm {ψ : ℕ → ℝ} {β : ℝ} {n : ℕ}
    (hcont : Continuous (psiBetaTailKernel ψ β n)) :
    kernelI1 ψ β n =
      ‖(⟨psiBetaTailKernel ψ β n, hcont⟩ : C(AddCircle (2 * Real.pi), ℝ))‖ := by
  rw [kernelI1_def, ContinuousMap.norm_eq_iSup_norm]
  refine iSup_congr fun t ↦ (Real.norm_eq_abs _).symm

/-- When `psiBetaTailKernel ψ β n` is continuous, `kernelI2 ψ β n` equals
`⨅ lam, ‖Psi_{β,n} - ContinuousMap.const _ lam‖`. -/
theorem kernelI2_eq_iInf_norm {ψ : ℕ → ℝ} {β : ℝ} {n : ℕ}
    (hcont : Continuous (psiBetaTailKernel ψ β n)) :
    kernelI2 ψ β n =
      ⨅ lam : ℝ, ‖(⟨psiBetaTailKernel ψ β n, hcont⟩ : C(AddCircle (2 * Real.pi), ℝ)) -
        ContinuousMap.const (AddCircle (2 * Real.pi)) lam‖ := by
  rw [kernelI2_def]
  refine iInf_congr fun lam ↦ ?_
  rw [ContinuousMap.norm_eq_iSup_norm]
  refine iSup_congr fun t ↦ by
    simp only [ContinuousMap.sub_apply, ContinuousMap.coe_mk, ContinuousMap.const_apply]
    exact (Real.norm_eq_abs _).symm

private lemma bddAbove_abs_continuous (f : C(AddCircle (2 * Real.pi), ℝ)) :
    BddAbove (Set.range fun t ↦ |f t|) :=
  ⟨‖f‖, fun _ ⟨t, ht⟩ ↦ ht ▸ ((Real.norm_eq_abs (f t)).symm.trans_le (f.norm_coe_le_norm t))⟩

/-- `kernelI2 ψ β n ≤ kernelI1 ψ β n`. -/
theorem kernelI2_le_kernelI1 {ψ : ℕ → ℝ} (β : ℝ) (n : ℕ) :
    kernelI2 ψ β n ≤ kernelI1 ψ β n := by
  rw [kernelI2_def, kernelI1_def]
  have h0 : (⨆ t : AddCircle (2 * Real.pi), |psiBetaTailKernel ψ β n t - 0|) =
      ⨆ t : AddCircle (2 * Real.pi), |psiBetaTailKernel ψ β n t| := by
    simp
  rw [← h0]
  refine ciInf_le ⟨0, fun _ ⟨_, hy⟩ ↦ hy ▸ Real.iSup_nonneg fun _ ↦ abs_nonneg _⟩ 0

/-- `kernelI3 ψ β n ≤ kernelI2 ψ β n`. -/
theorem kernelI3_le_kernelI2 {ψ : ℕ → ℝ} {β : ℝ} {n : ℕ}
    (hcont : Continuous (psiBetaTailKernel ψ β n)) :
    kernelI3 ψ β n ≤ kernelI2 ψ β n := by
  rw [kernelI3_def, kernelI2_def]
  refine le_ciInf fun lam ↦ ?_
  let K : C(AddCircle (2 * Real.pi), ℝ) := ⟨psiBetaTailKernel ψ β n, hcont⟩
  let h : AddCircle (2 * Real.pi) := ((Real.pi / (n : ℝ) : ℝ) : AddCircle (2 * Real.pi))
  let M : ℝ := ⨆ t : AddCircle (2 * Real.pi), |K t - lam|
  have hM : ∀ t : AddCircle (2 * Real.pi), |K t - lam| ≤ M := fun t ↦
    le_ciSup (bddAbove_abs_continuous (K - ContinuousMap.const _ lam)) t
  have hsup : (⨆ t : AddCircle (2 * Real.pi), |K (t + h) - K t|) ≤ 2 * M := by
    refine ciSup_le fun t ↦ ?_
    calc |K (t + h) - K t| = |(K (t + h) - lam) - (K t - lam)| := by ring_nf
      _ ≤ |K (t + h) - lam| + |K t - lam| := abs_sub _ _
      _ ≤ M + M := add_le_add (hM (t + h)) (hM t)
      _ = 2 * M := by ring
  calc (1 / 2 : ℝ) * (⨆ t : AddCircle (2 * Real.pi), |K (t + h) - K t|)
      ≤ (1 / 2 : ℝ) * (2 * M) := by gcongr
    _ = M := by ring

/-- Upper bound `kernelI1 ψ β n ≤ ∑' k, ψ (k + n)` for `1 ≤ n`. -/
theorem kernelI1_le_tsum {ψ : ℕ → ℝ} (hnonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ ψ k)
    (hψ : Summable ψ) {n : ℕ} (hn : 1 ≤ n) (β : ℝ) :
    kernelI1 ψ β n ≤ ∑' k : ℕ, ψ (k + n) := by
  rw [kernelI1_def]
  refine ciSup_le fun t ↦ ?_
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [psiBetaTailKernel_coe ψ β hn s]
  have hsum_tail : Summable fun k : ℕ ↦ if n ≤ k then ψ k else 0 := by
    rw [← summable_nat_add_iff n]
    simpa using (summable_nat_add_iff n).mpr hψ
  have hsum_abs : Summable fun k : ℕ ↦
      ‖if n ≤ k then ψ k * Real.cos ((k : ℝ) * s - β * Real.pi / 2) else 0‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum_tail
    split_ifs with hk
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnonneg k (hn.trans hk))]
      exact mul_le_of_le_one_right (hnonneg k (hn.trans hk)) (Real.abs_cos_le_one _)
    · simp
  calc |∑' k : ℕ, if n ≤ k then ψ k * Real.cos ((k : ℝ) * s - β * Real.pi / 2) else 0|
      ≤ ∑' k : ℕ, |if n ≤ k then ψ k * Real.cos ((k : ℝ) * s - β * Real.pi / 2) else 0| :=
        norm_tsum_le_tsum_norm hsum_abs
    _ ≤ ∑' k : ℕ, if n ≤ k then ψ k else 0 := by
        refine Summable.tsum_le_tsum (fun k ↦ ?_) (by simpa using hsum_abs) hsum_tail
        split_ifs with hk
        · rw [abs_mul, abs_of_nonneg (hnonneg k (hn.trans hk))]
          exact mul_le_of_le_one_right (hnonneg k (hn.trans hk)) (Real.abs_cos_le_one _)
        · simp
    _ = ∑' k : ℕ, ψ (k + n) := tsum_ite_le_eq_tsum_add hψ n

/-- Cosine envelope `g_{ψ, n}(t) = ∑_{k=0}^∞ ψ(k + n) cos(k t)`. -/
def gTailSeries (ψ : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑' k : ℕ, ψ (k + n) * Real.cos ((k : ℝ) * t)

/-- Definitional formula for `gTailSeries`. -/
theorem gTailSeries_def (ψ : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    gTailSeries ψ n t = ∑' k : ℕ, ψ (k + n) * Real.cos ((k : ℝ) * t) := by
  rfl

/-- Sine envelope `h_{ψ, n}(t) = - ∑_{k=0}^∞ ψ(k + n) sin(k t)`. -/
def hTailSeries (ψ : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  -∑' k : ℕ, ψ (k + n) * Real.sin ((k : ℝ) * t)

/-- Definitional formula for `hTailSeries`. -/
theorem hTailSeries_def (ψ : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    hTailSeries ψ n t = -∑' k : ℕ, ψ (k + n) * Real.sin ((k : ℝ) * t) := by
  rfl

/-- At `t = 0`, `gTailSeries ψ n 0 = ∑' k, ψ (k + n)`. -/
@[simp, grind =]
theorem gTailSeries_zero (ψ : ℕ → ℝ) (n : ℕ) :
    gTailSeries ψ n 0 = ∑' k : ℕ, ψ (k + n) := by
  simp [gTailSeries_def]

/-- Envelope decomposition `\eqref{pp}`:
`psiBetaTailKernel ψ β n (t : AddCircle (2 * π)) =
  gTailSeries ψ n t * cos(n t - β π / 2) + hTailSeries ψ n t * sin(n t - β π / 2)`. -/
theorem psiBetaTailKernel_eq_g_h {ψ : ℕ → ℝ} (habs : Summable fun k : ℕ ↦ |ψ k|) (β : ℝ)
    {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    psiBetaTailKernel ψ β n (t : AddCircle (2 * Real.pi)) =
      gTailSeries ψ n t * Real.cos ((n : ℝ) * t - β * Real.pi / 2) +
        hTailSeries ψ n t * Real.sin ((n : ℝ) * t - β * Real.pi / 2) := by
  rw [psiBetaTailKernel_coe ψ β hn t, gTailSeries_def, hTailSeries_def]
  have hshift_abs : Summable fun k : ℕ ↦ |ψ (k + n)| := (summable_nat_add_iff n).mpr habs
  have htail_summable : Summable fun k : ℕ ↦
      if n ≤ k then ψ k * Real.cos ((k : ℝ) * t - β * Real.pi / 2) else 0 := by
    rw [← summable_nat_add_iff n]
    refine Summable.of_norm_bounded hshift_abs fun k ↦ ?_
    simp only [Nat.le_add_left, ↓reduceIte, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have h1 : (∑' k : ℕ, if n ≤ k then ψ k * Real.cos ((k : ℝ) * t - β * Real.pi / 2) else 0) =
      ∑' k : ℕ, ψ (k + n) * Real.cos (((k + n : ℕ) : ℝ) * t - β * Real.pi / 2) := by
    have hfin : (∑ k ∈ Finset.range n,
        if n ≤ k then ψ k * Real.cos ((k : ℝ) * t - β * Real.pi / 2) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      simp [show ¬(n ≤ k) by omega]
    rw [← htail_summable.sum_add_tsum_nat_add n, hfin, zero_add]
    exact tsum_congr fun k ↦ by simp
  have hcos_s : Summable fun k : ℕ ↦ ψ (k + n) * Real.cos ((k : ℝ) * t) :=
    Summable.of_norm_bounded hshift_abs fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hsin_s : Summable fun k : ℕ ↦ ψ (k + n) * Real.sin ((k : ℝ) * t) :=
    Summable.of_norm_bounded hshift_abs fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have hcos_m :
      (∑' k : ℕ, ψ (k + n) * Real.cos ((k : ℝ) * t)) * Real.cos ((n : ℝ) * t - β * Real.pi / 2) =
        ∑' k : ℕ, (ψ (k + n) * Real.cos ((k : ℝ) * t)) *
          Real.cos ((n : ℝ) * t - β * Real.pi / 2) :=
    tsum_mul_right.symm
  have hsin_m :
      (-∑' k : ℕ, ψ (k + n) * Real.sin ((k : ℝ) * t)) * Real.sin ((n : ℝ) * t - β * Real.pi / 2) =
        ∑' k : ℕ, -(ψ (k + n) * Real.sin ((k : ℝ) * t) *
          Real.sin ((n : ℝ) * t - β * Real.pi / 2)) := by
    rw [neg_mul, ← tsum_mul_right, ← tsum_neg]
  rw [h1, hcos_m, hsin_m, ← Summable.tsum_add]
  · refine tsum_congr fun k ↦ ?_
    have harg : (((k + n : ℕ) : ℝ) * t - β * Real.pi / 2) =
        (k : ℝ) * t + ((n : ℝ) * t - β * Real.pi / 2) := by
      push_cast; ring
    rw [harg, Real.cos_add]
    ring
  · exact hcos_s.mul_right _
  · exact (hsin_s.mul_right _).neg

/-- Lipschitz Mean-Value bound for `gTailSeries`:
`|gTailSeries ψ n t - gTailSeries ψ n 0| ≤ |t| * ∑' k : ℕ, k * ψ (k + n)`. -/
theorem gTailSeries_sub_zero_abs_le {ψ : ℕ → ℝ} (hnonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ ψ k)
    (hsum : Summable fun k : ℕ ↦ (k : ℝ) * ψ k) {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    |gTailSeries ψ n t - gTailSeries ψ n 0| ≤ |t| * ∑' k : ℕ, (k : ℝ) * ψ (k + n) := by
  have hu : Summable fun k : ℕ ↦ (k : ℝ) * ψ (k + n) :=
    summable_mul_shift_of_nat_mul_summable hnonneg hsum n
  have hψ : Summable ψ := summable_of_nat_mul_summable hnonneg hsum
  have hg0 : Summable fun k : ℕ ↦ ψ (k + n) * Real.cos ((k : ℝ) * (0 : ℝ)) := by
    simpa using (summable_nat_add_iff n).mpr hψ
  have hderiv : ∀ (k : ℕ) (y : ℝ),
      HasDerivAt (fun z : ℝ ↦ ψ (k + n) * Real.cos ((k : ℝ) * z))
        (-(ψ (k + n) * ((k : ℝ) * Real.sin ((k : ℝ) * y)))) y := by
    intro k y
    have hmul : HasDerivAt (fun z : ℝ ↦ (k : ℝ) * z) (k : ℝ) y := by
      simpa using (hasDerivAt_id y).const_mul (k : ℝ)
    have hcos : HasDerivAt (fun z : ℝ ↦ Real.cos ((k : ℝ) * z))
        (-Real.sin ((k : ℝ) * y) * (k : ℝ)) y := hmul.cos
    convert hcos.const_mul (ψ (k + n)) using 1
    ring
  have hbound : ∀ (k : ℕ) (y : ℝ),
      ‖-(ψ (k + n) * ((k : ℝ) * Real.sin ((k : ℝ) * y)))‖ ≤ (k : ℝ) * ψ (k + n) := by
    intro k y
    by_cases hk : k = 0
    · simp [hk]
    · rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul,
        abs_of_nonneg (hnonneg (k + n) (by omega)), abs_of_nonneg (Nat.cast_nonneg k)]
      calc ψ (k + n) * ((k : ℝ) * |Real.sin ((k : ℝ) * y)|)
          ≤ ψ (k + n) * ((k : ℝ) * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Nat.cast_nonneg k))
              (hnonneg (k + n) (by omega))
        _ = (k : ℝ) * ψ (k + n) := by ring
  have hg_fun : gTailSeries ψ n = fun z ↦ ∑' k : ℕ, ψ (k + n) * Real.cos ((k : ℝ) * z) := rfl
  have hdiff : ∀ y : ℝ, DifferentiableAt ℝ (gTailSeries ψ n) y := fun y ↦ by
    rw [hg_fun]
    exact (hasDerivAt_tsum hu hderiv hbound hg0 y).differentiableAt
  have hderiv_bound : ∀ y : ℝ, ‖deriv (gTailSeries ψ n) y‖ ≤ ∑' k : ℕ, (k : ℝ) * ψ (k + n) := by
    intro y
    rw [hg_fun, (hasDerivAt_tsum hu hderiv hbound hg0 y).deriv, Real.norm_eq_abs]
    have hsn : Summable fun k : ℕ ↦ ‖-(ψ (k + n) * ((k : ℝ) * Real.sin ((k : ℝ) * y)))‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hbound k y) hu
    exact (norm_tsum_le_tsum_norm hsn).trans
      (hsn.tsum_le_tsum (fun k ↦ hbound k y) hu)
  have hmv := (convex_univ).norm_image_sub_le_of_norm_deriv_le (fun y _ ↦ hdiff y)
    (fun y _ ↦ hderiv_bound y) (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hmv
  exact hmv.trans_eq (mul_comm _ _)

private lemma exists_beta_Ico_two_eq_kernelI3 {ψ : ℕ → ℝ} (β : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ β₀ ∈ Set.Ico (0 : ℝ) 2, kernelI3 ψ β₀ n = kernelI3 ψ β n := by
  let m : ℤ := ⌊β / 2⌋
  let β₀ : ℝ := β - 2 * (m : ℝ)
  have hβ₀_mem : β₀ ∈ Set.Ico (0 : ℝ) 2 := by
    have h1 := Int.floor_le (β / 2)
    have h2 := Int.lt_floor_add_one (β / 2)
    constructor <;> dsimp only [β₀, m] <;> linarith
  have hkernel : ∀ (t : AddCircle (2 * Real.pi)),
      psiBetaTailKernel ψ β n t = (-1 : ℝ) ^ m * psiBetaTailKernel ψ β₀ n t := by
    intro t
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
    rw [psiBetaTailKernel_coe ψ β hn s, psiBetaTailKernel_coe ψ β₀ hn s, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    split_ifs with hj
    · have harg : (j : ℝ) * s - β * Real.pi / 2 =
          ((j : ℝ) * s - β₀ * Real.pi / 2) - (m : ℝ) * Real.pi := by
        dsimp only [β₀]; ring
      rw [harg, Real.cos_sub_int_mul_pi]
      ring
    · ring
  refine ⟨β₀, hβ₀_mem, ?_⟩
  rw [kernelI3_def, kernelI3_def]
  congr 1
  refine iSup_congr fun t ↦ ?_
  rw [hkernel, hkernel, ← mul_sub, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

/-- Lower bound `\eqref{I3_estimate}`:
`∑' k, ψ (k + n) - (π / n) * ∑' k, k * ψ (k + n) ≤ kernelI3 ψ β n`. -/
theorem tsum_sub_le_kernelI3 {ψ : ℕ → ℝ} (hnonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ ψ k)
    (hsum : Summable fun k : ℕ ↦ (k : ℝ) * ψ k) {n : ℕ} (hn : 1 ≤ n) (β : ℝ) :
    (∑' k : ℕ, ψ (k + n)) - (Real.pi / (n : ℝ)) * (∑' k : ℕ, (k : ℝ) * ψ (k + n)) ≤
      kernelI3 ψ β n := by
  have habs : Summable fun k : ℕ ↦ |ψ k| := summable_abs_of_nat_mul_summable hnonneg hsum
  have hcont_fn (b : ℝ) : Continuous (psiBetaTailKernel ψ b n) :=
    continuous_psiBetaTailKernel habs b n
  obtain ⟨β₀, hβ₀, hI3_eq⟩ := exists_beta_Ico_two_eq_kernelI3 (ψ := ψ) β hn
  rw [← hI3_eq, kernelI3_def]
  let hcont := hcont_fn β₀
  let K : C(AddCircle (2 * Real.pi), ℝ) := ⟨psiBetaTailKernel ψ β₀ n, hcont⟩
  let step : AddCircle (2 * Real.pi) := ((Real.pi / (n : ℝ) : ℝ) : AddCircle (2 * Real.pi))
  have hbdd : BddAbove (Set.range fun t : AddCircle (2 * Real.pi) ↦ |K (t + step) - K t|) := by
    refine ⟨2 * ‖K‖, fun _ ⟨t, ht⟩ ↦ ?_⟩
    rw [← ht]
    calc |K (t + step) - K t| ≤ |K (t + step)| + |K t| := abs_sub _ _
      _ ≤ ‖K‖ + ‖K‖ := add_le_add (Real.norm_eq_abs _ ▸ K.norm_coe_le_norm _)
          (Real.norm_eq_abs _ ▸ K.norm_coe_le_norm _)
      _ = 2 * ‖K‖ := by ring
  let t₀ : ℝ := β₀ * Real.pi / (2 * (n : ℝ))
  let t₁ : ℝ := t₀ - Real.pi / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hle_sup : (1 / 2 : ℝ) * |psiBetaTailKernel ψ β₀ n ((t₁ : AddCircle (2 * Real.pi)) + step) -
      psiBetaTailKernel ψ β₀ n (t₁ : AddCircle (2 * Real.pi))| ≤
      (1 / 2 : ℝ) * ⨆ t : AddCircle (2 * Real.pi),
        |psiBetaTailKernel ψ β₀ n (t + step) - psiBetaTailKernel ψ β₀ n t| := by
    gcongr
    exact le_ciSup hbdd (t₁ : AddCircle (2 * Real.pi))
  have ht1_add : (t₁ : AddCircle (2 * Real.pi)) + step = (t₀ : AddCircle (2 * Real.pi)) := by
    rw [← AddCircle.coe_add]
    congr 1
    dsimp only [t₁]
    ring
  have hpt0 : psiBetaTailKernel ψ β₀ n (t₀ : AddCircle (2 * Real.pi)) = gTailSeries ψ n t₀ := by
    rw [psiBetaTailKernel_eq_g_h habs β₀ hn t₀]
    have harg : (n : ℝ) * t₀ - β₀ * Real.pi / 2 = 0 := by
      dsimp only [t₀]; field_simp [hn_pos.ne']; ring
    rw [harg, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero]
  have hpt1 : psiBetaTailKernel ψ β₀ n (t₁ : AddCircle (2 * Real.pi)) = -gTailSeries ψ n t₁ := by
    rw [psiBetaTailKernel_eq_g_h habs β₀ hn t₁]
    have harg : (n : ℝ) * t₁ - β₀ * Real.pi / 2 = -Real.pi := by
      dsimp only [t₁, t₀]; field_simp [hn_pos.ne']; ring
    rw [harg, Real.cos_neg, Real.cos_pi, Real.sin_neg, Real.sin_pi]
    ring
  have hdiff_eval :
      (1 / 2 : ℝ) * |psiBetaTailKernel ψ β₀ n ((t₁ : AddCircle (2 * Real.pi)) + step) -
        psiBetaTailKernel ψ β₀ n (t₁ : AddCircle (2 * Real.pi))| =
      (1 / 2 : ℝ) * |gTailSeries ψ n t₀ + gTailSeries ψ n t₁| := by
    rw [ht1_add, hpt0, hpt1, sub_neg_eq_add]
  have htri : gTailSeries ψ n 0 - (1 / 2 : ℝ) * |gTailSeries ψ n t₀ - gTailSeries ψ n 0| -
      (1 / 2 : ℝ) * |gTailSeries ψ n t₁ - gTailSeries ψ n 0| ≤
      (1 / 2 : ℝ) * |gTailSeries ψ n t₀ + gTailSeries ψ n t₁| := by
    have heq : 2 * gTailSeries ψ n 0 =
        (gTailSeries ψ n t₀ + gTailSeries ψ n t₁) -
          ((gTailSeries ψ n t₀ - gTailSeries ψ n 0) +
            (gTailSeries ψ n t₁ - gTailSeries ψ n 0)) := by
      ring
    have hadd_abs := abs_add_le
      (gTailSeries ψ n t₀ - gTailSeries ψ n 0) (gTailSeries ψ n t₁ - gTailSeries ψ n 0)
    have habs_le : 2 * gTailSeries ψ n 0 ≤
        |gTailSeries ψ n t₀ + gTailSeries ψ n t₁| +
          (|gTailSeries ψ n t₀ - gTailSeries ψ n 0| +
            |gTailSeries ψ n t₁ - gTailSeries ψ n 0|) := by
      calc 2 * gTailSeries ψ n 0 ≤ |2 * gTailSeries ψ n 0| := le_abs_self _
        _ = |(gTailSeries ψ n t₀ + gTailSeries ψ n t₁) -
              ((gTailSeries ψ n t₀ - gTailSeries ψ n 0) +
                (gTailSeries ψ n t₁ - gTailSeries ψ n 0))| := by rw [heq]
        _ ≤ |gTailSeries ψ n t₀ + gTailSeries ψ n t₁| +
              |(gTailSeries ψ n t₀ - gTailSeries ψ n 0) +
                (gTailSeries ψ n t₁ - gTailSeries ψ n 0)| := abs_sub _ _
        _ ≤ |gTailSeries ψ n t₀ + gTailSeries ψ n t₁| +
              (|gTailSeries ψ n t₀ - gTailSeries ψ n 0| +
                |gTailSeries ψ n t₁ - gTailSeries ψ n 0|) := by linarith
    linarith
  have ht0_abs : |t₀| ≤ Real.pi / (n : ℝ) := by
    have ht0_nonneg : 0 ≤ t₀ := div_nonneg (mul_nonneg hβ₀.1 Real.pi_pos.le) (by positivity)
    rw [abs_of_nonneg ht0_nonneg]
    dsimp only [t₀]
    have h2 : β₀ / 2 ≤ 1 := by linarith [hβ₀.2]
    calc β₀ * Real.pi / (2 * (n : ℝ)) = (β₀ / 2) * (Real.pi / (n : ℝ)) := by ring
      _ ≤ 1 * (Real.pi / (n : ℝ)) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = Real.pi / (n : ℝ) := one_mul _
  have ht1_abs : |t₁| ≤ Real.pi / (n : ℝ) := by
    have ht1_nonpos : t₁ ≤ 0 := by
      dsimp only [t₁, t₀]
      have h2 : β₀ ≤ 2 := hβ₀.2.le
      calc β₀ * Real.pi / (2 * (n : ℝ)) - Real.pi / (n : ℝ)
          = (β₀ - 2) * Real.pi / (2 * (n : ℝ)) := by ring
        _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (by linarith) Real.pi_pos.le) (by positivity)
    rw [abs_of_nonpos ht1_nonpos]
    dsimp only [t₁, t₀]
    have h2 : 1 - β₀ / 2 ≤ 1 := by linarith [hβ₀.1]
    calc -(β₀ * Real.pi / (2 * (n : ℝ)) - Real.pi / (n : ℝ))
        = (1 - β₀ / 2) * (Real.pi / (n : ℝ)) := by ring
      _ ≤ 1 * (Real.pi / (n : ℝ)) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = Real.pi / (n : ℝ) := one_mul _
  have hS_nonneg : 0 ≤ ∑' k : ℕ, (k : ℝ) * ψ (k + n) :=
    tsum_nonneg fun k ↦ by
      by_cases hk : k = 0
      · simp [hk]
      · exact mul_nonneg (Nat.cast_nonneg k) (hnonneg (k + n) (by omega))
  have hb0 : |gTailSeries ψ n t₀ - gTailSeries ψ n 0| ≤
      (Real.pi / (n : ℝ)) * ∑' k : ℕ, (k : ℝ) * ψ (k + n) :=
    (gTailSeries_sub_zero_abs_le hnonneg hsum hn t₀).trans
      (mul_le_mul_of_nonneg_right ht0_abs hS_nonneg)
  have hb1 : |gTailSeries ψ n t₁ - gTailSeries ψ n 0| ≤
      (Real.pi / (n : ℝ)) * ∑' k : ℕ, (k : ℝ) * ψ (k + n) :=
    (gTailSeries_sub_zero_abs_le hnonneg hsum hn t₁).trans
      (mul_le_mul_of_nonneg_right ht1_abs hS_nonneg)
  calc (∑' k : ℕ, ψ (k + n)) - (Real.pi / (n : ℝ)) * (∑' k : ℕ, (k : ℝ) * ψ (k + n))
      = gTailSeries ψ n 0 - (1 / 2 : ℝ) * ((Real.pi / (n : ℝ)) * ∑' k : ℕ, (k : ℝ) * ψ (k + n)) -
          (1 / 2 : ℝ) * ((Real.pi / (n : ℝ)) * ∑' k : ℕ, (k : ℝ) * ψ (k + n)) := by
        rw [gTailSeries_zero]; ring
    _ ≤ gTailSeries ψ n 0 - (1 / 2 : ℝ) * |gTailSeries ψ n t₀ - gTailSeries ψ n 0| -
          (1 / 2 : ℝ) * |gTailSeries ψ n t₁ - gTailSeries ψ n 0| := by linarith
    _ ≤ (1 / 2 : ℝ) * |gTailSeries ψ n t₀ + gTailSeries ψ n t₁| := htri
    _ = (1 / 2 : ℝ) * |psiBetaTailKernel ψ β₀ n ((t₁ : AddCircle (2 * Real.pi)) + step) -
          psiBetaTailKernel ψ β₀ n (t₁ : AddCircle (2 * Real.pi))| := hdiff_eval.symm
    _ ≤ _ := hle_sup

/-- Two-sided estimate `\eqref{f11}` for `kernelI1`, `kernelI2`, `kernelI3`. -/
theorem kernelNorm_bounds {ψ : ℕ → ℝ} (hnonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ ψ k)
    (hsum : Summable fun k : ℕ ↦ (k : ℝ) * ψ k) {n : ℕ} (hn : 1 ≤ n) (β : ℝ) :
    ((∑' k : ℕ, ψ (k + n)) - (Real.pi / (n : ℝ)) * (∑' k : ℕ, (k : ℝ) * ψ (k + n)) ≤
        kernelI3 ψ β n) ∧
      kernelI3 ψ β n ≤ kernelI2 ψ β n ∧
      kernelI2 ψ β n ≤ kernelI1 ψ β n ∧
      kernelI1 ψ β n ≤ ∑' k : ℕ, ψ (k + n) := by
  have habs := summable_abs_of_nat_mul_summable hnonneg hsum
  have hψ := summable_of_nat_mul_summable hnonneg hsum
  have hcont := continuous_psiBetaTailKernel habs β n
  exact ⟨tsum_sub_le_kernelI3 hnonneg hsum hn β, kernelI3_le_kernelI2 hcont,
    kernelI2_le_kernelI1 β n, kernelI1_le_tsum hnonneg hψ hn β⟩

/-- **Lemma `Lemma_norm`** (, `\eqref{Norm_asympt}`):
each of $I_n^{(1)}, I_n^{(2)}, I_n^{(3)}$ equals
$\sum_{k=n}^\infty \psi(k) + \frac{\Theta_j \pi}{n} \sum_{k=1}^\infty k \psi(k + n)$
with $-1 \le \Theta_j \le 0$. -/
theorem lemma_norm {ψ : ℕ → ℝ} (hnonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ ψ k)
    (hsum : Summable fun k : ℕ ↦ (k : ℝ) * ψ k) {n : ℕ} (hn : 1 ≤ n) (β : ℝ) :
    (∃ Θ₁ : ℝ, (-1 ≤ Θ₁ ∧ Θ₁ ≤ 0) ∧
      kernelI1 ψ β n =
        (∑' k : ℕ, ψ (k + n)) + (Θ₁ * Real.pi / (n : ℝ)) * (∑' k : ℕ, (k : ℝ) * ψ (k + n))) ∧
    (∃ Θ₂ : ℝ, (-1 ≤ Θ₂ ∧ Θ₂ ≤ 0) ∧
      kernelI2 ψ β n =
        (∑' k : ℕ, ψ (k + n)) + (Θ₂ * Real.pi / (n : ℝ)) * (∑' k : ℕ, (k : ℝ) * ψ (k + n))) ∧
    (∃ Θ₃ : ℝ, (-1 ≤ Θ₃ ∧ Θ₃ ≤ 0) ∧
      kernelI3 ψ β n =
        (∑' k : ℕ, ψ (k + n)) + (Θ₃ * Real.pi / (n : ℝ)) * (∑' k : ℕ, (k : ℝ) * ψ (k + n))) := by
  obtain ⟨hlo, h32, h21, hhi⟩ := kernelNorm_bounds hnonneg hsum hn β
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let S : ℝ := ∑' k : ℕ, (k : ℝ) * ψ (k + n)
  let A : ℝ := ∑' k : ℕ, ψ (k + n)
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun k ↦ by
    by_cases hk : k = 0
    · simp [hk]
    · exact mul_nonneg (Nat.cast_nonneg k) (hnonneg (k + n) (by omega))
  have extract (I : ℝ) (hI_lo : A - (Real.pi / (n : ℝ)) * S ≤ I) (hI_hi : I ≤ A) :
      ∃ Θ : ℝ, (-1 ≤ Θ ∧ Θ ≤ 0) ∧ I = A + (Θ * Real.pi / (n : ℝ)) * S := by
    by_cases hS0 : S = 0
    · have hIA : I = A := le_antisymm hI_hi (by simpa [hS0] using hI_lo)
      refine ⟨0, ⟨by norm_num, le_rfl⟩, ?_⟩
      simp [hIA, hS0]
    · have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
      let D : ℝ := (Real.pi / (n : ℝ)) * S
      have hD_pos : 0 < D := mul_pos (div_pos Real.pi_pos hn_pos) hS_pos
      refine ⟨(I - A) / D, ⟨?_, ?_⟩, ?_⟩
      · rw [le_div_iff₀ hD_pos]
        linarith
      · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hI_hi) hD_pos.le
      · have heq : ((I - A) / D * Real.pi / (n : ℝ)) * S = I - A := by
          dsimp only [D]
          field_simp [hS_pos.ne', hn_pos.ne', Real.pi_pos.ne']
        linarith
  exact ⟨extract (kernelI1 ψ β n) (hlo.trans (h32.trans h21)) hhi,
    extract (kernelI2 ψ β n) (hlo.trans h32) (h21.trans hhi),
    extract (kernelI3 ψ β n) hlo (h32.trans (h21.trans hhi))⟩

end

end

end Papers.arxiv_2301_02017
