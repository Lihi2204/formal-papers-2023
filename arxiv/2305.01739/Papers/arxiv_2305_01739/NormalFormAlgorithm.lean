module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatjana Petek, Valery G. Romanovski,
   "Computation of Normal Forms for Systems with Many Parameters", arXiv:2305.01739,
   https://arxiv.org/abs/2305.01739. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01739.NormalFormSec3

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Repaired Algorithm A, Order Bounds, and Homogeneous-Degree Comparison

This module formalizes the level-by-level normal form computation (repaired Algorithm A), its
agreement with sequential exact Lie transforms up to level `m`, the phase-degree order bound
`s + 1`, the polynomial-transformation normal form corollary, the homogeneous-degree comparison for
systems in `\mathcal{V}^n_{d+1}`, and the 2D benchmark witness on `LtildeEx`.

## Main declarations

- `Papers.arxiv_2305_01739.algALevelTerm`, `Papers.arxiv_2305_01739.algAStep`,
  `Papers.arxiv_2305_01739.algARun`, `Papers.arxiv_2305_01739.exactPullbackSeq`,
  `Papers.arxiv_2305_01739.algARun_eq_exactPullbackSeq_levelProj`,
  `Papers.arxiv_2305_01739.isLevelNormalFormUpTo_algARun`: repaired Algorithm A and its
  exact agreement with sequential Lie pullbacks up to level `m`.
- `Papers.arxiv_2305_01739.pro_nf_k`, `Papers.arxiv_2305_01739.normForm_polynomial_cor`:
  total-degree `s + 1` Poincar\'e--Dulac normal form bound and `(a, x)`-polynomial normalization
  inside `M` up to level `s`.
- `Papers.arxiv_2305_01739.mem_homogSubmodule_of_mem_levelSubmodule`,
  `Papers.arxiv_2305_01739.homogComp_eq_levelProj_of_uniform`,
  `Papers.arxiv_2305_01739.algAStep_homogComp_eq`: comparison between parameter levels and
  homogeneous phase degrees under uniform row sum `d ≥ 1`.
- `Papers.arxiv_2305_01739.ex_row_sums_ge_one`,
  `Papers.arxiv_2305_01739.ex_algARun_two_witness`,
  `Papers.arxiv_2305_01739.algAPrintedStep`,
  `Papers.arxiv_2305_01739.errata_algA_printed_step_counterexample`: explicit 2D benchmark
  verification at `m = 2` and counterexample to the literal printed Algorithm A step.

## Source correspondence

- `main.tex` (`arXiv:2305.01739v1`, Section 3.3 & Section 4):
  Algorithm A (`algAStep`, `algARun`, `isLevelNormalFormUpTo_algARun`), order bound (`pro_nf_k`),
  polynomial corollary (`normForm_polynomial_cor`), and homogeneous-degree remark
  (`mem_homogSubmodule_of_mem_levelSubmodule`, `algAStep_homogComp_eq`).

## Formalization Notes

- In Algorithm A, step (ii) omits `i = 0` (`a_r`) and `s ≤ k < r`, and step (iii) overwrites
  `a_r` with `\Xi_r` (`errata_algA_printed_step_counterexample`); `algAStep` repairs this over
  all `0 ≤ k ≤ r`, `i * s + k = r`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_01739

open PaperLib

/-! ### 5. Repaired Algorithm A and exact sequential Lie normalization -/

section AlgorithmA

variable {K : Type*} [Field K] [CharZero K] {ℓ n : ℕ}

/-- Repaired level-`r` update at step `s` of Algorithm A, summing over all `0 ≤ k ≤ r` and
`0 ≤ i ≤ r` with `i * s + k = r`. -/
def algALevelTerm (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K) (s : ℕ)
    (a : paramFieldLieSubalgebra (F := K) Ltilde) (r : ℕ) :
    paramFieldLieSubalgebra (F := K) Ltilde :=
  ∑ k ∈ Finset.range (r + 1), ∑ i ∈ Finset.range (r + 1), if i * s + k = r then
    (algebraMap ℚ K (i.factorial : ℚ)⁻¹) •
      (((LieAlgebra.ad K (paramFieldLieSubalgebra (F := K) Ltilde)
        (homolStepGen Ltilde lam s a))^[i]) (levelProj Ltilde k a)) else 0

/-- Definitional unfolding of `algALevelTerm`. -/
theorem algALevelTerm_def (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K) (s : ℕ)
    (a : paramFieldLieSubalgebra (F := K) Ltilde) (r : ℕ) :
    algALevelTerm Ltilde lam s a r =
      ∑ k ∈ Finset.range (r + 1), ∑ i ∈ Finset.range (r + 1), if i * s + k = r then
        (algebraMap ℚ K (i.factorial : ℚ)⁻¹) •
          (((LieAlgebra.ad K (paramFieldLieSubalgebra (F := K) Ltilde)
            (homolStepGen Ltilde lam s a))^[i]) (levelProj Ltilde k a)) else 0 := rfl

theorem algALevelTerm_mem_levelSubmodule (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (s : ℕ) (a : paramFieldLieSubalgebra (F := K) Ltilde) (r : ℕ) :
    algALevelTerm Ltilde lam s a r ∈ levelSubmodule Ltilde r := by
  refine Submodule.sum_mem _ fun k _ ↦ Submodule.sum_mem _ fun i _ ↦ ?_; split_ifs with heq
  · rw [← heq]; exact Submodule.smul_mem _ _ (iterate_ad_mem_levelSubmodule
      (homolStepGen_mem_levelSubmodule Ltilde lam s a) (levelProj_mem_levelSubmodule Ltilde k a) i)
  · exact Submodule.zero_mem _

/-- Repaired step `s` of Algorithm A truncated at level `m`. -/
def algAStep (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K) (m s : ℕ)
    (a : paramFieldLieSubalgebra (F := K) Ltilde) : paramFieldLieSubalgebra (F := K) Ltilde :=
  ∑ r ∈ Finset.range (m + 1), algALevelTerm Ltilde lam s a r

/-- Definitional unfolding of `algAStep`. -/
theorem algAStep_def (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K) (m s : ℕ)
    (a : paramFieldLieSubalgebra (F := K) Ltilde) :
    algAStep Ltilde lam m s a = ∑ r ∈ Finset.range (m + 1), algALevelTerm Ltilde lam s a r := rfl

@[simp] theorem levelProj_algAStep_of_le (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    {m r : ℕ} (hrm : r ≤ m) (s : ℕ) (a : paramFieldLieSubalgebra (F := K) Ltilde) :
    levelProj Ltilde r (algAStep Ltilde lam m s a) = algALevelTerm Ltilde lam s a r := by
  rw [algAStep, map_sum, Finset.sum_eq_single r]
  · exact levelProj_eq_self_of_mem (algALevelTerm_mem_levelSubmodule Ltilde lam s a r)
  · intro t _ htr; exact levelProj_eq_zero_of_mem_levelSubmodule_ne r t htr.symm
      (algALevelTerm_mem_levelSubmodule Ltilde lam s a t)
  · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hrm)) hn

theorem levelProj_algAStep_of_gt (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    {m r : ℕ} (hmr : m < r) (s : ℕ) (a : paramFieldLieSubalgebra (F := K) Ltilde) :
    levelProj Ltilde r (algAStep Ltilde lam m s a) = 0 := by
  rw [algAStep, map_sum]
  exact Finset.sum_eq_zero fun t ht ↦ levelProj_eq_zero_of_mem_levelSubmodule_ne r t
    (by have := Finset.mem_range.mp ht; omega) (algALevelTerm_mem_levelSubmodule Ltilde lam s a t)

/-- `algAStep` agrees up to level `m` with the exact Lie pullback `pullback (expFlow h_s) a`. -/
theorem levelProj_algAStep_eq_pullback (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    {m s r : ℕ} (hs : 1 ≤ s) (hrm : r ≤ m) (a : paramFieldLieSubalgebra (F := K) Ltilde)
    (hb2 : (homolStepGen Ltilde lam s a).1 ∈ Dynamics.FormalVectorField.vanishingSubmodule (Fin n)
      (MvPowerSeries (Fin ℓ) K) 2) :
    levelProj Ltilde r (algAStep Ltilde lam m s a) = levelProj Ltilde r
      ⟨Dynamics.FormalVectorField.pullback
          (Dynamics.FormalVectorField.expFlow (homolStepGen Ltilde lam s a).1 hb2) a.1,
        pullback_expFlow_memParamField (homolStepGen Ltilde lam s a) a hb2⟩ := by
  have heq : (⟨Dynamics.FormalVectorField.pullback
        (Dynamics.FormalVectorField.expFlow (homolStepGen Ltilde lam s a).1 hb2) a.1,
      pullback_expFlow_memParamField (homolStepGen Ltilde lam s a) a hb2⟩ :
        paramFieldLieSubalgebra (F := K) Ltilde) =
      expAdSub (homolStepGen Ltilde lam s a) a hb2 :=
    Subtype.ext (Dynamics.FormalVectorField.pullback_expFlow_eq_expAd _ a.1 hb2)
  rw [heq, levelProj_algAStep_of_le Ltilde lam hrm s a, levelProj_expAdSub Ltilde hs _ a hb2
    (homolStepGen_mem_levelSubmodule Ltilde lam s a) r]; rfl

/-- Repaired Algorithm A decomposition at level `r` separating `a_r` (`i = 0`) from the
higher adjoint terms `i ≥ 1, k < r`. -/
theorem algALevelTerm_of_lt (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K) {s r : ℕ}
    (hs : 1 ≤ s) (a : paramFieldLieSubalgebra (F := K) Ltilde) :
    algALevelTerm Ltilde lam s a r = levelProj Ltilde r a +
      ∑ k ∈ Finset.range r, ∑ i ∈ Finset.Icc 1 ((r - k) / s), if i * s + k = r then
        (algebraMap ℚ K (i.factorial : ℚ)⁻¹) •
          (((LieAlgebra.ad K (paramFieldLieSubalgebra (F := K) Ltilde)
            (homolStepGen Ltilde lam s a))^[i]) (levelProj Ltilde k a)) else 0 := by
  rw [algALevelTerm, Finset.sum_range_succ, add_comm,
    sum_range_mul_add_eq (Nat.zero_le r) (fun i ↦ ⟨fun h ↦ by
      rcases Nat.eq_zero_or_pos i with rfl | hi; · rfl
      · have := Nat.le_mul_of_pos_left s hi; omega, fun h ↦ by subst h; simp⟩)]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, map_one, one_smul, Function.iterate_zero,
    id_eq]; congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
  have hhi : (r - k) / s ≤ r := Nat.le_trans (Nat.div_le_self _ _) (Nat.sub_le r k)
  have hIco : Finset.Ico (0 + 1) r.succ = Finset.Icc 1 r := by
    ext x; simp [Finset.mem_Ico, Finset.mem_Icc]
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos r),
    ite_eq_right (by omega), zero_add, hIco]; symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hhi) fun i hi1 hi2 ↦ ?_
  rw [Finset.mem_Icc] at hi1 hi2
  have hmul : r - k < i * s := (Nat.div_lt_iff_lt_mul hs).mp (by omega)
  rw [ite_eq_right (by omega)]

/-- Helper recursion running repaired Algorithm A for steps `1, ..., k` with truncation `m`. -/
def algARunAux (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K) (m : ℕ) :
    ℕ → paramFieldLieSubalgebra (F := K) Ltilde → paramFieldLieSubalgebra (F := K) Ltilde
  | 0, a => ∑ r ∈ Finset.range (m + 1), levelProj Ltilde r a
  | k + 1, a => algAStep Ltilde lam m (k + 1) (algARunAux Ltilde lam m k a)

/-- Base step (`k = 0`) of `algARunAux`. -/
theorem algARunAux_zero (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K) (m : ℕ)
    (a : paramFieldLieSubalgebra (F := K) Ltilde) :
    algARunAux Ltilde lam m 0 a = ∑ r ∈ Finset.range (m + 1), levelProj Ltilde r a := rfl

/-- Inductive step (`k + 1`) of `algARunAux`. -/
theorem algARunAux_succ (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K) (m k : ℕ)
    (a : paramFieldLieSubalgebra (F := K) Ltilde) :
    algARunAux Ltilde lam m (k + 1) a =
      algAStep Ltilde lam m (k + 1) (algARunAux Ltilde lam m k a) := rfl

/-- Full run of repaired Algorithm A for `s = 1, ..., m`. -/
def algARun (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K) (m : ℕ)
    (a : paramFieldLieSubalgebra (F := K) Ltilde) : paramFieldLieSubalgebra (F := K) Ltilde :=
  algARunAux Ltilde lam m m a

/-- Definitional unfolding of `algARun`. -/
theorem algARun_def (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K) (m : ℕ)
    (a : paramFieldLieSubalgebra (F := K) Ltilde) :
    algARun Ltilde lam m a = algARunAux Ltilde lam m m a := rfl

omit [CharZero K] in
/-- Any level-`s` (`1 ≤ s`) homological generator lies in `vanishingSubmodule 2`. -/
theorem homolStepGen_vanishing_two (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (hsum : ∀ q : Fin ℓ, 1 ≤ ∑ j : Fin n, Ltilde q j) {s : ℕ} (hs : 1 ≤ s)
    (a : paramFieldLieSubalgebra (F := K) Ltilde) :
    (homolStepGen Ltilde lam s a).1 ∈ Dynamics.FormalVectorField.vanishingSubmodule (Fin n)
      (MvPowerSeries (Fin ℓ) K) 2 :=
  Dynamics.FormalVectorField.vanishingSubmodule_antitone (by omega : 2 ≤ s + 1)
    (mem_vanishingSubmodule_succ_of_mem_levelGeSubmodule hsum
      (levelSubmodule_le_levelGeSubmodule Ltilde s (homolStepGen_mem_levelSubmodule _ _ _ _)))

/-- Sequential exact Lie normalization transforms `a^{(0)} = a`,
`a^{(k+1)} = exp(h_{k+1})^* a^{(k)}`. -/
def exactPullbackSeq (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (hsum : ∀ q : Fin ℓ, 1 ≤ ∑ j : Fin n, Ltilde q j) :
    ℕ → paramFieldLieSubalgebra (F := K) Ltilde → paramFieldLieSubalgebra (F := K) Ltilde
  | 0, a => a
  | k + 1, a =>
    let ak := exactPullbackSeq Ltilde lam hsum k a
    let hk := homolStepGen Ltilde lam (k + 1) ak
    let hbk := homolStepGen_vanishing_two Ltilde lam hsum (Nat.succ_pos k) ak
    ⟨Dynamics.FormalVectorField.pullback (Dynamics.FormalVectorField.expFlow hk.1 hbk) ak.1,
      pullback_expFlow_memParamField hk ak hbk⟩

/-- Composition of the exact Lie coordinate automorphisms `exp(h_1) * ... * exp(h_k)`. -/
def exactNormAuto (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (hsum : ∀ q : Fin ℓ, 1 ≤ ∑ j : Fin n, Ltilde q j) :
    ℕ → paramFieldLieSubalgebra (F := K) Ltilde →
      MvPowerSeries.CoordAuto (Fin n) (MvPowerSeries (Fin ℓ) K)
  | 0, _ => 1
  | k + 1, a =>
    let ak := exactPullbackSeq Ltilde lam hsum k a
    let hk := homolStepGen Ltilde lam (k + 1) ak
    let hbk := homolStepGen_vanishing_two Ltilde lam hsum (Nat.succ_pos k) ak
    exactNormAuto Ltilde lam hsum k a * Dynamics.FormalVectorField.expFlow hk.1 hbk

theorem exactNormAuto_mem_congruenceSubgroup_one (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (lam : Fin n → K) (hsum : ∀ q : Fin ℓ, 1 ≤ ∑ j : Fin n, Ltilde q j) (k : ℕ)
    (a : paramFieldLieSubalgebra (F := K) Ltilde) :
    exactNormAuto Ltilde lam hsum k a ∈
      MvPowerSeries.CoordAuto.congruenceSubgroup (Fin n) (MvPowerSeries (Fin ℓ) K) 1 := by
  induction k with
  | zero => exact Subgroup.one_mem _
  | succ k ih =>
    exact Subgroup.mul_mem _ ih (Dynamics.FormalVectorField.expFlow_mem_congruenceSubgroup_one _ _)

theorem exactPullbackSeq_eq_pullback_exactNormAuto (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (lam : Fin n → K) (hsum : ∀ q : Fin ℓ, 1 ≤ ∑ j : Fin n, Ltilde q j) (k : ℕ)
    (a : paramFieldLieSubalgebra (F := K) Ltilde) :
    (exactPullbackSeq Ltilde lam hsum k a).1 =
      Dynamics.FormalVectorField.pullback (exactNormAuto Ltilde lam hsum k a) a.1 := by
  induction k with
  | zero => simp [exactPullbackSeq, exactNormAuto]
  | succ k ih =>
    simp only [exactPullbackSeq, exactNormAuto, Dynamics.FormalVectorField.pullback_mul]; rw [ih]

omit [CharZero K] in
private lemma homolStepGen_congr_levelProj (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (s : ℕ) {u v : paramFieldLieSubalgebra (F := K) Ltilde}
    (huv : levelProj Ltilde s u = levelProj Ltilde s v) :
    homolStepGen Ltilde lam s u = homolStepGen Ltilde lam s v := by
  apply Subtype.ext; refine ext_paramVecCoeff (homolStepGen Ltilde lam s u).2
    (homolStepGen Ltilde lam s v).2 (funext fun μ ↦ ?_)
  rw [paramVecCoeff_homolStepGen, paramVecCoeff_homolStepGen]
  by_cases hc : μ.degree = s ∧ ¬ IsParamResonant Ltilde lam μ
  · rw [ite_eq_left hc, ite_eq_left hc]
    have h := congrArg (fun w : paramFieldLieSubalgebra (F := K) Ltilde ↦
      paramVecCoeff Ltilde w.1 μ) huv
    rw [paramVecCoeff_levelProj, paramVecCoeff_levelProj, ite_eq_left hc.1, ite_eq_left hc.1] at h
    rw [h]
  · rw [ite_eq_right hc, ite_eq_right hc]

private lemma algALevelTerm_congr_levelProj (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (s r : ℕ) {u v : paramFieldLieSubalgebra (F := K) Ltilde}
    (huv : ∀ t ≤ max r s, levelProj Ltilde t u = levelProj Ltilde t v) :
    algALevelTerm Ltilde lam s u r = algALevelTerm Ltilde lam s v r := by
  have hg := homolStepGen_congr_levelProj Ltilde lam s (huv s (le_max_right r s))
  refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hg, huv k (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) (le_max_left r s))]

/-- At every step `k ≤ m`, `algARunAux` agrees with `exactPullbackSeq` at all levels `r ≤ m`. -/
theorem levelProj_algARunAux_eq_exactPullbackSeq (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (lam : Fin n → K) (hsum : ∀ q : Fin ℓ, 1 ≤ ∑ j : Fin n, Ltilde q j) (m : ℕ) :
    ∀ k ≤ m, ∀ (a : paramFieldLieSubalgebra (F := K) Ltilde),
      (∀ r ≤ m, levelProj Ltilde r (algARunAux Ltilde lam m k a) =
          levelProj Ltilde r (exactPullbackSeq Ltilde lam hsum k a)) ∧
        levelProj Ltilde 0 (exactPullbackSeq Ltilde lam hsum k a) = levelProj Ltilde 0 a := by
  intro k hk a; induction k with
  | zero =>
    refine ⟨fun r hrm ↦ ?_, rfl⟩; simp only [algARunAux, exactPullbackSeq, map_sum]
    rw [Finset.sum_eq_single r]
    · rw [levelProj_levelProj, ite_eq_left rfl]
    · intro t _ htr; rw [levelProj_levelProj, ite_eq_right htr.symm]
    · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hrm)) hn
  | succ k ih =>
    obtain ⟨ih_r, ih_0⟩ := ih (Nat.le_of_succ_le hk)
    set u := algARunAux Ltilde lam m k a; set v := exactPullbackSeq Ltilde lam hsum k a
    have hbk := homolStepGen_vanishing_two Ltilde lam hsum (Nat.succ_pos k) v
    have h0_succ : levelProj Ltilde 0 (exactPullbackSeq Ltilde lam hsum (k + 1) a) =
        levelProj Ltilde 0 a := by
      have hexp : exactPullbackSeq Ltilde lam hsum (k + 1) a =
          expAdSub (homolStepGen Ltilde lam (k + 1) v) v hbk :=
        Subtype.ext (Dynamics.FormalVectorField.pullback_expFlow_eq_expAd _ v.1 hbk)
      rw [hexp, levelProj_expAdSub_of_lt Ltilde (Nat.succ_pos k) _ v hbk
        (homolStepGen_mem_levelSubmodule Ltilde lam (k + 1) v) (Nat.succ_pos k), ih_0]
    refine ⟨fun r hrm ↦ ?_, h0_succ⟩
    have hcongr := algALevelTerm_congr_levelProj Ltilde lam (k + 1) r fun t ht ↦
      ih_r t (le_trans ht (max_le hrm hk))
    rw [algARunAux, levelProj_algAStep_of_le Ltilde lam hrm (k + 1) u, hcongr,
      ← levelProj_algAStep_of_le Ltilde lam hrm (k + 1) v]
    exact levelProj_algAStep_eq_pullback Ltilde lam (Nat.succ_pos k) hrm v hbk

/-- `algARun` agrees with the exact sequential Lie transform at all levels `r ≤ m`. -/
theorem algARun_eq_exactPullbackSeq_levelProj (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (hsum : ∀ q : Fin ℓ, 1 ≤ ∑ j : Fin n, Ltilde q j) (m : ℕ)
    (a : paramFieldLieSubalgebra (F := K) Ltilde) {r : ℕ} (hrm : r ≤ m) :
    levelProj Ltilde r (algARun Ltilde lam m a) =
      levelProj Ltilde r (exactPullbackSeq Ltilde lam hsum m a) :=
  (levelProj_algARunAux_eq_exactPullbackSeq Ltilde lam hsum m m le_rfl a).1 r hrm

/-- `algARun` agrees with `exactPullbackSeq` modulo `levelGeSubmodule Ltilde (m + 1)`. -/
theorem algARun_sub_exactPullbackSeq_mem_levelGeSubmodule (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (lam : Fin n → K) (hsum : ∀ q : Fin ℓ, 1 ≤ ∑ j : Fin n, Ltilde q j) (m : ℕ)
    (a : paramFieldLieSubalgebra (F := K) Ltilde) :
    algARun Ltilde lam m a - exactPullbackSeq Ltilde lam hsum m a ∈
      levelGeSubmodule Ltilde (m + 1) := by
  rw [mem_levelGeSubmodule_iff_levelProj]; intro r hr
  rw [map_sub, algARun_eq_exactPullbackSeq_levelProj Ltilde lam hsum m a (Nat.lt_succ_iff.mp hr),
    sub_self]

/-- Every step of `exactPullbackSeq` (and hence `algARun`) achieves level normal form up to `k`. -/
theorem isLevelNormalFormUpTo_exactPullbackSeq (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (lam : Fin n → K) (hsum : ∀ q : Fin ℓ, 1 ≤ ∑ j : Fin n, Ltilde q j) (k : ℕ)
    (a : paramFieldLieSubalgebra (F := K) Ltilde)
    (ha0 : levelProj Ltilde 0 a =
      ⟨Dynamics.FormalVectorField.diagLinear (R := MvPowerSeries (Fin ℓ) K)
        (MvPowerSeries.C ∘ lam), memParamField_diagLinear Ltilde lam⟩) :
    IsLevelNormalFormUpTo Ltilde lam k (exactPullbackSeq Ltilde lam hsum k a) ∧
      levelProj Ltilde 0 (exactPullbackSeq Ltilde lam hsum k a) = levelProj Ltilde 0 a := by
  induction k with
  | zero => exact ⟨isLevelNormalFormUpTo_zero Ltilde lam a, rfl⟩
  | succ k ih =>
    obtain ⟨ih_nf, ih_0⟩ := ih
    have h0' : levelProj Ltilde 0 (exactPullbackSeq Ltilde lam hsum k a) =
        ⟨Dynamics.FormalVectorField.diagLinear (R := MvPowerSeries (Fin ℓ) K)
          (MvPowerSeries.C ∘ lam), memParamField_diagLinear Ltilde lam⟩ := ih_0.trans ha0
    have hth := th_nf Ltilde hsum lam (Nat.succ_pos k) (exactPullbackSeq Ltilde lam hsum k a)
      h0' (by simpa using ih_nf)
    exact ⟨hth.2.2, (hth.1 0 (Nat.succ_pos k)).trans ih_0⟩

/-- `algARun Ltilde lam m a` is in normal form up to level `m`. -/
theorem isLevelNormalFormUpTo_algARun (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (hsum : ∀ q : Fin ℓ, 1 ≤ ∑ j : Fin n, Ltilde q j) (m : ℕ)
    (a : paramFieldLieSubalgebra (F := K) Ltilde)
    (ha0 : levelProj Ltilde 0 a =
      ⟨Dynamics.FormalVectorField.diagLinear (R := MvPowerSeries (Fin ℓ) K)
        (MvPowerSeries.C ∘ lam), memParamField_diagLinear Ltilde lam⟩) :
    IsLevelNormalFormUpTo Ltilde lam m (algARun Ltilde lam m a) := by
  have hnf := (isLevelNormalFormUpTo_exactPullbackSeq Ltilde lam hsum m a ha0).1
  intro μ h1 hμm hnr
  have hcoeff := congrArg (fun w : paramFieldLieSubalgebra (F := K) Ltilde ↦
      paramVecCoeff Ltilde w.1 μ) (algARun_eq_exactPullbackSeq_levelProj Ltilde lam hsum m a hμm)
  rw [paramVecCoeff_levelProj, paramVecCoeff_levelProj, ite_eq_left (rfl : μ.degree = μ.degree),
    ite_eq_left (rfl : μ.degree = μ.degree)] at hcoeff; rw [hcoeff]; exact hnf μ h1 hμm hnr

end AlgorithmA

/-! ### 6. Order bound (`pro_nf_k`), polynomial normalizations, and homogeneous-degree comparison -/

section OrderBoundAndPolynomials

variable {F : Type*} [CommRing F] {ℓ n : ℕ}

/-- Order-bound proposition: when every row sum of `Ltilde` is at least `1`, level normal form up
to level `s` implies Poincar\'e--Dulac normal form up to total degree `s + 1`. -/
theorem pro_nf_k {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    (hsum : ∀ q : Fin ℓ, 1 ≤ ∑ j : Fin n, Ltilde q j) {lam : Fin n → F} {s : ℕ}
    {a : paramFieldLieSubalgebra (F := F) Ltilde} (ha : IsLevelNormalFormUpTo Ltilde lam s a) :
    Dynamics.FormalVectorField.IsNormalFormUpTo (MvPowerSeries.C (σ := Fin ℓ) ∘ lam)
      (s + 1) a.1 := by
  intro j d hd2 hds hnr; refine MvPowerSeries.ext fun μ ↦ ?_
  rw [coeff_eq_paramVecCoeff a.2, map_zero]; split_ifs with hd
  · have h1 := ne_zero_of_shiftExp_deg_two_le hd2 hd
    have hsum_d := degree_eq_sum_paramExpMap_add_one (congrFun hd)
    have hle := degree_le_sum_paramExpMap hsum μ
    exact congrFun (ha μ h1 (by omega) fun hp ↦ hnr (lem2 hp j d (congrFun hd))) j
  · rfl

section PolynomialCor

variable {K : Type*} [Field K] [CharZero K] {ℓ n : ℕ}

theorem isNormalFormUpTo_exactPullbackSeq (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (hsum : ∀ q : Fin ℓ, 1 ≤ ∑ j : Fin n, Ltilde q j) (k : ℕ)
    (a : paramFieldLieSubalgebra (F := K) Ltilde)
    (ha0 : levelProj Ltilde 0 a =
      ⟨Dynamics.FormalVectorField.diagLinear (R := MvPowerSeries (Fin ℓ) K)
        (MvPowerSeries.C ∘ lam), memParamField_diagLinear Ltilde lam⟩) :
    Dynamics.FormalVectorField.IsNormalFormUpTo (MvPowerSeries.C (σ := Fin ℓ) ∘ lam)
      (k + 1) (exactPullbackSeq Ltilde lam hsum k a).1 :=
  pro_nf_k hsum (isLevelNormalFormUpTo_exactPullbackSeq Ltilde lam hsum k a ha0).1

theorem isNormalFormUpTo_algARun (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (hsum : ∀ q : Fin ℓ, 1 ≤ ∑ j : Fin n, Ltilde q j) (m : ℕ)
    (a : paramFieldLieSubalgebra (F := K) Ltilde)
    (ha0 : levelProj Ltilde 0 a =
      ⟨Dynamics.FormalVectorField.diagLinear (R := MvPowerSeries (Fin ℓ) K)
        (MvPowerSeries.C ∘ lam), memParamField_diagLinear Ltilde lam⟩) :
    Dynamics.FormalVectorField.IsNormalFormUpTo (MvPowerSeries.C (σ := Fin ℓ) ∘ lam)
      (m + 1) (algARun Ltilde lam m a).1 :=
  pro_nf_k hsum (isLevelNormalFormUpTo_algARun Ltilde lam hsum m a ha0)

/-- Total-degree `< D` polynomial truncation of a coordinate automorphism in `K_1(σ, R)`. -/
def truncCoordAuto {σ R : Type*} [CommRing R] [Finite σ] (φ : MvPowerSeries.CoordAuto σ R)
    (D : ℕ) (hD : 2 ≤ D) (hφ : φ ∈ MvPowerSeries.CoordAuto.congruenceSubgroup σ R 1) :
    MvPowerSeries.CoordAuto σ R :=
  ⟨fun i ↦ ((φ i).truncTotal D : MvPowerSeries σ R),
    Dynamics.FormalVectorField.isFormalCoordAuto_of_two_le_order_sub_X fun i ↦
      MvPowerSeries.nat_le_order fun e he ↦ by
        have hord := (MvPowerSeries.CoordAuto.mem_congruenceSubgroup_iff_order.mp hφ) i
        have hc0 := MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr he) hord)
        rw [map_sub, MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal_eq_ite,
          ite_eq_left (lt_of_lt_of_le he hD), ← map_sub]; exact hc0⟩

theorem le_order_truncCoordAuto_sub {σ R : Type*} [CommRing R] [Finite σ]
    (φ : MvPowerSeries.CoordAuto σ R) (D : ℕ) (hD : 2 ≤ D)
    (hφ : φ ∈ MvPowerSeries.CoordAuto.congruenceSubgroup σ R 1) (i : σ) :
    (D : ℕ∞) ≤ ((truncCoordAuto φ D hD hφ) i - φ i).order :=
  MvPowerSeries.nat_le_order fun e he ↦ by
    change MvPowerSeries.coeff e (((φ i).truncTotal D : MvPowerSeries σ R) - φ i) = 0
    rw [map_sub, MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal_eq_ite,
      ite_eq_left he, sub_self]

theorem truncCoordAuto_mem_congruenceSubgroup_one {σ R : Type*} [CommRing R] [Finite σ]
    (φ : MvPowerSeries.CoordAuto σ R) (D : ℕ) (hD : 2 ≤ D)
    (hφ : φ ∈ MvPowerSeries.CoordAuto.congruenceSubgroup σ R 1) :
    truncCoordAuto φ D hD hφ ∈ MvPowerSeries.CoordAuto.congruenceSubgroup σ R 1 := by
  rw [MvPowerSeries.CoordAuto.mem_congruenceSubgroup_iff_order]; intro i
  refine MvPowerSeries.nat_le_order fun e he ↦ ?_
  have hord := (MvPowerSeries.CoordAuto.mem_congruenceSubgroup_iff_order.mp hφ) i
  have hc0 := MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr he) hord)
  change MvPowerSeries.coeff e (((φ i).truncTotal D : MvPowerSeries σ R) - MvPowerSeries.X i) = 0
  rw [map_sub, MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal_eq_ite,
    ite_eq_left (lt_of_lt_of_le he hD), ← map_sub]; exact hc0

/-- Degree-`< D` polynomial truncation of the `k`-th step automorphism `exp(h_{k+1})`. -/
def polyStepAuto (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (hsum : ∀ q : Fin ℓ, 1 ≤ ∑ j : Fin n, Ltilde q j) (D : ℕ) (hD : 2 ≤ D) (k : ℕ)
    (a : paramFieldLieSubalgebra (F := K) Ltilde) :
    MvPowerSeries.CoordAuto (Fin n) (MvPowerSeries (Fin ℓ) K) :=
  let ak := exactPullbackSeq Ltilde lam hsum k a
  let hk := homolStepGen Ltilde lam (k + 1) ak
  let hbk := homolStepGen_vanishing_two Ltilde lam hsum (Nat.succ_pos k) ak
  truncCoordAuto (Dynamics.FormalVectorField.expFlow hk.1 hbk) D hD
    (Dynamics.FormalVectorField.expFlow_mem_congruenceSubgroup_one _ _)

/-- Composition of the polynomial step automorphisms `polyStepAuto ... 0 * ... * (k - 1)`. -/
def truncNormAuto (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (hsum : ∀ q : Fin ℓ, 1 ≤ ∑ j : Fin n, Ltilde q j) (D : ℕ) (hD : 2 ≤ D) :
    ℕ → paramFieldLieSubalgebra (F := K) Ltilde →
      MvPowerSeries.CoordAuto (Fin n) (MvPowerSeries (Fin ℓ) K)
  | 0, _ => 1
  | k + 1, a => truncNormAuto Ltilde lam hsum D hD k a * polyStepAuto Ltilde lam hsum D hD k a

private lemma truncNormAuto_eq_foldl (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (hsum : ∀ q : Fin ℓ, 1 ≤ ∑ j : Fin n, Ltilde q j) (D : ℕ) (hD : 2 ≤ D) (k : ℕ)
    (a : paramFieldLieSubalgebra (F := K) Ltilde) :
    truncNormAuto Ltilde lam hsum D hD k a =
      Fin.foldl k (fun acc (i : Fin k) ↦ acc * polyStepAuto Ltilde lam hsum D hD i.1 a) 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [truncNormAuto, Fin.foldl_succ_last, Fin.val_last]
    simp only [Fin.val_castSucc]; rw [ih]

theorem pullback_truncNormAuto_sub_exactPullbackSeq (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (lam : Fin n → K) (hsum : ∀ q : Fin ℓ, 1 ≤ ∑ j : Fin n, Ltilde q j) (D : ℕ) (hD : 2 ≤ D)
    (k : ℕ) (a : paramFieldLieSubalgebra (F := K) Ltilde) :
    Dynamics.FormalVectorField.pullback (truncNormAuto Ltilde lam hsum D hD k a) a.1 -
      (exactPullbackSeq Ltilde lam hsum k a).1 ∈
        Dynamics.FormalVectorField.vanishingSubmodule (Fin n) (MvPowerSeries (Fin ℓ) K) D := by
  induction k with
  | zero => simp [truncNormAuto, exactPullbackSeq]
  | succ k ih =>
    set ak := exactPullbackSeq Ltilde lam hsum k a
    set hk := homolStepGen Ltilde lam (k + 1) ak
    set hbk := homolStepGen_vanishing_two Ltilde lam hsum (Nat.succ_pos k) ak
    set P := Dynamics.FormalVectorField.pullback (truncNormAuto Ltilde lam hsum D hD k a) a.1
    set H := polyStepAuto Ltilde lam hsum D hD k a
    set G := Dynamics.FormalVectorField.expFlow hk.1 hbk
    have hsplit : Dynamics.FormalVectorField.pullback H P -
        Dynamics.FormalVectorField.pullback G ak.1 =
        (Dynamics.FormalVectorField.pullback H P - Dynamics.FormalVectorField.pullback G P) +
        Dynamics.FormalVectorField.pullback G (P - ak.1) := by
      rw [Dynamics.FormalVectorField.pullback_sub]; abel
    change Dynamics.FormalVectorField.pullback (truncNormAuto Ltilde lam hsum D hD k a * H) a.1 -
      Dynamics.FormalVectorField.pullback G ak.1 ∈ _
    rw [Dynamics.FormalVectorField.pullback_mul, hsplit]
    refine Submodule.add_mem _ ?_ (Dynamics.FormalVectorField.pullback_mem_vanishingSubmodule G ih)
    exact Dynamics.FormalVectorField.pullback_sub_pullback_mem_vanishingSubmodule
      (fun i ↦ le_order_truncCoordAuto_sub G D hD
        (Dynamics.FormalVectorField.expFlow_mem_congruenceSubgroup_one _ _) i)
      (Dynamics.FormalVectorField.pullback_mem_vanishingSubmodule _
        (mem_vanishingSubmodule_one_of_memParamField a.2))

private lemma sum_paramExpMap_le_mul_rowBound (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (μ : Fin ℓ →₀ ℕ) :
    ∑ i : Fin n, paramExpMap Ltilde μ i ≤ (μ.degree : ℤ) *
      ((1 + Finset.univ.sup fun q : Fin ℓ ↦ Int.natAbs (∑ j : Fin n, Ltilde q j) : ℕ) : ℤ) := by
  have hsum : ∑ i : Fin n, paramExpMap Ltilde μ i =
      ∑ q : Fin ℓ, (μ q : ℤ) * ∑ j : Fin n, Ltilde q j := by
    simp only [paramExpMap_apply]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [← Finset.mul_sum]
  have hd : μ.degree = ∑ q : Fin ℓ, μ q := Finsupp.sum_fintype μ (fun _ n ↦ n) (fun _ ↦ rfl)
  rw [hsum, hd]; push_cast; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg _)
  exact le_trans Int.le_natAbs (Int.ofNat_le.mpr (le_trans
    (Finset.le_sup (f := fun q : Fin ℓ ↦ Int.natAbs (∑ j : Fin n, Ltilde q j))
      (Finset.mem_univ q)) (Nat.le_add_left _ 1)))

private def HasParamWeight (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (w : Fin n → ℤ) (p : MvPowerSeries (Fin n) (MvPowerSeries (Fin ℓ) F)) : Prop :=
  ∀ (d : Fin n →₀ ℕ) (μ : Fin ℓ →₀ ℕ),
    MvPowerSeries.coeff μ (MvPowerSeries.coeff d p) ≠ 0 →
      ∀ j : Fin n, (d j : ℤ) = w j + paramExpMap Ltilde μ j

private def IsParamCoordMap (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (φ : Fin n → MvPowerSeries (Fin n) (MvPowerSeries (Fin ℓ) F)) : Prop :=
  ∀ i : Fin n, HasParamWeight Ltilde (Pi.single i 1) (φ i)

private lemma hasParamWeight_zero (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (w : Fin n → ℤ) :
    HasParamWeight Ltilde w (0 : MvPowerSeries (Fin n) (MvPowerSeries (Fin ℓ) F)) :=
  fun _ _ hμ ↦ by simp at hμ

private lemma HasParamWeight.add {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {w : Fin n → ℤ}
    {p q : MvPowerSeries (Fin n) (MvPowerSeries (Fin ℓ) F)}
    (hp : HasParamWeight Ltilde w p) (hq : HasParamWeight Ltilde w q) :
    HasParamWeight Ltilde w (p + q) := fun d μ hμ ↦ by
  rw [map_add, map_add] at hμ
  by_cases hp0 : MvPowerSeries.coeff μ (MvPowerSeries.coeff d p) = 0
  · rw [hp0, zero_add] at hμ; exact hq d μ hμ
  · exact hp d μ hp0

private lemma HasParamWeight.neg {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {w : Fin n → ℤ}
    {p : MvPowerSeries (Fin n) (MvPowerSeries (Fin ℓ) F)}
    (hp : HasParamWeight Ltilde w p) : HasParamWeight Ltilde w (-p) := fun d μ hμ ↦ by
  rw [map_neg, map_neg, neg_ne_zero] at hμ; exact hp d μ hμ

private lemma HasParamWeight.sub {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {w : Fin n → ℤ}
    {p q : MvPowerSeries (Fin n) (MvPowerSeries (Fin ℓ) F)}
    (hp : HasParamWeight Ltilde w p) (hq : HasParamWeight Ltilde w q) :
    HasParamWeight Ltilde w (p - q) := by
  rw [sub_eq_add_neg]; exact hp.add hq.neg

private lemma hasParamWeight_sum {ι : Type*} (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (w : Fin n → ℤ)
    (s : Finset ι) (f : ι → MvPowerSeries (Fin n) (MvPowerSeries (Fin ℓ) F))
    (hf : ∀ x ∈ s, HasParamWeight Ltilde w (f x)) : HasParamWeight Ltilde w (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasParamWeight_zero Ltilde w
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma hasParamWeight_one (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) :
    HasParamWeight Ltilde 0 (1 : MvPowerSeries (Fin n) (MvPowerSeries (Fin ℓ) F)) :=
  fun d μ hμ j ↦ by
    rw [MvPowerSeries.coeff_one] at hμ; split_ifs at hμ with hd
    · subst hd; rw [MvPowerSeries.coeff_one] at hμ; split_ifs at hμ with hμ0
      · subst hμ0; simp
      · exact absurd rfl hμ
    · exact absurd rfl hμ

private lemma hasParamWeight_X (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (i : Fin n) :
    HasParamWeight Ltilde (Pi.single i 1)
      (MvPowerSeries.X i : MvPowerSeries (Fin n) (MvPowerSeries (Fin ℓ) F)) :=
  fun d μ hμ j ↦ by
    rw [MvPowerSeries.coeff_X] at hμ; split_ifs at hμ with hd
    · subst hd; rw [MvPowerSeries.coeff_one] at hμ; split_ifs at hμ with hμ0
      · subst hμ0; by_cases hij : i = j <;> simp [hij]
      · exact absurd rfl hμ
    · exact absurd rfl hμ

private lemma HasParamWeight.mul {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {w₁ w₂ : Fin n → ℤ}
    {p q : MvPowerSeries (Fin n) (MvPowerSeries (Fin ℓ) F)}
    (hp : HasParamWeight Ltilde w₁ p) (hq : HasParamWeight Ltilde w₂ q) :
    HasParamWeight Ltilde (w₁ + w₂) (p * q) := fun d μ hμ j ↦ by
  rw [MvPowerSeries.coeff_mul, map_sum] at hμ
  obtain ⟨⟨d₁, d₂⟩, hd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
  rw [Finset.mem_antidiagonal] at hd; rw [MvPowerSeries.coeff_mul] at hne
  obtain ⟨⟨μ₁, μ₂⟩, hμ_ad, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Finset.mem_antidiagonal] at hμ_ad
  have h1 := hp d₁ μ₁ (left_ne_zero_of_mul hne') j
  have h2 := hq d₂ μ₂ (right_ne_zero_of_mul hne') j
  subst hd hμ_ad; simp only [Finsupp.coe_add, Pi.add_apply, Nat.cast_add, paramExpMap_add]; omega

private lemma HasParamWeight.pow {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {w : Fin n → ℤ}
    {p : MvPowerSeries (Fin n) (MvPowerSeries (Fin ℓ) F)}
    (hp : HasParamWeight Ltilde w p) (r : ℕ) : HasParamWeight Ltilde (r • w) (p ^ r) := by
  induction r with
  | zero => simpa using hasParamWeight_one Ltilde
  | succ r ih => rw [pow_succ, succ_nsmul]; exact ih.mul hp

private lemma hasParamWeight_prod {ι : Type*} (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (s : Finset ι)
    (w : ι → Fin n → ℤ) (f : ι → MvPowerSeries (Fin n) (MvPowerSeries (Fin ℓ) F))
    (hf : ∀ x ∈ s, HasParamWeight Ltilde (w x) (f x)) :
    HasParamWeight Ltilde (∑ x ∈ s, w x) (∏ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasParamWeight_one Ltilde
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma HasParamWeight.pderiv {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {w : Fin n → ℤ}
    {p : MvPowerSeries (Fin n) (MvPowerSeries (Fin ℓ) F)}
    (hp : HasParamWeight Ltilde w p) (k : Fin n) :
    HasParamWeight Ltilde (w - Pi.single k 1) (MvPowerSeries.pderiv k p) := fun d μ hμ j ↦ by
  rw [MvPowerSeries.coeff_pderiv] at hμ
  have hcast : MvPowerSeries.coeff (d + Finsupp.single k 1) p * ((d k : _) + 1) =
      (d k + 1) • MvPowerSeries.coeff (d + Finsupp.single k 1) p := by
    rw [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm]
  rw [hcast, map_nsmul] at hμ
  have hne : MvPowerSeries.coeff μ (MvPowerSeries.coeff (d + Finsupp.single k 1) p) ≠ 0 :=
    fun hz ↦ by rw [hz, smul_zero] at hμ; exact hμ rfl
  have h := hp (d + Finsupp.single k 1) μ hne j
  simp only [Finsupp.coe_add, Pi.add_apply, Nat.cast_add, Pi.sub_apply] at h ⊢
  by_cases hkj : k = j
  · subst hkj; simp only [Finsupp.single_eq_same, Pi.single_eq_same, Nat.cast_one] at h ⊢; omega
  · simp only [Finsupp.single_eq_of_ne (Ne.symm hkj), Pi.single_eq_of_ne (Ne.symm hkj),
      Nat.cast_zero] at h ⊢
    omega

private lemma HasParamWeight.truncTotal {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {w : Fin n → ℤ}
    {p : MvPowerSeries (Fin n) (MvPowerSeries (Fin ℓ) F)}
    (hp : HasParamWeight Ltilde w p) (D : ℕ) :
    HasParamWeight Ltilde w
      (p.truncTotal D : MvPowerSeries (Fin n) (MvPowerSeries (Fin ℓ) F)) := fun d μ hμ ↦ by
  rw [MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal_eq_ite] at hμ
  split_ifs at hμ
  · exact hp d μ hμ
  · simp at hμ

private lemma hasParamWeight_val_of_memParamField {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    {v : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)}
    (hv : MemParamField Ltilde v) (k : Fin n) :
    HasParamWeight Ltilde (Pi.single k 1) (v.val k) := fun d μ hμ j ↦ by
  have hj := (hv k d μ (by rwa [Dynamics.FormalVectorField.coeff_def])).2 j
  rw [shiftExp_apply] at hj; by_cases hjk : j = k <;> simp [hjk] at hj ⊢ <;> omega

private lemma HasParamWeight.toDerivation {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    {b : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)}
    (hb : MemParamField Ltilde b) {w : Fin n → ℤ}
    {p : MvPowerSeries (Fin n) (MvPowerSeries (Fin ℓ) F)} (hp : HasParamWeight Ltilde w p) :
    HasParamWeight Ltilde w (Dynamics.FormalVectorField.toDerivation b p) := by
  rw [Dynamics.FormalVectorField.toDerivation_apply]
  refine hasParamWeight_sum Ltilde w Finset.univ _ fun k _ ↦ ?_
  simpa [sub_add_cancel] using (hp.pderiv k).mul (hasParamWeight_val_of_memParamField hb k)

private lemma HasParamWeight.iterate_toDerivation {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    {b : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)}
    (hb : MemParamField Ltilde b) {w : Fin n → ℤ}
    {p : MvPowerSeries (Fin n) (MvPowerSeries (Fin ℓ) F)} (hp : HasParamWeight Ltilde w p)
    (r : ℕ) :
    HasParamWeight Ltilde w (((Dynamics.FormalVectorField.toDerivation b)^[r]) p) := by
  induction r with
  | zero => exact hp
  | succ r ih => rw [Function.iterate_succ_apply']; exact ih.toDerivation hb

private lemma isParamCoordMap_expFlow (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    {b : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) K)}
    (hb : MemParamField Ltilde b)
    (hb2 : b ∈ Dynamics.FormalVectorField.vanishingSubmodule (Fin n)
      (MvPowerSeries (Fin ℓ) K) 2) :
    IsParamCoordMap Ltilde (Dynamics.FormalVectorField.expFlow b hb2) := fun i d μ hμ ↦ by
  rw [Dynamics.FormalVectorField.expFlow_apply, Dynamics.FormalVectorField.coeff_expDeriv,
    map_sum] at hμ
  obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
  have hsm : (r.factorial : ℚ)⁻¹ • MvPowerSeries.coeff d
        (((Dynamics.FormalVectorField.toDerivation b)^[r]) (MvPowerSeries.X i)) =
      MvPowerSeries.C (algebraMap ℚ K (r.factorial : ℚ)⁻¹) * MvPowerSeries.coeff d
        (((Dynamics.FormalVectorField.toDerivation b)^[r]) (MvPowerSeries.X i)) := by
    rw [Algebra.smul_def (R := ℚ) (A := MvPowerSeries (Fin ℓ) K),
      IsScalarTower.algebraMap_apply ℚ K (MvPowerSeries (Fin ℓ) K)]; rfl
  rw [hsm, MvPowerSeries.coeff_C_mul] at hr
  exact ((hasParamWeight_X Ltilde i).iterate_toDerivation hb r) d μ (right_ne_zero_of_mul hr)

private lemma HasParamWeight.subst {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {w : Fin n → ℤ}
    {g : MvPowerSeries (Fin n) (MvPowerSeries (Fin ℓ) F)} (hg : HasParamWeight Ltilde w g)
    {ψ : Fin n → MvPowerSeries (Fin n) (MvPowerSeries (Fin ℓ) F)}
    (hψ : IsParamCoordMap Ltilde ψ)
    (hψ0 : ∀ k : Fin n, MvPowerSeries.constantCoeff (ψ k) = 0) :
    HasParamWeight Ltilde w (MvPowerSeries.subst ψ g) := fun d μ hμ j ↦ by
  have hs := MvPowerSeries.hasSubst_of_constantCoeff_zero hψ0
  rw [MvPowerSeries.coeff_subst hs g d,
    finsum_eq_sum _ (MvPowerSeries.coeff_subst_finite hs g d), map_sum] at hμ
  obtain ⟨e, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
  rw [smul_eq_mul, MvPowerSeries.coeff_mul] at hne
  obtain ⟨⟨μ₁, μ₂⟩, hμ_ad, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Finset.mem_antidiagonal] at hμ_ad
  have h1 := hg e μ₁ (left_ne_zero_of_mul hne') j
  have hprod_eq : (e.prod fun k m ↦ ψ k ^ m) = ∏ k : Fin n, ψ k ^ e k :=
    Finsupp.prod_fintype e (fun k m ↦ ψ k ^ m) (fun _ ↦ pow_zero _)
  have hw_eq : (∑ k : Fin n, e k • Pi.single k (1 : ℤ)) = fun k : Fin n ↦ (e k : ℤ) := by
    ext k; simp [Pi.single_apply]
  have hprod_wt : HasParamWeight Ltilde (fun k : Fin n ↦ (e k : ℤ))
      (e.prod fun k m ↦ ψ k ^ m) := by
    rw [hprod_eq, ← hw_eq]
    exact hasParamWeight_prod Ltilde Finset.univ _ _ fun k _ ↦ (hψ k).pow (e k)
  have h2 := hprod_wt d μ₂ (right_ne_zero_of_mul hne') j; dsimp only at h2
  subst hμ_ad; simp only [paramExpMap_add, Pi.add_apply]; omega

private lemma IsParamCoordMap.coordAuto_mul {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    {φ ψ : MvPowerSeries.CoordAuto (Fin n) (MvPowerSeries (Fin ℓ) F)}
    (hφ : IsParamCoordMap Ltilde φ) (hψ : IsParamCoordMap Ltilde ψ) :
    IsParamCoordMap Ltilde (φ * ψ : MvPowerSeries.CoordAuto (Fin n) (MvPowerSeries (Fin ℓ) F)) :=
  fun i ↦ by
    rw [MvPowerSeries.CoordAuto.coe_mul, MvPowerSeries.substComp_apply]
    exact (hφ i).subst hψ ψ.constantCoeff_apply

private lemma isParamCoordMap_polyStepAuto (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (hsum : ∀ q : Fin ℓ, 1 ≤ ∑ j : Fin n, Ltilde q j) (D : ℕ) (hD : 2 ≤ D) (k : ℕ)
    (a : paramFieldLieSubalgebra (F := K) Ltilde) :
    IsParamCoordMap Ltilde (polyStepAuto Ltilde lam hsum D hD k a) := fun i ↦
  (isParamCoordMap_expFlow Ltilde
    (homolStepGen Ltilde lam (k + 1) (exactPullbackSeq Ltilde lam hsum k a)).2
    (homolStepGen_vanishing_two Ltilde lam hsum (Nat.succ_pos k) _) i).truncTotal D

private lemma isParamCoordMap_truncNormAuto (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (hsum : ∀ q : Fin ℓ, 1 ≤ ∑ j : Fin n, Ltilde q j) (D : ℕ) (hD : 2 ≤ D) (k : ℕ)
    (a : paramFieldLieSubalgebra (F := K) Ltilde) :
    IsParamCoordMap Ltilde (truncNormAuto Ltilde lam hsum D hD k a) := by
  induction k with
  | zero => exact hasParamWeight_X Ltilde
  | succ k ih => exact ih.coordAuto_mul (isParamCoordMap_polyStepAuto Ltilde lam hsum D hD k a)

private lemma truncNormAuto_mem_congruenceSubgroup_one (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (lam : Fin n → K) (hsum : ∀ q : Fin ℓ, 1 ≤ ∑ j : Fin n, Ltilde q j) (D : ℕ) (hD : 2 ≤ D)
    (k : ℕ) (a : paramFieldLieSubalgebra (F := K) Ltilde) :
    truncNormAuto Ltilde lam hsum D hD k a ∈
      MvPowerSeries.CoordAuto.congruenceSubgroup (Fin n) (MvPowerSeries (Fin ℓ) K) 1 := by
  induction k with
  | zero => exact Subgroup.one_mem _
  | succ k ih =>
    exact Subgroup.mul_mem _ ih (truncCoordAuto_mem_congruenceSubgroup_one _ D hD
      (Dynamics.FormalVectorField.expFlow_mem_congruenceSubgroup_one _ _))

private lemma exists_mvPolynomial_of_hasParamWeight
    {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} (hsum : ∀ q : Fin ℓ, 1 ≤ ∑ j : Fin n, Ltilde q j)
    (D : ℕ) {i : Fin n} {p : MvPowerSeries (Fin n) (MvPowerSeries (Fin ℓ) F)}
    (hp : HasParamWeight Ltilde (Pi.single i 1) p)
    (hdeg : ∀ d : Fin n →₀ ℕ, D ≤ d.degree → MvPowerSeries.coeff d p = 0) :
    ∃ P : MvPolynomial (Fin n) (MvPolynomial (Fin ℓ) F),
      p = (P.map MvPolynomial.coeToMvPowerSeries.ringHom :
        MvPowerSeries (Fin n) (MvPowerSeries (Fin ℓ) F)) := by
  classical
  set Sμ : Finset (Fin ℓ →₀ ℕ) := (Finsupp.finite_of_degree_le D).toFinset
  set Sd : Finset (Fin n →₀ ℕ) := (Finsupp.finite_of_degree_le D).toFinset
  let Q : (Fin n →₀ ℕ) → MvPolynomial (Fin ℓ) F := fun d ↦
    ∑ μ ∈ Sμ, MvPolynomial.monomial μ (MvPowerSeries.coeff μ (MvPowerSeries.coeff d p))
  have hQ : ∀ d : Fin n →₀ ℕ, (Q d : MvPowerSeries (Fin ℓ) F) = MvPowerSeries.coeff d p :=
    fun d ↦ MvPowerSeries.ext fun μ ↦ by
      rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_monomial]
      by_cases hμ : μ ∈ Sμ
      · rw [Finset.sum_eq_single μ
          (fun ν _ hνμ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hνμ)
          (fun hn ↦ absurd hμ hn), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      · rw [Finset.sum_eq_zero fun ν hν ↦
          ite_eq_right_iff.mpr fun (h : ν = μ) ↦ absurd (h ▸ hν) hμ]
        symm; by_contra hc
        by_cases hdD : D ≤ d.degree
        · rw [hdeg d hdD, map_zero] at hc; exact hc rfl
        · have hshift : ∀ j : Fin n, (d j : ℤ) = shiftExp i (paramExpMap Ltilde μ) j := fun j ↦ by
            have hj := hp d μ hc j; rw [shiftExp_apply]
            by_cases hji : j = i <;> simp only [hji, ↓reduceIte, Pi.single_apply] at hj ⊢ <;> omega
          have hsd := degree_eq_sum_paramExpMap_add_one hshift
          have hle := degree_le_sum_paramExpMap hsum μ
          have hμD : μ.degree ≤ D := by omega
          exact hμ ((Finsupp.finite_of_degree_le D).mem_toFinset.mpr hμD)
  refine ⟨∑ d ∈ Sd, MvPolynomial.monomial d (Q d), MvPowerSeries.ext fun d ↦ ?_⟩
  rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hd : d ∈ Sd
  · rw [Finset.sum_eq_single d (fun e _ hed ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hed)
      (fun hn ↦ absurd hd hn), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact (hQ d).symm
  · rw [Finset.sum_eq_zero (fun e he ↦
      ite_eq_right_iff.mpr fun (h : e = d) ↦ absurd (h ▸ he) hd), map_zero]
    have hdD : D ≤ d.degree := by
      by_contra hlt
      exact hd ((Finsupp.finite_of_degree_le D).mem_toFinset.mpr (le_of_lt (Nat.lt_of_not_ge hlt)))
    exact hdeg d hdD

private lemma memParamField_pullback_of_isParamCoordMap {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    {Φ : MvPowerSeries.CoordAuto (Fin n) (MvPowerSeries (Fin ℓ) F)}
    (hΦ_wt : IsParamCoordMap Ltilde Φ)
    (hΦ_cong : Φ ∈ MvPowerSeries.CoordAuto.congruenceSubgroup (Fin n) (MvPowerSeries (Fin ℓ) F) 1)
    {v : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)}
    (hv : MemParamField Ltilde v) :
    MemParamField Ltilde (Dynamics.FormalVectorField.pullback Φ v) := by
  set f' := Dynamics.FormalVectorField.pullback Φ v
  set δ : Fin n → Fin n → MvPowerSeries (Fin n) (MvPowerSeries (Fin ℓ) F) :=
    fun i k ↦ MvPowerSeries.pderiv k (Φ i - MvPowerSeries.X i)
  have hJ : ∀ i : Fin n, f'.val i =
      MvPowerSeries.subst Φ (v.val i) - ∑ k : Fin n, δ i k * f'.val k := fun i ↦ by
    have hmv := congrFun (congrArg
      (Matrix.mulVec (Dynamics.FormalVectorField.jacobianMatrix (Φ : Fin n → _)))
      (show f'.val = _ from Dynamics.FormalVectorField.val_pullback Φ v)) i
    rw [Matrix.mulVec_mulVec, Dynamics.FormalVectorField.jacobianMatrix_mul_inv,
      Matrix.one_mulVec] at hmv
    have hsplit : (Matrix.mulVec (Dynamics.FormalVectorField.jacobianMatrix (Φ : Fin n → _))
        f'.val) i = f'.val i + ∑ k : Fin n, δ i k * f'.val k := by
      simp only [Matrix.mulVec, dotProduct, Dynamics.FormalVectorField.jacobianMatrix_apply, δ]
      have hsub : ∀ k : Fin n, MvPowerSeries.pderiv k (Φ i) * f'.val k =
          MvPowerSeries.pderiv k (MvPowerSeries.X i) * f'.val k +
            MvPowerSeries.pderiv k (Φ i - MvPowerSeries.X i) * f'.val k := fun k ↦ by
        rw [map_sub, sub_mul, add_sub_cancel]
      simp_rw [hsub, Finset.sum_add_distrib, MvPowerSeries.pderiv_X, Pi.single_apply, ite_mul,
        one_mul, zero_mul]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hsplit] at hmv; exact eq_sub_of_add_eq hmv
  have hδ0 : ∀ i k : Fin n, MvPowerSeries.coeff 0 (δ i k) = 0 := fun i k ↦ by
    have hord := (MvPowerSeries.CoordAuto.mem_congruenceSubgroup_iff_order.mp hΦ_cong) i
    have hlt : ((0 + Finsupp.single k 1 : Fin n →₀ ℕ).degree : ℕ∞) <
        (Φ i - MvPowerSeries.X i).order :=
      lt_of_lt_of_le (by rw [zero_add, Finsupp.degree_single]; norm_num) hord
    rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_of_lt_order hlt, zero_mul]
  have hδ_wt : ∀ i k : Fin n, HasParamWeight Ltilde (Pi.single i 1 - Pi.single k 1) (δ i k) :=
    fun i k ↦ ((hΦ_wt i).sub (hasParamWeight_X Ltilde i)).pderiv k
  have hsub_wt : ∀ i : Fin n, HasParamWeight Ltilde (Pi.single i 1)
      (MvPowerSeries.subst Φ (v.val i)) :=
    fun i ↦ (hasParamWeight_val_of_memParamField hv i).subst hΦ_wt Φ.constantCoeff_apply
  have hf'_wt : ∀ M : ℕ, ∀ (d : Fin n →₀ ℕ), d.degree = M → ∀ (i : Fin n) (μ : Fin ℓ →₀ ℕ),
      MvPowerSeries.coeff μ (MvPowerSeries.coeff d (f'.val i)) ≠ 0 →
        ∀ j : Fin n, (d j : ℤ) = (Pi.single i 1 : Fin n → ℤ) j + paramExpMap Ltilde μ j := by
    intro M; refine Nat.strong_induction_on M fun M ih d hdM i μ hμ j ↦ ?_
    rw [hJ i, map_sub, map_sub] at hμ
    by_cases hs0 : MvPowerSeries.coeff μ
        (MvPowerSeries.coeff d (MvPowerSeries.subst Φ (v.val i))) ≠ 0
    · exact hsub_wt i d μ hs0 j
    · push Not at hs0; rw [hs0, zero_sub, neg_ne_zero, map_sum, map_sum] at hμ
      obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
      rw [MvPowerSeries.coeff_mul, map_sum] at hk
      obtain ⟨⟨d₁, d₂⟩, hd_ad, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
      rw [Finset.mem_antidiagonal] at hd_ad; rw [MvPowerSeries.coeff_mul] at hne
      obtain ⟨⟨μ₁, μ₂⟩, hμ_ad, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [Finset.mem_antidiagonal] at hμ_ad; dsimp only at hd_ad hμ_ad hne'
      have hd₁_ne : d₁ ≠ 0 := fun h0 ↦ by
        rw [h0, hδ0, map_zero, zero_mul] at hne'; exact hne' rfl
      have hd₁_pos : 0 < d₁.degree :=
        Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff d₁).mp hd₁_ne)
      have hd₂_lt : d₂.degree < M := by
        have hdeg := map_add Finsupp.degree d₁ d₂; rw [hd_ad, hdM] at hdeg; omega
      have h1 := hδ_wt i k d₁ μ₁ (left_ne_zero_of_mul hne') j
      have h2 := ih d₂.degree hd₂_lt d₂ rfl k μ₂ (right_ne_zero_of_mul hne') j
      subst hd_ad hμ_ad
      simp only [Finsupp.coe_add, Pi.add_apply, Nat.cast_add, paramExpMap_add, Pi.sub_apply]
        at h1 h2 ⊢
      omega
  have hf'1 := Dynamics.FormalVectorField.pullback_mem_vanishingSubmodule Φ
    (mem_vanishingSubmodule_one_of_memParamField hv)
  intro i d μ hμ
  have hwt : ∀ j : Fin n, (d j : ℤ) = shiftExp i (paramExpMap Ltilde μ) j := fun j ↦ by
    have hj := hf'_wt d.degree d rfl i μ (by rwa [← Dynamics.FormalVectorField.coeff_def]) j
    rw [shiftExp_apply]; by_cases hji : j = i <;> simp only [hji, ↓reduceIte, Pi.single_apply]
      at hj ⊢ <;> omega
  refine ⟨⟨fun j ↦ ?_, ?_, ⟨μ, rfl⟩, fun j₁ j₂ hj₁ hj₂ ↦ ?_⟩, hwt⟩
  · have hj := hwt j; rw [shiftExp_apply] at hj
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte] at hj; omega
    · simp only [hji, ↓reduceIte] at hj; omega
  · have hd1 : 1 ≤ d.degree := by
      by_contra hlt
      have hc0 := (Dynamics.FormalVectorField.mem_vanishingSubmodule_iff_coeff.mp hf'1) i d
        (Nat.lt_of_not_ge hlt)
      rw [hc0, map_zero] at hμ; exact hμ rfl
    have hsd := degree_eq_sum_paramExpMap_add_one hwt; omega
  · have h1 := hwt j₁; have h2 := hwt j₂
    rw [shiftExp_apply] at h1 h2
    have h1i : j₁ = i := by
      by_contra hne; simp only [hne, ↓reduceIte] at h1; omega
    have h2i : j₂ = i := by
      by_contra hne; simp only [hne, ↓reduceIte] at h2; omega
    exact h1i.trans h2i.symm

/-- Polynomial normal-form corollary: a finite composition of `(a, x)`-polynomial coordinate maps
tangent to the identity preserves `M`, agrees with the exact Lie normalization on all parameter
levels `≤ s`, and brings the transformed vector field into normal form up to level `s` and
Poincar\'e--Dulac normal form up to degree `s + 1`. -/
theorem normForm_polynomial_cor (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (hsum : ∀ q : Fin ℓ, 1 ≤ ∑ j : Fin n, Ltilde q j) (lam : Fin n → K) (s : ℕ)
    (a : paramFieldLieSubalgebra (F := K) Ltilde)
    (ha0 : levelProj Ltilde 0 a =
      ⟨Dynamics.FormalVectorField.diagLinear (R := MvPowerSeries (Fin ℓ) K)
        (MvPowerSeries.C ∘ lam), memParamField_diagLinear Ltilde lam⟩) :
    ∃ H : Fin s → MvPowerSeries.CoordAuto (Fin n) (MvPowerSeries (Fin ℓ) K),
      (∀ k i, ∃ P : MvPolynomial (Fin n) (MvPolynomial (Fin ℓ) K),
        H k i = (P.map MvPolynomial.coeToMvPowerSeries.ringHom :
          MvPowerSeries (Fin n) (MvPowerSeries (Fin ℓ) K))) ∧
      (∀ k, H k ∈
        MvPowerSeries.CoordAuto.congruenceSubgroup (Fin n) (MvPowerSeries (Fin ℓ) K) 1) ∧
      let Φ := Fin.foldl s (fun acc k ↦ acc * H k) 1
      let f' := Dynamics.FormalVectorField.pullback Φ a.1
      (∃ hf' : MemParamField Ltilde f', IsLevelNormalFormUpTo Ltilde lam s ⟨f', hf'⟩) ∧
      (∀ μ, μ.degree ≤ s →
        paramVecCoeff Ltilde f' μ =
          paramVecCoeff Ltilde (exactPullbackSeq Ltilde lam hsum s a).1 μ) ∧
      (∀ μ, 1 ≤ μ.degree → μ.degree ≤ s → ¬ IsParamResonant Ltilde lam μ →
        paramVecCoeff Ltilde f' μ = 0) ∧
      Dynamics.FormalVectorField.IsNormalFormUpTo (MvPowerSeries.C (σ := Fin ℓ) ∘ lam) (s + 1)
        f' ∧
      Dynamics.FormalVectorField.homogComp 1 f' =
        Dynamics.FormalVectorField.diagLinear (R := MvPowerSeries (Fin ℓ) K)
          (MvPowerSeries.C ∘ lam) := by
  let R := 1 + Finset.univ.sup fun q : Fin ℓ ↦ Int.natAbs (∑ j : Fin n, Ltilde q j)
  let D := 2 + s * R; have hD : 2 ≤ D := Nat.le_add_right 2 _
  refine ⟨fun k ↦ polyStepAuto Ltilde lam hsum D hD k.1 a, fun k i ↦ ?_,
    fun k ↦ truncCoordAuto_mem_congruenceSubgroup_one _ D hD
      (Dynamics.FormalVectorField.expFlow_mem_congruenceSubgroup_one _ _), ?_⟩
  · refine exists_mvPolynomial_of_hasParamWeight hsum D
      (isParamCoordMap_polyStepAuto Ltilde lam hsum D hD k.1 a i) fun d hd ↦ ?_
    dsimp only [polyStepAuto, truncCoordAuto]
    rw [MvPowerSeries.CoordAuto.mk_apply, MvPolynomial.coeff_coe,
      MvPowerSeries.coeff_truncTotal_eq_ite]
    exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt_of_ge hd)
  intro Φ f'
  have hΦ : Φ = truncNormAuto Ltilde lam hsum D hD s a := (truncNormAuto_eq_foldl ..).symm
  have hf' : MemParamField Ltilde f' := by
    rw [show f' = Dynamics.FormalVectorField.pullback Φ a.1 from rfl, hΦ]
    exact memParamField_pullback_of_isParamCoordMap
      (isParamCoordMap_truncNormAuto Ltilde lam hsum D hD s a)
      (truncNormAuto_mem_congruenceSubgroup_one Ltilde lam hsum D hD s a) a.2
  have hrem : f' - (exactPullbackSeq Ltilde lam hsum s a).1 ∈
      Dynamics.FormalVectorField.vanishingSubmodule (Fin n) (MvPowerSeries (Fin ℓ) K) D := by
    simpa [f', hΦ] using pullback_truncNormAuto_sub_exactPullbackSeq Ltilde lam hsum D hD s a
  have hcoeff_lt : ∀ j d, d.degree < D → Dynamics.FormalVectorField.coeff j d f' =
      Dynamics.FormalVectorField.coeff j d (exactPullbackSeq Ltilde lam hsum s a).1 := by
    intro j d hd; rw [← sub_eq_zero, ← Dynamics.FormalVectorField.coeff_sub]
    exact (Dynamics.FormalVectorField.mem_vanishingSubmodule_iff_coeff.mp hrem) j d hd
  have hcoeff_μ : ∀ μ, μ.degree ≤ s → paramVecCoeff Ltilde f' μ =
      paramVecCoeff Ltilde (exactPullbackSeq Ltilde lam hsum s a).1 μ := fun μ hμ ↦ by
    ext j; rw [paramVecCoeff_def, paramVecCoeff_def]; split_ifs with hnn
    · set d := shiftNatExp j (paramExpMap Ltilde μ)
      have hsd := degree_eq_sum_paramExpMap_add_one (natCast_shiftNatExp_eq hnn)
      have hle := sum_paramExpMap_le_mul_rowBound Ltilde μ
      change ∑ i : Fin n, paramExpMap Ltilde μ i ≤ (μ.degree : ℤ) * (R : ℤ) at hle
      have hR1 : (1 : ℤ) ≤ (R : ℤ) := Int.ofNat_le.mpr (Nat.le_add_right 1 _)
      have hm : (μ.degree : ℤ) * (R : ℤ) ≤ (s : ℤ) * (R : ℤ) :=
        mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hμ) (by omega)
      have hdD : d.degree < D := by
        dsimp [D]
        have : (d.degree : ℤ) < (2 + s * R : ℕ) := by push_cast; linarith [hsd, hle, hm]
        exact Int.ofNat_lt.mp this
      rw [hcoeff_lt j d hdD]
    · rfl
  have hnf_seq := isLevelNormalFormUpTo_exactPullbackSeq Ltilde lam hsum s a ha0
  have hnf_f' : IsLevelNormalFormUpTo Ltilde lam s ⟨f', hf'⟩ :=
    fun μ h1 hμs hnr ↦ by rw [hcoeff_μ μ hμs]; exact hnf_seq.1 μ h1 hμs hnr
  refine ⟨⟨hf', hnf_f'⟩, hcoeff_μ, hnf_f', pro_nf_k hsum hnf_f', ?_⟩
  have hlin : Dynamics.FormalVectorField.homogComp 1
      (f' - (exactPullbackSeq Ltilde lam hsum s a).1) = 0 :=
    Dynamics.FormalVectorField.homogComp_eq_zero_of_mem_vanishingSubmodule (by omega : 1 < D) hrem
  rw [Dynamics.FormalVectorField.homogComp_sub, sub_eq_zero] at hlin
  rw [hlin]; exact homogComp_one_of_levelProj_zero hsum (hnf_seq.2.trans ha0)

end PolynomialCor

section Section4Comparison

private lemma sum_paramExpMap_of_uniform {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {d : ℕ}
    (hd : ∀ q : Fin ℓ, ∑ j : Fin n, Ltilde q j = (d : ℤ)) (μ : Fin ℓ →₀ ℕ) :
    ∑ i : Fin n, paramExpMap Ltilde μ i = (μ.degree : ℤ) * (d : ℤ) := by
  have hdeg : μ.degree = ∑ q : Fin ℓ, μ q := Finsupp.sum_fintype μ (fun _ n ↦ n) (fun _ ↦ rfl)
  simp only [paramExpMap_apply]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hd, ← Finset.sum_mul, hdeg]; push_cast; rfl

/-- Under uniform row sum `d`, every `v ∈ levelSubmodule Ltilde s` is homogeneous of phase degree
`1 + s * d`. -/
theorem mem_homogSubmodule_of_mem_levelSubmodule {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {d : ℕ}
    (hd : ∀ q : Fin ℓ, ∑ j : Fin n, Ltilde q j = (d : ℤ)) {s : ℕ}
    {v : paramFieldLieSubalgebra (F := F) Ltilde} (hv : v ∈ levelSubmodule Ltilde s) :
    v.1 ∈ Dynamics.FormalVectorField.homogSubmodule (Fin n) (MvPowerSeries (Fin ℓ) F)
      (1 + s * d) := by
  rw [Dynamics.FormalVectorField.mem_homogSubmodule_iff_coeff]; intro j e he
  refine MvPowerSeries.ext fun μ ↦ ?_; rw [map_zero]; by_contra hc
  have hμs := hv j e μ hc; obtain ⟨_, hshift⟩ := v.2 j e μ hc
  have hsum_e := degree_eq_sum_paramExpMap_add_one hshift
  rw [sum_paramExpMap_of_uniform hd μ, hμs] at hsum_e; exact he (by omega)

/-- Under uniform row sum `d ≥ 1`, `homogComp (1 + r * d)` agrees with `levelProj r` on `M`. -/
theorem homogComp_eq_levelProj_of_uniform {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {d : ℕ} (hd1 : 1 ≤ d)
    (hd : ∀ q : Fin ℓ, ∑ j : Fin n, Ltilde q j = (d : ℤ)) (r : ℕ)
    (v : paramFieldLieSubalgebra (F := F) Ltilde) :
    Dynamics.FormalVectorField.homogComp (1 + r * d) v.1 = (levelProj Ltilde r v).1 := by
  refine Dynamics.FormalVectorField.ext_coeff fun j e ↦ MvPowerSeries.ext fun μ ↦ ?_
  rw [Dynamics.FormalVectorField.coeff_homogComp, coeff_levelProj]
  by_cases hc : MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j e v.1) = 0
  · split_ifs <;> simp [hc]
  · obtain ⟨_, hshift⟩ := v.2 j e μ hc
    have hsum_e := degree_eq_sum_paramExpMap_add_one hshift
    rw [sum_paramExpMap_of_uniform hd μ] at hsum_e
    have heff : e.degree = 1 + r * d ↔ μ.degree = r := ⟨fun h ↦
      Nat.eq_of_mul_eq_mul_right hd1 (by omega), fun h ↦ by subst h; omega⟩
    by_cases hr : μ.degree = r
    · rw [ite_eq_left (heff.mpr hr), ite_eq_left hr]
    · rw [ite_eq_right (fun h ↦ hr (heff.mp h)), ite_eq_right hr, map_zero]

section FieldSection4

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem isNonresonantPart_homolStepGen (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (s : ℕ) (a : paramFieldLieSubalgebra (F := K) Ltilde) :
    Dynamics.FormalVectorField.IsNonresonantPart (MvPowerSeries.C (σ := Fin ℓ) ∘ lam)
      (homolStepGen Ltilde lam s a).1 := fun j e hres ↦ MvPowerSeries.ext fun μ ↦ by
  rw [coeff_coeff_homolStepGen, map_zero]; split_ifs with hc
  · by_cases hμ0 : MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j e a.1) = 0
    · simp [hμ0]
    · obtain ⟨_, hshift⟩ := a.2 j e μ hμ0
      exact absurd ((isResonant_shiftExp_iff Ltilde lam μ j e hshift).mp hres) hc.2
  · rfl

/-- Under uniform row sum `d ≥ 1`, `homolStepGen` (`h_s`) solves the classical degree-`(1 + s * d)`
Poincar\'e--Dulac homological equation and `algAStep` computes `homogComp (1 + r * d)`. -/
theorem algAStep_homogComp_eq {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {d : ℕ} (hd1 : 1 ≤ d)
    (hd : ∀ q : Fin ℓ, ∑ j : Fin n, Ltilde q j = (d : ℤ)) (lam : Fin n → K) {m s r : ℕ}
    (hrm : r ≤ m) (a : paramFieldLieSubalgebra (F := K) Ltilde) :
    Dynamics.FormalVectorField.homologicalOp (MvPowerSeries.C (σ := Fin ℓ) ∘ lam)
        (homolStepGen Ltilde lam s a).1 =
      Dynamics.FormalVectorField.homogComp (1 + s * d) a.1 - (homolStepRes Ltilde lam s a).1 ∧
    Dynamics.FormalVectorField.homologicalOp (MvPowerSeries.C (σ := Fin ℓ) ∘ lam)
        (homolStepRes Ltilde lam s a).1 = 0 ∧
    Dynamics.FormalVectorField.homogComp (1 + r * d) (algAStep Ltilde lam m s a).1 =
      (algALevelTerm Ltilde lam s a r).1 :=
  ⟨by rw [← poundsA_eq_lie_diagLinear, poundsA_homolStepGen, Submodule.coe_sub,
    homogComp_eq_levelProj_of_uniform hd1 hd],
   by rw [← poundsA_eq_lie_diagLinear, poundsA_homolStepRes, Submodule.coe_zero],
   by rw [homogComp_eq_levelProj_of_uniform hd1 hd, levelProj_algAStep_of_le Ltilde lam hrm s a]⟩

end FieldSection4

end Section4Comparison

section BenchmarkEx

/-- Entrywise presentation of the 2D benchmark matrix `LtildeEx`. -/
theorem LtildeEx_apply (q : Fin 6) (j : Fin 2) :
    LtildeEx q j = ![![1, 0], ![0, 1], ![-1, 3], ![0, 2], ![1, 0], ![0, 1]] q j := rfl

/-- Entrywise presentation of the equation assignment `eqIdxEx`. -/
theorem eqIdxEx_apply (q : Fin 6) : eqIdxEx q = ![0, 0, 0, 1, 1, 1] q := rfl

/-- Every row sum of `LtildeEx` is at least `1`. -/
theorem ex_row_sums_ge_one : ∀ q : Fin 6, 1 ≤ ∑ j : Fin 2, LtildeEx q j := fun q ↦ by
  fin_cases q <;> decide

/-- Level-`1` parameter-vector coefficient of the benchmark `paramSystemVectorField` at
`Finsupp.single q 1`. -/
theorem paramVecCoeff_aEx_single (lamEx : Fin 2 → ℚ) (q : Fin 6) :
    paramVecCoeff LtildeEx (paramSystemVectorField (F := ℚ) eqIdxEx LtildeEx
      isParamExponents_ex lamEx).1 (Finsupp.single q 1) = Pi.single (eqIdxEx q) 1 := by
  have hp := congrArg (paramVecCoeff LtildeEx · (Finsupp.single q 1))
    (levelProj_one_paramSystemVectorField (F := ℚ) eqIdxEx LtildeEx isParamExponents_ex lamEx)
  change paramVecCoeff LtildeEx (levelProj LtildeEx 1 _).1 _ = _ at hp
  rw [paramVecCoeff_levelProj, ite_eq_left (by simp), paramVecCoeff_sum] at hp
  rw [hp, Finset.sum_eq_single q]
  · rw [paramVecCoeff_paramTerm (paramExpMap_single_mem_admissibleTargetSet
      isParamExponents_ex q) (fun i hi j hji ↦ by
      fin_cases q <;> fin_cases i <;>
        simp [paramExpMap_apply, Fin.sum_univ_six, LtildeEx_apply] at hi; fin_cases j <;>
        simp_all [eqIdxEx_apply]), ite_eq_left rfl]
  · intro r _ hrq
    have hneq : Finsupp.single q 1 ≠ Finsupp.single r 1 :=
      fun h ↦ hrq (Finsupp.single_left_injective (by decide : (1 : ℕ) ≠ 0) h).symm
    rw [paramVecCoeff_paramTerm (paramExpMap_single_mem_admissibleTargetSet
      isParamExponents_ex r) (fun i hi j hji ↦ by
      fin_cases r <;> fin_cases i <;>
        simp [paramExpMap_apply, Fin.sum_univ_six, LtildeEx_apply] at hi; fin_cases j <;>
        simp_all [eqIdxEx_apply]), ite_eq_right hneq]
  · intro hn; exact absurd (Finset.mem_univ q) hn

private lemma antidiag_e0_e1_cases {u v : Fin 6 →₀ ℕ}
    (huv : u + v = Finsupp.single 0 1 + Finsupp.single 1 1) (hu1 : u.degree = 1) :
    (u, v) = (Finsupp.single 0 1, Finsupp.single 1 1) ∨
      (u, v) = (Finsupp.single 1 1, Finsupp.single 0 1) := by
  set e0 : Fin 6 →₀ ℕ := Finsupp.single 0 1; set e1 : Fin 6 →₀ ℕ := Finsupp.single 1 1
  have hle : ∀ q : Fin 6, u q ≤ (e0 + e1) q := fun q ↦ by
    have := congrFun (congrArg DFunLike.coe huv) q
    simp only [Finsupp.coe_add, Pi.add_apply] at this ⊢; omega
  have hz : ∀ q : Fin 6, q ≠ 0 → q ≠ 1 → u q = 0 := fun q h0 h1q ↦ by
    have := hle q; simp [e0, e1, h0, h1q] at this; omega
  have hsum_u : u 0 + u 1 = 1 := by
    have hd : u.degree = ∑ i : Fin 6, u i := Finsupp.sum_fintype u (fun _ n ↦ n) (fun _ ↦ rfl)
    rw [hu1.symm, hd, Fin.sum_univ_six, hz 2 (by decide) (by decide),
      hz 3 (by decide) (by decide), hz 4 (by decide) (by decide), hz 5 (by decide) (by decide)]
    ring
  rcases Nat.eq_zero_or_pos (u 0) with hu0 | _
  · right; have hu1_eq : u 1 = 1 := by omega
    have hue1 : u = e1 := Finsupp.ext fun q ↦ by
      fin_cases q <;> first
        | (simp [e1, hu0, hu1_eq]; done)
        | (simp only [Fin.reduceFinMk, Fin.isValue]
           rw [Finsupp.single_eq_of_ne (by decide)]; exact hz _ (by decide) (by decide))
    exact Prod.ext hue1 (add_left_cancel (hue1 ▸ huv.trans (add_comm e0 e1)))
  · left; have hle0 : u 0 ≤ 1 := by simpa [e0, e1] using hle 0
    have hu0_eq : u 0 = 1 := by omega
    have hu1_eq : u 1 = 0 := by omega
    have hue0 : u = e0 := Finsupp.ext fun q ↦ by
      fin_cases q <;> first
        | (simp [e0, hu0_eq, hu1_eq]; done)
        | (simp only [Fin.reduceFinMk, Fin.isValue]
           rw [Finsupp.single_eq_of_ne (by decide)]; exact hz _ (by decide) (by decide))
    exact Prod.ext hue0 (add_left_cancel (hue0 ▸ huv))

private lemma ex_paramVecCoeff_lie_h1_a1 :
    let lamEx : Fin 2 → ℚ := ![1, -1]
    let aEx := paramSystemVectorField (F := ℚ) eqIdxEx LtildeEx isParamExponents_ex lamEx
    let h1 := homolStepGen LtildeEx lamEx 1 aEx
    paramVecCoeff LtildeEx ⁅h1, levelProj LtildeEx 1 aEx⁆.1
      (Finsupp.single 0 1 + Finsupp.single 1 1) = ![-2, 0] := by
  intro lamEx aEx h1
  set κ : Fin 6 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  rw [LieSubalgebra.coe_bracket, paramVecCoeff_lie h1.2 (levelProj LtildeEx 1 aEx).2]
  set e0 : Fin 6 →₀ ℕ := Finsupp.single 0 1; set e1 : Fin 6 →₀ ℕ := Finsupp.single 1 1
  have hsplit : ∀ mn ∈ Finset.antidiagonal κ,
      bracketCoeffVec LtildeEx mn.1 mn.2 (paramVecCoeff LtildeEx h1.1 mn.1)
        (paramVecCoeff LtildeEx (levelProj LtildeEx 1 aEx).1 mn.2) =
      if mn = (e0, e1) ∨ mn = (e1, e0) then
        bracketCoeffVec LtildeEx mn.1 mn.2 (paramVecCoeff LtildeEx h1.1 mn.1)
          (paramVecCoeff LtildeEx (levelProj LtildeEx 1 aEx).1 mn.2) else 0 := fun ⟨u, v⟩ huv ↦ by
    rw [Finset.mem_antidiagonal] at huv
    by_cases hor : (u, v) = (e0, e1) ∨ (u, v) = (e1, e0)
    · exact (ite_eq_left hor).symm
    · rw [ite_eq_right hor]; by_cases hu1 : u.degree = 1
      · exact absurd (antidiag_e0_e1_cases huv hu1) hor
      · have hu0 : paramVecCoeff LtildeEx h1.1 u = 0 := mem_levelSubmodule_iff_paramVecCoeff.mp
          (homolStepGen_mem_levelSubmodule _ _ 1 aEx) u hu1
        rw [hu0, bracketCoeffVec_zero_left]
  rw [Finset.sum_congr rfl hsplit, ← Finset.sum_filter,
    show (Finset.antidiagonal κ).filter (fun mn ↦ mn = (e0, e1) ∨ mn = (e1, e0)) =
      {(e0, e1), (e1, e0)} from by
      ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_insert,
        Finset.mem_singleton, and_iff_right_iff_imp]
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [rfl; exact add_comm e1 e0],
    Finset.sum_pair (fun h ↦ by
      have := congrArg (fun p : (Fin 6 →₀ ℕ) × (Fin 6 →₀ ℕ) ↦ p.1 0) h; simp [e0, e1] at this)]
  have haEx_s : ∀ q : Fin 6, paramVecCoeff LtildeEx (levelProj LtildeEx 1 aEx).1
      (Finsupp.single q 1) = Pi.single (eqIdxEx q) 1 := fun q ↦ by
    rw [paramVecCoeff_levelProj, ite_eq_left (by simp), paramVecCoeff_aEx_single]
  have hh10 : paramVecCoeff LtildeEx h1.1 e0 = ![1, 0] := by
    have hnr : ¬ IsParamResonant LtildeEx lamEx e0 := by
      rw [isParamResonant_def]
      simp [e0, LtildeEx_apply, lamEx, paramExpMap_apply, Fin.sum_univ_six]
    rw [paramVecCoeff_homolStepGen, ite_eq_left ⟨by simp [e0], hnr⟩,
      paramVecCoeff_aEx_single lamEx 0]
    ext j; fin_cases j <;>
      simp [e0, eqIdxEx_apply, LtildeEx_apply, lamEx, paramExpMap_apply, Fin.sum_univ_six]
  have hh11 : paramVecCoeff LtildeEx h1.1 e1 = ![-1, 0] := by
    have hnr : ¬ IsParamResonant LtildeEx lamEx e1 := by
      rw [isParamResonant_def]
      simp [e1, LtildeEx_apply, lamEx, paramExpMap_apply, Fin.sum_univ_six]
    rw [paramVecCoeff_homolStepGen, ite_eq_left ⟨by simp [e1], hnr⟩,
      paramVecCoeff_aEx_single lamEx 1]
    ext j; fin_cases j <;>
      simp [e1, eqIdxEx_apply, LtildeEx_apply, lamEx, paramExpMap_apply, Fin.sum_univ_six]
  rw [hh10, haEx_s 1, hh11, haEx_s 0]
  ext r; fin_cases r <;> simp [bracketCoeffVec_apply, LtildeEx_apply, e0, e1, eqIdxEx_apply,
    paramExpMap_apply, Fin.sum_univ_six]; norm_num

/-- Concrete 2D benchmark on `LtildeEx`, `lamEx = ![1, -1]`: `g_1 = 0`, `algARun` at `m = 2` is
in normal form up to level `2` and degree `3`, and its resonant level-`2` term at `e_0 + e_1` has
coefficient `![-1, 0]`. -/
theorem ex_algARun_two_witness :
    let lamEx : Fin 2 → ℚ := ![1, -1]
    let aEx := paramSystemVectorField (F := ℚ) eqIdxEx LtildeEx isParamExponents_ex lamEx
    let res2 := algARun LtildeEx lamEx 2 aEx
    let κ : Fin 6 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    homolStepRes LtildeEx lamEx 1 aEx = 0 ∧ IsLevelNormalFormUpTo LtildeEx lamEx 2 res2 ∧
      Dynamics.FormalVectorField.IsNormalFormUpTo (MvPowerSeries.C (σ := Fin 6) ∘ lamEx) 3
        res2.1 ∧ paramVecCoeff LtildeEx res2.1 κ = ![-1, 0] := by
  intro lamEx aEx res2 κ
  have hres1 : homolStepRes LtildeEx lamEx 1 aEx = 0 := by
    apply Subtype.ext; refine ext_paramVecCoeff (homolStepRes _ _ _ _).2 (memParamField_zero _)
      (funext fun μ ↦ ?_)
    rw [paramVecCoeff_homolStepRes, Submodule.coe_zero, paramVecCoeff_zero, ite_eq_right]
    rintro ⟨hdeg, hres⟩
    have hne0 : ∃ q : Fin 6, μ q ≠ 0 := by
      by_contra hall; push Not at hall; have h0 : μ = 0 := Finsupp.ext hall; simp [h0] at hdeg
    rcases hne0 with ⟨q, hq⟩
    have hle : Finsupp.single q 1 ≤ μ := fun x ↦ by
      by_cases hxq : x = q <;> simp [hxq, Nat.one_le_iff_ne_zero.mpr hq]
    have hsub_deg : (μ - Finsupp.single q 1).degree = 0 := by
      have hadd := map_add Finsupp.degree (μ - Finsupp.single q 1) (Finsupp.single q 1)
      rw [tsub_add_cancel_of_le hle, hdeg, Finsupp.degree_single] at hadd; omega
    have hμq : μ = Finsupp.single q 1 := by
      rw [← add_tsub_cancel_of_le hle, (Finsupp.degree_eq_zero_iff _).mp hsub_deg, add_zero]
    rw [hμq, isParamResonant_def] at hres
    fin_cases q <;> simp [LtildeEx_apply, lamEx, paramExpMap_apply, Fin.sum_univ_six] at hres
    norm_num at hres
  have ha0 := levelProj_zero_paramSystemVectorField (F := ℚ) eqIdxEx LtildeEx isParamExponents_ex
    lamEx
  have hnf2 := isLevelNormalFormUpTo_algARun LtildeEx lamEx ex_row_sums_ge_one 2 aEx ha0
  have hnf3 := isNormalFormUpTo_algARun LtildeEx lamEx ex_row_sums_ge_one 2 aEx ha0
  have hκdeg : κ.degree = 2 := by simp [κ, map_add]
  have hκres : IsParamResonant LtildeEx lamEx κ := by
    rw [isParamResonant_def]; simp [κ, LtildeEx_apply, lamEx, paramExpMap_apply, Fin.sum_univ_six]
  set a1 := exactPullbackSeq LtildeEx lamEx ex_row_sums_ge_one 1 aEx
  set h1 := homolStepGen LtildeEx lamEx 1 aEx
  have hb2 := homolStepGen_vanishing_two LtildeEx lamEx ex_row_sums_ge_one (by decide : 1 ≤ 1) aEx
  have ha1_eq : a1 = expAdSub h1 aEx hb2 := Subtype.ext
    (Dynamics.FormalVectorField.pullback_expFlow_eq_expAd h1.1 aEx.1 hb2)
  have hseq1 := isLevelNormalFormUpTo_exactPullbackSeq LtildeEx lamEx ex_row_sums_ge_one 1 aEx ha0
  have ha2_nf := th_nf LtildeEx ex_row_sums_ge_one lamEx (by decide : 1 ≤ 2) a1
    (hseq1.2.trans ha0) (by simpa using hseq1.1)
  have hcoeff_res : paramVecCoeff LtildeEx res2.1 κ = paramVecCoeff LtildeEx a1.1 κ := by
    have hp := congrArg (fun w : paramFieldLieSubalgebra (F := ℚ) LtildeEx ↦
        paramVecCoeff LtildeEx w.1 κ)
      (algARun_eq_exactPullbackSeq_levelProj LtildeEx lamEx ex_row_sums_ge_one 2 aEx le_rfl)
    rw [paramVecCoeff_levelProj, ite_eq_left hκdeg, paramVecCoeff_levelProj, ite_eq_left hκdeg]
      at hp
    have h2eq : levelProj LtildeEx 2
        (exactPullbackSeq LtildeEx lamEx ex_row_sums_ge_one 2 aEx) =
        homolStepRes LtildeEx lamEx 2 a1 := ha2_nf.2.1
    have hp2 := congrArg (fun w : paramFieldLieSubalgebra (F := ℚ) LtildeEx ↦
        paramVecCoeff LtildeEx w.1 κ) h2eq
    rw [paramVecCoeff_levelProj, ite_eq_left hκdeg, paramVecCoeff_homolStepRes,
      ite_eq_left ⟨hκdeg, hκres⟩] at hp2; exact hp.trans hp2
  have h2_eq : levelProj LtildeEx 2 a1 = (2⁻¹ : ℚ) • ⁅h1, levelProj LtildeEx 1 aEx⁆ := by
    rw [ha1_eq, levelProj_expAdSub LtildeEx (by decide : 1 ≤ 1) h1 aEx hb2
        (homolStepGen_mem_levelSubmodule _ _ _ _) 2,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hsum0 : (∑ i ∈ Finset.range 3, if i * 1 + 0 = 2 then
        (algebraMap ℚ ℚ (i.factorial : ℚ)⁻¹) •
          (((LieAlgebra.ad ℚ (paramFieldLieSubalgebra (F := ℚ) LtildeEx) h1)^[i])
            (levelProj LtildeEx 0 aEx)) else 0) =
        (2⁻¹ : ℚ) • ⁅h1, ⁅h1, levelProj LtildeEx 0 aEx⁆⁆ := by
      rw [Finset.sum_eq_single 2 (fun i _ hi ↦ ite_eq_right (by omega)) (by simp)]
      simp [Function.iterate_succ_apply', LieAlgebra.ad_apply]
    have hsum1 : (∑ i ∈ Finset.range 3, if i * 1 + 1 = 2 then
        (algebraMap ℚ ℚ (i.factorial : ℚ)⁻¹) •
          (((LieAlgebra.ad ℚ (paramFieldLieSubalgebra (F := ℚ) LtildeEx) h1)^[i])
            (levelProj LtildeEx 1 aEx)) else 0) = ⁅h1, levelProj LtildeEx 1 aEx⁆ := by
      rw [Finset.sum_eq_single 1 (fun i _ hi ↦ ite_eq_right (by omega)) (by simp)]
      simp [LieAlgebra.ad_apply]
    have hsum2 : (∑ i ∈ Finset.range 3, if i * 1 + 2 = 2 then
        (algebraMap ℚ ℚ (i.factorial : ℚ)⁻¹) •
          (((LieAlgebra.ad ℚ (paramFieldLieSubalgebra (F := ℚ) LtildeEx) h1)^[i])
            (levelProj LtildeEx 2 aEx)) else 0) = levelProj LtildeEx 2 aEx := by
      rw [Finset.sum_eq_single 0 (fun i _ hi ↦ ite_eq_right (by omega)) (by simp)]; simp
    have hlie0 : ⁅h1, levelProj LtildeEx 0 aEx⁆ = -levelProj LtildeEx 1 aEx := by
      have h0 : ⁅h1, levelProj LtildeEx 0 aEx⁆ = -poundsA LtildeEx lamEx h1 := by
        rw [ha0, ← lie_skew]; rfl
      rw [h0, poundsA_homolStepGen, hres1, sub_zero]
    rw [hsum0, hsum1, hsum2, levelProj_paramSystemVectorField_of_two_le _ _ _ _ le_rfl,
      hlie0, lie_neg, smul_neg, add_zero]; module
  refine ⟨hres1, hnf2, hnf3, ?_⟩
  rw [hcoeff_res]
  have h2c := congrArg (fun w : paramFieldLieSubalgebra (F := ℚ) LtildeEx ↦
    paramVecCoeff LtildeEx w.1 κ) h2_eq
  rw [paramVecCoeff_levelProj, ite_eq_left hκdeg, Submodule.coe_smul, paramVecCoeff_smul,
    ex_paramVecCoeff_lie_h1_a1] at h2c
  rw [h2c]; ext r; fin_cases r <;> simp

/-- Literal printed update of Algorithm A at step `s` with truncation `m`: computes `\Xi` over
`0 ≤ k ≤ s - 1` and `1 ≤ i ≤ \lfloor(m - k)/s\rfloor`, keeps levels `< s`, sets level `s` to
`g_s`, and overwrites levels `r \in [s + 1, m]` with `levelProj Ltilde r \Xi`. -/
def algAPrintedStep {K : Type*} [Field K] [CharZero K] (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (lam : Fin n → K) (m s : ℕ)
    (a : paramFieldLieSubalgebra (F := K) Ltilde) : paramFieldLieSubalgebra (F := K) Ltilde :=
  let hs := homolStepGen Ltilde lam s a
  let gs := homolStepRes Ltilde lam s a
  let xi := ∑ k ∈ Finset.range s, ∑ i ∈ Finset.Icc 1 ((m - k) / s),
    (algebraMap ℚ K (i.factorial : ℚ)⁻¹) •
      (((LieAlgebra.ad K (paramFieldLieSubalgebra (F := K) Ltilde) hs)^[i])
        (levelProj Ltilde k a))
  (∑ r ∈ Finset.range s, levelProj Ltilde r a) + gs +
    ∑ r ∈ Finset.Icc (s + 1) m, levelProj Ltilde r xi

/-- Definitional unfolding of `algAPrintedStep`. -/
theorem algAPrintedStep_def {K : Type*} [Field K] [CharZero K] (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (lam : Fin n → K) (m s : ℕ) (a : paramFieldLieSubalgebra (F := K) Ltilde) :
    algAPrintedStep Ltilde lam m s a =
      let hs := homolStepGen Ltilde lam s a
      let gs := homolStepRes Ltilde lam s a
      let xi := ∑ k ∈ Finset.range s, ∑ i ∈ Finset.Icc 1 ((m - k) / s),
        (algebraMap ℚ K (i.factorial : ℚ)⁻¹) •
          (((LieAlgebra.ad K (paramFieldLieSubalgebra (F := K) Ltilde) hs)^[i])
            (levelProj Ltilde k a))
      (∑ r ∈ Finset.range s, levelProj Ltilde r a) + gs +
        ∑ r ∈ Finset.Icc (s + 1) m, levelProj Ltilde r xi := rfl

/-- Explicit counterexample on the 2D benchmark `aEx` (`LtildeEx`, `lamEx = ![1, -1]`) at `m = 2`:
running the literal printed Algorithm A update `algAPrintedStep` for `s = 1, 2` omits `k = s = 1`
in Step (ii) at `s = 1`, flipping the resonant normal-form coefficient at `e_0 + e_1` from the true
value `![-1, 0]` (`exactPullbackSeq` and repaired `algARun`) to `![1, 0]`. -/
theorem errata_algA_printed_step_counterexample :
    let lamEx : Fin 2 → ℚ := ![1, -1]
    let aEx := paramSystemVectorField (F := ℚ) eqIdxEx LtildeEx isParamExponents_ex lamEx
    let p2 := algAPrintedStep LtildeEx lamEx 2 2 (algAPrintedStep LtildeEx lamEx 2 1 aEx)
    let exact2 := exactPullbackSeq LtildeEx lamEx ex_row_sums_ge_one 2 aEx
    let res2 := algARun LtildeEx lamEx 2 aEx
    let κ : Fin 6 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    paramVecCoeff LtildeEx p2.1 κ = ![1, 0] ∧
      paramVecCoeff LtildeEx exact2.1 κ = ![-1, 0] ∧
      paramVecCoeff LtildeEx res2.1 κ = ![-1, 0] ∧
      paramVecCoeff LtildeEx p2.1 κ ≠ paramVecCoeff LtildeEx exact2.1 κ := by
  intro lamEx aEx p2 exact2 res2 κ
  obtain ⟨hres1, _, _, hres2_κ⟩ := ex_algARun_two_witness
  change homolStepRes LtildeEx lamEx 1 aEx = 0 at hres1
  change paramVecCoeff LtildeEx res2.1 κ = ![-1, 0] at hres2_κ
  have hκdeg : κ.degree = 2 := by simp [κ, map_add]
  have hκres : IsParamResonant LtildeEx lamEx κ := by
    rw [isParamResonant_def]; simp [κ, LtildeEx_apply, lamEx, paramExpMap_apply, Fin.sum_univ_six]
  set p1 := algAPrintedStep LtildeEx lamEx 2 1 aEx
  set h1 := homolStepGen LtildeEx lamEx 1 aEx
  have ha0 := levelProj_zero_paramSystemVectorField (F := ℚ) eqIdxEx LtildeEx isParamExponents_ex
    lamEx
  have hlie0 : ⁅h1, levelProj LtildeEx 0 aEx⁆ = -levelProj LtildeEx 1 aEx := by
    have h0 : ⁅h1, levelProj LtildeEx 0 aEx⁆ = -poundsA LtildeEx lamEx h1 := by
      rw [ha0, ← lie_skew]; rfl
    rw [h0, poundsA_homolStepGen, hres1, sub_zero]
  have hp1_2 : levelProj LtildeEx 2 p1 = -(2⁻¹ : ℚ) • ⁅h1, levelProj LtildeEx 1 aEx⁆ := by
    have hp1_def : p1 = algAPrintedStep LtildeEx lamEx 2 1 aEx := rfl
    rw [hp1_def, algAPrintedStep_def]
    dsimp only
    rw [Finset.range_one, Finset.sum_singleton, hres1, add_zero,
      show Finset.Icc (1 + 1) 2 = {2} from rfl, Finset.sum_singleton, map_add,
      levelProj_levelProj, ite_eq_right (by decide : (2 : ℕ) ≠ 0), zero_add,
      levelProj_levelProj, ite_eq_left rfl, Finset.sum_singleton, show (2 - 0) / 1 = 2 from rfl,
      show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) from by decide,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    simp only [Nat.factorial_one, Nat.cast_one, inv_one, map_one, one_smul,
      LieAlgebra.ad_apply, show (2 : ℕ).factorial = 2 from rfl, Nat.cast_ofNat,
      Algebra.algebraMap_self, RingHom.id_apply, Function.iterate_succ_apply',
      Function.iterate_zero, id_eq, map_add, map_smul]
    rw [show homolStepGen LtildeEx lamEx 1 aEx = h1 from rfl, hlie0, lie_neg, map_neg,
      levelProj_eq_zero_of_mem_levelSubmodule_ne 2 1 (by decide)
        (levelProj_mem_levelSubmodule LtildeEx 1 aEx), neg_zero, zero_add, map_neg, smul_neg,
      levelProj_eq_self_of_mem (lie_mem_levelSubmodule
        (homolStepGen_mem_levelSubmodule _ _ 1 aEx)
        (levelProj_mem_levelSubmodule LtildeEx 1 aEx)), neg_smul]
  have hp2_2 : levelProj LtildeEx 2 p2 = homolStepRes LtildeEx lamEx 2 p1 := by
    have hp2_def : p2 = algAPrintedStep LtildeEx lamEx 2 2 p1 := rfl
    rw [hp2_def, algAPrintedStep_def]
    dsimp only
    rw [show Finset.Icc (2 + 1) 2 = ∅ from by decide, Finset.sum_empty, add_zero, map_add,
      map_sum, Finset.sum_eq_zero (fun r hr ↦ by
        rw [levelProj_levelProj, ite_eq_right (by have := Finset.mem_range.mp hr; omega)]),
      zero_add, levelProj_eq_self_of_mem (homolStepRes_mem_levelSubmodule LtildeEx lamEx 2 p1)]
  have hp2_κ : paramVecCoeff LtildeEx p2.1 κ = ![1, 0] := by
    have hc2 := congrArg (fun w : paramFieldLieSubalgebra (F := ℚ) LtildeEx ↦
      paramVecCoeff LtildeEx w.1 κ) hp2_2
    have hc1 := congrArg (fun w : paramFieldLieSubalgebra (F := ℚ) LtildeEx ↦
      paramVecCoeff LtildeEx w.1 κ) hp1_2
    rw [paramVecCoeff_levelProj, ite_eq_left hκdeg, paramVecCoeff_homolStepRes,
      ite_eq_left ⟨hκdeg, hκres⟩] at hc2
    rw [paramVecCoeff_levelProj, ite_eq_left hκdeg, Submodule.coe_smul, paramVecCoeff_smul,
      ex_paramVecCoeff_lie_h1_a1] at hc1
    rw [hc2, hc1]; ext r; fin_cases r <;> simp
  have hexact2_κ : paramVecCoeff LtildeEx exact2.1 κ = ![-1, 0] := by
    have heq := congrArg (fun w : paramFieldLieSubalgebra (F := ℚ) LtildeEx ↦
      paramVecCoeff LtildeEx w.1 κ)
      (algARun_eq_exactPullbackSeq_levelProj LtildeEx lamEx ex_row_sums_ge_one 2 aEx le_rfl)
    rw [paramVecCoeff_levelProj, ite_eq_left hκdeg, paramVecCoeff_levelProj, ite_eq_left hκdeg]
      at heq
    exact heq.symm.trans hres2_κ
  refine ⟨hp2_κ, hexact2_κ, hres2_κ, fun h ↦ ?_⟩
  have h0 := congrFun (hp2_κ.symm.trans (h.trans hexact2_κ)) 0; norm_num at h0

end BenchmarkEx

end OrderBoundAndPolynomials

end Papers.arxiv_2305_01739
