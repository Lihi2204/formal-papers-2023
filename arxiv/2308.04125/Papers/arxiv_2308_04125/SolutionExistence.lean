

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Wang, Ming Yan, Junjie Yu, "Sorted
   L1/L2 Minimization for Sparse Signal Recovery", arXiv:2308.04125,
   https://arxiv.org/abs/2308.04125. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04125.AuxiliaryProblem

import PaperLib.Optimization.MonotoneEquation.ErrorBound
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Solution Existence for Noise-Free and Noisy Sorted $L_1 / L_2$ Minimization

Formalization of Section 3 (`\label{section proof}`) of `main.tex`
(trivial zero exclusion in the noisy model, spherical section property `\label{eq:sSSP}`,
noise-free existence, and noisy existence), counterexamples and repairs for their errata, and a
joint intended-domain non-vacuity witness.

## Main declarations

* Zero exclusion: `not_zero_not_mem_noisyMinSet_of_b_eq_zero`,
  `exists_zero_lt_noisyObj_at_paper_threshold`, `exists_min_norm_feasible`,
  `zero_not_mem_noisyMinSet_of_lt_div_l0Norm`, `zero_not_mem_noisyMinSet_eventually`,
  `zero_not_mem_noisyMinSet_of_lt_div_sqrt_l0Norm`,
  `zero_not_mem_noisyMinSet_of_lt_div_sqrt_l0Norm_le_half` (in `Papers.arxiv_2308_04125`).
* SSP: `HasSphericalSectionProp` (`.m_pos`, `.m_lt_n`, `.finrank_eq`, `.s_pos`, `.ratio_le`),
  `hasSphericalSectionProp_iff_le_sInf`, `div_one_sub_mul_sqrt_div_le_kernelInf_of_hasSSP`,
  `mul_sqrt_div_le_kernelInf_of_hasSSP`.
* Noise-free SSP: `not_noiseFreeMinSet_nonempty_of_ssp`,
  `noiseFreeMinSet_nonempty_of_ssp_of_le_xi`, `noiseFreeMinSet_nonempty_of_ssp_of_le_half`,
  `noiseFreeMinSet_nonempty_of_ssp_unconditional`.
* Noisy existence & witness: `not_noisyMinSet_nonempty_of_fullRowRank`,
  `noisyMinSet_nonempty_of_ker_eq_bot`, `noisyMinSet_nonempty_of_noisyInf_lt_lam_mul_kernelInf`,
  `noisyMinSet_nonempty_of_noiseFreeInf_lt_kernelInf`, `noisyMinSet_nonempty_of_ssp_of_le_xi`,
  `noisyMinSet_nonempty_of_ssp_of_le_half`, `noisyMinSet_nonempty_of_ssp_unconditional`,
  `exists_joint_nonvacuous_witness`.

## Source correspondence

Read against `main.tex`: `\label{thm:nonzero_noisy}` (lines 330–383),
`\label{eq:sSSP}` (lines 526–534), noise-free SSP theorem (lines 546–566), and `\eqref{F*<infty}`
(lines 596–629).
-/

public section

namespace Papers.arxiv_2308_04125

open Filter Topology

/-! ### Helper lemmas -/

section Helpers

private lemma isSortedWeight_twoStep {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b ≤ 1) : IsSortedWeight (fun i : Fin n ↦ if i.1 = 0 then a else b) := by
  rw [isSortedWeight_iff]
  refine ⟨fun i ↦ by split_ifs <;> linarith, fun i j hij ↦ ?_,
    fun i ↦ by split_ifs <;> linarith, fun h ↦ ?_⟩
  · dsimp only
    split_ifs with hi hj
    · exact le_rfl
    · exact hab.le
    · exfalso; have hle : i.1 ≤ j.1 := Fin.le_def.mp hij; omega
    · exact le_rfl
  · have h0 := congr_fun h ⟨0, hn⟩; simp only [↓reduceIte] at h0; linarith [hab.trans_le hb]

private lemma sortedAbs_zero_pos {n : ℕ} (hn : 0 < n) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) : 0 < sortedAbs x ⟨0, hn⟩ := by
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hle := norm_le_sqrt_dim_mul_sortedAbs_zero hn x
  by_contra h0; push Not at h0
  rw [le_antisymm h0 (sortedAbs_nonneg x ⟨0, hn⟩), mul_zero] at hle; linarith

private lemma sortedAbs_zero_eq_of_le {n : ℕ} (hn : 0 < n) {x : EuclideanSpace ℝ (Fin n)}
    {i₀ : Fin n} {M : ℝ} (hle : ∀ i : Fin n, |x i| ≤ M) (hi₀ : |x i₀| = M) :
    sortedAbs x ⟨0, hn⟩ = M := by
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ := exists_perm_sortedAbs x
    exact (hσ ⟨0, hn⟩).symm ▸ hle (σ ⟨0, hn⟩)
  · exact hi₀ ▸ le_sortedAbs_zero hn x i₀

private lemma ker_eq_span_singleton_of_mem_of_forall {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {v₀ : EuclideanSpace ℝ (Fin n)}
    (hv₀ : v₀ ∈ LinearMap.ker A.toEuclideanLin)
    (hgen : ∀ v ∈ LinearMap.ker A.toEuclideanLin, ∃ t : ℝ, v = t • v₀) :
    LinearMap.ker A.toEuclideanLin = Submodule.span ℝ {v₀} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₀))
  intro v hv; obtain ⟨t, rfl⟩ := hgen v hv; exact Submodule.mem_span_singleton.mpr ⟨t, rfl⟩

private lemma exists_subseq_norm_ge_sol {n : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n))
    (hunbdd : ¬ BddAbove (Set.range fun k ↦ ‖x k‖)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, ((k : ℝ) + 1) ≤ ‖x (φ k)‖ := by
  have hpick : ∀ m : ℕ, ∀ R : ℝ, ∃ k : ℕ, m < k ∧ R ≤ ‖x k‖ := fun m R ↦ by
    by_contra h; push Not at h
    refine hunbdd ⟨max R (∑ i ∈ Finset.range (m + 1), ‖x i‖), ?_⟩
    rintro _ ⟨k, rfl⟩
    by_cases hk : m < k
    · exact (h k hk).le.trans (le_max_left _ _)
    · exact (Finset.single_le_sum (fun i _ ↦ norm_nonneg (x i))
        (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
  have hzero : ∃ a : ℕ, (0 < a + 1) ∧ (((0 : ℕ) : ℝ) + 1) ≤ ‖x a‖ := by
    obtain ⟨a, _, ha⟩ := hpick 0 1; exact ⟨a, Nat.succ_pos a, by simpa using ha⟩
  let f : ℕ → ℕ × ℕ := Nat.rec (0, Classical.choose hzero) fun k p ↦
    (k + 1, Classical.choose (hpick p.2 (((k + 1 : ℕ) : ℝ) + 1)))
  refine ⟨fun k ↦ (f k).2, strictMono_nat_of_lt_succ fun k ↦ ?_, fun k ↦ ?_⟩
  · exact (Classical.choose_spec (hpick (f k).2 (((k + 1 : ℕ) : ℝ) + 1))).1
  · cases k with
    | zero => simpa [f] using (Classical.choose_spec hzero).2
    | succ k => exact (Classical.choose_spec (hpick (f k).2 (((k + 1 : ℕ) : ℝ) + 1))).2

end Helpers

/-! ### 1. Trivial zero exclusion in the noisy model -/

section Theorem1

/-- Counterexample showing that $0$ can be the strict global minimizer of the noisy model when
$b = 0$: for `A = ![![1, 0]]`, `ω = fun _ ↦ 1 / 2`, and `b = 0`, all structural hypotheses hold
(`1 < 2`, `IsSortedWeight ω`, `b ∈ range A`), yet `0` is the unique strict global minimizer for
every `0 < lam`. -/
theorem not_zero_not_mem_noisyMinSet_of_b_eq_zero :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (ω : Fin 2 → ℝ) (b : EuclideanSpace ℝ (Fin 1)),
      A = Matrix.of ![![1, 0]] ∧ ω = (fun _ ↦ 1 / 2) ∧ b = 0 ∧
      (1 : ℕ) < 2 ∧ IsSortedWeight ω ∧ b ∈ LinearMap.range A.toEuclideanLin ∧
      ∀ lam : ℝ, 0 < lam →
        (0 : EuclideanSpace ℝ (Fin 2)) ∈ noisyMinSet ω A b lam ∧
        ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 →
          noisyObj ω A b lam 0 < noisyObj ω A b lam x := by
  set A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  set ω : Fin 2 → ℝ := fun _ ↦ 1 / 2; set b : EuclideanSpace ℝ (Fin 1) := 0
  have hω : IsSortedWeight ω := isSortedWeight_const (by decide) (by norm_num) (by norm_num)
  refine ⟨A, ω, b, rfl, rfl, rfl, by decide, hω, ⟨0, map_zero _⟩, fun lam hlam ↦ ?_⟩
  have hstrict : ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 →
      noisyObj ω A b lam 0 < noisyObj ω A b lam x := fun x hx ↦ by
    rw [noisyObj_zero, show b = 0 from rfl, norm_zero, sq, mul_zero, mul_zero, noisyObj_def]
    have hpen : 0 < lam * sortedL1L2 ω x := mul_pos hlam (sortedL1L2_pos_of_ne_zero hω hx)
    have hsq : 0 ≤ (1 / 2 : ℝ) * ‖A.toEuclideanLin x - 0‖ ^ 2 := by positivity
    linarith
  exact ⟨mem_noisyMinSet_iff.mpr fun y ↦
    (eq_or_ne y 0).elim (fun hy ↦ hy ▸ le_rfl) fun hy ↦ (hstrict y hy).le, hstrict⟩

/-- Counterexample refuting the unscaled threshold `‖b‖ ^ 2 / (2 * Real.sqrt (xHat.l0Norm : ℝ))`
for excluding $0$ from `SortedL1L2.noisyMinSet`: when `ω = ![3 / 4, 7 / 8]` (`A = ![![1, 0]]`,
`b = ![1]`, `xHat = (1, 0)`), `lam = 1 / 3 < 1 / 2` satisfies the threshold yet `0` minimizes
`SortedL1L2.noisyObj`. -/
theorem exists_zero_lt_noisyObj_at_paper_threshold :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (ω : Fin 2 → ℝ) (b : EuclideanSpace ℝ (Fin 1))
      (xHat : EuclideanSpace ℝ (Fin 2)) (lam : ℝ),
      A = Matrix.of ![![1, 0]] ∧ ω = ![3 / 4, 7 / 8] ∧
      b = WithLp.toLp 2 ![1] ∧ xHat = EuclideanSpace.single 0 1 ∧ lam = 1 / 3 ∧
      IsSortedWeight ω ∧ b ≠ 0 ∧ A.toEuclideanLin xHat = b ∧
      (∀ y : EuclideanSpace ℝ (Fin 2), A.toEuclideanLin y = b → ‖xHat‖ ≤ ‖y‖) ∧
      0 < lam ∧ lam < ‖b‖ ^ 2 / (2 * Real.sqrt (xHat.l0Norm : ℝ)) ∧
      noisyObj ω A b lam 0 = 1 / 2 ∧ noisyObj ω A b lam xHat = 1 ∧
      noisyObj ω A b lam 0 < noisyObj ω A b lam xHat ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ noisyMinSet ω A b lam := by
  set A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  set ω : Fin 2 → ℝ := ![3 / 4, 7 / 8]; set b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  set xHat : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1; set lam : ℝ := 1 / 3
  have hω_eq : ω = fun i : Fin 2 ↦ if i.1 = 0 then (3 / 4 : ℝ) else 7 / 8 := by
    ext i; fin_cases i <;> rfl
  have hω : IsSortedWeight ω :=
    hω_eq ▸ isSortedWeight_twoStep (by decide) (by norm_num) (by norm_num) (by norm_num)
  have hb_ne : b ≠ 0 := fun h0 ↦ by
    simpa [b] using congr_arg (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) h0
  have hAx : A.toEuclideanLin xHat = b := by
    ext i; fin_cases i; change (A.mulVec xHat.ofLp) 0 = b 0
    simp [A, xHat, b, Matrix.mulVec, dotProduct]
  have hmin_norm : ∀ y : EuclideanSpace ℝ (Fin 2), A.toEuclideanLin y = b → ‖xHat‖ ≤ ‖y‖ := by
    intro y hy
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hy
    change (A.mulVec y.ofLp) 0 = b 0 at h0
    have hy0 : y 0 = 1 := by simpa [A, b, Matrix.mulVec, dotProduct] using h0
    rw [show ‖xHat‖ = 1 by simp [xHat], ← abs_one, ← hy0]
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 0
  have hbnorm_sq : ‖b‖ ^ 2 = 1 := by rw [EuclideanSpace.real_norm_sq_eq]; simp [b]
  have hl0 : xHat.l0Norm = 1 := by
    rw [show xHat = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) from rfl,
      EuclideanSpace.l0Norm_single_of_ne_zero (0 : Fin 2) one_ne_zero]
  have hlam_lt : lam < ‖b‖ ^ 2 / (2 * Real.sqrt (xHat.l0Norm : ℝ)) := by
    rw [hbnorm_sq, hl0]; norm_num [lam]
  have hx_anti : Antitone (fun k : Fin 2 ↦ |xHat k|) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [xHat]
  have hx_ne : xHat ≠ 0 := fun h0 ↦ by
    simpa [xHat] using congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) h0
  have hR_xHat : sortedL1L2 ω xHat = 3 := by
    rw [sortedL1L2_eq_div ω hx_ne, sortedNumerator_eq_sum_of_antitone ω hx_anti,
      sortedDenom_eq_of_antitone ω hx_anti, Fin.sum_univ_two, Fin.sum_univ_two,
      show ((1 - ω 0) * xHat 0) ^ 2 + ((1 - ω 1) * xHat 1) ^ 2 = (1 / 4 : ℝ) ^ 2 by
        simp [ω, xHat]; norm_num, Real.sqrt_sq (by norm_num)]
    simp [ω, xHat]
  have hobj0 : noisyObj ω A b lam 0 = 1 / 2 := by rw [noisyObj_zero, hbnorm_sq]; norm_num
  have hobjx : noisyObj ω A b lam xHat = 1 := by
    rw [noisyObj_def, hAx, sub_self, norm_zero, sq, mul_zero, mul_zero, add_zero, hR_xHat]
    norm_num [lam]
  have hmin0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ noisyMinSet ω A b lam := by
    rw [mem_noisyMinSet_iff]; intro y
    by_cases hy : y = 0
    · subst hy; exact le_rfl
    · have hR_lb : (3 / 4 / (1 - 3 / 4) : ℝ) * (y.l1Norm / ‖y‖) ≤ sortedL1L2 ω y :=
        mul_l1Norm_div_one_sub_mul_norm_le_sortedL1L2 hω (by norm_num)
          (fun i ↦ by fin_cases i <;> norm_num [ω]) hy
      have hratio : 1 ≤ y.l1Norm / ‖y‖ :=
        (one_le_div (norm_pos_iff.mpr hy)).mpr (EuclideanSpace.norm_le_l1Norm y)
      rw [hobj0, noisyObj_def]
      have hres : 0 ≤ (1 / 2 : ℝ) * ‖A.toEuclideanLin y - b‖ ^ 2 := by positivity
      linarith [show (1 : ℝ) ≤ lam * sortedL1L2 ω y by rw [show lam = 1 / 3 from rfl]; linarith]
  exact ⟨A, ω, b, xHat, lam, rfl, rfl, rfl, rfl, rfl, hω, hb_ne, hAx, hmin_norm,
    by norm_num [lam], hlam_lt, hobj0, hobjx, by linarith, hmin0⟩

/-- Whenever $b \in \mathrm{range}(A)$, there exists a minimum-norm feasible solution
$\hat{x} = \arg\min_x \{\|x\|_2 : A x = b\}$. -/
theorem exists_min_norm_feasible {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hb : b ∈ LinearMap.range A.toEuclideanLin) :
    ∃ xHat : EuclideanSpace ℝ (Fin n),
      A.toEuclideanLin xHat = b ∧ ∀ y : EuclideanSpace ℝ (Fin n),
        A.toEuclideanLin y = b → ‖xHat‖ ≤ ‖y‖ := by
  obtain ⟨x₀, hx₀⟩ := hb
  have hcpt : IsCompact
      ({x | A.toEuclideanLin x = b} ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ‖x₀‖) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ‖x₀‖).inter_left
      (isClosed_singleton.preimage A.toEuclideanLin.continuous_of_finiteDimensional)
  obtain ⟨xHat, hxHat_mem, hxHat_min⟩ := hcpt.exists_isMinOn
    ⟨x₀, hx₀, Metric.mem_closedBall.mpr (by rw [dist_zero_right])⟩ continuous_norm.continuousOn
  refine ⟨xHat, hxHat_mem.1, fun y hy ↦ ?_⟩
  by_cases hy_ball : ‖y‖ ≤ ‖x₀‖
  · exact isMinOn_iff.mp hxHat_min y ⟨hy, Metric.mem_closedBall.mpr (by rwa [dist_zero_right])⟩
  · exact (show ‖xHat‖ ≤ ‖x₀‖ by simpa [dist_zero_right] using hxHat_mem.2).trans
      (le_of_not_ge hy_ball)

private lemma zero_not_mem_noisyMinSet_of_penalty_lt {m n : ℕ} {ω : Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : A.toEuclideanLin xHat = b) {lam : ℝ}
    (hpen : lam * sortedL1L2 ω xHat < (1 / 2 : ℝ) * ‖b‖ ^ 2) :
    (0 : EuclideanSpace ℝ (Fin n)) ∉ noisyMinSet ω A b lam := by
  have hobj_lt : noisyObj ω A b lam xHat < noisyObj ω A b lam 0 := by
    rw [noisyObj_zero, noisyObj_def, hxHat, sub_self, norm_zero, sq, mul_zero, mul_zero, add_zero]
    exact hpen
  exact fun hmem ↦ not_lt_of_ge ((mem_noisyMinSet_iff.mp hmem) xHat) hobj_lt

/-- Unconditional quantitative exclusion of $0$ from `SortedL1L2.noisyMinSet`: if
$A \hat{x} = b \ne 0$ and $0 < \lambda < (1 - \omega_0) \|b\|_2^2 / (2 \|\hat{x}\|_0)$, then
$0 \notin \mathrm{noisyMinSet}$. -/
theorem zero_not_mem_noisyMinSet_of_lt_div_l0Norm {m n : ℕ} {ω : Fin n → ℝ}
    (hω : IsSortedWeight ω) {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : A.toEuclideanLin xHat = b) (hb0 : b ≠ 0)
    {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam_lt : lam < (1 - ω ⟨0, hω.dim_pos⟩) * ‖b‖ ^ 2 / (2 * (xHat.l0Norm : ℝ))) :
    (0 : EuclideanSpace ℝ (Fin n)) ∉ noisyMinSet ω A b lam := by
  have hxHat_ne : xHat ≠ 0 := fun h0 ↦ hb0 (by rw [← hxHat, h0, map_zero])
  have hl0_pos : (0 : ℝ) < (xHat.l0Norm : ℝ) :=
    Nat.cast_pos.mpr (EuclideanSpace.l0Norm_pos_of_ne_zero hxHat_ne)
  have hmul : lam * (2 * (xHat.l0Norm : ℝ)) < (1 - ω ⟨0, hω.dim_pos⟩) * ‖b‖ ^ 2 :=
    (lt_div_iff₀ (by positivity)).mp hlam_lt
  refine zero_not_mem_noisyMinSet_of_penalty_lt hxHat
    ((mul_le_mul_of_nonneg_left (sortedL1L2_le_l0Norm_div_one_sub_zero hω xHat).1
      hlam_pos.le).trans_lt ?_)
  rw [mul_div_assoc', div_lt_iff₀ hω.one_sub_zero_pos]; linarith

/-- Qualitative exclusion of $0$ from `SortedL1L2.noisyMinSet`: whenever $b \in \mathrm{range}(A)$
and $b \ne 0$, there exists $\Lambda > 0$ such that $0$ is not a noisy minimizer for any
$0 < \lambda < \Lambda$. -/
theorem zero_not_mem_noisyMinSet_eventually {m n : ℕ} {ω : Fin n → ℝ}
    (hω : IsSortedWeight ω) {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hb : b ∈ LinearMap.range A.toEuclideanLin) (hb0 : b ≠ 0) :
    ∃ Λ > 0, ∀ lam : ℝ, 0 < lam → lam < Λ →
      (0 : EuclideanSpace ℝ (Fin n)) ∉ noisyMinSet ω A b lam := by
  obtain ⟨xHat, hxHat, _⟩ := exists_min_norm_feasible hb
  have hxHat_ne : xHat ≠ 0 := fun h0 ↦ hb0 (by rw [← hxHat, h0, map_zero])
  have hl0_pos : (0 : ℝ) < (xHat.l0Norm : ℝ) :=
    Nat.cast_pos.mpr (EuclideanSpace.l0Norm_pos_of_ne_zero hxHat_ne)
  have hb_pos : 0 < ‖b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hb0)
  have h10 : 0 < 1 - ω ⟨0, hω.dim_pos⟩ := hω.one_sub_zero_pos
  exact ⟨(1 - ω ⟨0, hω.dim_pos⟩) * ‖b‖ ^ 2 / (2 * (xHat.l0Norm : ℝ)), by positivity,
    fun lam ↦ zero_not_mem_noisyMinSet_of_lt_div_l0Norm hω hxHat hb0⟩

/-- Sharp quantitative zero-exclusion under $\omega_i \le \xi < 1$: if
$A \hat{x} = b \ne 0$ and $0 < \lambda < (1 - \xi) \|b\|_2^2 / (2 \xi \sqrt{\|\hat{x}\|_0})$,
then $0 \notin \mathrm{noisyMinSet}$. -/
theorem zero_not_mem_noisyMinSet_of_lt_div_sqrt_l0Norm {m n : ℕ} {ω : Fin n → ℝ}
    (hω : IsSortedWeight ω) {ξ : ℝ} (hω_le : ∀ i, ω i ≤ ξ) (hξ : ξ < 1)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : A.toEuclideanLin xHat = b) (hb0 : b ≠ 0)
    {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam_lt : lam < (1 - ξ) * ‖b‖ ^ 2 / (2 * ξ * Real.sqrt (xHat.l0Norm : ℝ))) :
    (0 : EuclideanSpace ℝ (Fin n)) ∉ noisyMinSet ω A b lam := by
  have hxHat_ne : xHat ≠ 0 := fun h0 ↦ hb0 (by rw [← hxHat, h0, map_zero])
  have hξ_pos : 0 < ξ := lt_of_lt_of_le (hω.pos ⟨0, hω.dim_pos⟩) (hω_le ⟨0, hω.dim_pos⟩)
  have h1ξ_pos : 0 < 1 - ξ := sub_pos.mpr hξ
  have hsqrt_pos : 0 < Real.sqrt (xHat.l0Norm : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (EuclideanSpace.l0Norm_pos_of_ne_zero hxHat_ne))
  have hmul : lam * (2 * ξ * Real.sqrt (xHat.l0Norm : ℝ)) < (1 - ξ) * ‖b‖ ^ 2 :=
    (lt_div_iff₀ (by positivity)).mp hlam_lt
  refine zero_not_mem_noisyMinSet_of_penalty_lt hxHat
    ((mul_le_mul_of_nonneg_left (sortedL1L2_le_div_mul_sqrt_l0Norm hω hω_le hξ xHat).1
      hlam_pos.le).trans_lt ?_)
  rw [show lam * ((ξ / (1 - ξ)) * Real.sqrt (xHat.l0Norm : ℝ)) =
    (lam * (ξ * Real.sqrt (xHat.l0Norm : ℝ))) / (1 - ξ) by ring, div_lt_iff₀ h1ξ_pos]
  linarith

/-- Specialization of `SortedL1L2.zero_not_mem_noisyMinSet_of_lt_div_sqrt_l0Norm` at $\xi = 1 / 2$:
when $\omega_i \le 1 / 2$, $0 < \lambda < \|b\|_2^2 / (2 \sqrt{\|\hat{x}\|_0})$
excludes $0$. -/
theorem zero_not_mem_noisyMinSet_of_lt_div_sqrt_l0Norm_le_half {m n : ℕ} {ω : Fin n → ℝ}
    (hω : IsSortedWeight ω) (hω_le : ∀ i, ω i ≤ 1 / 2)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : A.toEuclideanLin xHat = b) (hb0 : b ≠ 0)
    {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam_lt : lam < ‖b‖ ^ 2 / (2 * Real.sqrt (xHat.l0Norm : ℝ))) :
    (0 : EuclideanSpace ℝ (Fin n)) ∉ noisyMinSet ω A b lam := by
  refine zero_not_mem_noisyMinSet_of_lt_div_sqrt_l0Norm hω hω_le (by norm_num) hxHat hb0
    hlam_pos ?_
  rwa [show (1 - (1 / 2 : ℝ)) * ‖b‖ ^ 2 / (2 * (1 / 2 : ℝ) * Real.sqrt (xHat.l0Norm : ℝ)) =
    ‖b‖ ^ 2 / (2 * Real.sqrt (xHat.l0Norm : ℝ)) by ring]

end Theorem1

/-! ### 2. Spherical section property and kernel bounds -/

section SSP

/-- The $s$-spherical section property: $0 < m < n$, $\dim V = n - m$, $s > 0$, and every
nonzero $v \in V$ satisfies $\sqrt{m / s} \le \|v\|_1 / \|v\|_2$. -/
def HasSphericalSectionProp (m : ℕ) {n : ℕ} (s : ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : Prop :=
  0 < m ∧ m < n ∧ Module.finrank ℝ V = n - m ∧ 0 < s ∧
    ∀ v ∈ V, v ≠ 0 → Real.sqrt ((m : ℝ) / s) ≤ v.l1Norm / ‖v‖

/-- Definitional equality for `SortedL1L2.HasSphericalSectionProp`. -/
lemma hasSphericalSectionProp_def (m : ℕ) {n : ℕ} (s : ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    HasSphericalSectionProp m s V =
      (0 < m ∧ m < n ∧ Module.finrank ℝ V = n - m ∧ 0 < s ∧
        ∀ v ∈ V, v ≠ 0 → Real.sqrt ((m : ℝ) / s) ≤ v.l1Norm / ‖v‖) := by
  rw [HasSphericalSectionProp]

/-- Logical equivalence unfolding `SortedL1L2.HasSphericalSectionProp`. -/
@[simp, grind =]
lemma hasSphericalSectionProp_iff (m : ℕ) {n : ℕ} (s : ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    HasSphericalSectionProp m s V ↔
      0 < m ∧ m < n ∧ Module.finrank ℝ V = n - m ∧ 0 < s ∧
        ∀ v ∈ V, v ≠ 0 → Real.sqrt ((m : ℝ) / s) ≤ v.l1Norm / ‖v‖ := by
  rw [hasSphericalSectionProp_def]

/-- Positivity of `m` in `SortedL1L2.HasSphericalSectionProp`. -/
lemma HasSphericalSectionProp.m_pos {m n : ℕ} {s : ℝ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (h : HasSphericalSectionProp m s V) : 0 < m :=
  ((hasSphericalSectionProp_iff m s V).mp h).1

/-- Strict inequality `m < n` in `SortedL1L2.HasSphericalSectionProp`. -/
lemma HasSphericalSectionProp.m_lt_n {m n : ℕ} {s : ℝ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (h : HasSphericalSectionProp m s V) : m < n :=
  ((hasSphericalSectionProp_iff m s V).mp h).2.1

/-- Dimension equality `Module.finrank ℝ V = n - m` in `SortedL1L2.HasSphericalSectionProp`. -/
lemma HasSphericalSectionProp.finrank_eq {m n : ℕ} {s : ℝ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (h : HasSphericalSectionProp m s V) :
    Module.finrank ℝ V = n - m := ((hasSphericalSectionProp_iff m s V).mp h).2.2.1

/-- Positivity of `s` in `SortedL1L2.HasSphericalSectionProp`. -/
lemma HasSphericalSectionProp.s_pos {m n : ℕ} {s : ℝ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (h : HasSphericalSectionProp m s V) : 0 < s :=
  ((hasSphericalSectionProp_iff m s V).mp h).2.2.2.1

/-- Pointwise $\ell_1/\ell_2$ lower bound on nonzero vectors in `V`. -/
lemma HasSphericalSectionProp.ratio_le {m n : ℕ} {s : ℝ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (h : HasSphericalSectionProp m s V)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ V) (hv0 : v ≠ 0) :
    Real.sqrt ((m : ℝ) / s) ≤ v.l1Norm / ‖v‖ :=
  ((hasSphericalSectionProp_iff m s V).mp h).2.2.2.2 v hv hv0

/-- Infimum formulation of `SortedL1L2.HasSphericalSectionProp`: since $0 < m < n$ and
$\dim V = n - m$, $V \setminus \{0\}$ is nonempty so the infimum is non-degenerate. -/
theorem hasSphericalSectionProp_iff_le_sInf (m : ℕ) {n : ℕ} (s : ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    HasSphericalSectionProp m s V ↔
      0 < m ∧ m < n ∧ Module.finrank ℝ V = n - m ∧ 0 < s ∧
        Real.sqrt ((m : ℝ) / s) ≤
          sInf ((fun v : EuclideanSpace ℝ (Fin n) ↦ v.l1Norm / ‖v‖) ''
            {v | v ∈ V ∧ v ≠ 0}) := by
  rw [hasSphericalSectionProp_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun hdim ↦ and_congr_right fun _ ↦ ?_
  have hne_set : ((fun v : EuclideanSpace ℝ (Fin n) ↦ v.l1Norm / ‖v‖) ''
      {v | v ∈ V ∧ v ≠ 0}).Nonempty := by
    obtain ⟨v, hv, hv0⟩ : ∃ v ∈ V, v ≠ 0 := by
      by_contra h; push Not at h
      have hbot : V = ⊥ := (Submodule.eq_bot_iff V).mpr h
      rw [hbot, finrank_bot] at hdim; omega
    exact ⟨_, ⟨v, ⟨hv, hv0⟩, rfl⟩⟩
  have hbdd : BddBelow ((fun v : EuclideanSpace ℝ (Fin n) ↦ v.l1Norm / ‖v‖) ''
      {v | v ∈ V ∧ v ≠ 0}) :=
    ⟨0, by rintro _ ⟨v, _, rfl⟩; exact div_nonneg (EuclideanSpace.l1Norm_nonneg v) (norm_nonneg v)⟩
  exact ⟨fun hforall ↦ le_csInf hne_set fun _ ⟨v, ⟨hv, hv0⟩, hEq⟩ ↦ hEq ▸ hforall v hv hv0,
    fun hinf v hv hv0 ↦ hinf.trans (csInf_le hbdd ⟨v, ⟨hv, hv0⟩, rfl⟩)⟩

/-- Stronger kernel infimum lower bound under SSP incorporating $1 / (1 - \delta)$:
`(((δ / (1 - δ)) * Real.sqrt ((m : ℝ) / s) : ℝ) : EReal) ≤ kernelInf ω A`. -/
theorem div_one_sub_mul_sqrt_div_le_kernelInf_of_hasSSP {m n : ℕ} {ω : Fin n → ℝ}
    (hω : IsSortedWeight ω) {A : Matrix (Fin m) (Fin n) ℝ} {s : ℝ}
    (hssp : HasSphericalSectionProp m s (LinearMap.ker A.toEuclideanLin))
    {δ : ℝ} (hδ : 0 ≤ δ) (hωδ : ∀ i, δ ≤ ω i) :
    (((δ / (1 - δ)) * Real.sqrt ((m : ℝ) / s) : ℝ) : EReal) ≤ kernelInf ω A := by
  have hδ1 : δ < 1 := lt_of_le_of_lt (hωδ ⟨0, hω.dim_pos⟩) hω.zero_lt_one
  rw [kernelInf_def]; refine le_sInf ?_; rintro _ ⟨v, ⟨hv_ker, hv_ne⟩, rfl⟩
  exact EReal.coe_le_coe_iff.mpr
    ((mul_le_mul_of_nonneg_left (hssp.ratio_le hv_ker hv_ne)
      (div_nonneg hδ (sub_pos.mpr hδ1).le)).trans
      (mul_l1Norm_div_one_sub_mul_norm_le_sortedL1L2 hω hδ hωδ hv_ne))

/-- Kernel infimum lower bound under SSP:
`((δ * Real.sqrt ((m : ℝ) / s) : ℝ) : EReal) ≤ kernelInf ω A`. -/
theorem mul_sqrt_div_le_kernelInf_of_hasSSP {m n : ℕ} {ω : Fin n → ℝ}
    (hω : IsSortedWeight ω) {A : Matrix (Fin m) (Fin n) ℝ} {s : ℝ}
    (hssp : HasSphericalSectionProp m s (LinearMap.ker A.toEuclideanLin))
    {δ : ℝ} (hδ : 0 ≤ δ) (hωδ : ∀ i, δ ≤ ω i) :
    ((δ * Real.sqrt ((m : ℝ) / s) : ℝ) : EReal) ≤ kernelInf ω A := by
  have hδ1 : δ < 1 := lt_of_le_of_lt (hωδ ⟨0, hω.dim_pos⟩) hω.zero_lt_one
  have hle_div : δ ≤ δ / (1 - δ) := (le_div_iff₀ (sub_pos.mpr hδ1)).mpr (by nlinarith)
  exact (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_right hle_div (Real.sqrt_nonneg _))).trans
    (div_one_sub_mul_sqrt_div_le_kernelInf_of_hasSSP hω hssp hδ hωδ)

private lemma hasSphericalSectionProp_of_ker_eq_span_singleton {m n : ℕ}
    (hm : 0 < m) (hmn : m < n) (hnm : n - m = 1) {s : ℝ} (hs : 0 < s)
    {A : Matrix (Fin m) (Fin n) ℝ} {v₀ : EuclideanSpace ℝ (Fin n)}
    (hv₀_ne : v₀ ≠ 0) (hker : LinearMap.ker A.toEuclideanLin = Submodule.span ℝ {v₀})
    (hratio : Real.sqrt ((m : ℝ) / s) ≤ v₀.l1Norm / ‖v₀‖) :
    HasSphericalSectionProp m s (LinearMap.ker A.toEuclideanLin) := by
  rw [hasSphericalSectionProp_iff]
  refine ⟨hm, hmn, ?_, hs, fun v hv hv_ne ↦ ?_⟩
  · rw [hker, finrank_span_singleton hv₀_ne, hnm]
  · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp (hker ▸ hv)
    have ht_abs : 0 < |t| := abs_pos.mpr fun ht ↦ hv_ne (by rw [ht, zero_smul])
    rwa [EuclideanSpace.l1Norm_smul, norm_smul, Real.norm_eq_abs, mul_div_mul_left _ _ ht_abs.ne']

end SSP

/-! ### 3. Noise-free solution existence under SSP -/

section Theorem2

private lemma sortedL1L2_nine_tenths {ω : Fin 5 → ℝ} (hω_def : ω = ![9 / 10, 1, 1, 1, 1])
    {y : EuclideanSpace ℝ (Fin 5)} (hy : y ≠ 0) :
    sortedL1L2 ω y = 10 * (y.l1Norm / sortedAbs y 0) - 1 := by
  subst hω_def
  have hlead_pos : 0 < sortedAbs y 0 := sortedAbs_zero_pos (by decide) hy
  have hnum : sortedNumerator (![9 / 10, 1, 1, 1, 1] : Fin 5 → ℝ) y =
      y.l1Norm - (1 / 10 : ℝ) * sortedAbs y 0 := by
    rw [sortedNumerator_def, ← sum_sortedAbs y, Fin.sum_univ_five, Fin.sum_univ_five]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hden : sortedDenom (![9 / 10, 1, 1, 1, 1] : Fin 5 → ℝ) y =
      (1 / 10 : ℝ) * sortedAbs y 0 := by
    rw [sortedDenom_def, Fin.sum_univ_five]
    have hsum : (1 - (9 / 10 : ℝ)) ^ 2 * sortedAbs y 0 ^ 2 +
        (1 - 1) ^ 2 * sortedAbs y 1 ^ 2 + (1 - 1) ^ 2 * sortedAbs y 2 ^ 2 +
        (1 - 1) ^ 2 * sortedAbs y 3 ^ 2 + (1 - 1) ^ 2 * sortedAbs y 4 ^ 2 =
        ((1 / 10 : ℝ) * sortedAbs y 0) ^ 2 := by ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hsum, Real.sqrt_sq (mul_nonneg (by norm_num) hlead_pos.le)]
  rw [sortedL1L2_eq_div _ hy, hnum, hden]; field_simp [hlead_pos.ne']

private lemma ker_disproof5_eq_span :
    let A : Matrix (Fin 4) (Fin 5) ℝ :=
      Matrix.of ![![4, -9, 0, 0, 0], ![4, 0, -9, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]]
    let v₀ : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![9, 4, 4, 0, 0]
    LinearMap.ker A.toEuclideanLin = Submodule.span ℝ {v₀} := by
  intro A v₀
  refine ker_eq_span_singleton_of_mem_of_forall ?_ ?_
  · rw [LinearMap.mem_ker]; ext i; fin_cases i <;>
    · change (A.mulVec v₀.ofLp) _ = 0
      norm_num [A, v₀, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  · intro v hv; rw [LinearMap.mem_ker] at hv
    have hc : ∀ i : Fin 4, (A.mulVec v.ofLp) i = 0 := fun i ↦ congr_arg (fun z ↦ z i) hv
    have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_five] at h0 h1 h2 h3
    refine ⟨v 0 / 9, ?_⟩; ext i; fin_cases i <;> simp [v₀] <;> linarith

/-- Five-dimensional counterexample falsifying the noise-free existence bound
$\|\tilde{x}\|_0 < \delta^2 m / s$ under the spherical section property: with
$\omega = [9/10, 1, 1, 1, 1]$ and $s = 452 / 289$, we have $s^* = p^* = 161 / 9$ and
`SortedL1L2.noiseFreeMinSet ω A b = ∅`. -/
theorem not_noiseFreeMinSet_nonempty_of_ssp :
    ∃ (A : Matrix (Fin 4) (Fin 5) ℝ) (ω : Fin 5 → ℝ) (δ s : ℝ)
      (xTilde : EuclideanSpace ℝ (Fin 5)) (b : EuclideanSpace ℝ (Fin 4)),
      A = Matrix.of
        ![![4, -9, 0, 0, 0], ![4, 0, -9, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]] ∧
      ω = ![9 / 10, 1, 1, 1, 1] ∧ δ = 9 / 10 ∧ s = 4 * 113 / 289 ∧
      xTilde = WithLp.toLp 2 ![0, 0, 0, 1, 1] ∧ b = A.toEuclideanLin xTilde ∧
      IsSortedWeight ω ∧ 0 < δ ∧ (∀ i, δ ≤ ω i) ∧
      HasSphericalSectionProp 4 s (LinearMap.ker A.toEuclideanLin) ∧
      A.toEuclideanLin xTilde = b ∧ (xTilde.l0Norm : ℝ) < δ ^ 2 * (4 : ℝ) / s ∧
      kernelInf ω A = ((161 / 9 : ℝ) : EReal) ∧
      noiseFreeInf ω A b = ((161 / 9 : ℝ) : EReal) ∧
      noiseFreeMinSet ω A b = ∅ ∧ ¬ (noiseFreeMinSet ω A b).Nonempty := by
  set A : Matrix (Fin 4) (Fin 5) ℝ :=
    Matrix.of ![![4, -9, 0, 0, 0], ![4, 0, -9, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]]
  set ω : Fin 5 → ℝ := ![9 / 10, 1, 1, 1, 1]
  set δ : ℝ := 9 / 10; set s : ℝ := 4 * 113 / 289
  set xTilde : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0, 0, 0, 1, 1]
  set b : EuclideanSpace ℝ (Fin 4) := A.toEuclideanLin xTilde
  set v₀ : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![9, 4, 4, 0, 0]
  have hω : IsSortedWeight ω :=
    (show ω = fun i : Fin 5 ↦ if i.1 = 0 then (9 / 10 : ℝ) else 1 from by
      ext i; fin_cases i <;> rfl) ▸
      isSortedWeight_twoStep (by decide) (by norm_num) (by norm_num) le_rfl
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
    simpa [v₀] using congr_arg (fun y : EuclideanSpace ℝ (Fin 5) ↦ y 0) h0
  have hker_span : LinearMap.ker A.toEuclideanLin = Submodule.span ℝ {v₀} := ker_disproof5_eq_span
  have hv₀_l1 : v₀.l1Norm = 17 := by
    rw [EuclideanSpace.l1Norm_def, Fin.sum_univ_five]; norm_num [v₀]
  have hv₀_norm : ‖v₀‖ = Real.sqrt 113 := by
    rw [← Real.sqrt_sq (norm_nonneg v₀), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_five]
    norm_num [v₀]
  have hssp : HasSphericalSectionProp 4 s (LinearMap.ker A.toEuclideanLin) := by
    refine hasSphericalSectionProp_of_ker_eq_span_singleton (by decide) (by decide) rfl
      (by norm_num [s]) hv₀_ne hker_span ?_
    rw [hv₀_l1, hv₀_norm, show ((4 : ℕ) : ℝ) / s = 289 / 113 by norm_num [s],
      Real.sqrt_div (by norm_num), show (289 : ℝ) = 17 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hl0 : (xTilde.l0Norm : ℝ) < δ ^ 2 * (4 : ℝ) / s := by
    have hf : Finset.univ.filter (fun i : Fin 5 ↦ xTilde i ≠ 0) = {3, 4} := by
      ext i; fin_cases i <;> simp [xTilde]
    rw [EuclideanSpace.l0Norm_def, hf]; norm_num [δ, s]
  have hv₀_sorted : sortedAbs v₀ 0 = 9 := sortedAbs_zero_eq_of_le (by decide)
    (fun i ↦ by fin_cases i <;> norm_num [v₀]) (i₀ := 0) (by norm_num [v₀])
  have hv₀_R : sortedL1L2 ω v₀ = 161 / 9 := by
    rw [sortedL1L2_nine_tenths rfl hv₀_ne, hv₀_l1, hv₀_sorted]; norm_num
  have hkernel : kernelInf ω A = ((161 / 9 : ℝ) : EReal) := by
    refine le_antisymm
      (hv₀_R ▸ kernelInf_le_of_mem_ker (hker_span ▸ Submodule.mem_span_singleton_self v₀) hv₀_ne)
      (kernelInf_def ω A ▸ le_sInf ?_)
    rintro _ ⟨v, ⟨hv_ker, hv_ne⟩, rfl⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp (hker_span ▸ hv_ker)
    have ht_ne : t ≠ 0 := fun ht ↦ hv_ne (by rw [ht, zero_smul])
    dsimp only; rw [sortedL1L2_smul ω ht_ne v₀, hv₀_R]
  have hfeas_gt : ∀ y : EuclideanSpace ℝ (Fin 5), A.toEuclideanLin y = b →
      161 / 9 < sortedL1L2 ω y := fun y hy ↦ by
    have hdiff : y - xTilde ∈ LinearMap.ker A.toEuclideanLin := by
      rw [LinearMap.mem_ker, map_sub, hy, sub_self]
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hker_span ▸ hdiff)
    have hy_eq : ∀ i : Fin 5, y i = (t • v₀ + xTilde) i := fun i ↦ by
      have hi := congr_arg (fun z : EuclideanSpace ℝ (Fin 5) ↦ z i) ht
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
    have h0 : |y 0| = 9 * |t| := by rw [hy_eq 0]; simp [v₀, xTilde, abs_mul, mul_comm]
    have h1 : |y 1| = 4 * |t| := by rw [hy_eq 1]; simp [v₀, xTilde, abs_mul, mul_comm]
    have h2 : |y 2| = 4 * |t| := by rw [hy_eq 2]; simp [v₀, xTilde, abs_mul, mul_comm]
    have h3 : |y 3| = 1 := by rw [hy_eq 3]; simp [v₀, xTilde]
    have h4 : |y 4| = 1 := by rw [hy_eq 4]; simp [v₀, xTilde]
    have hy_ne : y ≠ 0 := fun hz ↦ by rw [hz, PiLp.zero_apply, abs_zero] at h3; norm_num at h3
    have hy_l1 : y.l1Norm = 17 * |t| + 2 := by
      rw [EuclideanSpace.l1Norm_def, Fin.sum_univ_five, h0, h1, h2, h3, h4]; ring
    have hy_abs : ∀ i : Fin 5, |y i| ≤ max (9 * |t|) 1 := fun i ↦ by
      fin_cases i
      · exact h0.symm ▸ le_max_left _ _
      · exact h1.symm ▸ (show 4 * |t| ≤ 9 * |t| by linarith [abs_nonneg t]).trans (le_max_left _ _)
      · exact h2.symm ▸ (show 4 * |t| ≤ 9 * |t| by linarith [abs_nonneg t]).trans (le_max_left _ _)
      · exact h3.symm ▸ le_max_right _ _
      · exact h4.symm ▸ le_max_right _ _
    rw [sortedL1L2_nine_tenths rfl hy_ne, hy_l1]
    by_cases ht1 : 9 * |t| ≤ 1
    · have hmax : sortedAbs y 0 = 1 := sortedAbs_zero_eq_of_le (by decide)
        (fun i ↦ (hy_abs i).trans (max_le ht1 le_rfl)) (i₀ := 3) h3
      rw [hmax]; linarith [abs_nonneg t]
    · push Not at ht1
      have hmax : sortedAbs y 0 = 9 * |t| := sortedAbs_zero_eq_of_le (by decide)
        (fun i ↦ (hy_abs i).trans (max_le le_rfl ht1.le)) (i₀ := 0) h0
      rw [hmax, lt_sub_iff_add_lt, show (161 / 9 : ℝ) + 1 = 170 / 9 by norm_num,
        ← mul_div_assoc, lt_div_iff₀ (by linarith : 0 < 9 * |t|)]
      linarith
  have hnf_inf : noiseFreeInf ω A b = ((161 / 9 : ℝ) : EReal) := by
    refine le_antisymm (hkernel ▸ noiseFreeInf_le_kernelInf hω ⟨xTilde, rfl⟩) ?_
    rw [noiseFreeInf_def]
    exact le_sInf fun _ ⟨y, hy, hEq⟩ ↦ hEq ▸ EReal.coe_le_coe_iff.mpr (hfeas_gt y hy).le
  have hempty : noiseFreeMinSet ω A b = ∅ := Set.eq_empty_of_forall_notMem fun y hy ↦ by
    have hval := (mem_noiseFreeMinSet_iff_eq_noiseFreeInf.mp hy).2
    rw [hnf_inf, EReal.coe_eq_coe_iff] at hval
    linarith [hfeas_gt y (mem_noiseFreeMinSet_iff.mp hy).1]
  refine ⟨A, ω, δ, s, xTilde, b, rfl, rfl, rfl, rfl, rfl, rfl, hω, by norm_num [δ],
    fun i ↦ by fin_cases i <;> norm_num [ω, δ], hssp, rfl, hl0, hkernel, hnf_inf, hempty,
    Set.not_nonempty_iff_eq_empty.mpr hempty⟩

/-- Noise-free solution existence under the spherical section property and $\omega_i \le \xi < 1$:
if $\|\tilde{x}\|_0 < ((\delta / (1 - \delta)) / (\xi / (1 - \xi)))^2 (m / s)$ for some feasible
$\tilde{x}$, then $s^* < p^*$ and `SortedL1L2.noiseFreeMinSet ω A b` is nonempty. -/
theorem noiseFreeMinSet_nonempty_of_ssp_of_le_xi {m n : ℕ} {ω : Fin n → ℝ}
    (hω : IsSortedWeight ω) {δ ξ : ℝ} (hδ : 0 < δ) (hωδ : ∀ i, δ ≤ ω i)
    (hω_le : ∀ i, ω i ≤ ξ) (hξ : ξ < 1) {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {s : ℝ}
    (hssp : HasSphericalSectionProp m s (LinearMap.ker A.toEuclideanLin))
    {xTilde : EuclideanSpace ℝ (Fin n)} (hxTilde : A.toEuclideanLin xTilde = b)
    (hlt : (xTilde.l0Norm : ℝ) < ((δ / (1 - δ)) / (ξ / (1 - ξ))) ^ 2 * ((m : ℝ) / s)) :
    noiseFreeInf ω A b < kernelInf ω A ∧ (noiseFreeMinSet ω A b).Nonempty := by
  set cδ : ℝ := δ / (1 - δ); set cξ : ℝ := ξ / (1 - ξ)
  have hcδ_pos : 0 < cδ :=
    div_pos hδ (sub_pos.mpr (lt_of_le_of_lt (hωδ ⟨0, hω.dim_pos⟩) hω.zero_lt_one))
  have hcξ_pos : 0 < cξ := div_pos
    (lt_of_lt_of_le (hδ.trans_le (hωδ ⟨0, hω.dim_pos⟩)) (hω_le ⟨0, hω.dim_pos⟩)) (sub_pos.mpr hξ)
  have hsqrt_lt : Real.sqrt (xTilde.l0Norm : ℝ) < (cδ / cξ) * Real.sqrt ((m : ℝ) / s) := by
    rw [← Real.sqrt_sq (mul_nonneg (div_nonneg hcδ_pos.le hcξ_pos.le) (Real.sqrt_nonneg _)),
      mul_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg m) hssp.s_pos.le)]
    exact Real.sqrt_lt_sqrt (Nat.cast_nonneg _) hlt
  have hR_lt : sortedL1L2 ω xTilde < cδ * Real.sqrt ((m : ℝ) / s) := calc
    sortedL1L2 ω xTilde ≤ cξ * Real.sqrt (xTilde.l0Norm : ℝ) :=
      (sortedL1L2_le_div_mul_sqrt_l0Norm hω hω_le hξ xTilde).1
    _ < cξ * ((cδ / cξ) * Real.sqrt ((m : ℝ) / s)) := mul_lt_mul_of_pos_left hsqrt_lt hcξ_pos
    _ = cδ * Real.sqrt ((m : ℝ) / s) := by field_simp [hcξ_pos.ne']
  have hs_lt_p : noiseFreeInf ω A b < kernelInf ω A := calc
    noiseFreeInf ω A b ≤ (sortedL1L2 ω xTilde : EReal) := noiseFreeInf_le_of_eq hxTilde
    _ < ((cδ * Real.sqrt ((m : ℝ) / s) : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr hR_lt
    _ ≤ kernelInf ω A := div_one_sub_mul_sqrt_div_le_kernelInf_of_hasSSP hω hssp hδ.le hωδ
  exact ⟨hs_lt_p,
    noiseFreeMinSet_nonempty_of_noiseFreeInf_lt_kernelInf hω ⟨xTilde, hxTilde⟩ hs_lt_p⟩

/-- Noise-free solution existence under the spherical section property when $\omega_i \le 1 / 2$:
$\|\tilde{x}\|_0 < \delta^2 m / s$ implies $s^* < p^*$ and
`(SortedL1L2.noiseFreeMinSet ω A b).Nonempty`. -/
theorem noiseFreeMinSet_nonempty_of_ssp_of_le_half {m n : ℕ} {ω : Fin n → ℝ}
    (hω : IsSortedWeight ω) {δ : ℝ} (hδ : 0 < δ) (hωδ : ∀ i, δ ≤ ω i)
    (hω_le : ∀ i, ω i ≤ 1 / 2) {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {s : ℝ}
    (hssp : HasSphericalSectionProp m s (LinearMap.ker A.toEuclideanLin))
    {xTilde : EuclideanSpace ℝ (Fin n)} (hxTilde : A.toEuclideanLin xTilde = b)
    (hlt : (xTilde.l0Norm : ℝ) < δ ^ 2 * (m : ℝ) / s) :
    noiseFreeInf ω A b < kernelInf ω A ∧ (noiseFreeMinSet ω A b).Nonempty := by
  have hδ_le_div : δ ≤ δ / (1 - δ) :=
    (le_div_iff₀ (sub_pos.mpr (lt_of_le_of_lt (hωδ ⟨0, hω.dim_pos⟩) hω.zero_lt_one))).mpr
      (by nlinarith)
  have hsq : δ ^ 2 ≤ ((δ / (1 - δ)) / ((1 / 2 : ℝ) / (1 - 1 / 2))) ^ 2 := by
    rw [show (1 / 2 : ℝ) / (1 - 1 / 2) = 1 by norm_num, div_one]
    exact sq_le_sq' (by linarith) hδ_le_div
  refine noiseFreeMinSet_nonempty_of_ssp_of_le_xi hω hδ hωδ hω_le (by norm_num) hssp hxTilde ?_
  calc
    (xTilde.l0Norm : ℝ) < δ ^ 2 * (m : ℝ) / s := hlt
    _ = δ ^ 2 * ((m : ℝ) / s) := mul_div_assoc _ _ _
    _ ≤ ((δ / (1 - δ)) / ((1 / 2 : ℝ) / (1 - 1 / 2))) ^ 2 * ((m : ℝ) / s) :=
      mul_le_mul_of_nonneg_right hsq (div_nonneg (Nat.cast_nonneg m) hssp.s_pos.le)

/-- Unconditional noise-free solution existence under the spherical section property without
$\xi < 1$: $\|\tilde{x}\|_0 < (1 - \omega_0) \frac{\delta}{1 - \delta} \sqrt{m / s}$ implies
$s^* < p^*$ and `(SortedL1L2.noiseFreeMinSet ω A b).Nonempty`. -/
theorem noiseFreeMinSet_nonempty_of_ssp_unconditional {m n : ℕ} {ω : Fin n → ℝ}
    (hω : IsSortedWeight ω) {δ : ℝ} (hδ : 0 < δ) (hωδ : ∀ i, δ ≤ ω i)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {s : ℝ}
    (hssp : HasSphericalSectionProp m s (LinearMap.ker A.toEuclideanLin))
    {xTilde : EuclideanSpace ℝ (Fin n)} (hxTilde : A.toEuclideanLin xTilde = b)
    (hlt : (xTilde.l0Norm : ℝ) < (1 - ω ⟨0, hω.dim_pos⟩) * (δ / (1 - δ)) *
      Real.sqrt ((m : ℝ) / s)) :
    noiseFreeInf ω A b < kernelInf ω A ∧ (noiseFreeMinSet ω A b).Nonempty := by
  have hR_lt : sortedL1L2 ω xTilde < (δ / (1 - δ)) * Real.sqrt ((m : ℝ) / s) :=
    (sortedL1L2_le_l0Norm_div_one_sub_zero hω xTilde).1.trans_lt
      ((div_lt_iff₀ hω.one_sub_zero_pos).mpr (by linarith))
  have hs_lt_p : noiseFreeInf ω A b < kernelInf ω A := calc
    noiseFreeInf ω A b ≤ (sortedL1L2 ω xTilde : EReal) := noiseFreeInf_le_of_eq hxTilde
    _ < (((δ / (1 - δ)) * Real.sqrt ((m : ℝ) / s) : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr hR_lt
    _ ≤ kernelInf ω A := div_one_sub_mul_sqrt_div_le_kernelInf_of_hasSSP hω hssp hδ.le hωδ
  exact ⟨hs_lt_p,
    noiseFreeMinSet_nonempty_of_noiseFreeInf_lt_kernelInf hω ⟨xTilde, hxTilde⟩ hs_lt_p⟩

end Theorem2

/-! ### 4. Noisy solution existence -/

section Theorem3

/-- Three-dimensional full-row-rank counterexample falsifying noisy solution existence under
$0 < \lambda < \|b\|_2^2 / (2 (\sqrt{n} - \delta))$ even for $\omega \equiv 1 / 2$: with
$A \in \mathbb{R}^{2 \times 3}$ of rank $2$, $b = (1, 1)$, $\delta = 1 / 2$, and
$\lambda = 1 / 2$, we have $F^* = 1 / 2 < F(x)$ for all $x$, so
`SortedL1L2.noisyMinSet ω A b lam = ∅`. -/
theorem not_noisyMinSet_nonempty_of_fullRowRank :
    ∃ (A : Matrix (Fin 2) (Fin 3) ℝ) (ω : Fin 3 → ℝ) (b : EuclideanSpace ℝ (Fin 2))
      (δ lam : ℝ),
      A = Matrix.of ![![0, 1, 0], ![0, 0, 1]] ∧ ω = (fun _ ↦ 1 / 2) ∧
      b = WithLp.toLp 2 ![1, 1] ∧ δ = 1 / 2 ∧ lam = 1 / 2 ∧
      A.rank = 2 ∧ Function.Surjective A.toEuclideanLin ∧ b ≠ 0 ∧
      IsSortedWeight ω ∧ 0 < δ ∧ (∀ i, δ ≤ ω i) ∧
      0 < lam ∧ lam < ‖b‖ ^ 2 / (2 * (Real.sqrt 3 - δ)) ∧
      noisyInf ω A b lam = 1 / 2 ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), 1 / 2 < noisyObj ω A b lam x) ∧
      noisyMinSet ω A b lam = ∅ ∧ ¬ (noisyMinSet ω A b lam).Nonempty := by
  set A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![0, 1, 0], ![0, 0, 1]]
  set ω : Fin 3 → ℝ := fun _ ↦ 1 / 2
  set b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  set δ : ℝ := 1 / 2; set lam : ℝ := 1 / 2
  have hω : IsSortedWeight ω := isSortedWeight_const (by decide) (by norm_num) (by norm_num)
  have hsurj : Function.Surjective A.toEuclideanLin := fun y ↦
    ⟨WithLp.toLp 2 ![0, y 0, y 1], by
      ext i; fin_cases i <;>
        (change (A.mulVec (WithLp.toLp 2 ![0, y 0, y 1]).ofLp) _ = y _
         simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three])⟩
  have hrank : A.rank = 2 := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin, LinearMap.range_eq_top.mpr hsurj,
      finrank_top, finrank_euclideanSpace_fin]
  have hb_ne : b ≠ 0 := fun h0 ↦ by
    simpa [b] using congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) h0
  have hbnorm_sq : ‖b‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [b]
  have hlam_lt : lam < ‖b‖ ^ 2 / (2 * (Real.sqrt 3 - δ)) := by
    have hsqrt3_pos : (1 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hsqrt3_lt : Real.sqrt 3 < 5 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    rw [hbnorm_sq, show δ = 1 / 2 from rfl, show lam = 1 / 2 from rfl,
      lt_div_iff₀ (by linarith)]; linarith
  have hgt : ∀ x : EuclideanSpace ℝ (Fin 3), 1 / 2 < noisyObj ω A b lam x := fun x ↦ by
    by_cases hx : x = 0
    · subst hx; rw [noisyObj_zero, hbnorm_sq]; norm_num
    · have h0 : (A.toEuclideanLin x) 0 = x 1 := by
        change (A.mulVec x.ofLp) 0 = x 1; simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have h1 : (A.toEuclideanLin x) 1 = x 2 := by
        change (A.mulVec x.ofLp) 1 = x 2; simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have hAx : ‖A.toEuclideanLin x - b‖ ^ 2 = (x 1 - 1) ^ 2 + (x 2 - 1) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, PiLp.sub_apply,
          h0, h1]; simp [b]
      rw [noisyObj_def, hAx, sortedL1L2_const_half rfl]
      by_cases hres : (x 1 - 1) ^ 2 + (x 2 - 1) ^ 2 = 0
      · have ⟨hx1, hx2⟩ : x 1 = 1 ∧ x 2 = 1 := ⟨by nlinarith, by nlinarith⟩
        have hl1 : x.l1Norm = |x 0| + 2 := by
          rw [EuclideanSpace.l1Norm_def, Fin.sum_univ_three, hx1, hx2]; norm_num [abs_one]; ring
        have hnorm_sq : ‖x‖ ^ 2 = x 0 ^ 2 + 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hx1, hx2]; ring
        have hratio_gt : 1 < x.l1Norm / ‖x‖ := (one_lt_div (norm_pos_iff.mpr hx)).mpr <| by
          rw [← sq_lt_sq₀ (norm_nonneg x) (EuclideanSpace.l1Norm_nonneg x), hnorm_sq, hl1]
          nlinarith [sq_abs (x 0), abs_nonneg (x 0)]
        rw [hres, mul_zero, add_zero]; linarith [show lam = 1 / 2 from rfl]
      · linarith [show lam = 1 / 2 from rfl,
          lt_of_le_of_ne (show 0 ≤ (x 1 - 1) ^ 2 + (x 2 - 1) ^ 2 by positivity) (Ne.symm hres),
          (one_le_div (norm_pos_iff.mpr hx)).mpr (EuclideanSpace.norm_le_l1Norm x)]
  have hinf : noisyInf ω A b lam = 1 / 2 := by
    refine le_antisymm ?_ (noisyInf_def ω A b lam ▸ le_csInf (Set.range_nonempty _)
      (by rintro _ ⟨x, rfl⟩; exact (hgt x).le))
    set x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 1]
    set v₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
      simpa [v₀] using congr_arg (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) h0
    have hfeas_seq : ∀ k : ℕ, A.toEuclideanLin (x₀ + (k : ℝ) • v₀) = b := fun k ↦ by
      ext i; fin_cases i <;>
        (change (A.mulVec (x₀ + (k : ℝ) • v₀).ofLp) _ = b _
         simp [A, x₀, v₀, b, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
    have hv₀_R : sortedL1L2 ω v₀ = 1 := by
      have hnorm : ‖v₀‖ = 1 := by
        rw [← Real.sqrt_sq (norm_nonneg v₀), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        norm_num [v₀]
      rw [sortedL1L2_const_half rfl, EuclideanSpace.l1Norm_def, Fin.sum_univ_three, hnorm]
      norm_num [v₀]
    have hlim : Tendsto (fun k : ℕ ↦ noisyObj ω A b lam (x₀ + (k : ℝ) • v₀)) atTop
        (nhds (1 / 2 : ℝ)) := by
      rw [show (fun k : ℕ ↦ noisyObj ω A b lam (x₀ + (k : ℝ) • v₀)) =
          fun k : ℕ ↦ lam * sortedL1L2 ω (x₀ + (k : ℝ) • v₀) from funext fun k ↦ by
        rw [noisyObj_def, hfeas_seq k, sub_self, norm_zero, sq, mul_zero, mul_zero, add_zero]]
      simpa [lam, hv₀_R] using (tendsto_sortedL1L2_add_nat_smul hω x₀ hv₀_ne).const_mul lam
    exact ge_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦
      noisyInf_le (fun i ↦ (hω.pos i).le) A b (by norm_num [lam]) (x₀ + (k : ℝ) • v₀))
  have hempty : noisyMinSet ω A b lam = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦ by
    have hle := (mem_noisyMinSet_iff_eq_noisyInf (fun i ↦ (hω.pos i).le)
      (by norm_num [lam])).mp hx
    linarith [hgt x, hinf]
  exact ⟨A, ω, b, δ, lam, rfl, rfl, rfl, rfl, rfl, hrank, hsurj, hb_ne, hω, by norm_num [δ],
    fun i ↦ by fin_cases i <;> norm_num [ω, δ], by norm_num [lam], hlam_lt, hinf, hgt, hempty,
    Set.not_nonempty_iff_eq_empty.mpr hempty⟩

private lemma exists_minimizing_seq_noisyObj {m n : ℕ} {ω : Fin n → ℝ}
    (hω : IsSortedWeight ω) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ x : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ k : ℕ, noisyObj ω A b lam (x k) < noisyInf ω A b lam + 1 / ((k : ℝ) + 1)) ∧
      Tendsto (fun k : ℕ ↦ noisyObj ω A b lam (x k)) atTop (nhds (noisyInf ω A b lam)) := by
  have hω_nonneg : ∀ i, 0 ≤ ω i := fun i ↦ (hω.pos i).le
  have hex : ∀ k : ℕ, ∃ y : EuclideanSpace ℝ (Fin n),
      noisyObj ω A b lam y < noisyInf ω A b lam + 1 / ((k : ℝ) + 1) := fun k ↦ by
    rw [noisyInf_def] at *
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _)
      (lt_add_of_pos_right (sInf (Set.range (noisyObj ω A b lam)))
        (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity))
    exact ⟨y, hy⟩
  choose x hx using hex
  refine ⟨x, hx, tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat)⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (noisyInf_le hω_nonneg A b hlam (x k)))]
  linarith [hx k]

private lemma norm_toEuclideanLin_le_of_noisyObj_le {m n : ℕ} {ω : Fin n → ℝ}
    (hω_nonneg : ∀ i, 0 ≤ ω i) {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {lam : ℝ} (hlam : 0 ≤ lam)
    {y : EuclideanSpace ℝ (Fin n)} (hy : noisyObj ω A b lam y ≤ noisyInf ω A b lam + 1) :
    ‖A.toEuclideanLin y‖ ≤ Real.sqrt (2 * (noisyInf ω A b lam + 1)) + ‖b‖ := by
  have hres_sq : ‖A.toEuclideanLin y - b‖ ^ 2 ≤ 2 * (noisyInf ω A b lam + 1) := by
    rw [noisyObj_def] at hy
    have hpen : 0 ≤ lam * sortedL1L2 ω y := mul_nonneg hlam (sortedL1L2_nonneg hω_nonneg _)
    linarith
  have hres_le : ‖A.toEuclideanLin y - b‖ ≤ Real.sqrt (2 * (noisyInf ω A b lam + 1)) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hres_sq
  calc
    ‖A.toEuclideanLin y‖ = ‖(A.toEuclideanLin y - b) + b‖ := by congr 1; abel
    _ ≤ ‖A.toEuclideanLin y - b‖ + ‖b‖ := norm_add_le _ _
    _ ≤ Real.sqrt (2 * (noisyInf ω A b lam + 1)) + ‖b‖ := add_le_add hres_le le_rfl

private lemma noisyMinSet_nonempty_of_bdd_seq {m n : ℕ} {ω : Fin n → ℝ}
    (hω : IsSortedWeight ω) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {lam : ℝ} (hlam : 0 ≤ lam) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (hlim : Tendsto (fun k ↦ noisyObj ω A b lam (x k)) atTop (nhds (noisyInf ω A b lam)))
    (hbdd : BddAbove (Set.range fun k ↦ ‖x k‖)) :
    (noisyMinSet ω A b lam).Nonempty := by
  have hω_nonneg : ∀ i, 0 ≤ ω i := fun i ↦ (hω.pos i).le
  obtain ⟨R, hR⟩ := hbdd
  obtain ⟨xBar, _, φ, hφ_mono, hx_lim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).tendsto_subseq
      fun k ↦ Metric.mem_closedBall.mpr ((dist_zero_right _).trans_le (hR ⟨k, rfl⟩))
  have hobj_sub : Tendsto (fun j ↦ noisyObj ω A b lam (x (φ j))) atTop
      (nhds (noisyInf ω A b lam)) := hlim.comp hφ_mono.tendsto_atTop
  by_cases hxBar : xBar = 0
  · have hres_cont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
        (1 / 2 : ℝ) * ‖A.toEuclideanLin y - b‖ ^ 2) := by fun_prop
    have hcomp : Tendsto (fun j ↦ (1 / 2 : ℝ) * ‖A.toEuclideanLin (x (φ j)) - b‖ ^ 2) atTop
        (nhds ((1 / 2 : ℝ) * ‖A.toEuclideanLin xBar - b‖ ^ 2)) :=
      hres_cont.continuousAt.tendsto.comp hx_lim
    have hres_lim : Tendsto (fun j ↦ (1 / 2 : ℝ) * ‖A.toEuclideanLin (x (φ j)) - b‖ ^ 2) atTop
        (nhds (noisyObj ω A b lam 0)) := by
      rwa [hxBar, map_zero, zero_sub, norm_neg, ← noisyObj_zero ω A b lam] at hcomp
    have hle_zero : noisyObj ω A b lam 0 ≤ noisyInf ω A b lam := by
      refine le_of_tendsto_of_tendsto hres_lim hobj_sub (Filter.Eventually.of_forall fun j ↦ ?_)
      dsimp only; rw [noisyObj_def]
      have hpen : 0 ≤ lam * sortedL1L2 ω (x (φ j)) :=
        mul_nonneg hlam (sortedL1L2_nonneg hω_nonneg _)
      linarith
    exact ⟨0, (mem_noisyMinSet_iff_eq_noisyInf hω_nonneg hlam).mpr
      (le_antisymm hle_zero (noisyInf_le hω_nonneg A b hlam 0))⟩
  · have hcont_at : ContinuousAt (noisyObj ω A b lam) xBar := by
      rw [show noisyObj ω A b lam =
          fun y ↦ lam * sortedL1L2 ω y + (1 / 2 : ℝ) * ‖A.toEuclideanLin y - b‖ ^ 2 from
        funext (noisyObj_def ω A b lam)]
      exact ((continuousAt_sortedL1L2 hω hxBar).const_mul lam).add
        (by fun_prop : Continuous fun y ↦ (1 / 2 : ℝ) * ‖A.toEuclideanLin y - b‖ ^ 2).continuousAt
    exact ⟨xBar, (mem_noisyMinSet_iff_eq_noisyInf hω_nonneg hlam).mpr
      (tendsto_nhds_unique (hcont_at.tendsto.comp hx_lim) hobj_sub)⟩

private lemma kernelInf_eq_coe_toReal {m n : ℕ} {ω : Fin n → ℝ} (hω : IsSortedWeight ω)
    {A : Matrix (Fin m) (Fin n) ℝ} (hker : LinearMap.ker A.toEuclideanLin ≠ ⊥) :
    ((kernelInf ω A).toReal : EReal) = kernelInf ω A := by
  have hδ : 0 < ω ⟨0, hω.dim_pos⟩ := hω.pos ⟨0, hω.dim_pos⟩
  obtain ⟨hp_ge, hp_top, _⟩ := kernelInf_lt_top_and_kernelMinSet_nonempty hω hδ
    (fun i ↦ hω.monotone (Fin.le_def.mpr (Nat.zero_le i.1))) hker
  exact EReal.coe_toReal hp_top.ne
    (lt_of_lt_of_le EReal.bot_lt_zero ((EReal.coe_nonneg.mpr hδ.le).trans hp_ge)).ne'

/-- Noisy solution existence in the injective regime: whenever $\ker(A) = \{0\}$,
`SortedL1L2.noisyObj ω A b lam` is coercive via `MonotoneEquation.minSingularValue`, so
`(SortedL1L2.noisyMinSet ω A b lam).Nonempty` holds for every $\lambda \ge 0$. -/
theorem noisyMinSet_nonempty_of_ker_eq_bot {m n : ℕ} {ω : Fin n → ℝ}
    (hω : IsSortedWeight ω) {lam : ℝ} (hlam : 0 ≤ lam)
    {A : Matrix (Fin m) (Fin n) ℝ} (b : EuclideanSpace ℝ (Fin m))
    (hker : LinearMap.ker A.toEuclideanLin = ⊥) :
    (noisyMinSet ω A b lam).Nonempty := by
  have : Nonempty (Fin n) := ⟨⟨0, hω.dim_pos⟩⟩
  let Aclm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    ⟨A.toEuclideanLin, A.toEuclideanLin.continuous_of_finiteDimensional⟩
  have hσ_pos : 0 < MonotoneEquation.minSingularValue Aclm :=
    MonotoneEquation.minSingularValue_pos_of_ker_eq_bot (show Aclm.ker = ⊥ from hker)
  obtain ⟨x, hx_lt, hlim⟩ := exists_minimizing_seq_noisyObj hω A b hlam
  have hbdd : BddAbove (Set.range fun k ↦ ‖x k‖) := by
    refine ⟨(Real.sqrt (2 * (noisyInf ω A b lam + 1)) + ‖b‖) /
      MonotoneEquation.minSingularValue Aclm, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hk1 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hAx := norm_toEuclideanLin_le_of_noisyObj_le (fun i ↦ (hω.pos i).le) hlam
      ((hx_lt k).le.trans (by linarith))
    exact (le_div_iff₀' hσ_pos).mpr
      ((MonotoneEquation.minSingularValue_mul_norm_le Aclm (x k)).trans (by simpa [Aclm] using hAx))
  exact noisyMinSet_nonempty_of_bdd_seq hω A b hlam x hlim hbdd

/-- General underdetermined noisy solution existence criterion: whenever $\ker(A) \ne \{0\}$,
$0 < \lambda$, and $F^* < \lambda p^*$, `(SortedL1L2.noisyMinSet ω A b lam).Nonempty`. -/
theorem noisyMinSet_nonempty_of_noisyInf_lt_lam_mul_kernelInf {m n : ℕ} {ω : Fin n → ℝ}
    (hω : IsSortedWeight ω) {lam : ℝ} (hlam : 0 < lam)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hker : LinearMap.ker A.toEuclideanLin ≠ ⊥)
    (hlt : (noisyInf ω A b lam : EReal) < (lam : EReal) * kernelInf ω A) :
    (noisyMinSet ω A b lam).Nonempty := by
  set pReal : ℝ := (kernelInf ω A).toReal
  have hp_eq : (pReal : EReal) = kernelInf ω A := kernelInf_eq_coe_toReal hω hker
  have hlt_real : noisyInf ω A b lam < lam * pReal := by
    rwa [← hp_eq, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hlt
  obtain ⟨x, hx_lt, hlim⟩ := exists_minimizing_seq_noisyObj hω A b hlam.le
  have hbdd : BddAbove (Set.range fun k ↦ ‖x k‖) := by
    by_contra hunbdd
    obtain ⟨φ, hφ_mono, hφ_ge⟩ := exists_subseq_norm_ge_sol x hunbdd
    let u : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ ‖x (φ k)‖⁻¹ • x (φ k)
    have hnorm_pos : ∀ k, 0 < ‖x (φ k)‖ := fun k ↦ lt_of_lt_of_le (by positivity) (hφ_ge k)
    have hu_mem : ∀ k, u k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun k ↦ by
      dsimp only [u]
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos (hnorm_pos k), inv_mul_cancel₀ (hnorm_pos k).ne']
    obtain ⟨uStar, huStar_mem, ψ, hψ_mono, hu_lim⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).tendsto_subseq hu_mem
    have huStar_ne : uStar ≠ 0 := fun h0 ↦ by
      have h1 : ‖uStar‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using huStar_mem
      rw [h0, norm_zero] at h1; linarith
    have hAu_lim : Tendsto (fun j ↦ A.toEuclideanLin (u (ψ j))) atTop (nhds 0) := by
      have hinv : Tendsto (fun j ↦ (‖x (φ (ψ j))‖ : ℝ)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_atTop.mpr fun M ↦ by
          obtain ⟨N, hN⟩ := exists_nat_ge M
          exact ⟨N, fun j hj ↦ by
            have hj' : (N : ℝ) ≤ (ψ j : ℝ) := by exact_mod_cast le_trans hj (hψ_mono.id_le j)
            linarith [hφ_ge (ψ j)]⟩)
      set C : ℝ := Real.sqrt (2 * (noisyInf ω A b lam + 1)) + ‖b‖
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun j ↦ ?_) (by simpa using hinv.mul_const C))
      dsimp only [u]
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hnorm_pos (ψ j))]
      have hk1 : 1 / ((φ (ψ j) : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      exact mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_of_noisyObj_le (fun i ↦ (hω.pos i).le)
        hlam.le ((hx_lt (φ (ψ j))).le.trans (by linarith))) (inv_pos.mpr (hnorm_pos (ψ j))).le
    have huStar_ker : uStar ∈ LinearMap.ker A.toEuclideanLin := LinearMap.mem_ker.mpr
      (tendsto_nhds_unique
        ((A.toEuclideanLin.continuous_of_finiteDimensional).continuousAt.tendsto.comp hu_lim)
        hAu_lim)
    have hle_real : lam * sortedL1L2 ω uStar ≤ noisyInf ω A b lam := by
      refine le_of_tendsto_of_tendsto
        (((continuousAt_sortedL1L2 hω huStar_ne).tendsto.comp hu_lim).const_mul lam)
        (hlim.comp (StrictMono.tendsto_atTop (StrictMono.comp hφ_mono hψ_mono)))
        (Filter.Eventually.of_forall fun j ↦ ?_)
      dsimp only [u, Function.comp_apply]
      rw [sortedL1L2_smul ω (inv_ne_zero (hnorm_pos (ψ j)).ne') (x (φ (ψ j))), noisyObj_def]
      have hsq : 0 ≤ (1 / 2 : ℝ) * ‖A.toEuclideanLin (x (φ (ψ j))) - b‖ ^ 2 := by positivity
      linarith
    have hp_le : pReal ≤ sortedL1L2 ω uStar :=
      EReal.coe_le_coe_iff.mp (hp_eq.symm ▸ kernelInf_le_of_mem_ker huStar_ker huStar_ne)
    linarith [mul_le_mul_of_nonneg_left hp_le hlam.le]
  exact noisyMinSet_nonempty_of_bdd_seq hω A b hlam.le x hlim hbdd

/-- Noisy solution existence from $s^* < p^*$: whenever $b \in \mathrm{range}(A)$ and
$s^* < p^*$, `(SortedL1L2.noisyMinSet ω A b lam).Nonempty` holds for every $\lambda > 0$. -/
theorem noisyMinSet_nonempty_of_noiseFreeInf_lt_kernelInf {m n : ℕ} {ω : Fin n → ℝ}
    (hω : IsSortedWeight ω) {lam : ℝ} (hlam : 0 < lam)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hb : b ∈ LinearMap.range A.toEuclideanLin) (hlt : noiseFreeInf ω A b < kernelInf ω A) :
    (noisyMinSet ω A b lam).Nonempty := by
  by_cases hker : LinearMap.ker A.toEuclideanLin = ⊥
  · exact noisyMinSet_nonempty_of_ker_eq_bot hω hlam.le b hker
  · obtain ⟨xBar, hxBar⟩ := noiseFreeMinSet_nonempty_of_noiseFreeInf_lt_kernelInf hω hb hlt
    obtain ⟨hxBar_feas, hxBar_eq⟩ := (mem_noiseFreeMinSet_iff_eq_noiseFreeInf).mp hxBar
    set pReal : ℝ := (kernelInf ω A).toReal
    have hp_eq : (pReal : EReal) = kernelInf ω A := kernelInf_eq_coe_toReal hω hker
    have hRx_lt : sortedL1L2 ω xBar < pReal := by rwa [← EReal.coe_lt_coe_iff, hxBar_eq, hp_eq]
    have hobj_eq : noisyObj ω A b lam xBar = lam * sortedL1L2 ω xBar := by
      rw [noisyObj_def, hxBar_feas, sub_self, norm_zero, sq, mul_zero, mul_zero, add_zero]
    have hinf_lt : (noisyInf ω A b lam : EReal) < (lam : EReal) * kernelInf ω A := by
      rw [← hp_eq, ← EReal.coe_mul, EReal.coe_lt_coe_iff]
      exact (noisyInf_le (fun i ↦ (hω.pos i).le) A b hlam.le xBar).trans_lt
        (hobj_eq ▸ mul_lt_mul_of_pos_left hRx_lt hlam)
    exact noisyMinSet_nonempty_of_noisyInf_lt_lam_mul_kernelInf hω hlam hker hinf_lt

/-- SSP noisy solution existence for all $\lambda > 0$ when $\omega_i \le \xi < 1$. -/
theorem noisyMinSet_nonempty_of_ssp_of_le_xi {m n : ℕ} {ω : Fin n → ℝ}
    (hω : IsSortedWeight ω) {δ ξ : ℝ} (hδ : 0 < δ) (hωδ : ∀ i, δ ≤ ω i)
    (hω_le : ∀ i, ω i ≤ ξ) (hξ : ξ < 1) {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {s : ℝ}
    (hssp : HasSphericalSectionProp m s (LinearMap.ker A.toEuclideanLin))
    {xTilde : EuclideanSpace ℝ (Fin n)} (hxTilde : A.toEuclideanLin xTilde = b)
    (hlt : (xTilde.l0Norm : ℝ) < ((δ / (1 - δ)) / (ξ / (1 - ξ))) ^ 2 * ((m : ℝ) / s))
    {lam : ℝ} (hlam : 0 < lam) :
    (noisyMinSet ω A b lam).Nonempty :=
  noisyMinSet_nonempty_of_noiseFreeInf_lt_kernelInf hω hlam ⟨xTilde, hxTilde⟩
    (noiseFreeMinSet_nonempty_of_ssp_of_le_xi hω hδ hωδ hω_le hξ hssp hxTilde hlt).1

/-- SSP noisy solution existence for all $\lambda > 0$ when $\omega_i \le 1 / 2$. -/
theorem noisyMinSet_nonempty_of_ssp_of_le_half {m n : ℕ} {ω : Fin n → ℝ}
    (hω : IsSortedWeight ω) {δ : ℝ} (hδ : 0 < δ) (hωδ : ∀ i, δ ≤ ω i)
    (hω_le : ∀ i, ω i ≤ 1 / 2) {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {s : ℝ}
    (hssp : HasSphericalSectionProp m s (LinearMap.ker A.toEuclideanLin))
    {xTilde : EuclideanSpace ℝ (Fin n)} (hxTilde : A.toEuclideanLin xTilde = b)
    (hlt : (xTilde.l0Norm : ℝ) < δ ^ 2 * (m : ℝ) / s)
    {lam : ℝ} (hlam : 0 < lam) :
    (noisyMinSet ω A b lam).Nonempty :=
  noisyMinSet_nonempty_of_noiseFreeInf_lt_kernelInf hω hlam ⟨xTilde, hxTilde⟩
    (noiseFreeMinSet_nonempty_of_ssp_of_le_half hω hδ hωδ hω_le hssp hxTilde hlt).1

/-- Unconditional SSP noisy solution existence for all $\lambda > 0$ without $\xi < 1$. -/
theorem noisyMinSet_nonempty_of_ssp_unconditional {m n : ℕ} {ω : Fin n → ℝ}
    (hω : IsSortedWeight ω) {δ : ℝ} (hδ : 0 < δ) (hωδ : ∀ i, δ ≤ ω i)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {s : ℝ}
    (hssp : HasSphericalSectionProp m s (LinearMap.ker A.toEuclideanLin))
    {xTilde : EuclideanSpace ℝ (Fin n)} (hxTilde : A.toEuclideanLin xTilde = b)
    (hlt : (xTilde.l0Norm : ℝ) < (1 - ω ⟨0, hω.dim_pos⟩) * (δ / (1 - δ)) *
      Real.sqrt ((m : ℝ) / s))
    {lam : ℝ} (hlam : 0 < lam) :
    (noisyMinSet ω A b lam).Nonempty :=
  noisyMinSet_nonempty_of_noiseFreeInf_lt_kernelInf hω hlam ⟨xTilde, hxTilde⟩
    (noiseFreeMinSet_nonempty_of_ssp_unconditional hω hδ hωδ hssp hxTilde hlt).1

end Theorem3

/-! ### 5. Joint intended-domain non-vacuity witness -/

section NonVacuity

/-- Joint intended-domain non-vacuity witness on `m = 4`, `n = 5`:
the finite-difference matrix $A \in \mathbb{R}^{4 \times 5}$, sorted weight vector
$\omega = [2/5, 1/2, 1/2, 1/2, 1/2]$, sparse signal $\tilde{x} = e_0$, and nonzero observation
$b = A \tilde{x}$ simultaneously satisfy all hypotheses of the repaired noise-free, kernel, SSP,
and noisy theorems. -/
theorem exists_joint_nonvacuous_witness :
    ∃ (A : Matrix (Fin 4) (Fin 5) ℝ) (ω : Fin 5 → ℝ) (δ ξ s : ℝ)
      (xTilde : EuclideanSpace ℝ (Fin 5)) (b : EuclideanSpace ℝ (Fin 4)),
      A = Matrix.of
        ![![1, -1, 0, 0, 0], ![0, 1, -1, 0, 0], ![0, 0, 1, -1, 0], ![0, 0, 0, 1, -1]] ∧
      ω = ![2 / 5, 1 / 2, 1 / 2, 1 / 2, 1 / 2] ∧ δ = 2 / 5 ∧ ξ = 1 / 2 ∧ s = 4 / 5 ∧
      xTilde = EuclideanSpace.single 0 1 ∧ b = A.toEuclideanLin xTilde ∧
      b ≠ 0 ∧ (4 : ℕ) < 5 ∧ b ∈ LinearMap.range A.toEuclideanLin ∧
      IsSortedWeight ω ∧ 0 < δ ∧ (∀ i, δ ≤ ω i) ∧ (∀ i, ω i ≤ ξ) ∧ ξ < 1 ∧
      HasSphericalSectionProp 4 s (LinearMap.ker A.toEuclideanLin) ∧
      (xTilde.l0Norm : ℝ) < ((δ / (1 - δ)) / (ξ / (1 - ξ))) ^ 2 * ((4 : ℝ) / s) ∧
      noiseFreeInf ω A b < kernelInf ω A ∧
      (noiseFreeMinSet ω A b).Nonempty ∧
      (kernelMinSet ω A).Nonempty ∧
      ∃ Λ > 0, ∀ lam : ℝ, 0 < lam → lam < Λ →
        (noisyMinSet ω A b lam).Nonempty ∧
        (0 : EuclideanSpace ℝ (Fin 5)) ∉ noisyMinSet ω A b lam := by
  set A : Matrix (Fin 4) (Fin 5) ℝ :=
    Matrix.of ![![1, -1, 0, 0, 0], ![0, 1, -1, 0, 0], ![0, 0, 1, -1, 0], ![0, 0, 0, 1, -1]]
  set ω : Fin 5 → ℝ := ![2 / 5, 1 / 2, 1 / 2, 1 / 2, 1 / 2]
  set δ : ℝ := 2 / 5; set ξ : ℝ := 1 / 2; set s : ℝ := 4 / 5
  set xTilde : EuclideanSpace ℝ (Fin 5) := EuclideanSpace.single 0 1
  set b : EuclideanSpace ℝ (Fin 4) := A.toEuclideanLin xTilde
  set v₀ : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![1, 1, 1, 1, 1]
  have hω_eq : ω = fun i : Fin 5 ↦ if i.1 = 0 then (2 / 5 : ℝ) else 1 / 2 := by
    ext i; fin_cases i <;> rfl
  have hω : IsSortedWeight ω :=
    hω_eq ▸ isSortedWeight_twoStep (by decide) (by norm_num) (by norm_num) (by norm_num)
  have hb_ne : b ≠ 0 := fun h0 ↦ by
    have h0' := congr_arg (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 0) h0
    change (A.mulVec xTilde.ofLp) 0 = 0 at h0'
    simp [A, xTilde, Matrix.mulVec, dotProduct] at h0'
  have hker_span : LinearMap.ker A.toEuclideanLin = Submodule.span ℝ {v₀} := by
    refine ker_eq_span_singleton_of_mem_of_forall ?_ ?_
    · rw [LinearMap.mem_ker]; ext i; fin_cases i <;>
        (change (A.mulVec v₀.ofLp) _ = 0
         simp [A, v₀, Matrix.mulVec, dotProduct, Fin.sum_univ_five])
    · intro v hv; rw [LinearMap.mem_ker] at hv
      have hc : ∀ i : Fin 4, (A.mulVec v.ofLp) i = 0 := fun i ↦ congr_arg (fun z ↦ z i) hv
      have h01 := hc 0; have h12 := hc 1; have h23 := hc 2; have h34 := hc 3
      simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_five] at h01 h12 h23 h34
      refine ⟨v 0, ?_⟩; ext i; fin_cases i <;> simp [v₀] <;> linarith
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
    simpa [v₀] using congr_arg (fun y : EuclideanSpace ℝ (Fin 5) ↦ y 0) h0
  have hv₀_l1 : v₀.l1Norm = 5 := by
    rw [EuclideanSpace.l1Norm_def, Fin.sum_univ_five]; norm_num [v₀]
  have hv₀_norm : ‖v₀‖ = Real.sqrt 5 := by
    rw [← Real.sqrt_sq (norm_nonneg v₀), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_five]
    norm_num [v₀]
  have hssp : HasSphericalSectionProp 4 s (LinearMap.ker A.toEuclideanLin) := by
    refine hasSphericalSectionProp_of_ker_eq_span_singleton (by decide) (by decide) rfl
      (by norm_num [s]) hv₀_ne hker_span ?_
    rw [hv₀_l1, hv₀_norm, show ((4 : ℕ) : ℝ) / s = 5 by norm_num [s],
      le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)), Real.mul_self_sqrt (by norm_num)]
  have hl0 : (xTilde.l0Norm : ℝ) < ((δ / (1 - δ)) / (ξ / (1 - ξ))) ^ 2 * ((4 : ℝ) / s) := by
    rw [show xTilde = EuclideanSpace.single (0 : Fin 5) (1 : ℝ) from rfl,
      EuclideanSpace.l0Norm_single_of_ne_zero (0 : Fin 5) one_ne_zero]
    norm_num [δ, ξ, s]
  have hωδ : ∀ i : Fin 5, δ ≤ ω i := fun i ↦ by fin_cases i <;> norm_num [ω, δ]
  have hωξ : ∀ i : Fin 5, ω i ≤ ξ := fun i ↦ by fin_cases i <;> norm_num [ω, ξ]
  obtain ⟨hs_lt_p, hnf_ne⟩ := noiseFreeMinSet_nonempty_of_ssp_of_le_xi hω (by norm_num [δ]) hωδ
    hωξ (by norm_num [ξ]) hssp rfl hl0
  obtain ⟨_, _, hker_ne⟩ := kernelInf_lt_top_and_kernelMinSet_nonempty_of_lt hω (by norm_num [δ])
    hωδ (by decide : (4 : ℕ) < 5)
  obtain ⟨Λ, hΛ_pos, hΛ_zero⟩ := zero_not_mem_noisyMinSet_eventually hω ⟨xTilde, rfl⟩ hb_ne
  exact ⟨A, ω, δ, ξ, s, xTilde, b, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hb_ne, by decide,
    ⟨xTilde, rfl⟩, hω, by norm_num [δ], hωδ, hωξ, by norm_num [ξ], hssp, hl0, hs_lt_p, hnf_ne,
    hker_ne, Λ, hΛ_pos, fun lam hlam_pos hlam_lt ↦
      ⟨noisyMinSet_nonempty_of_ssp_of_le_xi hω (by norm_num [δ]) hωδ hωξ (by norm_num [ξ])
        hssp rfl hl0 hlam_pos, hΛ_zero lam hlam_pos hlam_lt⟩⟩

end NonVacuity

end Papers.arxiv_2308_04125

end
