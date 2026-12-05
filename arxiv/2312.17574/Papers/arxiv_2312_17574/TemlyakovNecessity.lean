module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr A. Borodin, Eva Kopecká, "Convergence
   of remote projections onto convex sets", arXiv:2312.17574, https://arxiv.org/abs/2312.17574.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17574.Defs

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Papers.arxiv_2312_17574.TemlyakovStage

/-!
# Temlyakov's Necessity Theorem for Condition `(T)`

This module proves Temlyakov's necessity theorem [T02] (*Adv. Comput. Math.* 17 (2002), 269–280)
under standard Lean axioms: for every sequence `t : ℕ → ℝ` in `[0, 1]` failing condition `(T)` and
every infinite-dimensional real Hilbert space `H`, there exists a Hilbert dictionary `D ⊆ S(H)`
(with attained maximum inner product for every `y ∈ H`) and a Weak Greedy Algorithm realization
with weakness parameters `t` whose residuals stay bounded away from `0`. Translating via the family
of hyperplanes `{gᗮ : g ∈ D}` yields the necessity direction `(ii) → (i)` of Theorem 1 in
Borodin and Kopecká (`arXiv:2312.17574`).

## Main declarations

* `Papers.«arxiv-2312.17574».exists_weakGreedy_not_tendsto_zero_of_not_conditionT`
* `Papers.«arxiv-2312.17574».exists_hyperplane_remoteProjection_not_convergent_of_not_conditionT`
-/

public section
noncomputable section

namespace Papers.arxiv_2312_17574

open Filter Set
open scoped InnerProductSpace Topology

/-! ### 1. Subcase 1: `∑ t_n^2 < ∞` -/

private lemma exists_counterexample_lp_of_summable_sq {t : ℕ → ℝ}
    (ht : ∀ n, t n ∈ Set.Icc (0 : ℝ) 1) (hsq : Summable (fun n ↦ t n ^ 2)) :
    ∃ (D : Set L2Nat) (x₀ : L2Nat) (x g : ℕ → L2Nat),
      Set.range eNat ⊆ D ∧ InnerProductSpace.IsHilbertDictionary ℝ D ∧
      (∀ y : L2Nat, ∃ d ∈ D, ‖⟪d, y⟫_ℝ‖ = sSup ((fun u ↦ ‖⟪u, y⟫_ℝ‖) '' D)) ∧
      InnerProductSpace.IsWeakGreedyRealization ℝ D t x₀ x g ∧ (∃ r > 0, ∀ n, r ≤ ‖x n‖) := by
  let rFn : ℕ → ℕ → ℝ := fun n m ↦ match m with | 0 => 1 | k + 1 => if n ≤ k then t k else 0
  have hr_mem : ∀ n, Memℓp (rFn n) 2 := fun n ↦ memℓp_gen <| (summable_nat_add_iff 1).mp <|
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ by
      rw [show (2 : ENNReal).toReal = (2 : ℝ) by norm_num, Real.rpow_two]
      dsimp [rFn]; split_ifs <;> simp [sq_abs, sq_nonneg]) hsq
  let x : ℕ → L2Nat := fun n ↦ ⟨rFn n, hr_mem n⟩; let g : ℕ → L2Nat := fun n ↦ eNat (n + 1)
  refine ⟨Set.range eNat, x 0, x, g, subset_rfl, isHilbertDictionary_range_eNat,
    fun y ↦ by obtain ⟨k, hk⟩ := exists_max_inner_of_range_eNat y; exact ⟨eNat k, ⟨k, rfl⟩, hk⟩,
    (InnerProductSpace.isWeakGreedyRealization_iff (𝕜 := ℝ)).mpr ⟨rfl, fun n ↦ ⟨?_, ?_⟩⟩,
    ⟨1, one_pos, fun n ↦ ?_⟩⟩
  · rw [InnerProductSpace.isWeakGreedyStep_iff]; refine ⟨⟨n + 1, rfl⟩, ?_⟩
    have hsup_le : sSup ((fun u ↦ ‖⟪u, x n⟫_ℝ‖) '' Set.range eNat) ≤ 1 := by
      refine csSup_le ⟨_, eNat 0, ⟨0, rfl⟩, rfl⟩ ?_
      rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩; dsimp only; rw [inner_eNat]
      cases m with
      | zero => simp [x, rFn]
      | succ k =>
        change ‖if n ≤ k then t k else 0‖ ≤ 1
        split_ifs
        · rw [Real.norm_of_nonneg (ht k).1]; exact (ht k).2
        · simp
    have hgn : ‖⟪g n, x n⟫_ℝ‖ = t n := by
      dsimp [g]; rw [inner_eNat]; change ‖if n ≤ n then t n else 0‖ = t n
      simp [Real.norm_of_nonneg (ht n).1]
    rw [hgn]; nlinarith [(ht n).1]
  · refine ext_eNat fun m ↦ ?_
    rw [InnerProductSpace.weakGreedyResidual_apply, inner_sub_right, inner_smul_right,
      inner_eNat, inner_eNat, inner_eNat_eNat, show ⟪g n, x n⟫_ℝ = t n by
        dsimp [g]; rw [inner_eNat]; change (if n ≤ n then t n else 0) = t n; simp]
    cases m with
    | zero => change (1 : ℝ) = 1 - t n * (if 0 = n + 1 then 1 else 0); simp
    | succ k =>
      change (if n + 1 ≤ k then t k else 0) =
        (if n ≤ k then t k else 0) - t n * (if k + 1 = n + 1 then 1 else 0)
      by_cases hkn : k = n
      · subst hkn; simp
      · simp only [show k + 1 ≠ n + 1 by omega, ↓reduceIte, mul_zero, sub_zero]
        split_ifs <;> first | omega | rfl
  · have hcs := norm_inner_le_norm (𝕜 := ℝ) (eNat 0) (x n)
    rw [norm_eNat, one_mul, inner_eNat] at hcs; simpa [x, rFn] using hcs

/-! ### 2. Subcase 2: Witness Extraction and Jump Tail Vector (`¬ ∑ t_n^2 < ∞`) -/

private lemma extract_witness_of_not_conditionT {t : ℕ → ℝ}
    (ht : ∀ n, t n ∈ Set.Icc (0 : ℝ) 1) (hnotT : ¬ SatisfiesConditionT t)
    (hdiv : ¬ Summable (fun n ↦ t n ^ 2)) :
    ∃ (b : ℕ → ℝ) (N M₀ : ℕ),
      (∀ n, 0 ≤ b n) ∧ Summable (fun n ↦ b n ^ 2) ∧ ¬ Summable b ∧
      1 ≤ N ∧ 16 ≤ M₀ ∧ (∑ ν ∈ Finset.range N, b ν) + 1 ≤ Real.sqrt M₀ ∧
      (∀ m ≥ N, 100000 * t m ≤ b m * ∑ ν ∈ Finset.range (m + 1), b ν) ∧
      (∑' k : ℕ, b (N + k) ^ 2) ≤ 1 / 100000 := by
  rw [satisfiesConditionT_iff] at hnotT; push Not at hnotT
  obtain ⟨a, ha0, ha2, c, hcpos, N₁, hN₁⟩ := hnotT
  have hmul_a : ∀ m ≥ N₁, c * t m ≤ a m * ∑ ν ∈ Finset.range (m + 1), a ν := fun m hm ↦ by
    by_cases htm : 0 < t m
    · have hge := hN₁ m hm htm; rw [div_mul_eq_mul_div, le_div_iff₀ htm] at hge; linarith
    · rw [le_antisymm (not_lt.mp htm) (ht m).1, mul_zero]
      exact mul_nonneg (ha0 m) (Finset.sum_nonneg fun _ _ ↦ ha0 _)
  have ha_div : ¬ Summable a := by
    intro hsum_a; set A : ℝ := ∑' ν, a ν; have hA_nn : 0 ≤ A := tsum_nonneg ha0
    refine hdiv ((summable_nat_add_iff N₁).mp <| Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun k ↦ ?_) (((summable_nat_add_iff N₁).mpr ha2).mul_left ((A / c) ^ 2)))
    have h1 : t (k + N₁) ≤ (A / c) * a (k + N₁) := by
      have hle := (hmul_a (k + N₁) (Nat.le_add_left N₁ k)).trans
        (mul_le_mul_of_nonneg_left (hsum_a.sum_le_tsum _ fun _ _ ↦ ha0 _) (ha0 _))
      rw [div_mul_eq_mul_div, le_div_iff₀ hcpos]; linarith
    have hnn : 0 ≤ (A / c) * a (k + N₁) := mul_nonneg (div_nonneg hA_nn hcpos.le) (ha0 (k + N₁))
    simpa [mul_pow] using sq_le_sq' (by linarith [(ht (k + N₁)).1]) h1
  set L : ℝ := Real.sqrt (100000 / c); have hLpos : 0 < L := Real.sqrt_pos.mpr (by positivity)
  have hLsq : L ^ 2 = 100000 / c := Real.sq_sqrt (by positivity)
  let b : ℕ → ℝ := fun n ↦ L * a n; have hb0 : ∀ n, 0 ≤ b n := fun n ↦ mul_nonneg hLpos.le (ha0 n)
  have hb2 : Summable (fun n ↦ b n ^ 2) := (ha2.mul_left (L ^ 2)).congr fun n ↦ by dsimp [b]; ring
  have hb_div : ¬ Summable b := fun hsb ↦
    ha_div ((hsb.mul_left L⁻¹).congr fun n ↦ by dsimp [b]; field_simp [hLpos.ne'])
  have hmul_b : ∀ m ≥ N₁, 100000 * t m ≤ b m * ∑ ν ∈ Finset.range (m + 1), b ν := fun m hm ↦ by
    rw [show ∑ ν ∈ Finset.range (m + 1), b ν = L * ∑ ν ∈ Finset.range (m + 1), a ν by
        simp [b, Finset.mul_sum],
      show b m * (L * ∑ ν ∈ Finset.range (m + 1), a ν) =
        L ^ 2 * (a m * ∑ ν ∈ Finset.range (m + 1), a ν) by dsimp [b]; ring, hLsq]
    have h1 := mul_le_mul_of_nonneg_left (hmul_a m hm) (show (0 : ℝ) ≤ 100000 / c by positivity)
    have h2 : 100000 / c * (c * t m) = 100000 * t m := by field_simp [hcpos.ne']
    linarith
  obtain ⟨N₂, hN₂⟩ :=
    (Metric.tendsto_atTop.mp hb2.hasSum.tendsto_sum_nat) (1 / 100000) (by positivity)
  let N : ℕ := max (max N₁ N₂) 1
  have htail : ∑' k : ℕ, b (N + k) ^ 2 ≤ 1 / 100000 := by
    have hadd := hb2.sum_add_tsum_nat_add N
    have hcomm : (∑' k : ℕ, b (k + N) ^ 2) = ∑' k : ℕ, b (N + k) ^ 2 := by
      congr 1; ext k; rw [Nat.add_comm]
    have hd := hN₂ N ((le_max_right N₁ N₂).trans (le_max_left _ 1))
    rw [Real.dist_eq] at hd; linarith [(abs_sub_lt_iff.mp hd).2]
  set S₀ : ℝ := (∑ ν ∈ Finset.range N, b ν) + 1
  have hS₀_nn : 0 ≤ S₀ := by
    dsimp [S₀]; linarith [Finset.sum_nonneg (s := Finset.range N) (fun ν _ ↦ hb0 ν)]
  let M₀ : ℕ := max 16 (Nat.ceil (S₀ ^ 2))
  have hM₀_sq : S₀ ≤ Real.sqrt M₀ := (Real.sqrt_sq hS₀_nn).symm.trans_le
    (Real.sqrt_le_sqrt ((Nat.le_ceil (S₀ ^ 2)).trans (by exact_mod_cast le_max_right 16 _)))
  exact ⟨b, N, M₀, hb0, hb2, hb_div, le_max_right _ 1, le_max_left _ _, hM₀_sq,
    fun m hm ↦ hmul_b m (((le_max_left N₁ N₂).trans (le_max_left _ 1)).trans hm), htail⟩

private def unusedIdx : ℕ := 0
private def peelIdx (k : ℕ) : ℕ := 3 * k + 1
private def jumpIdx (k : ℕ) : ℕ := 3 * k + 2

private def jumpCoeff (b : ℕ → ℝ) (M₀ N k : ℕ) : ℝ :=
  @ite _ (isJumpStep b M₀ (N + k) (stageSeq b M₀ N k)) (Classical.propDecidable _)
    (4 * tau M₀ (stageSeq b M₀ N k).q) 0

private lemma summable_jumpCoeff_sq {b : ℕ → ℝ} {M₀ N : ℕ} (hM₀ : 16 ≤ M₀)
    (htail : ∑' j : ℕ, b (N + j) ^ 2 ≤ 1 / 100000) (hb2 : Summable (fun n ↦ b n ^ 2)) :
    Summable (fun k ↦ jumpCoeff b M₀ N k ^ 2) ∧ (∑' k : ℕ, jumpCoeff b M₀ N k ^ 2) ≤ 1 / 50 := by
  have hle : ∀ k, jumpCoeff b M₀ N k ^ 2 ≤ 1024 * b (N + k) ^ 2 := fun k ↦ by
    dsimp [jumpCoeff]; split_ifs with hj
    · rw [isJumpStep_iff] at hj; have := tau_pos hM₀ (stageSeq b M₀ N k).q; nlinarith
    · rw [zero_pow (by norm_num)]; positivity
  have hb2_s : Summable (fun k : ℕ ↦ b (N + k) ^ 2) :=
    ((summable_nat_add_iff N).mpr hb2).congr fun k ↦ by rw [Nat.add_comm]
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle (hb2_s.mul_left 1024)
  have h1 := hsum.tsum_le_tsum hle (hb2_s.mul_left 1024); rw [tsum_mul_left] at h1
  exact ⟨hsum, by linarith⟩

private def extraFn (b : ℕ → ℝ) (M₀ N k : ℕ) : ℕ → ℝ := fun m ↦
  if m % 3 = 2 ∧ k ≤ (m - 2) / 3 then jumpCoeff b M₀ N ((m - 2) / 3) else 0

private lemma extraFn_memℓp {b : ℕ → ℝ} {M₀ N : ℕ} (hM₀ : 16 ≤ M₀)
    (htail : ∑' j : ℕ, b (N + j) ^ 2 ≤ 1 / 100000) (hb2 : Summable (fun n ↦ b n ^ 2)) (k : ℕ) :
    Memℓp (extraFn b M₀ N k) 2 := by
  have hsum := (summable_jumpCoeff_sq hM₀ htail hb2).1
  refine memℓp_gen ?_; rw [show (2 : ENNReal).toReal = (2 : ℝ) by norm_num]
  have hcomp : Summable ((fun m : ℕ ↦ ‖extraFn b M₀ N k m‖ ^ (2 : ℝ)) ∘ jumpIdx) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun j ↦ ?_) hsum
    change ‖extraFn b M₀ N k (jumpIdx j)‖ ^ (2 : ℝ) ≤ _
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]; dsimp [extraFn, jumpIdx]; split_ifs
    · rw [show (3 * j + 2 - 2) / 3 = j by omega]
    · simp [sq_nonneg _]
  have hinj : Function.Injective jumpIdx := fun i j h ↦ by dsimp [jumpIdx] at h; omega
  refine (hinj.summable_iff fun m hm ↦ ?_).mp hcomp
  by_cases hmod : m % 3 = 2
  · exact (hm ⟨(m - 2) / 3, by dsimp [jumpIdx]; omega⟩).elim
  · dsimp [extraFn]; simp [hmod]

private def extraVec {b : ℕ → ℝ} {M₀ N : ℕ} (hM₀ : 16 ≤ M₀)
    (htail : ∑' j : ℕ, b (N + j) ^ 2 ≤ 1 / 100000) (hb2 : Summable (fun n ↦ b n ^ 2)) (k : ℕ) :
    L2Nat := ⟨extraFn b M₀ N k, extraFn_memℓp hM₀ htail hb2 k⟩

private lemma inner_eNat_extraVec {b : ℕ → ℝ} {M₀ N : ℕ} (hM₀ : 16 ≤ M₀)
    (htail : ∑' j : ℕ, b (N + j) ^ 2 ≤ 1 / 100000) (hb2 : Summable (fun n ↦ b n ^ 2)) (k m : ℕ) :
    ⟪eNat m, extraVec hM₀ htail hb2 k⟫_ℝ = extraFn b M₀ N k m := inner_eNat m _

private lemma norm_extraVec_le {b : ℕ → ℝ} {M₀ N : ℕ} (hM₀ : 16 ≤ M₀)
    (htail : ∑' j : ℕ, b (N + j) ^ 2 ≤ 1 / 100000) (hb2 : Summable (fun n ↦ b n ^ 2)) (k : ℕ) :
    ‖extraVec hM₀ htail hb2 k‖ ^ 2 ≤ 1 / 50 := by
  have hsq_eq : ‖extraVec hM₀ htail hb2 k‖ ^ 2 = ∑' m : ℕ, extraFn b M₀ N k m ^ 2 := by
    have hnorm := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
      (extraVec hM₀ htail hb2 k)
    rw [show (2 : ENNReal).toReal = (2 : ℝ) by norm_num] at hnorm
    simpa [extraVec, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hnorm
  rw [hsq_eq]
  have hinj : Function.Injective jumpIdx := fun i j h ↦ by dsimp [jumpIdx] at h; omega
  have hsupp : Function.support (fun m : ℕ ↦ extraFn b M₀ N k m ^ 2) ⊆ Set.range jumpIdx :=
    fun m hm ↦ by
      rw [Function.mem_support] at hm
      by_cases hmod : m % 3 = 2
      · exact ⟨(m - 2) / 3, by dsimp [jumpIdx]; omega⟩
      · exfalso; apply hm; dsimp [extraFn]; simp [hmod]
  rw [← hinj.tsum_eq hsupp]
  have hsum := (summable_jumpCoeff_sq hM₀ htail hb2).1
  have hle : ∀ j, extraFn b M₀ N k (jumpIdx j) ^ 2 ≤ jumpCoeff b M₀ N j ^ 2 := fun j ↦ by
    dsimp [extraFn, jumpIdx]; split_ifs
    · rw [show (3 * j + 2 - 2) / 3 = j by omega]
    · simp [sq_nonneg _]
  exact ((Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle hsum).tsum_le_tsum hle hsum).trans
    (summable_jumpCoeff_sq hM₀ htail hb2).2

private lemma extraVec_succ_of_not_jump {b : ℕ → ℝ} {M₀ N k : ℕ} (hM₀ : 16 ≤ M₀)
    (htail : ∑' j : ℕ, b (N + j) ^ 2 ≤ 1 / 100000) (hb2 : Summable (fun n ↦ b n ^ 2))
    (hnot : ¬ isJumpStep b M₀ (N + k) (stageSeq b M₀ N k)) :
    extraVec hM₀ htail hb2 (k + 1) = extraVec hM₀ htail hb2 k := by
  classical
  refine ext_eNat fun m ↦ ?_; rw [inner_eNat_extraVec, inner_eNat_extraVec]; dsimp [extraFn]
  by_cases hmod : m % 3 = 2
  · by_cases hkm : (m - 2) / 3 = k
    · simp only [hmod, true_and, hkm, show ¬ k + 1 ≤ k by omega, ↓reduceIte, le_rfl]
      dsimp [jumpCoeff]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h hnot).symm
    · split_ifs <;> first | omega | rfl
  · simp [hmod]

private lemma exists_counterexample_lp_of_not_summable_sq {t : ℕ → ℝ}
    (ht : ∀ n, t n ∈ Set.Icc (0 : ℝ) 1) (hnotT : ¬ SatisfiesConditionT t)
    (hdiv : ¬ Summable (fun n ↦ t n ^ 2)) :
    ∃ (D : Set L2Nat) (x₀ : L2Nat) (x g : ℕ → L2Nat),
      Set.range eNat ⊆ D ∧ InnerProductSpace.IsHilbertDictionary ℝ D ∧
      (∀ y : L2Nat, ∃ d ∈ D, ‖⟪d, y⟫_ℝ‖ = sSup ((fun u ↦ ‖⟪u, y⟫_ℝ‖) '' D)) ∧
      InnerProductSpace.IsWeakGreedyRealization ℝ D t x₀ x g ∧ (∃ r > 0, ∀ n, r ≤ ‖x n‖) := by
  classical
  obtain ⟨b, N, M₀, hb0, hb2, hb_div, hNpos, hM₀, hS₀, hmul_b, htail⟩ :=
    extract_witness_of_not_conditionT ht hnotT hdiv
  let rN : L2Nat := stageVec b M₀ N 0 + extraVec hM₀ htail hb2 0
  let x : ℕ → L2Nat := fun n ↦
    if n < N then (∑ j ∈ Finset.Ico n N, (10 : ℝ) • eNat (peelIdx j)) + rN
    else stageVec b M₀ N (n - N) + extraVec hM₀ htail hb2 (n - N)
  let g : ℕ → L2Nat := fun n ↦
    if n < N then eNat (peelIdx n)
    else if isRotStep b M₀ n (stageSeq b M₀ N (n - N)) then rotAtom b M₀ N (n - N)
    else if isJumpStep b M₀ n (stageSeq b M₀ N (n - N)) then eNat (jumpIdx (n - N))
    else eNat unusedIdx
  let rotSet : Set L2Nat :=
    {u | ∃ k : ℕ, isRotStep b M₀ (N + k) (stageSeq b M₀ N k) ∧ u = rotAtom b M₀ N k}
  let D : Set L2Nat := Set.range eNat ∪ rotSet
  have hD : InnerProductSpace.IsHilbertDictionary ℝ D := by
    rw [InnerProductSpace.isHilbertDictionary_iff_forall_inner_eq_zero]
    refine ⟨by rintro u (⟨m, rfl⟩ | ⟨k, hrot, rfl⟩)
               · exact norm_eNat m
               · exact norm_rotAtom hM₀ htail hb2 hrot,
      fun f hf ↦ ext_eNat fun m ↦ by rw [hf (eNat m) (Or.inl ⟨m, rfl⟩), inner_zero_right]⟩
  have horth_se : ∀ k, ⟪stageVec b M₀ N k, extraVec hM₀ htail hb2 k⟫_ℝ = 0 := fun k ↦
    inner_stageVec_eq_zero_of_inner_tree_eq_zero b M₀ N k fun j ↦ by
      rw [inner_eNat_extraVec]; dsimp [extraFn]; rw [treeIdx_apply]
      exact ite_eq_right_iff.mpr fun h ↦ by omega
  have hrN_norm_lt : ‖rN‖ < 2 := by
    have hsq1 : ‖stageVec b M₀ N 0‖ ^ 2 ≤ 1 := by
      rw [stageVec_norm_sq]; exact (stageSeq_valid_and_energy hM₀ htail hb2 0).1.energy_le
    have hsq : ‖rN‖ ^ 2 < 4 := by
      dsimp [rN]; rw [norm_add_sq_real, horth_se 0]; linarith [norm_extraVec_le hM₀ htail hb2 0]
    nlinarith [norm_nonneg rN]
  have hinner_peel : ∀ m, ⟪eNat (peelIdx m), rN⟫_ℝ = 0 := fun m ↦ by
    dsimp [rN]
    rw [inner_add_right,
      inner_nonTree_stageVec b M₀ N 0 (peelIdx m)
        (fun z ↦ by dsimp [peelIdx]; rw [treeIdx_apply]; omega),
      inner_eNat_extraVec]; simp [extraFn, peelIdx]
  have hatt : ∀ y : L2Nat, ∃ d ∈ D, ‖⟪d, y⟫_ℝ‖ = sSup ((fun u ↦ ‖⟪u, y⟫_ℝ‖) '' D) := by
    intro y; set S := sSup ((fun u ↦ ‖⟪u, y⟫_ℝ‖) '' D)
    have hbdd := hD.bddAbove_norm_inner y
    have hne : ((fun u ↦ ‖⟪u, y⟫_ℝ‖) '' D).Nonempty := ⟨_, eNat 0, Or.inl ⟨0, rfl⟩, rfl⟩
    obtain ⟨m₀, hm₀⟩ := exists_max_inner_of_range_eNat y; set Me := ‖⟪eNat m₀, y⟫_ℝ‖
    have hMe_bd : ∀ m, ‖⟪eNat m, y⟫_ℝ‖ ≤ Me := fun m ↦ by
      rw [hm₀]; exact le_csSup (isHilbertDictionary_range_eNat.bddAbove_norm_inner y)
        ⟨eNat m, ⟨m, rfl⟩, rfl⟩
    by_cases hMe_eq : Me = S
    · exact ⟨eNat m₀, Or.inl ⟨m₀, rfl⟩, hMe_eq⟩
    · have hMe_lt : Me < S :=
        lt_of_le_of_ne (le_csSup hbdd ⟨eNat m₀, Or.inl ⟨m₀, rfl⟩, rfl⟩) hMe_eq
      set ε := (S - Me) / 2; have hεpos : 0 < ε := by dsimp [ε]; linarith
      have hquad_zero :
          Tendsto (fun k ↦ ‖⟪quadVec (stageSeq b M₀ N k).base, y⟫_ℝ‖) atTop (𝓝 0) := by
        have h1 : Tendsto (fun m : ℕ ↦ ‖⟪quadVec m, y⟫_ℝ‖) atTop (𝓝 0) := by
          have he := tendsto_inner_eNat_zero y; rw [Metric.tendsto_atTop] at he ⊢
          intro η hη; obtain ⟨K, hK⟩ := he (η / 2) (by linarith)
          refine ⟨K, fun m hm ↦ ?_⟩
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
          have hbd : ∀ r < 4, ‖⟪eNat (treeIdx (m + r)), y⟫_ℝ‖ < η / 2 := fun r _ ↦ by
            have hk := hK (treeIdx (m + r)) (by rw [treeIdx_apply]; omega)
            rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hk
          have h0 : ‖⟪eNat (treeIdx m), y⟫_ℝ‖ < η / 2 := by simpa using hbd 0 (by omega)
          linarith [norm_inner_quadVec_le m y, h0, hbd 1 (by omega), hbd 2 (by omega),
            hbd 3 (by omega)]
        exact h1.comp (tendsto_stageSeq_base_atTop hM₀ hb0 hb_div htail hb2)
      obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hquad_zero) ε hεpos
      have hrot_tail : ∀ k ≥ K, isRotStep b M₀ (N + k) (stageSeq b M₀ N k) →
          ‖⟪rotAtom b M₀ N k, y⟫_ℝ‖ < Me + ε := fun k hk hrot ↦ by
        have hqlt := hK k hk; rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hqlt
        linarith [norm_inner_rotAtom_le hM₀ htail hb2 hrot y,
          hMe_bd (treeIdx (stageSeq b M₀ N k).v)]
      let Sfin : Finset ℕ :=
        (Finset.range K).filter (fun k ↦ isRotStep b M₀ (N + k) (stageSeq b M₀ N k))
      have hSfin_ne : Sfin.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hle : S ≤ Me + ε := csSup_le hne (by
          rintro _ ⟨_, (⟨m, rfl⟩ | ⟨k, hrot, rfl⟩), rfl⟩
          · linarith [hMe_bd m]
          · by_cases hk : k < K
            · exfalso
              have hmemS : k ∈ Sfin := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hrot⟩
              rw [hemp] at hmemS; exact Finset.notMem_empty k hmemS
            · exact (hrot_tail k (not_lt.mp hk) hrot).le)
        dsimp [ε] at hle; linarith
      obtain ⟨k₁, hk₁_mem, hk₁_max⟩ :=
        Finset.exists_max_image Sfin (fun k ↦ ‖⟪rotAtom b M₀ N k, y⟫_ℝ‖) hSfin_ne
      have hk₁_rot := (Finset.mem_filter.mp hk₁_mem).2
      have hge_mid : Me + ε ≤ ‖⟪rotAtom b M₀ N k₁, y⟫_ℝ‖ := by
        by_contra hlt
        have hle : S ≤ Me + ε := csSup_le hne (by
          rintro _ ⟨_, (⟨m, rfl⟩ | ⟨k, hrot, rfl⟩), rfl⟩
          · linarith [hMe_bd m]
          · by_cases hk : k < K
            · exact (hk₁_max k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hrot⟩)).trans
                (not_le.mp hlt).le
            · exact (hrot_tail k (not_lt.mp hk) hrot).le)
        dsimp [ε] at hle; linarith
      refine ⟨rotAtom b M₀ N k₁, Or.inr ⟨k₁, hk₁_rot, rfl⟩,
        le_antisymm (le_csSup hbdd ⟨rotAtom b M₀ N k₁, Or.inr ⟨k₁, hk₁_rot, rfl⟩, rfl⟩)
          (csSup_le hne ?_)⟩
      rintro _ ⟨_, (⟨m, rfl⟩ | ⟨k, hrot, rfl⟩), rfl⟩
      · linarith [hMe_bd m]
      · by_cases hk : k < K
        · exact hk₁_max k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hrot⟩)
        · exact (hrot_tail k (not_lt.mp hk) hrot).le.trans hge_mid
  have hreal : InnerProductSpace.IsWeakGreedyRealization ℝ D t (x 0) x g := by
    refine (InnerProductSpace.isWeakGreedyRealization_iff (𝕜 := ℝ)).mpr ⟨rfl, fun n ↦ ?_⟩
    by_cases hn : n < N
    · have hxn : x n = (∑ j ∈ Finset.Ico n N, (10 : ℝ) • eNat (peelIdx j)) + rN := by
        dsimp [x]; simp [hn]
      have hgn : g n = eNat (peelIdx n) := by dsimp [g]; simp [hn]
      have hinner_gn : ⟪g n, x n⟫_ℝ = 10 := by
        rw [hgn, hxn, inner_add_right, hinner_peel n, add_zero, inner_sum, Finset.sum_eq_single n]
        · rw [inner_smul_right, inner_eNat_eNat]; simp
        · intro j _ hne; rw [inner_smul_right, inner_eNat_eNat]
          simp [show peelIdx n ≠ peelIdx j by dsimp [peelIdx]; omega]
        · intro hnot; exact (hnot (Finset.mem_Ico.mpr ⟨le_rfl, hn⟩)).elim
      have hsup_le : sSup ((fun u ↦ ‖⟪u, x n⟫_ℝ‖) '' D) ≤ 10 := by
        refine csSup_le ⟨_, eNat 0, Or.inl ⟨0, rfl⟩, rfl⟩ ?_
        rintro _ ⟨_, (⟨m, rfl⟩ | ⟨k, hrot, rfl⟩), rfl⟩
        · change ‖⟪eNat m, x n⟫_ℝ‖ ≤ 10; rw [hxn, inner_add_right, inner_sum]
          by_cases hm : ∃ j ∈ Finset.Ico n N, m = peelIdx j
          · obtain ⟨j, hj, rfl⟩ := hm
            rw [hinner_peel j, add_zero, Finset.sum_eq_single j]
            · rw [inner_smul_right, inner_eNat_eNat]; simp
            · intro i _ hne; rw [inner_smul_right, inner_eNat_eNat]
              simp [show peelIdx j ≠ peelIdx i by dsimp [peelIdx]; omega]
            · intro hnot; exact (hnot hj).elim
          · push Not at hm
            rw [Finset.sum_eq_zero fun j hj ↦ by
                rw [inner_smul_right, inner_eNat_eNat]; simp [hm j hj], zero_add]
            have hcs := norm_inner_le_norm (𝕜 := ℝ) (eNat m) rN
            rw [norm_eNat, one_mul] at hcs; linarith
        · change ‖⟪rotAtom b M₀ N k, x n⟫_ℝ‖ ≤ 10
          have hpeel_orth : ∀ j, ⟪rotAtom b M₀ N k, eNat (peelIdx j)⟫_ℝ = 0 := fun j ↦
            inner_rotAtom_eq_zero_of_inner_tree_eq_zero b M₀ N k fun z ↦ by
              rw [inner_eNat_eNat]
              exact ite_eq_right_iff.mpr fun h ↦ by
                dsimp [peelIdx] at h; rw [treeIdx_apply] at h; omega
          rw [hxn, inner_add_right, inner_sum,
            Finset.sum_eq_zero fun j _ ↦ by rw [inner_smul_right, hpeel_orth j, mul_zero], zero_add]
          have hcs := norm_inner_le_norm (𝕜 := ℝ) (rotAtom b M₀ N k) rN
          rw [norm_rotAtom hM₀ htail hb2 hrot, one_mul] at hcs; linarith
      refine ⟨(InnerProductSpace.isWeakGreedyStep_iff (𝕜 := ℝ)).mpr
        ⟨by rw [hgn]; exact Or.inl ⟨peelIdx n, rfl⟩,
          by rw [hinner_gn, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)]
             nlinarith [(ht n).1, (ht n).2]⟩, ?_⟩
      rw [InnerProductSpace.weakGreedyResidual_apply, hinner_gn, hgn, hxn]
      by_cases hn1 : n + 1 < N
      · rw [show x (n + 1) = (∑ j ∈ Finset.Ico (n + 1) N, (10 : ℝ) • eNat (peelIdx j)) + rN by
            dsimp [x]; simp [hn1], Finset.sum_eq_sum_Ico_succ_bot hn]; abel
      · rw [show x (n + 1) = rN by dsimp [x]; simp [hn1, show n + 1 - N = 0 by omega]; rfl,
          show Finset.Ico n N = {n} by
            ext j; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega,
          Finset.sum_singleton]; abel
    · set k := n - N; have hnk : N + k = n := by omega
      have hnk1 : n + 1 - N = k + 1 := by omega
      have hst := (stageSeq_valid_and_energy hM₀ htail hb2 k).1
      set st := stageSeq b M₀ N k; have hτpos : 0 < tau M₀ st.q := tau_pos hM₀ st.q
      have hxn : x n = stageVec b M₀ N k + extraVec hM₀ htail hb2 k := by
        dsimp [x]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hn
      have hxn1 : x (n + 1) = stageVec b M₀ N (k + 1) + extraVec hM₀ htail hb2 (k + 1) := by
        dsimp [x]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), hnk1]
      have htree_bd : ∀ m, ‖⟪eNat (treeIdx m), x n⟫_ℝ‖ ≤ tau M₀ st.q := fun m ↦ by
        rw [hxn, inner_add_right, inner_tree_stageVec hM₀ htail hb2, inner_eNat_extraVec]
        have hex0 : extraFn b M₀ N k (treeIdx m) = 0 := by
          dsimp [extraFn]; rw [treeIdx_apply]; exact ite_eq_right_iff.mpr fun h ↦ by omega
        rw [hex0, add_zero, Real.norm_of_nonneg (hst.coeff_nonneg m)]; exact hst.coeff_le m
      have hsup_le : sSup ((fun u ↦ ‖⟪u, x n⟫_ℝ‖) '' D) ≤ 4 * tau M₀ st.q := by
        refine csSup_le ⟨_, eNat 0, Or.inl ⟨0, rfl⟩, rfl⟩ ?_
        rintro _ ⟨_, (⟨m, rfl⟩ | ⟨j, hrotj, rfl⟩), rfl⟩
        · change ‖⟪eNat m, x n⟫_ℝ‖ ≤ 4 * tau M₀ st.q
          by_cases hm : ∃ z, m = treeIdx z
          · obtain ⟨z, rfl⟩ := hm; linarith [htree_bd z]
          · push Not at hm
            rw [hxn, inner_add_right, inner_nonTree_stageVec _ _ _ _ m hm, zero_add,
              inner_eNat_extraVec]
            dsimp [extraFn]; split_ifs with hmod
            · dsimp [jumpCoeff]; split_ifs with hj
              · have htle := tau_antitone hM₀ ((stageSeq_mono_q_base hM₀ htail hb2).1 hmod.2)
                have htp := tau_pos hM₀ (stageSeq b M₀ N ((m - 2) / 3)).q
                rw [abs_of_nonneg (by positivity)]; linarith
              · rw [abs_zero]; positivity
            · rw [abs_zero]; positivity
        · change ‖⟪rotAtom b M₀ N j, x n⟫_ℝ‖ ≤ 4 * tau M₀ st.q
          linarith [norm_inner_rotAtom_le hM₀ htail hb2 hrotj (x n),
            htree_bd (stageSeq b M₀ N j).v, norm_inner_quadVec_le (stageSeq b M₀ N j).base (x n),
            htree_bd (stageSeq b M₀ N j).base, htree_bd ((stageSeq b M₀ N j).base + 1),
            htree_bd ((stageSeq b M₀ N j).base + 2), htree_bd ((stageSeq b M₀ N j).base + 3)]
      by_cases hrot : isRotStep b M₀ n st
      · have hrot_k : isRotStep b M₀ (N + k) (stageSeq b M₀ N k) := by rwa [hnk]
        have hrot' := (isRotStep_iff b M₀ n st).mp hrot
        have hrot_k' := (isRotStep_iff b M₀ (N + k) (stageSeq b M₀ N k)).mp hrot_k
        have hgn : g n = rotAtom b M₀ N k := by
          dsimp [g]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]
          exact ite_eq_left_iff.mpr fun h ↦ absurd hrot h
        have horth_ex : ⟪rotAtom b M₀ N k, extraVec hM₀ htail hb2 k⟫_ℝ = 0 :=
          inner_rotAtom_eq_zero_of_inner_tree_eq_zero b M₀ N k fun j ↦ by
            rw [inner_eNat_extraVec]; dsimp [extraFn]; rw [treeIdx_apply]
            exact ite_eq_right_iff.mpr fun h ↦ by omega
        have hrot_eq := stageVec_rotStep hM₀ htail hb2 hrot_k
        have hinner_gn : ⟪g n, x n⟫_ℝ = b n := by
          rw [hgn, hxn, inner_add_right, horth_ex, add_zero, hrot_eq.1, hnk]
        have hextra_eq := extraVec_succ_of_not_jump hM₀ htail hb2
          (show ¬ isJumpStep b M₀ (N + k) (stageSeq b M₀ N k) by
            rw [isJumpStep_iff]; linarith [hrot_k'.2])
        have hBn_le : ∑ ν ∈ Finset.range (n + 1), b ν ≤ 35 / tau M₀ st.q := by
          have hsplit : ∑ ν ∈ Finset.range (n + 1), b ν =
              (∑ ν ∈ Finset.range N, b ν) + (∑ j ∈ Finset.range k, b (N + j)) + b n := by
            rw [Finset.sum_range_succ, ← hnk, Finset.sum_range_add]
          have hS0_le : ∑ ν ∈ Finset.range N, b ν ≤ 1 / tau M₀ st.q := by
            have h1 : 1 / tau M₀ 0 = Real.sqrt M₀ := by rw [tau_zero, one_div_one_div]
            have h2 := one_div_le_one_div_of_le hτpos (tau_antitone hM₀ (Nat.zero_le st.q))
            linarith
          have hinv1 : 1 ≤ 1 / tau M₀ st.q :=
            (one_le_div hτpos).mpr ((tau_le_quarter hM₀ st.q).trans (by norm_num))
          have h35 : 1 / tau M₀ st.q + 33 / tau M₀ st.q + 1 / tau M₀ st.q = 35 / tau M₀ st.q := by
            ring
          linarith [hrot'.2, tau_le_quarter hM₀ st.q, partial_sum_b_le hM₀ hb0 htail hb2 k]
        have hgreedy : t n * sSup ((fun u ↦ ‖⟪u, x n⟫_ℝ‖) '' D) ≤ ‖⟪g n, x n⟫_ℝ‖ := by
          rw [hinner_gn, Real.norm_of_nonneg hrot'.1.le]
          have h1 : 100000 * t n ≤ b n * (35 / tau M₀ st.q) :=
            (hmul_b n (not_lt.mp hn)).trans (mul_le_mul_of_nonneg_left hBn_le (hb0 n))
          have h2 : t n * (4 * tau M₀ st.q) ≤ b n := by
            have h3 := mul_le_mul_of_nonneg_right h1 hτpos.le
            have h4 : b n * (35 / tau M₀ st.q) * tau M₀ st.q = 35 * b n := by
              field_simp [hτpos.ne']
            linarith [hrot'.1]
          exact (mul_le_mul_of_nonneg_left hsup_le (ht n).1).trans h2
        refine ⟨(InnerProductSpace.isWeakGreedyStep_iff (𝕜 := ℝ)).mpr
          ⟨by rw [hgn]; exact Or.inr ⟨k, hrot_k, rfl⟩, hgreedy⟩, ?_⟩
        rw [InnerProductSpace.weakGreedyResidual_apply, hinner_gn, hgn, hxn1, hxn, hextra_eq,
          hrot_eq.2, hnk]; abel
      · have hnot_rot_k : ¬ isRotStep b M₀ (N + k) (stageSeq b M₀ N k) := by rwa [hnk]
        have hstage_eq := stageVec_nonRotStep hM₀ htail hb2 hnot_rot_k
        by_cases hjump : isJumpStep b M₀ n st
        · have hjump_k : isJumpStep b M₀ (N + k) (stageSeq b M₀ N k) := by rwa [hnk]
          have hgn : g n = eNat (jumpIdx k) := by
            dsimp [g]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn,
              ite_eq_right_iff.mpr fun h ↦ absurd h hrot,
              ite_eq_left_iff.mpr fun h ↦ absurd hjump h]
          have hinner_gn : ⟪g n, x n⟫_ℝ = 4 * tau M₀ st.q := by
            rw [hgn, hxn, inner_add_right,
              inner_nonTree_stageVec _ _ _ _ (jumpIdx k)
                (fun z ↦ by dsimp [jumpIdx]; rw [treeIdx_apply]; omega),
              zero_add, inner_eNat_extraVec]
            dsimp [extraFn, jumpIdx]
            have hc : (3 * k + 2) % 3 = 2 ∧ k ≤ (3 * k + 2 - 2) / 3 := by omega
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h, show (3 * k + 2 - 2) / 3 = k by omega]
            dsimp [jumpCoeff]; exact ite_eq_left_iff.mpr fun h ↦ absurd hjump_k h
          refine ⟨(InnerProductSpace.isWeakGreedyStep_iff (𝕜 := ℝ)).mpr
            ⟨by rw [hgn]; exact Or.inl ⟨jumpIdx k, rfl⟩,
              by rw [hinner_gn, Real.norm_of_nonneg (by positivity)]
                 nlinarith [(ht n).1, (ht n).2]⟩, ?_⟩
          rw [InnerProductSpace.weakGreedyResidual_apply, hinner_gn, hgn, hxn1, hxn, hstage_eq]
          refine ext_eNat fun m ↦ ?_
          rw [inner_add_right, inner_sub_right, inner_add_right, inner_smul_right,
            inner_eNat_extraVec, inner_eNat_extraVec, inner_eNat_eNat]
          by_cases hm : m = jumpIdx k
          · subst hm; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
            dsimp [extraFn, jumpIdx]
            have hc1 : ¬ ((3 * k + 2) % 3 = 2 ∧ k + 1 ≤ (3 * k + 2 - 2) / 3) := by omega
            have hc2 : (3 * k + 2) % 3 = 2 ∧ k ≤ (3 * k + 2 - 2) / 3 := by omega
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc1,
              ite_eq_left_iff.mpr fun h ↦ absurd hc2 h, show (3 * k + 2 - 2) / 3 = k by omega]
            dsimp [jumpCoeff]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hjump_k h]; ring
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm, mul_zero, sub_zero]
            congr 1; dsimp [extraFn]
            by_cases hmod : m % 3 = 2
            · have hne_k : (m - 2) / 3 ≠ k := fun heq ↦ hm (by dsimp [jumpIdx]; omega)
              split_ifs <;> first | omega | rfl
            · simp [hmod]
        · have hbn0 : b n = 0 := by
            by_contra hne
            rw [isJumpStep_iff] at hjump
            exact hrot ((isRotStep_iff b M₀ n st).mpr
              ⟨lt_of_le_of_ne (hb0 n) (Ne.symm hne), lt_of_not_ge hjump⟩)
          have htn0 : t n = 0 := by
            have hle := hmul_b n (not_lt.mp hn); rw [hbn0, zero_mul] at hle; linarith [(ht n).1]
          have hgn : g n = eNat unusedIdx := by
            dsimp [g]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn,
              ite_eq_right_iff.mpr fun h ↦ absurd h hrot,
              ite_eq_right_iff.mpr fun h ↦ absurd h hjump]
          have hinner_gn : ⟪g n, x n⟫_ℝ = 0 := by
            rw [hgn, hxn, inner_add_right,
              inner_nonTree_stageVec _ _ _ _ unusedIdx
                (fun z ↦ by dsimp [unusedIdx]; rw [treeIdx_apply]; omega),
              zero_add, inner_eNat_extraVec]; simp [extraFn, unusedIdx]
          have hextra_eq := extraVec_succ_of_not_jump hM₀ htail hb2 (by rwa [hnk])
          refine ⟨(InnerProductSpace.isWeakGreedyStep_iff (𝕜 := ℝ)).mpr
            ⟨by rw [hgn]; exact Or.inl ⟨unusedIdx, rfl⟩,
              by rw [htn0, zero_mul, hinner_gn, norm_zero]⟩,
            by rw [InnerProductSpace.weakGreedyResidual_apply, hinner_gn, zero_smul, sub_zero,
                hxn1, hxn, hstage_eq, hextra_eq]⟩
  have hnorm_ge : ∃ r > 0, ∀ n, r ≤ ‖x n‖ := by
    refine ⟨1 / 2, by norm_num, fun n ↦ ?_⟩
    have hsq_ge : (1 / 2 : ℝ) ≤ ‖x n‖ ^ 2 := by
      by_cases hn : n < N
      · have hxn : x n = (∑ j ∈ Finset.Ico n N, (10 : ℝ) • eNat (peelIdx j)) + rN := by
          dsimp [x]; simp [hn]
        have horth : ⟪∑ j ∈ Finset.Ico n N, (10 : ℝ) • eNat (peelIdx j), rN⟫_ℝ = 0 := by
          rw [sum_inner]
          exact Finset.sum_eq_zero fun j _ ↦ by rw [inner_smul_left, hinner_peel j, mul_zero]
        have hrN_sq : (1 / 2 : ℝ) ≤ ‖rN‖ ^ 2 := by
          dsimp [rN]; rw [norm_add_sq_real, horth_se 0, mul_zero, add_zero, stageVec_norm_sq]
          linarith [(stageSeq_valid_and_energy hM₀ htail hb2 0).1.energy_ge,
            sq_nonneg ‖extraVec hM₀ htail hb2 0‖]
        rw [hxn, norm_add_sq_real, horth, mul_zero, add_zero]
        linarith [sq_nonneg ‖∑ j ∈ Finset.Ico n N, (10 : ℝ) • eNat (peelIdx j)‖]
      · set k := n - N
        have hxn : x n = stageVec b M₀ N k + extraVec hM₀ htail hb2 k := by
          dsimp [x]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hn
        rw [hxn, norm_add_sq_real, horth_se k, mul_zero, add_zero, stageVec_norm_sq]
        linarith [(stageSeq_valid_and_energy hM₀ htail hb2 k).1.energy_ge,
          sq_nonneg ‖extraVec hM₀ htail hb2 k‖]
    nlinarith [norm_nonneg (x n)]
  exact ⟨D, x 0, x, g, Set.subset_union_left, hD, hatt, hreal, hnorm_ge⟩

/-! ### 3. Embedding `L2Nat` Counterexamples into Any Infinite-Dimensional Hilbert Space -/

private lemma infinite_of_not_finiteDimensional_hilbertBasis {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (hinf : ¬ FiniteDimensional ℝ H) {ι : Type*} (b : HilbertBasis ι ℝ H) : Infinite ι := by
  by_contra hnot
  have : Finite ι := not_infinite_iff_finite.mp hnot
  have : Fintype ι := Fintype.ofFinite ι
  let e : (ι → ℝ) →ₗ[ℝ] lp (fun _ : ι ↦ ℝ) 2 :=
    { toFun := fun f ↦ ⟨f, memℓp_gen (hasSum_fintype _).summable⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact hinf (Module.Finite.of_surjective (b.repr.symm.toLinearMap.comp e)
    fun y ↦ ⟨(b.repr y : ι → ℝ), b.repr.symm_apply_apply y⟩)

private lemma embed_lp_counterexample {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (hinf : ¬ FiniteDimensional ℝ H)
    {t : ℕ → ℝ} {D₀ : Set L2Nat} {x₀ : L2Nat} {x g : ℕ → L2Nat}
    (hsub : Set.range eNat ⊆ D₀) (hD₀ : InnerProductSpace.IsHilbertDictionary ℝ D₀)
    (hatt₀ : ∀ y : L2Nat, ∃ d ∈ D₀, ‖⟪d, y⟫_ℝ‖ = sSup ((fun u ↦ ‖⟪u, y⟫_ℝ‖) '' D₀))
    (hreal₀ : InnerProductSpace.IsWeakGreedyRealization ℝ D₀ t x₀ x g)
    (hnorm₀ : ∃ r > 0, ∀ n, r ≤ ‖x n‖) :
    ∃ (D : Set H) (y₀ : H) (y φ : ℕ → H),
      InnerProductSpace.IsHilbertDictionary ℝ D ∧
      (∀ z : H, ∃ d ∈ D, ‖⟪d, z⟫_ℝ‖ = sSup ((fun u ↦ ‖⟪u, z⟫_ℝ‖) '' D)) ∧
      InnerProductSpace.IsWeakGreedyRealization ℝ D t y₀ y φ ∧ (∃ r > 0, ∀ n, r ≤ ‖y n‖) := by
  classical
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℝ H
  have : Infinite w := infinite_of_not_finiteDimensional_hilbertBasis hinf b
  let emb : ℕ ↪ w := Infinite.natEmbedding w
  let pad : L2Nat → (w → ℝ) := fun z ↦ Function.extend emb (z : ℕ → ℝ) 0
  have pad_emb : ∀ (z : L2Nat) (k : ℕ), pad z (emb k) = (z : ℕ → ℝ) k := fun z k ↦
    emb.injective.extend_apply _ _ k
  have pad_not_mem : ∀ (z : L2Nat) {i : w}, i ∉ Set.range emb → pad z i = 0 := fun z _ hi ↦
    Function.extend_apply' _ _ _ hi
  have pad_memℓp : ∀ z : L2Nat, Memℓp (pad z) 2 := fun z ↦ by
    refine memℓp_gen ?_; have hz := lp.memℓp z
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hz
    refine (emb.injective.summable_iff fun i hi ↦ ?_).mp (hz.congr fun k ↦ by
      change ‖(z : ℕ → ℝ) k‖ ^ _ = ‖pad z (emb k)‖ ^ _; rw [pad_emb])
    rw [pad_not_mem z hi, norm_zero, Real.zero_rpow (by norm_num)]
  let padLp : L2Nat →ₗᵢ[ℝ] lp (fun _ : w ↦ ℝ) 2 :=
    { toFun := fun z ↦ ⟨pad z, pad_memℓp z⟩
      map_add' := fun z₁ z₂ ↦ by
        apply lp.ext; ext i; by_cases hi : i ∈ Set.range emb
        · obtain ⟨k, rfl⟩ := hi; change pad (z₁ + z₂) (emb k) = pad z₁ (emb k) + pad z₂ (emb k)
          simp only [pad_emb, lp.coeFn_add, Pi.add_apply]
        · change pad (z₁ + z₂) i = pad z₁ i + pad z₂ i
          rw [pad_not_mem _ hi, pad_not_mem _ hi, pad_not_mem _ hi, add_zero]
      map_smul' := fun c z ↦ by
        apply lp.ext; ext i; by_cases hi : i ∈ Set.range emb
        · obtain ⟨k, rfl⟩ := hi; change pad (c • z) (emb k) = c * pad z (emb k)
          simp only [pad_emb, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        · change pad (c • z) i = c * pad z i; rw [pad_not_mem _ hi, pad_not_mem _ hi, mul_zero]
      norm_map' := fun z ↦ by
        set v : lp (fun _ : w ↦ ℝ) 2 := ⟨pad z, pad_memℓp z⟩; change ‖v‖ = ‖z‖
        have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) v
        have h2 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) z
        rw [show (2 : ENNReal).toReal = (2 : ℝ) by norm_num] at h1 h2
        have hsupp : Function.support (fun i : w ↦ ‖pad z i‖ ^ (2 : ℝ)) ⊆ Set.range emb :=
          fun i hi ↦ by
            by_contra hnot; rw [Function.mem_support, pad_not_mem z hnot, norm_zero,
              Real.zero_rpow (by norm_num)] at hi; exact hi rfl
        have htsum : (∑' i : w, ‖pad z i‖ ^ (2 : ℝ)) = ∑' k : ℕ, ‖(z : ℕ → ℝ) k‖ ^ (2 : ℝ) := by
          rw [← emb.injective.tsum_eq hsupp]; congr 1; ext k; rw [pad_emb]
        exact (sq_eq_sq₀ (norm_nonneg v) (norm_nonneg z)).mp
          (by rw [← Real.rpow_two, ← Real.rpow_two, h1, h2, htsum]) }
  let U : L2Nat →ₗᵢ[ℝ] H := b.repr.symm.toLinearIsometry.comp padLp
  have hreprU : ∀ z : L2Nat, b.repr (U z) = padLp z := fun z ↦ b.repr.apply_symm_apply (padLp z)
  have hU_eNat : ∀ k : ℕ, U (eNat k) = b (emb k) := fun k ↦ by
    apply b.repr.injective; rw [hreprU, b.repr_self]; apply lp.ext; ext i
    by_cases hi : i ∈ Set.range emb
    · obtain ⟨j, rfl⟩ := hi
      change pad (eNat k) (emb j) = (lp.single 2 (emb k) (1 : ℝ) : w → ℝ) (emb j)
      rw [pad_emb, eNat_apply]; by_cases hjk : j = k
      · subst hjk; simp
      · rw [ite_eq_right (Ne.symm hjk),
          lp.single_apply_ne (E := fun _ : w ↦ ℝ) 2 (emb k) 1 (emb.injective.ne hjk)]
    · change pad (eNat k) i = (lp.single 2 (emb k) (1 : ℝ) : w → ℝ) i
      rw [pad_not_mem _ hi,
        lp.single_apply_ne (E := fun _ : w ↦ ℝ) 2 (emb k) 1 (fun h ↦ hi ⟨k, h.symm⟩)]
  have hinner_comp : ∀ {i : w}, i ∉ Set.range emb → ∀ z : L2Nat, ⟪b i, U z⟫_ℝ = 0 := by
    intro i hi z; rw [← b.repr.inner_map_map, b.repr_self, hreprU, lp.inner_single_left]
    simp [padLp, pad_not_mem z hi]
  let restrict : H → L2Nat := fun z ↦
    ⟨fun k ↦ (b.repr z : w → ℝ) (emb k), memℓp_gen (by
      have hz := lp.memℓp (b.repr z)
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hz
      exact hz.comp_injective emb.injective)⟩
  have hinner_U : ∀ (u : L2Nat) (z : H), ⟪U u, z⟫_ℝ = ⟪u, restrict z⟫_ℝ := fun u z ↦ by
    have h1 : ⟪U u, z - U (restrict z)⟫_ℝ = 0 := by
      rw [← b.repr.inner_map_map, hreprU, map_sub, hreprU, lp.inner_eq_tsum]
      refine (tsum_congr fun i : w ↦ ?_).trans tsum_zero
      by_cases hi : i ∈ Set.range emb
      · obtain ⟨k, rfl⟩ := hi
        change ⟪pad u (emb k), (b.repr z : w → ℝ) (emb k) - pad (restrict z) (emb k)⟫_ℝ = 0
        rw [pad_emb, pad_emb]; simp [restrict]
      · change ⟪pad u i, (b.repr z - padLp (restrict z) : w → ℝ) i⟫_ℝ = 0
        rw [pad_not_mem u hi, inner_zero_left]
    rw [inner_sub_right] at h1
    rw [show ⟪U u, z⟫_ℝ = ⟪U u, U (restrict z)⟫_ℝ by linarith, U.inner_map_map]
  let D : Set H := (U '' D₀) ∪ (b '' (Set.range emb)ᶜ)
  have hD : InnerProductSpace.IsHilbertDictionary ℝ D := by
    rw [InnerProductSpace.isHilbertDictionary_iff_forall_inner_eq_zero]
    refine ⟨by rintro u (⟨d, hd, rfl⟩ | ⟨i, _, rfl⟩)
               · rw [U.norm_map, hD₀.norm_eq_one hd]
               · exact b.orthonormal.1 i,
      fun f hf ↦ by
        apply b.repr.injective; rw [map_zero]; apply lp.ext; ext i
        change (b.repr f : w → ℝ) i = 0; rw [b.repr_apply_apply]
        by_cases hi : i ∈ Set.range emb
        · obtain ⟨k, rfl⟩ := hi; rw [← hU_eNat k]
          exact hf (U (eNat k)) (Or.inl ⟨eNat k, hsub ⟨k, rfl⟩, rfl⟩)
        · exact hf (b i) (Or.inr ⟨i, hi, rfl⟩)⟩
  have hatt : ∀ z : H, ∃ d ∈ D, ‖⟪d, z⟫_ℝ‖ = sSup ((fun u ↦ ‖⟪u, z⟫_ℝ‖) '' D) := by
    intro z; have hbddD := hD.bddAbove_norm_inner z
    obtain ⟨d₀, hd₀, hd₀_max⟩ := hatt₀ (restrict z)
    have hd₀_ge : ∀ d ∈ D₀, ‖⟪U d, z⟫_ℝ‖ ≤ ‖⟪U d₀, z⟫_ℝ‖ := fun d hd ↦ by
      rw [hinner_U, hinner_U, hd₀_max]
      exact le_csSup (hD₀.bddAbove_norm_inner (restrict z)) ⟨d, hd, rfl⟩
    by_cases hcomp0 : ∀ i ∈ (Set.range emb)ᶜ, ‖⟪b i, z⟫_ℝ‖ ≤ ‖⟪U d₀, z⟫_ℝ‖
    · refine ⟨U d₀, Or.inl ⟨d₀, hd₀, rfl⟩,
        le_antisymm (le_csSup hbddD ⟨U d₀, Or.inl ⟨d₀, hd₀, rfl⟩, rfl⟩)
          (csSup_le ⟨_, U d₀, Or.inl ⟨d₀, hd₀, rfl⟩, rfl⟩ ?_)⟩
      rintro _ ⟨_, (⟨d, hd, rfl⟩ | ⟨i, hi, rfl⟩), rfl⟩
      · exact hd₀_ge d hd
      · exact hcomp0 i hi
    · push Not at hcomp0; obtain ⟨i₀, hi₀_mem, hi₀_gt⟩ := hcomp0
      let f : ((Set.range emb)ᶜ : Set w) → ℝ := fun i ↦ ‖⟪b i.1, z⟫_ℝ‖
      have hsq : Summable (fun i : w ↦ ⟪b i, z⟫_ℝ ^ 2) := by
        have hm := lp.memℓp (b.repr z)
        rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hm
        simpa [b.repr_apply_apply, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hm
      have hf0 : Tendsto f cofinite (𝓝 0) := by
        have h1 : Tendsto (fun i : w ↦ ‖⟪b i, z⟫_ℝ‖) cofinite (𝓝 0) := by
          simpa [Function.comp_def, Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using
            (Real.continuous_sqrt.tendsto 0).comp hsq.tendsto_cofinite_zero
        exact h1.comp Subtype.val_injective.tendsto_cofinite
      have hbdd_f : BddAbove (Set.range f) := ⟨‖z‖, by
        rintro _ ⟨i, rfl⟩
        have hcs := norm_inner_le_norm (𝕜 := ℝ) (b i.1) z
        rwa [b.orthonormal.1 i.1, one_mul] at hcs⟩
      obtain ⟨i₁, hi₁_max⟩ := exists_max_of_tendsto_cofinite_zero (fun _ ↦ norm_nonneg _)
        ⟨⟨i₀, hi₀_mem⟩⟩ hbdd_f hf0
      have hi₁_ge : ∀ i ∈ (Set.range emb)ᶜ, ‖⟪b i, z⟫_ℝ‖ ≤ ‖⟪b i₁.1, z⟫_ℝ‖ := fun i hi ↦ by
        rw [hi₁_max]; exact le_csSup hbdd_f ⟨⟨i, hi⟩, rfl⟩
      refine ⟨b i₁.1, Or.inr ⟨i₁.1, i₁.2, rfl⟩,
        le_antisymm (le_csSup hbddD ⟨b i₁.1, Or.inr ⟨i₁.1, i₁.2, rfl⟩, rfl⟩)
          (csSup_le ⟨_, b i₁.1, Or.inr ⟨i₁.1, i₁.2, rfl⟩, rfl⟩ ?_)⟩
      rintro _ ⟨_, (⟨d, hd, rfl⟩ | ⟨i, hi, rfl⟩), rfl⟩
      · exact (hd₀_ge d hd).trans (hi₀_gt.le.trans (hi₁_ge i₀ hi₀_mem))
      · exact hi₁_ge i hi
  have hreal₀' := (InnerProductSpace.isWeakGreedyRealization_iff (𝕜 := ℝ)).mp hreal₀
  have hreal : InnerProductSpace.IsWeakGreedyRealization ℝ D t (U x₀) (U ∘ x) (U ∘ g) := by
    refine (InnerProductSpace.isWeakGreedyRealization_iff (𝕜 := ℝ)).mpr
      ⟨by simp [hreal₀'.1], fun n ↦ ⟨?_, ?_⟩⟩
    · have hstep₀ := (InnerProductSpace.isWeakGreedyStep_iff (𝕜 := ℝ)).mp (hreal₀'.2 n).1
      rw [InnerProductSpace.isWeakGreedyStep_iff]
      refine ⟨Or.inl ⟨g n, hstep₀.1, rfl⟩, ?_⟩
      have hsup_eq : sSup ((fun u ↦ ‖⟪u, U (x n)⟫_ℝ‖) '' D) =
          sSup ((fun u ↦ ‖⟪u, x n⟫_ℝ‖) '' D₀) := by
        have hbddD := hD.bddAbove_norm_inner (U (x n))
        have hbddD₀ := hD₀.bddAbove_norm_inner (x n)
        refine le_antisymm
          (csSup_le ⟨_, U (eNat 0), Or.inl ⟨eNat 0, hsub ⟨0, rfl⟩, rfl⟩, rfl⟩ ?_)
          (csSup_le ⟨_, eNat 0, hsub ⟨0, rfl⟩, rfl⟩ ?_)
        · rintro _ ⟨_, (⟨d, hd, rfl⟩ | ⟨i, hi, rfl⟩), rfl⟩
          · change ‖⟪U d, U (x n)⟫_ℝ‖ ≤ _
            rw [U.inner_map_map]; exact le_csSup hbddD₀ ⟨d, hd, rfl⟩
          · change ‖⟪b i, U (x n)⟫_ℝ‖ ≤ _; rw [hinner_comp hi (x n), norm_zero]
            exact (norm_nonneg _).trans (le_csSup hbddD₀ ⟨eNat 0, hsub ⟨0, rfl⟩, rfl⟩)
        · rintro _ ⟨d, hd, rfl⟩; change ‖⟪d, x n⟫_ℝ‖ ≤ _; rw [← U.inner_map_map]
          exact le_csSup hbddD ⟨U d, Or.inl ⟨d, hd, rfl⟩, rfl⟩
      change t n * sSup ((fun u ↦ ‖⟪u, U (x n)⟫_ℝ‖) '' D) ≤ ‖⟪U (g n), U (x n)⟫_ℝ‖
      rw [hsup_eq, U.inner_map_map]; exact hstep₀.2
    · change U (x (n + 1)) = InnerProductSpace.weakGreedyResidual ℝ (U (x n)) (U (g n))
      rw [(hreal₀'.2 n).2, InnerProductSpace.weakGreedyResidual_apply,
        InnerProductSpace.weakGreedyResidual_apply, map_sub, map_smul, U.inner_map_map]
  obtain ⟨r, hrpos, hr⟩ := hnorm₀
  exact ⟨D, U x₀, U ∘ x, U ∘ g, hD, hatt, hreal, ⟨r, hrpos, fun n ↦ by simp [U.norm_map, hr n]⟩⟩

/-! ### 4. Main Public Necessity Theorems -/

/-- **Temlyakov's necessity theorem** (*Adv. Comput. Math.* 17 (2002), 269–280):
if `t : ℕ → ℝ` in `[0, 1]` fails condition `(T)`, then in every infinite-dimensional real Hilbert
space `H` there exist a Hilbert dictionary `D ⊆ S(H)` (attaining `sup_{g ∈ D} |⟪g, y⟫|` for every
`y ∈ H`), a starting vector `x₀ ∈ H`, and a Weak Greedy Algorithm realization `(x, g)` with
weakness parameters `t` whose residuals are bounded away from `0` (hence do not converge to `0`). -/
theorem exists_weakGreedy_not_tendsto_zero_of_not_conditionT
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hinf : ¬ FiniteDimensional ℝ H) {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Set.Icc (0 : ℝ) 1)
    (hnotT : ¬ SatisfiesConditionT t) :
    ∃ (D : Set H) (x₀ : H) (x g : ℕ → H),
      InnerProductSpace.IsHilbertDictionary ℝ D ∧
      (∀ y : H, ∃ d ∈ D, ‖⟪d, y⟫_ℝ‖ = sSup ((fun u ↦ ‖⟪u, y⟫_ℝ‖) '' D)) ∧
      InnerProductSpace.IsWeakGreedyRealization ℝ D t x₀ x g ∧
      (∃ r > 0, ∀ n, r ≤ ‖x n‖) ∧ ¬ Tendsto x atTop (𝓝 0) := by
  have hlp : ∃ (D₀ : Set L2Nat) (x₀ : L2Nat) (x g : ℕ → L2Nat),
      Set.range eNat ⊆ D₀ ∧ InnerProductSpace.IsHilbertDictionary ℝ D₀ ∧
      (∀ y : L2Nat, ∃ d ∈ D₀, ‖⟪d, y⟫_ℝ‖ = sSup ((fun u ↦ ‖⟪u, y⟫_ℝ‖) '' D₀)) ∧
      InnerProductSpace.IsWeakGreedyRealization ℝ D₀ t x₀ x g ∧ (∃ r > 0, ∀ n, r ≤ ‖x n‖) := by
    by_cases hsq : Summable (fun n ↦ t n ^ 2)
    · exact exists_counterexample_lp_of_summable_sq ht hsq
    · exact exists_counterexample_lp_of_not_summable_sq ht hnotT hsq
  obtain ⟨D₀, x₀, x, g, hsub, hD₀, hatt₀, hreal₀, hnorm₀⟩ := hlp
  obtain ⟨D, y₀, y, φ, hD, hatt, hreal, ⟨r, hrpos, hr⟩⟩ :=
    embed_lp_counterexample hinf hsub hD₀ hatt₀ hreal₀ hnorm₀
  refine ⟨D, y₀, y, φ, hD, hatt, hreal, ⟨r, hrpos, hr⟩, fun htend ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ :=
    (Metric.tendsto_atTop.mp (tendsto_zero_iff_norm_tendsto_zero.mp htend)) r hrpos
  have hlt := hN₀ N₀ le_rfl; rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
  linarith [hr N₀]

private lemma convexProjection_hyperplane {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H} (hg : ‖g‖ = 1) (x : H) :
    convexProjection (((ℝ ∙ g)ᗮ : Submodule ℝ H) : Set H) x = x - ⟪g, x⟫_ℝ • g := by
  set K : Submodule ℝ H := (ℝ ∙ g)ᗮ
  have hmem : x - ⟪g, x⟫_ℝ • g ∈ (K : Set H) := by
    rw [SetLike.mem_coe, Submodule.mem_orthogonal]; intro u hu
    rw [Submodule.mem_span_singleton] at hu; obtain ⟨c, rfl⟩ := hu
    rw [inner_smul_left, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hg]; simp
  rw [convexProjection_eq_iff_inner_le_zero ⟨0, K.zero_mem⟩ (Submodule.isClosed_orthogonal _)
    K.convex]
  refine ⟨hmem, fun w hw ↦ ?_⟩
  rw [show x - (x - ⟪g, x⟫_ℝ • g) = ⟪g, x⟫_ℝ • g by abel, inner_smul_left,
    (Submodule.mem_orthogonal _ _).mp (K.sub_mem hw hmem) g (Submodule.mem_span_singleton_self g),
    mul_zero]

private lemma infDist_hyperplane {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H} (hg : ‖g‖ = 1) (x : H) :
    Metric.infDist x (((ℝ ∙ g)ᗮ : Submodule ℝ H) : Set H) = ‖⟪g, x⟫_ℝ‖ := by
  set K : Submodule ℝ H := (ℝ ∙ g)ᗮ
  rw [infDist_eq_norm_sub_convexProjection ⟨0, K.zero_mem⟩ (Submodule.isClosed_orthogonal _)
    K.convex, convexProjection_hyperplane hg x,
    show x - (x - ⟪g, x⟫_ℝ • g) = ⟪g, x⟫_ℝ • g by abel, norm_smul, hg, mul_one]

/-- **Necessity of condition `(T)` for hyperplane remote projections**:
if `t : ℕ → ℝ` in `[0, 1]` fails condition `(T)` and `H` is an infinite-dimensional real Hilbert
space, then there exists a family of hyperplanes `C : Ω → Set H` (closed, convex, uniformly
quasi-symmetric with respect to `0`, with `⋂ β, C β = {0}`, and attaining `max_β dist(x, C β)` for
every `x ∈ H`) together with a remote projection sequence `(x, α)` with weakness parameters `t`
that does not converge in norm to any point in `⋂ β, C β`. -/
theorem exists_hyperplane_remoteProjection_not_convergent_of_not_conditionT.{u}
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hinf : ¬ FiniteDimensional ℝ H) {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Set.Icc (0 : ℝ) 1)
    (hnotT : ¬ SatisfiesConditionT t) :
    ∃ (Ω : Type u) (_ : Nonempty Ω) (C : Ω → Set H),
      (∀ β, IsClosed (C β)) ∧ (∀ β, Convex ℝ (C β)) ∧
      ((0 : H) ∈ ⋂ β, C β) ∧ (⋂ β, C β) = {0} ∧
      IsUniformlyQuasiSymmetricAt C 0 ∧ HasAttainedMaxDist C ∧
      ∃ (x₀ : H) (x : ℕ → H) (α : ℕ → Ω),
        IsRemoteProjectionSeq C t x₀ x α ∧ ¬ ∃ w ∈ ⋂ β, C β, Tendsto x atTop (𝓝 w) := by
  obtain ⟨D, x₀, x, g, hD, hatt, hreal, _, hnot0⟩ :=
    exists_weakGreedy_not_tendsto_zero_of_not_conditionT hinf ht hnotT
  have hreal' := (InnerProductSpace.isWeakGreedyRealization_iff (𝕜 := ℝ)).mp hreal
  have hgmem : ∀ n, g n ∈ D := fun n ↦
    ((InnerProductSpace.isWeakGreedyStep_iff (𝕜 := ℝ)).mp (hreal'.2 n).1).1
  let C : D → Set H := fun d ↦ (((ℝ ∙ (d : H))ᗮ : Submodule ℝ H) : Set H)
  have hinter : (⋂ d : D, C d) = {0} := by
    ext y; simp only [Set.mem_iInter, Set.mem_singleton_iff]
    exact ⟨fun hy ↦ (InnerProductSpace.isHilbertDictionary_iff_forall_inner_eq_zero.mp hD).2 y
        fun u hu ↦ (Submodule.mem_orthogonal _ _).mp (hy ⟨u, hu⟩) u
          (Submodule.mem_span_singleton_self u),
      by rintro rfl d; exact ((ℝ ∙ (d : H))ᗮ : Submodule ℝ H).zero_mem⟩
  have huqs : IsUniformlyQuasiSymmetricAt C 0 := by
    rw [isUniformlyQuasiSymmetricAt_iff, isUniformlyQuasiSymmetric_iff]
    refine ⟨fun d ↦ ⟨0, ((ℝ ∙ (d : H))ᗮ : Submodule ℝ H).zero_mem, by simp⟩,
      fun r _ ↦ ⟨1, ⟨zero_lt_one, le_rfl⟩, fun d z hz ↦ ?_⟩⟩
    rcases hz.1 with ⟨w, hw, rfl⟩
    exact ⟨-w, ((ℝ ∙ (d : H))ᗮ : Submodule ℝ H).neg_mem hw, by simp⟩
  have hdist_eq : ∀ (y : H) (d : D), Metric.infDist y (C d) = ‖⟪(d : H), y⟫_ℝ‖ := fun y d ↦
    infDist_hyperplane (hD.norm_eq_one d.2) y
  have hsup_eq : ∀ y : H,
      (⨆ d : D, Metric.infDist y (C d)) = sSup ((fun u ↦ ‖⟪u, y⟫_ℝ‖) '' D) := fun y ↦ by
    have hrange : Set.range (fun d : D ↦ Metric.infDist y (C d)) =
        (fun u ↦ ‖⟪u, y⟫_ℝ‖) '' D := by
      ext r; simp only [Set.mem_range, Set.mem_image, Subtype.exists]
      exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨u, hu, by rw [← h, hdist_eq y ⟨u, hu⟩]⟩,
        fun ⟨u, hu, h⟩ ↦ ⟨u, hu, by rw [hdist_eq y ⟨u, hu⟩, h]⟩⟩
    rw [iSup, hrange]
  have hattC : HasAttainedMaxDist C := by
    rw [hasAttainedMaxDist_iff]; intro y; obtain ⟨d, hd, hmax⟩ := hatt y
    exact ⟨⟨d, hd⟩, by rw [hdist_eq y ⟨d, hd⟩, hsup_eq y, hmax]⟩
  let α : ℕ → D := fun n ↦ ⟨g n, hgmem n⟩
  have hrem : IsRemoteProjectionSeq C t x₀ x α := by
    rw [isRemoteProjectionSeq_iff]
    refine ⟨hreal'.1, fun n ↦ ⟨?_, ?_⟩⟩
    · rw [convexProjection_hyperplane (hD.norm_eq_one (α n).2) (x n)]
      simpa [InnerProductSpace.weakGreedyResidual_apply] using (hreal'.2 n).2
    · rw [hdist_eq (x n) (α n), hsup_eq (x n)]
      exact ((InnerProductSpace.isWeakGreedyStep_iff (𝕜 := ℝ)).mp (hreal'.2 n).1).2
  refine ⟨D, ⟨⟨g 0, hgmem 0⟩⟩, C, fun _ ↦ Submodule.isClosed_orthogonal _,
    fun d ↦ ((ℝ ∙ (d : H))ᗮ : Submodule ℝ H).convex,
    Set.mem_iInter.mpr fun d ↦ ((ℝ ∙ (d : H))ᗮ : Submodule ℝ H).zero_mem,
    hinter, huqs, hattC, x₀, x, α, hrem, ?_⟩
  rintro ⟨w, hw, htend⟩; rw [hinter, Set.mem_singleton_iff] at hw; subst hw; exact hnot0 htend

end Papers.arxiv_2312_17574
end
end
