module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
François-Marie Le Régent and Pierre Rouchon, "Heisenberg formulation of adiabatic elimination for
open quantum systems with two time-scales", arXiv:2303.17308 (v2),
https://arxiv.org/abs/2303.17308. Original paper copyright (c) 2023 François-Marie Le Régent and
Pierre Rouchon, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Analytic Power Series and Catalan Majorants

Catalan-majorant geometric coefficient bounds, real analyticity, Cauchy products, and truncation
remainder estimates for vector-valued power series supporting the asymptotic expansions in
François-Marie Le Régent and Pierre Rouchon, *Heisenberg formulation of adiabatic elimination for
open quantum systems with two time-scales* (`arXiv:2303.17308v2`).

## Main declarations

- `Papers.«arxiv-2303.17308».catalan_quadratic_bound`,
  `Papers.«arxiv-2303.17308».catalan_quadratic_bound_inhomog`: Catalan-majorant geometric bounds
  $a_n \le M K^n$ for nonnegative sequences satisfying linear-quadratic recurrences.
- `Papers.«arxiv-2303.17308».powerSeriesOfSeq`,
  `Papers.«arxiv-2303.17308».summable_norm_pow_smul_of_bound`,
  `Papers.«arxiv-2303.17308».summable_pow_smul_of_bound`,
  `Papers.«arxiv-2303.17308».analyticAt_tsum_pow_smul_of_bound`,
  `Papers.«arxiv-2303.17308».analyticAt_tsum_pow_smul_from_one_of_bound`,
  `Papers.«arxiv-2303.17308».shift_tsum_pow_smul`,
  `Papers.«arxiv-2303.17308».bilinear_tsum_pow_smul_eq`,
  `Papers.«arxiv-2303.17308».summable_norm_bilinear_cauchy`,
  `Papers.«arxiv-2303.17308».norm_tsum_pow_smul_sub_zero_le`,
  `Papers.«arxiv-2303.17308».norm_tsum_pow_smul_sub_linear_le`,
  `Papers.«arxiv-2303.17308».norm_tsum_pow_smul_sub_quad_le`: convergence, real analyticity,
  Cauchy products, and truncation error bounds for vector power series.

## Source correspondence

Supports the power-series convergence and truncation bounds in Sections 3–5 of
`main.tex` (`arXiv:2303.17308v2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_17308

/-! ### Catalan majorant and vector power-series infrastructure -/

private def catalanHalf : ℕ → ℝ
  | 0 => 1 / 2
  | n + 1 => (1 / 2) * ∑ k : Fin (n + 1), catalanHalf k.1 * catalanHalf (n - k.1)

private lemma catalanHalf_zero : catalanHalf 0 = 1 / 2 := by simp [catalanHalf]

private lemma catalanHalf_succ (n : ℕ) :
    catalanHalf (n + 1) =
      (1 / 2) * ∑ k ∈ Finset.range (n + 1), catalanHalf k * catalanHalf (n - k) := by
  rw [catalanHalf, ← Fin.sum_univ_eq_sum_range]

private lemma catalanHalf_nonneg (n : ℕ) : 0 ≤ catalanHalf n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [catalanHalf_zero]; norm_num
    | succ m =>
      rw [catalanHalf_succ]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k hk ↦ ?_)
      have hk1 : k < m + 1 := Finset.mem_range.mp hk
      exact mul_nonneg (ih k hk1) (ih (m - k) (by omega))

private lemma catalanHalf_le_four_mul_succ (n : ℕ) :
    catalanHalf n ≤ 4 * catalanHalf (n + 1) := by
  have hsingle : catalanHalf n * catalanHalf 0 ≤
      ∑ k ∈ Finset.range (n + 1), catalanHalf k * catalanHalf (n - k) := by
    have hmem : n ∈ Finset.range (n + 1) := Finset.self_mem_range_succ n
    have hle := Finset.single_le_sum (f := fun k ↦ catalanHalf k * catalanHalf (n - k))
      (fun k _ ↦ mul_nonneg (catalanHalf_nonneg k) (catalanHalf_nonneg (n - k))) hmem
    simpa using hle
  rw [catalanHalf_zero] at hsingle
  rw [catalanHalf_succ]
  linarith

private lemma sum_catalanHalf_le_one (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), catalanHalf n ≤ 1 := by
  induction N with
  | zero => simp [catalanHalf_zero]; norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ' _ (N + 1)]
    let s := Finset.range (N + 1)
    let σ := s.sigma fun n ↦ Finset.range (n + 1)
    let φ : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p ↦ (p.2, p.1 - p.2)
    have hinj : ∀ p₁ ∈ σ, ∀ p₂ ∈ σ, φ p₁ = φ p₂ → p₁ = p₂ := by
      intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_sigma.mp hp₁ with ⟨_, hk₁⟩
      rcases Finset.mem_sigma.mp hp₂ with ⟨_, hk₂⟩
      have hle₁ : p₁.2 ≤ p₁.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
      have hle₂ : p₂.2 ≤ p₂.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂)
      have hfst : p₁.2 = p₂.2 := congrArg Prod.fst heq
      have hsnd : p₁.1 - p₁.2 = p₂.1 - p₂.2 := congrArg Prod.snd heq
      rcases p₁ with ⟨a₁, b₁⟩
      rcases p₂ with ⟨a₂, b₂⟩
      dsimp at hle₁ hle₂ hfst hsnd
      have ha : a₁ = a₂ := by omega
      subst ha; subst hfst; rfl
    have hmaps : ∀ p ∈ σ, φ p ∈ s ×ˢ s := by
      intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hn, hk⟩
      have hn' : p.1 < N + 1 := Finset.mem_range.mp hn
      have hk' : p.2 < p.1 + 1 := Finset.mem_range.mp hk
      dsimp [φ]
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    have hquad : ∑ n ∈ Finset.range (N + 1),
          ∑ k ∈ Finset.range (n + 1), catalanHalf k * catalanHalf (n - k) ≤
        (∑ k ∈ s, catalanHalf k) * (∑ m ∈ s, catalanHalf m) := by
      have hsig := Finset.sum_sigma s (fun n ↦ Finset.range (n + 1))
        (fun p ↦ catalanHalf p.2 * catalanHalf (p.1 - p.2))
      rw [← hsig, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_le_sum_of_injOn φ hinj
        ((Finset.image_subset_iff (s := σ) (t := s ×ˢ s)).mpr hmaps) (fun _ _ ↦ le_rfl) ?_
      intro q _ _
      exact mul_nonneg (catalanHalf_nonneg q.1) (catalanHalf_nonneg q.2)
    have hsq : (∑ k ∈ s, catalanHalf k) * (∑ m ∈ s, catalanHalf m) ≤ 1 := by
      nlinarith [Finset.sum_nonneg fun k (_ : k ∈ s) ↦ catalanHalf_nonneg k]
    have hsucc : ∑ n ∈ Finset.range (N + 1), catalanHalf (n + 1) =
        (1 / 2) * ∑ n ∈ Finset.range (N + 1),
          ∑ k ∈ Finset.range (n + 1), catalanHalf k * catalanHalf (n - k) := by
      simp_rw [catalanHalf_succ, ← Finset.mul_sum]
    rw [catalanHalf_zero]
    linarith

private lemma catalanHalf_le_one (n : ℕ) : catalanHalf n ≤ 1 :=
  (Finset.single_le_sum (fun k _ ↦ catalanHalf_nonneg k) (Finset.self_mem_range_succ n)).trans
    (sum_catalanHalf_le_one n)

/-- **Catalan-Majorant Geometric Bound**: any nonnegative sequence satisfying a linear-quadratic
recurrence $a_{n+1} \le C_1 a_n + C_2 \sum_{k=0}^n a_k a_{n-k}$ is bounded geometrically by
$M K^n$ for some $M > 0$ and $K > 0$. -/
theorem catalan_quadratic_bound {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hrec : ∀ n, a (n + 1) ≤ C₁ * a n + C₂ * ∑ k ∈ Finset.range (n + 1), a k * a (n - k)) :
    ∃ M > 0, ∃ K > 0, ∀ n, a n ≤ M * K ^ n := by
  let M : ℝ := max (2 * a 0) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let K : ℝ := 4 * C₁ + 2 * C₂ * M + 1
  have hK_pos : 0 < K := by positivity
  have hcat : ∀ n, a n ≤ M * K ^ n * catalanHalf n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero =>
        have h0 : a 0 ≤ M * (1 / 2) := by linarith [le_max_left (2 * a 0) 1]
        simpa [catalanHalf_zero] using h0
      | succ m =>
        have hterm₁ : C₁ * a m ≤ C₁ * (M * K ^ m * catalanHalf m) :=
          mul_le_mul_of_nonneg_left (ih m (Nat.lt_succ_self m)) hC₁
        have hterm₁' : C₁ * (M * K ^ m * catalanHalf m) ≤
            (4 * C₁) * M * K ^ m * catalanHalf (m + 1) := by
          have hstep := catalanHalf_le_four_mul_succ m
          have hnonneg : 0 ≤ C₁ * M * K ^ m := by positivity
          calc C₁ * (M * K ^ m * catalanHalf m)
              = (C₁ * M * K ^ m) * catalanHalf m := by ring
            _ ≤ (C₁ * M * K ^ m) * (4 * catalanHalf (m + 1)) :=
                mul_le_mul_of_nonneg_left hstep hnonneg
            _ = (4 * C₁) * M * K ^ m * catalanHalf (m + 1) := by ring
        have hsum_le : ∑ k ∈ Finset.range (m + 1), a k * a (m - k) ≤
            M ^ 2 * K ^ m * (2 * catalanHalf (m + 1)) := by
          have hpt : ∀ k ∈ Finset.range (m + 1),
              a k * a (m - k) ≤ M ^ 2 * K ^ m * (catalanHalf k * catalanHalf (m - k)) := by
            intro k hk
            have hk1 : k < m + 1 := Finset.mem_range.mp hk
            have hle : k ≤ m := Nat.lt_succ_iff.mp hk1
            have ha_k := ih k hk1
            have ha_mk := ih (m - k) (by omega)
            have hnonneg_k : 0 ≤ M * K ^ k * catalanHalf k :=
              mul_nonneg (by positivity) (catalanHalf_nonneg k)
            have hmul := mul_le_mul ha_k ha_mk (ha0 (m - k)) hnonneg_k
            have hpow : K ^ k * K ^ (m - k) = K ^ m := by
              rw [← pow_add, Nat.add_sub_of_le hle]
            calc a k * a (m - k)
                ≤ (M * K ^ k * catalanHalf k) * (M * K ^ (m - k) * catalanHalf (m - k)) := hmul
              _ = M ^ 2 * (K ^ k * K ^ (m - k)) * (catalanHalf k * catalanHalf (m - k)) := by ring
              _ = M ^ 2 * K ^ m * (catalanHalf k * catalanHalf (m - k)) := by rw [hpow]
          have hsum1 := Finset.sum_le_sum hpt
          rw [← Finset.mul_sum] at hsum1
          have hcat_eq : ∑ k ∈ Finset.range (m + 1), catalanHalf k * catalanHalf (m - k) =
              2 * catalanHalf (m + 1) := by
            rw [catalanHalf_succ]; ring
          rwa [hcat_eq] at hsum1
        have hterm₂ : C₂ * ∑ k ∈ Finset.range (m + 1), a k * a (m - k) ≤
            (2 * C₂ * M) * M * K ^ m * catalanHalf (m + 1) := by
          calc C₂ * ∑ k ∈ Finset.range (m + 1), a k * a (m - k)
              ≤ C₂ * (M ^ 2 * K ^ m * (2 * catalanHalf (m + 1))) :=
                mul_le_mul_of_nonneg_left hsum_le hC₂
            _ = (2 * C₂ * M) * M * K ^ m * catalanHalf (m + 1) := by ring
        have hrec_m := hrec m
        have hcomb : a (m + 1) ≤ (4 * C₁ + 2 * C₂ * M) * M * K ^ m * catalanHalf (m + 1) := by
          linarith
        have hK_le : 4 * C₁ + 2 * C₂ * M ≤ K := by dsimp [K]; linarith
        have hnonneg2 : 0 ≤ M * K ^ m * catalanHalf (m + 1) :=
          mul_nonneg (by positivity) (catalanHalf_nonneg (m + 1))
        calc a (m + 1)
            ≤ (4 * C₁ + 2 * C₂ * M) * (M * K ^ m * catalanHalf (m + 1)) := by
              simpa [mul_assoc] using hcomb
          _ ≤ K * (M * K ^ m * catalanHalf (m + 1)) := mul_le_mul_of_nonneg_right hK_le hnonneg2
          _ = M * K ^ (m + 1) * catalanHalf (m + 1) := by rw [pow_succ]; ring
  refine ⟨M, hM_pos, K, hK_pos, fun n ↦ ?_⟩
  calc a n ≤ M * K ^ n * catalanHalf n := hcat n
    _ ≤ M * K ^ n * 1 := mul_le_mul_of_nonneg_left (catalanHalf_le_one n) (by positivity)
    _ = M * K ^ n := mul_one _

/-- Inhomogeneous Catalan-majorant geometric bound allowing an initial forcing constant `C₀ ≥ 0`
at `n = 0`. -/
theorem catalan_quadratic_bound_inhomog {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n)
    {C₀ C₁ C₂ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hrec : ∀ n, a (n + 1) ≤
      (if n = 0 then C₀ else 0) + C₁ * a n + C₂ * ∑ k ∈ Finset.range (n + 1), a k * a (n - k)) :
    ∃ M > 0, ∃ K > 0, ∀ n, a n ≤ M * K ^ n := by
  let b : ℕ → ℝ := fun n ↦ a n + 1
  have hb0 : ∀ n, 0 ≤ b n := fun n ↦ by positivity [ha0 n]
  have hb_rec : ∀ n, b (n + 1) ≤
      (C₀ + C₁ + 1) * b n + C₂ * ∑ k ∈ Finset.range (n + 1), b k * b (n - k) := by
    intro n
    have h1 : (if n = 0 then C₀ else 0) ≤ C₀ * b n := by
      have hbn : 1 ≤ b n := by dsimp [b]; linarith [ha0 n]
      split_ifs
      · nlinarith
      · exact mul_nonneg hC₀ (hb0 n)
    have h2 : C₁ * a n ≤ C₁ * b n := by
      dsimp [b]; nlinarith
    have h3 : ∑ k ∈ Finset.range (n + 1), a k * a (n - k) ≤
        ∑ k ∈ Finset.range (n + 1), b k * b (n - k) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      dsimp [b]
      exact mul_le_mul (by linarith [ha0 k]) (by linarith [ha0 (n - k)]) (ha0 (n - k)) (hb0 k)
    have h4 : C₂ * ∑ k ∈ Finset.range (n + 1), a k * a (n - k) ≤
        C₂ * ∑ k ∈ Finset.range (n + 1), b k * b (n - k) :=
      mul_le_mul_of_nonneg_left h3 hC₂
    have hbn : 1 ≤ b n := by dsimp [b]; linarith [ha0 n]
    have hr := hrec n
    dsimp [b] at h1 h2 h4 ⊢
    linarith
  obtain ⟨M, hM, K, hK, hbound⟩ := catalan_quadratic_bound hb0 (by positivity) hC₂ hb_rec
  exact ⟨M, hM, K, hK, fun n ↦ le_trans (by dsimp [b]; linarith) (hbound n)⟩

section PowerSeriesTools

/-- Formal power series $\sum_{n \ge 0} \epsilon^n v_n$ associated with a vector sequence
`v : ℕ → E`. -/
def powerSeriesOfSeq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : ℕ → E) :
    FormalMultilinearSeries ℝ ℝ E :=
  fun n ↦ ((ContinuousLinearMap.id ℝ ℝ).smulRight (v n)).compContinuousMultilinearMap
    (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℝ)

theorem powerSeriesOfSeq_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : ℕ → E) :
    powerSeriesOfSeq v = fun n ↦
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (v n)).compContinuousMultilinearMap
        (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℝ) := by rfl

theorem powerSeriesOfSeq_apply_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ℕ → E) (n : ℕ) (ε : ℝ) :
    powerSeriesOfSeq v n (fun _ ↦ ε) = (ε ^ n) • v n := by
  simp [powerSeriesOfSeq]

@[simp]
theorem coeff_powerSeriesOfSeq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ℕ → E) (n : ℕ) :
    (powerSeriesOfSeq v).coeff n = v n := by
  change (powerSeriesOfSeq v n) (fun _ ↦ (1 : ℝ)) = v n
  rw [powerSeriesOfSeq_apply_eq]
  simp

/-- Norm-summability of $\sum_{n \ge 0} \epsilon^n v_n$ for $|\epsilon| < K^{-1}$ under a
geometric bound $\|v_n\| \le M K^n$. -/
theorem summable_norm_pow_smul_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℕ → E} {M K : ℝ} (hK : 0 < K) (hv : ∀ n, ‖v n‖ ≤ M * K ^ n)
    {ε : ℝ} (hε : |ε| < K⁻¹) :
    Summable (fun n : ℕ ↦ ‖(ε ^ n) • v n‖) := by
  have hlt : |ε| * K < 1 := by
    calc |ε| * K < K⁻¹ * K := mul_lt_mul_of_pos_right hε hK
      _ = 1 := inv_mul_cancel₀ hK.ne'
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (by positivity) hlt).mul_left M)
  rw [norm_smul, Real.norm_eq_abs, abs_pow, mul_pow, ← mul_assoc, mul_comm M (|ε| ^ n), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hv n) (by positivity)

/-- Summability of $\sum_{n \ge 0} \epsilon^n v_n$ in a complete normed space under a geometric
coefficient bound. -/
theorem summable_pow_smul_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v : ℕ → E} {M K : ℝ} (hK : 0 < K)
    (hv : ∀ n, ‖v n‖ ≤ M * K ^ n) {ε : ℝ} (hε : |ε| < K⁻¹) :
    Summable (fun n : ℕ ↦ (ε ^ n) • v n) :=
  (summable_norm_pow_smul_of_bound hK hv hε).of_norm

/-- Real analyticity of $\epsilon \mapsto \sum_{n=0}^\infty \epsilon^n v_n$ on
$(-K^{-1}, K^{-1})$ under a geometric bound $\|v_n\| \le M K^n$. -/
theorem analyticAt_tsum_pow_smul_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v : ℕ → E} {M K : ℝ} (hK : 0 < K)
    (hv : ∀ n, ‖v n‖ ≤ M * K ^ n) {ε : ℝ} (hε : |ε| < K⁻¹) :
    AnalyticAt ℝ (fun x : ℝ ↦ ∑' n : ℕ, (x ^ n) • v n) ε := by
  let p := powerSeriesOfSeq v
  have hnorm_le : ∀ n > 0, ‖p n‖ ≤ M * K ^ n := fun n hn ↦ by
    have hcomp : p n = ((ContinuousLinearMap.id ℝ ℝ).smulRight (v n)).compContinuousMultilinearMap
        (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℝ) := rfl
    rw [hcomp]
    calc ‖((ContinuousLinearMap.id ℝ ℝ).smulRight (v n)).compContinuousMultilinearMap
          (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℝ)‖
        ≤ ‖(ContinuousLinearMap.id ℝ ℝ).smulRight (v n)‖ *
            ‖ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℝ‖ :=
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (v n)).norm_compContinuousMultilinearMap_le _
      _ ≤ ‖v n‖ * 1 :=
          mul_le_mul (by simp) (ContinuousMultilinearMap.norm_mkPiAlgebraFin_le_of_pos hn)
            (norm_nonneg _) (norm_nonneg _)
      _ = ‖v n‖ := mul_one _
      _ ≤ M * K ^ n := hv n
  obtain ⟨r, hr_gt, hr_lt⟩ := exists_between hε
  have hr_pos : 0 < r := lt_of_le_of_lt (abs_nonneg ε) hr_gt
  let r₀ : NNReal := ⟨r, hr_pos.le⟩
  have hM0 : 0 ≤ M := by simpa using (norm_nonneg (v 0)).trans (hv 0)
  have hrad_le : (r₀ : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_bound (max M ‖p 0‖) fun n ↦ ?_
    have hrK : r * K ≤ 1 := by
      calc r * K ≤ K⁻¹ * K := mul_le_mul_of_nonneg_right hr_lt.le hK.le
        _ = 1 := inv_mul_cancel₀ hK.ne'
    cases n with
    | zero => simp
    | succ m =>
      have hn : 0 < m + 1 := Nat.succ_pos m
      calc ‖p (m + 1)‖ * (r₀ : ℝ) ^ (m + 1)
          ≤ (M * K ^ (m + 1)) * r ^ (m + 1) :=
            mul_le_mul_of_nonneg_right (hnorm_le (m + 1) hn) (by positivity)
        _ = M * (r * K) ^ (m + 1) := by rw [mul_pow]; ring
        _ ≤ M * 1 ^ (m + 1) := by gcongr
        _ = M := by simp
        _ ≤ max M ‖p 0‖ := le_max_left _ _
  have hp_pos : 0 < p.radius := lt_of_lt_of_le (ENNReal.coe_pos.mpr hr_pos) hrad_le
  have hfps := p.hasFPowerSeriesOnBall hp_pos
  have hmem : ε ∈ Metric.eball (0 : ℝ) p.radius := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
    have h1 : ENNReal.ofReal |ε| < (r₀ : ENNReal) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hr_gt
    exact lt_of_lt_of_le h1 hrad_le
  have han : AnalyticAt ℝ p.sum ε := hfps.analyticAt_of_mem hmem
  refine han.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [FormalMultilinearSeries.sum]
  refine tsum_congr fun n ↦ ?_
  change (powerSeriesOfSeq v n) (fun _ ↦ x) = (x ^ n) • v n
  exact powerSeriesOfSeq_apply_eq v n x

/-- Shifting a power series by multiplication with `ε`:
$\epsilon \sum_{n \ge 0} \epsilon^n v_n = \sum_{n \ge 1} \epsilon^n v_{n-1}$. -/
theorem shift_tsum_pow_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℕ → E} {ε : ℝ} (hv : Summable (fun n : ℕ ↦ (ε ^ n) • v n)) :
    ε • (∑' n : ℕ, (ε ^ n) • v n) =
      ∑' n : ℕ, (ε ^ n) • (if n = 0 then (0 : E) else v (n - 1)) := by
  let L : E →L[ℝ] E := ε • ContinuousLinearMap.id ℝ E
  have hmap : ε • (∑' n : ℕ, (ε ^ n) • v n) = ∑' n : ℕ, (ε ^ (n + 1)) • v n := by
    have h := L.map_tsum hv
    refine h.trans (tsum_congr fun n ↦ ?_)
    simp only [L, smul_apply, ContinuousLinearMap.id_apply, smul_smul]
    rw [mul_comm ε (ε ^ n), ← pow_succ]
  have hsum : Summable (fun n : ℕ ↦ (ε ^ n) • (if n = 0 then (0 : E) else v (n - 1))) := by
    rw [← summable_nat_add_iff 1]
    simpa [pow_succ, mul_comm ε, smul_smul] using hv.const_smul ε
  rw [hmap, hsum.tsum_eq_zero_add]
  simp

/-- Real analyticity of $\epsilon \mapsto \sum_{n=1}^\infty \epsilon^n v_n$ (zero constant term)
on $(-K^{-1}, K^{-1})$ under $\|v_n\| \le M K^n$. -/
theorem analyticAt_tsum_pow_smul_from_one_of_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {v : ℕ → E} {M K : ℝ} (hK : 0 < K)
    (hv : ∀ n, ‖v n‖ ≤ M * K ^ n) {ε : ℝ} (hε : |ε| < K⁻¹) :
    AnalyticAt ℝ (fun x : ℝ ↦ ∑' n : ℕ, (x ^ n) • (if n = 0 then (0 : E) else v n)) ε := by
  let w : ℕ → E := fun n ↦ v (n + 1)
  have hw : ∀ n, ‖w n‖ ≤ (M * K) * K ^ n := fun n ↦ by
    have hvn := hv (n + 1)
    rw [pow_succ'] at hvn
    calc ‖w n‖ = ‖v (n + 1)‖ := rfl
      _ ≤ M * (K * K ^ n) := hvn
      _ = M * K * K ^ n := (mul_assoc M K (K ^ n)).symm
  let g : ℝ → E := fun x ↦ x • ∑' n : ℕ, (x ^ n) • w n
  have han : AnalyticAt ℝ g ε :=
    (analyticAt_id (𝕜 := ℝ) (z := ε)).smul (analyticAt_tsum_pow_smul_of_bound hK hw hε)
  refine han.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [g]
  by_cases hsum : Summable (fun n : ℕ ↦ (x ^ n) • w n)
  · rw [shift_tsum_pow_smul hsum]
    refine tsum_congr fun n ↦ ?_
    cases n <;> simp [w]
  · have hns2 : ¬ Summable (fun n : ℕ ↦ (x ^ n) • (if n = 0 then (0 : E) else v n)) := by
      intro hsum2
      apply hsum
      have hshift := (summable_nat_add_iff 1).2 hsum2
      have hx0 : x ≠ 0 := by
        rintro rfl
        apply hsum
        exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp at hn; simp [hn]
      have hdiv := hshift.const_smul x⁻¹
      refine hdiv.congr fun n ↦ ?_
      simp [w, pow_succ', smul_smul, hx0]
    rw [tsum_eq_zero_of_not_summable hsum, smul_zero, tsum_eq_zero_of_not_summable hns2]

private def antidiagSigmaEquiv : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ where
  toFun p := (p.2.1, p.1 - p.2.1)
  invFun q := ⟨q.1 + q.2, ⟨q.1, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
  left_inv p := by
    rcases p with ⟨n, ⟨k, hk⟩⟩
    ext
    · dsimp; omega
    · simp [Fin.heq_ext_iff, Nat.add_sub_of_le (Nat.lt_succ_iff.mp hk)]
  right_inv q := by
    rcases q with ⟨a, b⟩
    ext <;> simp

/-- Cauchy product for two norm-summable vector power series under any continuous `ℝ`-bilinear map
$B : E_1 \to E_2 \to E_3$. -/
theorem bilinear_tsum_pow_smul_eq {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [CompleteSpace E₃]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] E₃) {f : ℕ → E₁} {g : ℕ → E₂} {ε : ℝ}
    (hf : Summable (fun n : ℕ ↦ ‖(ε ^ n) • f n‖))
    (hg : Summable (fun n : ℕ ↦ ‖(ε ^ n) • g n‖)) :
    B (∑' n : ℕ, (ε ^ n) • f n) (∑' m : ℕ, (ε ^ m) • g m) =
      ∑' n : ℕ, (ε ^ n) • ∑ r ∈ Finset.range (n + 1), B (f r) (g (n - r)) := by
  let F : ℕ × ℕ → E₃ := fun q ↦ (ε ^ (q.1 + q.2)) • B (f q.1) (g q.2)
  have hF_norm : Summable (fun q : ℕ × ℕ ↦ ‖F q‖) := by
    have hmul : Summable (fun q : ℕ × ℕ ↦ ‖B‖ * ‖(ε ^ q.1) • f q.1‖ * ‖(ε ^ q.2) • g q.2‖) := by
      simpa [mul_assoc] using (hf.mul_of_nonneg hg (fun _ ↦ norm_nonneg _)
        (fun _ ↦ norm_nonneg _)).mul_left ‖B‖
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) hmul
    have h1 : F q = B ((ε ^ q.1) • f q.1) ((ε ^ q.2) • g q.2) := by
      simp [F, pow_add, smul_smul, mul_comm (ε ^ q.1)]
    rw [h1]
    exact (B.le_opNorm₂ ((ε ^ q.1) • f q.1) ((ε ^ q.2) • g q.2)).trans_eq (by ring)
  have hF_sum : Summable F := hF_norm.of_norm
  have hstep1 : B (∑' n : ℕ, (ε ^ n) • f n) (∑' m : ℕ, (ε ^ m) • g m) =
      ∑' n : ℕ, ∑' m : ℕ, F (n, m) := by
    have h1 := (B.flip (∑' m : ℕ, (ε ^ m) • g m)).map_tsum hf.of_norm
    have hflip : B (∑' n : ℕ, (ε ^ n) • f n) (∑' m : ℕ, (ε ^ m) • g m) =
        (B.flip (∑' m : ℕ, (ε ^ m) • g m)) (∑' n : ℕ, (ε ^ n) • f n) := rfl
    rw [hflip, h1]
    refine tsum_congr fun n ↦ ?_
    change B ((ε ^ n) • f n) (∑' m : ℕ, (ε ^ m) • g m) = ∑' m : ℕ, F (n, m)
    rw [(B ((ε ^ n) • f n)).map_tsum hg.of_norm]
    refine tsum_congr fun m ↦ ?_
    simp [F, pow_add, smul_smul, mul_comm (ε ^ n)]
  have hstep2 : (∑' n : ℕ, ∑' m : ℕ, F (n, m)) = ∑' q : ℕ × ℕ, F q :=
    (hF_sum.tsum_prod).symm
  have hF_sigma : Summable (F ∘ antidiagSigmaEquiv) :=
    (Equiv.summable_iff antidiagSigmaEquiv).mpr hF_sum
  have hstep3 : (∑' q : ℕ × ℕ, F q) =
      ∑' n : ℕ, ∑ k : Fin (n + 1), F (k.1, n - k.1) := by
    rw [← Equiv.tsum_eq antidiagSigmaEquiv F]
    refine (hF_sigma.tsum_sigma' fun _ ↦ Summable.of_finite).trans (tsum_congr fun n ↦ ?_)
    exact tsum_fintype _
  rw [hstep1, hstep2, hstep3]
  refine tsum_congr fun n ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range]
  have hfin : ∑ k : Fin (n + 1), F (k.1, n - k.1) =
      ∑ k : Fin (n + 1), (ε ^ n) • B (f k.1) (g (n - k.1)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : k.1 + (n - k.1) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.mp k.2)
    simp [F, hk]
  rw [hfin, ← Finset.smul_sum]

/-- Norm-summability of the Cauchy product coefficients under a continuous bilinear map. -/
theorem summable_norm_bilinear_cauchy {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] E₃) {f : ℕ → E₁} {g : ℕ → E₂} {ε : ℝ}
    (hf : Summable (fun n : ℕ ↦ ‖(ε ^ n) • f n‖))
    (hg : Summable (fun n : ℕ ↦ ‖(ε ^ n) • g n‖)) :
    Summable (fun n : ℕ ↦ ‖(ε ^ n) • ∑ r ∈ Finset.range (n + 1), B (f r) (g (n - r))‖) := by
  let F : ℕ × ℕ → E₃ := fun q ↦ (ε ^ (q.1 + q.2)) • B (f q.1) (g q.2)
  have hF_norm : Summable (fun q : ℕ × ℕ ↦ ‖F q‖) := by
    have hmul : Summable (fun q : ℕ × ℕ ↦ ‖B‖ * ‖(ε ^ q.1) • f q.1‖ * ‖(ε ^ q.2) • g q.2‖) := by
      simpa [mul_assoc] using (hf.mul_of_nonneg hg (fun _ ↦ norm_nonneg _)
        (fun _ ↦ norm_nonneg _)).mul_left ‖B‖
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) hmul
    have h1 : F q = B ((ε ^ q.1) • f q.1) ((ε ^ q.2) • g q.2) := by
      simp [F, pow_add, smul_smul, mul_comm (ε ^ q.1)]
    rw [h1]
    exact (B.le_opNorm₂ ((ε ^ q.1) • f q.1) ((ε ^ q.2) • g q.2)).trans_eq (by ring)
  have hsigma : Summable (fun p : Σ n : ℕ, Fin (n + 1) ↦ ‖F (antidiagSigmaEquiv p)‖) :=
    (Equiv.summable_iff antidiagSigmaEquiv).mpr hF_norm
  have hsig_sum : Summable (fun n : ℕ ↦ ∑ k : Fin (n + 1), ‖F (k.1, n - k.1)‖) :=
    hsigma.sigma.congr fun n ↦ tsum_fintype _
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsig_sum
  rw [← Fin.sum_univ_eq_sum_range, Finset.smul_sum]
  refine (norm_sum_le _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : k.1 + (n - k.1) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.mp k.2)
  simp [F, hk]

private lemma norm_tsum_pow_smul_drop_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℕ → E} {M K : ℝ} (hK : 0 < K)
    (hv : ∀ n, ‖v n‖ ≤ M * K ^ n) {ε : ℝ} (hε : |ε| ≤ (2 * K)⁻¹) (d : ℕ) :
    ‖∑' n : ℕ, (ε ^ (n + d)) • v (n + d)‖ ≤ 2 * M * K ^ d * |ε| ^ d := by
  have hM : 0 ≤ M := by simpa using (norm_nonneg (v 0)).trans (hv 0)
  have hε_lt : |ε| < K⁻¹ :=
    lt_of_le_of_lt hε (inv_strictAnti₀ (by positivity) (by linarith))
  have hnorm := summable_norm_pow_smul_of_bound hK hv hε_lt
  have hshift_norm : Summable (fun n : ℕ ↦ ‖(ε ^ (n + d)) • v (n + d)‖) :=
    (summable_nat_add_iff d).mpr hnorm
  have hmaj : Summable (fun n : ℕ ↦ M * K ^ d * |ε| ^ d * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_two).mul_left (M * K ^ d * |ε| ^ d)
  have hle : ∑' n : ℕ, ‖(ε ^ (n + d)) • v (n + d)‖ ≤
      ∑' n : ℕ, M * K ^ d * |ε| ^ d * (1 / 2 : ℝ) ^ n := by
    refine hshift_norm.tsum_le_tsum (fun n ↦ ?_) hmaj
    have hεK : |ε| * K ≤ 1 / 2 := by
      calc |ε| * K ≤ (2 * K)⁻¹ * K := mul_le_mul_of_nonneg_right hε hK.le
        _ = 1 / 2 := by field_simp
    rw [norm_smul, Real.norm_eq_abs, abs_pow]
    calc |ε| ^ (n + d) * ‖v (n + d)‖
        ≤ |ε| ^ (n + d) * (M * K ^ (n + d)) :=
          mul_le_mul_of_nonneg_left (hv (n + d)) (by positivity)
      _ = M * K ^ d * |ε| ^ d * (|ε| * K) ^ n := by
          rw [pow_add |ε| n d, pow_add K n d]; ring
      _ ≤ M * K ^ d * |ε| ^ d * (1 / 2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hεK n) (by positivity)
  refine (norm_tsum_le_tsum_norm hshift_norm).trans (hle.trans_eq ?_)
  rw [tsum_mul_left, tsum_geometric_two]
  ring

/-- First-order remainder bound $\left\|\sum_{n=0}^\infty \epsilon^n v_n - v_0\right\| \le
2 M K |\epsilon|$ for $|\epsilon| \le (2 K)^{-1}$. -/
theorem norm_tsum_pow_smul_sub_zero_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v : ℕ → E} {M K : ℝ} (hK : 0 < K)
    (hv : ∀ n, ‖v n‖ ≤ M * K ^ n) {ε : ℝ} (hε : |ε| ≤ (2 * K)⁻¹) :
    ‖(∑' n : ℕ, (ε ^ n) • v n) - v 0‖ ≤ 2 * M * K * |ε| := by
  have hε_lt : |ε| < K⁻¹ :=
    lt_of_le_of_lt hε (inv_strictAnti₀ (by positivity) (by linarith))
  have hsum : Summable (fun n : ℕ ↦ (ε ^ n) • v n) := summable_pow_smul_of_bound hK hv hε_lt
  rw [hsum.tsum_eq_zero_add]
  simp only [pow_zero, one_smul, add_sub_cancel_left]
  simpa using norm_tsum_pow_smul_drop_le hK hv hε 1

/-- Second-order remainder bound
$\left\|\sum_{n=0}^\infty \epsilon^n v_n - (v_0 + \epsilon v_1)\right\| \le 2 M K^2 \epsilon^2$
for $|\epsilon| \le (2 K)^{-1}$. -/
theorem norm_tsum_pow_smul_sub_linear_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v : ℕ → E} {M K : ℝ} (hK : 0 < K)
    (hv : ∀ n, ‖v n‖ ≤ M * K ^ n) {ε : ℝ} (hε : |ε| ≤ (2 * K)⁻¹) :
    ‖(∑' n : ℕ, (ε ^ n) • v n) - (v 0 + ε • v 1)‖ ≤ 2 * M * K ^ 2 * ε ^ 2 := by
  have hε_lt : |ε| < K⁻¹ :=
    lt_of_le_of_lt hε (inv_strictAnti₀ (by positivity) (by linarith))
  have hsum : Summable (fun n : ℕ ↦ (ε ^ n) • v n) := summable_pow_smul_of_bound hK hv hε_lt
  have hsum1 : Summable (fun n : ℕ ↦ (ε ^ (n + 1)) • v (n + 1)) :=
    (summable_nat_add_iff 1).mpr hsum
  rw [hsum.tsum_eq_zero_add, hsum1.tsum_eq_zero_add]
  simp only [pow_zero, one_smul, zero_add, pow_one, ← add_assoc, add_sub_cancel_left]
  simpa [sq_abs] using norm_tsum_pow_smul_drop_le hK hv hε 2

/-- Third-order remainder bound
$\left\|\sum_{n=0}^\infty \epsilon^n v_n - (v_0 + \epsilon v_1 + \epsilon^2 v_2)\right\| \le
2 M K^3 |\epsilon|^3$ for $|\epsilon| \le (2 K)^{-1}$. -/
theorem norm_tsum_pow_smul_sub_quad_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v : ℕ → E} {M K : ℝ} (hK : 0 < K)
    (hv : ∀ n, ‖v n‖ ≤ M * K ^ n) {ε : ℝ} (hε : |ε| ≤ (2 * K)⁻¹) :
    ‖(∑' n : ℕ, (ε ^ n) • v n) - (v 0 + ε • v 1 + (ε ^ 2) • v 2)‖ ≤
      2 * M * K ^ 3 * |ε| ^ 3 := by
  have hε_lt : |ε| < K⁻¹ :=
    lt_of_le_of_lt hε (inv_strictAnti₀ (by positivity) (by linarith))
  have hsum : Summable (fun n : ℕ ↦ (ε ^ n) • v n) := summable_pow_smul_of_bound hK hv hε_lt
  have hsum1 : Summable (fun n : ℕ ↦ (ε ^ (n + 1)) • v (n + 1)) :=
    (summable_nat_add_iff 1).mpr hsum
  have hsum2 : Summable (fun n : ℕ ↦ (ε ^ (n + 2)) • v (n + 2)) :=
    (summable_nat_add_iff 2).mpr hsum
  rw [hsum.tsum_eq_zero_add, hsum1.tsum_eq_zero_add, hsum2.tsum_eq_zero_add]
  simp only [pow_zero, one_smul, zero_add, pow_one, ← add_assoc, add_sub_cancel_left]
  exact norm_tsum_pow_smul_drop_le hK hv hε 3

end PowerSeriesTools

end Papers.arxiv_2303_17308
