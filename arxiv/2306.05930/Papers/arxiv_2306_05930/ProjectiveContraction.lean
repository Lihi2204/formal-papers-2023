module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alaa Ibrahim, Bruno Salvy, "Positivity
   certificates for linear recurrences", arXiv:2306.05930, https://arxiv.org/abs/2306.05930.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_05930.Defs
public import Papers.arxiv_2306_05930.SpectralReduction

import Mathlib.Algebra.Algebra.Spectrum.Quasispectrum
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Projective Möbius Contraction for Perturbed Matrix Products

Constructs a finite-sum adapted contracting norm for matrices with spectral radius `< 1` and
proves projective convergence of block-perturbed matrix products converging to `diag(1, B')`,
providing the core analytic engine for Friedland's convergence theorem (`thm:Friedland`,
`main.tex:243-249`).

## Main results

- `Papers.arxiv_2306_05930.moebius_contraction_limit`
-/

public section

namespace Papers.arxiv_2306_05930

open scoped BigOperators
open Filter Matrix Polynomial Topology

/-! ### 1. Adapted Contracting Norm -/

/-- A finite-sum norm on `Fin m → ℂ` strictly contracted by a matrix `B`. -/
private structure ContractingNorm {m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ) where
  ν : (Fin m → ℂ) → ℝ
  K : ℝ
  γ : ℝ
  hK : 1 ≤ K
  hγ_pos : 0 < γ
  hγ_lt : γ < 1
  nn : ∀ x, 0 ≤ ν x
  norm_le : ∀ x, ‖x‖ ≤ ν x
  le_mul_norm : ∀ x, ν x ≤ K * ‖x‖
  add_le : ∀ x y, ν (x + y) ≤ ν x + ν y
  smul_eq : ∀ (c : ℂ) (x : Fin m → ℂ), ν (c • x) = ‖c‖ * ν x
  contract : ∀ x, ν (B *ᵥ x) ≤ γ * ν x

private theorem ContractingNorm.zero {m : ℕ} {B : Matrix (Fin m) (Fin m) ℂ}
    (N : ContractingNorm B) : N.ν 0 = 0 := by
  simpa using N.smul_eq 0 0

private theorem ContractingNorm.neg {m : ℕ} {B : Matrix (Fin m) (Fin m) ℂ}
    (N : ContractingNorm B) (x : Fin m → ℂ) : N.ν (-x) = N.ν x := by
  have h : -x = (-1 : ℂ) • x := by simp
  rw [h, N.smul_eq, norm_neg, norm_one, one_mul]

/-- Auxiliary finite-sum adapted norm on `Fin m → ℂ` strictly contracted by any matrix `B'` whose
complex eigenvalues all satisfy `‖μ‖ < 1`. -/
private theorem exists_contractingNorm {m : ℕ} (B' : Matrix (Fin m) (Fin m) ℂ)
    (hspec : ∀ μ : ℂ, B'.charpoly.IsRoot μ → ‖μ‖ < 1) :
    Nonempty (ContractingNorm B') := by
  let _ : NormedRing (Matrix (Fin m) (Fin m) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix (Fin m) (Fin m) ℂ) := Matrix.linftyOpNormedAlgebra
  let roots := B'.charpoly.roots
  let ρ₀ : ℝ := if h : roots.toFinset.Nonempty then
    roots.toFinset.sup' h (fun μ ↦ ‖μ‖) else 0
  have hρ₀_nn : 0 ≤ ρ₀ := by
    dsimp only [ρ₀]
    split_ifs with h
    · obtain ⟨μ, hμ⟩ := h
      exact (norm_nonneg μ).trans (Finset.le_sup' (fun μ ↦ ‖μ‖) hμ)
    · exact le_rfl
  have hρ₀_lt : ρ₀ < 1 := by
    dsimp only [ρ₀]
    split_ifs with h
    · rw [Finset.sup'_lt_iff]
      intro μ hμ
      exact hspec μ ((Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp
        (Multiset.mem_toFinset.mp hμ))
    · exact zero_lt_one
  have hg_le : gelfandRadius B' ≤ ρ₀ := by
    have hsr : spectralRadius ℂ B' ≤ ENNReal.ofReal ρ₀ := by
      rw [spectralRadius]
      refine iSup₂_le fun μ hμ ↦ ?_
      rw [quasispectrum_eq_spectrum_union_zero] at hμ
      rcases hμ with hμ_spec | hμ0
      · have hroot := isRoot_charpoly_of_mem_spectrum B' hμ_spec
        have hmem : μ ∈ roots.toFinset :=
          Multiset.mem_toFinset.mpr
            ((Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr hroot)
        have hne : roots.toFinset.Nonempty := ⟨μ, hmem⟩
        have hle : ‖μ‖ ≤ ρ₀ := by
          simp only [ρ₀, hne, ↓reduceDIte]
          exact Finset.le_sup' (fun z ↦ ‖z‖) hmem
        have hcoe : (‖μ‖₊ : ENNReal) = ENNReal.ofReal ‖μ‖ := by
          rw [ENNReal.ofReal]
          exact congrArg ENNReal.ofNNReal Real.toNNReal_coe.symm
        rw [hcoe]
        exact ENNReal.ofReal_le_ofReal hle
      · rw [Set.mem_singleton_iff.mp hμ0, nnNorm_zero, ENNReal.coe_zero]
        exact bot_le
    rw [spectrum.spectralRadius_eq_gelfandRadius] at hsr
    exact (ENNReal.ofReal_le_ofReal_iff hρ₀_nn).mp hsr
  let θ : ℝ := (ρ₀ + 1) / 2
  let γ : ℝ := (θ + 1) / 2
  have hθ_gt : gelfandRadius B' < θ := lt_of_le_of_lt hg_le (by dsimp only [θ]; linarith)
  have hθ_nn : 0 ≤ θ := by dsimp only [θ]; linarith
  have hγ_pos : 0 < γ := by dsimp only [γ, θ]; linarith
  have hγ_lt : γ < 1 := by dsimp only [γ, θ]; linarith
  have hθ_lt_γ : θ < γ := by dsimp only [γ, θ]; linarith
  obtain ⟨C, hC, hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt B' hθ_gt
  have hratio_tend : Tendsto (fun N : ℕ ↦ C * (θ / γ) ^ N) atTop (𝓝 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hθ_nn (le_of_lt hγ_pos))
      ((div_lt_one hγ_pos).mpr hθ_lt_γ)
    simpa using h1.const_mul C
  have hev := hratio_tend.eventually (gt_mem_nhds zero_lt_one)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  let N : ℕ := N₀ + 1
  have hN_pos : 0 < N := Nat.succ_pos N₀
  have hCN : C * (θ / γ) ^ N ≤ 1 := le_of_lt (hN₀ N (Nat.le_succ N₀))
  let ν : (Fin m → ℂ) → ℝ := fun x ↦ ∑ k ∈ Finset.range N, γ⁻¹ ^ k * ‖(B' ^ k) *ᵥ x‖
  let M : ℝ := max 1 (∑ k ∈ Finset.range N, γ⁻¹ ^ k * ‖B' ^ k‖)
  have hmulVec_le : ∀ (A : Matrix (Fin m) (Fin m) ℂ) (x : Fin m → ℂ), ‖A *ᵥ x‖ ≤ ‖A‖ * ‖x‖ :=
    fun A x ↦ Matrix.linfty_opNorm_mulVec A x
  refine ⟨⟨ν, M, γ, le_max_left _ _, hγ_pos, hγ_lt, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x
    exact Finset.sum_nonneg fun k _ ↦ by positivity
  · intro x
    have h0 : 0 ∈ Finset.range N := Finset.mem_range.mpr hN_pos
    have hle := Finset.single_le_sum (f := fun k ↦ γ⁻¹ ^ k * ‖(B' ^ k) *ᵥ x‖)
      (fun k _ ↦ by positivity) h0
    simpa only [pow_zero, one_mul, Matrix.one_mulVec] using hle
  · intro x
    calc ν x ≤ ∑ k ∈ Finset.range N, γ⁻¹ ^ k * (‖B' ^ k‖ * ‖x‖) :=
          Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (hmulVec_le (B' ^ k) x) (by positivity)
      _ = (∑ k ∈ Finset.range N, γ⁻¹ ^ k * ‖B' ^ k‖) * ‖x‖ := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ M * ‖x‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x)
  · intro x y
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [Matrix.mulVec_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
  · intro c x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mulVec_smul, norm_smul]
    ring
  · intro x
    have hshift : ν (B' *ᵥ x) =
        γ * (∑ k ∈ Finset.range N, γ⁻¹ ^ (k + 1) * ‖(B' ^ (k + 1)) *ᵥ x‖) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mulVec_mulVec, ← pow_succ, pow_succ' (γ⁻¹) k]
      field_simp [ne_of_gt hγ_pos]
    have htele : ∑ k ∈ Finset.range N, γ⁻¹ ^ (k + 1) * ‖(B' ^ (k + 1)) *ᵥ x‖ + ‖x‖ =
        ν x + γ⁻¹ ^ N * ‖(B' ^ N) *ᵥ x‖ := by
      have h1 := Finset.sum_range_succ' (fun k ↦ γ⁻¹ ^ k * ‖(B' ^ k) *ᵥ x‖) N
      have h2 := Finset.sum_range_succ (fun k ↦ γ⁻¹ ^ k * ‖(B' ^ k) *ᵥ x‖) N
      simp only [pow_zero, one_mul, Matrix.one_mulVec] at h1
      linarith
    have htail : γ⁻¹ ^ N * ‖(B' ^ N) *ᵥ x‖ ≤ ‖x‖ := by
      have hpow_eq : γ⁻¹ ^ N * (C * θ ^ N * ‖x‖) = (C * (θ / γ) ^ N) * ‖x‖ := by
        rw [div_eq_mul_inv, mul_pow]
        ring
      calc γ⁻¹ ^ N * ‖(B' ^ N) *ᵥ x‖
          ≤ γ⁻¹ ^ N * (‖B' ^ N‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left (hmulVec_le (B' ^ N) x) (by positivity)
        _ ≤ γ⁻¹ ^ N * (C * θ ^ N * ‖x‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hpow N) (norm_nonneg x)) (by positivity)
        _ = (C * (θ / γ) ^ N) * ‖x‖ := hpow_eq
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hCN (norm_nonneg x)
        _ = ‖x‖ := one_mul _
    rw [hshift]
    nlinarith

/-! ### 2. Elementary Contraction Sequence & Single-Step Möbius Estimates -/

/-- Elementary contraction sequence lemma: if `0 ≤ u_n`, `u_{n+1} ≤ q * u_n + δ_n` with `0 ≤ q < 1`
and `δ_n → 0`, then `u_n → 0`. -/
private theorem tendsto_zero_of_contraction_rec {u δ : ℕ → ℝ} {q : ℝ}
    (hu : ∀ n, 0 ≤ u n) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hrec : ∀ n, u (n + 1) ≤ q * u n + δ n)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hδ) (ε * (1 - q) / 2) (by positivity)
  have hbound : ∀ k : ℕ, u (K + k) ≤ q ^ k * u K + ε / 2 := by
    intro k
    induction k with
    | zero =>
      simp only [add_zero, pow_zero, one_mul]
      linarith
    | succ k ih =>
      have hδk : δ (K + k) < ε * (1 - q) / 2 := by
        have h := hK (K + k) (Nat.le_add_right K k)
        rw [Real.dist_eq, sub_zero] at h
        exact lt_of_le_of_lt (le_abs_self _) h
      calc u (K + (k + 1)) = u ((K + k) + 1) := by rw [add_assoc]
        _ ≤ q * u (K + k) + δ (K + k) := hrec (K + k)
        _ ≤ q * (q ^ k * u K + ε / 2) + ε * (1 - q) / 2 := by
            nlinarith [mul_le_mul_of_nonneg_left ih hq0]
        _ = q ^ (k + 1) * u K + ε / 2 := by rw [pow_succ']; ring
  have hpow_tend : Tendsto (fun k : ℕ ↦ q ^ k * u K) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (u K)
  obtain ⟨L, hL⟩ := (Metric.tendsto_atTop.mp hpow_tend) (ε / 2) (by positivity)
  refine ⟨K + L, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu n)]
  have h1 : q ^ (n - K) * u K < ε / 2 := by
    have h := hL (n - K) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hq0 _) (hu K))] at h
    exact h
  have h2 := hbound (n - K)
  rw [show K + (n - K) = n by omega] at h2
  linarith

/-- Projective Möbius fractional-linear step `r ↦ (a + b ⬝ᵥ r)⁻¹ • (c + D *ᵥ r)`. -/
private noncomputable def moebiusStep {m : ℕ} (a : ℂ) (b c : Fin m → ℂ)
    (D : Matrix (Fin m) (Fin m) ℂ) (r : Fin m → ℂ) : Fin m → ℂ :=
  (a + b ⬝ᵥ r)⁻¹ • (c + D *ᵥ r)

private theorem dotProduct_norm_le {m : ℕ} {ε : ℝ} (hε : 0 < ε)
    {v r : Fin m → ℂ} (hv : ‖v‖ < ε) :
    ‖v ⬝ᵥ r‖ ≤ (m : ℝ) * ε * ‖r‖ := by
  have hsum : ‖v ⬝ᵥ r‖ ≤ ∑ i : Fin m, ‖v i * r i‖ := by
    simp only [dotProduct]
    exact norm_sum_le _ _
  calc ‖v ⬝ᵥ r‖ ≤ ∑ i : Fin m, ‖v i * r i‖ := hsum
    _ ≤ ∑ _i : Fin m, ε * ‖r‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_mul]
        exact mul_le_mul (le_of_lt ((norm_le_pi_norm v i).trans_lt hv))
          (norm_le_pi_norm r i) (norm_nonneg _) (le_of_lt hε)
    _ = (m : ℝ) * ε * ‖r‖ := by simp [mul_assoc]

private theorem mulVec_norm_le_of_entry_lt {m : ℕ} {ε : ℝ} (hε : 0 < ε)
    {E : Matrix (Fin m) (Fin m) ℂ} (hE : ∀ i j, ‖E i j‖ < ε) (x : Fin m → ℂ) :
    ‖E *ᵥ x‖ ≤ (m : ℝ) * ε * ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have hsum : ‖(E *ᵥ x) i‖ ≤ ∑ j : Fin m, ‖E i j * x j‖ := by
    simp only [Matrix.mulVec, dotProduct]
    exact norm_sum_le _ _
  calc ‖(E *ᵥ x) i‖ ≤ ∑ j : Fin m, ‖E i j * x j‖ := hsum
    _ ≤ ∑ _j : Fin m, ε * ‖x‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_mul]
        exact mul_le_mul (le_of_lt (hE i j)) (norm_le_pi_norm x j)
          (norm_nonneg _) (le_of_lt hε)
    _ = (m : ℝ) * ε * ‖x‖ := by simp [mul_assoc]

/-- Unified single-step contraction estimates for `moebiusStep a b c D` around a matrix `B` with
adapted contracting norm `N`, used identically for forward columns `(M n)` and transposed rows
`(M n)ᵀ`. -/
private theorem moebiusStep_estimates {m : ℕ} {B : Matrix (Fin m) (Fin m) ℂ}
    (N : ContractingNorm B) {γ K ε : ℝ}
    (hγ_ge : N.γ ≤ γ) (hγ_lt : γ < 1) (hK_ge : N.K ≤ K)
    (hε_pos : 0 < ε) (hε_le8 : ε ≤ 1 / 8)
    (hε_bound : ε * (K * (m + 1 : ℝ) + 1) ≤ (1 - γ) / 8)
    {a : ℂ} {b c : Fin m → ℂ} {D : Matrix (Fin m) (Fin m) ℂ}
    (ha : ‖a - 1‖ < ε) (hb : ‖b‖ < ε) (hc : ‖c‖ < ε)
    (hD : ∀ i j, ‖D i j - B i j‖ < ε) :
    (∀ r, N.ν r ≤ 1 →
      1 / 2 ≤ ‖a + b ⬝ᵥ r‖ ∧
      ‖a + b ⬝ᵥ r - 1‖ ≤ 1 / 4 ∧
      N.ν (moebiusStep a b c D r) ≤ 1 ∧
      N.ν (moebiusStep a b c D r) ≤ ((γ + 3) / 4) * N.ν r + 2 * N.ν c) ∧
    (∀ r₁ r₂, N.ν r₁ ≤ 1 → N.ν r₂ ≤ 1 →
      N.ν (moebiusStep a b c D r₁ - moebiusStep a b c D r₂) ≤
        ((γ + 3) / 4) * N.ν (r₁ - r₂)) := by
  have hK_ge1 : 1 ≤ K := N.hK.trans hK_ge
  have hK_pos : 0 < K := by linarith
  have hγ_pos : 0 < γ := lt_of_lt_of_le N.hγ_pos hγ_ge
  have hε_le_g : ε ≤ (1 - γ) / 8 := by
    have h1 : (1 : ℝ) ≤ K * (m + 1 : ℝ) + 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
    calc ε = ε * 1 := (mul_one ε).symm
      _ ≤ ε * (K * (m + 1 : ℝ) + 1) := mul_le_mul_of_nonneg_left h1 (le_of_lt hε_pos)
      _ ≤ (1 - γ) / 8 := hε_bound
  have hmε : (m : ℝ) * ε ≤ (1 - γ) / 8 := by
    have h1 : (m : ℝ) ≤ K * (m + 1 : ℝ) + 1 := by nlinarith
    exact (mul_comm (m : ℝ) ε ▸ mul_le_mul_of_nonneg_left h1 (le_of_lt hε_pos)).trans hε_bound
  have hKε : K * ε ≤ (1 - γ) / 8 := by
    have h1 : K ≤ K * (m + 1 : ℝ) + 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
    exact (mul_comm K ε ▸ mul_le_mul_of_nonneg_left h1 (le_of_lt hε_pos)).trans hε_bound
  have hKmε : K * ((m : ℝ) * ε) ≤ (1 - γ) / 8 := by
    have h1 : K * (m : ℝ) ≤ K * (m + 1 : ℝ) + 1 := by nlinarith
    calc K * ((m : ℝ) * ε) = ε * (K * (m : ℝ)) := by ring
      _ ≤ ε * (K * (m + 1 : ℝ) + 1) := mul_le_mul_of_nonneg_left h1 (le_of_lt hε_pos)
      _ ≤ (1 - γ) / 8 := hε_bound
  have hD_act : ∀ x : Fin m → ℂ, N.ν (D *ᵥ x) ≤ (γ + (1 - γ) / 8) * N.ν x := by
    intro x
    have hsplit : D *ᵥ x = B *ᵥ x + (D - B) *ᵥ x := by rw [Matrix.sub_mulVec]; abel
    have hmat := mulVec_norm_le_of_entry_lt hε_pos hD x
    rw [hsplit]
    calc N.ν (B *ᵥ x + (D - B) *ᵥ x)
        ≤ N.ν (B *ᵥ x) + N.ν ((D - B) *ᵥ x) := N.add_le _ _
      _ ≤ N.γ * N.ν x + N.K * ‖(D - B) *ᵥ x‖ := add_le_add (N.contract x) (N.le_mul_norm _)
      _ ≤ γ * N.ν x + K * ((m : ℝ) * ε * ‖x‖) :=
          add_le_add (mul_le_mul_of_nonneg_right hγ_ge (N.nn x))
            (mul_le_mul hK_ge hmat (norm_nonneg _) (le_of_lt hK_pos))
      _ ≤ γ * N.ν x + ((1 - γ) / 8) * N.ν x := by
          refine add_le_add le_rfl ?_
          calc K * ((m : ℝ) * ε * ‖x‖) = (K * ((m : ℝ) * ε)) * ‖x‖ := by ring
            _ ≤ ((1 - γ) / 8) * N.ν x :=
                mul_le_mul hKmε (N.norm_le x) (norm_nonneg _) (by linarith)
      _ = (γ + (1 - γ) / 8) * N.ν x := by ring
  have hbr_le : ∀ x : Fin m → ℂ, ‖b ⬝ᵥ x‖ ≤ ((1 - γ) / 8) * N.ν x := by
    intro x
    exact (dotProduct_norm_le hε_pos hb).trans
      (mul_le_mul hmε (N.norm_le x) (norm_nonneg _) (by linarith))
  have hcn_le : N.ν c ≤ (1 - γ) / 8 :=
    (N.le_mul_norm c).trans
      ((mul_le_mul hK_ge (le_of_lt hc) (norm_nonneg _) (le_of_lt hK_pos)).trans hKε)
  have hden_bounds : ∀ r, N.ν r ≤ 1 →
      ‖a + b ⬝ᵥ r - 1‖ ≤ (1 - γ) / 4 ∧ ‖a + b ⬝ᵥ r - 1‖ ≤ 1 / 4 ∧
      1 - (1 - γ) / 4 ≤ ‖a + b ⬝ᵥ r‖ ∧ 1 / 2 ≤ ‖a + b ⬝ᵥ r‖ := by
    intro r hr
    have hbr : ‖b ⬝ᵥ r‖ ≤ (1 - γ) / 8 := by
      calc ‖b ⬝ᵥ r‖ ≤ ((1 - γ) / 8) * N.ν r := hbr_le r
        _ ≤ ((1 - γ) / 8) * 1 := mul_le_mul_of_nonneg_left hr (by linarith)
        _ = (1 - γ) / 8 := mul_one _
    have hdiff_g : ‖a + b ⬝ᵥ r - 1‖ ≤ (1 - γ) / 4 := by
      calc ‖a + b ⬝ᵥ r - 1‖ = ‖(a - 1) + b ⬝ᵥ r‖ := by ring_nf
        _ ≤ ‖a - 1‖ + ‖b ⬝ᵥ r‖ := norm_add_le _ _
        _ ≤ (1 - γ) / 8 + (1 - γ) / 8 := add_le_add ((le_of_lt ha).trans hε_le_g) hbr
        _ = (1 - γ) / 4 := by ring
    have hdiff_4 : ‖a + b ⬝ᵥ r - 1‖ ≤ 1 / 4 := by linarith
    have htri := norm_sub_norm_le (1 : ℂ) (a + b ⬝ᵥ r)
    rw [norm_one, norm_sub_rev] at htri
    exact ⟨hdiff_g, hdiff_4, by linarith, by linarith⟩
  have hself : ∀ r, N.ν r ≤ 1 → N.ν (moebiusStep a b c D r) ≤ 1 := by
    intro r hr
    obtain ⟨_, _, hden_ge, hden_half⟩ := hden_bounds r hr
    have hden_pos : 0 < ‖a + b ⬝ᵥ r‖ := by linarith
    rw [moebiusStep, N.smul_eq, norm_inv]
    calc ‖a + b ⬝ᵥ r‖⁻¹ * N.ν (c + D *ᵥ r)
        ≤ ‖a + b ⬝ᵥ r‖⁻¹ * (N.ν c + N.ν (D *ᵥ r)) :=
          mul_le_mul_of_nonneg_left (N.add_le _ _) (by positivity)
      _ ≤ ‖a + b ⬝ᵥ r‖⁻¹ * ((1 - γ) / 8 + (γ + (1 - γ) / 8) * 1) := by
          refine mul_le_mul_of_nonneg_left (add_le_add hcn_le ?_) (by positivity)
          exact (hD_act r).trans (mul_le_mul_of_nonneg_left hr (by linarith))
      _ ≤ 1 := by rw [inv_mul_le_iff₀ hden_pos, mul_one]; linarith
  refine ⟨fun r hr ↦ ?_, fun r₁ r₂ hr₁ hr₂ ↦ ?_⟩
  · obtain ⟨_, hdiff_4, hden_ge, hden_half⟩ := hden_bounds r hr
    have hden_pos : 0 < ‖a + b ⬝ᵥ r‖ := by linarith
    refine ⟨hden_half, hdiff_4, hself r hr, ?_⟩
    rw [moebiusStep, N.smul_eq, norm_inv]
    have hinv2 : ‖a + b ⬝ᵥ r‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hden_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hq_step : ‖a + b ⬝ᵥ r‖⁻¹ * (γ + (1 - γ) / 8) ≤ (γ + 3) / 4 := by
      rw [inv_mul_le_iff₀ hden_pos]
      have hpoly : γ + (1 - γ) / 8 ≤ (1 - (1 - γ) / 4) * ((γ + 3) / 4) := by
        have : (1 - (1 - γ) / 4) * ((γ + 3) / 4) - (γ + (1 - γ) / 8) =
            (1 - γ) * (7 - γ) / 16 := by ring
        nlinarith
      exact hpoly.trans (mul_le_mul_of_nonneg_right hden_ge (show 0 ≤ (γ + 3) / 4 by linarith))
    calc ‖a + b ⬝ᵥ r‖⁻¹ * N.ν (c + D *ᵥ r)
        ≤ ‖a + b ⬝ᵥ r‖⁻¹ * (N.ν c + (γ + (1 - γ) / 8) * N.ν r) :=
          mul_le_mul_of_nonneg_left ((N.add_le _ _).trans (add_le_add le_rfl (hD_act r)))
            (by positivity)
      _ = ‖a + b ⬝ᵥ r‖⁻¹ * (γ + (1 - γ) / 8) * N.ν r + ‖a + b ⬝ᵥ r‖⁻¹ * N.ν c := by ring
      _ ≤ ((γ + 3) / 4) * N.ν r + 2 * N.ν c :=
          add_le_add (mul_le_mul_of_nonneg_right hq_step (N.nn r))
            (mul_le_mul_of_nonneg_right hinv2 (N.nn c))
  · obtain ⟨_, _, hden_ge₁, hden_half₁⟩ := hden_bounds r₁ hr₁
    obtain ⟨_, _, _, hden_half₂⟩ := hden_bounds r₂ hr₂
    set d₁ := a + b ⬝ᵥ r₁
    set d₂ := a + b ⬝ᵥ r₂
    have hd₁_pos : 0 < ‖d₁‖ := by linarith
    have hd₁_ne : d₁ ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hd₁_pos)
    have hd₂_ne : d₂ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hf₂ : N.ν (moebiusStep a b c D r₂) ≤ 1 := hself r₂ hr₂
    have hdiff_eq : moebiusStep a b c D r₁ - moebiusStep a b c D r₂ =
        d₁⁻¹ • (D *ᵥ (r₁ - r₂) + (-(b ⬝ᵥ (r₁ - r₂))) • moebiusStep a b c D r₂) := by
      have h1 : d₁ • moebiusStep a b c D r₁ = c + D *ᵥ r₁ := by
        simp only [moebiusStep, smul_smul, mul_inv_cancel₀ hd₁_ne, one_smul, d₁]
      have h2 : d₂ • moebiusStep a b c D r₂ = c + D *ᵥ r₂ := by
        simp only [moebiusStep, smul_smul, mul_inv_cancel₀ hd₂_ne, one_smul, d₂]
      have hdd : d₁ - d₂ = b ⬝ᵥ (r₁ - r₂) := by simp only [d₁, d₂, dotProduct_sub]; ring
      have h3 : d₁ • (moebiusStep a b c D r₁ - moebiusStep a b c D r₂) =
          D *ᵥ (r₁ - r₂) + (-(b ⬝ᵥ (r₁ - r₂))) • moebiusStep a b c D r₂ := by
        calc d₁ • (moebiusStep a b c D r₁ - moebiusStep a b c D r₂)
            = d₁ • moebiusStep a b c D r₁ - d₁ • moebiusStep a b c D r₂ := smul_sub _ _ _
          _ = (c + D *ᵥ r₁) - (d₂ • moebiusStep a b c D r₂ +
                (d₁ - d₂) • moebiusStep a b c D r₂) := by
              rw [h1, ← add_smul, add_sub_cancel]
          _ = (c + D *ᵥ r₁) - ((c + D *ᵥ r₂) +
                (b ⬝ᵥ (r₁ - r₂)) • moebiusStep a b c D r₂) := by rw [h2, hdd]
          _ = (D *ᵥ r₁ - D *ᵥ r₂) - (b ⬝ᵥ (r₁ - r₂)) • moebiusStep a b c D r₂ := by abel
          _ = D *ᵥ (r₁ - r₂) + (-(b ⬝ᵥ (r₁ - r₂))) • moebiusStep a b c D r₂ := by
              rw [Matrix.mulVec_sub, neg_smul, sub_eq_add_neg]
      calc moebiusStep a b c D r₁ - moebiusStep a b c D r₂
          = d₁⁻¹ • (d₁ • (moebiusStep a b c D r₁ - moebiusStep a b c D r₂)) := by
            rw [smul_smul, inv_mul_cancel₀ hd₁_ne, one_smul]
        _ = d₁⁻¹ • (D *ᵥ (r₁ - r₂) + (-(b ⬝ᵥ (r₁ - r₂))) • moebiusStep a b c D r₂) := by rw [h3]
    rw [hdiff_eq, N.smul_eq, norm_inv]
    have hnum : N.ν (D *ᵥ (r₁ - r₂) + (-(b ⬝ᵥ (r₁ - r₂))) • moebiusStep a b c D r₂) ≤
        (γ + (1 - γ) / 4) * N.ν (r₁ - r₂) := by
      calc N.ν (D *ᵥ (r₁ - r₂) + (-(b ⬝ᵥ (r₁ - r₂))) • moebiusStep a b c D r₂)
          ≤ N.ν (D *ᵥ (r₁ - r₂)) + N.ν ((-(b ⬝ᵥ (r₁ - r₂))) • moebiusStep a b c D r₂) :=
            N.add_le _ _
        _ = N.ν (D *ᵥ (r₁ - r₂)) + ‖b ⬝ᵥ (r₁ - r₂)‖ * N.ν (moebiusStep a b c D r₂) := by
            rw [N.smul_eq, norm_neg]
        _ ≤ (γ + (1 - γ) / 8) * N.ν (r₁ - r₂) + ((1 - γ) / 8) * N.ν (r₁ - r₂) * 1 :=
            add_le_add (hD_act _) (mul_le_mul (hbr_le _) hf₂ (N.nn _)
              (mul_nonneg (by linarith) (N.nn _)))
        _ = (γ + (1 - γ) / 4) * N.ν (r₁ - r₂) := by ring
    calc ‖d₁‖⁻¹ * N.ν (D *ᵥ (r₁ - r₂) + (-(b ⬝ᵥ (r₁ - r₂))) • moebiusStep a b c D r₂)
        ≤ ‖d₁‖⁻¹ * ((γ + (1 - γ) / 4) * N.ν (r₁ - r₂)) :=
          mul_le_mul_of_nonneg_left hnum (by positivity)
      _ ≤ ((γ + 3) / 4) * N.ν (r₁ - r₂) := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (N.nn _)
          rw [inv_mul_le_iff₀ hd₁_pos]
          have hpoly : γ + (1 - γ) / 4 ≤ (1 - (1 - γ) / 4) * ((γ + 3) / 4) := by
            have : (1 - (1 - γ) / 4) * ((γ + 3) / 4) - (γ + (1 - γ) / 4) =
                (1 - γ) * (5 - γ) / 16 := by ring
            nlinarith
          exact hpoly.trans
            (mul_le_mul_of_nonneg_right hden_ge₁ (show 0 ≤ (γ + 3) / 4 by linarith))

/-! ### 3. Block Action Identities -/

private theorem block_mulVec_cons {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (z₀ : ℂ) (r : Fin m → ℂ) :
    M *ᵥ Fin.cons z₀ (z₀ • r) =
      Fin.cons (z₀ * (M 0 0 + (fun j ↦ M 0 j.succ) ⬝ᵥ r))
        (z₀ • ((fun i ↦ M i.succ 0) + (Matrix.of fun i j ↦ M i.succ j.succ) *ᵥ r)) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Pi.smul_apply, smul_eq_mul]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ ↦ by ring
  · intro i'
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Pi.smul_apply, smul_eq_mul, Pi.add_apply, Matrix.of_apply]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ ↦ by ring

private theorem moebiusStep_real_im {m : ℕ} {a : ℂ} {b c : Fin m → ℂ}
    {D : Matrix (Fin m) (Fin m) ℂ} {r : Fin m → ℂ}
    (ha : a.im = 0) (hb : ∀ j, (b j).im = 0) (hc : ∀ i, (c i).im = 0)
    (hD : ∀ i j, (D i j).im = 0) (hr : ∀ i, (r i).im = 0) :
    (a + b ⬝ᵥ r).im = 0 ∧ ∀ i, (moebiusStep a b c D r i).im = 0 := by
  have hd : (a + b ⬝ᵥ r).im = 0 := by
    simp only [Complex.add_im, ha, zero_add, dotProduct, Complex.im_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [Complex.mul_im, hb j, hr j]
  refine ⟨hd, fun i ↦ ?_⟩
  have hnum : (c i + (D *ᵥ r) i).im = 0 := by
    simp only [Complex.add_im, hc i, zero_add, Matrix.mulVec, dotProduct, Complex.im_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [Complex.mul_im, hD i j, hr j]
  have hinv : (a + b ⬝ᵥ r)⁻¹.im = 0 := by simp [Complex.inv_im, hd]
  simp [moebiusStep, Complex.mul_im, hinv, hnum]

/-! ### 4. Projective Möbius Contraction Limit Theorem -/

/-- Core projective contraction engine for block-perturbed matrix products converging to
`diag(1, B')` with `ρ(B') < 1`. Also preserves realness and positivity of the `(0, 0)` pivot when
all matrices `M n` have real entries. -/
theorem moebius_contraction_limit {m : ℕ}
    (M : ℕ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (B' : Matrix (Fin m) (Fin m) ℂ)
    (hspec : ∀ μ : ℂ, B'.charpoly.IsRoot μ → ‖μ‖ < 1)
    (hlim : Tendsto M atTop (𝓝 (Matrix.of fun i j : Fin (m + 1) ↦
      Fin.cases (Fin.cases (1 : ℂ) (fun _ ↦ 0) j)
        (fun i' ↦ Fin.cases 0 (fun j' ↦ B' i' j') j) i))) :
    ∃ (N₀ : ℕ) (s_inf : Fin m → ℂ),
      (∀ n, matStepProd M N₀ (n + 1) 0 0 ≠ 0) ∧
      ((∀ n i j, (M n i j).im = 0) →
        (∀ n, 0 < (matStepProd M N₀ (n + 1) 0 0).re ∧
          (matStepProd M N₀ (n + 1) 0 0).im = 0) ∧
        (∀ i, (s_inf i).im = 0)) ∧
      Tendsto (fun n ↦ (matStepProd M N₀ (n + 1) 0 0)⁻¹ • matStepProd M N₀ (n + 1)) atTop
        (𝓝 (Matrix.vecMulVec (Pi.single 0 1) (Fin.cons 1 s_inf))) := by
  obtain ⟨N₁⟩ := exists_contractingNorm B' hspec
  have hspecT : ∀ μ : ℂ, B'ᵀ.charpoly.IsRoot μ → ‖μ‖ < 1 := fun μ hμ ↦
    hspec μ (by rwa [Matrix.charpoly_transpose] at hμ)
  obtain ⟨N₂⟩ := exists_contractingNorm B'ᵀ hspecT
  let γ : ℝ := max N₁.γ N₂.γ
  have hγ_lt : γ < 1 := max_lt N₁.hγ_lt N₂.hγ_lt
  have hγ_pos : 0 < γ := lt_of_lt_of_le N₁.hγ_pos (le_max_left _ _)
  let K : ℝ := max N₁.K N₂.K
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (N₁.hK.trans (le_max_left _ _))
  let qT : ℝ := (γ + 3) / 4
  have hqT_pos : 0 < qT := by dsimp only [qT]; linarith
  have hqT_lt : qT < 1 := by dsimp only [qT]; linarith
  -- Block projections of `M n`.
  let a : ℕ → ℂ := fun n ↦ M n 0 0
  let b : ℕ → Fin m → ℂ := fun n j ↦ M n 0 j.succ
  let c : ℕ → Fin m → ℂ := fun n i ↦ M n i.succ 0
  let D : ℕ → Matrix (Fin m) (Fin m) ℂ := fun n ↦ Matrix.of fun i j ↦ M n i.succ j.succ
  have ha_tend : Tendsto a atTop (𝓝 1) := by
    have h : Tendsto (fun n ↦ M n 0 0) atTop (𝓝 _) :=
      ((continuous_apply_apply (0 : Fin (m + 1)) (0 : Fin (m + 1))).tendsto _).comp hlim
    simpa [a] using h
  have hb_tend : Tendsto b atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro j
    have h : Tendsto (fun n ↦ M n 0 j.succ) atTop (𝓝 _) :=
      ((continuous_apply_apply (0 : Fin (m + 1)) j.succ).tendsto _).comp hlim
    simpa [b] using h
  have hc_tend : Tendsto c atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro i
    have h : Tendsto (fun n ↦ M n i.succ 0) atTop (𝓝 _) :=
      ((continuous_apply_apply i.succ (0 : Fin (m + 1))).tendsto _).comp hlim
    simpa [c] using h
  have hD_entry : ∀ i j : Fin m, Tendsto (fun n ↦ D n i j) atTop (𝓝 (B' i j)) := by
    intro i j
    have h : Tendsto (fun n ↦ M n i.succ j.succ) atTop (𝓝 _) :=
      ((continuous_apply_apply i.succ j.succ).tendsto _).comp hlim
    simpa [D] using h
  -- Small perturbation radius `ε > 0` and tail index `N₀`.
  let ε : ℝ := min (1 / 8) ((1 - γ) / (8 * (K * (m + 1 : ℝ) + 1)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (sub_pos.mpr hγ_lt) (by positivity))
  have hε_le8 : ε ≤ 1 / 8 := min_le_left _ _
  have hε_bound : ε * (K * (m + 1 : ℝ) + 1) ≤ (1 - γ) / 8 := by
    have h1 : ε ≤ (1 - γ) / (8 * (K * (m + 1 : ℝ) + 1)) := min_le_right _ _
    have hden : 0 < K * (m + 1 : ℝ) + 1 := by positivity
    calc ε * (K * (m + 1 : ℝ) + 1)
        ≤ (1 - γ) / (8 * (K * (m + 1 : ℝ) + 1)) * (K * (m + 1 : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt hden)
      _ = (1 - γ) / 8 := by field_simp [ne_of_gt hden]
  have hev_a : ∀ᶠ n in atTop, ‖a n - 1‖ < ε := by
    simpa [Metric.tendsto_atTop, dist_eq_norm] using (Metric.tendsto_atTop.mp ha_tend) ε hε_pos
  have hev_b : ∀ᶠ n in atTop, ‖b n‖ < ε := by
    simpa [Metric.tendsto_atTop, dist_eq_norm] using (Metric.tendsto_atTop.mp hb_tend) ε hε_pos
  have hev_c : ∀ᶠ n in atTop, ‖c n‖ < ε := by
    simpa [Metric.tendsto_atTop, dist_eq_norm] using (Metric.tendsto_atTop.mp hc_tend) ε hε_pos
  have hev_D : ∀ᶠ n in atTop, ∀ i j : Fin m, ‖D n i j - B' i j‖ < ε := by
    refine Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ ?_
    simpa [Metric.tendsto_atTop, dist_eq_norm] using
      (Metric.tendsto_atTop.mp (hD_entry i j)) ε hε_pos
  have hev_all := hev_a.and (hev_b.and (hev_c.and hev_D))
  rw [Filter.eventually_atTop] at hev_all
  obtain ⟨N₀, hN₀⟩ := hev_all
  -- Forward (`f`) and transposed (`g`) Möbius maps, via `moebiusStep_estimates`.
  let f : ℕ → (Fin m → ℂ) → Fin m → ℂ := fun n ↦ moebiusStep (a n) (b n) (c n) (D n)
  let g : ℕ → (Fin m → ℂ) → Fin m → ℂ := fun n ↦ moebiusStep (a n) (c n) (b n) (D n)ᵀ
  have hf_est : ∀ n ≥ N₀, ∀ r, N₁.ν r ≤ 1 →
      1 / 2 ≤ ‖a n + b n ⬝ᵥ r‖ ∧ ‖a n + b n ⬝ᵥ r - 1‖ ≤ 1 / 4 ∧
      N₁.ν (f n r) ≤ 1 ∧ N₁.ν (f n r) ≤ qT * N₁.ν r + 2 * N₁.ν (c n) := by
    intro n hn
    obtain ⟨ha_n, hb_n, hc_n, hD_n⟩ := hN₀ n hn
    exact (moebiusStep_estimates N₁ (le_max_left _ _) hγ_lt (le_max_left _ _)
      hε_pos hε_le8 hε_bound ha_n hb_n hc_n hD_n).1
  have hg_est : ∀ n ≥ N₀,
      (∀ s, N₂.ν s ≤ 1 → 1 / 2 ≤ ‖a n + c n ⬝ᵥ s‖ ∧ N₂.ν (g n s) ≤ 1) ∧
      (∀ s₁ s₂, N₂.ν s₁ ≤ 1 → N₂.ν s₂ ≤ 1 → N₂.ν (g n s₁ - g n s₂) ≤ qT * N₂.ν (s₁ - s₂)) := by
    intro n hn
    obtain ⟨ha_n, hb_n, hc_n, hD_n⟩ := hN₀ n hn
    have hDT : ∀ i j, ‖(D n)ᵀ i j - B'ᵀ i j‖ < ε := fun i j ↦ hD_n j i
    have h := moebiusStep_estimates N₂ (le_max_right _ _) hγ_lt (le_max_right _ _)
      hε_pos hε_le8 hε_bound ha_n hc_n hb_n hDT
    exact ⟨fun s hs ↦ ⟨(h.1 s hs).1, (h.1 s hs).2.2.1⟩, h.2⟩
  -- Right-nested sequence `sSeq n = (g N₀ ∘ ⋯ ∘ g (N₀ + n)) 0` is Cauchy, converging to `s_inf`.
  let gComp : ℕ → ℕ → (Fin m → ℂ) → (Fin m → ℂ) := fun k len ↦
    Nat.recOn len id fun j prev ↦ prev ∘ g (k + j)
  have hgComp_self : ∀ k ≥ N₀, ∀ len s, N₂.ν s ≤ 1 → N₂.ν (gComp k len s) ≤ 1 := by
    intro k hk len
    induction len with
    | zero => intro s hs; exact hs
    | succ j ih => intro s hs; exact ih _ ((hg_est (k + j) (by omega)).1 s hs).2
  have hgComp_lip : ∀ k ≥ N₀, ∀ len s₁ s₂, N₂.ν s₁ ≤ 1 → N₂.ν s₂ ≤ 1 →
      N₂.ν (gComp k len s₁ - gComp k len s₂) ≤ qT ^ len * N₂.ν (s₁ - s₂) := by
    intro k hk len
    induction len with
    | zero => intro s₁ s₂ _ _; simp [gComp]
    | succ j ih =>
      intro s₁ s₂ hs₁ hs₂
      have h1 := ih _ _ ((hg_est (k + j) (by omega)).1 s₁ hs₁).2
        ((hg_est (k + j) (by omega)).1 s₂ hs₂).2
      have h2 := (hg_est (k + j) (by omega)).2 s₁ s₂ hs₁ hs₂
      calc N₂.ν (gComp k (j + 1) s₁ - gComp k (j + 1) s₂)
          ≤ qT ^ j * N₂.ν (g (k + j) s₁ - g (k + j) s₂) := h1
        _ ≤ qT ^ j * (qT * N₂.ν (s₁ - s₂)) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = qT ^ (j + 1) * N₂.ν (s₁ - s₂) := by rw [pow_succ]; ring
  have hν1_0 : N₁.ν 0 ≤ 1 := by rw [N₁.zero]; exact zero_le_one
  have hν2_0 : N₂.ν 0 ≤ 1 := by rw [N₂.zero]; exact zero_le_one
  let sSeq : ℕ → Fin m → ℂ := fun n ↦ gComp N₀ (n + 1) 0
  have hsSeq_cauchy : CauchySeq sSeq := by
    refine cauchySeq_of_le_geometric qT 1 hqT_lt fun n ↦ ?_
    rw [dist_eq_norm]
    have hg0 : N₂.ν (g (N₀ + (n + 1)) 0) ≤ 1 := ((hg_est _ (by omega)).1 0 hν2_0).2
    calc ‖sSeq n - sSeq (n + 1)‖
        ≤ N₂.ν (sSeq n - sSeq (n + 1)) := N₂.norm_le _
      _ ≤ qT ^ (n + 1) * N₂.ν (0 - g (N₀ + (n + 1)) 0) :=
          hgComp_lip N₀ le_rfl (n + 1) 0 _ hν2_0 hg0
      _ = qT ^ (n + 1) * N₂.ν (g (N₀ + (n + 1)) 0) := by rw [zero_sub, N₂.neg]
      _ ≤ 1 * qT ^ n := by
          have hqle : qT ^ (n + 1) ≤ qT ^ n := by
            rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) (le_of_lt hqT_lt)
          nlinarith [pow_nonneg (le_of_lt hqT_pos) (n + 1)]
  obtain ⟨s_inf, hs_tend⟩ := cauchySeq_tendsto_of_complete hsSeq_cauchy
  -- Forward iteration `rIter r₀ n → 0` for any `N₁.ν r₀ ≤ 1`.
  let rIter : (Fin m → ℂ) → ℕ → Fin m → ℂ := fun r₀ n ↦
    Nat.recOn n r₀ fun k prev ↦ f (N₀ + k) prev
  have hrIter_self : ∀ r₀, N₁.ν r₀ ≤ 1 → ∀ n, N₁.ν (rIter r₀ n) ≤ 1 := by
    intro r₀ hr₀ n
    induction n with
    | zero => exact hr₀
    | succ k ih => exact (hf_est (N₀ + k) (by omega) _ ih).2.2.1
  have hrIter_tend_zero : ∀ r₀, N₁.ν r₀ ≤ 1 → Tendsto (rIter r₀) atTop (𝓝 0) := by
    intro r₀ hr₀
    refine squeeze_zero_norm (fun n ↦ N₁.norm_le (rIter r₀ n)) ?_
    refine tendsto_zero_of_contraction_rec (fun n ↦ N₁.nn _) (le_of_lt hqT_pos) hqT_lt
      (fun n ↦ (hf_est (N₀ + n) (by omega) _ (hrIter_self r₀ hr₀ n)).2.2.2) ?_
    have hc_shift : Tendsto (fun n ↦ ‖c (N₀ + n)‖) atTop (𝓝 0) := by
      have h := (hc_tend.comp (tendsto_add_atTop_nat N₀)).norm
      simp only [Function.comp_def, norm_zero] at h
      exact h.congr fun n ↦ by rw [Nat.add_comm]
    refine squeeze_zero (g := fun n ↦ 2 * N₁.K * ‖c (N₀ + n)‖)
      (fun n ↦ by linarith [N₁.nn (c (N₀ + n))])
      (fun n ↦ by linarith [N₁.le_mul_norm (c (N₀ + n))])
      (by simpa [mul_assoc] using hc_shift.const_mul (2 * N₁.K))
  -- Column action formula for `matStepProd M N₀ n *ᵥ Fin.cons 1 r₀`.
  have hprod_col : ∀ r₀, N₁.ν r₀ ≤ 1 → ∀ n : ℕ,
      ∃ z₀ : ℂ, z₀ ≠ 0 ∧
        ((∀ k i j, (M k i j).im = 0) → (∀ i, (r₀ i).im = 0) →
          0 < z₀.re ∧ z₀.im = 0 ∧ ∀ i, (rIter r₀ n i).im = 0) ∧
        matStepProd M N₀ n *ᵥ Fin.cons 1 r₀ = Fin.cons z₀ (z₀ • rIter r₀ n) := by
    intro r₀ hr₀ n
    induction n with
    | zero =>
      exact ⟨1, one_ne_zero, fun _ hr0im ↦ ⟨zero_lt_one, rfl, hr0im⟩, by simp [rIter]⟩
    | succ n ih =>
      obtain ⟨z₀, hz₀_ne, hz₀_real, hvec⟩ := ih
      obtain ⟨hden, hsub1, _, _⟩ := hf_est (N₀ + n) (by omega) _ (hrIter_self r₀ hr₀ n)
      set wfac := a (N₀ + n) + b (N₀ + n) ⬝ᵥ rIter r₀ n
      have hw_ne : wfac ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      refine ⟨z₀ * wfac, mul_ne_zero hz₀_ne hw_ne, ?_, ?_⟩
      · intro hreal hr0im
        obtain ⟨hz_re, hz_im, hrn_im⟩ := hz₀_real hreal hr0im
        obtain ⟨hw_im, hstep_im⟩ := moebiusStep_real_im (hreal _ 0 0) (fun j ↦ hreal _ 0 j.succ)
          (fun i ↦ hreal _ i.succ 0) (fun i j ↦ hreal _ i.succ j.succ) hrn_im
        have hw_im' : wfac.im = 0 := hw_im
        have hre_sub : |wfac.re - 1| ≤ 1 / 4 :=
          (show |wfac.re - 1| ≤ ‖wfac - 1‖ by
            simpa [Complex.sub_re] using Complex.abs_re_le_norm (wfac - 1)).trans hsub1
        have hw_re : 0 < wfac.re := by linarith [(abs_le.mp hre_sub).1]
        exact ⟨by simp only [Complex.mul_re, hz_im, hw_im', mul_zero, sub_zero]
                  exact mul_pos hz_re hw_re,
          by simp [Complex.mul_im, hz_im, hw_im'], hstep_im⟩
      · rw [matStepProd_succ, ← Matrix.mulVec_mulVec, hvec, block_mulVec_cons]
        have hstep_eq : rIter r₀ (n + 1) = wfac⁻¹ • (c (N₀ + n) + D (N₀ + n) *ᵥ rIter r₀ n) := rfl
        have hhead : M (N₀ + n) 0 0 + (fun j ↦ M (N₀ + n) 0 j.succ) ⬝ᵥ rIter r₀ n = wfac := rfl
        have htail : (fun i ↦ M (N₀ + n) i.succ 0) +
            (Matrix.of fun i j ↦ M (N₀ + n) i.succ j.succ) *ᵥ rIter r₀ n =
            c (N₀ + n) + D (N₀ + n) *ᵥ rIter r₀ n := rfl
        rw [hhead, htail, hstep_eq, smul_smul, mul_assoc, mul_inv_cancel₀ hw_ne, mul_one]
  -- Row action formula for `(matStepProd M k len)ᵀ *ᵥ Fin.cons 1 s`.
  have hprod_row : ∀ k ≥ N₀, ∀ len s, N₂.ν s ≤ 1 →
      ∃ w₀ : ℂ, w₀ ≠ 0 ∧
        (matStepProd M k len)ᵀ *ᵥ Fin.cons 1 s = Fin.cons w₀ (w₀ • gComp k len s) := by
    intro k hk len
    induction len with
    | zero => intro s _; exact ⟨1, one_ne_zero, by simp [gComp]⟩
    | succ j ih =>
      intro s hs
      obtain ⟨hden, hgs⟩ := (hg_est (k + j) (by omega)).1 s hs
      set dfac := a (k + j) + c (k + j) ⬝ᵥ s
      have hd_ne : dfac ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      obtain ⟨w₀', hw₀'_ne, hvec'⟩ := ih (g (k + j) s) hgs
      refine ⟨dfac * w₀', mul_ne_zero hd_ne hw₀'_ne, ?_⟩
      have h1 : (M (k + j))ᵀ *ᵥ Fin.cons 1 s = dfac • Fin.cons 1 (g (k + j) s) := by
        have hact := block_mulVec_cons (M (k + j))ᵀ 1 s
        simp only [one_smul, one_mul, Matrix.transpose_apply] at hact
        rw [hact]
        ext i
        refine Fin.cases (by simp [dfac, a, c]) (fun i' ↦ ?_) i
        simp only [Fin.cons_succ, Pi.smul_apply, smul_eq_mul, g, moebiusStep, dfac, a, b, c, D]
        have hDtr : (Matrix.of fun r s_1 : Fin m ↦ M (k + j) s_1.succ r.succ) = (D (k + j))ᵀ := by
          ext r s_1; rfl
        rw [hDtr, ← mul_assoc, mul_inv_cancel₀ hd_ne, one_mul]
      rw [matStepProd_succ, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul,
        hvec']
      ext i
      refine Fin.cases (by simp) (fun i' ↦ by simp [gComp, mul_assoc]) i
  -- Realness of `s_inf` when `M` is real.
  have hsSeq_real : (∀ k i j, (M k i j).im = 0) → ∀ i, (s_inf i).im = 0 := by
    intro hreal
    have hgComp_im : ∀ k len s, (∀ i, (s i).im = 0) → ∀ i, (gComp k len s i).im = 0 := by
      intro k len
      induction len with
      | zero => intro s hs; exact hs
      | succ j ih =>
        intro s hs
        exact ih _ (moebiusStep_real_im (hreal _ 0 0) (fun j' ↦ hreal _ j'.succ 0)
          (fun i' ↦ hreal _ 0 i'.succ) (fun i' j' ↦ hreal _ j'.succ i'.succ) hs).2
    intro i
    have htend_im : Tendsto (fun n ↦ (sSeq n i).im) atTop (𝓝 (s_inf i).im) :=
      (Complex.continuous_im.tendsto (s_inf i)).comp ((tendsto_pi_nhds.mp hs_tend) i)
    have hconst : (fun n ↦ (sSeq n i).im) = fun _ ↦ (0 : ℝ) := by
      ext n; exact hgComp_im N₀ (n + 1) 0 (fun _ ↦ rfl) i
    rw [hconst] at htend_im
    exact tendsto_nhds_unique htend_im tendsto_const_nhds
  -- Extract column-0 pivot, first row, and full entrywise convergence.
  have hcons0 : (Fin.cons (α := fun _ ↦ ℂ) (1 : ℂ) (0 : Fin m → ℂ)) = Pi.single 0 1 := by
    ext k; refine Fin.cases (by simp) (fun _ ↦ by simp) k
  have hR00_spec : ∀ n : ℕ,
      matStepProd M N₀ (n + 1) 0 0 ≠ 0 ∧
      ((∀ k i j, (M k i j).im = 0) →
        0 < (matStepProd M N₀ (n + 1) 0 0).re ∧ (matStepProd M N₀ (n + 1) 0 0).im = 0) ∧
      (∀ i : Fin m, (matStepProd M N₀ (n + 1) 0 0)⁻¹ * matStepProd M N₀ (n + 1) i.succ 0 =
        rIter 0 (n + 1) i) := by
    intro n
    obtain ⟨z₀, hz₀_ne, hz₀_real, hvec⟩ := hprod_col 0 hν1_0 (n + 1)
    have h0 : matStepProd M N₀ (n + 1) 0 0 = z₀ := by
      have := congrFun hvec 0
      rw [hcons0, Matrix.mulVec_single] at this
      simpa using this
    refine ⟨h0 ▸ hz₀_ne, fun hreal ↦ ?_, fun i ↦ ?_⟩
    · rw [h0]
      obtain ⟨hre, him, _⟩ := hz₀_real hreal (fun _ ↦ rfl)
      exact ⟨hre, him⟩
    · have hi : matStepProd M N₀ (n + 1) i.succ 0 = z₀ * rIter 0 (n + 1) i := by
        have h1 := congrFun hvec i.succ
        rw [hcons0, Matrix.mulVec_single] at h1
        simpa using h1
      rw [h0, hi, ← mul_assoc, inv_mul_cancel₀ hz₀_ne, one_mul]
  have hrow0_eq : ∀ (n : ℕ) (j : Fin m),
      (matStepProd M N₀ (n + 1) 0 0)⁻¹ * matStepProd M N₀ (n + 1) 0 j.succ = sSeq n j := by
    intro n j
    obtain ⟨w₀, hw₀_ne, hvec⟩ := hprod_row N₀ le_rfl (n + 1) 0 hν2_0
    have h0 : matStepProd M N₀ (n + 1) 0 0 = w₀ := by
      have h1 := congrFun hvec 0
      rw [hcons0, Matrix.mulVec_single] at h1
      simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
        Matrix.col_apply, Matrix.transpose_apply, Fin.cons_zero, mul_one] at h1
      exact h1
    have hj : matStepProd M N₀ (n + 1) 0 j.succ = w₀ * sSeq n j := by
      have h1 := congrFun hvec j.succ
      rw [hcons0, Matrix.mulVec_single] at h1
      simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
        Matrix.col_apply, Matrix.transpose_apply, Fin.cons_succ, smul_eq_mul, mul_one] at h1
      exact h1
    rw [h0, hj, ← mul_assoc, inv_mul_cancel₀ hw₀_ne, one_mul]
  refine ⟨N₀, s_inf, fun n ↦ (hR00_spec n).1,
    fun hreal ↦ ⟨fun n ↦ (hR00_spec n).2.1 hreal, hsSeq_real hreal⟩, ?_⟩
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  refine Fin.cases ?_ ?_ i
  · refine Fin.cases ?_ ?_ j
    · simp only [Matrix.vecMulVec_apply, Pi.single_eq_same, Fin.cons_zero, mul_one]
      have hconst : (fun n ↦ (matStepProd M N₀ (n + 1) 0 0)⁻¹ * matStepProd M N₀ (n + 1) 0 0) =
          fun _ ↦ (1 : ℂ) := by
        ext n; exact inv_mul_cancel₀ (hR00_spec n).1
      rw [hconst]
      exact tendsto_const_nhds
    · intro j'
      simp only [Matrix.vecMulVec_apply, Pi.single_eq_same, Fin.cons_succ, one_mul]
      simp_rw [hrow0_eq _ j']
      exact (tendsto_pi_nhds.mp hs_tend) j'
  · intro i'
    refine Fin.cases ?_ ?_ j
    · simp only [Matrix.vecMulVec_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero i'),
        Fin.cons_zero, zero_mul]
      simp_rw [(hR00_spec _).2.2 i']
      exact ((tendsto_pi_nhds.mp (hrIter_tend_zero 0 hν1_0)) i').comp (tendsto_add_atTop_nat 1)
    · intro j'
      simp only [Matrix.vecMulVec_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero i'),
        Fin.cons_succ, zero_mul]
      let δ : ℂ := ((N₁.K⁻¹ : ℝ) : ℂ)
      have hK1_pos : 0 < N₁.K := lt_of_lt_of_le zero_lt_one N₁.hK
      have hδ_ne : δ ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (ne_of_gt hK1_pos))
      let rj : Fin m → ℂ := δ • Pi.single j' 1
      have hrj_le : N₁.ν rj ≤ 1 := by
        have h1 : ‖δ‖ = N₁.K⁻¹ := by
          simp [δ, Complex.norm_real, le_of_lt hK1_pos]
        have h2 : ‖(Pi.single j' (1 : ℂ) : Fin m → ℂ)‖ ≤ 1 := by
          rw [pi_norm_le_iff_of_nonneg zero_le_one]
          intro k; by_cases hk : k = j' <;> simp [hk]
        calc N₁.ν rj ≤ N₁.K * ‖rj‖ := N₁.le_mul_norm rj
          _ = N₁.K * (‖δ‖ * ‖(Pi.single j' (1 : ℂ) : Fin m → ℂ)‖) := by rw [norm_smul]
          _ ≤ N₁.K * (N₁.K⁻¹ * 1) := by
              rw [h1]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (le_of_lt hK1_pos)))
                (le_of_lt hK1_pos)
          _ = 1 := by rw [mul_one, mul_inv_cancel₀ (ne_of_gt hK1_pos)]
      have hident : ∀ n : ℕ,
          (matStepProd M N₀ (n + 1) 0 0)⁻¹ * matStepProd M N₀ (n + 1) i'.succ j'.succ =
          δ⁻¹ * ((1 + δ * sSeq n j') * rIter rj (n + 1) i' - rIter 0 (n + 1) i') := by
        intro n
        obtain ⟨zj, _, _, hvec⟩ := hprod_col rj hrj_le (n + 1)
        set R := matStepProd M N₀ (n + 1)
        have hcons_eq : Fin.cons (α := fun _ ↦ ℂ) (1 : ℂ) rj =
            Pi.single 0 1 + δ • Pi.single j'.succ 1 := by
          ext k
          refine Fin.cases (by simp) (fun k' ↦ ?_) k
          by_cases hk : k' = j'
          · subst hk; simp [rj]
          · have hk' : k'.succ ≠ j'.succ := fun h ↦ hk (Fin.succ_injective _ h)
            simp [rj, hk, hk']
        have h0 : R 0 0 + δ * R 0 j'.succ = zj := by
          have := congrFun hvec 0
          rw [hcons_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_single,
            Matrix.mulVec_single] at this
          simpa using this
        have hi : R i'.succ 0 + δ * R i'.succ j'.succ = zj * rIter rj (n + 1) i' := by
          have := congrFun hvec i'.succ
          rw [hcons_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_single,
            Matrix.mulVec_single] at this
          simpa using this
        have hz_div : (R 0 0)⁻¹ * zj = 1 + δ * sSeq n j' := by
          rw [← h0, mul_add, inv_mul_cancel₀ (hR00_spec n).1, ← hrow0_eq n j']; ring
        have hi_div : rIter 0 (n + 1) i' + δ * ((R 0 0)⁻¹ * R i'.succ j'.succ) =
            (1 + δ * sSeq n j') * rIter rj (n + 1) i' := by
          calc rIter 0 (n + 1) i' + δ * ((R 0 0)⁻¹ * R i'.succ j'.succ)
              = (R 0 0)⁻¹ * (R i'.succ 0 + δ * R i'.succ j'.succ) := by
                rw [mul_add, (hR00_spec n).2.2 i']; ring
            _ = (R 0 0)⁻¹ * (zj * rIter rj (n + 1) i') := by rw [hi]
            _ = ((R 0 0)⁻¹ * zj) * rIter rj (n + 1) i' := by ring
            _ = (1 + δ * sSeq n j') * rIter rj (n + 1) i' := by rw [hz_div]
        have hsub : δ * ((R 0 0)⁻¹ * R i'.succ j'.succ) =
            (1 + δ * sSeq n j') * rIter rj (n + 1) i' - rIter 0 (n + 1) i' := by
          linear_combination hi_div
        rw [← hsub, ← mul_assoc, inv_mul_cancel₀ hδ_ne, one_mul]
      simp_rw [hident]
      have hs_j : Tendsto (fun n ↦ 1 + δ * sSeq n j') atTop (𝓝 (1 + δ * s_inf j')) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul ((tendsto_pi_nhds.mp hs_tend) j'))
      have hrj_i : Tendsto (fun n ↦ rIter rj (n + 1) i') atTop (𝓝 0) :=
        ((tendsto_pi_nhds.mp (hrIter_tend_zero rj hrj_le)) i').comp (tendsto_add_atTop_nat 1)
      have hr0_i : Tendsto (fun n ↦ rIter 0 (n + 1) i') atTop (𝓝 0) :=
        ((tendsto_pi_nhds.mp (hrIter_tend_zero 0 hν1_0)) i').comp (tendsto_add_atTop_nat 1)
      simpa using ((hs_j.mul hrj_i).sub hr0_i).const_mul δ⁻¹

end Papers.arxiv_2306_05930
