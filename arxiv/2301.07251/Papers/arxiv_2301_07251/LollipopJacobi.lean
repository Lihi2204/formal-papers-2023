module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weichen Xie, Christino Tamon, "No Infinite
   Tail Beats Optimal Spatial Search", arXiv:2301.07251, https://arxiv.org/abs/2301.07251, DOI:
   https://doi.org/10.1103/PhysRevA.107.032416. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07251.Defs
public import Papers.arxiv_2301_07251.JacobiJost

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Jacobi Reduction and Jost Polynomials for the Infinite Lollipop (Section 3)

Shared two-eigenstate fidelity limit helpers, the `H`-invariant subspace isometry
`lollipopSubspaceIso`, the reduced rank-3 Jacobi operator `lollipopJacobi`, the exact quartic
Jost polynomial `lollipopJostScaledPoly`, and the Table 1 sign-change values for Section 3
(, `main.tex:309-423`) of Weichen Xie and Christino Tamon,
*No Infinite Tail Beats Optimal Spatial Search* (`arXiv:2301.07251`).

## Main definitions

* `Papers.arxiv_2301_07251.lollipopJacobi`: the reduced rank-3 eventually-free Jacobi matrix `Ĥ`
  for `ℒ_n(γ)` with oracle at vertex `0` (`main.tex:354-373`).
* `Papers.arxiv_2301_07251.lollipopSubspaceIso`: the linear isometry `ℓ²(ℕ) →ₗᵢ[ℂ] ℓ²(ℕ)` onto
  the `H`-invariant subspace `𝒮 = span{ẽ_{n-2}, ẽ_{n-1}, ẽ_n, ...}` (`main.tex:312-352`).
* `Papers.arxiv_2301_07251.lollipopJostScaledPoly`: the rescaled quartic Jost polynomial
  `γ √((n - 2)/(n - 1)) · y_0(x)` (`main.tex:390-394`).

## Main results

* `Papers.arxiv_2301_07251.norm_sq_jostVec_real`: exact `ℓ²`-norm formula for a real Jost
  solution vector.
* `Papers.arxiv_2301_07251.tendsto_fidelity_one_of_two_eigenstates`: two-bound-state fidelity
  limit lemma.
* `Papers.arxiv_2301_07251.lollipopHamiltonian_subspaceIso`: exact intertwining
  `H (Φ f) = Φ (Ĥ f)`.
* `Papers.arxiv_2301_07251.lollipopJacobi_jostPolys`: explicit formulas for `y_k, y_2, y_1, y_0`.
* `Papers.arxiv_2301_07251.lollipopJostScaledPoly_table_values`: Table 1 sign evaluations.
-/

public section
noncomputable section

open Complex Filter Polynomial Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2301_07251

/-! ### 1. Shared Analytic Helpers for Two-Eigenstate Spatial Search -/

/-- Exact squared norm of a real Jost vector `J.jostVec hx` for any cutoff `N` beyond which `J`
is free: `‖v‖² = ∑_{k < N} y_{k+1}(x)² + x^{2(N+1)} / (1 - x²)`. -/
theorem norm_sq_jostVec_real (J : EventuallyFreeJacobi) {N : ℕ}
    (hN : ∀ m, N ≤ m → J.a m = 1 ∧ J.b m = 0) {x : ℝ} (hx : |x| < 1) :
    ‖J.jostVec (x := (x : ℂ)) (by rwa [Complex.norm_real, Real.norm_eq_abs])‖ ^ 2 =
      (∑ k ∈ Finset.range N, ((J.jostPoly (k + 1)).eval x) ^ 2) +
        (x ^ (N + 1)) ^ 2 / (1 - x ^ 2) := by
  have hx_c : ‖(x : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hnorm := lp.norm_eq_tsum_rpow h2 (J.jostVec hx_c)
  have hsq : ‖J.jostVec hx_c‖ ^ 2 = ∑' k : ℕ, ((J.jostPoly (k + 1)).eval x) ^ 2 := by
    rw [hnorm]
    have hnonneg : 0 ≤ ∑' k : ℕ, ‖(J.jostVec hx_c : ℕ → ℂ) k‖ ^ (2 : ℝ≥0∞).toReal :=
      tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hpow : ((∑' k : ℕ, ‖(J.jostVec hx_c : ℕ → ℂ) k‖ ^ (2 : ℝ≥0∞).toReal) ^
        (1 / (2 : ℝ≥0∞).toReal)) ^ (2 : ℕ) =
        ∑' k : ℕ, ‖(J.jostVec hx_c : ℕ → ℂ) k‖ ^ (2 : ℝ≥0∞).toReal := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
      simp
    rw [hpow]
    refine tsum_congr fun k ↦ ?_
    rw [EventuallyFreeJacobi.jostVec_apply, aeval_ofReal, Complex.norm_real, Real.norm_eq_abs]
    simp [ENNReal.toReal_ofNat, sq_abs]
  have hsum : Summable (fun k : ℕ ↦ ((J.jostPoly (k + 1)).eval x) ^ 2) := by
    have hs := (lp.memℓp (J.jostVec hx_c)).summable h2
    refine hs.congr fun k ↦ ?_
    rw [EventuallyFreeJacobi.jostVec_apply, aeval_ofReal, Complex.norm_real, Real.norm_eq_abs]
    simp [ENNReal.toReal_ofNat, sq_abs]
  rw [hsq, ← hsum.sum_add_tsum_nat_add N]
  congr 1
  have htail : (fun m : ℕ ↦ ((J.jostPoly (m + N + 1)).eval x) ^ 2) =
      fun m : ℕ ↦ (x ^ (N + 1)) ^ 2 * (x ^ 2) ^ m := by
    ext m
    rw [J.jostPoly_eq_X_pow_of_cutoff hN (by omega), Polynomial.eval_pow, Polynomial.eval_X]
    have h1 : m + N + 1 = (N + 1) + m := by omega
    rw [h1, pow_add, mul_pow]
    congr 1
    rw [← pow_mul, mul_comm m 2, pow_mul]
  rw [htail, tsum_mul_left]
  have hx2_lt : x ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  rw [tsum_geometric_of_lt_one (sq_nonneg x) hx2_lt, div_eq_mul_inv]

/-- If a sequence of bounded self-adjoint operators `H n` admits two orthogonal unit eigenvectors
`v₁ n, v₂ n` with real eigenvalues `λ₁ n, λ₂ n` capturing the initial state `z n` and target
state `e n` with relative phase `t n * (λ₁ n - λ₂ n) → π`, then
`|⟨e n, e^{-i t_n H_n} z n⟩| → 1`. -/
theorem tendsto_fidelity_one_of_two_eigenstates
    {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℂ (E n)]
    [∀ n, CompleteSpace (E n)]
    (H : ∀ n, E n →L[ℂ] E n) (hH : ∀ᶠ n in atTop, IsSelfAdjoint (H n))
    (e z v₁ v₂ : ∀ n, E n) (lam₁ lam₂ t : ℕ → ℝ)
    (he : ∀ᶠ n in atTop, ‖e n‖ = 1) (hz : ∀ᶠ n in atTop, ‖z n‖ = 1)
    (hv₁ : ∀ᶠ n in atTop, H n (v₁ n) = (lam₁ n : ℂ) • v₁ n ∧ ‖v₁ n‖ = 1)
    (hv₂ : ∀ᶠ n in atTop, H n (v₂ n) = (lam₂ n : ℂ) • v₂ n ∧ ‖v₂ n‖ = 1)
    (horth : ∀ᶠ n in atTop, ⟪v₁ n, v₂ n⟫_ℂ = 0)
    {a₁ a₂ b₁ b₂ : ℂ}
    (ha₁ : Tendsto (fun n ↦ ⟪e n, v₁ n⟫_ℂ) atTop (𝓝 a₁))
    (ha₂ : Tendsto (fun n ↦ ⟪e n, v₂ n⟫_ℂ) atTop (𝓝 a₂))
    (hb₁ : Tendsto (fun n ↦ ⟪v₁ n, z n⟫_ℂ) atTop (𝓝 b₁))
    (hb₂ : Tendsto (fun n ↦ ⟪v₂ n, z n⟫_ℂ) atTop (𝓝 b₂))
    (hphase : Tendsto (fun n ↦ t n * (lam₁ n - lam₂ n)) atTop (𝓝 Real.pi))
    (hcap : ‖b₁‖ ^ 2 + ‖b₂‖ ^ 2 = 1) (hamp : ‖a₁ * b₁ - a₂ * b₂‖ = 1) :
    Tendsto (fun n ↦ ‖⟪e n, quantumWalk (H n) (t n) (z n)⟫_ℂ‖) atTop (𝓝 1) := by
  let main : ℕ → ℂ := fun n ↦
    Complex.exp (-Complex.I * (t n : ℂ) * (lam₁ n : ℂ)) * ⟪e n, v₁ n⟫_ℂ * ⟪v₁ n, z n⟫_ℂ +
    Complex.exp (-Complex.I * (t n : ℂ) * (lam₂ n : ℂ)) * ⟪e n, v₂ n⟫_ℂ * ⟪v₂ n, z n⟫_ℂ
  let err : ℕ → ℝ := fun n ↦ Real.sqrt (1 - ‖⟪v₁ n, z n⟫_ℂ‖ ^ 2 - ‖⟪v₂ n, z n⟫_ℂ‖ ^ 2)
  have herr_t : Tendsto err atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ 1 - ‖⟪v₁ n, z n⟫_ℂ‖ ^ 2 - ‖⟪v₂ n, z n⟫_ℂ‖ ^ 2) atTop
        (𝓝 (1 - ‖b₁‖ ^ 2 - ‖b₂‖ ^ 2)) :=
      (tendsto_const_nhds.sub (hb₁.norm.pow 2)).sub (hb₂.norm.pow 2)
    have hzero : 1 - ‖b₁‖ ^ 2 - ‖b₂‖ ^ 2 = 0 := by linarith
    rw [hzero] at h1
    have hc := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at hc
    exact hc.congr fun _ ↦ rfl
  have hmain_norm : Tendsto (fun n ↦ ‖main n‖) atTop (𝓝 1) := by
    have hfactor : ∀ n : ℕ, ‖main n‖ =
        ‖Complex.exp (-Complex.I * ((t n * (lam₁ n - lam₂ n) : ℝ) : ℂ)) *
          (⟪e n, v₁ n⟫_ℂ * ⟪v₁ n, z n⟫_ℂ) +
          ⟪e n, v₂ n⟫_ℂ * ⟪v₂ n, z n⟫_ℂ‖ := by
      intro n
      have hexp_mul :
          Complex.exp (-Complex.I * (t n : ℂ) * (lam₂ n : ℂ)) *
            Complex.exp (-Complex.I * ((t n * (lam₁ n - lam₂ n) : ℝ) : ℂ)) =
            Complex.exp (-Complex.I * (t n : ℂ) * (lam₁ n : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      have hexp : main n =
          Complex.exp (-Complex.I * (t n : ℂ) * (lam₂ n : ℂ)) *
            (Complex.exp (-Complex.I * ((t n * (lam₁ n - lam₂ n) : ℝ) : ℂ)) *
              (⟪e n, v₁ n⟫_ℂ * ⟪v₁ n, z n⟫_ℂ) +
              ⟪e n, v₂ n⟫_ℂ * ⟪v₂ n, z n⟫_ℂ) := by
        dsimp only [main]
        rw [mul_add, ← mul_assoc, hexp_mul]
        ring
      have hunit : ‖Complex.exp (-Complex.I * (t n : ℂ) * (lam₂ n : ℂ))‖ = 1 := by
        have h : -Complex.I * (t n : ℂ) * (lam₂ n : ℂ) =
            ((-(t n * lam₂ n) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [h]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [hexp, norm_mul, hunit, one_mul]
    have hexp_t : Tendsto (fun n ↦ Complex.exp (-Complex.I * ((t n * (lam₁ n - lam₂ n) : ℝ) : ℂ)))
        atTop (𝓝 (-1 : ℂ)) := by
      have harg : Tendsto (fun n ↦ -Complex.I * ((t n * (lam₁ n - lam₂ n) : ℝ) : ℂ)) atTop
          (𝓝 (-Complex.I * (Real.pi : ℂ))) :=
        tendsto_const_nhds.mul (Complex.continuous_ofReal.tendsto Real.pi |>.comp hphase)
      have hpi : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
        have h : -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) := by ring
        rw [h, Complex.exp_neg, Complex.exp_pi_mul_I]
        norm_num
      rw [← hpi]
      exact (Complex.continuous_exp.tendsto _).comp harg
    have hinner_t : Tendsto (fun n ↦
        Complex.exp (-Complex.I * ((t n * (lam₁ n - lam₂ n) : ℝ) : ℂ)) *
          (⟪e n, v₁ n⟫_ℂ * ⟪v₁ n, z n⟫_ℂ) + ⟪e n, v₂ n⟫_ℂ * ⟪v₂ n, z n⟫_ℂ) atTop
        (𝓝 ((-1 : ℂ) * (a₁ * b₁) + a₂ * b₂)) :=
      (hexp_t.mul (ha₁.mul hb₁)).add (ha₂.mul hb₂)
    have hnorm_lim : ‖(-1 : ℂ) * (a₁ * b₁) + a₂ * b₂‖ = 1 := by
      have : (-1 : ℂ) * (a₁ * b₁) + a₂ * b₂ = -(a₁ * b₁ - a₂ * b₂) := by ring
      rw [this, norm_neg, hamp]
    have ht := hinner_t.norm
    rw [hnorm_lim] at ht
    exact ht.congr fun n ↦ (hfactor n).symm
  have hbound : ∀ᶠ n in atTop,
      ‖main n‖ - err n ≤ ‖⟪e n, quantumWalk (H n) (t n) (z n)⟫_ℂ‖ ∧
      ‖⟪e n, quantumWalk (H n) (t n) (z n)⟫_ℂ‖ ≤ ‖main n‖ + err n := by
    filter_upwards [hH, he, hz, hv₁, hv₂, horth] with n hHn hen hzn ⟨hv₁e, hv₁n⟩ ⟨hv₂e, hv₂n⟩ ho
    have happrox := fidelity_two_eigenstate_approx hHn hv₁e hv₂e hv₁n hv₂n ho hen hzn (t n)
    have hlo := abs_norm_sub_norm_le ⟪e n, quantumWalk (H n) (t n) (z n)⟫_ℂ (main n)
    have habs : |‖⟪e n, quantumWalk (H n) (t n) (z n)⟫_ℂ‖ - ‖main n‖| ≤ err n :=
      le_trans hlo happrox
    rw [abs_le] at habs
    exact ⟨by linarith, by linarith⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hmain_norm.sub herr_t)
    (by simpa using hmain_norm.add herr_t)
    (hbound.mono fun _ h ↦ h.1)
    (hbound.mono fun _ h ↦ h.2)

/-- Eigenvalue perturbation helper: if `|x - (1/s² + β/s³)| ≤ K/s⁴` with `β = ±1` and
`s ≥ 2(K + 2)`, then `|(x + x⁻¹) - (s² - β s)| ≤ 4(K + 2)`. -/
theorem eigenvalue_approx_of_root_approx {s β K x : ℝ} (hs : 2 * (K + 2) ≤ s) (hK : 0 ≤ K)
    (hβ : β = 1 ∨ β = -1) (hx : |x - (1 / s ^ 2 + β / s ^ 3)| ≤ K / s ^ 4) :
    |(x + x⁻¹) - (s ^ 2 - β * s)| ≤ 4 * (K + 2) := by
  have hs_pos : 0 < s := by linarith
  have hs2_ge : 4 ≤ s := by linarith
  have hβ_abs : |β| = 1 := by rcases hβ with rfl | rfl <;> norm_num
  have h4K : 4 * K ≤ s ^ 2 := by nlinarith
  have hlow : 1 / (2 * s ^ 2) ≤ x := by
    rw [abs_le] at hx
    have h1 : -1 / s ^ 3 ≤ β / s ^ 3 := by
      rcases hβ with rfl | rfl
      · have := pow_pos hs_pos 3; rw [div_le_div_iff_of_pos_right this]; linarith
      · exact le_rfl
    have h2 : K / s ^ 4 ≤ 1 / (4 * s ^ 2) := by
      rw [div_le_div_iff₀ (pow_pos hs_pos 4) (by positivity)]
      nlinarith [sq_nonneg s]
    have h3 : 1 / s ^ 3 ≤ 1 / (4 * s ^ 2) := by
      rw [div_le_div_iff₀ (pow_pos hs_pos 3) (by positivity)]
      nlinarith [sq_nonneg s]
    have h4 : 1 / s ^ 2 - 1 / s ^ 3 - K / s ^ 4 ≥ 1 / (2 * s ^ 2) := by
      have hsplit : 1 / s ^ 2 = 1 / (2 * s ^ 2) + 1 / (4 * s ^ 2) + 1 / (4 * s ^ 2) := by
        field_simp [ne_of_gt hs_pos]; ring
      linarith
    have hneg : -(1 / s ^ 3) = -1 / s ^ 3 := by ring
    linarith [hx.1]
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hlow
  have hx_le : x ≤ 2 / s ^ 2 := by
    rw [abs_le] at hx
    have h1 : β / s ^ 3 ≤ 1 / s ^ 3 := by
      rcases hβ with rfl | rfl
      · exact le_rfl
      · have := pow_pos hs_pos 3; rw [div_le_div_iff_of_pos_right this]; linarith
    have h2 : K / s ^ 4 ≤ 1 / (2 * s ^ 2) := by
      rw [div_le_div_iff₀ (pow_pos hs_pos 4) (by positivity)]
      nlinarith [sq_nonneg s]
    have h3 : 1 / s ^ 3 ≤ 1 / (2 * s ^ 2) := by
      rw [div_le_div_iff₀ (pow_pos hs_pos 3) (by positivity)]
      nlinarith [sq_nonneg s]
    have h4 : 1 / s ^ 2 + 1 / (2 * s ^ 2) + 1 / (2 * s ^ 2) = 2 / s ^ 2 := by
      field_simp [ne_of_gt hs_pos]; ring
    linarith [hx.2]
  let δ := x - (1 / s ^ 2 + β / s ^ 3)
  have hx_eq : x = 1 / s ^ 2 + β / s ^ 3 + δ := by dsimp only [δ]; ring
  have hprod : 1 - x * (s ^ 2 - β * s) = 1 / s ^ 2 - δ * (s ^ 2 - β * s) := by
    rw [hx_eq]
    have hs3 : s ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt hs_pos)
    have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hs_pos)
    field_simp [hs2, hs3]
    rcases hβ with rfl | rfl <;> ring
  have hnum : |1 - x * (s ^ 2 - β * s)| ≤ (1 + 2 * K) / s ^ 2 := by
    rw [hprod]
    have hδ : |δ| ≤ K / s ^ 4 := hx
    have hfac : |s ^ 2 - β * s| ≤ 2 * s ^ 2 := by
      calc |s ^ 2 - β * s|
          ≤ |s ^ 2| + |β * s| := abs_sub _ _
        _ = s ^ 2 + s := by rw [abs_of_pos (pow_pos hs_pos 2), abs_mul, hβ_abs, one_mul,
            abs_of_pos hs_pos]
        _ ≤ 2 * s ^ 2 := by nlinarith
    calc |1 / s ^ 2 - δ * (s ^ 2 - β * s)|
        ≤ |1 / s ^ 2| + |δ * (s ^ 2 - β * s)| := abs_sub _ _
      _ = 1 / s ^ 2 + |δ| * |s ^ 2 - β * s| := by
          rw [abs_of_pos (by positivity), abs_mul]
      _ ≤ 1 / s ^ 2 + (K / s ^ 4) * (2 * s ^ 2) := by gcongr
      _ = (1 + 2 * K) / s ^ 2 := by field_simp [ne_of_gt hs_pos]
  have hinv : |x⁻¹ - (s ^ 2 - β * s)| ≤ 2 * (1 + 2 * K) := by
    have heq : x⁻¹ - (s ^ 2 - β * s) = (1 - x * (s ^ 2 - β * s)) / x := by
      field_simp [ne_of_gt hx_pos]
    rw [heq, abs_div, abs_of_pos hx_pos]
    calc |1 - x * (s ^ 2 - β * s)| / x
        ≤ ((1 + 2 * K) / s ^ 2) / (1 / (2 * s ^ 2)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hlow
      _ = 2 * (1 + 2 * K) := by field_simp [ne_of_gt hs_pos]
  have hx_small : |x| ≤ 1 := by
    rw [abs_of_pos hx_pos]
    calc x ≤ 2 / s ^ 2 := hx_le
      _ ≤ 1 := by rw [div_le_one (pow_pos hs_pos 2)]; nlinarith
  calc |(x + x⁻¹) - (s ^ 2 - β * s)|
      = |x + (x⁻¹ - (s ^ 2 - β * s))| := by ring_nf
    _ ≤ |x| + |x⁻¹ - (s ^ 2 - β * s)| := abs_add_le _ _
    _ ≤ 1 + 2 * (1 + 2 * K) := add_le_add hx_small hinv
    _ ≤ 4 * (K + 2) := by linarith

/-- Limit `√((n - 1) / n) → 1`. -/
theorem tendsto_sqrt_div_self :
    Tendsto (fun n : ℕ ↦ Real.sqrt (((n : ℝ) - 1) / (n : ℝ))) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1) / (n : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (n : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [sub_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  have hc := (Real.continuous_sqrt.tendsto 1).comp h1
  rw [Real.sqrt_one] at hc
  exact hc.congr fun _ ↦ rfl

/-- Limit `√((n - 2) / (n - 1)) → 1`. -/
theorem tendsto_sqrt_sub2_div_sub1 :
    Tendsto (fun n : ℕ ↦ Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1))) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 2) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
    have hsub : Tendsto (fun n : ℕ ↦ (n : ℝ) - 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n : ℝ) - 1)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hsub)
    rw [sub_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    field_simp [hn1]; ring
  have hc := (Real.continuous_sqrt.tendsto 1).comp h1
  rw [Real.sqrt_one] at hc
  exact hc.congr fun _ ↦ rfl

/-- Limit `(√n)⁻¹ → 0`. -/
theorem tendsto_sqrt_inv :
    Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

/-- Limit `(√(n - 1))⁻¹ → 0`. -/
theorem tendsto_sqrt_sub1_inv :
    Tendsto (fun n : ℕ ↦ (Real.sqrt ((n : ℝ) - 1))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

/-! ### 2. Invariant Subspace and Reduced Jacobi Matrix for `ℒ_n(γ)` -/

/-- The reduced eventually-free Jacobi matrix `Ĥ` for `ℒ_n(γ)` (`main.tex:354-373`), for `n ≥ 3`
and `γ > 0`. -/
def lollipopJacobi (n : ℕ) (γ : ℝ) (hn : 3 ≤ n) (hγ : 0 < γ) : EventuallyFreeJacobi where
  a
    | 0 => γ * Real.sqrt ((n : ℝ) - 2) / ((n : ℝ) - 1)
    | 1 => Real.sqrt ((n : ℝ) - 1)
    | _ + 2 => 1
  b
    | 0 => γ * (((n : ℝ) - 2) / ((n : ℝ) - 1)) - 1
    | 1 => ((n : ℝ) - 2) + γ / ((n : ℝ) - 1)
    | _ + 2 => 0
  a_pos k := by
    have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    match k with
    | 0 => exact div_pos (mul_pos hγ (Real.sqrt_pos.mpr hn2)) hn1
    | 1 => exact Real.sqrt_pos.mpr hn1
    | _ + 2 => exact zero_lt_one
  eventually_free := ⟨2, fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm]
    exact ⟨rfl, rfl⟩⟩

/-- `lollipopJacobi` is free (`a m = 1`, `b m = 0`) for all `m ≥ 2`. -/
theorem lollipopJacobi_free {n : ℕ} {γ : ℝ} (hn : 3 ≤ n) (hγ : 0 < γ) {m : ℕ} (hm : 2 ≤ m) :
    (lollipopJacobi n γ hn hγ).a m = 1 ∧ (lollipopJacobi n γ hn hγ).b m = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm]
  exact ⟨rfl, rfl⟩

/-- Coordinate formula for the invariant subspace isometry `Φ : ℓ²(ℕ) →ₗᵢ[ℂ] ℓ²(ℕ)` onto
`𝒮 = span{ẽ_{n-2}, ẽ_{n-1}, ẽ_n, ...}` (`main.tex:312-352`). -/
def lollipopSubspaceFun (n : ℕ) (f : ℕ → ℂ) (j : ℕ) : ℂ :=
  if j = 0 then
    (Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1)) : ℂ) * f 0 +
      ((Real.sqrt ((n : ℝ) - 1))⁻¹ : ℂ) * f 1
  else if j < n - 1 then
    -(((Real.sqrt (((n : ℝ) - 2) * ((n : ℝ) - 1)))⁻¹ : ℝ) : ℂ) * f 0 +
      ((Real.sqrt ((n : ℝ) - 1))⁻¹ : ℂ) * f 1
  else
    f (j - (n - 1) + 2)

private theorem lollipopSubspaceFun_norm_sq_head {n : ℕ} (hn : 3 ≤ n) (f : ℕ → ℂ) :
    ∑ j ∈ Finset.range (n - 1), ‖lollipopSubspaceFun n f j‖ ^ (2 : ℕ) =
      ‖f 0‖ ^ (2 : ℕ) + ‖f 1‖ ^ (2 : ℕ) := by
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  let α : ℝ := Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1))
  let β : ℝ := (Real.sqrt ((n : ℝ) - 1))⁻¹
  let δ : ℝ := (Real.sqrt (((n : ℝ) - 2) * ((n : ℝ) - 1)))⁻¹
  have hα2 : α ^ 2 = ((n : ℝ) - 2) / ((n : ℝ) - 1) :=
    Real.sq_sqrt (le_of_lt (div_pos hn2 hn1))
  have hβ2 : β ^ 2 = ((n : ℝ) - 1)⁻¹ := by
    dsimp only [β]
    rw [inv_pow, Real.sq_sqrt (le_of_lt hn1)]
  have hδ2 : δ ^ 2 = (((n : ℝ) - 2) * ((n : ℝ) - 1))⁻¹ := by
    dsimp only [δ]
    rw [inv_pow, Real.sq_sqrt (le_of_lt (mul_pos hn2 hn1))]
  have hα_eq : α = ((n : ℝ) - 2) * δ := by
    dsimp only [α, δ]
    rw [Real.sqrt_div (le_of_lt hn2), Real.sqrt_mul (le_of_lt hn2), mul_inv]
    have hs2 : Real.sqrt ((n : ℝ) - 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn2)
    have hsq2 : Real.sqrt ((n : ℝ) - 2) * Real.sqrt ((n : ℝ) - 2) = (n : ℝ) - 2 :=
      Real.mul_self_sqrt (le_of_lt hn2)
    field_simp [hs2]
    linarith [hsq2]
  have hsplit : Finset.range (n - 1) = insert 0 ((Finset.range (n - 1)).erase 0) :=
    (Finset.insert_erase (Finset.mem_range.mpr (by omega))).symm
  rw [hsplit, Finset.sum_insert (Finset.notMem_erase 0 _)]
  have hrest_eq : ∀ j ∈ (Finset.range (n - 1)).erase 0,
      ‖lollipopSubspaceFun n f j‖ ^ (2 : ℕ) = ‖-(δ : ℂ) * f 0 + (β : ℂ) * f 1‖ ^ (2 : ℕ) := by
    intro j hj
    have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
    have hjn : j < n - 1 := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
    simp [lollipopSubspaceFun, hj0, hjn, δ, β]
  rw [Finset.sum_congr rfl hrest_eq, Finset.sum_const]
  have hcard : ((Finset.range (n - 1)).erase 0).card = n - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
    omega
  rw [hcard, nsmul_eq_mul]
  have h0_eq : ‖lollipopSubspaceFun n f 0‖ ^ (2 : ℕ) =
      ‖(α : ℂ) * f 0 + (β : ℂ) * f 1‖ ^ (2 : ℕ) := by
    simp [lollipopSubspaceFun, α, β]
  rw [h0_eq]
  have hnorm_exp : ∀ (a b : ℝ) (z w : ℂ),
      ‖(a : ℂ) * z + (b : ℂ) * w‖ ^ (2 : ℕ) =
        a ^ 2 * ‖z‖ ^ 2 + b ^ 2 * ‖w‖ ^ 2 + 2 * a * b * (starRingEnd ℂ z * w).re := by
    intro a b z w
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_mul, Complex.normSq_mul,
      Complex.normSq_ofReal, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq]
    have hcross : ((a : ℂ) * z * (starRingEnd ℂ) ((b : ℂ) * w)).re =
        a * b * ((starRingEnd ℂ) z * w).re := by
      have h1 : (a : ℂ) * z * (starRingEnd ℂ) ((b : ℂ) * w) =
          ((a * b : ℝ) : ℂ) * (z * (starRingEnd ℂ) w) := by
        simp only [map_mul, Complex.conj_ofReal]; push_cast; ring
      have h2 : (z * (starRingEnd ℂ) w).re = ((starRingEnd ℂ) z * w).re := by
        have hconj : (starRingEnd ℂ) (z * (starRingEnd ℂ) w) = (starRingEnd ℂ) z * w := by
          simp
        rw [← hconj, Complex.conj_re]
      rw [h1, Complex.re_ofReal_mul, h2]
    change a * a * ‖z‖ ^ 2 + b * b * ‖w‖ ^ 2 +
      2 * ((a : ℂ) * z * (starRingEnd ℂ) ((b : ℂ) * w)).re = _
    rw [hcross]
    ring
  rw [hnorm_exp α β (f 0) (f 1)]
  have hneg_eq : -(δ : ℂ) * f 0 + (β : ℂ) * f 1 = ((-δ : ℝ) : ℂ) * f 0 + (β : ℂ) * f 1 := by
    push_cast; ring
  rw [hneg_eq, hnorm_exp (-δ) β (f 0) (f 1)]
  have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
  rw [hcast]
  have hcoeff0 : α ^ 2 + ((n : ℝ) - 2) * (-δ) ^ 2 = 1 := by
    rw [hα2, neg_sq, hδ2]
    field_simp [ne_of_gt hn1, ne_of_gt hn2]
    ring
  have hcoeff1 : β ^ 2 + ((n : ℝ) - 2) * β ^ 2 = 1 := by
    rw [hβ2]
    field_simp [ne_of_gt hn1]
    ring
  have hcross0 : 2 * α * β + ((n : ℝ) - 2) * (2 * (-δ) * β) = 0 := by
    rw [hα_eq]; ring
  calc α ^ 2 * ‖f 0‖ ^ 2 + β ^ 2 * ‖f 1‖ ^ 2 + 2 * α * β * ((starRingEnd ℂ) (f 0) * f 1).re +
        ((n : ℝ) - 2) * ((-δ) ^ 2 * ‖f 0‖ ^ 2 + β ^ 2 * ‖f 1‖ ^ 2 +
          2 * (-δ) * β * ((starRingEnd ℂ) (f 0) * f 1).re)
      = (α ^ 2 + ((n : ℝ) - 2) * (-δ) ^ 2) * ‖f 0‖ ^ 2 +
        (β ^ 2 + ((n : ℝ) - 2) * β ^ 2) * ‖f 1‖ ^ 2 +
        (2 * α * β + ((n : ℝ) - 2) * (2 * (-δ) * β)) * ((starRingEnd ℂ) (f 0) * f 1).re := by
          ring
    _ = ‖f 0‖ ^ 2 + ‖f 1‖ ^ 2 := by rw [hcoeff0, hcoeff1, hcross0]; ring

/-- Linear isometry `Φ : ℓ²(ℕ) →ₗᵢ[ℂ] ℓ²(ℕ)` onto the `H`-invariant subspace
`𝒮 = span{ẽ_{n-2}, ẽ_{n-1}, ẽ_n, ...}` of the infinite lollipop (`main.tex:312-352`). -/
def lollipopSubspaceIso (n : ℕ) (hn : 3 ≤ n) :
    lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun f := ⟨lollipopSubspaceFun n (f : ℕ → ℂ), by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    change Memℓp (lollipopSubspaceFun n (f : ℕ → ℂ)) 2
    rw [memℓp_gen_iff h2]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hf : Summable (fun k : ℕ ↦ ‖(f : ℕ → ℂ) k‖ ^ (2 : ℕ)) := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp f).summable h2
    rw [← summable_nat_add_iff (n - 1)]
    have hshift : Summable (fun m : ℕ ↦ ‖(f : ℕ → ℂ) (m + 2)‖ ^ (2 : ℕ)) :=
      (summable_nat_add_iff 2).mpr hf
    refine hshift.congr fun m ↦ ?_
    have h1 : m + (n - 1) ≠ 0 := by omega
    have h2' : ¬ m + (n - 1) < n - 1 := by omega
    have h3 : m + (n - 1) - (n - 1) + 2 = m + 2 := by omega
    simp only [lollipopSubspaceFun, h1, h2', h3, ↓reduceIte]⟩
  map_add' f g := by
    ext j
    simp only [lp.coeFn_add, Pi.add_apply, lollipopSubspaceFun]
    split_ifs <;> ring
  map_smul' c f := by
    ext j
    simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lollipopSubspaceFun]
    split_ifs <;> ring
  norm_map' f := by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
    congr 1
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hf : Summable (fun k : ℕ ↦ ‖(f : ℕ → ℂ) k‖ ^ (2 : ℕ)) := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp f).summable h2
    have hg : Summable (fun j : ℕ ↦ ‖lollipopSubspaceFun n (f : ℕ → ℂ) j‖ ^ (2 : ℕ)) := by
      rw [← summable_nat_add_iff (n - 1)]
      refine ((summable_nat_add_iff 2).mpr hf).congr fun m ↦ ?_
      have h1 : m + (n - 1) ≠ 0 := by omega
      have h2' : ¬ m + (n - 1) < n - 1 := by omega
      have h3 : m + (n - 1) - (n - 1) + 2 = m + 2 := by omega
      simp only [lollipopSubspaceFun, h1, h2', h3, ↓reduceIte]
    change ∑' j : ℕ, ‖lollipopSubspaceFun n (f : ℕ → ℂ) j‖ ^ (2 : ℕ) =
      ∑' k : ℕ, ‖(f : ℕ → ℂ) k‖ ^ (2 : ℕ)
    rw [← hg.sum_add_tsum_nat_add (n - 1), ← hf.sum_add_tsum_nat_add 2]
    rw [lollipopSubspaceFun_norm_sq_head hn (f : ℕ → ℂ)]
    have htail : ∑' m : ℕ, ‖lollipopSubspaceFun n (f : ℕ → ℂ) (m + (n - 1))‖ ^ (2 : ℕ) =
        ∑' m : ℕ, ‖(f : ℕ → ℂ) (m + 2)‖ ^ (2 : ℕ) := by
      refine tsum_congr fun m ↦ ?_
      have h1 : m + (n - 1) ≠ 0 := by omega
      have h2' : ¬ m + (n - 1) < n - 1 := by omega
      have h3 : m + (n - 1) - (n - 1) + 2 = m + 2 := by omega
      simp only [lollipopSubspaceFun, h1, h2', h3, ↓reduceIte]
    rw [htail, Finset.sum_range_succ, Finset.sum_range_one]

/-- Coordinatewise formula for `lollipopSubspaceIso`. -/
theorem lollipopSubspaceIso_apply {n : ℕ} (hn : 3 ≤ n) (f : lp (fun _ : ℕ ↦ ℂ) 2) (j : ℕ) :
    (lollipopSubspaceIso n hn f : ℕ → ℂ) j = lollipopSubspaceFun n (f : ℕ → ℂ) j := by
  rfl

/-- Exact inner product of the target state `e_0` with `Φ v`. -/
theorem inner_basisVec_zero_lollipopSubspaceIso {n : ℕ} (hn : 3 ≤ n)
    (v : lp (fun _ : ℕ ↦ ℂ) 2) :
    ⟪basisVec 0, lollipopSubspaceIso n hn v⟫_ℂ =
      (Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1)) : ℂ) * (v : ℕ → ℂ) 0 +
        ((Real.sqrt ((n : ℝ) - 1))⁻¹ : ℂ) * (v : ℕ → ℂ) 1 := by
  rw [inner_basisVec_left, lollipopSubspaceIso_apply]
  simp [lollipopSubspaceFun]

/-- Exact expression of the initial state `z_1` inside `range (lollipopSubspaceIso n hn)`. -/
theorem lollipopInitVec_eq_subspaceIso {n : ℕ} (hn : 3 ≤ n) :
    lollipopInitVec n = lollipopSubspaceIso n hn
      ((Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) : ℂ) • basisVec 1 +
        ((Real.sqrt (n : ℝ))⁻¹ : ℂ) • basisVec 2) := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hcancel : ((Real.sqrt ((n : ℝ) - 1))⁻¹ : ℂ) *
      (Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) : ℂ) = ((Real.sqrt (n : ℝ))⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      Real.sqrt_div (le_of_lt hn1)]
    congr 1
    have hs1 : Real.sqrt ((n : ℝ) - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn1)
    field_simp [hs1]
  ext j
  rw [lollipopInitVec_apply, lollipopSubspaceIso_apply]
  simp only [lollipopSubspaceFun, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, basisVec_apply]
  by_cases hj0 : j = 0
  · subst hj0
    have h0n : 0 < n := by omega
    have h12 : (1 : ℕ) ≠ 2 := by decide
    simp only [h0n, ↓reduceIte, zero_ne_one, OfNat.zero_ne_ofNat, h12, mul_zero, add_zero, mul_one,
      zero_add]
    exact hcancel.symm
  · by_cases hjn1 : j < n - 1
    · have hjn : j < n := by omega
      have h12 : (1 : ℕ) ≠ 2 := by decide
      simp only [hj0, hjn1, hjn, ↓reduceIte, zero_ne_one, OfNat.zero_ne_ofNat, h12, mul_zero,
        add_zero, mul_one, zero_add]
      exact hcancel.symm
    · by_cases hjeq : j = n - 1
      · subst hjeq
        have hjn : n - 1 < n := by omega
        simp only [hj0, hjn1, hjn, ↓reduceIte, Nat.sub_self, zero_add, OfNat.ofNat_ne_one,
          mul_zero, mul_one]
      · have hnot : ¬ j < n := by omega
        have hne1 : j - (n - 1) + 2 ≠ 1 := by omega
        have hne2 : j - (n - 1) + 2 ≠ 2 := by omega
        simp only [hj0, hjn1, hnot, hne1, hne2, ↓reduceIte, mul_zero, add_zero]

/-- Exact inner product of `Φ v` with the initial state `z_1`. -/
theorem inner_lollipopSubspaceIso_initVec {n : ℕ} (hn : 3 ≤ n)
    (v : lp (fun _ : ℕ ↦ ℂ) 2) :
    ⟪lollipopSubspaceIso n hn v, lollipopInitVec n⟫_ℂ =
      (Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) : ℂ) * (starRingEnd ℂ) ((v : ℕ → ℂ) 1) +
        ((Real.sqrt (n : ℝ))⁻¹ : ℂ) * (starRingEnd ℂ) ((v : ℕ → ℂ) 2) := by
  rw [lollipopInitVec_eq_subspaceIso hn, LinearIsometry.inner_map_map]
  simp only [inner_add_right, inner_smul_right, inner_basisVec_right, Complex.star_def]

/-- Exact neighbor-finset formulas for `infiniteLollipop n` when `n ≥ 2`. -/
theorem lollipopAdjOp_apply {n : ℕ} (hn : 2 ≤ n) (g : lp (fun _ : ℕ ↦ ℂ) 2) (j : ℕ) :
    (lollipopAdjOp n g : ℕ → ℂ) j =
      if j < n - 1 then
        (∑ k ∈ Finset.range n, (g : ℕ → ℂ) k) - (g : ℕ → ℂ) j
      else if j = n - 1 then
        (∑ k ∈ Finset.range (n - 1), (g : ℕ → ℂ) k) + (g : ℕ → ℂ) n
      else
        (g : ℕ → ℂ) (j - 1) + (g : ℕ → ℂ) (j + 1) := by
  rw [lollipopAdjOp_apply_sum]
  have hfin := isLocallyFinite_infiniteLollipop n j
  by_cases hj1 : j < n - 1
  · have hset : hfin.toFinset = (Finset.range n).erase j := by
      ext k
      simp only [Set.Finite.mem_toFinset, SimpleGraph.mem_neighborSet, infiniteLollipop_adj_iff,
        Finset.mem_erase, Finset.mem_range]
      constructor
      · rintro (⟨_, hk, hne⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, _, _⟩)
        · exact ⟨Ne.symm hne, hk⟩
        · omega
        · omega
        · omega
      · rintro ⟨hne, hk⟩
        exact Or.inl ⟨by omega, hk, Ne.symm hne⟩
    rw [hset]
    simp only [hj1, ↓reduceIte]
    exact Finset.sum_erase_eq_sub (Finset.mem_range.mpr (by omega))
  · by_cases hj2 : j = n - 1
    · subst hj2
      have hset : hfin.toFinset = insert n (Finset.range (n - 1)) := by
        ext k
        simp only [Set.Finite.mem_toFinset, SimpleGraph.mem_neighborSet, infiniteLollipop_adj_iff,
          Finset.mem_insert, Finset.mem_range]
        constructor
        · rintro (⟨_, hk, hne⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, _⟩⟩ | ⟨_, _, _⟩)
          · exact Or.inr (by omega)
          · exact Or.inl rfl
          · omega
          · omega
        · rintro (rfl | hk)
          · exact Or.inr (Or.inl ⟨by omega, Or.inl ⟨trivial, rfl⟩⟩)
          · exact Or.inl ⟨by omega, by omega, by omega⟩
      rw [hset]
      simp only [hj1, ↓reduceIte]
      rw [Finset.sum_insert (by simp [Finset.mem_range]), add_comm]
    · have hjge : n ≤ j := by omega
      have hset : hfin.toFinset = {j - 1, j + 1} := by
        ext k
        simp only [Set.Finite.mem_toFinset, SimpleGraph.mem_neighborSet, infiniteLollipop_adj_iff,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (⟨_, _, _⟩ | ⟨_, ⟨_, _⟩ | ⟨h1, rfl⟩⟩ | ⟨_, _, h1 | h2⟩)
          · omega
          · omega
          · exact Or.inl (by omega)
          · exact Or.inr h1
          · exact Or.inl (by omega)
        · rintro (rfl | rfl)
          · by_cases hjeq : j = n
            · subst hjeq; exact Or.inr (Or.inl ⟨by omega, Or.inr ⟨rfl, rfl⟩⟩)
            · exact Or.inr (Or.inr ⟨hjge, by omega, Or.inr (by omega)⟩)
          · exact Or.inr (Or.inr ⟨hjge, by omega, Or.inl rfl⟩)
      have hne : j - 1 ≠ j + 1 := by omega
      rw [hset]
      simp only [hj1, hj2, ↓reduceIte]
      exact Finset.sum_pair hne

/-- **Exact intertwining identity (`main.tex:336-373`)**: the subspace `𝒮 = range (Φ)` is
invariant under `H = A(ℒ_n) + γ P_0`, and `H ∘ Φ = Φ ∘ Ĥ`, where `Ĥ = (lollipopJacobi n γ).toOp`. -/
theorem lollipopHamiltonian_subspaceIso {n : ℕ} {γ : ℝ} (hn : 3 ≤ n) (hγ : 0 < γ)
    (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    lollipopHamiltonian n γ 0 (lollipopSubspaceIso n hn f) =
      lollipopSubspaceIso n hn ((lollipopJacobi n γ hn hγ).toOp f) := by
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hs1 : Real.sqrt ((n : ℝ) - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn1)
  have hs2 : Real.sqrt ((n : ℝ) - 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn2)
  have hsq1 : Real.sqrt ((n : ℝ) - 1) ^ 2 = (n : ℝ) - 1 := Real.sq_sqrt (le_of_lt hn1)
  have hsq2 : Real.sqrt ((n : ℝ) - 2) ^ 2 = (n : ℝ) - 2 := Real.sq_sqrt (le_of_lt hn2)
  let α : ℝ := Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1))
  let β : ℝ := (Real.sqrt ((n : ℝ) - 1))⁻¹
  let δ : ℝ := (Real.sqrt (((n : ℝ) - 2) * ((n : ℝ) - 1)))⁻¹
  have hα_form : α = Real.sqrt ((n : ℝ) - 2) / Real.sqrt ((n : ℝ) - 1) :=
    Real.sqrt_div (le_of_lt hn2) _
  have hδ_form : δ = (Real.sqrt ((n : ℝ) - 2) * Real.sqrt ((n : ℝ) - 1))⁻¹ := by
    dsimp only [δ]; rw [Real.sqrt_mul (le_of_lt hn2)]
  have hsum_n1 : ∑ k ∈ Finset.range (n - 1), (lollipopSubspaceIso n hn f : ℕ → ℂ) k =
      (Real.sqrt ((n : ℝ) - 1) : ℂ) * (f : ℕ → ℂ) 1 := by
    have hsplit : Finset.range (n - 1) = insert 0 ((Finset.range (n - 1)).erase 0) :=
      (Finset.insert_erase (Finset.mem_range.mpr (by omega))).symm
    rw [hsplit, Finset.sum_insert (Finset.notMem_erase 0 _)]
    have hrest : ∀ k ∈ (Finset.range (n - 1)).erase 0,
        (lollipopSubspaceIso n hn f : ℕ → ℂ) k =
          -(δ : ℂ) * (f : ℕ → ℂ) 0 + (β : ℂ) * (f : ℕ → ℂ) 1 := by
      intro k hk
      have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
      have hkn : k < n - 1 := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
      simp [lollipopSubspaceIso_apply, lollipopSubspaceFun, hk0, hkn, δ, β]
    rw [Finset.sum_congr rfl hrest, Finset.sum_const]
    have hcard : ((Finset.range (n - 1)).erase 0).card = n - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
      omega
    rw [hcard, nsmul_eq_mul]
    have h0 : (lollipopSubspaceIso n hn f : ℕ → ℂ) 0 =
        (α : ℂ) * (f : ℕ → ℂ) 0 + (β : ℂ) * (f : ℕ → ℂ) 1 := by
      simp [lollipopSubspaceIso_apply, lollipopSubspaceFun, α, β]
    rw [h0]
    have hcast : ((n - 2 : ℕ) : ℂ) = (((n : ℝ) - 2 : ℝ) : ℂ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; rfl
    rw [hcast]
    have hc0 : α - ((n : ℝ) - 2) * δ = 0 := by
      rw [hα_form, hδ_form]; field_simp [hs1, hs2]; linarith [hsq2]
    have hc1 : β + ((n : ℝ) - 2) * β = Real.sqrt ((n : ℝ) - 1) := by
      dsimp only [β]; field_simp [hs1]; linarith [hsq1]
    have hc0_c : (α : ℂ) + (((n : ℝ) - 2 : ℝ) : ℂ) * -(δ : ℂ) = 0 := by
      exact_mod_cast (show α + ((n : ℝ) - 2) * -δ = 0 by linarith)
    have hc1_c : (β : ℂ) + (((n : ℝ) - 2 : ℝ) : ℂ) * (β : ℂ) =
        (Real.sqrt ((n : ℝ) - 1) : ℂ) := by exact_mod_cast hc1
    linear_combination (f : ℕ → ℂ) 0 * hc0_c + (f : ℕ → ℂ) 1 * hc1_c
  have hsum_n : ∑ k ∈ Finset.range n, (lollipopSubspaceIso n hn f : ℕ → ℂ) k =
      (Real.sqrt ((n : ℝ) - 1) : ℂ) * (f : ℕ → ℂ) 1 + (f : ℕ → ℂ) 2 := by
    have hrange : Finset.range n = insert (n - 1) (Finset.range (n - 1)) := by
      rw [← Finset.range_add_one, show n - 1 + 1 = n by omega]
    rw [hrange, Finset.sum_insert (by simp [Finset.mem_range]), add_comm, hsum_n1]
    congr 1
    have h1 : n - 1 ≠ 0 := by omega
    simp [lollipopSubspaceIso_apply, lollipopSubspaceFun, h1]
  ext j
  rw [lollipopHamiltonian_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, lollipopAdjOp_apply (by omega : 2 ≤ n), rankOneProj_apply_coord,
    lollipopSubspaceIso_apply]
  have hβ_cast : ((Real.sqrt ((n : ℝ) - 1))⁻¹ : ℂ) = (β : ℂ) := by
    dsimp only [β]; rw [Complex.ofReal_inv]
  by_cases hj0 : j = 0
  · subst hj0
    have h0lt : 0 < n - 1 := by omega
    simp only [h0lt, ↓reduceIte]
    rw [hsum_n]
    simp only [lollipopSubspaceIso_apply, lollipopSubspaceFun, ↓reduceIte,
      EventuallyFreeJacobi.toOp_apply_zero, EventuallyFreeJacobi.toOp_apply_succ, lollipopJacobi,
      zero_add, hβ_cast]
    have hc0 : -α + γ * α =
        α * (γ * (((n : ℝ) - 2) / ((n : ℝ) - 1)) - 1) +
          β * (γ * Real.sqrt ((n : ℝ) - 2) / ((n : ℝ) - 1)) := by
      rw [hα_form]; dsimp only [β]
      field_simp [hs1, hs2, ne_of_gt hn1]; ring
    have hc1 : Real.sqrt ((n : ℝ) - 1) - β + γ * β =
        α * (γ * Real.sqrt ((n : ℝ) - 2) / ((n : ℝ) - 1)) +
          β * (((n : ℝ) - 2) + γ / ((n : ℝ) - 1)) := by
      rw [hα_form]; dsimp only [β]
      field_simp [hs1, hs2, ne_of_gt hn1]; rw [hsq1, hsq2]; ring
    have hc2 : (1 : ℝ) = β * Real.sqrt ((n : ℝ) - 1) := by
      dsimp only [β]; exact (inv_mul_cancel₀ hs1).symm
    have hc0_c : -(α : ℂ) + (γ : ℂ) * (α : ℂ) =
        (α : ℂ) * (((γ * (((n : ℝ) - 2) / ((n : ℝ) - 1)) - 1 : ℝ) : ℂ)) +
          (β : ℂ) * (((γ * Real.sqrt ((n : ℝ) - 2) / ((n : ℝ) - 1) : ℝ) : ℂ)) := by
      exact_mod_cast hc0
    have hc1_c : (Real.sqrt ((n : ℝ) - 1) : ℂ) - (β : ℂ) + (γ : ℂ) * (β : ℂ) =
        (α : ℂ) * (((γ * Real.sqrt ((n : ℝ) - 2) / ((n : ℝ) - 1) : ℝ) : ℂ)) +
          (β : ℂ) * (((((n : ℝ) - 2) + γ / ((n : ℝ) - 1) : ℝ) : ℂ)) := by
      exact_mod_cast hc1
    have hc2_c : (1 : ℂ) = (β : ℂ) * (Real.sqrt ((n : ℝ) - 1) : ℂ) := by exact_mod_cast hc2
    change (Real.sqrt ((n : ℝ) - 1) : ℂ) * (f : ℕ → ℂ) 1 + (f : ℕ → ℂ) 2 -
        ((α : ℂ) * (f : ℕ → ℂ) 0 + (β : ℂ) * (f : ℕ → ℂ) 1) +
        (γ : ℂ) * ((α : ℂ) * (f : ℕ → ℂ) 0 + (β : ℂ) * (f : ℕ → ℂ) 1) =
      (α : ℂ) * ((((γ * (((n : ℝ) - 2) / ((n : ℝ) - 1)) - 1 : ℝ) : ℂ)) * (f : ℕ → ℂ) 0 +
          (((γ * Real.sqrt ((n : ℝ) - 2) / ((n : ℝ) - 1) : ℝ) : ℂ)) * (f : ℕ → ℂ) 1) +
        (β : ℂ) * ((((γ * Real.sqrt ((n : ℝ) - 2) / ((n : ℝ) - 1) : ℝ) : ℂ)) * (f : ℕ → ℂ) 0 +
          (((((n : ℝ) - 2) + γ / ((n : ℝ) - 1) : ℝ) : ℂ)) * (f : ℕ → ℂ) 1 +
          (Real.sqrt ((n : ℝ) - 1) : ℂ) * (f : ℕ → ℂ) 2)
    linear_combination (f : ℕ → ℂ) 0 * hc0_c + (f : ℕ → ℂ) 1 * hc1_c + (f : ℕ → ℂ) 2 * hc2_c
  · by_cases hj1 : j < n - 1
    · simp only [hj0, hj1, ↓reduceIte, mul_zero, add_zero]
      rw [hsum_n]
      simp only [lollipopSubspaceIso_apply, lollipopSubspaceFun, hj0, hj1, ↓reduceIte,
        EventuallyFreeJacobi.toOp_apply_zero, EventuallyFreeJacobi.toOp_apply_succ, lollipopJacobi,
        zero_add, hβ_cast]
      have hc0 : δ =
          (-δ) * (γ * (((n : ℝ) - 2) / ((n : ℝ) - 1)) - 1) +
            β * (γ * Real.sqrt ((n : ℝ) - 2) / ((n : ℝ) - 1)) := by
        rw [hδ_form]; dsimp only [β]
        field_simp [hs1, hs2, ne_of_gt hn1]; rw [hsq2]; ring
      have hc1 : Real.sqrt ((n : ℝ) - 1) - β =
          (-δ) * (γ * Real.sqrt ((n : ℝ) - 2) / ((n : ℝ) - 1)) +
            β * (((n : ℝ) - 2) + γ / ((n : ℝ) - 1)) := by
        rw [hδ_form]; dsimp only [β]
        field_simp [hs1, hs2, ne_of_gt hn1]; rw [hsq1]; ring
      have hc2 : (1 : ℝ) = β * Real.sqrt ((n : ℝ) - 1) := by
        dsimp only [β]; exact (inv_mul_cancel₀ hs1).symm
      have hc0_c : (δ : ℂ) =
          -(δ : ℂ) * (((γ * (((n : ℝ) - 2) / ((n : ℝ) - 1)) - 1 : ℝ) : ℂ)) +
            (β : ℂ) * (((γ * Real.sqrt ((n : ℝ) - 2) / ((n : ℝ) - 1) : ℝ) : ℂ)) := by
        exact_mod_cast hc0
      have hc1_c : (Real.sqrt ((n : ℝ) - 1) : ℂ) - (β : ℂ) =
          -(δ : ℂ) * (((γ * Real.sqrt ((n : ℝ) - 2) / ((n : ℝ) - 1) : ℝ) : ℂ)) +
            (β : ℂ) * (((((n : ℝ) - 2) + γ / ((n : ℝ) - 1) : ℝ) : ℂ)) := by
        exact_mod_cast hc1
      have hc2_c : (1 : ℂ) = (β : ℂ) * (Real.sqrt ((n : ℝ) - 1) : ℂ) := by exact_mod_cast hc2
      change (Real.sqrt ((n : ℝ) - 1) : ℂ) * (f : ℕ → ℂ) 1 + (f : ℕ → ℂ) 2 -
          (-(δ : ℂ) * (f : ℕ → ℂ) 0 + (β : ℂ) * (f : ℕ → ℂ) 1) =
        -(δ : ℂ) * ((((γ * (((n : ℝ) - 2) / ((n : ℝ) - 1)) - 1 : ℝ) : ℂ)) * (f : ℕ → ℂ) 0 +
            (((γ * Real.sqrt ((n : ℝ) - 2) / ((n : ℝ) - 1) : ℝ) : ℂ)) * (f : ℕ → ℂ) 1) +
          (β : ℂ) * ((((γ * Real.sqrt ((n : ℝ) - 2) / ((n : ℝ) - 1) : ℝ) : ℂ)) * (f : ℕ → ℂ) 0 +
            (((((n : ℝ) - 2) + γ / ((n : ℝ) - 1) : ℝ) : ℂ)) * (f : ℕ → ℂ) 1 +
            (Real.sqrt ((n : ℝ) - 1) : ℂ) * (f : ℕ → ℂ) 2)
      linear_combination (f : ℕ → ℂ) 0 * hc0_c + (f : ℕ → ℂ) 1 * hc1_c + (f : ℕ → ℂ) 2 * hc2_c
    · by_cases hj2 : j = n - 1
      · subst hj2
        have hn0' : n ≠ 0 := by omega
        have hn_nlt : ¬ n < n - 1 := by omega
        have hidx : n - (n - 1) + 2 = 3 := by omega
        simp only [hj0, hj1, ↓reduceIte, mul_zero, add_zero]
        rw [hsum_n1]
        simp only [lollipopSubspaceIso_apply, lollipopSubspaceFun, hj0, hj1, hn0', hn_nlt,
          ↓reduceIte, Nat.sub_self, zero_add, hidx, EventuallyFreeJacobi.toOp_apply_succ,
          lollipopJacobi, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_one, one_mul]
      · have hjm1_0 : j - 1 ≠ 0 := by omega
        have hjm1_nlt : ¬ j - 1 < n - 1 := by omega
        have hjp1_0 : j + 1 ≠ 0 := by omega
        have hjp1_nlt : ¬ j + 1 < n - 1 := by omega
        obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = n + m := ⟨j - n, by omega⟩
        have hidx0 : n + m - (n - 1) + 2 = m + 3 := by omega
        have hidx1 : n + m - 1 - (n - 1) + 2 = m + 2 := by omega
        have hidx2 : n + m + 1 - (n - 1) + 2 = m + 4 := by omega
        simp only [hj0, hj1, hj2, hjm1_0, hjm1_nlt, hjp1_0, hjp1_nlt, ↓reduceIte, mul_zero,
          add_zero, lollipopSubspaceIso_apply, lollipopSubspaceFun, hidx0, hidx1, hidx2]
        rw [EventuallyFreeJacobi.toOp_apply_succ]
        simp only [lollipopJacobi, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
          add_zero]

/-! ### 3. Explicit Jost Polynomials and Table 1 Sign Values (`main.tex:386-423`) -/

/-- The rescaled quartic Jost polynomial `γ √((n - 2)/(n - 1)) · y_0(x)` (`main.tex:391-393`). -/
def lollipopJostScaledPoly (n : ℕ) (γ : ℝ) : Polynomial ℝ :=
  Polynomial.C (2 - (n : ℝ)) * Polynomial.X ^ 4 +
  Polynomial.C (((n : ℝ) - 3) * γ + 4 - 2 * (n : ℝ)) * Polynomial.X ^ 3 +
  Polynomial.C (((n : ℝ) - 3) * γ + 5 - 2 * (n : ℝ)) * Polynomial.X ^ 2 +
  Polynomial.C (3 - (n : ℝ) - γ) * Polynomial.X + 1

/-- Explicit evaluation of `lollipopJostScaledPoly n γ` at `x : ℝ`. -/
theorem lollipopJostScaledPoly_eval (n : ℕ) (γ x : ℝ) :
    (lollipopJostScaledPoly n γ).eval x =
      (2 - (n : ℝ)) * x ^ 4 +
      (((n : ℝ) - 3) * γ + 4 - 2 * (n : ℝ)) * x ^ 3 +
      (((n : ℝ) - 3) * γ + 5 - 2 * (n : ℝ)) * x ^ 2 +
      (3 - (n : ℝ) - γ) * x + 1 := by
  simp [lollipopJostScaledPoly]

/-- Explicit formulas for `y_k(x)` (`k ≥ 3`), `y_2(x)`, `y_1(x)`, and `y_0(x)` of
`lollipopJacobi n γ hn hγ` (`main.tex:386-394`). -/
theorem lollipopJacobi_jostPolys {n : ℕ} {γ : ℝ} (hn : 3 ≤ n) (hγ : 0 < γ) :
    (∀ k : ℕ, 3 ≤ k → (lollipopJacobi n γ hn hγ).jostPoly k = Polynomial.X ^ k) ∧
    (lollipopJacobi n γ hn hγ).jostPoly 2 =
      Polynomial.C ((Real.sqrt ((n : ℝ) - 1))⁻¹) * Polynomial.X ^ 2 ∧
    (lollipopJacobi n γ hn hγ).jostPoly 1 =
      Polynomial.C (γ⁻¹ * Real.sqrt (((n : ℝ) - 1) / ((n : ℝ) - 2))) *
        (Polynomial.C (2 - (n : ℝ)) * Polynomial.X ^ 3 -
          Polynomial.C (((n : ℝ) - 2) + γ / ((n : ℝ) - 1)) * Polynomial.X ^ 2 + Polynomial.X) ∧
    (lollipopJacobi n γ hn hγ).jostFunction =
      Polynomial.C (γ⁻¹ * Real.sqrt (((n : ℝ) - 1) / ((n : ℝ) - 2))) *
        lollipopJostScaledPoly n γ := by
  let J := lollipopJacobi n γ hn hγ
  have hcut : ∀ m, 2 ≤ m → J.a m = 1 ∧ J.b m = 0 := fun m hm ↦ by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [add_comm]
    exact ⟨rfl, rfl⟩
  have hyk : ∀ k : ℕ, 3 ≤ k → J.jostPoly k = Polynomial.X ^ k := fun k hk ↦
    J.jostPoly_eq_X_pow_of_cutoff hcut (by omega)
  have hdivX_pow : ∀ k : ℕ, (Polynomial.X ^ (k + 1) : Polynomial ℝ).divX = Polynomial.X ^ k := by
    intro k; ext i; simp [Polynomial.coeff_divX, Polynomial.coeff_X_pow]
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hs1 : Real.sqrt ((n : ℝ) - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn1)
  have hs2 : Real.sqrt ((n : ℝ) - 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn2)
  have hsq1 : Real.sqrt ((n : ℝ) - 1) ^ 2 = (n : ℝ) - 1 := Real.sq_sqrt (le_of_lt hn1)
  have hsq2 : Real.sqrt ((n : ℝ) - 2) ^ 2 = (n : ℝ) - 2 := Real.sq_sqrt (le_of_lt hn2)
  have hy2 : J.jostPoly 2 = Polynomial.C ((Real.sqrt ((n : ℝ) - 1))⁻¹) * Polynomial.X ^ 2 := by
    rw [J.jostPoly_recurrence 2, hyk 3 (by omega), hyk 4 (by omega), hdivX_pow 2,
      EventuallyFreeJacobi.aExt_succ]
    change Polynomial.C ((Real.sqrt ((n : ℝ) - 1))⁻¹) *
        (Polynomial.X ^ 2 + (Polynomial.X - Polynomial.C 0) * Polynomial.X ^ 3 -
          Polynomial.C 1 * Polynomial.X ^ 4) = _
    simp only [map_zero, sub_zero, map_one, one_mul]
    ring
  have hpref : (J.aExt 1)⁻¹ * (Real.sqrt ((n : ℝ) - 1))⁻¹ =
      γ⁻¹ * Real.sqrt (((n : ℝ) - 1) / ((n : ℝ) - 2)) := by
    rw [EventuallyFreeJacobi.aExt_succ]
    change (γ * Real.sqrt ((n : ℝ) - 2) / ((n : ℝ) - 1))⁻¹ * (Real.sqrt ((n : ℝ) - 1))⁻¹ = _
    rw [Real.sqrt_div (le_of_lt hn1)]
    field_simp [ne_of_gt hγ, hs1, hs2, ne_of_gt hn1]
    linarith [hsq1]
  have hy1 : J.jostPoly 1 =
      Polynomial.C (γ⁻¹ * Real.sqrt (((n : ℝ) - 1) / ((n : ℝ) - 2))) *
        (Polynomial.C (2 - (n : ℝ)) * Polynomial.X ^ 3 -
          Polynomial.C (((n : ℝ) - 2) + γ / ((n : ℝ) - 1)) * Polynomial.X ^ 2 + Polynomial.X) := by
    rw [J.jostPoly_recurrence 1, hy2, hyk 3 (by omega)]
    have hdiv2 : (Polynomial.C ((Real.sqrt ((n : ℝ) - 1))⁻¹) * Polynomial.X ^ 2).divX =
        Polynomial.C ((Real.sqrt ((n : ℝ) - 1))⁻¹) * Polynomial.X := by
      ext i
      simp only [Polynomial.coeff_divX, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X]
      rcases i with _ | _ | i <;> simp
    rw [hdiv2]
    have hmul_a1 : (J.a 1 : ℝ) = (Real.sqrt ((n : ℝ) - 1))⁻¹ * ((n : ℝ) - 1) := by
      change Real.sqrt ((n : ℝ) - 1) = _
      field_simp [hs1]; linarith [hsq1]
    have hstep : Polynomial.C ((J.aExt 1)⁻¹) *
        (Polynomial.C ((Real.sqrt ((n : ℝ) - 1))⁻¹) * Polynomial.X +
          (Polynomial.X - Polynomial.C (J.b 1)) *
            (Polynomial.C ((Real.sqrt ((n : ℝ) - 1))⁻¹) * Polynomial.X ^ 2) -
          Polynomial.C (J.a 1) * Polynomial.X ^ 3) =
        Polynomial.C ((J.aExt 1)⁻¹ * (Real.sqrt ((n : ℝ) - 1))⁻¹) *
          (Polynomial.C (2 - (n : ℝ)) * Polynomial.X ^ 3 -
            Polynomial.C (J.b 1) * Polynomial.X ^ 2 + Polynomial.X) := by
      rw [hmul_a1, map_mul, map_mul, map_sub, map_sub]
      simp only [map_ofNat, map_one]
      ring
    rw [hstep, hpref]
    rfl
  have hy0 : J.jostFunction =
      Polynomial.C (γ⁻¹ * Real.sqrt (((n : ℝ) - 1) / ((n : ℝ) - 2))) *
        lollipopJostScaledPoly n γ := by
    rw [EventuallyFreeJacobi.jostFunction_eq_jostPoly_zero, J.jostPoly_recurrence 0, hy1, hy2]
    let p : ℝ := γ⁻¹ * Real.sqrt (((n : ℝ) - 1) / ((n : ℝ) - 2))
    have hdiv1 : (Polynomial.C p * (Polynomial.C (2 - (n : ℝ)) * Polynomial.X ^ 3 -
        Polynomial.C (((n : ℝ) - 2) + γ / ((n : ℝ) - 1)) * Polynomial.X ^ 2 + Polynomial.X)).divX =
        Polynomial.C p * (Polynomial.C (2 - (n : ℝ)) * Polynomial.X ^ 2 -
          Polynomial.C (((n : ℝ) - 2) + γ / ((n : ℝ) - 1)) * Polynomial.X + 1) := by
      ext i
      simp only [Polynomial.coeff_divX, Polynomial.coeff_C_mul, Polynomial.coeff_add,
        Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
      rcases i with _ | _ | _ | i <;> simp
    rw [hdiv1]
    have ha0_eq : J.a 0 * (Real.sqrt ((n : ℝ) - 1))⁻¹ =
        p * (γ ^ 2 * ((n : ℝ) - 2) / ((n : ℝ) - 1) ^ 2) := by
      change (γ * Real.sqrt ((n : ℝ) - 2) / ((n : ℝ) - 1)) * (Real.sqrt ((n : ℝ) - 1))⁻¹ =
        γ⁻¹ * Real.sqrt (((n : ℝ) - 1) / ((n : ℝ) - 2)) *
          (γ ^ 2 * ((n : ℝ) - 2) / ((n : ℝ) - 1) ^ 2)
      rw [Real.sqrt_div (le_of_lt hn1)]
      field_simp [ne_of_gt hγ, hs1, hs2, ne_of_gt hn1]
      nlinarith [hsq1, hsq2]
    rw [EventuallyFreeJacobi.aExt_zero, inv_one, map_one, one_mul]
    have hJb0 : J.b 0 = γ * (((n : ℝ) - 2) / ((n : ℝ) - 1)) - 1 := rfl
    rw [hJb0]
    have hterm : Polynomial.C (J.a 0) *
        (Polynomial.C ((Real.sqrt ((n : ℝ) - 1))⁻¹) * Polynomial.X ^ 2) =
        Polynomial.C p * Polynomial.C (γ ^ 2 * ((n : ℝ) - 2) / ((n : ℝ) - 1) ^ 2) *
          Polynomial.X ^ 2 := by
      rw [← mul_assoc, ← Polynomial.C_mul, ha0_eq, Polynomial.C_mul]
    rw [hterm]
    have hcoeff3 : -(γ * (((n : ℝ) - 2) / ((n : ℝ) - 1)) - 1) * (2 - (n : ℝ)) -
        (((n : ℝ) - 2) + γ / ((n : ℝ) - 1)) = ((n : ℝ) - 3) * γ + 4 - 2 * (n : ℝ) := by
      field_simp [ne_of_gt hn1]; ring
    have hcoeff2 : (2 - (n : ℝ)) + 1 +
        (γ * (((n : ℝ) - 2) / ((n : ℝ) - 1)) - 1) * (((n : ℝ) - 2) + γ / ((n : ℝ) - 1)) -
        γ ^ 2 * ((n : ℝ) - 2) / ((n : ℝ) - 1) ^ 2 = ((n : ℝ) - 3) * γ + 5 - 2 * (n : ℝ) := by
      field_simp [ne_of_gt hn1]; ring
    have hcoeff1 : -(((n : ℝ) - 2) + γ / ((n : ℝ) - 1)) -
        (γ * (((n : ℝ) - 2) / ((n : ℝ) - 1)) - 1) = 3 - (n : ℝ) - γ := by
      field_simp [ne_of_gt hn1]; ring
    unfold lollipopJostScaledPoly
    change Polynomial.C p * _ + _ - _ = Polynomial.C p * _
    have hfactor :
        Polynomial.C p * (Polynomial.C (2 - (n : ℝ)) * Polynomial.X ^ 2 -
            Polynomial.C (((n : ℝ) - 2) + γ / ((n : ℝ) - 1)) * Polynomial.X + 1) +
          (Polynomial.X - Polynomial.C (γ * (((n : ℝ) - 2) / ((n : ℝ) - 1)) - 1)) *
            (Polynomial.C p * (Polynomial.C (2 - (n : ℝ)) * Polynomial.X ^ 3 -
              Polynomial.C (((n : ℝ) - 2) + γ / ((n : ℝ) - 1)) * Polynomial.X ^ 2 +
              Polynomial.X)) -
          Polynomial.C p * Polynomial.C (γ ^ 2 * ((n : ℝ) - 2) / ((n : ℝ) - 1) ^ 2) *
            Polynomial.X ^ 2 =
        Polynomial.C p *
          (Polynomial.C (2 - (n : ℝ)) * Polynomial.X ^ 4 +
            Polynomial.C (-(γ * (((n : ℝ) - 2) / ((n : ℝ) - 1)) - 1) * (2 - (n : ℝ)) -
              (((n : ℝ) - 2) + γ / ((n : ℝ) - 1))) * Polynomial.X ^ 3 +
            Polynomial.C ((2 - (n : ℝ)) + 1 +
              (γ * (((n : ℝ) - 2) / ((n : ℝ) - 1)) - 1) * (((n : ℝ) - 2) + γ / ((n : ℝ) - 1)) -
              γ ^ 2 * ((n : ℝ) - 2) / ((n : ℝ) - 1) ^ 2) * Polynomial.X ^ 2 +
            Polynomial.C (-(((n : ℝ) - 2) + γ / ((n : ℝ) - 1)) -
              (γ * (((n : ℝ) - 2) / ((n : ℝ) - 1)) - 1)) * Polynomial.X + 1) := by
      simp only [map_add, map_sub, map_mul, map_neg, map_one]
      ring
    rw [hfactor, hcoeff3, hcoeff2, hcoeff1]
  exact ⟨hyk, hy2, hy1, hy0⟩

/-- Explicit Jost function formula for `lollipopJacobi` (`main.tex:390-394`). -/
theorem lollipopJacobi_jostFunction {n : ℕ} {γ : ℝ} (hn : 3 ≤ n) (hγ : 0 < γ) :
    (lollipopJacobi n γ hn hγ).jostFunction =
      Polynomial.C (γ⁻¹ * Real.sqrt (((n : ℝ) - 1) / ((n : ℝ) - 2))) *
        lollipopJostScaledPoly n γ :=
  (lollipopJacobi_jostPolys hn hγ).2.2.2

/-- Exact sign values at `x = -1`, `x = 1/n`, and `x = 1` (Table 1, `main.tex:413-423`). -/
theorem lollipopJostScaledPoly_table_values {γ : ℕ → ℝ} {C : ℝ} (hγ : ∀ n, |γ n - n| ≤ C) :
    (∀ n, (lollipopJostScaledPoly n (γ n)).eval (-1) = γ n + 1) ∧
    (∀ᶠ n : ℕ in atTop, 0 < (lollipopJostScaledPoly n (γ n)).eval (-1)) ∧
    (∀ᶠ n : ℕ in atTop, (lollipopJostScaledPoly n (γ n)).eval ((n : ℝ)⁻¹) < 0) ∧
    (∀ᶠ n : ℕ in atTop, 0 < (lollipopJostScaledPoly n (γ n)).eval 1) := by
  have hneg1 : ∀ n, (lollipopJostScaledPoly n (γ n)).eval (-1) = γ n + 1 := fun n ↦ by
    rw [lollipopJostScaledPoly_eval]; ring
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hγ 0)
  refine ⟨hneg1, ?_, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (Nat.ceil C + 2)] with n hn
    rw [hneg1]
    have h1 : C + 2 ≤ (n : ℝ) := by
      have := Nat.le_ceil C
      have : (Nat.ceil C + 2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h2 := (abs_le.mp (hγ n)).1
    linarith
  · filter_upwards [eventually_ge_atTop (Nat.ceil (4 * C + 10) + 2)] with n hn
    have hn_ge : 4 * C + 12 ≤ (n : ℝ) := by
      have := Nat.le_ceil (4 * C + 10)
      have : (Nat.ceil (4 * C + 10) + 2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    let c : ℝ := γ n - n
    have hc : |c| ≤ C := hγ n
    have hγ_eq : γ n = (n : ℝ) + c := by dsimp only [c]; ring
    have hmul : (n : ℝ) ^ 4 * (lollipopJostScaledPoly n (γ n)).eval ((n : ℝ)⁻¹) =
        -(n : ℝ) ^ 3 - 2 * c * (n : ℝ) ^ 2 + (3 - 3 * c) * (n : ℝ) + 2 := by
      rw [lollipopJostScaledPoly_eval, hγ_eq]
      field_simp [ne_of_gt hn_pos]
      ring
    have hneg : -(n : ℝ) ^ 3 - 2 * c * (n : ℝ) ^ 2 + (3 - 3 * c) * (n : ℝ) + 2 < 0 := by
      have hc1 := (abs_le.mp hc).1
      have hc2 := (abs_le.mp hc).2
      have h1 : -2 * c * (n : ℝ) ^ 2 ≤ 2 * C * (n : ℝ) ^ 2 := by nlinarith
      have h2 : (3 - 3 * c) * (n : ℝ) ≤ (3 + 3 * C) * (n : ℝ) := by nlinarith
      nlinarith [sq_nonneg (n : ℝ)]
    have hpow : 0 < (n : ℝ) ^ 4 := pow_pos hn_pos 4
    nlinarith
  · filter_upwards [eventually_ge_atTop (Nat.ceil C + 10)] with n hn
    have hn_ge : C + 10 ≤ (n : ℝ) := by
      have := Nat.le_ceil C
      have : (Nat.ceil C + 10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h1 := (abs_le.mp (hγ n)).1
    rw [lollipopJostScaledPoly_eval]
    have hsim : (2 - (n : ℝ)) * 1 ^ 4 + (((n : ℝ) - 3) * γ n + 4 - 2 * (n : ℝ)) * 1 ^ 3 +
        (((n : ℝ) - 3) * γ n + 5 - 2 * (n : ℝ)) * 1 ^ 2 + (3 - (n : ℝ) - γ n) * 1 + 1 =
        (2 * (n : ℝ) - 7) * γ n + 15 - 6 * (n : ℝ) := by ring
    rw [hsim]
    nlinarith

end Papers.arxiv_2301_07251
