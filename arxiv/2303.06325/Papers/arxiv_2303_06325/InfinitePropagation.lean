module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksis Vuoksenmaa, "Dynamics of the
   infinite discrete nonlinear Schr\"odinger equation", arXiv:2303.06325 (v1),
   https://arxiv.org/abs/2303.06325v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06325.LocalParticleDensity

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Infinite-Lattice Local Particle Number Control and Power-Law Norm Propagation

Extension of exponential growth control for the localized particle number `N_{ε, x}(ψ_t)` to
infinite-lattice discrete nonlinear Schrödinger (DNLS) trajectories locally bounded in `U_q`,
together with finite-horizon propagation of power-law weighted norms (`X_p`), proved under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2303_06325.infiniteLocalParticleNumber`,
  `Papers.arxiv_2303_06325.summable_infiniteLocalParticleNumber_of_mem_expSpace`,
  `Papers.arxiv_2303_06325.norm_sq_le_infiniteLocalParticleNumber` — infinite-lattice localized
  particle number `N_{ε, x}(ψ)` on `ℤ^d`, its summability on `U_q` (`2q < ε`), and pointwise
  domination of `|ψ(x)|^2`.
* `Papers.arxiv_2303_06325.infinite_local_particle_number_le` — exponential growth bound
  `N_{ε, x}(ψ_t) ≤ e^{ε̃ t} N_{ε, x}(ψ_0)` along infinite-lattice DNLS solutions locally bounded
  in `U_q`.
* `Papers.arxiv_2303_06325.powerLawPropConstInf`,
  `Papers.arxiv_2303_06325.powerLawNorm_of_isSolution_expBounded` — finite-horizon propagation
  of `X_p` norms along infinite-lattice DNLS solutions locally bounded in `U_q`.

## Source correspondence

* `arXiv:2303.06325v1`, Section 3, Remark 3.3 (lines 439–441): infinite-lattice version of the
  local particle number bound via summable exponential weights.
* `arXiv:2303.06325v1`, Section 5 (line 600): finite-horizon `X_{1/2}` (and general `X_p`)
  boundedness along infinite-lattice DNLS solutions.

## Formalization Notes

None in this module.
-/

public section

open scoped BigOperators ComplexConjugate Topology
open Complex Filter Set

namespace Papers.arxiv_2303_06325

/-! ### Infinite-lattice local particle number and `X_p` propagation -/

/-- Infinite-lattice local particle number
`N_{ε, x}(ψ) = ∑_{y ∈ ℤ^d} e^{-ε |x - y|_∞} |ψ(y)|^2` centered at `x ∈ ℤ^d`. -/
noncomputable def infiniteLocalParticleNumber {d : ℕ} (ε : ℝ) (x : Fin d → ℤ)
    (ψ : (Fin d → ℤ) → ℂ) : ℝ :=
  ∑' y : Fin d → ℤ, Real.exp (-ε * (latticeInfNorm (x - y) : ℝ)) * ‖ψ y‖ ^ 2

theorem infiniteLocalParticleNumber_def {d : ℕ} (ε : ℝ) (x : Fin d → ℤ)
    (ψ : (Fin d → ℤ) → ℂ) :
    infiniteLocalParticleNumber ε x ψ =
      ∑' y : Fin d → ℤ, Real.exp (-ε * (latticeInfNorm (x - y) : ℝ)) * ‖ψ y‖ ^ 2 := by
  rfl

theorem infiniteLocalParticleNumber_nonneg {d : ℕ} (ε : ℝ) (x : Fin d → ℤ)
    (ψ : (Fin d → ℤ) → ℂ) :
    0 ≤ infiniteLocalParticleNumber ε x ψ := by
  rw [infiniteLocalParticleNumber_def]
  exact tsum_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

private lemma norm_le_of_mem_expSpace_le {d : ℕ} {q M : ℝ} {φ : (Fin d → ℤ) → ℂ}
    (hφ : φ ∈ expSpace d q) (hM : expNorm d q φ ≤ M) (y : Fin d → ℤ) :
    ‖φ y‖ ≤ M * Real.exp (q * (latticeInfNorm y : ℝ)) := by
  have hφ_w : φ ∈ weightedSpace (expWeight d q) := by simpa using hφ
  have hle : ‖φ y‖ * expWeight d q y ≤ M :=
    (mul_weight_le_weightedNorm hφ_w y).trans (by rwa [← expNorm_def])
  simp only [expWeight_apply] at hle
  calc ‖φ y‖
      = (‖φ y‖ * Real.exp (-q * (latticeInfNorm y : ℝ))) *
          Real.exp (q * (latticeInfNorm y : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add]
        simp
    _ ≤ M * Real.exp (q * (latticeInfNorm y : ℝ)) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

private lemma summable_exp_neg_sub {d : ℕ} {a : ℝ} (ha : 0 < a) (x : Fin d → ℤ) :
    Summable fun y : Fin d → ℤ ↦ Real.exp (-a * (latticeInfNorm (x - y) : ℝ)) :=
  (Equiv.summable_iff (Equiv.subLeft x)
    (f := fun w : Fin d → ℤ ↦ Real.exp (-a * (latticeInfNorm w : ℝ)))).mpr
    (summable_exp_neg_latticeInfNorm ha)

/-- Summability of the localized particle-number series on `ℤ^d` for any `φ ∈ U_q` when `0 ≤ q`
and `2q < ε`. -/
theorem summable_infiniteLocalParticleNumber_of_mem_expSpace {d : ℕ} {q ε : ℝ}
    (hq : 0 ≤ q) (hε : 2 * q < ε) (x : Fin d → ℤ)
    {φ : (Fin d → ℤ) → ℂ} (hφ : φ ∈ expSpace d q) :
    Summable fun y : Fin d → ℤ ↦
      Real.exp (-ε * (latticeInfNorm (x - y) : ℝ)) * ‖φ y‖ ^ 2 := by
  let M : ℝ := expNorm d q φ
  let C : ℝ := M ^ 2 * Real.exp (2 * q * (latticeInfNorm x : ℝ))
  have hmaj : Summable fun y : Fin d → ℤ ↦
      C * Real.exp (-(ε - 2 * q) * (latticeInfNorm (x - y) : ℝ)) :=
    (summable_exp_neg_sub (by linarith) x).mul_left C
  refine Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (fun y ↦ ?_) hmaj
  have hy_norm := norm_le_of_mem_expSpace_le hφ le_rfl y
  have htri : latticeInfNorm y ≤ latticeInfNorm x + latticeInfNorm (x - y) := by
    have h := latticeInfNorm_add_le x (y - x)
    rwa [show x + (y - x) = y by abel, latticeInfNorm_sub_comm y x] at h
  have htri_cast : (latticeInfNorm y : ℝ) ≤
      (latticeInfNorm x : ℝ) + (latticeInfNorm (x - y) : ℝ) := by
    exact_mod_cast htri
  have hsq : ‖φ y‖ ^ 2 ≤ M ^ 2 * Real.exp (2 * q * (latticeInfNorm y : ℝ)) := by
    calc ‖φ y‖ ^ 2
        ≤ (M * Real.exp (q * (latticeInfNorm y : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hy_norm 2
      _ = M ^ 2 * Real.exp (2 * q * (latticeInfNorm y : ℝ)) := by
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2; ring
  calc Real.exp (-ε * (latticeInfNorm (x - y) : ℝ)) * ‖φ y‖ ^ 2
      ≤ Real.exp (-ε * (latticeInfNorm (x - y) : ℝ)) *
          (M ^ 2 * Real.exp (2 * q * (latticeInfNorm y : ℝ))) :=
        mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
    _ = M ^ 2 * Real.exp (2 * q * (latticeInfNorm y : ℝ) - ε * (latticeInfNorm (x - y) : ℝ)) := by
        rw [mul_left_comm, ← Real.exp_add]; ring_nf
    _ ≤ M ^ 2 * Real.exp (2 * q * (latticeInfNorm x : ℝ) +
          (-(ε - 2 * q) * (latticeInfNorm (x - y) : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg M)
        nlinarith
    _ = C * Real.exp (-(ε - 2 * q) * (latticeInfNorm (x - y) : ℝ)) := by
        dsimp [C]; rw [Real.exp_add]; ring

/-- Pointwise domination `|φ(x)|^2 ≤ N_{ε, x}(φ)` on `ℤ^d` whenever the local particle number
series is summable. -/
theorem norm_sq_le_infiniteLocalParticleNumber {d : ℕ} {ε : ℝ} {x : Fin d → ℤ}
    {φ : (Fin d → ℤ) → ℂ}
    (hsum : Summable fun y : Fin d → ℤ ↦
      Real.exp (-ε * (latticeInfNorm (x - y) : ℝ)) * ‖φ y‖ ^ 2) :
    ‖φ x‖ ^ 2 ≤ infiniteLocalParticleNumber ε x φ := by
  have hx := hsum.le_tsum x fun y _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  simpa [infiniteLocalParticleNumber_def] using hx

private noncomputable def infiniteFluxTerm {d : ℕ} (ℓ : ℕ) (α : (Fin d → ℤ) → ℝ)
    (y : Fin d → ℤ) (φ : (Fin d → ℤ) → ℂ) : ℝ :=
  ∑ z ∈ latticeBall d 0 ℓ, α z * (I * (φ y * conj (φ (y - z)) - conj (φ y) * φ (y - z))).re

private lemma hasDerivAt_infinite_site_norm_sq {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ} {lam : ℝ}
    (hα_range : HasInteractionRange ℓ α)
    {ψ₀ : (Fin d → ℤ) → ℂ} {ψ : ℝ → (Fin d → ℤ) → ℂ}
    (hsol : IsSolution α lam ψ₀ ψ) (y : Fin d → ℤ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun τ ↦ ‖ψ τ y‖ ^ 2) (infiniteFluxTerm ℓ α y (ψ s)) s := by
  have hy_within := ((isSolution_iff α lam ψ₀ ψ).mp hsol).2.2 y s hs.le
  have hy : HasDerivAt (fun τ ↦ ψ τ y) (-I * dnlsRHS α lam (ψ s) y) s :=
    hy_within.hasDerivAt (Ici_mem_nhds hs)
  have hsq := hasDerivAt_norm_sq_complex hy
  convert hsq using 1
  rw [dnlsRHS_eq_sum hα_range, dnls_norm_sq_deriv_algebra, infiniteFluxTerm]
  rw [map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
    Complex.re_sum]
  symm
  refine Finset.sum_bij (fun x' _ ↦ y - x') ?_ ?_ ?_ ?_
  · intro x' hx'
    rw [mem_latticeBall_iff, zero_sub, latticeInfNorm_neg]
    exact mem_latticeBall_iff.mp hx'
  · intro x₁ _ x₂ _ h
    have : y - (y - x₁) = y - (y - x₂) := congr_arg (y - ·) h
    simpa using this
  · intro z hz
    refine ⟨y - z, ?_, by abel⟩
    rw [mem_latticeBall_iff] at hz ⊢
    rw [zero_sub, latticeInfNorm_neg] at hz
    rwa [show y - (y - z) = z by abel]
  · intro x' _
    simp only [map_mul, conj_ofReal]
    have hsub : y - (y - x') = x' := by abel
    have halg : I * (ψ s y * ((α (y - x') : ℂ) * conj (ψ s x')) -
        conj (ψ s y) * ((α (y - x') : ℂ) * ψ s x')) =
        (α (y - x') : ℂ) *
          (I * (ψ s y * conj (ψ s x') - conj (ψ s y) * ψ s x')) := by ring
    rw [halg, Complex.re_ofReal_mul, hsub]

private lemma abs_tsum_infiniteFluxTerm_le {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α)
    {ε : ℝ} (hε : 0 ≤ ε) (x : Fin d → ℤ) {φ : (Fin d → ℤ) → ℂ}
    (hsum_N : Summable fun y : Fin d → ℤ ↦
      Real.exp (-ε * (latticeInfNorm (x - y) : ℝ)) * ‖φ y‖ ^ 2) :
    |∑' y : Fin d → ℤ,
        Real.exp (-ε * (latticeInfNorm (x - y) : ℝ)) * infiniteFluxTerm ℓ α y φ| ≤
      localGrowthRate d ℓ α ε * infiniteLocalParticleNumber ε x φ := by
  let K₀ : ℝ := ε * (ℓ : ℝ) * Real.exp (ε * (ℓ : ℝ) / 2)
  have hK₀ : 0 ≤ K₀ := by positivity
  let J : (Fin d → ℤ) → (Fin d → ℤ) → ℝ :=
    fun y w ↦ (I * (φ y * conj (φ w) - conj (φ y) * φ w)).re
  have hsum_shift : ∀ z : Fin d → ℤ,
      Summable fun y : Fin d → ℤ ↦
        Real.exp (-ε * (latticeInfNorm (x - (y - z)) : ℝ)) * ‖φ (y - z)‖ ^ 2 :=
    fun z ↦ (Equiv.summable_iff (Equiv.subRight z)
      (f := fun w ↦ Real.exp (-ε * (latticeInfNorm (x - w) : ℝ)) * ‖φ w‖ ^ 2)).mpr hsum_N
  have htsum_shift : ∀ z : Fin d → ℤ,
      (∑' y : Fin d → ℤ,
        Real.exp (-ε * (latticeInfNorm (x - (y - z)) : ℝ)) * ‖φ (y - z)‖ ^ 2) =
      infiniteLocalParticleNumber ε x φ := by
    intro z
    rw [infiniteLocalParticleNumber_def]
    exact Equiv.tsum_eq (Equiv.subRight z)
      fun w ↦ Real.exp (-ε * (latticeInfNorm (x - w) : ℝ)) * ‖φ w‖ ^ 2
  have hterm_summable : ∀ z ∈ latticeBall d 0 ℓ,
      Summable fun y : Fin d → ℤ ↦
        Real.exp (-ε * (latticeInfNorm (x - y) : ℝ)) * J y (y - z) := by
    intro z hz
    rw [mem_latticeBall_iff, zero_sub, latticeInfNorm_neg] at hz
    have hmaj : Summable fun y : Fin d → ℤ ↦
        Real.exp (ε * (ℓ : ℝ)) *
          (Real.exp (-ε * (latticeInfNorm (x - y) : ℝ)) * ‖φ y‖ ^ 2 +
            Real.exp (-ε * (latticeInfNorm (x - (y - z)) : ℝ)) * ‖φ (y - z)‖ ^ 2) :=
      (hsum_N.add (hsum_shift z)).mul_left _
    refine Summable.of_norm_bounded hmaj fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have htri : latticeInfNorm (x - (y - z)) ≤ latticeInfNorm (x - y) + ℓ := by
      have h := latticeInfNorm_add_le (x - y) z
      rw [show (x - y) + z = x - (y - z) by abel] at h
      exact h.trans (Nat.add_le_add_left hz _)
    have htri_cast : (latticeInfNorm (x - (y - z)) : ℝ) ≤
        (latticeInfNorm (x - y) : ℝ) + (ℓ : ℝ) := by
      exact_mod_cast htri
    have hexp_le : Real.exp (-ε * (latticeInfNorm (x - y) : ℝ)) ≤
        Real.exp (ε * (ℓ : ℝ)) *
          Real.exp (-(ε / 2) * (latticeInfNorm (x - y) : ℝ)) *
          Real.exp (-(ε / 2) * (latticeInfNorm (x - (y - z)) : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hj := abs_re_mul_I_sub_conj_le (φ y) (φ (y - z))
    set uy : ℝ := Real.exp (-(ε / 2) * (latticeInfNorm (x - y) : ℝ)) * ‖φ y‖
    set uw : ℝ := Real.exp (-(ε / 2) * (latticeInfNorm (x - (y - z)) : ℝ)) * ‖φ (y - z)‖
    have hamgm : 2 * uy * uw ≤ uy ^ 2 + uw ^ 2 := by nlinarith [sq_nonneg (uy - uw)]
    have huy : uy ^ 2 = Real.exp (-ε * (latticeInfNorm (x - y) : ℝ)) * ‖φ y‖ ^ 2 := by
      dsimp [uy]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    have huw : uw ^ 2 = Real.exp (-ε * (latticeInfNorm (x - (y - z)) : ℝ)) * ‖φ (y - z)‖ ^ 2 := by
      dsimp [uw]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    calc Real.exp (-ε * (latticeInfNorm (x - y) : ℝ)) * |J y (y - z)|
        ≤ (Real.exp (ε * (ℓ : ℝ)) *
            Real.exp (-(ε / 2) * (latticeInfNorm (x - y) : ℝ)) *
            Real.exp (-(ε / 2) * (latticeInfNorm (x - (y - z)) : ℝ))) *
          (2 * ‖φ y‖ * ‖φ (y - z)‖) :=
          mul_le_mul hexp_le hj (abs_nonneg _) (by positivity)
      _ = Real.exp (ε * (ℓ : ℝ)) * (2 * uy * uw) := by dsimp [uy, uw]; ring
      _ ≤ Real.exp (ε * (ℓ : ℝ)) * (uy ^ 2 + uw ^ 2) :=
          mul_le_mul_of_nonneg_left hamgm (Real.exp_pos _).le
      _ = Real.exp (ε * (ℓ : ℝ)) *
            (Real.exp (-ε * (latticeInfNorm (x - y) : ℝ)) * ‖φ y‖ ^ 2 +
              Real.exp (-ε * (latticeInfNorm (x - (y - z)) : ℝ)) * ‖φ (y - z)‖ ^ 2) := by
          rw [huy, huw]
  let S : ℝ := ∑' y : Fin d → ℤ,
    Real.exp (-ε * (latticeInfNorm (x - y) : ℝ)) * infiniteFluxTerm ℓ α y φ
  have hS_eq1 : S = ∑ z ∈ latticeBall d 0 ℓ,
      α z * ∑' y : Fin d → ℤ, Real.exp (-ε * (latticeInfNorm (x - y) : ℝ)) * J y (y - z) := by
    dsimp [S, infiniteFluxTerm]
    simp_rw [Finset.mul_sum]
    rw [Summable.tsum_finsetSum fun z hz ↦ ?_]
    · refine Finset.sum_congr rfl fun z _ ↦ ?_
      have heq : (fun y : Fin d → ℤ ↦
          Real.exp (-ε * (latticeInfNorm (x - y) : ℝ)) * (α z * J y (y - z))) =
          fun y ↦ α z * (Real.exp (-ε * (latticeInfNorm (x - y) : ℝ)) * J y (y - z)) := by
        ext y; ring
      rw [heq, tsum_mul_left]
    · have := (hterm_summable z hz).mul_left (α z)
      exact this.congr fun y ↦ by ring
  have hS_eq2 : S = ∑ z ∈ latticeBall d 0 ℓ,
      α z * ∑' y : Fin d → ℤ,
        -(Real.exp (-ε * (latticeInfNorm (x - (y - z)) : ℝ)) * J y (y - z)) := by
    rw [hS_eq1]
    refine Finset.sum_bij (fun z _ ↦ -z) ?_ ?_ ?_ ?_
    · intro z hz
      rw [mem_latticeBall_iff, zero_sub, latticeInfNorm_neg] at hz ⊢
      simpa using hz
    · intro z₁ _ z₂ _ h
      exact neg_injective h
    · intro z hz
      refine ⟨-z, ?_, neg_neg z⟩
      rw [mem_latticeBall_iff, zero_sub, latticeInfNorm_neg] at hz ⊢
      simpa using hz
    · intro z _
      rw [hα_even z]
      congr 1
      have hshift := Equiv.tsum_eq (Equiv.subRight (-z))
        fun w : Fin d → ℤ ↦ Real.exp (-ε * (latticeInfNorm (x - w) : ℝ)) * J w (w - z)
      rw [← hshift]
      refine tsum_congr fun y ↦ ?_
      dsimp [J]
      simp only [Equiv.subRight_apply]
      have hsub : y - -z - z = y := by abel
      rw [hsub, re_mul_I_sub_conj_swap (φ y) (φ (y - -z))]
      ring
  have hS_half : S = (1 / 2) * ∑ z ∈ latticeBall d 0 ℓ,
      α z * ∑' y : Fin d → ℤ,
        (Real.exp (-ε * (latticeInfNorm (x - y) : ℝ)) -
          Real.exp (-ε * (latticeInfNorm (x - (y - z)) : ℝ))) * J y (y - z) := by
    have h2S : 2 * S = ∑ z ∈ latticeBall d 0 ℓ,
        α z * ∑' y : Fin d → ℤ,
          (Real.exp (-ε * (latticeInfNorm (x - y) : ℝ)) -
            Real.exp (-ε * (latticeInfNorm (x - (y - z)) : ℝ))) * J y (y - z) := by
      calc 2 * S = S + S := two_mul S
        _ = _ := by
          nth_rw 1 [hS_eq1]
          rw [hS_eq2, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          have hs1 := hterm_summable z hz
          have hs2 : Summable fun y : Fin d → ℤ ↦
              -(Real.exp (-ε * (latticeInfNorm (x - (y - z)) : ℝ)) * J y (y - z)) := by
            have hneg_mem : -z ∈ latticeBall d 0 ℓ := by
              rw [mem_latticeBall_iff, zero_sub, latticeInfNorm_neg] at hz ⊢
              simpa using hz
            have hbase := hterm_summable (-z) hneg_mem
            have hcomp := (Equiv.summable_iff (Equiv.subRight z)
              (f := fun w : Fin d → ℤ ↦
                Real.exp (-ε * (latticeInfNorm (x - w) : ℝ)) * J w (w - (-z)))).mpr hbase
            refine hcomp.congr fun y ↦ ?_
            dsimp [J]
            simp only [Equiv.subRight_apply]
            have hadd : y - z - -z = y := by abel
            rw [hadd, re_mul_I_sub_conj_swap (φ y) (φ (y - z))]
            ring
          rw [← mul_add, ← hs1.tsum_add hs2]
          congr 1
          refine tsum_congr fun y ↦ by ring
    linarith
  change |S| ≤ _
  rw [hS_half, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hz_bound : ∀ z ∈ latticeBall d 0 ℓ,
      |α z * ∑' y : Fin d → ℤ,
        (Real.exp (-ε * (latticeInfNorm (x - y) : ℝ)) -
          Real.exp (-ε * (latticeInfNorm (x - (y - z)) : ℝ))) * J y (y - z)| ≤
      |α z| * (2 * K₀ * infiniteLocalParticleNumber ε x φ) := by
    intro z hz
    rw [mem_latticeBall_iff, zero_sub, latticeInfNorm_neg] at hz
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hmaj_z : Summable fun y : Fin d → ℤ ↦
        K₀ * (Real.exp (-ε * (latticeInfNorm (x - y) : ℝ)) * ‖φ y‖ ^ 2 +
          Real.exp (-ε * (latticeInfNorm (x - (y - z)) : ℝ)) * ‖φ (y - z)‖ ^ 2) :=
      (hsum_N.add (hsum_shift z)).mul_left K₀
    have hpt_z : ∀ y : Fin d → ℤ,
        ‖(Real.exp (-ε * (latticeInfNorm (x - y) : ℝ)) -
          Real.exp (-ε * (latticeInfNorm (x - (y - z)) : ℝ))) * J y (y - z)‖ ≤
        K₀ * (Real.exp (-ε * (latticeInfNorm (x - y) : ℝ)) * ‖φ y‖ ^ 2 +
          Real.exp (-ε * (latticeInfNorm (x - (y - z)) : ℝ)) * ‖φ (y - z)‖ ^ 2) := by
      intro y
      rw [Real.norm_eq_abs, abs_mul]
      have ha_le : latticeInfNorm (x - y) ≤ latticeInfNorm (x - (y - z)) + ℓ := by
        have h := latticeInfNorm_add_le (x - (y - z)) (-z)
        rw [show (x - (y - z)) + (-z) = x - y by abel, latticeInfNorm_neg] at h
        exact h.trans (Nat.add_le_add_left hz _)
      have hb_le : latticeInfNorm (x - (y - z)) ≤ latticeInfNorm (x - y) + ℓ := by
        have h := latticeInfNorm_add_le (x - y) z
        rw [show (x - y) + z = x - (y - z) by abel] at h
        exact h.trans (Nat.add_le_add_left hz _)
      have habs_diff :
          |(latticeInfNorm (x - y) : ℝ) - (latticeInfNorm (x - (y - z)) : ℝ)| ≤ (ℓ : ℝ) := by
        rw [abs_le]
        have ha_c : (latticeInfNorm (x - y) : ℝ) ≤
            (latticeInfNorm (x - (y - z)) : ℝ) + (ℓ : ℝ) := by exact_mod_cast ha_le
        have hb_c : (latticeInfNorm (x - (y - z)) : ℝ) ≤
            (latticeInfNorm (x - y) : ℝ) + (ℓ : ℝ) := by exact_mod_cast hb_le
        exact ⟨by linarith, by linarith⟩
      have hexp := exp_diff_bound_of_abs_sub_le hε (Nat.cast_nonneg ℓ) habs_diff
      have hj := abs_re_mul_I_sub_conj_le (φ y) (φ (y - z))
      set uy : ℝ := Real.exp (-(ε / 2) * (latticeInfNorm (x - y) : ℝ)) * ‖φ y‖
      set uw : ℝ := Real.exp (-(ε / 2) * (latticeInfNorm (x - (y - z)) : ℝ)) * ‖φ (y - z)‖
      have hamgm : 2 * uy * uw ≤ uy ^ 2 + uw ^ 2 := by nlinarith [sq_nonneg (uy - uw)]
      have huy : uy ^ 2 = Real.exp (-ε * (latticeInfNorm (x - y) : ℝ)) * ‖φ y‖ ^ 2 := by
        dsimp [uy]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
      have huw : uw ^ 2 = Real.exp (-ε * (latticeInfNorm (x - (y - z)) : ℝ)) * ‖φ (y - z)‖ ^ 2 := by
        dsimp [uw]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
      calc |Real.exp (-ε * (latticeInfNorm (x - y) : ℝ)) -
              Real.exp (-ε * (latticeInfNorm (x - (y - z)) : ℝ))| * |J y (y - z)|
          ≤ (K₀ * Real.exp (-(ε / 2) * (latticeInfNorm (x - y) : ℝ)) *
              Real.exp (-(ε / 2) * (latticeInfNorm (x - (y - z)) : ℝ))) *
            (2 * ‖φ y‖ * ‖φ (y - z)‖) :=
            mul_le_mul hexp hj (abs_nonneg _) (by positivity)
        _ = K₀ * (2 * uy * uw) := by dsimp [uy, uw]; ring
        _ ≤ K₀ * (uy ^ 2 + uw ^ 2) := mul_le_mul_of_nonneg_left hamgm hK₀
        _ = K₀ * (Real.exp (-ε * (latticeInfNorm (x - y) : ℝ)) * ‖φ y‖ ^ 2 +
              Real.exp (-ε * (latticeInfNorm (x - (y - z)) : ℝ)) * ‖φ (y - z)‖ ^ 2) := by
            rw [huy, huw]
    have hnorm_sum : Summable fun y : Fin d → ℤ ↦
        ‖(Real.exp (-ε * (latticeInfNorm (x - y) : ℝ)) -
          Real.exp (-ε * (latticeInfNorm (x - (y - z)) : ℝ))) * J y (y - z)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt_z hmaj_z
    have hnorm_tsum := norm_tsum_le_tsum_norm hnorm_sum
    rw [Real.norm_eq_abs] at hnorm_tsum
    calc |∑' y : Fin d → ℤ,
            (Real.exp (-ε * (latticeInfNorm (x - y) : ℝ)) -
              Real.exp (-ε * (latticeInfNorm (x - (y - z)) : ℝ))) * J y (y - z)|
        ≤ ∑' y : Fin d → ℤ,
            ‖(Real.exp (-ε * (latticeInfNorm (x - y) : ℝ)) -
              Real.exp (-ε * (latticeInfNorm (x - (y - z)) : ℝ))) * J y (y - z)‖ := hnorm_tsum
      _ ≤ ∑' y : Fin d → ℤ,
            K₀ * (Real.exp (-ε * (latticeInfNorm (x - y) : ℝ)) * ‖φ y‖ ^ 2 +
              Real.exp (-ε * (latticeInfNorm (x - (y - z)) : ℝ)) * ‖φ (y - z)‖ ^ 2) :=
          hnorm_sum.tsum_le_tsum hpt_z hmaj_z
      _ = K₀ * (infiniteLocalParticleNumber ε x φ + infiniteLocalParticleNumber ε x φ) := by
          rw [tsum_mul_left, hsum_N.tsum_add (hsum_shift z), ← infiniteLocalParticleNumber_def,
            htsum_shift z]
      _ = 2 * K₀ * infiniteLocalParticleNumber ε x φ := by ring
  have hsum_ball : (∑ z ∈ latticeBall d 0 ℓ, |α z|) ≤
      ((2 * ℓ + 1) ^ d : ℝ) * hoppingSupNorm ℓ α := by
    calc ∑ z ∈ latticeBall d 0 ℓ, |α z|
        ≤ ∑ _z ∈ latticeBall d 0 ℓ, hoppingSupNorm ℓ α :=
          Finset.sum_le_sum fun z _ ↦ abs_apply_le_hoppingSupNorm hα_range z
      _ = ((2 * ℓ + 1) ^ d : ℝ) * hoppingSupNorm ℓ α := by simp
  have hsum_le : |∑ z ∈ latticeBall d 0 ℓ,
      α z * ∑' y : Fin d → ℤ,
        (Real.exp (-ε * (latticeInfNorm (x - y) : ℝ)) -
          Real.exp (-ε * (latticeInfNorm (x - (y - z)) : ℝ))) * J y (y - z)| ≤
      2 * localGrowthRate d ℓ α ε * infiniteLocalParticleNumber ε x φ := by
    calc |∑ z ∈ latticeBall d 0 ℓ, _|
        ≤ ∑ z ∈ latticeBall d 0 ℓ, |α z| * (2 * K₀ * infiniteLocalParticleNumber ε x φ) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hz_bound)
      _ = (∑ z ∈ latticeBall d 0 ℓ, |α z|) * (2 * K₀ * infiniteLocalParticleNumber ε x φ) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (((2 * ℓ + 1) ^ d : ℝ) * hoppingSupNorm ℓ α) *
            (2 * K₀ * infiniteLocalParticleNumber ε x φ) :=
          mul_le_mul_of_nonneg_right hsum_ball
            (mul_nonneg (by positivity) (infiniteLocalParticleNumber_nonneg ε x φ))
      _ = 2 * localGrowthRate d ℓ α ε * infiniteLocalParticleNumber ε x φ := by
          dsimp [K₀]; rw [localGrowthRate_def]; ring
  linarith

/-- Infinite-lattice extension of the local particle number bound
`N_{ε, x}(ψ_t) ≤ e^{ε̃ t} N_{ε, x}(ψ_0)` for any DNLS solution locally bounded in `U_q` on `[0, T]`
with `0 ≤ q` and `2q < ε`. -/
theorem infinite_local_particle_number_le {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ} {lam : ℝ}
    {ψ₀ : (Fin d → ℤ) → ℂ} {ψ : ℝ → (Fin d → ℤ) → ℂ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α)
    (hsol : IsSolution α lam ψ₀ ψ)
    {q ε T : ℝ} (hq : 0 ≤ q) (hε : 2 * q < ε) (hT : 0 ≤ T)
    (hbdd : ∃ Mq : ℝ, ∀ s ∈ Icc 0 T, ψ s ∈ expSpace d q ∧ expNorm d q (ψ s) ≤ Mq)
    (x : Fin d → ℤ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    infiniteLocalParticleNumber ε x (ψ t) ≤
      Real.exp (localGrowthRate d ℓ α ε * t) * infiniteLocalParticleNumber ε x ψ₀ := by
  have hsol_iff := (isSolution_iff α lam ψ₀ ψ).mp hsol
  have h0_eq : ψ 0 = ψ₀ := funext hsol_iff.1
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [h0_eq]
  · rcases hbdd with ⟨Mq, hMq⟩
    have hMq_nn : 0 ≤ Mq := by
      have ⟨h0_mem, h0_le⟩ := hMq 0 ⟨le_rfl, hT⟩
      have h0_w : ψ 0 ∈ weightedSpace (expWeight d q) := by simpa using h0_mem
      exact (weightedNorm_nonneg (fun u ↦ (expWeight_pos d q u).le) h0_w).trans
        (by rwa [← expNorm_def])
    have hε_nn : 0 ≤ ε := by linarith
    let g : (Fin d → ℤ) → ℝ → ℝ :=
      fun y s ↦ Real.exp (-ε * (latticeInfNorm (x - y) : ℝ)) * ‖ψ s y‖ ^ 2
    let g' : (Fin d → ℤ) → ℝ → ℝ :=
      fun y s ↦ Real.exp (-ε * (latticeInfNorm (x - y) : ℝ)) * infiniteFluxTerm ℓ α y (ψ s)
    let C₀ : ℝ := Mq ^ 2 * Real.exp (2 * q * (latticeInfNorm x : ℝ))
    let u₀ : (Fin d → ℤ) → ℝ :=
      fun y ↦ C₀ * Real.exp (-(ε - 2 * q) * (latticeInfNorm (x - y) : ℝ))
    have hu₀_sum : Summable u₀ := (summable_exp_neg_sub (by linarith) x).mul_left C₀
    have hpt_norm : ∀ s ∈ Icc 0 T, ∀ y : Fin d → ℤ,
        ‖ψ s y‖ ≤ Mq * Real.exp (q * (latticeInfNorm y : ℝ)) :=
      fun s hs y ↦ norm_le_of_mem_expSpace_le (hMq s hs).1 (hMq s hs).2 y
    have hxy_le : ∀ y : Fin d → ℤ,
        Real.exp (q * (latticeInfNorm y : ℝ)) ≤
          Real.exp (q * (latticeInfNorm x : ℝ)) *
            Real.exp (q * (latticeInfNorm (x - y) : ℝ)) := by
      intro y
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have htri : latticeInfNorm y ≤ latticeInfNorm x + latticeInfNorm (x - y) := by
        have h := latticeInfNorm_add_le x (y - x)
        rwa [show x + (y - x) = y by abel, latticeInfNorm_sub_comm y x] at h
      have htri_c : (latticeInfNorm y : ℝ) ≤
          (latticeInfNorm x : ℝ) + (latticeInfNorm (x - y) : ℝ) := by exact_mod_cast htri
      nlinarith
    have hg_bound : ∀ y : Fin d → ℤ, ∀ s ∈ Icc 0 t, ‖g y s‖ ≤ u₀ y := by
      intro y s hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
      have hny : ‖ψ s y‖ ≤
          Mq * Real.exp (q * (latticeInfNorm x : ℝ)) *
            Real.exp (q * (latticeInfNorm (x - y) : ℝ)) := by
        calc ‖ψ s y‖
            ≤ Mq * Real.exp (q * (latticeInfNorm y : ℝ)) := hpt_norm s hsT y
          _ ≤ Mq * (Real.exp (q * (latticeInfNorm x : ℝ)) *
                Real.exp (q * (latticeInfNorm (x - y) : ℝ))) :=
              mul_le_mul_of_nonneg_left (hxy_le y) hMq_nn
          _ = Mq * Real.exp (q * (latticeInfNorm x : ℝ)) *
                Real.exp (q * (latticeInfNorm (x - y) : ℝ)) := by ring
      have hsq : ‖ψ s y‖ ^ 2 ≤
          C₀ * Real.exp (2 * q * (latticeInfNorm (x - y) : ℝ)) := by
        calc ‖ψ s y‖ ^ 2
            ≤ (Mq * Real.exp (q * (latticeInfNorm x : ℝ)) *
                Real.exp (q * (latticeInfNorm (x - y) : ℝ))) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hny 2
          _ = C₀ * Real.exp (2 * q * (latticeInfNorm (x - y) : ℝ)) := by
              dsimp [C₀]; rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
              ring_nf
      calc Real.exp (-ε * (latticeInfNorm (x - y) : ℝ)) * ‖ψ s y‖ ^ 2
          ≤ Real.exp (-ε * (latticeInfNorm (x - y) : ℝ)) *
              (C₀ * Real.exp (2 * q * (latticeInfNorm (x - y) : ℝ))) :=
            mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
        _ = u₀ y := by
            dsimp [u₀]; rw [mul_left_comm, ← Real.exp_add]; ring_nf
    let C₁ : ℝ := 2 * ((2 * ℓ + 1) ^ d : ℝ) * hoppingSupNorm ℓ α *
      Real.exp (q * (ℓ : ℝ)) * C₀
    let u₁ : (Fin d → ℤ) → ℝ :=
      fun y ↦ C₁ * Real.exp (-(ε - 2 * q) * (latticeInfNorm (x - y) : ℝ))
    have hu₁_sum : Summable u₁ := (summable_exp_neg_sub (by linarith) x).mul_left C₁
    have hg'_bound : ∀ y : Fin d → ℤ, ∀ s ∈ Ioo 0 t, ‖g' y s‖ ≤ u₁ y := by
      intro y s hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hflux_le : |infiniteFluxTerm ℓ α y (ψ s)| ≤
          2 * ((2 * ℓ + 1) ^ d : ℝ) * hoppingSupNorm ℓ α * Real.exp (q * (ℓ : ℝ)) *
            C₀ * Real.exp (2 * q * (latticeInfNorm (x - y) : ℝ)) := by
        dsimp [infiniteFluxTerm]
        have hz_le : ∀ z ∈ latticeBall d 0 ℓ,
            |α z * (I * (ψ s y * conj (ψ s (y - z)) - conj (ψ s y) * ψ s (y - z))).re| ≤
            hoppingSupNorm ℓ α *
              (2 * Real.exp (q * (ℓ : ℝ)) * C₀ *
                Real.exp (2 * q * (latticeInfNorm (x - y) : ℝ))) := by
          intro z hz
          rw [mem_latticeBall_iff, zero_sub, latticeInfNorm_neg] at hz
          rw [abs_mul]
          refine mul_le_mul (abs_apply_le_hoppingSupNorm hα_range z) ?_ (abs_nonneg _)
            (hoppingSupNorm_nonneg ℓ α)
          have hj := abs_re_mul_I_sub_conj_le (ψ s y) (ψ s (y - z))
          have hny : ‖ψ s y‖ ≤
              Mq * Real.exp (q * (latticeInfNorm x : ℝ)) *
                Real.exp (q * (latticeInfNorm (x - y) : ℝ)) := by
            calc ‖ψ s y‖
                ≤ Mq * Real.exp (q * (latticeInfNorm y : ℝ)) := hpt_norm s hsT y
              _ ≤ Mq * (Real.exp (q * (latticeInfNorm x : ℝ)) *
                    Real.exp (q * (latticeInfNorm (x - y) : ℝ))) :=
                  mul_le_mul_of_nonneg_left (hxy_le y) hMq_nn
              _ = _ := by ring
          have hyz_tri : latticeInfNorm (y - z) ≤
              latticeInfNorm x + latticeInfNorm (x - y) + ℓ := by
            have h1 := latticeInfNorm_add_le y (-z)
            rw [show y + -z = y - z by abel, latticeInfNorm_neg] at h1
            have h2 := latticeInfNorm_add_le x (y - x)
            rw [show x + (y - x) = y by abel, latticeInfNorm_sub_comm y x] at h2
            omega
          have hyz_c : (latticeInfNorm (y - z) : ℝ) ≤
              (latticeInfNorm x : ℝ) + (latticeInfNorm (x - y) : ℝ) + (ℓ : ℝ) := by
            exact_mod_cast hyz_tri
          have hnyz : ‖ψ s (y - z)‖ ≤
              Mq * Real.exp (q * (latticeInfNorm x : ℝ)) * Real.exp (q * (ℓ : ℝ)) *
                Real.exp (q * (latticeInfNorm (x - y) : ℝ)) := by
            calc ‖ψ s (y - z)‖
                ≤ Mq * Real.exp (q * (latticeInfNorm (y - z) : ℝ)) := hpt_norm s hsT (y - z)
              _ ≤ Mq * Real.exp (q * ((latticeInfNorm x : ℝ) +
                    (latticeInfNorm (x - y) : ℝ) + (ℓ : ℝ))) :=
                  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hMq_nn
              _ = Mq * Real.exp (q * (latticeInfNorm x : ℝ)) * Real.exp (q * (ℓ : ℝ)) *
                    Real.exp (q * (latticeInfNorm (x - y) : ℝ)) := by
                  rw [mul_add, mul_add, Real.exp_add, Real.exp_add]; ring
          calc |(I * (ψ s y * conj (ψ s (y - z)) - conj (ψ s y) * ψ s (y - z))).re|
              ≤ 2 * ‖ψ s y‖ * ‖ψ s (y - z)‖ := hj
            _ ≤ 2 * (Mq * Real.exp (q * (latticeInfNorm x : ℝ)) *
                  Real.exp (q * (latticeInfNorm (x - y) : ℝ))) *
                (Mq * Real.exp (q * (latticeInfNorm x : ℝ)) * Real.exp (q * (ℓ : ℝ)) *
                  Real.exp (q * (latticeInfNorm (x - y) : ℝ))) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hny two_pos.le) hnyz
                  (norm_nonneg _) (by positivity)
            _ = 2 * Real.exp (q * (ℓ : ℝ)) * C₀ *
                  Real.exp (2 * q * (latticeInfNorm (x - y) : ℝ)) := by
                dsimp [C₀]
                have hsq1 : Real.exp (q * (latticeInfNorm x : ℝ)) *
                    Real.exp (q * (latticeInfNorm x : ℝ)) =
                    Real.exp (2 * q * (latticeInfNorm x : ℝ)) := by
                  rw [← Real.exp_add]; ring_nf
                have hsq2 : Real.exp (q * (latticeInfNorm (x - y) : ℝ)) *
                    Real.exp (q * (latticeInfNorm (x - y) : ℝ)) =
                    Real.exp (2 * q * (latticeInfNorm (x - y) : ℝ)) := by
                  rw [← Real.exp_add]; ring_nf
                calc 2 * (Mq * Real.exp (q * (latticeInfNorm x : ℝ)) *
                        Real.exp (q * (latticeInfNorm (x - y) : ℝ))) *
                      (Mq * Real.exp (q * (latticeInfNorm x : ℝ)) * Real.exp (q * (ℓ : ℝ)) *
                        Real.exp (q * (latticeInfNorm (x - y) : ℝ)))
                    = 2 * Real.exp (q * (ℓ : ℝ)) * (Mq ^ 2 *
                        (Real.exp (q * (latticeInfNorm x : ℝ)) *
                          Real.exp (q * (latticeInfNorm x : ℝ)))) *
                        (Real.exp (q * (latticeInfNorm (x - y) : ℝ)) *
                          Real.exp (q * (latticeInfNorm (x - y) : ℝ))) := by ring
                  _ = _ := by rw [hsq1, hsq2]
        calc |∑ z ∈ latticeBall d 0 ℓ, _|
            ≤ ∑ _z ∈ latticeBall d 0 ℓ,
                hoppingSupNorm ℓ α *
                  (2 * Real.exp (q * (ℓ : ℝ)) * C₀ *
                    Real.exp (2 * q * (latticeInfNorm (x - y) : ℝ))) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hz_le)
          _ = 2 * ((2 * ℓ + 1) ^ d : ℝ) * hoppingSupNorm ℓ α * Real.exp (q * (ℓ : ℝ)) *
                C₀ * Real.exp (2 * q * (latticeInfNorm (x - y) : ℝ)) := by
              simp; ring
      calc Real.exp (-ε * (latticeInfNorm (x - y) : ℝ)) * |infiniteFluxTerm ℓ α y (ψ s)|
          ≤ Real.exp (-ε * (latticeInfNorm (x - y) : ℝ)) *
              (2 * ((2 * ℓ + 1) ^ d : ℝ) * hoppingSupNorm ℓ α * Real.exp (q * (ℓ : ℝ)) *
                C₀ * Real.exp (2 * q * (latticeInfNorm (x - y) : ℝ))) :=
            mul_le_mul_of_nonneg_left hflux_le (Real.exp_pos _).le
        _ = u₁ y := by
            dsimp [u₁, C₁]
            rw [mul_left_comm, ← Real.exp_add]
            ring_nf
    let F : ℝ → ℝ := fun s ↦ infiniteLocalParticleNumber ε x (ψ s)
    let F' : ℝ → ℝ := fun s ↦ ∑' y : Fin d → ℤ, g' y s
    have hF_cont : ContinuousOn F (Icc 0 t) := by
      have hF_eq : F = fun s ↦ ∑' y : Fin d → ℤ, g y s := by
        ext s; exact infiniteLocalParticleNumber_def ε x (ψ s)
      rw [hF_eq]
      refine continuousOn_tsum (fun y ↦ ?_) hu₀_sum hg_bound
      have hc1 := (hsol_iff.2.1 y).continuousOn.mono
        (Icc_subset_Ici_self : Icc (0 : ℝ) t ⊆ Ici 0)
      exact continuousOn_const.mul (hc1.norm.pow 2)
    have hF_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt F (F' s) s := by
      intro s hs
      have hF_eq : F = fun τ ↦ ∑' y : Fin d → ℤ, g y τ := by
        ext τ; exact infiniteLocalParticleNumber_def ε x (ψ τ)
      rw [hF_eq]
      have hmid : t / 2 ∈ Ioo 0 t := ⟨by linarith, by linarith⟩
      have hmid_T : t / 2 ∈ Icc 0 T := ⟨by linarith, by linarith [ht.2]⟩
      refine hasDerivAt_tsum_of_isPreconnected hu₁_sum isOpen_Ioo isPreconnected_Ioo
        (fun y τ hτ ↦ ?_) hg'_bound hmid
        (summable_infiniteLocalParticleNumber_of_mem_expSpace hq hε x (hMq (t / 2) hmid_T).1) hs
      exact (hasDerivAt_infinite_site_norm_sq hα_range hsol y hτ.1).const_mul _
    have hF_bound : ∀ s ∈ Ioo 0 t, F' s ≤ localGrowthRate d ℓ α ε * F s := by
      intro s hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      have hsum_s := summable_infiniteLocalParticleNumber_of_mem_expSpace hq hε x (hMq s hsT).1
      exact (le_abs_self _).trans (abs_tsum_infiniteFluxTerm_le hα_even hα_range hε_nn x hsum_s)
    have hle := le_exp_mul_of_deriv_le ht.1 hF_cont hF_deriv hF_bound
    simpa [F, h0_eq] using hle

private lemma tsum_sq_le_sq_tsum {ι : Type*} {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hsum : Summable a) :
    (∑' i, a i ^ 2) ≤ (∑' i, a i) ^ 2 := by
  refine Real.tsum_le_of_sum_le (fun i ↦ sq_nonneg (a i)) fun s ↦ ?_
  calc ∑ i ∈ s, a i ^ 2
      ≤ (∑ i ∈ s, a i) ^ 2 := sum_sq_le_sq_sum_nonneg s a fun i _ ↦ ha i
    _ ≤ (∑' i, a i) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ ha i)
          (hsum.sum_le_tsum s fun i _ ↦ ha i) 2

/-- Propagation constant
`∑_{u ∈ ℤ^d} e^{-((q + 1 / (4ℓ)) / 2) |u|_∞} (1 + √d |u|_∞)^{|p|}` for infinite-lattice DNLS
solutions in `X_p` that are locally bounded in `U_q`. -/
noncomputable def powerLawPropConstInf (d ℓ : ℕ) (q p : ℝ) : ℝ :=
  ∑' u : Fin d → ℤ,
    Real.exp (-((q + 1 / (4 * (ℓ : ℝ))) / 2) * (latticeInfNorm u : ℝ)) *
      (1 + Real.sqrt d * (latticeInfNorm u : ℝ)) ^ |p|

theorem powerLawPropConstInf_def (d ℓ : ℕ) (q p : ℝ) :
    powerLawPropConstInf d ℓ q p =
      ∑' u : Fin d → ℤ,
        Real.exp (-((q + 1 / (4 * (ℓ : ℝ))) / 2) * (latticeInfNorm u : ℝ)) *
          (1 + Real.sqrt d * (latticeInfNorm u : ℝ)) ^ |p| := by
  rfl

theorem powerLawPropConstInf_nonneg (d ℓ : ℕ) (q p : ℝ) : 0 ≤ powerLawPropConstInf d ℓ q p := by
  rw [powerLawPropConstInf_def]
  exact tsum_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by positivity) _)

/-- Finite-horizon propagation of the `X_p` norm (`p ∈ ℝ`) along any infinite-lattice DNLS
solution with `ψ₀ ∈ X_p` that is locally bounded in `U_q` on `[0, T]` for
`q ∈ (0, 1 / (4ℓ))`. -/
theorem powerLawNorm_of_isSolution_expBounded {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ} {lam : ℝ}
    {ψ₀ : (Fin d → ℤ) → ℂ} {ψ : ℝ → (Fin d → ℤ) → ℂ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α) (hℓ : 0 < ℓ)
    (hsol : IsSolution α lam ψ₀ ψ)
    {q p T : ℝ} (hq : q ∈ Ioo 0 (1 / (4 * (ℓ : ℝ)))) (hT : 0 ≤ T)
    (hbdd : ∃ Mq : ℝ, ∀ s ∈ Icc 0 T, ψ s ∈ expSpace d q ∧ expNorm d q (ψ s) ≤ Mq)
    (hψ₀ : ψ₀ ∈ powerLawSpace d p)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ψ t ∈ powerLawSpace d p ∧
      powerLawNorm d p (ψ t) ≤
        powerLawPropConstInf d ℓ q p *
          Real.exp (localGrowthRate d ℓ α (q + 1 / (4 * (ℓ : ℝ))) * t) *
          powerLawNorm d p ψ₀ := by
  have hψ₀_w : ψ₀ ∈ weightedSpace (powerLawWeight d p) := by simpa using hψ₀
  have hnorm_nn : 0 ≤ powerLawNorm d p ψ₀ := by
    rw [powerLawNorm_def]
    exact weightedNorm_nonneg (fun u ↦ (powerLawWeight_pos d p u).le) hψ₀_w
  let ε : ℝ := q + 1 / (4 * (ℓ : ℝ))
  have _hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have h2q : 2 * q < ε := by dsimp [ε]; linarith [hq.2]
  have hε_pos : 0 < ε := by linarith [hq.1]
  have hε_half : 0 < ε / 2 := half_pos hε_pos
  let B : ℝ := powerLawPropConstInf d ℓ q p *
    Real.exp (localGrowthRate d ℓ α ε * t) * powerLawNorm d p ψ₀
  have hgoal_iff : (ψ t ∈ powerLawSpace d p ∧ powerLawNorm d p (ψ t) ≤ B) ↔
      0 ≤ B ∧ ∀ x : Fin d → ℤ, ‖ψ t x‖ * powerLawWeight d p x ≤ B := by
    rw [powerLawNorm_def]
    exact Iff.trans (and_congr_left' (by simp))
      (mem_weightedSpace_and_weightedNorm_le_iff (fun u ↦ (powerLawWeight_pos d p u).le) _ _)
  rw [hgoal_iff]
  refine ⟨mul_nonneg (mul_nonneg (powerLawPropConstInf_nonneg d ℓ q p) (Real.exp_pos _).le)
    hnorm_nn, fun x ↦ ?_⟩
  rcases hbdd with ⟨Mq, hMq⟩
  have hsum_t := summable_infiniteLocalParticleNumber_of_mem_expSpace hq.1.le h2q x (hMq t ht).1
  have hinf_le := infinite_local_particle_number_le hα_even hα_range hsol hq.1.le h2q hT
    ⟨Mq, hMq⟩ x ht
  let a : (Fin d → ℤ) → ℝ :=
    fun y ↦ Real.exp (-(ε / 2) * (latticeInfNorm (x - y) : ℝ)) * ‖ψ₀ y‖
  have ha_nn : ∀ y, 0 ≤ a y := fun y ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have ha_weight_le : ∀ y : Fin d → ℤ,
      a y * powerLawWeight d p x ≤
        Real.exp (-(ε / 2) * (latticeInfNorm (x - y) : ℝ)) *
          (1 + Real.sqrt d * (latticeInfNorm (x - y) : ℝ)) ^ |p| * powerLawNorm d p ψ₀ := by
    intro y
    have hBA : japaneseBracket y ≤
        japaneseBracket x * (1 + Real.sqrt d * (latticeInfNorm (x - y) : ℝ)) := by
      have h := japaneseBracket_add_le x (y - x)
      rwa [show x + (y - x) = y by abel, latticeInfNorm_sub_comm y x] at h
    have hAB : japaneseBracket x ≤
        japaneseBracket y * (1 + Real.sqrt d * (latticeInfNorm (x - y) : ℝ)) := by
      have h := japaneseBracket_add_le y (x - y)
      rwa [show y + (x - y) = x by abel] at h
    have hratio := ratio_rpow_le_of_mul_bounds (japaneseBracket_pos x) (japaneseBracket_pos y)
      hBA hAB p
    have hy_norm : ‖ψ₀ y‖ * powerLawWeight d p y ≤ powerLawNorm d p ψ₀ := by
      rw [powerLawNorm_def]
      exact mul_weight_le_weightedNorm hψ₀_w y
    have hpy_pos : 0 < powerLawWeight d p y := powerLawWeight_pos d p y
    have hrewrite : a y * powerLawWeight d p x =
        Real.exp (-(ε / 2) * (latticeInfNorm (x - y) : ℝ)) *
          (powerLawWeight d p x / powerLawWeight d p y) *
          (‖ψ₀ y‖ * powerLawWeight d p y) := by
      dsimp [a]
      field_simp [hpy_pos.ne']
    rw [hrewrite]
    have hratio' : powerLawWeight d p x / powerLawWeight d p y ≤
        (1 + Real.sqrt d * (latticeInfNorm (x - y) : ℝ)) ^ |p| := by
      simpa [powerLawWeight_apply] using hratio
    exact mul_le_mul (mul_le_mul_of_nonneg_left hratio' (Real.exp_pos _).le) hy_norm
      (mul_nonneg (norm_nonneg _) hpy_pos.le) (by positivity)
  have hmaj_sum : Summable fun y : Fin d → ℤ ↦
      Real.exp (-(ε / 2) * (latticeInfNorm (x - y) : ℝ)) *
        (1 + Real.sqrt d * (latticeInfNorm (x - y) : ℝ)) ^ |p| * powerLawNorm d p ψ₀ :=
    (Equiv.summable_iff (Equiv.subLeft x)
      (f := fun u : Fin d → ℤ ↦
        Real.exp (-(ε / 2) * (latticeInfNorm u : ℝ)) *
          (1 + Real.sqrt d * (latticeInfNorm u : ℝ)) ^ |p| * powerLawNorm d p ψ₀)).mpr
      ((summable_exp_neg_mul_rpow_latticeInfNorm hε_half).mul_right _)
  have ha_w_sum : Summable fun y : Fin d → ℤ ↦ a y * powerLawWeight d p x :=
    Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (ha_nn y) (powerLawWeight_pos d p x).le)
      ha_weight_le hmaj_sum
  have ha_sum : Summable a := by
    have hpx : powerLawWeight d p x ≠ 0 := (powerLawWeight_pos d p x).ne'
    exact (ha_w_sum.mul_right (powerLawWeight d p x)⁻¹).congr fun y ↦ by
      rw [mul_assoc, mul_inv_cancel₀ hpx, mul_one]
  have ha_sq_eq : infiniteLocalParticleNumber ε x ψ₀ = ∑' y : Fin d → ℤ, a y ^ 2 := by
    rw [infiniteLocalParticleNumber_def]
    refine tsum_congr fun y ↦ ?_
    dsimp [a]
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2; ring
  have hK_nn : 0 ≤ localGrowthRate d ℓ α ε * t :=
    mul_nonneg (localGrowthRate_nonneg hε_pos.le) ht.1
  have hexp_le : Real.exp (localGrowthRate d ℓ α ε * t) ≤
      (Real.exp (localGrowthRate d ℓ α ε * t)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by push_cast; linarith)
  have hsq_pt : ‖ψ t x‖ ^ 2 ≤
      (Real.exp (localGrowthRate d ℓ α ε * t) * ∑' y : Fin d → ℤ, a y) ^ 2 := by
    calc ‖ψ t x‖ ^ 2
        ≤ infiniteLocalParticleNumber ε x (ψ t) := norm_sq_le_infiniteLocalParticleNumber hsum_t
      _ ≤ Real.exp (localGrowthRate d ℓ α ε * t) * infiniteLocalParticleNumber ε x ψ₀ := hinf_le
      _ = Real.exp (localGrowthRate d ℓ α ε * t) * ∑' y : Fin d → ℤ, a y ^ 2 := by rw [ha_sq_eq]
      _ ≤ (Real.exp (localGrowthRate d ℓ α ε * t)) ^ 2 * (∑' y : Fin d → ℤ, a y) ^ 2 :=
          mul_le_mul hexp_le (tsum_sq_le_sq_tsum ha_nn ha_sum)
            (tsum_nonneg fun _ ↦ sq_nonneg _) (by positivity)
      _ = (Real.exp (localGrowthRate d ℓ α ε * t) * ∑' y : Fin d → ℤ, a y) ^ 2 := by ring
  have hrhs_nn : 0 ≤ Real.exp (localGrowthRate d ℓ α ε * t) * ∑' y : Fin d → ℤ, a y :=
    mul_nonneg (Real.exp_pos _).le (tsum_nonneg ha_nn)
  have hpt : ‖ψ t x‖ ≤ Real.exp (localGrowthRate d ℓ α ε * t) * ∑' y : Fin d → ℤ, a y := by
    rw [sq_le_sq, abs_of_nonneg (norm_nonneg _), abs_of_nonneg hrhs_nn] at hsq_pt
    exact hsq_pt
  have htsum_w_le : (∑' y : Fin d → ℤ, a y) * powerLawWeight d p x ≤
      powerLawPropConstInf d ℓ q p * powerLawNorm d p ψ₀ := by
    rw [← tsum_mul_right]
    calc ∑' y : Fin d → ℤ, a y * powerLawWeight d p x
        ≤ ∑' y : Fin d → ℤ,
            Real.exp (-(ε / 2) * (latticeInfNorm (x - y) : ℝ)) *
              (1 + Real.sqrt d * (latticeInfNorm (x - y) : ℝ)) ^ |p| *
              powerLawNorm d p ψ₀ :=
          ha_w_sum.tsum_le_tsum ha_weight_le hmaj_sum
      _ = (∑' y : Fin d → ℤ,
            Real.exp (-(ε / 2) * (latticeInfNorm (x - y) : ℝ)) *
              (1 + Real.sqrt d * (latticeInfNorm (x - y) : ℝ)) ^ |p|) *
            powerLawNorm d p ψ₀ := tsum_mul_right
      _ = powerLawPropConstInf d ℓ q p * powerLawNorm d p ψ₀ := by
          congr 1
          rw [powerLawPropConstInf_def]
          exact Equiv.tsum_eq (Equiv.subLeft x) fun u ↦
            Real.exp (-(ε / 2) * (latticeInfNorm u : ℝ)) *
              (1 + Real.sqrt d * (latticeInfNorm u : ℝ)) ^ |p|
  calc ‖ψ t x‖ * powerLawWeight d p x
      ≤ (Real.exp (localGrowthRate d ℓ α ε * t) * ∑' y : Fin d → ℤ, a y) *
          powerLawWeight d p x :=
        mul_le_mul_of_nonneg_right hpt (powerLawWeight_pos d p x).le
    _ = Real.exp (localGrowthRate d ℓ α ε * t) *
          ((∑' y : Fin d → ℤ, a y) * powerLawWeight d p x) := by ring
    _ ≤ Real.exp (localGrowthRate d ℓ α ε * t) *
          (powerLawPropConstInf d ℓ q p * powerLawNorm d p ψ₀) :=
        mul_le_mul_of_nonneg_left htsum_w_le (Real.exp_pos _).le
    _ = B := by dsimp [B]; ring

end Papers.arxiv_2303_06325
