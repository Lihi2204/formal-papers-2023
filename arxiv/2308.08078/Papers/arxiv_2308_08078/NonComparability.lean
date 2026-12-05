module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David M. Ambrose, Milton C. Lopes Filho,
   Helena J. Nussenzveig Lopes, "Existence and analyticity of solutions of the
   Kuramoto-Sivashinsky equation with singular data", arXiv:2308.08078,
   https://arxiv.org/abs/2308.08078, DOI: https://doi.org/10.1017/prm.2024.106. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.Pseudomeasure.StripAnalyticity
public import Papers.arxiv_2308_08078.Pseudomeasure1D
public import Papers.arxiv_2308_08078.Pseudomeasure2D
public import Papers.arxiv_2308_08078.WienerExistence

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Non-Comparability of $Y^{-1}$ and $PM^{(n-1)-p}$, Strip-Radius Counterexample, and Non-Vacuity

This module formalizes three components for the Kuramoto-Sivashinsky equation with singular data
(Ambrose--Lopes Filho--Nussenzveig Lopes, `arXiv:2308.08078`):

1. **Non-comparability of the Wiener and pseudomeasure data spaces**: for $n \in \{1, 2\}$ and
   $0 < p < 1/2$, we construct explicit real-valued, zero-mean periodic distributions proving both
   $PM^{(n-1)-p} \not\subset Y^{-1}$ and $Y^{-1} \not\subset PM^{-1/2}$ (hence
   $Y^{-1} \not\subset PM^{(n-1)-p}$).
2. **Counterexample for the unrescaled strip radius on $[0, L_i]$**: for $n = 1$,
   $L_1 = \pi$ (which satisfies Case A, $L_1 < 2\pi$), and any $\rho > 0$, we construct a
   real-valued, zero-mean periodic distribution with Fourier decay $e^{-\rho |k|}$ whose physical
   holomorphic extension on $[0, \pi]$ blows up at $z = -i(\rho / 2)$ and admits no $\pi$-periodic
   holomorphic extension on `periodicStrip 1 R` for any $R > \rho / 2$ (in particular $R = \rho$).
3. **Joint non-vacuity witnesses**: we exhibit nonzero, real-valued, zero-mean initial data in
   both Case A ($L_j = 1$, $T = \infty$) and Case B ($L_j = 4\pi$, $T = 1$, with $\Omega_F$
   explicitly nonempty) satisfying all hypotheses of the Wiener and pseudomeasure existence
   theorems.

All proofs use standard Lean axioms only.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2308_08078

open Fourier

/-! ### 1. Reality Condition and Basic Frequency Helpers -/

/-- Reality condition for a scalar periodic distribution: `û(-k) = conj (û(k))`. -/
def IsRealScalarDist {n : ℕ} (u : PeriodicDist n ℂ) : Prop :=
  ∀ k : Fin n → ℤ, fourierCoeffDist u (-k) = starRingEnd ℂ (fourierCoeffDist u k)

/-- Definitional unfolding of `IsRealScalarDist`. -/
theorem isRealScalarDist_def {n : ℕ} (u : PeriodicDist n ℂ) :
    IsRealScalarDist u ↔
      ∀ k : Fin n → ℤ, fourierCoeffDist u (-k) = starRingEnd ℂ (fourierCoeffDist u k) := by
  rfl

private theorem norm_intVec_single_nat (n : ℕ) [NeZero n] (m : ℕ) :
    ‖intVec (Pi.single 0 (m : ℤ) : Fin n → ℤ)‖ = m := by
  have hsq : ‖intVec (Pi.single 0 (m : ℤ) : Fin n → ℤ)‖ ^ 2 = (m : ℝ) ^ 2 := by
    rw [norm_intVec_sq, Finset.sum_eq_single (0 : Fin n) (fun _ _ hj ↦ by simp [hj]) (by simp)]
    simp
  nlinarith [sq_abs (‖intVec (Pi.single 0 (m : ℤ) : Fin n → ℤ)‖), sq_abs (m : ℝ),
    norm_nonneg (intVec (Pi.single 0 (m : ℤ) : Fin n → ℤ)), Nat.cast_nonneg (α := ℝ) m]

private theorem norm_intVec_single_one (n : ℕ) [NeZero n] :
    ‖intVec (Pi.single 0 (1 : ℤ) : Fin n → ℤ)‖ = 1 := by
  simpa using norm_intVec_single_nat n 1

private theorem pi_single_zero_ne_zero {n : ℕ} [NeZero n] {a : ℤ} (ha : a ≠ 0) :
    (Pi.single 0 a : Fin n → ℤ) ≠ 0 := fun h ↦ by
  have h0 := congrFun h 0
  simp only [Pi.single_eq_same, Pi.zero_apply] at h0
  exact ha h0

private theorem memPseudomeasure_mono_of_zero {n : ℕ} {a b : ℝ} {u : PeriodicDist n ℂ}
    (hab : a ≤ b) (hu0 : fourierCoeffDist u 0 = 0) (hu : MemPseudomeasure b u) :
    MemPseudomeasure a u := by
  obtain ⟨M, hM⟩ := hu
  refine ⟨max M 0, ?_⟩
  rintro _ ⟨k, rfl⟩
  dsimp only
  by_cases hk : k = 0
  · subst hk
    simp [hu0]
  · have h1 : 1 ≤ ‖intVec k‖ := one_le_norm_intVec_of_ne_zero hk
    have hrpow : ‖intVec k‖ ^ a ≤ ‖intVec k‖ ^ b :=
      Real.rpow_le_rpow_of_exponent_le h1 hab
    exact (mul_le_mul_of_nonneg_right hrpow (norm_nonneg _)).trans
      ((hM ⟨k, rfl⟩).trans (le_max_left M 0))

/-! ### 2. Non-Comparability of $Y^{-1}$ and $PM^{(n-1)-p}$ -/

private def nonCompPMNotWienerCoeff (n : ℕ) (k : Fin n → ℤ) : ℂ :=
  if k = 0 then 0 else ((‖intVec k‖ ^ (-((n : ℝ) - 1)) : ℝ) : ℂ)

private theorem isTemperateFourier_nonCompPMNotWienerCoeff (n : ℕ) :
    IsTemperateFourier (nonCompPMNotWienerCoeff n) := by
  refine isTemperateFourier_of_rpow_norm_le (a := (n : ℝ) - 1) (M := 1) fun k hk ↦ ?_
  have hpos : 0 < ‖intVec k‖ := norm_intVec_pos_of_ne_zero hk
  have hrpow_nonneg : 0 ≤ ‖intVec k‖ ^ (-((n : ℝ) - 1)) := Real.rpow_nonneg hpos.le _
  simp only [nonCompPMNotWienerCoeff, hk, ↓reduceIte, Complex.norm_real,
    Real.norm_of_nonneg hrpow_nonneg]
  rw [← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero]

/-- Explicit real-valued, zero-mean periodic distribution with Fourier coefficients
`k ↦ |k|^{-(n-1)}` for `k ≠ 0`, witnessing `PM^{(n-1)-p} ⊄ Y^{-1}` for `n ∈ {1, 2}` and
`p > 0`. -/
def nonCompPMNotWiener (n : ℕ) : PeriodicDist n ℂ :=
  PeriodicDist.ofFourierCoeffs (nonCompPMNotWienerCoeff n)
    (isTemperateFourier_nonCompPMNotWienerCoeff n)

/-- Fourier coefficients of `nonCompPMNotWiener n`. -/
@[simp] theorem fourierCoeffDist_nonCompPMNotWiener (n : ℕ) (k : Fin n → ℤ) :
    fourierCoeffDist (nonCompPMNotWiener n) k =
      if k = 0 then 0 else ((‖intVec k‖ ^ (-((n : ℝ) - 1)) : ℝ) : ℂ) := by
  rw [nonCompPMNotWiener, fourierCoeffDist_ofFourierCoeffs]
  rfl

/-- The zero-frequency mode of `nonCompPMNotWiener n` vanishes. -/
theorem fourierCoeffDist_nonCompPMNotWiener_zero (n : ℕ) :
    fourierCoeffDist (nonCompPMNotWiener n) 0 = 0 := by
  simp

/-- `nonCompPMNotWiener n` is a real-valued scalar periodic distribution. -/
theorem isRealScalarDist_nonCompPMNotWiener (n : ℕ) :
    IsRealScalarDist (nonCompPMNotWiener n) := by
  intro k
  simp only [fourierCoeffDist_nonCompPMNotWiener, neg_eq_zero, intVec_neg, norm_neg]
  split_ifs <;> simp

/-- For every `p > 0`, `nonCompPMNotWiener n` belongs to `PM^{(n-1)-p}`. -/
theorem memPseudomeasure_nonCompPMNotWiener {n : ℕ} {p : ℝ} (hp0 : 0 < p) :
    MemPseudomeasure ((n : ℝ) - 1 - p) (nonCompPMNotWiener n) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨k, rfl⟩
  dsimp only
  by_cases hk : k = 0
  · subst hk
    simp
  · have h1 : 1 ≤ ‖intVec k‖ := one_le_norm_intVec_of_ne_zero hk
    have hpos : 0 < ‖intVec k‖ := zero_lt_one.trans_le h1
    have hrpow_nonneg : 0 ≤ ‖intVec k‖ ^ (-((n : ℝ) - 1)) := Real.rpow_nonneg hpos.le _
    simp only [fourierCoeffDist_nonCompPMNotWiener, hk, ↓reduceIte, Complex.norm_real,
      Real.norm_of_nonneg hrpow_nonneg]
    rw [← Real.rpow_add hpos, show (n : ℝ) - 1 - p + -((n : ℝ) - 1) = -p by ring]
    exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)

/-- For `n = 1` or `n = 2`, `nonCompPMNotWiener n` does not belong to `Y^{-1}`. -/
theorem not_memWiener_nonCompPMNotWiener {n : ℕ} (hn : n = 1 ∨ n = 2) :
    ¬ MemWiener (-1) (nonCompPMNotWiener n) := by
  rcases hn with rfl | rfl
  · intro hsum
    rw [memWiener_def] at hsum
    let ι : ℕ → (Fin 1 → ℤ) := fun m ↦ Pi.single 0 ((m + 1 : ℕ) : ℤ)
    have hι_inj : Function.Injective ι := fun m₁ m₂ h ↦ by
      have h0 := congrFun h 0
      simp only [ι, Pi.single_eq_same] at h0
      exact Nat.succ.inj (Int.ofNat.inj h0)
    have hcomp := hsum.comp_injective hι_inj
    have hharm : Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹ := by
      refine hcomp.congr fun m ↦ ?_
      have hne : ι m ≠ 0 := pi_single_zero_ne_zero (by positivity)
      have hnorm : ‖intVec (ι m)‖ = ((m + 1 : ℕ) : ℝ) := norm_intVec_single_nat 1 (m + 1)
      simp only [Function.comp_apply, freqWeight_of_ne_zero _ hne,
        fourierCoeffDist_nonCompPMNotWiener, hne, ↓reduceIte, hnorm]
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
        Real.rpow_neg_one, show -(((1 : ℕ) : ℝ) - 1) = (0 : ℝ) by norm_num, Real.rpow_zero,
        mul_one]
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).1 hharm)
  · intro hsum
    rw [memWiener_def] at hsum
    let ι : (Σ m : ℕ, Fin (m + 1)) → (Fin 2 → ℤ) :=
      fun p ↦ ![((p.1 + 1 : ℕ) : ℤ), (p.2.1 : ℤ)]
    have hι_inj : Function.Injective ι := by
      rintro ⟨m₁, a₁⟩ ⟨m₂, a₂⟩ h
      have h0 : ((m₁ + 1 : ℕ) : ℤ) = ((m₂ + 1 : ℕ) : ℤ) := congrFun h 0
      obtain rfl : m₁ = m₂ := by omega
      have h1 : (a₁.1 : ℤ) = (a₂.1 : ℤ) := congrFun h 1
      have ha : a₁ = a₂ := Fin.ext (Int.ofNat.inj h1)
      subst ha
      rfl
    have hsigma : Summable fun m : ℕ ↦ ∑ a : Fin (m + 1),
        freqWeight (-1) (ι ⟨m, a⟩) *
          ‖fourierCoeffDist (nonCompPMNotWiener 2) (ι ⟨m, a⟩)‖ := by
      simpa [tsum_fintype] using ((summable_sigma_of_nonneg fun p ↦
        mul_nonneg (freqWeight_nonneg (-1) _) (norm_nonneg _)).mp
        (hsum.comp_injective hι_inj)).2
    have hlower (m : ℕ) : (2 : ℝ)⁻¹ * (m + 1 : ℝ)⁻¹ ≤
        ∑ a : Fin (m + 1), freqWeight (-1) (ι ⟨m, a⟩) *
          ‖fourierCoeffDist (nonCompPMNotWiener 2) (ι ⟨m, a⟩)‖ := by
      have hpt (a : Fin (m + 1)) : (2 * (m + 1 : ℝ) ^ 2)⁻¹ ≤
          freqWeight (-1) (ι ⟨m, a⟩) *
            ‖fourierCoeffDist (nonCompPMNotWiener 2) (ι ⟨m, a⟩)‖ := by
        have hne : ι ⟨m, a⟩ ≠ 0 := fun h ↦ by
          have h0 := congrFun h 0
          simp [ι] at h0
          omega
        have hpos : 0 < ‖intVec (ι ⟨m, a⟩)‖ := norm_intVec_pos_of_ne_zero hne
        have hsq_le : ‖intVec (ι ⟨m, a⟩)‖ ^ 2 ≤ 2 * (m + 1 : ℝ) ^ 2 := by
          rw [norm_intVec_sq, Fin.sum_univ_two]
          have ha : (a.1 : ℝ) ≤ m + 1 := by exact_mod_cast a.2.le
          have h0 : (ι ⟨m, a⟩ 0 : ℝ) = (m + 1 : ℝ) := by simp [ι]
          have h1 : (ι ⟨m, a⟩ 1 : ℝ) = (a.1 : ℝ) := by simp [ι]
          rw [h0, h1]
          nlinarith
        have hval : freqWeight (-1) (ι ⟨m, a⟩) *
            ‖fourierCoeffDist (nonCompPMNotWiener 2) (ι ⟨m, a⟩)‖ =
            (‖intVec (ι ⟨m, a⟩)‖ ^ 2)⁻¹ := by
          rw [freqWeight_of_ne_zero _ hne, fourierCoeffDist_nonCompPMNotWiener,
            ite_eq_right hne, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
            ← Real.rpow_add hpos, show (-1 + -(((2 : ℕ) : ℝ) - 1) : ℝ) = -(2 : ℝ) by norm_num,
            Real.rpow_neg hpos.le, Real.rpow_two]
        rw [hval]
        exact inv_anti₀ (pow_pos hpos 2) hsq_le
      calc (2 : ℝ)⁻¹ * (m + 1 : ℝ)⁻¹
          = (m + 1 : ℝ) * (2 * (m + 1 : ℝ) ^ 2)⁻¹ := by field_simp
        _ = ∑ _a : Fin (m + 1), (2 * (m + 1 : ℝ) ^ 2)⁻¹ := by simp
        _ ≤ _ := Finset.sum_le_sum fun a _ ↦ hpt a
    have hharm : Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹ := by
      have hscaled := (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hlower hsigma).mul_left 2
      refine hscaled.congr fun m ↦ ?_
      push_cast
      ring
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).1 hharm)

/-- For `n ∈ {1, 2}` and `p > 0`, there exists a real-valued, zero-mean periodic distribution in
`PM^{(n-1)-p} \ Y^{-1}`. -/
theorem exists_memPseudomeasure_not_memWiener {n : ℕ} (hn : n = 1 ∨ n = 2) {p : ℝ}
    (hp0 : 0 < p) :
    ∃ f : PeriodicDist n ℂ, fourierCoeffDist f 0 = 0 ∧ IsRealScalarDist f ∧
      MemPseudomeasure ((n : ℝ) - 1 - p) f ∧ ¬ MemWiener (-1) f :=
  ⟨nonCompPMNotWiener n, fourierCoeffDist_nonCompPMNotWiener_zero n,
    isRealScalarDist_nonCompPMNotWiener n, memPseudomeasure_nonCompPMNotWiener hp0,
    not_memWiener_nonCompPMNotWiener hn⟩

/-- Lacunary integer frequency vector `2^{4(ℓ+1)} e_0` in `ℤ^n` (`n ≥ 1`). -/
def lacunaryMode (n : ℕ) [NeZero n] (ℓ : ℕ) : Fin n → ℤ :=
  Pi.single 0 ((2 ^ (4 * (ℓ + 1)) : ℕ) : ℤ)

/-- Definitional unfolding of `lacunaryMode`. -/
theorem lacunaryMode_def (n : ℕ) [NeZero n] (ℓ : ℕ) :
    lacunaryMode n ℓ = Pi.single 0 ((2 ^ (4 * (ℓ + 1)) : ℕ) : ℤ) := by
  rfl

/-- Every lacunary mode is nonzero. -/
theorem lacunaryMode_ne_zero (n : ℕ) [NeZero n] (ℓ : ℕ) : lacunaryMode n ℓ ≠ 0 :=
  pi_single_zero_ne_zero (by positivity)

/-- `lacunaryMode n` is injective in `ℓ`. -/
theorem lacunaryMode_injective (n : ℕ) [NeZero n] : Function.Injective (lacunaryMode n) := by
  intro ℓ₁ ℓ₂ h
  have h0 := congrFun h 0
  simp only [lacunaryMode_def, Pi.single_eq_same] at h0
  have hnat : (2 : ℕ) ^ (4 * (ℓ₁ + 1)) = 2 ^ (4 * (ℓ₂ + 1)) := Int.ofNat.inj h0
  have hexp := Nat.pow_right_injective (by norm_num : 1 < 2) hnat
  omega

/-- No lacunary mode equals the negation of another lacunary mode. -/
theorem lacunaryMode_ne_neg (n : ℕ) [NeZero n] (ℓ₁ ℓ₂ : ℕ) :
    lacunaryMode n ℓ₁ ≠ -(lacunaryMode n ℓ₂) := by
  intro h
  have h0 := congrFun h 0
  simp only [lacunaryMode_def, Pi.neg_apply, Pi.single_eq_same] at h0
  have hpos1 : (0 : ℤ) < ((2 ^ (4 * (ℓ₁ + 1)) : ℕ) : ℤ) := by positivity
  have hpos2 : (0 : ℤ) < ((2 ^ (4 * (ℓ₂ + 1)) : ℕ) : ℤ) := by positivity
  omega

/-- Euclidean norm of `intVec (lacunaryMode n ℓ)`. -/
theorem norm_intVec_lacunaryMode (n : ℕ) [NeZero n] (ℓ : ℕ) :
    ‖intVec (lacunaryMode n ℓ)‖ = (2 : ℝ) ^ (4 * (ℓ + 1)) := by
  rw [lacunaryMode_def, norm_intVec_single_nat]
  push_cast
  rfl

private def nonCompWienerNotPMCoeff (n : ℕ) [NeZero n] (k : Fin n → ℤ) : ℂ :=
  @ite ℂ (∃ ℓ : ℕ, k = lacunaryMode n ℓ ∨ k = -(lacunaryMode n ℓ)) (Classical.propDecidable _)
    ((‖intVec k‖ ^ (3 / 4 : ℝ) : ℝ) : ℂ) 0

private theorem isTemperateFourier_nonCompWienerNotPMCoeff (n : ℕ) [NeZero n] :
    IsTemperateFourier (nonCompWienerNotPMCoeff n) := by
  classical
  refine isTemperateFourier_of_rpow_norm_le (a := -(3 / 4 : ℝ)) (M := 1) fun k hk ↦ ?_
  have hpos : 0 < ‖intVec k‖ := norm_intVec_pos_of_ne_zero hk
  simp only [nonCompWienerNotPMCoeff]
  split_ifs with h
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
      ← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero]
  · simp

/-- Explicit real-valued, zero-mean lacunary periodic distribution supported on
`± 2^{4(ℓ+1)} e_0` with amplitude `|k|^{3/4}`, witnessing `Y^{-1} ⊄ PM^{-1/2}`. -/
def nonCompWienerNotPM (n : ℕ) [NeZero n] : PeriodicDist n ℂ :=
  PeriodicDist.ofFourierCoeffs (nonCompWienerNotPMCoeff n)
    (isTemperateFourier_nonCompWienerNotPMCoeff n)

/-- Fourier coefficients of `nonCompWienerNotPM n`. -/
@[simp] theorem fourierCoeffDist_nonCompWienerNotPM (n : ℕ) [NeZero n] (k : Fin n → ℤ) :
    fourierCoeffDist (nonCompWienerNotPM n) k =
      @ite ℂ (∃ ℓ : ℕ, k = lacunaryMode n ℓ ∨ k = -(lacunaryMode n ℓ))
        (Classical.propDecidable _) ((‖intVec k‖ ^ (3 / 4 : ℝ) : ℝ) : ℂ) 0 := by
  rw [nonCompWienerNotPM, fourierCoeffDist_ofFourierCoeffs]
  rfl

/-- The zero-frequency mode of `nonCompWienerNotPM n` vanishes. -/
theorem fourierCoeffDist_nonCompWienerNotPM_zero (n : ℕ) [NeZero n] :
    fourierCoeffDist (nonCompWienerNotPM n) 0 = 0 := by
  classical
  rw [fourierCoeffDist_nonCompWienerNotPM]
  refine ite_eq_right_iff.2 ?_
  rintro ⟨ℓ, hℓ | hℓ⟩
  · exact (lacunaryMode_ne_zero n ℓ hℓ.symm).elim
  · exact (lacunaryMode_ne_zero n ℓ (neg_eq_zero.1 hℓ.symm)).elim

/-- `nonCompWienerNotPM n` is a real-valued scalar periodic distribution. -/
theorem isRealScalarDist_nonCompWienerNotPM (n : ℕ) [NeZero n] :
    IsRealScalarDist (nonCompWienerNotPM n) := by
  classical
  intro k
  simp only [fourierCoeffDist_nonCompWienerNotPM, intVec_neg, norm_neg]
  have hiff : (∃ ℓ : ℕ, -k = lacunaryMode n ℓ ∨ -k = -(lacunaryMode n ℓ)) ↔
      (∃ ℓ : ℕ, k = lacunaryMode n ℓ ∨ k = -(lacunaryMode n ℓ)) := by
    constructor <;> rintro ⟨ℓ, h | h⟩
    · exact ⟨ℓ, Or.inr (neg_eq_iff_eq_neg.1 h)⟩
    · exact ⟨ℓ, Or.inl (neg_inj.1 h)⟩
    · exact ⟨ℓ, Or.inr (by rw [h])⟩
    · exact ⟨ℓ, Or.inl (by rw [h, neg_neg])⟩
  split_ifs with h1 h2 h2'
  · simp
  · exact (h2 (hiff.1 h1)).elim
  · exact (h1 (hiff.2 h2')).elim
  · simp

private theorem rpow_two_four_mul (ℓ : ℕ) (r : ℝ) :
    ((2 : ℝ) ^ (4 * (ℓ + 1))) ^ r = (2 : ℝ) ^ ((4 * (ℓ + 1) : ℝ) * r) := by
  rw [← Real.rpow_natCast (2 : ℝ) (4 * (ℓ + 1)), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  push_cast
  ring

/-- `nonCompWienerNotPM n` belongs to the weighted Wiener space `Y^{-1}`. -/
theorem memWiener_nonCompWienerNotPM (n : ℕ) [NeZero n] :
    MemWiener (-1) (nonCompWienerNotPM n) := by
  classical
  rw [memWiener_def]
  have hgeo : Summable fun ℓ : ℕ ↦ ((2 : ℝ)⁻¹) ^ (ℓ + 1) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by positivity) (by norm_num))
  let g : (Fin n → ℤ) → ℝ :=
    fun k ↦ freqWeight (-1) k * ‖fourierCoeffDist (nonCompWienerNotPM n) k‖
  have hg_nonneg : ∀ k, 0 ≤ g k := fun k ↦ mul_nonneg (freqWeight_nonneg (-1) k) (norm_nonneg _)
  have hg_pos (ℓ : ℕ) : g (lacunaryMode n ℓ) = ((2 : ℝ)⁻¹) ^ (ℓ + 1) := by
    have hne := lacunaryMode_ne_zero n ℓ
    have hnorm := norm_intVec_lacunaryMode n ℓ
    have hpos : 0 < ‖intVec (lacunaryMode n ℓ)‖ := norm_intVec_pos_of_ne_zero hne
    have hex : ∃ m : ℕ, lacunaryMode n ℓ = lacunaryMode n m ∨
        lacunaryMode n ℓ = -(lacunaryMode n m) := ⟨ℓ, Or.inl rfl⟩
    simp only [g, freqWeight_of_ne_zero _ hne, fourierCoeffDist_nonCompWienerNotPM, hex,
      ↓reduceIte, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
    rw [← Real.rpow_add hpos, show (-1 : ℝ) + 3 / 4 = -(1 / 4 : ℝ) by norm_num, hnorm,
      rpow_two_four_mul, show (4 * ((ℓ : ℝ) + 1)) * -(1 / 4 : ℝ) = -((ℓ + 1 : ℕ) : ℝ) by
        push_cast; ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, inv_pow]
  have hg_neg (ℓ : ℕ) : g (-(lacunaryMode n ℓ)) = ((2 : ℝ)⁻¹) ^ (ℓ + 1) := by
    have hne : -(lacunaryMode n ℓ) ≠ 0 := neg_ne_zero.2 (lacunaryMode_ne_zero n ℓ)
    have hnorm : ‖intVec (-(lacunaryMode n ℓ))‖ = (2 : ℝ) ^ (4 * (ℓ + 1)) := by
      rw [intVec_neg, norm_neg, norm_intVec_lacunaryMode]
    have hpos : 0 < ‖intVec (-(lacunaryMode n ℓ))‖ := norm_intVec_pos_of_ne_zero hne
    have hex : ∃ m : ℕ, -(lacunaryMode n ℓ) = lacunaryMode n m ∨
        -(lacunaryMode n ℓ) = -(lacunaryMode n m) := ⟨ℓ, Or.inr rfl⟩
    simp only [g, freqWeight_of_ne_zero _ hne, fourierCoeffDist_nonCompWienerNotPM, hex,
      ↓reduceIte, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
    rw [← Real.rpow_add hpos, show (-1 : ℝ) + 3 / 4 = -(1 / 4 : ℝ) by norm_num, hnorm,
      rpow_two_four_mul, show (4 * ((ℓ : ℝ) + 1)) * -(1 / 4 : ℝ) = -((ℓ + 1 : ℕ) : ℝ) by
        push_cast; ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, inv_pow]
  have hneg_inj : Function.Injective (fun ℓ ↦ -(lacunaryMode n ℓ)) :=
    fun ℓ₁ ℓ₂ h ↦ lacunaryMode_injective n (neg_inj.1 h)
  refine summable_of_sum_le hg_nonneg (c := 2 * ∑' ℓ : ℕ, ((2 : ℝ)⁻¹) ^ (ℓ + 1)) fun s ↦ ?_
  let s₁ : Finset (Fin n → ℤ) := s.filter fun k ↦ ∃ ℓ : ℕ, k = lacunaryMode n ℓ
  let s₂ : Finset (Fin n → ℤ) := s.filter fun k ↦ ∃ ℓ : ℕ, k = -(lacunaryMode n ℓ)
  have hsub : ∑ k ∈ s, g k ≤ ∑ k ∈ s₁, g k + ∑ k ∈ s₂, g k := by
    calc ∑ k ∈ s, g k
        = ∑ k ∈ s₁ ∪ s₂, g k := by
          refine (Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ s)
            (Finset.filter_subset _ s)) fun k hk hnot ↦ ?_).symm
          have hno : ¬ ∃ ℓ : ℕ, k = lacunaryMode n ℓ ∨ k = -(lacunaryMode n ℓ) := by
            rintro ⟨ℓ, hℓ | hℓ⟩
            · exact hnot (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hk, ℓ, hℓ⟩))
            · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hk, ℓ, hℓ⟩))
          simp [g, fourierCoeffDist_nonCompWienerNotPM, hno]
      _ ≤ ∑ k ∈ s₁, g k + ∑ k ∈ s₂, g k := by
          have hinter : 0 ≤ ∑ k ∈ s₁ ∩ s₂, g k := Finset.sum_nonneg fun k _ ↦ hg_nonneg k
          linarith [Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := g)]
  have hs₁ : ∑ k ∈ s₁, g k ≤ ∑' ℓ : ℕ, ((2 : ℝ)⁻¹) ^ (ℓ + 1) := by
    have hpre : ∑ k ∈ s₁, g k =
        ∑ ℓ ∈ s₁.preimage (lacunaryMode n) (lacunaryMode_injective n).injOn,
          ((2 : ℝ)⁻¹) ^ (ℓ + 1) := by
      rw [← s₁.sum_preimage (lacunaryMode n) (lacunaryMode_injective n).injOn g fun k hk hnot ↦ by
        obtain ⟨ℓ, hℓ⟩ := (Finset.mem_filter.1 hk).2
        exact (hnot ⟨ℓ, hℓ.symm⟩).elim]
      exact Finset.sum_congr rfl fun ℓ _ ↦ hg_pos ℓ
    rw [hpre]
    exact hgeo.sum_le_tsum _ fun _ _ ↦ by positivity
  have hs₂ : ∑ k ∈ s₂, g k ≤ ∑' ℓ : ℕ, ((2 : ℝ)⁻¹) ^ (ℓ + 1) := by
    have hpre : ∑ k ∈ s₂, g k =
        ∑ ℓ ∈ s₂.preimage (fun ℓ ↦ -(lacunaryMode n ℓ)) hneg_inj.injOn,
          ((2 : ℝ)⁻¹) ^ (ℓ + 1) := by
      rw [← s₂.sum_preimage (fun ℓ ↦ -(lacunaryMode n ℓ)) hneg_inj.injOn g fun k hk hnot ↦ by
        obtain ⟨ℓ, hℓ⟩ := (Finset.mem_filter.1 hk).2
        exact (hnot ⟨ℓ, hℓ.symm⟩).elim]
      exact Finset.sum_congr rfl fun ℓ _ ↦ hg_neg ℓ
    rw [hpre]
    exact hgeo.sum_le_tsum _ fun _ _ ↦ by positivity
  linarith

/-- `nonCompWienerNotPM n` does not belong to `PM^{-1/2}`. -/
theorem not_memPseudomeasure_neg_half_nonCompWienerNotPM (n : ℕ) [NeZero n] :
    ¬ MemPseudomeasure (-1 / 2) (nonCompWienerNotPM n) := by
  classical
  rintro ⟨M, hM⟩
  obtain ⟨ℓ, hℓ⟩ := exists_nat_gt (max M 0)
  have hmem : ‖intVec (lacunaryMode n ℓ)‖ ^ (-1 / 2 : ℝ) *
      ‖fourierCoeffDist (nonCompWienerNotPM n) (lacunaryMode n ℓ)‖ ≤ M :=
    hM ⟨lacunaryMode n ℓ, rfl⟩
  have hpos : 0 < ‖intVec (lacunaryMode n ℓ)‖ :=
    norm_intVec_pos_of_ne_zero (lacunaryMode_ne_zero n ℓ)
  have hex : ∃ m : ℕ, lacunaryMode n ℓ = lacunaryMode n m ∨
      lacunaryMode n ℓ = -(lacunaryMode n m) := ⟨ℓ, Or.inl rfl⟩
  rw [fourierCoeffDist_nonCompWienerNotPM, ite_eq_left hex, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), ← Real.rpow_add hpos,
    show (-1 / 2 : ℝ) + 3 / 4 = 1 / 4 by norm_num, norm_intVec_lacunaryMode,
    rpow_two_four_mul, show (4 * ((ℓ : ℝ) + 1)) * (1 / 4 : ℝ) = ((ℓ + 1 : ℕ) : ℝ) by
      push_cast; ring,
    Real.rpow_natCast] at hmem
  have h2 : (ℓ : ℝ) + 1 ≤ (2 : ℝ) ^ (ℓ + 1) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := ℓ + 1)).le
  linarith [le_max_left M 0]

/-- For every `n ≥ 1` and `p < 1/2`, `nonCompWienerNotPM n` does not belong to `PM^{(n-1)-p}`. -/
theorem not_memPseudomeasure_nonCompWienerNotPM {n : ℕ} [NeZero n] {p : ℝ} (hp1 : p < 1 / 2) :
    ¬ MemPseudomeasure ((n : ℝ) - 1 - p) (nonCompWienerNotPM n) := by
  intro hmem
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast NeZero.one_le (n := n)
  have hle : (-1 / 2 : ℝ) ≤ (n : ℝ) - 1 - p := by linarith
  exact not_memPseudomeasure_neg_half_nonCompWienerNotPM n
    (memPseudomeasure_mono_of_zero hle (fourierCoeffDist_nonCompWienerNotPM_zero n) hmem)

/-- For `n ∈ {1, 2}` and `p < 1/2`, there exists a real-valued, zero-mean periodic distribution in
`Y^{-1}` that belongs neither to `PM^{-1/2}` nor to `PM^{(n-1)-p}`. -/
theorem exists_memWiener_not_memPseudomeasure {n : ℕ} (hn : n = 1 ∨ n = 2) {p : ℝ}
    (hp1 : p < 1 / 2) :
    ∃ f : PeriodicDist n ℂ, fourierCoeffDist f 0 = 0 ∧ IsRealScalarDist f ∧
      MemWiener (-1) f ∧ ¬ MemPseudomeasure (-1 / 2) f ∧
      ¬ MemPseudomeasure ((n : ℝ) - 1 - p) f := by
  have : NeZero n := ⟨by rcases hn with rfl | rfl <;> omega⟩
  exact ⟨nonCompWienerNotPM n, fourierCoeffDist_nonCompWienerNotPM_zero n,
    isRealScalarDist_nonCompWienerNotPM n, memWiener_nonCompWienerNotPM n,
    not_memPseudomeasure_neg_half_nonCompWienerNotPM n,
    not_memPseudomeasure_nonCompWienerNotPM hp1⟩

/-- Non-comparability of the Wiener data space `Y^{-1}` and the pseudomeasure data space
`PM^{(n-1)-p}` for `n ∈ {1, 2}` and `0 < p < 1/2`: neither space is contained in the other, even
when restricted to real-valued, zero-mean periodic distributions. -/
theorem spaces_not_comparable {n : ℕ} (hn : n = 1 ∨ n = 2) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    (∃ f : PeriodicDist n ℂ, fourierCoeffDist f 0 = 0 ∧ IsRealScalarDist f ∧
        MemPseudomeasure ((n : ℝ) - 1 - p) f ∧ ¬ MemWiener (-1) f) ∧
    (∃ g : PeriodicDist n ℂ, fourierCoeffDist g 0 = 0 ∧ IsRealScalarDist g ∧
        MemWiener (-1) g ∧ ¬ MemPseudomeasure (-1 / 2) g ∧
        ¬ MemPseudomeasure ((n : ℝ) - 1 - p) g) :=
  ⟨exists_memPseudomeasure_not_memWiener hn hp0,
    exists_memWiener_not_memPseudomeasure hn hp1⟩

/-! ### 3. Counterexample for Unrescaled Strip Width on $[0, L_i]$ -/

private def counterexStripCoeff (ρ : ℝ) (k : Fin 1 → ℤ) : ℂ :=
  if k = 0 then 0 else ((Real.exp (-ρ * ‖intVec k‖) : ℝ) : ℂ)

private theorem isTemperateFourier_counterexStripCoeff {ρ : ℝ} (hρ : 0 < ρ) :
    IsTemperateFourier (counterexStripCoeff ρ) := by
  refine ⟨1, 0, zero_le_one, fun k ↦ ?_⟩
  rw [pow_zero, mul_one]
  simp only [counterexStripCoeff]
  split_ifs with hk
  · simp
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.2 (by nlinarith [norm_nonneg (intVec k)])

/-- Explicit real-valued, zero-mean periodic distribution in 1D with Fourier coefficients
`k ↦ exp(-ρ |k|)` for `k ≠ 0`. On `[0, π]`, its physical Fourier series has strip of analyticity
width `ρ / 2 < ρ`, refuting an unrescaled strip width of `ρ`. -/
def counterexStripDist {ρ : ℝ} (hρ : 0 < ρ) : PeriodicDist 1 ℂ :=
  PeriodicDist.ofFourierCoeffs (counterexStripCoeff ρ)
    (isTemperateFourier_counterexStripCoeff hρ)

/-- Fourier coefficients of `counterexStripDist hρ`. -/
@[simp] theorem fourierCoeffDist_counterexStripDist {ρ : ℝ} (hρ : 0 < ρ) (k : Fin 1 → ℤ) :
    fourierCoeffDist (counterexStripDist hρ) k =
      if k = 0 then 0 else ((Real.exp (-ρ * ‖intVec k‖) : ℝ) : ℂ) := by
  rw [counterexStripDist, fourierCoeffDist_ofFourierCoeffs]
  rfl

/-- The zero-frequency mode of `counterexStripDist hρ` vanishes. -/
theorem fourierCoeffDist_counterexStripDist_zero {ρ : ℝ} (hρ : 0 < ρ) :
    fourierCoeffDist (counterexStripDist hρ) 0 = 0 := by
  simp

/-- `counterexStripDist hρ` is a real-valued scalar periodic distribution. -/
theorem isRealScalarDist_counterexStripDist {ρ : ℝ} (hρ : 0 < ρ) :
    IsRealScalarDist (counterexStripDist hρ) := by
  intro k
  simp only [fourierCoeffDist_counterexStripDist, neg_eq_zero, intVec_neg, norm_neg]
  split_ifs
  · simp
  · rw [Complex.conj_ofReal]

/-- `counterexStripDist hρ` has exponential Fourier decay at rate `ρ` in the integer index `k`. -/
theorem hasExpFourierDecay_counterexStripDist {ρ : ℝ} (hρ : 0 < ρ) :
    HasExpFourierDecay ρ (counterexStripDist hρ) := by
  refine hasExpFourierDecay_of_exp_mul_rpow_le hρ le_rfl zero_le_one fun k hk ↦ ?_
  rw [Real.rpow_zero, one_mul, fourierCoeffDist_counterexStripDist, ite_eq_right hk,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  simp

/-- `counterexStripDist hρ` belongs to `Y^{-1}`. -/
theorem memWiener_counterexStripDist {ρ : ℝ} (hρ : 0 < ρ) :
    MemWiener (-1) (counterexStripDist hρ) := by
  rw [memWiener_def]
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (freqWeight_nonneg (-1) k) (norm_nonneg _))
    (fun k ↦ ?_) (hasExpFourierDecay_counterexStripDist hρ).summable_norm_fourierCoeffDist
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [freqWeight_of_ne_zero _ hk]
    have hle : ‖intVec k‖ ^ (-1 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_norm_intVec_of_ne_zero hk) (by norm_num)
    exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans_eq (one_mul _)

/-- `counterexStripDist hρ` belongs to `PM^{-p}` for every `p > 0`. -/
theorem memPseudomeasure_counterexStripDist {ρ : ℝ} (hρ : 0 < ρ) {p : ℝ} (hp0 : 0 < p) :
    MemPseudomeasure (-p) (counterexStripDist hρ) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨k, rfl⟩
  dsimp only
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [fourierCoeffDist_counterexStripDist, ite_eq_right hk, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 : ‖intVec k‖ ^ (-p) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_norm_intVec_of_ne_zero hk) (by linarith)
    have h2 : Real.exp (-ρ * ‖intVec k‖) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [norm_nonneg (intVec k)])
    nlinarith [Real.rpow_nonneg (norm_nonneg (intVec k)) (-p), Real.exp_pos (-ρ * ‖intVec k‖)]

/-- The 1D period vector `L = fun _ ↦ π` satisfies Case A (`L_j < 2π`). -/
theorem isCaseA_pi : IsCaseA (fun _ : Fin 1 ↦ π) :=
  (isCaseA_def _).2 fun _ ↦ by linarith [Real.pi_pos]

/-- Coordinate rescaling `z ↦ (2π / π) z = 2 z` mapping physical coordinates on `[0, π]` to
standard `2π`-periodic torus coordinates. -/
def physMap (z : CVec 1) : CVec 1 :=
  WithLp.toLp 2 fun j ↦ (2 : ℂ) * z.ofLp j

/-- Definitional unfolding of `physMap`. -/
theorem physMap_def (z : CVec 1) : physMap z = WithLp.toLp 2 fun j ↦ (2 : ℂ) * z.ofLp j := by
  rfl

/-- Coordinate evaluation of `physMap`. -/
@[simp] theorem physMap_apply (z : CVec 1) (j : Fin 1) :
    (physMap z).ofLp j = (2 : ℂ) * z.ofLp j := by
  rfl

/-- Along the physical imaginary ray `z(t) = -i t` (`0 ≤ t < ρ / 2`), the physical holomorphic
extension `holomorphicExt (counterexStripDist hρ) (physMap (sharpStripRay 1 t))` satisfies the
explicit lower bound `(ρ - 2 t)⁻¹ - 1 ≤ ‖·‖`. -/
theorem inv_sub_one_le_norm_holomorphicExt_counterexStripDist_physMap {ρ t : ℝ} (hρ : 0 < ρ)
    (ht0 : 0 ≤ t) (ht : t < ρ / 2) :
    (ρ - 2 * t)⁻¹ - 1 ≤
      ‖holomorphicExt (counterexStripDist hρ) (physMap (sharpStripRay 1 t))‖ := by
  let a : (Fin 1 → ℤ) → ℝ := fun k ↦
    if k = 0 then 0 else Real.exp (2 * (k 0 : ℝ) * t - ρ * ‖intVec k‖)
  have ha_nonneg : ∀ k, 0 ≤ a k := fun k ↦ by
    dsimp only [a]
    split_ifs
    · exact le_rfl
    · exact (Real.exp_pos _).le
  have hterm (k : Fin 1 → ℤ) :
      cexp (I * ∑ j : Fin 1, (k j : ℂ) * (physMap (sharpStripRay 1 t)).ofLp j) •
        fourierCoeffDist (counterexStripDist hρ) k = (a k : ℂ) := by
    simp only [a, smul_eq_mul, Fin.sum_univ_one, physMap_apply, sharpStripRay_apply_zero,
      fourierCoeffDist_counterexStripDist]
    split_ifs with hk
    · simp
    · have hexp : I * ((k 0 : ℂ) * ((2 : ℂ) * (-I * (t : ℂ)))) =
          ((2 * (k 0 : ℝ) * t : ℝ) : ℂ) := by
        have hII : I * (-I) = (1 : ℂ) := by rw [mul_neg, I_mul_I, neg_neg]
        calc I * ((k 0 : ℂ) * ((2 : ℂ) * (-I * (t : ℂ))))
            = (I * (-I)) * ((2 : ℂ) * (k 0 : ℂ) * (t : ℂ)) := by ring
          _ = (2 : ℂ) * (k 0 : ℂ) * (t : ℂ) := by rw [hII, one_mul]
          _ = ((2 * (k 0 : ℝ) * t : ℝ) : ℂ) := by push_cast; ring
      rw [hexp, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 2
      ring
  have ha_sum : Summable a := by
    have hdom := (hasExpFourierDecay_counterexStripDist hρ).summable_exp_mul_norm
      (r := 2 * t) (by linarith)
    refine Summable.of_nonneg_of_le ha_nonneg (fun k ↦ ?_) hdom
    dsimp only [a]
    split_ifs with hk
    · exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    · rw [fourierCoeffDist_counterexStripDist, ite_eq_right hk, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have hle_norm : (k 0 : ℝ) ≤ ‖intVec k‖ := by
        have hsq : (k 0 : ℝ) ^ 2 = ‖intVec k‖ ^ 2 := by
          rw [norm_intVec_sq, Fin.sum_univ_one]
        have habs : |(k 0 : ℝ)| = ‖intVec k‖ := by
          rw [← Real.sqrt_sq_eq_abs, hsq, Real.sqrt_sq (norm_nonneg _)]
        exact (le_abs_self _).trans_eq habs
      nlinarith
  have hval : holomorphicExt (counterexStripDist hρ) (physMap (sharpStripRay 1 t)) =
      ((∑' k : Fin 1 → ℤ, a k : ℝ) : ℂ) := by
    rw [holomorphicExt_def]
    simp_rw [hterm]
    exact (Complex.ofRealCLM.map_tsum ha_sum).symm
  rw [hval, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg ha_nonneg)]
  let ι : ℕ → (Fin 1 → ℤ) := fun m ↦ Pi.single 0 ((m + 1 : ℕ) : ℤ)
  have hι_inj : Function.Injective ι := fun m₁ m₂ h ↦ by
    have h0 := congrFun h 0
    simp only [ι, Pi.single_eq_same] at h0
    exact Nat.succ.inj (Int.ofNat.inj h0)
  set r : ℝ := Real.exp (-(ρ - 2 * t))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hcomp_eq (m : ℕ) : a (ι m) = r ^ (m + 1) := by
    have hne : ι m ≠ 0 := pi_single_zero_ne_zero (by positivity)
    have hnorm : ‖intVec (ι m)‖ = ((m + 1 : ℕ) : ℝ) := norm_intVec_single_nat 1 (m + 1)
    simp only [a, hne, ↓reduceIte, hnorm]
    have h0 : (ι m 0 : ℝ) = ((m + 1 : ℕ) : ℝ) := by simp [ι]
    rw [h0, show 2 * ((m + 1 : ℕ) : ℝ) * t - ρ * ((m + 1 : ℕ) : ℝ) =
        ((m + 1 : ℕ) : ℝ) * (-(ρ - 2 * t)) by ring, Real.exp_nat_mul]
  have hr_sum : Summable fun m : ℕ ↦ r ^ (m + 1) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hr_pos.le hr_lt)
  have htsum_ge : ∑' m : ℕ, r ^ (m + 1) ≤ ∑' k : Fin 1 → ℤ, a k :=
    hr_sum.tsum_le_tsum_of_inj ι hι_inj (fun _ _ ↦ ha_nonneg _)
      (fun m ↦ (hcomp_eq m).ge) ha_sum
  have htsum_eq : ∑' m : ℕ, r ^ (m + 1) = (1 - r)⁻¹ - 1 := by
    have h1 : (fun m : ℕ ↦ r ^ (m + 1)) = fun m : ℕ ↦ r * r ^ m := funext fun m ↦ by
      rw [pow_succ']
    rw [h1, tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt]
    have hne : 1 - r ≠ 0 := sub_ne_zero.2 hr_lt.ne'
    field_simp
    ring
  have h1r_le : 1 - r ≤ ρ - 2 * t := by
    have hadd := Real.add_one_le_exp (-(ρ - 2 * t))
    linarith
  have hinv_le : (ρ - 2 * t)⁻¹ ≤ (1 - r)⁻¹ :=
    inv_anti₀ (sub_pos.2 hr_lt) h1r_le
  linarith

/-- Along `sharpStripRay 1 t` as `t ↑ (ρ / 2)⁻`, the norm of the physical holomorphic extension
of `counterexStripDist hρ` diverges to `+∞`. -/
theorem tendsto_norm_holomorphicExt_counterexStripDist_physMap_atTop {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun t : ℝ ↦ ‖holomorphicExt (counterexStripDist hρ) (physMap (sharpStripRay 1 t))‖)
      (𝓝[<] (ρ / 2)) atTop := by
  have hlow : ∀ᶠ t in 𝓝[<] (ρ / 2),
      (ρ - 2 * t)⁻¹ - 1 ≤
        ‖holomorphicExt (counterexStripDist hρ) (physMap (sharpStripRay 1 t))‖ := by
    filter_upwards [Ioo_mem_nhdsLT (half_pos hρ)] with t ⟨ht0, ht⟩
    exact inv_sub_one_le_norm_holomorphicExt_counterexStripDist_physMap hρ ht0.le ht
  have hsub0 : Tendsto (fun t : ℝ ↦ ρ - 2 * t) (𝓝[<] (ρ / 2)) (𝓝 0) := by
    have h0 : ρ - 2 * (ρ / 2) = 0 := by ring
    rw [← h0]
    exact ((tendsto_const_nhds (x := ρ)).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_id)).mono_left nhdsWithin_le_nhds
  have hinv : Tendsto (fun t : ℝ ↦ (ρ - 2 * t)⁻¹) (𝓝[<] (ρ / 2)) atTop :=
    Tendsto.inv_tendsto_nhdsGT_zero <|
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsub0
        (eventually_nhdsWithin_of_forall fun t (ht : t ∈ Iio (ρ / 2)) ↦
          Set.mem_Ioi.2 (by linarith [Set.mem_Iio.1 ht]))
  have hshift : Tendsto (fun t : ℝ ↦ (ρ - 2 * t)⁻¹ - 1) (𝓝[<] (ρ / 2)) atTop :=
    hinv.atTop_add tendsto_const_nhds
  exact tendsto_atTop_mono' _ hlow hshift

/-- `counterexStripDist hρ` fails `HasExpFourierDecay R'` for every `R' > ρ`. -/
theorem not_hasExpFourierDecay_counterexStripDist_of_gt {ρ R' : ℝ} (hρ : 0 < ρ)
    (hρR' : ρ < R') : ¬ HasExpFourierDecay R' (counterexStripDist hρ) := by
  intro hu'
  set r : ℝ := (ρ + R') / 2
  obtain ⟨C, _, hk⟩ := hu'.2 r (by dsimp only [r]; linarith) (by dsimp only [r]; linarith)
  set δ : ℝ := r - ρ
  have hδ : 0 < δ := by dsimp only [δ, r]; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (max C 0 / δ)
  let kN : Fin 1 → ℤ := Pi.single 0 ((N + 1 : ℕ) : ℤ)
  have hkN_ne : kN ≠ 0 := pi_single_zero_ne_zero (by positivity)
  have hbound := hk kN hkN_ne
  rw [fourierCoeffDist_counterexStripDist, ite_eq_right hkN_ne, norm_intVec_single_nat,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at hbound
  have hexp_gt : C < Real.exp (δ * ((N + 1 : ℕ) : ℝ)) := by
    have hlt : max C 0 < (N : ℝ) * δ := (div_lt_iff₀ hδ).1 hN
    have h1 : max C 0 < δ * ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact (le_max_left C 0).trans_lt
      (h1.trans (by linarith [Real.add_one_le_exp (δ * ((N + 1 : ℕ) : ℝ))]))
  have hmul : Real.exp (-ρ * ((N + 1 : ℕ) : ℝ)) =
      Real.exp (δ * ((N + 1 : ℕ) : ℝ)) * Real.exp (-r * ((N + 1 : ℕ) : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [δ]
    ring
  rw [hmul] at hbound
  linarith [mul_lt_mul_of_pos_right hexp_gt (Real.exp_pos (-r * ((N + 1 : ℕ) : ℝ)))]

/-- **No `π`-periodic holomorphic extension past strip width `ρ / 2`**: for any `ρ > 0` and
`R > ρ / 2`, `counterexStripDist hρ` is not represented by the torus restriction of any
`π`-periodic holomorphic function on `periodicStrip 1 R`. -/
theorem not_exists_piPeriodic_holomorphicExt_of_gt_half {ρ R : ℝ}
    (hρ : 0 < ρ) (hR : ρ / 2 < R) :
    ¬ ∃ (F : CVec 1 → ℂ)
        (hf : Integrable (fun q : TwoPiTorus 1 ↦ F ((2 : ℂ)⁻¹ • twoPiLift q))
          (twoPiHaarMeasure 1)),
        DifferentiableOn ℂ F (periodicStrip 1 R) ∧
        (∀ z ∈ periodicStrip 1 R, ∀ m : Fin 1 → ℤ,
          F (z + (π : ℂ) • ofRealVec (intVec m)) = F z) ∧
        PeriodicDist.ofIntegrableFun hf = counterexStripDist hρ := by
  rintro ⟨F, hf, hF, hper, hfu⟩
  let G : CVec 1 → ℂ := fun w ↦ F ((2 : ℂ)⁻¹ • w)
  have him_half (w : CVec 1) : imVec ((2 : ℂ)⁻¹ • w) = (2 : ℝ)⁻¹ • imVec w := by
    ext j
    simp only [imVec_apply, PiLp.smul_apply, smul_eq_mul]
    simp only [mul_im, inv_re, re_ofNat, normSq_ofNat, div_self_mul_self', inv_im, im_ofNat,
      neg_zero, zero_div, zero_mul, add_zero]
  have hmaps : Set.MapsTo (fun w : CVec 1 ↦ (2 : ℂ)⁻¹ • w)
      (periodicStrip 1 (2 * R)) (periodicStrip 1 R) := by
    intro w hw
    rw [mem_periodicStrip_iff] at hw ⊢
    rw [him_half, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    linarith
  have hG_diff : DifferentiableOn ℂ G (periodicStrip 1 (2 * R)) :=
    hF.comp ((differentiable_id.const_smul (2 : ℂ)⁻¹).differentiableOn) hmaps
  have hG_per : ∀ w ∈ periodicStrip 1 (2 * R), ∀ m : Fin 1 → ℤ,
      G (w + (2 * π : ℂ) • ofRealVec (intVec m)) = G w := by
    intro w hw m
    dsimp only [G]
    have hsmul : (2 : ℂ)⁻¹ • (w + (2 * π : ℂ) • ofRealVec (intVec m)) =
        (2 : ℂ)⁻¹ • w + (π : ℂ) • ofRealVec (intVec m) := by
      rw [smul_add, smul_smul]
      congr 2
      ring
    rw [hsmul]
    exact hper ((2 : ℂ)⁻¹ • w) (hmaps hw) m
  have hdecay := hasExpFourierDecay_of_differentiableOn_periodicStrip
    (by linarith : 0 < 2 * R) hG_diff hG_per
  have heq : PeriodicDist.ofIntegrableFun (integrable_comp_twoPiLift (by linarith : 0 < 2 * R)
      hG_diff hG_per) = PeriodicDist.ofIntegrableFun hf := by
    ext φ
    rfl
  rw [heq, hfu] at hdecay
  exact not_hasExpFourierDecay_counterexStripDist_of_gt hρ (by linarith) hdecay

/-- **Counterexample for unrescaled strip width on `[0, L_i]`**:
for `L = fun _ : Fin 1 ↦ π` (satisfying Case A) and any `ρ > 0`, `counterexStripDist hρ` is a
zero-mean, real-valued periodic distribution in `Y^{-1}` and every `PM^{-p}` (`p > 0`) with
`HasExpFourierDecay ρ`, yet admits no `π`-periodic holomorphic extension on `periodicStrip 1 R`
for any `R > ρ / 2` (in particular `R = ρ`), and its physical holomorphic extension blows up at
`sharpStripRay 1 (ρ / 2)` where `‖imVec‖ = ρ / 2 < ρ`. -/
theorem erratum_unrescaled_strip_radius_counterexample {ρ : ℝ} (hρ : 0 < ρ) :
    IsCaseA (fun _ : Fin 1 ↦ π) ∧
    fourierCoeffDist (counterexStripDist hρ) 0 = 0 ∧
    IsRealScalarDist (counterexStripDist hρ) ∧
    HasExpFourierDecay ρ (counterexStripDist hρ) ∧
    MemWiener (-1) (counterexStripDist hρ) ∧
    (∀ p : ℝ, 0 < p → MemPseudomeasure (-p) (counterexStripDist hρ)) ∧
    ‖imVec (sharpStripRay 1 (ρ / 2))‖ = ρ / 2 ∧
    Tendsto (fun t : ℝ ↦ ‖holomorphicExt (counterexStripDist hρ) (physMap (sharpStripRay 1 t))‖)
      (𝓝[<] (ρ / 2)) atTop ∧
    (∀ R : ℝ, ρ / 2 < R →
      ¬ ∃ (F : CVec 1 → ℂ)
          (hf : Integrable (fun q : TwoPiTorus 1 ↦ F ((2 : ℂ)⁻¹ • twoPiLift q))
            (twoPiHaarMeasure 1)),
          DifferentiableOn ℂ F (periodicStrip 1 R) ∧
          (∀ z ∈ periodicStrip 1 R, ∀ m : Fin 1 → ℤ,
            F (z + (π : ℂ) • ofRealVec (intVec m)) = F z) ∧
          PeriodicDist.ofIntegrableFun hf = counterexStripDist hρ) ∧
    (¬ ∃ (F : CVec 1 → ℂ)
        (hf : Integrable (fun q : TwoPiTorus 1 ↦ F ((2 : ℂ)⁻¹ • twoPiLift q))
          (twoPiHaarMeasure 1)),
        DifferentiableOn ℂ F (periodicStrip 1 ρ) ∧
        (∀ z ∈ periodicStrip 1 ρ, ∀ m : Fin 1 → ℤ,
          F (z + (π : ℂ) • ofRealVec (intVec m)) = F z) ∧
        PeriodicDist.ofIntegrableFun hf = counterexStripDist hρ) :=
  ⟨isCaseA_pi, fourierCoeffDist_counterexStripDist_zero hρ,
    isRealScalarDist_counterexStripDist hρ, hasExpFourierDecay_counterexStripDist hρ,
    memWiener_counterexStripDist hρ, fun _ hp ↦ memPseudomeasure_counterexStripDist hρ hp,
    norm_imVec_sharpStripRay 1 (half_pos hρ).le,
    tendsto_norm_holomorphicExt_counterexStripDist_physMap_atTop hρ,
    fun _ hR ↦ not_exists_piPeriodic_holomorphicExt_of_gt_half hρ hR,
    not_exists_piPeriodic_holomorphicExt_of_gt_half hρ (by linarith)⟩

/-! ### 4. Joint Non-Vacuity Witnesses (Case A and Case B) -/

private def singleCosineCoeff (n : ℕ) [NeZero n] (c : ℝ) (k : Fin n → ℤ) : ℂ :=
  if k = Pi.single 0 (1 : ℤ) ∨ k = -(Pi.single 0 (1 : ℤ)) then (c : ℂ) else 0

private theorem isTemperateFourier_singleCosineCoeff (n : ℕ) [NeZero n] (c : ℝ) :
    IsTemperateFourier (singleCosineCoeff n c) := by
  refine ⟨|c|, 0, abs_nonneg c, fun k ↦ ?_⟩
  rw [pow_zero, mul_one]
  simp only [singleCosineCoeff]
  split_ifs
  · rw [Complex.norm_real, Real.norm_eq_abs]
  · simp [abs_nonneg]

/-- Real-valued, zero-mean single-cosine periodic distribution `2 c cos(x_0)` with Fourier
coefficients `c` at `± e_0` and `0` elsewhere. -/
def singleCosineDist (n : ℕ) [NeZero n] (c : ℝ) : PeriodicDist n ℂ :=
  PeriodicDist.ofFourierCoeffs (singleCosineCoeff n c)
    (isTemperateFourier_singleCosineCoeff n c)

/-- Fourier coefficients of `singleCosineDist n c`. -/
@[simp] theorem fourierCoeffDist_singleCosineDist (n : ℕ) [NeZero n] (c : ℝ) (k : Fin n → ℤ) :
    fourierCoeffDist (singleCosineDist n c) k =
      if k = Pi.single 0 (1 : ℤ) ∨ k = -(Pi.single 0 (1 : ℤ)) then (c : ℂ) else 0 := by
  rw [singleCosineDist, fourierCoeffDist_ofFourierCoeffs]
  rfl

/-- The zero-frequency mode of `singleCosineDist n c` vanishes. -/
theorem fourierCoeffDist_singleCosineDist_zero (n : ℕ) [NeZero n] (c : ℝ) :
    fourierCoeffDist (singleCosineDist n c) 0 = 0 := by
  have he : (Pi.single 0 (1 : ℤ) : Fin n → ℤ) ≠ 0 := pi_single_zero_ne_zero one_ne_zero
  rw [fourierCoeffDist_singleCosineDist]
  refine ite_eq_right_iff.2 ?_
  rintro (h | h)
  · exact (he h.symm).elim
  · exact (he (neg_eq_zero.1 h.symm)).elim

/-- `singleCosineDist n c` is nonzero whenever `c ≠ 0`. -/
theorem singleCosineDist_ne_zero (n : ℕ) [NeZero n] {c : ℝ} (hc : c ≠ 0) :
    singleCosineDist n c ≠ 0 := by
  intro h
  have h1 := congrArg (fun u ↦ fourierCoeffDist u (Pi.single 0 (1 : ℤ))) h
  simp only [fourierCoeffDist_singleCosineDist, true_or, ↓reduceIte, fourierCoeffDist_zero] at h1
  exact hc (Complex.ofReal_eq_zero.1 h1)

/-- `singleCosineDist n c` is a real-valued scalar periodic distribution. -/
theorem isRealScalarDist_singleCosineDist (n : ℕ) [NeZero n] (c : ℝ) :
    IsRealScalarDist (singleCosineDist n c) := by
  intro k
  simp only [fourierCoeffDist_singleCosineDist]
  have hiff : (-k = Pi.single 0 (1 : ℤ) ∨ -k = -(Pi.single 0 (1 : ℤ))) ↔
      (k = Pi.single 0 (1 : ℤ) ∨ k = -(Pi.single 0 (1 : ℤ))) := by
    constructor <;> rintro (h | h)
    · exact Or.inr (neg_eq_iff_eq_neg.1 h)
    · exact Or.inl (neg_inj.1 h)
    · exact Or.inr (by rw [h])
    · exact Or.inl (by rw [h, neg_neg])
  split_ifs with h1 h2 h2'
  · simp
  · exact (h2 (hiff.1 h1)).elim
  · exact (h1 (hiff.2 h2')).elim
  · simp

/-- `singleCosineDist n c` belongs to `Y^m` for every `m : ℝ`. -/
theorem memWiener_singleCosineDist (n : ℕ) [NeZero n] (m c : ℝ) :
    MemWiener m (singleCosineDist n c) := by
  rw [memWiener_def]
  let e₀ : Fin n → ℤ := Pi.single 0 (1 : ℤ)
  refine summable_of_ne_finset_zero (s := ({e₀, -e₀} : Finset (Fin n → ℤ))) fun k hk ↦ ?_
  have hno : ¬ (k = e₀ ∨ k = -e₀) := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hk
  simp [fourierCoeffDist_singleCosineDist, e₀, hno]

/-- Exact `Y^m` norm of `singleCosineDist n c`: `wienerNorm m (singleCosineDist n c) = 2 * |c|`. -/
theorem wienerNorm_singleCosineDist (n : ℕ) [NeZero n] (m c : ℝ) :
    wienerNorm m (singleCosineDist n c) = 2 * |c| := by
  let e₀ : Fin n → ℤ := Pi.single 0 (1 : ℤ)
  have he_ne : e₀ ≠ 0 := pi_single_zero_ne_zero one_ne_zero
  have he_ne_neg : e₀ ≠ -e₀ := fun h ↦ by
    have h0 := congrFun h 0
    simp [e₀] at h0
  have hnorm_e : ‖intVec e₀‖ = 1 := norm_intVec_single_one n
  have hnorm_neg : ‖intVec (-e₀)‖ = 1 := by rw [intVec_neg, norm_neg, hnorm_e]
  rw [wienerNorm_def, tsum_eq_sum (s := ({e₀, -e₀} : Finset (Fin n → ℤ)))]
  · rw [Finset.sum_pair he_ne_neg]
    simp only [freqWeight_of_ne_zero _ he_ne, freqWeight_of_ne_zero _ (neg_ne_zero.2 he_ne),
      hnorm_e, hnorm_neg, Real.one_rpow, one_mul, fourierCoeffDist_singleCosineDist, e₀,
      true_or, or_true, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
    ring
  · intro k hk
    have hno : ¬ (k = e₀ ∨ k = -e₀) := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hk
    simp [fourierCoeffDist_singleCosineDist, e₀, hno]

/-- `singleCosineDist n c` belongs to `PM^a` for every `a : ℝ`. -/
theorem memPseudomeasure_singleCosineDist (n : ℕ) [NeZero n] (a c : ℝ) :
    MemPseudomeasure a (singleCosineDist n c) := by
  refine ⟨|c|, ?_⟩
  rintro _ ⟨k, rfl⟩
  dsimp only
  simp only [fourierCoeffDist_singleCosineDist]
  split_ifs with hk
  · have hnorm : ‖intVec k‖ = 1 := by
      rcases hk with rfl | rfl
      · exact norm_intVec_single_one n
      · rw [intVec_neg, norm_neg, norm_intVec_single_one n]
    rw [hnorm, Real.one_rpow, one_mul, Complex.norm_real, Real.norm_eq_abs]
  · simp [abs_nonneg]

/-- Upper bound `‖singleCosineDist n c‖_{PM^a} ≤ |c|` in `ZeroMeanPM n ℂ a`. -/
theorem norm_zeroMeanPM_singleCosineDist_le (n : ℕ) [NeZero n] (a c : ℝ) :
    ‖(⟨singleCosineDist n c, fourierCoeffDist_singleCosineDist_zero n c,
      memPseudomeasure_singleCosineDist n a c⟩ : ZeroMeanPM n ℂ a)‖ ≤ |c| := by
  rw [ZeroMeanPM.norm_def]
  refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨k, rfl⟩
  dsimp only
  simp only [fourierCoeffDist_singleCosineDist]
  split_ifs with hk
  · have hnorm : ‖intVec k‖ = 1 := by
      rcases hk with rfl | rfl
      · exact norm_intVec_single_one n
      · rw [intVec_neg, norm_neg, norm_intVec_single_one n]
    rw [hnorm, Real.one_rpow, one_mul, Complex.norm_real, Real.norm_eq_abs]
  · simp [abs_nonneg]

private theorem isCaseA_ones (n : ℕ) : IsCaseA (fun _ : Fin n ↦ (1 : ℝ)) :=
  (isCaseA_def _).2 fun _ ↦ by linarith [Real.two_le_pi]

private theorem omegaF_nonempty_four_pi (n : ℕ) [NeZero n] :
    (omegaF (fun _ : Fin n ↦ 4 * π)).Nonempty := by
  refine ⟨Pi.single 0 (1 : ℤ), mem_omegaF.2 ⟨pi_single_zero_ne_zero one_ne_zero, ?_⟩⟩
  have hfreq : ksFreqSq (fun _ : Fin n ↦ 4 * π) (Pi.single 0 (1 : ℤ)) = 1 / 4 := by
    rw [ksFreqSq_def, Finset.sum_eq_single (0 : Fin n) (fun _ _ hj ↦ by simp [hj]) (by simp)]
    simp only [Pi.single_eq_same, Int.cast_one, one_pow, mul_one]
    have hpi : π ≠ 0 := Real.pi_ne_zero
    field_simp
    norm_num
  rw [ksSymbol_def, hfreq]
  norm_num

/-- **Joint non-vacuity (Case A, Wiener space `Y^{-1}`)**: for every `n ≥ 1`, `L_j = 1` satisfies
Case A (`L_j < 2π`), and there exists a nonzero, real-valued, zero-mean initial datum `φ₀ ∈ Y^{-1}`
admitting a global mild Kuramoto-Sivashinsky solution (`T = ⊤`). -/
theorem nonvacuity_caseA_wiener (n : ℕ) [NeZero n] :
    let L : Fin n → ℝ := fun _ ↦ 1
    IsCaseA L ∧
      ∃ φ₀ : PeriodicDist n ℂ, φ₀ ≠ 0 ∧ fourierCoeffDist φ₀ 0 = 0 ∧ IsRealScalarDist φ₀ ∧
        MemWiener (-1) φ₀ ∧
        ∃ φ : NNReal → PeriodicDist n ℂ,
          MemY (-1) (fun t ↦ meanZeroProj (φ t)) ∧
          MemX ⊤ 3 (fun t ↦ meanZeroProj (φ t)) ∧
          IsMildKSSolution L ⊤ φ₀ φ := by
  intro L
  have hL : ∀ j : Fin n, 0 < L j := fun _ ↦ zero_lt_one
  have hA : IsCaseA L := isCaseA_ones n
  obtain ⟨ε, hε, hEx⟩ := existY_neg_one hL ⊤ (Or.inl hA)
  let c : ℝ := ε / 4
  have hc_pos : 0 < c := by positivity
  let φ₀ : PeriodicDist n ℂ := singleCosineDist n c
  have hφ₀_zero : fourierCoeffDist φ₀ 0 = 0 := fourierCoeffDist_singleCosineDist_zero n c
  have hproj : meanZeroProj φ₀ = φ₀ := meanZeroProj_eq_self hφ₀_zero
  have hmem : MemWiener (-1) (meanZeroProj φ₀) := hproj.symm ▸ memWiener_singleCosineDist n (-1) c
  have hnorm : wienerNorm (-1) (meanZeroProj φ₀) < ε := by
    rw [hproj, wienerNorm_singleCosineDist, abs_of_pos hc_pos]
    dsimp only [c]
    linarith
  exact ⟨hA, φ₀, singleCosineDist_ne_zero n hc_pos.ne', hφ₀_zero,
    isRealScalarDist_singleCosineDist n c, memWiener_singleCosineDist n (-1) c,
    hEx φ₀ hmem hnorm⟩

/-- **Joint non-vacuity (Case B, Wiener space `Y^{-1}`)**: for every `n ≥ 1`, `L_j = 4π` has
nonempty unstable mode set `Ω_F`, and there exists a nonzero, real-valued, zero-mean initial datum
`φ₀ ∈ Y^{-1}` admitting a mild Kuramoto-Sivashinsky solution on `[0, 1]`. -/
theorem nonvacuity_caseB_wiener (n : ℕ) [NeZero n] :
    let L : Fin n → ℝ := fun _ ↦ 4 * π
    (omegaF L).Nonempty ∧
      ∃ φ₀ : PeriodicDist n ℂ, φ₀ ≠ 0 ∧ fourierCoeffDist φ₀ 0 = 0 ∧ IsRealScalarDist φ₀ ∧
        MemWiener (-1) φ₀ ∧
        ∃ φ : NNReal → PeriodicDist n ℂ,
          MemY (-1) (fun t ↦ meanZeroProj (φ t)) ∧
          MemX 1 3 (fun t ↦ meanZeroProj (φ t)) ∧
          IsMildKSSolution L 1 φ₀ φ := by
  intro L
  have hL : ∀ j : Fin n, 0 < L j := fun _ ↦ by positivity
  obtain ⟨ε, hε, hEx⟩ := existY_neg_one hL 1 (Or.inr ENNReal.one_lt_top)
  let c : ℝ := ε / 4
  have hc_pos : 0 < c := by positivity
  let φ₀ : PeriodicDist n ℂ := singleCosineDist n c
  have hφ₀_zero : fourierCoeffDist φ₀ 0 = 0 := fourierCoeffDist_singleCosineDist_zero n c
  have hproj : meanZeroProj φ₀ = φ₀ := meanZeroProj_eq_self hφ₀_zero
  have hmem : MemWiener (-1) (meanZeroProj φ₀) := hproj.symm ▸ memWiener_singleCosineDist n (-1) c
  have hnorm : wienerNorm (-1) (meanZeroProj φ₀) < ε := by
    rw [hproj, wienerNorm_singleCosineDist, abs_of_pos hc_pos]
    dsimp only [c]
    linarith
  exact ⟨omegaF_nonempty_four_pi n, φ₀, singleCosineDist_ne_zero n hc_pos.ne', hφ₀_zero,
    isRealScalarDist_singleCosineDist n c, memWiener_singleCosineDist n (-1) c,
    hEx φ₀ hmem hnorm⟩

/-- **Joint non-vacuity (Case A and Case B, 1D pseudomeasure space `PM^{-1/4}`)**:
in dimension `n = 1` with `p = 1/4`, nonzero real-valued zero-mean initial data in `PM^{-1/4}`
yield mild Kuramoto-Sivashinsky solutions in both Case A (`L = 1`, `T = ⊤`) and Case B
(`L = 4π`, `T = 1`, with `Ω_F` nonempty). -/
theorem nonvacuity_caseA_caseB_pm1D :
    let LA : Fin 1 → ℝ := fun _ ↦ 1
    let LB : Fin 1 → ℝ := fun _ ↦ 4 * π
    let p : ℝ := 1 / 4
    (IsCaseA LA ∧
      ∃ φ₀ : PeriodicDist 1 ℂ, φ₀ ≠ 0 ∧ fourierCoeffDist φ₀ 0 = 0 ∧ IsRealScalarDist φ₀ ∧
        MemPseudomeasure (-p) φ₀ ∧
        ∃ φ : NNReal → PeriodicDist 1 ℂ,
          MemPM (-p) (fun t ↦ meanZeroProj (φ t)) ∧
          MemX ⊤ (2 + p) (fun t ↦ meanZeroProj (φ t)) ∧
          IsMildKSSolution LA ⊤ φ₀ φ) ∧
    ((omegaF LB).Nonempty ∧
      ∃ φ₀ : PeriodicDist 1 ℂ, φ₀ ≠ 0 ∧ fourierCoeffDist φ₀ 0 = 0 ∧ IsRealScalarDist φ₀ ∧
        MemPseudomeasure (-p) φ₀ ∧
        ∃ φ : NNReal → PeriodicDist 1 ℂ,
          MemPM (-p) (fun t ↦ meanZeroProj (φ t)) ∧
          MemX 1 (2 + p) (fun t ↦ meanZeroProj (φ t)) ∧
          IsMildKSSolution LB 1 φ₀ φ) := by
  intro LA LB p
  have hp0 : (0 : ℝ) < p := by norm_num [p]
  have hp1 : p < 1 / 2 := by norm_num [p]
  constructor
  · have hLA : ∀ j : Fin 1, 0 < LA j := fun _ ↦ zero_lt_one
    have hA : IsCaseA LA := isCaseA_ones 1
    obtain ⟨ε, hε, hEx⟩ := n1_pseudomeasure_theorem hLA (T := ⊤) (Or.inl hA) hp0 hp1
    let c : ℝ := ε / 2
    have hc_pos : 0 < c := by positivity
    let φ₀ : PeriodicDist 1 ℂ := singleCosineDist 1 c
    have hφ₀_zero : fourierCoeffDist φ₀ 0 = 0 := fourierCoeffDist_singleCosineDist_zero 1 c
    have hproj : meanZeroProj φ₀ = φ₀ := meanZeroProj_eq_self hφ₀_zero
    have hmem : MemPseudomeasure (-p) (meanZeroProj φ₀) :=
      hproj.symm ▸ memPseudomeasure_singleCosineDist 1 (-p) c
    have hnorm : ‖(⟨meanZeroProj φ₀, fourierCoeffDist_meanZeroProj_zero φ₀, hmem⟩ :
        ZeroMeanPM 1 ℂ (-p))‖ < ε := by
      have heq : (⟨meanZeroProj φ₀, fourierCoeffDist_meanZeroProj_zero φ₀, hmem⟩ :
          ZeroMeanPM 1 ℂ (-p)) =
          ⟨φ₀, hφ₀_zero, memPseudomeasure_singleCosineDist 1 (-p) c⟩ := by
        ext1; exact hproj
      rw [heq]
      exact (norm_zeroMeanPM_singleCosineDist_le 1 (-p) c).trans_lt (by
        rw [abs_of_pos hc_pos]; dsimp only [c]; linarith)
    exact ⟨hA, φ₀, singleCosineDist_ne_zero 1 hc_pos.ne', hφ₀_zero,
      isRealScalarDist_singleCosineDist 1 c, memPseudomeasure_singleCosineDist 1 (-p) c,
      hEx φ₀ hmem hnorm⟩
  · have hLB : ∀ j : Fin 1, 0 < LB j := fun _ ↦ by positivity
    obtain ⟨ε, hε, hEx⟩ :=
      n1_pseudomeasure_theorem hLB (T := 1) (Or.inr ENNReal.one_lt_top) hp0 hp1
    let c : ℝ := ε / 2
    have hc_pos : 0 < c := by positivity
    let φ₀ : PeriodicDist 1 ℂ := singleCosineDist 1 c
    have hφ₀_zero : fourierCoeffDist φ₀ 0 = 0 := fourierCoeffDist_singleCosineDist_zero 1 c
    have hproj : meanZeroProj φ₀ = φ₀ := meanZeroProj_eq_self hφ₀_zero
    have hmem : MemPseudomeasure (-p) (meanZeroProj φ₀) :=
      hproj.symm ▸ memPseudomeasure_singleCosineDist 1 (-p) c
    have hnorm : ‖(⟨meanZeroProj φ₀, fourierCoeffDist_meanZeroProj_zero φ₀, hmem⟩ :
        ZeroMeanPM 1 ℂ (-p))‖ < ε := by
      have heq : (⟨meanZeroProj φ₀, fourierCoeffDist_meanZeroProj_zero φ₀, hmem⟩ :
          ZeroMeanPM 1 ℂ (-p)) =
          ⟨φ₀, hφ₀_zero, memPseudomeasure_singleCosineDist 1 (-p) c⟩ := by
        ext1; exact hproj
      rw [heq]
      exact (norm_zeroMeanPM_singleCosineDist_le 1 (-p) c).trans_lt (by
        rw [abs_of_pos hc_pos]; dsimp only [c]; linarith)
    exact ⟨omegaF_nonempty_four_pi 1, φ₀, singleCosineDist_ne_zero 1 hc_pos.ne', hφ₀_zero,
      isRealScalarDist_singleCosineDist 1 c, memPseudomeasure_singleCosineDist 1 (-p) c,
      hEx φ₀ hmem hnorm⟩

/-- **Joint non-vacuity (Case A and Case B, 2D pseudomeasure space `PM^{3/4}`)**:
in dimension `n = 2` with `p = 1/4`, nonzero real-valued zero-mean initial data in `PM^{1-p}`
yield mild Kuramoto-Sivashinsky solutions in both Case A (`L = 1`, `T = ⊤`) and Case B
(`L = 4π`, `T = 1`, with `Ω_F` nonempty). -/
theorem nonvacuity_caseA_caseB_pm2D :
    let LA : Fin 2 → ℝ := fun _ ↦ 1
    let LB : Fin 2 → ℝ := fun _ ↦ 4 * π
    let p : ℝ := 1 / 4
    (IsCaseA LA ∧
      ∃ φ₀ : PeriodicDist 2 ℂ, φ₀ ≠ 0 ∧ fourierCoeffDist φ₀ 0 = 0 ∧ IsRealScalarDist φ₀ ∧
        MemPseudomeasure (1 - p) φ₀ ∧
        ∃ φ : NNReal → PeriodicDist 2 ℂ,
          MemPM (1 - p) (fun t ↦ meanZeroProj (φ t)) ∧
          MemX ⊤ (2 + p) (fun t ↦ meanZeroProj (φ t)) ∧
          IsMildKSSolution LA ⊤ φ₀ φ) ∧
    ((omegaF LB).Nonempty ∧
      ∃ φ₀ : PeriodicDist 2 ℂ, φ₀ ≠ 0 ∧ fourierCoeffDist φ₀ 0 = 0 ∧ IsRealScalarDist φ₀ ∧
        MemPseudomeasure (1 - p) φ₀ ∧
        ∃ φ : NNReal → PeriodicDist 2 ℂ,
          MemPM (1 - p) (fun t ↦ meanZeroProj (φ t)) ∧
          MemX 1 (2 + p) (fun t ↦ meanZeroProj (φ t)) ∧
          IsMildKSSolution LB 1 φ₀ φ) := by
  intro LA LB p
  have hp0 : (0 : ℝ) < p := by norm_num [p]
  have hp1 : p < 1 / 2 := by norm_num [p]
  constructor
  · have hLA : ∀ j : Fin 2, 0 < LA j := fun _ ↦ zero_lt_one
    have hA : IsCaseA LA := isCaseA_ones 2
    obtain ⟨ε, hε, hEx⟩ := n2_pseudomeasure_theorem hLA (T := ⊤) (Or.inl hA) hp0 hp1
    let c : ℝ := ε / 2
    have hc_pos : 0 < c := by positivity
    let φ₀ : PeriodicDist 2 ℂ := singleCosineDist 2 c
    have hφ₀_zero : fourierCoeffDist φ₀ 0 = 0 := fourierCoeffDist_singleCosineDist_zero 2 c
    have hproj : meanZeroProj φ₀ = φ₀ := meanZeroProj_eq_self hφ₀_zero
    have hmem : MemPseudomeasure (1 - p) (meanZeroProj φ₀) :=
      hproj.symm ▸ memPseudomeasure_singleCosineDist 2 (1 - p) c
    have hnorm : ‖(⟨meanZeroProj φ₀, fourierCoeffDist_meanZeroProj_zero φ₀, hmem⟩ :
        ZeroMeanPM 2 ℂ (1 - p))‖ < ε := by
      have heq : (⟨meanZeroProj φ₀, fourierCoeffDist_meanZeroProj_zero φ₀, hmem⟩ :
          ZeroMeanPM 2 ℂ (1 - p)) =
          ⟨φ₀, hφ₀_zero, memPseudomeasure_singleCosineDist 2 (1 - p) c⟩ := by
        ext1; exact hproj
      rw [heq]
      exact (norm_zeroMeanPM_singleCosineDist_le 2 (1 - p) c).trans_lt (by
        rw [abs_of_pos hc_pos]; dsimp only [c]; linarith)
    exact ⟨hA, φ₀, singleCosineDist_ne_zero 2 hc_pos.ne', hφ₀_zero,
      isRealScalarDist_singleCosineDist 2 c, memPseudomeasure_singleCosineDist 2 (1 - p) c,
      hEx φ₀ hmem hnorm⟩
  · have hLB : ∀ j : Fin 2, 0 < LB j := fun _ ↦ by positivity
    obtain ⟨ε, hε, hEx⟩ :=
      n2_pseudomeasure_theorem hLB (T := 1) (Or.inr ENNReal.one_lt_top) hp0 hp1
    let c : ℝ := ε / 2
    have hc_pos : 0 < c := by positivity
    let φ₀ : PeriodicDist 2 ℂ := singleCosineDist 2 c
    have hφ₀_zero : fourierCoeffDist φ₀ 0 = 0 := fourierCoeffDist_singleCosineDist_zero 2 c
    have hproj : meanZeroProj φ₀ = φ₀ := meanZeroProj_eq_self hφ₀_zero
    have hmem : MemPseudomeasure (1 - p) (meanZeroProj φ₀) :=
      hproj.symm ▸ memPseudomeasure_singleCosineDist 2 (1 - p) c
    have hnorm : ‖(⟨meanZeroProj φ₀, fourierCoeffDist_meanZeroProj_zero φ₀, hmem⟩ :
        ZeroMeanPM 2 ℂ (1 - p))‖ < ε := by
      have heq : (⟨meanZeroProj φ₀, fourierCoeffDist_meanZeroProj_zero φ₀, hmem⟩ :
          ZeroMeanPM 2 ℂ (1 - p)) =
          ⟨φ₀, hφ₀_zero, memPseudomeasure_singleCosineDist 2 (1 - p) c⟩ := by
        ext1; exact hproj
      rw [heq]
      exact (norm_zeroMeanPM_singleCosineDist_le 2 (1 - p) c).trans_lt (by
        rw [abs_of_pos hc_pos]; dsimp only [c]; linarith)
    exact ⟨omegaF_nonempty_four_pi 2, φ₀, singleCosineDist_ne_zero 2 hc_pos.ne', hφ₀_zero,
      isRealScalarDist_singleCosineDist 2 c, memPseudomeasure_singleCosineDist 2 (1 - p) c,
      hEx φ₀ hmem hnorm⟩

end Papers.arxiv_2308_08078
