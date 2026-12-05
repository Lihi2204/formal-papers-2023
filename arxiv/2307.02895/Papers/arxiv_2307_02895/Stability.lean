module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Loredana Camelia Culda, Eva Kaslik, and Mihaela Neamțu, "Dynamics of a discrete-time mixed
oligopoly Cournot-type model with three time delays", arXiv:2307.02895,
https://arxiv.org/abs/2307.02895. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2307_02895/README.md. -/

public import PaperLib.Dynamics.DifferenceEquation.DelayLinearization
public import Papers.arxiv_2307_02895.CharPoly
public import Papers.arxiv_2307_02895.Linearization
public import Papers.arxiv_2307_02895.Model

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Topology.Order.IntermediateValue

/-!
# Local and Global Stability Theorems for the Mixed Cournot Three-Delay Model

This module formalizes the stability theorems of Section 3 of
`main.tex` (`arXiv:2307.02895`):

1. **Boundary equilibrium `E₀` (Theorem 1)**:
   - Spectral saddle property (`cournotE0_spectral_saddle`): under `(A.1)` and `α > 0`, the delay
     companion matrix at `E₀` always admits an eigenvalue `> 1` (`boundaryUnstableEig`) and an
     eigenvalue of modulus `< 1` (`(δ / 2) ^ (1 / (τ₂ + 1))` for `n ≥ 2`, and `0` whenever `n = 1`
     or `0 < maxDelay τ₀ τ₁ τ₂`).
   - Exact hyperbolicity equivalence (`isHyperbolic_cournotE0_iff`): the linearization at `E₀` has
     no eigenvalue on the unit circle if and only if `eps2 n δ ≠ 1`.
   - Nonlinear Lyapunov instability (`not_isDiscreteLyapunovStable_cournotMap_E0State`): `E₀` is
     never Lyapunov stable (nor locally asymptotically stable) under `cournotMap`.
2. **Positive equilibrium `E_+` (Theorems 2, 3, 4, and the `ε₂ + ε₀ ≤ 1` regime)**:
   - Theorem 2 delay-free stability (`thm_stab_no_delays_if`,
     `thm_stab_no_delays_delayZero_if`, and Schur equivalence `thm_stab_no_delays_spectral_iff`).
   - Theorem 3 stability for `τ₂ = 0` and arbitrary `τ₀, τ₁` (`thm_stab_delays_tau2_zero`,
     `tendsto_cournotOrbit_EPlusVec_tau2_zero`).
   - Theorem 4 stability for `τ₀ + τ₁ = τ₂` (`thm_stab_equal_delays`,
     `tendsto_cournotOrbit_EPlusVec_equal_delays`).
   - All-delay stability under `ε₂ + ε₀ ≤ 1`
     (`isDiscreteLocallyAsymptoticallyStable_EPlus_of_add_le_one`).
3. **Private-only model without the public firm (`\eqref{system.without.public.firm}`, Sec. 3.3)**:
   - Complete local and global asymptotic stability equivalence (`eps2 n δ < 1`) for `privateMap`
     at `privateEqState` (`isDiscreteGloballyAsymptoticallyStable_privateMap_of_eps2_lt_one`,
     `isDiscreteLocallyAsymptoticallyStable_privateMap_iff`,
     `isDiscreteGloballyAsymptoticallyStable_privateMap_iff`), plus invariant-subspace convergence
     to `E₀` when `q₀ ≡ 0` (`tendsto_cournotMap_E0State_of_zero_public`).

## Main declarations

- `Papers.arxiv_2307_02895.cournotE0_spectral_saddle`,
  `Papers.arxiv_2307_02895.isHyperbolic_cournotE0_iff`,
  `Papers.arxiv_2307_02895.not_isDiscreteLyapunovStable_cournotMap_E0State`.
- `Papers.arxiv_2307_02895.thm_stab_no_delays_spectral_iff`,
  `Papers.arxiv_2307_02895.thm_stab_no_delays_if`,
  `Papers.arxiv_2307_02895.thm_stab_no_delays_delayZero_if`.
- `Papers.arxiv_2307_02895.thm_stab_delays_tau2_zero`,
  `Papers.arxiv_2307_02895.tendsto_cournotOrbit_EPlusVec_tau2_zero`.
- `Papers.arxiv_2307_02895.thm_stab_equal_delays`,
  `Papers.arxiv_2307_02895.tendsto_cournotOrbit_EPlusVec_equal_delays`,
  `Papers.arxiv_2307_02895.isDiscreteLocallyAsymptoticallyStable_EPlus_of_add_le_one`.
- `Papers.arxiv_2307_02895.isDiscreteGloballyAsymptoticallyStable_privateMap_of_eps2_lt_one`,
  `Papers.arxiv_2307_02895.isDiscreteLocallyAsymptoticallyStable_privateMap_iff`,
  `Papers.arxiv_2307_02895.isDiscreteGloballyAsymptoticallyStable_privateMap_iff`,
  `Papers.arxiv_2307_02895.tendsto_cournotMap_E0State_of_zero_public`.
-/

@[expose] public section

namespace Papers.arxiv_2307_02895

open Filter Dynamics
open scoped Matrix Topology

/-! ### 1. Boundary equilibrium `E₀`: saddle spectrum, hyperbolicity, and instability (Theorem 1) -/

section BoundaryEquilibrium

private lemma cournotE0_unstableEig_mem_spectrum {n : ℕ} (hn : 1 ≤ n) {a₀ a₁ b δ α : ℝ}
    (hb : 0 < b) (hδ0 : 0 ≤ δ) (hα : 0 < α) (hA1 : CondA1 n a₀ a₁ δ) (τ₀ τ₁ τ₂ : ℕ) :
    (boundaryUnstableEig n a₀ a₁ δ α : ℂ) ∈
      spectrum ℂ
        ((Matrix.delayCompanionMatrix
          (cournotE0Matrices n a₀ a₁ b δ α τ₀ τ₁ τ₂)).map Complex.ofRealHom) := by
  have hgt : 1 < boundaryUnstableEig n a₀ a₁ δ α :=
    one_lt_boundaryUnstableEig hn hδ0 hα hA1
  have hne : ((boundaryUnstableEig n a₀ a₁ δ α : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hgt).ne'
  rw [Matrix.mem_spectrum_delayCompanionMatrix_iff_of_ne_zero _ hne,
    zTransformPencil_E0_det hn hb hδ0 τ₀ τ₁ τ₂]
  simp

private lemma cournotE0_zero_mem_spectrum_of_n_eq_one {a₀ a₁ b δ α : ℝ} (τ₀ τ₁ τ₂ : ℕ) :
    (0 : ℂ) ∈
      spectrum ℂ
        ((Matrix.delayCompanionMatrix
          (cournotE0Matrices 1 a₀ a₁ b δ α τ₀ τ₁ τ₂)).map Complex.ofRealHom) := by
  rw [Matrix.zero_mem_spectrum_delayCompanionMatrix_iff]
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    cournotE0Matrices 1 a₀ a₁ b δ α τ₀ τ₁ τ₂ (Fin.last (maxDelay τ₀ τ₁ τ₂))
  change M.det = 0
  have hcol1 : ∀ i : Fin 2, M i 1 = 0 := fun i ↦ by
    dsimp [M]
    rw [cournotE0Matrices_def, cournotDelayMatrices_apply, matAe_apply, matB0_apply, matB1_apply,
      matB2_apply]
    fin_cases i <;> simp
  exact Matrix.det_eq_zero_of_column_eq_zero 1 hcol1

private lemma cournotE0_stable_root_mem_spectrum {n : ℕ} (hn : 2 ≤ n) {a₀ a₁ b δ α : ℝ}
    (hb : 0 < b) (hδ0 : 0 < δ) (hδ1 : δ < 1) (τ₀ τ₁ τ₂ : ℕ) :
    ∃ lam : ℂ, 0 < ‖lam‖ ∧ ‖lam‖ < 1 ∧
      lam ∈ spectrum ℂ
        ((Matrix.delayCompanionMatrix
          (cournotE0Matrices n a₀ a₁ b δ α τ₀ τ₁ τ₂)).map Complex.ofRealHom) := by
  let f : ℝ → ℝ := fun t ↦ t ^ (τ₂ + 1) - δ / 2
  have hf_cont : Continuous f := by fun_prop
  have hf0 : f 0 < 0 := by dsimp [f]; rw [zero_pow (Nat.succ_ne_zero τ₂)]; linarith
  have hf1 : 0 < f 1 := by dsimp [f]; rw [one_pow]; linarith
  obtain ⟨r, hr_mem, hfr⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
    hf_cont.continuousOn ⟨hf0.le, hf1.le⟩
  have hr_pow : r ^ (τ₂ + 1) = δ / 2 := sub_eq_zero.mp hfr
  have hr_pos : 0 < r := by
    rcases lt_or_eq_of_le hr_mem.1 with hlt | heq
    · exact hlt
    · exfalso; rw [← heq, zero_pow (Nat.succ_ne_zero τ₂)] at hr_pow; linarith
  have hr_lt_one : r < 1 := by
    rcases lt_or_eq_of_le hr_mem.2 with hlt | heq
    · exact hlt
    · exfalso; rw [heq, one_pow] at hr_pow; linarith
  have hlam_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hfac : (r : ℂ) - ((δ / 2 : ℝ) : ℂ) * (r : ℂ) ^ (-(τ₂ : ℤ)) = 0 := by
    have hmul : (r : ℂ) ^ (τ₂ : ℤ) ≠ 0 := zpow_ne_zero _ hlam_ne
    apply (mul_eq_zero_iff_right hmul).mp
    calc ((r : ℂ) - ((δ / 2 : ℝ) : ℂ) * (r : ℂ) ^ (-(τ₂ : ℤ))) * (r : ℂ) ^ (τ₂ : ℤ)
        = (r : ℂ) * (r : ℂ) ^ (τ₂ : ℤ) -
            ((δ / 2 : ℝ) : ℂ) * ((r : ℂ) ^ (-(τ₂ : ℤ)) * (r : ℂ) ^ (τ₂ : ℤ)) := by ring
      _ = (r : ℂ) ^ (τ₂ + 1) - ((δ / 2 : ℝ) : ℂ) * 1 := by
          rw [← zpow_add₀ hlam_ne, neg_add_cancel, zpow_zero, zpow_natCast, pow_succ']
      _ = (((r ^ (τ₂ + 1) - δ / 2 : ℝ) : ℂ)) := by push_cast; ring
      _ = 0 := by rw [show r ^ (τ₂ + 1) - δ / 2 = 0 from hfr, Complex.ofReal_zero]
  have hspec :
      (r : ℂ) ∈ spectrum ℂ
        ((Matrix.delayCompanionMatrix
          (cournotE0Matrices n a₀ a₁ b δ α τ₀ τ₁ τ₂)).map Complex.ofRealHom) := by
    rw [Matrix.mem_spectrum_delayCompanionMatrix_iff_of_ne_zero _ hlam_ne,
      zTransformPencil_E0_det (by omega : 1 ≤ n) hb hδ0.le τ₀ τ₁ τ₂]
    have hnm1 : n - 1 ≠ 0 := by omega
    rw [hfac, zero_pow hnm1]
    ring
  refine ⟨(r : ℂ), ?_, ?_, hspec⟩
  · simpa [Complex.norm_real, Real.norm_of_nonneg hr_pos.le] using hr_pos
  · simpa [Complex.norm_real, Real.norm_of_nonneg hr_pos.le] using hr_lt_one

/-- **Theorem 1 (Spectral saddle property at `E₀`)**: whenever `1 ≤ n`, `0 < b`, `0 < δ < 1`,
`0 < α`, and `(A.1)` holds, the delay companion linearization at `E₀` admits both an unstable
eigenvalue (`1 < ‖lam_u‖`) and a strictly contractive eigenvalue (`‖lam_s‖ < 1`). -/
theorem cournotE0_spectral_saddle {n : ℕ} (hn : 1 ≤ n) {a₀ a₁ b δ α : ℝ}
    (hb : 0 < b) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hα : 0 < α) (hA1 : CondA1 n a₀ a₁ δ)
    (τ₀ τ₁ τ₂ : ℕ) :
    (∃ lam_u ∈ spectrum ℂ
        ((Matrix.delayCompanionMatrix
          (cournotE0Matrices n a₀ a₁ b δ α τ₀ τ₁ τ₂)).map Complex.ofRealHom),
        1 < ‖lam_u‖) ∧
      (∃ lam_s ∈ spectrum ℂ
        ((Matrix.delayCompanionMatrix
          (cournotE0Matrices n a₀ a₁ b δ α τ₀ τ₁ τ₂)).map Complex.ofRealHom),
        ‖lam_s‖ < 1) := by
  refine ⟨⟨(boundaryUnstableEig n a₀ a₁ δ α : ℂ),
      cournotE0_unstableEig_mem_spectrum hn hb hδ0.le hα hA1 τ₀ τ₁ τ₂, ?_⟩, ?_⟩
  · have hgt := one_lt_boundaryUnstableEig hn hδ0.le hα hA1
    simpa [Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hgt.le)] using hgt
  · rcases eq_or_lt_of_le hn with rfl | hn2
    · exact ⟨0, cournotE0_zero_mem_spectrum_of_n_eq_one τ₀ τ₁ τ₂, by simp⟩
    · obtain ⟨lam_s, _, hlt, hmem⟩ :=
        cournotE0_stable_root_mem_spectrum hn2 hb hδ0 hδ1 τ₀ τ₁ τ₂
      exact ⟨lam_s, hmem, hlt⟩

/-- **Hyperbolicity characterization at `E₀`**: under `1 ≤ n`, `0 < b`, `0 < δ < 1`, `0 < α`, and
`(A.1)`, the linearization at `E₀` has no eigenvalue on the unit circle if and only if
`eps2 n δ ≠ 1`. -/
theorem isHyperbolic_cournotE0_iff {n : ℕ} (hn : 1 ≤ n) {a₀ a₁ b δ α : ℝ}
    (hb : 0 < b) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hα : 0 < α) (hA1 : CondA1 n a₀ a₁ δ)
    (τ₀ τ₁ τ₂ : ℕ) :
    (∀ lam ∈ spectrum ℂ
        ((Matrix.delayCompanionMatrix
          (cournotE0Matrices n a₀ a₁ b δ α τ₀ τ₁ τ₂)).map Complex.ofRealHom),
        ‖lam‖ ≠ 1) ↔
      eps2 n δ ≠ 1 := by
  constructor
  · intro hno heps
    let θ : ℝ := Real.pi / ((τ₂ : ℝ) + 1)
    let lam : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hlam_norm : ‖lam‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hlam_ne : lam ≠ 0 := Complex.exp_ne_zero _
    have hlam_pow : lam ^ (τ₂ + 1) = -1 := by
      dsimp [lam, θ]
      rw [← Complex.exp_nat_mul]
      have hexp : ((τ₂ + 1 : ℕ) : ℂ) * ((Real.pi / ((τ₂ : ℝ) + 1) : ℝ) * Complex.I) =
          Real.pi * Complex.I := by
        have ht : ((τ₂ : ℝ) + 1) ≠ 0 := by positivity
        push_cast
        field_simp [ht]
      rw [hexp, Complex.exp_pi_mul_I]
    have hfac : lam + ((n : ℂ) - 1) * ((δ / 2 : ℝ) : ℂ) * lam ^ (-(τ₂ : ℤ)) = 0 := by
      have hepsC : ((n : ℂ) - 1) * ((δ / 2 : ℝ) : ℂ) = 1 := by
        have h : ((n : ℝ) - 1) * (δ / 2) = 1 := by
          have := heps; rw [eps2_def] at this; linarith
        calc ((n : ℂ) - 1) * ((δ / 2 : ℝ) : ℂ)
            = ((((n : ℝ) - 1) * (δ / 2) : ℝ) : ℂ) := by push_cast; ring
          _ = ((1 : ℝ) : ℂ) := congrArg _ h
          _ = 1 := Complex.ofReal_one
      rw [hepsC, one_mul]
      have hmul : lam ^ (τ₂ : ℤ) ≠ 0 := zpow_ne_zero _ hlam_ne
      apply (mul_eq_zero_iff_right hmul).mp
      calc (lam + lam ^ (-(τ₂ : ℤ))) * lam ^ (τ₂ : ℤ)
          = lam * lam ^ (τ₂ : ℤ) + (lam ^ (-(τ₂ : ℤ)) * lam ^ (τ₂ : ℤ)) := by ring
        _ = lam ^ (τ₂ + 1) + 1 := by
            rw [← zpow_add₀ hlam_ne, neg_add_cancel, zpow_zero, zpow_natCast, pow_succ']
        _ = 0 := by rw [hlam_pow]; ring
    have hmem :
        lam ∈ spectrum ℂ
          ((Matrix.delayCompanionMatrix
            (cournotE0Matrices n a₀ a₁ b δ α τ₀ τ₁ τ₂)).map Complex.ofRealHom) := by
      rw [Matrix.mem_spectrum_delayCompanionMatrix_iff_of_ne_zero _ hlam_ne,
        zTransformPencil_E0_det hn hb hδ0.le τ₀ τ₁ τ₂, hfac, mul_zero]
    exact hno lam hmem hlam_norm
  · intro hne lam hmem hnorm
    have hlam_ne : lam ≠ 0 := fun h0 ↦ by simp [h0] at hnorm
    rw [Matrix.mem_spectrum_delayCompanionMatrix_iff_of_ne_zero _ hlam_ne,
      zTransformPencil_E0_det hn hb hδ0.le τ₀ τ₁ τ₂] at hmem
    have hfac1 : (-1 : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hfac2 : (lam - ((δ / 2 : ℝ) : ℂ) * lam ^ (-(τ₂ : ℤ))) ^ (n - 1) ≠ 0 := by
      refine pow_ne_zero _ fun h0 ↦ ?_
      have heq := congrArg norm (sub_eq_zero.mp h0)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_zpow, hnorm,
        one_zpow, mul_one] at heq
      linarith
    have hfac3 : lam - (boundaryUnstableEig n a₀ a₁ δ α : ℂ) ≠ 0 := by
      intro h0
      have heq := congrArg norm (sub_eq_zero.mp h0)
      have hgt := one_lt_boundaryUnstableEig hn hδ0.le hα hA1
      rw [Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hgt.le)] at heq
      linarith
    have hprod_ne :
        (-1 : ℂ) ^ (n + 1) * (lam - ((δ / 2 : ℝ) : ℂ) * lam ^ (-(τ₂ : ℤ))) ^ (n - 1) *
          (lam - (boundaryUnstableEig n a₀ a₁ δ α : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hfac1 hfac2) hfac3
    have hfac4 : lam + ((n : ℂ) - 1) * ((δ / 2 : ℝ) : ℂ) * lam ^ (-(τ₂ : ℤ)) = 0 :=
      (mul_eq_zero.mp hmem).resolve_left hprod_ne
    have heps2C : ((n : ℂ) - 1) * ((δ / 2 : ℝ) : ℂ) = ((eps2 n δ : ℝ) : ℂ) := by
      rw [eps2_def]; push_cast; ring
    rw [heps2C] at hfac4
    have heq := congrArg norm (add_eq_zero_iff_eq_neg.mp hfac4)
    rw [norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (eps2_nonneg hn hδ0.le), norm_zpow, hnorm, one_zpow, mul_one] at heq
    exact hne heq.symm

/-- **Theorem 1 (Nonlinear Lyapunov instability of `E₀`)**: under `1 ≤ n`, `0 < b`, `0 ≤ δ`,
`0 < α`, and `(A.1)`, the boundary equilibrium `E0State` is neither Lyapunov stable nor locally
asymptotically stable under `cournotMap`. -/
theorem not_isDiscreteLyapunovStable_cournotMap_E0State {n : ℕ} (hn : 1 ≤ n) {a₀ a₁ b δ α : ℝ}
    (hb : 0 < b) (hδ0 : 0 ≤ δ) (hα : 0 < α) (hA1 : CondA1 n a₀ a₁ δ) (τ₀ τ₁ τ₂ : ℕ) :
    ¬ IsDiscreteLyapunovStable (cournotMap n a₀ a₁ b δ α τ₀ τ₁ τ₂)
        (E0State n a₁ b δ τ₀ τ₁ τ₂) := by
  let f := cournotMap n a₀ a₁ b δ α τ₀ τ₁ τ₂
  let xstar := E0State n a₁ b δ τ₀ τ₁ τ₂
  let u : ℝ := boundaryUnstableEig n a₀ a₁ δ α
  have hu : 1 < u := one_lt_boundaryUnstableEig hn hδ0 hα hA1
  let θ : ℝ := (1 + u) / 2
  have hθ_gt : 1 < θ := by dsimp [θ]; linarith
  have hθ_lt : θ < u := by dsimp [θ]; linarith
  let g : (Fin (maxDelay τ₀ τ₁ τ₂ + 1) × Fin (n + 1) → ℝ) → ℝ :=
    fun x ↦ 1 + α * (a₀ - b * x (0, 0) - b * δ * ∑ i : Fin n, x (delayIdx₁ τ₀ τ₁ τ₂, i.succ))
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hg_xstar : g xstar = u := by
    have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hden : 2 + ((n : ℝ) - 1) * δ ≠ 0 := by
      have : 0 ≤ ((n : ℝ) - 1) * δ := mul_nonneg (sub_nonneg.mpr hn') hδ0
      linarith
    dsimp [g, xstar, u]
    simp only [E0State_def, constDelayState_apply, E0Vec_def, symmVec_zero, symmVec_succ,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      qPrivBoundary_def, boundaryUnstableEig_def]
    field_simp [hb.ne', hden]
    ring
  have hnhds : g ⁻¹' Set.Ioi θ ∈ 𝓝 xstar :=
    hg_cont.continuousAt.preimage_mem_nhds (hg_xstar ▸ Ioi_mem_nhds hθ_lt)
  obtain ⟨ε₀, hε₀_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  intro hstab
  obtain ⟨η, hη_pos, hη⟩ := (isDiscreteLyapunovStable_iff_norm.mp hstab) ε₀ hε₀_pos
  let c : ℝ := min η ε₀ / 2
  have hc_pos : 0 < c := div_pos (lt_min hη_pos hε₀_pos) zero_lt_two
  let x₀ : Fin (maxDelay τ₀ τ₁ τ₂ + 1) × Fin (n + 1) → ℝ := Function.update xstar (0, 0) c
  have hx0_norm : ‖x₀ - xstar‖ < η := by
    have hle : ‖x₀ - xstar‖ ≤ c := by
      refine (pi_norm_le_iff_of_nonneg hc_pos.le).mpr fun p ↦ ?_
      by_cases hp : p = (0, 0)
      · subst hp
        have hx00 : xstar (0, 0) = 0 := by simp [xstar, E0State_def, E0Vec_def]
        simp [x₀, hx00, Real.norm_of_nonneg hc_pos.le]
      · simp [x₀, hp, hc_pos.le]
    have hc_lt : c < η := by dsimp [c]; linarith [min_le_left η ε₀]
    exact hle.trans_lt hc_lt
  have horbit_ball : ∀ t : ℕ, ‖f^[t] x₀ - xstar‖ < ε₀ := fun t ↦ hη x₀ hx0_norm t
  have hstep_mul : ∀ x, f x (0, 0) = x (0, 0) * g x := fun x ↦ by
    dsimp [f, g]
    rw [cournotMap_def, delayStateStep_zero, cournotDelayStep_zero, delayWindow_apply]
    have hsum : (∑ i : Fin n, delayWindow x (delayIdx₁ τ₀ τ₁ τ₂) i.succ) =
        ∑ i : Fin n, x (delayIdx₁ τ₀ τ₁ τ₂, i.succ) := rfl
    rw [hsum]
    ring
  have hgrow : ∀ t : ℕ, θ ^ t * c ≤ (f^[t] x₀) (0, 0) := by
    intro t
    induction t with
    | zero => simp [x₀]
    | succ t ih =>
      have hdist : dist (f^[t] x₀) xstar < ε₀ := by
        rw [dist_eq_norm]; exact horbit_ball t
      have hg_gt : θ < g (f^[t] x₀) := hball hdist
      have hx_nn : 0 ≤ (f^[t] x₀) (0, 0) :=
        (mul_nonneg (pow_nonneg (zero_le_one.trans hθ_gt.le) t) hc_pos.le).trans ih
      rw [Function.iterate_succ_apply', hstep_mul]
      calc θ ^ (t + 1) * c = (θ ^ t * c) * θ := by ring
        _ ≤ (f^[t] x₀) (0, 0) * θ := mul_le_mul_of_nonneg_right ih (zero_le_one.trans hθ_gt.le)
        _ ≤ (f^[t] x₀) (0, 0) * g (f^[t] x₀) := mul_le_mul_of_nonneg_left hg_gt.le hx_nn
  obtain ⟨T, hT⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt hθ_gt).eventually_gt_atTop (ε₀ / c)).exists
  have hgt_ε : ε₀ < (f^[T] x₀) (0, 0) := ((div_lt_iff₀ hc_pos).mp hT).trans_le (hgrow T)
  have hx00 : xstar (0, 0) = 0 := by simp [xstar, E0State_def, E0Vec_def]
  have hcoord_le : (f^[T] x₀) (0, 0) ≤ ‖f^[T] x₀ - xstar‖ := by
    have hnorm := norm_le_pi_norm (f^[T] x₀ - xstar) (0, 0)
    rw [Pi.sub_apply, hx00, sub_zero, Real.norm_eq_abs] at hnorm
    exact (le_abs_self _).trans hnorm
  linarith [horbit_ball T]

end BoundaryEquilibrium

/-! ### 2. Positive equilibrium `E_+`: Theorems 2, 3, 4, and the `ε₂ + ε₀ ≤ 1` criterion -/

section PositiveEquilibrium

private lemma isDiscreteLocallyAsymptoticallyStable_EPlus_of_no_ge_one {n : ℕ} (hn : 1 ≤ n)
    {a₀ a₁ b δ α : ℝ} (hb : 0 < b) (hδ0 : 0 < δ) (hδ1 : δ < 1) (τ₀ τ₁ τ₂ : ℕ)
    (hno : ∀ lam : ℂ, 1 ≤ ‖lam‖ →
      reducedCharVal (eps0 n δ) (eps1 n a₀ a₁ δ α) (eps2 n δ) τ₀ τ₁ τ₂ lam ≠ 0) :
    IsDiscreteLocallyAsymptoticallyStable (cournotMap n a₀ a₁ b δ α τ₀ τ₁ τ₂)
      (EPlusState n a₀ a₁ b δ τ₀ τ₁ τ₂) := by
  have hfix : cournotDelayStep n a₀ a₁ b δ α τ₀ τ₁ τ₂ (fun _ ↦ EPlusVec n a₀ a₁ b δ) =
      EPlusVec n a₀ a₁ b δ :=
    delayStateStep_constDelayState_iff.mp (isFixedPt_cournotMap_EPlusState hn hb hδ0 hδ1 τ₀ τ₁ τ₂)
  have hL := hasFDerivAt_cournotDelayStep n a₀ a₁ b δ α
    (q0Star n a₀ a₁ b δ) (q1Star n a₀ a₁ b δ) τ₀ τ₁ τ₂
  have hschur :
      (Matrix.delayCompanionMatrix (cournotEPlusMatrices n a₀ a₁ b δ α τ₀ τ₁ τ₂)).IsSchurStable :=
    (isSchurStable_cournotEPlus_iff hn hb hδ0 hδ1 α τ₀ τ₁ τ₂).mpr hno
  have hz := (Matrix.isSchurStable_delayCompanionMatrix_iff _).mp hschur
  rw [cournotMap_def, EPlusState_def]
  exact Dynamics.isDiscreteLocallyAsymptoticallyStable_delayStateStep_of_zTransform
    hfix hL (cournotLinearMap_eq_sum_mulVec _ _ _ _ _ _ _ _ _ _) hz

/-- **Theorem 2 (Spectral Schur-Cohn equivalence at `E_+` without delays)**: under `1 ≤ n`,
`0 < b`, `0 < δ < 1`, `0 < α`, and `(A.1)`, the delay-free companion linearization at `E_+` is
Schur stable if and only if `(eps0, eps1, eps2)` lies in `DelayFreeDomain`. -/
theorem thm_stab_no_delays_spectral_iff {n : ℕ} (hn : 1 ≤ n) {a₀ a₁ b δ α : ℝ}
    (hb : 0 < b) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hα : 0 < α) (hA1 : CondA1 n a₀ a₁ δ) :
    (Matrix.delayCompanionMatrix (cournotEPlusMatrices n a₀ a₁ b δ α 0 0 0)).IsSchurStable ↔
      DelayFreeDomain (eps0 n δ) (eps1 n a₀ a₁ δ α) (eps2 n δ) := by
  rw [isSchurStable_cournotEPlus_iff hn hb hδ0 hδ1 α 0 0 0]
  exact reducedCharVal_zero_no_ge_one_iff_delayFree
    (eps0_pos hn hδ0)
    (eps1_add_one_pos hn hδ0 hδ1 hα (condA1_iff.mp hA1))
    (eps2_nonneg hn hδ0.le)
    (eps0_lt_one_add_eps2 hn hδ0 hδ1)

/-- **Theorem 2 (Sufficiency in the delay-free state space)**: when `τ₀ = τ₁ = τ₂ = 0`, under
`1 ≤ n`, `0 < b`, `0 < δ < 1`, `0 < α`, `(A.1)`, `(A.2)`, and `DelayFreeDomain`, the positive
equilibrium `EPlusState` is locally asymptotically stable under `cournotMap`. -/
theorem thm_stab_no_delays_if {n : ℕ} (hn : 1 ≤ n) {a₀ a₁ b δ α : ℝ}
    (hb : 0 < b) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hα : 0 < α)
    (hA1 : CondA1 n a₀ a₁ δ) (_hA2 : CondA2 a₀ a₁ δ)
    (hdom : DelayFreeDomain (eps0 n δ) (eps1 n a₀ a₁ δ α) (eps2 n δ)) :
    IsDiscreteLocallyAsymptoticallyStable (cournotMap n a₀ a₁ b δ α 0 0 0)
      (EPlusState n a₀ a₁ b δ 0 0 0) :=
  isDiscreteLocallyAsymptoticallyStable_EPlus_of_no_ge_one hn hb hδ0 hδ1 0 0 0
    ((reducedCharVal_zero_no_ge_one_iff_delayFree (eps0_pos hn hδ0)
      (eps1_add_one_pos hn hδ0 hδ1 hα (condA1_iff.mp hA1))
      (eps2_nonneg hn hδ0.le) (eps0_lt_one_add_eps2 hn hδ0 hδ1)).mpr hdom)

/-- **Theorem 2 (Delay-free `(n + 1)`-dimensional map form)**: topological conjugacy along
`delayZeroEquiv` transports `thm_stab_no_delays_if` directly to `EPlusVec` on `Fin (n + 1) → ℝ`.
-/
theorem thm_stab_no_delays_delayZero_if {n : ℕ} (hn : 1 ≤ n) {a₀ a₁ b δ α : ℝ}
    (hb : 0 < b) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hα : 0 < α)
    (hA1 : CondA1 n a₀ a₁ δ) (hA2 : CondA2 a₀ a₁ δ)
    (hdom : DelayFreeDomain (eps0 n δ) (eps1 n a₀ a₁ δ α) (eps2 n δ)) :
    IsDiscreteLocallyAsymptoticallyStable
      (fun q : Fin (n + 1) → ℝ ↦ cournotDelayStep n a₀ a₁ b δ α 0 0 0 (fun _ ↦ q))
      (EPlusVec n a₀ a₁ b δ) := by
  have h : IsDiscreteLocallyAsymptoticallyStable
      (delayStateStep (cournotDelayStep n a₀ a₁ b δ α 0 0 0))
      (constDelayState 0 (EPlusVec n a₀ a₁ b δ)) :=
    thm_stab_no_delays_if hn hb hδ0 hδ1 hα hA1 hA2 hdom
  exact Dynamics.isDiscreteLocallyAsymptoticallyStable_delayZero_iff.mp h

/-- **Theorem 3 (Stability for `τ₂ = 0` and arbitrary `τ₀, τ₁`)**: if `(A.1)`, `(A.2)`, and
`DelayFreeDomain` hold, then `EPlusState` is locally asymptotically stable under `cournotMap` for
every pair of delays `(τ₀, τ₁) : ℕ × ℕ`. -/
theorem thm_stab_delays_tau2_zero {n : ℕ} (hn : 1 ≤ n) {a₀ a₁ b δ α : ℝ}
    (hb : 0 < b) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hα : 0 < α)
    (hA1 : CondA1 n a₀ a₁ δ) (_hA2 : CondA2 a₀ a₁ δ)
    (hdom : DelayFreeDomain (eps0 n δ) (eps1 n a₀ a₁ δ α) (eps2 n δ)) (τ₀ τ₁ : ℕ) :
    IsDiscreteLocallyAsymptoticallyStable (cournotMap n a₀ a₁ b δ α τ₀ τ₁ 0)
      (EPlusState n a₀ a₁ b δ τ₀ τ₁ 0) :=
  isDiscreteLocallyAsymptoticallyStable_EPlus_of_no_ge_one hn hb hδ0 hδ1 τ₀ τ₁ 0
    fun _ hlam ↦ reducedCharVal_tau2_zero_ne_zero (eps0_pos hn hδ0)
      (eps1_add_one_pos hn hδ0 hδ1 hα (condA1_iff.mp hA1))
      (eps2_nonneg hn hδ0.le) (eps0_lt_one_add_eps2 hn hδ0 hδ1) hdom τ₀ τ₁ hlam

/-- Trajectory convergence corollary of Theorem 3 (`τ₂ = 0`): every `cournotOrbit` starting
sufficiently close to `EPlusState` converges to `EPlusVec`. -/
theorem tendsto_cournotOrbit_EPlusVec_tau2_zero {n : ℕ} (hn : 1 ≤ n) {a₀ a₁ b δ α : ℝ}
    (hb : 0 < b) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hα : 0 < α)
    (hA1 : CondA1 n a₀ a₁ δ) (hA2 : CondA2 a₀ a₁ δ)
    (hdom : DelayFreeDomain (eps0 n δ) (eps1 n a₀ a₁ δ α) (eps2 n δ)) (τ₀ τ₁ : ℕ) :
    ∃ r > 0, ∀ x₀ : Fin (maxDelay τ₀ τ₁ 0 + 1) × Fin (n + 1) → ℝ,
      ‖x₀ - EPlusState n a₀ a₁ b δ τ₀ τ₁ 0‖ < r →
        Tendsto (fun t : ℕ ↦ cournotOrbit n a₀ a₁ b δ α τ₀ τ₁ 0 x₀ t)
          atTop (𝓝 (EPlusVec n a₀ a₁ b δ)) := by
  have hlas := thm_stab_delays_tau2_zero hn hb hδ0 hδ1 hα hA1 hA2 hdom τ₀ τ₁
  rw [cournotMap_def, EPlusState_def] at hlas
  simpa only [cournotOrbit_def, EPlusState_def] using
    Dynamics.tendsto_delayHistoryOrbit_of_isDiscreteLocallyAsymptoticallyStable hlas

/-- **Theorem 4 (Stability when `τ₀ + τ₁ = τ₂`)**: if `(A.1)`, `(A.2)`, `DelayFreeDomain`, and
`τ₀ + τ₁ = τ₂` hold, then `EPlusState` is locally asymptotically stable under `cournotMap`. -/
theorem thm_stab_equal_delays {n : ℕ} (hn : 1 ≤ n) {a₀ a₁ b δ α : ℝ}
    (hb : 0 < b) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hα : 0 < α)
    (hA1 : CondA1 n a₀ a₁ δ) (_hA2 : CondA2 a₀ a₁ δ)
    (hdom : DelayFreeDomain (eps0 n δ) (eps1 n a₀ a₁ δ α) (eps2 n δ))
    {τ₀ τ₁ τ₂ : ℕ} (htau : τ₀ + τ₁ = τ₂) :
    IsDiscreteLocallyAsymptoticallyStable (cournotMap n a₀ a₁ b δ α τ₀ τ₁ τ₂)
      (EPlusState n a₀ a₁ b δ τ₀ τ₁ τ₂) :=
  isDiscreteLocallyAsymptoticallyStable_EPlus_of_no_ge_one hn hb hδ0 hδ1 τ₀ τ₁ τ₂
    fun _ hlam ↦ reducedCharVal_equal_delays_ne_zero (eps0_pos hn hδ0)
      (eps1_add_one_pos hn hδ0 hδ1 hα (condA1_iff.mp hA1))
      (eps2_nonneg hn hδ0.le) (eps0_lt_one_add_eps2 hn hδ0 hδ1) hdom htau hlam

/-- Trajectory convergence corollary of Theorem 4 (`τ₀ + τ₁ = τ₂`): every `cournotOrbit` starting
sufficiently close to `EPlusState` converges to `EPlusVec`. -/
theorem tendsto_cournotOrbit_EPlusVec_equal_delays {n : ℕ} (hn : 1 ≤ n) {a₀ a₁ b δ α : ℝ}
    (hb : 0 < b) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hα : 0 < α)
    (hA1 : CondA1 n a₀ a₁ δ) (hA2 : CondA2 a₀ a₁ δ)
    (hdom : DelayFreeDomain (eps0 n δ) (eps1 n a₀ a₁ δ α) (eps2 n δ))
    {τ₀ τ₁ τ₂ : ℕ} (htau : τ₀ + τ₁ = τ₂) :
    ∃ r > 0, ∀ x₀ : Fin (maxDelay τ₀ τ₁ τ₂ + 1) × Fin (n + 1) → ℝ,
      ‖x₀ - EPlusState n a₀ a₁ b δ τ₀ τ₁ τ₂‖ < r →
        Tendsto (fun t : ℕ ↦ cournotOrbit n a₀ a₁ b δ α τ₀ τ₁ τ₂ x₀ t)
          atTop (𝓝 (EPlusVec n a₀ a₁ b δ)) := by
  have hlas := thm_stab_equal_delays hn hb hδ0 hδ1 hα hA1 hA2 hdom htau
  rw [cournotMap_def, EPlusState_def] at hlas
  simpa only [cournotOrbit_def, EPlusState_def] using
    Dynamics.tendsto_delayHistoryOrbit_of_isDiscreteLocallyAsymptoticallyStable hlas

/-- **All-delay unconditional stability under `ε₂ + ε₀ ≤ 1`**: whenever `eps2 n δ + eps0 n δ ≤ 1`
together with `(A.1)` and `DelayFreeDomain`, `EPlusState` is locally asymptotically stable under
`cournotMap` for **arbitrary** delays `(τ₀, τ₁, τ₂)`. -/
theorem isDiscreteLocallyAsymptoticallyStable_EPlus_of_add_le_one {n : ℕ} (hn : 1 ≤ n)
    {a₀ a₁ b δ α : ℝ} (hb : 0 < b) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hα : 0 < α)
    (hA1 : CondA1 n a₀ a₁ δ) (hadd : eps2 n δ + eps0 n δ ≤ 1)
    (hdom : DelayFreeDomain (eps0 n δ) (eps1 n a₀ a₁ δ α) (eps2 n δ)) (τ₀ τ₁ τ₂ : ℕ) :
    IsDiscreteLocallyAsymptoticallyStable (cournotMap n a₀ a₁ b δ α τ₀ τ₁ τ₂)
      (EPlusState n a₀ a₁ b δ τ₀ τ₁ τ₂) :=
  isDiscreteLocallyAsymptoticallyStable_EPlus_of_no_ge_one hn hb hδ0 hδ1 τ₀ τ₁ τ₂
    fun _ hlam ↦ reducedCharVal_ne_zero_of_add_le_one (eps0_pos hn hδ0)
      (eps1_add_one_pos hn hδ0 hδ1 hα (condA1_iff.mp hA1))
      (eps2_nonneg hn hδ0.le) (eps0_lt_one_add_eps2 hn hδ0 hδ1) hadd hdom τ₀ τ₁ τ₂ hlam

end PositiveEquilibrium

/-! ### 3. Private-only model (`\eqref{system.without.public.firm}`) and zero-public orbits -/

section PrivateOnlyStability

private lemma sum_ite_ne_one {n : ℕ} (j : Fin n) :
    (∑ i : Fin n, if i = j then (0 : ℝ) else 1) = (n : ℝ) - 1 := by
  have hsplit : ∀ i : Fin n, (if i = j then (0 : ℝ) else 1) = 1 - if i = j then (1 : ℝ) else 0 :=
    fun i ↦ by split_ifs <;> ring
  simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma privateMap_eqState_fixed {n : ℕ} (hn : 1 ≤ n) {a₁ b δ : ℝ}
    (hb : 0 < b) (hδ0 : 0 ≤ δ) (τ₂ : ℕ) :
    privateMap n a₁ b δ τ₂ (privateEqState n a₁ b δ τ₂) = privateEqState n a₁ b δ τ₂ := by
  have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hden : 2 + ((n : ℝ) - 1) * δ ≠ 0 := by
    have : 0 ≤ ((n : ℝ) - 1) * δ := mul_nonneg (sub_nonneg.mpr hn') hδ0
    linarith
  rw [privateMap_def, privateEqState_def, delayStateStep_constDelayState_iff]
  ext j
  simp only [privateDelayStep_apply, privateEqVec_apply]
  have hsum :
      (∑ i : Fin n, if i = j then (0 : ℝ) else qPrivBoundary n a₁ b δ) =
        ((n : ℝ) - 1) * qPrivBoundary n a₁ b δ := by
    have hmul : ∀ i : Fin n,
        (if i = j then (0 : ℝ) else qPrivBoundary n a₁ b δ) =
          (if i = j then (0 : ℝ) else 1) * qPrivBoundary n a₁ b δ :=
      fun i ↦ by split_ifs <;> ring
    simp_rw [hmul, ← Finset.sum_mul, sum_ite_ne_one j]
  rw [hsum, qPrivBoundary_def]
  field_simp [hb.ne', hden]
  ring

private lemma privateMap_sub_zero {n : ℕ} (hn : 1 ≤ n) {a₁ b δ : ℝ}
    (hb : 0 < b) (hδ0 : 0 ≤ δ) (τ₂ : ℕ) (x : Fin (τ₂ + 1) × Fin n → ℝ) (j : Fin n) :
    (privateMap n a₁ b δ τ₂ x - privateEqState n a₁ b δ τ₂) (0, j) =
      -(δ / 2) * ∑ i : Fin n,
        if i = j then 0 else (x - privateEqState n a₁ b δ τ₂) (⟨τ₂, Nat.lt_succ_self τ₂⟩, i) := by
  have hfix := congr_fun (privateMap_eqState_fixed (a₁ := a₁) hn hb hδ0 τ₂) (0, j)
  rw [Pi.sub_apply, ← hfix, privateMap_def, delayStateStep_zero, delayStateStep_zero]
  simp only [privateDelayStep_apply, delayWindow_apply, Pi.sub_apply]
  have hsplit :
      (∑ i : Fin n, if i = j then (0 : ℝ) else x (⟨τ₂, Nat.lt_succ_self τ₂⟩, i) -
          privateEqState n a₁ b δ τ₂ (⟨τ₂, Nat.lt_succ_self τ₂⟩, i)) =
        (∑ i : Fin n, if i = j then 0 else x (⟨τ₂, Nat.lt_succ_self τ₂⟩, i)) -
          ∑ i : Fin n, if i = j then 0 else
            privateEqState n a₁ b δ τ₂ (⟨τ₂, Nat.lt_succ_self τ₂⟩, i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  rw [hsplit]
  ring

private lemma privateMap_sub_succ {n : ℕ} {a₁ b δ : ℝ} {τ₂ : ℕ}
    (x : Fin (τ₂ + 1) × Fin n → ℝ) (r : Fin τ₂) (j : Fin n) :
    (privateMap n a₁ b δ τ₂ x - privateEqState n a₁ b δ τ₂) (r.succ, j) =
      (x - privateEqState n a₁ b δ τ₂) (r.castSucc, j) := by
  simp [privateMap_def, privateEqState_def]

private lemma privateMap_step_zero_norm_le {n : ℕ} (hn : 1 ≤ n) {a₁ b δ : ℝ}
    (hb : 0 < b) (hδ0 : 0 ≤ δ) (τ₂ : ℕ) (x : Fin (τ₂ + 1) × Fin n → ℝ) {B : ℝ}
    (hx : ‖x - privateEqState n a₁ b δ τ₂‖ ≤ B) (j : Fin n) :
    |(privateMap n a₁ b δ τ₂ x - privateEqState n a₁ b δ τ₂) (0, j)| ≤ eps2 n δ * B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans hx
  rw [privateMap_sub_zero hn hb hδ0 τ₂ x j, abs_mul, abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ δ / 2)]
  have hsum :
      |∑ i : Fin n, if i = j then (0 : ℝ) else
          (x - privateEqState n a₁ b δ τ₂) (⟨τ₂, Nat.lt_succ_self τ₂⟩, i)| ≤
        ((n : ℝ) - 1) * B := by
    calc |∑ i : Fin n, if i = j then (0 : ℝ) else
            (x - privateEqState n a₁ b δ τ₂) (⟨τ₂, Nat.lt_succ_self τ₂⟩, i)|
        ≤ ∑ i : Fin n, |if i = j then (0 : ℝ) else
            (x - privateEqState n a₁ b δ τ₂) (⟨τ₂, Nat.lt_succ_self τ₂⟩, i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, (if i = j then (0 : ℝ) else B) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          split_ifs
          · simp
          · have hpi := norm_le_pi_norm (x - privateEqState n a₁ b δ τ₂)
              (⟨τ₂, Nat.lt_succ_self τ₂⟩, i)
            rw [Real.norm_eq_abs] at hpi
            exact hpi.trans hx
      _ = ((n : ℝ) - 1) * B := by
          have hmul : ∀ i : Fin n,
              (if i = j then (0 : ℝ) else B) = (if i = j then (0 : ℝ) else 1) * B :=
            fun i ↦ by split_ifs <;> ring
          simp_rw [hmul, ← Finset.sum_mul, sum_ite_ne_one j]
  calc (δ / 2) * |∑ i : Fin n, if i = j then (0 : ℝ) else
          (x - privateEqState n a₁ b δ τ₂) (⟨τ₂, Nat.lt_succ_self τ₂⟩, i)|
      ≤ (δ / 2) * (((n : ℝ) - 1) * B) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = eps2 n δ * B := by rw [eps2_def]; ring

private lemma privateMap_iterate_norm_le {n : ℕ} (hn : 1 ≤ n) {a₁ b δ : ℝ}
    (hb : 0 < b) (hδ0 : 0 ≤ δ) (he2 : eps2 n δ ≤ 1) (τ₂ : ℕ)
    (x : Fin (τ₂ + 1) × Fin n → ℝ) (t : ℕ) :
    ‖(privateMap n a₁ b δ τ₂)^[t] x - privateEqState n a₁ b δ τ₂‖ ≤
      ‖x - privateEqState n a₁ b δ τ₂‖ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun ⟨k, j⟩ ↦ ?_
    cases k using Fin.cases with
    | zero =>
      rw [Real.norm_eq_abs]
      calc |((privateMap n a₁ b δ τ₂) ((privateMap n a₁ b δ τ₂)^[t] x) -
              privateEqState n a₁ b δ τ₂) (0, j)|
          ≤ eps2 n δ * ‖x - privateEqState n a₁ b δ τ₂‖ :=
            privateMap_step_zero_norm_le hn hb hδ0 τ₂ _ ih j
        _ ≤ 1 * ‖x - privateEqState n a₁ b δ τ₂‖ :=
            mul_le_mul_of_nonneg_right he2 (norm_nonneg _)
        _ = ‖x - privateEqState n a₁ b δ τ₂‖ := one_mul _
    | succ r =>
      rw [Real.norm_eq_abs, privateMap_sub_succ]
      have hpi := norm_le_pi_norm ((privateMap n a₁ b δ τ₂)^[t] x - privateEqState n a₁ b δ τ₂)
        (r.castSucc, j)
      rw [Real.norm_eq_abs] at hpi
      exact hpi.trans ih

private lemma privateMap_iterate_shift_lag {n : ℕ} {a₁ b δ : ℝ} {τ₂ : ℕ}
    (x : Fin (τ₂ + 1) × Fin n → ℝ) (k : ℕ) (hk : k ≤ τ₂) (t : ℕ) (ht : k ≤ t) (j : Fin n) :
    ((privateMap n a₁ b δ τ₂)^[t] x - privateEqState n a₁ b δ τ₂)
        (⟨k, Nat.lt_succ_of_le hk⟩, j) =
      ((privateMap n a₁ b δ τ₂)^[t - k] x - privateEqState n a₁ b δ τ₂) (0, j) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ τ₂ := Nat.le_of_succ_le hk
    have hlt : k < τ₂ := Nat.lt_of_succ_le hk
    have htm1 : t = (t - 1) + 1 := by omega
    let kf : Fin τ₂ := ⟨k, hlt⟩
    have hsucc : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (τ₂ + 1)) = kf.succ := rfl
    have hcast : kf.castSucc = (⟨k, Nat.lt_succ_of_le hk'⟩ : Fin (τ₂ + 1)) := rfl
    conv_lhs => rw [htm1, Function.iterate_succ_apply']
    rw [hsucc, privateMap_sub_succ, hcast, ih hk' (t - 1) (by omega),
      show t - 1 - k = t - (k + 1) by omega]

private lemma privateMap_iterate_block_contraction {n : ℕ} (hn : 1 ≤ n) {a₁ b δ : ℝ}
    (hb : 0 < b) (hδ0 : 0 ≤ δ) (he2 : eps2 n δ ≤ 1) (τ₂ : ℕ)
    (x : Fin (τ₂ + 1) × Fin n → ℝ) (m : ℕ) :
    ∀ s ≥ m * (τ₂ + 1),
      ‖(privateMap n a₁ b δ τ₂)^[s] x - privateEqState n a₁ b δ τ₂‖ ≤
        (eps2 n δ) ^ m * ‖x - privateEqState n a₁ b δ τ₂‖ := by
  induction m with
  | zero =>
    intro s _
    simpa using privateMap_iterate_norm_le hn hb hδ0 he2 τ₂ x s
  | succ m ih =>
    intro s hs
    have hs' : m * (τ₂ + 1) + (τ₂ + 1) ≤ s := by simpa [Nat.succ_mul] using hs
    have hm1 : m * (τ₂ + 1) ≤ s - (τ₂ + 1) := by omega
    have hs_eq : s = (s - (τ₂ + 1)) + (τ₂ + 1) := by omega
    have he2_nn : 0 ≤ eps2 n δ := eps2_nonneg hn hδ0
    have hbound : 0 ≤ (eps2 n δ) ^ (m + 1) * ‖x - privateEqState n a₁ b δ τ₂‖ :=
      mul_nonneg (pow_nonneg he2_nn _) (norm_nonneg _)
    refine (pi_norm_le_iff_of_nonneg hbound).mpr fun ⟨k, j⟩ ↦ ?_
    have hk : k.1 ≤ τ₂ := Nat.lt_succ_iff.mp k.2
    have hk_le_s : k.1 ≤ s := by omega
    have hshift :
        ((privateMap n a₁ b δ τ₂)^[s] x - privateEqState n a₁ b δ τ₂) (k, j) =
          ((privateMap n a₁ b δ τ₂)^[s - k.1] x - privateEqState n a₁ b δ τ₂) (0, j) := by
      simpa using privateMap_iterate_shift_lag x k.1 hk s hk_le_s j
    have hprev_eq : s - k.1 = (s - k.1 - 1) + 1 := by omega
    have hprev_ge : m * (τ₂ + 1) ≤ s - k.1 - 1 := by omega
    rw [Real.norm_eq_abs, hshift, hprev_eq, Function.iterate_succ_apply']
    calc |((privateMap n a₁ b δ τ₂) ((privateMap n a₁ b δ τ₂)^[s - k.1 - 1] x) -
            privateEqState n a₁ b δ τ₂) (0, j)|
        ≤ eps2 n δ * ((eps2 n δ) ^ m * ‖x - privateEqState n a₁ b δ τ₂‖) :=
          privateMap_step_zero_norm_le hn hb hδ0 τ₂ _ (ih _ hprev_ge) j
      _ = (eps2 n δ) ^ (m + 1) * ‖x - privateEqState n a₁ b δ τ₂‖ := by rw [pow_succ']; ring

/-- **Global asymptotic stability of the private-only model `\eqref{system.without.public.firm}`**:
whenever `1 ≤ n`, `0 < b`, `0 ≤ δ`, and `eps2 n δ < 1`, the unique equilibrium `privateEqState`
is globally asymptotically stable in `Set.univ` under `privateMap`. -/
theorem isDiscreteGloballyAsymptoticallyStable_privateMap_of_eps2_lt_one {n : ℕ} (hn : 1 ≤ n)
    {a₁ b δ : ℝ} (hb : 0 < b) (hδ0 : 0 ≤ δ) (he2 : eps2 n δ < 1) (τ₂ : ℕ) :
    IsDiscreteGloballyAsymptoticallyStableIn (privateMap n a₁ b δ τ₂) Set.univ
      (privateEqState n a₁ b δ τ₂) := by
  rw [isDiscreteGloballyAsymptoticallyStableIn_iff_norm]
  refine ⟨fun ε hε ↦ ⟨ε, hε, fun x _ hx t ↦ ?_⟩, fun x _ ↦ ?_⟩
  · exact (privateMap_iterate_norm_le hn hb hδ0 he2.le τ₂ x t).trans_lt hx
  · have he2_nn : 0 ≤ eps2 n δ := eps2_nonneg hn hδ0
    have hpow : Tendsto (fun m : ℕ ↦ (eps2 n δ) ^ m * ‖x - privateEqState n a₁ b δ τ₂‖)
        atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one he2_nn he2).mul_const
        ‖x - privateEqState n a₁ b δ τ₂‖
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hpow ε hε
    refine ⟨M * (τ₂ + 1), fun t ht ↦ ?_⟩
    have hdist_M : (eps2 n δ) ^ M * ‖x - privateEqState n a₁ b δ τ₂‖ < ε := by
      have hM' := hM M le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg he2_nn M) (norm_nonneg _))]
        at hM'
    have hle := privateMap_iterate_block_contraction (a₁ := a₁) hn hb hδ0 he2.le τ₂ x M t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact hle.trans_lt hdist_M

private lemma privateMap_const_block_step {n : ℕ} (hn : 1 ≤ n) {a₁ b δ : ℝ}
    (hb : 0 < b) (hδ0 : 0 ≤ δ) (τ₂ : ℕ) (c : ℝ) :
    (privateMap n a₁ b δ τ₂)^[τ₂ + 1]
        (privateEqState n a₁ b δ τ₂ + constDelayState τ₂ (fun _ ↦ c)) =
      privateEqState n a₁ b δ τ₂ + constDelayState τ₂ (fun _ ↦ -(eps2 n δ) * c) := by
  let st : ℕ → Fin (τ₂ + 1) × Fin n → ℝ :=
    fun s p ↦ if p.1.1 < s then -(eps2 n δ) * c else c
  have hstep : ∀ s ≤ τ₂,
      privateMap n a₁ b δ τ₂ (privateEqState n a₁ b δ τ₂ + st s) =
        privateEqState n a₁ b δ τ₂ + st (s + 1) := fun s hs ↦ by
    apply eq_add_of_sub_eq'
    ext ⟨k, j⟩
    cases k using Fin.cases with
    | zero =>
      rw [privateMap_sub_zero hn hb hδ0 τ₂ (privateEqState n a₁ b δ τ₂ + st s) j]
      simp only [add_sub_cancel_left, st, Nat.not_lt.mpr hs, ↓reduceIte]
      have hsum : (∑ i : Fin n, if i = j then (0 : ℝ) else c) = ((n : ℝ) - 1) * c := by
        have hmul : ∀ i : Fin n, (if i = j then (0 : ℝ) else c) =
            (if i = j then (0 : ℝ) else 1) * c := fun i ↦ by split_ifs <;> ring
        simp_rw [hmul, ← Finset.sum_mul, sum_ite_ne_one j]
      rw [hsum, eps2_def]
      simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte]
      ring
    | succ r =>
      rw [privateMap_sub_succ]
      simp only [add_sub_cancel_left, st, Fin.val_castSucc, Fin.val_succ, Nat.add_lt_add_iff_right]
  have hind : ∀ s ≤ τ₂ + 1,
      (privateMap n a₁ b δ τ₂)^[s] (privateEqState n a₁ b δ τ₂ + st 0) =
        privateEqState n a₁ b δ τ₂ + st s := fun s hs ↦ by
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hs)]
      exact hstep s (Nat.lt_succ_iff.mp hs)
  have hst0 : st 0 = constDelayState τ₂ (fun _ ↦ c) := by
    ext ⟨k, j⟩; simp [st, constDelayState_apply]
  have hst_last : st (τ₂ + 1) = constDelayState τ₂ (fun _ ↦ -(eps2 n δ) * c) := by
    ext ⟨k, j⟩; simp [st, constDelayState_apply, k.2]
  simpa [hst0, hst_last] using hind (τ₂ + 1) le_rfl

private lemma privateMap_const_block_pow {n : ℕ} (hn : 1 ≤ n) {a₁ b δ : ℝ}
    (hb : 0 < b) (hδ0 : 0 ≤ δ) (τ₂ : ℕ) (c : ℝ) (k : ℕ) :
    (privateMap n a₁ b δ τ₂)^[k * (τ₂ + 1)]
        (privateEqState n a₁ b δ τ₂ + constDelayState τ₂ (fun _ ↦ c)) =
      privateEqState n a₁ b δ τ₂ + constDelayState τ₂ (fun _ ↦ (-(eps2 n δ)) ^ k * c) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (k + 1) * (τ₂ + 1) = τ₂ + 1 + k * (τ₂ + 1) by ring, Function.iterate_add_apply, ih,
      privateMap_const_block_step hn hb hδ0 τ₂ _]
    congr 1; ext ⟨r, j⟩; simp [constDelayState_apply, pow_succ']; ring

/-- **Complete local asymptotic stability equivalence for the private-only model
`\eqref{system.without.public.firm}`**: under `1 ≤ n`, `0 < b`, and `0 ≤ δ`, `privateEqState` is
locally asymptotically stable under `privateMap` if and only if `eps2 n δ < 1`. -/
theorem isDiscreteLocallyAsymptoticallyStable_privateMap_iff {n : ℕ} (hn : 1 ≤ n)
    {a₁ b δ : ℝ} (hb : 0 < b) (hδ0 : 0 ≤ δ) (τ₂ : ℕ) :
    IsDiscreteLocallyAsymptoticallyStable (privateMap n a₁ b δ τ₂)
        (privateEqState n a₁ b δ τ₂) ↔
      eps2 n δ < 1 := by
  refine ⟨fun hlas ↦ ?_, fun he2 ↦ ?_⟩
  · by_contra! hge
    obtain ⟨_, r, hr_pos, hr⟩ := isDiscreteLocallyAsymptoticallyStable_iff_norm.mp hlas
    let c : ℝ := r / 2
    have hc_pos : 0 < c := by positivity
    let x₀ : Fin (τ₂ + 1) × Fin n → ℝ :=
      privateEqState n a₁ b δ τ₂ + constDelayState τ₂ (fun _ ↦ c)
    have hx₀_norm : ‖x₀ - privateEqState n a₁ b δ τ₂‖ < r := by
      have hle : ‖x₀ - privateEqState n a₁ b δ τ₂‖ ≤ c := by
        refine (pi_norm_le_iff_of_nonneg hc_pos.le).mpr fun ⟨k, j⟩ ↦ ?_
        simp [x₀, constDelayState_apply, Real.norm_eq_abs, abs_of_pos hc_pos]
      have hc_lt : c < r := by dsimp [c]; linarith
      exact hle.trans_lt hc_lt
    have hlim := hr x₀ hx₀_norm
    have hmul_tendsto : Tendsto (fun k : ℕ ↦ (τ₂ + 1) * k) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦
        ⟨b, fun a ha ↦ ha.trans (Nat.le_mul_of_pos_left a (Nat.succ_pos τ₂))⟩
    have hsub := hlim.comp hmul_tendsto
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hsub (c / 2) (by positivity)
    have hK_norm := hK K le_rfl
    have hpow_ge :
        c ≤ ‖(privateMap n a₁ b δ τ₂)^[K * (τ₂ + 1)] x₀ - privateEqState n a₁ b δ τ₂‖ := by
      dsimp only [x₀]
      rw [privateMap_const_block_pow hn hb hδ0 τ₂ c K, add_sub_cancel_left]
      have hnorm : |(-(eps2 n δ)) ^ K * c| ≤
          ‖constDelayState τ₂ (fun _ : Fin n ↦ (-(eps2 n δ)) ^ K * c)‖ := by
        simpa only [Real.norm_eq_abs, constDelayState_apply] using
          norm_le_pi_norm (constDelayState τ₂ (fun _ : Fin n ↦ (-(eps2 n δ)) ^ K * c))
            (0, ⟨0, hn⟩)
      have h1 : c ≤ |(-(eps2 n δ)) ^ K * c| := by
        rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg (eps2_nonneg hn hδ0),
          abs_of_nonneg hc_pos.le]
        have hpow1 : 1 ≤ (eps2 n δ) ^ K := one_le_pow₀ hge
        nlinarith
      exact h1.trans hnorm
    have hdist_lt :
        ‖(privateMap n a₁ b δ τ₂)^[(τ₂ + 1) * K] x₀ - privateEqState n a₁ b δ τ₂‖ < c / 2 := by
      simpa [Real.dist_eq, Function.comp_def, mul_comm] using hK_norm
    rw [mul_comm] at hdist_lt
    linarith
  · exact (isDiscreteGloballyAsymptoticallyStable_privateMap_of_eps2_lt_one hn hb hδ0 he2 τ₂
      ).isDiscreteLocallyAsymptoticallyStableIn

/-- **Complete global asymptotic stability equivalence for the private-only model**:
under `1 ≤ n`, `0 < b`, and `0 ≤ δ`, `privateEqState` is globally asymptotically stable in
`Set.univ` under `privateMap` if and only if `eps2 n δ < 1`. -/
theorem isDiscreteGloballyAsymptoticallyStable_privateMap_iff {n : ℕ} (hn : 1 ≤ n)
    {a₁ b δ : ℝ} (hb : 0 < b) (hδ0 : 0 ≤ δ) (τ₂ : ℕ) :
    IsDiscreteGloballyAsymptoticallyStableIn (privateMap n a₁ b δ τ₂) Set.univ
        (privateEqState n a₁ b δ τ₂) ↔
      eps2 n δ < 1 :=
  ⟨fun hgas ↦
      (isDiscreteLocallyAsymptoticallyStable_privateMap_iff hn hb hδ0 τ₂).mp
        hgas.isDiscreteLocallyAsymptoticallyStableIn,
    fun he2 ↦ isDiscreteGloballyAsymptoticallyStable_privateMap_of_eps2_lt_one hn hb hδ0 he2 τ₂⟩

private lemma cournotMap_zero_public_invariant {n : ℕ} (a₀ a₁ b δ α : ℝ) (τ₀ τ₁ τ₂ : ℕ)
    {x : Fin (maxDelay τ₀ τ₁ τ₂ + 1) × Fin (n + 1) → ℝ} (hx : ∀ k, x (k, 0) = 0) :
    ∀ k, cournotMap n a₀ a₁ b δ α τ₀ τ₁ τ₂ x (k, 0) = 0 := fun k ↦ by
  cases k using Fin.cases with
  | zero =>
    rw [cournotMap_def, delayStateStep_zero, cournotDelayStep_zero, delayWindow_apply, hx 0]
    ring
  | succ r =>
    rw [cournotMap_def, delayStateStep_succ]
    exact hx r.castSucc

private lemma cournotMap_iterate_zero_public_invariant {n : ℕ} (a₀ a₁ b δ α : ℝ) (τ₀ τ₁ τ₂ : ℕ)
    {x₀ : Fin (maxDelay τ₀ τ₁ τ₂ + 1) × Fin (n + 1) → ℝ} (hx₀ : ∀ k, x₀ (k, 0) = 0) (t : ℕ) :
    ∀ k, ((cournotMap n a₀ a₁ b δ α τ₀ τ₁ τ₂)^[t] x₀) (k, 0) = 0 := by
  induction t with
  | zero => exact hx₀
  | succ t ih =>
    intro k
    rw [Function.iterate_succ_apply']
    exact cournotMap_zero_public_invariant a₀ a₁ b δ α τ₀ τ₁ τ₂ ih k

private lemma cournotMap_sub_E0State_succ {n : ℕ} (hn : 1 ≤ n) {a₀ a₁ b δ α : ℝ}
    (hb : 0 < b) (hδ0 : 0 ≤ δ) (τ₀ τ₁ τ₂ : ℕ)
    {x : Fin (maxDelay τ₀ τ₁ τ₂ + 1) × Fin (n + 1) → ℝ} (hx : ∀ k, x (k, 0) = 0) (j : Fin n) :
    (cournotMap n a₀ a₁ b δ α τ₀ τ₁ τ₂ x - E0State n a₁ b δ τ₀ τ₁ τ₂) (0, j.succ) =
      -(δ / 2) * ∑ i : Fin n, if i = j then 0 else
        (x - E0State n a₁ b δ τ₀ τ₁ τ₂) (delayIdx₂ τ₀ τ₁ τ₂, i.succ) := by
  have hfix := congr_fun
    (isFixedPt_cournotMap_E0State (a₀ := a₀) (a₁ := a₁) (α := α) hn hb hδ0 τ₀ τ₁ τ₂) (0, j.succ)
  rw [Pi.sub_apply, ← hfix, cournotMap_def, delayStateStep_zero, delayStateStep_zero]
  simp only [cournotDelayStep_succ, delayWindow_apply, hx (delayIdx₀ τ₀ τ₁ τ₂), mul_zero, sub_zero,
    E0State_def, constDelayState_apply, E0Vec_def, symmVec_zero, symmVec_succ, Pi.sub_apply]
  have hsplit :
      (∑ i : Fin n, if i = j then (0 : ℝ) else
          x (delayIdx₂ τ₀ τ₁ τ₂, i.succ) - qPrivBoundary n a₁ b δ) =
        (∑ i : Fin n, if i = j then 0 else x (delayIdx₂ τ₀ τ₁ τ₂, i.succ)) -
          ∑ i : Fin n, if i = j then 0 else qPrivBoundary n a₁ b δ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  rw [hsplit]
  ring

private lemma cournotMap_E0_norm_le {n : ℕ} (hn : 1 ≤ n) {a₀ a₁ b δ α : ℝ}
    (hb : 0 < b) (hδ0 : 0 ≤ δ) (he2 : eps2 n δ ≤ 1) (τ₀ τ₁ τ₂ : ℕ)
    {x₀ : Fin (maxDelay τ₀ τ₁ τ₂ + 1) × Fin (n + 1) → ℝ} (hx₀ : ∀ k, x₀ (k, 0) = 0) (t : ℕ) :
    ‖(cournotMap n a₀ a₁ b δ α τ₀ τ₁ τ₂)^[t] x₀ - E0State n a₁ b δ τ₀ τ₁ τ₂‖ ≤
      ‖x₀ - E0State n a₁ b δ τ₀ τ₁ τ₂‖ := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hzt := cournotMap_iterate_zero_public_invariant a₀ a₁ b δ α τ₀ τ₁ τ₂ hx₀ t
    rw [Function.iterate_succ_apply']
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun ⟨k, s⟩ ↦ ?_
    cases k using Fin.cases with
    | zero =>
      cases s using Fin.cases with
      | zero =>
        have hz0 := cournotMap_zero_public_invariant a₀ a₁ b δ α τ₀ τ₁ τ₂ hzt 0
        have he0 : E0State n a₁ b δ τ₀ τ₁ τ₂ (0, 0) = 0 := by simp [E0State_def, E0Vec_def]
        simp [hz0, he0]
      | succ j =>
        rw [Real.norm_eq_abs, cournotMap_sub_E0State_succ hn hb hδ0 τ₀ τ₁ τ₂ hzt j,
          abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ δ / 2)]
        have hsum :
            |∑ i : Fin n, if i = j then (0 : ℝ) else
                ((cournotMap n a₀ a₁ b δ α τ₀ τ₁ τ₂)^[t] x₀ - E0State n a₁ b δ τ₀ τ₁ τ₂)
                  (delayIdx₂ τ₀ τ₁ τ₂, i.succ)| ≤
              ((n : ℝ) - 1) * ‖x₀ - E0State n a₁ b δ τ₀ τ₁ τ₂‖ := by
          calc |∑ i : Fin n, if i = j then (0 : ℝ) else
                  ((cournotMap n a₀ a₁ b δ α τ₀ τ₁ τ₂)^[t] x₀ - E0State n a₁ b δ τ₀ τ₁ τ₂)
                    (delayIdx₂ τ₀ τ₁ τ₂, i.succ)|
              ≤ ∑ i : Fin n, |if i = j then (0 : ℝ) else
                  ((cournotMap n a₀ a₁ b δ α τ₀ τ₁ τ₂)^[t] x₀ - E0State n a₁ b δ τ₀ τ₁ τ₂)
                    (delayIdx₂ τ₀ τ₁ τ₂, i.succ)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i : Fin n, (if i = j then (0 : ℝ) else ‖x₀ - E0State n a₁ b δ τ₀ τ₁ τ₂‖) := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                split_ifs
                · simp
                · have hpi := norm_le_pi_norm
                    ((cournotMap n a₀ a₁ b δ α τ₀ τ₁ τ₂)^[t] x₀ - E0State n a₁ b δ τ₀ τ₁ τ₂)
                    (delayIdx₂ τ₀ τ₁ τ₂, i.succ)
                  rw [Real.norm_eq_abs] at hpi
                  exact hpi.trans ih
            _ = ((n : ℝ) - 1) * ‖x₀ - E0State n a₁ b δ τ₀ τ₁ τ₂‖ := by
                have hmul : ∀ i : Fin n,
                    (if i = j then (0 : ℝ) else ‖x₀ - E0State n a₁ b δ τ₀ τ₁ τ₂‖) =
                      (if i = j then (0 : ℝ) else 1) * ‖x₀ - E0State n a₁ b δ τ₀ τ₁ τ₂‖ :=
                  fun i ↦ by split_ifs <;> ring
                simp_rw [hmul, ← Finset.sum_mul, sum_ite_ne_one j]
        have hstep :
            (δ / 2) * |∑ i : Fin n, if i = j then (0 : ℝ) else
                ((cournotMap n a₀ a₁ b δ α τ₀ τ₁ τ₂)^[t] x₀ - E0State n a₁ b δ τ₀ τ₁ τ₂)
                  (delayIdx₂ τ₀ τ₁ τ₂, i.succ)| ≤
              eps2 n δ * ‖x₀ - E0State n a₁ b δ τ₀ τ₁ τ₂‖ := by
          calc (δ / 2) * _ ≤ (δ / 2) * (((n : ℝ) - 1) * ‖x₀ - E0State n a₁ b δ τ₀ τ₁ τ₂‖) :=
                mul_le_mul_of_nonneg_left hsum (by positivity)
            _ = eps2 n δ * ‖x₀ - E0State n a₁ b δ τ₀ τ₁ τ₂‖ := by rw [eps2_def]; ring
        exact hstep.trans (by nlinarith [norm_nonneg (x₀ - E0State n a₁ b δ τ₀ τ₁ τ₂)])
    | succ r =>
      have hshift :
          (cournotMap n a₀ a₁ b δ α τ₀ τ₁ τ₂ ((cournotMap n a₀ a₁ b δ α τ₀ τ₁ τ₂)^[t] x₀) -
              E0State n a₁ b δ τ₀ τ₁ τ₂) (r.succ, s) =
            ((cournotMap n a₀ a₁ b δ α τ₀ τ₁ τ₂)^[t] x₀ - E0State n a₁ b δ τ₀ τ₁ τ₂)
              (r.castSucc, s) := by
        simp [cournotMap_def, E0State_def]
      rw [Real.norm_eq_abs, hshift]
      have hpi := norm_le_pi_norm
        ((cournotMap n a₀ a₁ b δ α τ₀ τ₁ τ₂)^[t] x₀ - E0State n a₁ b δ τ₀ τ₁ τ₂)
        (r.castSucc, s)
      rw [Real.norm_eq_abs] at hpi
      exact hpi.trans ih

private lemma cournotMap_shift_lag {n : ℕ} (a₀ a₁ b δ α : ℝ) (τ₀ τ₁ τ₂ : ℕ)
    (x₀ : Fin (maxDelay τ₀ τ₁ τ₂ + 1) × Fin (n + 1) → ℝ)
    (k : ℕ) (hk : k ≤ maxDelay τ₀ τ₁ τ₂) (t : ℕ) (ht : k ≤ t) (s : Fin (n + 1)) :
    ((cournotMap n a₀ a₁ b δ α τ₀ τ₁ τ₂)^[t] x₀ - E0State n a₁ b δ τ₀ τ₁ τ₂)
        (⟨k, Nat.lt_succ_of_le hk⟩, s) =
      ((cournotMap n a₀ a₁ b δ α τ₀ τ₁ τ₂)^[t - k] x₀ - E0State n a₁ b δ τ₀ τ₁ τ₂) (0, s) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ maxDelay τ₀ τ₁ τ₂ := Nat.le_of_succ_le hk
    have hlt : k < maxDelay τ₀ τ₁ τ₂ := Nat.lt_of_succ_le hk
    have htm1 : t = (t - 1) + 1 := by omega
    let kf : Fin (maxDelay τ₀ τ₁ τ₂) := ⟨k, hlt⟩
    have hsucc : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (maxDelay τ₀ τ₁ τ₂ + 1)) = kf.succ := rfl
    have hcast : kf.castSucc = (⟨k, Nat.lt_succ_of_le hk'⟩ : Fin (maxDelay τ₀ τ₁ τ₂ + 1)) := rfl
    have hstep :
        (cournotMap n a₀ a₁ b δ α τ₀ τ₁ τ₂ ((cournotMap n a₀ a₁ b δ α τ₀ τ₁ τ₂)^[t - 1] x₀) -
            E0State n a₁ b δ τ₀ τ₁ τ₂) (kf.succ, s) =
          ((cournotMap n a₀ a₁ b δ α τ₀ τ₁ τ₂)^[t - 1] x₀ - E0State n a₁ b δ τ₀ τ₁ τ₂)
            (kf.castSucc, s) := by
      simp [cournotMap_def, E0State_def]
    rw [htm1, Function.iterate_succ_apply', hsucc, hstep, hcast, ih hk' (t - 1) (by omega),
      show t - 1 - k = t - 1 + 1 - (k + 1) by omega]

private lemma cournotMap_E0_block_contraction {n : ℕ} (hn : 1 ≤ n) {a₀ a₁ b δ α : ℝ}
    (hb : 0 < b) (hδ0 : 0 ≤ δ) (he2 : eps2 n δ ≤ 1) (τ₀ τ₁ τ₂ : ℕ)
    {x₀ : Fin (maxDelay τ₀ τ₁ τ₂ + 1) × Fin (n + 1) → ℝ} (hx₀ : ∀ k, x₀ (k, 0) = 0) (r : ℕ) :
    ∀ s ≥ r * (maxDelay τ₀ τ₁ τ₂ + 1),
      ‖(cournotMap n a₀ a₁ b δ α τ₀ τ₁ τ₂)^[s] x₀ - E0State n a₁ b δ τ₀ τ₁ τ₂‖ ≤
        (eps2 n δ) ^ r * ‖x₀ - E0State n a₁ b δ τ₀ τ₁ τ₂‖ := by
  induction r with
  | zero =>
    intro s _
    simpa using cournotMap_E0_norm_le hn hb hδ0 he2 τ₀ τ₁ τ₂ hx₀ s
  | succ r ih =>
    intro s hs
    have hs' : r * (maxDelay τ₀ τ₁ τ₂ + 1) + (maxDelay τ₀ τ₁ τ₂ + 1) ≤ s := by
      simpa [Nat.succ_mul] using hs
    have he2_nn : 0 ≤ eps2 n δ := eps2_nonneg hn hδ0
    have hbound : 0 ≤ (eps2 n δ) ^ (r + 1) * ‖x₀ - E0State n a₁ b δ τ₀ τ₁ τ₂‖ :=
      mul_nonneg (pow_nonneg he2_nn _) (norm_nonneg _)
    refine (pi_norm_le_iff_of_nonneg hbound).mpr fun ⟨k, j⟩ ↦ ?_
    have hk : k.1 ≤ maxDelay τ₀ τ₁ τ₂ := Nat.lt_succ_iff.mp k.2
    have hk_le_s : k.1 ≤ s := by omega
    have hshift :
        ((cournotMap n a₀ a₁ b δ α τ₀ τ₁ τ₂)^[s] x₀ - E0State n a₁ b δ τ₀ τ₁ τ₂) (k, j) =
          ((cournotMap n a₀ a₁ b δ α τ₀ τ₁ τ₂)^[s - k.1] x₀ - E0State n a₁ b δ τ₀ τ₁ τ₂)
            (0, j) := by
      simpa using cournotMap_shift_lag a₀ a₁ b δ α τ₀ τ₁ τ₂ x₀ k.1 hk s hk_le_s j
    rw [Real.norm_eq_abs, hshift]
    cases j using Fin.cases with
    | zero =>
      have hz := cournotMap_iterate_zero_public_invariant a₀ a₁ b δ α τ₀ τ₁ τ₂ hx₀ (s - k.1) 0
      have he0 : E0State n a₁ b δ τ₀ τ₁ τ₂ (0, 0) = 0 := by simp [E0State_def, E0Vec_def]
      simpa [hz, he0] using hbound
    | succ j =>
      have hprev_eq : s - k.1 = (s - k.1 - 1) + 1 := by omega
      have hprev_ge : r * (maxDelay τ₀ τ₁ τ₂ + 1) ≤ s - k.1 - 1 := by omega
      have hzt := cournotMap_iterate_zero_public_invariant a₀ a₁ b δ α τ₀ τ₁ τ₂ hx₀ (s - k.1 - 1)
      rw [hprev_eq, Function.iterate_succ_apply',
        cournotMap_sub_E0State_succ hn hb hδ0 τ₀ τ₁ τ₂ hzt j, abs_mul, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ δ / 2)]
      have ih_prev := ih _ hprev_ge
      have hsum :
          |∑ i : Fin n, if i = j then (0 : ℝ) else
              ((cournotMap n a₀ a₁ b δ α τ₀ τ₁ τ₂)^[s - k.1 - 1] x₀ -
                E0State n a₁ b δ τ₀ τ₁ τ₂) (delayIdx₂ τ₀ τ₁ τ₂, i.succ)| ≤
            ((n : ℝ) - 1) * ((eps2 n δ) ^ r * ‖x₀ - E0State n a₁ b δ τ₀ τ₁ τ₂‖) := by
        calc |∑ i : Fin n, if i = j then (0 : ℝ) else
                ((cournotMap n a₀ a₁ b δ α τ₀ τ₁ τ₂)^[s - k.1 - 1] x₀ -
                  E0State n a₁ b δ τ₀ τ₁ τ₂) (delayIdx₂ τ₀ τ₁ τ₂, i.succ)|
            ≤ ∑ i : Fin n, |if i = j then (0 : ℝ) else
                ((cournotMap n a₀ a₁ b δ α τ₀ τ₁ τ₂)^[s - k.1 - 1] x₀ -
                  E0State n a₁ b δ τ₀ τ₁ τ₂) (delayIdx₂ τ₀ τ₁ τ₂, i.succ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin n,
                (if i = j then (0 : ℝ) else
                  (eps2 n δ) ^ r * ‖x₀ - E0State n a₁ b δ τ₀ τ₁ τ₂‖) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              split_ifs
              · simp
              · have hpi := norm_le_pi_norm
                  ((cournotMap n a₀ a₁ b δ α τ₀ τ₁ τ₂)^[s - k.1 - 1] x₀ -
                    E0State n a₁ b δ τ₀ τ₁ τ₂)
                  (delayIdx₂ τ₀ τ₁ τ₂, i.succ)
                rw [Real.norm_eq_abs] at hpi
                exact hpi.trans ih_prev
          _ = ((n : ℝ) - 1) * ((eps2 n δ) ^ r * ‖x₀ - E0State n a₁ b δ τ₀ τ₁ τ₂‖) := by
              have hmul : ∀ i : Fin n,
                  (if i = j then (0 : ℝ) else
                    (eps2 n δ) ^ r * ‖x₀ - E0State n a₁ b δ τ₀ τ₁ τ₂‖) =
                  (if i = j then (0 : ℝ) else 1) *
                    ((eps2 n δ) ^ r * ‖x₀ - E0State n a₁ b δ τ₀ τ₁ τ₂‖) :=
                fun i ↦ by split_ifs <;> ring
              simp_rw [hmul, ← Finset.sum_mul, sum_ite_ne_one j]
      calc (δ / 2) * |∑ i : Fin n, if i = j then (0 : ℝ) else
              ((cournotMap n a₀ a₁ b δ α τ₀ τ₁ τ₂)^[s - k.1 - 1] x₀ -
                E0State n a₁ b δ τ₀ τ₁ τ₂) (delayIdx₂ τ₀ τ₁ τ₂, i.succ)|
          ≤ (δ / 2) * (((n : ℝ) - 1) * ((eps2 n δ) ^ r * ‖x₀ - E0State n a₁ b δ τ₀ τ₁ τ₂‖)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (eps2 n δ) ^ (r + 1) * ‖x₀ - E0State n a₁ b δ τ₀ τ₁ τ₂‖ := by
            rw [eps2_def, pow_succ']; ring

/-- **Invariant-subspace convergence to `E₀` when `q₀ ≡ 0`**: under `1 ≤ n`, `0 < b`, `0 ≤ δ`,
and `eps2 n δ < 1`, every trajectory of `cournotMap` starting with zero public output
(`∀ k, x₀ (k, 0) = 0`) converges to `E0State`. -/
theorem tendsto_cournotMap_E0State_of_zero_public {n : ℕ} (hn : 1 ≤ n) {a₀ a₁ b δ α : ℝ}
    (hb : 0 < b) (hδ0 : 0 ≤ δ) (he2 : eps2 n δ < 1) (τ₀ τ₁ τ₂ : ℕ)
    {x₀ : Fin (maxDelay τ₀ τ₁ τ₂ + 1) × Fin (n + 1) → ℝ} (hx₀ : ∀ k, x₀ (k, 0) = 0) :
    Tendsto (fun t : ℕ ↦ (cournotMap n a₀ a₁ b δ α τ₀ τ₁ τ₂)^[t] x₀)
      atTop (𝓝 (E0State n a₁ b δ τ₀ τ₁ τ₂)) := by
  have he2_nn : 0 ≤ eps2 n δ := eps2_nonneg hn hδ0
  have hpow : Tendsto (fun r : ℕ ↦ (eps2 n δ) ^ r * ‖x₀ - E0State n a₁ b δ τ₀ τ₁ τ₂‖)
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one he2_nn he2).mul_const
      ‖x₀ - E0State n a₁ b δ τ₀ τ₁ τ₂‖
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp hpow ε hε
  refine ⟨R * (maxDelay τ₀ τ₁ τ₂ + 1), fun t ht ↦ ?_⟩
  have hdist_R : (eps2 n δ) ^ R * ‖x₀ - E0State n a₁ b δ τ₀ τ₁ τ₂‖ < ε := by
    have hR' := hR R le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg he2_nn R) (norm_nonneg _))]
      at hR'
  have hle := cournotMap_E0_block_contraction (a₀ := a₀) (a₁ := a₁) (α := α)
    hn hb hδ0 he2.le τ₀ τ₁ τ₂ hx₀ R t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  exact hle.trans_lt hdist_R

end PrivateOnlyStability

end Papers.arxiv_2307_02895
