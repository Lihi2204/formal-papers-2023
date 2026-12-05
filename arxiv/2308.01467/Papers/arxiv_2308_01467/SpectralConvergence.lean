module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar F. Bandtlow, Wolfram Just, Julia
   Slipantschuk, "EDMD for expanding circle maps and their complex perturbations",
   arXiv:2308.01467, https://arxiv.org/abs/2308.01467, DOI:
   https://doi.org/10.1016/j.acha.2024.101690. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_01467.QuadratureAndMain
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum

/-!
# Spectral Convergence of Annular EDMD for Expanding Circle Maps

This module completes the spectral convergence theory of Bandtlow--Just--Slipantschuk (*EDMD for
expanding circle maps and their complex perturbations*, `arXiv:2308.01467`,
`mistwon_final.tex`):

1. **Spectral structure of the Koopman operator $C_\tau$**:
   - `zero_mem_spectrum_koopmanOp`: $0 \in \sigma(C_\tau)$ since $H^2(A_r^c)$ is
     infinite-dimensional and $C_\tau$ is compact.
   - `spectrum_koopmanOp_finite_or_tendsto`: $\sigma(C_\tau)$ is either finite or $\{0\}$ union
     the range of a sequence converging to $0$.
   - `finite_algebraicMultiplicity_koopmanOp`: every nonzero spectral value $\mu \in \sigma(C_\tau)$
     is an eigenvalue with finite Riesz ascent $p \ge 1$ and finite algebraic multiplicity.
2. **Main spectral convergence theorem (`thm_main2_holomorphic_expansive`, `\label{thm:main2}`)**:
   at the geometric-mean radius $r = \sqrt{r_1 r_2}$ and oversampling threshold
   $m(n) \ge \frac{\log(r_2 r_3)}{\log r_1} n$, proves spectral upper semicontinuity (a),
   spectral completeness with quantitative eigenvalue rates $O((r_2/r_1)^{n/(2p)})$ (b), and
   generalized eigenvector Riesz-projection convergence $O((r_2/r_1)^{n/2})$ (c).
3. **Analytic expanding circle maps (`thm_main3_analytic_expanding_circle`, `\label{thm:main3}`,
   and `thm_intro_expanding_circle`, `\label{thm:intro}`)**:
   - `exists_expansive_radii_of_circleDerivMax_lt`: constructs intermediate radii
     $0 < r_3 < r_2 < r < r_1 < 1$ yielding exponential Hilbert--Schmidt convergence
     $\|C_\tau - C_{\tau; m, n}\|_{S^2} \le K e^{-c n}$ whenever $\delta > 1 + \tau'_{\max}$ and
     $m \ge \delta n$.
   - `thm_main3_analytic_expanding_circle` and `thm_intro_expanding_circle`: establishes full
     spectral inclusion, exponential eigenvalue convergence $O(e^{-a n})$ across all of
     $\sigma(C_\tau)$ (including $0$), and exponential generalized eigenvector convergence
     $O(e^{-b n})$ for $m(n) \ge (\tau'_{\min} + \tau'_{\max}) n$.

## Main declarations

- `zero_mem_spectrum_koopmanOp`, `spectrum_koopmanOp_finite_or_tendsto`,
  `finite_algebraicMultiplicity_koopmanOp`.
- `spectral_convergence_of_exp_norm_rate`, `thm_main2_holomorphic_expansive`.
- `exists_expansive_radii_of_circleDerivMax_lt`, `thm_main3_analytic_expanding_circle`,
  `thm_intro_expanding_circle`.
- `witness_sq_spectral_convergence`.

## Source correspondence

Corresponds to `mistwon_final.tex` (`arXiv:2308.01467`):
- Section 1 (`\label{thm:intro}`, lines 283--320): `thm_intro_expanding_circle`.
- Section 2 (`\label{thm:main2}`, lines 845--902): `zero_mem_spectrum_koopmanOp`,
  `spectrum_koopmanOp_finite_or_tendsto`, `finite_algebraicMultiplicity_koopmanOp`,
  `thm_main2_holomorphic_expansive`.
- Section 2 (`\label{thm:main3}`, lines 907--954):
  `exists_expansive_radii_of_circleDerivMax_lt`, `thm_main3_analytic_expanding_circle`.

## Formalization notes

In Theorem 2.11, the printed eigenvalue rate $(r_1/r_2)^{n/(2p)}$ (line 875) and eigenvector
rate $(r_1/r_2)^{n/2}$ (line 881) are typographical inversions of the decaying bases
$(r_2/r_1)^{n/(2p)}$ and $(r_2/r_1)^{n/2}$; since $0 < r_2/r_1 < 1 < r_1/r_2$, the sharp bounds
proved here imply the printed bounds as well.
-/

public section

noncomputable section

open Complex Filter InnerProductSpace Metric Set Topology
open scoped BigOperators ENNReal Matrix Real

namespace Papers.arxiv_2308_01467

/-! ### 1. Spectral Structure of the Koopman Operator $C_\tau$ -/

section KoopmanSpectralStructure

/-- Zero always belongs to `spectrum ℂ (koopmanOp hτ hr₂ hr₁)`, since `koopmanOp` is compact on
the infinite-dimensional space `AnnulusDualHardySpace r`. -/
theorem zero_mem_spectrum_koopmanOp {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁) :
    (0 : ℂ) ∈ spectrum ℂ (koopmanOp hτ hr₂ hr₁) := by
  have hr0 : 0 < r := hτ.expansive.hr₃_pos.trans (hτ.expansive.hr₃₂.trans hr₂)
  have hinf : ¬ FiniteDimensional ℂ (AnnulusDualHardySpace r) :=
    AnnulusDualHardySpace.not_finiteDimensional hr0
  let C := koopmanOp hτ hr₂ hr₁
  by_contra hnot
  have hu := spectrum.notMem_iff.mp hnot
  let uinv : AnnulusDualHardySpace r →L[ℂ] AnnulusDualHardySpace r :=
    ((hu.unit⁻¹ : (AnnulusDualHardySpace r →L[ℂ] AnnulusDualHardySpace r)ˣ) : _)
  have hI : (1 : AnnulusDualHardySpace r →L[ℂ] AnnulusDualHardySpace r) = C * (-uinv) := by
    ext1 x
    have hx : -C (uinv x) = x := by
      have h1 := DFunLike.congr_fun hu.mul_val_inv x
      change ((algebraMap ℂ _ (0 : ℂ) - C) * uinv) x = x at h1
      rw [mul_apply_eq_comp, sub_apply, map_zero, zero_apply, zero_sub] at h1
      exact h1
    change x = (C * (-uinv)) x
    rw [mul_apply_eq_comp, neg_apply, map_neg, hx]
  have hcomp : IsCompactOperator
      (id : AnnulusDualHardySpace r → AnnulusDualHardySpace r) := by
    change IsCompactOperator (1 : AnnulusDualHardySpace r →L[ℂ] AnnulusDualHardySpace r)
    rw [hI]
    exact (isCompactOperator_koopmanOp hτ hr₂ hr₁).mul_right (-uinv)
  exact hinf (FiniteDimensional.of_isCompactOperator_id hcomp)

/-- Dichotomy for the spectrum of `koopmanOp hτ hr₂ hr₁`: either `spectrum ℂ C_\tau` is finite, or
there exists a sequence `s : ℕ → ℂ` converging to `0` such that
`spectrum ℂ C_\tau = insert 0 (Set.range s)`. -/
theorem spectrum_koopmanOp_finite_or_tendsto {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁) :
    (spectrum ℂ (koopmanOp hτ hr₂ hr₁)).Finite ∨
      ∃ s : ℕ → ℂ, Tendsto s atTop (𝓝 0) ∧
        spectrum ℂ (koopmanOp hτ hr₂ hr₁) = insert 0 (Set.range s) := by
  let C := koopmanOp hτ hr₂ hr₁
  let S : Set ℂ := spectrum ℂ C \ {0}
  have h0 : (0 : ℂ) ∈ spectrum ℂ C := zero_mem_spectrum_koopmanOp hτ hr₂ hr₁
  by_cases hfin : S.Finite
  · left
    have heq : insert (0 : ℂ) S = spectrum ℂ C := Set.insert_sdiff_self_of_mem h0
    rw [← heq]
    exact hfin.insert 0
  · right
    have hS_count : S.Countable := (countable_spectrum_koopmanOp hτ hr₂ hr₁).mono Set.sdiff_subset
    have : Countable S := hS_count.to_subtype
    have : Infinite S := Set.Infinite.to_subtype hfin
    let : Encodable S := Encodable.ofCountable S
    let : Denumerable S := Denumerable.ofEncodableOfInfinite S
    let e : ℕ ≃ S := (Denumerable.eqv S).symm
    let s : ℕ → ℂ := fun n ↦ (e n : ℂ)
    refine ⟨s, ?_, ?_⟩
    · rw [Metric.tendsto_atTop]
      intro ε hε
      let F : Set ℂ := {μ ∈ spectrum ℂ C | ε ≤ ‖μ‖}
      have hF : F.Finite := finite_spectrum_norm_ge_koopmanOp hτ hr₂ hr₁ ε hε
      let T : Set ℕ := s ⁻¹' F
      have hT : T.Finite := hF.preimage (Subtype.val_injective.comp e.injective).injOn
      obtain ⟨N, hN⟩ := hT.bddAbove
      refine ⟨N + 1, fun n hn ↦ ?_⟩
      have hn_not : n ∉ T := fun hnT ↦ by
        have hle := hN hnT
        omega
      have hs_mem : s n ∈ spectrum ℂ C := (e n).2.1
      have hlt : ‖s n‖ < ε := by
        by_contra hge
        push Not at hge
        exact hn_not ⟨hs_mem, hge⟩
      simpa [dist_zero_right] using hlt
    · have hrange : Set.range s = S := by
        ext μ
        simp only [s, Set.mem_range]
        constructor
        · rintro ⟨n, rfl⟩; exact (e n).2
        · intro hμ; exact ⟨e.symm ⟨μ, hμ⟩, by simp⟩
      rw [hrange]
      exact (Set.insert_sdiff_self_of_mem h0).symm

/-- Every nonzero spectral point `μ ∈ spectrum ℂ (koopmanOp hτ hr₂ hr₁)` is an eigenvalue with
finite Riesz ascent `p ≥ 1`, finite-dimensional generalized eigenspace, and finite nonzero
algebraic multiplicity. -/
theorem finite_algebraicMultiplicity_koopmanOp {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁)
    {μ : ℂ} (hμ_spec : μ ∈ spectrum ℂ (koopmanOp hτ hr₂ hr₁)) (hμ : μ ≠ 0) :
    Module.End.HasEigenvalue
        ((koopmanOp hτ hr₂ hr₁ : AnnulusDualHardySpace r →L[ℂ] AnnulusDualHardySpace r) :
          AnnulusDualHardySpace r →ₗ[ℂ] AnnulusDualHardySpace r) μ ∧
      ∃ p : ℕ, 1 ≤ p ∧ ContinuousLinearMap.HasAscent (koopmanOp hτ hr₂ hr₁) μ p ∧
        FiniteDimensional ℂ
          (ContinuousLinearMap.generalizedEigenspace (koopmanOp hτ hr₂ hr₁) μ p) ∧
        1 ≤ ContinuousLinearMap.algebraicMultiplicity (koopmanOp hτ hr₂ hr₁) μ p := by
  let C := koopmanOp hτ hr₂ hr₁
  have heig := hasEigenvalue_of_mem_spectrum_ne_zero_koopmanOp hτ hr₂ hr₁ hμ_spec hμ
  obtain ⟨p, hp1, hasc⟩ := exists_hasAscent_koopmanOp hτ hr₂ hr₁ hμ_spec hμ
  have hfin_ker : FiniteDimensional ℂ (ContinuousLinearMap.iteratedKernel C μ p) :=
    finiteDimensional_iteratedKernel_koopmanOp hτ hr₂ hr₁ hμ p
  have hfin : FiniteDimensional ℂ (ContinuousLinearMap.generalizedEigenspace C μ p) := by
    rw [ContinuousLinearMap.generalizedEigenspace_def]
    exact hfin_ker
  have hmult : 1 ≤ ContinuousLinearMap.algebraicMultiplicity C μ p := by
    rw [ContinuousLinearMap.algebraicMultiplicity_def]
    obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
    have hv_ker1 : v ∈ ContinuousLinearMap.iteratedKernel C μ 1 := by
      rw [ContinuousLinearMap.mem_iteratedKernel_iff, pow_one,
        ContinuousLinearMap.shiftedCLM_apply, show C v = μ • v from hv.apply_eq_smul, sub_self]
    have hv_kerp : v ∈ ContinuousLinearMap.iteratedKernel C μ p :=
      ContinuousLinearMap.iteratedKernel_mono C μ hp1 hv_ker1
    exact Module.finrank_pos_iff.mpr
      (nontrivial_iff.mpr ⟨⟨v, hv_kerp⟩, 0, fun h ↦ hv.2 (congrArg Subtype.val h)⟩)
  exact ⟨heig, p, hp1, hasc, hfin, hmult⟩

end KoopmanSpectralStructure

/-! ### 2. Quantitative Spectral Convergence under Exponential Norm Rates -/

section ExponentialSpectralConvergence

private lemma exists_tendsto_zero_mem_spectrum_edmdMatrix_le {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁)
    (hr0 : 0 < r) (m : ℕ → ℕ) (hm2n : ∀ n, 1 ≤ n → 2 * n ≤ m n) (α : ℝ) {K q : ℝ}
    (hK0 : 0 < K) (hq0 : 0 < q) (hq1 : q < 1)
    (hnorm : ∀ n, 1 ≤ n →
      ‖koopmanOp hτ hr₂ hr₁ - edmdApproxOp hr0 τ (m n) α n‖ ≤ K * q ^ n) :
    ∃ (C₀ q_rate : ℝ) (lam_n : ℕ → ℂ),
      0 < C₀ ∧ 0 < q_rate ∧ q_rate < 1 ∧
      (∀ n, 1 ≤ n → lam_n n ∈ spectrum ℂ (edmdMatrix τ (m n) α n)) ∧
      Tendsto lam_n atTop (𝓝 0) ∧
      ∀ n, 1 ≤ n → ‖(0 : ℂ) - lam_n n‖ ≤ C₀ * q_rate ^ n := by
  let C := koopmanOp hτ hr₂ hr₁
  have hr₂0 : 0 < r₂ := hτ.expansive.hr₃_pos.trans hτ.expansive.hr₃₂
  have hr₁0 : 0 < r₁ := hr0.trans hr₁
  let B : ℝ := ‖C‖ + K + 1
  have hB1 : 1 ≤ B := by linarith [norm_nonneg C]
  let K_col : ℝ := Real.sqrt ((r₁ ^ 2 + r ^ 2) / (r₁ ^ 2 - r ^ 2))
  let M₀ : ℝ := K_col + K
  have hM₀_pos : 0 < M₀ := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hK0
  let q₀ : ℝ := max (r₂ / r) q
  have hq₀_pos : 0 < q₀ := lt_of_lt_of_le (div_pos hr₂0 hr0) (le_max_left _ _)
  have hq₀_lt1 : q₀ < 1 := max_lt ((div_lt_one hr0).mpr hr₂) hq1
  have hstep : ∀ n : ℕ, 1 ≤ n →
      ∃ μ ∈ spectrum ℂ (edmdMatrix τ (m n) α n),
        ‖μ‖ ^ (2 * n - 1) ≤ B ^ (2 * n - 1) * (M₀ * q₀ ^ (n / 2)) ^ n := fun n hn ↦ by
    have hm_pos : 0 < m n := by have := hm2n n hn; omega
    have hm_sub : 2 * n - 1 ≤ m n := by have := hm2n n hn; omega
    have hB_col : ∀ k : ℤ,
        ‖edmdApproxOp hr0 τ (m n) α n (AnnulusDualHardySpace.onb hr0 k)‖ ≤ B := fun k ↦ by
      let Cmn := edmdApproxOp hr0 τ (m n) α n
      have htri : ‖Cmn (AnnulusDualHardySpace.onb hr0 k)‖ ≤
          ‖C (AnnulusDualHardySpace.onb hr0 k)‖ +
            ‖(C - Cmn) (AnnulusDualHardySpace.onb hr0 k)‖ := by
        have heq : Cmn (AnnulusDualHardySpace.onb hr0 k) =
            C (AnnulusDualHardySpace.onb hr0 k) - (C - Cmn) (AnnulusDualHardySpace.onb hr0 k) := by
          simp
        rw [heq]
        exact norm_sub_le _ _
      have honb1 : ‖AnnulusDualHardySpace.onb hr0 k‖ = 1 :=
        (AnnulusDualHardySpace.onb hr0).orthonormal.norm_eq_one k
      have hC_k : ‖C (AnnulusDualHardySpace.onb hr0 k)‖ ≤ ‖C‖ := by
        simpa [honb1] using C.le_opNorm (AnnulusDualHardySpace.onb hr0 k)
      have hdiff_k : ‖(C - Cmn) (AnnulusDualHardySpace.onb hr0 k)‖ ≤ K := by
        have h1 : ‖(C - Cmn) (AnnulusDualHardySpace.onb hr0 k)‖ ≤ ‖C - Cmn‖ := by
          simpa [honb1] using (C - Cmn).le_opNorm (AnnulusDualHardySpace.onb hr0 k)
        exact h1.trans ((hnorm n hn).trans
          (mul_le_of_le_one_right hK0.le (pow_le_one₀ hq0.le hq1.le)))
      dsimp only [B]
      linarith
    have ha_col : ∀ k : ℤ, n / 2 ≤ k.natAbs →
        ‖edmdApproxOp hr0 τ (m n) α n (AnnulusDualHardySpace.onb hr0 k)‖ ≤ M₀ * q₀ ^ (n / 2) :=
      fun k hk ↦ by
        let Cmn := edmdApproxOp hr0 τ (m n) α n
        have htri : ‖Cmn (AnnulusDualHardySpace.onb hr0 k)‖ ≤
            ‖C (AnnulusDualHardySpace.onb hr0 k)‖ +
              ‖(C - Cmn) (AnnulusDualHardySpace.onb hr0 k)‖ := by
          have heq : Cmn (AnnulusDualHardySpace.onb hr0 k) =
              C (AnnulusDualHardySpace.onb hr0 k) -
                (C - Cmn) (AnnulusDualHardySpace.onb hr0 k) := by
            simp
          rw [heq]
          exact norm_sub_le _ _
        have honb1 : ‖AnnulusDualHardySpace.onb hr0 k‖ = 1 :=
          (AnnulusDualHardySpace.onb hr0).orthonormal.norm_eq_one k
        have hC_k : ‖C (AnnulusDualHardySpace.onb hr0 k)‖ ≤ K_col * q₀ ^ (n / 2) := by
          refine (norm_koopmanOp_onb_le hτ hr₂ hr₁ hr0 k).trans ?_
          have hpow1 : (r₂ / r) ^ k.natAbs ≤ (r₂ / r) ^ (n / 2) :=
            pow_le_pow_of_le_one (div_nonneg hr₂0.le hr0.le) ((div_lt_one hr0).mpr hr₂).le hk
          have hpow2 : (r₂ / r) ^ (n / 2) ≤ q₀ ^ (n / 2) :=
            pow_le_pow_left₀ (div_nonneg hr₂0.le hr0.le) (le_max_left _ _) (n / 2)
          exact mul_le_mul_of_nonneg_left (hpow1.trans hpow2) (Real.sqrt_nonneg _)
        have hdiff_k : ‖(C - Cmn) (AnnulusDualHardySpace.onb hr0 k)‖ ≤ K * q₀ ^ (n / 2) := by
          have h1 : ‖(C - Cmn) (AnnulusDualHardySpace.onb hr0 k)‖ ≤ ‖C - Cmn‖ := by
            simpa [honb1] using (C - Cmn).le_opNorm (AnnulusDualHardySpace.onb hr0 k)
          have hpow1 : q ^ n ≤ q ^ (n / 2) :=
            pow_le_pow_of_le_one hq0.le hq1.le (Nat.div_le_self n 2)
          have hpow2 : q ^ (n / 2) ≤ q₀ ^ (n / 2) :=
            pow_le_pow_left₀ hq0.le (le_max_right _ _) (n / 2)
          exact h1.trans ((hnorm n hn).trans
            (mul_le_mul_of_nonneg_left (hpow1.trans hpow2) hK0.le))
        exact htri.trans ((add_le_add hC_k hdiff_k).trans_eq (by dsimp only [M₀]; ring))
    obtain ⟨μ, hμ_spec, hμ_le⟩ := exists_mem_spectrum_collocationMatrix_norm_le hr0 τ (m n) α n
      hn hB_col hB1 ha_col (mul_nonneg hM₀_pos.le (pow_nonneg hq₀_pos.le _))
    rw [← edmdMatrix_eq_collocationMatrix τ (m n) α n hm_pos hn hm_sub] at hμ_spec
    exact ⟨μ, hμ_spec, hμ_le⟩
  choose μ_pos hμ_pos_spec hμ_pos_le using fun k : ℕ ↦ hstep (k + 1) (by omega)
  let lam_n : ℕ → ℂ := fun n ↦ match n with
    | 0 => 0
    | k + 1 => μ_pos k
  let q_rate : ℝ := q₀ ^ ((1 : ℝ) / 6)
  have hq_rate_pos : 0 < q_rate := Real.rpow_pos_of_pos hq₀_pos _
  have hq_rate_lt1 : q_rate < 1 := Real.rpow_lt_one hq₀_pos.le hq₀_lt1 (by positivity)
  let A_base : ℝ := B * max 1 M₀
  have hA_base_pos : 0 < A_base := by positivity
  let C₀ : ℝ := A_base * q_rate⁻¹
  have hC₀_pos : 0 < C₀ := mul_pos hA_base_pos (inv_pos.mpr hq_rate_pos)
  have hbound : ∀ n : ℕ, 1 ≤ n → ‖(0 : ℂ) - lam_n n‖ ≤ C₀ * q_rate ^ n := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [zero_sub, norm_neg]
    dsimp only [lam_n]
    have hraw := hμ_pos_le k
    rcases Nat.eq_or_lt_of_le hn with h1 | hn2
    · have hk0 : k = 0 := by omega
      subst hk0
      norm_num at hraw
      calc ‖μ_pos 0‖ ≤ B * M₀ := hraw
        _ ≤ A_base := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
        _ = C₀ * q_rate ^ 1 := by
          dsimp only [C₀]; rw [pow_one, mul_assoc, inv_mul_cancel₀ hq_rate_pos.ne', mul_one]
    · have hn_ge2 : 2 ≤ k + 1 := hn2
      have hM_le : M₀ ^ (k + 1) ≤ (max 1 M₀) ^ (2 * (k + 1) - 1) :=
        (pow_le_pow_left₀ hM₀_pos.le (le_max_right _ _) _).trans
          (pow_le_pow_right₀ (le_max_left _ _) (by omega))
      have hpow_base :
          (B ^ (2 * (k + 1) - 1) * (M₀ * q₀ ^ ((k + 1) / 2)) ^ (k + 1)) ≤
            A_base ^ (2 * (k + 1) - 1) * q₀ ^ (((k + 1) / 2) * (k + 1)) := by
        rw [mul_pow, ← mul_assoc, ← pow_mul]
        have hB_nn : 0 ≤ B ^ (2 * (k + 1) - 1) := by positivity
        have hq_nn : 0 ≤ q₀ ^ (((k + 1) / 2) * (k + 1)) := by positivity
        calc B ^ (2 * (k + 1) - 1) * M₀ ^ (k + 1) * q₀ ^ (((k + 1) / 2) * (k + 1))
            ≤ (B ^ (2 * (k + 1) - 1) * (max 1 M₀) ^ (2 * (k + 1) - 1)) *
                q₀ ^ (((k + 1) / 2) * (k + 1)) := by gcongr
          _ = A_base ^ (2 * (k + 1) - 1) * q₀ ^ (((k + 1) / 2) * (k + 1)) := by
              rw [← mul_pow]
      have h6 : ‖μ_pos k‖ ^ (6 * (2 * (k + 1) - 1)) ≤
          (A_base * q_rate ^ (k + 1)) ^ (6 * (2 * (k + 1) - 1)) := by
        have hstep6 : (‖μ_pos k‖ ^ (2 * (k + 1) - 1)) ^ 6 ≤
            (A_base ^ (2 * (k + 1) - 1) * q₀ ^ (((k + 1) / 2) * (k + 1))) ^ 6 :=
          pow_le_pow_left₀ (by positivity) (hraw.trans hpow_base) 6
        have hexp_ge : (k + 1) * (2 * (k + 1) - 1) ≤ 6 * (((k + 1) / 2) * (k + 1)) := by
          have hhalf : k + 1 ≤ 3 * ((k + 1) / 2) := by omega
          have hsub : 2 * (k + 1) - 1 ≤ 2 * (k + 1) := by omega
          nlinarith
        have hq_le : (q₀ ^ (((k + 1) / 2) * (k + 1))) ^ 6 ≤
            (q_rate ^ (k + 1)) ^ (6 * (2 * (k + 1) - 1)) := by
          rw [← pow_mul, ← pow_mul]
          have hq_rpow : q_rate ^ ((k + 1) * (6 * (2 * (k + 1) - 1))) =
              q₀ ^ ((k + 1) * (2 * (k + 1) - 1)) := by
            dsimp only [q_rate]
            rw [← Real.rpow_natCast, ← Real.rpow_mul hq₀_pos.le,
              show (1 : ℝ) / 6 * (((k + 1) * (6 * (2 * (k + 1) - 1)) : ℕ) : ℝ) =
                (((k + 1) * (2 * (k + 1) - 1) : ℕ) : ℝ) by push_cast; ring,
              Real.rpow_natCast]
          rw [hq_rpow]
          exact pow_le_pow_of_le_one hq₀_pos.le hq₀_lt1.le (by linarith)
        calc ‖μ_pos k‖ ^ (6 * (2 * (k + 1) - 1))
            = (‖μ_pos k‖ ^ (2 * (k + 1) - 1)) ^ 6 := by rw [← pow_mul, mul_comm 6 _]
          _ ≤ (A_base ^ (2 * (k + 1) - 1) * q₀ ^ (((k + 1) / 2) * (k + 1))) ^ 6 := hstep6
          _ = (A_base ^ (2 * (k + 1) - 1)) ^ 6 * (q₀ ^ (((k + 1) / 2) * (k + 1))) ^ 6 :=
              mul_pow _ _ 6
          _ ≤ (A_base ^ (2 * (k + 1) - 1)) ^ 6 * (q_rate ^ (k + 1)) ^ (6 * (2 * (k + 1) - 1)) :=
              mul_le_mul_of_nonneg_left hq_le (by positivity)
          _ = (A_base * q_rate ^ (k + 1)) ^ (6 * (2 * (k + 1) - 1)) := by
              rw [mul_pow A_base, ← pow_mul A_base, ← pow_mul q_rate]
              congr 1; ring
      have hroot : ‖μ_pos k‖ ≤ A_base * q_rate ^ (k + 1) :=
        le_of_pow_le_pow_left₀ (by omega) (by positivity) h6
      have hC_ge : A_base ≤ C₀ := by
        dsimp only [C₀]
        exact le_mul_of_one_le_right hA_base_pos.le ((one_le_inv₀ hq_rate_pos).mpr hq_rate_lt1.le)
      exact hroot.trans (mul_le_mul_of_nonneg_right hC_ge (pow_nonneg hq_rate_pos.le _))
  have htend : Tendsto lam_n atTop (𝓝 0) := by
    have hlim_rhs : Tendsto (fun n : ℕ ↦ C₀ * q_rate ^ n) atTop (𝓝 (C₀ * 0)) :=
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq_rate_pos.le hq_rate_lt1)
    rw [mul_zero] at hlim_rhs
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hlim_rhs (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    simpa only [zero_sub, norm_neg] using hbound n hn
  refine ⟨C₀, q_rate, lam_n, hC₀_pos, hq_rate_pos, hq_rate_lt1, fun n hn ↦ ?_, htend, hbound⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact hμ_pos_spec k

private lemma exists_default_mem_spectrum_edmdMatrix (τ : ℂ → ℂ) (m : ℕ) (α : ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ ν ∈ spectrum ℂ (edmdMatrix τ m α n), True := by
  classical
  have hne : Nonempty (Finset.Ioo (-(n : ℤ)) (n : ℤ)) :=
    ⟨⟨0, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩⟩⟩
  let A := edmdMatrix τ m α n
  obtain ⟨μ, hμ, _⟩ := exists_mem_spectrum_matrix_norm_le_of_col_bounds A
    (fun j ↦ Real.sqrt (∑ i : Finset.Ioo (-(n : ℤ)) (n : ℤ), ‖A i j‖ ^ 2))
    (fun _ ↦ le_rfl)
  exact ⟨μ, hμ, trivial⟩

/-- Exponential Riesz-projection convergence of normalized EDMD generalized eigenvectors:
for every nonzero spectral value `lam ∈ spectrum ℂ C`, any approximating eigenvalue sequence
`lam_n → lam` (`lam_n n ∈ spectrum ℂ (M n)`), and any `r`-weighted unit-norm generalized
eigenvectors `ξ_n` of `(M n)ᵀ`, the lifted Laurent polynomials `laurentLiftOp r n (ξ_n n)`
have unit norm and satisfy `‖pointRieszProjection lam (h_n) - h_n‖ ≤ C_vec * rate n`. -/
def EdmdRieszVecApprox {r : ℝ}
    (C : AnnulusDualHardySpace r →L[ℂ] AnnulusDualHardySpace r)
    (M : (n : ℕ) → Matrix (Finset.Ioo (-(n : ℤ)) (n : ℤ)) (Finset.Ioo (-(n : ℤ)) (n : ℤ)) ℂ)
    (rate : ℕ → ℝ) : Prop :=
  ∀ {lam : ℂ}, lam ∈ spectrum ℂ C → lam ≠ 0 →
    ∀ (lam_n : ℕ → ℂ),
      (∀ n : ℕ, 1 ≤ n → lam_n n ∈ spectrum ℂ (M n)) →
      Tendsto lam_n atTop (𝓝 lam) →
      ∀ (k : ℕ → ℕ) (ξ_n : (n : ℕ) → Finset.Ioo (-(n : ℤ)) (n : ℤ) → ℂ),
        (∀ n : ℕ, 1 ≤ n →
          ξ_n n ∈ LinearMap.ker ((Matrix.toLin' (lam_n n • 1 - (M n)ᵀ)) ^ (k n))) →
        (∀ n : ℕ, 1 ≤ n →
          ∑ j : Finset.Ioo (-(n : ℤ)) (n : ℤ), ‖ξ_n n j‖ ^ 2 * r ^ (2 * j.1.natAbs) = 1) →
        (∀ n : ℕ, 1 ≤ n → ‖laurentLiftOp r n (ξ_n n)‖ = 1) ∧
        ∃ C_vec > 0, ∀ n : ℕ, 1 ≤ n →
          ‖(C.toLinearMap.toPMap ⊤).pointRieszProjection lam (laurentLiftOp r n (ξ_n n)) -
            laurentLiftOp r n (ξ_n n)‖ ≤ C_vec * rate n

@[simp]
theorem edmdRieszVecApprox_iff {r : ℝ}
    (C : AnnulusDualHardySpace r →L[ℂ] AnnulusDualHardySpace r)
    (M : (n : ℕ) → Matrix (Finset.Ioo (-(n : ℤ)) (n : ℤ)) (Finset.Ioo (-(n : ℤ)) (n : ℤ)) ℂ)
    (rate : ℕ → ℝ) :
    EdmdRieszVecApprox C M rate ↔
      ∀ {lam : ℂ}, lam ∈ spectrum ℂ C → lam ≠ 0 →
        ∀ (lam_n : ℕ → ℂ),
          (∀ n : ℕ, 1 ≤ n → lam_n n ∈ spectrum ℂ (M n)) →
          Tendsto lam_n atTop (𝓝 lam) →
          ∀ (k : ℕ → ℕ) (ξ_n : (n : ℕ) → Finset.Ioo (-(n : ℤ)) (n : ℤ) → ℂ),
            (∀ n : ℕ, 1 ≤ n →
              ξ_n n ∈ LinearMap.ker ((Matrix.toLin' (lam_n n • 1 - (M n)ᵀ)) ^ (k n))) →
            (∀ n : ℕ, 1 ≤ n →
              ∑ j : Finset.Ioo (-(n : ℤ)) (n : ℤ), ‖ξ_n n j‖ ^ 2 * r ^ (2 * j.1.natAbs) = 1) →
            (∀ n : ℕ, 1 ≤ n → ‖laurentLiftOp r n (ξ_n n)‖ = 1) ∧
            ∃ C_vec > 0, ∀ n : ℕ, 1 ≤ n →
              ‖(C.toLinearMap.toPMap ⊤).pointRieszProjection lam (laurentLiftOp r n (ξ_n n)) -
                laurentLiftOp r n (ξ_n n)‖ ≤ C_vec * rate n := Iff.rfl

/-- Spectral upper semicontinuity for EDMD matrices: every convergent sequence
`lam_n n ∈ spectrum ℂ (M n)` has its limit in `spectrum ℂ C`. -/
def EdmdSpectrumLimitSubset {r : ℝ}
    (C : AnnulusDualHardySpace r →L[ℂ] AnnulusDualHardySpace r)
    (M : (n : ℕ) → Matrix (Finset.Ioo (-(n : ℤ)) (n : ℤ)) (Finset.Ioo (-(n : ℤ)) (n : ℤ)) ℂ) :
    Prop :=
  ∀ (lam_n : ℕ → ℂ) (μ : ℂ),
    (∀ n : ℕ, 1 ≤ n → lam_n n ∈ spectrum ℂ (M n)) →
    Tendsto lam_n atTop (𝓝 μ) → μ ∈ spectrum ℂ C

@[simp]
theorem edmdSpectrumLimitSubset_iff {r : ℝ}
    (C : AnnulusDualHardySpace r →L[ℂ] AnnulusDualHardySpace r)
    (M : (n : ℕ) → Matrix (Finset.Ioo (-(n : ℤ)) (n : ℤ)) (Finset.Ioo (-(n : ℤ)) (n : ℤ)) ℂ) :
    EdmdSpectrumLimitSubset C M ↔
      ∀ (lam_n : ℕ → ℂ) (μ : ℂ),
        (∀ n : ℕ, 1 ≤ n → lam_n n ∈ spectrum ℂ (M n)) →
        Tendsto lam_n atTop (𝓝 μ) → μ ∈ spectrum ℂ C := Iff.rfl

/-- Unified quantitative spectral convergence theorem for EDMD matrices `edmdMatrix τ (m n) α n`
whenever `‖koopmanOp hτ hr₂ hr₁ - edmdApproxOp hr0 τ (m n) α n‖ ≤ K * q ^ n` (`0 < q < 1`) and
`2 * n ≤ m n` for all `n ≥ 1`. -/
theorem spectral_convergence_of_exp_norm_rate {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (hr₂ : r₂ < r) (hr₁ : r < r₁)
    (hr0 : 0 < r) (m : ℕ → ℕ) (hm2n : ∀ n : ℕ, 1 ≤ n → 2 * n ≤ m n) (α : ℝ) {K q : ℝ}
    (hK0 : 0 < K) (hq0 : 0 < q) (hq1 : q < 1)
    (hnorm : ∀ n : ℕ, 1 ≤ n →
      ‖koopmanOp hτ hr₂ hr₁ - edmdApproxOp hr0 τ (m n) α n‖ ≤ K * q ^ n) :
    let C := koopmanOp hτ hr₂ hr₁
    let M := fun n ↦ edmdMatrix τ (m n) α n
    EdmdSpectrumLimitSubset C M ∧
    (∀ lam ∈ spectrum ℂ C,
      ∃ (C_rate q_rate : ℝ) (lam_n : ℕ → ℂ),
        0 < C_rate ∧ 0 < q_rate ∧ q_rate < 1 ∧
        (∀ n : ℕ, 1 ≤ n → lam_n n ∈ spectrum ℂ (M n)) ∧
        Tendsto lam_n atTop (𝓝 lam) ∧
        (∀ n : ℕ, 1 ≤ n → ‖lam - lam_n n‖ ≤ C_rate * q_rate ^ n) ∧
        (lam ≠ 0 → ∀ {p : ℕ}, ContinuousLinearMap.HasAscent C lam p →
          ∃ C_p > 0, ∀ n : ℕ, 1 ≤ n →
            ‖lam - lam_n n‖ ≤ C_p * (q ^ ((1 : ℝ) / (p : ℝ))) ^ n)) ∧
    EdmdRieszVecApprox C M (fun n ↦ q ^ n) := by
  intro C M
  have hC_comp : IsCompactOperator C := isCompactOperator_koopmanOp hτ hr₂ hr₁
  let A : ℕ → AnnulusDualHardySpace r →L[ℂ] AnnulusDualHardySpace r :=
    fun j ↦ edmdApproxOp hr0 τ (m (j + 1)) α (j + 1)
  have hA_lim : Tendsto (fun j ↦ ‖A j - C‖) atTop (𝓝 0) := by
    have hlim_rhs : Tendsto (fun j : ℕ ↦ K * q ^ (j + 1)) atTop (𝓝 (K * 0)) :=
      tendsto_const_nhds.mul
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).comp (tendsto_add_atTop_nat 1))
    rw [mul_zero] at hlim_rhs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun j ↦ ?_)
    rw [norm_sub_rev]
    exact hnorm (j + 1) (by omega)
  have hM_col : ∀ n : ℕ, 1 ≤ n → M n = collocationMatrix τ (m n) α n := fun n hn ↦
    edmdMatrix_eq_collocationMatrix τ (m n) α n (by have := hm2n n hn; omega) hn
      (by have := hm2n n hn; omega)
  refine ⟨?_, ?_, ?_⟩
  · intro lam_n μ hmem hlim
    refine ContinuousLinearMap.mem_spectrum_of_tendsto_of_tendsto_norm hA_lim
      (fun j ↦ ?_) (hlim.comp (tendsto_add_atTop_nat 1))
    have hj := hmem (j + 1) (by omega)
    rw [hM_col (j + 1) (by omega)] at hj
    change lam_n (j + 1) ∈ spectrum ℂ (edmdApproxOp hr0 τ (m (j + 1)) α (j + 1))
    rw [spectrum_edmdApproxOp_eq hr0]
    exact Set.mem_insert_of_mem 0 hj
  · intro lam hlam
    by_cases hlam0 : lam = 0
    · subst hlam0
      obtain ⟨C₀, q_rate, lam_n, hC₀, hqr0, hqr1, hmem, hlim, hbd⟩ :=
        exists_tendsto_zero_mem_spectrum_edmdMatrix_le hτ hr₂ hr₁ hr0 m hm2n α hK0 hq0 hq1 hnorm
      exact ⟨C₀, q_rate, lam_n, hC₀, hqr0, hqr1, hmem, hlim, hbd,
        fun h0 ↦ False.elim (h0 rfl)⟩
    · obtain ⟨p, hp1, hasc⟩ := exists_hasAscent_koopmanOp hτ hr₂ hr₁ hlam hlam0
      obtain ⟨C₁, μ, hC₁, hμ_mem, hμ_lim, hμ_ev⟩ :=
        ContinuousLinearMap.exists_tendsto_mem_spectrum_norm_sub_le_of_hasAscent_of_tendsto_norm
          hC_comp hA_lim hlam0 hlam hasc
      have hμ_ne_ev : ∀ᶠ j in atTop, μ j ≠ 0 :=
        hμ_lim.eventually (isOpen_ne.mem_nhds hlam0)
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hμ_ne_ev.and hμ_ev)
      choose ν₀ hν₀ _ using fun n : ℕ ↦ exists_default_mem_spectrum_edmdMatrix τ (m (n + 1)) α
        (by omega : 1 ≤ n + 1)
      let lam_n : ℕ → ℂ := fun n ↦ match n with
        | 0 => 0
        | j + 1 => if N ≤ j then μ j else ν₀ j
      have hlam_mem : ∀ n : ℕ, 1 ≤ n → lam_n n ∈ spectrum ℂ (M n) := fun n hn ↦ by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        dsimp only [lam_n]
        split_ifs with hjN
        · rw [hM_col (j + 1) (by omega)]
          have hj_spec := hμ_mem j
          rw [spectrum_edmdApproxOp_eq hr0] at hj_spec
          exact hj_spec.resolve_left (hN j hjN).1
        · exact hν₀ j
      have hlam_lim : Tendsto lam_n atTop (𝓝 lam) := by
        rw [tendsto_atTop_nhds]
        intro U hU hlamU
        obtain ⟨J, hJ⟩ := tendsto_atTop_nhds.mp hμ_lim U hU hlamU
        refine ⟨max N J + 1, fun n hn ↦ ?_⟩
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        have hjN : N ≤ j := by omega
        have hjJ : J ≤ j := by omega
        dsimp only [lam_n]
        rw [ite_eq_left_iff.mpr fun h ↦ (h hjN).elim]
        exact hJ j hjJ
      have hasymp : lam ≠ 0 → ∀ {p' : ℕ}, ContinuousLinearMap.HasAscent C lam p' →
          ∃ C_p > 0, ∀ n : ℕ, 1 ≤ n →
            ‖lam - lam_n n‖ ≤ C_p * (q ^ ((1 : ℝ) / (p' : ℝ))) ^ n := by
        intro _ p' hasc'
        have hp'1 : 1 ≤ p' := by
          have := hasc.unique hasc'
          omega
        let q_p : ℝ := q ^ ((1 : ℝ) / (p' : ℝ))
        have hqp0 : 0 < q_p := Real.rpow_pos_of_pos hq0 _
        have hqp1 : q_p < 1 := Real.rpow_lt_one hq0.le hq1 (by positivity)
        have htail : ∃ N_tail : ℕ, ∀ n : ℕ, N_tail + 1 ≤ n →
            ‖lam - lam_n n‖ ≤ (C₁ * K ^ ((1 : ℝ) / (p' : ℝ))) * q_p ^ n := by
          have hp_eq : p' = p := (hasc.unique hasc').symm
          subst hp_eq
          refine ⟨N, fun n hn ↦ ?_⟩
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
          have hjN : N ≤ j := by omega
          dsimp only [lam_n]
          rw [ite_eq_left_iff.mpr fun h ↦ (h hjN).elim]
          have h1 := (hN j hjN).2
          have h2 : ‖C - A j‖ ≤ K * q ^ (j + 1) := hnorm (j + 1) (by omega)
          have h3 : (‖C - A j‖) ^ ((1 : ℝ) / (p' : ℝ)) ≤
              K ^ ((1 : ℝ) / (p' : ℝ)) * q_p ^ (j + 1) := by
            calc (‖C - A j‖) ^ ((1 : ℝ) / (p' : ℝ))
                ≤ (K * q ^ (j + 1)) ^ ((1 : ℝ) / (p' : ℝ)) :=
                  Real.rpow_le_rpow (norm_nonneg _) h2 (by positivity)
              _ = K ^ ((1 : ℝ) / (p' : ℝ)) * (q ^ (j + 1)) ^ ((1 : ℝ) / (p' : ℝ)) :=
                  Real.mul_rpow hK0.le (pow_nonneg hq0.le _)
              _ = K ^ ((1 : ℝ) / (p' : ℝ)) * q_p ^ (j + 1) := by
                  dsimp only [q_p]
                  rw [← Real.rpow_natCast q, ← Real.rpow_natCast (q ^ _),
                    ← Real.rpow_mul hq0.le, ← Real.rpow_mul hq0.le]
                  congr 1; congr 1; ring
          calc ‖lam - μ j‖ ≤ C₁ * (‖C - A j‖) ^ ((1 : ℝ) / (p' : ℝ)) := h1
            _ ≤ C₁ * (K ^ ((1 : ℝ) / (p' : ℝ)) * q_p ^ (j + 1)) :=
                mul_le_mul_of_nonneg_left h3 hC₁.le
            _ = (C₁ * K ^ ((1 : ℝ) / (p' : ℝ))) * q_p ^ (j + 1) := by ring
        obtain ⟨N_tail, htail_bd⟩ := htail
        let C_tail : ℝ := C₁ * K ^ ((1 : ℝ) / (p' : ℝ))
        have hC_tail_pos : 0 < C_tail := mul_pos hC₁ (Real.rpow_pos_of_pos hK0 _)
        let C_init : ℝ := ∑ i ∈ Finset.range (N_tail + 1), ‖lam - lam_n (i + 1)‖ / q_p ^ (i + 1)
        refine ⟨C_tail + C_init, add_pos_of_pos_of_nonneg hC_tail_pos
          (Finset.sum_nonneg fun _ _ ↦ by positivity), fun n hn ↦ ?_⟩
        by_cases hntail : N_tail + 1 ≤ n
        · exact (htail_bd n hntail).trans
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
              (Finset.sum_nonneg fun _ _ ↦ by positivity)) (pow_nonneg hqp0.le _))
        · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
          have hi_mem : i ∈ Finset.range (N_tail + 1) := Finset.mem_range.mpr (by omega)
          have hterm : ‖lam - lam_n (i + 1)‖ / q_p ^ (i + 1) ≤ C_init :=
            Finset.single_le_sum (f := fun j ↦ ‖lam - lam_n (j + 1)‖ / q_p ^ (j + 1))
              (fun _ _ ↦ by positivity) hi_mem
          have hle_init : ‖lam - lam_n (i + 1)‖ ≤ C_init * q_p ^ (i + 1) :=
            (div_le_iff₀ (pow_pos hqp0 _)).mp hterm
          exact hle_init.trans (mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_left hC_tail_pos.le) (pow_nonneg hqp0.le _))
      obtain ⟨C_p, hCp_pos, hCp_bd⟩ := hasymp hlam0 hasc
      exact ⟨C_p, q ^ ((1 : ℝ) / (p : ℝ)), lam_n, hCp_pos,
        Real.rpow_pos_of_pos hq0 _, Real.rpow_lt_one hq0.le hq1 (by positivity),
        hlam_mem, hlam_lim, hCp_bd, hasymp⟩
  · intro lam hlam hlam0 lam_n _ hlim k ξ_n hker hnorm_ξ
    have hh_norm : ∀ n : ℕ, 1 ≤ n → ‖laurentLiftOp r n (ξ_n n)‖ = 1 := fun n hn ↦ by
      have hsq : ‖laurentLiftOp r n (ξ_n n)‖ ^ 2 = 1 :=
        (norm_sq_laurentLiftOp hr0 n (ξ_n n)).trans (hnorm_ξ n hn)
      nlinarith [norm_nonneg (laurentLiftOp r n (ξ_n n))]
    refine ⟨hh_norm, ?_⟩
    obtain ⟨r_ball, hr_ball, C₁, hC₁, hev⟩ :=
      ContinuousLinearMap.exists_norm_pointRieszProjection_sub_le_of_mem_iteratedKernel
        hC_comp hA_lim hlam0 hlam
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds lam hr_ball))
    let N := max (N₁ + 1) N₂
    let P₀ := (C.toLinearMap.toPMap ⊤).pointRieszProjection lam
    let C_init : ℝ := ∑ i ∈ Finset.range N,
      ‖P₀ (laurentLiftOp r (i + 1) (ξ_n (i + 1))) - laurentLiftOp r (i + 1) (ξ_n (i + 1))‖ /
        q ^ (i + 1)
    refine ⟨C₁ * K + C_init, add_pos_of_pos_of_nonneg (mul_pos hC₁ hK0)
      (Finset.sum_nonneg fun _ _ ↦ by positivity), fun n hn ↦ ?_⟩
    by_cases hnN : N ≤ n
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hj1 : N₁ ≤ j := by omega
      have hj2 : N₂ ≤ j + 1 := by omega
      have hker_col : ξ_n (j + 1) ∈
          LinearMap.ker ((Matrix.toLin' (lam_n (j + 1) • 1 -
            (collocationMatrix τ (m (j + 1)) α (j + 1))ᵀ)) ^ (k (j + 1))) := by
        have hk := hker (j + 1) (by omega)
        rwa [hM_col (j + 1) (by omega)] at hk
      have hker_op : laurentLiftOp r (j + 1) (ξ_n (j + 1)) ∈
          ContinuousLinearMap.iteratedKernel (A j) (lam_n (j + 1)) (k (j + 1)) :=
        (laurentLiftOp_mem_iteratedKernel_iff hr0 τ (m (j + 1)) α (j + 1)
          (lam_n (j + 1)) (k (j + 1)) (ξ_n (j + 1))).mpr hker_col
      have h1 := hN₁ j hj1 (lam_n (j + 1)) (k (j + 1)) (laurentLiftOp r (j + 1) (ξ_n (j + 1)))
        (hN₂ (j + 1) hj2) hker_op
      rw [hh_norm (j + 1) (by omega), mul_one] at h1
      have h2 := hnorm (j + 1) (by omega)
      calc ‖P₀ (laurentLiftOp r (j + 1) (ξ_n (j + 1))) - laurentLiftOp r (j + 1) (ξ_n (j + 1))‖
          ≤ C₁ * ‖C - A j‖ := h1
        _ ≤ C₁ * (K * q ^ (j + 1)) := mul_le_mul_of_nonneg_left h2 hC₁.le
        _ = (C₁ * K) * q ^ (j + 1) := by ring
        _ ≤ (C₁ * K + C_init) * q ^ (j + 1) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
              (Finset.sum_nonneg fun _ _ ↦ by positivity)) (pow_nonneg hq0.le _)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hi_mem : i ∈ Finset.range N := Finset.mem_range.mpr (by omega)
      have hterm :
          ‖P₀ (laurentLiftOp r (i + 1) (ξ_n (i + 1))) - laurentLiftOp r (i + 1) (ξ_n (i + 1))‖ /
            q ^ (i + 1) ≤ C_init :=
        Finset.single_le_sum
          (f := fun j ↦
            ‖P₀ (laurentLiftOp r (j + 1) (ξ_n (j + 1))) - laurentLiftOp r (j + 1) (ξ_n (j + 1))‖ /
              q ^ (j + 1))
          (fun _ _ ↦ by positivity) hi_mem
      have hle_init :
          ‖P₀ (laurentLiftOp r (i + 1) (ξ_n (i + 1))) - laurentLiftOp r (i + 1) (ξ_n (i + 1))‖ ≤
            C_init * q ^ (i + 1) :=
        (div_le_iff₀ (pow_pos hq0 _)).mp hterm
      exact hle_init.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (mul_pos hC₁ hK0).le) (pow_nonneg hq0.le _))

/-- **Theorem (`\label{thm:main2}` in `mistwon_final.tex`, lines 845--902)**:
For a nonvanishing holomorphically $(r_2, r_3)$-expansive map $\tau$ on $A_{r_1}$ and
$r = \sqrt{r_1 r_2}$, $C_\tau$ is Hilbert--Schmidt and compact with discrete spectrum accumulating
only at $0$ and nonzero spectral values being eigenvalues of finite algebraic multiplicity.
Moreover, if $m(n) \ge \frac{\log(r_2 r_3)}{\log r_1} n$ for all $n \ge 1$, then:
- **(a)** Every convergent sequence $\lambda_n \in \mathrm{spec}(M_n)$ has limit in
  $\mathrm{spec}(C_\tau)$.
- **(b)** Every $\lambda \in \mathrm{spec}(C_\tau)$ is the limit of a sequence
  $\lambda_n \in \mathrm{spec}(M_n)$, with quantitative rate
  $\|\lambda - \lambda_n\| \le C_p (r_2 / r_1)^{n / (2p)}$ (and hence also
  $\le C_p (r_1 / r_2)^{n / (2p)}$) whenever $\lambda \ne 0$ has ascent $p$.
- **(c)** Normalized generalized eigenvectors $\xi_n$ of $M_n^T$ lift to Laurent polynomials $h_n$
  with $\|h_n\| = 1$ and $\|\mathcal{P} h_n - h_n\| \le C_{\mathrm{vec}} (r_2 / r_1)^{n / 2}$. -/
theorem thm_main2_holomorphic_expansive {τ : ℂ → ℂ} {r r₁ r₂ r₃ : ℝ}
    (hτ : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃)
    (hr : r = Real.sqrt (r₁ * r₂)) (hr₂ : r₂ < r) (hr₁ : r < r₁) (hr0 : 0 < r)
    (m : ℕ → ℕ)
    (hm_log : ∀ n : ℕ, 1 ≤ n → (Real.log (r₂ * r₃) / Real.log r₁) * (n : ℝ) ≤ (m n : ℝ))
    (α : ℝ) :
    let C := koopmanOp hτ hr₂ hr₁
    let M := fun n ↦ edmdMatrix τ (m n) α n
    C.hilbertSchmidtEnergy (AnnulusDualHardySpace.onb hr0) ≠ ⊤ ∧
    IsCompactOperator C ∧
    ((spectrum ℂ C).Finite ∨
      ∃ s : ℕ → ℂ, Tendsto s atTop (𝓝 0) ∧ spectrum ℂ C = insert 0 (Set.range s)) ∧
    (∀ μ ∈ spectrum ℂ C, μ ≠ 0 →
      Module.End.HasEigenvalue (C : AnnulusDualHardySpace r →ₗ[ℂ] AnnulusDualHardySpace r) μ ∧
      ∃ p : ℕ, 1 ≤ p ∧ ContinuousLinearMap.HasAscent C μ p ∧
        FiniteDimensional ℂ (ContinuousLinearMap.generalizedEigenspace C μ p) ∧
        1 ≤ ContinuousLinearMap.algebraicMultiplicity C μ p) ∧
    EdmdSpectrumLimitSubset C M ∧
    (∀ lam ∈ spectrum ℂ C,
      ∃ lam_n : ℕ → ℂ,
        (∀ n : ℕ, 1 ≤ n → lam_n n ∈ spectrum ℂ (M n)) ∧
        Tendsto lam_n atTop (𝓝 lam) ∧
        (lam ≠ 0 → ∀ {p : ℕ}, ContinuousLinearMap.HasAscent C lam p →
          ∃ C_p > 0, ∀ n : ℕ, 1 ≤ n →
            ‖lam - lam_n n‖ ≤ C_p * (r₂ / r₁) ^ ((n : ℝ) / (2 * (p : ℝ))) ∧
            ‖lam - lam_n n‖ ≤ C_p * (r₁ / r₂) ^ ((n : ℝ) / (2 * (p : ℝ))))) ∧
    EdmdRieszVecApprox C M (fun n ↦ (r₂ / r₁) ^ ((n : ℝ) / 2)) := by
  intro C M
  have hr₃0 : 0 < r₃ := hτ.expansive.hr₃_pos
  have hr₃₂ : r₃ < r₂ := hτ.expansive.hr₃₂
  have hr₂₁ : r₂ < r₁ := hτ.expansive.hr₂₁
  have hr₁1 : r₁ < 1 := hτ.expansive.hr₁_lt
  have hr₂0 : 0 < r₂ := hr₃0.trans hr₃₂
  have hr₁0 : 0 < r₁ := hr₂0.trans hr₂₁
  let q : ℝ := Real.sqrt (r₂ / r₁)
  have hq0 : 0 < q := Real.sqrt_pos.mpr (div_pos hr₂0 hr₁0)
  have hq1 : q < 1 :=
    (Real.sqrt_lt' one_pos).mpr (by rw [one_pow]; exact (div_lt_one hr₁0).mpr hr₂₁)
  obtain ⟨hc, K, hK0, hopt⟩ := edmd_hilbertSchmidtNorm_convergence_optimal hτ hr hr₂ hr₁ hr0
  have hm2n : ∀ n : ℕ, 1 ≤ n → 2 * n ≤ m n := fun n hn ↦
    two_mul_le_of_log_ratio_le hr₃0 hr₃₂ hr₂₁ hr₁1 (hm_log n hn)
  have hnorm : ∀ n : ℕ, 1 ≤ n → ‖C - edmdApproxOp hr0 τ (m n) α n‖ ≤ K * q ^ n := fun n hn ↦
    (hopt (m n) n hn (hm_log n hn) α).2
  obtain ⟨ha, hb, hc_vec⟩ :=
    spectral_convergence_of_exp_norm_rate hτ hr₂ hr₁ hr0 m hm2n α hK0 hq0 hq1 hnorm
  have hq_rpow : ∀ (n : ℕ) (x : ℝ), (q ^ x) ^ n = (r₂ / r₁) ^ ((n : ℝ) * x / 2) := fun n x ↦ by
    dsimp only [q]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (div_nonneg hr₂0.le hr₁0.le), ← Real.rpow_natCast,
      ← Real.rpow_mul (div_nonneg hr₂0.le hr₁0.le)]
    congr 1
    ring
  refine ⟨hilbertSchmidtEnergy_koopmanOp_ne_top hτ hr₂ hr₁ hr0, hc,
    spectrum_koopmanOp_finite_or_tendsto hτ hr₂ hr₁,
    fun μ hμ_spec hμ ↦ finite_algebraicMultiplicity_koopmanOp hτ hr₂ hr₁ hμ_spec hμ,
    ha, ?_, ?_⟩
  · intro lam hlam
    obtain ⟨_, _, lam_n, _, _, _, hmem, hlim, _, hasymp⟩ := hb lam hlam
    refine ⟨lam_n, hmem, hlim, fun hlam0 {p} hasc ↦ ?_⟩
    obtain ⟨C_p, hCp, hCp_bd⟩ := hasymp hlam0 hasc
    refine ⟨C_p, hCp, fun n hn ↦ ?_⟩
    have h1 : ‖lam - lam_n n‖ ≤ C_p * (r₂ / r₁) ^ ((n : ℝ) / (2 * (p : ℝ))) := by
      have hraw := hCp_bd n hn
      rw [hq_rpow n ((1 : ℝ) / (p : ℝ)),
        show (n : ℝ) * ((1 : ℝ) / (p : ℝ)) / 2 = (n : ℝ) / (2 * (p : ℝ)) by ring] at hraw
      exact hraw
    have h2 : (r₂ / r₁) ^ ((n : ℝ) / (2 * (p : ℝ))) ≤
        (r₁ / r₂) ^ ((n : ℝ) / (2 * (p : ℝ))) := by
      refine Real.rpow_le_rpow (div_nonneg hr₂0.le hr₁0.le) ?_ (by positivity)
      have hlt1 : r₂ / r₁ ≤ 1 := ((div_lt_one hr₁0).mpr hr₂₁).le
      have hgt1 : 1 ≤ r₁ / r₂ := ((one_lt_div hr₂0).mpr hr₂₁).le
      exact hlt1.trans hgt1
    exact ⟨h1, h1.trans (mul_le_mul_of_nonneg_left h2 hCp.le)⟩
  · intro lam hlam hlam0 lam_n hmem hlim k ξ_n hker hnorm_ξ
    obtain ⟨hh_norm, C_vec, hC_vec, hvec_bd⟩ :=
      hc_vec hlam hlam0 lam_n hmem hlim k ξ_n hker hnorm_ξ
    refine ⟨hh_norm, C_vec, hC_vec, fun n hn ↦ ?_⟩
    have h1 := hvec_bd n hn
    dsimp only at h1 ⊢
    have hqn : q ^ n = (r₂ / r₁) ^ ((n : ℝ) / 2) := by
      simpa using hq_rpow n 1
    rwa [hqn] at h1

end ExponentialSpectralConvergence

/-! ### 3. Analytic Expanding Circle Maps (`thm:main3` & `thm:intro`) -/

section AnalyticExpandingCircleMaps

/-- For an analytic expanding circle map `τ` and any `δ > 1 + circleDerivModMax τ`, there exist
radii `0 < r₃ < r₂ < r < r₁ < 1` and constants `c > 0`, `K > 0` such that `τ` is nonvanishing
holomorphically `(r₂, r₃)`-expansive on `A_{r₁}`, `C_τ` is Hilbert--Schmidt on `H^2(A_r^c)`, and
`‖C_τ - C_{τ; m, n}‖ ≤ ‖C_τ - C_{τ; m, n}‖_{S^2} ≤ K * Real.exp (-c * n)` whenever `1 ≤ n` and
`δ * n ≤ m`. -/
theorem exists_expansive_radii_of_circleDerivMax_lt {τ : ℂ → ℂ} (hτ : IsExpandingCircleMap τ)
    {δ : ℝ} (hδ : 1 + circleDerivModMax τ < δ) :
    ∃ (r₁ r₂ r₃ r : ℝ) (hr₂ : r₂ < r) (hr₁ : r < r₁) (hr0 : 0 < r) (_ : r < 1)
      (hτ_exp : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃) (c K : ℝ),
      0 < c ∧ 0 < K ∧
      (koopmanOp hτ_exp hr₂ hr₁).hilbertSchmidtEnergy (AnnulusDualHardySpace.onb hr0) ≠ ⊤ ∧
      IsCompactOperator (koopmanOp hτ_exp hr₂ hr₁) ∧
      ∀ (m n : ℕ), 1 ≤ n → δ * (n : ℝ) ≤ (m : ℝ) → ∀ α : ℝ,
        2 * n ≤ m ∧
        (koopmanOp hτ_exp hr₂ hr₁ - edmdApproxOp hr0 τ m α n).hilbertSchmidtNorm ≤
          K * Real.exp (-c * (n : ℝ)) ∧
        ‖koopmanOp hτ_exp hr₂ hr₁ - edmdApproxOp hr0 τ m α n‖ ≤
          K * Real.exp (-c * (n : ℝ)) := by
  obtain ⟨r_tilde, ⟨hrt_pos, hrt_lt1⟩, r₂_fn, r₃_fn, _, _, hbd, _, hlim3⟩ :=
    exists_radii_of_isExpandingCircleMap hτ
  have hev_r₁ : ∀ᶠ r₁ in 𝓝[<] 1,
      r₁ ∈ Set.Ioo r_tilde 1 ∧ Real.log (r₃_fn r₁) / Real.log r₁ < δ - 1 :=
    Filter.Eventually.and (Ioo_mem_nhdsLT hrt_lt1)
      (hlim3.eventually (Iio_mem_nhds (by linarith : circleDerivModMax τ < δ - 1)))
  obtain ⟨r₁, hr₁_mem, hlog₃_lt⟩ := hev_r₁.exists
  obtain ⟨hr₃0, hr₃₂, hr₂₁, hr₁1, _, _, hτ_exp⟩ := hbd r₁ hr₁_mem
  let r₂ := r₂_fn r₁
  let r₃ := r₃_fn r₁
  have hr₂0 : 0 < r₂ := hr₃0.trans hr₃₂
  have hr₁0 : 0 < r₁ := hr₂0.trans hr₂₁
  have hlog₁_neg : Real.log r₁ < 0 := Real.log_neg hr₁0 hr₁1
  let ε : ℝ := (δ - (1 + Real.log r₃ / Real.log r₁)) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hlog₂_lt : Real.log r₂ < Real.log r₁ := Real.log_lt_log hr₂0 hr₂₁
  have heps_lt : (1 + ε) * Real.log r₁ < Real.log r₁ := by nlinarith
  let L : ℝ := max (Real.log r₂) ((1 + ε) * Real.log r₁)
  have hL_lt : L < Real.log r₁ := max_lt hlog₂_lt heps_lt
  let r : ℝ := Real.exp ((L + Real.log r₁) / 2)
  have hr0 : 0 < r := Real.exp_pos _
  have hlog_r : Real.log r = (L + Real.log r₁) / 2 := Real.log_exp _
  have hr₂ : r₂ < r := by
    rw [← Real.log_lt_log_iff hr₂0 hr0, hlog_r]
    linarith [le_max_left (Real.log r₂) ((1 + ε) * Real.log r₁)]
  have hr₁ : r < r₁ := by
    rw [← Real.log_lt_log_iff hr0 hr₁0, hlog_r]
    linarith
  have hr_lt1 : r < 1 := hr₁.trans hr₁1
  have hlog_r_div : Real.log r / Real.log r₁ < 1 + ε := by
    rw [div_lt_iff_of_neg hlog₁_neg, hlog_r]
    linarith [le_max_right (Real.log r₂) ((1 + ε) * Real.log r₁)]
  let γ : ℝ := (δ - (Real.log r / Real.log r₁ + Real.log r₃ / Real.log r₁)) / 2
  have hγ_pos : 0 < γ := by dsimp only [γ, ε] at hlog_r_div ⊢; linarith
  let q_max : ℝ := max (max (r₂ / r) (r / r₁)) (r₁ ^ γ)
  have hq_max_pos : 0 < q_max :=
    lt_of_lt_of_le (div_pos hr₂0 hr0) ((le_max_left _ _).trans (le_max_left _ _))
  have hq_max_lt1 : q_max < 1 :=
    max_lt (max_lt ((div_lt_one hr0).mpr hr₂) ((div_lt_one hr₁0).mpr hr₁))
      (Real.rpow_lt_one hr₁0.le hr₁1 hγ_pos)
  let c : ℝ := -Real.log q_max
  have hc_pos : 0 < c := neg_pos.mpr (Real.log_neg hq_max_pos hq_max_lt1)
  have hexp_c : Real.exp (-c) = q_max := by
    dsimp only [c]
    rw [neg_neg, Real.exp_log hq_max_pos]
  obtain ⟨hc_op, K₁, K₂, hK₁, hK₂, happrox⟩ :=
    exists_hilbertSchmidtNorm_koopmanOp_sub_edmdApproxOp_le hτ_exp hr₂ hr₁ hr0
  refine ⟨r₁, r₂, r₃, r, hr₂, hr₁, hr0, hr_lt1, hτ_exp, c, K₁ + K₂, hc_pos, add_pos hK₁ hK₂,
    hilbertSchmidtEnergy_koopmanOp_ne_top hτ_exp hr₂ hr₁ hr0, hc_op, ?_⟩
  intro m n hn hmδ α
  have h2_lt_δ : (2 : ℝ) < δ := by
    linarith [one_lt_circleDerivModMin hτ, circleDerivModMin_le_circleDerivModMax hτ]
  have hm2n : 2 * n ≤ m := by
    have h1 : (2 : ℝ) * (n : ℝ) < δ * (n : ℝ) :=
      mul_lt_mul_of_pos_right h2_lt_δ (Nat.cast_pos.mpr hn)
    exact_mod_cast (h1.le.trans hmδ)
  have hm1 : 1 ≤ m := by omega
  obtain ⟨hhs, hop⟩ := happrox m n hm1 hn α
  have hquad_le : r₁ ^ m / (r * r₃) ^ n ≤ q_max ^ n := by
    have hγ_le : γ + Real.log r / Real.log r₁ + Real.log r₃ / Real.log r₁ ≤ δ := by
      dsimp only [ε] at hlog_r_div
      dsimp only [γ]
      linarith
    have hmul_le : (γ + Real.log r / Real.log r₁ + Real.log r₃ / Real.log r₁) * (n : ℝ) ≤
        (m : ℝ) :=
      (mul_le_mul_of_nonneg_right hγ_le (Nat.cast_nonneg n)).trans hmδ
    have hlog_mul : (m : ℝ) * Real.log r₁ ≤
        (n : ℝ) * (γ * Real.log r₁ + Real.log r + Real.log r₃) := by
      have h := mul_le_mul_of_nonpos_right hmul_le hlog₁_neg.le
      have hlhs : (γ + Real.log r / Real.log r₁ + Real.log r₃ / Real.log r₁) * (n : ℝ) *
          Real.log r₁ = (n : ℝ) * (γ * Real.log r₁ + Real.log r + Real.log r₃) := by
        field_simp [hlog₁_neg.ne]
      rwa [hlhs] at h
    have hexp_le : r₁ ^ m ≤ (r₁ ^ γ * (r * r₃)) ^ n := by
      have hpos_rhs : 0 < r₁ ^ γ * (r * r₃) :=
        mul_pos (Real.rpow_pos_of_pos hr₁0 _) (mul_pos hr0 hr₃0)
      rw [← Real.rpow_natCast r₁ m, ← Real.rpow_natCast (r₁ ^ γ * (r * r₃)) n,
        Real.rpow_def_of_pos hr₁0, Real.rpow_def_of_pos hpos_rhs]
      refine Real.exp_le_exp.mpr ?_
      have hlog_rhs : Real.log (r₁ ^ γ * (r * r₃)) =
          γ * Real.log r₁ + Real.log r + Real.log r₃ := by
        rw [Real.log_mul (Real.rpow_pos_of_pos hr₁0 _).ne' (mul_pos hr0 hr₃0).ne',
          Real.log_rpow hr₁0, Real.log_mul hr0.ne' hr₃0.ne', add_assoc]
      rw [hlog_rhs]
      simpa only [mul_comm] using hlog_mul
    have hden_pos : 0 < (r * r₃) ^ n := pow_pos (mul_pos hr0 hr₃0) n
    calc r₁ ^ m / (r * r₃) ^ n
        ≤ (r₁ ^ γ * (r * r₃)) ^ n / (r * r₃) ^ n := div_le_div_of_nonneg_right hexp_le hden_pos.le
      _ = (r₁ ^ γ) ^ n := by
          rw [mul_pow, mul_div_cancel_right₀ _ hden_pos.ne']
      _ ≤ q_max ^ n := pow_le_pow_left₀ (Real.rpow_nonneg hr₁0.le _) (le_max_right _ _) n
  have hgal_le : (max (r₂ / r) (r / r₁)) ^ n ≤ q_max ^ n :=
    pow_le_pow_left₀ (le_trans (div_nonneg hr₂0.le hr0.le) (le_max_left _ _))
      ((le_max_left _ _)) n
  have hcomb : K₁ * (max (r₂ / r) (r / r₁)) ^ n + K₂ * (r₁ ^ m / (r * r₃) ^ n) ≤
      (K₁ + K₂) * Real.exp (-c * (n : ℝ)) := by
    have hexp_n : Real.exp (-c * (n : ℝ)) = q_max ^ n := by
      rw [show -c * (n : ℝ) = (n : ℝ) * (-c) by ring, Real.exp_nat_mul, hexp_c]
    rw [hexp_n, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hgal_le hK₁.le)
      (mul_le_mul_of_nonneg_left hquad_le hK₂.le)
  exact ⟨hm2n, hhs.trans hcomb, hop.trans hcomb⟩

/-- **Theorem (`\label{thm:main3}` in `mistwon_final.tex`, lines 907--954)**:
For an analytic expanding circle map $\tau$ and any $\delta > 1 + \tau'_{\max}$, there exists
$r \in (0, 1)$ (and $0 < r_3 < r_2 < r < r_1 < 1$) such that $C_\tau$ is Hilbert--Schmidt and
compact on $H^2(A_r^c)$, and whenever $m(n) \ge \delta n$ for all $n \ge 1$:
- **(a)** Any convergent sequence $\lambda_n \in \mathrm{spec}(M_n)$ converges to a point of
  $\mathrm{spec}(C_\tau)$.
- **(b)** For every $\lambda \in \mathrm{spec}(C_\tau)$ (including $\lambda = 0$), there exist
  $\lambda_n \in \mathrm{spec}(M_n)$ and $a > 0$ with
  $\|\lambda - \lambda_n\| \le C_{\mathrm{rate}} e^{-a n}$.
- **(c)** Normalized generalized eigenvectors $\xi_n$ of $M_n^T$ lift to Laurent polynomials $h_n$
  with $\|h_n\| = 1$ and $\|\mathcal{P} h_n - h_n\| \le C_{\mathrm{vec}} e^{-b n}$ for some $b > 0$.
-/
theorem thm_main3_analytic_expanding_circle {τ : ℂ → ℂ} (hτ : IsExpandingCircleMap τ)
    {δ : ℝ} (hδ : 1 + circleDerivModMax τ < δ) :
    ∃ (r : ℝ) (hr_mem : r ∈ Set.Ioo (0 : ℝ) 1) (r₁ r₂ r₃ : ℝ)
      (hr₂ : r₂ < r) (hr₁ : r < r₁)
      (hτ_exp : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃),
      let C := koopmanOp hτ_exp hr₂ hr₁
      C.hilbertSchmidtEnergy (AnnulusDualHardySpace.onb hr_mem.1) ≠ ⊤ ∧
      IsCompactOperator C ∧
      ∀ (m : ℕ → ℕ), (∀ n : ℕ, 1 ≤ n → δ * (n : ℝ) ≤ (m n : ℝ)) → ∀ α : ℝ,
        let M := fun n ↦ edmdMatrix τ (m n) α n
        EdmdSpectrumLimitSubset C M ∧
        (∀ lam ∈ spectrum ℂ C,
          ∃ (a C_rate : ℝ) (lam_n : ℕ → ℂ),
            0 < a ∧ 0 < C_rate ∧
            (∀ n : ℕ, 1 ≤ n → lam_n n ∈ spectrum ℂ (M n)) ∧
            Tendsto lam_n atTop (𝓝 lam) ∧
            ∀ n : ℕ, 1 ≤ n → ‖lam - lam_n n‖ ≤ C_rate * Real.exp (-a * (n : ℝ))) ∧
        ∃ b > 0, EdmdRieszVecApprox C M (fun n ↦ Real.exp (-b * (n : ℝ))) := by
  obtain ⟨r₁, r₂, r₃, r, hr₂, hr₁, hr0, hr_lt1, hτ_exp, c, K, hc0, hK0, hhs_ne, hc_op, hbd⟩ :=
    exists_expansive_radii_of_circleDerivMax_lt hτ hδ
  refine ⟨r, ⟨hr0, hr_lt1⟩, r₁, r₂, r₃, hr₂, hr₁, hτ_exp, hhs_ne, hc_op, fun m hmδ α ↦ ?_⟩
  let q : ℝ := Real.exp (-c)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc0)
  have hm2n : ∀ n : ℕ, 1 ≤ n → 2 * n ≤ m n := fun n hn ↦ (hbd (m n) n hn (hmδ n hn) α).1
  have hnorm : ∀ n : ℕ, 1 ≤ n →
      ‖koopmanOp hτ_exp hr₂ hr₁ - edmdApproxOp hr0 τ (m n) α n‖ ≤ K * q ^ n := fun n hn ↦ by
    have h1 := (hbd (m n) n hn (hmδ n hn) α).2.2
    have hexp_n : Real.exp (-c * (n : ℝ)) = q ^ n := by
      dsimp only [q]
      rw [show -c * (n : ℝ) = (n : ℝ) * (-c) by ring, Real.exp_nat_mul]
    rwa [hexp_n] at h1
  obtain ⟨ha, hb, hc_vec⟩ :=
    spectral_convergence_of_exp_norm_rate hτ_exp hr₂ hr₁ hr0 m hm2n α hK0 hq0 hq1 hnorm
  refine ⟨ha, ?_, c, hc0, fun hlam hlam0 lam_n hmem hlim k ξ_n hker hnorm_ξ ↦ ?_⟩
  · intro lam hlam
    obtain ⟨C_rate, q_rate, lam_n, hCr, hqr0, hqr1, hmem, hlim, hrate, _⟩ := hb lam hlam
    let a : ℝ := -Real.log q_rate
    have ha0 : 0 < a := neg_pos.mpr (Real.log_neg hqr0 hqr1)
    refine ⟨a, C_rate, lam_n, ha0, hCr, hmem, hlim, fun n hn ↦ ?_⟩
    have hexp_n : Real.exp (-a * (n : ℝ)) = q_rate ^ n := by
      dsimp only [a]
      rw [neg_neg, show Real.log q_rate * (n : ℝ) = (n : ℝ) * Real.log q_rate by ring,
        Real.exp_nat_mul, Real.exp_log hqr0]
    rw [hexp_n]
    exact hrate n hn
  · obtain ⟨hh_norm, C_vec, hC_vec, hvec_bd⟩ :=
      hc_vec hlam hlam0 lam_n hmem hlim k ξ_n hker hnorm_ξ
    refine ⟨hh_norm, C_vec, hC_vec, fun n hn ↦ ?_⟩
    dsimp only
    have hexp_n : Real.exp (-c * (n : ℝ)) = q ^ n := by
      dsimp only [q]
      rw [show -c * (n : ℝ) = (n : ℝ) * (-c) by ring, Real.exp_nat_mul]
    rw [hexp_n]
    exact hvec_bd n hn

/-- **Introductory Main Theorem (`\label{thm:intro}` in `mistwon_final.tex`, lines 283--320)**:
For any analytic expanding circle map $\tau$:
1. There exists $r \in (0, 1)$ such that $C_\tau$ on $H^2(A_r^c)$ (agreeing with
   $f \mapsto f \circ \tau$ on Laurent polynomials) is compact, its spectrum is either finite or
   $\{0\}$ together with a sequence tending to $0$, and every nonzero spectral value is an
   eigenvalue of finite algebraic multiplicity.
2. Whenever $m(n) \ge (\tau'_{\min} + \tau'_{\max}) n$ for all $n \ge 1$, EDMD eigenvalues and
   generalized eigenvectors converge exponentially to those of $C_\tau$. -/
theorem thm_intro_expanding_circle {τ : ℂ → ℂ} (hτ : IsExpandingCircleMap τ) :
    ∃ (r : ℝ) (hr_mem : r ∈ Set.Ioo (0 : ℝ) 1) (r₁ r₂ r₃ : ℝ)
      (hr₂ : r₂ < r) (hr₁ : r < r₁)
      (hτ_exp : IsNonvanishingHolomorphicallyExpansive τ r₁ r₂ r₃),
      let C := koopmanOp hτ_exp hr₂ hr₁
      (∀ p : LaurentPolynomial ℂ,
        C (AnnulusDualHardySpace.ofLaurentPolynomial r p) =
          AnnulusDualHardySpace.ofCircleFun hr_mem.1 hr_mem.2.le
            (fun z ↦ ∑ k ∈ p.coeff.support, p.coeff k * τ z ^ k)
            (continuousOn_finsetSum _ fun k _ ↦
              continuousOn_const.mul (hτ_exp.continuousOn_sphere_zpow k))) ∧
      IsCompactOperator C ∧
      ((spectrum ℂ C).Finite ∨
        ∃ s : ℕ → ℂ, Tendsto s atTop (𝓝 0) ∧ spectrum ℂ C = insert 0 (Set.range s)) ∧
      (∀ μ ∈ spectrum ℂ C, μ ≠ 0 →
        Module.End.HasEigenvalue (C : AnnulusDualHardySpace r →ₗ[ℂ] AnnulusDualHardySpace r) μ ∧
        ∃ p : ℕ, 1 ≤ p ∧ ContinuousLinearMap.HasAscent C μ p ∧
          FiniteDimensional ℂ (ContinuousLinearMap.generalizedEigenspace C μ p) ∧
          1 ≤ ContinuousLinearMap.algebraicMultiplicity C μ p) ∧
      ∀ (m : ℕ → ℕ),
        (∀ n : ℕ, 1 ≤ n → (circleDerivModMin τ + circleDerivModMax τ) * (n : ℝ) ≤ (m n : ℝ)) →
        ∀ α : ℝ,
          let M := fun n ↦ edmdMatrix τ (m n) α n
          EdmdSpectrumLimitSubset C M ∧
          (∀ lam ∈ spectrum ℂ C,
            ∃ (a C_rate : ℝ) (lam_n : ℕ → ℂ),
              0 < a ∧ 0 < C_rate ∧
              (∀ n : ℕ, 1 ≤ n → lam_n n ∈ spectrum ℂ (M n)) ∧
              Tendsto lam_n atTop (𝓝 lam) ∧
              ∀ n : ℕ, 1 ≤ n → ‖lam - lam_n n‖ ≤ C_rate * Real.exp (-a * (n : ℝ))) ∧
          (∀ {lam : ℂ}, lam ∈ spectrum ℂ C → lam ≠ 0 →
            ∀ (lam_n : ℕ → ℂ),
              (∀ n : ℕ, 1 ≤ n → lam_n n ∈ spectrum ℂ (M n)) →
              Tendsto lam_n atTop (𝓝 lam) →
              ∀ (k : ℕ → ℕ) (ξ_n : (n : ℕ) → Finset.Ioo (-(n : ℤ)) (n : ℤ) → ℂ),
                (∀ n : ℕ, 1 ≤ n → ξ_n n ≠ 0) →
                (∀ n : ℕ, 1 ≤ n →
                  ξ_n n ∈ LinearMap.ker ((Matrix.toLin' (lam_n n • 1 - (M n)ᵀ)) ^ (k n))) →
                let h_n : ℕ → AnnulusDualHardySpace r := fun n ↦
                  (((‖laurentLiftOp r n (ξ_n n)‖ : ℝ) : ℂ)⁻¹) • laurentLiftOp r n (ξ_n n)
                (∀ n : ℕ, 1 ≤ n → ‖h_n n‖ = 1) ∧
                ∃ (b C_vec : ℝ), 0 < b ∧ 0 < C_vec ∧ ∀ n : ℕ, 1 ≤ n →
                  ‖(C.toLinearMap.toPMap ⊤).pointRieszProjection lam (h_n n) - h_n n‖ ≤
                    C_vec * Real.exp (-b * (n : ℝ))) := by
  have hδ : 1 + circleDerivModMax τ < circleDerivModMin τ + circleDerivModMax τ := by
    linarith [one_lt_circleDerivModMin hτ]
  obtain ⟨r, hr_mem, r₁, r₂, r₃, hr₂, hr₁, hτ_exp, _, hc_op, hmain3⟩ :=
    thm_main3_analytic_expanding_circle hτ hδ
  refine ⟨r, hr_mem, r₁, r₂, r₃, hr₂, hr₁, hτ_exp,
    fun p ↦ koopmanOp_ofLaurentPolynomial hτ_exp hr₂ hr₁ hr_mem.1 hr_mem.2.le p,
    hc_op, spectrum_koopmanOp_finite_or_tendsto hτ_exp hr₂ hr₁,
    fun μ hμ_spec hμ ↦ finite_algebraicMultiplicity_koopmanOp hτ_exp hr₂ hr₁ hμ_spec hμ,
    fun m hm α ↦ ?_⟩
  obtain ⟨ha, hb, b, hb0, hc_vec⟩ := hmain3 m hm α
  refine ⟨ha, hb, ?_⟩
  intro lam hlam hlam0 lam_n hmem hlim k ξ_n hξ_ne hker h_n
  let ξ_norm : (n : ℕ) → Finset.Ioo (-(n : ℤ)) (n : ℤ) → ℂ := fun n ↦
    (((‖laurentLiftOp r n (ξ_n n)‖ : ℝ) : ℂ)⁻¹) • ξ_n n
  have hlift_eq : ∀ n : ℕ, laurentLiftOp r n (ξ_norm n) = h_n n := fun n ↦ by
    dsimp only [ξ_norm, h_n]
    rw [map_smul]
  have hker_norm : ∀ n : ℕ, 1 ≤ n →
      ξ_norm n ∈
        LinearMap.ker ((Matrix.toLin' (lam_n n • 1 - (edmdMatrix τ (m n) α n)ᵀ)) ^ (k n)) :=
    fun n hn ↦ Submodule.smul_mem _ _ (hker n hn)
  have hnorm_sq : ∀ n : ℕ, 1 ≤ n →
      ∑ j : Finset.Ioo (-(n : ℤ)) (n : ℤ), ‖ξ_norm n j‖ ^ 2 * r ^ (2 * j.1.natAbs) = 1 :=
    fun n hn ↦ by
      rw [← norm_sq_laurentLiftOp hr_mem.1 n (ξ_norm n), hlift_eq n]
      dsimp only [h_n]
      have hne0 : ‖laurentLiftOp r n (ξ_n n)‖ ≠ 0 := by
        rw [norm_ne_zero_iff]
        intro h0
        exact hξ_ne n hn (laurentLiftOp_injective hr_mem.1 n (h0.trans (map_zero _).symm))
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ hne0, one_pow]
  obtain ⟨hh1, C_vec, hCv0, hvec_bd⟩ :=
    hc_vec hlam hlam0 lam_n hmem hlim k ξ_norm hker_norm hnorm_sq
  simp only [hlift_eq] at hh1 hvec_bd
  exact ⟨hh1, b, C_vec, hb0, hCv0, hvec_bd⟩

end AnalyticExpandingCircleMaps

/-! ### 4. Concrete Non-Degenerate Witness -/

section ConcreteWitnesses

/-- Non-degenerate spectral convergence witness for the doubling map $\tau(z) = z^2$:
verifies both `thm_intro_expanding_circle` and the optimal-radius eigenvalue/eigenvector
convergence of `thm_main2_holomorphic_expansive` at $r = \sqrt{1/6}$ and $m(n) = 4 n$. -/
theorem witness_sq_spectral_convergence :
    let hτ := witness_sq.2.2
    let r := Real.sqrt ((1 / 2 : ℝ) * (1 / 3))
    let hr₂ : (1 / 3 : ℝ) < r := r₂_lt_sqrt_mul_r₁ (by norm_num) (by norm_num)
    let hr₁ : r < 1 / 2 := sqrt_mul_r₁_lt_r₁ (by norm_num) (by norm_num)
    let C := koopmanOp hτ hr₂ hr₁
    (0 : ℂ) ∈ spectrum ℂ C ∧
      ((spectrum ℂ C).Finite ∨
        ∃ s : ℕ → ℂ, Tendsto s atTop (𝓝 0) ∧ spectrum ℂ C = insert 0 (Set.range s)) ∧
      ∃ lam_n : ℕ → ℂ,
        (∀ n : ℕ, 1 ≤ n → lam_n n ∈ spectrum ℂ (edmdMatrix (fun z : ℂ ↦ z ^ 2) (4 * n) 0 n)) ∧
        Tendsto lam_n atTop (𝓝 (1 : ℂ)) := by
  intro hτ r hr₂ hr₁ C
  have hr0 : 0 < r := zero_lt_sqrt_mul_r₁ (by norm_num) (by norm_num)
  have hlog_neg : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hlog_lt : 4 * Real.log (1 / 2 : ℝ) < Real.log ((1 / 3 : ℝ) * (1 / 5)) := by
    simpa [Real.log_pow] using Real.log_lt_log (by norm_num : (0 : ℝ) < (1 / 2 : ℝ) ^ 4)
      (by norm_num : (1 / 2 : ℝ) ^ 4 < (1 / 3 : ℝ) * (1 / 5))
  have hratio_lt : Real.log ((1 / 3 : ℝ) * (1 / 5)) / Real.log (1 / 2 : ℝ) < 4 :=
    (div_lt_iff_of_neg hlog_neg).mpr hlog_lt
  have hm_log : ∀ n : ℕ, 1 ≤ n →
      (Real.log ((1 / 3 : ℝ) * (1 / 5)) / Real.log (1 / 2 : ℝ)) * (n : ℝ) ≤ ((4 * n : ℕ) : ℝ) :=
    fun n _ ↦ by
      have h1 : (Real.log ((1 / 3 : ℝ) * (1 / 5)) / Real.log (1 / 2 : ℝ)) * (n : ℝ) ≤
          (4 : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hratio_lt.le (Nat.cast_nonneg n)
      exact h1.trans_eq (by push_cast; ring)
  obtain ⟨_, _, hspec, _, _, hb, _⟩ :=
    thm_main2_holomorphic_expansive hτ rfl hr₂ hr₁ hr0 (fun n ↦ 4 * n) hm_log 0
  have hC0 : C (AnnulusDualHardySpace.onb hr0 0) = AnnulusDualHardySpace.onb hr0 0 := by
    apply (AnnulusDualHardySpace.onb hr0).repr.injective
    ext l
    simp only [HilbertBasis.repr_apply_apply, C, inner_onb_koopmanOp_onb hτ hr₂ hr₁ hr0 l 0,
      AnnulusDualHardySpace.inner_onb_onb]
    rw [← circleLaurentCoeff_comp_zpow_eq_unitCircleMean]
    have hcoeff := TauCeti.circleLaurentCoeff_sub_zpow_smul (1 : ℂ) 0 zero_lt_one 0 l
    simp only [sub_zero, one_smul, zpow_zero] at hcoeff
    simp only [zpow_zero]
    rw [hcoeff]
    by_cases hl : l = 0
    · subst hl; simp
    · simp [hl]
  have heig : Module.End.HasEigenvalue
      ((koopmanOp hτ hr₂ hr₁ : AnnulusDualHardySpace r →L[ℂ] AnnulusDualHardySpace r) :
        AnnulusDualHardySpace r →ₗ[ℂ] AnnulusDualHardySpace r) 1 :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨by rw [Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe, hC0, one_smul],
        (AnnulusDualHardySpace.onb hr0).orthonormal.ne_zero 0⟩
  have h1_mem : (1 : ℂ) ∈ spectrum ℂ C :=
    ((isCompactOperator_koopmanOp hτ hr₂ hr₁).hasEigenvalue_iff_mem_spectrum one_ne_zero).mp heig
  obtain ⟨lam_n, hmem, hlim, _⟩ := hb 1 h1_mem
  exact ⟨zero_mem_spectrum_koopmanOp hτ hr₂ hr₁, hspec, lam_n, hmem, hlim⟩

end ConcreteWitnesses

end Papers.arxiv_2308_01467
