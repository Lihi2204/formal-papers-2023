module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Bryn Davies,
   Erik Orvehed Hiltunen, Ping Liu, "Stability of the non-Hermitian skin effect",
   arXiv:2308.06124 (v1), https://arxiv.org/abs/2308.06124. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.SubwavelengthAsymptotics
public import Papers.arxiv_2308_06124.UnperturbedSpectrum

/-!
# Gauge Capacitance Matrix Spectrum and Subwavelength Resonance Asymptotics (Theorem 2.1)

This module identifies the canonical gauge capacitance matrix `ODE.gaugeCapMat` with
`cornerPerturbedToeplitz N η α β η β`, proves Theorem 2.1(i) and Theorem 2.1(ii) unconditionally
from Section 2 of Ammari, Barandun, Davies, Hiltunen, and Liu (`arXiv:2308.06124v1`), and provides
standard-Lean-axioms counterexamples for the sign/indexing discrepancies in
`\label{eq: cap mat ESI}`, and `\label{lem:eigenvalues0}`.

## Main declarations

- `Papers.arxiv_2308_06124.gaugeCapMat_params_sum_zero`,
  `Papers.arxiv_2308_06124.gaugeCapMat_params_pos_and_ratio`,
  `Papers.arxiv_2308_06124.gauge_two_sqrt_eta_beta_eq`,
  `Papers.arxiv_2308_06124.gaugeCapMat_eq_cornerPerturbedToeplitz`: identification of
  `ODE.gaugeCapMat N γ ℓ s` with `T_N^{(η, β)}`.
- `Papers.arxiv_2308_06124.gaugeCapMat_charpoly`,
  `Papers.arxiv_2308_06124.gaugeCapMat_spectrum_and_eigenvectors`,
  `Papers.arxiv_2308_06124.gaugeCapMat_eigenvector_decay`: Theorem 2.1(i) establishing real
  eigenvalues `gaugeEig` and exponentially localized eigenvectors with
  `κ_k ≤ (1 + exp (γ ℓ / 2))^2` for all `γ ≠ 0`.
- `Papers.arxiv_2308_06124.gauge_subwavelength_asymptotic`,
  `Papers.arxiv_2308_06124.gauge_distinct_subwavelength_resonances`: Theorem 2.1(ii)
  unconditionally proving the subwavelength resonance expansions `ω_i = v_b √(δ λ_i) + O(δ)` and
  `u_i = ∑_j a_i^{(j)} V_j + O(√δ)` for `𝒞^{γ ρ_b}` at fixed wave speed `v` (and pairwise
  distinctness of all `N` resonance frequencies for small `δ > 0`) under standard Lean axioms via
  `ODE.subwavelengthGaugeAsymptotic`.
- `Papers.arxiv_2308_06124.errata_gauge_cos_counterexample`,
  `Papers.arxiv_2308_06124.errata_capmat_ell_counterexample`,
  `Papers.arxiv_2308_06124.errata_negative_eigenvector_counterexample`: explicit
  standard-Lean-axioms counterexamples documenting source discrepancies (see also
  `Papers.arxiv_2308_06124.SubwavelengthErrata`).

## Source correspondence

- `\label{eq: cap mat ESI}`, `\label{thm:gauge}`(i)–(ii): `gaugeCapMat_eq_cornerPerturbedToeplitz`,
  `gaugeCapMat_spectrum_and_eigenvectors`, `gauge_subwavelength_asymptotic`,
  `gauge_distinct_subwavelength_resonances`.
- `\label{eq: decay for eigemodes}`: `gaugeCapMat_eigenvector_decay`.
- `\label{lem:eigenvalues0}` sign reversal: `errata_negative_eigenvector_counterexample`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2308_06124

/-! ### 1. Gauge Capacitance Matrix Reduction -/

section GaugeCapacitance

/-- Algebraic relation `η + α + β = 0` for the gauge capacitance parameters. -/
theorem gaugeCapMat_params_sum_zero {γ ℓ s : ℝ} (hγ : γ ≠ 0) (hℓ : ℓ ≠ 0) :
    let η := (γ / s) * (1 / (1 - Real.exp (γ * ℓ)))
    let α := (γ / s) * Real.coth (γ * ℓ / 2)
    let β := -(γ / s) * (1 / (1 - Real.exp (-γ * ℓ)))
    η + α + β = 0 := by
  dsimp only
  rw [Real.coth_def, Real.cosh_eq, Real.sinh_eq]
  have hgl : γ * ℓ ≠ 0 := mul_ne_zero hγ hℓ
  have hhalf : γ * ℓ / 2 ≠ 0 := div_ne_zero hgl two_ne_zero
  set e : ℝ := Real.exp (γ * ℓ / 2)
  have he_ne0 : e ≠ 0 := Real.exp_ne_zero _
  have he_ne1 : e ≠ 1 := fun h ↦ hhalf (Real.exp_injective (h.trans Real.exp_zero.symm))
  have he2_eq : Real.exp (γ * ℓ) = e ^ 2 := by
    dsimp [e]; rw [← Real.exp_nat_mul]; ring_nf
  have heneg2_eq : Real.exp (-γ * ℓ) = (e ^ 2)⁻¹ := by
    rw [show -γ * ℓ = -(γ * ℓ) by ring, Real.exp_neg, he2_eq]
  have heneg1_eq : Real.exp (-(γ * ℓ / 2)) = e⁻¹ := Real.exp_neg _
  have he_sq_ne1 : e ^ 2 ≠ 1 := by
    intro hsq
    have hzero : (e - 1) * (e + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hzero with h1 | h2
    · exact he_ne1 (sub_eq_zero.mp h1)
    · linarith [Real.exp_pos (γ * ℓ / 2)]
  have h1 : 1 - e ^ 2 ≠ 0 := sub_ne_zero.mpr he_sq_ne1.symm
  have h2 : 1 - (e ^ 2)⁻¹ ≠ 0 := by
    intro h0; exact he_sq_ne1 (inv_eq_one.mp (sub_eq_zero.mp h0).symm)
  have h3 : (e - e⁻¹) / 2 ≠ 0 := by
    apply div_ne_zero _ two_ne_zero
    intro h0
    have heq : e = e⁻¹ := sub_eq_zero.mp h0
    have hsq : e ^ 2 = 1 := by
      calc e ^ 2 = e * e := sq e
        _ = e * e⁻¹ := by nth_rw 2 [heq]
        _ = 1 := mul_inv_cancel₀ he_ne0
    exact he_sq_ne1 hsq
  rw [he2_eq, heneg2_eq, heneg1_eq]
  field_simp [h1, h2, h3]
  ring

/-- Positivity `0 < η * β` and ratio `η / β = exp (-γ * ℓ)` for the gauge capacitance parameters
when `γ ≠ 0`, `ℓ ≠ 0`, and `s ≠ 0`. -/
theorem gaugeCapMat_params_pos_and_ratio {γ ℓ s : ℝ} (hγ : γ ≠ 0) (hℓ : ℓ ≠ 0) (hs : s ≠ 0) :
    let η := (γ / s) * (1 / (1 - Real.exp (γ * ℓ)))
    let β := -(γ / s) * (1 / (1 - Real.exp (-γ * ℓ)))
    0 < η * β ∧ η / β = Real.exp (-γ * ℓ) := by
  dsimp only
  have hgl : γ * ℓ ≠ 0 := mul_ne_zero hγ hℓ
  have hexp_pos : 0 < Real.exp (γ * ℓ) := Real.exp_pos (γ * ℓ)
  have hexp_ne : Real.exp (γ * ℓ) ≠ 0 := ne_of_gt hexp_pos
  have hexp_ne1 : Real.exp (γ * ℓ) ≠ 1 :=
    fun h ↦ hgl (Real.exp_injective (h.trans Real.exp_zero.symm))
  have hgl_neg : -γ * ℓ = -(γ * ℓ) := by ring
  rw [hgl_neg, Real.exp_neg]
  have h1 : 1 - Real.exp (γ * ℓ) ≠ 0 := sub_ne_zero.mpr hexp_ne1.symm
  have h2 : 1 - (Real.exp (γ * ℓ))⁻¹ ≠ 0 := by
    intro h0
    have hinv : (Real.exp (γ * ℓ))⁻¹ = 1 := (sub_eq_zero.mp h0).symm
    exact hexp_ne1 (inv_eq_one.mp hinv)
  have hgs : γ / s ≠ 0 := div_ne_zero hγ hs
  constructor
  · have hprod :
        (γ / s) * (1 / (1 - Real.exp (γ * ℓ))) *
          (-(γ / s) * (1 / (1 - (Real.exp (γ * ℓ))⁻¹))) =
        (γ / s) ^ 2 * Real.exp (γ * ℓ) / (Real.exp (γ * ℓ) - 1) ^ 2 := by
      field_simp
      ring
    rw [hprod]
    exact div_pos (mul_pos (sq_pos_of_ne_zero hgs) hexp_pos)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hexp_ne1))
  · field_simp
    ring

/-- Explicit formula `2 * √(η * β) = (2 * |γ| / |s|) * (exp (γ * ℓ / 2) / |exp (γ * ℓ) - 1|)`
linking `unperturbedEig` and `gaugeEig`. -/
theorem gauge_two_sqrt_eta_beta_eq {γ ℓ s : ℝ} (hγ : γ ≠ 0) (hℓ : ℓ ≠ 0) (hs : s ≠ 0) :
    let η := (γ / s) * (1 / (1 - Real.exp (γ * ℓ)))
    let β := -(γ / s) * (1 / (1 - Real.exp (-γ * ℓ)))
    2 * Real.sqrt (η * β) =
      (2 * |γ| / |s|) * (Real.exp (γ * ℓ / 2) / |Real.exp (γ * ℓ) - 1|) := by
  dsimp only
  have hgl : γ * ℓ ≠ 0 := mul_ne_zero hγ hℓ
  have hexp_pos : 0 < Real.exp (γ * ℓ) := Real.exp_pos _
  have hexp_ne1 : Real.exp (γ * ℓ) ≠ 1 :=
    fun h ↦ hgl (Real.exp_injective (h.trans Real.exp_zero.symm))
  have h1 : 1 - Real.exp (γ * ℓ) ≠ 0 := sub_ne_zero.mpr hexp_ne1.symm
  have h2 : 1 - Real.exp (-γ * ℓ) ≠ 0 := by
    rw [show -γ * ℓ = -(γ * ℓ) by ring, Real.exp_neg]
    intro h0
    exact hexp_ne1 (inv_eq_one.mp (sub_eq_zero.mp h0).symm)
  have hexp_sq : Real.exp (γ * ℓ) = Real.exp (γ * ℓ / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  have hprod_sq :
      ((γ / s) * (1 / (1 - Real.exp (γ * ℓ)))) *
        (-(γ / s) * (1 / (1 - Real.exp (-γ * ℓ)))) =
      ((|γ| / |s|) * (Real.exp (γ * ℓ / 2) / |Real.exp (γ * ℓ) - 1|)) ^ 2 := by
    have hsq_abs : |γ| ^ 2 = γ ^ 2 ∧ |s| ^ 2 = s ^ 2 ∧
        |Real.exp (γ * ℓ) - 1| ^ 2 = (Real.exp (γ * ℓ) - 1) ^ 2 :=
      ⟨sq_abs γ, sq_abs s, sq_abs _⟩
    have hneg : Real.exp (-γ * ℓ) = (Real.exp (γ * ℓ))⁻¹ := by
      rw [show -γ * ℓ = -(γ * ℓ) by ring, Real.exp_neg]
    have hexp_ne0 : Real.exp (γ * ℓ) ≠ 0 := ne_of_gt hexp_pos
    rw [mul_pow, div_pow, div_pow, hsq_abs.1, hsq_abs.2.1, hsq_abs.2.2, ← hexp_sq, hneg]
    have h2' : 1 - (Real.exp (γ * ℓ))⁻¹ ≠ 0 := by rwa [← hneg]
    field_simp [h1, h2', hexp_ne0, hs]
    ring
  rw [hprod_sq, Real.sqrt_sq (by positivity)]
  ring

/-- For `2 ≤ N`, `γ ≠ 0`, and `ℓ ≠ 0`, `ODE.gaugeCapMat N γ ℓ s` equals
`cornerPerturbedToeplitz N η α β η β`. -/
theorem gaugeCapMat_eq_cornerPerturbedToeplitz {N : ℕ} (hN : 2 ≤ N)
    {γ ℓ s : ℝ} (hγ : γ ≠ 0) (hℓ : ℓ ≠ 0) :
    let η := (γ / s) * (1 / (1 - Real.exp (γ * ℓ)))
    let α := (γ / s) * Real.coth (γ * ℓ / 2)
    let β := -(γ / s) * (1 / (1 - Real.exp (-γ * ℓ)))
    ODE.gaugeCapMat N γ ℓ s = cornerPerturbedToeplitz N η α β η β := by
  dsimp only
  have hsum := gaugeCapMat_params_sum_zero (s := s) hγ hℓ
  dsimp only at hsum
  ext i j
  rw [ODE.gaugeCapMat_apply hN hγ hℓ, cornerPerturbedToeplitz_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    by_cases hi0 : i.1 = 0
    · have h1N : (0 : ℕ) + 1 ≠ N := by omega
      simp only [hi0, h1N, ↓reduceIte]
      linarith
    · by_cases hiN : i.1 + 1 = N
      · simp only [hi0, hiN, ↓reduceIte]
        linarith
      · simp only [hi0, hiN, ↓reduceIte, add_zero]
  · simp only [hij, ↓reduceIte]

end GaugeCapacitance

/-! ### 2. Theorem 2.1: Spectrum, Localization, and Asymptotics -/

section TheoremOneOne

/-- Identification `gaugeEig N γ ℓ s k = unperturbedEig N η α β k` for `γ ≠ 0`, `ℓ ≠ 0`, `0 < s`. -/
theorem gaugeEig_eq_unperturbedEig {N : ℕ} {γ ℓ s : ℝ} (hγ : γ ≠ 0) (hℓ : ℓ ≠ 0) (hs : 0 < s)
    (k : Fin N) :
    let η := (γ / s) * (1 / (1 - Real.exp (γ * ℓ)))
    let α := (γ / s) * Real.coth (γ * ℓ / 2)
    let β := -(γ / s) * (1 / (1 - Real.exp (-γ * ℓ)))
    gaugeEig N γ ℓ s k = unperturbedEig N η α β k := by
  dsimp only
  by_cases hk : k.1 = 0
  · simp [gaugeEig_def, unperturbedEig_def, hk]
  · rw [gaugeEig_def, unperturbedEig_of_ne_zero N _ _ _ hk]
    simp only [hk, ↓reduceIte]
    have h2sq := gauge_two_sqrt_eta_beta_eq hγ hℓ (ne_of_gt hs)
    dsimp only at h2sq
    rw [abs_of_pos hs] at h2sq
    rw [h2sq]
    congr 1
    rw [mul_comm (Real.pi) (k.1 : ℝ)]

/-- Characteristic polynomial factorization of `ODE.gaugeCapMat N γ ℓ s` in terms of `gaugeEig`. -/
theorem gaugeCapMat_charpoly {N : ℕ} (hN : 2 ≤ N) {γ ℓ s : ℝ} (hγ : γ ≠ 0) (hℓ : 0 < ℓ)
    (hs : 0 < s) :
    (ODE.gaugeCapMat N γ ℓ s).charpoly =
      ∏ k : Fin N, (Polynomial.X - Polynomial.C (gaugeEig N γ ℓ s k)) := by
  have hℓ0 : ℓ ≠ 0 := ne_of_gt hℓ
  have hs0 : s ≠ 0 := ne_of_gt hs
  rw [gaugeCapMat_eq_cornerPerturbedToeplitz hN hγ hℓ0]
  have hsum := gaugeCapMat_params_sum_zero (s := s) hγ hℓ0
  have hpos := (gaugeCapMat_params_pos_and_ratio hγ hℓ0 hs0).1
  dsimp only at hsum hpos
  rw [charpoly_cornerPerturbedToeplitz_gauge_eq hN hsum hpos]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [gaugeEig_eq_unperturbedEig hγ hℓ0 hs k]

private lemma gaugeCapMat_eta_beta_neg {γ ℓ s : ℝ} (hγ : γ ≠ 0) (hℓ : 0 < ℓ) (hs : 0 < s) :
    (γ / s) * (1 / (1 - Real.exp (γ * ℓ))) < 0 ∧
      -(γ / s) * (1 / (1 - Real.exp (-γ * ℓ))) < 0 := by
  rcases lt_or_gt_of_ne hγ with hγn | hγp
  · have h1 : Real.exp (γ * ℓ) < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hγn hℓ)
    have h2 : 1 < Real.exp (-γ * ℓ) := Real.one_lt_exp_iff.mpr (by nlinarith)
    refine ⟨mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hγn hs)
        (div_pos zero_lt_one (by linarith)), ?_⟩
    exact mul_neg_of_pos_of_neg (neg_pos.mpr (div_neg_of_neg_of_pos hγn hs))
      (div_neg_of_pos_of_neg zero_lt_one (by linarith))
  · have h1 : 1 < Real.exp (γ * ℓ) := Real.one_lt_exp_iff.mpr (mul_pos hγp hℓ)
    have h2 : Real.exp (-γ * ℓ) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    refine ⟨mul_neg_of_pos_of_neg (div_pos hγp hs)
        (div_neg_of_pos_of_neg zero_lt_one (by linarith)), ?_⟩
    have hpos : 0 < (γ / s) * (1 / (1 - Real.exp (-γ * ℓ))) :=
      mul_pos (div_pos hγp hs) (div_pos zero_lt_one (by linarith))
    linarith

/-- For `2 ≤ N`, `γ ≠ 0`, and `0 < ℓ, s`, every eigenvalue `gaugeEig N γ ℓ s k` with `k ≠ 0` is
strictly positive. -/
theorem gaugeEig_pos_of_ne_zero {N : ℕ} (hN : 2 ≤ N) {γ ℓ s : ℝ} (hγ : γ ≠ 0) (hℓ : 0 < ℓ)
    (hs : 0 < s) {k : Fin N} (hk : k.1 ≠ 0) :
    0 < gaugeEig N γ ℓ s k := by
  rw [gaugeEig_eq_unperturbedEig hγ (ne_of_gt hℓ) hs]
  set η := (γ / s) * (1 / (1 - Real.exp (γ * ℓ)))
  set α := (γ / s) * Real.coth (γ * ℓ / 2)
  set β := -(γ / s) * (1 / (1 - Real.exp (-γ * ℓ)))
  have hsum := gaugeCapMat_params_sum_zero (s := s) hγ (ne_of_gt hℓ)
  have hηβ := (gaugeCapMat_params_pos_and_ratio hγ (ne_of_gt hℓ) (ne_of_gt hs)).1
  dsimp only at hsum hηβ
  rw [unperturbedEig_of_ne_zero N η α β hk]
  have h2sq : 2 * Real.sqrt (η * β) ≤ |η| + |β| := by
    have hsq : 0 ≤ (Real.sqrt |η| - Real.sqrt |β|) ^ 2 := sq_nonneg _
    have hm : Real.sqrt |η| * Real.sqrt |β| = Real.sqrt (η * β) := by
      rw [← Real.sqrt_mul (abs_nonneg η), ← abs_mul, abs_of_pos hηβ]
    have h1 : Real.sqrt |η| ^ 2 = |η| := Real.sq_sqrt (abs_nonneg η)
    have h2 : Real.sqrt |β| ^ 2 = |β| := Real.sq_sqrt (abs_nonneg β)
    nlinarith
  have hα_eq : α = |η| + |β| := by
    obtain ⟨hη_neg, hβ_neg⟩ := gaugeCapMat_eta_beta_neg hγ hℓ hs
    rw [abs_of_neg hη_neg, abs_of_neg hβ_neg]; linarith
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  set θ : ℝ := Real.pi * (k.1 : ℝ) / (N : ℝ)
  have hθ_pos : 0 < θ := by
    have : (0 : ℝ) < k.1 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    dsimp [θ]; positivity
  have hθ_lt : θ < Real.pi := by
    have hklt : (k.1 : ℝ) < N := Nat.cast_lt.mpr k.2
    dsimp [θ]; rw [div_lt_iff₀ hNpos]; nlinarith [Real.pi_pos]
  have hcos_abs : |Real.cos θ| < 1 := by
    refine abs_lt.mpr ⟨?_, ?_⟩
    · rw [← Real.cos_pi]
      exact Real.strictAntiOn_cos ⟨le_of_lt hθ_pos, le_of_lt hθ_lt⟩
        (Set.right_mem_Icc.mpr Real.pi_pos.le) hθ_lt
    · rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
        ⟨le_of_lt hθ_pos, le_of_lt hθ_lt⟩ hθ_pos
  have hneg : -(2 * Real.sqrt (η * β) * Real.cos θ) ≤ |2 * Real.sqrt (η * β) * Real.cos θ| :=
    neg_le_abs _
  have hlt : |2 * Real.sqrt (η * β) * Real.cos θ| < 2 * Real.sqrt (η * β) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg two_pos.le (Real.sqrt_nonneg _))]
    exact mul_lt_of_lt_one_right (mul_pos two_pos (Real.sqrt_pos.mpr hηβ)) hcos_abs
  linarith

/-- Pairwise distinctness of `gaugeEig N γ ℓ s` when `2 ≤ N`, `γ ≠ 0`, `0 < ℓ`, and `0 < s`. -/
theorem gaugeEig_injective {N : ℕ} (hN : 2 ≤ N) {γ ℓ s : ℝ} (hγ : γ ≠ 0) (hℓ : 0 < ℓ)
    (hs : 0 < s) :
    Function.Injective (gaugeEig N γ ℓ s) := by
  have hℓ0 : ℓ ≠ 0 := ne_of_gt hℓ
  have hsum := gaugeCapMat_params_sum_zero (s := s) hγ hℓ0
  have hpos := (gaugeCapMat_params_pos_and_ratio hγ hℓ0 (ne_of_gt hs)).1
  dsimp only at hsum hpos
  intro k₁ k₂ hk
  rw [gaugeEig_eq_unperturbedEig hγ hℓ0 hs k₁, gaugeEig_eq_unperturbedEig hγ hℓ0 hs k₂] at hk
  exact unperturbedEig_injective hN hsum hpos hk

/-- Exponential decay of the unnormalized bulk eigenvectors `unperturbedEigvec N η β k` of
`𝒞^γ`. -/
theorem gaugeCapMat_eigenvector_decay {N : ℕ} {γ ℓ s : ℝ} (hγ : γ ≠ 0) (hℓ : 0 < ℓ) (hs : s ≠ 0)
    {k : Fin N} (hk : k.1 ≠ 0) (j : Fin N) :
    let η := (γ / s) * (1 / (1 - Real.exp (γ * ℓ)))
    let β := -(γ / s) * (1 / (1 - Real.exp (-γ * ℓ)))
    |unperturbedEigvec N η β k j| ≤
      |η| * (1 + Real.exp (-γ * ℓ / 2)) * Real.exp (-γ * ℓ * (j.1 : ℝ) / 2) := by
  dsimp only
  set η := (γ / s) * (1 / (1 - Real.exp (γ * ℓ)))
  set β := -(γ / s) * (1 / (1 - Real.exp (-γ * ℓ)))
  have hratio : η / β = Real.exp (-γ * ℓ) :=
    (gaugeCapMat_params_pos_and_ratio hγ (ne_of_gt hℓ) hs).2
  have hsqrt : Real.sqrt (η / β) = Real.exp (-γ * ℓ / 2) := by
    rw [hratio, ← Real.exp_half]
  rw [unperturbedEigvec_of_ne_zero N η β hk, abs_mul,
    abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) _), hsqrt]
  have hp : |eigPolyFactor N η β k j.1| ≤ |η| * (1 + Real.exp (-γ * ℓ / 2)) := by
    rw [eigPolyFactor_def, hsqrt]
    calc |η * Real.sin (((j.1 + 1 : ℕ) : ℝ) * (k.1 : ℝ) * Real.pi / (N : ℝ)) -
          η * Real.exp (-γ * ℓ / 2) * Real.sin ((j.1 : ℝ) * (k.1 : ℝ) * Real.pi / (N : ℝ))|
        ≤ |η * Real.sin (((j.1 + 1 : ℕ) : ℝ) * (k.1 : ℝ) * Real.pi / (N : ℝ))| +
          |η * Real.exp (-γ * ℓ / 2) * Real.sin ((j.1 : ℝ) * (k.1 : ℝ) * Real.pi / (N : ℝ))| :=
          abs_sub _ _
      _ = |η| * |Real.sin (((j.1 + 1 : ℕ) : ℝ) * (k.1 : ℝ) * Real.pi / (N : ℝ))| +
          |η| * Real.exp (-γ * ℓ / 2) *
            |Real.sin ((j.1 : ℝ) * (k.1 : ℝ) * Real.pi / (N : ℝ))| := by
          simp only [abs_mul, abs_of_pos (Real.exp_pos (-γ * ℓ / 2))]
      _ ≤ |η| * 1 + |η| * Real.exp (-γ * ℓ / 2) * 1 := by
          gcongr
          · exact Real.abs_sin_le_one _
          · exact Real.abs_sin_le_one _
      _ = |η| * (1 + Real.exp (-γ * ℓ / 2)) := by ring
  have hexp_pow : (Real.exp (-γ * ℓ / 2)) ^ j.1 = Real.exp (-γ * ℓ * (j.1 : ℝ) / 2) := by
    rw [← Real.exp_nat_mul]
    congr 1; ring
  rw [hexp_pow]
  calc Real.exp (-γ * ℓ * (j.1 : ℝ) / 2) * |eigPolyFactor N η β k j.1|
      ≤ Real.exp (-γ * ℓ * (j.1 : ℝ) / 2) * (|η| * (1 + Real.exp (-γ * ℓ / 2))) := by
        gcongr
    _ = |η| * (1 + Real.exp (-γ * ℓ / 2)) * Real.exp (-γ * ℓ * (j.1 : ℝ) / 2) := by ring

/-- Real spectrum and exponentially localized eigenvectors of `ODE.gaugeCapMat N γ ℓ s`: for
`2 ≤ N`, `γ ≠ 0`, and `0 < ℓ, s`, all eigenvalues (viewed over `ℂ` or
`ℝ`) coincide with `gaugeEig N γ ℓ s`, and every mode `k : Fin N` admits a nonzero eigenvector `a`
(for `k ≠ 0`, satisfying `|a j| ≤ κ * exp (-γ * ℓ * j / 2)` with
`κ ≤ (1 + exp (γ * ℓ / 2))^2`). -/
theorem gaugeCapMat_spectrum_and_eigenvectors {N : ℕ} (hN : 2 ≤ N)
    {γ ℓ s : ℝ} (hγ : γ ≠ 0) (hℓ : 0 < ℓ) (hs : 0 < s) :
    (ODE.gaugeCapMat N γ ℓ s).charpoly =
      ∏ k : Fin N, (Polynomial.X - Polynomial.C (gaugeEig N γ ℓ s k)) ∧
    (∀ μ : ℂ, ((ODE.gaugeCapMat N γ ℓ s).map Complex.ofRealHom).charpoly.IsRoot μ →
      ∃ k : Fin N, μ = (gaugeEig N γ ℓ s k : ℂ)) ∧
    (∀ k : Fin N, ∃ a : Fin N → ℝ, a ≠ 0 ∧
      ODE.gaugeCapMat N γ ℓ s *ᵥ a = gaugeEig N γ ℓ s k • a ∧
      (k.1 ≠ 0 → ∃ κ : ℝ, κ ≤ (1 + Real.exp (γ * ℓ / 2)) ^ 2 ∧
        ∀ j : Fin N, |a j| ≤ κ * Real.exp (-γ * ℓ * (j.1 : ℝ) / 2))) := by
  have hcp := gaugeCapMat_charpoly hN hγ hℓ hs
  refine ⟨hcp, ?_, ?_⟩
  · intro μ hμ
    rw [Matrix.charpoly_map, hcp, Polynomial.map_prod, Polynomial.isRoot_prod] at hμ
    rcases hμ with ⟨k, -, hk⟩
    simp only [Polynomial.IsRoot, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hk
    exact ⟨k, hk⟩
  · intro k
    have hℓ0 : ℓ ≠ 0 := ne_of_gt hℓ
    have hs0 : s ≠ 0 := ne_of_gt hs
    set η := (γ / s) * (1 / (1 - Real.exp (γ * ℓ)))
    set α := (γ / s) * Real.coth (γ * ℓ / 2)
    set β := -(γ / s) * (1 / (1 - Real.exp (-γ * ℓ)))
    have hmat := gaugeCapMat_eq_cornerPerturbedToeplitz (s := s) hN hγ hℓ0
    dsimp only at hmat
    have hsum := gaugeCapMat_params_sum_zero (s := s) hγ hℓ0
    have hηβ := (gaugeCapMat_params_pos_and_ratio hγ hℓ0 hs0).1
    dsimp only at hsum hηβ
    have hη_neg : η < 0 := (gaugeCapMat_eta_beta_neg hγ hℓ hs).1
    have hη_ne : η ≠ 0 := ne_of_lt hη_neg
    by_cases hk0 : k.1 = 0
    · refine ⟨fun _ ↦ 1, fun h0 ↦ one_ne_zero (congrFun h0 ⟨0, by omega⟩), ?_,
        fun h ↦ absurd hk0 h⟩
      have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
      rw [hk_eq, gaugeEig_zero, zero_smul]
      exact ODE.gaugeCapMat_mulVec_ones hN hγ hℓ0
    · let k' : Fin N := ⟨N - k.1, by omega⟩
      have hk'0 : k'.1 ≠ 0 := by dsimp [k']; omega
      have hfac_pos : 0 < 1 + Real.exp (-γ * ℓ / 2) := by positivity
      have hscale_ne : η * (1 + Real.exp (-γ * ℓ / 2)) ≠ 0 :=
        mul_ne_zero hη_ne (ne_of_gt hfac_pos)
      let a : Fin N → ℝ := (η * (1 + Real.exp (-γ * ℓ / 2)))⁻¹ • unperturbedEigvec N η β k'
      have ha_ne : a ≠ 0 :=
        smul_ne_zero (inv_ne_zero hscale_ne) (unperturbedEigvec_ne_zero hη_ne hk'0)
      have heig_eq : gaugeEig N γ ℓ s k = signedUnperturbedEig N η α β k' := by
        rw [gaugeEig_eq_unperturbedEig hγ hℓ0 hs k, unperturbedEig_of_ne_zero N η α β hk0]
        have hnot : ¬0 < η := not_lt.mpr (le_of_lt hη_neg)
        simp only [signedUnperturbedEig_def, hk'0, hnot, ↓reduceIte]
        have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hcast : ((N - k.1 : ℕ) : ℝ) = (N : ℝ) - (k.1 : ℝ) := by
          simp [Nat.cast_sub (le_of_lt k.2)]
        have hang : Real.pi * (k'.1 : ℝ) / (N : ℝ) =
            Real.pi - Real.pi * (k.1 : ℝ) / (N : ℝ) := by
          dsimp [k']; rw [hcast]
          calc Real.pi * ((N : ℝ) - (k.1 : ℝ)) / (N : ℝ)
              = Real.pi * ((N : ℝ) / (N : ℝ)) - Real.pi * (k.1 : ℝ) / (N : ℝ) := by ring
            _ = Real.pi - Real.pi * (k.1 : ℝ) / (N : ℝ) := by rw [div_self hN0]; ring
        rw [hang, Real.cos_pi_sub]
        ring
      have ha_mv : ODE.gaugeCapMat N γ ℓ s *ᵥ a = gaugeEig N γ ℓ s k • a := by
        rw [hmat, heig_eq]
        dsimp only [a]
        rw [Matrix.mulVec_smul, cornerPerturbedToeplitz_mulVec_unperturbedEigvec hN hηβ hk'0,
          smul_comm]
      refine ⟨a, ha_ne, ha_mv, fun _ ↦ ⟨1, ?_, fun j ↦ ?_⟩⟩
      · nlinarith [Real.exp_pos (γ * ℓ / 2)]
      · have hdec := gaugeCapMat_eigenvector_decay hγ hℓ hs0 hk'0 j
        dsimp only [a, Pi.smul_apply, smul_eq_mul]
        rw [abs_mul, abs_inv, abs_mul, abs_of_pos hfac_pos, one_mul]
        have hη_abs_pos : 0 < |η| := abs_pos.mpr hη_ne
        calc (|η| * (1 + Real.exp (-γ * ℓ / 2)))⁻¹ * |unperturbedEigvec N η β k' j|
            ≤ (|η| * (1 + Real.exp (-γ * ℓ / 2)))⁻¹ *
                (|η| * (1 + Real.exp (-γ * ℓ / 2)) * Real.exp (-γ * ℓ * (j.1 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left hdec (inv_nonneg.mpr (by positivity))
          _ = Real.exp (-γ * ℓ * (j.1 : ℝ) / 2) := by
              field_simp [ne_of_gt hη_abs_pos, ne_of_gt hfac_pos]

/-- Subwavelength resonance frequency and mode asymptotics: for `2 ≤ N`,
`0 < ℓ, s, v, κ_b, ρ_b, R`, and `γ ≠ 0`, each eigenvalue `gaugeEig N (γ * ρ_b) ℓ s k` and
associated eigenvector `a` of `ODE.gaugeCapMat N (γ * ρ_b) ℓ s` is tracked as `δ → 0⁺`
(`κ = v^2 * ρ_b / δ`, `ρ = ρ_b / δ`) by subwavelength eigenpairs `(ω, u)` of
`ODE.IsSubwavelengthResonance` on the uniform chain satisfying `ω = v_b √(δ λ_k) + O(δ)` and
`u = ∑_j a_j V_j + O(√δ)` uniformly on `[-R, R]`. -/
theorem gauge_subwavelength_asymptotic
    {N : ℕ} (hN : 2 ≤ N) {ℓ s γ v κb ρb : ℝ}
    (hℓ : 0 < ℓ) (hs : 0 < s) (hγ : γ ≠ 0) (hv : 0 < v) (hκb : 0 < κb) (hρb : 0 < ρb)
    (R : ℝ) (hR : 0 < R) (k : Fin N) :
    ∃ (a : Fin N → ℝ) (δ₀ C : ℝ), a ≠ 0 ∧
      ODE.gaugeCapMat N (γ * ρb) ℓ s *ᵥ a = gaugeEig N (γ * ρb) ℓ s k • a ∧
      0 < δ₀ ∧ 0 ≤ C ∧
      ∀ δ, (hδ : δ ∈ Set.Ioo 0 δ₀) →
        let c := ODE.SubwavelengthChain.uniform N ℓ s hℓ hs
        let m : ODE.SubwavelengthMedium :=
          ⟨v ^ 2 * ρb / δ, κb, ρb / δ, ρb, γ,
            div_pos (mul_pos (sq_pos_of_ne_zero (ne_of_gt hv)) hρb) hδ.1,
            hκb, div_pos hρb hδ.1, hρb⟩
        ∃ (ω : ℂ) (u : ℝ → ℂ),
          u ≠ 0 ∧ ODE.IsSubwavelengthResonance c m ω u ∧
          ‖ω - ((m.resonatorWaveSpeed * Real.sqrt (δ * gaugeEig N (γ * ρb) ℓ s k) : ℝ) : ℂ)‖ ≤
            C * δ ∧
          ∀ x ∈ Set.Icc (-R) R,
            ‖u x - ∑ j : Fin N, (a j : ℂ) * (ODE.exteriorBasis c j x : ℂ)‖ ≤
              C * Real.sqrt δ := by
  have hγρ : γ * ρb ≠ 0 := mul_ne_zero hγ (ne_of_gt hρb)
  obtain ⟨-, -, hvecs⟩ := gaugeCapMat_spectrum_and_eigenvectors hN hγρ hℓ hs
  obtain ⟨a, ha_ne, ha_mv, -⟩ := hvecs k
  obtain ⟨δ₀, C, hδ₀, hC, htrack⟩ :=
    PaperLib.Analysis.ODE.subwavelengthGaugeAsymptotic hN hℓ hs hγ hv hκb hρb ha_ne ha_mv R hR
  exact ⟨a, δ₀, C, ha_ne, ha_mv, hδ₀, hC, htrack⟩

/-- Distinctness of the leading-order subwavelength eigenfrequencies
`v_b √(δ λ_k)` (`k : Fin N`) for `δ > 0`, `γ ≠ 0`, and `0 < ℓ, s, v_b`. -/
theorem gauge_leading_freq_injective {N : ℕ} (hN : 2 ≤ N) {γ ℓ s vb δ : ℝ}
    (hγ : γ ≠ 0) (hℓ : 0 < ℓ) (hs : 0 < s) (hvb : 0 < vb) (hδ : 0 < δ) :
    Function.Injective (fun k : Fin N ↦ vb * Real.sqrt (δ * gaugeEig N γ ℓ s k)) := by
  have hnonneg : ∀ k : Fin N, 0 ≤ gaugeEig N γ ℓ s k := fun k ↦ by
    by_cases hk : k.1 = 0
    · have : k = ⟨0, by omega⟩ := Fin.ext hk
      rw [this, gaugeEig_zero]
    · exact le_of_lt (gaugeEig_pos_of_ne_zero hN hγ hℓ hs hk)
  intro k₁ k₂ h
  have hsq_eq : Real.sqrt (δ * gaugeEig N γ ℓ s k₁) = Real.sqrt (δ * gaugeEig N γ ℓ s k₂) :=
    mul_left_cancel₀ (ne_of_gt hvb) h
  have hprod_eq : δ * gaugeEig N γ ℓ s k₁ = δ * gaugeEig N γ ℓ s k₂ := by
    have := congrArg (· ^ 2) hsq_eq
    rwa [Real.sq_sqrt (mul_nonneg hδ.le (hnonneg k₁)),
      Real.sq_sqrt (mul_nonneg hδ.le (hnonneg k₂))] at this
  exact gaugeEig_injective hN hγ hℓ hs (mul_left_cancel₀ (ne_of_gt hδ) hprod_eq)

/-- Simultaneous `N`-mode subwavelength resonance tracking: for `2 ≤ N`,
`0 < ℓ, s, v, κ_b, ρ_b, R`, and `γ ≠ 0`, there exist `N` eigenvectors `a k` of `𝒞^{γ ρ_b}` and
uniform constants `δ₀ > 0, C ≥ 0` such that for every `δ ∈ (0, δ₀)` the `N` tracked
subwavelength resonance frequencies `ω k` (`k : Fin N`) are pairwise distinct
(`Function.Injective ω`). -/
theorem gauge_distinct_subwavelength_resonances
    {N : ℕ} (hN : 2 ≤ N) {ℓ s γ v κb ρb : ℝ}
    (hℓ : 0 < ℓ) (hs : 0 < s) (hγ : γ ≠ 0) (hv : 0 < v) (hκb : 0 < κb) (hρb : 0 < ρb)
    (R : ℝ) (hR : 0 < R) :
    ∃ (a : Fin N → Fin N → ℝ) (δ₀ C : ℝ),
      (∀ k : Fin N, a k ≠ 0 ∧
        ODE.gaugeCapMat N (γ * ρb) ℓ s *ᵥ a k = gaugeEig N (γ * ρb) ℓ s k • a k) ∧
      0 < δ₀ ∧ 0 ≤ C ∧
      ∀ δ, (hδ : δ ∈ Set.Ioo 0 δ₀) →
        let c := ODE.SubwavelengthChain.uniform N ℓ s hℓ hs
        let m : ODE.SubwavelengthMedium :=
          ⟨v ^ 2 * ρb / δ, κb, ρb / δ, ρb, γ,
            div_pos (mul_pos (sq_pos_of_ne_zero (ne_of_gt hv)) hρb) hδ.1,
            hκb, div_pos hρb hδ.1, hρb⟩
        ∃ (ω : Fin N → ℂ) (u : Fin N → ℝ → ℂ),
          Function.Injective ω ∧
          ∀ k : Fin N,
            u k ≠ 0 ∧ ODE.IsSubwavelengthResonance c m (ω k) (u k) ∧
            ‖ω k - ((m.resonatorWaveSpeed *
              Real.sqrt (δ * gaugeEig N (γ * ρb) ℓ s k) : ℝ) : ℂ)‖ ≤ C * δ ∧
            ∀ x ∈ Set.Icc (-R) R,
              ‖u k x - ∑ j : Fin N, (a k j : ℂ) * (ODE.exteriorBasis c j x : ℂ)‖ ≤
                C * Real.sqrt δ := by
  have hN_pos : 0 < N := by omega
  have huniv : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
  choose a δk Ck ha_ne ha_mv hδk hCk htrack using
    fun k : Fin N ↦ gauge_subwavelength_asymptotic hN hℓ hs hγ hv hκb hρb R hR k
  let C : ℝ := Finset.univ.sup' huniv Ck
  have hC_ge : ∀ k : Fin N, Ck k ≤ C := fun k ↦ Finset.le_sup' Ck (Finset.mem_univ k)
  have hC_nn : 0 ≤ C := (hCk ⟨0, hN_pos⟩).trans (hC_ge ⟨0, hN_pos⟩)
  let δmin : ℝ := Finset.univ.inf' huniv δk
  have hδmin_pos : 0 < δmin :=
    (Finset.lt_inf'_iff huniv).mpr fun k _ ↦ hδk k
  have hδmin_le : ∀ k : Fin N, δmin ≤ δk k := fun k ↦ Finset.inf'_le δk (Finset.mem_univ k)
  have hγρ : γ * ρb ≠ 0 := mul_ne_zero hγ (ne_of_gt hρb)
  let vb : ℝ := Real.sqrt (κb / ρb)
  have hvb_pos : 0 < vb := Real.sqrt_pos.mpr (div_pos hκb hρb)
  let f : Fin N → ℝ := fun k ↦ vb * Real.sqrt (1 * gaugeEig N (γ * ρb) ℓ s k)
  have hf_inj : Function.Injective f :=
    gauge_leading_freq_injective hN hγρ hℓ hs hvb_pos zero_lt_one
  let offDiag : Finset (Fin N × Fin N) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hoff_ne : offDiag.Nonempty :=
    ⟨(⟨0, hN_pos⟩, ⟨1, hN⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ne_of_val_ne Nat.zero_ne_one⟩⟩
  let dmin : ℝ := offDiag.inf' hoff_ne fun p ↦ |f p.1 - f p.2|
  have hdmin_pos : 0 < dmin := (Finset.lt_inf'_iff hoff_ne).mpr fun p hp ↦
    abs_pos.mpr (sub_ne_zero.mpr (hf_inj.ne (Finset.mem_filter.mp hp).2))
  have hdmin_le : ∀ k₁ k₂ : Fin N, k₁ ≠ k₂ → dmin ≤ |f k₁ - f k₂| := fun k₁ k₂ hne ↦
    Finset.inf'_le (s := offDiag) (fun p : Fin N × Fin N ↦ |f p.1 - f p.2|)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (k₁, k₂), hne⟩)
  let δ₀ : ℝ := min δmin ((dmin / (2 * C + 1)) ^ 2)
  have hδ₀_pos : 0 < δ₀ :=
    lt_min hδmin_pos (sq_pos_of_ne_zero (ne_of_gt (div_pos hdmin_pos (by linarith))))
  refine ⟨a, δ₀, C, fun k ↦ ⟨ha_ne k, ha_mv k⟩, hδ₀_pos, hC_nn, fun δ hδ ↦ ?_⟩
  dsimp only
  have hδ_lt_k : ∀ k : Fin N, δ ∈ Set.Ioo 0 (δk k) := fun k ↦
    ⟨hδ.1, lt_of_lt_of_le hδ.2 (le_trans (min_le_left _ _) (hδmin_le k))⟩
  choose ω u hu_ne hres hω_err hu_err using fun k : Fin N ↦ htrack k δ (hδ_lt_k k)
  refine ⟨ω, u, ?_, fun k ↦ ?_⟩
  · intro k₁ k₂ hωeq
    by_contra hne
    have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ.1
    have hsqrt_lt : Real.sqrt δ < dmin / (2 * C + 1) := by
      have hδ_lt_sq : δ < (dmin / (2 * C + 1)) ^ 2 :=
        lt_of_lt_of_le hδ.2 (min_le_right _ _)
      by_contra hle
      rw [not_lt] at hle
      have h1 : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.1.le
      have h2 : 0 ≤ dmin / (2 * C + 1) := div_nonneg hdmin_pos.le (by linarith)
      nlinarith
    have hvb_m : ∀ k : Fin N,
        (⟨v ^ 2 * ρb / δ, κb, ρb / δ, ρb, γ,
          div_pos (mul_pos (sq_pos_of_ne_zero (ne_of_gt hv)) hρb) hδ.1,
          hκb, div_pos hρb hδ.1, hρb⟩ : ODE.SubwavelengthMedium).resonatorWaveSpeed *
          Real.sqrt (δ * gaugeEig N (γ * ρb) ℓ s k) = Real.sqrt δ * f k := fun k ↦ by
      rw [ODE.SubwavelengthMedium.resonatorWaveSpeed_def]
      dsimp only [vb, f]
      rw [Real.sqrt_mul hδ.1.le, one_mul]
      ring
    have h1 : ‖ω k₁ - ((Real.sqrt δ * f k₁ : ℝ) : ℂ)‖ ≤ C * δ := by
      have h := hω_err k₁
      rw [hvb_m k₁] at h
      exact le_trans h (mul_le_mul_of_nonneg_right (hC_ge k₁) hδ.1.le)
    have h2 : ‖ω k₂ - ((Real.sqrt δ * f k₂ : ℝ) : ℂ)‖ ≤ C * δ := by
      have h := hω_err k₂
      rw [hvb_m k₂] at h
      exact le_trans h (mul_le_mul_of_nonneg_right (hC_ge k₂) hδ.1.le)
    have hdiff_ub : Real.sqrt δ * |f k₁ - f k₂| ≤ 2 * C * δ := by
      have hsub : Real.sqrt δ * |f k₁ - f k₂| =
          ‖((Real.sqrt δ * f k₁ : ℝ) : ℂ) - ((Real.sqrt δ * f k₂ : ℝ) : ℂ)‖ := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          show Real.sqrt δ * f k₁ - Real.sqrt δ * f k₂ = Real.sqrt δ * (f k₁ - f k₂) by ring,
          abs_mul, abs_of_pos hsqrt_pos]
      rw [hsub]
      calc ‖((Real.sqrt δ * f k₁ : ℝ) : ℂ) - ((Real.sqrt δ * f k₂ : ℝ) : ℂ)‖
          = ‖(ω k₂ - ((Real.sqrt δ * f k₂ : ℝ) : ℂ)) -
              (ω k₁ - ((Real.sqrt δ * f k₁ : ℝ) : ℂ))‖ := by rw [hωeq]; ring_nf
        _ ≤ ‖ω k₂ - ((Real.sqrt δ * f k₂ : ℝ) : ℂ)‖ +
              ‖ω k₁ - ((Real.sqrt δ * f k₁ : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ ≤ C * δ + C * δ := add_le_add h2 h1
        _ = 2 * C * δ := by ring
    have hmul_lt : (2 * C + 1) * Real.sqrt δ < dmin := by
      calc (2 * C + 1) * Real.sqrt δ
          < (2 * C + 1) * (dmin / (2 * C + 1)) :=
            mul_lt_mul_of_pos_left hsqrt_lt (by linarith)
        _ = dmin := mul_div_cancel₀ _ (by linarith)
    have hdiff_lb : 2 * C * δ < Real.sqrt δ * dmin := by
      have hsqδ : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ.1.le
      nlinarith
    have hdiff_ge : Real.sqrt δ * dmin ≤ Real.sqrt δ * |f k₁ - f k₂| :=
      mul_le_mul_of_nonneg_left (hdmin_le k₁ k₂ hne) hsqrt_pos.le
    linarith
  · refine ⟨hu_ne k, hres k, ?_, fun x hx ↦ ?_⟩
    · exact le_trans (hω_err k) (mul_le_mul_of_nonneg_right (hC_ge k) hδ.1.le)
    · exact le_trans (hu_err k x hx)
        (mul_le_mul_of_nonneg_right (hC_ge k) (Real.sqrt_nonneg δ))

end TheoremOneOne

/-! ### 3. Standard-Lean-Axioms Counterexamples for Sections 2 and 3 Errata -/

section ErrataDisproofs

/-- Explicit `N = 2, γ = ℓ = s = 1` counterexample showing that the literal cosine shift
`cos ((k + 1) π / N)` printed in `\label{eq: eigenvalues capmat}` (`gaugeEigSourceLiteral`)
is not an eigenvalue of `ODE.gaugeCapMat 2 1 1 1`. -/
theorem errata_gauge_cos_counterexample :
    ¬ (ODE.gaugeCapMat 2 1 1 1).charpoly.IsRoot
      (gaugeEigSourceLiteral 2 1 1 1 ⟨1, by decide⟩) := by
  rw [ODE.gaugeCapMat_fin_two_charpoly (by norm_num) (by norm_num)]
  rw [Polynomial.IsRoot, Polynomial.eval_mul, mul_eq_zero, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
  set r := gaugeEigSourceLiteral 2 1 1 1 ⟨1, by decide⟩
  have hr_eq : r = Real.coth (1 / 2) - 2 * Real.exp (1 / 2) / |Real.exp 1 - 1| := by
    dsimp [r]
    rw [gaugeEigSourceLiteral_def]
    have hv : (1 : Fin 2).1 = 1 := rfl
    rw [hv]
    simp only [one_ne_zero, ↓reduceIte, mul_one, abs_one, div_one, one_mul, Nat.cast_add,
      Nat.cast_one, Nat.cast_ofNat]
    have hcos : Real.cos ((1 + 1 : ℝ) * Real.pi / 2) = -1 := by
      have : (1 + 1 : ℝ) * Real.pi / 2 = Real.pi := by ring
      rw [this, Real.cos_pi]
    rw [hcos]
    ring
  set e : ℝ := Real.exp (1 / 2)
  have he_gt : 1 < e := Real.one_lt_exp_iff.mpr (by norm_num)
  have hexp1 : Real.exp 1 = e ^ 2 := by
    dsimp [e]; rw [← Real.exp_nat_mul]; ring_nf
  have hcoth : Real.coth (1 / 2) = (e ^ 2 + 1) / (e ^ 2 - 1) := by
    rw [Real.coth_def, Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
    change (e + e⁻¹) / 2 / ((e - e⁻¹) / 2) = (e ^ 2 + 1) / (e ^ 2 - 1)
    have he_ne0 : e ≠ 0 := ne_of_gt (lt_trans zero_lt_one he_gt)
    have hsub : e - e⁻¹ ≠ 0 := by
      intro h0
      have : e ^ 2 = 1 := by
        calc e ^ 2 = e * e := sq e
          _ = e * e⁻¹ := by nth_rw 2 [sub_eq_zero.mp h0]
          _ = 1 := mul_inv_cancel₀ he_ne0
      nlinarith
    have hsq_ne : e ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp [he_ne0, hsub, hsq_ne]
  have habs_eq : |Real.exp 1 - 1| = e ^ 2 - 1 := by
    rw [hexp1, abs_of_pos (by nlinarith)]
  have hr_pos : 0 < r := by
    rw [hr_eq, hcoth, habs_eq]
    have hdiff : (e ^ 2 + 1) / (e ^ 2 - 1) - 2 * e / (e ^ 2 - 1) =
        (e - 1) ^ 2 / (e ^ 2 - 1) := by
      field_simp [show e ^ 2 - 1 ≠ 0 by nlinarith]; ring
    rw [hdiff]
    exact div_pos (sq_pos_of_ne_zero (by linarith)) (by nlinarith)
  have hr_lt : r < Real.coth (1 / 2) := by
    rw [hr_eq]
    have hterm : 0 < 2 * Real.exp (1 / 2) / |Real.exp 1 - 1| := by
      rw [habs_eq]; exact div_pos (mul_pos two_pos (Real.exp_pos _)) (by nlinarith)
    linarith
  rintro (h0 | hc)
  · linarith
  · simp only [mul_one, one_div] at hc
    linarith

/-- Explicit `N = 2, γ = 1, ℓ = 2, s = 1` counterexample showing that the literal off-diagonal
entries `±(γ / s) / (1 - exp (±γ))` (missing resonator length `ℓ` in `\label{eq: cap mat ESI}`)
fail the conservation identity `C *ᵥ 1 = 0`. -/
theorem errata_capmat_ell_counterexample :
    let C_lit : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 1 / (1 - Real.exp (-2)) else -(1 / (1 - Real.exp (-1))))
        else (if j = 0 then 1 / (1 - Real.exp 1) else -(1 / (1 - Real.exp 2)))
    ODE.gaugeCapMat 2 1 2 1 *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) = 0 ∧
      (C_lit *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ))) 0 ≠ 0 := by
  refine ⟨ODE.gaugeCapMat_mulVec_ones (by decide) (by norm_num) (by norm_num), ?_⟩
  have heval :
      ((Matrix.of fun i j : Fin 2 ↦
          if i = 0 then (if j = 0 then (1 : ℝ) / (1 - Real.exp (-2))
            else -(1 / (1 - Real.exp (-1))))
          else (if j = 0 then 1 / (1 - Real.exp 1) else -(1 / (1 - Real.exp 2)))) *ᵥ
        (fun _ : Fin 2 ↦ (1 : ℝ))) 0 =
        1 / (1 - Real.exp (-2)) - 1 / (1 - Real.exp (-1)) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
      ↓reduceIte, one_ne_zero, mul_one]
    ring
  rw [heval]
  have h1 : Real.exp (-2) < Real.exp (-1) := Real.exp_lt_exp.mpr (by norm_num)
  have h2 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hden1 : 0 < 1 - Real.exp (-1) := by linarith
  have hden2 : 1 - Real.exp (-1) < 1 - Real.exp (-2) := by linarith
  have hlt : 1 / (1 - Real.exp (-2)) < 1 / (1 - Real.exp (-1)) :=
    one_div_lt_one_div_of_lt hden1 hden2
  linarith

/-- Explicit `N = 3, η = -1, α = 2, β = -1` (`η + α + β = 0, η * β > 0`) counterexample showing
that for negative parameters, `unperturbedEigvec N η β k` does not correspond to the positive-sign
eigenvalue `unperturbedEig N η α β k` printed in `\label{lem:eigenvalues0}`. -/
theorem errata_negative_eigenvector_counterexample :
    ((-1 : ℝ) + 2 + (-1) = 0 ∧ (0 : ℝ) < (-1) * (-1)) ∧
      cornerPerturbedToeplitz 3 (-1) 2 (-1) (-1) (-1) *ᵥ
        unperturbedEigvec 3 (-1) (-1) ⟨1, by decide⟩ ≠
      unperturbedEig 3 (-1) 2 (-1) ⟨1, by decide⟩ •
        unperturbedEigvec 3 (-1) (-1) ⟨1, by decide⟩ := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  intro heq
  have hneg := cornerPerturbedToeplitz_mulVec_unperturbedEigvec_of_neg
    (N := 3) (by decide) (η := -1) (α := 2) (β := -1) (by norm_num) (by norm_num)
    (k := ⟨1, by decide⟩) (by decide)
  have hv_ne : unperturbedEigvec 3 (-1) (-1) ⟨1, by decide⟩ ≠ 0 :=
    unperturbedEigvec_ne_zero (by norm_num) (by decide)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv_ne
  have hrow := congrFun (hneg.symm.trans heq) j
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hrow hj
  have hcoeff : 2 - 2 * Real.sqrt ((-1) * (-1)) * Real.cos (Real.pi * ↑(1 : ℕ) / ↑(3 : ℕ)) =
      unperturbedEig 3 (-1) 2 (-1) ⟨1, by decide⟩ := mul_right_cancel₀ hj hrow
  rw [unperturbedEig_of_ne_zero 3 (-1) 2 (-1) (by decide)] at hcoeff
  have hsq : Real.sqrt ((-1 : ℝ) * (-1)) = 1 := by norm_num
  have hang : Real.pi * ↑(1 : ℕ) / ↑(3 : ℕ) = Real.pi / 3 := by ring
  rw [hsq, hang, Real.cos_pi_div_three] at hcoeff
  norm_num at hcoeff

end ErrataDisproofs

end Papers.arxiv_2308_06124
