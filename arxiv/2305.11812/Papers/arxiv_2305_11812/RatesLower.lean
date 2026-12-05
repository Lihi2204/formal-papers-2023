module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Khan, Martin Saveski, Johan Ugander,
   "Off-policy evaluation beyond overlap: partial identification through smoothness",
   arXiv:2305.11812 (v1), https://arxiv.org/abs/2305.11812. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11812.RatesLowerKL

import PaperLib.Statistics.Nonparametric.MinimaxLowerBound

/-!
# Minimax Lower Bounds for Lipschitz Off-Policy Evaluation

Formalization of the Le Cam two-point minimax lower bound and associated errata for Khan, Saveski,
and Ugander (2023), "Off-policy evaluation beyond overlap: partial identification through
smoothness" (`arXiv:2305.11812v1`), building on `Papers.«arxiv-2305.11812».RatesLowerCube` and
`Papers.«arxiv-2305.11812».RatesLowerKL`:

1. **Counterexamples to literal proof defects and inverted exponent**: refutation of the literal
   inequality $(1 + x)^d - (1 - x)^d \le (1 + x)^d \le (2x)^d$, refutation of the literal
   boundary shell bump Lipschitz constant, and counterexamples to the literal minimax lower bound
   and inverted threshold condition as $L \to 0^+$.
2. **Repaired minimax lower bound**: Pinsker + Markov two-point lower bound on the minimax squared
   error risk $\Omega(n^{-2/(d+2)} L^{2d/(d+2)})$ over both the unrestricted Gaussian-shift model
   and the origin-normalized model under the repaired threshold, plus a joint non-vacuity witness.

## Source correspondence

- `contents/rates.tex`: Section 4.2 (`\label{thm:lower_bound}`).
- `contents/proofs.tex`: Appendix A.5 (`\label{eq:first_point_parameter}`,
  `\label{eq:separation}`, `\label{eq:kl}`, `\label{eq:kl_bound}`).

## Formalization notes

- `contents/rates.tex:36-38` and `contents/proofs.tex:378,426,433`: the literal bound carries a
  negative exponent $(4L)^{-2d/(d+2)}$ (blowing up as $L \to 0^+$) under the inverted condition
  $n \ge 2^{1-d} L^2$, the proof claims $(1 + x)^d \le (2x)^d$ for $0 < x < 1$, and the shell
  bump of height $\epsilon$ over width $L\epsilon$ has slope $1/L > L$ when $L < 1$. We prove
  counterexamples to all three and establish the sharp repaired rate $n^{-2/(d+2)} L^{2d/(d+2)}$.
-/

namespace Papers.arxiv_2305_11812

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal BigOperators

public section

/-! ### Counterexamples to the literal minimax lower bound and proof defects -/

section ErratumThree

/-- Refutation of the claimed proof inequality `(1 + x)^d - (1 - x)^d ≤ (1 + x)^d ≤ (2 * x)^d`
for `0 < x < 1`: for every `d ≥ 1` and `x ∈ (0, 1)`, `(2 * x)^d < (1 + x)^d`; moreover at
`d = 2, x = 1/4`, even `(2 * x)^d < (1 + x)^d - (1 - x)^d` fails. -/
theorem lecam_proof_ineq_false :
    (∀ {d : ℕ} {x : ℝ}, 1 ≤ d → x ∈ Set.Ioo (0 : ℝ) 1 → (2 * x) ^ d < (1 + x) ^ d) ∧
    (∀ {d : ℕ}, 1 ≤ d →
      (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (2 * (1 / 4 : ℝ)) ^ d < (1 + (1 / 4 : ℝ)) ^ d) ∧
    ((2 * (1 / 4 : ℝ)) ^ 2 < (1 + (1 / 4 : ℝ)) ^ 2 - (1 - (1 / 4 : ℝ)) ^ 2) := by
  refine ⟨fun {d x} hd hx ↦ ?_, fun {d} hd ↦ ⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩
  · exact pow_lt_pow_left₀ (by linarith [hx.2]) (by linarith [hx.1]) (by omega)
  · exact pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)

/-- Literal piecewise-linear shell bump of height `ε` over shell width `L * ε` around the
boundary of `[-1/2, 1/2]^d`. -/
noncomputable def literalShellBump (d : ℕ) (L ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ε * max 0 (1 - |‖WithLp.ofLp x‖ - 1 / 2| / (L * ε))

/-- Definitional unfolding of `literalShellBump`. -/
theorem literalShellBump_def (d : ℕ) (L ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    literalShellBump d L ε x =
      ε * max 0 (1 - |‖WithLp.ofLp x‖ - 1 / 2| / (L * ε)) := by rfl

/-- Refutation of the literal shell bump Lipschitz constant: for `L = 1/2` and `ε = 1/4`, any
function vanishing at the inner shell face and equal to `ε` on the boundary of `[-1/2, 1/2]^d`
violates the `L`-Lipschitz bound (and `literalShellBump d (1/2) (1/4)` satisfies all three shell
cases yet is not `L`-Lipschitz). -/
theorem lecam_literal_bump_not_lipschitz (d : ℕ) [NeZero d] :
    let L : ℝ := 1 / 2
    let ε : ℝ := 1 / 4
    let x₀ : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun k ↦ if k = 0 then 1 / 2 - L * ε else 0)
    let x₁ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun k ↦ if k = 0 then 1 / 2 else 0)
    (∀ μ : EuclideanSpace ℝ (Fin d) → ℝ, μ x₀ = 0 → μ x₁ = ε →
      L * dist x₀ x₁ < |μ x₀ - μ x₁| ∧ ¬ LipschitzWith L.toNNReal μ) ∧
    (∀ x ∈ cube d (1 / 2 - L * ε), literalShellBump d L ε x = 0) ∧
    (literalShellBump d L ε x₁ = ε) ∧
    (∀ x ∉ cube d (1 / 2 + L * ε), literalShellBump d L ε x = 0) ∧
    ¬ LipschitzWith L.toNNReal (literalShellBump d L ε) := by
  intro L ε x₀ x₁
  have hd_dist : dist x₀ x₁ = 1 / 8 := by
    rw [PiLp.dist_eq_of_L2]
    have hsum : ∑ k : Fin d, dist (x₀ k) (x₁ k) ^ 2 = (1 / 8 : ℝ) ^ 2 := by
      have h0 : (0 : Fin d) ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ 0
      rw [← Finset.add_sum_erase _ _ h0]
      have hrest : ∑ k ∈ Finset.univ.erase (0 : Fin d), dist (x₀ k) (x₁ k) ^ 2 = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
          simp [x₀, x₁, hk0]
      rw [hrest, add_zero]
      simp [x₀, x₁, L, ε]
      norm_num
    rw [hsum, Real.sqrt_sq (by norm_num)]
  have hnorm_of_cube : ∀ {r : ℝ} {x : EuclideanSpace ℝ (Fin d)},
      0 ≤ r → (x ∈ cube d r ↔ ‖WithLp.ofLp x‖ ≤ r) := by
    intro r x hr
    rw [pi_norm_le_iff_of_nonneg hr, mem_cube_iff]
    refine ⟨fun hx k ↦ ?_, fun hx k ↦ ?_⟩
    · rw [Real.norm_eq_abs]; exact abs_le.mpr (hx k)
    · simp_rw [Real.norm_eq_abs] at hx; exact abs_le.mp (hx k)
  have hx₁_norm : ‖WithLp.ofLp x₁‖ = 1 / 2 := by
    refine le_antisymm ((hnorm_of_cube (by norm_num)).mp (mem_cube_iff.mpr fun k ↦ by
      dsimp [x₁]; split_ifs <;> norm_num)) ?_
    calc (1 / 2 : ℝ) = ‖(WithLp.ofLp x₁) 0‖ := by simp [x₁]
      _ ≤ ‖WithLp.ofLp x₁‖ := norm_le_pi_norm (WithLp.ofLp x₁) 0
  have h0_shell : literalShellBump d L ε x₀ = 0 := by
    have hx₀_mem : x₀ ∈ cube d (1 / 2 - L * ε) := mem_cube_iff.mpr fun k ↦ by
      dsimp [x₀]; split_ifs <;> norm_num [L, ε]
    have hx₀_norm := (hnorm_of_cube (by norm_num [L, ε])).mp hx₀_mem
    have hdiv : 1 ≤ |‖WithLp.ofLp x₀‖ - 1 / 2| / (L * ε) := by
      rw [le_div_iff₀ (by norm_num [L, ε])]
      linarith [neg_le_abs (‖WithLp.ofLp x₀‖ - 1 / 2)]
    rw [literalShellBump_def, max_eq_left (sub_nonpos.mpr hdiv), mul_zero]
  have h1_shell : literalShellBump d L ε x₁ = ε := by
    rw [literalShellBump_def, hx₁_norm, sub_self, abs_zero, zero_div, sub_zero,
      max_eq_right zero_le_one, mul_one]
  have hgen : ∀ μ : EuclideanSpace ℝ (Fin d) → ℝ, μ x₀ = 0 → μ x₁ = ε →
      L * dist x₀ x₁ < |μ x₀ - μ x₁| ∧ ¬ LipschitzWith L.toNNReal μ := by
    intro μ h0 h1
    refine ⟨?_, fun hLip ↦ ?_⟩
    · rw [h0, h1, hd_dist]; norm_num [L, ε]
    · have hle : |μ x₀ - μ x₁| ≤ L * dist x₀ x₁ := by
        simpa [Real.dist_eq, Real.coe_toNNReal L (by norm_num [L])] using hLip.dist_le_mul x₀ x₁
      rw [h0, h1, hd_dist] at hle
      norm_num [L, ε] at hle
  refine ⟨hgen, fun x hx ↦ ?_, h1_shell, fun x hx ↦ ?_, (hgen _ h0_shell h1_shell).2⟩
  · have hx_norm := (hnorm_of_cube (by norm_num [L, ε])).mp hx
    have hdiv : 1 ≤ |‖WithLp.ofLp x‖ - 1 / 2| / (L * ε) := by
      rw [le_div_iff₀ (by norm_num [L, ε])]
      linarith [neg_le_abs (‖WithLp.ofLp x‖ - 1 / 2)]
    rw [literalShellBump_def, max_eq_left (sub_nonpos.mpr hdiv), mul_zero]
  · have hnot : ¬ ‖WithLp.ofLp x‖ ≤ 1 / 2 + L * ε := by
      rwa [← hnorm_of_cube (by norm_num [L, ε])]
    have hlt : 1 / 2 + L * ε < ‖WithLp.ofLp x‖ := lt_of_not_ge hnot
    have hdiv : 1 ≤ |‖WithLp.ofLp x‖ - 1 / 2| / (L * ε) := by
      rw [le_div_iff₀ (by norm_num [L, ε])]
      linarith [le_abs_self (‖WithLp.ofLp x‖ - 1 / 2)]
    rw [literalShellBump_def, max_eq_left (sub_nonpos.mpr hdiv), mul_zero]

/-- Counterexample to the literal statement of the minimax lower bound: for `d = 1`, `n = 1`,
`L = 10⁻⁴`, `π_b = 1_{[-1/2, 1/2]}`, and `π_e ≡ 1`, the literal threshold `n ≥ 2^{1-d} L^2`
holds and the literal RHS exceeds `(1 + L)^2 > 1`, whereas the zero estimator achieves MSE
`≤ 4 * L^2 ≤ 1` on the `μ(0) = 0` Lipschitz family (and `≤ (1 + L)^2` on the `|μ| ≤ 1` family). -/
theorem theorem4_literal_counterexample :
    let d : ℕ := 1
    let n : ℕ := 1
    let L : ℝ := (10 : ℝ)⁻¹ ^ 4
    let π_b : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
      if ∀ k : Fin d, x k ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) then 1 else 0
    let π_e : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ 1
    let rhs : ℝ := (1 / 16 : ℝ) * (∫ x, π_e x * noOverlapInd π_b x ∂unifCubeLaw d) ^ 2 *
      (2 * (n : ℝ)) ^ (-(2 : ℝ) / ((d : ℝ) + 2)) * (4 * L) ^ (-(2 * (d : ℝ)) / ((d : ℝ) + 2))
    (n : ℝ) ≥ (2 : ℝ) ^ ((1 : ℝ) - d) * L ^ 2 ∧
    (∫ x, π_e x * noOverlapInd π_b x ∂unifCubeLaw d) = 1 / 2 ∧
    (1 + L) ^ 2 < rhs ∧
    1 < rhs ∧
    (∀ P : Measure (EuclideanSpace ℝ (Fin d) × ℝ), [IsProbabilityMeasure P] →
      P.map Prod.fst = unifCubeLaw d →
      (∃ μ, LipschitzWith L.toNNReal μ ∧ HasCondMean P μ ∧ μ 0 = 0) →
      ∫ _, ((0 : ℝ) - psi2Inf (lipschitzFamily π_b P L) π_b π_e) ^ 2 ∂obsProdLaw n π_b P ≤
        4 * L ^ 2 ∧
      ∫ _, ((0 : ℝ) - psi2Inf (lipschitzFamily π_b P L) π_b π_e) ^ 2 ∂obsProdLaw n π_b P <
        rhs) ∧
    (∀ P : Measure (EuclideanSpace ℝ (Fin d) × ℝ), [IsProbabilityMeasure P] →
      P.map Prod.fst = unifCubeLaw d →
      (∃ μ, LipschitzWith L.toNNReal μ ∧ HasCondMean P μ ∧ ∀ x ∈ cube d 1, |μ x| ≤ 1) →
      ∫ _, ((0 : ℝ) - psi2Inf (lipschitzFamily π_b P L) π_b π_e) ^ 2 ∂obsProdLaw n π_b P ≤
        (1 + L) ^ 2 ∧
      ∫ _, ((0 : ℝ) - psi2Inf (lipschitzFamily π_b P L) π_b π_e) ^ 2 ∂obsProdLaw n π_b P <
        rhs) := by
  intro d n L π_b π_e rhs
  have hπb_meas : Measurable π_b := by
    refine Measurable.ite ?_ measurable_const measurable_const
    rw [← cube_def d (1 / 2)]
    exact measurableSet_cube d (1 / 2)
  have hπb_Icc : ∀ x, π_b x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
    dsimp [π_b]; split_ifs <;> norm_num
  have hπb_nonneg : ∀ x, 0 ≤ π_b x := fun x ↦ (hπb_Icc x).1
  have hsupp : overlapSet π_b = cube d (1 / 2) := by
    ext x; dsimp [π_b]; rw [mem_overlapSet_iff, mem_cube_iff]; split_ifs with h
    · simpa [one_div] using h
    · simpa [one_div] using h
  have hno : noOverlapSet π_b = (cube d (1 / 2))ᶜ := by
    rw [← compl_overlapSet_eq_noOverlapSet hπb_nonneg, hsupp]
  have hint_no : (∫ x, π_e x * noOverlapInd π_b x ∂unifCubeLaw d) = 1 / 2 := by
    have hfun : (fun x ↦ π_e x * noOverlapInd π_b x) =
        (noOverlapSet π_b).indicator (fun _ ↦ (1 : ℝ)) := by
      ext x; by_cases hx : x ∈ noOverlapSet π_b <;> simp [π_e, noOverlapInd_def, hx]
    rw [hfun, integral_indicator (measurableSet_noOverlapSet hπb_meas), setIntegral_const,
      smul_eq_mul, mul_one, hno, measureReal_compl (measurableSet_cube d (1 / 2)), probReal_univ,
      unifCubeLaw_real_cube_half d]
    norm_num [d]
  have hrhs_gt : (1 + L) ^ 2 < rhs := by
    have hpow_simp : (2 * (1 : ℝ)) ^ (-(2 : ℝ) / 3) * (4 * L) ^ (-(2 : ℝ) / 3) =
        (1250 : ℝ) ^ ((2 : ℝ) / 3) := by
      have hmul : (2 * (1 : ℝ)) * (4 * L) = 1 / 1250 := by norm_num [L]
      rw [← Real.mul_rpow (by norm_num) (by positivity), hmul,
        show (-(2 : ℝ) / 3 : ℝ) = -((2 : ℝ) / 3) by ring, Real.rpow_neg (by norm_num),
        one_div, inv_rpow (by norm_num), inv_inv]
    have h1250 : (100 : ℝ) < (1250 : ℝ) ^ ((2 : ℝ) / 3) := by
      have h1000 : ((1000 : ℝ)) ^ ((2 : ℝ) / 3) = 100 := by
        rw [show (1000 : ℝ) = (10 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [← h1000]
      exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
    have h1L : (1 + L) ^ 2 < 100 / 64 := by norm_num [L]
    have hrhs_eq : rhs = (1 / 64 : ℝ) * (1250 : ℝ) ^ ((2 : ℝ) / 3) := by
      dsimp only [rhs]
      rw [hint_no]
      dsimp only [d, n]
      rw [show (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ 2 = 1 / 64 by norm_num,
        show (2 * ((1 : ℕ) : ℝ)) = 2 * (1 : ℝ) by norm_num,
        show ((1 : ℕ) : ℝ) + 2 = 3 by norm_num,
        show -(2 * (1 : ℝ)) / 3 = -((2 : ℝ) / 3) by ring,
        show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring]
      rw [show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring] at hpow_simp
      calc (1 / 64 : ℝ) * (2 * (1 : ℝ)) ^ (-((2 : ℝ) / 3)) * (4 * L) ^ (-((2 : ℝ) / 3))
          = (1 / 64 : ℝ) * ((2 * (1 : ℝ)) ^ (-((2 : ℝ) / 3)) * (4 * L) ^ (-((2 : ℝ) / 3))) := by
            ring
        _ = (1 / 64 : ℝ) * (1250 : ℝ) ^ ((2 : ℝ) / 3) := by rw [hpow_simp]
    calc (1 + L) ^ 2 < 100 / 64 := h1L
      _ = (1 / 64 : ℝ) * 100 := by norm_num
      _ < (1 / 64 : ℝ) * (1250 : ℝ) ^ ((2 : ℝ) / 3) := by nlinarith
      _ = rhs := hrhs_eq.symm
  have h1_lt : 1 < rhs := by
    have h1L : (1 : ℝ) ≤ (1 + L) ^ 2 := by nlinarith [show 0 ≤ L by norm_num [L]]
    linarith
  refine ⟨by norm_num [d, n, L], hint_no, hrhs_gt, h1_lt, ?_, ?_⟩
  · intro P hP hfst ⟨μ, hLip, hcm, h0⟩
    have : IsProbabilityMeasure (obsProdLaw n π_b P) :=
      isProbabilityMeasure_obsProdLaw n hπb_meas hπb_Icc
    have hpsi := psi2Inf_abs_le_of_unifCube (d := d) (by norm_num [L]) hπb_meas hπb_nonneg hsupp
      measurable_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) hLip hcm hfst
      (fun _ hx ↦ mcShaneLower_abs_le_of_zero (by norm_num [L]) hsupp hLip h0 hx)
    simp only [d, Nat.cast_one, Real.sqrt_one, one_mul] at hpsi
    have hmse : ∫ _, ((0 : ℝ) - psi2Inf (lipschitzFamily π_b P L) π_b π_e) ^ 2
        ∂obsProdLaw n π_b P = (psi2Inf (lipschitzFamily π_b P L) π_b π_e) ^ 2 := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul, zero_sub, neg_sq]
    rw [hmse]
    have hsq : (psi2Inf (lipschitzFamily π_b P L) π_b π_e) ^ 2 ≤ L ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq'
        (by linarith [abs_nonneg (psi2Inf (lipschitzFamily π_b P L) π_b π_e)]) hpsi
    have h4 : L ^ 2 ≤ 4 * L ^ 2 := by nlinarith [sq_nonneg L]
    have hL1 : 4 * L ^ 2 ≤ 1 := by norm_num [L]
    exact ⟨hsq.trans h4, (hsq.trans h4).trans_lt (hL1.trans_lt h1_lt)⟩
  · intro P hP hfst ⟨μ, hLip, hcm, hbdd⟩
    have : IsProbabilityMeasure (obsProdLaw n π_b P) :=
      isProbabilityMeasure_obsProdLaw n hπb_meas hπb_Icc
    have hpsi := psi2Inf_abs_le_of_unifCube (d := d) (by norm_num [L]) hπb_meas hπb_nonneg hsupp
      measurable_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) hLip hcm hfst
      (fun _ hx ↦ mcShaneLower_abs_le_of_bdd (by norm_num [L]) hsupp hLip hbdd hx)
    simp only [d, Nat.cast_one, Real.sqrt_one, one_mul] at hpsi
    have hmse : ∫ _, ((0 : ℝ) - psi2Inf (lipschitzFamily π_b P L) π_b π_e) ^ 2
        ∂obsProdLaw n π_b P = (psi2Inf (lipschitzFamily π_b P L) π_b π_e) ^ 2 := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul, zero_sub, neg_sq]
    rw [hmse]
    have hsq : (psi2Inf (lipschitzFamily π_b P L) π_b π_e) ^ 2 ≤ (1 + L) ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq'
        (by linarith [abs_nonneg (psi2Inf (lipschitzFamily π_b P L) π_b π_e)]) hpsi
    exact ⟨hsq, hsq.trans_lt hrhs_gt⟩

/-- For any dimension `d ≥ 1` and any bound `M : ℝ`, the inverted literal threshold
`1 ≥ 2^{1 - d} L^2` allows arbitrarily small `L > 0` where the literal RHS exceeds `M` while the
zero estimator has MSE at most `d * L^2 ≤ 1`. -/
theorem theorem4_literal_threshold_inverted (d : ℕ) [NeZero d] (M : ℝ) :
    let π_b : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
      if ∀ k : Fin d, x k ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) then 1 else 0
    let π_e : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ 1
    ∃ L > 0, (1 : ℝ) ≥ (2 : ℝ) ^ ((1 : ℝ) - d) * L ^ 2 ∧
      M < (1 / 16 : ℝ) * (∫ x, π_e x * noOverlapInd π_b x ∂unifCubeLaw d) ^ 2 *
        (2 * (1 : ℝ)) ^ (-(2 : ℝ) / ((d : ℝ) + 2)) *
        (4 * L) ^ (-(2 * (d : ℝ)) / ((d : ℝ) + 2)) ∧
      (∀ P : Measure (EuclideanSpace ℝ (Fin d) × ℝ), [IsProbabilityMeasure P] →
        P.map Prod.fst = unifCubeLaw d →
        (∃ μ, LipschitzWith L.toNNReal μ ∧ HasCondMean P μ ∧ μ 0 = 0) →
        ∫ _, ((0 : ℝ) - psi2Inf (lipschitzFamily π_b P L) π_b π_e) ^ 2 ∂obsProdLaw 1 π_b P ≤
          (d : ℝ) * L ^ 2 ∧ (d : ℝ) * L ^ 2 ≤ 1) := by
  intro π_b π_e
  have hd_pos : 0 < d := NeZero.pos d
  have hd_real : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd_pos
  have hπb_meas : Measurable π_b := by
    refine Measurable.ite ?_ measurable_const measurable_const
    rw [← cube_def d (1 / 2)]
    exact measurableSet_cube d (1 / 2)
  have hπb_Icc : ∀ x, π_b x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
    dsimp [π_b]; split_ifs <;> norm_num
  have hπb_nonneg : ∀ x, 0 ≤ π_b x := fun x ↦ (hπb_Icc x).1
  have hsupp : overlapSet π_b = cube d (1 / 2) := by
    ext x; dsimp [π_b]; rw [mem_overlapSet_iff, mem_cube_iff]; split_ifs with h
    · simpa [one_div] using h
    · simpa [one_div] using h
  have hno : noOverlapSet π_b = (cube d (1 / 2))ᶜ := by
    rw [← compl_overlapSet_eq_noOverlapSet hπb_nonneg, hsupp]
  let mass : ℝ := ∫ x, π_e x * noOverlapInd π_b x ∂unifCubeLaw d
  have hmass_eq : mass = 1 - (2⁻¹ : ℝ) ^ d := by
    dsimp only [mass]
    have hfun : (fun x ↦ π_e x * noOverlapInd π_b x) =
        (noOverlapSet π_b).indicator (fun _ ↦ (1 : ℝ)) := by
      ext x; by_cases hx : x ∈ noOverlapSet π_b <;> simp [π_e, noOverlapInd_def, hx]
    rw [hfun, integral_indicator (measurableSet_noOverlapSet hπb_meas), setIntegral_const,
      smul_eq_mul, mul_one, hno, measureReal_compl (measurableSet_cube d (1 / 2)), probReal_univ,
      unifCubeLaw_real_cube_half d]
  have hmass_pos : 0 < mass := by
    rw [hmass_eq]
    have hlt : (2⁻¹ : ℝ) ^ d < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hd_pos.ne'
    linarith
  let C : ℝ := (1 / 16 : ℝ) * mass ^ 2 * (2 : ℝ) ^ (-(2 : ℝ) / ((d : ℝ) + 2))
  have hC_pos : 0 < C := by positivity
  let target : ℝ := max 1 ((M + 1) / C)
  have htarget_pos : 0 < target := lt_max_of_lt_left zero_lt_one
  let p : ℝ := (2 * (d : ℝ)) / ((d : ℝ) + 2)
  have hp_pos : 0 < p := by positivity
  let L0 : ℝ := 4⁻¹ * target ^ (-p⁻¹)
  let L : ℝ := min (1 / Real.sqrt d) (min 1 L0)
  have hL_pos : 0 < L := by
    refine lt_min (div_pos zero_lt_one (Real.sqrt_pos.mpr (by positivity)))
      (lt_min zero_lt_one (by positivity))
  have hL_le1 : L ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hL_sqrt : L ≤ 1 / Real.sqrt d := min_le_left _ _
  have hL_L0 : L ≤ L0 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨L, hL_pos, ?_, ?_, ?_⟩
  · have h2le : (2 : ℝ) ^ ((1 : ℝ) - d) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
    have hL2 : L ^ 2 ≤ 1 := by nlinarith
    nlinarith
  · have h4L : 4 * L ≤ target ^ (-p⁻¹) := by dsimp only [L0] at hL_L0; linarith
    have hpow_ge : target ≤ (4 * L) ^ (-p) := by
      have h1 : (4 * L) ^ (-p) ≥ (target ^ (-p⁻¹)) ^ (-p) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
        refine inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) h4L hp_pos.le)
      have h2 : (target ^ (-p⁻¹)) ^ (-p) = target := by
        rw [← Real.rpow_mul htarget_pos.le, neg_mul_neg, inv_mul_cancel₀ hp_pos.ne',
          Real.rpow_one]
      linarith
    have hmul_gt : M + 1 ≤ C * (4 * L) ^ (-p) := by
      calc M + 1 = C * ((M + 1) / C) := by field_simp [hC_pos.ne']
        _ ≤ C * target := mul_le_mul_of_nonneg_left (le_max_right _ _) hC_pos.le
        _ ≤ C * (4 * L) ^ (-p) := mul_le_mul_of_nonneg_left hpow_ge hC_pos.le
    have h_eq : (1 / 16 : ℝ) * mass ^ 2 * (2 * (1 : ℝ)) ^ (-(2 : ℝ) / ((d : ℝ) + 2)) *
        (4 * L) ^ (-(2 * (d : ℝ)) / ((d : ℝ) + 2)) = C * (4 * L) ^ (-p) := by
      dsimp only [C, p]; rw [mul_one, neg_div, neg_div]
    linarith
  · intro P hP hfst ⟨μ, hLip, hcm, h0⟩
    have : IsProbabilityMeasure (obsProdLaw 1 π_b P) :=
      isProbabilityMeasure_obsProdLaw 1 hπb_meas hπb_Icc
    have hpsi := psi2Inf_abs_le_of_unifCube hL_pos.le hπb_meas hπb_nonneg hsupp
      measurable_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) hLip hcm hfst
      (fun _ hx ↦ mcShaneLower_abs_le_of_zero hL_pos.le hsupp hLip h0 hx)
    rw [one_mul] at hpsi
    have hmse : ∫ _, ((0 : ℝ) - psi2Inf (lipschitzFamily π_b P L) π_b π_e) ^ 2
        ∂obsProdLaw 1 π_b P = (psi2Inf (lipschitzFamily π_b P L) π_b π_e) ^ 2 := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul, zero_sub, neg_sq]
    rw [hmse]
    have hsq : (psi2Inf (lipschitzFamily π_b P L) π_b π_e) ^ 2 ≤ (d : ℝ) * L ^ 2 := by
      calc (psi2Inf (lipschitzFamily π_b P L) π_b π_e) ^ 2
          = |psi2Inf (lipschitzFamily π_b P L) π_b π_e| ^ 2 := (sq_abs _).symm
        _ ≤ (Real.sqrt d * L) ^ 2 :=
            sq_le_sq' (by linarith [abs_nonneg (psi2Inf (lipschitzFamily π_b P L) π_b π_e)]) hpsi
        _ = (d : ℝ) * L ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    have hd_sq : (d : ℝ) * L ^ 2 ≤ 1 := by
      have hL_le : Real.sqrt d * L ≤ 1 := by
        calc Real.sqrt d * L ≤ Real.sqrt d * (1 / Real.sqrt d) :=
              mul_le_mul_of_nonneg_left hL_sqrt (Real.sqrt_nonneg d)
          _ = 1 := mul_one_div_cancel (Real.sqrt_pos.mpr (by positivity)).ne'
      calc (d : ℝ) * L ^ 2 = (Real.sqrt d * L) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
        _ ≤ 1 ^ 2 := sq_le_sq' (by linarith [mul_nonneg (Real.sqrt_nonneg d) hL_pos.le]) hL_le
        _ = 1 := one_pow 2
    exact ⟨hsq, hd_sq⟩

end ErratumThree

/-! ### Repaired minimax lower bound and joint non-vacuity witness -/

section RepairedTheorem4

/-- Canonical Gaussian-shift OPE model class on `ℝ^d × ℝ` with $X \sim \mathrm{Unif}[-1, 1]^d$
and unit-variance Gaussian outcomes having an $L$-Lipschitz conditional mean. -/
def opeModelClass (d : ℕ) (L : ℝ) : Set (Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :=
  {P | ∃ (μ : EuclideanSpace ℝ (Fin d) → ℝ) (hμ : Measurable μ),
    LipschitzWith L.toNNReal μ ∧ P = gaussianShiftLaw (unifCubeLaw d) μ hμ 1}

/-- Membership characterization for `opeModelClass`. -/
@[simp]
theorem mem_opeModelClass_iff {d : ℕ} {L : ℝ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} :
    P ∈ opeModelClass d L ↔
      ∃ (μ : EuclideanSpace ℝ (Fin d) → ℝ) (hμ : Measurable μ),
        LipschitzWith L.toNNReal μ ∧ P = gaussianShiftLaw (unifCubeLaw d) μ hμ 1 := by rfl

/-- Origin-normalized Gaussian-shift OPE model class requiring $\mu_P(0) = 0$. -/
def opeModelClassZeroAtOrigin (d : ℕ) (L : ℝ) :
    Set (Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :=
  {P | ∃ (μ : EuclideanSpace ℝ (Fin d) → ℝ) (hμ : Measurable μ),
    LipschitzWith L.toNNReal μ ∧ μ 0 = 0 ∧ P = gaussianShiftLaw (unifCubeLaw d) μ hμ 1}

/-- Membership characterization for `opeModelClassZeroAtOrigin`. -/
@[simp]
theorem mem_opeModelClassZeroAtOrigin_iff {d : ℕ} {L : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} :
    P ∈ opeModelClassZeroAtOrigin d L ↔
      ∃ (μ : EuclideanSpace ℝ (Fin d) → ℝ) (hμ : Measurable μ),
        LipschitzWith L.toNNReal μ ∧ μ 0 = 0 ∧
        P = gaussianShiftLaw (unifCubeLaw d) μ hμ 1 := by rfl

/-- Extended-nonnegative mean-squared estimation error of `θhat` for `psi2Inf` at `P`. -/
noncomputable def mseENN {𝒳 : Type*} [MeasurableSpace 𝒳] [PseudoMetricSpace 𝒳]
    (n : ℕ) (π_b π_e : 𝒳 → ℝ) (L : ℝ)
    (θhat : (Fin n → 𝒳 × Bool × ℝ) → ℝ) (P : Measure (𝒳 × ℝ)) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal ((θhat z - psi2Inf (lipschitzFamily π_b P L) π_b π_e) ^ 2)
    ∂obsProdLaw n π_b P

/-- Definitional unfolding of `mseENN`. -/
theorem mseENN_def {𝒳 : Type*} [MeasurableSpace 𝒳] [PseudoMetricSpace 𝒳]
    (n : ℕ) (π_b π_e : 𝒳 → ℝ) (L : ℝ)
    (θhat : (Fin n → 𝒳 × Bool × ℝ) → ℝ) (P : Measure (𝒳 × ℝ)) :
    mseENN n π_b π_e L θhat P =
      ∫⁻ z, ENNReal.ofReal ((θhat z - psi2Inf (lipschitzFamily π_b P L) π_b π_e) ^ 2)
        ∂obsProdLaw n π_b P := by rfl

/-- Real-valued mean-squared estimation error of `θhat` for `psi2Inf` at `P`. -/
noncomputable def mseReal {𝒳 : Type*} [MeasurableSpace 𝒳] [PseudoMetricSpace 𝒳]
    (n : ℕ) (π_b π_e : 𝒳 → ℝ) (L : ℝ)
    (θhat : (Fin n → 𝒳 × Bool × ℝ) → ℝ) (P : Measure (𝒳 × ℝ)) : ℝ :=
  ∫ z, (θhat z - psi2Inf (lipschitzFamily π_b P L) π_b π_e) ^ 2 ∂obsProdLaw n π_b P

/-- Definitional unfolding of `mseReal`. -/
theorem mseReal_def {𝒳 : Type*} [MeasurableSpace 𝒳] [PseudoMetricSpace 𝒳]
    (n : ℕ) (π_b π_e : 𝒳 → ℝ) (L : ℝ)
    (θhat : (Fin n → 𝒳 × Bool × ℝ) → ℝ) (P : Measure (𝒳 × ℝ)) :
    mseReal n π_b π_e L θhat P =
      ∫ z, (θhat z - psi2Inf (lipschitzFamily π_b P L) π_b π_e) ^ 2
        ∂obsProdLaw n π_b P := by rfl

private lemma twoPoint_pinsker_prob_ge {𝒳 : Type*} [MeasurableSpace 𝒳] [PseudoMetricSpace 𝒳]
    {n : ℕ} {π_b π_e : 𝒳 → ℝ} {L s : ℝ} {P₁ P₂ : Measure (𝒳 × ℝ)}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hπb : Measurable π_b) (hπb_Icc : ∀ x, π_b x ∈ Set.Icc (0 : ℝ) 1)
    (hsep : 2 * s ≤ dist (psi2Inf (lipschitzFamily π_b P₁ L) π_b π_e)
      (psi2Inf (lipschitzFamily π_b P₂ L) π_b π_e))
    (hkl : klDiv (obsProdLaw n π_b P₂) (obsProdLaw n π_b P₁) ≤ ENNReal.ofReal (1 / 2))
    {θhat : (Fin n → 𝒳 × Bool × ℝ) → ℝ} (hθhat : Measurable θhat) :
    (1 / 4 : ℝ) ≤
      max ((obsProdLaw n π_b P₁).real
            {z | s ≤ dist (θhat z) (psi2Inf (lipschitzFamily π_b P₁ L) π_b π_e)})
          ((obsProdLaw n π_b P₂).real
            {z | s ≤ dist (θhat z) (psi2Inf (lipschitzFamily π_b P₂ L) π_b π_e)}) := by
  have : IsProbabilityMeasure (obsProdLaw n π_b P₁) :=
    isProbabilityMeasure_obsProdLaw n hπb hπb_Icc
  have : IsProbabilityMeasure (obsProdLaw n π_b P₂) :=
    isProbabilityMeasure_obsProdLaw n hπb hπb_Icc
  have hfin : klDiv (obsProdLaw n π_b P₂) (obsProdLaw n π_b P₁) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl
  have hle : (klDiv (obsProdLaw n π_b P₂) (obsProdLaw n π_b P₁)).toReal ≤ 1 / 2 := by
    simpa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl
  have hmeas : MeasurableSet
      {z | s ≤ dist (θhat z) (psi2Inf (lipschitzFamily π_b P₁ L) π_b π_e)} :=
    measurableSet_le measurable_const (hθhat.dist measurable_const)
  have hpin := two_hypotheses_pinsker_lower_bound (obsProdLaw n π_b P₁) (obsProdLaw n π_b P₂)
    hsep hfin θhat hmeas
  have hsqrt : Real.sqrt ((klDiv (obsProdLaw n π_b P₂) (obsProdLaw n π_b P₁)).toReal / 2) ≤
      1 / 2 := by
    calc Real.sqrt ((klDiv (obsProdLaw n π_b P₂) (obsProdLaw n π_b P₁)).toReal / 2)
        ≤ Real.sqrt ((1 / 2 : ℝ) / 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 1 / 2 := by
          rw [show (1 / 2 : ℝ) / 2 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

private lemma mseReal_ge_sq_mul_prob {𝒳 : Type*} [MeasurableSpace 𝒳] [PseudoMetricSpace 𝒳]
    {n : ℕ} {π_b π_e : 𝒳 → ℝ} {L s : ℝ} (hs : 0 ≤ s) {P : Measure (𝒳 × ℝ)}
    {θhat : (Fin n → 𝒳 × Bool × ℝ) → ℝ}
    (hint : Integrable (fun z ↦ (θhat z - psi2Inf (lipschitzFamily π_b P L) π_b π_e) ^ 2)
      (obsProdLaw n π_b P)) :
    s ^ 2 * (obsProdLaw n π_b P).real
        {z | s ≤ dist (θhat z) (psi2Inf (lipschitzFamily π_b P L) π_b π_e)} ≤
      mseReal n π_b π_e L θhat P := by
  let θ := psi2Inf (lipschitzFamily π_b P L) π_b π_e
  have hset : {z | s ≤ dist (θhat z) θ} = {z | s ^ 2 ≤ (θhat z - θ) ^ 2} := by
    ext z
    simp only [Set.mem_ofPred_eq, Real.dist_eq]
    constructor
    · intro h
      calc s ^ 2 ≤ |θhat z - θ| ^ 2 := sq_le_sq' (by linarith) h
        _ = (θhat z - θ) ^ 2 := sq_abs _
    · intro h
      have h' : s ^ 2 ≤ |θhat z - θ| ^ 2 := by rwa [sq_abs]
      exact (sq_le_sq₀ hs (abs_nonneg _)).mp h'
  rw [hset, mseReal_def]
  exact mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) hint (s ^ 2)

private lemma mseENN_ge_sq_mul_prob {𝒳 : Type*} [MeasurableSpace 𝒳] [PseudoMetricSpace 𝒳]
    {n : ℕ} {π_b π_e : 𝒳 → ℝ} {L s : ℝ} (hs : 0 ≤ s) {P : Measure (𝒳 × ℝ)}
    {θhat : (Fin n → 𝒳 × Bool × ℝ) → ℝ} (hθhat : Measurable θhat) :
    ENNReal.ofReal (s ^ 2) * (obsProdLaw n π_b P)
        {z | s ≤ dist (θhat z) (psi2Inf (lipschitzFamily π_b P L) π_b π_e)} ≤
      mseENN n π_b π_e L θhat P := by
  let θ := psi2Inf (lipschitzFamily π_b P L) π_b π_e
  have hset : {z | s ≤ dist (θhat z) θ} =
      {z | ENNReal.ofReal (s ^ 2) ≤ ENNReal.ofReal ((θhat z - θ) ^ 2)} := by
    ext z
    simp only [Set.mem_ofPred_eq, Real.dist_eq, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)]
    constructor
    · intro h
      calc s ^ 2 ≤ |θhat z - θ| ^ 2 := sq_le_sq' (by linarith) h
        _ = (θhat z - θ) ^ 2 := sq_abs _
    · intro h
      have h' : s ^ 2 ≤ |θhat z - θ| ^ 2 := by rwa [sq_abs]
      exact (sq_le_sq₀ hs (abs_nonneg _)).mp h'
  have hm : AEMeasurable (fun z ↦ ENNReal.ofReal ((θhat z - θ) ^ 2)) (obsProdLaw n π_b P) :=
    (ENNReal.measurable_ofReal.comp ((hθhat.sub measurable_const).pow_const 2)).aemeasurable
  rw [hset, mseENN_def]
  exact mul_meas_ge_le_lintegral₀ hm (ENNReal.ofReal (s ^ 2))

/-- **Repaired minimax lower bound**: under `0 < n`, `0 < L`, `π_b` supported on `[-1/2, 1/2]^d`,
and bounded nonnegative `π_e`, every measurable estimator incurs minimax squared-error risk at
least `(1 / 16) * (cornerMass d π_e)^2 * (2^d / n)^{2 / (d + 2)} * L^{2d / (d + 2)}` in both
`mseENN` (unconditionally over all measurable estimators) and `mseReal` (on square-integrable
estimators). -/
theorem minimax_lower_bound_repaired (d : ℕ) [NeZero d] {n : ℕ} (hn : 0 < n)
    {L : ℝ} (hL : 0 < L) {π_b π_e : EuclideanSpace ℝ (Fin d) → ℝ}
    (hπb : Measurable π_b) (hπb_Icc : ∀ x, π_b x ∈ Set.Icc (0 : ℝ) 1)
    (hsupp : overlapSet π_b = cube d (1 / 2))
    (hπe : Measurable π_e) (hπe_nonneg : ∀ x, 0 ≤ π_e x) (hπe_bdd : ∃ C : ℝ, ∀ x, π_e x ≤ C) :
    let ε := repairedEps d n L
    let P₁ := gaussianShiftLaw (unifCubeLaw d) (fun _ ↦ 0) measurable_const 1
    let P₂ := gaussianShiftLaw (unifCubeLaw d) (bumpFn d L ε) (measurable_bumpFn d hL.le ε) 1
    let rate : ℝ := (1 / 16 : ℝ) * (cornerMass d π_e) ^ 2 *
      ((2 : ℝ) ^ d / n) ^ ((2 : ℝ) / ((d : ℝ) + 2)) *
      L ^ ((2 * (d : ℝ)) / ((d : ℝ) + 2))
    P₁ ∈ opeModelClass d L ∧ P₂ ∈ opeModelClass d L ∧
    (∀ θhat : (Fin n → EuclideanSpace ℝ (Fin d) × Bool × ℝ) → ℝ, Measurable θhat →
      ENNReal.ofReal rate ≤ max (mseENN n π_b π_e L θhat P₁) (mseENN n π_b π_e L θhat P₂) ∧
      ENNReal.ofReal rate ≤ ⨆ P : opeModelClass d L, mseENN n π_b π_e L θhat P.1) ∧
    ENNReal.ofReal rate ≤
      ⨅ θhat : {f : (Fin n → EuclideanSpace ℝ (Fin d) × Bool × ℝ) → ℝ // Measurable f},
        ⨆ P : opeModelClass d L, mseENN n π_b π_e L θhat.1 P.1 ∧
    (∀ θhat : (Fin n → EuclideanSpace ℝ (Fin d) × Bool × ℝ) → ℝ, Measurable θhat →
      Integrable (fun z ↦ (θhat z - psi2Inf (lipschitzFamily π_b P₁ L) π_b π_e) ^ 2)
        (obsProdLaw n π_b P₁) →
      Integrable (fun z ↦ (θhat z - psi2Inf (lipschitzFamily π_b P₂ L) π_b π_e) ^ 2)
        (obsProdLaw n π_b P₂) →
      rate ≤ max (mseReal n π_b π_e L θhat P₁) (mseReal n π_b π_e L θhat P₂)) ∧
    (∀ θhat : (Fin n → EuclideanSpace ℝ (Fin d) × Bool × ℝ) → ℝ, Measurable θhat →
      (∀ P ∈ opeModelClass d L,
        Integrable (fun z ↦ (θhat z - psi2Inf (lipschitzFamily π_b P L) π_b π_e) ^ 2)
          (obsProdLaw n π_b P)) →
      BddAbove (Set.range fun P : opeModelClass d L ↦ mseReal n π_b π_e L θhat P.1) →
      rate ≤ ⨆ P : opeModelClass d L, mseReal n π_b π_e L θhat P.1) := by
  intro ε P₁ P₂ rate
  have hπb_nonneg : ∀ x, 0 ≤ π_b x := fun x ↦ (hπb_Icc x).1
  have hε_nonneg : 0 ≤ ε := repairedEps_nonneg d n hL.le
  have hP₁_mem : P₁ ∈ opeModelClass d L :=
    ⟨fun _ ↦ 0, measurable_const, LipschitzWith.const' 0, rfl⟩
  have hP₂_mem : P₂ ∈ opeModelClass d L :=
    ⟨bumpFn d L ε, measurable_bumpFn d hL.le ε, lipschitzWith_bumpFn d hL.le ε, rfl⟩
  let s : ℝ := (1 / 2 : ℝ) * ε * cornerMass d π_e
  have hs_nonneg : 0 ≤ s := mul_nonneg (mul_nonneg (by norm_num) hε_nonneg)
    (cornerMass_nonneg hπe_nonneg)
  have hsep : 2 * s ≤ dist (psi2Inf (lipschitzFamily π_b P₁ L) π_b π_e)
      (psi2Inf (lipschitzFamily π_b P₂ L) π_b π_e) := by
    have h := psi2Inf_bumpFn_sub_zero_ge d hL.le hε_nonneg hπb hπb_nonneg hsupp hπe hπe_nonneg
      hπe_bdd
    have h2s : 2 * s = ε * cornerMass d π_e := by dsimp [s]; ring
    rw [h2s, Real.dist_eq, abs_sub_comm]
    exact h.trans (le_abs_self _)
  have hkl : klDiv (obsProdLaw n π_b P₂) (obsProdLaw n π_b P₁) ≤ ENNReal.ofReal (1 / 2) :=
    klDiv_obsProdLaw_repairedEps_le d hn hL hπb hπb_Icc hsupp
  have hrate_eq : rate = (1 / 4 : ℝ) * s ^ 2 := by
    dsimp only [rate, s, ε]
    rw [mul_pow, mul_pow, repairedEps_sq d n hL.le]
    ring
  have henn_bound : ∀ θhat : (Fin n → EuclideanSpace ℝ (Fin d) × Bool × ℝ) → ℝ,
      Measurable θhat →
      ENNReal.ofReal rate ≤ max (mseENN n π_b π_e L θhat P₁) (mseENN n π_b π_e L θhat P₂) := by
    intro θhat hθhat
    have : IsProbabilityMeasure (obsProdLaw n π_b P₁) :=
      isProbabilityMeasure_obsProdLaw n hπb hπb_Icc
    have : IsProbabilityMeasure (obsProdLaw n π_b P₂) :=
      isProbabilityMeasure_obsProdLaw n hπb hπb_Icc
    have hprob := twoPoint_pinsker_prob_ge hπb hπb_Icc hsep hkl hθhat
    have hprob_enn : ENNReal.ofReal (1 / 4 : ℝ) ≤
        max ((obsProdLaw n π_b P₁)
              {z | s ≤ dist (θhat z) (psi2Inf (lipschitzFamily π_b P₁ L) π_b π_e)})
            ((obsProdLaw n π_b P₂)
              {z | s ≤ dist (θhat z) (psi2Inf (lipschitzFamily π_b P₂ L) π_b π_e)}) := by
      have h0 : ENNReal.ofReal (1 / 4 : ℝ) ≤ ENNReal.ofReal (max _ _) :=
        ENNReal.ofReal_le_ofReal hprob
      rwa [ENNReal.ofReal_max, measureReal_def, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _),
        ENNReal.ofReal_toReal (measure_ne_top _ _)] at h0
    have hmark1 := mseENN_ge_sq_mul_prob (π_b := π_b) (π_e := π_e) (L := L) (P := P₁) hs_nonneg
      hθhat
    have hmark2 := mseENN_ge_sq_mul_prob (π_b := π_b) (π_e := π_e) (L := L) (P := P₂) hs_nonneg
      hθhat
    calc ENNReal.ofReal rate = ENNReal.ofReal (s ^ 2) * ENNReal.ofReal (1 / 4 : ℝ) := by
          rw [hrate_eq, ← ENNReal.ofReal_mul (sq_nonneg s), mul_comm]
      _ ≤ ENNReal.ofReal (s ^ 2) * max ((obsProdLaw n π_b P₁) _) ((obsProdLaw n π_b P₂) _) :=
          mul_le_mul_right hprob_enn _
      _ = max (ENNReal.ofReal (s ^ 2) * (obsProdLaw n π_b P₁) _)
            (ENNReal.ofReal (s ^ 2) * (obsProdLaw n π_b P₂) _) := mul_max_of_nonneg _ _ (by simp)
      _ ≤ max (mseENN n π_b π_e L θhat P₁) (mseENN n π_b π_e L θhat P₂) :=
          max_le_max hmark1 hmark2
  have hreal_bound : ∀ θhat : (Fin n → EuclideanSpace ℝ (Fin d) × Bool × ℝ) → ℝ,
      Measurable θhat →
      Integrable (fun z ↦ (θhat z - psi2Inf (lipschitzFamily π_b P₁ L) π_b π_e) ^ 2)
        (obsProdLaw n π_b P₁) →
      Integrable (fun z ↦ (θhat z - psi2Inf (lipschitzFamily π_b P₂ L) π_b π_e) ^ 2)
        (obsProdLaw n π_b P₂) →
      rate ≤ max (mseReal n π_b π_e L θhat P₁) (mseReal n π_b π_e L θhat P₂) := by
    intro θhat hθhat hi1 hi2
    have hprob := twoPoint_pinsker_prob_ge hπb hπb_Icc hsep hkl hθhat
    have hm1 := mseReal_ge_sq_mul_prob (π_b := π_b) (π_e := π_e) (L := L) hs_nonneg hi1
    have hm2 := mseReal_ge_sq_mul_prob (π_b := π_b) (π_e := π_e) (L := L) hs_nonneg hi2
    calc rate = s ^ 2 * (1 / 4 : ℝ) := by rw [hrate_eq]; ring
      _ ≤ s ^ 2 * max ((obsProdLaw n π_b P₁).real _) ((obsProdLaw n π_b P₂).real _) :=
          mul_le_mul_of_nonneg_left hprob (sq_nonneg s)
      _ = max (s ^ 2 * (obsProdLaw n π_b P₁).real _) (s ^ 2 * (obsProdLaw n π_b P₂).real _) :=
          mul_max_of_nonneg _ _ (sq_nonneg s)
      _ ≤ max (mseReal n π_b π_e L θhat P₁) (mseReal n π_b π_e L θhat P₂) := max_le_max hm1 hm2
  refine ⟨hP₁_mem, hP₂_mem, fun θhat hθhat ↦ ⟨henn_bound θhat hθhat, ?_⟩, ?_, hreal_bound, ?_⟩
  · exact (henn_bound θhat hθhat).trans (max_le
      (le_iSup (fun P : opeModelClass d L ↦ mseENN n π_b π_e L θhat P.1) ⟨P₁, hP₁_mem⟩)
      (le_iSup (fun P : opeModelClass d L ↦ mseENN n π_b π_e L θhat P.1) ⟨P₂, hP₂_mem⟩))
  · refine le_iInf fun θhat ↦ ?_
    exact (henn_bound θhat.1 θhat.2).trans (max_le
      (le_iSup (fun P : opeModelClass d L ↦ mseENN n π_b π_e L θhat.1 P.1) ⟨P₁, hP₁_mem⟩)
      (le_iSup (fun P : opeModelClass d L ↦ mseENN n π_b π_e L θhat.1 P.1) ⟨P₂, hP₂_mem⟩))
  · intro θhat hθhat hint hbdd
    exact (hreal_bound θhat hθhat (hint P₁ hP₁_mem) (hint P₂ hP₂_mem)).trans (max_le
      (le_ciSup hbdd ⟨P₁, hP₁_mem⟩) (le_ciSup hbdd ⟨P₂, hP₂_mem⟩))

/-- Repaired minimax lower bound over the origin-normalized model `opeModelClassZeroAtOrigin`
under the sharp threshold `n ≥ 2^d * (2 / √d)^{d+2} / L^2`, where the constant estimator `0`
witnesses nonemptiness of the bounded-risk measurable estimator class. -/
theorem minimax_lower_bound_repaired_zeroAtOrigin (d : ℕ) [NeZero d] {n : ℕ} (hn : 0 < n)
    {L : ℝ} (hL : 0 < L)
    (hthr : (2 : ℝ) ^ d * (2 / Real.sqrt d) ^ (d + 2) / L ^ 2 ≤ n)
    {π_b π_e : EuclideanSpace ℝ (Fin d) → ℝ}
    (hπb : Measurable π_b) (hπb_Icc : ∀ x, π_b x ∈ Set.Icc (0 : ℝ) 1)
    (hsupp : overlapSet π_b = cube d (1 / 2))
    (hπe : Measurable π_e) (hπe_nonneg : ∀ x, 0 ≤ π_e x) (hπe_bdd : ∃ C : ℝ, ∀ x, π_e x ≤ C) :
    let ε := repairedEps d n L
    let P₁ := gaussianShiftLaw (unifCubeLaw d) (fun _ ↦ 0) measurable_const 1
    let P₂ := gaussianShiftLaw (unifCubeLaw d) (bumpFn d L ε) (measurable_bumpFn d hL.le ε) 1
    let Estim : Set ((Fin n → EuclideanSpace ℝ (Fin d) × Bool × ℝ) → ℝ) :=
      {θhat | Measurable θhat ∧
        (∀ P ∈ opeModelClassZeroAtOrigin d L,
          Integrable (fun z ↦ (θhat z - psi2Inf (lipschitzFamily π_b P L) π_b π_e) ^ 2)
            (obsProdLaw n π_b P)) ∧
        BddAbove (Set.range fun P : opeModelClassZeroAtOrigin d L ↦
          mseReal n π_b π_e L θhat P.1)}
    let rate : ℝ := (1 / 16 : ℝ) * (cornerMass d π_e) ^ 2 *
      ((2 : ℝ) ^ d / n) ^ ((2 : ℝ) / ((d : ℝ) + 2)) *
      L ^ ((2 * (d : ℝ)) / ((d : ℝ) + 2))
    P₁ ∈ opeModelClassZeroAtOrigin d L ∧ P₂ ∈ opeModelClassZeroAtOrigin d L ∧
    Estim.Nonempty ∧
    rate ≤ ⨅ θhat : Estim, ⨆ P : opeModelClassZeroAtOrigin d L,
      mseReal n π_b π_e L θhat.1 P.1 := by
  intro ε P₁ P₂ Estim rate
  have hπb_nonneg : ∀ x, 0 ≤ π_b x := fun x ↦ (hπb_Icc x).1
  have hP₁_mem : P₁ ∈ opeModelClassZeroAtOrigin d L :=
    ⟨fun _ ↦ 0, measurable_const, LipschitzWith.const' 0, rfl, rfl⟩
  have hP₂_mem : P₂ ∈ opeModelClassZeroAtOrigin d L :=
    ⟨bumpFn d L ε, measurable_bumpFn d hL.le ε, lipschitzWith_bumpFn d hL.le ε,
      bumpFn_repairedEps_zero_at_origin d hn hL hthr, rfl⟩
  rcases hπe_bdd with ⟨C, hC⟩
  have hzero_mem : (fun _ : Fin n → EuclideanSpace ℝ (Fin d) × Bool × ℝ ↦ (0 : ℝ)) ∈ Estim := by
    refine ⟨measurable_const, fun P hP ↦ ?_, ?_⟩
    · rcases hP with ⟨μ, hμ, _, _, rfl⟩
      have : IsProbabilityMeasure (obsProdLaw n π_b (gaussianShiftLaw (unifCubeLaw d) μ hμ 1)) :=
        isProbabilityMeasure_obsProdLaw n hπb hπb_Icc
      exact integrable_const _
    · refine ⟨(C * (Real.sqrt d * L)) ^ 2, ?_⟩
      rintro _ ⟨⟨P, ⟨μ, hμ, hLip, h0, rfl⟩⟩, rfl⟩
      have : IsProbabilityMeasure (obsProdLaw n π_b (gaussianShiftLaw (unifCubeLaw d) μ hμ 1)) :=
        isProbabilityMeasure_obsProdLaw n hπb hπb_Icc
      have hint := integrable_of_lipschitzWith_unifCubeLaw hL.le hLip
      have hcm := hasCondMean_gaussianShiftLaw hμ 1 hint
      have hfst : (gaussianShiftLaw (unifCubeLaw d) μ hμ 1).map Prod.fst = unifCubeLaw d :=
        gaussianShiftLaw_map_fst _ _ _ _
      have hpsi : |psi2Inf (lipschitzFamily π_b (gaussianShiftLaw (unifCubeLaw d) μ hμ 1) L)
          π_b π_e| ≤ C * (Real.sqrt d * L) :=
        psi2Inf_abs_le_of_unifCube hL.le hπb hπb_nonneg hsupp hπe hπe_nonneg hC hLip hcm hfst
          fun _ hx ↦ mcShaneLower_abs_le_of_zero hL.le hsupp hLip h0 hx
      dsimp only
      rw [mseReal_def, integral_const, probReal_univ, smul_eq_mul, one_mul, zero_sub, neg_sq,
        ← sq_abs]
      exact sq_le_sq' (by
        linarith [abs_nonneg (psi2Inf (lipschitzFamily π_b
          (gaussianShiftLaw (unifCubeLaw d) μ hμ 1) L) π_b π_e), hpsi]) hpsi
  have hmain := minimax_lower_bound_repaired d hn hL hπb hπb_Icc hsupp hπe hπe_nonneg ⟨C, hC⟩
  have : Nonempty Estim := ⟨⟨_, hzero_mem⟩⟩
  refine ⟨hP₁_mem, hP₂_mem, ⟨_, hzero_mem⟩, le_ciInf fun θhat ↦ ?_⟩
  rcases θhat.2 with ⟨hmeas, hint, hbdd⟩
  have htwo := hmain.2.2.2.2.1 θhat.1 hmeas (hint P₁ hP₁_mem) (hint P₂ hP₂_mem)
  exact htwo.trans (max_le (le_ciSup hbdd ⟨P₁, hP₁_mem⟩) (le_ciSup hbdd ⟨P₂, hP₂_mem⟩))

/-- Specialization of `minimax_lower_bound_repaired` to a constant evaluation policy `π_e ≡ c`,
exhibiting the explicit `n^{-2 / (d + 2)} L^{2d / (d + 2)}` convergence rate. -/
theorem minimax_lower_bound_repaired_const (d : ℕ) [NeZero d] {n : ℕ} (hn : 0 < n)
    {L c : ℝ} (hL : 0 < L) (hc : 0 ≤ c) {π_b : EuclideanSpace ℝ (Fin d) → ℝ}
    (hπb : Measurable π_b) (hπb_Icc : ∀ x, π_b x ∈ Set.Icc (0 : ℝ) 1)
    (hsupp : overlapSet π_b = cube d (1 / 2)) :
    let rate : ℝ := (1 / 16 : ℝ) * (c * (4⁻¹ : ℝ) ^ d) ^ 2 *
      ((2 : ℝ) ^ d) ^ ((2 : ℝ) / ((d : ℝ) + 2)) *
      (n : ℝ) ^ (-(2 : ℝ) / ((d : ℝ) + 2)) * L ^ ((2 * (d : ℝ)) / ((d : ℝ) + 2))
    ENNReal.ofReal rate ≤
      ⨅ θhat : {f : (Fin n → EuclideanSpace ℝ (Fin d) × Bool × ℝ) → ℝ // Measurable f},
        ⨆ P : opeModelClass d L, mseENN n π_b (fun _ ↦ c) L θhat.1 P.1 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmain := minimax_lower_bound_repaired d hn hL hπb hπb_Icc hsupp
    (π_e := fun _ ↦ c) measurable_const (fun _ ↦ hc) ⟨c, fun _ ↦ le_rfl⟩
  have hrate : (1 / 16 : ℝ) * (c * (4⁻¹ : ℝ) ^ d) ^ 2 *
      ((2 : ℝ) ^ d) ^ ((2 : ℝ) / ((d : ℝ) + 2)) *
      (n : ℝ) ^ (-(2 : ℝ) / ((d : ℝ) + 2)) * L ^ ((2 * (d : ℝ)) / ((d : ℝ) + 2)) =
      (1 / 16 : ℝ) * (cornerMass d (fun _ ↦ c)) ^ 2 *
        ((2 : ℝ) ^ d / n) ^ ((2 : ℝ) / ((d : ℝ) + 2)) *
        L ^ ((2 * (d : ℝ)) / ((d : ℝ) + 2)) := by
    rw [cornerMass_const_eq, Real.div_rpow (by positivity) hn'.le,
      show -(2 : ℝ) / ((d : ℝ) + 2) = -((2 : ℝ) / ((d : ℝ) + 2)) by ring,
      Real.rpow_neg hn'.le, div_eq_mul_inv]
    ring
  rw [hrate]
  exact hmain.2.2.2.1

/-- Joint intended-domain non-vacuity witness for `minimax_lower_bound_repaired` at `d = 1`,
`L = 1`, and `n = 10` (plus origin-normalized threshold compatibility at `n = 16`), verifying that
all hypotheses are jointly inhabited and that the lower bound and separation are strictly
positive. -/
theorem ratesLower_nonvacuity_witness :
    let π_b : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦
      if ∀ k : Fin 1, x k ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) then 1 else 0
    let π_e : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    let ε := repairedEps 1 10 1
    let P₁ := gaussianShiftLaw (unifCubeLaw 1) (fun _ ↦ 0) measurable_const 1
    let P₂ := gaussianShiftLaw (unifCubeLaw 1) (bumpFn 1 1 ε)
      (measurable_bumpFn 1 zero_le_one ε) 1
    let rate : ℝ := (1 / 16 : ℝ) * (cornerMass 1 π_e) ^ 2 *
      ((2 : ℝ) ^ 1 / (10 : ℕ)) ^ ((2 : ℝ) / ((1 : ℕ) + 2)) *
      (1 : ℝ) ^ ((2 * (1 : ℕ) : ℝ) / ((1 : ℕ) + 2))
    Measurable π_b ∧ (∀ x, π_b x ∈ Set.Icc (0 : ℝ) 1) ∧ overlapSet π_b = cube 1 (1 / 2) ∧
    Measurable π_e ∧ (∀ x, 0 ≤ π_e x) ∧ (∃ C : ℝ, ∀ x, π_e x ≤ C) ∧
    P₁ ∈ opeModelClass 1 1 ∧ P₂ ∈ opeModelClass 1 1 ∧ P₁ ≠ P₂ ∧
    0 < cornerMass 1 π_e ∧ 0 < rate ∧
    psi2Inf (lipschitzFamily π_b P₁ 1) π_b π_e <
      psi2Inf (lipschitzFamily π_b P₂ 1) π_b π_e ∧
    ENNReal.ofReal rate ≤
      ⨅ θhat : {f : (Fin 10 → EuclideanSpace ℝ (Fin 1) × Bool × ℝ) → ℝ // Measurable f},
        ⨆ P : opeModelClass 1 1, mseENN 10 π_b π_e 1 θhat.1 P.1 ∧
    ((2 : ℝ) ^ 1 * (2 / Real.sqrt 1) ^ (1 + 2) / (1 : ℝ) ^ 2 ≤ (16 : ℕ)) := by
  intro π_b π_e ε P₁ P₂ rate
  have hπb_meas : Measurable π_b := by
    refine Measurable.ite ?_ measurable_const measurable_const
    rw [← cube_def 1 (1 / 2)]
    exact measurableSet_cube 1 (1 / 2)
  have hπb_Icc : ∀ x, π_b x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
    dsimp [π_b]; split_ifs <;> norm_num
  have hπb_nonneg : ∀ x, 0 ≤ π_b x := fun x ↦ (hπb_Icc x).1
  have hsupp : overlapSet π_b = cube 1 (1 / 2) := by
    ext x; dsimp [π_b]; rw [mem_overlapSet_iff, mem_cube_iff]; split_ifs with h
    · simpa [one_div] using h
    · simpa [one_div] using h
  have hmain := minimax_lower_bound_repaired 1 (by norm_num : 0 < 10) one_pos
    hπb_meas hπb_Icc hsupp measurable_const (fun _ ↦ zero_le_one) ⟨1, fun _ ↦ le_rfl⟩
  have hcmass : 0 < cornerMass 1 π_e := by
    rw [show π_e = fun _ ↦ (1 : ℝ) from rfl, cornerMass_const_eq]
    norm_num
  have hε_pos : 0 < ε := repairedEps_pos 1 (by norm_num) one_pos
  have hsep : psi2Inf (lipschitzFamily π_b P₁ 1) π_b π_e <
      psi2Inf (lipschitzFamily π_b P₂ 1) π_b π_e := by
    have h := psi2Inf_bumpFn_sub_zero_ge 1 zero_le_one hε_pos.le hπb_meas hπb_nonneg hsupp
      measurable_const (fun _ ↦ zero_le_one) ⟨1, fun _ ↦ le_rfl⟩
    linarith [mul_pos hε_pos hcmass]
  have hne : P₁ ≠ P₂ := by
    intro heq
    rw [heq] at hsep
    exact lt_irrefl _ hsep
  have hrate_pos : 0 < rate := by dsimp [rate]; positivity
  have hthr16 : (2 : ℝ) ^ 1 * (2 / Real.sqrt 1) ^ (1 + 2) / (1 : ℝ) ^ 2 ≤ (16 : ℕ) := by
    norm_num
  exact ⟨hπb_meas, hπb_Icc, hsupp, measurable_const, fun _ ↦ zero_le_one, ⟨1, fun _ ↦ le_rfl⟩,
    hmain.1, hmain.2.1, hne, hcmass, hrate_pos, hsep, hmain.2.2.2.1, hthr16⟩

end RepairedTheorem4

end

end Papers.arxiv_2305_11812
