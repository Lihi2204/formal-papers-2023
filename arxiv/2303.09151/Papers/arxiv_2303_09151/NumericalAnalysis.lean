module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyung-Joo Moon, Chan-Byoung Chae,
   Mohamed-Slim Alouini, "Performance Analysis of Passive Retro-Reflector Based Tracking in
   Free-Space Optical Communications with Pointing Errors", arXiv:2303.09151 (v1),
   https://arxiv.org/abs/2303.09151, DOI: https://doi.org/10.1109/TVT.2023.3255894. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09151.ApproximatedMoment

/-!
# Section IV Physical System Witness (Table I) and Source Discrepancy Counterexamples

This module formalizes the concrete 4-CCR free-space optical fine-tracking deployment from
Section IV (`\label{sec5}`, Table I `\label{tbl}`) of `arXiv:2303.09151v1`, verifying joint
non-vacuity of the channel model, correlated Gamma-Gamma turbulence moments, Theorem 1, and
Theorem 2 on the paper's physical parameter set, and provides the compiling counterexamples for the
display discrepancies documented in `Papers/arxiv_2303_09151/README.md`.

## Main declarations

- `channelConstant_ne_paperChannelConstantApprox`,
  `table1_channelConstant_ne_paperChannelConstantApprox`: counterexamples to the omitted factor
  $\rho P_{\mathrm{GS}}$ and rounded numerical constant $1.34$ vs. $2 / 1.22^2$ in printed
  Eq. (8).
- `paperCosProductIntegralUnpermuted`, `cosProductIntegral_ne_paperCosProductIntegralUnpermuted`:
  counterexample to the unpermuted summand in printed Eq. (31).
- `paperApproxJointPointingMomentSumFromOne`,
  `approxJointPointingMomentIntegral_sub_paperSumFromOne`,
  `approxJointPointingMomentIntegral_ne_paperSumFromOne`: exact gap and counterexample for the
  lower summation index $\nu = 1$ in printed Eq. (28).
- `paperJointMomentPoly6`, `paperJointMomentPoly6_sub_jointMomentPoly6`,
  `jointMomentPoly6_ne_paperJointMomentPoly6`: exact gap and counterexample for the constant sign
  $+\frac{1}{3!}\frac{16\pi}{w^6}$ in printed Eq. (29d).
- `paperJointMomentPoly8`, `jointMomentPoly8_ne_paperJointMomentPoly8`: counterexample for the
  denominator $w^2$ in printed Eq. (29e).
- `table1Visibility`, `table1LinkDistance`, `table1ThresholdPower`, `table1CcrRadius`,
  `table1OgsRadius`, `table1ReflectionEffect`, `table1WeakAlpha`, `table1WeakBeta`,
  `table1StrongAlpha`, `table1StrongBeta`, `table1Correlation`, `table1CircularCcrRadius`,
  `table1CircularCcrAngle`, `table1CircularCcrVec`, `table1Beamwidth`, `table1JitterStd`,
  `table1MaxPointingLoss`, `table1_channel_and_moments_nonvacuous`,
  `table1_probabilistic_models_nonvacuous`: concrete physical 4-CCR circular deployment from
  Section IV (`Table I`) satisfying all hypotheses of Theorem 1, Theorem 2,
  correlated Kibble Gamma-Gamma fading, and $\alpha$-$\mu$ moment matching.

## Source correspondence

- Section II-A: Eq. (8) channel constant counterexamples.
- Section IV: Table I, Figs. 2–5 (`\label{ccr1}`–`\label{ccr4}`).
- Section III-C: Eqs. (28), (29d), (29e), (31) errata counterexamples.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Real

namespace Papers.arxiv_2303_09151

/-! ### Source Erratum Counterexamples for Eq. (8) -/

/-- Counterexample to printed Eq. (8): even when $\rho P_{\mathrm{GS}} = 1$
and all link parameters $a_{\mathrm{GS}}, a_{\mathrm{Re}}, z, \lambda$ are nonzero, the exact
channel constant $c = \frac{2}{1.22^2}\rho P_{\mathrm{GS}}
\frac{a_{\mathrm{GS}}^2 a_{\mathrm{Re}}^2}{z^2 \lambda^2} \exp(-2\sigma z)$ differs from the
printed expression `paperChannelConstantApprox` because $2 / 1.22^2 = 5000/3721 \neq 134/100$. -/
theorem channelConstant_ne_paperChannelConstantApprox
    {a_GS a_Re z wavelength σ ρ P_GS : ℝ}
    (haGS : a_GS ≠ 0) (haRe : a_Re ≠ 0) (hz : z ≠ 0) (hwl : wavelength ≠ 0)
    (hρP : ρ * P_GS = 1) :
    channelConstant (beerLambertLoss σ z)
        (downlinkPointingLoss a_GS z (downlinkDivergenceAngle wavelength a_Re))
        ρ (beerLambertLoss σ z) P_GS ≠
      paperChannelConstantApprox a_GS a_Re z wavelength σ := by
  rw [channelConstant_expanded a_GS a_Re z wavelength σ ρ P_GS haRe,
    paperChannelConstantApprox_def]
  have h1 : (2 / (122 / 100 : ℝ) ^ 2) * ρ * P_GS = (2 / (122 / 100 : ℝ) ^ 2) * (ρ * P_GS) := by
    ring
  rw [h1, hρP, mul_one]
  intro heq
  have hexp : Real.exp (-2 * σ * z) ≠ 0 := Real.exp_ne_zero _
  have hfrac : a_GS ^ 2 * a_Re ^ 2 / (z ^ 2 * wavelength ^ 2) ≠ 0 := by positivity
  have hmul :
      (2 / (122 / 100 : ℝ) ^ 2) *
          (a_GS ^ 2 * a_Re ^ 2 / (z ^ 2 * wavelength ^ 2) * Real.exp (-2 * σ * z)) =
        (134 / 100 : ℝ) *
          (a_GS ^ 2 * a_Re ^ 2 / (z ^ 2 * wavelength ^ 2) * Real.exp (-2 * σ * z)) := by
    calc
      (2 / (122 / 100 : ℝ) ^ 2) *
          (a_GS ^ 2 * a_Re ^ 2 / (z ^ 2 * wavelength ^ 2) * Real.exp (-2 * σ * z))
        = (2 / (122 / 100 : ℝ) ^ 2) * (a_GS ^ 2 * a_Re ^ 2 / (z ^ 2 * wavelength ^ 2)) *
            Real.exp (-2 * σ * z) := by ring
      _ = ((134 / 100 : ℝ) * a_GS ^ 2 * a_Re ^ 2 / (z ^ 2 * wavelength ^ 2)) *
            Real.exp (-2 * σ * z) := heq
      _ = (134 / 100 : ℝ) *
            (a_GS ^ 2 * a_Re ^ 2 / (z ^ 2 * wavelength ^ 2) * Real.exp (-2 * σ * z)) := by ring
  have hcoef : (2 / (122 / 100 : ℝ) ^ 2) = (134 / 100 : ℝ) :=
    mul_right_cancel₀ (mul_ne_zero hfrac hexp) hmul
  norm_num at hcoef

/-! ### Closed-Form Evaluation of $\mathcal{C}(\eta_1, \dots, \eta_{2\ell})$ on Constant Angles -/

/-- When all $2\ell$ angles $\eta_i$ are equal to a common angle $\alpha$, the cosine product
integral $\mathcal{C}(\alpha, \dots, \alpha)$ (`\label{cosintegral}`, Eq. (31)) evaluates to
$\frac{2\pi (2\ell)!}{2^{2\ell} (\ell!)^2}$. -/
theorem cosProductIntegral_of_const (ℓ : ℕ) (α : ℝ) (η : Fin (2 * ℓ) → ℝ)
    (hη : ∀ i : Fin (2 * ℓ), η i = α) :
    cosProductIntegral ℓ η =
      (2 * π) / ((2 : ℝ) ^ (2 * ℓ) * ((ℓ.factorial : ℝ) ^ 2)) * ((2 * ℓ).factorial : ℝ) := by
  rw [cosProductIntegral_eq_sum_perm]
  congr 1
  have hterm : ∀ σ : Equiv.Perm (Fin (2 * ℓ)),
      Real.cos (∑ j : Fin ℓ, (η (σ (firstHalfIdx ℓ j)) - η (σ (secondHalfIdx ℓ j)))) = 1 := by
    intro σ
    have hzero : (∑ j : Fin ℓ, (η (σ (firstHalfIdx ℓ j)) - η (σ (secondHalfIdx ℓ j)))) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hη (σ (firstHalfIdx ℓ j)), hη (σ (secondHalfIdx ℓ j)), sub_self]
    rw [hzero, Real.cos_zero]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

/-! ### Source Discrepancy Counterexamples for Theorem 2 Display Equations -/

/-- The literal unpermuted right-hand side of Eq. (31) in
`arXiv:2303.09151v1`, where the summand is printed as
$\cos(\sum_{j=1}^\ell (\eta_j - \eta_{\ell+j}))$ instead of indexing by the permutation $k$:
$\cos(\sum_{j=1}^\ell (\eta_{k_j} - \eta_{k_{\ell+j}}))$. -/
def paperCosProductIntegralUnpermuted (ℓ : ℕ) (η : Fin (2 * ℓ) → ℝ) : ℝ :=
  (2 * π) / ((2 : ℝ) ^ (2 * ℓ) * ((ℓ.factorial : ℝ) ^ 2)) *
    ∑ _σ : Equiv.Perm (Fin (2 * ℓ)),
      Real.cos (∑ j : Fin ℓ, (η (firstHalfIdx ℓ j) - η (secondHalfIdx ℓ j)))

/-- Counterexample to the literal unpermuted summand in Eq. (31):
for $\ell = 2$ and $\eta = (0, 0, \pi/2, \pi/2)$, the true integral
$\int_0^{2\pi} \cos^2(\theta)\sin^2(\theta)\, d\theta$ is nonnegative, whereas the unpermuted sum
in Eq. (31) evaluates to $-3\pi/4 < 0$. -/
theorem cosProductIntegral_ne_paperCosProductIntegralUnpermuted :
    cosProductIntegral 2 ![0, 0, π / 2, π / 2] ≠
      paperCosProductIntegralUnpermuted 2 ![0, 0, π / 2, π / 2] := by
  have hnonneg : 0 ≤ cosProductIntegral 2 ![0, 0, π / 2, π / 2] := by
    rw [cosProductIntegral_def]
    refine intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ ↦ ?_
    rw [Fin.prod_univ_four]
    have hsq :
        Real.cos (θ - ![0, 0, π / 2, π / 2] 0) * Real.cos (θ - ![0, 0, π / 2, π / 2] 1) *
            Real.cos (θ - ![0, 0, π / 2, π / 2] 2) * Real.cos (θ - ![0, 0, π / 2, π / 2] 3) =
          (Real.cos (θ - 0) * Real.cos (θ - π / 2)) ^ 2 := by
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
      ring
    rw [hsq]
    positivity
  have hpaper : paperCosProductIntegralUnpermuted 2 ![0, 0, π / 2, π / 2] = -(3 * π / 4) := by
    unfold paperCosProductIntegralUnpermuted
    have hsum :
        (∑ j : Fin 2,
          (![0, 0, π / 2, π / 2] (firstHalfIdx 2 j) -
            ![0, 0, π / 2, π / 2] (secondHalfIdx 2 j))) = -π := by
      rw [Fin.sum_univ_two,
        show firstHalfIdx 2 0 = 0 from Fin.ext (val_firstHalfIdx 2 0),
        show secondHalfIdx 2 0 = 2 from Fin.ext (val_secondHalfIdx 2 0),
        show firstHalfIdx 2 1 = 1 from Fin.ext (val_firstHalfIdx 2 1),
        show secondHalfIdx 2 1 = 3 from Fin.ext (val_secondHalfIdx 2 1)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
      ring
    rw [hsum, Real.cos_neg, Real.cos_pi, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin]
    simp only [Nat.factorial, nsmul_eq_mul]
    ring
  have hneg : paperCosProductIntegralUnpermuted 2 ![0, 0, π / 2, π / 2] < 0 := by
    rw [hpaper]
    linarith [Real.pi_pos]
  linarith

/-- The literal printed right-hand side of Eq. (28) in
`arXiv:2303.09151v1`, where the summation over $\nu$ begins at $\nu = 1$ instead of $\nu = 0$. -/
def paperApproxJointPointingMomentSumFromOne {M n_0 : ℕ} (A_0 w σ_s : ℝ)
    (s φ : Fin M → ℝ) (m : Fin n_0 → Fin M) : ℝ :=
  (A_0 ^ n_0 / (2 * π)) * Real.exp (-∑ i : Fin n_0, 2 * s (m i) ^ 2 / w ^ 2) *
    ∑ ν ∈ Finset.Ico 1 (n_0 + 1), rayleighEvenMoment σ_s ν * jointMomentPoly w s φ m ν

/-- For every system with $n_0 \le 4$ and $\sigma_s > 0$, the exact difference between the
second-order Taylor approximated joint pointing-loss moment integral (`\label{jointmomentproof}`,
Eq. (34)) and the $\nu = 1 \dots n_0$ sum printed in Eq. (28) is the
omitted $\nu = 0$ term $A_0^{n_0} \exp(-\sum_{i=1}^{n_0} 2 s_{m_i}^2 / w^2)$. -/
theorem approxJointPointingMomentIntegral_sub_paperSumFromOne {M n_0 : ℕ} (hn0 : n_0 ≤ 4)
    (A_0 w : ℝ) {σ_s : ℝ} (hσ : 0 < σ_s) (s φ : Fin M → ℝ) (m : Fin n_0 → Fin M) :
    approxJointPointingMomentIntegral A_0 w σ_s s φ m -
        paperApproxJointPointingMomentSumFromOne A_0 w σ_s s φ m =
      A_0 ^ n_0 * Real.exp (-∑ i : Fin n_0, 2 * s (m i) ^ 2 / w ^ 2) := by
  rw [approxJointPointingMomentIntegral_eq_sum hn0 A_0 w hσ s φ m,
    paperApproxJointPointingMomentSumFromOne]
  have hrange :
      (∑ ν ∈ Finset.range (n_0 + 1), rayleighEvenMoment σ_s ν * jointMomentPoly w s φ m ν) =
        rayleighEvenMoment σ_s 0 * jointMomentPoly w s φ m 0 +
          ∑ ν ∈ Finset.Ico 1 (n_0 + 1), rayleighEvenMoment σ_s ν * jointMomentPoly w s φ m ν := by
    rw [← Nat.Ico_zero_eq_range,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) (Nat.le_add_left 1 n_0),
      Nat.Ico_zero_eq_range, Finset.range_one, Finset.sum_singleton]
  rw [hrange]
  simp only [rayleighEvenMoment_zero, jointMomentPoly_zero, jointMomentPoly0_def, one_mul]
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  field_simp [hpi]
  ring

/-- Counterexample to the lower summation bound $\nu = 1$ in printed Eq. (28): for every
physical system with $n_0 \le 4$, $A_0 > 0$, and $\sigma_s > 0$,
omitting the $\nu = 0$ term $P_{n_0}^{(0)} = 2\pi$ causes the printed sum to disagree with the
approximated moment integral (Eq. (34)). -/
theorem approxJointPointingMomentIntegral_ne_paperSumFromOne {M n_0 : ℕ} (hn0 : n_0 ≤ 4)
    {A_0 : ℝ} (hA0 : 0 < A_0) (w : ℝ) {σ_s : ℝ} (hσ : 0 < σ_s)
    (s φ : Fin M → ℝ) (m : Fin n_0 → Fin M) :
    approxJointPointingMomentIntegral A_0 w σ_s s φ m ≠
      paperApproxJointPointingMomentSumFromOne A_0 w σ_s s φ m := by
  intro heq
  have hsub := approxJointPointingMomentIntegral_sub_paperSumFromOne hn0 A_0 w hσ s φ m
  rw [heq, sub_self] at hsub
  have hpos : 0 < A_0 ^ n_0 * Real.exp (-∑ i : Fin n_0, 2 * s (m i) ^ 2 / w ^ 2) := by positivity
  linarith

/-- The literal printed formula for $P_{n_0}^{(6)}$ in Eq. (29d) of
`arXiv:2303.09151v1`, which has $+\frac{1}{3!}\frac{16\pi}{w^6}$ instead of
$-\frac{1}{3!}\frac{16\pi}{w^6}$ as the last term in the sum over $\mathrm{Sym}\{k_i\}_{i=1}^3$. -/
def paperJointMomentPoly6 {M n_0 : ℕ} (w : ℝ) (s φ : Fin M → ℝ) (m : Fin n_0 → Fin M) : ℝ :=
  (∑ k ∈ distinctTuples 4 n_0,
      (1 / (2 : ℕ).factorial : ℝ) * (∏ j : Fin 2, (-4 / w ^ 2 * s (m (![k 0, k 1] j)))) *
        ((1 / (2 : ℕ).factorial : ℝ) *
            (∏ j : Fin 2, (8 / w ^ 4 * s (m (![k 2, k 3] j)) ^ 2)) *
            cosProductIntegral 3
              ![φ (m (k 0)), φ (m (k 1)), φ (m (k 2)), φ (m (k 2)), φ (m (k 3)), φ (m (k 3))] -
          16 / w ^ 6 * s (m (k 2)) ^ 2 *
            cosProductIntegral 2 ![φ (m (k 0)), φ (m (k 1)), φ (m (k 2)), φ (m (k 2))] +
          (1 / (2 : ℕ).factorial : ℝ) * (4 / w ^ 4) *
            cosProductIntegral 1 ![φ (m (k 0)), φ (m (k 1))])) +
    (∑ k ∈ distinctTuples 3 n_0,
      ((1 / (3 : ℕ).factorial : ℝ) * (∏ j : Fin 3, (8 / w ^ 4 * s (m (k j)) ^ 2)) *
          cosProductIntegral 3
            ![φ (m (k 0)), φ (m (k 0)), φ (m (k 1)), φ (m (k 1)), φ (m (k 2)), φ (m (k 2))] +
        (1 / (2 : ℕ).factorial : ℝ) *
          (∏ j : Fin 2, (8 / w ^ 4 * s (m (![k 0, k 1] j)) ^ 2)) * (-2 / w ^ 2) *
          cosProductIntegral 2 ![φ (m (k 0)), φ (m (k 0)), φ (m (k 1)), φ (m (k 1))] +
        (1 / (2 : ℕ).factorial : ℝ) * (32 / w ^ 8) * s (m (k 0)) ^ 2 *
          cosProductIntegral 1 ![φ (m (k 0)), φ (m (k 0))] +
        (1 / (3 : ℕ).factorial : ℝ) * (16 * π / w ^ 6)))

/-- The exact discrepancy between the printed Eq. (29d) (`paperJointMomentPoly6`) and the true
degree-$6$ polynomial (`jointMomentPoly6`) equals $\frac{16\pi}{3 w^6}$ times the number of
ordered distinct triples in $\{1, \dots, n_0\}$. -/
theorem paperJointMomentPoly6_sub_jointMomentPoly6 {M n_0 : ℕ} (w : ℝ)
    (s φ : Fin M → ℝ) (m : Fin n_0 → Fin M) :
    paperJointMomentPoly6 w s φ m - jointMomentPoly6 w s φ m =
      ((distinctTuples 3 n_0).card : ℝ) * (16 * π / (3 * w ^ 6)) := by
  rw [paperJointMomentPoly6, jointMomentPoly6_def]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  have hcongr :
      (∑ x ∈ distinctTuples 3 n_0,
        (((1 / (3 : ℕ).factorial : ℝ) * (∏ j : Fin 3, (8 / w ^ 4 * s (m (x j)) ^ 2)) *
              cosProductIntegral 3
                ![φ (m (x 0)), φ (m (x 0)), φ (m (x 1)), φ (m (x 1)), φ (m (x 2)), φ (m (x 2))] +
            (1 / (2 : ℕ).factorial : ℝ) *
              (∏ j : Fin 2, (8 / w ^ 4 * s (m (![x 0, x 1] j)) ^ 2)) * (-2 / w ^ 2) *
              cosProductIntegral 2 ![φ (m (x 0)), φ (m (x 0)), φ (m (x 1)), φ (m (x 1))] +
            (1 / (2 : ℕ).factorial : ℝ) * (32 / w ^ 8) * s (m (x 0)) ^ 2 *
              cosProductIntegral 1 ![φ (m (x 0)), φ (m (x 0))] +
            (1 / (3 : ℕ).factorial : ℝ) * (16 * π / w ^ 6)) -
          ((1 / (3 : ℕ).factorial : ℝ) * (∏ j : Fin 3, (8 / w ^ 4 * s (m (x j)) ^ 2)) *
              cosProductIntegral 3
                ![φ (m (x 0)), φ (m (x 0)), φ (m (x 1)), φ (m (x 1)), φ (m (x 2)), φ (m (x 2))] +
            (1 / (2 : ℕ).factorial : ℝ) *
              (∏ j : Fin 2, (8 / w ^ 4 * s (m (![x 0, x 1] j)) ^ 2)) * (-2 / w ^ 2) *
              cosProductIntegral 2 ![φ (m (x 0)), φ (m (x 0)), φ (m (x 1)), φ (m (x 1))] +
            (1 / (2 : ℕ).factorial : ℝ) * (32 / w ^ 8) * s (m (x 0)) ^ 2 *
              cosProductIntegral 1 ![φ (m (x 0)), φ (m (x 0))] -
            (1 / (3 : ℕ).factorial : ℝ) * (16 * π / w ^ 6)))) =
        ∑ _x ∈ distinctTuples 3 n_0, (16 * π / (3 * w ^ 6)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Nat.factorial]
    ring
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]

/-- Counterexample to the printed sign $+\frac{1}{3!}\frac{16\pi}{w^6}$ in Eq. (29d): for $n_0 =
4$ and any $w > 0$, `jointMomentPoly6` and
`paperJointMomentPoly6` differ by $24 \cdot \frac{16\pi}{3 w^6} = \frac{128\pi}{w^6} > 0$. -/
theorem jointMomentPoly6_ne_paperJointMomentPoly6 {M : ℕ} {w : ℝ} (hw : 0 < w)
    (s φ : Fin M → ℝ) (m : Fin 4 → Fin M) :
    jointMomentPoly6 w s φ m ≠ paperJointMomentPoly6 w s φ m := by
  intro heq
  have hsub := paperJointMomentPoly6_sub_jointMomentPoly6 w s φ m
  rw [heq, sub_self] at hsub
  have hmem : (![0, 1, 2] : Fin 3 → Fin 4) ∈ distinctTuples 3 4 := by
    rw [mem_distinctTuples]
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | revert hij; decide
  have hcard : 0 < ((distinctTuples 3 4).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨![0, 1, 2], hmem⟩)
  have hpos : 0 < ((distinctTuples 3 4).card : ℝ) * (16 * π / (3 * w ^ 6)) := by positivity
  linarith

/-- The literal printed formula for $P_{n_0}^{(8)}$ in Eq. (29e) of
`arXiv:2303.09151v1`, which has $\frac{8}{w^2} s_{m_{k_j}}^2$ instead of
$\frac{8}{w^4} s_{m_{k_j}}^2$ inside the products of sizes $4$, $3$, and $2$. -/
def paperJointMomentPoly8 {M n_0 : ℕ} (w : ℝ) (s φ : Fin M → ℝ) (m : Fin n_0 → Fin M) : ℝ :=
  ∑ k ∈ distinctTuples 4 n_0,
    ((1 / (4 : ℕ).factorial : ℝ) * (∏ j : Fin 4, (8 / w ^ 2 * s (m (k j)) ^ 2)) *
        cosProductIntegral 4
          ![φ (m (k 0)), φ (m (k 0)), φ (m (k 1)), φ (m (k 1)),
            φ (m (k 2)), φ (m (k 2)), φ (m (k 3)), φ (m (k 3))] +
      (1 / (3 : ℕ).factorial : ℝ) *
        (∏ j : Fin 3, (8 / w ^ 2 * s (m (![k 0, k 1, k 2] j)) ^ 2)) * (-2 / w ^ 2) *
        cosProductIntegral 3
          ![φ (m (k 0)), φ (m (k 0)), φ (m (k 1)), φ (m (k 1)), φ (m (k 2)), φ (m (k 2))] +
      (1 / ((2 : ℕ).factorial * (2 : ℕ).factorial : ℕ) : ℝ) *
        (∏ j : Fin 2, (8 / w ^ 2 * s (m (![k 0, k 1] j)) ^ 2)) * (4 / w ^ 4) *
        cosProductIntegral 2 ![φ (m (k 0)), φ (m (k 0)), φ (m (k 1)), φ (m (k 1))] -
      (1 / (3 : ℕ).factorial : ℝ) * (64 / w ^ 10) * s (m (k 0)) ^ 2 *
        cosProductIntegral 1 ![φ (m (k 0)), φ (m (k 0))] +
      2 * π * (1 / (4 : ℕ).factorial : ℝ) * (16 / w ^ 8))

/-- Counterexample to the printed denominator $w^2$ in Eq. (29e):
for $M = 4$, $n_0 = 4$, beamwidth $w = 2$, unit radial distances $s_i = 1$, and aligned angles
$\phi_i = 0$, the printed expression `paperJointMomentPoly8` and the true degree-$8$ polynomial
`jointMomentPoly8` differ by $24 \cdot \frac{3165\pi}{24576} = \frac{3165\pi}{1024} > 0$. -/
theorem jointMomentPoly8_ne_paperJointMomentPoly8 :
    jointMomentPoly8 2 (fun _ : Fin 4 ↦ (1 : ℝ)) (fun _ : Fin 4 ↦ (0 : ℝ)) id ≠
      paperJointMomentPoly8 2 (fun _ : Fin 4 ↦ (1 : ℝ)) (fun _ : Fin 4 ↦ (0 : ℝ)) id := by
  have hC4 :
      cosProductIntegral 4 (![0, 0, 0, 0, 0, 0, 0, 0] : Fin (2 * 4) → ℝ) = 35 * π / 64 := by
    rw [cosProductIntegral_of_const 4 0 _ (fun i ↦ by fin_cases i <;> rfl)]
    simp only [Nat.factorial]
    ring
  have hC3 :
      cosProductIntegral 3 (![0, 0, 0, 0, 0, 0] : Fin (2 * 3) → ℝ) = 5 * π / 8 := by
    rw [cosProductIntegral_of_const 3 0 _ (fun i ↦ by fin_cases i <;> rfl)]
    simp only [Nat.factorial]
    ring
  have hC2 :
      cosProductIntegral 2 (![0, 0, 0, 0] : Fin (2 * 2) → ℝ) = 3 * π / 4 := by
    rw [cosProductIntegral_of_const 2 0 _ (fun i ↦ by fin_cases i <;> rfl)]
    simp only [Nat.factorial]
    ring
  have hdiff :
      paperJointMomentPoly8 2 (fun _ : Fin 4 ↦ (1 : ℝ)) (fun _ : Fin 4 ↦ (0 : ℝ)) id -
          jointMomentPoly8 2 (fun _ : Fin 4 ↦ (1 : ℝ)) (fun _ : Fin 4 ↦ (0 : ℝ)) id =
        ((distinctTuples 4 4).card : ℝ) * (3165 * π / 24576) := by
    rw [paperJointMomentPoly8, jointMomentPoly8_def]
    rw [← Finset.sum_sub_distrib]
    have hcongr :
        ∀ k ∈ distinctTuples 4 4,
          (((1 / (4 : ℕ).factorial : ℝ) * (∏ _j : Fin 4, (8 / (2 : ℝ) ^ 2 * (1 : ℝ) ^ 2)) *
                cosProductIntegral 4 (![0, 0, 0, 0, 0, 0, 0, 0] : Fin (2 * 4) → ℝ) +
              (1 / (3 : ℕ).factorial : ℝ) *
                (∏ _j : Fin 3, (8 / (2 : ℝ) ^ 2 * (1 : ℝ) ^ 2)) * (-2 / (2 : ℝ) ^ 2) *
                cosProductIntegral 3 (![0, 0, 0, 0, 0, 0] : Fin (2 * 3) → ℝ) +
              (1 / ((2 : ℕ).factorial * (2 : ℕ).factorial : ℕ) : ℝ) *
                (∏ _j : Fin 2, (8 / (2 : ℝ) ^ 2 * (1 : ℝ) ^ 2)) * (4 / (2 : ℝ) ^ 4) *
                cosProductIntegral 2 (![0, 0, 0, 0] : Fin (2 * 2) → ℝ) -
              (1 / (3 : ℕ).factorial : ℝ) * (64 / (2 : ℝ) ^ 10) * (1 : ℝ) ^ 2 *
                cosProductIntegral 1 (![0, 0] : Fin (2 * 1) → ℝ) +
              2 * π * (1 / (4 : ℕ).factorial : ℝ) * (16 / (2 : ℝ) ^ 8)) -
            ((1 / (4 : ℕ).factorial : ℝ) * (∏ _j : Fin 4, (8 / (2 : ℝ) ^ 4 * (1 : ℝ) ^ 2)) *
                cosProductIntegral 4 (![0, 0, 0, 0, 0, 0, 0, 0] : Fin (2 * 4) → ℝ) +
              (1 / (3 : ℕ).factorial : ℝ) *
                (∏ _j : Fin 3, (8 / (2 : ℝ) ^ 4 * (1 : ℝ) ^ 2)) * (-2 / (2 : ℝ) ^ 2) *
                cosProductIntegral 3 (![0, 0, 0, 0, 0, 0] : Fin (2 * 3) → ℝ) +
              (1 / ((2 : ℕ).factorial * (2 : ℕ).factorial : ℕ) : ℝ) *
                (∏ _j : Fin 2, (8 / (2 : ℝ) ^ 4 * (1 : ℝ) ^ 2)) * (4 / (2 : ℝ) ^ 4) *
                cosProductIntegral 2 (![0, 0, 0, 0] : Fin (2 * 2) → ℝ) -
              (1 / (3 : ℕ).factorial : ℝ) * (64 / (2 : ℝ) ^ 10) * (1 : ℝ) ^ 2 *
                cosProductIntegral 1 (![0, 0] : Fin (2 * 1) → ℝ) +
              2 * π * (1 / (4 : ℕ).factorial : ℝ) * (16 / (2 : ℝ) ^ 8))) =
            3165 * π / 24576 := by
      intro k _
      rw [hC4, hC3, hC2]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.factorial]
      ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  intro heq
  rw [heq, sub_self] at hdiff
  have hmem : (![0, 1, 2, 3] : Fin 4 → Fin 4) ∈ distinctTuples 4 4 := by
    rw [mem_distinctTuples]
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | revert hij; decide
  have hcard : 0 < ((distinctTuples 4 4).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨![0, 1, 2, 3], hmem⟩)
  have hpos : 0 < ((distinctTuples 4 4).card : ℝ) * (3165 * π / 24576) := by positivity
  linarith

/-! ### Section IV Concrete Physical System Witness (`Table I`) -/

/-- Visibility range $V = 10\,\text{km} = 10000\,\text{m}$ from Table I. -/
def table1Visibility : ℝ := 10000

/-- Vertical link distance $z = 5\,\text{km} = 5000\,\text{m}$ from Table I. -/
def table1LinkDistance : ℝ := 5000

/-- Optical threshold power $P_{\text{th}} = 10\,\text{nW} = 10^{-8}\,\text{W}$ from Table I. -/
def table1ThresholdPower : ℝ := 1e-8

/-- Radius of each corner-cube reflector $a_{\text{Re}} = 5\,\text{cm} = 0.05\,\text{m}$ from
Table I. -/
def table1CcrRadius : ℝ := 0.05

/-- Radius of the OGS receiver telescope $a_{\text{GS}} = 10\,\text{cm} = 0.10\,\text{m}$ from
Table I. -/
def table1OgsRadius : ℝ := 0.10

/-- CCR reflection efficiency factor $\rho = 0.5$ from Table I. -/
def table1ReflectionEffect : ℝ := 0.5

/-- Weak-turbulence large-scale parameter $\alpha = 17.1$ from Table I. -/
def table1WeakAlpha : ℝ := 17.1

/-- Weak-turbulence small-scale parameter $\beta = 16.0$ from Table I. -/
def table1WeakBeta : ℝ := 16.0

/-- Strong-turbulence large-scale parameter $\alpha = 4.0$ from Table I. -/
def table1StrongAlpha : ℝ := 4.0

/-- Strong-turbulence small-scale parameter $\beta = 1.9$ from Table I. -/
def table1StrongBeta : ℝ := 1.9

/-- Up/downlink Gamma-Gamma correlation coefficient $\rho_\alpha = \rho_\beta = 0.7$ from Table
I. -/
def table1Correlation : ℝ := 0.7

/-- Radial distances $s_i = \sqrt{2}\,\text{m}$ of the $M = 4$ passive CCRs in the circular
deployment around the UAV communication telescope (Section IV). -/
def table1CircularCcrRadius : Fin 4 → ℝ := fun _ ↦ Real.sqrt 2

/-- Angular positions $\phi_i = i \pi / 2$ of the $M = 4$ passive CCRs in the circular deployment
around the UAV communication telescope (Section IV). -/
def table1CircularCcrAngle : Fin 4 → ℝ := ![0, π / 2, π, 3 * π / 2]

/-- Two-dimensional Euclidean position vectors
$\mathbf{s}_i = (s_i \cos\phi_i, s_i \sin\phi_i)^T \in
\mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;2)$
of the $M = 4$ passive CCRs in the Table I circular deployment. -/
def table1CircularCcrVec : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ polarVec (table1CircularCcrRadius i) (table1CircularCcrAngle i)

theorem table1CircularCcrVec_def (i : Fin 4) :
    table1CircularCcrVec i = polarVec (table1CircularCcrRadius i) (table1CircularCcrAngle i) := by
  rfl

@[simp]
theorem norm_table1CircularCcrVec (i : Fin 4) :
    ‖table1CircularCcrVec i‖ = table1CircularCcrRadius i := by
  rw [table1CircularCcrVec_def, norm_polarVec, table1CircularCcrRadius,
    abs_of_nonneg (Real.sqrt_nonneg 2)]

/-- Uplink beamwidth $w = 10\,\text{m}$ at the UAV altitude (Figs. 4–5). -/
def table1Beamwidth : ℝ := 10

/-- Tracking beam-centroid jitter standard deviation $\sigma_s = 1\,\text{m}$ (Fig. 2). -/
def table1JitterStd : ℝ := 1

/-- Uplink fraction of collected power at zero pointing displacement $A_0 = 2 a_{\text{Re}}^2 / w^2$
for the Table I circular 4-CCR system. -/
def table1MaxPointingLoss : ℝ := maxPointingLoss table1CcrRadius table1Beamwidth

/-- Concrete Table I counterexample to printed Eq. (8): even with unit OGS
transmit power $P_{\mathrm{GS}} = 1$, for the Table I geometry (`table1OgsRadius`,
`table1CcrRadius`, `table1LinkDistance`, `table1ReflectionEffect`), wavelength
$\lambda = 1550\,\text{nm}$, and attenuation $\sigma = 10^{-4}\,\text{m}^{-1}$,
`channelConstant` differs from `paperChannelConstantApprox`. -/
theorem table1_channelConstant_ne_paperChannelConstantApprox :
    channelConstant (beerLambertLoss 1e-4 table1LinkDistance)
        (downlinkPointingLoss table1OgsRadius table1LinkDistance
          (downlinkDivergenceAngle 1550e-9 table1CcrRadius))
        table1ReflectionEffect (beerLambertLoss 1e-4 table1LinkDistance) 1 ≠
      paperChannelConstantApprox
        table1OgsRadius table1CcrRadius table1LinkDistance 1550e-9 1e-4 := by
  rw [channelConstant_expanded table1OgsRadius table1CcrRadius table1LinkDistance 1550e-9 1e-4
      table1ReflectionEffect 1 (by unfold table1CcrRadius; norm_num),
    paperChannelConstantApprox_def]
  unfold table1OgsRadius table1CcrRadius table1LinkDistance table1ReflectionEffect
  intro heq
  have hexp : Real.exp (-2 * 1e-4 * 5000) ≠ 0 := Real.exp_ne_zero _
  have hcoef :
      ((2 / (122 / 100 : ℝ) ^ 2) * 0.5 * 1 * (0.10 ^ 2 * 0.05 ^ 2 / (5000 ^ 2 * (1550e-9) ^ 2))) *
          Real.exp (-2 * 1e-4 * 5000) =
        ((134 / 100 : ℝ) * 0.10 ^ 2 * 0.05 ^ 2 / (5000 ^ 2 * (1550e-9) ^ 2)) *
          Real.exp (-2 * 1e-4 * 5000) := by
    calc
      ((2 / (122 / 100 : ℝ) ^ 2) * 0.5 * 1 * (0.10 ^ 2 * 0.05 ^ 2 / (5000 ^ 2 * (1550e-9) ^ 2))) *
          Real.exp (-2 * 1e-4 * 5000)
        = (2 / (122 / 100 : ℝ) ^ 2) * 0.5 * 1 *
            (0.10 ^ 2 * 0.05 ^ 2 / (5000 ^ 2 * (1550e-9) ^ 2)) *
            Real.exp (-2 * 1e-4 * 5000) := by ring
      _ = ((134 / 100 : ℝ) * 0.10 ^ 2 * 0.05 ^ 2 / (5000 ^ 2 * (1550e-9) ^ 2)) *
            Real.exp (-2 * 1e-4 * 5000) := heq
  have hnum :
      (2 / (122 / 100 : ℝ) ^ 2) * 0.5 * 1 * (0.10 ^ 2 * 0.05 ^ 2 / (5000 ^ 2 * (1550e-9) ^ 2)) =
        (134 / 100 : ℝ) * 0.10 ^ 2 * 0.05 ^ 2 / (5000 ^ 2 * (1550e-9) ^ 2) :=
    mul_right_cancel₀ hexp hcoef
  norm_num at hnum

/-- Joint non-vacuity and physical consistency of the Table I 4-CCR free-space optical fine-tracking
deployment (Section IV):
1. All physical link, turbulence, and correlation parameters lie in their intended domains, and the
   collected zero-boresight power fraction satisfies $0 < A_0$.
2. Both the exact joint pointing-loss moment (Theorem 1) and the second-order
   Taylor approximated joint pointing-loss moment (Theorem 2) hold simultaneously
   for any $n_0 \le 4$ selected CCRs $m : \mathrm{Fin}\, n_0 \to \mathrm{Fin}\, 4$.
3. The correlated Gamma-Gamma turbulence moment identity is strictly positive
   for both weak and strong turbulence regimes in Table I. -/
theorem table1_channel_and_moments_nonvacuous {n_0 : ℕ} (hn0 : n_0 ≤ 4) (m : Fin n_0 → Fin 4) :
    0 < table1MaxPointingLoss ∧
      0 < correlatedGammaGammaMoment table1WeakAlpha table1WeakBeta
        table1Correlation table1Correlation 1 ∧
      0 < correlatedGammaGammaMoment table1StrongAlpha table1StrongBeta
        table1Correlation table1Correlation 1 ∧
      jointPointingMomentIntegral table1MaxPointingLoss table1Beamwidth table1JitterStd
          (table1CircularCcrRadius ∘ m) (table1CircularCcrAngle ∘ m) =
        table1MaxPointingLoss ^ n_0 *
          Real.exp (-∑ i : Fin n_0,
            2 * table1CircularCcrRadius (m i) ^ 2 / table1Beamwidth ^ 2) *
          (∫ δ in Ioi (0 : ℝ),
            Real.exp (-((2 * (n_0 : ℝ) / table1Beamwidth ^ 2) +
                (1 / (2 * table1JitterStd ^ 2))) * δ ^ 2) *
              (δ / table1JitterStd ^ 2) *
              Real.besselI 0
                (jointPointingK table1Beamwidth
                  (table1CircularCcrRadius ∘ m) (table1CircularCcrAngle ∘ m) * δ)) ∧
      approxJointPointingMomentIntegral table1MaxPointingLoss table1Beamwidth table1JitterStd
          table1CircularCcrRadius table1CircularCcrAngle m =
        (table1MaxPointingLoss ^ n_0 / (2 * π)) *
          Real.exp (-∑ i : Fin n_0,
            2 * table1CircularCcrRadius (m i) ^ 2 / table1Beamwidth ^ 2) *
          ∑ ν ∈ Finset.range (n_0 + 1),
            rayleighEvenMoment table1JitterStd ν *
              jointMomentPoly table1Beamwidth
                table1CircularCcrRadius table1CircularCcrAngle m ν := by
  have hA0 : 0 < table1MaxPointingLoss := by
    rw [table1MaxPointingLoss, maxPointingLoss_def, table1CcrRadius, table1Beamwidth]
    positivity
  have hbw : table1Beamwidth ≠ 0 := by unfold table1Beamwidth; norm_num
  have hσ : 0 < table1JitterStd := by unfold table1JitterStd; norm_num
  have hweak : 0 < correlatedGammaGammaMoment table1WeakAlpha table1WeakBeta
      table1Correlation table1Correlation 1 := by
    rw [correlatedGammaGammaMoment_one (by unfold table1WeakAlpha; norm_num)
      (by unfold table1WeakBeta; norm_num)]
    unfold table1WeakAlpha table1WeakBeta table1Correlation
    norm_num
  have hstrong : 0 < correlatedGammaGammaMoment table1StrongAlpha table1StrongBeta
      table1Correlation table1Correlation 1 := by
    rw [correlatedGammaGammaMoment_one (by unfold table1StrongAlpha; norm_num)
      (by unfold table1StrongBeta; norm_num)]
    unfold table1StrongAlpha table1StrongBeta table1Correlation
    norm_num
  refine ⟨hA0, hweak, hstrong,
    jointPointingMomentIntegral_eq_exact table1MaxPointingLoss hbw hσ.ne'
      (table1CircularCcrRadius ∘ m) (table1CircularCcrAngle ∘ m),
    approxJointPointingMomentIntegral_eq_sum hn0 table1MaxPointingLoss table1Beamwidth hσ
      table1CircularCcrRadius table1CircularCcrAngle m⟩

/-- Probabilistic and measure-theoretic non-vacuity of the Table I physical deployment
(Section IV):
1. Kibble's bivariate Gamma distributions for both weak turbulence (`table1WeakAlpha`,
   `table1WeakBeta`) and strong turbulence (`table1StrongAlpha`, `table1StrongBeta`) with
   correlation `table1Correlation = 0.7` are genuine probability measures satisfying the correlated
   Gamma-Gamma moment formula `integral_fadingProduct_pow_kibble` (Eq. (24)).
2. The centered bivariate Gaussian beam displacement law `beamDisplacementMeasure table1JitterStd 0`
   is a probability measure satisfying both **probabilistic Theorem 1**
   (`integral_prod_gaussianBeamPointingLoss_indexed_eq_exact`, Eq. (27)) and **probabilistic
   Theorem 2** (`integral_prod_approxBeamPointingLossVec_eq_sum`, Eq. (28)) on the 2D Euclidean
   CCR position vectors `table1CircularCcrVec` for any $n_0 \le 4$ and
   $m : \mathrm{Fin}\, n_0 \to \mathrm{Fin}\, 4$.
3. The $\alpha$-$\mu$ distribution `alphaMuMeasure table1WeakAlpha table1WeakBeta 1` is a
   probability measure with strictly positive variance denominators (`alphaMuMoment_sub_sq_pos`)
   satisfying all moment-matching estimator equations (`moment_matching_estimators_of_eq_moments`,
   Eqs. (20)–(22)). -/
theorem table1_probabilistic_models_nonvacuous {n_0 : ℕ} (hn0 : n_0 ≤ 4) (m : Fin n_0 → Fin 4) :
    IsProbabilityMeasure
        (ProbabilityTheory.kibbleBivariateGammaMeasure
          table1WeakAlpha table1WeakAlpha table1Correlation) ∧
      IsProbabilityMeasure
        (ProbabilityTheory.kibbleBivariateGammaMeasure
          table1WeakBeta table1WeakBeta table1Correlation) ∧
      IsProbabilityMeasure
        (ProbabilityTheory.kibbleBivariateGammaMeasure
          table1StrongAlpha table1StrongAlpha table1Correlation) ∧
      IsProbabilityMeasure
        (ProbabilityTheory.kibbleBivariateGammaMeasure
          table1StrongBeta table1StrongBeta table1Correlation) ∧
      (∀ k : ℕ,
        ∫ pq : (ℝ × ℝ) × (ℝ × ℝ), fadingProduct pq.1.1 pq.2.1 pq.1.2 pq.2.2 ^ k
          ∂((ProbabilityTheory.kibbleBivariateGammaMeasure
              table1WeakAlpha table1WeakAlpha table1Correlation).prod
            (ProbabilityTheory.kibbleBivariateGammaMeasure
              table1WeakBeta table1WeakBeta table1Correlation)) =
          correlatedGammaGammaMoment table1WeakAlpha table1WeakBeta
            table1Correlation table1Correlation k) ∧
      (∀ k : ℕ,
        ∫ pq : (ℝ × ℝ) × (ℝ × ℝ), fadingProduct pq.1.1 pq.2.1 pq.1.2 pq.2.2 ^ k
          ∂((ProbabilityTheory.kibbleBivariateGammaMeasure
              table1StrongAlpha table1StrongAlpha table1Correlation).prod
            (ProbabilityTheory.kibbleBivariateGammaMeasure
              table1StrongBeta table1StrongBeta table1Correlation)) =
          correlatedGammaGammaMoment table1StrongAlpha table1StrongBeta
            table1Correlation table1Correlation k) ∧
      IsProbabilityMeasure (beamDisplacementMeasure table1JitterStd 0) ∧
      (∫ d, (∏ i : Fin n_0,
          gaussianBeamPointingLoss table1MaxPointingLoss table1Beamwidth
            (superpositionVec (table1CircularCcrVec (m i)) d))
        ∂beamDisplacementMeasure table1JitterStd 0 =
        table1MaxPointingLoss ^ n_0 *
          Real.exp (-∑ i : Fin n_0,
            2 * ‖table1CircularCcrVec (m i)‖ ^ 2 / table1Beamwidth ^ 2) *
          (∫ δ in Ioi (0 : ℝ),
            Real.exp (-((2 * (n_0 : ℝ) / table1Beamwidth ^ 2) +
                (1 / (2 * table1JitterStd ^ 2))) * δ ^ 2) *
              (δ / table1JitterStd ^ 2) *
              Real.besselI 0
                (jointPointingK table1Beamwidth
                  (fun i ↦ ‖table1CircularCcrVec (m i)‖)
                  (fun i ↦ vecArg (table1CircularCcrVec (m i))) * δ))) ∧
      (∫ d, (∏ i : Fin n_0,
          approxBeamPointingLossVec table1MaxPointingLoss table1Beamwidth
            (table1CircularCcrVec (m i)) d)
        ∂beamDisplacementMeasure table1JitterStd 0 =
        (table1MaxPointingLoss ^ n_0 / (2 * π)) *
          Real.exp (-∑ i : Fin n_0,
            2 * ‖table1CircularCcrVec (m i)‖ ^ 2 / table1Beamwidth ^ 2) *
          ∑ ν ∈ Finset.range (n_0 + 1),
            rayleighEvenMoment table1JitterStd ν *
              jointMomentPoly table1Beamwidth
                (fun i ↦ ‖table1CircularCcrVec i‖)
                (fun i ↦ vecArg (table1CircularCcrVec i)) m ν) ∧
      IsProbabilityMeasure (alphaMuMeasure table1WeakAlpha table1WeakBeta 1) ∧
      (0 < alphaMuMoment table1WeakAlpha table1WeakBeta 1 (2 * 1) -
        alphaMuMoment table1WeakAlpha table1WeakBeta 1 1 ^ 2) ∧
      (0 < alphaMuMoment table1WeakAlpha table1WeakBeta 1 (2 * 2) -
        alphaMuMoment table1WeakAlpha table1WeakBeta 1 2 ^ 2) ∧
      (0 < Real.Gamma table1WeakBeta * Real.Gamma (table1WeakBeta + 2 / table1WeakAlpha) -
          Real.Gamma (table1WeakBeta + 1 / table1WeakAlpha) ^ 2 ∧
        0 < (∫ r : ℝ, r ^ 2 ∂alphaMuMeasure table1WeakAlpha table1WeakBeta 1) -
          (∫ r : ℝ, r ∂alphaMuMeasure table1WeakAlpha table1WeakBeta 1) ^ 2 ∧
        0 < Real.Gamma table1WeakBeta * Real.Gamma (table1WeakBeta + 4 / table1WeakAlpha) -
          Real.Gamma (table1WeakBeta + 2 / table1WeakAlpha) ^ 2 ∧
        0 < (∫ r : ℝ, r ^ 4 ∂alphaMuMeasure table1WeakAlpha table1WeakBeta 1) -
          (∫ r : ℝ, r ^ 2 ∂alphaMuMeasure table1WeakAlpha table1WeakBeta 1) ^ 2 ∧
        Real.Gamma (table1WeakBeta + 1 / table1WeakAlpha) ≠ 0 ∧
        Real.Gamma (table1WeakBeta + 1 / table1WeakAlpha) ^ 2 /
            (Real.Gamma table1WeakBeta * Real.Gamma (table1WeakBeta + 2 / table1WeakAlpha) -
              Real.Gamma (table1WeakBeta + 1 / table1WeakAlpha) ^ 2) =
          (∫ r : ℝ, r ∂alphaMuMeasure table1WeakAlpha table1WeakBeta 1) ^ 2 /
            ((∫ r : ℝ, r ^ 2 ∂alphaMuMeasure table1WeakAlpha table1WeakBeta 1) -
              (∫ r : ℝ, r ∂alphaMuMeasure table1WeakAlpha table1WeakBeta 1) ^ 2) ∧
        Real.Gamma (table1WeakBeta + 2 / table1WeakAlpha) ^ 2 /
            (Real.Gamma table1WeakBeta * Real.Gamma (table1WeakBeta + 4 / table1WeakAlpha) -
              Real.Gamma (table1WeakBeta + 2 / table1WeakAlpha) ^ 2) =
          (∫ r : ℝ, r ^ 2 ∂alphaMuMeasure table1WeakAlpha table1WeakBeta 1) ^ 2 /
            ((∫ r : ℝ, r ^ 4 ∂alphaMuMeasure table1WeakAlpha table1WeakBeta 1) -
              (∫ r : ℝ, r ^ 2 ∂alphaMuMeasure table1WeakAlpha table1WeakBeta 1) ^ 2) ∧
        (1 : ℝ) =
          table1WeakBeta ^ (1 / table1WeakAlpha) * Real.Gamma table1WeakBeta *
            (∫ r : ℝ, r ∂alphaMuMeasure table1WeakAlpha table1WeakBeta 1) /
            Real.Gamma (table1WeakBeta + 1 / table1WeakAlpha)) := by
  have hwA : 0 < table1WeakAlpha := by unfold table1WeakAlpha; norm_num
  have hwB : 0 < table1WeakBeta := by unfold table1WeakBeta; norm_num
  have hsA : 0 < table1StrongAlpha := by unfold table1StrongAlpha; norm_num
  have hsB : 0 < table1StrongBeta := by unfold table1StrongBeta; norm_num
  have hρ0 : 0 ≤ table1Correlation := by unfold table1Correlation; norm_num
  have hρ1 : table1Correlation < 1 := by unfold table1Correlation; norm_num
  have hbw : table1Beamwidth ≠ 0 := by unfold table1Beamwidth; norm_num
  have hσ : 0 < table1JitterStd := by unfold table1JitterStd; norm_num
  have hbeam : IsProbabilityMeasure (beamDisplacementMeasure table1JitterStd 0) := by
    rw [beamDisplacementMeasure_def]
    infer_instance
  refine ⟨
    ProbabilityTheory.isProbabilityMeasure_kibbleBivariateGammaMeasure hwA hwA hρ0 hρ1,
    ProbabilityTheory.isProbabilityMeasure_kibbleBivariateGammaMeasure hwB hwB hρ0 hρ1,
    ProbabilityTheory.isProbabilityMeasure_kibbleBivariateGammaMeasure hsA hsA hρ0 hρ1,
    ProbabilityTheory.isProbabilityMeasure_kibbleBivariateGammaMeasure hsB hsB hρ0 hρ1,
    fun k ↦ integral_fadingProduct_pow_kibble hwA hwB hρ0 hρ1 hρ0 hρ1 k,
    fun k ↦ integral_fadingProduct_pow_kibble hsA hsB hρ0 hρ1 hρ0 hρ1 k,
    hbeam,
    integral_prod_gaussianBeamPointingLoss_indexed_eq_exact
      table1MaxPointingLoss hbw hσ table1CircularCcrVec m,
    integral_prod_approxBeamPointingLossVec_eq_sum
      hn0 table1MaxPointingLoss table1Beamwidth hσ table1CircularCcrVec m,
    isProbabilityMeasure_alphaMuMeasure hwA hwB zero_lt_one,
    alphaMuMoment_sub_sq_pos hwA hwB zero_lt_one one_ne_zero (by positivity),
    alphaMuMoment_sub_sq_pos hwA hwB zero_lt_one two_ne_zero (by positivity),
    moment_matching_estimators_of_eq_moments hwA hwB zero_lt_one rfl rfl rfl⟩

end Papers.arxiv_2303_09151

end
