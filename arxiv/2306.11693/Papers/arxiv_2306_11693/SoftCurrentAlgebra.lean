module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Drozdov, Taro Kimura, "Structure of
   deformed $w_{1+\infty}$ symmetry and topological generalization in Celestial CFT",
   arXiv:2306.11693, https://arxiv.org/abs/2306.11693, DOI:
   https://doi.org/10.1016/j.physletb.2023.138272. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11693.OPEContourKernel

/-!
# Celestial Soft-Current OPE Commutator and $\widetilde{W}_{1+\infty}$ Mode Bridge

This module formalizes the celestial soft-current singular OPE kernel and mode commutator
bridge (Section 2 `\eqref{soft-current-OPEallspins}`, `\eqref{eq:2Dcommutator}`, and Proposition 2.3
`\eqref{soft-current-commutator}`), together with the integer and half-integer
$\widetilde{W}_{1+\infty}$ factorial mode normalization bridge (Section 3.1 Definition 3.1 and
Proposition 3.2 `\eqref{Wgeneral}`) of Pavel Drozdov and Taro Kimura, *Structure of deformed
$w_{1+\infty}$ symmetry and topological generalization in Celestial CFT* (`arXiv:2306.11693v4`)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_11693.softCurrentOPESingularTerm`,
  `Papers.arxiv_2306_11693.softCurrentOPESingular`,
  `Papers.arxiv_2306_11693.softCurrentOPESingularTerm_congr_alphaMax`,
  `Papers.arxiv_2306_11693.twoDCommutatorZero_softCurrentOPESingular_add_regular`,
  `Papers.arxiv_2306_11693.twoDCommutatorZero_softCurrentOPESingular_eq`,
  `Papers.arxiv_2306_11693.twoDCommutatorZeroOuterZBar_softCurrentOPESingular_add_regular`,
  `Papers.arxiv_2306_11693.twoDCommutatorZeroOuterZBar_softCurrentOPESingular_eq`,
  `Papers.arxiv_2306_11693.twoDCommutatorZero_softCurrentOPESingular_nonempty`:
  singular celestial soft-current OPE `\eqref{soft-current-OPEallspins}`, exact Taylor truncation
  on MHV mode expansions, direct 2D contour derivation of Proposition 2.3 in both integration
  orders, and joint-hypothesis non-vacuity witness.
* `Papers.arxiv_2306_11693.softCurrentGravCommutator`,
  `Papers.arxiv_2306_11693.softCurrentGaugeCommutator`,
  `Papers.arxiv_2306_11693.softCurrentGravCommutator_eq_gauge_of_eq`,
  `Papers.arxiv_2306_11693.softCurrentGravCommutator_eq_opeSum`,
  `Papers.arxiv_2306_11693.wModeNormFactor`, `Papers.arxiv_2306_11693.wModeNormalized`,
  `Papers.arxiv_2306_11693.wModeNormalized_commutator_eq_structureN`,
  `Papers.arxiv_2306_11693.wModeNormFactorHalf`,
  `Papers.arxiv_2306_11693.wModeNormalizedHalf`,
  `Papers.arxiv_2306_11693.wModeNormFactorHalf_two_mul`,
  `Papers.arxiv_2306_11693.wModeNormalizedHalf_two_mul`,
  `Papers.arxiv_2306_11693.wModeNormalized_commutator_eq_structureN_general`,
  `Papers.arxiv_2306_11693.wModeNormalizedHalf_commutator_eq_structureN_halfInt`: gravitational
  and gauge-theory celestial soft-current commutators and factorial mode normalizations bridging
  `softCurrentModeCoeff` to `structureN` for both integer and half-integer spins.

## Source correspondence

* Section 2 `\eqref{soft-current-OPEallspins}`, `\eqref{eq:2Dcommutator}`, and Proposition 2.3
  (`\eqref{soft-current-commutator}`, `arXiv:2306.11693v4`, lines 158--210):
  `softCurrentOPESingularTerm`, `softCurrentOPESingular`,
  `softCurrentOPESingularTerm_congr_alphaMax`,
  `twoDCommutatorZero_softCurrentOPESingular_add_regular`,
  `twoDCommutatorZero_softCurrentOPESingular_eq`,
  `twoDCommutatorZeroOuterZBar_softCurrentOPESingular_add_regular`,
  `twoDCommutatorZeroOuterZBar_softCurrentOPESingular_eq`,
  `twoDCommutatorZero_softCurrentOPESingular_nonempty`, `softCurrentGravCommutator`,
  `softCurrentGaugeCommutator`, `softCurrentGravCommutator_eq_gauge_of_eq`,
  `softCurrentGravCommutator_eq_opeSum`.
* Section 3.1 Definition 3.1 & Proposition 3.2 (`\eqref{w-mode-expansion}`,
  `\eqref{w-fourier-mode-def}`, `\eqref{Wgeneral}`, `arXiv:2306.11693v4`, lines 230--274):
  `wModeNormFactor`, `wModeNormalized`, `wModeNormalized_commutator_eq_structureN`,
  `wModeNormFactorHalf`, `wModeNormalizedHalf`, `wModeNormFactorHalf_two_mul`,
  `wModeNormalizedHalf_two_mul`, `wModeNormalized_commutator_eq_structureN_general`,
  `wModeNormalizedHalf_commutator_eq_structureN_halfInt`.
-/

@[expose] public section

open Filter Topology MeasureTheory Metric Set Complex

namespace Papers.arxiv_2306_11693

/-! ### Celestial soft-current commutator and $\widetilde{W}_{1+\infty}$ mode normalization -/

section CelestialModeBridge

/-- Singular celestial soft-current OPE term at interaction order $p$ truncated at derivative
order `alphaMax` (`\eqref{soft-current-OPEallspins}`):
$\mathbf{1}_{p \le -2\bar h_2} (z - w)^{-1} \sum_{\alpha = 0}^{\alpha_{\max}}
\frac{(\bar z - \bar w)^{\alpha + p}}{\alpha!}
\binom{-2\bar h_1 - 2\bar h_2 - 2p - \alpha}{-2\bar h_2 - p}
\partial_{\bar w}^\alpha H_{\mathrm{out}}(w, \bar w)$. -/
noncomputable def softCurrentOPESingularTerm (twoNegHBar₁ twoNegHBar₂ p alphaMax : ℕ)
    (H_out : ℂ → ℂ → ℂ) (z zBar w wBar : ℂ) : ℂ :=
  if p ≤ twoNegHBar₂ then
    (z - w)⁻¹ * ∑ α ∈ Finset.range (alphaMax + 1),
      ((zBar - wBar) ^ (α + p) / (α.factorial : ℂ)) *
        (((twoNegHBar₁ + twoNegHBar₂ - 2 * p - α).choose (twoNegHBar₂ - p) : ℕ) : ℂ) *
        iteratedDeriv α (H_out w) wBar
  else 0

theorem softCurrentOPESingularTerm_def (twoNegHBar₁ twoNegHBar₂ p alphaMax : ℕ)
    (H_out : ℂ → ℂ → ℂ) (z zBar w wBar : ℂ) :
    softCurrentOPESingularTerm twoNegHBar₁ twoNegHBar₂ p alphaMax H_out z zBar w wBar =
      if p ≤ twoNegHBar₂ then
        (z - w)⁻¹ * ∑ α ∈ Finset.range (alphaMax + 1),
          ((zBar - wBar) ^ (α + p) / (α.factorial : ℂ)) *
            (((twoNegHBar₁ + twoNegHBar₂ - 2 * p - α).choose (twoNegHBar₂ - p) : ℕ) : ℂ) *
            iteratedDeriv α (H_out w) wBar
      else 0 :=
  rfl

/-- Summed singular celestial soft-current OPE kernel (`\eqref{soft-current-OPEallspins}`) over
$p \in [p_{\min}, p_{\max}]$ with exact MHV derivative truncation
$\alpha_{\max} = -2\bar h_1 - 2\bar h_2 - 2p$. -/
noncomputable def softCurrentOPESingular (twoNegHBar₁ twoNegHBar₂ pMin pMax : ℕ)
    (κ : ℕ → ℂ) (H_out : ℕ → ℂ → ℂ → ℂ) (z zBar w wBar : ℂ) : ℂ :=
  ∑ p ∈ Finset.Icc pMin pMax,
    -(κ p / 2) * softCurrentOPESingularTerm twoNegHBar₁ twoNegHBar₂ p
      (twoNegHBar₁ + twoNegHBar₂ - 2 * p) (H_out p) z zBar w wBar

theorem softCurrentOPESingular_def (twoNegHBar₁ twoNegHBar₂ pMin pMax : ℕ)
    (κ : ℕ → ℂ) (H_out : ℕ → ℂ → ℂ → ℂ) (z zBar w wBar : ℂ) :
    softCurrentOPESingular twoNegHBar₁ twoNegHBar₂ pMin pMax κ H_out z zBar w wBar =
      ∑ p ∈ Finset.Icc pMin pMax,
        -(κ p / 2) * softCurrentOPESingularTerm twoNegHBar₁ twoNegHBar₂ p
          (twoNegHBar₁ + twoNegHBar₂ - 2 * p) (H_out p) z zBar w wBar :=
  rfl

/-- Gravitational celestial soft-current commutator sum (`\eqref{soft-current-commutator}`):
$-\sum_{p = p_{\min}}^{p_{\max}} \frac{\kappa_p}{2} C_{\mathrm{mode}}(A, B, C, D, p)
H_{\mathrm{out}, p}(w)$. -/
noncomputable def softCurrentGravCommutator (pMin pMax : ℕ) (κ : ℕ → ℂ)
    (A B C D : ℕ) (H_out : ℕ → ℂ → ℂ) (w : ℂ) : ℂ :=
  -∑ p ∈ Finset.Icc pMin pMax,
    (κ p / 2) * (softCurrentModeCoeff A B C D p : ℂ) * H_out p w

/-- Gauge-theory celestial soft-current commutator sum (`\eqref{soft-current-commutator}` under
$\frac{1}{2}\kappa_p \mapsto \mathrm{i} f^{ab}{}_c$). -/
noncomputable def softCurrentGaugeCommutator (pMin pMax : ℕ) (f_struct : ℕ → ℂ)
    (A B C D : ℕ) (H_out : ℕ → ℂ → ℂ) (w : ℂ) : ℂ :=
  -∑ p ∈ Finset.Icc pMin pMax,
    (Complex.I * f_struct p) * (softCurrentModeCoeff A B C D p : ℂ) * H_out p w

theorem softCurrentGravCommutator_def (pMin pMax : ℕ) (κ : ℕ → ℂ)
    (A B C D : ℕ) (H_out : ℕ → ℂ → ℂ) (w : ℂ) :
    softCurrentGravCommutator pMin pMax κ A B C D H_out w =
      -∑ p ∈ Finset.Icc pMin pMax,
        (κ p / 2) * (softCurrentModeCoeff A B C D p : ℂ) * H_out p w :=
  rfl

theorem softCurrentGaugeCommutator_def (pMin pMax : ℕ) (f_struct : ℕ → ℂ)
    (A B C D : ℕ) (H_out : ℕ → ℂ → ℂ) (w : ℂ) :
    softCurrentGaugeCommutator pMin pMax f_struct A B C D H_out w =
      -∑ p ∈ Finset.Icc pMin pMax,
        (Complex.I * f_struct p) * (softCurrentModeCoeff A B C D p : ℂ) * H_out p w :=
  rfl

/-- Substituting $\kappa_p = 2 \mathrm{i} f_p$ turns the gravitational soft-current commutator
directly into the gauge-theory soft-current commutator. -/
theorem softCurrentGravCommutator_eq_gauge_of_eq (pMin pMax : ℕ) {κ f_struct : ℕ → ℂ}
    (hκ : ∀ p ∈ Finset.Icc pMin pMax, κ p = 2 * Complex.I * f_struct p)
    (A B C D : ℕ) (H_out : ℕ → ℂ → ℂ) (w : ℂ) :
    softCurrentGravCommutator pMin pMax κ A B C D H_out w =
      softCurrentGaugeCommutator pMin pMax f_struct A B C D H_out w := by
  rw [softCurrentGravCommutator_def, softCurrentGaugeCommutator_def]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [hκ p hp]
  have hdiv : 2 * Complex.I * f_struct p / 2 = Complex.I * f_struct p := by ring
  rw [hdiv]

/-- Equivalence between the contour-extracted OPE sum (`softCurrentOPESum`) and the gravitational
soft-current mode commutator (`softCurrentGravCommutator`) when $p \le A + C$, $p \le B + D$, and
$p \le C + D$. -/
theorem softCurrentGravCommutator_eq_opeSum (pMin pMax : ℕ) (κ : ℕ → ℂ)
    (A B C D : ℕ) (H_out : ℕ → ℂ → ℂ) (w : ℂ)
    (hpAC : ∀ p ∈ Finset.Icc pMin pMax, p ≤ A + C)
    (hpBD : ∀ p ∈ Finset.Icc pMin pMax, p ≤ B + D)
    (hpCD : ∀ p ∈ Finset.Icc pMin pMax, p ≤ C + D) :
    -∑ p ∈ Finset.Icc pMin pMax,
        (κ p / 2) * (softCurrentOPESum A B C D p : ℂ) * H_out p w =
      softCurrentGravCommutator pMin pMax κ A B C D H_out w := by
  rw [softCurrentGravCommutator_def]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  congr 2
  have h : softCurrentOPESum A B C D p = softCurrentModeCoeff A B C D p := by
    rw [softCurrentOPESum_def, ite_eq_left (hpCD p hp)]
    exact softCurrentOPESum_eq_softCurrentModeCoeff (hpAC p hp) (hpBD p hp) (hpCD p hp)
  exact congrArg Int.cast h

private lemma iteratedDeriv_mhvModeExpansion_div_factorial (N α : ℕ)
    (H_mode : ℕ → ℂ → ℂ) {g : ℂ → ℂ} (w wBar : ℂ)
    (hg : ∀ v, g v = mhvModeExpansion N H_mode w v) :
    iteratedDeriv α g wBar / (α.factorial : ℂ) =
      ∑ r ∈ Finset.range (N + 1),
        H_mode r w * (((N - r).choose α : ℕ) : ℂ) * wBar ^ (N - r - α) := by
  have hfn : g = fun v ↦ ∑ r ∈ Finset.range (N + 1), H_mode r w * v ^ (N - r) := by
    funext v; rw [hg v, mhvModeExpansion_def]
  have hcd : ∀ r ∈ Finset.range (N + 1),
      ContDiffAt ℂ α (fun v : ℂ ↦ H_mode r w * v ^ (N - r)) wBar := fun r _ ↦
    contDiffAt_const.mul (contDiffAt_id.pow (N - r))
  rw [hfn, iteratedDeriv_fun_sum hcd, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow (N - r) α,
    Nat.descFactorial_eq_factorial_mul_choose]
  have hfac : (α.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero α)
  push_cast
  field_simp [hfac]

private lemma iteratedDeriv_mhvModeExpansion_eq_zero_of_lt {N α : ℕ} (hN : N < α)
    (H_mode : ℕ → ℂ → ℂ) {g : ℂ → ℂ} (w wBar : ℂ)
    (hg : ∀ v, g v = mhvModeExpansion N H_mode w v) :
    iteratedDeriv α g wBar = 0 := by
  have hdiv := iteratedDeriv_mhvModeExpansion_div_factorial N α H_mode w wBar hg
  have hsum : (∑ r ∈ Finset.range (N + 1),
      H_mode r w * (((N - r).choose α : ℕ) : ℂ) * wBar ^ (N - r - α)) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, zero_mul]
  rw [hsum] at hdiv
  exact (div_eq_zero_iff.mp hdiv).resolve_right
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero α))

/-- Exact truncation of the Taylor sum in `\eqref{soft-current-OPEallspins}`: when
$H_{\mathrm{out}}(w, \cdot)$ admits a finite MHV mode expansion of degree
$N_{\mathrm{out}} = -2\bar h_1 - 2\bar h_2 - 2p$, all terms with $\alpha > N_{\mathrm{out}}$
vanish identically, so `softCurrentOPESingularTerm` is independent of `alphaMax` for every
$\alpha_{\max} \ge N_{\mathrm{out}}$. -/
theorem softCurrentOPESingularTerm_congr_alphaMax
    (twoNegHBar₁ twoNegHBar₂ p alphaMax : ℕ)
    (hmax : twoNegHBar₁ + twoNegHBar₂ - 2 * p ≤ alphaMax)
    {H_out : ℂ → ℂ → ℂ} {H_mode : ℕ → ℂ → ℂ} (z zBar w wBar : ℂ)
    (hH : ∀ v,
      H_out w v = mhvModeExpansion (twoNegHBar₁ + twoNegHBar₂ - 2 * p) H_mode w v) :
    softCurrentOPESingularTerm twoNegHBar₁ twoNegHBar₂ p alphaMax H_out z zBar w wBar =
      softCurrentOPESingularTerm twoNegHBar₁ twoNegHBar₂ p
        (twoNegHBar₁ + twoNegHBar₂ - 2 * p) H_out z zBar w wBar := by
  rw [softCurrentOPESingularTerm_def, softCurrentOPESingularTerm_def]
  split_ifs with hp
  · congr 1
    set N_out := twoNegHBar₁ + twoNegHBar₂ - 2 * p
    refine (Finset.sum_subset
      (Finset.range_subset.mpr fun α hα ↦
        Finset.mem_range.mpr (by dsimp [N_out] at hα; omega))
      fun α _ hnot ↦ ?_).symm
    have hlt : N_out < α := by
      rw [Finset.mem_range, not_lt] at hnot
      exact hnot
    rw [iteratedDeriv_mhvModeExpansion_eq_zero_of_lt hlt H_mode w wBar hH, mul_zero]
  · rfl

private lemma monomial_integrable_zero {R_z ε₁ ε₂ : ℝ} (hRz : 0 < R_z) (hε₁ : 0 < ε₁)
    (hε₂ : 0 < ε₂) (k₁ k₂ : ℤ) (w c : ℂ) (N : ℕ) (M : ℤ) :
    let K : ℂ → ℂ → ℂ → ℂ := fun z zBar wBar ↦ c * ((z - w)⁻¹ * (zBar - wBar) ^ N * wBar ^ M)
    (∀ z ∈ sphere w R_z, ∀ wBar ∈ sphere (0 : ℂ) ε₂,
      CircleIntegrable (fun zBar ↦ zBar ^ (k₁ - 1) * K z zBar wBar) 0 ε₁) ∧
    (∀ z ∈ sphere w R_z,
      CircleIntegrable (fun wBar ↦ wBar ^ (k₂ - 1) *
        contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (k₁ - 1) * K z zBar wBar)) 0 ε₂) ∧
    CircleIntegrable (fun z ↦ contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) *
      contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (k₁ - 1) * K z zBar wBar))) w R_z := by
  intro K
  have hci₁ : ∀ z ∈ sphere w R_z, ∀ wBar ∈ sphere (0 : ℂ) ε₂,
      CircleIntegrable (fun zBar ↦ zBar ^ (k₁ - 1) * K z zBar wBar) 0 ε₁ := by
    intro z _ wBar _
    refine ContinuousOn.circleIntegrable hε₁.le fun zBar hzBar ↦ ?_
    have hz0 := ne_zero_of_mem_sphere_zero_real hε₁ hzBar
    exact ((continuousAt_id.zpow₀ (k₁ - 1) (Or.inl hz0)).mul
      (continuousAt_const.mul
        ((continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).pow N)).mul
          continuousAt_const))).continuousWithinAt
  let C₁ : ℂ := if -(N : ℤ) ≤ k₁ ∧ k₁ ≤ 0 then
    (-1 : ℂ) ^ (N - (-k₁).toNat) * (N.choose (-k₁).toNat : ℂ) else 0
  let E₁ : ℤ := if -(N : ℤ) ≤ k₁ ∧ k₁ ≤ 0 then ((N - (-k₁).toNat : ℕ) : ℤ) else 0
  have hres₁ : ∀ z : ℂ, ∀ {wBar : ℂ}, wBar ≠ 0 →
      contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (k₁ - 1) * K z zBar wBar) =
        (c * C₁ * (z - w)⁻¹) * wBar ^ (M + E₁) := by
    intro z wBar hw0
    have hpull : (fun zBar ↦ zBar ^ (k₁ - 1) * K z zBar wBar) =
        (fun zBar ↦ (c * (z - w)⁻¹ * wBar ^ M) * (zBar ^ (k₁ - 1) * (zBar - wBar) ^ N)) := by
      funext zBar; dsimp [K]; ring
    rw [hpull, contourResidue_const_mul, contourResidue_zero_zpow_mul_sub_pow hε₁ wBar N k₁]
    by_cases hk : -(N : ℤ) ≤ k₁ ∧ k₁ ≤ 0
    · simp only [C₁, E₁, ite_eq_left hk]
      rw [← zpow_natCast wBar (N - (-k₁).toNat)]
      calc
        c * (z - w)⁻¹ * wBar ^ M *
            ((-1 : ℂ) ^ (N - (-k₁).toNat) * (N.choose (-k₁).toNat : ℂ) *
              wBar ^ ((N - (-k₁).toNat : ℕ) : ℤ))
          = (c * ((-1 : ℂ) ^ (N - (-k₁).toNat) * (N.choose (-k₁).toNat : ℂ)) * (z - w)⁻¹) *
              (wBar ^ M * wBar ^ ((N - (-k₁).toNat : ℕ) : ℤ)) := by ring
        _ = (c * ((-1 : ℂ) ^ (N - (-k₁).toNat) * (N.choose (-k₁).toNat : ℂ)) * (z - w)⁻¹) *
              wBar ^ (M + ((N - (-k₁).toNat : ℕ) : ℤ)) := by rw [← zpow_add₀ hw0]
    · simp only [hk, ↓reduceIte, C₁, E₁, mul_zero, zero_mul]
  have hci₂ : ∀ z ∈ sphere w R_z,
      CircleIntegrable (fun wBar ↦ wBar ^ (k₂ - 1) *
        contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (k₁ - 1) * K z zBar wBar)) 0 ε₂ := by
    intro z _
    refine ContinuousOn.circleIntegrable hε₂.le fun wBar hwBar ↦ ?_
    have hw0 := ne_zero_of_mem_sphere_zero_real hε₂ hwBar
    have hev : (fun u : ℂ ↦ u ^ (k₂ - 1) *
        contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (k₁ - 1) * K z zBar u)) =ᶠ[𝓝 wBar]
        (fun u : ℂ ↦ (c * C₁ * (z - w)⁻¹) * u ^ (k₂ - 1 + (M + E₁))) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hw0] with u hu
      rw [hres₁ z hu, mul_left_comm, ← zpow_add₀ hu]
    refine (ContinuousAt.congr_of_eventuallyEq ?_ hev).continuousWithinAt
    exact continuousAt_const.mul (continuousAt_id.zpow₀ _ (Or.inl hw0))
  have hres₂ : ∀ z : ℂ,
      contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) *
        contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (k₁ - 1) * K z zBar wBar)) =
        (c * C₁ * (if k₂ - 1 + (M + E₁) = -1 then 1 else 0)) * (z - w)⁻¹ := by
    intro z
    have hcongr : EqOn
        (fun wBar ↦ wBar ^ (k₂ - 1) *
          contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (k₁ - 1) * K z zBar wBar))
        (fun wBar ↦ (c * C₁ * (z - w)⁻¹) * wBar ^ (k₂ - 1 + (M + E₁))) (sphere 0 ε₂) := by
      intro wBar hwBar
      have hw0 := ne_zero_of_mem_sphere_zero_real hε₂ hwBar
      dsimp only
      rw [hres₁ z hw0, mul_left_comm, ← zpow_add₀ hw0]
    rw [contourResidue_congr hε₂.le hcongr, contourResidue_const_mul,
      contourResidue_zpow_zero hε₂]
    ring
  have hci₃ : CircleIntegrable (fun z ↦ contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) *
      contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (k₁ - 1) * K z zBar wBar))) w R_z := by
    refine ContinuousOn.circleIntegrable hRz.le fun z hz ↦ ?_
    have hzw : z - w ≠ 0 := sub_ne_zero.mpr (ne_center_of_mem_sphere hRz hz)
    simp_rw [hres₂]
    exact (continuousAt_const.mul
      ((continuousAt_id.sub continuousAt_const).inv₀ hzw)).continuousWithinAt
  exact ⟨hci₁, hci₂, hci₃⟩

private lemma monomial_integrable_zeroOuterZBar {R_z ε₁ ε₂ : ℝ} (hRz : 0 < R_z)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (k₁ k₂ : ℤ) (w c : ℂ) (N : ℕ) (M : ℤ) :
    let K : ℂ → ℂ → ℂ → ℂ := fun z zBar wBar ↦ c * ((z - w)⁻¹ * (zBar - wBar) ^ N * wBar ^ M)
    (∀ z ∈ sphere w R_z, ∀ zBar ∈ sphere (0 : ℂ) ε₁,
      CircleIntegrable (fun wBar ↦ wBar ^ (k₂ - 1) * K z zBar wBar) 0 ε₂) ∧
    (∀ z ∈ sphere w R_z,
      CircleIntegrable (fun zBar ↦ zBar ^ (k₁ - 1) *
        contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) * K z zBar wBar)) 0 ε₁) ∧
    CircleIntegrable (fun z ↦ contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (k₁ - 1) *
      contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) * K z zBar wBar))) w R_z := by
  intro K
  have hci₁ : ∀ z ∈ sphere w R_z, ∀ zBar ∈ sphere (0 : ℂ) ε₁,
      CircleIntegrable (fun wBar ↦ wBar ^ (k₂ - 1) * K z zBar wBar) 0 ε₂ := by
    intro z _ zBar _
    refine ContinuousOn.circleIntegrable hε₂.le fun wBar hwBar ↦ ?_
    have hw0 := ne_zero_of_mem_sphere_zero_real hε₂ hwBar
    exact ((continuousAt_id.zpow₀ (k₂ - 1) (Or.inl hw0)).mul
      (continuousAt_const.mul
        ((continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).pow N)).mul
          (continuousAt_id.zpow₀ M (Or.inl hw0))))).continuousWithinAt
  let D₁ : ℂ := if -(N : ℤ) ≤ k₂ + M ∧ k₂ + M ≤ 0 then
    (-1 : ℂ) ^ (N - (-(k₂ + M)).toNat) * (N.choose (-(k₂ + M)).toNat : ℂ) else 0
  let E₂ : ℤ := if -(N : ℤ) ≤ k₂ + M ∧ k₂ + M ≤ 0 then
    ((N - (-(k₂ + M)).toNat : ℕ) : ℤ) else 0
  have hres₁ : ∀ z zBar : ℂ,
      contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) * K z zBar wBar) =
        (c * (-1 : ℂ) ^ N * D₁ * (z - w)⁻¹) * zBar ^ E₂ := by
    intro z zBar
    have hcongr : EqOn (fun wBar ↦ wBar ^ (k₂ - 1) * K z zBar wBar)
        (fun wBar ↦ (c * (z - w)⁻¹ * (-1 : ℂ) ^ N) *
          (wBar ^ (k₂ + M - 1) * (wBar - zBar) ^ N)) (sphere 0 ε₂) := by
      intro wBar hwBar
      have hw0 := ne_zero_of_mem_sphere_zero_real hε₂ hwBar
      dsimp only [K]
      have hsub : (zBar - wBar) ^ N = (-1 : ℂ) ^ N * (wBar - zBar) ^ N := by
        rw [show zBar - wBar = (-1 : ℂ) * (wBar - zBar) by ring, mul_pow]
      rw [hsub]
      calc
        wBar ^ (k₂ - 1) * (c * ((z - w)⁻¹ * ((-1 : ℂ) ^ N * (wBar - zBar) ^ N) * wBar ^ M))
          = (c * (z - w)⁻¹ * (-1 : ℂ) ^ N) *
              ((wBar ^ (k₂ - 1) * wBar ^ M) * (wBar - zBar) ^ N) := by ring
        _ = (c * (z - w)⁻¹ * (-1 : ℂ) ^ N) *
              (wBar ^ (k₂ + M - 1) * (wBar - zBar) ^ N) := by
            rw [← zpow_add₀ hw0, show k₂ - 1 + M = k₂ + M - 1 by omega]
    rw [contourResidue_congr hε₂.le hcongr, contourResidue_const_mul,
      contourResidue_zero_zpow_mul_sub_pow hε₂ zBar N (k₂ + M)]
    by_cases hk : -(N : ℤ) ≤ k₂ + M ∧ k₂ + M ≤ 0
    · simp only [D₁, E₂, ite_eq_left hk, zpow_natCast]
      ring
    · simp only [hk, ↓reduceIte, D₁, E₂, mul_zero, zero_mul]
  have hci₂ : ∀ z ∈ sphere w R_z,
      CircleIntegrable (fun zBar ↦ zBar ^ (k₁ - 1) *
        contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) * K z zBar wBar)) 0 ε₁ := by
    intro z _
    refine ContinuousOn.circleIntegrable hε₁.le fun zBar hzBar ↦ ?_
    have hz0 := ne_zero_of_mem_sphere_zero_real hε₁ hzBar
    simp_rw [hres₁]
    exact ((continuousAt_id.zpow₀ (k₁ - 1) (Or.inl hz0)).mul
      (continuousAt_const.mul (continuousAt_id.zpow₀ E₂ (Or.inl hz0)))).continuousWithinAt
  have hres₂ : ∀ z : ℂ,
      contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (k₁ - 1) *
        contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) * K z zBar wBar)) =
        (c * (-1 : ℂ) ^ N * D₁ * (if k₁ - 1 + E₂ = -1 then 1 else 0)) * (z - w)⁻¹ := by
    intro z
    have hcongr : EqOn
        (fun zBar ↦ zBar ^ (k₁ - 1) *
          contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) * K z zBar wBar))
        (fun zBar ↦ (c * (-1 : ℂ) ^ N * D₁ * (z - w)⁻¹) * zBar ^ (k₁ - 1 + E₂))
        (sphere 0 ε₁) := by
      intro zBar hzBar
      have hz0 := ne_zero_of_mem_sphere_zero_real hε₁ hzBar
      dsimp only
      rw [hres₁ z zBar, mul_left_comm, ← zpow_add₀ hz0]
    rw [contourResidue_congr hε₁.le hcongr, contourResidue_const_mul,
      contourResidue_zpow_zero hε₁]
    ring
  have hci₃ : CircleIntegrable (fun z ↦ contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (k₁ - 1) *
      contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) * K z zBar wBar))) w R_z := by
    refine ContinuousOn.circleIntegrable hRz.le fun z hz ↦ ?_
    have hzw : z - w ≠ 0 := sub_ne_zero.mpr (ne_center_of_mem_sphere hRz hz)
    simp_rw [hres₂]
    exact (continuousAt_const.mul
      ((continuousAt_id.sub continuousAt_const).inv₀ hzw)).continuousWithinAt
  exact ⟨hci₁, hci₂, hci₃⟩

private lemma twoDCommutatorZero_sum_monomial_add_regular {ι : Type*} (s : Finset ι)
    (coeff : ι → ℂ) (N : ι → ℕ) (M : ι → ℤ)
    {R_z ε₁ ε₂ : ℝ} (hRz : 0 < R_z) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (k₁ k₂ : ℤ) (w : ℂ)
    {F : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hF : ∀ z zBar wBar,
      F z zBar w wBar = ∑ i ∈ s, coeff i * ((z - w)⁻¹ * (zBar - wBar) ^ N i * wBar ^ M i))
    {R_reg : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hR_cont : ContinuousOn (fun q : ℂ × ℂ × ℂ ↦ R_reg q.1 q.2.1 w q.2.2)
      {q | q.1 ∈ sphere w R_z ∧ q.2.2 ∈ sphere (0 : ℂ) ε₂ ∧ q.2.1 ∈ sphere (0 : ℂ) ε₁})
    (hR_holo : ∀ wBar ∈ sphere (0 : ℂ) ε₂, ∀ zBar ∈ sphere (0 : ℂ) ε₁,
      DifferentiableOn ℂ (fun z ↦ R_reg z zBar w wBar) (closedBall w R_z)) :
    twoDCommutatorZero R_z ε₁ ε₂ k₁ k₂
        (fun z zBar w' wBar ↦ F z zBar w' wBar + R_reg z zBar w' wBar) w =
      ∑ i ∈ s, coeff i *
        twoDCommutatorZero R_z ε₁ ε₂ k₁ k₂
          (fun z zBar w' wBar ↦ (z - w')⁻¹ * (zBar - wBar) ^ N i * wBar ^ M i) w := by
  obtain ⟨hciR₁, hciR₂, hciR₃, hvanishR⟩ :=
    regular_triple_integrability_and_vanishing hRz hε₁.le hε₂ (fun _ ↦ 0) continuous_const
      (fun _ _ _ hz ↦ ne_zero_of_mem_sphere_zero_real hε₁ hz) k₁ k₂ w R_reg hR_cont hR_holo
  let K : ι → ℂ → ℂ → ℂ → ℂ := fun i z zBar wBar ↦
    coeff i * ((z - w)⁻¹ * (zBar - wBar) ^ N i * wBar ^ M i)
  have hm : ∀ i ∈ s,
      (∀ z ∈ sphere w R_z, ∀ wBar ∈ sphere (0 : ℂ) ε₂,
        CircleIntegrable (fun zBar ↦ zBar ^ (k₁ - 1) * K i z zBar wBar) 0 ε₁) ∧
      (∀ z ∈ sphere w R_z,
        CircleIntegrable (fun wBar ↦ wBar ^ (k₂ - 1) *
          contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (k₁ - 1) * K i z zBar wBar)) 0 ε₂) ∧
      CircleIntegrable (fun z ↦ contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) *
        contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (k₁ - 1) * K i z zBar wBar))) w R_z :=
    fun i _ ↦ monomial_integrable_zero hRz hε₁ hε₂ k₁ k₂ w (coeff i) (N i) (M i)
  have hciF₁ : ∀ z ∈ sphere w R_z, ∀ wBar ∈ sphere (0 : ℂ) ε₂,
      CircleIntegrable (fun zBar ↦ zBar ^ (k₁ - 1) * F z zBar w wBar) 0 ε₁ := by
    intro z hz wBar hwBar
    have heq : (fun zBar ↦ zBar ^ (k₁ - 1) * F z zBar w wBar) =
        (fun zBar ↦ ∑ i ∈ s, zBar ^ (k₁ - 1) * K i z zBar wBar) := by
      funext zBar; rw [hF z zBar wBar, Finset.mul_sum]
    rw [heq]
    exact CircleIntegrable.fun_sum s fun i hi ↦ (hm i hi).1 z hz wBar hwBar
  have hresF₁ : ∀ z ∈ sphere w R_z, ∀ wBar ∈ sphere (0 : ℂ) ε₂,
      contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (k₁ - 1) * F z zBar w wBar) =
        ∑ i ∈ s, contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (k₁ - 1) * K i z zBar wBar) := by
    intro z hz wBar hwBar
    have heq : (fun zBar ↦ zBar ^ (k₁ - 1) * F z zBar w wBar) =
        (fun zBar ↦ ∑ i ∈ s, zBar ^ (k₁ - 1) * K i z zBar wBar) := by
      funext zBar; rw [hF z zBar wBar, Finset.mul_sum]
    rw [heq, contourResidue_finset_sum s 0 ε₁ _ fun i hi ↦ (hm i hi).1 z hz wBar hwBar]
  have hciF₂ : ∀ z ∈ sphere w R_z,
      CircleIntegrable (fun wBar ↦ wBar ^ (k₂ - 1) *
        contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (k₁ - 1) * F z zBar w wBar)) 0 ε₂ := by
    intro z hz
    refine circleIntegrable_congr hε₂.le (fun wBar hwBar ↦ ?_)
      (CircleIntegrable.fun_sum s fun i hi ↦ (hm i hi).2.1 z hz)
    rw [hresF₁ z hz wBar hwBar, Finset.mul_sum]
  have hresF₂ : ∀ z ∈ sphere w R_z,
      contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) *
        contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (k₁ - 1) * F z zBar w wBar)) =
        ∑ i ∈ s, contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) *
          contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (k₁ - 1) * K i z zBar wBar)) := by
    intro z hz
    have hcongr : EqOn
        (fun wBar ↦ wBar ^ (k₂ - 1) *
          contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (k₁ - 1) * F z zBar w wBar))
        (fun wBar ↦ ∑ i ∈ s, wBar ^ (k₂ - 1) *
          contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (k₁ - 1) * K i z zBar wBar))
        (sphere 0 ε₂) := by
      intro wBar hwBar; dsimp only; rw [hresF₁ z hz wBar hwBar, Finset.mul_sum]
    rw [contourResidue_congr hε₂.le hcongr,
      contourResidue_finset_sum s 0 ε₂ _ fun i hi ↦ (hm i hi).2.1 z hz]
  have hciF₃ : CircleIntegrable (fun z ↦ contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) *
      contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (k₁ - 1) * F z zBar w wBar))) w R_z := by
    refine circleIntegrable_congr hRz.le (fun z hz ↦ ?_)
      (CircleIntegrable.fun_sum s fun i hi ↦ (hm i hi).2.2)
    exact (hresF₂ z hz).symm
  have hcongr_z : EqOn
      (fun z ↦ contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) *
        contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (k₁ - 1) *
          (F z zBar w wBar + R_reg z zBar w wBar))))
      (fun z ↦ contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) *
        contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (k₁ - 1) * F z zBar w wBar)) +
        contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) *
          contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (k₁ - 1) * R_reg z zBar w wBar)))
      (sphere w R_z) := by
    intro z hz; dsimp only
    have hcongr_w : EqOn
        (fun wBar ↦ wBar ^ (k₂ - 1) *
          contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (k₁ - 1) *
            (F z zBar w wBar + R_reg z zBar w wBar)))
        (fun wBar ↦ wBar ^ (k₂ - 1) *
          contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (k₁ - 1) * F z zBar w wBar) +
          wBar ^ (k₂ - 1) *
            contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (k₁ - 1) * R_reg z zBar w wBar))
        (sphere 0 ε₂) := by
      intro wBar hwBar; dsimp only
      have hadd : (fun zBar ↦ zBar ^ (k₁ - 1) * (F z zBar w wBar + R_reg z zBar w wBar)) =
          (fun zBar ↦ zBar ^ (k₁ - 1) * F z zBar w wBar +
            zBar ^ (k₁ - 1) * R_reg z zBar w wBar) := funext fun _ ↦ mul_add _ _ _
      rw [hadd, contourResidue_add (hciF₁ z hz wBar hwBar) (hciR₁ z hz wBar hwBar), mul_add]
    rw [contourResidue_congr hε₂.le hcongr_w, contourResidue_add (hciF₂ z hz) (hciR₂ z hz)]
  rw [twoDCommutatorZero_def, contourResidue_congr hRz.le hcongr_z,
    contourResidue_add hciF₃ hciR₃, hvanishR, add_zero,
    contourResidue_congr hRz.le hresF₂,
    contourResidue_finset_sum s w R_z _ fun i hi ↦ (hm i hi).2.2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [twoDCommutatorZero_def]
  simp only [K, mul_left_comm _ (coeff i), contourResidue_const_mul]

private lemma twoDCommutatorZeroOuterZBar_sum_monomial_add_regular {ι : Type*} (s : Finset ι)
    (coeff : ι → ℂ) (N : ι → ℕ) (M : ι → ℤ)
    {R_z ε₁ ε₂ : ℝ} (hRz : 0 < R_z) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (k₁ k₂ : ℤ) (w : ℂ)
    {F : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hF : ∀ z zBar wBar,
      F z zBar w wBar = ∑ i ∈ s, coeff i * ((z - w)⁻¹ * (zBar - wBar) ^ N i * wBar ^ M i))
    {R_reg : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hR_cont : ContinuousOn (fun q : ℂ × ℂ × ℂ ↦ R_reg q.1 q.2.1 w q.2.2)
      {q | q.1 ∈ sphere w R_z ∧ q.2.2 ∈ sphere (0 : ℂ) ε₂ ∧ q.2.1 ∈ sphere (0 : ℂ) ε₁})
    (hR_holo : ∀ wBar ∈ sphere (0 : ℂ) ε₂, ∀ zBar ∈ sphere (0 : ℂ) ε₁,
      DifferentiableOn ℂ (fun z ↦ R_reg z zBar w wBar) (closedBall w R_z)) :
    twoDCommutatorZeroOuterZBar R_z ε₁ ε₂ k₁ k₂
        (fun z zBar w' wBar ↦ F z zBar w' wBar + R_reg z zBar w' wBar) w =
      ∑ i ∈ s, coeff i *
        twoDCommutatorZeroOuterZBar R_z ε₁ ε₂ k₁ k₂
          (fun z zBar w' wBar ↦ (z - w')⁻¹ * (zBar - wBar) ^ N i * wBar ^ M i) w := by
  let R_reg' : ℂ → ℂ → ℂ → ℂ → ℂ := fun z wBar w' zBar ↦ R_reg z zBar w' wBar
  have hR_cont' : ContinuousOn (fun q : ℂ × ℂ × ℂ ↦ R_reg' q.1 q.2.1 w q.2.2)
      {q | q.1 ∈ sphere w R_z ∧ q.2.2 ∈ sphere (0 : ℂ) ε₁ ∧ q.2.1 ∈ sphere (0 : ℂ) ε₂} := by
    refine hR_cont.comp
      (continuous_fst.prodMk (continuous_snd.snd.prodMk continuous_snd.fst)).continuousOn
      fun q hq ↦ ⟨hq.1, hq.2.2, hq.2.1⟩
  have hR_holo' : ∀ zBar ∈ sphere (0 : ℂ) ε₁, ∀ wBar ∈ sphere (0 : ℂ) ε₂,
      DifferentiableOn ℂ (fun z ↦ R_reg' z wBar w zBar) (closedBall w R_z) :=
    fun zBar hzBar wBar hwBar ↦ hR_holo wBar hwBar zBar hzBar
  obtain ⟨hciR₁, hciR₂, hciR₃, hvanishR⟩ :=
    regular_triple_integrability_and_vanishing hRz hε₂.le hε₁ (fun _ ↦ 0) continuous_const
      (fun _ _ _ hw ↦ ne_zero_of_mem_sphere_zero_real hε₂ hw) k₂ k₁ w R_reg' hR_cont' hR_holo'
  let K : ι → ℂ → ℂ → ℂ → ℂ := fun i z zBar wBar ↦
    coeff i * ((z - w)⁻¹ * (zBar - wBar) ^ N i * wBar ^ M i)
  have hm : ∀ i ∈ s,
      (∀ z ∈ sphere w R_z, ∀ zBar ∈ sphere (0 : ℂ) ε₁,
        CircleIntegrable (fun wBar ↦ wBar ^ (k₂ - 1) * K i z zBar wBar) 0 ε₂) ∧
      (∀ z ∈ sphere w R_z,
        CircleIntegrable (fun zBar ↦ zBar ^ (k₁ - 1) *
          contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) * K i z zBar wBar)) 0 ε₁) ∧
      CircleIntegrable (fun z ↦ contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (k₁ - 1) *
        contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) * K i z zBar wBar))) w R_z :=
    fun i _ ↦ monomial_integrable_zeroOuterZBar hRz hε₁ hε₂ k₁ k₂ w (coeff i) (N i) (M i)
  have hciF₁ : ∀ z ∈ sphere w R_z, ∀ zBar ∈ sphere (0 : ℂ) ε₁,
      CircleIntegrable (fun wBar ↦ wBar ^ (k₂ - 1) * F z zBar w wBar) 0 ε₂ := by
    intro z hz zBar hzBar
    have heq : (fun wBar ↦ wBar ^ (k₂ - 1) * F z zBar w wBar) =
        (fun wBar ↦ ∑ i ∈ s, wBar ^ (k₂ - 1) * K i z zBar wBar) := by
      funext wBar; rw [hF z zBar wBar, Finset.mul_sum]
    rw [heq]
    exact CircleIntegrable.fun_sum s fun i hi ↦ (hm i hi).1 z hz zBar hzBar
  have hresF₁ : ∀ z ∈ sphere w R_z, ∀ zBar ∈ sphere (0 : ℂ) ε₁,
      contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) * F z zBar w wBar) =
        ∑ i ∈ s, contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) * K i z zBar wBar) := by
    intro z hz zBar hzBar
    have heq : (fun wBar ↦ wBar ^ (k₂ - 1) * F z zBar w wBar) =
        (fun wBar ↦ ∑ i ∈ s, wBar ^ (k₂ - 1) * K i z zBar wBar) := by
      funext wBar; rw [hF z zBar wBar, Finset.mul_sum]
    rw [heq, contourResidue_finset_sum s 0 ε₂ _ fun i hi ↦ (hm i hi).1 z hz zBar hzBar]
  have hciF₂ : ∀ z ∈ sphere w R_z,
      CircleIntegrable (fun zBar ↦ zBar ^ (k₁ - 1) *
        contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) * F z zBar w wBar)) 0 ε₁ := by
    intro z hz
    refine circleIntegrable_congr hε₁.le (fun zBar hzBar ↦ ?_)
      (CircleIntegrable.fun_sum s fun i hi ↦ (hm i hi).2.1 z hz)
    rw [hresF₁ z hz zBar hzBar, Finset.mul_sum]
  have hresF₂ : ∀ z ∈ sphere w R_z,
      contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (k₁ - 1) *
        contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) * F z zBar w wBar)) =
        ∑ i ∈ s, contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (k₁ - 1) *
          contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) * K i z zBar wBar)) := by
    intro z hz
    have hcongr : EqOn
        (fun zBar ↦ zBar ^ (k₁ - 1) *
          contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) * F z zBar w wBar))
        (fun zBar ↦ ∑ i ∈ s, zBar ^ (k₁ - 1) *
          contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) * K i z zBar wBar))
        (sphere 0 ε₁) := by
      intro zBar hzBar; dsimp only; rw [hresF₁ z hz zBar hzBar, Finset.mul_sum]
    rw [contourResidue_congr hε₁.le hcongr,
      contourResidue_finset_sum s 0 ε₁ _ fun i hi ↦ (hm i hi).2.1 z hz]
  have hciF₃ : CircleIntegrable (fun z ↦ contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (k₁ - 1) *
      contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) * F z zBar w wBar))) w R_z := by
    refine circleIntegrable_congr hRz.le (fun z hz ↦ ?_)
      (CircleIntegrable.fun_sum s fun i hi ↦ (hm i hi).2.2)
    exact (hresF₂ z hz).symm
  have hcongr_z : EqOn
      (fun z ↦ contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (k₁ - 1) *
        contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) *
          (F z zBar w wBar + R_reg z zBar w wBar))))
      (fun z ↦ contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (k₁ - 1) *
        contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) * F z zBar w wBar)) +
        contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (k₁ - 1) *
          contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) * R_reg' z wBar w zBar)))
      (sphere w R_z) := by
    intro z hz; dsimp only [R_reg']
    have hcongr_w : EqOn
        (fun zBar ↦ zBar ^ (k₁ - 1) *
          contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) *
            (F z zBar w wBar + R_reg z zBar w wBar)))
        (fun zBar ↦ zBar ^ (k₁ - 1) *
          contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) * F z zBar w wBar) +
          zBar ^ (k₁ - 1) *
            contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) * R_reg z zBar w wBar))
        (sphere 0 ε₁) := by
      intro zBar hzBar; dsimp only
      have hadd : (fun wBar ↦ wBar ^ (k₂ - 1) * (F z zBar w wBar + R_reg z zBar w wBar)) =
          (fun wBar ↦ wBar ^ (k₂ - 1) * F z zBar w wBar +
            wBar ^ (k₂ - 1) * R_reg z zBar w wBar) := funext fun _ ↦ mul_add _ _ _
      rw [hadd, contourResidue_add (hciF₁ z hz zBar hzBar) (hciR₁ z hz zBar hzBar), mul_add]
    rw [contourResidue_congr hε₁.le hcongr_w, contourResidue_add (hciF₂ z hz) (hciR₂ z hz)]
  rw [twoDCommutatorZeroOuterZBar_def, contourResidue_congr hRz.le hcongr_z,
    contourResidue_add hciF₃ hciR₃, hvanishR, add_zero,
    contourResidue_congr hRz.le hresF₂,
    contourResidue_finset_sum s w R_z _ fun i hi ↦ (hm i hi).2.2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [twoDCommutatorZeroOuterZBar_def]
  simp only [K, mul_left_comm _ (coeff i), contourResidue_const_mul]

private def softCurrentIdxSet (A B C D pMin pMax : ℕ) : Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
  (Finset.Icc pMin pMax).sigma fun p ↦
    (Finset.range (A + B + C + D - 2 * p + 1)).sigma fun _ ↦
      Finset.range (A + B + C + D - 2 * p + 1)

private noncomputable def softCurrentMonomialCoeff (A B C D : ℕ) (κ : ℕ → ℂ)
    (H_mode : ℕ → ℕ → ℂ → ℂ) (w : ℂ) (x : Σ _ : ℕ, Σ _ : ℕ, ℕ) : ℂ :=
  let p := x.1
  let α := x.2.1
  let r := x.2.2
  let N_out := A + B + C + D - 2 * p
  if p ≤ C + D then
    -(κ p / 2) * (((N_out - α).choose (C + D - p) : ℕ) : ℂ) *
      (((N_out - r).choose α : ℕ) : ℂ) * H_mode p r w
  else 0

private lemma softCurrentOPESingular_eq_sum_monomial (A B C D pMin pMax : ℕ) (κ : ℕ → ℂ)
    {H_out : ℕ → ℂ → ℂ → ℂ} {H_mode : ℕ → ℕ → ℂ → ℂ} (w : ℂ)
    (hH : ∀ p ∈ Finset.Icc pMin pMax, ∀ wBar,
      H_out p w wBar = mhvModeExpansion (A + B + C + D - 2 * p) (H_mode p) w wBar) :
    ∀ z zBar wBar,
      softCurrentOPESingular (A + B) (C + D) pMin pMax κ H_out z zBar w wBar =
        ∑ x ∈ softCurrentIdxSet A B C D pMin pMax,
          softCurrentMonomialCoeff A B C D κ H_mode w x *
            ((z - w)⁻¹ * (zBar - wBar) ^ (x.2.1 + x.1) *
              wBar ^ ((A + B + C + D - 2 * x.1 - x.2.2 - x.2.1 : ℕ) : ℤ)) := by
  intro z zBar wBar
  rw [softCurrentOPESingular_def, softCurrentIdxSet, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.sum_sigma, softCurrentOPESingularTerm_def]
  have hN_eq : (A + B) + (C + D) - 2 * p = A + B + C + D - 2 * p := by omega
  rw [hN_eq]
  split_ifs with hpCD
  · rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    set N_out := A + B + C + D - 2 * p
    have hdiv := iteratedDeriv_mhvModeExpansion_div_factorial N_out α (H_mode p) w wBar (hH p hp)
    have hrearr :
        -(κ p / 2) * (z - w)⁻¹ *
            ((zBar - wBar) ^ (α + p) / (α.factorial : ℂ) *
              (((N_out - α).choose (C + D - p) : ℕ) : ℂ) *
              iteratedDeriv α (H_out p w) wBar) =
          (-(κ p / 2) * (z - w)⁻¹ * (zBar - wBar) ^ (α + p) *
            (((N_out - α).choose (C + D - p) : ℕ) : ℂ)) *
            (iteratedDeriv α (H_out p w) wBar / (α.factorial : ℂ)) := by ring
    rw [hrearr, hdiv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [softCurrentMonomialCoeff]
    rw [ite_eq_left hpCD, ← zpow_natCast wBar (N_out - r - α)]
    ring
  · simp [softCurrentMonomialCoeff, hpCD]

private lemma softCurrentOPESingular_monomial_sum_eval (A B C D pMin pMax : ℕ) (κ : ℕ → ℂ)
    (H_mode : ℕ → ℕ → ℂ → ℂ) (w : ℂ)
    (hpAC : ∀ p ∈ Finset.Icc pMin pMax, p ≤ A + C)
    (hpBD : ∀ p ∈ Finset.Icc pMin pMax, p ≤ B + D) :
    (∑ x ∈ softCurrentIdxSet A B C D pMin pMax,
      softCurrentMonomialCoeff A B C D κ H_mode w x *
        (if -((x.2.1 + x.1 : ℕ) : ℤ) ≤ -(A : ℤ) ∧ -(A : ℤ) ≤ 0 ∧
            -(A : ℤ) + -(C : ℤ) +
              ((A + B + C + D - 2 * x.1 - x.2.2 - x.2.1 : ℕ) : ℤ) +
              ((x.2.1 + x.1 : ℕ) : ℤ) = 0 then
          (-1 : ℂ) ^ ((x.2.1 + x.1) - (-(-(A : ℤ))).toNat) *
            (((x.2.1 + x.1).choose (-(-(A : ℤ))).toNat : ℕ) : ℂ)
        else 0)) =
      softCurrentGravCommutator pMin pMax κ A B C D
        (fun p w' ↦ H_mode p (B + D - p) w') w := by
  rw [softCurrentIdxSet, Finset.sum_sigma, softCurrentGravCommutator_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.sum_sigma, ← softCurrentOPESum_eq_softCurrentModeCoeff_all (hpAC p hp) (hpBD p hp),
    softCurrentOPESum_def]
  have hp1 := hpAC p hp
  have hp2 := hpBD p hp
  set N_out := A + B + C + D - 2 * p
  by_cases hpCD : p ≤ C + D
  · rw [ite_eq_left hpCD]
    have hBD_mem : B + D - p ∈ Finset.range (N_out + 1) := Finset.mem_range.mpr (by omega)
    have hr_collapse : ∀ α ∈ Finset.range (N_out + 1),
        (∑ r ∈ Finset.range (N_out + 1),
          softCurrentMonomialCoeff A B C D κ H_mode w ⟨p, ⟨α, r⟩⟩ *
            (if -((α + p : ℕ) : ℤ) ≤ -(A : ℤ) ∧ -(A : ℤ) ≤ 0 ∧
                -(A : ℤ) + -(C : ℤ) + ((N_out - r - α : ℕ) : ℤ) + ((α + p : ℕ) : ℤ) = 0 then
              (-1 : ℂ) ^ ((α + p) - (-(-(A : ℤ))).toNat) *
                (((α + p).choose (-(-(A : ℤ))).toNat : ℕ) : ℂ)
            else 0)) =
        softCurrentMonomialCoeff A B C D κ H_mode w ⟨p, ⟨α, B + D - p⟩⟩ *
          (if -((α + p : ℕ) : ℤ) ≤ -(A : ℤ) ∧ -(A : ℤ) ≤ 0 ∧
              -(A : ℤ) + -(C : ℤ) + ((N_out - (B + D - p) - α : ℕ) : ℤ) +
                ((α + p : ℕ) : ℤ) = 0 then
            (-1 : ℂ) ^ ((α + p) - (-(-(A : ℤ))).toNat) *
              (((α + p).choose (-(-(A : ℤ))).toNat : ℕ) : ℂ)
          else 0) := by
      intro α _
      refine Finset.sum_eq_single (B + D - p) (fun r hr_mem hr ↦ ?_)
        (fun hnot ↦ absurd hBD_mem hnot)
      have hr_le_N : r ≤ N_out := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem)
      by_cases hr_le : r ≤ N_out - α
      · have hnot : ¬ (-((α + p : ℕ) : ℤ) ≤ -(A : ℤ) ∧ -(A : ℤ) ≤ 0 ∧
            -(A : ℤ) + -(C : ℤ) + ((N_out - r - α : ℕ) : ℤ) + ((α + p : ℕ) : ℤ) = 0) := by
          omega
        rw [ite_eq_right hnot, mul_zero]
      · dsimp only [softCurrentMonomialCoeff]
        have hlt_choose : N_out - r < α := by omega
        rw [ite_eq_left hpCD, Nat.choose_eq_zero_of_lt hlt_choose,
          Nat.cast_zero, mul_zero, zero_mul, zero_mul]
    rw [Finset.sum_congr rfl hr_collapse]
    have hAC_sub : Finset.range (A + C - p + 1) ⊆ Finset.range (N_out + 1) :=
      Finset.range_subset.mpr fun α hα ↦
        Finset.mem_range.mpr (by dsimp [N_out]; omega)
    rw [← Finset.sum_subset hAC_sub (fun α _ hnot ↦ by
      have hlt : A + C - p < α := by rw [Finset.mem_range, not_lt] at hnot; exact hnot
      dsimp only [softCurrentMonomialCoeff]
      have hnr : N_out - (B + D - p) = A + C - p := by omega
      rw [ite_eq_left hpCD, hnr, Nat.choose_eq_zero_of_lt hlt,
        Nat.cast_zero, mul_zero, zero_mul, zero_mul])]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hα_le : α ≤ A + C - p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hα)
    have hnr : N_out - (B + D - p) = A + C - p := by omega
    have hna : N_out - α = (A + C - p) + (B + D - p) - α := by omega
    have hsum_zero : -(A : ℤ) + -(C : ℤ) + ((A + C - p - α : ℕ) : ℤ) +
        ((α + p : ℕ) : ℤ) = 0 := by omega
    have hneg_le : -(A : ℤ) ≤ 0 := by omega
    have htoNat : (-(-(A : ℤ))).toNat = A := by omega
    dsimp only [softCurrentMonomialCoeff]
    rw [ite_eq_left hpCD, hnr, hna, htoNat]
    by_cases hAα : A ≤ α + p
    · have hcond : -((α + p : ℕ) : ℤ) ≤ -(A : ℤ) ∧ -(A : ℤ) ≤ 0 ∧
          -(A : ℤ) + -(C : ℤ) + ((A + C - p - α : ℕ) : ℤ) +
            ((α + p : ℕ) : ℤ) = 0 := ⟨by omega, hneg_le, hsum_zero⟩
      push_cast at hcond ⊢
      rw [ite_eq_left hcond, ite_eq_left hAα]
      ring
    · have hcond : ¬ (-((α + p : ℕ) : ℤ) ≤ -(A : ℤ) ∧ -(A : ℤ) ≤ 0 ∧
          -(A : ℤ) + -(C : ℤ) + ((A + C - p - α : ℕ) : ℤ) +
            ((α + p : ℕ) : ℤ) = 0) := by omega
      push_cast at hcond ⊢
      rw [ite_eq_right hcond, ite_eq_right hAα]
      ring
  · rw [ite_eq_right hpCD]
    simp only [Int.cast_zero, mul_zero, zero_mul, neg_zero]
    refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
    simp [softCurrentMonomialCoeff, hpCD]

/-- Direct 2D contour derivation of Proposition 2.3 (`\eqref{soft-current-commutator}`) from the
singular soft-current OPE `\eqref{soft-current-OPEallspins}` plus any regular remainder
$R_{\mathrm{reg}}$ holomorphic in $z$ on $\overline{B}(w, R_z)$ and jointly continuous on the
three contour circles, for origin-centered contours `twoDCommutatorZero`. -/
theorem twoDCommutatorZero_softCurrentOPESingular_add_regular
    {R_z ε₁ ε₂ : ℝ} (hRz : 0 < R_z) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (A B C D pMin pMax : ℕ) (κ : ℕ → ℂ)
    {H_out : ℕ → ℂ → ℂ → ℂ} {H_mode : ℕ → ℕ → ℂ → ℂ} (w : ℂ)
    (hpAC : ∀ p ∈ Finset.Icc pMin pMax, p ≤ A + C)
    (hpBD : ∀ p ∈ Finset.Icc pMin pMax, p ≤ B + D)
    (hH : ∀ p ∈ Finset.Icc pMin pMax, ∀ wBar,
      H_out p w wBar = mhvModeExpansion (A + B + C + D - 2 * p) (H_mode p) w wBar)
    {R_reg : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hR_cont : ContinuousOn (fun q : ℂ × ℂ × ℂ ↦ R_reg q.1 q.2.1 w q.2.2)
      {q | q.1 ∈ sphere w R_z ∧ q.2.2 ∈ sphere (0 : ℂ) ε₂ ∧ q.2.1 ∈ sphere (0 : ℂ) ε₁})
    (hR_holo : ∀ wBar ∈ sphere (0 : ℂ) ε₂, ∀ zBar ∈ sphere (0 : ℂ) ε₁,
      DifferentiableOn ℂ (fun z ↦ R_reg z zBar w wBar) (closedBall w R_z)) :
    twoDCommutatorZero R_z ε₁ ε₂ (-(A : ℤ)) (-(C : ℤ))
        (fun z zBar w' wBar ↦
          softCurrentOPESingular (A + B) (C + D) pMin pMax κ H_out z zBar w' wBar +
            R_reg z zBar w' wBar) w =
      softCurrentGravCommutator pMin pMax κ A B C D
        (fun p w' ↦ H_mode p (B + D - p) w') w := by
  rw [twoDCommutatorZero_sum_monomial_add_regular (softCurrentIdxSet A B C D pMin pMax)
    (softCurrentMonomialCoeff A B C D κ H_mode w)
    (fun x ↦ x.2.1 + x.1) (fun x ↦ ((A + B + C + D - 2 * x.1 - x.2.2 - x.2.1 : ℕ) : ℤ))
    hRz hε₁ hε₂ (-(A : ℤ)) (-(C : ℤ)) w
    (softCurrentOPESingular_eq_sum_monomial A B C D pMin pMax κ w hH) hR_cont hR_holo,
    ← softCurrentOPESingular_monomial_sum_eval A B C D pMin pMax κ H_mode w hpAC hpBD]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [twoDCommutatorZero_inv_sub_mul_sub_pow_mul_zpow hRz hε₁ hε₂,
    twoDCommutatorZeroOuterZBar_inv_sub_mul_sub_pow_mul_zpow hRz hε₁ hε₂]

/-- Direct 2D contour derivation of Proposition 2.3 (`\eqref{soft-current-commutator}`) from the
singular soft-current OPE `\eqref{soft-current-OPEallspins}` using `twoDCommutatorZero`. -/
theorem twoDCommutatorZero_softCurrentOPESingular_eq
    {R_z ε₁ ε₂ : ℝ} (hRz : 0 < R_z) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (A B C D pMin pMax : ℕ) (κ : ℕ → ℂ)
    {H_out : ℕ → ℂ → ℂ → ℂ} {H_mode : ℕ → ℕ → ℂ → ℂ} (w : ℂ)
    (hpAC : ∀ p ∈ Finset.Icc pMin pMax, p ≤ A + C)
    (hpBD : ∀ p ∈ Finset.Icc pMin pMax, p ≤ B + D)
    (hH : ∀ p ∈ Finset.Icc pMin pMax, ∀ wBar,
      H_out p w wBar = mhvModeExpansion (A + B + C + D - 2 * p) (H_mode p) w wBar) :
    twoDCommutatorZero R_z ε₁ ε₂ (-(A : ℤ)) (-(C : ℤ))
        (softCurrentOPESingular (A + B) (C + D) pMin pMax κ H_out) w =
      softCurrentGravCommutator pMin pMax κ A B C D
        (fun p w' ↦ H_mode p (B + D - p) w') w := by
  simpa only [add_zero] using
    twoDCommutatorZero_softCurrentOPESingular_add_regular hRz hε₁ hε₂ A B C D pMin pMax κ w
      hpAC hpBD hH (R_reg := fun _ _ _ _ ↦ 0) continuousOn_const
      (fun _ _ _ _ ↦ differentiableOn_const 0)

/-- Direct 2D contour derivation of Proposition 2.3 (`\eqref{soft-current-commutator}`) from the
singular soft-current OPE `\eqref{soft-current-OPEallspins}` plus any regular remainder
$R_{\mathrm{reg}}$, using the swapped contour order `twoDCommutatorZeroOuterZBar`. -/
theorem twoDCommutatorZeroOuterZBar_softCurrentOPESingular_add_regular
    {R_z ε₁ ε₂ : ℝ} (hRz : 0 < R_z) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (A B C D pMin pMax : ℕ) (κ : ℕ → ℂ)
    {H_out : ℕ → ℂ → ℂ → ℂ} {H_mode : ℕ → ℕ → ℂ → ℂ} (w : ℂ)
    (hpAC : ∀ p ∈ Finset.Icc pMin pMax, p ≤ A + C)
    (hpBD : ∀ p ∈ Finset.Icc pMin pMax, p ≤ B + D)
    (hH : ∀ p ∈ Finset.Icc pMin pMax, ∀ wBar,
      H_out p w wBar = mhvModeExpansion (A + B + C + D - 2 * p) (H_mode p) w wBar)
    {R_reg : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hR_cont : ContinuousOn (fun q : ℂ × ℂ × ℂ ↦ R_reg q.1 q.2.1 w q.2.2)
      {q | q.1 ∈ sphere w R_z ∧ q.2.2 ∈ sphere (0 : ℂ) ε₂ ∧ q.2.1 ∈ sphere (0 : ℂ) ε₁})
    (hR_holo : ∀ wBar ∈ sphere (0 : ℂ) ε₂, ∀ zBar ∈ sphere (0 : ℂ) ε₁,
      DifferentiableOn ℂ (fun z ↦ R_reg z zBar w wBar) (closedBall w R_z)) :
    twoDCommutatorZeroOuterZBar R_z ε₁ ε₂ (-(A : ℤ)) (-(C : ℤ))
        (fun z zBar w' wBar ↦
          softCurrentOPESingular (A + B) (C + D) pMin pMax κ H_out z zBar w' wBar +
            R_reg z zBar w' wBar) w =
      softCurrentGravCommutator pMin pMax κ A B C D
        (fun p w' ↦ H_mode p (B + D - p) w') w := by
  rw [twoDCommutatorZeroOuterZBar_sum_monomial_add_regular (softCurrentIdxSet A B C D pMin pMax)
    (softCurrentMonomialCoeff A B C D κ H_mode w)
    (fun x ↦ x.2.1 + x.1) (fun x ↦ ((A + B + C + D - 2 * x.1 - x.2.2 - x.2.1 : ℕ) : ℤ))
    hRz hε₁ hε₂ (-(A : ℤ)) (-(C : ℤ)) w
    (softCurrentOPESingular_eq_sum_monomial A B C D pMin pMax κ w hH) hR_cont hR_holo,
    ← softCurrentOPESingular_monomial_sum_eval A B C D pMin pMax κ H_mode w hpAC hpBD]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [twoDCommutatorZeroOuterZBar_inv_sub_mul_sub_pow_mul_zpow hRz hε₁ hε₂]

/-- Direct 2D contour derivation of Proposition 2.3 (`\eqref{soft-current-commutator}`) from the
singular soft-current OPE `\eqref{soft-current-OPEallspins}` using
`twoDCommutatorZeroOuterZBar`. -/
theorem twoDCommutatorZeroOuterZBar_softCurrentOPESingular_eq
    {R_z ε₁ ε₂ : ℝ} (hRz : 0 < R_z) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (A B C D pMin pMax : ℕ) (κ : ℕ → ℂ)
    {H_out : ℕ → ℂ → ℂ → ℂ} {H_mode : ℕ → ℕ → ℂ → ℂ} (w : ℂ)
    (hpAC : ∀ p ∈ Finset.Icc pMin pMax, p ≤ A + C)
    (hpBD : ∀ p ∈ Finset.Icc pMin pMax, p ≤ B + D)
    (hH : ∀ p ∈ Finset.Icc pMin pMax, ∀ wBar,
      H_out p w wBar = mhvModeExpansion (A + B + C + D - 2 * p) (H_mode p) w wBar) :
    twoDCommutatorZeroOuterZBar R_z ε₁ ε₂ (-(A : ℤ)) (-(C : ℤ))
        (softCurrentOPESingular (A + B) (C + D) pMin pMax κ H_out) w =
      softCurrentGravCommutator pMin pMax κ A B C D
        (fun p w' ↦ H_mode p (B + D - p) w') w := by
  simpa only [add_zero] using
    twoDCommutatorZeroOuterZBar_softCurrentOPESingular_add_regular hRz hε₁ hε₂ A B C D
      pMin pMax κ w hpAC hpBD hH (R_reg := fun _ _ _ _ ↦ 0) continuousOn_const
      (fun _ _ _ _ ↦ differentiableOn_const 0)

/-- Unconditional joint-hypothesis non-vacuity witness for
`twoDCommutatorZero_softCurrentOPESingular_add_regular` at $(A, B, C, D) = (1, 1, 1, 1)$ and
$p \in [0, 1]$ with nonzero coupling $\kappa_p = 2$, nonzero MHV output currents $H_{\mathrm{out}}$,
and nonzero regular remainder $R_{\mathrm{reg}}$, producing a nonzero 2D contour commutator. -/
theorem twoDCommutatorZero_softCurrentOPESingular_nonempty :
    ∃ (R_z ε₁ ε₂ : ℝ) (A B C D pMin pMax : ℕ) (κ : ℕ → ℂ)
      (H_out : ℕ → ℂ → ℂ → ℂ) (H_mode : ℕ → ℕ → ℂ → ℂ) (w : ℂ)
      (R_reg : ℂ → ℂ → ℂ → ℂ → ℂ),
      0 < R_z ∧ 0 < ε₁ ∧ 0 < ε₂ ∧
      A = 1 ∧ B = 1 ∧ C = 1 ∧ D = 1 ∧ pMin = 0 ∧ pMax = 1 ∧
      (∀ p ∈ Finset.Icc pMin pMax, κ p ≠ 0) ∧
      (∀ p ∈ Finset.Icc pMin pMax, p ≤ A + C) ∧
      (∀ p ∈ Finset.Icc pMin pMax, p ≤ B + D) ∧
      (∀ p ∈ Finset.Icc pMin pMax, ∀ wBar,
        H_out p w wBar = mhvModeExpansion (A + B + C + D - 2 * p) (H_mode p) w wBar) ∧
      (∀ p ∈ Finset.Icc pMin pMax, H_out p w 0 ≠ 0) ∧
      ContinuousOn (fun q : ℂ × ℂ × ℂ ↦ R_reg q.1 q.2.1 w q.2.2)
        {q | q.1 ∈ sphere w R_z ∧ q.2.2 ∈ sphere (0 : ℂ) ε₂ ∧ q.2.1 ∈ sphere (0 : ℂ) ε₁} ∧
      (∀ wBar ∈ sphere (0 : ℂ) ε₂, ∀ zBar ∈ sphere (0 : ℂ) ε₁,
        DifferentiableOn ℂ (fun z ↦ R_reg z zBar w wBar) (closedBall w R_z)) ∧
      (∀ z zBar w' wBar, R_reg z zBar w' wBar ≠ 0) ∧
      twoDCommutatorZero R_z ε₁ ε₂ (-(A : ℤ)) (-(C : ℤ))
        (fun z zBar w' wBar ↦
          softCurrentOPESingular (A + B) (C + D) pMin pMax κ H_out z zBar w' wBar +
            R_reg z zBar w' wBar) w ≠ 0 := by
  let κ : ℕ → ℂ := fun _ ↦ 2
  let H_mode : ℕ → ℕ → ℂ → ℂ := fun _ _ _ ↦ 1
  let H_out : ℕ → ℂ → ℂ → ℂ := fun p w' wBar ↦
    mhvModeExpansion (1 + 1 + 1 + 1 - 2 * p) (H_mode p) w' wBar
  let R_reg : ℂ → ℂ → ℂ → ℂ → ℂ := fun _ _ _ _ ↦ 1
  have hpAC : ∀ p ∈ Finset.Icc 0 1, p ≤ 1 + 1 := fun p hp ↦ by
    have := (Finset.mem_Icc.mp hp).2; omega
  have hpBD : ∀ p ∈ Finset.Icc 0 1, p ≤ 1 + 1 := hpAC
  have hH : ∀ p ∈ Finset.Icc 0 1, ∀ wBar,
      H_out p 0 wBar = mhvModeExpansion (1 + 1 + 1 + 1 - 2 * p) (H_mode p) 0 wBar :=
    fun _ _ _ ↦ rfl
  have hR_cont : ContinuousOn (fun q : ℂ × ℂ × ℂ ↦ R_reg q.1 q.2.1 0 q.2.2)
      {q | q.1 ∈ sphere (0 : ℂ) 1 ∧ q.2.2 ∈ sphere (0 : ℂ) 1 ∧
        q.2.1 ∈ sphere (0 : ℂ) 1} := continuousOn_const
  have hR_holo : ∀ wBar ∈ sphere (0 : ℂ) 1, ∀ zBar ∈ sphere (0 : ℂ) 1,
      DifferentiableOn ℂ (fun z ↦ R_reg z zBar 0 wBar) (closedBall 0 1) :=
    fun _ _ _ _ ↦ differentiableOn_const 1
  refine ⟨1, 1, 1, 1, 1, 1, 1, 0, 1, κ, H_out, H_mode, 0, R_reg,
    by norm_num, by norm_num, by norm_num, rfl, rfl, rfl, rfl, rfl, rfl,
    fun _ _ ↦ two_ne_zero, hpAC, hpBD, hH,
    fun p hp ↦ ?_, hR_cont, hR_holo, fun _ _ _ _ ↦ one_ne_zero, ?_⟩
  · have hp_le : p ≤ 1 := (Finset.mem_Icc.mp hp).2
    interval_cases p <;>
      simp [H_out, mhvModeExpansion_def, H_mode, Finset.sum_range_succ]
  · rw [twoDCommutatorZero_softCurrentOPESingular_add_regular
      (by norm_num) (by norm_num) (by norm_num) 1 1 1 1 0 1 κ 0 hpAC hpBD hH hR_cont hR_holo,
      softCurrentGravCommutator_def]
    have hIcc : Finset.Icc 0 1 = {0, 1} := by decide
    have hcoeff0 : softCurrentModeCoeff 1 1 1 1 0 = 4 := by decide
    have hcoeff1 : softCurrentModeCoeff 1 1 1 1 1 = 0 := by decide
    rw [hIcc, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), hcoeff0, hcoeff1]
    norm_num [κ, H_mode]

/-- Factorial normalization factor $(-m + q - 1)!\,(m + q - 1)!$ relating $\widetilde{W}_m^{q,s}$
to $H_m^{s + 2(1 - q), s}$ in `\eqref{w-fourier-mode-def}`. -/
def wModeNormFactor (q m : ℤ) : ℕ :=
  (-m + q - 1).toNat.factorial * (m + q - 1).toNat.factorial

theorem wModeNormFactor_def (q m : ℤ) :
    wModeNormFactor q m = (-m + q - 1).toNat.factorial * (m + q - 1).toNat.factorial :=
  rfl

/-- Light-transformed $\widetilde{W}_{1+\infty}$ Fourier mode
$\widetilde{W}_m^{q,s}(z) = (-m + q - 1)!\,(m + q - 1)!\,H_m^{s + 2(1 - q), s}(z)$
(`\eqref{w-fourier-mode-def}`). -/
noncomputable def wModeNormalized (q m : ℤ) (H_mode : ℂ → ℂ) (z : ℂ) : ℂ :=
  (wModeNormFactor q m : ℂ) * H_mode z

theorem wModeNormalized_def (q m : ℤ) (H_mode : ℂ → ℂ) (z : ℂ) :
    wModeNormalized q m H_mode z = (wModeNormFactor q m : ℂ) * H_mode z :=
  rfl

/-- Derivation of the $\widetilde{W}_{1+\infty}$ algebra relation (`\eqref{Wgeneral}`,
Proposition 3.2) from the celestial soft-current commutator (`\eqref{soft-current-commutator}`)
under the factorial mode rescaling `\eqref{w-fourier-mode-def}` inside the MHV wedge
$|m| \le q_1 - 1$, $|n| \le q_2 - 1$. -/
theorem wModeNormalized_commutator_eq_structureN {q₁ q₂ m n : ℤ}
    (hm₁ : -m + q₁ - 1 ≥ 0) (hm₂ : m + q₁ - 1 ≥ 0)
    (hn₁ : -n + q₂ - 1 ≥ 0) (hn₂ : n + q₂ - 1 ≥ 0)
    (pMin pMax : ℕ) (κ : ℕ → ℂ) (H_out : ℕ → ℂ → ℂ) (w : ℂ)
    (hp₁ : ∀ p ∈ Finset.Icc pMin pMax,
      (p : ℤ) ≤ (-m + q₁ - 1) + (-n + q₂ - 1))
    (hp₂ : ∀ p ∈ Finset.Icc pMin pMax,
      (p : ℤ) ≤ (m + q₁ - 1) + (n + q₂ - 1)) :
    (wModeNormFactor q₁ m : ℂ) * (wModeNormFactor q₂ n : ℂ) *
        softCurrentGravCommutator pMin pMax κ
          (-m + q₁ - 1).toNat (m + q₁ - 1).toNat
          (-n + q₂ - 1).toNat (n + q₂ - 1).toNat H_out w =
      -∑ p ∈ Finset.Icc pMin pMax,
        (κ p / 2) * structureN (q₁ : ℂ) (q₂ : ℂ) (m : ℂ) (n : ℂ) p *
          wModeNormalized (q₁ + q₂ - (p : ℤ) - 1) (m + n) (H_out p) w := by
  set A := (-m + q₁ - 1).toNat
  set B := (m + q₁ - 1).toNat
  set C := (-n + q₂ - 1).toNat
  set D := (n + q₂ - 1).toNat
  have hA : (-m + q₁ - 1 : ℂ) = (A : ℂ) := by
    have : (-m + q₁ - 1 : ℤ) = (A : ℤ) := (Int.toNat_of_nonneg hm₁).symm
    exact_mod_cast this
  have hB : (m + q₁ - 1 : ℂ) = (B : ℂ) := by
    have : (m + q₁ - 1 : ℤ) = (B : ℤ) := (Int.toNat_of_nonneg hm₂).symm
    exact_mod_cast this
  have hC : (-n + q₂ - 1 : ℂ) = (C : ℂ) := by
    have : (-n + q₂ - 1 : ℤ) = (C : ℤ) := (Int.toNat_of_nonneg hn₁).symm
    exact_mod_cast this
  have hD : (n + q₂ - 1 : ℂ) = (D : ℂ) := by
    have : (n + q₂ - 1 : ℤ) = (D : ℤ) := (Int.toNat_of_nonneg hn₂).symm
    exact_mod_cast this
  rw [softCurrentGravCommutator_def, mul_neg, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpAC_int : (p : ℤ) ≤ (A : ℤ) + (C : ℤ) := by
    have h1 := hp₁ p hp; omega
  have hpBD_int : (p : ℤ) ≤ (B : ℤ) + (D : ℤ) := by
    have h2 := hp₂ p hp; omega
  have hpAC : p ≤ A + C := by omega
  have hpBD : p ≤ B + D := by omega
  have houtA : (-(m + n) + (q₁ + q₂ - (p : ℤ) - 1) - 1).toNat = A + C - p := by omega
  have houtB : ((m + n) + (q₁ + q₂ - (p : ℤ) - 1) - 1).toNat = B + D - p := by omega
  have hbridge := factorial_mul_softCurrentModeCoeff_eq_structureN
    (R := ℂ) (q₁ := (q₁ : ℂ)) (q₂ := (q₂ : ℂ)) (m := (m : ℂ)) (n := (n : ℂ))
    (A := A) (B := B) (C := C) (D := D) (p := p) hB hA hD hC hpAC hpBD
  rw [wModeNormalized_def, wModeNormFactor_def, wModeNormFactor_def, wModeNormFactor_def,
    houtA, houtB]
  push_cast at hbridge ⊢
  calc
    (A.factorial : ℂ) * (B.factorial : ℂ) * ((C.factorial : ℂ) * (D.factorial : ℂ)) *
        ((κ p / 2) * (softCurrentModeCoeff A B C D p : ℂ) * H_out p w)
      = (κ p / 2) *
          (((A.factorial : ℂ) * (B.factorial : ℂ) * (C.factorial : ℂ) * (D.factorial : ℂ)) *
            (softCurrentModeCoeff A B C D p : ℂ)) * H_out p w := by ring
    _ = (κ p / 2) *
          ((((A + C - p).factorial : ℂ) * ((B + D - p).factorial : ℂ)) *
            structureN (q₁ : ℂ) (q₂ : ℂ) (m : ℂ) (n : ℂ) p) * H_out p w := by
          rw [hbridge]
    _ = (κ p / 2) * structureN (q₁ : ℂ) (q₂ : ℂ) (m : ℂ) (n : ℂ) p *
          (((A + C - p).factorial : ℂ) * ((B + D - p).factorial : ℂ) * H_out p w) := by ring

/-- Factorial normalization factor $(-m + q - 1)!\,(m + q - 1)!$ parameterized by doubled
weights $(2q, 2m) \in \mathbb{Z}^2$ so it applies uniformly to both integer and half-integer
conformal weights. -/
def wModeNormFactorHalf (twoQ twoM : ℤ) : ℕ :=
  ((-twoM + twoQ - 2) / 2).toNat.factorial * ((twoM + twoQ - 2) / 2).toNat.factorial

theorem wModeNormFactorHalf_def (twoQ twoM : ℤ) :
    wModeNormFactorHalf twoQ twoM =
      ((-twoM + twoQ - 2) / 2).toNat.factorial * ((twoM + twoQ - 2) / 2).toNat.factorial :=
  rfl

/-- Light-transformed $\widetilde{W}$ Fourier mode parameterized by doubled weights
$(2q, 2m) \in \mathbb{Z}^2$, covering both bosonic ($q, m \in \mathbb{Z}$) and fermionic
($q, m \in \mathbb{Z} + \frac{1}{2}$) sectors. -/
noncomputable def wModeNormalizedHalf (twoQ twoM : ℤ) (H_mode : ℂ → ℂ) (z : ℂ) : ℂ :=
  (wModeNormFactorHalf twoQ twoM : ℂ) * H_mode z

theorem wModeNormalizedHalf_def (twoQ twoM : ℤ) (H_mode : ℂ → ℂ) (z : ℂ) :
    wModeNormalizedHalf twoQ twoM H_mode z =
      (wModeNormFactorHalf twoQ twoM : ℂ) * H_mode z :=
  rfl

@[simp, grind =]
theorem wModeNormFactorHalf_two_mul (q m : ℤ) :
    wModeNormFactorHalf (2 * q) (2 * m) = wModeNormFactor q m := by
  rw [wModeNormFactorHalf_def, wModeNormFactor_def]
  have h1 : (-(2 * m) + 2 * q - 2) / 2 = -m + q - 1 := by omega
  have h2 : (2 * m + 2 * q - 2) / 2 = m + q - 1 := by omega
  rw [h1, h2]

@[simp, grind =]
theorem wModeNormalizedHalf_two_mul (q m : ℤ) (H_mode : ℂ → ℂ) (z : ℂ) :
    wModeNormalizedHalf (2 * q) (2 * m) H_mode z = wModeNormalized q m H_mode z := by
  rw [wModeNormalizedHalf_def, wModeNormalized_def, wModeNormFactorHalf_two_mul]

/-- Generalization of Proposition 3.2 (`\eqref{Wgeneral}`) to both integer and half-integer
weights $(q_1, q_2, m, n) = (\mathrm{twoQ}_1/2, \mathrm{twoQ}_2/2, \mathrm{twoM}/2,
\mathrm{twoN}/2)$ inside the MHV wedge. -/
theorem wModeNormalized_commutator_eq_structureN_general
    {twoQ₁ twoQ₂ twoM twoN : ℤ} {A B C D : ℕ}
    (hA : -twoM + twoQ₁ - 2 = 2 * (A : ℤ))
    (hB : twoM + twoQ₁ - 2 = 2 * (B : ℤ))
    (hC : -twoN + twoQ₂ - 2 = 2 * (C : ℤ))
    (hD : twoN + twoQ₂ - 2 = 2 * (D : ℤ))
    (pMin pMax : ℕ) (κ : ℕ → ℂ) (H_out : ℕ → ℂ → ℂ) (w : ℂ)
    (hpAC : ∀ p ∈ Finset.Icc pMin pMax, p ≤ A + C)
    (hpBD : ∀ p ∈ Finset.Icc pMin pMax, p ≤ B + D) :
    (wModeNormFactorHalf twoQ₁ twoM : ℂ) * (wModeNormFactorHalf twoQ₂ twoN : ℂ) *
        softCurrentGravCommutator pMin pMax κ A B C D H_out w =
      -∑ p ∈ Finset.Icc pMin pMax,
        (κ p / 2) *
          structureN ((twoQ₁ : ℂ) / 2) ((twoQ₂ : ℂ) / 2)
            ((twoM : ℂ) / 2) ((twoN : ℂ) / 2) p *
          wModeNormalizedHalf (twoQ₁ + twoQ₂ - 2 * (p : ℤ) - 2) (twoM + twoN)
            (H_out p) w := by
  have hf₁ : wModeNormFactorHalf twoQ₁ twoM = A.factorial * B.factorial := by
    rw [wModeNormFactorHalf_def,
      show (-twoM + twoQ₁ - 2) / 2 = (A : ℤ) by omega,
      show (twoM + twoQ₁ - 2) / 2 = (B : ℤ) by omega,
      Int.toNat_natCast, Int.toNat_natCast]
  have hf₂ : wModeNormFactorHalf twoQ₂ twoN = C.factorial * D.factorial := by
    rw [wModeNormFactorHalf_def,
      show (-twoN + twoQ₂ - 2) / 2 = (C : ℤ) by omega,
      show (twoN + twoQ₂ - 2) / 2 = (D : ℤ) by omega,
      Int.toNat_natCast, Int.toNat_natCast]
  have hBc : (twoM : ℂ) / 2 + (twoQ₁ : ℂ) / 2 - 1 = (B : ℂ) := by
    have h : (twoM + twoQ₁ - 2 : ℂ) = 2 * (B : ℂ) := by exact_mod_cast hB
    linear_combination h / 2
  have hAc : -((twoM : ℂ) / 2) + (twoQ₁ : ℂ) / 2 - 1 = (A : ℂ) := by
    have h : (-twoM + twoQ₁ - 2 : ℂ) = 2 * (A : ℂ) := by exact_mod_cast hA
    linear_combination h / 2
  have hDc : (twoN : ℂ) / 2 + (twoQ₂ : ℂ) / 2 - 1 = (D : ℂ) := by
    have h : (twoN + twoQ₂ - 2 : ℂ) = 2 * (D : ℂ) := by exact_mod_cast hD
    linear_combination h / 2
  have hCc : -((twoN : ℂ) / 2) + (twoQ₂ : ℂ) / 2 - 1 = (C : ℂ) := by
    have h : (-twoN + twoQ₂ - 2 : ℂ) = 2 * (C : ℂ) := by exact_mod_cast hC
    linear_combination h / 2
  rw [hf₁, hf₂, softCurrentGravCommutator_def, mul_neg, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp1 := hpAC p hp
  have hp2 := hpBD p hp
  have hf_out :
      wModeNormFactorHalf (twoQ₁ + twoQ₂ - 2 * (p : ℤ) - 2) (twoM + twoN) =
        (A + C - p).factorial * (B + D - p).factorial := by
    rw [wModeNormFactorHalf_def,
      show (-(twoM + twoN) + (twoQ₁ + twoQ₂ - 2 * (p : ℤ) - 2) - 2) / 2 =
        ((A + C - p : ℕ) : ℤ) by omega,
      show ((twoM + twoN) + (twoQ₁ + twoQ₂ - 2 * (p : ℤ) - 2) - 2) / 2 =
        ((B + D - p : ℕ) : ℤ) by omega,
      Int.toNat_natCast, Int.toNat_natCast]
  have hbridge := factorial_mul_softCurrentModeCoeff_eq_structureN
    (R := ℂ) (q₁ := (twoQ₁ : ℂ) / 2) (q₂ := (twoQ₂ : ℂ) / 2)
    (m := (twoM : ℂ) / 2) (n := (twoN : ℂ) / 2)
    (A := A) (B := B) (C := C) (D := D) (p := p) hBc hAc hDc hCc hp1 hp2
  rw [wModeNormalizedHalf_def, hf_out]
  push_cast at hbridge ⊢
  calc
    ((A.factorial : ℂ) * (B.factorial : ℂ)) * ((C.factorial : ℂ) * (D.factorial : ℂ)) *
        ((κ p / 2) * (softCurrentModeCoeff A B C D p : ℂ) * H_out p w)
      = (κ p / 2) *
          (((A.factorial : ℂ) * (B.factorial : ℂ) * (C.factorial : ℂ) * (D.factorial : ℂ)) *
            (softCurrentModeCoeff A B C D p : ℂ)) * H_out p w := by ring
    _ = (κ p / 2) *
          ((((A + C - p).factorial : ℂ) * ((B + D - p).factorial : ℂ)) *
            structureN ((twoQ₁ : ℂ) / 2) ((twoQ₂ : ℂ) / 2)
              ((twoM : ℂ) / 2) ((twoN : ℂ) / 2) p) * H_out p w := by
          rw [hbridge]
    _ = (κ p / 2) *
          structureN ((twoQ₁ : ℂ) / 2) ((twoQ₂ : ℂ) / 2)
            ((twoM : ℂ) / 2) ((twoN : ℂ) / 2) p *
          (((A + C - p).factorial : ℂ) * ((B + D - p).factorial : ℂ) * H_out p w) := by ring

/-- Half-integer spin specialization of `wModeNormalized_commutator_eq_structureN_general` for
weights $q_1 = r_1 + \frac{1}{2}$, $q_2 = r_2 + \frac{1}{2}$ and modes $m = m_0 + \frac{1}{2}$,
$n = n_0 + \frac{1}{2}$ inside the MHV wedge $|2m_0 + 1| \le 2r_1$, $|2n_0 + 1| \le 2r_2$
(equivalently $-r_1 \le m_0 \le r_1 - 1$ and $-r_2 \le n_0 \le r_2 - 1$), closing onto the
integer-weight mode $(q_1 + q_2 - p - 1, m + n) = (r_1 + r_2 - p, m_0 + n_0 + 1)$. -/
theorem wModeNormalizedHalf_commutator_eq_structureN_halfInt {r₁ r₂ m₀ n₀ : ℤ}
    (hm₁ : -r₁ ≤ m₀) (hm₂ : m₀ ≤ r₁ - 1)
    (hn₁ : -r₂ ≤ n₀) (hn₂ : n₀ ≤ r₂ - 1)
    (pMin pMax : ℕ) (κ : ℕ → ℂ) (H_out : ℕ → ℂ → ℂ) (w : ℂ)
    (hp₁ : ∀ p ∈ Finset.Icc pMin pMax, (p : ℤ) ≤ (r₁ - m₀ - 1) + (r₂ - n₀ - 1))
    (hp₂ : ∀ p ∈ Finset.Icc pMin pMax, (p : ℤ) ≤ (m₀ + r₁) + (n₀ + r₂)) :
    (wModeNormFactorHalf (2 * r₁ + 1) (2 * m₀ + 1) : ℂ) *
        (wModeNormFactorHalf (2 * r₂ + 1) (2 * n₀ + 1) : ℂ) *
        softCurrentGravCommutator pMin pMax κ
          (r₁ - m₀ - 1).toNat (m₀ + r₁).toNat
          (r₂ - n₀ - 1).toNat (n₀ + r₂).toNat H_out w =
      -∑ p ∈ Finset.Icc pMin pMax,
        (κ p / 2) *
          structureN ((r₁ : ℂ) + 1 / 2) ((r₂ : ℂ) + 1 / 2)
            ((m₀ : ℂ) + 1 / 2) ((n₀ : ℂ) + 1 / 2) p *
          wModeNormalized (r₁ + r₂ - (p : ℤ)) (m₀ + n₀ + 1) (H_out p) w := by
  have hA : -(2 * m₀ + 1) + (2 * r₁ + 1) - 2 = 2 * ((r₁ - m₀ - 1).toNat : ℤ) := by omega
  have hB : (2 * m₀ + 1) + (2 * r₁ + 1) - 2 = 2 * ((m₀ + r₁).toNat : ℤ) := by omega
  have hC : -(2 * n₀ + 1) + (2 * r₂ + 1) - 2 = 2 * ((r₂ - n₀ - 1).toNat : ℤ) := by omega
  have hD : (2 * n₀ + 1) + (2 * r₂ + 1) - 2 = 2 * ((n₀ + r₂).toNat : ℤ) := by omega
  have hpAC : ∀ p ∈ Finset.Icc pMin pMax, p ≤ (r₁ - m₀ - 1).toNat + (r₂ - n₀ - 1).toNat :=
    fun p hp ↦ by have h := hp₁ p hp; omega
  have hpBD : ∀ p ∈ Finset.Icc pMin pMax, p ≤ (m₀ + r₁).toNat + (n₀ + r₂).toNat :=
    fun p hp ↦ by have h := hp₂ p hp; omega
  rw [wModeNormalized_commutator_eq_structureN_general hA hB hC hD pMin pMax κ H_out w hpAC hpBD]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hq₁ : (((2 * r₁ + 1 : ℤ) : ℂ) / 2) = (r₁ : ℂ) + 1 / 2 := by push_cast; ring
  have hq₂ : (((2 * r₂ + 1 : ℤ) : ℂ) / 2) = (r₂ : ℂ) + 1 / 2 := by push_cast; ring
  have hm : (((2 * m₀ + 1 : ℤ) : ℂ) / 2) = (m₀ : ℂ) + 1 / 2 := by push_cast; ring
  have hn : (((2 * n₀ + 1 : ℤ) : ℂ) / 2) = (n₀ : ℂ) + 1 / 2 := by push_cast; ring
  have houtQ : (2 * r₁ + 1) + (2 * r₂ + 1) - 2 * (p : ℤ) - 2 = 2 * (r₁ + r₂ - (p : ℤ)) := by ring
  have houtM : (2 * m₀ + 1) + (2 * n₀ + 1) = 2 * (m₀ + n₀ + 1) := by ring
  rw [hq₁, hq₂, hm, hn, houtQ, houtM, wModeNormalizedHalf_two_mul]

end CelestialModeBridge

end Papers.arxiv_2306_11693
