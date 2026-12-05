module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Lustri, Ines Aniceto, Daniel
   J. VandenHeuvel, Scott W. McCue, "Locating complex singularities of Burgers' equation using
   exponential asymptotics and transseries", arXiv:2307.10508, https://arxiv.org/abs/2307.10508,
   DOI: https://doi.org/10.1098/rspa.2023.0516. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_10508.ExactSolution
public import Papers.arxiv_2307_10508.Transseries

/-!
# Transasymptotic Pole and Zero $\tau$-Series (`arXiv:2307.10508`, Sections 5.1 & 6.1)

Formalizes the transasymptotic $\tau$-series pole and zero matching in Sections 5.1 and 6.1
(`main.tex` lines 578–612 and 648–659) of Lustri, Aniceto, VandenHeuvel, and McCue
(`arXiv:2307.10508`) under standard Lean axioms:
- Pole and zero $\tau$-series coefficients `poleTau1` (`\eqref{eq.tau1}`), `poleTau2`
  (`\eqref{e.tau2}`), `zeroTau1` (`\eqref{eq.tauzer}`), and `zeroTau2`, with exact agreement
  against the parabolic-cylinder Stokes coefficients (`ExactSolution`).
- Simple-pole ansatz expansion (`\eqref{eq.Fs0}`–`\eqref{eq.Fss}`), uniqueness of
  $(\tau_0, P(\tau)) = (-1, \tau)$, and removable-singularity / Laurent characterizations for
  $\tau_1$ and $\tau_2$.
- $\mathcal{O}(\xi^{-2})$ and $\mathcal{O}(\xi^{-4})$ zero-matching characterizations for
  `zeroTau1` and `zeroTau2`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_10508

open Asymptotics Filter Set Topology
open scoped Real

private lemma I_pow_three : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring

private lemma asympCoeff_two (a : ℂ) : Complex.parabolicCylinderUAsympCoeff a 2 =
    (a + 1 / 2) * (a + 3 / 2) * (a + 5 / 2) * (a + 7 / 2) / 8 := by
  rw [Complex.parabolicCylinderUAsympCoeff_succ, Complex.parabolicCylinderUAsympCoeff_succ,
    Complex.parabolicCylinderUAsympCoeff_zero]; ring

private lemma tendsto_add_inv_nat (z : ℂ) :
    Tendsto (fun n : ℕ ↦ z + (((n : ℝ) + 1)⁻¹ : ℂ)) atTop (𝓝 z) := by
  have hr : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h0 : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ : ℂ)) atTop (𝓝 0) :=
    ((Complex.continuous_ofReal.tendsto 0).comp hr).congr fun n ↦ by simp
  simpa only [add_zero] using (tendsto_const_nhds (x := z)).add h0

private lemma inv_nat_add_one_ne_zero (n : ℕ) : (((n : ℝ) + 1)⁻¹ : ℂ) ≠ 0 := by
  simpa only [Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]
    using Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity : ((n : ℝ) + 1) ≠ 0))

/-! ### 1. Transasymptotic pole and zero `τ`-series (`main.tex` lines 578–612, 648–659) -/

section TransasymptoticTauSeries

/-- First pole-location correction
$\tau_1(\mu) = -\frac{\mathrm{i}}{2} + \frac{1}{8\mu} - 2\mu$. -/
def poleTau1 (μ : ℂ) : ℂ := -Complex.I / 2 + 1 / (8 * μ) - 2 * μ
/-- Explicit defining formula for `Papers.arxiv_2307_10508.poleTau1`. -/
theorem poleTau1_def : poleTau1 = fun μ : ℂ ↦ -Complex.I / 2 + 1 / (8 * μ) - 2 * μ := by rfl
/-- Pointwise evaluation of `Papers.arxiv_2307_10508.poleTau1`. -/
@[simp, grind =] theorem poleTau1_apply (μ : ℂ) :
    poleTau1 μ = -Complex.I / 2 + 1 / (8 * μ) - 2 * μ := by rfl

/-- Agreement of `poleTau1` with `denomExpCoeff μ 1 - denomAlgCoeff μ 1` for $\mu \neq 0$. -/
theorem poleTau1_eq_denomExpCoeff_sub_algCoeff {μ : ℂ} (hμ : μ ≠ 0) :
    poleTau1 μ = denomExpCoeff μ 1 - denomAlgCoeff μ 1 := by
  rw [poleTau1_apply, denomExpCoeff_sub_algCoeff_one hμ]

/-- Second pole-location correction
$\tau_2(\mu) = 8\mu^2 - \frac{1}{128\mu^2} + \frac{9\mu\mathrm{i}}{2}$. -/
def poleTau2 (μ : ℂ) : ℂ := 8 * μ ^ 2 - 1 / (128 * μ ^ 2) + 9 * μ * Complex.I / 2
/-- Explicit defining formula for `Papers.arxiv_2307_10508.poleTau2`. -/
theorem poleTau2_def :
    poleTau2 = fun μ : ℂ ↦ 8 * μ ^ 2 - 1 / (128 * μ ^ 2) + 9 * μ * Complex.I / 2 := by rfl
/-- Pointwise evaluation of `Papers.arxiv_2307_10508.poleTau2`. -/
@[simp, grind =] theorem poleTau2_apply (μ : ℂ) :
    poleTau2 μ = 8 * μ ^ 2 - 1 / (128 * μ ^ 2) + 9 * μ * Complex.I / 2 := by rfl

/-- Agreement of `poleTau2` with the second-order Stokes denominator coefficient ($\mu \neq 0$). -/
theorem poleTau2_eq_denomCoeff {μ : ℂ} (hμ : μ ≠ 0) :
    poleTau2 μ = denomAlgCoeff μ 1 * denomExpCoeff μ 1 - denomExpCoeff μ 1 ^ 2 +
      denomExpCoeff μ 2 - denomAlgCoeff μ 2 := by
  rw [poleTau2_apply, denomAlgCoeff_one hμ, denomExpCoeff_one hμ, denomExpCoeff_apply μ 2,
    denomAlgCoeff_apply μ 2, asympCoeff_two, asympCoeff_two, innerOrder_apply]
  field_simp [hμ]; ring_nf; simp only [Complex.I_sq, I_pow_three]; ring

/-- Leading zero-location coefficient $\tau_1 = \mathrm{i}/2$. -/
def zeroTau1 : ℂ := Complex.I / 2
/-- Explicit defining formula for `Papers.arxiv_2307_10508.zeroTau1`. -/
theorem zeroTau1_def : zeroTau1 = Complex.I / 2 := by rfl
/-- Nonvanishing of `zeroTau1`. -/
theorem zeroTau1_ne_zero : zeroTau1 ≠ 0 := div_ne_zero Complex.I_ne_zero two_ne_zero

/-- Principal logarithm $\log(\tau_1) = \frac{\pi\mathrm{i}}{2} - \log 2$. -/
theorem log_zeroTau1_eq :
    Complex.log zeroTau1 = (Real.pi : ℂ) * Complex.I / 2 - (Real.log 2 : ℂ) := by
  rw [zeroTau1_def]; apply Complex.ext
  · rw [Complex.log_re, norm_div, Complex.norm_I, RCLike.norm_ofNat, one_div, Real.log_inv]
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.mul_I_re, Complex.ofReal_im,
      neg_zero, zero_div, Complex.ofReal_re, zero_sub]
  · rw [Complex.log_im, show Complex.I / 2 = ((1 / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.arg_real_mul Complex.I (by norm_num), Complex.arg_I]
    simp only [Complex.sub_im, Complex.div_ofNat_im, Complex.mul_I_im, Complex.ofReal_re,
      Complex.ofReal_im, sub_zero]

/-- Second zero coefficient
$\tau_2(\mu) = \mathrm{i}\mu + \frac{1}{4} - \frac{\mathrm{i}}{16\mu}$. -/
def zeroTau2 (μ : ℂ) : ℂ := Complex.I * μ + 1 / 4 - Complex.I / (16 * μ)
/-- Explicit defining formula for `Papers.arxiv_2307_10508.zeroTau2`. -/
theorem zeroTau2_def :
    zeroTau2 = fun μ : ℂ ↦ Complex.I * μ + 1 / 4 - Complex.I / (16 * μ) := by rfl
/-- Pointwise evaluation of `Papers.arxiv_2307_10508.zeroTau2`. -/
@[simp, grind =] theorem zeroTau2_apply (μ : ℂ) :
    zeroTau2 μ = Complex.I * μ + 1 / 4 - Complex.I / (16 * μ) := by rfl

/-- Agreement of `zeroTau2` with `zeroTau1 * (numAlgCoeff μ 1 - numExpCoeff μ 1)` ($\mu \neq 0$). -/
theorem zeroTau2_eq_numCoeff {μ : ℂ} (hμ : μ ≠ 0) :
    zeroTau2 μ = zeroTau1 * (numAlgCoeff μ 1 - numExpCoeff μ 1) := by
  rw [zeroTau2_apply, zeroTau1_def, numAlgCoeff_one hμ, numExpCoeff_one hμ]
  field_simp [hμ]; ring_nf; simp only [Complex.I_sq]; ring

/-- Dividing `transasymptoticApprox2` by $\xi$ expresses $U / \xi$ in rational-$\tau$ form. -/
theorem transasymptoticApprox2_div_xi (σ μ : ℂ) {ξ : ℂ} (hξ : ξ ≠ 0) :
    transasymptoticApprox2 σ μ ξ / ξ =
      transTau σ μ ξ / (1 + transTau σ μ ξ) +
        (1 / (ξ ^ 2 * (1 + transTau σ μ ξ) ^ 2)) *
          (transTau σ μ ξ * (1 - 4 * μ * Complex.I) *
            (1 + 4 * μ * Complex.I * transTau σ μ ξ) / (8 * μ) - Complex.I / 2) := by
  rw [transasymptoticApprox2_apply, resumA0_apply, resumA1_apply]; field_simp [hξ]

/-- Two-term large-$\xi$ asymptotic expansion of the simple-pole ansatz: for $\tau \neq \tau_0$,
the remainder is $\mathcal{O}(\|\xi\|^{-4})$ as $\|\xi\| \to \infty$. -/
theorem simplePoleAnsatz_sub_twoTerm_isBigO (P : ℂ → ℂ) (τ₀ τ₁ τ₂ τ : ℂ) (hτ : τ ≠ τ₀) :
    (fun ξ : ℂ ↦ P τ / (τ - τ₀ - τ₁ / ξ ^ 2 - τ₂ / ξ ^ 4) -
        (P τ / (τ - τ₀) + τ₁ * P τ / (ξ ^ 2 * (τ - τ₀) ^ 2)))
      =O[Bornology.cobounded ℂ] (fun ξ : ℂ ↦ ‖ξ‖ ^ (-4 : ℤ)) := by
  set d : ℂ := τ - τ₀
  have hd : d ≠ 0 := sub_ne_zero.mpr hτ
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  set C_num : ℝ := ‖P τ‖ * (‖d * τ₂ + τ₁ ^ 2‖ + ‖τ₁ * τ₂‖)
  refine IsBigO.of_bound (C_num / (‖d‖ ^ 3 / 2)) ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop
    (max 1 (2 * (‖τ₁‖ + ‖τ₂‖) / ‖d‖ + 1))] with ξ hξR
  have hξ1 : 1 ≤ ‖ξ‖ := (le_max_left _ _).trans hξR
  have hξ_pos : 0 < ‖ξ‖ := lt_of_lt_of_le zero_lt_one hξ1
  have hξ_ne : ξ ≠ 0 := norm_pos_iff.mp hξ_pos
  have hw_le : ‖τ₁ / ξ ^ 2 + τ₂ / ξ ^ 4‖ ≤ ‖d‖ / 2 := by
    have hξ2 : ‖ξ‖ ≤ ‖ξ‖ ^ 2 := by nlinarith
    have h1 : ‖τ₁ / ξ ^ 2‖ ≤ ‖τ₁‖ / ‖ξ‖ := by
      rw [norm_div, norm_pow]; exact div_le_div_of_nonneg_left (norm_nonneg _) hξ_pos hξ2
    have h2 : ‖τ₂ / ξ ^ 4‖ ≤ ‖τ₂‖ / ‖ξ‖ := by
      rw [norm_div, norm_pow]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hξ_pos (by nlinarith)
    refine ((norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (add_div _ _ _).symm)).trans ?_
    rw [div_le_div_iff₀ hξ_pos two_pos]
    have hle : 2 * (‖τ₁‖ + ‖τ₂‖) / ‖d‖ ≤ ‖ξ‖ := by
      linarith [(le_max_right 1 (2 * (‖τ₁‖ + ‖τ₂‖) / ‖d‖ + 1)).trans hξR]
    have hmul := (div_le_iff₀ hd_pos).mp hle
    linarith
  set D : ℂ := d - τ₁ / ξ ^ 2 - τ₂ / ξ ^ 4
  have hden_ge : ‖d‖ / 2 ≤ ‖D‖ := by
    have htri := norm_add_le D (τ₁ / ξ ^ 2 + τ₂ / ξ ^ 4)
    rw [show D + (τ₁ / ξ ^ 2 + τ₂ / ξ ^ 4) = d by dsimp only [D]; ring] at htri; linarith
  have hD_ne : D ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos hd_pos) hden_ge)
  have hid : P τ / D - (P τ / d + τ₁ * P τ / (ξ ^ 2 * d ^ 2)) =
      P τ * (d * τ₂ + τ₁ ^ 2 + τ₁ * τ₂ / ξ ^ 2) / (d ^ 2 * D) * (ξ ^ 4)⁻¹ := by
    have hclear : (P τ / D - (P τ / d + τ₁ * P τ / (ξ ^ 2 * d ^ 2))) * (d ^ 2 * D * ξ ^ 4) =
        P τ * (d * τ₂ + τ₁ ^ 2 + τ₁ * τ₂ / ξ ^ 2) := by
      have h1 : P τ / D * (d ^ 2 * D * ξ ^ 4) = P τ * d ^ 2 * ξ ^ 4 := by field_simp [hD_ne]
      have h2 : (P τ / d + τ₁ * P τ / (ξ ^ 2 * d ^ 2)) * (d ^ 2 * D * ξ ^ 4) =
          P τ * (d * ξ ^ 2 + τ₁) * (D * ξ ^ 4) / ξ ^ 2 := by field_simp [hd, hξ_ne]
      have hD_eq : D * ξ ^ 4 = d * ξ ^ 4 - τ₁ * ξ ^ 2 - τ₂ := by dsimp only [D]; field_simp [hξ_ne]
      rw [sub_mul, h1, h2, hD_eq]; field_simp [hξ_ne]; ring
    rw [show P τ * (d * τ₂ + τ₁ ^ 2 + τ₁ * τ₂ / ξ ^ 2) / (d ^ 2 * D) * (ξ ^ 4)⁻¹ =
        P τ * (d * τ₂ + τ₁ ^ 2 + τ₁ * τ₂ / ξ ^ 2) / (d ^ 2 * D * ξ ^ 4) by
          field_simp [hd, hD_ne, hξ_ne],
      eq_div_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hd) hD_ne) (pow_ne_zero 4 hξ_ne))]
    exact hclear
  have hnum_le : ‖P τ * (d * τ₂ + τ₁ ^ 2 + τ₁ * τ₂ / ξ ^ 2)‖ ≤ C_num := by
    rw [norm_mul]; refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add le_rfl ?_))
      (norm_nonneg _)
    rw [norm_div, norm_pow]; exact div_le_self (norm_nonneg _) (by nlinarith)
  have hd3_ge : ‖d‖ ^ 3 / 2 ≤ ‖d ^ 2 * D‖ := by
    rw [norm_mul, norm_pow]
    linarith [mul_le_mul_of_nonneg_left hden_ge (sq_nonneg ‖d‖),
      show ‖d‖ ^ 2 * (‖d‖ / 2) = ‖d‖ ^ 3 / 2 by ring]
  change ‖P τ / D - (P τ / d + τ₁ * P τ / (ξ ^ 2 * d ^ 2))‖ ≤ _
  rw [hid, norm_mul, norm_div, norm_inv, norm_pow,
    Real.norm_of_nonneg (zpow_nonneg (norm_nonneg _) _),
    show ‖ξ‖ ^ (-4 : ℤ) = (‖ξ‖ ^ 4)⁻¹ by rw [zpow_neg]; norm_cast]
  exact mul_le_mul_of_nonneg_right
    (div_le_div₀ (by positivity) hnum_le (by positivity) hd3_ge) (by positivity)

/-- Leading simple-pole form of `resumA0`: away from $1 + \tau = 0$,
$A_0(\tau) = \tau / (\tau - (-1))$. -/
theorem resumA0_eq_simplePoleAnsatz {τ : ℂ} (hτ : 1 + τ ≠ 0) :
    resumA0 τ = τ / (τ - (-1)) := by
  rw [resumA0_apply, div_eq_div_iff hτ (fun h0 ↦ hτ (by linear_combination h0))]; ring

/-- Uniqueness of leading simple-pole matching: if $P$ is continuous at $\tau_0$ with
$P(\tau_0) \neq 0$ and $P(\tau) / (\tau - \tau_0) = A_0(\tau)$ away from $-1$ and $\tau_0$,
then $\tau_0 = -1$ and $P(\tau) = \tau$ everywhere. -/
theorem eq_neg_one_and_eq_id_of_simplePoleAnsatz {P : ℂ → ℂ} {τ₀ : ℂ}
    (hP_cont : ContinuousAt P τ₀) (hP_ne : P τ₀ ≠ 0)
    (hmatch : ∀ τ : ℂ, 1 + τ ≠ 0 → τ ≠ τ₀ → P τ / (τ - τ₀) = resumA0 τ) :
    τ₀ = -1 ∧ ∀ τ : ℂ, P τ = τ := by
  have hτ₀ : τ₀ = -1 := by
    by_contra hne
    have h1τ₀ : 1 + τ₀ ≠ 0 := fun h0 ↦ hne (by linear_combination h0)
    let u : ℕ → ℂ := fun n ↦ τ₀ + (((n : ℝ) + 1)⁻¹ : ℂ)
    have hu_lim : Tendsto u atTop (𝓝 τ₀) := tendsto_add_inv_nat τ₀
    have h1u : ∀ᶠ n : ℕ in atTop, 1 + u n ≠ 0 :=
      ((tendsto_const_nhds (x := (1 : ℂ))).add hu_lim).eventually_ne h1τ₀
    have hu_ne : ∀ n : ℕ, u n ≠ τ₀ := fun n h0 ↦
      inv_nat_add_one_ne_zero n (by dsimp only [u] at h0; linear_combination h0)
    have hPu : (fun n : ℕ ↦ P (u n)) =ᶠ[atTop] fun n : ℕ ↦ (u n - τ₀) * u n / (1 + u n) := by
      filter_upwards [h1u] with n hn1
      have hm := hmatch (u n) hn1 (hu_ne n)
      rw [resumA0_apply, div_eq_div_iff (sub_ne_zero.mpr (hu_ne n)) hn1] at hm
      rw [eq_div_iff hn1]; linear_combination hm
    have hlim0 : Tendsto (fun n : ℕ ↦ (u n - τ₀) * u n / (1 + u n)) atTop (𝓝 0) := by
      have hnum : Tendsto (fun n : ℕ ↦ (u n - τ₀) * u n) atTop (𝓝 ((τ₀ - τ₀) * τ₀)) :=
        (hu_lim.sub tendsto_const_nhds).mul hu_lim
      have hdiv : Tendsto (fun n : ℕ ↦ (u n - τ₀) * u n / (1 + u n))
          atTop (𝓝 ((τ₀ - τ₀) * τ₀ / (1 + τ₀))) :=
        hnum.div ((tendsto_const_nhds (x := (1 : ℂ))).add hu_lim) h1τ₀
      simpa only [sub_self, zero_mul, zero_div] using hdiv
    exact hP_ne (tendsto_nhds_unique ((hP_cont.tendsto.comp hu_lim).congr fun _ ↦ rfl)
      (hlim0.congr' hPu.symm))
  refine ⟨hτ₀, fun τ ↦ ?_⟩
  subst hτ₀
  by_cases h1 : 1 + τ = 0
  · have hτ_eq : τ = -1 := by linear_combination h1
    subst hτ_eq
    let u : ℕ → ℂ := fun n ↦ -1 + (((n : ℝ) + 1)⁻¹ : ℂ)
    have hu_lim : Tendsto u atTop (𝓝 (-1)) := tendsto_add_inv_nat (-1)
    have hPu : ∀ n : ℕ, P (u n) = u n := fun n ↦ by
      have hn_ne : u n - (-1) ≠ 0 := fun h0 ↦
        inv_nat_add_one_ne_zero n (by dsimp only [u] at h0; linear_combination h0)
      have hm := hmatch (u n) (fun h0 ↦ hn_ne (by linear_combination h0))
        (fun h0 ↦ hn_ne (sub_eq_zero.mpr h0))
      rw [resumA0_apply, show 1 + u n = u n - (-1) by ring] at hm
      exact (div_left_inj₀ hn_ne).mp hm
    exact tendsto_nhds_unique ((hP_cont.tendsto.comp hu_lim).congr fun _ ↦ rfl)
      (hu_lim.congr fun n ↦ (hPu n).symm)
  · have hm := hmatch τ h1 (fun h0 ↦ h1 (by linear_combination h0))
    rw [resumA0_apply, show τ - (-1) = 1 + τ by ring] at hm
    exact (div_left_inj₀ h1).mp hm

private lemma exists_tendsto_nhdsWithin_add_div_iff {Q : ℂ → ℂ} {c : ℂ}
    (hQ : ContinuousAt Q (-1)) :
    (∃ L : ℂ, Tendsto (fun τ : ℂ ↦ Q τ + c / (1 + τ)) (𝓝[≠] (-1)) (𝓝 L)) ↔ c = 0 := by
  constructor
  · rintro ⟨L, hL⟩
    let u : ℕ → ℂ := fun n ↦ -1 + (((n : ℝ) + 1)⁻¹ : ℂ)
    have hu_lim : Tendsto u atTop (𝓝 (-1)) := tendsto_add_inv_nat (-1)
    have hu_nhds : Tendsto u atTop (𝓝[≠] (-1)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hu_lim, Eventually.of_forall fun n ↦ by
        rw [mem_compl_singleton_iff]; intro h0
        exact inv_nat_add_one_ne_zero n (by dsimp only [u] at h0; linear_combination h0)⟩
    have h1u : Tendsto (fun n : ℕ ↦ 1 + u n) atTop (𝓝 0) := by
      simpa only [add_neg_cancel] using (tendsto_const_nhds (x := (1 : ℂ))).add hu_lim
    have hprod1 : Tendsto (fun n : ℕ ↦ (Q (u n) + c / (1 + u n)) * (1 + u n)) atTop (𝓝 0) := by
      have hm := (hL.comp hu_nhds).mul h1u
      simpa only [Function.comp_def, mul_zero] using hm
    have hprod2 : Tendsto (fun n : ℕ ↦ Q (u n) * (1 + u n) + c) atTop (𝓝 c) := by
      have hm := ((hQ.tendsto.comp hu_lim).mul h1u).add (tendsto_const_nhds (x := c))
      simpa only [Function.comp_def, mul_zero, zero_add] using hm
    refine tendsto_nhds_unique (hprod2.congr fun n ↦ ?_) hprod1
    have hn_ne : 1 + u n ≠ 0 := fun h0 ↦
      inv_nat_add_one_ne_zero n (by dsimp only [u] at h0; linear_combination h0)
    field_simp [hn_ne]
  · rintro rfl
    exact ⟨Q (-1), by simpa only [zero_div, add_zero] using hQ.tendsto.mono_left nhdsWithin_le_nhds⟩

/-- Algebraic residue-matching condition at $\tau_0 = -1$, $P(\tau_0) = -1$: for $\mu \neq 0$,
matching the simple-pole ansatz and `transasymptoticApprox2` gives
$\tau_1 = \mathrm{poleTau1}(\mu)$. -/
theorem neg_one_mul_eq_resumA1Num_iff_eq_poleTau1 {μ : ℂ} (hμ : μ ≠ 0) (τ₁ : ℂ) :
    (-1 : ℂ) * τ₁ =
        ((-1 : ℂ) * (1 - 4 * μ * Complex.I) * (1 + 4 * μ * Complex.I * (-1 : ℂ)) / (8 * μ) -
          Complex.I / 2) ↔
      τ₁ = poleTau1 μ := by
  have hrhs : (-1 : ℂ) * (1 - 4 * μ * Complex.I) * (1 + 4 * μ * Complex.I * (-1 : ℂ)) / (8 * μ) -
      Complex.I / 2 = (-1 : ℂ) * poleTau1 μ := by
    rw [poleTau1_apply]; field_simp [hμ]; ring_nf; simp only [Complex.I_sq]; ring
  rw [hrhs, mul_right_inj' (by norm_num : (-1 : ℂ) ≠ 0)]

/-- Exact cleared-denominator Laurent decomposition of $A_1(\tau)(1 + \tau) - A_0(\tau)\tau_1$
near $\tau = -1$. -/
theorem resumA1_mul_one_add_sub_resumA0_mul {μ τ : ℂ} (hμ : μ ≠ 0) (hτ : 1 + τ ≠ 0) (τ₁ : ℂ) :
    resumA1 μ τ * (1 + τ) - resumA0 τ * τ₁ =
      ((2 * μ + Complex.I / 2) * τ - Complex.I / 2 + poleTau1 μ - τ₁) +
        (τ₁ - poleTau1 μ) / (1 + τ) := by
  rw [resumA1_apply, resumA0_apply, poleTau1_apply]
  field_simp [hμ, hτ]; ring_nf; simp only [Complex.I_sq]; ring

/-- Removable-singularity characterization of `poleTau1`: for $\mu \neq 0$,
$A_1(\tau)(1 + \tau) - A_0(\tau)\tau_1$ has a finite limit as $\tau \to -1$ ($\tau \neq -1$) if
and only if $\tau_1 = \mathrm{poleTau1}(\mu)$. -/
theorem tendsto_resumA1_pole_cancel_iff {μ : ℂ} (hμ : μ ≠ 0) (τ₁ : ℂ) :
    (∃ L : ℂ, Tendsto (fun τ : ℂ ↦ resumA1 μ τ * (1 + τ) - resumA0 τ * τ₁) (𝓝[≠] (-1)) (𝓝 L)) ↔
      τ₁ = poleTau1 μ := by
  have hcongr : (fun τ : ℂ ↦ resumA1 μ τ * (1 + τ) - resumA0 τ * τ₁) =ᶠ[𝓝[≠] (-1)]
      fun τ : ℂ ↦ ((2 * μ + Complex.I / 2) * τ - Complex.I / 2 + poleTau1 μ - τ₁) +
        (τ₁ - poleTau1 μ) / (1 + τ) := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    rw [mem_compl_singleton_iff] at hτ
    exact resumA1_mul_one_add_sub_resumA0_mul hμ
      (fun h0 ↦ hτ (by linear_combination h0)) τ₁
  simp_rw [tendsto_congr' hcongr]
  rw [exists_tendsto_nhdsWithin_add_div_iff (by fun_prop), sub_eq_zero]

/-- Exact cleared-denominator Laurent decomposition for the second pole correction: the
$(1 + \tau)^{-2}$ pole cancels identically and the $(1 + \tau)^{-1}$ residue equals
$\tau_2 - \mathrm{poleTau2}(\mu)$. -/
theorem resumA2_mul_one_add_sub_pole_eq {μ τ : ℂ} (hμ : μ ≠ 0) (hτ : 1 + τ ≠ 0) (τ₂ : ℂ) :
    resumA2 μ τ * (1 + τ) - resumA1 μ τ * poleTau1 μ - resumA0 τ * τ₂ =
      (-(8 * μ ^ 2 + 3 * Complex.I * μ - 1 / 4) * τ +
          (8 * μ ^ 2 + 5 * Complex.I * μ / 2 + Complex.I / (16 * μ) - 1 / (128 * μ ^ 2) - τ₂)) +
        (τ₂ - poleTau2 μ) / (1 + τ) := by
  rw [resumA2_apply, resumA1_apply, resumA0_apply, poleTau1_apply, poleTau2_apply]
  field_simp [hμ, hτ]; ring_nf; simp only [Complex.I_sq, I_pow_three]; ring

/-- Removable-singularity characterization of `poleTau2`: for $\mu \neq 0$,
$A_2(\tau)(1 + \tau) - A_1(\tau)\mathrm{poleTau1}(\mu) - A_0(\tau)\tau_2$ has a finite limit as
$\tau \to -1$ ($\tau \neq -1$) if and only if $\tau_2 = \mathrm{poleTau2}(\mu)$. -/
theorem tendsto_resumA2_pole_cancel_iff {μ : ℂ} (hμ : μ ≠ 0) (τ₂ : ℂ) :
    (∃ L : ℂ, Tendsto (fun τ : ℂ ↦ resumA2 μ τ * (1 + τ) - resumA1 μ τ * poleTau1 μ -
        resumA0 τ * τ₂) (𝓝[≠] (-1)) (𝓝 L)) ↔
      τ₂ = poleTau2 μ := by
  have hcongr : (fun τ : ℂ ↦ resumA2 μ τ * (1 + τ) - resumA1 μ τ * poleTau1 μ - resumA0 τ * τ₂)
      =ᶠ[𝓝[≠] (-1)]
      fun τ : ℂ ↦ (-(8 * μ ^ 2 + 3 * Complex.I * μ - 1 / 4) * τ +
        (8 * μ ^ 2 + 5 * Complex.I * μ / 2 + Complex.I / (16 * μ) - 1 / (128 * μ ^ 2) - τ₂)) +
        (τ₂ - poleTau2 μ) / (1 + τ) := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    rw [mem_compl_singleton_iff] at hτ
    exact resumA2_mul_one_add_sub_pole_eq hμ (fun h0 ↦ hτ (by linear_combination h0)) τ₂
  simp_rw [tendsto_congr' hcongr]
  rw [exists_tendsto_nhdsWithin_add_div_iff (by fun_prop), sub_eq_zero]

private lemma tendsto_inv_cobounded :
    Tendsto (fun ξ : ℂ ↦ ξ⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <| by
    simp only [norm_inv]; exact tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop

/-- Leading $\mathcal{O}(\xi^{-2})$ zero-location matching: substituting $\tau = z_1 / \xi^2$
and rescaling by $\xi^2$ converges to $z_1 - \mathrm{zeroTau1}$ as $\|\xi\| \to \infty$. -/
theorem tendsto_zeroSeries_order_two {μ : ℂ} (hμ : μ ≠ 0) (z₁ : ℂ) :
    Tendsto (fun ξ : ℂ ↦ ξ ^ 2 * (resumA0 (z₁ / ξ ^ 2) + resumA1 μ (z₁ / ξ ^ 2) / ξ ^ 2))
      (Bornology.cobounded ℂ) (𝓝 (z₁ - zeroTau1)) := by
  have hτ0 : Tendsto (fun ξ : ℂ ↦ z₁ / ξ ^ 2) (Bornology.cobounded ℂ) (𝓝 0) := by
    have hm := (tendsto_const_nhds (x := z₁)).mul (tendsto_inv_cobounded.pow 2)
    exact (by simpa only [zero_pow (by norm_num : 2 ≠ 0), mul_zero] using hm :
      Tendsto _ _ (𝓝 (0 : ℂ))).congr fun ξ ↦ by rw [div_eq_mul_inv, inv_pow]
  have h1 : Tendsto (fun ξ : ℂ ↦ z₁ / (1 + z₁ / ξ ^ 2)) (Bornology.cobounded ℂ) (𝓝 z₁) := by
    have hd : Tendsto (fun ξ : ℂ ↦ z₁ / (1 + z₁ / ξ ^ 2))
        (Bornology.cobounded ℂ) (𝓝 (z₁ / (1 + 0))) :=
      (tendsto_const_nhds (x := z₁)).div ((tendsto_const_nhds (x := (1 : ℂ))).add hτ0) (by norm_num)
    simpa only [add_zero, div_one] using hd
  have h2 : Tendsto (fun ξ : ℂ ↦ resumA1 μ (z₁ / ξ ^ 2))
      (Bornology.cobounded ℂ) (𝓝 (-zeroTau1)) := by
    rw [zeroTau1_def, show -(Complex.I / 2) = resumA1 μ 0 by rw [resumA1_zero]; ring]
    exact (((hasDerivAt_resumA1 hμ (by norm_num)).continuousAt.tendsto).comp hτ0).congr fun _ ↦ rfl
  rw [sub_eq_add_neg]; refine (h1.add h2).congr' ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (1 : ℝ),
    ((tendsto_const_nhds (x := (1 : ℂ))).add hτ0).eventually_ne
      (by norm_num : (1 : ℂ) + 0 ≠ 0)] with ξ hξ1 hden
  have hξ_ne : ξ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hξ1)
  change z₁ / (1 + z₁ / ξ ^ 2) + resumA1 μ (z₁ / ξ ^ 2) =
    ξ ^ 2 * (resumA0 (z₁ / ξ ^ 2) + resumA1 μ (z₁ / ξ ^ 2) / ξ ^ 2)
  rw [resumA0_apply]; field_simp [hξ_ne, hden]

/-- Characterization of `zeroTau1` as the unique root of the $\mathcal{O}(\xi^{-2})$ zero-series
matching condition. -/
theorem tendsto_zeroSeries_order_two_zero_iff {μ : ℂ} (hμ : μ ≠ 0) (z₁ : ℂ) :
    Tendsto (fun ξ : ℂ ↦ ξ ^ 2 * (resumA0 (z₁ / ξ ^ 2) + resumA1 μ (z₁ / ξ ^ 2) / ξ ^ 2))
      (Bornology.cobounded ℂ) (𝓝 0) ↔ z₁ = zeroTau1 := by
  refine ⟨fun h0 ↦ sub_eq_zero.mp (tendsto_nhds_unique (tendsto_zeroSeries_order_two hμ z₁) h0), ?_⟩
  rintro rfl; simpa only [sub_self] using tendsto_zeroSeries_order_two hμ zeroTau1

/-- Second-order $\mathcal{O}(\xi^{-4})$ zero-location matching: substituting
$\tau = \mathrm{zeroTau1} / \xi^2 + z_2 / \xi^4$ into $A_0(\tau) + A_1(\tau)/\xi^2 +
A_2(\tau)/\xi^4$ and rescaling by $\xi^4$ converges to $z_2 - \mathrm{zeroTau2}(\mu)$. -/
theorem tendsto_zeroSeries_order_four {μ : ℂ} (hμ : μ ≠ 0) (z₂ : ℂ) :
    Tendsto (fun ξ : ℂ ↦ ξ ^ 4 * (resumA0 (zeroTau1 / ξ ^ 2 + z₂ / ξ ^ 4) +
        resumA1 μ (zeroTau1 / ξ ^ 2 + z₂ / ξ ^ 4) / ξ ^ 2 +
        resumA2 μ (zeroTau1 / ξ ^ 2 + z₂ / ξ ^ 4) / ξ ^ 4))
      (Bornology.cobounded ℂ) (𝓝 (z₂ - zeroTau2 μ)) := by
  let w : ℂ → ℂ := fun ξ ↦ Complex.I / 2 + z₂ * (ξ⁻¹) ^ 2
  let τ : ℂ → ℂ := fun ξ ↦ w ξ * (ξ⁻¹) ^ 2
  have hs2 : Tendsto (fun ξ : ℂ ↦ (ξ⁻¹) ^ 2) (Bornology.cobounded ℂ) (𝓝 0) := by
    simpa only [zero_pow (by norm_num : 2 ≠ 0)] using tendsto_inv_cobounded.pow 2
  have hw_lim : Tendsto w (Bornology.cobounded ℂ) (𝓝 (Complex.I / 2)) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := Complex.I / 2)).add ((tendsto_const_nhds (x := z₂)).mul hs2)
  have hτ_lim : Tendsto τ (Bornology.cobounded ℂ) (𝓝 0) := by
    simpa only [mul_zero] using hw_lim.mul hs2
  let Q : ℂ → ℂ := fun ξ ↦
    ((Complex.I / 2) * w ξ + z₂ * (1 + τ ξ) +
        w ξ * (1 - 4 * μ * Complex.I) * (1 + 4 * μ * Complex.I * τ ξ) / (8 * μ)) /
      (1 + τ ξ) ^ 2
  have hA2_cont : ContinuousAt (resumA2 μ) 0 := (hasDerivAt_resumA2 hμ (by norm_num)).continuousAt
  have hR_lim : Tendsto (fun ξ : ℂ ↦ Q ξ + resumA2 μ (τ ξ))
      (Bornology.cobounded ℂ) (𝓝 (z₂ - zeroTau2 μ)) := by
    have hnum := (((tendsto_const_nhds (x := Complex.I / 2)).mul hw_lim).add
      ((tendsto_const_nhds (x := z₂)).mul ((tendsto_const_nhds (x := (1 : ℂ))).add hτ_lim))).add
      (((hw_lim.mul (tendsto_const_nhds (x := 1 - 4 * μ * Complex.I))).mul
        ((tendsto_const_nhds (x := (1 : ℂ))).add
          ((tendsto_const_nhds (x := 4 * μ * Complex.I)).mul hτ_lim))).div_const (8 * μ))
    have hden := ((tendsto_const_nhds (x := (1 : ℂ))).add hτ_lim).pow 2
    have hsum : Tendsto (fun ξ : ℂ ↦ Q ξ + resumA2 μ (τ ξ)) (Bornology.cobounded ℂ) _ :=
      (hnum.div hden (by norm_num)).add ((hA2_cont.tendsto.comp hτ_lim).congr fun _ ↦ rfl)
    refine hsum.trans_eq ?_
    rw [resumA2_zero hμ, zeroTau2_apply]; field_simp [hμ]; ring_nf
  refine hR_lim.congr' ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (1 : ℝ),
    ((tendsto_const_nhds (x := (1 : ℂ))).add hτ_lim).eventually_ne
      (by norm_num : (1 : ℂ) + 0 ≠ 0)] with ξ hξ1 h1τ
  have hξ_ne : ξ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hξ1)
  have hτ_eq : zeroTau1 / ξ ^ 2 + z₂ / ξ ^ 4 = τ ξ := by
    dsimp only [τ, w]; rw [zeroTau1_def]; field_simp [hξ_ne]
  have hcomb : Q ξ * (ξ⁻¹) ^ 4 = resumA0 (τ ξ) + resumA1 μ (τ ξ) * (ξ⁻¹) ^ 2 := by
    dsimp only [Q, τ, w]; rw [resumA0_apply, resumA1_apply]; field_simp [hμ, h1τ]; ring
  have hQ_eq : Q ξ = (resumA0 (τ ξ) + resumA1 μ (τ ξ) * (ξ⁻¹) ^ 2) * ξ ^ 4 := by
    rw [← hcomb]; field_simp [hξ_ne]
  change Q ξ + resumA2 μ (τ ξ) = _
  rw [hτ_eq, hQ_eq]; field_simp [hξ_ne]

/-- Characterization of `zeroTau2` as the unique root of the $\mathcal{O}(\xi^{-4})$ zero-series
matching condition. -/
theorem tendsto_zeroSeries_order_four_zero_iff {μ : ℂ} (hμ : μ ≠ 0) (z₂ : ℂ) :
    Tendsto (fun ξ : ℂ ↦ ξ ^ 4 * (resumA0 (zeroTau1 / ξ ^ 2 + z₂ / ξ ^ 4) +
        resumA1 μ (zeroTau1 / ξ ^ 2 + z₂ / ξ ^ 4) / ξ ^ 2 +
        resumA2 μ (zeroTau1 / ξ ^ 2 + z₂ / ξ ^ 4) / ξ ^ 4))
      (Bornology.cobounded ℂ) (𝓝 0) ↔ z₂ = zeroTau2 μ := by
  refine ⟨fun h0 ↦ sub_eq_zero.mp (tendsto_nhds_unique (tendsto_zeroSeries_order_four hμ z₂) h0),
    ?_⟩
  rintro rfl; simpa only [sub_self] using tendsto_zeroSeries_order_four hμ (zeroTau2 μ)

end TransasymptoticTauSeries

end Papers.arxiv_2307_10508

end
