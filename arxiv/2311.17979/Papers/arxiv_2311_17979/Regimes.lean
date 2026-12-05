module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Gallinger, Lea Popovic, "Asymmetric
   autocatalytic reactions and their stationary distribution", arXiv:2311.17979,
   https://arxiv.org/abs/2311.17979. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17979.DeterministicODE
public import Papers.arxiv_2311_17979.Hypergeometric
public import TauCeti.Probability.Distributions.BetaBinomial.Basic

/-!
# Volume Scaling, Beta-Binomial Representation, and Parameter Regimes

This module formalizes under standard Lean axioms the mass-action volume scaling, the
two-species Beta-binomial and Beta-function formulas, boundary skewness, the three shape
regimes (bimodal/U-shaped, intermediate, and unimodal), discrete-vs-ODE drift alignment,
the Poisson total-mass mode, and threshold-notation counterexamples from Section 3.2 of Cameron
Gallinger and Lea Popovic, *Asymmetric autocatalytic reactions and their stationary
distribution* (`arXiv:2311.17979`).

## Main declarations

* `Papers.arxiv_2311_17979.scaledKappa`, `Papers.arxiv_2311_17979.scaledLam`,
  `Papers.arxiv_2311_17979.scaledAlpha`, `Papers.arxiv_2311_17979.scaledAlphaPrime`,
  `Papers.arxiv_2311_17979.scaledPartition`, `Papers.arxiv_2311_17979.scaledLevelPMF`,
  `Papers.arxiv_2311_17979.scaledApproxPi`: mass-action volume-scaled parameters, partition
  function $u_V$, conditional PMF $\tilde{\pi}_{n,V}$, and approximate stationary distribution
  $\tilde{\Pi}_V$, together with `tkAlpha_scaled`, `partitionMoran_scaledKappa`, and
  `scaledLevelPMF_eq_unscaled_kappaPrime`.
* `Papers.arxiv_2311_17979.scaledLevelPMF_two_eq_betaBinomial`,
  `Papers.arxiv_2311_17979.scaledLevelPMF_two_eq_beta`,
  `Papers.arxiv_2311_17979.scaledLevelPMF_two_eq_hypergeoF`,
  `Papers.arxiv_2311_17979.scaledLevelPMF_two_ratio`: $d = 2$ Beta-binomial, Beta-function,
  and hypergeometric evaluations and exact adjacent-ratio formula.
* `Papers.arxiv_2311_17979.scaledLevelPMF_two_boundary_one`,
  `Papers.arxiv_2311_17979.scaledLevelPMF_two_boundary_lt`: boundary equality at $n = 1$ and
  strict boundary skew $\tilde{\pi}_{n,V}(n, 0) < \tilde{\pi}_{n,V}(0, n)$ for $n \ge 2$ and
  $\kappa'_0 < \kappa'_1$.
* `Papers.arxiv_2311_17979.scaledLevelPMF_two_strictLogConvex`,
  `Papers.arxiv_2311_17979.scaledLevelPMF_two_uShape`,
  `Papers.arxiv_2311_17979.scaledLevelPMF_two_bimodal_max_zero`,
  `Papers.arxiv_2311_17979.scaledAlpha_lt_one_of_scaled`: bimodal/U-shaped regime
  ($\alpha_0 < 1 \land \alpha_1 < 1$).
* `Papers.arxiv_2311_17979.scaledLevelPMF_two_uniform`,
  `Papers.arxiv_2311_17979.scaledLevelPMF_two_intermediate_skew`: intermediate regime
  ($D V = 2$, $\kappa'_0 = 1$).
* `Papers.arxiv_2311_17979.scaledLevelPMF_two_strictLogConcave`,
  `Papers.arxiv_2311_17979.scaledLevelPMF_two_unimodal`,
  `Papers.arxiv_2311_17979.scaledLevelPMF_two_mode_le_half`,
  `Papers.arxiv_2311_17979.scaledLevelPMF_two_ratio_sub_one_eq_odeRHS`: unimodal regime
  ($1 < \alpha_0 \land 1 < \alpha_1$), sub-half mode location, and exact comparison with the
  deterministic ODE vector field `odeRHS`.
* `Papers.arxiv_2311_17979.tkPoissonLevel_scaled_mode`: unimodal/bimodal mode of the
  Poisson total-mass distribution at $\lfloor 2 V \rfloor_+$.
* `Papers.arxiv_2311_17979.scaledAlpha_threshold_counterexamples`: counterexamples showing
  that the shape transition depends on $\alpha_i = D V / (2 \kappa'_i) \gtrless 1$ rather than
  $D V \gtrless 2$ when $\kappa'_i \neq 1$.

## Source correspondence

All references correspond to `CG_paper.tex` (Section 3.2):

* Mass-action volume scaling (`\eqref{scalingKBW}`, lines 306–317, 395–399):
  `scaledKappa`, `scaledLam`, `scaledAlpha`, `scaledAlphaPrime`, `scaledPartition`,
  `scaledLevelPMF`, `scaledApproxPi`, `tkAlpha_scaled`,
  `scaledAlpha_eq_mul_scaledAlphaPrime`, `partitionMoran_scaledKappa`,
  `scaledLevelPMF_eq_unscaled_kappaPrime`.
* Weighted Beta-binomial and hypergeometric formulas (lines 400–404):
  `scaledLevelPMF_two_eq_betaBinomial`, `scaledLevelPMF_two_eq_beta`,
  `scaledLevelPMF_two_eq_hypergeoF`, `scaledLevelPMF_two_ratio`.
* Boundary skew, three regimes, ODE alignment, and Poisson mode (lines 405–485):
  `scaledLevelPMF_two_boundary_one`, `scaledLevelPMF_two_boundary_lt`,
  `scaledLevelPMF_two_strictLogConvex`, `scaledLevelPMF_two_uShape`,
  `scaledLevelPMF_two_bimodal_max_zero`, `scaledAlpha_lt_one_of_scaled`,
  `scaledLevelPMF_two_uniform`, `scaledLevelPMF_two_intermediate_skew`,
  `scaledLevelPMF_two_strictLogConcave`, `scaledLevelPMF_two_unimodal`,
  `scaledLevelPMF_two_mode_le_half`, `scaledLevelPMF_two_ratio_sub_one_eq_odeRHS`,
  `tkPoissonLevel_scaled_mode`.

## Formalization Notes

* `CG_paper.tex`, Section 3.2 (lines 405–408, 471–473): the prose states that $\tilde{\Pi}_V$
  is bimodal for $D V < d$ and unimodal for $D V > 2$, writing
  $\alpha'_1 = D V / (d \kappa'_1)$ and $\alpha'_2 = D V / (d \kappa'_2)$. In fact, the
  $\mathrm{Beta}(\alpha_1, \alpha_2)$ shape threshold is $\alpha_i = D V / (d \kappa'_i) \lessgtr 1$
  rather than $D V \lessgtr d$ when $\kappa'_i \neq 1$; see
  `scaledAlpha_threshold_counterexamples` for witnesses with $(D V = 3 > 2, \alpha_i < 1)$
  and $(D V = 1 < 2, \alpha_i > 1)$.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real
open scoped Nat

namespace Papers.arxiv_2311_17979

/-! ### 1. Mass-Action Volume Scaling -/

section VolumeScaling

/-- Volume-scaled bimolecular autocatalytic rate $\kappa_i = \kappa'_i / V$. -/
noncomputable def scaledKappa {d : ℕ} (κ' : Fin d → ℝ) (V : ℝ) (i : Fin d) : ℝ :=
  κ' i / V

/-- Definitional expansion of `scaledKappa`. -/
lemma scaledKappa_def {d : ℕ} (κ' : Fin d → ℝ) (V : ℝ) :
    scaledKappa κ' V = fun i ↦ κ' i / V := rfl

/-- Pointwise evaluation of `scaledKappa`. -/
@[simp, grind =]
lemma scaledKappa_apply {d : ℕ} (κ' : Fin d → ℝ) (V : ℝ) (i : Fin d) :
    scaledKappa κ' V i = κ' i / V := rfl

/-- Volume-scaled species inflow rate $\lambda_i = D V$. -/
noncomputable def scaledLam {d : ℕ} (D V : ℝ) (_ : Fin d) : ℝ := D * V

/-- Definitional expansion of `scaledLam`. -/
lemma scaledLam_def {d : ℕ} (D V : ℝ) :
    scaledLam (d := d) D V = fun _ ↦ D * V := rfl

/-- Pointwise evaluation of `scaledLam`. -/
@[simp, grind =]
lemma scaledLam_apply {d : ℕ} (D V : ℝ) (i : Fin d) :
    scaledLam D V i = D * V := rfl

/-- Volume-scaled effective Moran concentration $\alpha_i = D V / (d \kappa'_i)$. -/
noncomputable def scaledAlpha {d : ℕ} (κ' : Fin d → ℝ) (D V : ℝ) (i : Fin d) : ℝ :=
  D * V / ((d : ℝ) * κ' i)

/-- Definitional expansion of `scaledAlpha`. -/
lemma scaledAlpha_def {d : ℕ} (κ' : Fin d → ℝ) (D V : ℝ) :
    scaledAlpha κ' D V = fun i ↦ D * V / ((d : ℝ) * κ' i) := rfl

/-- Pointwise evaluation of `scaledAlpha`. -/
@[simp, grind =]
lemma scaledAlpha_apply {d : ℕ} (κ' : Fin d → ℝ) (D V : ℝ) (i : Fin d) :
    scaledAlpha κ' D V i = D * V / ((d : ℝ) * κ' i) := rfl

/-- Unscaled concentration coefficient $\alpha'_i = D / (d \kappa'_i)$. -/
noncomputable def scaledAlphaPrime {d : ℕ} (κ' : Fin d → ℝ) (D : ℝ) (i : Fin d) : ℝ :=
  D / ((d : ℝ) * κ' i)

/-- Definitional expansion of `scaledAlphaPrime`. -/
lemma scaledAlphaPrime_def {d : ℕ} (κ' : Fin d → ℝ) (D : ℝ) :
    scaledAlphaPrime κ' D = fun i ↦ D / ((d : ℝ) * κ' i) := rfl

/-- Pointwise evaluation of `scaledAlphaPrime`. -/
@[simp, grind =]
lemma scaledAlphaPrime_apply {d : ℕ} (κ' : Fin d → ℝ) (D : ℝ) (i : Fin d) :
    scaledAlphaPrime κ' D i = D / ((d : ℝ) * κ' i) := rfl

/-- Volume-scaled Moran partition function $u_V(\alpha, \kappa', n) =
u(\alpha, \kappa', n)$. -/
noncomputable def scaledPartition {d : ℕ} (κ' : Fin d → ℝ) (D V : ℝ) (n : ℕ) : ℝ :=
  partitionMoran (scaledAlpha κ' D V) κ' n

/-- Definitional expansion of `scaledPartition`. -/
lemma scaledPartition_def {d : ℕ} (κ' : Fin d → ℝ) (D V : ℝ) (n : ℕ) :
    scaledPartition κ' D V n = partitionMoran (scaledAlpha κ' D V) κ' n := rfl

/-- Volume-scaled conditional stationary PMF $\tilde{\pi}_{n,V}(a)$. -/
noncomputable def scaledLevelPMF {d : ℕ} (κ' : Fin d → ℝ) (D V : ℝ) (n : ℕ)
    (a : Fin d → ℕ) : ℝ :=
  tkLevelPMF (scaledKappa κ' V) (scaledLam D V) D n a

/-- Definitional expansion of `scaledLevelPMF`. -/
lemma scaledLevelPMF_def {d : ℕ} (κ' : Fin d → ℝ) (D V : ℝ) (n : ℕ) (a : Fin d → ℕ) :
    scaledLevelPMF κ' D V n a = tkLevelPMF (scaledKappa κ' V) (scaledLam D V) D n a := rfl

/-- Volume-scaled approximate stationary distribution $\tilde{\Pi}_V(a)$. -/
noncomputable def scaledApproxPi {d : ℕ} (κ' : Fin d → ℝ) (D V : ℝ) (a : Fin d → ℕ) : ℝ :=
  tkApproxPi (scaledKappa κ' V) (scaledLam D V) D a

/-- Definitional expansion of `scaledApproxPi`. -/
lemma scaledApproxPi_def {d : ℕ} (κ' : Fin d → ℝ) (D V : ℝ) (a : Fin d → ℕ) :
    scaledApproxPi κ' D V a = tkApproxPi (scaledKappa κ' V) (scaledLam D V) D a := rfl

/-- Strict positivity of `scaledAlpha` for positive `D`, `V`, `κ'`, and `d > 0`. -/
lemma scaledAlpha_pos {d : ℕ} (hd : 0 < d) {κ' : Fin d → ℝ} {D V : ℝ}
    (hD : 0 < D) (hV : 0 < V) (hκ' : ∀ i, 0 < κ' i) (i : Fin d) :
    0 < scaledAlpha κ' D V i := by
  rw [scaledAlpha_apply]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  exact div_pos (mul_pos hD hV) (mul_pos hd_pos (hκ' i))

/-- Under volume scaling, `tkAlpha` evaluates to `scaledAlpha`. -/
theorem tkAlpha_scaled {d : ℕ} (κ' : Fin d → ℝ) (D V : ℝ) (i : Fin d) :
    tkAlpha (scaledKappa κ' V) (scaledLam D V) D i = scaledAlpha κ' D V i := by
  rw [tkAlpha_apply, scaledAlpha_apply]
  simp only [scaledLam_apply, scaledKappa_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  by_cases hV : V = 0
  · subst hV
    simp
  · by_cases hD : D = 0
    · subst hD
      simp
    · by_cases hd : (d : ℝ) = 0
      · simp [hd]
      · by_cases hκi : κ' i = 0
        · simp [hκi]
        · field_simp [hV, hD, hd, hκi]

/-- Linear volume dependence $\alpha_i = V \alpha'_i$. -/
theorem scaledAlpha_eq_mul_scaledAlphaPrime {d : ℕ} (κ' : Fin d → ℝ) (D V : ℝ) (i : Fin d) :
    scaledAlpha κ' D V i = V * scaledAlphaPrime κ' D i := by
  rw [scaledAlpha_apply, scaledAlphaPrime_apply]
  ring

/-- Homogeneity of `partitionMoran` under `κ' ↦ κ' / V`. -/
theorem partitionMoran_scaledKappa {d : ℕ} (κ' : Fin d → ℝ) (D V : ℝ) (n : ℕ) :
    partitionMoran (scaledAlpha κ' D V) (scaledKappa κ' V) n =
      V⁻¹ ^ n * scaledPartition κ' D V n := by
  rw [scaledPartition_def, partitionMoran_def, partitionMoran_def]
  have hfun :
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (∑ i, scaledKappa κ' V i * x i) ^ n) =
        fun x : EuclideanSpace ℝ (Fin d) ↦ V⁻¹ ^ n * (∑ i, κ' i * x i) ^ n := by
    ext x
    have hsum : ∑ i : Fin d, scaledKappa κ' V i * x i = V⁻¹ * ∑ i : Fin d, κ' i * x i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [scaledKappa_apply, div_eq_mul_inv]
      ring
    rw [hsum, mul_pow]
  rw [hfun, integral_const_mul]

/-- Cancellation of the $V$-scaling of $\kappa'$ between numerator and partition function
$u_V$ in $\tilde{\pi}_{n,V}$. -/
theorem scaledLevelPMF_eq_unscaled_kappaPrime {d : ℕ} (κ' : Fin d → ℝ) {D V : ℝ}
    (hV : 0 < V) (n : ℕ) (a : Fin d → ℕ) :
    scaledLevelPMF κ' D V n a =
      moranStationaryPMF (scaledAlpha κ' D V) κ' n a := by
  by_cases ha : ∑ i, a i = n
  · have hα_eq : tkAlpha (scaledKappa κ' V) (scaledLam D V) D = scaledAlpha κ' D V :=
      funext (tkAlpha_scaled κ' D V)
    rw [scaledLevelPMF_def, tkLevelPMF_of_sum_eq _ _ _ ha,
      moranStationaryPMF_of_sum_eq _ _ ha, hα_eq, partitionMoran_scaledKappa, moranWeight_def,
      moranWeight_def]
    have hprod :
        ∏ i : Fin d, scaledKappa κ' V i ^ a i = V⁻¹ ^ n * ∏ i : Fin d, κ' i ^ a i := by
      have hterm : ∀ i : Fin d, scaledKappa κ' V i ^ a i = V⁻¹ ^ a i * κ' i ^ a i := fun i ↦ by
        rw [scaledKappa_apply, div_eq_mul_inv, mul_pow, mul_comm]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ha]
    have hVn : V⁻¹ ^ n ≠ 0 := pow_ne_zero n (inv_ne_zero hV.ne')
    rw [hprod, scaledPartition_def]
    field_simp [hVn]
  · rw [scaledLevelPMF_def, tkLevelPMF_of_sum_ne _ _ _ ha,
      moranStationaryPMF_of_sum_ne _ _ ha]

/-- Explicit $u_V$-normalized evaluation of `scaledLevelPMF` on states in $E_n$. -/
theorem scaledLevelPMF_eq_div_scaledPartition {d : ℕ} (κ' : Fin d → ℝ) {D V : ℝ}
    (hV : 0 < V) {n : ℕ} {a : Fin d → ℕ} (ha : ∑ i, a i = n) :
    scaledLevelPMF κ' D V n a =
      moranWeight (scaledAlpha κ' D V) κ' a / scaledPartition κ' D V n := by
  rw [scaledLevelPMF_eq_unscaled_kappaPrime κ' hV n a,
    moranStationaryPMF_of_sum_eq _ _ ha, scaledPartition_def]

/-- Strict positivity of `scaledLevelPMF` on states in $E_n$. -/
lemma scaledLevelPMF_pos {d : ℕ} (hd : 0 < d) {κ' : Fin d → ℝ} {D V : ℝ}
    (hD : 0 < D) (hV : 0 < V) (hκ' : ∀ i, 0 < κ' i) {n : ℕ} {a : Fin d → ℕ}
    (ha : ∑ i, a i = n) :
    0 < scaledLevelPMF κ' D V n a := by
  rw [scaledLevelPMF_def]
  exact tkLevelPMF_pos hd hD (fun i ↦ div_pos (hκ' i) hV) (fun _ ↦ mul_pos hD hV) ha

end VolumeScaling

/-! ### 2. Two-Species Beta-Binomial, Beta, and Adjacent-Ratio Formulas -/

section TwoSpeciesBetaBinomial

private lemma sum_fin2_sub_eq {i n : ℕ} (hi : i ≤ n) :
    ∑ j : Fin 2, (![i, n - i] : Fin 2 → ℕ) j = n := by
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  omega

private lemma multinomial_fin2_eq_choose {i n : ℕ} (hi : i ≤ n) :
    (Nat.multinomial Finset.univ (![i, n - i] : Fin 2 → ℕ) : ℝ) = (n.choose i : ℝ) := by
  have hm := Nat.multinomial_spec Finset.univ (![i, n - i] : Fin 2 → ℕ)
  rw [Fin.sum_univ_two, Fin.prod_univ_two] at hm
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hm
  rw [Nat.add_sub_cancel' hi] at hm
  have hc := Nat.choose_mul_factorial_mul_factorial hi
  have hprod : i ! * (n - i)! ≠ 0 :=
    mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
  have hnat : Nat.multinomial Finset.univ (![i, n - i] : Fin 2 → ℕ) = n.choose i := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hprod)
    calc Nat.multinomial Finset.univ (![i, n - i] : Fin 2 → ℕ) * (i ! * (n - i)!)
      _ = i ! * (n - i)! * Nat.multinomial Finset.univ (![i, n - i] : Fin 2 → ℕ) := by ring
      _ = n ! := hm
      _ = n.choose i * (i ! * (n - i)!) := by rw [← mul_assoc, hc]
  exact_mod_cast hnat

/-- Weighted Beta-binomial representation of `scaledLevelPMF` for $d = 2$ and $i \le n$. -/
theorem scaledLevelPMF_two_eq_betaBinomial {κ' : Fin 2 → ℝ} {D V : ℝ}
    (hD : 0 < D) (hV : 0 < V) (hκ' : ∀ i, 0 < κ' i) {i n : ℕ} (hi : i ≤ n) :
    scaledLevelPMF κ' D V n ![i, n - i] =
      (κ' 0 ^ i * κ' 1 ^ (n - i) / scaledPartition κ' D V n) *
        (TauCeti.Probability.betaBinomialMeasure n
          (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1)).real {i} := by
  have hα0 : 0 < scaledAlpha κ' D V 0 := scaledAlpha_pos (by decide) hD hV hκ' 0
  have hα1 : 0 < scaledAlpha κ' D V 1 := scaledAlpha_pos (by decide) hD hV hκ' 1
  have hsum := sum_fin2_sub_eq hi
  rw [scaledLevelPMF_eq_div_scaledPartition κ' hV hsum, moranWeight_def,
    TauCeti.Probability.betaBinomialMeasure_real_singleton hα0 hα1 n i]
  rw [Fin.prod_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.prod_univ_two,
    multinomial_fin2_eq_choose hi]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [ProbabilityTheory.beta, ProbabilityTheory.beta, Nat.cast_sub hi]
  have hsum_real : (i : ℝ) + ((n : ℝ) - i) = (n : ℝ) := by ring
  rw [hsum_real]
  have hΓ0 : Real.Gamma (scaledAlpha κ' D V 0) ≠ 0 := (Real.Gamma_pos_of_pos hα0).ne'
  have hΓ1 : Real.Gamma (scaledAlpha κ' D V 1) ≠ 0 := (Real.Gamma_pos_of_pos hα1).ne'
  have hΓ01 : Real.Gamma (scaledAlpha κ' D V 0 + scaledAlpha κ' D V 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (add_pos hα0 hα1)).ne'
  have hΓn : Real.Gamma (scaledAlpha κ' D V 0 + scaledAlpha κ' D V 1 + (n : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hΓ0i : Real.Gamma (scaledAlpha κ' D V 0 + (i : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hΓ1ni : Real.Gamma (scaledAlpha κ' D V 1 + ((n : ℝ) - (i : ℝ))) ≠ 0 := by
    have hnn : 0 ≤ (n : ℝ) - (i : ℝ) := by
      rw [← Nat.cast_sub hi]
      exact Nat.cast_nonneg _
    exact (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hadd : scaledAlpha κ' D V 0 + (i : ℝ) + (scaledAlpha κ' D V 1 + ((n : ℝ) - (i : ℝ))) =
      scaledAlpha κ' D V 0 + scaledAlpha κ' D V 1 + (n : ℝ) := by ring
  rw [hadd]
  field_simp [hΓ0, hΓ1, hΓ01, hΓn, hΓ0i, hΓ1ni]

/-- Explicit Beta-function evaluation of `scaledLevelPMF` for $d = 2$ and $i \le n$. -/
theorem scaledLevelPMF_two_eq_beta {κ' : Fin 2 → ℝ} {D V : ℝ}
    (hD : 0 < D) (hV : 0 < V) (hκ' : ∀ i, 0 < κ' i) {i n : ℕ} (hi : i ≤ n) :
    scaledLevelPMF κ' D V n ![i, n - i] =
      (1 / scaledPartition κ' D V n) * κ' 0 ^ i * κ' 1 ^ (n - i) * (n.choose i : ℝ) *
        (ProbabilityTheory.beta ((i : ℝ) + D * V / (2 * κ' 0))
            (((n - i : ℕ) : ℝ) + D * V / (2 * κ' 1)) /
          ProbabilityTheory.beta (D * V / (2 * κ' 0)) (D * V / (2 * κ' 1))) := by
  have hα0 : 0 < scaledAlpha κ' D V 0 := scaledAlpha_pos (by decide) hD hV hκ' 0
  have hα1 : 0 < scaledAlpha κ' D V 1 := scaledAlpha_pos (by decide) hD hV hκ' 1
  rw [scaledLevelPMF_two_eq_betaBinomial hD hV hκ' hi,
    TauCeti.Probability.betaBinomialMeasure_real_singleton hα0 hα1 n i]
  have ha0 : scaledAlpha κ' D V 0 = D * V / (2 * κ' 0) := by
    rw [scaledAlpha_apply]; norm_num
  have ha1 : scaledAlpha κ' D V 1 = D * V / (2 * κ' 1) := by
    rw [scaledAlpha_apply]; norm_num
  rw [ha0, ha1, add_comm (D * V / (2 * κ' 0)) (i : ℝ),
    add_comm (D * V / (2 * κ' 1)) ((n : ℝ) - (i : ℝ)), Nat.cast_sub hi]
  ring

/-- Explicit hypergeometric evaluation of `scaledLevelPMF` for $d = 2$ and $i \le n$. -/
theorem scaledLevelPMF_two_eq_hypergeoF {κ' : Fin 2 → ℝ} {D V : ℝ}
    (hD : 0 < D) (hV : 0 < V) (hκ' : ∀ i, 0 < κ' i) {i n : ℕ} (hi : i ≤ n) :
    scaledLevelPMF κ' D V n ![i, n - i] =
      (1 / hypergeoF (scaledAlpha κ' D V 0) (scaledAlpha κ' D V 1) (κ' 0 / κ' 1) n) *
        (κ' 0 / κ' 1) ^ i * (n.choose i : ℝ) *
        ((Real.Gamma (scaledAlpha κ' D V 0 + i) *
            Real.Gamma (scaledAlpha κ' D V 1 + ((n - i : ℕ) : ℝ))) /
          (Real.Gamma (scaledAlpha κ' D V 0) * Real.Gamma (scaledAlpha κ' D V 1 + n))) := by
  have hκs : ∀ j, 0 < scaledKappa κ' V j := fun j ↦ div_pos (hκ' j) hV
  have hlam : ∀ j : Fin 2, 0 < scaledLam (d := 2) D V j := fun _ ↦ mul_pos hD hV
  rw [scaledLevelPMF_def, tkLevelPMF_two_eq hD hκs hlam hi]
  rw [tkAlpha_scaled, tkAlpha_scaled]
  have hdiv : scaledKappa κ' V 0 / scaledKappa κ' V 1 = κ' 0 / κ' 1 := by
    rw [scaledKappa_apply, scaledKappa_apply, div_div_div_cancel_right₀ hV.ne']
  rw [hdiv]

/-- Exact adjacent-state ratio $\tilde{\pi}_{n,V}(i + 1, n - i - 1) / \tilde{\pi}_{n,V}(i, n - i)$
for $d = 2$ and $i + 1 \le n$. -/
theorem scaledLevelPMF_two_ratio {κ' : Fin 2 → ℝ} {D V : ℝ}
    (hD : 0 < D) (hV : 0 < V) (hκ' : ∀ i, 0 < κ' i) {i n : ℕ} (hi : i + 1 ≤ n) :
    scaledLevelPMF κ' D V n ![i + 1, n - (i + 1)] / scaledLevelPMF κ' D V n ![i, n - i] =
      (κ' 0 / κ' 1) * (((n - i : ℕ) : ℝ) / ((i : ℝ) + 1)) *
        (((i : ℝ) + scaledAlpha κ' D V 0) /
          (((n - 1 - i : ℕ) : ℝ) + scaledAlpha κ' D V 1)) := by
  have hκs : ∀ j, 0 < scaledKappa κ' V j := fun j ↦ div_pos (hκ' j) hV
  have hlam : ∀ j : Fin 2, 0 < scaledLam (d := 2) D V j := fun _ ↦ mul_pos hD hV
  have ha1 : 1 ≤ (![i, n - i] : Fin 2 → ℕ) 1 := by simp; omega
  have hrat := tkLevelPMF_two_add_zero_sub_one_div hD hκs hlam ha1
  have hsum : (![i, n - i] : Fin 2 → ℕ) 0 + (![i, n - i] : Fin 2 → ℕ) 1 = n := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    omega
  have hvec : (![i, n - i] : Fin 2 → ℕ) + unitVec 0 - unitVec 1 = ![i + 1, n - (i + 1)] := by
    funext k
    revert k
    rw [Fin.forall_fin_two]
    simp only [Pi.sub_apply, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, unitVec_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq, add_zero]
    exact ⟨by omega, by omega⟩
  rw [hsum, hvec] at hrat
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hrat
  rw [scaledLevelPMF_def, scaledLevelPMF_def, hrat, tkAlpha_scaled, tkAlpha_scaled]
  have hdiv : scaledKappa κ' V 0 / scaledKappa κ' V 1 = κ' 0 / κ' 1 := by
    rw [scaledKappa_apply, scaledKappa_apply, div_div_div_cancel_right₀ hV.ne']
  have hsub1 : ((n - i : ℕ) : ℝ) - 1 + scaledAlpha κ' D V 1 =
      ((n - 1 - i : ℕ) : ℝ) + scaledAlpha κ' D V 1 := by
    have hnat : n - 1 - i = n - i - 1 := by omega
    rw [hnat, Nat.cast_sub (by omega : 1 ≤ n - i)]
    push_cast
    ring
  rw [hdiv, hsub1]
  ring

end TwoSpeciesBetaBinomial

/-! ### 3. Boundary Skew, Parameter Regimes, ODE Alignment, and Poisson Mode -/

section BoundaryAndRegimes

private lemma kappa_pow_mul_gamma_div {κ α : ℝ} (hα : 0 < α) (n : ℕ) :
    κ ^ n * (Real.Gamma (α + (n : ℝ)) / Real.Gamma α) =
      ∏ j ∈ Finset.range n, (κ * α + (j : ℝ) * κ) := by
  induction n with
  | zero => simp [(Real.Gamma_pos_of_pos hα).ne']
  | succ m ih =>
    have hpos : 0 < α + (m : ℝ) := add_pos_of_pos_of_nonneg hα (Nat.cast_nonneg m)
    rw [pow_succ, Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one hpos.ne',
      Finset.prod_range_succ]
    have hmul : κ ^ m * κ * ((α + (m : ℝ)) * Real.Gamma (α + (m : ℝ)) / Real.Gamma α) =
        (κ ^ m * (Real.Gamma (α + (m : ℝ)) / Real.Gamma α)) * (κ * α + (m : ℝ) * κ) := by ring
    rw [hmul, ih]

private lemma scaledLevelPMF_two_succ_eq_mul_ratio {κ' : Fin 2 → ℝ} {D V : ℝ}
    (hD : 0 < D) (hV : 0 < V) (hκ' : ∀ i, 0 < κ' i) {i n : ℕ} (hi : i + 1 ≤ n) :
    scaledLevelPMF κ' D V n ![i + 1, n - (i + 1)] =
      scaledLevelPMF κ' D V n ![i, n - i] *
        ((κ' 0 / κ' 1) * (((n - i : ℕ) : ℝ) / ((i : ℝ) + 1)) *
          (((i : ℝ) + scaledAlpha κ' D V 0) /
            (((n - 1 - i : ℕ) : ℝ) + scaledAlpha κ' D V 1))) := by
  have hpi : scaledLevelPMF κ' D V n ![i, n - i] ≠ 0 :=
    (scaledLevelPMF_pos (by decide) hD hV hκ' (sum_fin2_sub_eq (by omega : i ≤ n))).ne'
  rw [← scaledLevelPMF_two_ratio hD hV hκ' hi, mul_div_cancel₀ _ hpi]

/-- At total count $n = 1$, the two boundary probabilities coincide and both equal $1 / 2$. -/
theorem scaledLevelPMF_two_boundary_one {κ' : Fin 2 → ℝ} {D V : ℝ}
    (hD : 0 < D) (hV : 0 < V) (hκ' : ∀ i, 0 < κ' i) :
    scaledLevelPMF κ' D V 1 ![0, 1] = scaledLevelPMF κ' D V 1 ![1, 0] ∧
      scaledLevelPMF κ' D V 1 ![0, 1] = 1 / 2 := by
  have hκs : ∀ j, 0 < scaledKappa κ' V j := fun j ↦ div_pos (hκ' j) hV
  have hlam : ∀ j : Fin 2, 0 < scaledLam (d := 2) D V j := fun _ ↦ mul_pos hD hV
  have huv0 : unitVec (0 : Fin 2) = ![1, 0] := by
    funext k; revert k; rw [Fin.forall_fin_two]; simp [unitVec_apply]
  have huv1 : unitVec (1 : Fin 2) = ![0, 1] := by
    funext k; revert k; rw [Fin.forall_fin_two]; simp [unitVec_apply]
  have h01 : scaledLevelPMF κ' D V 1 ![0, 1] = 1 / 2 := by
    rw [scaledLevelPMF_def, ← huv1, tkLevelPMF_one_unitVec hD hκs hlam 1, Fin.sum_univ_two]
    simp only [scaledLam_apply]
    field_simp [(mul_pos hD hV).ne']
    ring
  have h10 : scaledLevelPMF κ' D V 1 ![1, 0] = 1 / 2 := by
    rw [scaledLevelPMF_def, ← huv0, tkLevelPMF_one_unitVec hD hκs hlam 0, Fin.sum_univ_two]
    simp only [scaledLam_apply]
    field_simp [(mul_pos hD hV).ne']
    ring
  exact ⟨h01.trans h10.symm, h01⟩

/-- For $n \ge 2$ and $\kappa'_0 < \kappa'_1$, the conditional distribution at level $n$ assigns
strictly lower mass to $(n, 0)$ than to $(0, n)$. -/
theorem scaledLevelPMF_two_boundary_lt {κ' : Fin 2 → ℝ} {D V : ℝ}
    (hD : 0 < D) (hV : 0 < V) (hκ' : ∀ i, 0 < κ' i) (hκ_lt : κ' 0 < κ' 1)
    {n : ℕ} (hn : 2 ≤ n) :
    scaledLevelPMF κ' D V n ![n, 0] < scaledLevelPMF κ' D V n ![0, n] := by
  have hα0 : 0 < scaledAlpha κ' D V 0 := scaledAlpha_pos (by decide) hD hV hκ' 0
  have hα1 : 0 < scaledAlpha κ' D V 1 := scaledAlpha_pos (by decide) hD hV hκ' 1
  have hn_pos : 0 < scaledPartition κ' D V n := by
    rw [scaledPartition_def]
    exact partitionMoran_pos (by decide) (fun j ↦ scaledAlpha_pos (by decide) hD hV hκ' j) hκ' n
  have hsub_n : n - n = 0 := Nat.sub_self n
  have hsub_0 : n - 0 = n := Nat.sub_zero n
  have hn0 : scaledLevelPMF κ' D V n ![n, 0] =
      (Real.Gamma (scaledAlpha κ' D V 0 + scaledAlpha κ' D V 1) /
        (Real.Gamma (scaledAlpha κ' D V 0 + scaledAlpha κ' D V 1 + (n : ℝ)) *
          scaledPartition κ' D V n)) *
        ∏ j ∈ Finset.range n, (D * V / 2 + (j : ℝ) * κ' 0) := by
    have hsum : ∑ j : Fin 2, (![n, 0] : Fin 2 → ℕ) j = n := by
      rw [Fin.sum_univ_two]; simp
    rw [scaledLevelPMF_eq_div_scaledPartition κ' hV hsum, moranWeight_def,
      Fin.prod_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      pow_zero, mul_one, Nat.cast_zero, add_zero,
      div_self (Real.Gamma_pos_of_pos hα1).ne']
    have hmult : (Nat.multinomial Finset.univ (![n, 0] : Fin 2 → ℕ) : ℝ) = 1 := by
      simpa [hsub_n] using multinomial_fin2_eq_choose (le_refl n)
    have hκa : κ' 0 * scaledAlpha κ' D V 0 = D * V / 2 := by
      rw [scaledAlpha_apply]
      field_simp [(hκ' 0).ne']
      norm_num
    rw [hmult, mul_one,
      show κ' 0 ^ n * (Real.Gamma (scaledAlpha κ' D V 0 + scaledAlpha κ' D V 1) /
          Real.Gamma (scaledAlpha κ' D V 0 + scaledAlpha κ' D V 1 + (n : ℝ)) *
            (Real.Gamma (scaledAlpha κ' D V 0 + (n : ℝ)) / Real.Gamma (scaledAlpha κ' D V 0))) /
          scaledPartition κ' D V n =
        (Real.Gamma (scaledAlpha κ' D V 0 + scaledAlpha κ' D V 1) /
          (Real.Gamma (scaledAlpha κ' D V 0 + scaledAlpha κ' D V 1 + (n : ℝ)) *
            scaledPartition κ' D V n)) *
          (κ' 0 ^ n * (Real.Gamma (scaledAlpha κ' D V 0 + (n : ℝ)) /
            Real.Gamma (scaledAlpha κ' D V 0))) by ring,
      kappa_pow_mul_gamma_div hα0 n, hκa]
  have h0n : scaledLevelPMF κ' D V n ![0, n] =
      (Real.Gamma (scaledAlpha κ' D V 0 + scaledAlpha κ' D V 1) /
        (Real.Gamma (scaledAlpha κ' D V 0 + scaledAlpha κ' D V 1 + (n : ℝ)) *
          scaledPartition κ' D V n)) *
        ∏ j ∈ Finset.range n, (D * V / 2 + (j : ℝ) * κ' 1) := by
    have hsum : ∑ j : Fin 2, (![0, n] : Fin 2 → ℕ) j = n := by
      rw [Fin.sum_univ_two]; simp
    rw [scaledLevelPMF_eq_div_scaledPartition κ' hV hsum, moranWeight_def,
      Fin.prod_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      pow_zero, one_mul, Nat.cast_zero, add_zero,
      div_self (Real.Gamma_pos_of_pos hα0).ne']
    have hmult : (Nat.multinomial Finset.univ (![0, n] : Fin 2 → ℕ) : ℝ) = 1 := by
      simpa [hsub_0] using multinomial_fin2_eq_choose (Nat.zero_le n)
    have hκa : κ' 1 * scaledAlpha κ' D V 1 = D * V / 2 := by
      rw [scaledAlpha_apply]
      field_simp [(hκ' 1).ne']
      norm_num
    rw [hmult, mul_one]
    simp only [zero_add]
    rw [show κ' 1 ^ n * (Real.Gamma (scaledAlpha κ' D V 0 + scaledAlpha κ' D V 1) /
          Real.Gamma (scaledAlpha κ' D V 0 + scaledAlpha κ' D V 1 + (n : ℝ)) *
            (Real.Gamma (scaledAlpha κ' D V 1 + (n : ℝ)) / Real.Gamma (scaledAlpha κ' D V 1))) /
          scaledPartition κ' D V n =
        (Real.Gamma (scaledAlpha κ' D V 0 + scaledAlpha κ' D V 1) /
          (Real.Gamma (scaledAlpha κ' D V 0 + scaledAlpha κ' D V 1 + (n : ℝ)) *
            scaledPartition κ' D V n)) *
          (κ' 1 ^ n * (Real.Gamma (scaledAlpha κ' D V 1 + (n : ℝ)) /
            Real.Gamma (scaledAlpha κ' D V 1))) by ring,
      kappa_pow_mul_gamma_div hα1 n, hκa]
  have hpre : 0 < Real.Gamma (scaledAlpha κ' D V 0 + scaledAlpha κ' D V 1) /
      (Real.Gamma (scaledAlpha κ' D V 0 + scaledAlpha κ' D V 1 + (n : ℝ)) *
        scaledPartition κ' D V n) := by
    exact div_pos (Real.Gamma_pos_of_pos (add_pos hα0 hα1))
      (mul_pos (Real.Gamma_pos_of_pos (by positivity)) hn_pos)
  have hprod_lt :
      ∏ j ∈ Finset.range n, (D * V / 2 + (j : ℝ) * κ' 0) <
        ∏ j ∈ Finset.range n, (D * V / 2 + (j : ℝ) * κ' 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [Finset.prod_range_succ', Finset.prod_range_succ',
      Finset.prod_range_succ', Finset.prod_range_succ']
    have h0_pos : 0 < D * V / 2 + ((0 : ℕ) : ℝ) * κ' 0 := by
      simp only [Nat.cast_zero, zero_mul, add_zero]
      positivity
    have h1_lt : D * V / 2 + (((0 : ℕ) + 1 : ℕ) : ℝ) * κ' 0 <
        D * V / 2 + (((0 : ℕ) + 1 : ℕ) : ℝ) * κ' 1 := by
      simp only [Nat.cast_one, zero_add, one_mul]
      linarith
    have h1_pos_R : 0 < D * V / 2 + (((0 : ℕ) + 1 : ℕ) : ℝ) * κ' 1 := by
      have hk1 := hκ' 1
      positivity
    have hrem_le :
        ∏ j ∈ Finset.range m, (D * V / 2 + ((j + 1 + 1 : ℕ) : ℝ) * κ' 0) ≤
          ∏ j ∈ Finset.range m, (D * V / 2 + ((j + 1 + 1 : ℕ) : ℝ) * κ' 1) := by
      have hle_pt : ∀ j : ℕ, 0 ≤ D * V / 2 + ((j + 1 + 1 : ℕ) : ℝ) * κ' 0 ∧
          D * V / 2 + ((j + 1 + 1 : ℕ) : ℝ) * κ' 0 ≤
            D * V / 2 + ((j + 1 + 1 : ℕ) : ℝ) * κ' 1 := by
        intro j
        have hk0 := hκ' 0
        have hj : (0 : ℝ) ≤ ((j + 1 + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        exact ⟨by positivity, by linarith [mul_le_mul_of_nonneg_left hκ_lt.le hj]⟩
      clear hn0 h0n hpre hsub_n hsub_0 hn_pos hn h1_lt h1_pos_R h0_pos
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        exact mul_le_mul ih (hle_pt k).2 (hle_pt k).1
          (Finset.prod_nonneg fun j _ ↦ (hle_pt j).1.trans (hle_pt j).2)
    have hrem_pos : 0 < ∏ j ∈ Finset.range m, (D * V / 2 + ((j + 1 + 1 : ℕ) : ℝ) * κ' 0) :=
      Finset.prod_pos fun j _ ↦ by have hk0 := hκ' 0; positivity
    have hmul_lt :
        (∏ j ∈ Finset.range m, (D * V / 2 + ((j + 1 + 1 : ℕ) : ℝ) * κ' 0)) *
            (D * V / 2 + (((0 : ℕ) + 1 : ℕ) : ℝ) * κ' 0) <
          (∏ j ∈ Finset.range m, (D * V / 2 + ((j + 1 + 1 : ℕ) : ℝ) * κ' 1)) *
            (D * V / 2 + (((0 : ℕ) + 1 : ℕ) : ℝ) * κ' 1) :=
      calc (∏ j ∈ Finset.range m, (D * V / 2 + ((j + 1 + 1 : ℕ) : ℝ) * κ' 0)) *
              (D * V / 2 + (((0 : ℕ) + 1 : ℕ) : ℝ) * κ' 0)
        _ < (∏ j ∈ Finset.range m, (D * V / 2 + ((j + 1 + 1 : ℕ) : ℝ) * κ' 0)) *
              (D * V / 2 + (((0 : ℕ) + 1 : ℕ) : ℝ) * κ' 1) :=
            mul_lt_mul_of_pos_left h1_lt hrem_pos
        _ ≤ (∏ j ∈ Finset.range m, (D * V / 2 + ((j + 1 + 1 : ℕ) : ℝ) * κ' 1)) *
              (D * V / 2 + (((0 : ℕ) + 1 : ℕ) : ℝ) * κ' 1) :=
            mul_le_mul_of_nonneg_right hrem_le h1_pos_R.le
    have h0_eq : D * V / 2 + ((0 : ℕ) : ℝ) * κ' 0 = D * V / 2 + ((0 : ℕ) : ℝ) * κ' 1 := by
      simp
    simp only [Nat.cast_add, Nat.cast_one] at hmul_lt ⊢
    rw [← h0_eq]
    exact mul_lt_mul_of_pos_right hmul_lt h0_pos
  rw [hn0, h0n]
  exact mul_lt_mul_of_pos_left hprod_lt hpre

private lemma scaledLevelPMF_two_ratio_prod {κ' : Fin 2 → ℝ} {D V : ℝ}
    (hD : 0 < D) (hV : 0 < V) (hκ' : ∀ i, 0 < κ' i) {i n : ℕ} (hi : i + 2 ≤ n) :
    let p := fun k ↦ scaledLevelPMF κ' D V n ![k, n - k]
    let m := n - 2 - i
    p (i + 1) / p i =
      (κ' 0 / κ' 1) * (((m : ℝ) + 2) / ((m : ℝ) + 1 + scaledAlpha κ' D V 1)) *
        (((i : ℝ) + scaledAlpha κ' D V 0) / ((i : ℝ) + 1)) ∧
    p (i + 2) / p (i + 1) =
      (κ' 0 / κ' 1) * (((m : ℝ) + 1) / ((m : ℝ) + scaledAlpha κ' D V 1)) *
        (((i : ℝ) + 1 + scaledAlpha κ' D V 0) / ((i : ℝ) + 2)) := by
  intro p m
  have hr1 := scaledLevelPMF_two_ratio hD hV hκ' (by omega : i + 1 ≤ n)
  have hr2 := scaledLevelPMF_two_ratio hD hV hκ' (i := i + 1) (n := n) hi
  have hm1 : n - 1 - i = m + 1 := by omega
  have hm2 : n - i = m + 2 := by omega
  have hm0 : n - 1 - (i + 1) = m := by omega
  have hm1' : n - (i + 1) = m + 1 := by omega
  constructor
  · dsimp [p]
    rw [hr1, hm1, hm2]
    push_cast
    simp only [scaledAlpha_apply]
    ring
  · dsimp [p]
    rw [show i + 2 = (i + 1) + 1 by ring, hr2, hm0, hm1']
    push_cast
    simp only [scaledAlpha_apply]
    ring

/-- **Bimodal / U-shaped regime**: when $\alpha_0 < 1$ and $\alpha_1 < 1$, the conditional PMF
$i \mapsto \tilde{\pi}_{n,V}(i, n - i)$ is strictly log-convex:
$\tilde{\pi}_{n,V}(i + 1, n - i - 1)^2 <
\tilde{\pi}_{n,V}(i, n - i)\,\tilde{\pi}_{n,V}(i + 2, n - i - 2)$. -/
theorem scaledLevelPMF_two_strictLogConvex {κ' : Fin 2 → ℝ} {D V : ℝ}
    (hD : 0 < D) (hV : 0 < V) (hκ' : ∀ i, 0 < κ' i)
    (hα0 : scaledAlpha κ' D V 0 < 1) (hα1 : scaledAlpha κ' D V 1 < 1)
    {i n : ℕ} (hi : i + 2 ≤ n) :
    (scaledLevelPMF κ' D V n ![i + 1, n - (i + 1)]) ^ 2 <
      scaledLevelPMF κ' D V n ![i, n - i] *
        scaledLevelPMF κ' D V n ![i + 2, n - (i + 2)] := by
  let p := fun k ↦ scaledLevelPMF κ' D V n ![k, n - k]
  let m := n - 2 - i
  have hα0_pos : 0 < scaledAlpha κ' D V 0 := scaledAlpha_pos (by decide) hD hV hκ' 0
  have hα1_pos : 0 < scaledAlpha κ' D V 1 := scaledAlpha_pos (by decide) hD hV hκ' 1
  have hpi : 0 < p i := scaledLevelPMF_pos (by decide) hD hV hκ' (sum_fin2_sub_eq (by omega))
  have hpi1 : 0 < p (i + 1) :=
    scaledLevelPMF_pos (by decide) hD hV hκ' (sum_fin2_sub_eq (by omega))
  obtain ⟨hr1, hr2⟩ := scaledLevelPMF_two_ratio_prod hD hV hκ' hi
  have hf1 :
      ((m : ℝ) + 2) / ((m : ℝ) + 1 + scaledAlpha κ' D V 1) <
        ((m : ℝ) + 1) / ((m : ℝ) + scaledAlpha κ' D V 1) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hf2 :
      ((i : ℝ) + scaledAlpha κ' D V 0) / ((i : ℝ) + 1) <
        ((i : ℝ) + 1 + scaledAlpha κ' D V 0) / ((i : ℝ) + 2) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hfac1_pos : 0 < ((m : ℝ) + 2) / ((m : ℝ) + 1 + scaledAlpha κ' D V 1) := by positivity
  have hfac2_pos : 0 < ((i : ℝ) + 1 + scaledAlpha κ' D V 0) / ((i : ℝ) + 2) := by positivity
  have hmul_lt :
      ((m : ℝ) + 2) / ((m : ℝ) + 1 + scaledAlpha κ' D V 1) *
          (((i : ℝ) + scaledAlpha κ' D V 0) / ((i : ℝ) + 1)) <
        ((m : ℝ) + 1) / ((m : ℝ) + scaledAlpha κ' D V 1) *
          (((i : ℝ) + 1 + scaledAlpha κ' D V 0) / ((i : ℝ) + 2)) :=
    mul_lt_mul'' hf1 hf2 hfac1_pos.le (by positivity)
  have hratio_lt : p (i + 1) / p i < p (i + 2) / p (i + 1) := by
    rw [hr1, hr2, mul_assoc, mul_assoc]
    exact mul_lt_mul_of_pos_left hmul_lt (div_pos (hκ' 0) (hκ' 1))
  have hmul : (p (i + 1) / p i) * (p i * p (i + 1)) <
      (p (i + 2) / p (i + 1)) * (p i * p (i + 1)) :=
    mul_lt_mul_of_pos_right hratio_lt (mul_pos hpi hpi1)
  have hL : (p (i + 1) / p i) * (p i * p (i + 1)) = (p (i + 1)) ^ 2 := by
    field_simp [hpi.ne']
  have hR : (p (i + 2) / p (i + 1)) * (p i * p (i + 1)) = p i * p (i + 2) := by
    field_simp [hpi1.ne']
  rw [hL, hR] at hmul
  exact hmul

/-- **U-shaped interior strict inequality**: when $\alpha_0 < 1$ and $\alpha_1 < 1$, every
interior state $0 < i < n$ has strictly smaller mass than $\max(\tilde{\pi}_{n,V}(0, n),
\tilde{\pi}_{n,V}(n, 0))$. -/
theorem scaledLevelPMF_two_uShape {κ' : Fin 2 → ℝ} {D V : ℝ}
    (hD : 0 < D) (hV : 0 < V) (hκ' : ∀ i, 0 < κ' i)
    (hα0 : scaledAlpha κ' D V 0 < 1) (hα1 : scaledAlpha κ' D V 1 < 1)
    {i n : ℕ} (hi0 : 0 < i) (hin : i < n) :
    scaledLevelPMF κ' D V n ![i, n - i] <
      max (scaledLevelPMF κ' D V n ![0, n]) (scaledLevelPMF κ' D V n ![n, 0]) := by
  let p := fun k ↦ scaledLevelPMF κ' D V n ![k, n - k]
  have hpos : ∀ k ≤ n, 0 < p k := fun k hk ↦
    scaledLevelPMF_pos (by decide) hD hV hκ' (sum_fin2_sub_eq hk)
  have hlog : ∀ k, k + 2 ≤ n → (p (k + 1)) ^ 2 < p k * p (k + 2) := fun k hk ↦
    scaledLevelPMF_two_strictLogConvex hD hV hκ' hα0 hα1 hk
  have hmax : ∀ k, 0 < k → k < n → p k < max (p (k - 1)) (p (k + 1)) := by
    intro k hk0 hkn
    have hsq := hlog (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega] at hsq
    by_contra hle
    push Not at hle
    have hk_le1 : p (k - 1) ≤ p k := (le_max_left _ _).trans hle
    have hk_le2 : p (k + 1) ≤ p k := (le_max_right _ _).trans hle
    have hmul : p (k - 1) * p (k + 1) ≤ (p k) ^ 2 := by
      rw [sq]
      exact mul_le_mul hk_le1 hk_le2 (hpos (k + 1) (by omega)).le (hpos k (by omega)).le
    linarith
  by_contra hle
  push Not at hle
  have hpn : p n = scaledLevelPMF κ' D V n ![n, 0] := by simp [p]
  have hp0 : p 0 = scaledLevelPMF κ' D V n ![0, n] := by simp [p]
  have hle' : max (p 0) (p n) ≤ p i := by rw [hp0, hpn]; exact hle
  obtain ⟨k₀, hk₀_mem, hk₀_max⟩ := Finset.exists_max_image (Finset.Icc 0 n) p
    ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le n⟩⟩
  have hk₀_le : k₀ ≤ n := (Finset.mem_Icc.mp hk₀_mem).2
  have hex : ∃ j : ℕ, 0 < j ∧ j < n ∧ ∀ t ∈ Finset.Icc 0 n, p t ≤ p j := by
    by_cases h0 : 0 < k₀
    · by_cases hn : k₀ < n
      · exact ⟨k₀, h0, hn, hk₀_max⟩
      · have hk_eq : k₀ = n := by omega
        refine ⟨i, hi0, hin, fun t ht ↦ ?_⟩
        have h1 : p t ≤ p k₀ := hk₀_max t ht
        have h2 : p k₀ ≤ p i := by
          rw [hk_eq]
          exact (le_max_right _ _).trans hle'
        exact h1.trans h2
    · have hk_eq : k₀ = 0 := by omega
      refine ⟨i, hi0, hin, fun t ht ↦ ?_⟩
      have h1 : p t ≤ p k₀ := hk₀_max t ht
      have h2 : p k₀ ≤ p i := by
        rw [hk_eq]
        exact (le_max_left _ _).trans hle'
      exact h1.trans h2
  obtain ⟨j, hj0, hjn, hj_max⟩ := hex
  have hlt := hmax j hj0 hjn
  have hjm : p (j - 1) ≤ p j := hj_max (j - 1) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
  have hjp : p (j + 1) ≤ p j := hj_max (j + 1) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
  have hm : max (p (j - 1)) (p (j + 1)) ≤ p j := max_le hjm hjp
  linarith

/-- Under $\alpha_0 < 1$, $\alpha_1 < 1$, $2 \le n$, and $\kappa'_0 < \kappa'_1$, the global
maximizer of $i \mapsto \tilde{\pi}_{n,V}(i, n - i)$ on $\{0, \dots, n\}$ is uniquely attained
at $i = 0$ (i.e. state $(0, n)$). -/
theorem scaledLevelPMF_two_bimodal_max_zero {κ' : Fin 2 → ℝ} {D V : ℝ}
    (hD : 0 < D) (hV : 0 < V) (hκ' : ∀ i, 0 < κ' i) (hκ_lt : κ' 0 < κ' 1)
    (hα0 : scaledAlpha κ' D V 0 < 1) (hα1 : scaledAlpha κ' D V 1 < 1)
    {n : ℕ} (hn : 2 ≤ n) {i : ℕ} (hi : i ≤ n) (hi0 : i ≠ 0) :
    scaledLevelPMF κ' D V n ![i, n - i] < scaledLevelPMF κ' D V n ![0, n] := by
  have hbd : scaledLevelPMF κ' D V n ![n, 0] < scaledLevelPMF κ' D V n ![0, n] :=
    scaledLevelPMF_two_boundary_lt hD hV hκ' hκ_lt hn
  rcases eq_or_lt_of_le hi with rfl | hin
  · simpa using hbd
  · have hu := scaledLevelPMF_two_uShape hD hV hκ' hα0 hα1 (Nat.pos_of_ne_zero hi0) hin
    rwa [max_eq_left hbd.le] at hu

/-- When $1 \le \kappa'_0$, $1 \le \kappa'_1$, and $D V < 2$, both effective concentrations
$\alpha_0, \alpha_1$ are strictly below $1$. -/
theorem scaledAlpha_lt_one_of_scaled {κ' : Fin 2 → ℝ} {D V : ℝ}
    (hκ0 : 1 ≤ κ' 0) (hκ1 : 1 ≤ κ' 1) (hDV : D * V < 2) :
    scaledAlpha κ' D V 0 < 1 ∧ scaledAlpha κ' D V 1 < 1 := by
  rw [scaledAlpha_apply, scaledAlpha_apply]
  have h20 : (0 : ℝ) < (2 : ℕ) * κ' 0 := by norm_num; linarith
  have h21 : (0 : ℝ) < (2 : ℕ) * κ' 1 := by norm_num; linarith
  constructor
  · rw [div_lt_one h20]
    norm_num
    linarith
  · rw [div_lt_one h21]
    norm_num
    linarith

/-- **Intermediate regime (symmetric uniform case)**: when $D V = 2$ and
$\kappa'_0 = \kappa'_1 = 1$, $\tilde{\pi}_{n,V}(i, n - i) = 1 / (n + 1)$ for all $0 \le i \le n$. -/
theorem scaledLevelPMF_two_uniform {κ' : Fin 2 → ℝ} {D V : ℝ}
    (hD : 0 < D) (hV : 0 < V) (hDV : D * V = 2) (hκ0 : κ' 0 = 1) (hκ1 : κ' 1 = 1)
    {n i : ℕ} (hi : i ≤ n) :
    scaledLevelPMF κ' D V n ![i, n - i] = 1 / ((n : ℝ) + 1) := by
  have hκ' : ∀ j : Fin 2, 0 < κ' j :=
    Fin.forall_fin_two.mpr ⟨by simp [hκ0], by simp [hκ1]⟩
  have hα0 : scaledAlpha κ' D V 0 = 1 := by
    rw [scaledAlpha_apply, hDV, hκ0]; norm_num
  have hα1 : scaledAlpha κ' D V 1 = 1 := by
    rw [scaledAlpha_apply, hDV, hκ1]; norm_num
  have hstep : ∀ k, k + 1 ≤ n →
      scaledLevelPMF κ' D V n ![k + 1, n - (k + 1)] =
        scaledLevelPMF κ' D V n ![k, n - k] := by
    intro k hk
    have hrat := scaledLevelPMF_two_ratio hD hV hκ' hk
    rw [hκ0, hκ1, hα0, hα1] at hrat
    have hsub1 : ((n - 1 - k : ℕ) : ℝ) + 1 = ((n - k : ℕ) : ℝ) := by
      have hnat : n - 1 - k + 1 = n - k := by omega
      exact_mod_cast hnat
    have hpk : scaledLevelPMF κ' D V n ![k, n - k] ≠ 0 :=
      (scaledLevelPMF_pos (by decide) hD hV hκ' (sum_fin2_sub_eq (by omega))).ne'
    have hni : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [hsub1, div_one, one_mul] at hrat
    have hr1 : scaledLevelPMF κ' D V n ![k + 1, n - (k + 1)] /
        scaledLevelPMF κ' D V n ![k, n - k] = 1 := by
      rw [hrat]
      field_simp [hni, hk1]
    exact (div_eq_one_iff_eq hpk).mp hr1
  have hconst : ∀ j ≤ n,
      scaledLevelPMF κ' D V n ![j, n - j] = scaledLevelPMF κ' D V n ![0, n] := by
    intro j hj
    induction j with
    | zero => simp
    | succ k ih => exact (hstep k hj).trans (ih (by omega))
  have hκs : ∀ j, 0 < scaledKappa κ' V j := fun j ↦ div_pos (hκ' j) hV
  have hlam : ∀ j : Fin 2, 0 < scaledLam (d := 2) D V j := fun _ ↦ mul_pos hD hV
  have hsum_all := sum_piAntidiag_tkLevelPMF (by decide : 0 < 2) hD hκs hlam n
  have hpi_img : Finset.piAntidiag (Finset.univ : Finset (Fin 2)) n =
      (Finset.range (n + 1)).image fun j ↦ ![j, n - j] := by
    ext a
    simp only [Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true, Fin.sum_univ_two,
      Finset.mem_image, Finset.mem_range]
    constructor
    · intro ha
      refine ⟨a 0, by omega, ?_⟩
      funext k; revert k; rw [Fin.forall_fin_two]
      exact ⟨rfl, by dsimp; omega⟩
    · rintro ⟨j, hj, rfl⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      omega
  rw [hpi_img, Finset.sum_image (fun j₁ _ j₂ _ hj ↦ by simpa using congrFun hj 0)] at hsum_all
  have hsum_const : ∑ j ∈ Finset.range (n + 1),
      tkLevelPMF (scaledKappa κ' V) (scaledLam D V) D n ![j, n - j] =
      ((n : ℝ) + 1) * scaledLevelPMF κ' D V n ![0, n] := by
    have hcon : ∀ j ∈ Finset.range (n + 1),
        tkLevelPMF (scaledKappa κ' V) (scaledLam D V) D n ![j, n - j] =
          scaledLevelPMF κ' D V n ![0, n] := fun j hj ↦ by
      rw [← scaledLevelPMF_def]
      exact hconst j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  rw [hsum_const] at hsum_all
  have h0_eq : scaledLevelPMF κ' D V n ![0, n] = 1 / ((n : ℝ) + 1) := by
    field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]
    linarith
  rw [hconst i hi, h0_eq]

/-- **Intermediate regime (asymmetric skewed case)**: when $D V = 2$, $\kappa'_0 = 1$, and
$1 < \kappa'_1$, the conditional PMF is strictly decreasing on $\{0, \dots, n - 1\}$ with a flat
last step $\tilde{\pi}_{n,V}(n, 0) = \tilde{\pi}_{n,V}(n - 1, 1)$. -/
theorem scaledLevelPMF_two_intermediate_skew {κ' : Fin 2 → ℝ} {D V : ℝ}
    (hD : 0 < D) (hV : 0 < V) (hDV : D * V = 2) (hκ0 : κ' 0 = 1) (hκ1 : 1 < κ' 1)
    {n : ℕ} :
    (∀ i, i + 1 < n →
      scaledLevelPMF κ' D V n ![i + 1, n - (i + 1)] <
        scaledLevelPMF κ' D V n ![i, n - i]) ∧
    (1 ≤ n →
      scaledLevelPMF κ' D V n ![n, 0] = scaledLevelPMF κ' D V n ![n - 1, n - (n - 1)]) := by
  have hκ' : ∀ j : Fin 2, 0 < κ' j :=
    Fin.forall_fin_two.mpr ⟨by simp [hκ0], by linarith⟩
  have hα0 : scaledAlpha κ' D V 0 = 1 := by
    rw [scaledAlpha_apply, hDV, hκ0]; norm_num
  have hα1 : scaledAlpha κ' D V 1 = 1 / κ' 1 := by
    rw [scaledAlpha_apply, hDV]; norm_num; ring
  constructor
  · intro i hi
    have hpi : 0 < scaledLevelPMF κ' D V n ![i, n - i] :=
      scaledLevelPMF_pos (by decide) hD hV hκ' (sum_fin2_sub_eq (by omega))
    have hrat := scaledLevelPMF_two_ratio hD hV hκ' (by omega : i + 1 ≤ n)
    rw [hκ0, hα0, hα1] at hrat
    have hm1 : 1 ≤ n - 1 - i := by omega
    have hm_eq : n - i = (n - 1 - i) + 1 := by omega
    have hrat_lt : scaledLevelPMF κ' D V n ![i + 1, n - (i + 1)] /
        scaledLevelPMF κ' D V n ![i, n - i] < 1 := by
      rw [hrat, hm_eq]
      push_cast
      have hi1_ne : (i : ℝ) + 1 ≠ 0 := by positivity
      have hm_pos : (0 : ℝ) < ((n - 1 - i : ℕ) : ℝ) := by exact_mod_cast hm1
      have hden_pos : 0 < κ' 1 * (((n - 1 - i : ℕ) : ℝ) + 1 / κ' 1) := by
        have hk1_pos := hκ' 1
        positivity
      have heq : (1 / κ' 1) * ((((n - 1 - i : ℕ) : ℝ) + 1) / ((i : ℝ) + 1)) *
          (((i : ℝ) + 1) / (((n - 1 - i : ℕ) : ℝ) + 1 / κ' 1)) =
          (((n - 1 - i : ℕ) : ℝ) + 1) / (κ' 1 * (((n - 1 - i : ℕ) : ℝ) + 1 / κ' 1)) := by
        field_simp [(hκ' 1).ne', hi1_ne]
      rw [heq, div_lt_one hden_pos]
      have hmul : ((n - 1 - i : ℕ) : ℝ) < κ' 1 * ((n - 1 - i : ℕ) : ℝ) :=
        lt_mul_of_one_lt_left hm_pos hκ1
      have hmul_eq : κ' 1 * (((n - 1 - i : ℕ) : ℝ) + 1 / κ' 1) =
          κ' 1 * ((n - 1 - i : ℕ) : ℝ) + 1 := by
        field_simp [(hκ' 1).ne']
      linarith
    exact (div_lt_one hpi).mp hrat_lt
  · intro hn
    have hrat := scaledLevelPMF_two_ratio hD hV hκ' (i := n - 1) (n := n) (by omega)
    rw [show n - 1 + 1 = n by omega, show n - n = 0 by omega, hκ0, hα0, hα1] at hrat
    have hsub1 : n - 1 - (n - 1) = 0 := Nat.sub_self (n - 1)
    have hsub2 : n - (n - 1) = 1 := by omega
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (by omega : n - 1 + 1 = n)
    rw [hsub1, hsub2, Nat.cast_zero, zero_add, hcast] at hrat
    have hrat1 : scaledLevelPMF κ' D V n ![n, 0] /
        scaledLevelPMF κ' D V n ![n - 1, n - (n - 1)] = 1 := by
      rw [hsub2, hrat, Nat.cast_one]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [(hκ' 1).ne', hn_ne]
    have hpn1 : scaledLevelPMF κ' D V n ![n - 1, n - (n - 1)] ≠ 0 :=
      (scaledLevelPMF_pos (by decide) hD hV hκ' (sum_fin2_sub_eq (by omega))).ne'
    exact (div_eq_one_iff_eq hpn1).mp hrat1

/-- **Unimodal regime**: when $1 < \alpha_0$ and $1 < \alpha_1$, the conditional PMF
$i \mapsto \tilde{\pi}_{n,V}(i, n - i)$ is strictly log-concave:
$\tilde{\pi}_{n,V}(i, n - i)\,\tilde{\pi}_{n,V}(i + 2, n - i - 2) <
\tilde{\pi}_{n,V}(i + 1, n - i - 1)^2$. -/
theorem scaledLevelPMF_two_strictLogConcave {κ' : Fin 2 → ℝ} {D V : ℝ}
    (hD : 0 < D) (hV : 0 < V) (hκ' : ∀ i, 0 < κ' i)
    (hα0 : 1 < scaledAlpha κ' D V 0) (hα1 : 1 < scaledAlpha κ' D V 1)
    {i n : ℕ} (hi : i + 2 ≤ n) :
    scaledLevelPMF κ' D V n ![i, n - i] *
        scaledLevelPMF κ' D V n ![i + 2, n - (i + 2)] <
      (scaledLevelPMF κ' D V n ![i + 1, n - (i + 1)]) ^ 2 := by
  let p := fun k ↦ scaledLevelPMF κ' D V n ![k, n - k]
  let m := n - 2 - i
  have hpi : 0 < p i := scaledLevelPMF_pos (by decide) hD hV hκ' (sum_fin2_sub_eq (by omega))
  have hpi1 : 0 < p (i + 1) :=
    scaledLevelPMF_pos (by decide) hD hV hκ' (sum_fin2_sub_eq (by omega))
  obtain ⟨hr1, hr2⟩ := scaledLevelPMF_two_ratio_prod hD hV hκ' hi
  have hf1 :
      ((m : ℝ) + 1) / ((m : ℝ) + scaledAlpha κ' D V 1) <
        ((m : ℝ) + 2) / ((m : ℝ) + 1 + scaledAlpha κ' D V 1) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hf2 :
      ((i : ℝ) + 1 + scaledAlpha κ' D V 0) / ((i : ℝ) + 2) <
        ((i : ℝ) + scaledAlpha κ' D V 0) / ((i : ℝ) + 1) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hmul_lt :
      ((m : ℝ) + 1) / ((m : ℝ) + scaledAlpha κ' D V 1) *
          (((i : ℝ) + 1 + scaledAlpha κ' D V 0) / ((i : ℝ) + 2)) <
        ((m : ℝ) + 2) / ((m : ℝ) + 1 + scaledAlpha κ' D V 1) *
          (((i : ℝ) + scaledAlpha κ' D V 0) / ((i : ℝ) + 1)) :=
    mul_lt_mul'' hf1 hf2 (by positivity) (by positivity)
  have hratio_lt : p (i + 2) / p (i + 1) < p (i + 1) / p i := by
    rw [hr1, hr2, mul_assoc, mul_assoc]
    exact mul_lt_mul_of_pos_left hmul_lt (div_pos (hκ' 0) (hκ' 1))
  have hmul : (p (i + 2) / p (i + 1)) * (p i * p (i + 1)) <
      (p (i + 1) / p i) * (p i * p (i + 1)) :=
    mul_lt_mul_of_pos_right hratio_lt (mul_pos hpi hpi1)
  have hL : (p (i + 2) / p (i + 1)) * (p i * p (i + 1)) = p i * p (i + 2) := by
    field_simp [hpi1.ne']
  have hR : (p (i + 1) / p i) * (p i * p (i + 1)) = (p (i + 1)) ^ 2 := by
    field_simp [hpi.ne']
  rw [hL, hR] at hmul
  exact hmul

/-- **Strict unimodality (up to at most one adjacent tie at the peak)**: when $1 < \alpha_0$ and
$1 < \alpha_1$, there exists a mode $i_0 \le n$ such that $p$ is strictly increasing up to $i_0$,
non-increasing from $i_0$ to $i_0 + 1$, and strictly decreasing from $i_0 + 1$ onward. -/
theorem scaledLevelPMF_two_unimodal {κ' : Fin 2 → ℝ} {D V : ℝ}
    (hD : 0 < D) (hV : 0 < V) (hκ' : ∀ i, 0 < κ' i)
    (hα0 : 1 < scaledAlpha κ' D V 0) (hα1 : 1 < scaledAlpha κ' D V 1)
    (n : ℕ) :
    ∃ i₀ ≤ n,
      (∀ i j, i < j → j ≤ i₀ →
        scaledLevelPMF κ' D V n ![i, n - i] < scaledLevelPMF κ' D V n ![j, n - j]) ∧
      (∀ i j, i₀ ≤ i → i < j → j ≤ n →
        (i = i₀ ∧ j = i₀ + 1 →
          scaledLevelPMF κ' D V n ![j, n - j] ≤ scaledLevelPMF κ' D V n ![i, n - i]) ∧
        (i₀ + 1 ≤ i →
          scaledLevelPMF κ' D V n ![j, n - j] < scaledLevelPMF κ' D V n ![i, n - i])) := by
  let p := fun k ↦ scaledLevelPMF κ' D V n ![k, n - k]
  have hpos : ∀ k ≤ n, 0 < p k := fun k hk ↦
    scaledLevelPMF_pos (by decide) hD hV hκ' (sum_fin2_sub_eq hk)
  have hlog : ∀ k, k + 2 ≤ n → p k * p (k + 2) < (p (k + 1)) ^ 2 := fun k hk ↦
    scaledLevelPMF_two_strictLogConcave hD hV hκ' hα0 hα1 hk
  have hdec_step : ∀ k, k + 2 ≤ n → p (k + 1) ≤ p k → p (k + 2) < p (k + 1) := by
    intro k hk hle
    have hsq := hlog k hk
    have hpk : 0 < p k := hpos k (by omega)
    have hpk1 : 0 < p (k + 1) := hpos (k + 1) (by omega)
    nlinarith
  have hinc_step : ∀ k, k + 2 ≤ n → p (k + 1) ≤ p (k + 2) → p k < p (k + 1) := by
    intro k hk hle
    have hsq := hlog k hk
    have hpk1 : 0 < p (k + 1) := hpos (k + 1) (by omega)
    have hpk2 : 0 < p (k + 2) := hpos (k + 2) (by omega)
    nlinarith
  obtain ⟨k₀, hk₀_mem, hk₀_max⟩ := Finset.exists_max_image (Finset.Icc 0 n) p
    ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le n⟩⟩
  let S := (Finset.Icc 0 n).filter fun k ↦ p k₀ ≤ p k
  have hk₀_S : k₀ ∈ S := Finset.mem_filter.mpr ⟨hk₀_mem, le_rfl⟩
  let i₀ := S.min' ⟨k₀, hk₀_S⟩
  have hi₀_S : i₀ ∈ S := Finset.min'_mem S ⟨k₀, hk₀_S⟩
  have hi₀_mem : i₀ ∈ Finset.Icc 0 n := (Finset.mem_filter.mp hi₀_S).1
  have hi₀_le : i₀ ≤ n := (Finset.mem_Icc.mp hi₀_mem).2
  have hi₀_max : ∀ t ∈ Finset.Icc 0 n, p t ≤ p i₀ := fun t ht ↦
    (hk₀_max t ht).trans (Finset.mem_filter.mp hi₀_S).2
  have hstep_left : ∀ k, k + 1 ≤ i₀ → p k < p (k + 1) := by
    intro k hk
    obtain ⟨m, hm⟩ : ∃ m, i₀ = k + 1 + m := ⟨i₀ - (k + 1), by omega⟩
    induction m generalizing k with
    | zero =>
      rw [add_zero] at hm
      by_contra hle
      push Not at hle
      have hk_mem : k ∈ Finset.Icc 0 n := Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
      have hki : p i₀ ≤ p k := by rw [hm]; exact hle
      have hk_S : k ∈ S := Finset.mem_filter.mpr
        ⟨hk_mem, (Finset.mem_filter.mp hi₀_S).2.trans hki⟩
      have hmin := Finset.min'_le S k hk_S
      change i₀ ≤ k at hmin
      omega
    | succ m ih =>
      have hk1_lt : p (k + 1) < p (k + 2) := ih (k + 1) (by omega) (by omega)
      exact hinc_step k (by omega) hk1_lt.le
  have hstrict_left_lt : ∀ i j, i < j → j ≤ i₀ → p i < p j := by
    intro i j hij hj
    obtain ⟨m, hm⟩ : ∃ m, j = i + 1 + m := ⟨j - (i + 1), by omega⟩
    induction m generalizing j with
    | zero =>
      rw [add_zero] at hm
      subst hm
      exact hstep_left i hj
    | succ m ih =>
      have h1 : p i < p (i + 1 + m) := ih (i + 1 + m) (by omega) (by omega) (by omega)
      have h2 : p (i + 1 + m) < p (i + 1 + m + 1) := hstep_left (i + 1 + m) (by omega)
      rw [hm]
      exact h1.trans h2
  have hstep_right : ∀ k, i₀ + 1 ≤ k → k + 1 ≤ n → p (k + 1) < p k := by
    intro k hk1 hk2
    obtain ⟨m, hm⟩ : ∃ m, k = i₀ + 1 + m := ⟨k - (i₀ + 1), by omega⟩
    induction m generalizing k with
    | zero =>
      rw [add_zero] at hm
      subst hm
      have hmax_step : p (i₀ + 1) ≤ p i₀ :=
        hi₀_max (i₀ + 1) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
      exact hdec_step i₀ (by omega) hmax_step
    | succ m ih =>
      have hprev : p (i₀ + 1 + m + 1) < p (i₀ + 1 + m) :=
        ih (i₀ + 1 + m) (by omega) (by omega) (by omega)
      rw [hm]
      exact hdec_step (i₀ + 1 + m) (by omega) hprev.le
  have hstrict_right_lt : ∀ i j, i₀ + 1 ≤ i → i < j → j ≤ n → p j < p i := by
    intro i j hi1 hij hj
    obtain ⟨m, hm⟩ : ∃ m, j = i + 1 + m := ⟨j - (i + 1), by omega⟩
    induction m generalizing j with
    | zero =>
      rw [add_zero] at hm
      subst hm
      exact hstep_right i hi1 hj
    | succ m ih =>
      have h1 : p (i + 1 + m) < p i := ih (i + 1 + m) (by omega) (by omega) (by omega)
      have h2 : p (i + 1 + m + 1) < p (i + 1 + m) := hstep_right (i + 1 + m) (by omega) (by omega)
      rw [hm]
      exact h2.trans h1
  refine ⟨i₀, hi₀_le, hstrict_left_lt, ?_⟩
  intro i j hi0 hij hj
  refine ⟨?_, fun hi1 ↦ hstrict_right_lt i j hi1 hij hj⟩
  rintro ⟨rfl, rfl⟩
  exact hi₀_max (i₀ + 1) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hj⟩)

/-- **Mode location at or below half total mass**: when $2 \kappa'_1 < D V$ (so $1 < \alpha_1$)
and $\kappa'_0 < \kappa'_1$, the conditional PMF is strictly decreasing for all $i < n$ with
$1 \le i$ and $n - 1 \le 2 i$. In particular, for $2 \le n$, every maximizer $i^* \le n$
satisfies $2 i^* \le n$ (and at $n = 1$, $i^* = 0$ satisfies $2 i^* \le 1$). -/
theorem scaledLevelPMF_two_mode_le_half {κ' : Fin 2 → ℝ} {D V : ℝ}
    (hD : 0 < D) (hV : 0 < V) (hκ' : ∀ i, 0 < κ' i) (hκ_lt : κ' 0 < κ' 1)
    (hα1_gt : 2 * κ' 1 < D * V) {n : ℕ} :
    (∀ i < n, 1 ≤ i → n - 1 ≤ 2 * i →
      scaledLevelPMF κ' D V n ![i + 1, n - (i + 1)] <
        scaledLevelPMF κ' D V n ![i, n - i]) ∧
    (2 ≤ n → ∀ iStar ≤ n,
      (∀ j ≤ n, scaledLevelPMF κ' D V n ![j, n - j] ≤
        scaledLevelPMF κ' D V n ![iStar, n - iStar]) →
      2 * iStar ≤ n) := by
  have hk1_pos : 0 < κ' 1 := hκ' 1
  have hk0_pos : 0 < κ' 0 := hκ' 0
  have hdec : ∀ i < n, 1 ≤ i → n - 1 ≤ 2 * i →
      scaledLevelPMF κ' D V n ![i + 1, n - (i + 1)] <
        scaledLevelPMF κ' D V n ![i, n - i] := by
    intro i hin hi1 hhalf
    have hpi : 0 < scaledLevelPMF κ' D V n ![i, n - i] :=
      scaledLevelPMF_pos (by decide) hD hV hκ' (sum_fin2_sub_eq (by omega))
    have hrat := scaledLevelPMF_two_ratio hD hV hκ' (by omega : i + 1 ≤ n)
    set m : ℕ := n - 1 - i
    have hm_le : m ≤ i := by omega
    have hni : n - i = m + 1 := by omega
    have hrat_eq : scaledLevelPMF κ' D V n ![i + 1, n - (i + 1)] /
        scaledLevelPMF κ' D V n ![i, n - i] =
        (((m : ℝ) + 1) * (κ' 0 * (i : ℝ) + D * V / 2)) /
          (((i : ℝ) + 1) * (κ' 1 * (m : ℝ) + D * V / 2)) := by
      rw [hrat, hni, scaledAlpha_apply, scaledAlpha_apply]
      push_cast
      field_simp [(hκ' 0).ne', (hκ' 1).ne']
    have hden_pos : 0 < ((i : ℝ) + 1) * (κ' 1 * (m : ℝ) + D * V / 2) := by positivity
    have hm_real : (m : ℝ) ≤ (i : ℝ) := by exact_mod_cast hm_le
    have hdiff_pos :
        0 < ((i : ℝ) + 1) * (κ' 1 * (m : ℝ) + D * V / 2) -
          ((m : ℝ) + 1) * (κ' 0 * (i : ℝ) + D * V / 2) := by
      have hid :
          ((i : ℝ) + 1) * (κ' 1 * (m : ℝ) + D * V / 2) -
            ((m : ℝ) + 1) * (κ' 0 * (i : ℝ) + D * V / 2) =
          ((m : ℝ) + 1) * (κ' 1 - κ' 0) * (m : ℝ) +
            ((i : ℝ) - (m : ℝ)) * ((m : ℝ) * (κ' 1 - κ' 0) + (D * V / 2 - κ' 0)) := by ring
      rw [hid]
      by_cases hm0 : m = 0
      · rw [hm0, Nat.cast_zero, sub_zero, mul_zero, zero_add, zero_mul, zero_add]
        have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi1
        have hdv0 : 0 < D * V / 2 - κ' 0 := by linarith
        exact mul_pos hi_pos hdv0
      · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
        have hkdiff : 0 < κ' 1 - κ' 0 := sub_pos.mpr hκ_lt
        have h1 : 0 < ((m : ℝ) + 1) * (κ' 1 - κ' 0) * (m : ℝ) := by positivity
        have h2 : 0 ≤ ((i : ℝ) - (m : ℝ)) * ((m : ℝ) * (κ' 1 - κ' 0) + (D * V / 2 - κ' 0)) := by
          have him : 0 ≤ (i : ℝ) - (m : ℝ) := sub_nonneg.mpr hm_real
          have hdv0 : 0 < D * V / 2 - κ' 0 := by linarith
          positivity
        linarith
    have hlt1 : scaledLevelPMF κ' D V n ![i + 1, n - (i + 1)] /
        scaledLevelPMF κ' D V n ![i, n - i] < 1 := by
      rw [hrat_eq, div_lt_one hden_pos]
      linarith
    exact (div_lt_one hpi).mp hlt1
  refine ⟨hdec, ?_⟩
  intro hn2 iStar hiStar hmax
  by_contra hgt
  push Not at hgt
  have hlt := hdec (iStar - 1) (by omega) (by omega) (by omega)
  rw [show iStar - 1 + 1 = iStar by omega] at hlt
  have hle := hmax (iStar - 1) (by omega)
  linarith

/-- **Exact comparison between discrete step differences and the deterministic ODE drift**:
for $i + 1 \le n$, the relative step difference $\tilde{\pi}_{n,V}(i + 1, n - i - 1) /
\tilde{\pi}_{n,V}(i, n - i) - 1$ equals the volume-scaled first coordinate of `odeRHS` at
$(i, n - i)$ plus the explicit discrete boundary/shift terms, divided by the positive
denominator $\kappa'_1 (i + 1)(n - 1 - i + \alpha_1)$. -/
theorem scaledLevelPMF_two_ratio_sub_one_eq_odeRHS {κ' : Fin 2 → ℝ} {D V : ℝ}
    (hD : 0 < D) (hV : 0 < V) (hκ' : ∀ i, 0 < κ' i) {i n : ℕ} (hi : i + 1 ≤ n) :
    scaledLevelPMF κ' D V n ![i + 1, n - (i + 1)] /
        scaledLevelPMF κ' D V n ![i, n - i] - 1 =
      (V * (odeRHS (κ' 0 / V) (κ' 1 / V) (D * V) (D * V) D
          ((i : ℝ), ((n - i : ℕ) : ℝ))).1 +
        κ' 1 * (2 * (i : ℝ) + 1 - (n : ℝ)) + (D * V / 2) * ((n : ℝ) - 1 - 2 * V)) /
        (κ' 1 * ((i : ℝ) + 1) * (((n - 1 - i : ℕ) : ℝ) + scaledAlpha κ' D V 1)) := by
  have hrat := scaledLevelPMF_two_ratio hD hV hκ' hi
  have hk1_pos : 0 < κ' 1 := hκ' 1
  have hden_pos : 0 < κ' 1 * ((i : ℝ) + 1) * (((n - 1 - i : ℕ) : ℝ) + scaledAlpha κ' D V 1) :=
    mul_pos (mul_pos hk1_pos (by positivity))
      (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (scaledAlpha_pos (by decide) hD hV hκ' 1))
  have hi1_ne : (i : ℝ) + 1 ≠ 0 := by positivity
  have hm_ne : ((n - 1 - i : ℕ) : ℝ) + scaledAlpha κ' D V 1 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (scaledAlpha_pos (by decide) hD hV hκ' 1)).ne'
  have hni : ((n - i : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) := Nat.cast_sub (by omega)
  have hm : ((n - 1 - i : ℕ) : ℝ) = (n : ℝ) - 1 - (i : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    norm_num
  have hmul_lhs :
      (scaledLevelPMF κ' D V n ![i + 1, n - (i + 1)] /
          scaledLevelPMF κ' D V n ![i, n - i] - 1) *
        (κ' 1 * ((i : ℝ) + 1) * (((n - 1 - i : ℕ) : ℝ) + scaledAlpha κ' D V 1)) =
      κ' 0 * ((n - i : ℕ) : ℝ) * ((i : ℝ) + scaledAlpha κ' D V 0) -
        κ' 1 * ((i : ℝ) + 1) * (((n - 1 - i : ℕ) : ℝ) + scaledAlpha κ' D V 1) := by
    rw [hrat]
    field_simp [hk1_pos.ne', hi1_ne, hm_ne]
  have hmul_rhs :
      κ' 0 * ((n - i : ℕ) : ℝ) * ((i : ℝ) + scaledAlpha κ' D V 0) -
        κ' 1 * ((i : ℝ) + 1) * (((n - 1 - i : ℕ) : ℝ) + scaledAlpha κ' D V 1) =
      V * (odeRHS (κ' 0 / V) (κ' 1 / V) (D * V) (D * V) D
          ((i : ℝ), ((n - i : ℕ) : ℝ))).1 +
        κ' 1 * (2 * (i : ℝ) + 1 - (n : ℝ)) + (D * V / 2) * ((n : ℝ) - 1 - 2 * V) := by
    rw [odeRHS_fst, hni, hm, scaledAlpha_apply, scaledAlpha_apply]
    push_cast
    field_simp [hV.ne', (hκ' 0).ne', hk1_pos.ne']
    ring
  rw [eq_div_iff hden_pos.ne', hmul_lhs, hmul_rhs]

/-- Sign equivalence for `scaledLevelPMF_two_ratio_sub_one_eq_odeRHS`: the discrete step
difference $\tilde{\pi}_{n,V}(i + 1, n - i - 1) - \tilde{\pi}_{n,V}(i, n - i)$ has the exact
same sign (strictly positive, zero, or strictly negative) as the ODE drift plus discrete shift
numerator. -/
theorem scaledLevelPMF_two_sub_eq_odeRHS {κ' : Fin 2 → ℝ} {D V : ℝ}
    (hD : 0 < D) (hV : 0 < V) (hκ' : ∀ i, 0 < κ' i) {i n : ℕ} (hi : i + 1 ≤ n) :
    scaledLevelPMF κ' D V n ![i + 1, n - (i + 1)] -
        scaledLevelPMF κ' D V n ![i, n - i] =
      (scaledLevelPMF κ' D V n ![i, n - i] /
        (κ' 1 * ((i : ℝ) + 1) * (((n - 1 - i : ℕ) : ℝ) + scaledAlpha κ' D V 1))) *
        (V * (odeRHS (κ' 0 / V) (κ' 1 / V) (D * V) (D * V) D
            ((i : ℝ), ((n - i : ℕ) : ℝ))).1 +
          κ' 1 * (2 * (i : ℝ) + 1 - (n : ℝ)) + (D * V / 2) * ((n : ℝ) - 1 - 2 * V)) := by
  have hpi : 0 < scaledLevelPMF κ' D V n ![i, n - i] :=
    scaledLevelPMF_pos (by decide) hD hV hκ' (sum_fin2_sub_eq (by omega))
  have hrat := scaledLevelPMF_two_ratio_sub_one_eq_odeRHS hD hV hκ' hi
  have heq : scaledLevelPMF κ' D V n ![i + 1, n - (i + 1)] -
      scaledLevelPMF κ' D V n ![i, n - i] =
      scaledLevelPMF κ' D V n ![i, n - i] *
        (scaledLevelPMF κ' D V n ![i + 1, n - (i + 1)] /
          scaledLevelPMF κ' D V n ![i, n - i] - 1) := by
    field_simp [hpi.ne']
  rw [heq, hrat]
  ring

/-- **Poisson total-mass mode**: for $d = 2$ and $0 < D, V$, the stationary total-mass Poisson
distribution `tkPoissonLevel (scaledLam D V) D` (mean $2 V$) is strictly increasing up to
$\lfloor 2 V \rfloor_+$ (with equality at the top step when $2 V$ is a positive integer),
non-increasing from $\lfloor 2 V \rfloor_+$ onward, and achieves its global maximum at
$\lfloor 2 V \rfloor_+$. -/
theorem tkPoissonLevel_scaled_mode {D V : ℝ} (hD : 0 < D) (hV : 0 < V) :
    let ν := tkPoissonLevel (scaledLam (d := 2) D V) D
    (∀ n, n + 1 < ⌊2 * V⌋₊ → ν n < ν (n + 1)) ∧
    (∀ n, n + 1 ≤ ⌊2 * V⌋₊ → ν n ≤ ν (n + 1)) ∧
    (∀ n, ⌊2 * V⌋₊ ≤ n → ν (n + 1) ≤ ν n) ∧
    (∀ n, ⌊2 * V⌋₊ ≤ n → (n : ℝ) ≠ 2 * V → ν (n + 1) < ν n) ∧
    (∀ n : ℕ, ν n ≤ ν ⌊2 * V⌋₊) := by
  intro ν
  have hmean : (∑ i : Fin 2, scaledLam (d := 2) D V i) / D = 2 * V := by
    rw [Fin.sum_univ_two]
    simp only [scaledLam_apply]
    field_simp [hD.ne']
    ring
  have hν_eq : ∀ n, ν n = ProbabilityTheory.mmInfPoissonPMF (2 * V) n := fun n ↦ by
    dsimp [ν]
    rw [tkPoissonLevel_def, hmean]
  have hpos : ∀ n, 0 < ν n := fun n ↦ by
    rw [hν_eq]
    exact ProbabilityTheory.mmInfPoissonPMF_pos (by positivity) n
  have hrec : ∀ n, ((n + 1 : ℕ) : ℝ) * ν (n + 1) = (2 * V) * ν n := fun n ↦ by
    rw [hν_eq, hν_eq]
    exact ProbabilityTheory.mmInfPoissonPMF_succ_mul (by positivity) n
  have hstep_lt : ∀ n, ((n + 1 : ℕ) : ℝ) < 2 * V → ν n < ν (n + 1) := by
    intro n hn
    have hr := hrec n
    have hn_pos : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    have hmul : ((n + 1 : ℕ) : ℝ) * ν n < ((n + 1 : ℕ) : ℝ) * ν (n + 1) := by
      rw [hr]
      exact mul_lt_mul_of_pos_right hn (hpos n)
    exact lt_of_mul_lt_mul_left hmul hn_pos.le
  have hstep_le : ∀ n, ((n + 1 : ℕ) : ℝ) ≤ 2 * V → ν n ≤ ν (n + 1) := by
    intro n hn
    have hr := hrec n
    have hn_pos : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    have hmul : ((n + 1 : ℕ) : ℝ) * ν n ≤ ((n + 1 : ℕ) : ℝ) * ν (n + 1) := by
      rw [hr]
      exact mul_le_mul_of_nonneg_right hn (hpos n).le
    exact le_of_mul_le_mul_left hmul hn_pos
  have hdown_le : ∀ n, 2 * V ≤ ((n + 1 : ℕ) : ℝ) → ν (n + 1) ≤ ν n := by
    intro n hn
    have hr := hrec n
    have hn_pos : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    have hmul : ((n + 1 : ℕ) : ℝ) * ν (n + 1) ≤ ((n + 1 : ℕ) : ℝ) * ν n := by
      rw [hr]
      exact mul_le_mul_of_nonneg_right hn (hpos n).le
    exact le_of_mul_le_mul_left hmul hn_pos
  have hdown_lt : ∀ n, 2 * V < ((n + 1 : ℕ) : ℝ) → ν (n + 1) < ν n := by
    intro n hn
    have hr := hrec n
    have hn_pos : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    have hmul : ((n + 1 : ℕ) : ℝ) * ν (n + 1) < ((n + 1 : ℕ) : ℝ) * ν n := by
      rw [hr]
      exact mul_lt_mul_of_pos_right hn (hpos n)
    exact lt_of_mul_lt_mul_left hmul hn_pos.le
  have h1 : ∀ n, n + 1 < ⌊2 * V⌋₊ → ν n < ν (n + 1) := fun n hn ↦ by
    apply hstep_lt
    have hfl : ((⌊2 * V⌋₊ : ℕ) : ℝ) ≤ 2 * V := Nat.floor_le (by positivity)
    have hlt : ((n + 1 : ℕ) : ℝ) < (⌊2 * V⌋₊ : ℝ) := by exact_mod_cast hn
    linarith
  have h2 : ∀ n, n + 1 ≤ ⌊2 * V⌋₊ → ν n ≤ ν (n + 1) := fun n hn ↦ by
    apply hstep_le
    have hfl : ((⌊2 * V⌋₊ : ℕ) : ℝ) ≤ 2 * V := Nat.floor_le (by positivity)
    have hle : ((n + 1 : ℕ) : ℝ) ≤ (⌊2 * V⌋₊ : ℝ) := by exact_mod_cast hn
    linarith
  have h3 : ∀ n, ⌊2 * V⌋₊ ≤ n → ν (n + 1) ≤ ν n := fun n hn ↦ by
    apply hdown_le
    have hlt : 2 * V < (⌊2 * V⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (2 * V)
    have hle : (⌊2 * V⌋₊ : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) := by
      push_cast
      exact_mod_cast (by omega : ⌊2 * V⌋₊ + 1 ≤ n + 1)
    linarith
  have h4 : ∀ n, ⌊2 * V⌋₊ ≤ n → (n : ℝ) ≠ 2 * V → ν (n + 1) < ν n := fun n hn _ ↦ by
    apply hdown_lt
    have hlt : 2 * V < (⌊2 * V⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (2 * V)
    have hle : (⌊2 * V⌋₊ : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) := by
      push_cast
      exact_mod_cast (by omega : ⌊2 * V⌋₊ + 1 ≤ n + 1)
    linarith
  have h5 : ∀ n : ℕ, ν n ≤ ν ⌊2 * V⌋₊ := by
    intro n
    rcases le_or_gt n ⌊2 * V⌋₊ with hle | hgt
    · obtain ⟨m, hm⟩ : ∃ m, ⌊2 * V⌋₊ = n + m := ⟨⌊2 * V⌋₊ - n, by omega⟩
      induction m generalizing n with
      | zero => rw [hm, add_zero]
      | succ m ih =>
        have hstep := h2 n (by omega)
        have hrest := ih (n + 1) (by omega) (by omega)
        exact hstep.trans hrest
    · obtain ⟨m, rfl⟩ : ∃ m, n = ⌊2 * V⌋₊ + m := ⟨n - ⌊2 * V⌋₊, by omega⟩
      clear hgt
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep := h3 (⌊2 * V⌋₊ + m) (Nat.le_add_right _ _)
        rw [← add_assoc]
        exact hstep.trans ih
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **Threshold notation counterexamples (Section 3.2)**:
when $\kappa'_i \neq 1$, the Beta-binomial shape regime is governed by
$\alpha_i = D V / (2 \kappa'_i) \lessgtr 1$ rather than $D V \lessgtr 2$:
(a) at $D = 1, V = 3, \kappa' = (2, 2)$, one has $D V = 3 > 2$ yet
$\alpha_0 = \alpha_1 = 3 / 4 < 1$, and at $n = 2$ the PMF is strictly U-shaped
($\tilde{\pi}_{2,V}(1, 1) < \tilde{\pi}_{2,V}(0, 2)$ and
$\tilde{\pi}_{2,V}(1, 1) < \tilde{\pi}_{2,V}(2, 0)$);
(b) at $D = 1, V = 1, \kappa' = (1 / 4, 1 / 4)$, one has $D V = 1 < 2$ yet
$\alpha_0 = \alpha_1 = 2 > 1$, and at $n = 2$ the PMF is strictly unimodal
($\tilde{\pi}_{2,V}(0, 2) < \tilde{\pi}_{2,V}(1, 1)$ and $\tilde{\pi}_{2,V}(2, 0) <
\tilde{\pi}_{2,V}(1, 1)$). -/
theorem scaledAlpha_threshold_counterexamples :
    (let κ' : Fin 2 → ℝ := ![2, 2]
     let D : ℝ := 1
     let V : ℝ := 3
     2 < D * V ∧
       scaledAlpha κ' D V 0 < 1 ∧ scaledAlpha κ' D V 1 < 1 ∧
       scaledLevelPMF κ' D V 2 ![1, 1] < scaledLevelPMF κ' D V 2 ![0, 2] ∧
       scaledLevelPMF κ' D V 2 ![1, 1] < scaledLevelPMF κ' D V 2 ![2, 0]) ∧
    (let κ' : Fin 2 → ℝ := ![1 / 4, 1 / 4]
     let D : ℝ := 1
     let V : ℝ := 1
     D * V < 2 ∧
       1 < scaledAlpha κ' D V 0 ∧ 1 < scaledAlpha κ' D V 1 ∧
       scaledLevelPMF κ' D V 2 ![0, 2] < scaledLevelPMF κ' D V 2 ![1, 1] ∧
       scaledLevelPMF κ' D V 2 ![2, 0] < scaledLevelPMF κ' D V 2 ![1, 1]) := by
  have hsum20 : ∑ j : Fin 2, (![0, 2] : Fin 2 → ℕ) j = 2 := by rw [Fin.sum_univ_two]; decide
  have hsum11 : ∑ j : Fin 2, (![1, 1] : Fin 2 → ℕ) j = 2 := by rw [Fin.sum_univ_two]; decide
  constructor
  · intro κ' D V
    have hκ' : ∀ j : Fin 2, 0 < κ' j :=
      Fin.forall_fin_two.mpr ⟨by norm_num [κ'], by norm_num [κ']⟩
    have hα0 : scaledAlpha κ' D V 0 = 3 / 4 := by
      rw [scaledAlpha_apply]; norm_num [κ', D, V]
    have hα1 : scaledAlpha κ' D V 1 = 3 / 4 := by
      rw [scaledAlpha_apply]; norm_num [κ', D, V]
    have hr0 := scaledLevelPMF_two_ratio (by norm_num : (0 : ℝ) < D)
      (by norm_num : (0 : ℝ) < V) hκ' (i := 0) (n := 2) (by decide)
    have hr1 := scaledLevelPMF_two_ratio (by norm_num : (0 : ℝ) < D)
      (by norm_num : (0 : ℝ) < V) hκ' (i := 1) (n := 2) (by decide)
    have hr0_val : scaledLevelPMF κ' D V 2 ![1, 1] / scaledLevelPMF κ' D V 2 ![0, 2] = 6 / 7 := by
      simp only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
        hα0, hα1] at hr0
      rw [hr0]
      norm_num [κ']
    have hr1_val : scaledLevelPMF κ' D V 2 ![2, 0] / scaledLevelPMF κ' D V 2 ![1, 1] = 7 / 6 := by
      simp only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_zero, Nat.cast_one,
        hα0, hα1] at hr1
      rw [hr1]
      norm_num [κ']
    have hp0 : 0 < scaledLevelPMF κ' D V 2 ![0, 2] :=
      scaledLevelPMF_pos (by decide) (by norm_num) (by norm_num) hκ' hsum20
    have hp1 : 0 < scaledLevelPMF κ' D V 2 ![1, 1] :=
      scaledLevelPMF_pos (by decide) (by norm_num) (by norm_num) hκ' hsum11
    refine ⟨by norm_num [D, V], by linarith, by linarith,
      (div_lt_one hp0).mp (by rw [hr0_val]; norm_num),
      (one_lt_div hp1).mp (by rw [hr1_val]; norm_num)⟩
  · intro κ' D V
    have hκ' : ∀ j : Fin 2, 0 < κ' j :=
      Fin.forall_fin_two.mpr ⟨by norm_num [κ'], by norm_num [κ']⟩
    have hα0 : scaledAlpha κ' D V 0 = 2 := by
      rw [scaledAlpha_apply]; norm_num [κ', D, V]
    have hα1 : scaledAlpha κ' D V 1 = 2 := by
      rw [scaledAlpha_apply]; norm_num [κ', D, V]
    have hr0 := scaledLevelPMF_two_ratio (by norm_num : (0 : ℝ) < D)
      (by norm_num : (0 : ℝ) < V) hκ' (i := 0) (n := 2) (by decide)
    have hr1 := scaledLevelPMF_two_ratio (by norm_num : (0 : ℝ) < D)
      (by norm_num : (0 : ℝ) < V) hκ' (i := 1) (n := 2) (by decide)
    have hr0_val : scaledLevelPMF κ' D V 2 ![1, 1] / scaledLevelPMF κ' D V 2 ![0, 2] = 4 / 3 := by
      simp only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
        hα0, hα1] at hr0
      rw [hr0]
      norm_num [κ']
    have hr1_val : scaledLevelPMF κ' D V 2 ![2, 0] / scaledLevelPMF κ' D V 2 ![1, 1] = 3 / 4 := by
      simp only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_zero, Nat.cast_one,
        hα0, hα1] at hr1
      rw [hr1]
      norm_num [κ']
    have hp0 : 0 < scaledLevelPMF κ' D V 2 ![0, 2] :=
      scaledLevelPMF_pos (by decide) (by norm_num) (by norm_num) hκ' hsum20
    have hp1 : 0 < scaledLevelPMF κ' D V 2 ![1, 1] :=
      scaledLevelPMF_pos (by decide) (by norm_num) (by norm_num) hκ' hsum11
    refine ⟨by norm_num [D, V], by linarith, by linarith,
      (one_lt_div hp0).mp (by rw [hr0_val]; norm_num),
      (div_lt_one hp1).mp (by rw [hr1_val]; norm_num)⟩

end BoundaryAndRegimes

end Papers.arxiv_2311_17979

end


