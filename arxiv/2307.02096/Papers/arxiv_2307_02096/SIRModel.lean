module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Nagar, Mario Fernández-Pendás,
   Jesús María Sanz-Serna, Elena Akhmatskaya, "Adaptive multi-stage integration schemes for
   Hamiltonian Monte Carlo", arXiv:2307.02096 (v1), https://arxiv.org/abs/2307.02096v1, DOI:
   https://doi.org/10.1016/j.jcp.2024.112800. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_02096/README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact

/-!
# SIR Compartmental Model and MCMC Performance Metrics

Formalization of Section 5.2 (`sec:Metrics`) and Appendix D (`app:SIR`) of Nagar,
Fernández-Pendás, Sanz-Serna, and Akhmatskaya (*Adaptive multi-stage integration schemes for
Hamiltonian Monte Carlo*, `arXiv:2307.02096v1`), proved under standard Lean axioms:

1. **SIR Compartmental ODE System with Cumulative Incidence (`app:SIR`)**:
   The four-compartment ODE system `IsSIRSolution` for susceptibles $S(t)$, infectious
   individuals $I(t)$, recovered individuals $R(t)$, and cumulative incidence $C_I(t)$ with
   transmission rate $\beta$, recovery rate $\gamma$, and population scale $P$.
2. **Conservation Laws, Monotonicity, and Forward Positivity**:
   Exact total-population invariance $S(t) + I(t) + R(t) = P$, cumulative-incidence conservation
   $S(t) + C_I(t) = S(t_0) + C_I(t_0)$, monotonicity of $S$, $R$, and $C_I$ on $[t_0, \infty)$,
   and forward positivity/nonnegativity of $(S, I, R)$ from positive initial conditions via
   exponential integrating factors.
3. **Under-Reporting Incidence Adjustment and Bayesian Prior Log-Density (`app:SIR`)**:
   Daily new infections $C(t) = C_I(t) - C_I(t - 1)$, under-reporting correction
   $\tilde{C}(t) / \eta(t)$ for $\eta(t) \in (0, 1]$, and the joint Gaussian-exponential prior
   log-density with its upper bound.
4. **HMC Performance Metrics (`sec:Metrics`)**:
   Acceptance rate $\mathrm{AR} = N_{\mathrm{acc}} / N$, sample mean, standard error
   $\mathrm{SE} = \sqrt{\hat{\sigma}^2 / N}$, Monte Carlo standard error
   $\mathrm{MCSE} = \sqrt{\hat{\sigma}^2 / \mathrm{ESS}}$, the inequality
   $\mathrm{SE} \le \mathrm{MCSE}$ for $0 < \mathrm{ESS} \le N$, and monotonicity of
   $\mathrm{MCSE}^{-1}$ (including cost-normalized $\mathrm{MCSE}^{-1} / (k \bar{L})$) with
   respect to $\mathrm{ESS}$.
-/

public section

open Filter Set Topology
open scoped BigOperators

namespace Papers.arxiv_2307_02096

/-! ### 1. SIR Compartmental ODE System (`app:SIR`) -/

/-- A differentiable trajectory `(S, I, R, C_I)` satisfies the SIR compartmental ODE system with
cumulative incidence counter `C_I`, transmission rate `beta`, recovery rate `gamma`, and
population scale `P` (`app:SIR`, `eq:SIR_model`). -/
def IsSIRSolution (beta gamma P : ℝ) (S I R C_I : ℝ → ℝ) : Prop :=
  (∀ t, HasDerivAt S (-beta * S t * (I t / P)) t) ∧
  (∀ t, HasDerivAt I (beta * S t * (I t / P) - gamma * I t) t) ∧
  (∀ t, HasDerivAt R (gamma * I t) t) ∧
  (∀ t, HasDerivAt C_I (beta * S t * (I t / P)) t)

/-- Definitional unfolding of `IsSIRSolution`. -/
theorem isSIRSolution_def :
    IsSIRSolution = fun beta gamma P S I R C_I ↦
      (∀ t, HasDerivAt S (-beta * S t * (I t / P)) t) ∧
      (∀ t, HasDerivAt I (beta * S t * (I t / P) - gamma * I t) t) ∧
      (∀ t, HasDerivAt R (gamma * I t) t) ∧
      (∀ t, HasDerivAt C_I (beta * S t * (I t / P)) t) := by rfl

/-- Characterization of `IsSIRSolution`. -/
@[simp, grind =]
theorem isSIRSolution_iff (beta gamma P : ℝ) (S I R C_I : ℝ → ℝ) :
    IsSIRSolution beta gamma P S I R C_I ↔
      (∀ t, HasDerivAt S (-beta * S t * (I t / P)) t) ∧
      (∀ t, HasDerivAt I (beta * S t * (I t / P) - gamma * I t) t) ∧
      (∀ t, HasDerivAt R (gamma * I t) t) ∧
      (∀ t, HasDerivAt C_I (beta * S t * (I t / P)) t) := by rfl

theorem IsSIRSolution.hasDerivAt_S {beta gamma P : ℝ} {S I R C_I : ℝ → ℝ}
    (h : IsSIRSolution beta gamma P S I R C_I) (t : ℝ) :
    HasDerivAt S (-beta * S t * (I t / P)) t :=
  ((isSIRSolution_iff beta gamma P S I R C_I).mp h).1 t

theorem IsSIRSolution.hasDerivAt_I {beta gamma P : ℝ} {S I R C_I : ℝ → ℝ}
    (h : IsSIRSolution beta gamma P S I R C_I) (t : ℝ) :
    HasDerivAt I (beta * S t * (I t / P) - gamma * I t) t :=
  ((isSIRSolution_iff beta gamma P S I R C_I).mp h).2.1 t

theorem IsSIRSolution.hasDerivAt_R {beta gamma P : ℝ} {S I R C_I : ℝ → ℝ}
    (h : IsSIRSolution beta gamma P S I R C_I) (t : ℝ) :
    HasDerivAt R (gamma * I t) t :=
  ((isSIRSolution_iff beta gamma P S I R C_I).mp h).2.2.1 t

theorem IsSIRSolution.hasDerivAt_C_I {beta gamma P : ℝ} {S I R C_I : ℝ → ℝ}
    (h : IsSIRSolution beta gamma P S I R C_I) (t : ℝ) :
    HasDerivAt C_I (beta * S t * (I t / P)) t :=
  ((isSIRSolution_iff beta gamma P S I R C_I).mp h).2.2.2 t

theorem IsSIRSolution.differentiable_S {beta gamma P : ℝ} {S I R C_I : ℝ → ℝ}
    (h : IsSIRSolution beta gamma P S I R C_I) : Differentiable ℝ S :=
  fun t ↦ (h.hasDerivAt_S t).differentiableAt

theorem IsSIRSolution.differentiable_I {beta gamma P : ℝ} {S I R C_I : ℝ → ℝ}
    (h : IsSIRSolution beta gamma P S I R C_I) : Differentiable ℝ I :=
  fun t ↦ (h.hasDerivAt_I t).differentiableAt

theorem IsSIRSolution.differentiable_R {beta gamma P : ℝ} {S I R C_I : ℝ → ℝ}
    (h : IsSIRSolution beta gamma P S I R C_I) : Differentiable ℝ R :=
  fun t ↦ (h.hasDerivAt_R t).differentiableAt

theorem IsSIRSolution.differentiable_C_I {beta gamma P : ℝ} {S I R C_I : ℝ → ℝ}
    (h : IsSIRSolution beta gamma P S I R C_I) : Differentiable ℝ C_I :=
  fun t ↦ (h.hasDerivAt_C_I t).differentiableAt

theorem IsSIRSolution.continuous_S {beta gamma P : ℝ} {S I R C_I : ℝ → ℝ}
    (h : IsSIRSolution beta gamma P S I R C_I) : Continuous S :=
  h.differentiable_S.continuous

theorem IsSIRSolution.continuous_I {beta gamma P : ℝ} {S I R C_I : ℝ → ℝ}
    (h : IsSIRSolution beta gamma P S I R C_I) : Continuous I :=
  h.differentiable_I.continuous

theorem IsSIRSolution.continuous_R {beta gamma P : ℝ} {S I R C_I : ℝ → ℝ}
    (h : IsSIRSolution beta gamma P S I R C_I) : Continuous R :=
  h.differentiable_R.continuous

theorem IsSIRSolution.continuous_C_I {beta gamma P : ℝ} {S I R C_I : ℝ → ℝ}
    (h : IsSIRSolution beta gamma P S I R C_I) : Continuous C_I :=
  h.differentiable_C_I.continuous

/-! ### 2. Conservation Laws, Monotonicity, and Forward Positivity -/

private theorem hasDerivAt_total_pop {beta gamma P : ℝ} {S I R C_I : ℝ → ℝ}
    (h : IsSIRSolution beta gamma P S I R C_I) (t : ℝ) :
    HasDerivAt (fun s ↦ S s + I s + R s) 0 t := by
  have h1 := ((h.hasDerivAt_S t).add (h.hasDerivAt_I t)).add (h.hasDerivAt_R t)
  convert h1 using 1
  ring

/-- **Total Population Conservation (`app:SIR`)**: along any SIR solution with initial values
`S t₀ = P - I₀`, `I t₀ = I₀`, and `R t₀ = 0`, the total population `S t + I t + R t` equals
`P` for all `t : ℝ`. -/
theorem sir_total_population_const {beta gamma P t₀ I₀ : ℝ} {S I R C_I : ℝ → ℝ}
    (h : IsSIRSolution beta gamma P S I R C_I)
    (hS₀ : S t₀ = P - I₀) (hI₀ : I t₀ = I₀) (hR₀ : R t₀ = 0) (t : ℝ) :
    S t + I t + R t = P := by
  let N : ℝ → ℝ := fun s ↦ S s + I s + R s
  have hN : Differentiable ℝ N :=
    (h.differentiable_S.add h.differentiable_I).add h.differentiable_R
  have hN' : ∀ s, deriv N s = 0 := fun s ↦ (hasDerivAt_total_pop h s).deriv
  have hconst := is_const_of_deriv_eq_zero hN hN' t t₀
  dsimp [N] at hconst
  linarith

/-- **Susceptible plus Cumulative Incidence Conservation (`app:SIR`)**: along any SIR solution,
`S t + C_I t = S t₀ + C_I t₀` for all `t, t₀ : ℝ`. -/
theorem sir_susceptible_plus_cumIncidence_const {beta gamma P : ℝ} {S I R C_I : ℝ → ℝ}
    (h : IsSIRSolution beta gamma P S I R C_I) (t t₀ : ℝ) :
    S t + C_I t = S t₀ + C_I t₀ := by
  let M : ℝ → ℝ := fun s ↦ S s + C_I s
  have hM : Differentiable ℝ M := h.differentiable_S.add h.differentiable_C_I
  have hM' : ∀ s, deriv M s = 0 := by
    intro s
    have hd : HasDerivAt M 0 s := by
      convert (h.hasDerivAt_S s).add (h.hasDerivAt_C_I s) using 1
      ring
    exact hd.deriv
  exact is_const_of_deriv_eq_zero hM hM' t t₀

/-- Susceptibles `S` are nonincreasing on `[t₀, ∞)` whenever `0 ≤ beta`, `0 < P`, and `S, I`
remain nonnegative on `[t₀, ∞)`. -/
theorem sir_susceptible_antitone {beta gamma P t₀ : ℝ} {S I R C_I : ℝ → ℝ}
    (h : IsSIRSolution beta gamma P S I R C_I) (hbeta : 0 ≤ beta) (hP : 0 < P)
    (hS : ∀ t ∈ Ici t₀, 0 ≤ S t) (hI : ∀ t ∈ Ici t₀, 0 ≤ I t) :
    AntitoneOn S (Ici t₀) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici t₀) h.continuous_S.continuousOn
    h.differentiable_S.differentiableOn ?_
  intro t ht
  have ht₀ : t ∈ Ici t₀ := interior_subset ht
  rw [(h.hasDerivAt_S t).deriv]
  have hprod : 0 ≤ beta * S t * (I t / P) :=
    mul_nonneg (mul_nonneg hbeta (hS t ht₀)) (div_nonneg (hI t ht₀) hP.le)
  linarith

/-- Recovered individuals `R` are nondecreasing on `[t₀, ∞)` whenever `0 ≤ gamma` and `I`
remains nonnegative on `[t₀, ∞)`. -/
theorem sir_removed_monotone {beta gamma P t₀ : ℝ} {S I R C_I : ℝ → ℝ}
    (h : IsSIRSolution beta gamma P S I R C_I) (hgamma : 0 ≤ gamma)
    (hI : ∀ t ∈ Ici t₀, 0 ≤ I t) :
    MonotoneOn R (Ici t₀) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici t₀) h.continuous_R.continuousOn
    h.differentiable_R.differentiableOn ?_
  intro t ht
  rw [(h.hasDerivAt_R t).deriv]
  exact mul_nonneg hgamma (hI t (interior_subset ht))

/-- Cumulative incidence `C_I` is nondecreasing on `[t₀, ∞)` whenever `0 ≤ beta`, `0 < P`, and
`S, I` remain nonnegative on `[t₀, ∞)`. -/
theorem sir_cumIncidence_monotone {beta gamma P t₀ : ℝ} {S I R C_I : ℝ → ℝ}
    (h : IsSIRSolution beta gamma P S I R C_I) (hbeta : 0 ≤ beta) (hP : 0 < P)
    (hS : ∀ t ∈ Ici t₀, 0 ≤ S t) (hI : ∀ t ∈ Ici t₀, 0 ≤ I t) :
    MonotoneOn C_I (Ici t₀) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici t₀) h.continuous_C_I.continuousOn
    h.differentiable_C_I.differentiableOn ?_
  intro t ht
  have ht₀ : t ∈ Ici t₀ := interior_subset ht
  rw [(h.hasDerivAt_C_I t).deriv]
  exact mul_nonneg (mul_nonneg hbeta (hS t ht₀)) (div_nonneg (hI t ht₀) hP.le)

private theorem hasDerivAt_exp_shift (c t₀ t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (c * (s - t₀))) (Real.exp (c * (t - t₀)) * c) t := by
  have h1 : HasDerivAt (fun s ↦ c * (s - t₀)) (c * 1) t :=
    ((hasDerivAt_id t).sub_const t₀).const_mul c
  simpa [mul_one] using h1.exp

private theorem continuous_pos_of_nonneg_gronwall {u : ℝ → ℝ} {t₀ T : ℝ}
    (hu_cont : Continuous u) (hu₀ : 0 < u t₀)
    (hstep : ∀ tstar ∈ Icc t₀ T, (∀ t ∈ Icc t₀ tstar, 0 ≤ u t) → 0 < u tstar) :
    ∀ t ∈ Icc t₀ T, 0 < u t := by
  by_contra hall
  push Not at hall
  rcases hall with ⟨t₁, ht₁, hut₁⟩
  let Z : Set ℝ := {t ∈ Icc t₀ T | u t ≤ 0}
  have hZ_ne : Z.Nonempty := ⟨t₁, ht₁, hut₁⟩
  have hZ_closed : IsClosed Z :=
    isCompact_Icc.isClosed.inter (isClosed_le hu_cont continuous_const)
  have hZ_comp : IsCompact Z :=
    IsCompact.of_isClosed_subset isCompact_Icc hZ_closed (fun _ hx ↦ hx.1)
  have htstar_mem : sInf Z ∈ Z := hZ_comp.sInf_mem hZ_ne
  set tstar := sInf Z
  have htstar_Icc : tstar ∈ Icc t₀ T := htstar_mem.1
  have hutstar_le : u tstar ≤ 0 := htstar_mem.2
  have hu_nonneg_on : ∀ t ∈ Icc t₀ tstar, 0 ≤ u t := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with heq | hlt
    · rw [heq]
      by_contra hneg; push Not at hneg
      have ht₀_lt : t₀ < tstar :=
        lt_of_le_of_ne htstar_Icc.1 (fun h_eq ↦ by rw [h_eq] at hu₀; linarith)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hu_cont.continuousAt
        (-u tstar / 2) (by linarith)
      set s := max t₀ (tstar - δ / 2)
      have hs_lt : s < tstar := max_lt ht₀_lt (by linarith)
      have hs_Icc : s ∈ Icc t₀ T := ⟨le_max_left _ _, le_trans hs_lt.le htstar_Icc.2⟩
      have hdist : dist s tstar < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs_lt.le)]
        have : tstar - δ / 2 ≤ s := le_max_right _ _
        linarith
      have hus : u s ≤ 0 := by
        have := hδ hdist
        rw [Real.dist_eq, abs_lt] at this
        linarith
      exact not_lt_of_ge (csInf_le hZ_comp.bddBelow ⟨hs_Icc, hus⟩) hs_lt
    · by_contra hneg; push Not at hneg
      have ht_Icc : t ∈ Icc t₀ T := ⟨ht.1, le_trans ht.2 htstar_Icc.2⟩
      exact not_lt_of_ge (csInf_le hZ_comp.bddBelow ⟨ht_Icc, hneg.le⟩) hlt
  linarith [hstep tstar htstar_Icc hu_nonneg_on]

private theorem sir_susceptible_pos_of_pos {beta gamma P t₀ : ℝ} {S I R C_I : ℝ → ℝ}
    (h : IsSIRSolution beta gamma P S I R C_I) (hbeta : 0 ≤ beta) (hP : 0 < P)
    (hS₀ : 0 < S t₀) {T : ℝ} :
    ∀ t ∈ Icc t₀ T, 0 < S t := by
  refine continuous_pos_of_nonneg_gronwall h.continuous_S hS₀ ?_
  intro tstar htstar_Icc hS_nonneg_on
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn h.continuous_I.continuousOn
  set B := max B₀ 0
  set M := beta * B / P
  let f : ℝ → ℝ := fun t ↦ S t * Real.exp (M * (t - t₀))
  have hf_diff : Differentiable ℝ f :=
    h.differentiable_S.mul (fun t ↦ (hasDerivAt_exp_shift M t₀ t).differentiableAt)
  have hf_mono : MonotoneOn f (Icc t₀ tstar) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc t₀ tstar) hf_diff.continuous.continuousOn
      hf_diff.differentiableOn ?_
    intro t ht
    have ht_sub : t ∈ Icc t₀ tstar := interior_subset ht
    have ht_Icc : t ∈ Icc t₀ T := ⟨ht_sub.1, le_trans ht_sub.2 htstar_Icc.2⟩
    have hd : HasDerivAt f
        (S t * Real.exp (M * (t - t₀)) * (M - beta * (I t / P))) t := by
      convert (h.hasDerivAt_S t).mul (hasDerivAt_exp_shift M t₀ t) using 1
      ring
    rw [hd.deriv]
    have hIB : I t ≤ B := by
      have hnorm := hB₀ t ht_Icc
      rw [Real.norm_eq_abs] at hnorm
      exact le_trans (le_abs_self _) (le_trans hnorm (le_max_left _ _))
    have hM_ge : 0 ≤ M - beta * (I t / P) := by
      have hdiff : M - beta * (I t / P) = beta * (B - I t) / P := by
        dsimp [M]; ring
      rw [hdiff]
      exact div_nonneg (mul_nonneg hbeta (sub_nonneg.mpr hIB)) hP.le
    exact mul_nonneg (mul_nonneg (hS_nonneg_on t ht_sub) (Real.exp_pos _).le) hM_ge
  have hle : f t₀ ≤ f tstar := hf_mono ⟨le_rfl, htstar_Icc.1⟩ ⟨htstar_Icc.1, le_rfl⟩ htstar_Icc.1
  dsimp [f] at hle
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at hle
  exact pos_of_mul_pos_left (lt_of_lt_of_le hS₀ hle) (Real.exp_pos _).le

private theorem sir_infectious_pos_of_pos {beta gamma P t₀ : ℝ} {S I R C_I : ℝ → ℝ}
    (h : IsSIRSolution beta gamma P S I R C_I) (hbeta : 0 ≤ beta) (hP : 0 < P)
    (hS₀ : 0 < S t₀) (hI₀ : 0 < I t₀) {T : ℝ} :
    ∀ t ∈ Icc t₀ T, 0 < I t := by
  have hS_pos := sir_susceptible_pos_of_pos h hbeta hP hS₀ (T := T)
  refine continuous_pos_of_nonneg_gronwall h.continuous_I hI₀ ?_
  intro tstar htstar_Icc hI_nonneg_on
  let g : ℝ → ℝ := fun t ↦ I t * Real.exp (gamma * (t - t₀))
  have hg_diff : Differentiable ℝ g :=
    h.differentiable_I.mul (fun t ↦ (hasDerivAt_exp_shift gamma t₀ t).differentiableAt)
  have hg_mono : MonotoneOn g (Icc t₀ tstar) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc t₀ tstar) hg_diff.continuous.continuousOn
      hg_diff.differentiableOn ?_
    intro t ht
    have ht_sub : t ∈ Icc t₀ tstar := interior_subset ht
    have ht_Icc : t ∈ Icc t₀ T := ⟨ht_sub.1, le_trans ht_sub.2 htstar_Icc.2⟩
    have hd : HasDerivAt g
        ((beta * S t * (I t / P)) * Real.exp (gamma * (t - t₀))) t := by
      convert (h.hasDerivAt_I t).mul (hasDerivAt_exp_shift gamma t₀ t) using 1
      ring
    rw [hd.deriv]
    exact mul_nonneg (mul_nonneg (mul_nonneg hbeta (hS_pos t ht_Icc).le)
      (div_nonneg (hI_nonneg_on t ht_sub) hP.le)) (Real.exp_pos _).le
  have hle : g t₀ ≤ g tstar := hg_mono ⟨le_rfl, htstar_Icc.1⟩ ⟨htstar_Icc.1, le_rfl⟩ htstar_Icc.1
  dsimp [g] at hle
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at hle
  exact pos_of_mul_pos_left (lt_of_lt_of_le hI₀ hle) (Real.exp_pos _).le

/-- **Forward Positivity and Nonnegativity (`app:SIR`)**: for positive population scale `P > 0`,
nonnegative rates `beta, gamma ≥ 0`, and initial state `S t₀ > 0`, `I t₀ > 0`, `R t₀ ≥ 0`, every
SIR solution satisfies `0 < S t`, `0 < I t`, and `0 ≤ R t` for all `t ≥ t₀`. -/
theorem sir_nonneg_of_pos_params {beta gamma P t₀ : ℝ} {S I R C_I : ℝ → ℝ}
    (h : IsSIRSolution beta gamma P S I R C_I)
    (hP : 0 < P) (hbeta : 0 ≤ beta) (hgamma : 0 ≤ gamma)
    (hS₀ : 0 < S t₀) (hI₀ : 0 < I t₀) (hR₀ : 0 ≤ R t₀) :
    ∀ t ≥ t₀, 0 < S t ∧ 0 < I t ∧ 0 ≤ R t := by
  have hS_all : ∀ t ≥ t₀, 0 < S t := fun t ht ↦
    sir_susceptible_pos_of_pos h hbeta hP hS₀ t ⟨ht, le_rfl⟩
  have hI_all : ∀ t ≥ t₀, 0 < I t := fun t ht ↦
    sir_infectious_pos_of_pos h hbeta hP hS₀ hI₀ t ⟨ht, le_rfl⟩
  have hR_mono : MonotoneOn R (Ici t₀) :=
    sir_removed_monotone h hgamma (fun t ht ↦ (hI_all t ht).le)
  intro t ht
  exact ⟨hS_all t ht, hI_all t ht, le_trans hR₀ (hR_mono (mem_Ici.mpr le_rfl) ht ht)⟩

/-! ### 3. Under-Reporting Incidence Adjustment and Prior Log-Density (`app:SIR`) -/

/-- Under-reporting adjusted daily incidence `cTilde / eta` for observed daily cases `cTilde`
and reporting fraction `eta ∈ (0, 1]` (`app:SIR`). -/
noncomputable def trueDailyIncidence (cTilde eta : ℝ) : ℝ := cTilde / eta

/-- Definitional unfolding of `trueDailyIncidence`. -/
theorem trueDailyIncidence_def :
    trueDailyIncidence = fun cTilde eta ↦ cTilde / eta := by rfl

/-- Evaluation of `trueDailyIncidence`. -/
@[simp, grind =]
theorem trueDailyIncidence_apply (cTilde eta : ℝ) :
    trueDailyIncidence cTilde eta = cTilde / eta := by rfl

/-- Daily new infections `C(t) = C_I(t) - C_I(t - 1)` from cumulative incidence `C_I`
(`app:SIR`). -/
noncomputable def dailyNewInfections (C_I : ℝ → ℝ) (t : ℝ) : ℝ := C_I t - C_I (t - 1)

/-- Definitional unfolding of `dailyNewInfections`. -/
theorem dailyNewInfections_def :
    dailyNewInfections = fun C_I t ↦ C_I t - C_I (t - 1) := by rfl

/-- Evaluation of `dailyNewInfections`. -/
@[simp, grind =]
theorem dailyNewInfections_apply (C_I : ℝ → ℝ) (t : ℝ) :
    dailyNewInfections C_I t = C_I t - C_I (t - 1) := by rfl

/-- Daily new infections equal the daily drop in susceptibles `S (t - 1) - S t`. -/
theorem dailyNewInfections_eq_susceptible_drop {beta gamma P : ℝ} {S I R C_I : ℝ → ℝ}
    (h : IsSIRSolution beta gamma P S I R C_I) (t : ℝ) :
    dailyNewInfections C_I t = S (t - 1) - S t := by
  have hc := sir_susceptible_plus_cumIncidence_const h t (t - 1)
  rw [dailyNewInfections_apply]
  linarith

/-- Daily new infections `C_I t - C_I (t - 1)` are nonnegative whenever `t - 1 ≥ t₀` and
`(S, I)` remain nonnegative on `[t₀, ∞)`. -/
theorem dailyNewInfections_nonneg {beta gamma P t₀ : ℝ} {S I R C_I : ℝ → ℝ}
    (h : IsSIRSolution beta gamma P S I R C_I) (hbeta : 0 ≤ beta) (hP : 0 < P)
    (hS : ∀ s ∈ Ici t₀, 0 ≤ S s) (hI : ∀ s ∈ Ici t₀, 0 ≤ I s)
    {t : ℝ} (ht : t₀ ≤ t - 1) :
    0 ≤ dailyNewInfections C_I t := by
  have hmono := sir_cumIncidence_monotone h hbeta hP hS hI
  rw [dailyNewInfections_apply, sub_nonneg]
  exact hmono ht (le_trans ht (sub_le_self t zero_le_one)) (sub_le_self t zero_le_one)

/-- Under-reporting adjustment is nonnegative for `0 ≤ cTilde` and `0 < eta`. -/
theorem trueDailyIncidence_nonneg {cTilde eta : ℝ} (hc : 0 ≤ cTilde) (heta : 0 < eta) :
    0 ≤ trueDailyIncidence cTilde eta :=
  div_nonneg hc heta.le

/-- Under-reporting with `0 < eta ≤ 1` implies true daily incidence is at least observed
daily incidence `cTilde`. -/
theorem trueDailyIncidence_ge_reported {cTilde eta : ℝ} (hc : 0 ≤ cTilde)
    (heta_pos : 0 < eta) (heta_le : eta ≤ 1) :
    cTilde ≤ trueDailyIncidence cTilde eta := by
  rw [trueDailyIncidence_apply, le_div_iff₀ heta_pos]
  nlinarith

/-- Univariate normal log-density `log N(x | mu, sigma)`. -/
noncomputable def gaussianLogDensity (mu sigma x : ℝ) : ℝ :=
  -(1 / 2) * Real.log (2 * Real.pi) - Real.log sigma - (x - mu) ^ 2 / (2 * sigma ^ 2)

/-- Definitional unfolding of `gaussianLogDensity`. -/
theorem gaussianLogDensity_def :
    gaussianLogDensity = fun mu sigma x ↦
      -(1 / 2) * Real.log (2 * Real.pi) - Real.log sigma - (x - mu) ^ 2 / (2 * sigma ^ 2) := by
  rfl

/-- Evaluation of `gaussianLogDensity`. -/
@[simp, grind =]
theorem gaussianLogDensity_apply (mu sigma x : ℝ) :
    gaussianLogDensity mu sigma x =
      -(1 / 2) * Real.log (2 * Real.pi) - Real.log sigma - (x - mu) ^ 2 / (2 * sigma ^ 2) := by
  rfl

/-- Exponential prior log-density `log Exp(x | rate) = log rate - rate * x` (`app:SIR`). -/
noncomputable def expLogDensity (rate x : ℝ) : ℝ := Real.log rate - rate * x

/-- Definitional unfolding of `expLogDensity`. -/
theorem expLogDensity_def :
    expLogDensity = fun rate x ↦ Real.log rate - rate * x := by rfl

/-- Evaluation of `expLogDensity`. -/
@[simp, grind =]
theorem expLogDensity_apply (rate x : ℝ) :
    expLogDensity rate x = Real.log rate - rate * x := by rfl

/-- Joint Bayesian prior log-density for the SIR parameters `(beta, gamma, I₀, phi⁻¹)` with
independent Gaussian priors on `beta, gamma, I₀` and exponential prior on `phi⁻¹` (`app:SIR`). -/
noncomputable def sirPriorLogDensity (betaMu betaSigma gammaMu gammaSigma i0Mu i0Sigma invPhiRate
    beta gamma i0 invPhi : ℝ) : ℝ :=
  gaussianLogDensity betaMu betaSigma beta +
  gaussianLogDensity gammaMu gammaSigma gamma +
  gaussianLogDensity i0Mu i0Sigma i0 +
  expLogDensity invPhiRate invPhi

/-- Definitional unfolding of `sirPriorLogDensity`. -/
theorem sirPriorLogDensity_def :
    sirPriorLogDensity = fun betaMu betaSigma gammaMu gammaSigma i0Mu i0Sigma invPhiRate
        beta gamma i0 invPhi ↦
      gaussianLogDensity betaMu betaSigma beta +
      gaussianLogDensity gammaMu gammaSigma gamma +
      gaussianLogDensity i0Mu i0Sigma i0 +
      expLogDensity invPhiRate invPhi := by rfl

/-- Evaluation of `sirPriorLogDensity`. -/
@[simp, grind =]
theorem sirPriorLogDensity_apply (betaMu betaSigma gammaMu gammaSigma i0Mu i0Sigma invPhiRate
    beta gamma i0 invPhi : ℝ) :
    sirPriorLogDensity betaMu betaSigma gammaMu gammaSigma i0Mu i0Sigma invPhiRate
        beta gamma i0 invPhi =
      gaussianLogDensity betaMu betaSigma beta +
      gaussianLogDensity gammaMu gammaSigma gamma +
      gaussianLogDensity i0Mu i0Sigma i0 +
      expLogDensity invPhiRate invPhi := by rfl

/-- The Gaussian log-density is bounded above by its peak value at `x = mu`. -/
theorem gaussianLogDensity_le (mu sigma x : ℝ) :
    gaussianLogDensity mu sigma x ≤ -(1 / 2) * Real.log (2 * Real.pi) - Real.log sigma := by
  rw [gaussianLogDensity_apply]
  have hsq : 0 ≤ (x - mu) ^ 2 / (2 * sigma ^ 2) :=
    div_nonneg (sq_nonneg _) (by positivity)
  linarith

/-- Upper bound on the SIR prior log-density separating the normalizing constant from the
linear exponential penalty (`app:SIR`). -/
theorem sirPriorLogDensity_le (betaMu betaSigma gammaMu gammaSigma i0Mu i0Sigma invPhiRate
    beta gamma i0 invPhi : ℝ) :
    sirPriorLogDensity betaMu betaSigma gammaMu gammaSigma i0Mu i0Sigma invPhiRate
        beta gamma i0 invPhi ≤
      -(3 / 2) * Real.log (2 * Real.pi) - Real.log betaSigma - Real.log gammaSigma -
        Real.log i0Sigma + Real.log invPhiRate - invPhiRate * invPhi := by
  rw [sirPriorLogDensity_apply, expLogDensity_apply]
  have hb := gaussianLogDensity_le betaMu betaSigma beta
  have hg := gaussianLogDensity_le gammaMu gammaSigma gamma
  have hi := gaussianLogDensity_le i0Mu i0Sigma i0
  linarith

/-- Paper-parameterized SIR prior log-density (`app:SIR`) with `β ~ N(0.3, 0.1)`,
`γ ~ N(0.1, 0.015)`, `I₀ ~ N(21.88017, 7.29339)`, and `φ⁻¹ ~ Exp(0.1)`. -/
noncomputable def paperSIRPriorLogDensity (beta gamma i0 invPhi : ℝ) : ℝ :=
  sirPriorLogDensity 0.3 0.1 0.1 0.015 21.88017 7.29339 0.1 beta gamma i0 invPhi

/-- Definitional unfolding of `paperSIRPriorLogDensity`. -/
theorem paperSIRPriorLogDensity_def :
    paperSIRPriorLogDensity = fun beta gamma i0 invPhi ↦
      sirPriorLogDensity 0.3 0.1 0.1 0.015 21.88017 7.29339 0.1 beta gamma i0 invPhi := by rfl

/-- Evaluation of `paperSIRPriorLogDensity`. -/
@[simp, grind =]
theorem paperSIRPriorLogDensity_apply (beta gamma i0 invPhi : ℝ) :
    paperSIRPriorLogDensity beta gamma i0 invPhi =
      sirPriorLogDensity 0.3 0.1 0.1 0.015 21.88017 7.29339 0.1 beta gamma i0 invPhi := by rfl

/-! ### 4. MCMC Performance Metrics (`sec:Metrics`) -/

/-- Acceptance rate `AR = N_acc / N` of an MCMC simulation (`eq:ARcalculation`, `sec:Metrics`). -/
noncomputable def acceptanceRate (nAcc nTot : ℕ) : ℝ := (nAcc : ℝ) / (nTot : ℝ)

/-- Definitional unfolding of `acceptanceRate`. -/
theorem acceptanceRate_def :
    acceptanceRate = fun nAcc nTot : ℕ ↦ (nAcc : ℝ) / (nTot : ℝ) := by rfl

/-- Evaluation of `acceptanceRate`. -/
@[simp, grind =]
theorem acceptanceRate_apply (nAcc nTot : ℕ) :
    acceptanceRate nAcc nTot = (nAcc : ℝ) / (nTot : ℝ) := by rfl

/-- Acceptance rate is always nonnegative. -/
theorem acceptanceRate_nonneg (nAcc nTot : ℕ) : 0 ≤ acceptanceRate nAcc nTot := by
  rw [acceptanceRate_apply]
  positivity

/-- Acceptance rate is at most `1` whenever `nAcc ≤ nTot`. -/
theorem acceptanceRate_le_one {nAcc nTot : ℕ} (h : nAcc ≤ nTot) :
    acceptanceRate nAcc nTot ≤ 1 := by
  rw [acceptanceRate_apply]
  rcases Nat.eq_zero_or_pos nTot with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < (nTot : ℝ) := Nat.cast_pos.mpr hn
    rw [div_le_one hn_pos]
    exact Nat.cast_le.mpr h

/-- Empirical sample mean `(1 / N) ∑_{i=1}^N theta_i` of `N` Markov chain draws
(`sec:Metrics`). -/
noncomputable def sampleMean {N : ℕ} (theta : Fin N → ℝ) : ℝ := (∑ i : Fin N, theta i) / (N : ℝ)

/-- Definitional unfolding of `sampleMean`. -/
theorem sampleMean_def {N : ℕ} :
    (sampleMean (N := N)) = fun theta ↦ (∑ i : Fin N, theta i) / (N : ℝ) := by rfl

/-- Evaluation of `sampleMean`. -/
@[simp, grind =]
theorem sampleMean_apply {N : ℕ} (theta : Fin N → ℝ) :
    sampleMean theta = (∑ i : Fin N, theta i) / (N : ℝ) := by rfl

/-- Standard error `SE = √(σ̂² / N)` of the sample mean (`eq:StandardError`, `sec:Metrics`). -/
noncomputable def standardError (sigmaSq n : ℝ) : ℝ := Real.sqrt (sigmaSq / n)

/-- Definitional unfolding of `standardError`. -/
theorem standardError_def :
    standardError = fun sigmaSq n ↦ Real.sqrt (sigmaSq / n) := by rfl

/-- Evaluation of `standardError`. -/
@[simp, grind =]
theorem standardError_apply (sigmaSq n : ℝ) :
    standardError sigmaSq n = Real.sqrt (sigmaSq / n) := by rfl

/-- Monte Carlo standard error `MCSE = √(σ̂² / ESS)` (`eq:MCSE`, `sec:Metrics`). -/
noncomputable def mcse (sigmaSq ess : ℝ) : ℝ := Real.sqrt (sigmaSq / ess)

/-- Definitional unfolding of `mcse`. -/
theorem mcse_def :
    mcse = fun sigmaSq ess ↦ Real.sqrt (sigmaSq / ess) := by rfl

/-- Evaluation of `mcse`. -/
@[simp, grind =]
theorem mcse_apply (sigmaSq ess : ℝ) :
    mcse sigmaSq ess = Real.sqrt (sigmaSq / ess) := by rfl

/-- Standard error is always nonnegative. -/
theorem standardError_nonneg (sigmaSq n : ℝ) : 0 ≤ standardError sigmaSq n :=
  Real.sqrt_nonneg _

/-- Monte Carlo standard error is always nonnegative. -/
theorem mcse_nonneg (sigmaSq ess : ℝ) : 0 ≤ mcse sigmaSq ess :=
  Real.sqrt_nonneg _

/-- Monte Carlo standard error is strictly positive when `0 < sigmaSq` and `0 < ess`. -/
theorem mcse_pos {sigmaSq ess : ℝ} (hs : 0 < sigmaSq) (he : 0 < ess) :
    0 < mcse sigmaSq ess :=
  Real.sqrt_pos.mpr (div_pos hs he)

/-- When `ESS = N`, `MCSE` coincides with the i.i.d. `SE`. -/
theorem standardError_eq_mcse_self (sigmaSq n : ℝ) :
    standardError sigmaSq n = mcse sigmaSq n := by
  rw [standardError_apply, mcse_apply]

/-- **Standard Error vs. Monte Carlo Standard Error (`sec:Metrics`, `eq:StandardError`–`eq:MCSE`)**:
for nonnegative variance estimate `0 ≤ sigmaSq` and `0 < ess ≤ n`, the i.i.d. standard error is
bounded above by the Monte Carlo standard error: `SE ≤ MCSE`. -/
theorem standardError_le_mcse {sigmaSq ess n : ℝ} (hs : 0 ≤ sigmaSq)
    (hess : 0 < ess) (hle : ess ≤ n) :
    standardError sigmaSq n ≤ mcse sigmaSq ess := by
  rw [standardError_apply, mcse_apply]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hs hess hle)

/-- `MCSE` is antitone in the effective sample size `ESS` on `(0, ∞)`. -/
theorem mcse_anti_ess {sigmaSq ess₁ ess₂ : ℝ} (hs : 0 ≤ sigmaSq)
    (he₁ : 0 < ess₁) (hle : ess₁ ≤ ess₂) :
    mcse sigmaSq ess₂ ≤ mcse sigmaSq ess₁ := by
  rw [mcse_apply, mcse_apply]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hs he₁ hle)

/-- **Monotonicity of Inverse MCSE (`sec:Metrics`)**: for positive variance `0 < sigmaSq` and
`0 < ess₁ ≤ ess₂`, `(MCSE(ess₁))⁻¹ ≤ (MCSE(ess₂))⁻¹`, so larger `ESS` yields larger `MCSE⁻¹`. -/
theorem inv_mcse_mono_ess {sigmaSq ess₁ ess₂ : ℝ} (hs : 0 < sigmaSq)
    (he₁ : 0 < ess₁) (hle : ess₁ ≤ ess₂) :
    (mcse sigmaSq ess₁)⁻¹ ≤ (mcse sigmaSq ess₂)⁻¹ := by
  have he₂ : 0 < ess₂ := lt_of_lt_of_le he₁ hle
  have hpos₂ : 0 < mcse sigmaSq ess₂ := mcse_pos hs he₂
  have hle_mcse : mcse sigmaSq ess₂ ≤ mcse sigmaSq ess₁ := mcse_anti_ess hs.le he₁ hle
  exact (inv_le_inv₀ (mcse_pos hs he₁) hpos₂).mpr hle_mcse

/-- Gradient-evaluation normalized inverse MCSE `(MCSE)⁻¹ / (k * L̄)` (`sec:Metrics`). -/
noncomputable def normalizedInvMCSE (sigmaSq ess k lBar : ℝ) : ℝ :=
  (mcse sigmaSq ess)⁻¹ / (k * lBar)

/-- Definitional unfolding of `normalizedInvMCSE`. -/
theorem normalizedInvMCSE_def :
    normalizedInvMCSE = fun sigmaSq ess k lBar ↦ (mcse sigmaSq ess)⁻¹ / (k * lBar) := by rfl

/-- Evaluation of `normalizedInvMCSE`. -/
@[simp, grind =]
theorem normalizedInvMCSE_apply (sigmaSq ess k lBar : ℝ) :
    normalizedInvMCSE sigmaSq ess k lBar = (mcse sigmaSq ess)⁻¹ / (k * lBar) := by rfl

/-- Gradient-evaluation normalized inverse MCSE is monotone in `ESS` for positive stage count
`k > 0` and average trajectory length `lBar > 0`. -/
theorem normalizedInvMCSE_mono_ess {sigmaSq ess₁ ess₂ k lBar : ℝ} (hs : 0 < sigmaSq)
    (he₁ : 0 < ess₁) (hle : ess₁ ≤ ess₂) (hk : 0 < k) (hl : 0 < lBar) :
    normalizedInvMCSE sigmaSq ess₁ k lBar ≤ normalizedInvMCSE sigmaSq ess₂ k lBar := by
  rw [normalizedInvMCSE_apply, normalizedInvMCSE_apply]
  exact div_le_div_of_nonneg_right (inv_mcse_mono_ess hs he₁ hle) (mul_nonneg hk.le hl.le)

end Papers.arxiv_2307_02096
