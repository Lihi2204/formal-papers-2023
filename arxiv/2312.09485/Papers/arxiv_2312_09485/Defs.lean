module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Probabilistic
   degenerate Dowling polynomials associated with random variables", arXiv:2312.09485 (v1),
   https://arxiv.org/abs/2312.09485v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.DegenerateBell
public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import Mathlib.Probability.Moments.MGFAnalytic
public import TauCeti.Analysis.Analytic.TaylorSeries

import PaperLib.Probability.Moments.Cumulant
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Probabilistic Degenerate Whitney Numbers and Dowling Polynomials: Core Definitions and EGFs

Core definitions, algebraic basis identities, formal power-series generating functions, and
real-analytic exponential generating functions under standard Lean axioms for classical and
degenerate Whitney/$r$-Whitney numbers and Dowling/$r$-Dowling polynomials, probabilistic
degenerate Stirling numbers of the second kind, and probabilistic degenerate Whitney, $r$-Whitney,
Dowling, and $r$-Dowling families associated with a real random variable $Y$.

## Main declarations

- `Papers.arxiv_2312_09485.exists_hasSum_mgf_of_zero_mem_interior`,
  `Papers.arxiv_2312_09485.zero_mem_interior_integrableExpSet_of_exists_integrable`: MGF power
  series and interior domain equivalence near $0$.
- `Papers.arxiv_2312_09485.degRWhitney`, `Papers.arxiv_2312_09485.degWhitney`,
  `Papers.arxiv_2312_09485.rWhitney`, `Papers.arxiv_2312_09485.whitney`,
  `Papers.arxiv_2312_09485.degRDowling`, `Papers.arxiv_2312_09485.degDowling`,
  `Papers.arxiv_2312_09485.rDowling`, `Papers.arxiv_2312_09485.dowling`,
  `Papers.arxiv_2312_09485.degenerateDescFactorial_add_eq_sum_degRWhitney`,
  `Papers.arxiv_2312_09485.tendsto_degWhitney_zero`: classical and degenerate families, formal
  EGFs, falling-factorial basis expansions, and $\lambda \to 0$ limits.
- `Papers.arxiv_2312_09485.probDegExpSeries`,
  `Papers.arxiv_2312_09485.analyticAt_integral_degenerateExp`,
  `Papers.arxiv_2312_09485.taylorSeries_integral_degenerateExp`,
  `Papers.arxiv_2312_09485.taylorSeries_exp_comp`: formal degenerate-moment series, real
  analyticity and Taylor series of $t \mapsto \mathbb{E}[e_\lambda^Z(t)]$ at $0$, and formal
  exponential composition of Taylor series.
- `Papers.arxiv_2312_09485.probDegStirlingSecond`,
  `Papers.arxiv_2312_09485.eventually_hasSum_probDegStirlingSecond`,
  `Papers.arxiv_2312_09485.iidPartialSum`, `Papers.arxiv_2312_09485.fwdDiff`,
  `Papers.arxiv_2312_09485.iteratedFwdDiff`, `Papers.arxiv_2312_09485.probDegRWhitney`,
  `Papers.arxiv_2312_09485.probDegWhitney`, `Papers.arxiv_2312_09485.probDegRDowling`,
  `Papers.arxiv_2312_09485.probDegRDowlingPoly`, `Papers.arxiv_2312_09485.probDegDowling`,
  `Papers.arxiv_2312_09485.probDegDowlingPoly`, `Papers.arxiv_2312_09485.probDegDowlingNum`,
  `Papers.arxiv_2312_09485.eventually_hasSum_probDegDowling`,
  `Papers.arxiv_2312_09485.eventually_hasSum_probDegRDowling`: probabilistic degenerate families,
  operators, formal and convergent real-analytic EGFs, and $Y = 1$ specializations.

## Source correspondence

Source file: `main.tex` (`arXiv:2312.09485v1`):

- Section 1, Eqs. (0)–(4), (9)–(16), (23) (lines 66–178): `exists_hasSum_mgf_of_zero_mem_interior`,
  `zero_mem_interior_integrableExpSet_of_exists_integrable`, `whitney`, `rWhitney`, `dowling`,
  `rDowling`, `pow_eq_sum_whitney`, `degRWhitney`, `degWhitney`, `degRDowling`, `degDowling`,
  `degenerateDescFactorial_add_eq_sum_degRWhitney`, `tendsto_degWhitney_zero`,
  `probDegStirlingSecond`, `eventually_hasSum_probDegStirlingSecond`.
- Section 2, $S_k$, Eqs. (24), (26), (35), (37), (43), (56), (58) (lines 179–490): `iidPartialSum`,
  `fwdDiff`, `iteratedFwdDiff`, `probDegWhitney`, `probDegDowling`, `probDegDowlingPoly`,
  `probDegDowlingNum`, `probDegRWhitney`, `probDegRDowling`, `probDegRDowlingPoly`,
  `eventually_hasSum_probDegWhitney`, `eventually_hasSum_probDegDowling`,
  `eventually_hasSum_probDegRWhitney`, `eventually_hasSum_probDegRDowling`,
  `probDegWhitney_const_one`, `probDegDowling_const_one`, `probDegRWhitney_const_one`,
  `probDegRDowling_const_one`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Section 2 statement errata).
-/

@[expose] public section

open Filter Finset MeasureTheory Polynomial
open scoped Topology PowerSeries ProbabilityTheory

namespace Papers.arxiv_2312_09485

/-! ### Section 1: Moment-generating function condition near the origin -/

section MomentCondition
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Y : Ω → ℝ} {μ : Measure Ω}

/-- If $0 \in \mathrm{int}(\mathcal{D}_{Y,\mu})$, then on $(-r, r)$ for some $r > 0$ the MGF
expands as $\sum_{n=0}^{\infty} (\int \omega,\, Y(\omega)^n\, \mathrm{d}\mu) \frac{t^n}{n!}$. -/
theorem exists_hasSum_mgf_of_zero_mem_interior
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y μ)) :
    ∃ r > 0, ∀ t : ℝ, |t| < r →
      HasSum (fun n : ℕ ↦ (∫ ω, Y ω ^ n ∂μ) * (t ^ n / (n.factorial : ℝ)))
        (ProbabilityTheory.mgf Y μ t) := by
  obtain ⟨r, hp⟩ := ProbabilityTheory.hasFPowerSeriesAt_mgf hY
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Metric.eball_mem_nhds (0 : ℝ) hp.r_pos)
  refine ⟨ε, hε, fun t ht ↦ ?_⟩
  have hs := hp.hasSum (hball (by simpa [Metric.mem_ball, dist_zero_right] using ht))
  rw [zero_add] at hs; refine hs.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  simp only [zero_mul, Real.exp_zero, mul_one]; ring

/-- `tsum` corollary of `exists_hasSum_mgf_of_zero_mem_interior`. -/
private lemma exists_tsum_mgf_of_zero_mem_interior
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y μ)) :
    ∃ r > 0, ∀ t : ℝ, |t| < r →
      ProbabilityTheory.mgf Y μ t =
        ∑' n : ℕ, (∫ ω, Y ω ^ n ∂μ) * (t ^ n / (n.factorial : ℝ)) := by
  obtain ⟨r, hr, hsum⟩ := exists_hasSum_mgf_of_zero_mem_interior hY
  exact ⟨r, hr, fun t ht ↦ (hsum t ht).tsum_eq.symm⟩

/-- If $\omega \mapsto e^{t Y(\omega)}$ is $\mu$-integrable on $(-r, r)$ ($r > 0$), then
$0 \in \mathrm{int}(\mathcal{D}_{Y,\mu})$. -/
theorem zero_mem_interior_integrableExpSet_of_exists_integrable
    (h : ∃ r > 0, ∀ t : ℝ, |t| < r → Integrable (fun ω ↦ Real.exp (t * Y ω)) μ) :
    0 ∈ interior (ProbabilityTheory.integrableExpSet Y μ) := by
  obtain ⟨r, hr, hsub⟩ := h
  refine mem_interior.mpr ⟨Metric.ball 0 r, fun t ht ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self hr⟩
  simp only [ProbabilityTheory.integrableExpSet, Set.mem_ofPred_eq]
  exact hsub t (by simpa [Metric.mem_ball, dist_zero_right] using ht)
end MomentCondition

/-! ### Private formal power-series helpers -/

section FormalHelpers

private lemma coeff_pow_mul_eq_zero_of_lt {u : ℝ⟦X⟧} (hu : PowerSeries.constantCoeff u = 0)
    (g : ℝ⟦X⟧) {n k : ℕ} (h : n < k) : PowerSeries.coeff n (u ^ k * g) = 0 := by
  let v : ℝ⟦X⟧ := PowerSeries.mk fun j ↦ PowerSeries.coeff (j + 1) u
  have hv : u = PowerSeries.X * v := by
    ext j; cases j with
    | zero => simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hu
    | succ j => simp [v]
  have hmul : u ^ k * g = PowerSeries.X ^ k * (v ^ k * g) := by rw [hv, mul_pow, mul_assoc]
  rw [hmul, PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr h)]

private lemma coeff_pow_eq_zero_of_lt {u : ℝ⟦X⟧} (hu : PowerSeries.constantCoeff u = 0)
    {n k : ℕ} (h : n < k) : PowerSeries.coeff n (u ^ k) = 0 := by
  simpa using coeff_pow_mul_eq_zero_of_lt hu 1 h

private lemma mk_sum_eq_mul_subst_exp (m x : ℝ) {u : ℝ⟦X⟧} (hu : PowerSeries.constantCoeff u = 1)
    (g : ℝ⟦X⟧) :
    (PowerSeries.mk fun n ↦ (n.factorial : ℝ)⁻¹ *
      ∑ k ∈ Finset.range (n + 1),
        ((n.factorial : ℝ) *
          PowerSeries.coeff n (((k.factorial : ℝ)⁻¹) • ((m⁻¹ • (u - 1)) ^ k * g))) * x ^ k) =
      g * (PowerSeries.exp ℝ).subst (PowerSeries.C (x / m) * (u - 1)) := by
  let w : ℝ⟦X⟧ := m⁻¹ • (u - 1)
  let v : ℝ⟦X⟧ := PowerSeries.C (x / m) * (u - 1)
  have hw0 : PowerSeries.constantCoeff w = 0 := by simp [w, hu]
  have hv_sub : PowerSeries.HasSubst v :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [v, hu])
  have hvw : ∀ k : ℕ, v ^ k = PowerSeries.C (x ^ k) * w ^ k := fun k ↦ by
    have hv_eq : v = PowerSeries.C x * w := by
      simp only [v, w, PowerSeries.smul_eq_C_mul, ← mul_assoc, ← map_mul, div_eq_mul_inv]
    rw [hv_eq, mul_pow, ← map_pow]
  ext n
  have hsubst_coeff : ∀ b ≤ n, PowerSeries.coeff b ((PowerSeries.exp ℝ).subst v) =
      ∑ k ∈ Finset.range (n + 1),
        (k.factorial : ℝ)⁻¹ * x ^ k * PowerSeries.coeff b (w ^ k) := fun b hbn ↦ by
    rw [PowerSeries.coeff_subst' hv_sub]
    have hsupp : (fun k : ℕ ↦ PowerSeries.coeff k (PowerSeries.exp ℝ) •
        PowerSeries.coeff b (v ^ k)).support ⊆ (Finset.range (n + 1) : Set ℕ) := by
      intro k hk; rw [Function.mem_support] at hk; rw [Finset.mem_coe, Finset.mem_range]
      by_contra hnk; apply hk
      rw [hvw k, PowerSeries.coeff_C_mul, coeff_pow_eq_zero_of_lt hw0 (by omega : b < k),
        mul_zero, smul_zero]
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_eq_mul, PowerSeries.coeff_exp, eq_ratCast, hvw k, PowerSeries.coeff_C_mul]
    push_cast; ring
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  change (n.factorial : ℝ)⁻¹ *
      (∑ k ∈ Finset.range (n + 1),
        (n.factorial : ℝ) * PowerSeries.coeff n ((k.factorial : ℝ)⁻¹ • (w ^ k * g)) * x ^ k) =
    ∑ p ∈ antidiagonal n,
      PowerSeries.coeff p.1 g * PowerSeries.coeff p.2 ((PowerSeries.exp ℝ).subst v)
  have hanti : ∑ p ∈ antidiagonal n,
        PowerSeries.coeff p.1 g * PowerSeries.coeff p.2 ((PowerSeries.exp ℝ).subst v) =
      ∑ p ∈ antidiagonal n, PowerSeries.coeff p.1 g *
        ∑ k ∈ Finset.range (n + 1),
          (k.factorial : ℝ)⁻¹ * x ^ k * PowerSeries.coeff p.2 (w ^ k) :=
    Finset.sum_congr rfl fun p hp ↦ by
      rw [hsubst_coeff p.2 (mem_antidiagonal.mp hp ▸ Nat.le_add_left p.2 p.1)]
  rw [hanti, Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcauchy : ∑ p ∈ antidiagonal n,
        PowerSeries.coeff p.1 g *
          ((k.factorial : ℝ)⁻¹ * x ^ k * PowerSeries.coeff p.2 (w ^ k)) =
      (k.factorial : ℝ)⁻¹ * x ^ k * PowerSeries.coeff n (w ^ k * g) := by
    rw [mul_comm (w ^ k) g, PowerSeries.coeff_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcauchy, PowerSeries.coeff_smul, smul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

private lemma one_add_C_mul_X_mul_derivative_degExp (lam y : ℝ) :
    (1 + PowerSeries.C lam * PowerSeries.X) * d⁄dX (PowerSeries.degExp lam y) =
      PowerSeries.C y * PowerSeries.degExp lam y := by
  ext n; cases n with
  | zero =>
    rw [add_mul, one_mul, map_add, mul_comm (PowerSeries.C lam) PowerSeries.X, mul_assoc,
      PowerSeries.coeff_zero_X_mul, add_zero, PowerSeries.coeff_derivative,
      PowerSeries.coeff_degExp, PowerSeries.coeff_C_mul, PowerSeries.coeff_degExp]; simp
  | succ n =>
    rw [add_mul, one_mul, map_add, mul_comm (PowerSeries.C lam) PowerSeries.X, mul_assoc,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative,
      PowerSeries.coeff_derivative, PowerSeries.coeff_degExp, PowerSeries.coeff_degExp,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_degExp]
    simp only [Algebra.smul_def, eq_ratCast, Rat.cast_inv, Rat.cast_natCast,
      degenerateDescFactorial_succ]
    have hn1 : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [show n + 1 + 1 = (n + 1) + 1 from rfl, Nat.factorial_succ (n + 1)]
    push_cast; field_simp [hn1]; ring

private lemma eq_zero_of_one_add_C_mul_X_mul_eq_zero {lam : ℝ} {p : ℝ⟦X⟧}
    (h : (1 + PowerSeries.C lam * PowerSeries.X) * p = 0) : p = 0 := by
  ext n; induction n with
  | zero =>
    simpa [add_mul, mul_comm (PowerSeries.C lam) PowerSeries.X, mul_assoc] using
      congrArg (PowerSeries.coeff 0) h
  | succ n ih =>
    have hn := congrArg (PowerSeries.coeff (n + 1)) h
    rw [add_mul, one_mul, mul_comm (PowerSeries.C lam) PowerSeries.X, mul_assoc, map_add,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, ih, map_zero, mul_zero, add_zero]
      at hn
    exact hn

private lemma subst_binomialSeries_degExp_sub_one (lam m x : ℝ) :
    (PowerSeries.binomialSeries ℝ x).subst (PowerSeries.degExp lam m - 1) =
      PowerSeries.degExp lam (m * x) := by
  let u : ℝ⟦X⟧ := PowerSeries.degExp lam m - 1
  have hu : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [u])
  let g : ℝ⟦X⟧ := (PowerSeries.binomialSeries ℝ x).subst u
  have h1u : 1 + u = PowerSeries.degExp lam m := by simp [u]
  have hbin_sub : (1 + u) * (d⁄dX (PowerSeries.binomialSeries ℝ x)).subst u =
      PowerSeries.C x * g := by
    have hb := congrArg (fun p : ℝ⟦X⟧ ↦ p.subst u) (PowerSeries.derivative_binomialSeries x)
    rw [← PowerSeries.smul_eq_C_mul (PowerSeries.binomialSeries ℝ x) x, PowerSeries.subst_mul hu,
      PowerSeries.subst_add hu, PowerSeries.subst_X hu, ← PowerSeries.coe_substAlgHom hu, map_one,
      PowerSeries.coe_substAlgHom, PowerSeries.subst_smul hu, PowerSeries.smul_eq_C_mul] at hb
    exact hb
  have hg_ode_mul : PowerSeries.degExp lam m *
      ((1 + PowerSeries.C lam * PowerSeries.X) * d⁄dX g) =
      PowerSeries.degExp lam m * (PowerSeries.C (m * x) * g) := by
    have hdu : d⁄dX u = d⁄dX (PowerSeries.degExp lam m) := by simp [u]
    have hdg : d⁄dX g =
        (d⁄dX (PowerSeries.binomialSeries ℝ x)).subst u * d⁄dX (PowerSeries.degExp lam m) := by
      rw [PowerSeries.derivative_subst hu, hdu]
    calc PowerSeries.degExp lam m * ((1 + PowerSeries.C lam * PowerSeries.X) * d⁄dX g)
        = (1 + u) * ((1 + PowerSeries.C lam * PowerSeries.X) * d⁄dX g) := by rw [h1u]
      _ = ((1 + u) * (d⁄dX (PowerSeries.binomialSeries ℝ x)).subst u) *
            ((1 + PowerSeries.C lam * PowerSeries.X) * d⁄dX (PowerSeries.degExp lam m)) := by
          rw [hdg]; ring
      _ = (PowerSeries.C x * g) * (PowerSeries.C m * PowerSeries.degExp lam m) := by
          rw [hbin_sub, one_add_C_mul_X_mul_derivative_degExp]
      _ = PowerSeries.degExp lam m * (PowerSeries.C (m * x) * g) := by rw [map_mul]; ring
  have hg_ode : (1 + PowerSeries.C lam * PowerSeries.X) * d⁄dX g =
      PowerSeries.C (m * x) * g := by
    have hmul := congrArg (PowerSeries.degExp lam (-m) * ·) hg_ode_mul
    have hinv : PowerSeries.degExp lam (-m) * PowerSeries.degExp lam m = 1 := by
      rw [mul_comm, PowerSeries.degExp_mul_neg]
    simpa [← mul_assoc, hinv] using hmul
  let h : ℝ⟦X⟧ := g * PowerSeries.degExp lam (-(m * x))
  have hh_deriv_mul : (1 + PowerSeries.C lam * PowerSeries.X) * d⁄dX h = 0 := by
    calc (1 + PowerSeries.C lam * PowerSeries.X) * d⁄dX h
        = g * ((1 + PowerSeries.C lam * PowerSeries.X) *
              d⁄dX (PowerSeries.degExp lam (-(m * x)))) +
            PowerSeries.degExp lam (-(m * x)) *
              ((1 + PowerSeries.C lam * PowerSeries.X) * d⁄dX g) := by
          dsimp only [h]; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
      _ = g * (PowerSeries.C (-(m * x)) * PowerSeries.degExp lam (-(m * x))) +
            PowerSeries.degExp lam (-(m * x)) * (PowerSeries.C (m * x) * g) := by
          rw [one_add_C_mul_X_mul_derivative_degExp, hg_ode]
      _ = 0 := by rw [map_neg]; ring
  have hh_deriv : d⁄dX h = 0 := eq_zero_of_one_add_C_mul_X_mul_eq_zero hh_deriv_mul
  have hh_one : h = 1 := by
    refine PowerSeries.derivative.ext (by simp [hh_deriv]) ?_
    have h0 : MvPowerSeries.constantCoeff u = 0 := by
      rw [← PowerSeries.constantCoeff_eq]; simp [u]
    have hg0 : PowerSeries.constantCoeff g = 1 := by
      dsimp only [g]
      rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero h0,
        PowerSeries.binomialSeries_constantCoeff, map_one]
    simp [h, hg0]
  calc g = (g * PowerSeries.degExp lam (-(m * x))) * PowerSeries.degExp lam (m * x) := by
        rw [mul_assoc, ← PowerSeries.degExp_add, neg_add_cancel, PowerSeries.degExp_zero_right,
          mul_one]
    _ = PowerSeries.degExp lam (m * x) := by dsimp only [h] at hh_one; rw [hh_one, one_mul]
end FormalHelpers

/-! ### Section 1: Classical and degenerate Whitney numbers and Dowling polynomials -/

section ClassicalAndDegenerate

/-- Formal EGF of the degenerate $r$-Whitney numbers of the second kind. -/
noncomputable def degRWhitneySeries (m lam r : ℝ) (k : ℕ) : ℝ⟦X⟧ :=
  ((k.factorial : ℝ)⁻¹) • ((m⁻¹ • (PowerSeries.degExp lam m - 1)) ^ k * PowerSeries.degExp lam r)
/-- Unfolding identity for `degRWhitneySeries`. -/
theorem degRWhitneySeries_def (m lam r : ℝ) (k : ℕ) :
    degRWhitneySeries m lam r k = ((k.factorial : ℝ)⁻¹) •
      ((m⁻¹ • (PowerSeries.degExp lam m - 1)) ^ k * PowerSeries.degExp lam r) := rfl
/-- The degenerate $r$-Whitney number of the second kind $W_{m, \lambda}^{(r)}(n, k)$. -/
noncomputable def degRWhitney (m lam r : ℝ) (n k : ℕ) : ℝ :=
  (n.factorial : ℝ) * PowerSeries.coeff n (degRWhitneySeries m lam r k)
/-- Unfolding identity for `degRWhitney`. -/
theorem degRWhitney_def (m lam r : ℝ) (n k : ℕ) :
    degRWhitney m lam r n k =
      (n.factorial : ℝ) * PowerSeries.coeff n (degRWhitneySeries m lam r k) := rfl
/-- The degenerate Whitney number of the second kind $W_{m, \lambda}(n, k)$. -/
noncomputable def degWhitney (m lam : ℝ) (n k : ℕ) : ℝ := degRWhitney m lam 1 n k
/-- Unfolding identity for `degWhitney`. -/
theorem degWhitney_def (m lam : ℝ) (n k : ℕ) :
    degWhitney m lam n k = degRWhitney m lam 1 n k := rfl
/-- The classical $r$-Whitney number of the second kind $W_m^{(r)}(n, k) = W_{m, 0}^{(r)}(n, k)$. -/
noncomputable def rWhitney (m r : ℝ) (n k : ℕ) : ℝ := degRWhitney m 0 r n k
/-- Unfolding identity for `rWhitney`. -/
theorem rWhitney_def (m r : ℝ) (n k : ℕ) : rWhitney m r n k = degRWhitney m 0 r n k := rfl
/-- The classical Whitney number of the second kind $W_m(n, k) = W_{m, 0}(n, k)$. -/
noncomputable def whitney (m : ℝ) (n k : ℕ) : ℝ := degWhitney m 0 n k
/-- Unfolding identity for `whitney`. -/
theorem whitney_def (m : ℝ) (n k : ℕ) : whitney m n k = degWhitney m 0 n k := rfl
/-- The degenerate $r$-Dowling polynomial $D_{m, \lambda}^{(r)}(n, x)$. -/
noncomputable def degRDowling (m lam r : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), degRWhitney m lam r n k * x ^ k
/-- Unfolding identity for `degRDowling`. -/
theorem degRDowling_def (m lam r : ℝ) (n : ℕ) (x : ℝ) :
    degRDowling m lam r n x = ∑ k ∈ Finset.range (n + 1), degRWhitney m lam r n k * x ^ k := rfl
/-- The degenerate Dowling polynomial $D_{m, \lambda}(n, x) = D_{m, \lambda}^{(1)}(n, x)$. -/
noncomputable def degDowling (m lam : ℝ) (n : ℕ) (x : ℝ) : ℝ := degRDowling m lam 1 n x
/-- Unfolding identity for `degDowling`. -/
theorem degDowling_def (m lam : ℝ) (n : ℕ) (x : ℝ) :
    degDowling m lam n x = degRDowling m lam 1 n x := rfl
/-- The classical $r$-Dowling polynomial $D_m^{(r)}(n, x) = D_{m, 0}^{(r)}(n, x)$. -/
noncomputable def rDowling (m r : ℝ) (n : ℕ) (x : ℝ) : ℝ := degRDowling m 0 r n x
/-- Unfolding identity for `rDowling`. -/
theorem rDowling_def (m r : ℝ) (n : ℕ) (x : ℝ) : rDowling m r n x = degRDowling m 0 r n x := rfl
/-- The classical Dowling polynomial $D_m(n, x) = D_{m, 0}(n, x)$. -/
noncomputable def dowling (m : ℝ) (n : ℕ) (x : ℝ) : ℝ := degDowling m 0 n x
/-- Unfolding identity for `dowling`. -/
theorem dowling_def (m : ℝ) (n : ℕ) (x : ℝ) : dowling m n x = degDowling m 0 n x := rfl
/-- Formal EGF of the degenerate $r$-Dowling polynomials. -/
noncomputable def degRDowlingSeries (m lam r x : ℝ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (n.factorial : ℝ)⁻¹ * degRDowling m lam r n x
/-- Unfolding identity for `degRDowlingSeries`. -/
theorem degRDowlingSeries_def (m lam r x : ℝ) : degRDowlingSeries m lam r x =
    PowerSeries.mk fun n ↦ (n.factorial : ℝ)⁻¹ * degRDowling m lam r n x := rfl
/-- Formal EGF of the degenerate Dowling polynomials. -/
noncomputable def degDowlingSeries (m lam x : ℝ) : ℝ⟦X⟧ := degRDowlingSeries m lam 1 x
/-- Unfolding identity for `degDowlingSeries`. -/
theorem degDowlingSeries_def (m lam x : ℝ) :
    degDowlingSeries m lam x = degRDowlingSeries m lam 1 x := rfl

@[simp, grind =] theorem coeff_degRWhitneySeries (m lam r : ℝ) (k n : ℕ) :
    PowerSeries.coeff n (degRWhitneySeries m lam r k) =
      (n.factorial : ℝ)⁻¹ * degRWhitney m lam r n k := by
  rw [degRWhitney_def, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
/-- Formal EGF representation of `degRWhitneySeries`. -/
theorem degRWhitneySeries_eq_mk (m lam r : ℝ) (k : ℕ) : degRWhitneySeries m lam r k =
    PowerSeries.mk fun n ↦ (n.factorial : ℝ)⁻¹ * degRWhitney m lam r n k := by ext n; simp
/-- Formal EGF representation for `degWhitney` ($r = 1$). -/
theorem degRWhitneySeries_one_eq_mk (m lam : ℝ) (k : ℕ) : degRWhitneySeries m lam 1 k =
    PowerSeries.mk fun n ↦ (n.factorial : ℝ)⁻¹ * degWhitney m lam n k := by
  ext n; simp [degWhitney_def]
@[simp, grind =] theorem coeff_degRDowlingSeries (m lam r x : ℝ) (n : ℕ) :
    PowerSeries.coeff n (degRDowlingSeries m lam r x) =
      (n.factorial : ℝ)⁻¹ * degRDowling m lam r n x := PowerSeries.coeff_mk _ _
@[simp, grind =] theorem coeff_degDowlingSeries (m lam x : ℝ) (n : ℕ) :
    PowerSeries.coeff n (degDowlingSeries m lam x) =
      (n.factorial : ℝ)⁻¹ * degDowling m lam n x := by
  rw [degDowlingSeries_def, coeff_degRDowlingSeries, degDowling_def]
/-- Formal EGF representation of `degDowlingSeries`. -/
theorem degDowlingSeries_eq_mk (m lam x : ℝ) : degDowlingSeries m lam x =
    PowerSeries.mk fun n ↦ (n.factorial : ℝ)⁻¹ * degDowling m lam n x := by ext n; simp

/-- Upper-triangular vanishing: $W_{m, \lambda}^{(r)}(n, k) = 0$ for $n < k$. -/
theorem degRWhitney_eq_zero_of_lt (m lam r : ℝ) {n k : ℕ} (h : n < k) :
    degRWhitney m lam r n k = 0 := by
  have hu : PowerSeries.constantCoeff (m⁻¹ • (PowerSeries.degExp lam m - 1)) = 0 := by simp
  rw [degRWhitney_def, degRWhitneySeries_def, PowerSeries.coeff_smul,
    coeff_pow_mul_eq_zero_of_lt hu _ h, smul_zero, mul_zero]
/-- Upper-triangular vanishing: $W_{m, \lambda}(n, k) = 0$ for $n < k$. -/
theorem degWhitney_eq_zero_of_lt (m lam : ℝ) {n k : ℕ} (h : n < k) : degWhitney m lam n k = 0 :=
  degRWhitney_eq_zero_of_lt m lam 1 h
/-- Upper-triangular vanishing: $W_m^{(r)}(n, k) = 0$ for $n < k$. -/
theorem rWhitney_eq_zero_of_lt (m r : ℝ) {n k : ℕ} (h : n < k) : rWhitney m r n k = 0 :=
  degRWhitney_eq_zero_of_lt m 0 r h
/-- Upper-triangular vanishing: $W_m(n, k) = 0$ for $n < k$. -/
theorem whitney_eq_zero_of_lt (m : ℝ) {n k : ℕ} (h : n < k) : whitney m n k = 0 :=
  degWhitney_eq_zero_of_lt m 0 h

@[simp, grind =] theorem degRWhitney_zero_right (m lam r : ℝ) (n : ℕ) :
    degRWhitney m lam r n 0 = degenerateDescFactorial lam r n := by
  rw [degRWhitney_def, degRWhitneySeries_def, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
    one_mul, one_smul, PowerSeries.coeff_degExp, Algebra.smul_def, eq_ratCast, Rat.cast_inv,
    Rat.cast_natCast]
  exact mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) _
@[simp, grind =] theorem degWhitney_zero_right (m lam : ℝ) (n : ℕ) :
    degWhitney m lam n 0 = degenerateDescFactorial lam 1 n := degRWhitney_zero_right m lam 1 n
/-- Base evaluation $W_{m, \lambda}^{(r)}(0, 0) = 1$. -/
theorem degRWhitney_zero_zero (m lam r : ℝ) : degRWhitney m lam r 0 0 = 1 := by simp
/-- Base evaluation $W_{m, \lambda}(0, 0) = 1$. -/
theorem degWhitney_zero_zero (m lam : ℝ) : degWhitney m lam 0 0 = 1 := by simp
@[simp, grind =] theorem degRDowling_zero (m lam r x : ℝ) : degRDowling m lam r 0 x = 1 := by
  simp [degRDowling_def]
@[simp, grind =] theorem degDowling_zero (m lam x : ℝ) : degDowling m lam 0 x = 1 := by
  simp [degDowling_def]

/-- Closed-form formal EGF for `degRDowling`. -/
theorem degRDowlingSeries_eq_mul_subst_exp (m lam r x : ℝ) : degRDowlingSeries m lam r x =
    PowerSeries.degExp lam r *
      (PowerSeries.exp ℝ).subst (PowerSeries.C (x / m) * (PowerSeries.degExp lam m - 1)) := by
  simpa [degRDowlingSeries_def, degRDowling_def, degRWhitney_def, degRWhitneySeries_def] using
    mk_sum_eq_mul_subst_exp m x (PowerSeries.constantCoeff_degExp lam m) (PowerSeries.degExp lam r)
/-- Closed-form formal EGF for `degDowling`. -/
theorem degDowlingSeries_eq_mul_subst_exp (m lam x : ℝ) : degDowlingSeries m lam x =
    PowerSeries.degExp lam 1 *
      (PowerSeries.exp ℝ).subst (PowerSeries.C (x / m) * (PowerSeries.degExp lam m - 1)) :=
  degRDowlingSeries_eq_mul_subst_exp m lam 1 x

/-- Falling-factorial basis expansion of $(m x + r)_{n, \lambda}$ in terms of `degRWhitney`
($m \neq 0$). -/
theorem degenerateDescFactorial_add_eq_sum_degRWhitney {m : ℝ} (hm : m ≠ 0) (lam r x : ℝ)
    (n : ℕ) : degenerateDescFactorial lam (m * x + r) n =
      ∑ k ∈ Finset.range (n + 1),
        degRWhitney m lam r n k * m ^ k * (descPochhammer ℝ k).eval x := by
  let u : ℝ⟦X⟧ := PowerSeries.degExp lam m - 1
  have hu0 : PowerSeries.constantCoeff u = 0 := by simp [u]
  have hu : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' hu0
  have hprod : PowerSeries.degExp lam (m * x + r) =
      (PowerSeries.binomialSeries ℝ x).subst u * PowerSeries.degExp lam r := by
    rw [PowerSeries.degExp_add, ← subst_binomialSeries_degExp_sub_one lam m x]
  have hu_pow : ∀ k : ℕ, u ^ k * PowerSeries.degExp lam r =
      (m ^ k * (k.factorial : ℝ)) • degRWhitneySeries m lam r k := fun k ↦ by
    have h1 : u = PowerSeries.C m * (m⁻¹ • u) := by
      rw [← PowerSeries.smul_eq_C_mul, smul_smul, mul_inv_cancel₀ hm, one_smul]
    have h2 : u ^ k = (m ^ k) • (m⁻¹ • u) ^ k := by
      calc u ^ k = (PowerSeries.C m * (m⁻¹ • u)) ^ k := congrArg (· ^ k) h1
        _ = PowerSeries.C (m ^ k) * (m⁻¹ • u) ^ k := by rw [mul_pow, ← map_pow]
        _ = (m ^ k) • (m⁻¹ • u) ^ k := (PowerSeries.smul_eq_C_mul _ _).symm
    have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [degRWhitneySeries_def, smul_smul, mul_assoc, mul_inv_cancel₀ hk0, mul_one, ← smul_mul_assoc]
    exact congrArg (· * PowerSeries.degExp lam r) h2
  have hsub_coeff : ∀ j ≤ n, PowerSeries.coeff j ((PowerSeries.binomialSeries ℝ x).subst u) =
      ∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff k (PowerSeries.binomialSeries ℝ x) * PowerSeries.coeff j (u ^ k) :=
    fun j hjn ↦ by
      rw [PowerSeries.coeff_subst' hu]
      have hsupp : (fun k : ℕ ↦ PowerSeries.coeff k (PowerSeries.binomialSeries ℝ x) •
          PowerSeries.coeff j (u ^ k)).support ⊆ (Finset.range (n + 1) : Set ℕ) := by
        intro k hk; rw [Function.mem_support] at hk; rw [Finset.mem_coe, Finset.mem_range]
        by_contra hnk; exact hk (by simp [coeff_pow_eq_zero_of_lt hu0 (by omega : j < k)])
      rw [finsum_eq_sum_of_support_subset _ hsupp]
      exact Finset.sum_congr rfl fun _ _ ↦ smul_eq_mul _ _
  have hc : (n.factorial : ℝ) * PowerSeries.coeff n (PowerSeries.degExp lam (m * x + r)) =
      (n.factorial : ℝ) * PowerSeries.coeff n
        ((PowerSeries.binomialSeries ℝ x).subst u * PowerSeries.degExp lam r) :=
    congrArg (fun p : ℝ⟦X⟧ ↦ (n.factorial : ℝ) * PowerSeries.coeff n p) hprod
  have hlhs : (n.factorial : ℝ) * PowerSeries.coeff n (PowerSeries.degExp lam (m * x + r)) =
      degenerateDescFactorial lam (m * x + r) n := by
    rw [PowerSeries.coeff_degExp, Algebra.smul_def, eq_ratCast, Rat.cast_inv, Rat.cast_natCast,
      mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  rw [hlhs, PowerSeries.coeff_mul] at hc
  have hanti : ∑ p ∈ antidiagonal n,
        PowerSeries.coeff p.1 ((PowerSeries.binomialSeries ℝ x).subst u) *
          PowerSeries.coeff p.2 (PowerSeries.degExp lam r) =
      ∑ p ∈ antidiagonal n,
        (∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff k (PowerSeries.binomialSeries ℝ x) * PowerSeries.coeff p.1 (u ^ k)) *
          PowerSeries.coeff p.2 (PowerSeries.degExp lam r) :=
    Finset.sum_congr rfl fun p hp ↦ by
      rw [hsub_coeff p.1 (mem_antidiagonal.mp hp ▸ Nat.le_add_right p.1 p.2)]
  rw [hanti] at hc; simp_rw [Finset.sum_mul] at hc; rw [Finset.sum_comm, Finset.mul_sum] at hc
  refine hc.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  have hcauchy : ∑ p ∈ antidiagonal n,
        PowerSeries.coeff k (PowerSeries.binomialSeries ℝ x) * PowerSeries.coeff p.1 (u ^ k) *
          PowerSeries.coeff p.2 (PowerSeries.degExp lam r) =
      PowerSeries.coeff k (PowerSeries.binomialSeries ℝ x) *
        PowerSeries.coeff n (u ^ k * PowerSeries.degExp lam r) := by
    rw [PowerSeries.coeff_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcauchy, PowerSeries.coeff_binomialSeries_eq_descPochhammer, eq_ratCast, hu_pow k,
    PowerSeries.coeff_smul, coeff_degRWhitneySeries, smul_eq_mul]
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  push_cast; field_simp [hk0, hn0]

/-- Falling-factorial basis expansion of $(m x + 1)_{n, \lambda}$ in terms of `degWhitney`. -/
theorem degenerateDescFactorial_mul_add_one_eq_sum_degWhitney {m : ℝ} (hm : m ≠ 0) (lam x : ℝ)
    (n : ℕ) : degenerateDescFactorial lam (m * x + 1) n =
      ∑ k ∈ Finset.range (n + 1), degWhitney m lam n k * m ^ k * (descPochhammer ℝ k).eval x := by
  simpa [degWhitney_def] using degenerateDescFactorial_add_eq_sum_degRWhitney hm lam 1 x n
/-- Classical falling-factorial basis expansion of $(m x + r)^n$ in terms of `rWhitney`. -/
theorem add_pow_eq_sum_rWhitney {m : ℝ} (hm : m ≠ 0) (r x : ℝ) (n : ℕ) : (m * x + r) ^ n =
    ∑ k ∈ Finset.range (n + 1), rWhitney m r n k * m ^ k * (descPochhammer ℝ k).eval x := by
  simpa [rWhitney_def] using degenerateDescFactorial_add_eq_sum_degRWhitney hm 0 r x n
/-- Classical falling-factorial basis expansion of $(m x + 1)^n$ in terms of `whitney`. -/
theorem mul_add_one_pow_eq_sum_whitney {m : ℝ} (hm : m ≠ 0) (x : ℝ) (n : ℕ) : (m * x + 1) ^ n =
    ∑ k ∈ Finset.range (n + 1), whitney m n k * m ^ k * (descPochhammer ℝ k).eval x := by
  simpa [whitney_def, degWhitney_def] using
    degenerateDescFactorial_add_eq_sum_degRWhitney hm 0 1 x n
/-- Classical Dowling-lattice power identity $x^n = \sum_{k=0}^{n} W_m(n, k)\, m^k
(\frac{x - 1}{m})^{\underline{k}}$ ($m \neq 0$). -/
theorem pow_eq_sum_whitney {m : ℝ} (hm : m ≠ 0) (x : ℝ) (n : ℕ) : x ^ n =
    ∑ k ∈ Finset.range (n + 1),
      whitney m n k * m ^ k * (descPochhammer ℝ k).eval ((x - 1) / m) := by
  have hx : m * ((x - 1) / m) + 1 = x := by rw [mul_div_cancel₀ (x - 1) hm, sub_add_cancel]
  simpa [hx] using mul_add_one_pow_eq_sum_whitney hm ((x - 1) / m) n

private lemma continuous_degenerateDescFactorial_left (y : ℝ) (n : ℕ) :
    Continuous fun lam : ℝ ↦ degenerateDescFactorial lam y n := by
  induction n with
  | zero => simp [continuous_const]
  | succ n ih =>
    simp_rw [degenerateDescFactorial_succ]
    exact ih.mul (continuous_const.sub (continuous_const.mul continuous_id))
private lemma continuous_coeff_degExp (y : ℝ) (j : ℕ) :
    Continuous fun lam : ℝ ↦ PowerSeries.coeff j (PowerSeries.degExp lam y) := by
  simp_rw [PowerSeries.coeff_degExp, Algebra.smul_def]
  exact continuous_const.mul (continuous_degenerateDescFactorial_left y j)
private lemma continuous_coeff_mul {A B : ℝ → ℝ⟦X⟧}
    (hA : ∀ j : ℕ, Continuous fun lam ↦ PowerSeries.coeff j (A lam))
    (hB : ∀ j : ℕ, Continuous fun lam ↦ PowerSeries.coeff j (B lam)) (n : ℕ) :
    Continuous fun lam ↦ PowerSeries.coeff n (A lam * B lam) := by
  simp_rw [PowerSeries.coeff_mul]; exact continuous_finsetSum _ fun p _ ↦ (hA p.1).mul (hB p.2)
private lemma continuous_coeff_pow {A : ℝ → ℝ⟦X⟧}
    (hA : ∀ j : ℕ, Continuous fun lam ↦ PowerSeries.coeff j (A lam)) (k : ℕ) :
    ∀ n : ℕ, Continuous fun lam ↦ PowerSeries.coeff n (A lam ^ k) := by
  induction k with
  | zero => intro n; simp_rw [pow_zero, PowerSeries.coeff_one]; exact continuous_const
  | succ k ih => intro n; simp_rw [pow_succ]; exact continuous_coeff_mul ih hA n

/-- Continuity of $\lambda \mapsto W_{m, \lambda}^{(r)}(n, k)$ on $\mathbb{R}$. -/
theorem continuous_degRWhitney (m r : ℝ) (n k : ℕ) :
    Continuous fun lam : ℝ ↦ degRWhitney m lam r n k := by
  simp_rw [degRWhitney_def, degRWhitneySeries_def, PowerSeries.coeff_smul, smul_eq_mul]
  refine continuous_const.mul (continuous_const.mul ?_)
  refine continuous_coeff_mul (continuous_coeff_pow (fun j ↦ ?_) k) (continuous_coeff_degExp r) n
  simp_rw [PowerSeries.coeff_smul, smul_eq_mul, map_sub, PowerSeries.coeff_one]
  exact continuous_const.mul ((continuous_coeff_degExp m j).sub continuous_const)
/-- Continuity of $\lambda \mapsto W_{m, \lambda}(n, k)$ on $\mathbb{R}$. -/
theorem continuous_degWhitney (m : ℝ) (n k : ℕ) :
    Continuous fun lam : ℝ ↦ degWhitney m lam n k := continuous_degRWhitney m 1 n k
/-- Classical limit $\lim_{\lambda \to 0} W_{m, \lambda}^{(r)}(n, k) = W_m^{(r)}(n, k)$. -/
theorem tendsto_degRWhitney_zero (m r : ℝ) (n k : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degRWhitney m lam r n k) (𝓝 0) (𝓝 (rWhitney m r n k)) := by
  rw [rWhitney_def]; exact (continuous_degRWhitney m r n k).tendsto 0
/-- Classical limit $\lim_{\lambda \to 0} W_{m, \lambda}(n, k) = W_m(n, k)$. -/
theorem tendsto_degWhitney_zero (m : ℝ) (n k : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degWhitney m lam n k) (𝓝 0) (𝓝 (whitney m n k)) := by
  rw [whitney_def]; exact (continuous_degWhitney m n k).tendsto 0
/-- Continuity of $\lambda \mapsto D_{m, \lambda}^{(r)}(n, x)$ on $\mathbb{R}$. -/
theorem continuous_degRDowling (m r : ℝ) (n : ℕ) (x : ℝ) :
    Continuous fun lam : ℝ ↦ degRDowling m lam r n x := by
  simp_rw [degRDowling_def]
  exact continuous_finsetSum _ fun k _ ↦ (continuous_degRWhitney m r n k).mul continuous_const
/-- Classical limit $\lim_{\lambda \to 0} D_{m, \lambda}^{(r)}(n, x) = D_m^{(r)}(n, x)$. -/
theorem tendsto_degRDowling_zero (m r : ℝ) (n : ℕ) (x : ℝ) :
    Filter.Tendsto (fun lam : ℝ ↦ degRDowling m lam r n x) (𝓝 0) (𝓝 (rDowling m r n x)) := by
  rw [rDowling_def]; exact (continuous_degRDowling m r n x).tendsto 0
/-- Classical limit $\lim_{\lambda \to 0} D_{m, \lambda}(n, x) = D_m(n, x)$. -/
theorem tendsto_degDowling_zero (m : ℝ) (n : ℕ) (x : ℝ) :
    Filter.Tendsto (fun lam : ℝ ↦ degDowling m lam n x) (𝓝 0) (𝓝 (dowling m n x)) :=
  tendsto_degRDowling_zero m 1 n x
end ClassicalAndDegenerate

/-! ### Analytic degenerate exponential expectation and Taylor series bridge -/

section AnalyticBridge
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Formal degenerate-moment exponential series of $Y$ with respect to $\mu$. -/
noncomputable def probDegExpSeries (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) : ℝ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (n.factorial : ℝ)⁻¹ * ∫ ω, degenerateDescFactorial lam (m * Y ω) n ∂μ
/-- Unfolding identity for `probDegExpSeries`. -/
theorem probDegExpSeries_def (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) :
    probDegExpSeries m lam Y μ = PowerSeries.mk fun n ↦
      (n.factorial : ℝ)⁻¹ * ∫ ω, degenerateDescFactorial lam (m * Y ω) n ∂μ := rfl
@[simp, grind =] theorem coeff_probDegExpSeries (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) :
    PowerSeries.coeff n (probDegExpSeries m lam Y μ) =
      (n.factorial : ℝ)⁻¹ * ∫ ω, degenerateDescFactorial lam (m * Y ω) n ∂μ :=
  PowerSeries.coeff_mk _ _
@[simp] theorem constantCoeff_probDegExpSeries (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] : PowerSeries.constantCoeff (probDegExpSeries m lam Y μ) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_probDegExpSeries]; simp
/-- On a probability space, `probDegExpSeries` on a constant $c$ equals `degExp lam (m * c)`. -/
theorem probDegExpSeries_const (m lam c : ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    probDegExpSeries m lam (fun _ ↦ c) μ = PowerSeries.degExp lam (m * c) := by
  ext n; simp [Algebra.smul_def]
/-- Scaling identity $e_{\lambda}^{m Y}(X) = e_{\lambda / m}^{Y}(m X)$ ($m \neq 0$). -/
theorem probDegExpSeries_eq_rescale {m : ℝ} (hm : m ≠ 0) (lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) :
    probDegExpSeries m lam Y μ = PowerSeries.rescale m (probDegExpSeries 1 (lam / m) Y μ) := by
  ext n; rw [coeff_probDegExpSeries, PowerSeries.coeff_rescale, coeff_probDegExpSeries]
  have hpt : (fun ω ↦ degenerateDescFactorial lam (m * Y ω) n) =
      fun ω ↦ m ^ n * degenerateDescFactorial (lam / m) (1 * Y ω) n := by
    funext ω; rw [one_mul, pow_mul_degenerateDescFactorial, mul_div_cancel₀ lam hm]
  rw [hpt, integral_const_mul]; ring
/-- Pointwise scaling identity $e_\lambda^{m y}(t) = e_{\lambda / m}^y(m t)$ ($m \neq 0$). -/
theorem degenerateExp_mul_left {m : ℝ} (hm : m ≠ 0) (lam y t : ℝ) :
    Real.degenerateExp lam (m * y) t = Real.degenerateExp (lam / m) y (m * t) := by
  by_cases hlam : lam = 0
  · subst hlam; simp only [zero_div, Real.degenerateExp_zero_left]; congr 1; ring
  · rw [Real.degenerateExp_of_ne_zero hlam, Real.degenerateExp_of_ne_zero (div_ne_zero hlam hm)]
    have h1 : 1 + (lam / m) * (m * t) = 1 + lam * t := by field_simp [hm]
    have h2 : y / (lam / m) = (m * y) / lam := by field_simp [hm]
    rw [h1, h2]
/-- When $0 \in \mathrm{int}(\mathcal{D}_{Z,\mu})$, every $(Z(\omega))_{n, \lambda}$ is integrable.
-/
theorem integrable_degenerateDescFactorial_of_zero_mem_interior {Z : Ω → ℝ} {μ : Measure Ω}
    (hZ : 0 ∈ interior (ProbabilityTheory.integrableExpSet Z μ)) (lam : ℝ) (n : ℕ) :
    Integrable (fun ω ↦ degenerateDescFactorial lam (Z ω) n) μ := by
  have heq : (fun ω ↦ degenerateDescFactorial lam (Z ω) n) =
      fun ω ↦ ∑ l ∈ Finset.range (n + 1), degenerateStirlingFirst lam n l * Z ω ^ l := by
    funext ω; exact degenerateDescFactorial_eq_sum_degenerateStirlingFirst lam (Z ω) n
  rw [heq]; exact integrable_finsetSum _ fun l _ ↦
    (ProbabilityTheory.integrable_pow_of_zero_mem_interior_integrableExpSet hZ l).const_mul _

private noncomputable def degLogFun (lam t : ℝ) : ℝ :=
  if lam = 0 then t else Real.log (1 + lam * t) / lam
private lemma degLogFun_zero_left : degLogFun 0 = id := by funext t; simp [degLogFun]
private lemma degLogFun_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) :
    degLogFun lam = fun t : ℝ ↦ Real.log (1 + lam * t) / lam := by funext t; simp [degLogFun, hlam]
private lemma degLogFun_zero (lam : ℝ) : degLogFun lam 0 = 0 := by
  by_cases h : lam = 0 <;> simp [degLogFun, h]
private lemma analyticAt_degLogFun (lam : ℝ) : AnalyticAt ℝ (degLogFun lam) 0 := by
  by_cases hlam : lam = 0
  · subst hlam; rw [degLogFun_zero_left]; exact analyticAt_id
  · rw [degLogFun_of_ne_zero hlam]
    have hlin : AnalyticAt ℝ (fun t : ℝ ↦ 1 + lam * t) 0 := by fun_prop
    have hmul : AnalyticAt ℝ ((fun t : ℝ ↦ Real.log (1 + lam * t)) * fun _ : ℝ ↦ lam⁻¹) 0 :=
      (hlin.log (by norm_num)).mul analyticAt_const
    have hfn : ((fun t : ℝ ↦ Real.log (1 + lam * t)) * fun _ : ℝ ↦ lam⁻¹) =
        fun t : ℝ ↦ Real.log (1 + lam * t) / lam := by
      funext t; simp [Pi.mul_apply, div_eq_mul_inv]
    rwa [hfn] at hmul
private lemma continuousOn_degLogFun (lam : ℝ) :
    ContinuousOn (degLogFun lam) {t : ℝ | 0 < 1 + lam * t} := by
  by_cases hlam : lam = 0
  · subst hlam; rw [degLogFun_zero_left]; exact continuousOn_id
  · rw [degLogFun_of_ne_zero hlam]
    refine (ContinuousOn.log ?_ fun t ht ↦ ne_of_gt ht).div_const lam
    exact continuousOn_const.add (continuousOn_const.mul continuousOn_id)
private lemma degenerateExp_eq_exp_degLogFun {lam : ℝ} (z : ℝ) {t : ℝ}
    (hpos : 0 < 1 + lam * t) : Real.degenerateExp lam z t = Real.exp (degLogFun lam t * z) := by
  by_cases hlam : lam = 0
  · subst hlam; simp [degLogFun, mul_comm]
  · rw [Real.degenerateExp_of_ne_zero hlam, Real.rpow_def_of_pos hpos]
    simp only [degLogFun, hlam, ↓reduceIte]; congr 1; ring
private lemma hasDerivAt_degLogFun {lam t : ℝ} (hpos : 0 < 1 + lam * t) :
    HasDerivAt (degLogFun lam) ((1 + lam * t)⁻¹) t := by
  by_cases hlam : lam = 0
  · subst hlam; rw [degLogFun_zero_left, zero_mul, add_zero, inv_one]; exact hasDerivAt_id t
  · rw [degLogFun_of_ne_zero hlam]
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + lam * s) lam t := by
      simpa using ((hasDerivAt_id t).const_mul lam).const_add 1
    exact ((hlin.log hpos.ne').div_const lam).congr_deriv (by field_simp [hlam, hpos.ne'])
private lemma hasDerivAt_inv_one_add_mul_pow {lam t : ℝ} (hpos : 0 < 1 + lam * t) (r : ℕ) :
    HasDerivAt (fun s : ℝ ↦ ((1 + lam * s)⁻¹) ^ r)
      (-(r : ℝ) * lam * ((1 + lam * t)⁻¹) ^ (r + 1)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 + lam * s) lam t := by
    simpa using ((hasDerivAt_id t).const_mul lam).const_add 1
  have hinv : HasDerivAt (fun s : ℝ ↦ (1 + lam * s)⁻¹) (-lam * ((1 + lam * t)⁻¹) ^ 2) t :=
    (hlin.inv hpos.ne').congr_deriv (by field_simp [hpos.ne'])
  induction r with
  | zero =>
    have h0 : -((0 : ℕ) : ℝ) * lam * ((1 + lam * t)⁻¹) ^ (0 + 1) = 0 := by simp
    have hfn : (fun s : ℝ ↦ ((1 + lam * s)⁻¹) ^ 0) = fun _ : ℝ ↦ (1 : ℝ) := by funext s; simp
    rw [h0, hfn]; exact hasDerivAt_const t (1 : ℝ)
  | succ r ih =>
    have hmul := ih.mul hinv
    have hfn : (fun s : ℝ ↦ ((1 + lam * s)⁻¹) ^ r) * (fun s : ℝ ↦ (1 + lam * s)⁻¹) =
        fun s : ℝ ↦ ((1 + lam * s)⁻¹) ^ (r + 1) := by funext s; simp only [Pi.mul_apply, pow_succ]
    rw [hfn] at hmul; exact hmul.congr_deriv (by push_cast; ring)

/-- If $0 \in \mathrm{int}(\mathcal{D}_{Z,\mu})$, then $t \mapsto \int \omega,\,
e_\lambda^{Z(\omega)}(t)\, \mathrm{d}\mu$ is real analytic at $t = 0$. -/
theorem analyticAt_integral_degenerateExp {Z : Ω → ℝ} {μ : Measure Ω}
    (hZ : 0 ∈ interior (ProbabilityTheory.integrableExpSet Z μ)) (lam : ℝ) :
    AnalyticAt ℝ (fun t ↦ ∫ ω, Real.degenerateExp lam (Z ω) t ∂μ) 0 := by
  have hmgf : AnalyticAt ℝ (ProbabilityTheory.mgf Z μ) (degLogFun lam 0) := by
    simpa [degLogFun_zero] using ProbabilityTheory.analyticAt_mgf hZ
  have hopen : IsOpen {t : ℝ | 0 < 1 + lam * t} :=
    isOpen_lt continuous_const (by fun_prop : Continuous fun t : ℝ ↦ 1 + lam * t)
  refine (hmgf.comp (analyticAt_degLogFun lam)).congr ?_
  filter_upwards [hopen.mem_nhds (by norm_num : (0 : ℝ) < 1 + lam * 0)] with t ht
  rw [Function.comp_apply, ProbabilityTheory.mgf]
  congr 1 with ω; exact (degenerateExp_eq_exp_degLogFun (Z ω) ht).symm
/-- Scaled version of `analyticAt_integral_degenerateExp` for $m Y(\omega)$. -/
theorem analyticAt_integral_degenerateExp_mul {Y : Ω → ℝ} {μ : Measure Ω}
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y μ)) (m lam : ℝ) :
    AnalyticAt ℝ (fun t ↦ ∫ ω, Real.degenerateExp lam (m * Y ω) t ∂μ) 0 :=
  analyticAt_integral_degenerateExp
    (ProbabilityTheory.zero_mem_interior_integrableExpSet_const_mul hY m) lam
/-- For all $\lambda, r \in \mathbb{R}$, $t \mapsto e_\lambda^r(t)$ is real analytic at $0$. -/
theorem analyticAt_degenerateExp (lam r : ℝ) : AnalyticAt ℝ (Real.degenerateExp lam r) 0 := by
  have h0 : (0 : ℝ) ∈ interior
      (ProbabilityTheory.integrableExpSet (fun _ : Unit ↦ r) (Measure.dirac ())) := by
    simp [ProbabilityTheory.integrableExpSet]
  have ha := analyticAt_integral_degenerateExp h0 lam
  have hfn : (fun t ↦ ∫ _ : Unit, Real.degenerateExp lam r t ∂Measure.dirac ()) =
      Real.degenerateExp lam r := by funext t; rw [integral_dirac]
  rwa [hfn] at ha

/-- If $0 \in \mathrm{int}(\mathcal{D}_{Z,\mu})$, then the Taylor series at $0$ of
$t \mapsto \int \omega,\, e_\lambda^{Z(\omega)}(t)\, \mathrm{d}\mu$ equals
`probDegExpSeries 1 lam Z μ`. -/
theorem taylorSeries_integral_degenerateExp {Z : Ω → ℝ} {μ : Measure Ω}
    (hZ : 0 ∈ interior (ProbabilityTheory.integrableExpSet Z μ)) (lam : ℝ) :
    TauCeti.taylorSeries (fun t ↦ ∫ ω, Real.degenerateExp lam (Z ω) t ∂μ) 0 =
      probDegExpSeries 1 lam Z μ := by
  let V : Set ℝ := {t : ℝ | 0 < 1 + lam * t}
  let U : Set ℝ := V ∩ (degLogFun lam) ⁻¹' interior (ProbabilityTheory.integrableExpSet Z μ)
  have hV_open : IsOpen V :=
    isOpen_lt continuous_const (by fun_prop : Continuous fun t : ℝ ↦ 1 + lam * t)
  have hU_open : IsOpen U :=
    (continuousOn_degLogFun lam).isOpen_inter_preimage hV_open isOpen_interior
  have h0U : (0 : ℝ) ∈ U := ⟨by simp [V], by simpa [degLogFun_zero] using hZ⟩
  let B : ℕ → ℝ → ℝ := fun r t ↦
    ∫ ω, degenerateDescFactorial lam (Z ω) r * Real.exp (degLogFun lam t * Z ω) ∂μ
  let A : ℕ → ℝ → ℝ := fun r t ↦ ((1 + lam * t)⁻¹) ^ r * B r t
  have hint_pow : ∀ (s : ℝ), s ∈ U → ∀ l : ℕ,
      Integrable (fun ω ↦ Z ω ^ l * Real.exp (degLogFun lam s * Z ω)) μ :=
    fun _ hs l ↦ ProbabilityTheory.integrable_pow_mul_exp_of_mem_interior_integrableExpSet hs.2 l
  have hint_desc : ∀ (s : ℝ), s ∈ U → ∀ r : ℕ,
      Integrable (fun ω ↦ degenerateDescFactorial lam (Z ω) r *
        Real.exp (degLogFun lam s * Z ω)) μ := fun s hs r ↦ by
    have heq : (fun ω ↦ degenerateDescFactorial lam (Z ω) r * Real.exp (degLogFun lam s * Z ω)) =
        fun ω ↦ ∑ l ∈ Finset.range (r + 1),
          degenerateStirlingFirst lam r l * (Z ω ^ l * Real.exp (degLogFun lam s * Z ω)) := by
      funext ω; rw [degenerateDescFactorial_eq_sum_degenerateStirlingFirst, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    rw [heq]; exact integrable_finsetSum _ fun l _ ↦ (hint_pow s hs l).const_mul _
  have hint_desc_mul : ∀ (s : ℝ), s ∈ U → ∀ r : ℕ,
      Integrable (fun ω ↦ degenerateDescFactorial lam (Z ω) r * Z ω *
        Real.exp (degLogFun lam s * Z ω)) μ := fun s hs r ↦ by
    have heq : (fun ω ↦ degenerateDescFactorial lam (Z ω) r * Z ω *
          Real.exp (degLogFun lam s * Z ω)) =
        fun ω ↦ ∑ l ∈ Finset.range (r + 1), degenerateStirlingFirst lam r l *
          (Z ω ^ (l + 1) * Real.exp (degLogFun lam s * Z ω)) := by
      funext ω
      rw [degenerateDescFactorial_eq_sum_degenerateStirlingFirst, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [pow_succ]; ring
    rw [heq]; exact integrable_finsetSum _ fun l _ ↦ (hint_pow s hs (l + 1)).const_mul _
  have hB_deriv : ∀ (r : ℕ) (t : ℝ), t ∈ U → HasDerivAt (B r) ((1 + lam * t)⁻¹ *
      ∫ ω, degenerateDescFactorial lam (Z ω) r * Z ω * Real.exp (degLogFun lam t * Z ω) ∂μ) t :=
    fun r t ht ↦ by
      let BS : ℝ → ℝ := fun s ↦ ∑ l ∈ Finset.range (r + 1),
        degenerateStirlingFirst lam r l * ∫ ω, Z ω ^ l * Real.exp (degLogFun lam s * Z ω) ∂μ
      have hev_B : BS =ᶠ[𝓝 t] B r := by
        filter_upwards [hU_open.mem_nhds ht] with s hs; dsimp only [BS, B]
        have hsum_int : ∫ ω, degenerateDescFactorial lam (Z ω) r *
              Real.exp (degLogFun lam s * Z ω) ∂μ =
            ∫ ω, (∑ l ∈ Finset.range (r + 1), degenerateStirlingFirst lam r l *
              (Z ω ^ l * Real.exp (degLogFun lam s * Z ω))) ∂μ := by
          congr 1 with ω
          rw [degenerateDescFactorial_eq_sum_degenerateStirlingFirst, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
        rw [hsum_int, integral_finsetSum _ fun l _ ↦ (hint_pow s hs l).const_mul _]
        exact (Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _).symm
      have hBS_deriv : HasDerivAt BS (∑ l ∈ Finset.range (r + 1), degenerateStirlingFirst lam r l *
          ((∫ ω, Z ω ^ (l + 1) * Real.exp (degLogFun lam t * Z ω) ∂μ) * (1 + lam * t)⁻¹)) t := by
        have hsum := HasDerivAt.sum (u := Finset.range (r + 1)) fun l _ ↦
          ((ProbabilityTheory.hasDerivAt_integral_pow_mul_exp_real ht.2 l).comp t
            (hasDerivAt_degLogFun ht.1)).const_mul (degenerateStirlingFirst lam r l)
        have hBS_fn : (∑ l ∈ Finset.range (r + 1), fun s ↦ degenerateStirlingFirst lam r l *
            ((fun u ↦ ∫ ω, Z ω ^ l * Real.exp (u * Z ω) ∂μ) ∘ degLogFun lam) s) = BS := by
          funext s; simp [BS]
        rwa [hBS_fn] at hsum
      have hval : (∑ l ∈ Finset.range (r + 1), degenerateStirlingFirst lam r l *
            ((∫ ω, Z ω ^ (l + 1) * Real.exp (degLogFun lam t * Z ω) ∂μ) * (1 + lam * t)⁻¹)) =
          (1 + lam * t)⁻¹ * ∫ ω, degenerateDescFactorial lam (Z ω) r * Z ω *
            Real.exp (degLogFun lam t * Z ω) ∂μ := by
        have hpull : ∑ l ∈ Finset.range (r + 1), degenerateStirlingFirst lam r l *
              ((∫ ω, Z ω ^ (l + 1) * Real.exp (degLogFun lam t * Z ω) ∂μ) * (1 + lam * t)⁻¹) =
            (1 + lam * t)⁻¹ * ∑ l ∈ Finset.range (r + 1),
              ∫ ω, (degenerateStirlingFirst lam r l *
                (Z ω ^ (l + 1) * Real.exp (degLogFun lam t * Z ω))) ∂μ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by rw [integral_const_mul]; ring
        rw [hpull, ← integral_finsetSum _ fun l _ ↦ (hint_pow t ht (l + 1)).const_mul _]
        congr 2 with ω
        rw [degenerateDescFactorial_eq_sum_degenerateStirlingFirst, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ ↦ by rw [pow_succ]; ring
      exact (hval ▸ hBS_deriv).congr_of_eventuallyEq hev_B.symm
  have hA_deriv : ∀ (r : ℕ) (t : ℝ), t ∈ U → HasDerivAt (A r) (A (r + 1) t) t := fun r t ht ↦ by
    refine ((hasDerivAt_inv_one_add_mul_pow ht.1 r).mul (hB_deriv r t ht)).congr_deriv ?_
    dsimp only [A, B]
    have hcomb : (-(r : ℝ) * lam * ((1 + lam * t)⁻¹) ^ (r + 1)) *
          (∫ ω, degenerateDescFactorial lam (Z ω) r * Real.exp (degLogFun lam t * Z ω) ∂μ) +
        ((1 + lam * t)⁻¹) ^ r * ((1 + lam * t)⁻¹ *
          ∫ ω, degenerateDescFactorial lam (Z ω) r * Z ω * Real.exp (degLogFun lam t * Z ω) ∂μ) =
        ((1 + lam * t)⁻¹) ^ (r + 1) *
          ((∫ ω, degenerateDescFactorial lam (Z ω) r * Z ω * Real.exp (degLogFun lam t * Z ω) ∂μ) -
            ∫ ω, (r : ℝ) * lam * (degenerateDescFactorial lam (Z ω) r *
              Real.exp (degLogFun lam t * Z ω)) ∂μ) := by rw [integral_const_mul, pow_succ]; ring
    rw [hcomb, ← integral_sub (hint_desc_mul t ht r) ((hint_desc t ht r).const_mul _)]
    congr 2 with ω; rw [degenerateDescFactorial_succ]; ring
  have hiter : ∀ (n : ℕ) (t : ℝ), t ∈ U → iteratedDeriv n (A 0) t = A n t := by
    intro n; induction n with
    | zero => intro t _; simp [iteratedDeriv_zero]
    | succ n ih =>
      intro t ht
      have hev : iteratedDeriv n (A 0) =ᶠ[𝓝 t] A n := by
        filter_upwards [hU_open.mem_nhds ht] with s hs using ih s hs
      rw [iteratedDeriv_succ, hev.deriv_eq, (hA_deriv n t ht).deriv]
  let F : ℝ → ℝ := fun t ↦ ∫ ω, Real.degenerateExp lam (Z ω) t ∂μ
  have hF_ev : F =ᶠ[𝓝 0] A 0 := by
    filter_upwards [hV_open.mem_nhds h0U.1] with s hs
    dsimp only [F, A, B]; simp only [pow_zero, one_mul, degenerateDescFactorial_zero]
    congr 1 with ω; exact degenerateExp_eq_exp_degLogFun (Z ω) hs
  have haF : AnalyticAt ℝ F 0 := analyticAt_integral_degenerateExp hZ lam
  ext n
  rw [haF.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
    coeff_probDegExpSeries, hF_ev.iteratedDeriv_eq n, hiter n 0 h0U]
  dsimp only [A, B]
  simp only [mul_zero, add_zero, inv_one, one_pow, one_mul, degLogFun_zero, zero_mul,
    Real.exp_zero, mul_one]; ring

/-- Scaled version of `taylorSeries_integral_degenerateExp` for $m Y(\omega)$. -/
theorem taylorSeries_integral_degenerateExp_mul {Y : Ω → ℝ} {μ : Measure Ω}
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y μ)) (m lam : ℝ) :
    TauCeti.taylorSeries (fun t ↦ ∫ ω, Real.degenerateExp lam (m * Y ω) t ∂μ) 0 =
      probDegExpSeries m lam Y μ := by
  simpa [probDegExpSeries_def] using taylorSeries_integral_degenerateExp
    (ProbabilityTheory.zero_mem_interior_integrableExpSet_const_mul hY m) lam
/-- The Taylor series at $0$ of $t \mapsto e_\lambda^r(t)$ equals `PowerSeries.degExp lam r`. -/
theorem taylorSeries_degenerateExp (lam r : ℝ) :
    TauCeti.taylorSeries (Real.degenerateExp lam r) 0 = PowerSeries.degExp lam r := by
  have h0 : (0 : ℝ) ∈ interior
      (ProbabilityTheory.integrableExpSet (fun _ : Unit ↦ r) (Measure.dirac ())) := by
    simp [ProbabilityTheory.integrableExpSet]
  have hts := taylorSeries_integral_degenerateExp h0 lam
  have hfn : (fun t ↦ ∫ _ : Unit, Real.degenerateExp lam r t ∂Measure.dirac ()) =
      Real.degenerateExp lam r := by funext t; rw [integral_dirac]
  rw [hfn, probDegExpSeries_const, one_mul] at hts; exact hts

private lemma derivative_taylorSeries {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    d⁄dX (TauCeti.taylorSeries f 0) = TauCeti.taylorSeries (deriv f) 0 := by
  ext n
  rw [PowerSeries.coeff_derivative, hf.hasFPowerSeriesAt.coeff_taylorSeries,
    hf.deriv.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
    FormalMultilinearSeries.coeff_ofScalars, iteratedDeriv_succ', Nat.factorial_succ]
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  push_cast; field_simp [hn, hn1]
private lemma constantCoeff_subst_exp {u : ℝ⟦X⟧} (hu0 : PowerSeries.constantCoeff u = 0) :
    PowerSeries.constantCoeff ((PowerSeries.exp ℝ).subst u) = 1 := by
  have h0 : MvPowerSeries.constantCoeff u = 0 := by rwa [← PowerSeries.constantCoeff_eq]
  rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero h0,
    PowerSeries.constantCoeff_exp, map_one]

/-- For any $g : \mathbb{R} \to \mathbb{R}$ real analytic at $0$ with $g(0) = 0$, the Taylor series
of $t \mapsto e^{g(t)}$ at $0$ equals `(PowerSeries.exp ℝ).subst (TauCeti.taylorSeries g 0)`. -/
theorem taylorSeries_exp_comp {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) (hg0 : g 0 = 0) :
    TauCeti.taylorSeries (fun t ↦ Real.exp (g t)) 0 =
      (PowerSeries.exp ℝ).subst (TauCeti.taylorSeries g 0) := by
  let h : ℝ → ℝ := fun t ↦ Real.exp (g t)
  have hh : AnalyticAt ℝ h 0 := hg.rexp'
  let G : ℝ⟦X⟧ := TauCeti.taylorSeries g 0
  let H : ℝ⟦X⟧ := TauCeti.taylorSeries h 0
  have hG0 : PowerSeries.constantCoeff G = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hg.hasFPowerSeriesAt.coeff_taylorSeries,
      FormalMultilinearSeries.coeff_ofScalars]; simp [hg0]
  have hH0 : PowerSeries.constantCoeff H = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hh.hasFPowerSeriesAt.coeff_taylorSeries,
      FormalMultilinearSeries.coeff_ofScalars]; simp [h, hg0]
  have hnG0 : PowerSeries.constantCoeff (-G) = 0 := by simp [hG0]
  have hsubG : PowerSeries.HasSubst G := PowerSeries.HasSubst.of_constantCoeff_zero' hG0
  have hsubNegG : PowerSeries.HasSubst (-G) := PowerSeries.HasSubst.of_constantCoeff_zero' hnG0
  have hd_ev : deriv h =ᶠ[𝓝 0] h * deriv g := by
    filter_upwards [hg.eventually_analyticAt] with t hgt
    simp only [h, Pi.mul_apply]; exact (hgt.differentiableAt.hasDerivAt.exp).deriv
  have hdH : d⁄dX H = H * d⁄dX G := by
    dsimp only [H, G]
    rw [derivative_taylorSeries hh, TauCeti.taylorSeries_congr hd_ev,
      TauCeti.taylorSeries_mul hh hg.deriv, derivative_taylorSeries hg]
  have hd_prod1 : d⁄dX (H * (PowerSeries.exp ℝ).subst (-G)) = 0 := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_subst hsubNegG,
      PowerSeries.derivative_exp, map_neg, hdH]; ring
  have hprod1 : H * (PowerSeries.exp ℝ).subst (-G) = 1 :=
    PowerSeries.derivative.ext (by simp [hd_prod1])
      (by rw [map_mul, hH0, constantCoeff_subst_exp hnG0, map_one, one_mul])
  have hd_prod2 : d⁄dX ((PowerSeries.exp ℝ).subst (-G) * (PowerSeries.exp ℝ).subst G) = 0 := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_subst hsubG,
      PowerSeries.derivative_subst hsubNegG, PowerSeries.derivative_exp, map_neg]; ring
  have hprod2 : (PowerSeries.exp ℝ).subst (-G) * (PowerSeries.exp ℝ).subst G = 1 :=
    PowerSeries.derivative.ext (by simp [hd_prod2])
      (by rw [map_mul, constantCoeff_subst_exp hnG0, constantCoeff_subst_exp hG0, map_one,
        one_mul])
  calc H = H * ((PowerSeries.exp ℝ).subst (-G) * (PowerSeries.exp ℝ).subst G) := by
        rw [hprod2, mul_one]
    _ = (H * (PowerSeries.exp ℝ).subst (-G)) * (PowerSeries.exp ℝ).subst G := by rw [mul_assoc]
    _ = (PowerSeries.exp ℝ).subst G := by rw [hprod1, one_mul]

private lemma exists_hasSum_of_analyticAt_zero {f : ℝ → ℝ} {a : ℕ → ℝ} (hf : AnalyticAt ℝ f 0)
    (hts : ∀ n : ℕ, PowerSeries.coeff n (TauCeti.taylorSeries f 0) =
      (n.factorial : ℝ)⁻¹ * a n) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      HasSum (fun n : ℕ ↦ a n * (t ^ n / (n.factorial : ℝ))) (f t) := by
  obtain ⟨p, r, hp⟩ := hf
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (Metric.eball_mem_nhds (0 : ℝ) hp.r_pos)
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have hs := hp.hasSum (hball (by simpa [Metric.mem_ball, dist_zero_right] using ht))
  rw [zero_add] at hs; refine hs.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, ← hp.hasFPowerSeriesAt.coeff_taylorSeries,
    hts n, smul_eq_mul]; ring
end AnalyticBridge

/-! ### Probabilistic degenerate Stirling numbers of the second kind -/

section ProbDegStirlingSecond
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Formal EGF of the probabilistic degenerate Stirling numbers of the second kind. -/
noncomputable def probDegStirlingSecondSeries (lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω)
    (k : ℕ) : ℝ⟦X⟧ := ((k.factorial : ℝ)⁻¹) • (probDegExpSeries 1 lam Y μ - 1) ^ k
/-- Unfolding identity for `probDegStirlingSecondSeries`. -/
theorem probDegStirlingSecondSeries_def (lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (k : ℕ) :
    probDegStirlingSecondSeries lam Y μ k =
      ((k.factorial : ℝ)⁻¹) • (probDegExpSeries 1 lam Y μ - 1) ^ k := rfl
/-- The probabilistic degenerate Stirling number of the second kind associated with $Y$. -/
noncomputable def probDegStirlingSecond (lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (n k : ℕ) : ℝ :=
  (n.factorial : ℝ) * PowerSeries.coeff n (probDegStirlingSecondSeries lam Y μ k)
/-- Unfolding identity for `probDegStirlingSecond`. -/
theorem probDegStirlingSecond_def (lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (n k : ℕ) :
    probDegStirlingSecond lam Y μ n k =
      (n.factorial : ℝ) * PowerSeries.coeff n (probDegStirlingSecondSeries lam Y μ k) := rfl
@[simp, grind =]
theorem coeff_probDegStirlingSecondSeries (lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (k n : ℕ) :
    PowerSeries.coeff n (probDegStirlingSecondSeries lam Y μ k) =
      (n.factorial : ℝ)⁻¹ * probDegStirlingSecond lam Y μ n k := by
  rw [probDegStirlingSecond_def, inv_mul_cancel_left₀
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
/-- Formal EGF representation of `probDegStirlingSecondSeries`. -/
theorem probDegStirlingSecondSeries_eq_mk (lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (k : ℕ) :
    probDegStirlingSecondSeries lam Y μ k =
      PowerSeries.mk fun n ↦ (n.factorial : ℝ)⁻¹ * probDegStirlingSecond lam Y μ n k := by
  ext n; simp
/-- Upper-triangular vanishing of `probDegStirlingSecond` on a probability space ($n < k$). -/
theorem probDegStirlingSecond_eq_zero_of_lt (lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n k : ℕ} (h : n < k) : probDegStirlingSecond lam Y μ n k = 0 := by
  have hu : PowerSeries.constantCoeff (probDegExpSeries 1 lam Y μ - 1) = 0 := by simp
  rw [probDegStirlingSecond_def, probDegStirlingSecondSeries_def, PowerSeries.coeff_smul,
    coeff_pow_eq_zero_of_lt hu h, smul_zero, mul_zero]
@[simp, grind =] theorem probDegStirlingSecond_zero_zero (lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) :
    probDegStirlingSecond lam Y μ 0 0 = 1 := by
  simp [probDegStirlingSecond_def, probDegStirlingSecondSeries_def]
@[simp, grind =]
theorem probDegStirlingSecond_succ_zero (lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) :
    probDegStirlingSecond lam Y μ (n + 1) 0 = 0 := by
  simp [probDegStirlingSecond_def, probDegStirlingSecondSeries_def]
/-- First-column evaluation ($n \ge 1$) of `probDegStirlingSecond`. -/
theorem probDegStirlingSecond_one_right (lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) {n : ℕ}
    (hn : 1 ≤ n) :
    probDegStirlingSecond lam Y μ n 1 = ∫ ω, degenerateDescFactorial lam (Y ω) n ∂μ := by
  have hn0 : n ≠ 0 := by omega
  rw [probDegStirlingSecond_def, probDegStirlingSecondSeries_def]
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, pow_one, one_smul, map_sub,
    coeff_probDegExpSeries, one_mul, PowerSeries.coeff_one, hn0, ↓reduceIte, sub_zero]
  exact mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) _
/-- Specialization of `probDegStirlingSecond` at $Y = 1$ to `degenerateStirlingSecond`. -/
theorem probDegStirlingSecond_const_one (lam : ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n k : ℕ) :
    probDegStirlingSecond lam (fun _ : Ω ↦ 1) μ n k = degenerateStirlingSecond lam n k := by
  have hser : probDegStirlingSecondSeries lam (fun _ : Ω ↦ 1) μ k =
      PowerSeries.degStirlingSecondPow ℝ lam k := by
    rw [probDegStirlingSecondSeries_def, probDegExpSeries_const, mul_one,
      PowerSeries.degStirlingSecondPow_eq_inv_factorial_smul]; simp [one_div]
  rw [probDegStirlingSecond_def, hser, PowerSeries.coeff_degStirlingSecondPow, eq_ratCast]
  push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
/-- Unshifted convergent real-analytic EGF for `probDegStirlingSecond`. -/
theorem eventually_hasSum_probDegStirlingSecond_unshifted (lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω)
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y μ)) (k : ℕ) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      HasSum (fun n : ℕ ↦ probDegStirlingSecond lam Y μ n k * (t ^ n / (n.factorial : ℝ)))
        ((k.factorial : ℝ)⁻¹ * ((∫ ω, Real.degenerateExp lam (Y ω) t ∂μ) - 1) ^ k) := by
  let E : ℝ → ℝ := fun t ↦ ∫ ω, Real.degenerateExp lam (Y ω) t ∂μ
  let g : ℝ → ℝ := E + fun _ ↦ (-1 : ℝ)
  let f : ℝ → ℝ := (fun _ ↦ (k.factorial : ℝ)⁻¹) * g ^ k
  have hE : AnalyticAt ℝ E 0 := analyticAt_integral_degenerateExp hY lam
  have hg : AnalyticAt ℝ g 0 := hE.add analyticAt_const
  have hf : AnalyticAt ℝ f 0 := analyticAt_const.mul (hg.pow k)
  have hts : TauCeti.taylorSeries f 0 = probDegStirlingSecondSeries lam Y μ k := by
    dsimp only [f, g, E]
    rw [TauCeti.taylorSeries_mul analyticAt_const (hg.pow k), TauCeti.taylorSeries_const,
      TauCeti.taylorSeries_pow hg k, TauCeti.taylorSeries_add hE analyticAt_const,
      taylorSeries_integral_degenerateExp hY lam, TauCeti.taylorSeries_const, map_neg, map_one,
      ← sub_eq_add_neg, ← PowerSeries.smul_eq_C_mul, ← probDegStirlingSecondSeries_def]
  obtain ⟨δ, hδ, hsum⟩ := exists_hasSum_of_analyticAt_zero hf fun n ↦ by
    rw [hts, coeff_probDegStirlingSecondSeries]
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have hfeq : f t = (k.factorial : ℝ)⁻¹ * ((∫ ω, Real.degenerateExp lam (Y ω) t ∂μ) - 1) ^ k := by
    dsimp only [f, g, E]; simp [sub_eq_add_neg]
  exact hfeq ▸ hsum t ht
/-- Convergent real-analytic EGF for `probDegStirlingSecond` near $t = 0$ on a probability space. -/
theorem eventually_hasSum_probDegStirlingSecond (lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y μ))
    (k : ℕ) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      HasSum (fun n : ℕ ↦
          probDegStirlingSecond lam Y μ (n + k) k * (t ^ (n + k) / ((n + k).factorial : ℝ)))
        ((k.factorial : ℝ)⁻¹ * ((∫ ω, Real.degenerateExp lam (Y ω) t ∂μ) - 1) ^ k) := by
  obtain ⟨δ, hδ, hsum⟩ := eventually_hasSum_probDegStirlingSecond_unshifted lam Y μ hY k
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have hlow : ∑ j ∈ Finset.range k,
      probDegStirlingSecond lam Y μ j k * (t ^ j / (j.factorial : ℝ)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [probDegStirlingSecond_eq_zero_of_lt lam Y μ (Finset.mem_range.mp hj), zero_mul]
  simpa [hlow] using (hasSum_nat_add_iff' k).mpr (hsum t ht)
end ProbDegStirlingSecond

/-! ### Section 2: Partial sums, forward differences, and probabilistic degenerate Dowling API -/

section Section2Core
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Partial sum $S_k(\omega) = \sum_{j=0}^{k-1} Y_j(\omega)$ of a sequence of random variables. -/
def iidPartialSum (Yseq : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ := ∑ j ∈ Finset.range k, Yseq j ω
/-- Unfolding identity for `iidPartialSum`. -/
theorem iidPartialSum_def (Yseq : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    iidPartialSum Yseq k ω = ∑ j ∈ Finset.range k, Yseq j ω := rfl
@[simp, grind =] theorem iidPartialSum_zero (Yseq : ℕ → Ω → ℝ) (ω : Ω) :
    iidPartialSum Yseq 0 ω = 0 := by simp [iidPartialSum_def]
/-- Successor recurrence $S_{k + 1}(\omega) = S_k(\omega) + Y_k(\omega)$. -/
theorem iidPartialSum_succ (Yseq : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    iidPartialSum Yseq (k + 1) ω = iidPartialSum Yseq k ω + Yseq k ω := by
  simp [iidPartialSum_def, Finset.sum_range_succ]
/-- Function-level equality `iidPartialSum Yseq k = ∑ j ∈ Finset.range k, Yseq j`. -/
theorem iidPartialSum_eq_sum_fn (Yseq : ℕ → Ω → ℝ) (k : ℕ) :
    iidPartialSum Yseq k = ∑ j ∈ Finset.range k, Yseq j := by ext ω; simp [iidPartialSum_def]
/-- Forward difference operator $(\Delta_h f)(x) = f(x + h) - f(x)$ with step $h \in \mathbb{R}$. -/
def fwdDiff (h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := f (x + h) - f x
/-- Unfolding identity for `fwdDiff`. -/
theorem fwdDiff_def (h : ℝ) (f : ℝ → ℝ) (x : ℝ) : fwdDiff h f x = f (x + h) - f x := rfl
@[simp, grind =] theorem fwdDiff_zero (f : ℝ → ℝ) (x : ℝ) : fwdDiff 0 f x = 0 := by
  simp [fwdDiff_def]
@[simp] theorem fwdDiff_const (h c x : ℝ) : fwdDiff h (fun _ ↦ c) x = 0 := by simp [fwdDiff_def]
/-- Iterated forward difference operator $\Delta_{h_1, \dots, h_k} f$ indexed by a list of steps. -/
def iteratedFwdDiff : List ℝ → (ℝ → ℝ) → ℝ → ℝ
  | [], f, x => f x
  | h :: hs, f, x => fwdDiff h (iteratedFwdDiff hs f) x
/-- Right-fold representation of `iteratedFwdDiff`. -/
theorem iteratedFwdDiff_def (hs : List ℝ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedFwdDiff hs f x = hs.foldr fwdDiff f x := by
  induction hs generalizing x with
  | nil => rfl
  | cons h hs ih =>
    change fwdDiff h (iteratedFwdDiff hs f) x = fwdDiff h (hs.foldr fwdDiff f) x; rw [funext ih]
@[simp, grind =] theorem iteratedFwdDiff_nil (f : ℝ → ℝ) (x : ℝ) :
    iteratedFwdDiff [] f x = f x := rfl
@[simp, grind =] theorem iteratedFwdDiff_cons (h : ℝ) (hs : List ℝ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedFwdDiff (h :: hs) f x = fwdDiff h (iteratedFwdDiff hs f) x := rfl

/-- Formal EGF of the probabilistic degenerate $r$-Whitney numbers associated with $Y$. -/
noncomputable def probDegRWhitneySeries (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (r : ℝ)
    (k : ℕ) : ℝ⟦X⟧ :=
  ((k.factorial : ℝ)⁻¹) • ((m⁻¹ • (probDegExpSeries m lam Y μ - 1)) ^ k * PowerSeries.degExp lam r)
/-- Unfolding identity for `probDegRWhitneySeries`. -/
theorem probDegRWhitneySeries_def (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (r : ℝ) (k : ℕ) :
    probDegRWhitneySeries m lam Y μ r k = ((k.factorial : ℝ)⁻¹) •
      ((m⁻¹ • (probDegExpSeries m lam Y μ - 1)) ^ k * PowerSeries.degExp lam r) := rfl
/-- The probabilistic degenerate $r$-Whitney number $W_{m, \lambda}^{(Y, r)}(n, k)$. -/
noncomputable def probDegRWhitney (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (r : ℝ) (n k : ℕ) : ℝ :=
  (n.factorial : ℝ) * PowerSeries.coeff n (probDegRWhitneySeries m lam Y μ r k)
/-- Unfolding identity for `probDegRWhitney`. -/
theorem probDegRWhitney_def (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (r : ℝ) (n k : ℕ) :
    probDegRWhitney m lam Y μ r n k =
      (n.factorial : ℝ) * PowerSeries.coeff n (probDegRWhitneySeries m lam Y μ r k) := rfl
/-- The probabilistic degenerate Whitney number $W_{m, \lambda}^Y(n, k)$. -/
noncomputable def probDegWhitney (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (n k : ℕ) : ℝ :=
  probDegRWhitney m lam Y μ 1 n k
/-- Unfolding identity for `probDegWhitney`. -/
theorem probDegWhitney_def (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (n k : ℕ) :
    probDegWhitney m lam Y μ n k = probDegRWhitney m lam Y μ 1 n k := rfl
/-- The probabilistic degenerate $r$-Dowling polynomial value $D_{m, \lambda}^{(Y, r)}(n, x)$. -/
noncomputable def probDegRDowling (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (r : ℝ) (n : ℕ)
    (x : ℝ) : ℝ := ∑ k ∈ Finset.range (n + 1), probDegRWhitney m lam Y μ r n k * x ^ k
/-- Unfolding identity for `probDegRDowling`. -/
theorem probDegRDowling_def (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (r : ℝ) (n : ℕ) (x : ℝ) :
    probDegRDowling m lam Y μ r n x =
      ∑ k ∈ Finset.range (n + 1), probDegRWhitney m lam Y μ r n k * x ^ k := rfl
/-- The probabilistic degenerate $r$-Dowling polynomial in $\mathbb{R}[X]$. -/
noncomputable def probDegRDowlingPoly (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (r : ℝ)
    (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (probDegRWhitney m lam Y μ r n k) * Polynomial.X ^ k
/-- Unfolding identity for `probDegRDowlingPoly`. -/
theorem probDegRDowlingPoly_def (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (r : ℝ) (n : ℕ) :
    probDegRDowlingPoly m lam Y μ r n = ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (probDegRWhitney m lam Y μ r n k) * Polynomial.X ^ k := rfl
/-- The probabilistic degenerate Dowling polynomial value $D_{m, \lambda}^Y(n, x)$. -/
noncomputable def probDegDowling (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) (x : ℝ) : ℝ :=
  probDegRDowling m lam Y μ 1 n x
/-- Unfolding identity for `probDegDowling`. -/
theorem probDegDowling_def (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) (x : ℝ) :
    probDegDowling m lam Y μ n x = probDegRDowling m lam Y μ 1 n x := rfl
/-- Whitney-sum expansion $D_{m, \lambda}^Y(n, x) = \sum_{k=0}^{n} W_{m, \lambda}^Y(n, k)\, x^k$. -/
theorem probDegDowling_eq_sum_probDegWhitney (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ)
    (x : ℝ) : probDegDowling m lam Y μ n x =
      ∑ k ∈ Finset.range (n + 1), probDegWhitney m lam Y μ n k * x ^ k := rfl
/-- The probabilistic degenerate Dowling polynomial in $\mathbb{R}[X]$. -/
noncomputable def probDegDowlingPoly (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) : ℝ[X] :=
  probDegRDowlingPoly m lam Y μ 1 n
/-- Unfolding identity for `probDegDowlingPoly`. -/
theorem probDegDowlingPoly_def (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) :
    probDegDowlingPoly m lam Y μ n = probDegRDowlingPoly m lam Y μ 1 n := rfl
/-- Explicit polynomial expansion of `probDegDowlingPoly` in terms of `probDegWhitney`. -/
theorem probDegDowlingPoly_eq_sum_probDegWhitney (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) :
    probDegDowlingPoly m lam Y μ n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (probDegWhitney m lam Y μ n k) * Polynomial.X ^ k :=
  rfl
/-- The probabilistic degenerate Dowling number $D_{m, \lambda}^Y(n) = D_{m, \lambda}^Y(n, 1)$. -/
noncomputable def probDegDowlingNum (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) : ℝ :=
  probDegDowling m lam Y μ n 1
/-- Unfolding identity for `probDegDowlingNum`. -/
theorem probDegDowlingNum_def (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) :
    probDegDowlingNum m lam Y μ n = probDegDowling m lam Y μ n 1 := rfl
/-- Formal EGF of `probDegRDowling` in $\mathbb{R}\llbracket X \rrbracket$. -/
noncomputable def probDegRDowlingSeries (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (r x : ℝ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (n.factorial : ℝ)⁻¹ * probDegRDowling m lam Y μ r n x
/-- Unfolding identity for `probDegRDowlingSeries`. -/
theorem probDegRDowlingSeries_def (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (r x : ℝ) :
    probDegRDowlingSeries m lam Y μ r x =
      PowerSeries.mk fun n ↦ (n.factorial : ℝ)⁻¹ * probDegRDowling m lam Y μ r n x := rfl
/-- Formal EGF of `probDegDowling` in $\mathbb{R}\llbracket X \rrbracket$. -/
noncomputable def probDegDowlingSeries (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (x : ℝ) : ℝ⟦X⟧ :=
  probDegRDowlingSeries m lam Y μ 1 x
/-- Unfolding identity for `probDegDowlingSeries`. -/
theorem probDegDowlingSeries_def (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (x : ℝ) :
    probDegDowlingSeries m lam Y μ x = probDegRDowlingSeries m lam Y μ 1 x := rfl

@[simp, grind =]
theorem coeff_probDegRWhitneySeries (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (r : ℝ) (k n : ℕ) :
    PowerSeries.coeff n (probDegRWhitneySeries m lam Y μ r k) =
      (n.factorial : ℝ)⁻¹ * probDegRWhitney m lam Y μ r n k := by
  rw [probDegRWhitney_def, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
/-- Formal EGF representation of `probDegRWhitneySeries`. -/
theorem probDegRWhitneySeries_eq_mk (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (r : ℝ) (k : ℕ) :
    probDegRWhitneySeries m lam Y μ r k =
      PowerSeries.mk fun n ↦ (n.factorial : ℝ)⁻¹ * probDegRWhitney m lam Y μ r n k := by
  ext n; simp
@[simp, grind =]
theorem probDegRWhitney_one_eq_probDegWhitney (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (n k : ℕ) :
    probDegRWhitney m lam Y μ 1 n k = probDegWhitney m lam Y μ n k := rfl
@[simp, grind =]
theorem coeff_probDegRDowlingSeries (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (r x : ℝ) (n : ℕ) :
    PowerSeries.coeff n (probDegRDowlingSeries m lam Y μ r x) =
      (n.factorial : ℝ)⁻¹ * probDegRDowling m lam Y μ r n x := PowerSeries.coeff_mk _ _
@[simp, grind =]
theorem coeff_probDegDowlingSeries (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (x : ℝ) (n : ℕ) :
    PowerSeries.coeff n (probDegDowlingSeries m lam Y μ x) =
      (n.factorial : ℝ)⁻¹ * probDegDowling m lam Y μ n x := by
  rw [probDegDowlingSeries_def, coeff_probDegRDowlingSeries, probDegDowling_def]
/-- Formal EGF representation of `probDegDowlingSeries`. -/
theorem probDegDowlingSeries_eq_mk (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (x : ℝ) :
    probDegDowlingSeries m lam Y μ x =
      PowerSeries.mk fun n ↦ (n.factorial : ℝ)⁻¹ * probDegDowling m lam Y μ n x := by ext n; simp

/-- Upper-triangular vanishing: on a probability space, $W_{m, \lambda}^{(Y, r)}(n, k) = 0$ for
$n < k$. -/
theorem probDegRWhitney_eq_zero_of_lt (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (r : ℝ) {n k : ℕ} (h : n < k) :
    probDegRWhitney m lam Y μ r n k = 0 := by
  have hu : PowerSeries.constantCoeff (m⁻¹ • (probDegExpSeries m lam Y μ - 1)) = 0 := by simp
  rw [probDegRWhitney_def, probDegRWhitneySeries_def, PowerSeries.coeff_smul,
    coeff_pow_mul_eq_zero_of_lt hu _ h, smul_zero, mul_zero]
/-- Upper-triangular vanishing: on a probability space, $W_{m, \lambda}^Y(n, k) = 0$ for $n < k$. -/
theorem probDegWhitney_eq_zero_of_lt (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n k : ℕ} (h : n < k) :
    probDegWhitney m lam Y μ n k = 0 := probDegRWhitney_eq_zero_of_lt m lam Y μ 1 h

@[simp, grind =]
theorem eval_probDegRDowlingPoly (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (r : ℝ) (n : ℕ) (x : ℝ) :
    (probDegRDowlingPoly m lam Y μ r n).eval x = probDegRDowling m lam Y μ r n x := by
  simp [probDegRDowlingPoly_def, probDegRDowling_def, Polynomial.eval_finsetSum]
@[simp, grind =]
theorem eval_probDegDowlingPoly (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) (x : ℝ) :
    (probDegDowlingPoly m lam Y μ n).eval x = probDegDowling m lam Y μ n x :=
  eval_probDegRDowlingPoly m lam Y μ 1 n x
@[simp, grind =]
theorem coeff_probDegRDowlingPoly (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (r : ℝ) (n k : ℕ) :
    (probDegRDowlingPoly m lam Y μ r n).coeff k = probDegRWhitney m lam Y μ r n k := by
  rw [probDegRDowlingPoly_def, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with hk
  · rfl
  · exact (probDegRWhitney_eq_zero_of_lt m lam Y μ r (by omega)).symm
@[simp, grind =]
theorem coeff_probDegDowlingPoly (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n k : ℕ) :
    (probDegDowlingPoly m lam Y μ n).coeff k = probDegWhitney m lam Y μ n k := by
  rw [probDegDowlingPoly_def, coeff_probDegRDowlingPoly, probDegRWhitney_one_eq_probDegWhitney]

@[simp, grind =]
theorem probDegRWhitney_zero_right (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (r : ℝ) (n : ℕ) :
    probDegRWhitney m lam Y μ r n 0 = degenerateDescFactorial lam r n := by
  rw [probDegRWhitney_def, probDegRWhitneySeries_def, Nat.factorial_zero, Nat.cast_one, inv_one,
    pow_zero, one_mul, one_smul, PowerSeries.coeff_degExp, Algebra.smul_def, eq_ratCast,
    Rat.cast_inv, Rat.cast_natCast]
  exact mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) _
@[simp, grind =]
theorem probDegWhitney_zero_right (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) :
    probDegWhitney m lam Y μ n 0 = degenerateDescFactorial lam 1 n :=
  probDegRWhitney_zero_right m lam Y μ 1 n
/-- Base evaluation $W_{m, \lambda}^{(Y, r)}(0, 0) = 1$. -/
theorem probDegRWhitney_zero_zero (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (r : ℝ) :
    probDegRWhitney m lam Y μ r 0 0 = 1 := by simp
/-- Base evaluation $W_{m, \lambda}^Y(0, 0) = 1$. -/
theorem probDegWhitney_zero_zero (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) :
    probDegWhitney m lam Y μ 0 0 = 1 := by simp
@[simp, grind =]
theorem probDegRDowling_zero (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (r x : ℝ) :
    probDegRDowling m lam Y μ r 0 x = 1 := by simp [probDegRDowling_def]
@[simp, grind =]
theorem probDegDowling_zero (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) (x : ℝ) :
    probDegDowling m lam Y μ 0 x = 1 := by simp [probDegDowling_def]
/-- Base evaluation $D_{m, \lambda}^Y(0, 0) = 1$. -/
theorem probDegDowling_zero_zero (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) :
    probDegDowling m lam Y μ 0 0 = 1 := probDegDowling_zero m lam Y μ 0
@[simp, grind =]
theorem probDegDowlingNum_zero (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω) :
    probDegDowlingNum m lam Y μ 0 = 1 := by simp [probDegDowlingNum_def]

/-- Rescaled decomposition of `probDegRWhitneySeries` in terms of `probDegStirlingSecondSeries`. -/
theorem probDegRWhitneySeries_eq_probDegStirlingSecondSeries {m : ℝ} (hm : m ≠ 0) (lam : ℝ)
    (Y : Ω → ℝ) (μ : Measure Ω) (r : ℝ) (k : ℕ) : probDegRWhitneySeries m lam Y μ r k =
      (m ^ k)⁻¹ • (PowerSeries.rescale m (probDegStirlingSecondSeries (lam / m) Y μ k) *
        PowerSeries.degExp lam r) := by
  rw [probDegRWhitneySeries_def, probDegExpSeries_eq_rescale hm, probDegStirlingSecondSeries_def]
  ext n; simp only [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_mul]
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hr_pow : PowerSeries.coeff p.1
      ((m⁻¹ • (PowerSeries.rescale m (probDegExpSeries 1 (lam / m) Y μ) - 1)) ^ k) =
      (m ^ k)⁻¹ * PowerSeries.coeff p.1
        (PowerSeries.rescale m ((probDegExpSeries 1 (lam / m) Y μ - 1) ^ k)) := by
    have hsub : PowerSeries.rescale m (probDegExpSeries 1 (lam / m) Y μ) - 1 =
        PowerSeries.rescale m (probDegExpSeries 1 (lam / m) Y μ - 1) := by rw [map_sub, map_one]
    have heq : (m⁻¹ • (PowerSeries.rescale m (probDegExpSeries 1 (lam / m) Y μ) - 1)) ^ k =
        PowerSeries.C ((m ^ k)⁻¹) *
          PowerSeries.rescale m ((probDegExpSeries 1 (lam / m) Y μ - 1) ^ k) := by
      rw [hsub, PowerSeries.smul_eq_C_mul, mul_pow, ← map_pow, inv_pow, map_pow]
    rw [heq, PowerSeries.coeff_C_mul]
  rw [hr_pow, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_smul,
    smul_eq_mul]; ring

/-- Closed-form formal EGF for `probDegRDowling` on a probability space. -/
theorem probDegRDowlingSeries_eq_mul_subst_exp (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (r x : ℝ) : probDegRDowlingSeries m lam Y μ r x =
      PowerSeries.degExp lam r *
        (PowerSeries.exp ℝ).subst (PowerSeries.C (x / m) * (probDegExpSeries m lam Y μ - 1)) := by
  simpa [probDegRDowlingSeries_def, probDegRDowling_def, probDegRWhitney_def,
    probDegRWhitneySeries_def] using
    mk_sum_eq_mul_subst_exp m x (constantCoeff_probDegExpSeries m lam Y μ)
      (PowerSeries.degExp lam r)
/-- Direct `PowerSeries.mk` version of `probDegRDowlingSeries_eq_mul_subst_exp`. -/
theorem mk_probDegRDowling_eq_mul_subst_exp (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (r x : ℝ) :
    (PowerSeries.mk fun n ↦ (n.factorial : ℝ)⁻¹ * probDegRDowling m lam Y μ r n x) =
      PowerSeries.degExp lam r *
        (PowerSeries.exp ℝ).subst (PowerSeries.C (x / m) * (probDegExpSeries m lam Y μ - 1)) :=
  probDegRDowlingSeries_eq_mul_subst_exp m lam Y μ r x
/-- Closed-form formal EGF for `probDegDowling` on a probability space. -/
theorem probDegDowlingSeries_eq_mul_subst_exp (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (x : ℝ) : probDegDowlingSeries m lam Y μ x =
      PowerSeries.degExp lam 1 *
        (PowerSeries.exp ℝ).subst (PowerSeries.C (x / m) * (probDegExpSeries m lam Y μ - 1)) :=
  probDegRDowlingSeries_eq_mul_subst_exp m lam Y μ 1 x
/-- Direct `PowerSeries.mk` version of `probDegDowlingSeries_eq_mul_subst_exp`. -/
theorem mk_probDegDowling_eq_mul_subst_exp (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (x : ℝ) :
    (PowerSeries.mk fun n ↦ (n.factorial : ℝ)⁻¹ * probDegDowling m lam Y μ n x) =
      PowerSeries.degExp lam 1 *
        (PowerSeries.exp ℝ).subst (PowerSeries.C (x / m) * (probDegExpSeries m lam Y μ - 1)) := by
  rw [← probDegDowlingSeries_eq_mk]; exact probDegDowlingSeries_eq_mul_subst_exp m lam Y μ x

/-! ### Convergent real-analytic exponential generating functions -/

private lemma analyticAt_integral_degenerateExp_rescale {Y : Ω → ℝ} {μ : Measure Ω} {m : ℝ}
    (hm : m ≠ 0) (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y μ)) (lam : ℝ) :
    AnalyticAt ℝ (fun t ↦ ∫ ω, Real.degenerateExp lam (m * Y ω) t ∂μ) 0 := by
  have heq : (fun t ↦ ∫ ω, Real.degenerateExp lam (m * Y ω) t ∂μ) =
      fun t ↦ ∫ ω, Real.degenerateExp (lam / m) (Y ω) (m * t) ∂μ := by
    funext t; congr 1 with ω; exact degenerateExp_mul_left hm lam (Y ω) t
  rw [heq]
  have ha0 : AnalyticAt ℝ (fun u ↦ ∫ ω, Real.degenerateExp (lam / m) (Y ω) u ∂μ) (m * 0) := by
    simpa using analyticAt_integral_degenerateExp hY (lam / m)
  exact ha0.comp (by fun_prop : AnalyticAt ℝ (fun t : ℝ ↦ m * t) 0)

/-- Unshifted convergent real-analytic EGF for `probDegRWhitney` near $t = 0$ ($m \neq 0$). -/
theorem eventually_hasSum_probDegRWhitney_unshifted (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω)
    (hm : m ≠ 0)
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y μ)) (r : ℝ) (k : ℕ) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      HasSum (fun n : ℕ ↦ probDegRWhitney m lam Y μ r n k * (t ^ n / (n.factorial : ℝ)))
        ((k.factorial : ℝ)⁻¹ *
          (((∫ ω, Real.degenerateExp lam (m * Y ω) t ∂μ) - 1) / m) ^ k *
          Real.degenerateExp lam r t) := by
  let E : ℝ → ℝ := fun t ↦ ∫ ω, Real.degenerateExp lam (m * Y ω) t ∂μ
  have hE : AnalyticAt ℝ E 0 := analyticAt_integral_degenerateExp_rescale hm hY lam
  let q : ℝ → ℝ := (fun _ ↦ m⁻¹) * (E + fun _ ↦ (-1 : ℝ))
  let f : ℝ → ℝ := (fun _ ↦ (k.factorial : ℝ)⁻¹) * (q ^ k * Real.degenerateExp lam r)
  have hq : AnalyticAt ℝ q 0 := analyticAt_const.mul (hE.add analyticAt_const)
  have hf : AnalyticAt ℝ f 0 :=
    analyticAt_const.mul ((hq.pow k).mul (analyticAt_degenerateExp lam r))
  have hts : TauCeti.taylorSeries f 0 = probDegRWhitneySeries m lam Y μ r k := by
    dsimp only [f, q, E]
    rw [TauCeti.taylorSeries_mul analyticAt_const ((hq.pow k).mul (analyticAt_degenerateExp lam r)),
      TauCeti.taylorSeries_const,
      TauCeti.taylorSeries_mul (hq.pow k) (analyticAt_degenerateExp lam r),
      TauCeti.taylorSeries_pow hq k,
      TauCeti.taylorSeries_mul analyticAt_const (hE.add analyticAt_const),
      TauCeti.taylorSeries_const, TauCeti.taylorSeries_add hE analyticAt_const,
      taylorSeries_integral_degenerateExp_mul hY m lam, TauCeti.taylorSeries_const,
      taylorSeries_degenerateExp lam r, map_neg, map_one, ← sub_eq_add_neg,
      ← PowerSeries.smul_eq_C_mul, ← PowerSeries.smul_eq_C_mul, ← probDegRWhitneySeries_def]
  obtain ⟨δ, hδ, hsum⟩ := exists_hasSum_of_analyticAt_zero hf fun n ↦ by
    rw [hts, coeff_probDegRWhitneySeries]
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have hfeq : f t = (k.factorial : ℝ)⁻¹ *
      (((∫ ω, Real.degenerateExp lam (m * Y ω) t ∂μ) - 1) / m) ^ k *
      Real.degenerateExp lam r t := by
    change (k.factorial : ℝ)⁻¹ *
        ((m⁻¹ * ((∫ ω, Real.degenerateExp lam (m * Y ω) t ∂μ) + -1)) ^ k *
          Real.degenerateExp lam r t) = _; ring
  exact hfeq ▸ hsum t ht
/-- Convergent real-analytic EGF for `probDegRWhitney` near $t = 0$ ($m \neq 0$). -/
theorem eventually_hasSum_probDegRWhitney (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hm : m ≠ 0)
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y μ)) (r : ℝ) (k : ℕ) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      HasSum (fun n : ℕ ↦
          probDegRWhitney m lam Y μ r (n + k) k * (t ^ (n + k) / ((n + k).factorial : ℝ)))
        ((k.factorial : ℝ)⁻¹ *
          (((∫ ω, Real.degenerateExp lam (m * Y ω) t ∂μ) - 1) / m) ^ k *
          Real.degenerateExp lam r t) := by
  obtain ⟨δ, hδ, hsum⟩ := eventually_hasSum_probDegRWhitney_unshifted m lam Y μ hm hY r k
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have hlow : ∑ j ∈ Finset.range k,
      probDegRWhitney m lam Y μ r j k * (t ^ j / (j.factorial : ℝ)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [probDegRWhitney_eq_zero_of_lt m lam Y μ r (Finset.mem_range.mp hj), zero_mul]
  simpa [hlow] using (hasSum_nat_add_iff' k).mpr (hsum t ht)
/-- `tsum` form of `eventually_hasSum_probDegRWhitney`. -/
theorem eventually_tsum_probDegRWhitney (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hm : m ≠ 0)
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y μ)) (r : ℝ) (k : ℕ) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      (k.factorial : ℝ)⁻¹ *
          (((∫ ω, Real.degenerateExp lam (m * Y ω) t ∂μ) - 1) / m) ^ k *
          Real.degenerateExp lam r t =
        ∑' n : ℕ,
          probDegRWhitney m lam Y μ r (n + k) k * (t ^ (n + k) / ((n + k).factorial : ℝ)) := by
  obtain ⟨δ, hδ, hsum⟩ := eventually_hasSum_probDegRWhitney m lam Y μ hm hY r k
  exact ⟨δ, hδ, fun t ht ↦ (hsum t ht).tsum_eq.symm⟩
/-- Unshifted convergent real-analytic EGF for `probDegWhitney` near $t = 0$ ($m \neq 0$). -/
theorem eventually_hasSum_probDegWhitney_unshifted (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω)
    (hm : m ≠ 0)
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y μ)) (k : ℕ) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      HasSum (fun n : ℕ ↦ probDegWhitney m lam Y μ n k * (t ^ n / (n.factorial : ℝ)))
        ((k.factorial : ℝ)⁻¹ *
          (((∫ ω, Real.degenerateExp lam (m * Y ω) t ∂μ) - 1) / m) ^ k *
          Real.degenerateExp lam 1 t) :=
  eventually_hasSum_probDegRWhitney_unshifted m lam Y μ hm hY 1 k
/-- Convergent real-analytic EGF for `probDegWhitney` near $t = 0$ ($m \neq 0$). -/
theorem eventually_hasSum_probDegWhitney (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hm : m ≠ 0)
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y μ)) (k : ℕ) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      HasSum (fun n : ℕ ↦
          probDegWhitney m lam Y μ (n + k) k * (t ^ (n + k) / ((n + k).factorial : ℝ)))
        ((k.factorial : ℝ)⁻¹ *
          (((∫ ω, Real.degenerateExp lam (m * Y ω) t ∂μ) - 1) / m) ^ k *
          Real.degenerateExp lam 1 t) :=
  eventually_hasSum_probDegRWhitney m lam Y μ hm hY 1 k
/-- `tsum` form of `eventually_hasSum_probDegWhitney`. -/
theorem eventually_tsum_probDegWhitney (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hm : m ≠ 0)
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y μ)) (k : ℕ) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      (k.factorial : ℝ)⁻¹ *
          (((∫ ω, Real.degenerateExp lam (m * Y ω) t ∂μ) - 1) / m) ^ k *
          Real.degenerateExp lam 1 t =
        ∑' n : ℕ,
          probDegWhitney m lam Y μ (n + k) k * (t ^ (n + k) / ((n + k).factorial : ℝ)) :=
  eventually_tsum_probDegRWhitney m lam Y μ hm hY 1 k

/-- Convergent real-analytic EGF for `probDegRDowling` near $t = 0$ ($m \neq 0$). -/
theorem eventually_hasSum_probDegRDowling (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hm : m ≠ 0)
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y μ)) (r x : ℝ) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      HasSum (fun n : ℕ ↦ probDegRDowling m lam Y μ r n x * (t ^ n / (n.factorial : ℝ)))
        (Real.degenerateExp lam r t *
          Real.exp (x * (((∫ ω, Real.degenerateExp lam (m * Y ω) t ∂μ) - 1) / m))) := by
  let E : ℝ → ℝ := fun t ↦ ∫ ω, Real.degenerateExp lam (m * Y ω) t ∂μ
  have hE : AnalyticAt ℝ E 0 := analyticAt_integral_degenerateExp_rescale hm hY lam
  let g : ℝ → ℝ := (fun _ ↦ x / m) * (E + fun _ ↦ (-1 : ℝ))
  have hg : AnalyticAt ℝ g 0 := analyticAt_const.mul (hE.add analyticAt_const)
  have hg0 : g 0 = 0 := by simp [g, E]
  let f : ℝ → ℝ := Real.degenerateExp lam r * fun t ↦ Real.exp (g t)
  have hf : AnalyticAt ℝ f 0 := (analyticAt_degenerateExp lam r).mul hg.rexp'
  have hts : TauCeti.taylorSeries f 0 = probDegRDowlingSeries m lam Y μ r x := by
    have hts_g : TauCeti.taylorSeries g 0 =
        PowerSeries.C (x / m) * (probDegExpSeries m lam Y μ - 1) := by
      dsimp only [g, E]
      rw [TauCeti.taylorSeries_mul analyticAt_const (hE.add analyticAt_const),
        TauCeti.taylorSeries_const, TauCeti.taylorSeries_add hE analyticAt_const,
        taylorSeries_integral_degenerateExp_mul hY m lam, TauCeti.taylorSeries_const,
        map_neg, map_one, ← sub_eq_add_neg]
    dsimp only [f]
    rw [TauCeti.taylorSeries_mul (analyticAt_degenerateExp lam r) hg.rexp',
      taylorSeries_degenerateExp lam r, taylorSeries_exp_comp hg hg0, hts_g,
      probDegRDowlingSeries_eq_mul_subst_exp]
  obtain ⟨δ, hδ, hsum⟩ := exists_hasSum_of_analyticAt_zero hf fun n ↦ by
    rw [hts, coeff_probDegRDowlingSeries]
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have hfeq : f t = Real.degenerateExp lam r t *
      Real.exp (x * (((∫ ω, Real.degenerateExp lam (m * Y ω) t ∂μ) - 1) / m)) := by
    change Real.degenerateExp lam r t *
        Real.exp ((x / m) * ((∫ ω, Real.degenerateExp lam (m * Y ω) t ∂μ) + -1)) = _
    congr 2; ring
  exact hfeq ▸ hsum t ht
/-- `tsum` form of `eventually_hasSum_probDegRDowling`. -/
theorem eventually_tsum_probDegRDowling (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hm : m ≠ 0)
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y μ)) (r x : ℝ) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      Real.degenerateExp lam r t *
          Real.exp (x * (((∫ ω, Real.degenerateExp lam (m * Y ω) t ∂μ) - 1) / m)) =
        ∑' n : ℕ, probDegRDowling m lam Y μ r n x * (t ^ n / (n.factorial : ℝ)) := by
  obtain ⟨δ, hδ, hsum⟩ := eventually_hasSum_probDegRDowling m lam Y μ hm hY r x
  exact ⟨δ, hδ, fun t ht ↦ (hsum t ht).tsum_eq.symm⟩
/-- Convergent real-analytic EGF for `probDegDowling` near $t = 0$ ($m \neq 0$). -/
theorem eventually_hasSum_probDegDowling (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hm : m ≠ 0)
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y μ)) (x : ℝ) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      HasSum (fun n : ℕ ↦ probDegDowling m lam Y μ n x * (t ^ n / (n.factorial : ℝ)))
        (Real.degenerateExp lam 1 t *
          Real.exp (x * (((∫ ω, Real.degenerateExp lam (m * Y ω) t ∂μ) - 1) / m))) :=
  eventually_hasSum_probDegRDowling m lam Y μ hm hY 1 x
/-- `tsum` form of `eventually_hasSum_probDegDowling`. -/
theorem eventually_tsum_probDegDowling (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hm : m ≠ 0)
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y μ)) (x : ℝ) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      Real.degenerateExp lam 1 t *
          Real.exp (x * (((∫ ω, Real.degenerateExp lam (m * Y ω) t ∂μ) - 1) / m)) =
        ∑' n : ℕ, probDegDowling m lam Y μ n x * (t ^ n / (n.factorial : ℝ)) :=
  eventually_tsum_probDegRDowling m lam Y μ hm hY 1 x

/-! ### Specializations at deterministic constant $Y = 1$ -/

/-- When $Y = 1$ on a probability space, `probDegRWhitneySeries` reduces to `degRWhitneySeries`. -/
theorem probDegRWhitneySeries_const_one (m lam : ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (r : ℝ) (k : ℕ) :
    probDegRWhitneySeries m lam (fun _ : Ω ↦ 1) μ r k = degRWhitneySeries m lam r k := by
  rw [probDegRWhitneySeries_def, degRWhitneySeries_def, probDegExpSeries_const, mul_one]
/-- When $Y = 1$ on a probability space, $W_{m, \lambda}^{(Y, r)}(n, k) =
W_{m, \lambda}^{(r)}(n, k)$. -/
theorem probDegRWhitney_const_one (m lam : ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] (r : ℝ)
    (n k : ℕ) : probDegRWhitney m lam (fun _ : Ω ↦ 1) μ r n k = degRWhitney m lam r n k := by
  rw [probDegRWhitney_def, degRWhitney_def, probDegRWhitneySeries_const_one]
/-- When $Y = 1$ on a probability space, $W_{m, \lambda}^Y(n, k) = W_{m, \lambda}(n, k)$. -/
theorem probDegWhitney_const_one (m lam : ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] (n k : ℕ) :
    probDegWhitney m lam (fun _ : Ω ↦ 1) μ n k = degWhitney m lam n k :=
  probDegRWhitney_const_one m lam μ 1 n k
/-- When $Y = 1$ on a probability space, $D_{m, \lambda}^{(Y, r)}(n, x) =
D_{m, \lambda}^{(r)}(n, x)$. -/
theorem probDegRDowling_const_one (m lam : ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] (r : ℝ)
    (n : ℕ) (x : ℝ) : probDegRDowling m lam (fun _ : Ω ↦ 1) μ r n x = degRDowling m lam r n x := by
  simp_rw [probDegRDowling_def, degRDowling_def, probDegRWhitney_const_one]
/-- When $Y = 1$ on a probability space, $D_{m, \lambda}^Y(n, x) = D_{m, \lambda}(n, x)$. -/
theorem probDegDowling_const_one (m lam : ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
    (x : ℝ) : probDegDowling m lam (fun _ : Ω ↦ 1) μ n x = degDowling m lam n x :=
  probDegRDowling_const_one m lam μ 1 n x
end Section2Core
end Papers.arxiv_2312_09485
