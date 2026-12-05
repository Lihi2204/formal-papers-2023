module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masato Kobayashi, "Applications of
   Ramanujan's work on Eisenstein series", arXiv:2304.13978 (v1),
   https://arxiv.org/abs/2304.13978. Original paper copyright (c) 2023 Masato Kobayashi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Papers.arxiv_2304_13978.HahnEisenstein

import PaperLib.NumberTheory.BernoulliPolynomial.ToddDenominator
import PaperLib.NumberTheory.ModularForms.CongruenceSturm
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
import TauCeti.NumberTheory.TsumDivisorsAntidiagonal

/-!
# Ramanujan and Hahn–Kobayashi Lambert Moment Series $\Phi_{r,s}$ and $\widetilde{\Phi}_{r,s}$

This module formalizes the analytic theory and Ramanujan polynomiality of the Lambert moment
series $\Phi_{r,s}$ and $\widetilde{\Phi}_{r,s}$ in Section 2.4 (`main.tex` lines 1827–1858) of
Masato Kobayashi, *Applications of Ramanujan's work on Eisenstein series* (`arXiv:2304.13978v1`),
under standard Lean axioms inside `namespace Papers.«arxiv-2304.13978»`:

* `ramanujanPhi` ($\Phi_{r,s}$), `altRamanujanPhi` ($\widetilde{\Phi}_{r,s}$), double-series
  presentations, level-$2$ relation, Euler-operator recurrences, and iterated-operator forms.
* Ramanujan's six identities (`ramanujanPhi_one_two` through `ramanujanPhi_two_seven`, summarized
  in `ramanujanPhi_examples`), weighted-homogeneous polynomiality of $\Phi_{r,s}$ in $(P, Q, R)$
  for $1 \le r \le s$ with `Odd (r + s)` (`exists_mvPolynomial_ramanujanPhi`), and general
  polynomiality in $(P, Q, R)$ for all $0 \le r \le s$ with `Odd (r + s)`
  (`exists_mvPolynomial_ramanujanPhi_of_le`).

See `Papers/arxiv-2304.13978/HahnLambertMoments.lean` for Theorem `\label{tr}`, Corollary
`\label{t5}`, special values at $-e^{-\pi}$, and Section 2.4 counterexamples.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_13978

open Complex Filter Metric UpperHalfPlane ModularForm QSeries
open scoped MatrixGroups ModularForm Topology

/-! ### 1. Definitions, Convergence, Double Series, and Euler-Operator Recurrence -/

/-- Ramanujan's Lambert-moment series $\Phi_{r, s}(q) = \sum_{n=1}^{\infty} n^r \sigma_{s-r}(n) q^n$
(for $0 \le r \le s$ and $\lVert q \rVert < 1$, matching $\sum_{m, n \ge 1} m^r n^s q^{mn}$). -/
def ramanujanPhi (r s : ℕ) (q : ℂ) : ℂ :=
  ∑' n : ℕ+, (n : ℂ) ^ r * (ArithmeticFunction.sigma (s - r) n : ℂ) * q ^ (n : ℕ)

/-- Function-level defining formula for `ramanujanPhi`. -/
theorem ramanujanPhi_def (r s : ℕ) :
    ramanujanPhi r s = fun q ↦
      ∑' n : ℕ+, (n : ℂ) ^ r * (ArithmeticFunction.sigma (s - r) n : ℂ) * q ^ (n : ℕ) := by rfl

/-- Pointwise defining formula for `ramanujanPhi`. -/
@[simp, grind =]
theorem ramanujanPhi_apply (r s : ℕ) (q : ℂ) :
    ramanujanPhi r s q =
      ∑' n : ℕ+, (n : ℂ) ^ r * (ArithmeticFunction.sigma (s - r) n : ℂ) * q ^ (n : ℕ) := by rfl

/-- Hahn–Kobayashi's alternating Lambert-moment series
$\widetilde{\Phi}_{r, s}(q) = \sum_{n=1}^{\infty} n^r \widetilde{\sigma}_{s-r}(n) q^n$
(for $0 \le r \le s$ and $\lVert q \rVert < 1$). -/
def altRamanujanPhi (r s : ℕ) (q : ℂ) : ℂ :=
  ∑' n : ℕ+, (n : ℂ) ^ r * (altSigma (s - r) n : ℂ) * q ^ (n : ℕ)

/-- Function-level defining formula for `altRamanujanPhi`. -/
theorem altRamanujanPhi_def (r s : ℕ) :
    altRamanujanPhi r s = fun q ↦
      ∑' n : ℕ+, (n : ℂ) ^ r * (altSigma (s - r) n : ℂ) * q ^ (n : ℕ) := by rfl

/-- Pointwise defining formula for `altRamanujanPhi`. -/
@[simp, grind =]
theorem altRamanujanPhi_apply (r s : ℕ) (q : ℂ) :
    altRamanujanPhi r s q =
      ∑' n : ℕ+, (n : ℂ) ^ r * (altSigma (s - r) n : ℂ) * q ^ (n : ℕ) := by rfl

/-- Vanishing of `ramanujanPhi` at $q = 0$. -/
@[grind =]
theorem ramanujanPhi_zero (r s : ℕ) : ramanujanPhi r s 0 = 0 := by simp

/-- Vanishing of `altRamanujanPhi` at $q = 0$. -/
@[grind =]
theorem altRamanujanPhi_zero (r s : ℕ) : altRamanujanPhi r s 0 = 0 := by simp

/-- Equality of derivatives at an interior point of the unit disc from pointwise equality. -/
protected lemma deriv_eq_of_eq_on_ball {f g : ℂ → ℂ} {q : ℂ} (hq : ‖q‖ < 1)
    (h : ∀ w : ℂ, ‖w‖ < 1 → f w = g w) : deriv f q = deriv g q :=
  (Filter.EventuallyEq.deriv_eq <| by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hq)] with w hw
    exact h w (mem_ball_zero_iff.mp hw))

private lemma norm_altSigma_le_sigma (k n : ℕ) :
    ‖(altSigma k n : ℂ)‖ ≤ (ArithmeticFunction.sigma k n : ℝ) := by
  rw [cast_altSigma]
  calc ‖∑ d ∈ n.divisors, (-1 : ℂ) ^ (d - 1) * (d : ℂ) ^ k‖
      ≤ ∑ d ∈ n.divisors, ‖(-1 : ℂ) ^ (d - 1) * (d : ℂ) ^ k‖ := norm_sum_le _ _
    _ = ∑ d ∈ n.divisors, (d : ℝ) ^ k :=
        Finset.sum_congr rfl fun d _ ↦ by simp [norm_pow]
    _ = (ArithmeticFunction.sigma k n : ℝ) := by
        rw [ArithmeticFunction.sigma_apply, Nat.cast_sum]
        exact Finset.sum_congr rfl fun d _ ↦ by rw [Nat.cast_pow]

/-- Summability of $n^m \rho^n$ over $n \in \mathbb{N}^+$ for $0 \le \rho < 1$. -/
protected lemma summable_pnat_pow_mul_geom (m : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable fun n : ℕ+ ↦ (n : ℝ) ^ m * ρ ^ (n : ℕ) := by
  have hρn : ‖ρ‖ < 1 := by rwa [Real.norm_of_nonneg hρ0]
  refine ((summable_norm_pow_mul_geometric_of_norm_lt_one m hρn).comp_injective
    PNat.coe_injective).congr fun n ↦
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hρ0 _))

/-- Polynomial growth bound $\lVert n^r \sigma_k(n) \rVert \le n^{r + k + 1}$. -/
protected lemma norm_coeff_sigma_le (r k : ℕ) (n : ℕ+) :
    ‖(n : ℂ) ^ r * (ArithmeticFunction.sigma k n : ℂ)‖ ≤ (n : ℝ) ^ (r + k + 1) := by
  rw [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast,
    show r + k + 1 = r + (k + 1) by omega, pow_add]
  exact mul_le_mul_of_nonneg_left
    (mod_cast ArithmeticFunction.sigma_le_pow_succ k n) (by positivity)

/-- Polynomial growth bound $\lVert n^r \widetilde{\sigma}_k(n) \rVert \le n^{r + k + 1}$. -/
protected lemma norm_coeff_altSigma_le (r k : ℕ) (n : ℕ+) :
    ‖(n : ℂ) ^ r * (altSigma k n : ℂ)‖ ≤ (n : ℝ) ^ (r + k + 1) := by
  calc ‖(n : ℂ) ^ r * (altSigma k n : ℂ)‖
      = ‖(n : ℂ) ^ r‖ * ‖(altSigma k n : ℂ)‖ := norm_mul _ _
    _ ≤ ‖(n : ℂ) ^ r‖ * (ArithmeticFunction.sigma k n : ℝ) := by
        gcongr; exact norm_altSigma_le_sigma k n
    _ = ‖(n : ℂ) ^ r * (ArithmeticFunction.sigma k n : ℂ)‖ := by rw [norm_mul, Complex.norm_natCast]
    _ ≤ (n : ℝ) ^ (r + k + 1) := Papers.arxiv_2304_13978.norm_coeff_sigma_le r k n

/-- Absolute summability of the defining series of `ramanujanPhi r s q` for $\lVert q \rVert < 1$.
-/
theorem summable_ramanujanPhi_term (r s : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ+ ↦
      (n : ℂ) ^ r * (ArithmeticFunction.sigma (s - r) n : ℂ) * q ^ (n : ℕ) :=
  (arxiv_2304_13978.summable_pnat_pow_mul_geom
    (r + (s - r) + 1) (norm_nonneg q) hq).of_norm_bounded fun n ↦ by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right
      (arxiv_2304_13978.norm_coeff_sigma_le r (s - r) n) (by positivity)

/-- Absolute summability of the defining series of `altRamanujanPhi r s q` for
$\lVert q \rVert < 1$. -/
theorem summable_altRamanujanPhi_term (r s : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ+ ↦ (n : ℂ) ^ r * (altSigma (s - r) n : ℂ) * q ^ (n : ℕ) :=
  (arxiv_2304_13978.summable_pnat_pow_mul_geom
    (r + (s - r) + 1) (norm_nonneg q) hq).of_norm_bounded fun n ↦ by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right
      (arxiv_2304_13978.norm_coeff_altSigma_le r (s - r) n) (by positivity)

private lemma analyticOnNhd_tsum_pnat {c : ℕ+ → ℂ} {m : ℕ} (hc : ∀ n : ℕ+, ‖c n‖ ≤ (n : ℝ) ^ m) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ ∑' n : ℕ+, c n * w ^ (n : ℕ)) (Metric.ball (0 : ℂ) 1) := by
  refine DifferentiableOn.analyticOnNhd (fun q hq ↦ ?_) Metric.isOpen_ball
  have hqn : ‖q‖ < 1 := mem_ball_zero_iff.mp hq
  let ρ : ℝ := (‖q‖ + 1) / 2
  have hqρ : q ∈ Metric.ball (0 : ℂ) ρ := mem_ball_zero_iff.mpr (by dsimp [ρ]; linarith)
  have hdiff := Complex.differentiableOn_tsum_of_summable_norm
    (arxiv_2304_13978.summable_pnat_pow_mul_geom
      m (by positivity : (0 : ℝ) ≤ ρ) (by dsimp [ρ]; linarith))
    (fun n ↦ (by fun_prop : Differentiable ℂ (fun w : ℂ ↦ c n * w ^ (n : ℕ))).differentiableOn)
    Metric.isOpen_ball (fun n w hw ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_mul (hc n) (pow_le_pow_left₀ (norm_nonneg w) (mem_ball_zero_iff.mp hw).le _)
        (by positivity) (by positivity))
  exact (hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hqρ)).differentiableWithinAt

/-- Complex analyticity of `ramanujanPhi r s` on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_ramanujanPhi (r s : ℕ) :
    AnalyticOnNhd ℂ (ramanujanPhi r s) (Metric.ball (0 : ℂ) 1) := by
  rw [ramanujanPhi_def]
  exact analyticOnNhd_tsum_pnat (arxiv_2304_13978.norm_coeff_sigma_le r (s - r))

/-- Complex analyticity of `altRamanujanPhi r s` on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_altRamanujanPhi (r s : ℕ) :
    AnalyticOnNhd ℂ (altRamanujanPhi r s) (Metric.ball (0 : ℂ) 1) := by
  rw [altRamanujanPhi_def]
  exact analyticOnNhd_tsum_pnat (arxiv_2304_13978.norm_coeff_altSigma_le r (s - r))

private lemma mul_deriv_tsum_pnat {c : ℕ+ → ℂ} {m : ℕ}
    (hc : ∀ n : ℕ+, ‖c n‖ ≤ (n : ℝ) ^ m) {q : ℂ} (hq : ‖q‖ < 1) :
    q * deriv (fun w : ℂ ↦ ∑' n : ℕ+, c n * w ^ (n : ℕ)) q =
      ∑' n : ℕ+, (n : ℂ) * c n * q ^ (n : ℕ) := by
  let ρ : ℝ := (‖q‖ + 1) / 2
  have hqρ : q ∈ Metric.ball (0 : ℂ) ρ := mem_ball_zero_iff.mpr (by dsimp [ρ]; linarith)
  have hderiv := Complex.hasSum_deriv_of_summable_norm
    (arxiv_2304_13978.summable_pnat_pow_mul_geom
      m (by positivity : (0 : ℝ) ≤ ρ) (by dsimp [ρ]; linarith))
    (fun n ↦ (by fun_prop : Differentiable ℂ (fun w : ℂ ↦ c n * w ^ (n : ℕ))).differentiableOn)
    Metric.isOpen_ball (fun n w hw ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_mul (hc n) (pow_le_pow_left₀ (norm_nonneg w) (mem_ball_zero_iff.mp hw).le _)
        (by positivity) (by positivity))
    hqρ
  refine ((hderiv.mul_left q).congr_fun fun n ↦ ?_).tsum_eq.symm
  have hdt : HasDerivAt (fun w : ℂ ↦ c n * w ^ (n : ℕ))
      (c n * ((n : ℂ) * q ^ ((n : ℕ) - 1))) q :=
    ((hasDerivAt_pow (n : ℕ) q).const_mul (c n)).congr_deriv (by ring)
  rw [hdt.deriv]
  have hpow : q * q ^ ((n : ℕ) - 1) = q ^ (n : ℕ) := by rw [← pow_succ', Nat.sub_add_cancel n.pos]
  symm
  calc q * (c n * ((n : ℂ) * q ^ ((n : ℕ) - 1)))
      = (n : ℂ) * c n * (q * q ^ ((n : ℕ) - 1)) := by ring
    _ = (n : ℂ) * c n * q ^ (n : ℕ) := by rw [hpow]

/-- Euler-operator recurrence $q \frac{d}{dq} \Phi_{r, s}(q) = \Phi_{r+1, s+1}(q)$ for
$\lVert q \rVert < 1$. -/
theorem mul_deriv_ramanujanPhi (r s : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    q * deriv (ramanujanPhi r s) q = ramanujanPhi (r + 1) (s + 1) q := by
  rw [ramanujanPhi_def,
    mul_deriv_tsum_pnat (arxiv_2304_13978.norm_coeff_sigma_le r (s - r)) hq,
    ramanujanPhi_apply]
  exact tsum_congr fun n ↦ by rw [Nat.succ_sub_succ_eq_sub, pow_succ']; ring

/-- Euler-operator recurrence $q \frac{d}{dq} \widetilde{\Phi}_{r, s}(q) =
\widetilde{\Phi}_{r+1, s+1}(q)$ for $\lVert q \rVert < 1$. -/
theorem mul_deriv_altRamanujanPhi (r s : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    q * deriv (altRamanujanPhi r s) q = altRamanujanPhi (r + 1) (s + 1) q := by
  rw [altRamanujanPhi_def,
    mul_deriv_tsum_pnat (arxiv_2304_13978.norm_coeff_altSigma_le r (s - r)) hq,
    altRamanujanPhi_apply]
  exact tsum_congr fun n ↦ by rw [Nat.succ_sub_succ_eq_sub, pow_succ']; ring

private lemma iterated_eulerOp_of_step (Φ : ℕ → ℕ → ℂ → ℂ)
    (hstep : ∀ r s : ℕ, ∀ q : ℂ, ‖q‖ < 1 → q * deriv (Φ r s) q = Φ (r + 1) (s + 1) q)
    (k : ℕ) : ∀ r : ℕ, ∀ q : ℂ, ‖q‖ < 1 →
      Φ r (r + k) q = ((fun f : ℂ → ℂ ↦ fun w ↦ w * deriv f w)^[r] (Φ 0 k)) q := by
  intro r
  induction r with
  | zero => intro q _; simp
  | succ r ih =>
    intro q hq
    rw [Function.iterate_succ_apply',
      arxiv_2304_13978.deriv_eq_of_eq_on_ball hq (fun w hw ↦ (ih w hw).symm),
      hstep r (r + k) q hq]
    congr 1; omega

/-- Iterated Euler-operator presentation of $\Phi_{r, s}$ on $\lVert q \rVert < 1$ with shifted
divisor subscript $s - r$. -/
theorem ramanujanPhi_eq_iterated_eulerOp {r s : ℕ} (hrs : r ≤ s) {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanPhi r s q =
      ((fun f : ℂ → ℂ ↦ fun w ↦ w * deriv f w)^[r]
        (fun w ↦ ∑' n : ℕ+, (ArithmeticFunction.sigma (s - r) n : ℂ) * w ^ (n : ℕ))) q := by
  have hbase : (fun w ↦ ∑' n : ℕ+, (ArithmeticFunction.sigma (s - r) n : ℂ) * w ^ (n : ℕ)) =
      ramanujanPhi 0 (s - r) := by ext w; simp
  rw [hbase, ← iterated_eulerOp_of_step ramanujanPhi (fun a b w hw ↦ mul_deriv_ramanujanPhi a b hw)
    (s - r) r q hq, Nat.add_sub_cancel' hrs]

/-- Iterated Euler-operator presentation of $\widetilde{\Phi}_{r, s}$ on $\lVert q \rVert < 1$
with shifted divisor subscript $s - r$. -/
theorem altRamanujanPhi_eq_iterated_eulerOp {r s : ℕ} (hrs : r ≤ s) {q : ℂ} (hq : ‖q‖ < 1) :
    altRamanujanPhi r s q =
      ((fun f : ℂ → ℂ ↦ fun w ↦ w * deriv f w)^[r]
        (fun w ↦ ∑' n : ℕ+, (altSigma (s - r) n : ℂ) * w ^ (n : ℕ))) q := by
  have hbase : (fun w ↦ ∑' n : ℕ+, (altSigma (s - r) n : ℂ) * w ^ (n : ℕ)) =
      altRamanujanPhi 0 (s - r) := by ext w; simp
  rw [hbase, ← iterated_eulerOp_of_step altRamanujanPhi
    (fun a b w hw ↦ mul_deriv_altRamanujanPhi a b hw) (s - r) r q hq, Nat.add_sub_cancel' hrs]

/-- Absolute summability of the double Lambert series $(m, n) \mapsto m^r n^s q^{mn}$ on
$\mathbb{N}^+ \times \mathbb{N}^+$ for $\lVert q \rVert < 1$. -/
protected lemma summable_prod_pnat_moment (r s : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ+ × ℕ+ ↦
      ‖(p.1 : ℂ) ^ r * (p.2 : ℂ) ^ s * q ^ ((p.1 : ℕ) * (p.2 : ℕ))‖ := by
  have hsigma : Summable fun c : (n : ℕ+) × (n : ℕ).divisorsAntidiagonal ↦
      ‖((c.2.1.1 : ℂ) ^ r * (c.2.1.2 : ℂ) ^ s) * q ^ (c.2.1.1 * c.2.1.2)‖ := by
    rw [summable_sigma_of_nonneg fun _ ↦ norm_nonneg _]
    refine ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    simp only [tsum_fintype, Finset.univ_eq_attach]
    refine (arxiv_2304_13978.summable_pnat_pow_mul_geom
      (r + s + 1) (norm_nonneg q) hq).of_nonneg_of_le
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [(n : ℕ).divisorsAntidiagonal.sum_attach fun x ↦
        ‖((x.1 : ℂ) ^ r * (x.2 : ℂ) ^ s) * q ^ (x.1 * x.2)‖,
      Nat.sum_divisorsAntidiagonal fun m d ↦ ‖((m : ℂ) ^ r * (d : ℂ) ^ s) * q ^ (m * d)‖]
    have hle : (∑ m ∈ (n : ℕ).divisors,
        ‖((m : ℂ) ^ r * (((n : ℕ) / m : ℕ) : ℂ) ^ s) * q ^ (m * ((n : ℕ) / m))‖) ≤
        ∑ _ ∈ (n : ℕ).divisors, (n : ℝ) ^ (r + s) * ‖q‖ ^ (n : ℕ) := by
      refine Finset.sum_le_sum fun m hm ↦ ?_
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm), norm_mul, norm_mul, norm_pow, norm_pow,
        norm_pow, Complex.norm_natCast, Complex.norm_natCast]
      have h1 : (m : ℝ) ^ r ≤ (n : ℝ) ^ r :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.divisor_le hm)) r
      have h2 : (((n : ℕ) / m : ℕ) : ℝ) ^ s ≤ (n : ℝ) ^ s :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.div_le_self _ _)) s
      exact mul_le_mul_of_nonneg_right
        (by rw [pow_add]; exact mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity)
    refine hle.trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.card_divisors_le_self n)) (by positivity)
  let e : ((n : ℕ+) × (n : ℕ).divisorsAntidiagonal) ≃ ℕ+ × ℕ+ :=
    { toFun := fun c ↦
        (⟨c.2.1.1, Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal c.2.2)⟩,
         ⟨c.2.1.2, Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal c.2.2)⟩)
      invFun := fun p ↦
        ⟨p.1 * p.2, ⟨(p.1, p.2), Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, (p.1 * p.2).pos.ne'⟩⟩⟩
      left_inv := fun ⟨⟨n, hn⟩, ⟨⟨a, b⟩, hab⟩⟩ ↦ by
        have hmul : a * b = n := (Nat.mem_divisorsAntidiagonal.mp hab).1
        subst hmul; rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  exact (e.summable_iff.mp (hsigma.congr fun _ ↦ rfl)).congr fun _ ↦ rfl

private lemma summable_prod_snd {α β : Type*} {f : α × β → ℂ} (hf : Summable f) (a : α) :
    Summable fun b ↦ f (a, b) :=
  hf.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2

/-- Double-series identity $\Phi_{r, s}(q) = \sum_{m, n = 1}^{\infty} m^r n^s q^{mn}$ for
$0 \le r \le s$ and $\lVert q \rVert < 1$. -/
theorem ramanujanPhi_eq_double_tsum {r s : ℕ} (hrs : r ≤ s) {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanPhi r s q =
      ∑' m : ℕ+, ∑' n : ℕ+, (m : ℂ) ^ r * (n : ℂ) ^ s * q ^ ((m : ℕ) * (n : ℕ)) := by
  have hs : Summable fun p : ℕ+ × ℕ+ ↦
      (p.1 : ℂ) ^ r * (p.2 : ℂ) ^ s * q ^ ((p.1 : ℕ) * (p.2 : ℕ)) :=
    (arxiv_2304_13978.summable_prod_pnat_moment r s hq).of_norm
  have hdiag := hs.hasSum.sum_divisorsAntidiagonal
    (f := fun m n ↦ (m : ℂ) ^ r * (n : ℂ) ^ s * q ^ (m * n))
  rw [← hs.tsum_prod' (summable_prod_snd hs), ← hdiag.tsum_eq, ramanujanPhi_apply]
  refine tsum_congr fun k ↦ ?_
  rw [Nat.sum_divisorsAntidiagonal fun m d ↦ (m : ℂ) ^ r * (d : ℂ) ^ s * q ^ (m * d),
    ArithmeticFunction.sigma_apply, Nat.cast_sum, Finset.mul_sum, Finset.sum_mul,
    ← Nat.sum_div_divisors (f := fun d ↦
      (k : ℂ) ^ r * ((d ^ (s - r) : ℕ) : ℂ) * q ^ (k : ℕ))]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hkm : m * ((k : ℕ) / m) = (k : ℕ) := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm)
  have hkmC : (m : ℂ) * (((k : ℕ) / m : ℕ) : ℂ) = (k : ℂ) := by exact_mod_cast hkm
  have hexp : (((k : ℕ) / m : ℕ) : ℂ) ^ r * (((k : ℕ) / m : ℕ) : ℂ) ^ (s - r) =
      (((k : ℕ) / m : ℕ) : ℂ) ^ s := by rw [← pow_add, Nat.add_sub_cancel' hrs]
  rw [hkm, Nat.cast_pow, ← hkmC, mul_pow]
  linear_combination (m : ℂ) ^ r * q ^ (k : ℕ) * hexp

/-- Alternating double-series identity
$\widetilde{\Phi}_{r, s}(q) = \sum_{m, n = 1}^{\infty} (-1)^{n - 1} m^r n^s q^{mn}$ for
$0 \le r \le s$ and $\lVert q \rVert < 1$. -/
theorem altRamanujanPhi_eq_double_tsum {r s : ℕ} (hrs : r ≤ s) {q : ℂ} (hq : ‖q‖ < 1) :
    altRamanujanPhi r s q =
      ∑' m : ℕ+, ∑' n : ℕ+,
        (-1 : ℂ) ^ ((n : ℕ) - 1) * (m : ℂ) ^ r * (n : ℂ) ^ s * q ^ ((m : ℕ) * (n : ℕ)) := by
  have hs : Summable fun p : ℕ+ × ℕ+ ↦
      (-1 : ℂ) ^ ((p.2 : ℕ) - 1) * (p.1 : ℂ) ^ r * (p.2 : ℂ) ^ s * q ^ ((p.1 : ℕ) * (p.2 : ℕ)) :=
    (arxiv_2304_13978.summable_prod_pnat_moment r s hq).of_norm_bounded fun p ↦ by simp [norm_pow]
  have hdiag := hs.hasSum.sum_divisorsAntidiagonal
    (f := fun m n ↦ (-1 : ℂ) ^ (n - 1) * (m : ℂ) ^ r * (n : ℂ) ^ s * q ^ (m * n))
  rw [← hs.tsum_prod' (summable_prod_snd hs), ← hdiag.tsum_eq, altRamanujanPhi_apply]
  refine tsum_congr fun k ↦ ?_
  rw [Nat.sum_divisorsAntidiagonal fun m d ↦
      (-1 : ℂ) ^ (d - 1) * (m : ℂ) ^ r * (d : ℂ) ^ s * q ^ (m * d),
    cast_altSigma, Finset.mul_sum, Finset.sum_mul,
    ← Nat.sum_div_divisors (f := fun d ↦
      (k : ℂ) ^ r * ((-1 : ℂ) ^ (d - 1) * (d : ℂ) ^ (s - r)) * q ^ (k : ℕ))]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hkm : m * ((k : ℕ) / m) = (k : ℕ) := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm)
  have hkmC : (m : ℂ) * (((k : ℕ) / m : ℕ) : ℂ) = (k : ℂ) := by exact_mod_cast hkm
  have hexp : (((k : ℕ) / m : ℕ) : ℂ) ^ r * (((k : ℕ) / m : ℕ) : ℂ) ^ (s - r) =
      (((k : ℕ) / m : ℕ) : ℂ) ^ s := by rw [← pow_add, Nat.add_sub_cancel' hrs]
  rw [hkm, ← hkmC, mul_pow]
  linear_combination (-1 : ℂ) ^ ((k : ℕ) / m - 1) * (m : ℂ) ^ r * q ^ (k : ℕ) * hexp

/-- Level-$2$ identity $\widetilde{\Phi}_{r, s}(q) = \Phi_{r, s}(q) - 2^{s+1} \Phi_{r, s}(q^2)$
for $r \le s$ and $\lVert q \rVert < 1$. -/
theorem altRamanujanPhi_eq_ramanujanPhi_sub {r s : ℕ} (hrs : r ≤ s) {q : ℂ} (hq : ‖q‖ < 1) :
    altRamanujanPhi r s q = ramanujanPhi r s q - (2 : ℂ) ^ (s + 1) * ramanujanPhi r s (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hs1 := summable_ramanujanPhi_term r s hq
  have hs2 := summable_ramanujanPhi_term r s hq2
  let f : ℕ+ → ℂ := fun n ↦ if 2 ∣ (n : ℕ) then
    (((n : ℕ) / 2 : ℕ) : ℂ) ^ r * (ArithmeticFunction.sigma (s - r) ((n : ℕ) / 2) : ℂ) *
      q ^ (n : ℕ) else 0
  have hev : HasSum f (ramanujanPhi r s (q ^ 2)) := by
    have hinj : Function.Injective (fun m : ℕ+ ↦ (2 : ℕ+) * m) := fun a b hab ↦
      Subtype.ext (Nat.eq_of_mul_eq_mul_left two_pos (congrArg Subtype.val hab))
    have hcomp : f ∘ (fun m : ℕ+ ↦ (2 : ℕ+) * m) = fun m : ℕ+ ↦
        (m : ℂ) ^ r * (ArithmeticFunction.sigma (s - r) m : ℂ) * (q ^ 2) ^ (m : ℕ) := by
      ext m
      have h2m : 2 ∣ 2 * (m : ℕ) := ⟨(m : ℕ), rfl⟩
      simp only [Function.comp_apply, f, PNat.mul_coe, PNat.val_ofNat,
        ite_eq_left_iff.mpr fun h ↦ absurd h2m h,
        Nat.mul_div_cancel_left (m : ℕ) two_pos, pow_mul]
    refine (hinj.hasSum_iff fun n hn ↦ ?_).mp
      (by rw [hcomp, ramanujanPhi_apply]; exact hs2.hasSum)
    have hndvd : ¬ 2 ∣ (n : ℕ) := fun ⟨m, hm⟩ ↦ by
      rcases m with _ | m
      · simp at hm
      · exact hn ⟨⟨m + 1, Nat.succ_pos m⟩, Subtype.ext hm.symm⟩
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hndvd
  have hsub : HasSum (fun n : ℕ+ ↦
      (n : ℂ) ^ r * (ArithmeticFunction.sigma (s - r) n : ℂ) * q ^ (n : ℕ) -
        (2 : ℂ) ^ (s + 1) * f n)
      (ramanujanPhi r s q - (2 : ℂ) ^ (s + 1) * ramanujanPhi r s (q ^ 2)) := by
    rw [ramanujanPhi_apply (q := q)]
    exact hs1.hasSum.sub (hev.mul_left ((2 : ℂ) ^ (s + 1)))
  rw [altRamanujanPhi_apply]
  refine (hsub.congr_fun fun n ↦ ?_).tsum_eq
  dsimp only [f]
  rw [altSigma_eq_sigma_sub (s - r) n]
  split_ifs with h2
  · have hn2 : (2 : ℂ) * (((n : ℕ) / 2 : ℕ) : ℂ) = (n : ℂ) := by
      exact_mod_cast Nat.mul_div_cancel' h2
    have hpow2 : (2 : ℂ) ^ (s + 1) = (2 : ℂ) ^ r * (2 : ℂ) ^ (s - r + 1) := by
      rw [← pow_add, show r + (s - r + 1) = s + 1 by omega]
    push_cast; rw [hpow2, ← hn2, mul_pow]; ring
  · push_cast; ring

/-! ### 2. Ramanujan's Six Examples -/

private lemma ramanujanPhi_zero_one {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanPhi 0 1 q = (1 - ramanujanP q) / 24 := by
  have hP := ramanujanP_eq_tsum hq
  rw [ramanujanPhi_apply]; simp only [Nat.sub_zero, pow_zero, one_mul]
  linear_combination (1 / 24 : ℂ) * hP

private lemma ramanujanPhi_zero_three {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanPhi 0 3 q = (ramanujanQ q - 1) / 240 := by
  have hQ := ramanujanQ_eq_tsum hq
  rw [ramanujanPhi_apply]; simp only [Nat.sub_zero, pow_zero, one_mul]
  linear_combination -(1 / 240 : ℂ) * hQ

private lemma ramanujanPhi_zero_five {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanPhi 0 5 q = (1 - ramanujanR q) / 504 := by
  have hR := ramanujanR_eq_tsum hq
  rw [ramanujanPhi_apply]; simp only [Nat.sub_zero, pow_zero, one_mul]
  linear_combination (1 / 504 : ℂ) * hR

/-- Ramanujan's identity $288 \Phi_{1, 2}(q) = Q(q) - P(q)^2$ on $\lVert q \rVert < 1$. -/
theorem ramanujanPhi_one_two {q : ℂ} (hq : ‖q‖ < 1) :
    288 * ramanujanPhi 1 2 q = ramanujanQ q - ramanujanP q ^ 2 := by
  have h1 := mul_deriv_ramanujanPhi 0 1 hq
  rw [arxiv_2304_13978.deriv_eq_of_eq_on_ball hq (fun _ hw ↦ ramanujanPhi_zero_one hw),
    deriv_div_const, deriv_const_sub] at h1
  linear_combination 288 * h1.symm - 12 * mul_deriv_ramanujanP hq

/-- Ramanujan's identity $720 \Phi_{1, 4}(q) = P(q) Q(q) - R(q)$ on $\lVert q \rVert < 1$. -/
theorem ramanujanPhi_one_four {q : ℂ} (hq : ‖q‖ < 1) :
    720 * ramanujanPhi 1 4 q = ramanujanP q * ramanujanQ q - ramanujanR q := by
  have h1 := mul_deriv_ramanujanPhi 0 3 hq
  rw [arxiv_2304_13978.deriv_eq_of_eq_on_ball hq (fun _ hw ↦ ramanujanPhi_zero_three hw),
    deriv_div_const, deriv_sub_const] at h1
  linear_combination 720 * h1.symm + 3 * mul_deriv_ramanujanQ hq

/-- Ramanujan's identity $1008 \Phi_{1, 6}(q) = Q(q)^2 - P(q) R(q)$ on $\lVert q \rVert < 1$. -/
theorem ramanujanPhi_one_six {q : ℂ} (hq : ‖q‖ < 1) :
    1008 * ramanujanPhi 1 6 q = ramanujanQ q ^ 2 - ramanujanP q * ramanujanR q := by
  have h1 := mul_deriv_ramanujanPhi 0 5 hq
  rw [arxiv_2304_13978.deriv_eq_of_eq_on_ball hq (fun _ hw ↦ ramanujanPhi_zero_five hw),
    deriv_div_const, deriv_const_sub] at h1
  linear_combination 1008 * h1.symm - 2 * mul_deriv_ramanujanR hq

/-- Ramanujan's identity $1728 \Phi_{2, 3}(q) = 3 P(q) Q(q) - 2 R(q) - P(q)^3$ on
$\lVert q \rVert < 1$. -/
theorem ramanujanPhi_two_three {q : ℂ} (hq : ‖q‖ < 1) :
    1728 * ramanujanPhi 2 3 q =
      3 * ramanujanP q * ramanujanQ q - 2 * ramanujanR q - ramanujanP q ^ 3 := by
  have h1 := mul_deriv_ramanujanPhi 1 2 hq
  have hd : HasDerivAt (fun w : ℂ ↦ (ramanujanQ w - ramanujanP w ^ 2) / 288)
      ((deriv ramanujanQ q - 2 * ramanujanP q ^ (2 - 1) * deriv ramanujanP q) / 288) q :=
    ((differentiableAt_ramanujanQ hq).hasDerivAt.sub
      ((differentiableAt_ramanujanP hq).hasDerivAt.pow 2)).div_const 288
  rw [arxiv_2304_13978.deriv_eq_of_eq_on_ball
    (g := fun w : ℂ ↦ (ramanujanQ w - ramanujanP w ^ 2) / 288) hq
    (fun _ hw ↦ by linear_combination (1 / 288 : ℂ) * ramanujanPhi_one_two hw), hd.deriv] at h1
  linear_combination 1728 * h1.symm + 6 * mul_deriv_ramanujanQ hq -
    12 * ramanujanP q * mul_deriv_ramanujanP hq

/-- Ramanujan's identity $1728 \Phi_{2, 5}(q) = P(q)^2 Q(q) - 2 P(q) R(q) + Q(q)^2$ on
$\lVert q \rVert < 1$. -/
theorem ramanujanPhi_two_five {q : ℂ} (hq : ‖q‖ < 1) :
    1728 * ramanujanPhi 2 5 q =
      ramanujanP q ^ 2 * ramanujanQ q - 2 * ramanujanP q * ramanujanR q + ramanujanQ q ^ 2 := by
  have h1 := mul_deriv_ramanujanPhi 1 4 hq
  have hd : HasDerivAt (fun w : ℂ ↦ (ramanujanP w * ramanujanQ w - ramanujanR w) / 720)
      ((deriv ramanujanP q * ramanujanQ q + ramanujanP q * deriv ramanujanQ q -
        deriv ramanujanR q) / 720) q :=
    (((differentiableAt_ramanujanP hq).hasDerivAt.mul
      (differentiableAt_ramanujanQ hq).hasDerivAt).sub
      (differentiableAt_ramanujanR hq).hasDerivAt).div_const 720
  rw [arxiv_2304_13978.deriv_eq_of_eq_on_ball
    (g := fun w : ℂ ↦ (ramanujanP w * ramanujanQ w - ramanujanR w) / 720) hq
    (fun _ hw ↦ by linear_combination (1 / 720 : ℂ) * ramanujanPhi_one_four hw), hd.deriv] at h1
  linear_combination 1728 * h1.symm + (12 / 5 : ℂ) * ramanujanQ q * mul_deriv_ramanujanP hq +
    (12 / 5 : ℂ) * ramanujanP q * mul_deriv_ramanujanQ hq - (12 / 5 : ℂ) * mul_deriv_ramanujanR hq

/-- Ramanujan's identity $1728 \Phi_{2, 7}(q) = 2 P(q) Q(q)^2 - P(q)^2 R(q) - Q(q) R(q)$ on
$\lVert q \rVert < 1$. -/
theorem ramanujanPhi_two_seven {q : ℂ} (hq : ‖q‖ < 1) :
    1728 * ramanujanPhi 2 7 q =
      2 * ramanujanP q * ramanujanQ q ^ 2 - ramanujanP q ^ 2 * ramanujanR q -
        ramanujanQ q * ramanujanR q := by
  have h1 := mul_deriv_ramanujanPhi 1 6 hq
  have hd : HasDerivAt (fun w : ℂ ↦ (ramanujanQ w ^ 2 - ramanujanP w * ramanujanR w) / 1008)
      ((2 * ramanujanQ q ^ (2 - 1) * deriv ramanujanQ q -
        (deriv ramanujanP q * ramanujanR q + ramanujanP q * deriv ramanujanR q)) / 1008) q :=
    (((differentiableAt_ramanujanQ hq).hasDerivAt.pow 2).sub
      ((differentiableAt_ramanujanP hq).hasDerivAt.mul
        (differentiableAt_ramanujanR hq).hasDerivAt)).div_const 1008
  rw [arxiv_2304_13978.deriv_eq_of_eq_on_ball
    (g := fun w : ℂ ↦ (ramanujanQ w ^ 2 - ramanujanP w * ramanujanR w) / 1008) hq
    (fun _ hw ↦ by linear_combination (1 / 1008 : ℂ) * ramanujanPhi_one_six hw), hd.deriv] at h1
  linear_combination 1728 * h1.symm + (24 / 7 : ℂ) * ramanujanQ q * mul_deriv_ramanujanQ hq -
    (12 / 7 : ℂ) * ramanujanR q * mul_deriv_ramanujanP hq -
    (12 / 7 : ℂ) * ramanujanP q * mul_deriv_ramanujanR hq

/-- Summary of Ramanujan's six Lambert-moment polynomial identities on $\lVert q \rVert < 1$. -/
theorem ramanujanPhi_examples {q : ℂ} (hq : ‖q‖ < 1) :
    288 * ramanujanPhi 1 2 q = ramanujanQ q - ramanujanP q ^ 2 ∧
      720 * ramanujanPhi 1 4 q = ramanujanP q * ramanujanQ q - ramanujanR q ∧
      1008 * ramanujanPhi 1 6 q = ramanujanQ q ^ 2 - ramanujanP q * ramanujanR q ∧
      1728 * ramanujanPhi 2 3 q =
        3 * ramanujanP q * ramanujanQ q - 2 * ramanujanR q - ramanujanP q ^ 3 ∧
      1728 * ramanujanPhi 2 5 q =
        ramanujanP q ^ 2 * ramanujanQ q - 2 * ramanujanP q * ramanujanR q + ramanujanQ q ^ 2 ∧
      1728 * ramanujanPhi 2 7 q =
        2 * ramanujanP q * ramanujanQ q ^ 2 - ramanujanP q ^ 2 * ramanujanR q -
          ramanujanQ q * ramanujanR q :=
  ⟨ramanujanPhi_one_two hq, ramanujanPhi_one_four hq, ramanujanPhi_one_six hq,
    ramanujanPhi_two_three hq, ramanujanPhi_two_five hq, ramanujanPhi_two_seven hq⟩

/-! ### 3. Weighted-Homogeneous Differential Algebra and Polynomiality -/

private lemma exists_weighted_step {n : ℕ} (w : Fin n → ℕ)
    (v : Fin n → ℂ → ℂ) (D : Fin n → MvPolynomial (Fin n) ℚ)
    (hv_diff : ∀ i, ∀ q : ℂ, ‖q‖ < 1 → DifferentiableAt ℂ (v i) q)
    (hv_ode : ∀ i, ∀ q : ℂ, ‖q‖ < 1 →
      q * deriv (v i) q = MvPolynomial.aeval (fun j ↦ v j q) (D i))
    (hD_wh : ∀ i, MvPolynomial.IsWeightedHomogeneous w (D i) (w i + 2))
    {d : ℕ} (P : MvPolynomial (Fin n) ℚ) (hP : MvPolynomial.IsWeightedHomogeneous w P d) :
    ∃ Q : MvPolynomial (Fin n) ℚ,
      MvPolynomial.IsWeightedHomogeneous w Q (d + 2) ∧
      ∀ q : ℂ, ‖q‖ < 1 →
        q * deriv (fun z ↦ MvPolynomial.aeval (fun j ↦ v j z) P) q =
          MvPolynomial.aeval (fun j ↦ v j q) Q := by
  have hchain : ∀ R : MvPolynomial (Fin n) ℚ, ∀ q : ℂ, ‖q‖ < 1 →
      DifferentiableAt ℂ (fun z ↦ MvPolynomial.aeval (fun j ↦ v j z) R) q ∧
      q * deriv (fun z ↦ MvPolynomial.aeval (fun j ↦ v j z) R) q =
        MvPolynomial.aeval (fun j ↦ v j q) (∑ i : Fin n, MvPolynomial.pderiv i R * D i) := by
    intro R
    induction R using MvPolynomial.induction_on with
    | C a =>
      intro q _
      exact ⟨by simp only [MvPolynomial.aeval_C]; exact differentiableAt_const _, by simp⟩
    | add p₁ p₂ ih₁ ih₂ =>
      intro q hq
      obtain ⟨hd₁, heq₁⟩ := ih₁ q hq; obtain ⟨hd₂, heq₂⟩ := ih₂ q hq
      refine ⟨by simp only [map_add]; exact hd₁.fun_add hd₂, ?_⟩
      simp only [map_add, deriv_fun_add hd₁ hd₂, mul_add, heq₁, heq₂, Finset.sum_add_distrib,
        add_mul]
    | mul_X p i ih =>
      intro q hq
      obtain ⟨hdp, heqp⟩ := ih q hq; have hdi := hv_diff i q hq
      refine ⟨by simp only [map_mul, MvPolynomial.aeval_X]; exact hdp.fun_mul hdi, ?_⟩
      simp only [map_mul, MvPolynomial.aeval_X, deriv_fun_mul hdp hdi, mul_add,
        MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, add_mul,
        Finset.sum_add_distrib, map_sum, map_add]
      have h1 : q * (deriv (fun z ↦ MvPolynomial.aeval (fun j ↦ v j z) p) q * v i q) =
          ∑ j : Fin n, MvPolynomial.aeval (fun k ↦ v k q) (MvPolynomial.pderiv j p) * v i q *
            MvPolynomial.aeval (fun k ↦ v k q) (D j) := by
        rw [← mul_assoc, heqp, map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul]; ring
      have h2 : q * (MvPolynomial.aeval (fun j ↦ v j q) p * deriv (v i) q) =
          ∑ j : Fin n, MvPolynomial.aeval (fun k ↦ v k q) p *
            MvPolynomial.aeval (fun k ↦ v k q) (if i = j then (1 : MvPolynomial (Fin n) ℚ) else 0)
            * MvPolynomial.aeval (fun k ↦ v k q) (D j) := by
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, map_one, mul_one, ← hv_ode i q hq]; ring
        · intro j _ hji; simp [hji.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [h1, h2]
  refine ⟨∑ i : Fin n, MvPolynomial.pderiv i P * D i, ?_, fun q hq ↦ (hchain P q hq).2⟩
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i _ ↦ ?_
  rw [show MvPolynomial.pderiv i P * D i =
      ∑ m ∈ P.support, MvPolynomial.pderiv i (MvPolynomial.monomial m (P.coeff m)) * D i from by
    conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff P]
    rw [map_sum, Finset.sum_mul]]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun m hm ↦ ?_
  have hwm : Finsupp.weight w m = d := hP (MvPolynomial.mem_support_iff.mp hm)
  rw [MvPolynomial.pderiv_monomial]
  by_cases hmi : m i = 0
  · simp [hmi, MvPolynomial.isWeightedHomogeneous_zero]
  · have hle : w i ≤ d := by
      rw [← hwm]
      calc w i = w i * 1 := (mul_one _).symm
        _ ≤ w i * m i := Nat.mul_le_mul_left _ (Nat.pos_of_ne_zero hmi)
        _ = m i • w i := by simp [smul_eq_mul, mul_comm]
        _ ≤ ∑ j ∈ m.support, m j • w j :=
            Finset.single_le_sum (f := fun j ↦ m j • w j) (fun _ _ ↦ Nat.zero_le _)
              (Finsupp.mem_support_iff.mpr hmi)
        _ = Finsupp.weight w m := rfl
    have hwsub : Finsupp.weight w (m - Finsupp.single i 1) = d - w i := by
      have hadd : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
        ext j; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with hji
        · subst hji; omega
        · omega
      have hsum : Finsupp.weight w (m - Finsupp.single i 1) +
          Finsupp.weight w (Finsupp.single i 1) = d := by rw [← map_add, hadd, hwm]
      have h1 : Finsupp.weight w (Finsupp.single i 1) = w i := by
        simp [Finsupp.weight_apply, Finsupp.sum_single_index]
      omega
    convert (MvPolynomial.isWeightedHomogeneous_monomial w _ _ hwsub).mul (hD_wh i) using 1
    omega

private lemma evalE₄E₆_disk_eq {k : ℕ} (f : ModularForm 𝒮ℒ k) (P : MvPolynomial (Fin 2) ℚ)
    (hP : MvPolynomial.IsWeightedHomogeneous (![4, 6] : Fin 2 → ℕ) P k)
    (heval : ModularForm.evalE₄E₆ (P.map (algebraMap ℚ ℂ)) =
      DirectSum.of (ModularForm 𝒮ℒ) (k : ℤ) f)
    {q : ℂ} (hq : ‖q‖ < 1) :
    UpperHalfPlane.cuspFunction 1 f q = MvPolynomial.aeval ![ramanujanQ q, ramanujanR q] P := by
  have hpunc : ∀ w : ℂ, ‖w‖ < 1 → w ≠ 0 →
      UpperHalfPlane.cuspFunction 1 f w = MvPolynomial.aeval ![ramanujanQ w, ramanujanR w] P := by
    intro w hw hw0
    set τ : ℍ := ⟨Function.Periodic.invQParam 1 w,
      Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hw hw0⟩
    have hqτ : Function.Periodic.qParam 1 (τ : ℂ) = w :=
      Function.Periodic.qParam_right_inv one_ne_zero hw0
    rw [← hqτ, SlashInvariantFormClass.eq_cuspFunction f τ one_mem_strictPeriods_SL one_ne_zero,
      ramanujanQ_qParam, ramanujanR_qParam,
      show f τ = (ModularForm.evalE₄E₆ (P.map (algebraMap ℚ ℂ)) (k : ℤ)) τ by
        rw [heval, DirectSum.of_eq_same]]
    conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff P]
    rw [map_sum, map_sum, DirectSum.sum_apply]
    have hsum_apply : ∀ (s : Finset (Fin 2 →₀ ℕ))
        (g : (Fin 2 →₀ ℕ) → ModularForm 𝒮ℒ (k : ℤ)), (∑ i ∈ s, g i) τ = ∑ i ∈ s, g i τ := by
      intro s g; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [hsum_apply P.support
      (fun a ↦ ModularForm.evalE₄E₆ ((MvPolynomial.monomial a (P.coeff a)).map (algebraMap ℚ ℂ))
        (k : ℤ))]
    conv_rhs => rw [← MvPolynomial.support_sum_monomial_coeff P]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hwm : 4 * m 0 + 6 * m 1 = k := by
      simpa [Finsupp.weight_eq_sum, Fin.sum_univ_two, mul_comm] using
        hP (MvPolynomial.mem_support_iff.mp hm)
    have hdeg : (m 0 : ℤ) * 4 + (m 1 : ℤ) * 6 = (k : ℤ) := by omega
    rw [MvPolynomial.map_monomial, MvPolynomial.monomial_fin_two, mul_assoc,
      ← MvPolynomial.smul_eq_C_mul, map_smul, map_mul, map_pow, map_pow,
      ModularForm.evalE₄E₆_X_zero, ModularForm.evalE₄E₆_X_one,
      ModularForm.directSum_of_pow, ModularForm.directSum_of_pow, DirectSum.of_mul_of,
      ← DirectSum.of_smul]
    have hof : DirectSum.of (ModularForm 𝒮ℒ) ((m 0 : ℤ) * 4 + (m 1 : ℤ) * 6)
        (algebraMap ℚ ℂ (P.coeff m) • GradedMonoid.GMul.mul (E₄.pow (m 0)) (E₆.pow (m 1))) =
        DirectSum.of (ModularForm 𝒮ℒ) (k : ℤ)
          (ModularForm.mcast hdeg
            (algebraMap ℚ ℂ (P.coeff m) • ((E₄.pow (m 0)).mul (E₆.pow (m 1))))) :=
      DirectSum.of_eq_of_gradedMonoid_eq (ModularForm.gradedMonoid_eq_of_cast hdeg rfl)
    rw [hof, DirectSum.of_eq_same, ModularForm.mcast_apply, MvPolynomial.aeval_monomial,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    simp [smul_eq_mul]
  rcases eq_or_ne q 0 with rfl | hq0
  · have hcf := (ModularFormClass.analyticOnNhd_cuspFunction_ball_one f one_mem_strictPeriods_SL 0
      (mem_ball_self one_pos)).continuousAt
    have hcg : ∀ R : MvPolynomial (Fin 2) ℚ,
        ContinuousAt (fun z ↦ MvPolynomial.aeval ![ramanujanQ z, ramanujanR z] R) 0 := fun R ↦ by
      induction R using MvPolynomial.induction_on with
      | C a => simp only [MvPolynomial.aeval_C]; exact continuousAt_const
      | add _ _ ih₁ ih₂ => simp only [map_add]; exact ih₁.add ih₂
      | mul_X _ i ih =>
        simp only [map_mul, MvPolynomial.aeval_X]
        refine ih.mul ?_
        fin_cases i
        · exact (analyticOnNhd_ramanujanQ 0 (mem_ball_self one_pos)).continuousAt
        · exact (analyticOnNhd_ramanujanR 0 (mem_ball_self one_pos)).continuousAt
    have hev : UpperHalfPlane.cuspFunction 1 f =ᶠ[𝓝[≠] (0 : ℂ)]
        fun z ↦ MvPolynomial.aeval ![ramanujanQ z, ramanujanR z] P := by
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (mem_ball_self one_pos)),
        self_mem_nhdsWithin] with w hw1 hw2
      exact hpunc w (mem_ball_zero_iff.mp hw1) hw2
    exact tendsto_nhds_unique ((hcf.mono_left nhdsWithin_le_nhds).congr' hev)
      ((hcg P).mono_left nhdsWithin_le_nhds)
  · exact hpunc q hq hq0

/-- Rational weighted-homogeneous polynomial representation of `eisensteinSeriesDisk k` in
$(Q, R)$ for $k \ge 2$. -/
protected lemma exists_mvPolynomial_eisensteinSeriesDisk {k : ℕ} (hk : 2 ≤ k) :
    ∃ G : MvPolynomial (Fin 2) ℚ,
      MvPolynomial.IsWeightedHomogeneous (![4, 6] : Fin 2 → ℕ) G (2 * k) ∧
      ∀ q : ℂ, ‖q‖ < 1 →
        eisensteinSeriesDisk k q = MvPolynomial.aeval ![ramanujanQ q, ramanujanR q] G := by
  have hk3 : 3 ≤ 2 * k := by omega
  obtain ⟨G, hGwh, hGeval⟩ := ModularForm.exists_mvPolynomial_rat_of_qExpansion_mem_range (2 * k)
    (ModularForm.E (k := 2 * k) hk3)
    (TauCeti.ModularForm.qExpansion_E_mem_range_map (algebraMap ℚ ℂ) hk3)
  exact ⟨G, hGwh, fun q hq ↦ by
    rw [eisensteinSeriesDisk_eq_cuspFunction hk hq]
    exact evalE₄E₆_disk_eq (ModularForm.E (k := 2 * k) hk3) G hGwh hGeval hq⟩

private lemma ramanujanPQR_step {d : ℕ} (P : MvPolynomial (Fin 3) ℚ)
    (hP : MvPolynomial.IsWeightedHomogeneous (![2, 4, 6] : Fin 3 → ℕ) P d) :
    ∃ Q : MvPolynomial (Fin 3) ℚ,
      MvPolynomial.IsWeightedHomogeneous (![2, 4, 6] : Fin 3 → ℕ) Q (d + 2) ∧
      ∀ q : ℂ, ‖q‖ < 1 →
        q * deriv (fun z ↦ MvPolynomial.aeval ![ramanujanP z, ramanujanQ z, ramanujanR z] P) q =
          MvPolynomial.aeval ![ramanujanP q, ramanujanQ q, ramanujanR q] Q := by
  let D : Fin 3 → MvPolynomial (Fin 3) ℚ :=
    ![MvPolynomial.C (1 / 12 : ℚ) * (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1),
      MvPolynomial.C (1 / 3 : ℚ) * (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2),
      MvPolynomial.C (1 / 2 : ℚ) * (MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2)]
  have hX := MvPolynomial.isWeightedHomogeneous_X ℚ (![2, 4, 6] : Fin 3 → ℕ)
  have hD_wh : ∀ i : Fin 3, MvPolynomial.IsWeightedHomogeneous (![2, 4, 6] : Fin 3 → ℕ) (D i)
      ((![2, 4, 6] : Fin 3 → ℕ) i + 2) := fun i ↦ by
    fin_cases i
    · exact (((hX 0).pow 2).sub (hX 1)).C_mul (1 / 12 : ℚ)
    · exact (((hX 0).mul (hX 1)).sub (hX 2)).C_mul (1 / 3 : ℚ)
    · exact (((hX 0).mul (hX 2)).sub ((hX 1).pow 2)).C_mul (1 / 2 : ℚ)
  have hvec : ∀ z : ℂ,
      (fun j : Fin 3 ↦ (![ramanujanP, ramanujanQ, ramanujanR] : Fin 3 → ℂ → ℂ) j z) =
        ![ramanujanP z, ramanujanQ z, ramanujanR z] := fun z ↦ by ext j; fin_cases j <;> rfl
  obtain ⟨Q, hQwh, hQeval⟩ := exists_weighted_step (![2, 4, 6] : Fin 3 → ℕ)
    ![ramanujanP, ramanujanQ, ramanujanR] D
    (fun i q hq ↦ by
      fin_cases i
      · exact differentiableAt_ramanujanP hq
      · exact differentiableAt_ramanujanQ hq
      · exact differentiableAt_ramanujanR hq)
    (fun i q hq ↦ by
      rw [hvec]; fin_cases i
      · simp [D, mul_deriv_ramanujanP hq]; ring
      · simp [D, mul_deriv_ramanujanQ hq]; ring
      · simp [D, mul_deriv_ramanujanR hq]; ring)
    hD_wh P hP
  exact ⟨Q, hQwh, fun q hq ↦ by simpa only [hvec] using hQeval q hq⟩

/-- Preservation of weighted homogeneity under weighted-homogeneous polynomial substitution. -/
protected lemma isWeightedHomogeneous_aeval_hom {m n : ℕ} {w₁ : Fin m → ℕ} {w₂ : Fin n → ℕ}
    {g : Fin m → MvPolynomial (Fin n) ℚ}
    (hg : ∀ i, MvPolynomial.IsWeightedHomogeneous w₂ (g i) (w₁ i))
    {d : ℕ} {P : MvPolynomial (Fin m) ℚ} (hP : MvPolynomial.IsWeightedHomogeneous w₁ P d) :
    MvPolynomial.IsWeightedHomogeneous w₂ (MvPolynomial.aeval g P) d := by
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff P]
  rw [map_sum]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun e he ↦ ?_
  have hwe : Finsupp.weight w₁ e = d := hP (MvPolynomial.mem_support_iff.mp he)
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  have hsum_eq : ∑ i : Fin m, e i * w₁ i = d := by
    rw [← hwe, Finsupp.weight_eq_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul]
  have hprod : MvPolynomial.IsWeightedHomogeneous w₂ (∏ i : Fin m, g i ^ e i) d := by
    rw [← hsum_eq]
    exact MvPolynomial.IsWeightedHomogeneous.prod Finset.univ (fun i ↦ g i ^ e i)
      (fun i ↦ e i * w₁ i) fun i _ ↦ by simpa [smul_eq_mul] using (hg i).pow (e i)
  change MvPolynomial.IsWeightedHomogeneous w₂ (MvPolynomial.C (P.coeff e) * ∏ i, g i ^ e i) d
  exact hprod.C_mul (P.coeff e)

private lemma exists_wh_ramanujanPhi_zero_two_mul_sub_one {k : ℕ} (hk : 2 ≤ k) :
    ∃ G₃ : MvPolynomial (Fin 3) ℚ,
      MvPolynomial.IsWeightedHomogeneous (![2, 4, 6] : Fin 3 → ℕ) G₃ (2 * k) ∧
      ∀ w : ℂ, ‖w‖ < 1 →
        ramanujanPhi 0 (2 * k - 1) w =
          MvPolynomial.aeval ![ramanujanP w, ramanujanQ w, ramanujanR w] G₃ +
            ((bernoulli (2 * k) : ℂ) / (4 * (k : ℂ))) := by
  obtain ⟨G, hGwh, hGeval⟩ := arxiv_2304_13978.exists_mvPolynomial_eisensteinSeriesDisk hk
  let lift : Fin 2 → MvPolynomial (Fin 3) ℚ := ![MvPolynomial.X 1, MvPolynomial.X 2]
  let G₃ : MvPolynomial (Fin 3) ℚ :=
    MvPolynomial.C (-bernoulli (2 * k) / (4 * (k : ℚ))) * MvPolynomial.aeval lift G
  have hG₃_wh : MvPolynomial.IsWeightedHomogeneous (![2, 4, 6] : Fin 3 → ℕ) G₃ (2 * k) :=
    (arxiv_2304_13978.isWeightedHomogeneous_aeval_hom (fun i ↦ by
      fin_cases i
      · exact MvPolynomial.isWeightedHomogeneous_X ℚ (![2, 4, 6] : Fin 3 → ℕ) 1
      · exact MvPolynomial.isWeightedHomogeneous_X ℚ (![2, 4, 6] : Fin 3 → ℕ) 2) hGwh).C_mul _
  refine ⟨G₃, hG₃_wh, fun w hw ↦ ?_⟩
  have hBne : (bernoulli (2 * k) : ℂ) ≠ 0 :=
    Rat.cast_ne_zero.mpr (Bernoulli.bernoulli_two_mul_ne_zero k)
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have haeval : MvPolynomial.aeval ![ramanujanP w, ramanujanQ w, ramanujanR w]
      (MvPolynomial.aeval lift G) = MvPolynomial.aeval ![ramanujanQ w, ramanujanR w] G := by
    have hpt := congrFun (congrArg DFunLike.coe (MvPolynomial.comp_aeval lift
      (MvPolynomial.aeval ![ramanujanP w, ramanujanQ w, ramanujanR w]))) G
    simpa only [AlgHom.comp_apply, show (fun i : Fin 2 ↦
      MvPolynomial.aeval ![ramanujanP w, ramanujanQ w, ramanujanR w] (lift i)) =
      ![ramanujanQ w, ramanujanR w] from by ext i; fin_cases i <;> simp [lift]] using hpt
  have hG₃w : MvPolynomial.aeval ![ramanujanP w, ramanujanQ w, ramanujanR w] G₃ =
      (-(bernoulli (2 * k) : ℂ) / (4 * (k : ℂ))) * eisensteinSeriesDisk k w := by
    simp only [G₃, map_mul, MvPolynomial.aeval_C, haeval, ← hGeval w hw,
      eq_ratCast, Rat.cast_div, Rat.cast_neg, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
  rw [hG₃w, eisensteinSeriesDisk_def, ramanujanPhi_apply]
  simp only [Nat.sub_zero, pow_zero, one_mul]
  field_simp [hBne, hk0]; ring

/-- Ramanujan's polynomiality theorem (for $1 \le r \le s$ with $r + s$ odd): $\Phi_{r, s}(q)$ is a
weighted-homogeneous rational polynomial of weight $r + s + 1$ in $(P(q), Q(q), R(q))$ with weights
$(2, 4, 6)$. -/
theorem exists_mvPolynomial_ramanujanPhi {r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s)
    (hodd : Odd (r + s)) :
    ∃ F : MvPolynomial (Fin 3) ℚ,
      MvPolynomial.IsWeightedHomogeneous (![2, 4, 6] : Fin 3 → ℕ) F (r + s + 1) ∧
      ∀ q : ℂ, ‖q‖ < 1 →
        ramanujanPhi r s q =
          MvPolynomial.aeval ![ramanujanP q, ramanujanQ q, ramanujanR q] F := by
  have hstep_base : ∃ F₁ : MvPolynomial (Fin 3) ℚ,
      MvPolynomial.IsWeightedHomogeneous (![2, 4, 6] : Fin 3 → ℕ) F₁ (s - r + 3) ∧
      ∀ q : ℂ, ‖q‖ < 1 →
        ramanujanPhi 1 (s - r + 1) q =
          MvPolynomial.aeval ![ramanujanP q, ramanujanQ q, ramanujanR q] F₁ := by
    have hodd_diff : Odd (s - r) := by rcases hodd with ⟨m, hm⟩; exact ⟨m - r, by omega⟩
    rcases hodd_diff with ⟨m, hm⟩
    rcases m with _ | m
    · have hsr : s - r = 1 := by omega
      rw [hsr]
      let F₁ : MvPolynomial (Fin 3) ℚ :=
        MvPolynomial.C (1 / 288 : ℚ) * (MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2)
      refine ⟨F₁, ?_, fun q hq ↦ ?_⟩
      · have hX := MvPolynomial.isWeightedHomogeneous_X ℚ (![2, 4, 6] : Fin 3 → ℕ)
        exact ((hX 1).sub ((hX 0).pow 2)).C_mul (1 / 288 : ℚ)
      · simp only [F₁, map_mul, map_sub, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, map_div₀, map_one, map_ofNat]
        linear_combination (1 / 288 : ℂ) * ramanujanPhi_one_two hq
    · set k : ℕ := m + 2
      have hk2 : 2 ≤ k := by omega
      have hsr : s - r = 2 * k - 1 := by omega
      obtain ⟨G₃, hG₃_wh, h0⟩ := exists_wh_ramanujanPhi_zero_two_mul_sub_one hk2
      obtain ⟨F₁, hF₁wh, hF₁eval⟩ := ramanujanPQR_step G₃ hG₃_wh
      refine ⟨F₁, by convert hF₁wh using 1; omega, fun q hq ↦ ?_⟩
      have hderiv := mul_deriv_ramanujanPhi 0 (2 * k - 1) hq
      rw [arxiv_2304_13978.deriv_eq_of_eq_on_ball hq h0, deriv_add_const, hF₁eval q hq] at hderiv
      rw [hsr]; exact hderiv.symm
  obtain ⟨F₁, hF₁wh, hF₁eval⟩ := hstep_base
  have hind : ∀ j : ℕ, ∃ F : MvPolynomial (Fin 3) ℚ,
      MvPolynomial.IsWeightedHomogeneous (![2, 4, 6] : Fin 3 → ℕ) F (s - r + 3 + 2 * j) ∧
      ∀ q : ℂ, ‖q‖ < 1 →
        ramanujanPhi (j + 1) (j + (s - r + 1)) q =
          MvPolynomial.aeval ![ramanujanP q, ramanujanQ q, ramanujanR q] F := by
    intro j
    induction j with
    | zero => exact ⟨F₁, by simpa using hF₁wh, by simpa using hF₁eval⟩
    | succ j ih =>
      obtain ⟨F, hFwh, hFeval⟩ := ih
      obtain ⟨F', hF'wh, hF'eval⟩ := ramanujanPQR_step F hFwh
      refine ⟨F', by
        rw [show s - r + 3 + 2 * (j + 1) = s - r + 3 + 2 * j + 2 by omega]; exact hF'wh,
        fun q hq ↦ ?_⟩
      have hd := mul_deriv_ramanujanPhi (j + 1) (j + (s - r + 1)) hq
      rw [arxiv_2304_13978.deriv_eq_of_eq_on_ball hq hFeval, hF'eval q hq] at hd
      convert hd.symm using 2; omega
  obtain ⟨F, hFwh, hFeval⟩ := hind (r - 1)
  refine ⟨F, by rw [show r + s + 1 = s - r + 3 + 2 * (r - 1) by omega]; exact hFwh, fun q hq ↦ ?_⟩
  rw [show r = r - 1 + 1 by omega, show s = r - 1 + (s - r + 1) by omega]
  exact hFeval q hq

/-- Ramanujan's general polynomiality theorem (`main.tex:1827, 1844-1845`): for every
$0 \le r \le s$ with $r + s$ odd (including the inhomogeneous $r = 0$ cases
$\Phi_{0, 2k-1} \in \mathbb{Q}[P, Q, R]$), $\Phi_{r, s}(q)$ is a rational polynomial in
$(P(q), Q(q), R(q))$ on $\lVert q \rVert < 1$. -/
theorem exists_mvPolynomial_ramanujanPhi_of_le {r s : ℕ} (hrs : r ≤ s) (hodd : Odd (r + s)) :
    ∃ F : MvPolynomial (Fin 3) ℚ,
      ∀ q : ℂ, ‖q‖ < 1 →
        ramanujanPhi r s q =
          MvPolynomial.aeval ![ramanujanP q, ramanujanQ q, ramanujanR q] F := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [zero_add] at hodd
    rcases hodd with ⟨m, rfl⟩
    rcases m with _ | m
    · refine ⟨MvPolynomial.C (1 / 24 : ℚ) * (1 - MvPolynomial.X 0), fun q hq ↦ ?_⟩
      simp only [map_mul, map_sub, map_one, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
      linear_combination ramanujanPhi_zero_one hq
    · set k : ℕ := m + 2
      have hk2 : 2 ≤ k := by omega
      have hs : 2 * (m + 1) + 1 = 2 * k - 1 := by omega
      obtain ⟨G₃, _, h0⟩ := exists_wh_ramanujanPhi_zero_two_mul_sub_one hk2
      refine ⟨G₃ + MvPolynomial.C (bernoulli (2 * k) / (4 * (k : ℚ))), fun q hq ↦ ?_⟩
      rw [hs, h0 q hq, map_add, MvPolynomial.aeval_C]
      simp [eq_ratCast]
  · obtain ⟨F, _, hF⟩ := exists_mvPolynomial_ramanujanPhi hr hrs hodd
    exact ⟨F, hF⟩

end Papers.arxiv_2304_13978
end
