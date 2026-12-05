module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Henrik Nevermann, Claudius Gros,
   "Mapping dynamical systems with distributed time delays to sets of ordinary differential
   equations", arXiv:2303.14815 (v2), https://arxiv.org/abs/2303.14815, DOI:
   https://doi.org/10.1088/1751-8121/acea06. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14815.HopfKernelCurve

import Aesop.BuiltinRules
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.Lemma

/-!
# Appendix Perturbation Theory and $1/N$ Shift Coefficient $k_1$ (`arXiv:2303.14815v2`)

Formalization of the $N \to \infty$ convergence of the finite-$N$ primary Hopf angular frequency
$q_N \to q$ and critical delay $T_{\mathrm{Hopf}}^{(N)} \to T_{\mathrm{Hopf}}$ for $0 \le b < a$,
the Section 6 Appendix perturbation expansion $(1 + x / k)^k = e^x (1 - x^2 / (2 k) + o(1/k))$ and
first-order characteristic-polynomial correction, the first-order frequency shift
$N (q_N - q) \to -a^2 \arccos(-b / a)^2 / (2 \sqrt{a^2 - b^2})$, the exact $1/N$ critical-delay
shift coefficient $k_1(a, b)$ (including $k_1(a, 0) = \pi^3 / (16 a)$), the convergence
$N (T_{\mathrm{Hopf}}^{(N)} - T_{\mathrm{Hopf}}) \to k_1$ and
$N \mu(T_{\mathrm{Hopf}}) \to k_1 / T_{\mathrm{Hopf}}$, and the benchmark
$k_1(0.4, 0.1) \approx 9.458$ from Nevermann and Gros, *Mapping dynamical systems with distributed
time delays to sets of ordinary differential equations* (`arXiv:2303.14815v2`).

## Main declarations

- `Papers.arxiv_2303_14815.hopfFirstOrderCoeff`,
  `Papers.arxiv_2303_14815.hopfFirstOrderCoeff_def`,
  `Papers.arxiv_2303_14815.hopfFirstOrderCoeff_pos`,
  `Papers.arxiv_2303_14815.hopfFirstOrderCoeff_zero_right`: exact $1/N$ shift coefficient
  $k_1(a, b)$, positivity for $0 \le b < a$, and closed form $k_1(a, 0) = \pi^3 / (16 a)$.
- `Papers.arxiv_2303_14815.tendsto_mul_one_add_div_pow_sub_exp`: Appendix restglied expansion
  $k \bigl((1 + x/k)^k - e^x\bigr) \to -e^x x^2 / 2$.
- `Papers.arxiv_2303_14815.tendsto_mul_exp_mul_odeCharPolyFun_sub`: first-order
  characteristic-polynomial deviation
  $N \bigl(e^{-z T} P_N(z) - (z + b + a e^{-z T})\bigr) \to -\frac{1}{2}(z+b)(zT)^2$.
- `Papers.arxiv_2303_14815.tendsto_hopfKernelFreq`,
  `Papers.arxiv_2303_14815.tendsto_hopfKernelDelay`: zeroth-order convergence
  $\lim_{N \to \infty} q_N = q$ and $\lim_{N \to \infty} T_{\mathrm{Hopf}}^{(N)} =
  T_{\mathrm{Hopf}}$ for $0 \le b < a$.
- `Papers.arxiv_2303_14815.tendsto_mul_hopfKernelFreq_sub`,
  `Papers.arxiv_2303_14815.tendsto_mul_hopfKernelDelay_sub`,
  `Papers.arxiv_2303_14815.tendsto_mul_hopfRelDeviation`: first-order $1/N$ convergence of
  the Hopf frequency $N (q_N - q)$, critical delay $N (T_{\mathrm{Hopf}}^{(N)} -
  T_{\mathrm{Hopf}})$, and relative deviation $N \mu(T_{\mathrm{Hopf}})$ for $0 \le b < a$.
- `Papers.arxiv_2303_14815.abs_hopfFirstOrderCoeff_benchmark_sub_lt`,
  `Papers.arxiv_2303_14815.hopfAsymptotics_nonvacuity_witness`: Mackey–Glass linear-regime
  benchmark $k_1(0.4, 0.1) \approx 9.458$ and joint non-vacuity witness at $a = 2/5, b = 1/10$.

## Source correspondence

`paper.tex` (`arXiv:2303.14815v2`):
- `\label{sec:local_regime}` (Section 3.1, lines 612–690): `\eqref{eq:mu_hopf}`
  (`Papers.arxiv_2303_14815.tendsto_hopfKernelDelay`,
  `Papers.arxiv_2303_14815.tendsto_mul_hopfRelDeviation`).
- `\label{sec:chaotic_diffusion}` (Section 5, lines 1135–1145): $a = 1, b = 0$ specialization
  for `\eqref{eq:ikeda}` (`Papers.arxiv_2303_14815.hopfFirstOrderCoeff_zero_right`, and $b = 0$
  cases of `Papers.arxiv_2303_14815.tendsto_hopfKernelFreq`,
  `Papers.arxiv_2303_14815.tendsto_hopfKernelDelay`,
  `Papers.arxiv_2303_14815.tendsto_mul_hopfKernelDelay_sub`,
  `Papers.arxiv_2303_14815.tendsto_mul_hopfRelDeviation`).
- `\label{sec:appendix}` (Section 6, lines 1264–1330): `\eqref{eq:exp_restglied}`
  (`Papers.arxiv_2303_14815.tendsto_mul_one_add_div_pow_sub_exp`), unnumbered perturbation display
  at lines 1291–1295 (`Papers.arxiv_2303_14815.tendsto_mul_exp_mul_odeCharPolyFun_sub`),
  `\eqref{eq:perturb_ansatz}` (`Papers.arxiv_2303_14815.tendsto_hopfKernelFreq`,
  `Papers.arxiv_2303_14815.tendsto_hopfKernelDelay`,
  `Papers.arxiv_2303_14815.tendsto_mul_hopfKernelFreq_sub`,
  `Papers.arxiv_2303_14815.hopfFirstOrderCoeff`,
  `Papers.arxiv_2303_14815.tendsto_mul_hopfKernelDelay_sub`), and `\eqref{eq:appedix_T_Hopf}`
  (`Papers.arxiv_2303_14815.abs_hopfFirstOrderCoeff_benchmark_sub_lt`).

## Formalization notes

- **Minor Case-1 rescaling note (`paper.tex:1291–1295`,
  `arXiv:2303.14815v2`, Section 6 Appendix)**: in the unnumbered perturbation display following
  `\eqref{eq:exp_restglied}`, the left-hand side omits $e^{-\lambda T}$ (writing
  $P_N(\lambda) = \lambda + b + a e^{-\lambda T} - \epsilon [\dots]$ instead of
  $e^{-\lambda T} P_N(\lambda) = \dots$). This unrescaled identity is disproved in
  `Papers.arxiv_2303_14815.not_tendsto_odeCharPolyFun_linearDDECharFun`
  (`HopfBifurcation.lean`) and sharply repaired by
  `Papers.arxiv_2303_14815.tendsto_mul_exp_mul_odeCharPolyFun_sub`.
-/

public section

namespace Papers.arxiv_2303_14815

open scoped Topology

/-! ### 6. Appendix Perturbation Theory and $1/N$ Shift Coefficient $k_1$ -/

/-- Exact $1/N$ shift coefficient
$$k_1(a, b) = \frac{\arccos(-b/a)^2 \bigl(b \sqrt{a^2 - b^2} + a^2 \arccos(-b/a)\bigr)}
{2 (a^2 - b^2)^{3/2}}$$
of the primary Hopf critical delay $T_{\mathrm{Hopf}}^{(N)} = T_{\mathrm{Hopf}} + k_1 / N +
o(1/N)$. -/
noncomputable def hopfFirstOrderCoeff (a b : ℝ) : ℝ :=
  (Real.arccos (-b / a)) ^ 2 * (b * Real.sqrt (a ^ 2 - b ^ 2) + a ^ 2 * Real.arccos (-b / a)) /
    (2 * (Real.sqrt (a ^ 2 - b ^ 2)) ^ 3)

theorem hopfFirstOrderCoeff_def (a b : ℝ) :
    hopfFirstOrderCoeff a b =
      (Real.arccos (-b / a)) ^ 2 *
          (b * Real.sqrt (a ^ 2 - b ^ 2) + a ^ 2 * Real.arccos (-b / a)) /
        (2 * (Real.sqrt (a ^ 2 - b ^ 2)) ^ 3) := by
  rfl

/-- For $0 \le b < a$, the $1/N$ shift coefficient $k_1(a, b)$ is strictly positive. -/
theorem hopfFirstOrderCoeff_pos {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    0 < hopfFirstOrderCoeff a b := by
  have ha : 0 < a := hb.trans_lt hba
  have hq : 0 < Real.sqrt (a ^ 2 - b ^ 2) := Real.sqrt_pos_of_pos (by nlinarith)
  have hα : 0 < Real.arccos (-b / a) := by
    rw [Real.arccos_pos, div_lt_one ha]
    linarith
  rw [hopfFirstOrderCoeff_def]
  positivity

/-- When $b = 0$ and $a > 0$, `hopfFirstOrderCoeff a 0` equals $\pi^3 / (16 a)$. -/
theorem hopfFirstOrderCoeff_zero_right {a : ℝ} (ha : 0 < a) :
    hopfFirstOrderCoeff a 0 = Real.pi ^ 3 / (16 * a) := by
  rw [hopfFirstOrderCoeff_def]
  simp [Real.arccos_zero, Real.sqrt_sq ha.le]
  field_simp [ha.ne']
  ring

/-- First-order remainder limit for the exponential sequence:
$$\lim_{k \to \infty} k \left(\left(1 + \frac{x}{k}\right)^k - e^x\right) = -e^x \frac{x^2}{2}$$
for every $x \in \mathbb{C}$. -/
theorem tendsto_mul_one_add_div_pow_sub_exp (x : ℂ) :
    Filter.Tendsto (fun k : ℕ ↦ (k : ℂ) * ((1 + x / (k : ℂ)) ^ k - Complex.exp x))
      Filter.atTop (nhds (-Complex.exp x * (x ^ 2 / 2))) := by
  let u : ℕ → ℂ := fun k ↦ (k : ℂ) * Complex.log (1 + x / (k : ℂ)) - x
  have hk_gt : ∀ᶠ k : ℕ in Filter.atTop, 2 * ‖x‖ < (k : ℝ) ∧ 1 ≤ (k : ℝ) := by
    filter_upwards [Filter.eventually_gt_atTop (Nat.ceil (2 * ‖x‖) + 1)] with k hk
    have h1 : 2 * ‖x‖ < (k : ℝ) := by
      calc 2 * ‖x‖
        _ ≤ (Nat.ceil (2 * ‖x‖) : ℝ) := Nat.le_ceil _
        _ < (k : ℝ) := by exact_mod_cast (by omega : Nat.ceil (2 * ‖x‖) < k)
    have h2 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    exact ⟨h1, h2⟩
  have hu_bound : ∀ᶠ k : ℕ in Filter.atTop,
      ‖u k + x ^ 2 / (2 * (k : ℂ))‖ ≤ (2 / 3 : ℝ) * ‖x‖ ^ 3 / (k : ℝ) ^ 2 := by
    filter_upwards [hk_gt] with k ⟨hk_big, hk1⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hz_le : ‖x / (k : ℂ)‖ ≤ 1 / 2 := by
      rw [norm_div, Complex.norm_natCast, div_le_iff₀ hk_pos]
      linarith
    have hz_lt : ‖x / (k : ℂ)‖ < 1 := lt_of_le_of_lt hz_le (by norm_num)
    have hlog := Complex.norm_log_sub_logTaylor_le 2 hz_lt
    have hT3 : Complex.logTaylor 3 (x / (k : ℂ)) = x / (k : ℂ) - (x / (k : ℂ)) ^ 2 / 2 := by
      rw [Complex.logTaylor_succ, Complex.logTaylor_succ, Complex.logTaylor_succ,
        Complex.logTaylor_zero]
      simp
      ring
    rw [hT3] at hlog
    have hinv_le : (1 - ‖x / (k : ℂ)‖)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      linarith
    have hmul : ‖x / (k : ℂ)‖ ^ 3 * (1 - ‖x / (k : ℂ)‖)⁻¹ / (2 + 1 : ℝ) ≤
        ‖x / (k : ℂ)‖ ^ 3 * 2 / 3 := by
      gcongr
      norm_num
    have hlog2 := hlog.trans hmul
    have hu_eq : u k + x ^ 2 / (2 * (k : ℂ)) =
        (k : ℂ) * (Complex.log (1 + x / (k : ℂ)) - (x / (k : ℂ) - (x / (k : ℂ)) ^ 2 / 2)) := by
      dsimp [u]
      have hk_ne : (k : ℂ) ≠ 0 := by exact_mod_cast hk_pos.ne'
      field_simp [hk_ne]
      ring
    rw [hu_eq, norm_mul, Complex.norm_natCast]
    calc (k : ℝ) * ‖Complex.log (1 + x / (k : ℂ)) - (x / (k : ℂ) - (x / (k : ℂ)) ^ 2 / 2)‖
      _ ≤ (k : ℝ) * (‖x / (k : ℂ)‖ ^ 3 * 2 / 3) := by gcongr
      _ = (2 / 3 : ℝ) * ‖x‖ ^ 3 / (k : ℝ) ^ 2 := by
          rw [norm_div, Complex.norm_natCast, div_pow]
          field_simp [hk_pos.ne']
  have hku : Filter.Tendsto (fun k : ℕ ↦ (k : ℂ) * u k) Filter.atTop (nhds (-(x ^ 2 / 2))) := by
    have hdiff0 : Filter.Tendsto (fun k : ℕ ↦ (k : ℂ) * u k + x ^ 2 / 2) Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h0 : Filter.Tendsto (fun k : ℕ ↦ (2 / 3 : ℝ) * ‖x‖ ^ 3 / (k : ℝ))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      refine squeeze_zero' (Filter.Eventually.of_forall fun k ↦ norm_nonneg _) ?_ h0
      filter_upwards [hk_gt, hu_bound] with k ⟨_, hk1⟩ hb
      have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
      have hk_ne : (k : ℂ) ≠ 0 := by exact_mod_cast hk_pos.ne'
      have heq : (k : ℂ) * u k + x ^ 2 / 2 = (k : ℂ) * (u k + x ^ 2 / (2 * (k : ℂ))) := by
        field_simp [hk_ne]
      rw [heq, norm_mul, Complex.norm_natCast]
      calc (k : ℝ) * ‖u k + x ^ 2 / (2 * (k : ℂ))‖
        _ ≤ (k : ℝ) * ((2 / 3 : ℝ) * ‖x‖ ^ 3 / (k : ℝ) ^ 2) := by gcongr
        _ = (2 / 3 : ℝ) * ‖x‖ ^ 3 / (k : ℝ) := by field_simp [hk_pos.ne']
    have hsub := hdiff0.sub_const (x ^ 2 / 2)
    simpa [sub_eq_add_neg] using hsub
  have hinv_c : Filter.Tendsto (fun k : ℕ ↦ ((k : ℂ))⁻¹) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun k : ℕ ↦ (((k : ℝ)⁻¹ : ℝ) : ℂ)) Filter.atTop
        (nhds ((0 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    exact (h0.congr fun k ↦ by push_cast; rfl).trans (by simp)
  have hu0 : Filter.Tendsto u Filter.atTop (nhds 0) := by
    have hmul := hinv_c.mul hku
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [hk_gt] with k ⟨_, hk1⟩
    have hk_ne : (k : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < (k : ℝ) by linarith).ne'
    rw [← mul_assoc, inv_mul_cancel₀ hk_ne, one_mul]
  have hku_exp : Filter.Tendsto (fun k : ℕ ↦ (k : ℂ) * (Complex.exp (u k) - 1))
      Filter.atTop (nhds (-(x ^ 2 / 2))) := by
    have hdiff0 : Filter.Tendsto
        (fun k : ℕ ↦ (k : ℂ) * (Complex.exp (u k) - 1) - (k : ℂ) * u k)
        Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h0 : Filter.Tendsto (fun k : ℕ ↦ ‖(k : ℂ) * u k‖ * ‖u k‖) Filter.atTop (nhds 0) := by
        simpa using (hku.norm.mul hu0.norm)
      refine squeeze_zero' (Filter.Eventually.of_forall fun k ↦ norm_nonneg _) ?_ h0
      filter_upwards [hu0.eventually (Metric.ball_mem_nhds 0 one_pos)] with k hk1
      have hu1 : ‖u k‖ ≤ 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hk1.le
      have hb := Complex.norm_exp_sub_one_sub_id_le hu1
      have heq : (k : ℂ) * (Complex.exp (u k) - 1) - (k : ℂ) * u k =
          (k : ℂ) * (Complex.exp (u k) - 1 - u k) := by ring
      rw [heq, norm_mul]
      calc ‖(k : ℂ)‖ * ‖Complex.exp (u k) - 1 - u k‖
        _ ≤ ‖(k : ℂ)‖ * (‖u k‖ ^ 2) := by gcongr
        _ = ‖(k : ℂ) * u k‖ * ‖u k‖ := by rw [norm_mul, sq]; ring
    have hsum := hdiff0.add hku
    simpa using hsum
  have hfinal := hku_exp.const_mul (Complex.exp x)
  rw [show Complex.exp x * -(x ^ 2 / 2) = -Complex.exp x * (x ^ 2 / 2) by ring] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [hk_gt] with k ⟨hk_big, _⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hw_ne : 1 + x / (k : ℂ) ≠ 0 := by
    intro h0
    have hnorm : ‖x / (k : ℂ)‖ = 1 := by
      have heq : x / (k : ℂ) = -1 := by linear_combination h0
      rw [heq, norm_neg, norm_one]
    have hlt : ‖x / (k : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_natCast, div_lt_one hk_pos]
      linarith
    linarith
  have hpow_eq : (1 + x / (k : ℂ)) ^ k = Complex.exp x * Complex.exp (u k) := by
    have h1 : Complex.exp x * Complex.exp (u k) =
        Complex.exp ((k : ℂ) * Complex.log (1 + x / (k : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp [u]
      ring
    rw [h1, Complex.exp_nat_mul, Complex.exp_log hw_ne]
  rw [hpow_eq]
  ring

/-- First-order $1/N$ asymptotic deviation between the rescaled kernel-series characteristic
polynomial and the single-delay characteristic function:
$$\lim_{N \to \infty} N \bigl(e^{-z T} P_N(z) - (z + b + a e^{-z T})\bigr) =
-\frac{1}{2} (b + z) (z T)^2$$
for all $a, b, T \in \mathbb{R}$ and $z \in \mathbb{C}$. -/
theorem tendsto_mul_exp_mul_odeCharPolyFun_sub (a b T : ℝ) (z : ℂ) :
    Filter.Tendsto
      (fun N : ℕ ↦ (N : ℂ) *
        (Complex.exp (-z * (T : ℂ)) * odeCharPolyFun N T a b z - linearDDECharFun a b T z))
      Filter.atTop (nhds (-((b : ℂ) + z) * ((z * (T : ℂ)) ^ 2 / 2))) := by
  have hlim := (tendsto_mul_one_add_div_pow_sub_exp (z * (T : ℂ))).const_mul
    (Complex.exp (-z * (T : ℂ)) * ((b : ℂ) + z))
  have hlim_val :
      Complex.exp (-z * (T : ℂ)) * ((b : ℂ) + z) *
          (-Complex.exp (z * (T : ℂ)) * ((z * (T : ℂ)) ^ 2 / 2)) =
        -((b : ℂ) + z) * ((z * (T : ℂ)) ^ 2 / 2) := by
    have hexp : Complex.exp (-z * (T : ℂ)) * Complex.exp (z * (T : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      ring_nf
      exact Complex.exp_zero
    linear_combination -(((b : ℂ) + z) * ((z * (T : ℂ)) ^ 2 / 2)) * hexp
  rw [hlim_val] at hlim
  refine hlim.congr fun N ↦ ?_
  have hexp : Complex.exp (-z * (T : ℂ)) * Complex.exp (z * (T : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    ring_nf
    exact Complex.exp_zero
  have hcast : ((T / (N : ℝ) : ℝ) : ℂ) * z = z * (T : ℂ) / (N : ℂ) := by
    push_cast
    ring
  rw [odeCharPolyFun_def, linearDDECharFun_def, hcast]
  calc Complex.exp (-z * (T : ℂ)) * ((b : ℂ) + z) *
        ((N : ℂ) * ((1 + z * (T : ℂ) / (N : ℂ)) ^ N - Complex.exp (z * (T : ℂ))))
    _ = (N : ℂ) * (Complex.exp (-z * (T : ℂ)) * ((b : ℂ) + z) *
          (1 + z * (T : ℂ) / (N : ℂ)) ^ N -
          ((b : ℂ) + z) * (Complex.exp (-z * (T : ℂ)) * Complex.exp (z * (T : ℂ)))) := by ring
    _ = (N : ℂ) * (Complex.exp (-z * (T : ℂ)) *
          (((b : ℂ) + z) * (1 + z * (T : ℂ) / (N : ℂ)) ^ N + (a : ℂ)) -
          (z + (b : ℂ) + (a : ℂ) * Complex.exp (-z * (T : ℂ)))) := by
        rw [hexp]
        ring

private lemma one_sub_mul_le_pow_real {y : ℝ} (hy1 : y ≤ 1) (N : ℕ) :
    1 - (N : ℝ) * y ≤ (1 - y) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ']
    have h1y : 0 ≤ 1 - y := by linarith
    calc 1 - ((N + 1 : ℕ) : ℝ) * y
      _ = 1 - ((N : ℝ) + 1) * y := by push_cast; rfl
      _ ≤ (1 - y) * (1 - (N : ℝ) * y) := by
          have hsq : 0 ≤ (N : ℝ) * y ^ 2 := mul_nonneg (Nat.cast_nonneg N) (sq_nonneg y)
          linarith
      _ ≤ (1 - y) * (1 - y) ^ N := mul_le_mul_of_nonneg_left ih h1y

private lemma pow_le_second_order_real {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (N : ℕ) :
    (1 - y) ^ N ≤ 1 - (N : ℝ) * y + ((N : ℝ) * ((N : ℝ) - 1) / 2) * y ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ']
    have h1y : 0 ≤ 1 - y := by linarith
    have hstep := mul_le_mul_of_nonneg_left ih h1y
    have hcube : 0 ≤ ((N : ℝ) * ((N : ℝ) - 1) / 2) * y ^ 3 := by
      cases N with
      | zero => simp
      | succ m =>
        have hm : (0 : ℝ) ≤ (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1)) / 2 := by
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          have hm1 : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
          rw [hm1]
          positivity
        exact mul_nonneg hm (pow_nonneg hy0 3)
    have hid : (1 - y) * (1 - (N : ℝ) * y + ((N : ℝ) * ((N : ℝ) - 1) / 2) * y ^ 2) =
        1 - (((N + 1 : ℕ) : ℝ)) * y + ((((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) - 1) / 2)) * y ^ 2 -
          ((N : ℝ) * ((N : ℝ) - 1) / 2) * y ^ 3 := by
      push_cast
      ring
    rw [hid] at hstep
    linarith

private lemma eventually_cos_pow_gt {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    ∀ᶠ N : ℕ in Filter.atTop,
      b / a < (Real.cos (Real.pi / ((N : ℝ) + 1))) ^ (N + 1) := by
  have ha : 0 < a := hb.trans_lt hba
  have hlim : Filter.Tendsto (fun N : ℕ ↦ 1 - Real.pi ^ 2 / (2 * ((N : ℝ) + 1)))
      Filter.atTop (nhds 1) := by
    have hden : Filter.Tendsto (fun N : ℕ ↦ 2 * ((N : ℝ) + 1)) Filter.atTop Filter.atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
    simpa using (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden))
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      b / a < 1 - Real.pi ^ 2 / (2 * ((N : ℝ) + 1)) :=
    hlim.eventually (Ioi_mem_nhds (by rw [div_lt_one ha]; exact hba))
  filter_upwards [hev, Filter.eventually_ge_atTop 8] with N hlt hN8
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  set x : ℝ := Real.pi / ((N : ℝ) + 1)
  have hx_le_one : x ^ 2 / 2 ≤ 1 := by
    have h9 : (9 : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : 9 ≤ N + 1)
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hx_le : x ≤ 4 / 9 := by
      rw [show x = Real.pi / ((N : ℝ) + 1) from rfl, div_le_iff₀ hN1_pos]
      nlinarith
    have hx0 : 0 ≤ x := div_nonneg Real.pi_pos.le hN1_pos.le
    nlinarith
  have hcos_ge : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
  have h1x_nonneg : 0 ≤ 1 - x ^ 2 / 2 := by linarith
  have hpow1 : (1 - x ^ 2 / 2) ^ (N + 1) ≤ (Real.cos x) ^ (N + 1) :=
    pow_le_pow_left₀ h1x_nonneg hcos_ge (N + 1)
  have hpow2 : 1 - ((N + 1 : ℕ) : ℝ) * (x ^ 2 / 2) ≤ (1 - x ^ 2 / 2) ^ (N + 1) :=
    one_sub_mul_le_pow_real hx_le_one (N + 1)
  have heq : 1 - ((N + 1 : ℕ) : ℝ) * (x ^ 2 / 2) =
      1 - Real.pi ^ 2 / (2 * ((N : ℝ) + 1)) := by
    push_cast
    rw [show x = Real.pi / ((N : ℝ) + 1) from rfl]
    field_simp [hN1_pos.ne']
  linarith

private lemma eventually_one_sub_cos_pow {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ) * (1 - (Real.cos (hopfKernelAngle N a b)) ^ N) -
        ((N : ℝ) * hopfKernelAngle N a b) ^ 2 / 2)
      Filter.atTop (nhds 0) := by
  have hev_cos := eventually_cos_pow_gt hb hba
  have hN10 := Filter.eventually_ge_atTop 10
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbound : Filter.Tendsto (fun N : ℕ ↦ 100 / (N : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound
  filter_upwards [hev_cos, hN10] with N hgt hN10
  have hN2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : b / a ≤ (Real.cos (Real.pi / ((N : ℝ) + 1))) ^ (N + 1) := hgt.le
  set θ := hopfKernelAngle N a b
  have hθ_mem := hopfKernelAngle_mem_Icc hN2 hb hba hle
  have hθ_pos : 0 < θ := hopfKernelAngle_pos hN2 hb hba hle
  have hθ_le : θ ≤ Real.pi / (N : ℝ) := by
    have h1 : Real.pi / ((N : ℝ) + 1) ≤ Real.pi / (N : ℝ) :=
      div_le_div_of_nonneg_left Real.pi_pos.le hN_pos (by linarith)
    exact hθ_mem.2.trans h1
  set y : ℝ := 1 - Real.cos θ
  have hy_nonneg : 0 ≤ y := by linarith [Real.cos_le_one θ]
  have hy_le_sq : y ≤ θ ^ 2 / 2 := by
    have h := Real.one_sub_sq_div_two_le_cos (x := θ)
    linarith
  have hcos_half : 1 - Real.cos θ = 2 * (Real.sin (θ / 2)) ^ 2 := by
    have h2 : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
      have h := Real.cos_two_mul_eq_one_sub (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      exact h
    linarith
  have hsin_ge : θ / 2 - (θ / 2) ^ 3 / 6 ≤ Real.sin (θ / 2) :=
    (Real.sin_gt_sub_cube (by positivity)).le
  have hsin_ge_pos : 0 ≤ θ / 2 - (θ / 2) ^ 3 / 6 := by
    have hθ_lt_1 : θ ≤ 1 := by
      have h4 : Real.pi < 4 := Real.pi_lt_four
      have h10 : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10
      calc θ ≤ Real.pi / (N : ℝ) := hθ_le
        _ ≤ 4 / 10 := div_le_div₀ (by norm_num) h4.le (by norm_num) h10
        _ ≤ 1 := by norm_num
    nlinarith [sq_nonneg θ]
  have hy_ge : θ ^ 2 / 2 - θ ^ 4 / 24 ≤ y := by
    change θ ^ 2 / 2 - θ ^ 4 / 24 ≤ 1 - Real.cos θ
    rw [hcos_half]
    have hsq : (θ / 2 - (θ / 2) ^ 3 / 6) ^ 2 ≤ (Real.sin (θ / 2)) ^ 2 :=
      pow_le_pow_left₀ hsin_ge_pos hsin_ge 2
    have h1 : 2 * (θ / 2 - (θ / 2) ^ 3 / 6) ^ 2 =
        θ ^ 2 / 2 - θ ^ 4 / 24 + θ ^ 6 / 1152 := by ring
    have h6 : 0 ≤ θ ^ 6 / 1152 := by positivity
    linarith
  have hθ_le_4N : θ ≤ 4 / (N : ℝ) := by
    calc θ ≤ Real.pi / (N : ℝ) := hθ_le
      _ ≤ 4 / (N : ℝ) := div_le_div_of_nonneg_right Real.pi_lt_four.le hN_pos.le
  have hy_le_1 : y ≤ 1 := by
    have hθ_le_1 : θ ≤ 1 := by
      have h10 : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10
      calc θ ≤ 4 / (N : ℝ) := hθ_le_4N
        _ ≤ 4 / 10 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h10
        _ ≤ 1 := by norm_num
    nlinarith
  have hc_low := one_sub_mul_le_pow_real hy_le_1 N
  have hc_high := pow_le_second_order_real hy_nonneg hy_le_1 N
  have hc_eq : (1 - y) ^ N = (Real.cos θ) ^ N := by
    congr 1
    ring
  rw [hc_eq] at hc_low hc_high
  have hupper : (N : ℝ) * (1 - (Real.cos θ) ^ N) - ((N : ℝ) * θ) ^ 2 / 2 ≤ 0 := by
    have h1 : (N : ℝ) * (1 - (Real.cos θ) ^ N) ≤ (N : ℝ) ^ 2 * y := by nlinarith
    have h2 : (N : ℝ) ^ 2 * y ≤ ((N : ℝ) * θ) ^ 2 / 2 := by
      calc (N : ℝ) ^ 2 * y
        _ ≤ (N : ℝ) ^ 2 * (θ ^ 2 / 2) := mul_le_mul_of_nonneg_left hy_le_sq (sq_nonneg _)
        _ = ((N : ℝ) * θ) ^ 2 / 2 := by ring
    linarith
  have hlower : -(((N : ℝ) ^ 2 * θ ^ 4 / 24) + ((N : ℝ) ^ 3 * θ ^ 4 / 8)) ≤
      (N : ℝ) * (1 - (Real.cos θ) ^ N) - ((N : ℝ) * θ) ^ 2 / 2 := by
    have h1 : (N : ℝ) ^ 2 * y - (N : ℝ) * ((N : ℝ) * ((N : ℝ) - 1) / 2) * y ^ 2 ≤
        (N : ℝ) * (1 - (Real.cos θ) ^ N) := by
      have := mul_le_mul_of_nonneg_left (show (N : ℝ) * y -
        ((N : ℝ) * ((N : ℝ) - 1) / 2) * y ^ 2 ≤ 1 - (Real.cos θ) ^ N by linarith) hN_pos.le
      nlinarith
    have h2 : (N : ℝ) ^ 2 * (θ ^ 2 / 2 - θ ^ 4 / 24) ≤ (N : ℝ) ^ 2 * y :=
      mul_le_mul_of_nonneg_left hy_ge (sq_nonneg _)
    have hy2 : y ^ 2 ≤ θ ^ 4 / 4 := by
      have : y ^ 2 ≤ (θ ^ 2 / 2) ^ 2 := pow_le_pow_left₀ hy_nonneg hy_le_sq 2
      linarith
    have hN1_nn : 0 ≤ (N : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      linarith
    have h3 : (N : ℝ) * ((N : ℝ) * ((N : ℝ) - 1) / 2) * y ^ 2 ≤ (N : ℝ) ^ 3 * θ ^ 4 / 8 := by
      have h3a : (N : ℝ) * ((N : ℝ) * ((N : ℝ) - 1) / 2) * y ^ 2 ≤
          (N : ℝ) * ((N : ℝ) * (N : ℝ) / 2) * (θ ^ 4 / 4) := by
        gcongr
        linarith
      linarith
    linarith
  have hNθ4 : (N : ℝ) ^ 4 * θ ^ 4 ≤ 256 := by
    have h4 : (N : ℝ) * θ ≤ 4 := by
      rw [← le_div_iff₀' hN_pos]
      exact hθ_le_4N
    have h4p : ((N : ℝ) * θ) ^ 4 ≤ 4 ^ 4 := pow_le_pow_left₀ (by positivity) h4 4
    nlinarith
  have h100 : (N : ℝ) ^ 2 * θ ^ 4 / 24 + (N : ℝ) ^ 3 * θ ^ 4 / 8 ≤ 100 / (N : ℝ) := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have ha1 : (N : ℝ) ^ 2 * θ ^ 4 / 24 ≤ (N : ℝ) ^ 3 * θ ^ 4 / 24 := by
      have hsq : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by nlinarith
      gcongr
    have hb1 : (N : ℝ) ^ 3 * θ ^ 4 / 24 + (N : ℝ) ^ 3 * θ ^ 4 / 8 = (N : ℝ) ^ 3 * θ ^ 4 / 6 := by
      ring
    have hc1 : (N : ℝ) ^ 3 * θ ^ 4 / 6 = ((N : ℝ) ^ 4 * θ ^ 4) / (6 * (N : ℝ)) := by
      field_simp [hN_pos.ne']
    have hd1 : ((N : ℝ) ^ 4 * θ ^ 4) / (6 * (N : ℝ)) ≤ 256 / (6 * (N : ℝ)) := by gcongr
    have he1 : 256 / (6 * (N : ℝ)) ≤ 100 / (N : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hN_pos]
      nlinarith
    linarith
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

private lemma tendsto_cos_hopfKernelAngle_pow {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    Filter.Tendsto (fun N : ℕ ↦ (Real.cos (hopfKernelAngle N a b)) ^ N)
      Filter.atTop (nhds 1) := by
  have hev_cos := eventually_cos_pow_gt hb hba
  have h0 : Filter.Tendsto (fun N : ℕ ↦ 1 - (Real.cos (hopfKernelAngle N a b)) ^ N)
      Filter.atTop (nhds 0) := by
    have hbound := eventually_one_sub_cos_pow hb hba
    have hN_inv : Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hev_le : ∀ᶠ N : ℕ in Filter.atTop,
        ‖((N : ℝ) * (1 - (Real.cos (hopfKernelAngle N a b)) ^ N) -
          ((N : ℝ) * hopfKernelAngle N a b) ^ 2 / 2) +
          ((N : ℝ) * hopfKernelAngle N a b) ^ 2 / 2‖ ≤ 1 + Real.pi ^ 2 / 2 := by
      filter_upwards [hev_cos, hbound.eventually (Metric.ball_mem_nhds 0 one_pos),
        Filter.eventually_ge_atTop 2] with N hgt hball hN2
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmem := hopfKernelAngle_mem_Icc hN2 hb hba hgt.le
      have hNθ_nonneg : 0 ≤ (N : ℝ) * hopfKernelAngle N a b :=
        mul_nonneg hN_pos.le (hopfKernelAngle_pos hN2 hb hba hgt.le).le
      have hNθ_le : (N : ℝ) * hopfKernelAngle N a b ≤ Real.pi := by
        calc (N : ℝ) * hopfKernelAngle N a b
          _ ≤ (N : ℝ) * (Real.pi / ((N : ℝ) + 1)) := mul_le_mul_of_nonneg_left hmem.2 hN_pos.le
          _ ≤ ((N : ℝ) + 1) * (Real.pi / ((N : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right (by linarith)
                (div_nonneg Real.pi_pos.le (by positivity))
          _ = Real.pi := mul_div_cancel₀ _ (by positivity)
      have hsq : ((N : ℝ) * hopfKernelAngle N a b) ^ 2 / 2 ≤ Real.pi ^ 2 / 2 := by
        have := pow_le_pow_left₀ hNθ_nonneg hNθ_le 2
        linarith
      have h1 : ‖(N : ℝ) * (1 - (Real.cos (hopfKernelAngle N a b)) ^ N) -
          ((N : ℝ) * hopfKernelAngle N a b) ^ 2 / 2‖ ≤ 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hball.le
      calc ‖((N : ℝ) * (1 - (Real.cos (hopfKernelAngle N a b)) ^ N) -
              ((N : ℝ) * hopfKernelAngle N a b) ^ 2 / 2) +
              ((N : ℝ) * hopfKernelAngle N a b) ^ 2 / 2‖
        _ ≤ ‖(N : ℝ) * (1 - (Real.cos (hopfKernelAngle N a b)) ^ N) -
              ((N : ℝ) * hopfKernelAngle N a b) ^ 2 / 2‖ +
            ‖((N : ℝ) * hopfKernelAngle N a b) ^ 2 / 2‖ := norm_add_le _ _
        _ ≤ 1 + Real.pi ^ 2 / 2 := by
            gcongr
            rw [Real.norm_of_nonneg (by positivity)]
            exact hsq
    have hmul0 : Filter.Tendsto
        (fun N : ℕ ↦ ((N : ℝ))⁻¹ * ((N : ℝ) * (1 - (Real.cos (hopfKernelAngle N a b)) ^ N)))
        Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hlim0 := hN_inv.const_mul (1 + Real.pi ^ 2 / 2)
      rw [mul_zero] at hlim0
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim0
      filter_upwards [hev_le] with N hle
      have hadd : (N : ℝ) * (1 - (Real.cos (hopfKernelAngle N a b)) ^ N) =
          ((N : ℝ) * (1 - (Real.cos (hopfKernelAngle N a b)) ^ N) -
            ((N : ℝ) * hopfKernelAngle N a b) ^ 2 / 2) +
            ((N : ℝ) * hopfKernelAngle N a b) ^ 2 / 2 := by ring
      rw [norm_mul, hadd]
      calc ‖(N : ℝ)⁻¹‖ * ‖_‖
        _ ≤ ‖(N : ℝ)⁻¹‖ * (1 + Real.pi ^ 2 / 2) := by gcongr
        _ = (1 + Real.pi ^ 2 / 2) * (N : ℝ)⁻¹ := by
            rw [Real.norm_of_nonneg (by positivity), mul_comm]
    refine hmul0.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
    have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    field_simp [hN_ne]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0

private lemma tendsto_mul_hopfKernelAngle {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * hopfKernelAngle N a b) Filter.atTop
      (nhds (Real.arccos (-b / a))) := by
  have ha : 0 < a := hb.trans_lt hba
  have hev_cos := eventually_cos_pow_gt hb hba
  have hc_pow1 := tendsto_cos_hopfKernelAngle_pow hb hba
  have hcos_lim : Filter.Tendsto (fun N : ℕ ↦ Real.cos ((N : ℝ) * hopfKernelAngle N a b))
      Filter.atTop (nhds (-b / a)) := by
    have hdiv : Filter.Tendsto
        (fun N : ℕ ↦ -(b / a) / (Real.cos (hopfKernelAngle N a b)) ^ N)
        Filter.atTop (nhds (-(b / a) / 1)) :=
      tendsto_const_nhds.div hc_pow1 one_ne_zero
    rw [div_one, show -(b / a) = -b / a by ring] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hev_cos, Filter.eventually_ge_atTop 2] with N hgt hN2
    have hθ0 := hopfKernelAngle_pos hN2 hb hba hgt.le
    have hθ2 := hopfKernelAngle_lt_pi_div_two hN2 hb hba hgt.le
    have hcos_pos : 0 < Real.cos (hopfKernelAngle N a b) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ2⟩
    have hphase := hopfKernelPhase_hopfKernelAngle hN2 hb hba hgt.le
    rw [hopfKernelPhase_def] at hphase
    have hpow_ne : (Real.cos (hopfKernelAngle N a b)) ^ N ≠ 0 := pow_ne_zero N hcos_pos.ne'
    field_simp [hpow_ne, ha.ne']
    have hmul : -Real.cos ((N : ℝ) * hopfKernelAngle N a b) *
        (Real.cos (hopfKernelAngle N a b)) ^ N * a = b := by
      calc -Real.cos ((N : ℝ) * hopfKernelAngle N a b) *
            (Real.cos (hopfKernelAngle N a b)) ^ N * a
        _ = (b / a) * a := by rw [hphase]
        _ = b := div_mul_cancel₀ b ha.ne'
    linarith [hmul]
  have hcont := Real.continuous_arccos.continuousAt.tendsto.comp hcos_lim
  refine hcont.congr' ?_
  filter_upwards [hev_cos, Filter.eventually_ge_atTop 2] with N hgt hN2
  have hmem := mul_hopfKernelAngle_mem_Ico hN2 hb hba hgt.le
  dsimp only [Function.comp_def]
  exact Real.arccos_cos (by linarith [Real.pi_pos, hmem.1]) hmem.2.le

private lemma tendsto_mul_one_sub_cos_hopfKernelAngle_pow {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ) * (1 - (Real.cos (hopfKernelAngle N a b)) ^ N))
      Filter.atTop (nhds ((Real.arccos (-b / a)) ^ 2 / 2)) := by
  have hsq := (((tendsto_mul_hopfKernelAngle hb hba).pow 2).div_const 2).add
    (eventually_one_sub_cos_pow hb hba)
  rw [add_zero] at hsq
  exact hsq.congr fun N ↦ by ring

private lemma eventually_cos_mul_hopfKernelAngle_ne {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    ∀ᶠ N : ℕ in Filter.atTop,
      Real.cos ((N : ℝ) * hopfKernelAngle N a b) ≠ -b / a := by
  have ha : 0 < a := hb.trans hba
  filter_upwards [eventually_cos_pow_gt hb.le hba, Filter.eventually_ge_atTop 2] with N hgt hN2
  have h0 : 0 < hopfKernelAngle N a b := hopfKernelAngle_pos hN2 hb.le hba hgt.le
  have h2 : hopfKernelAngle N a b < Real.pi / 2 :=
    hopfKernelAngle_lt_pi_div_two hN2 hb.le hba hgt.le
  have hcos_pos : 0 < Real.cos (hopfKernelAngle N a b) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩
  have hlt_one : Real.cos (hopfKernelAngle N a b) < 1 := by
    simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨h0.le, h2.le.trans (by linarith [Real.pi_pos])⟩ h0
  have hpow_lt : (Real.cos (hopfKernelAngle N a b)) ^ N < 1 :=
    pow_lt_one₀ hcos_pos.le hlt_one (by omega)
  have hphase := hopfKernelPhase_hopfKernelAngle hN2 hb.le hba hgt.le
  rw [hopfKernelPhase_def] at hphase
  intro heq
  rw [heq] at hphase
  have hmul : (b / a) * (1 - (Real.cos (hopfKernelAngle N a b)) ^ N) = 0 := by
    have hsub : -(-b / a) * Real.cos (hopfKernelAngle N a b) ^ N =
        (b / a) * Real.cos (hopfKernelAngle N a b) ^ N := by ring
    linarith
  linarith [mul_pos (div_pos hb ha) (sub_pos.mpr hpow_lt)]

private lemma eventually_mul_hopfKernelAngle_ne_arccos {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) * hopfKernelAngle N a b ≠ Real.arccos (-b / a) := by
  have ha : 0 < a := hb.trans hba
  filter_upwards [eventually_cos_mul_hopfKernelAngle_ne hb hba] with N hne heq
  apply hne
  rw [heq]
  exact Real.cos_arccos (by rw [le_div_iff₀ ha]; linarith) (by rw [div_le_iff₀ ha]; linarith)

private lemma tendsto_mul_hopfKernelAngle_sub_arccos {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ) * ((N : ℝ) * hopfKernelAngle N a b - Real.arccos (-b / a)))
      Filter.atTop (nhds (b * (Real.arccos (-b / a)) ^ 2 / (2 * Real.sqrt (a ^ 2 - b ^ 2)))) := by
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha : 0 < a := hba
    rw [zero_mul, zero_div]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN2
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hopfKernelAngle_zero_right hN2 ha]
    have harg : (N : ℝ) * (Real.pi / (2 * (N : ℝ))) = Real.pi / 2 := by field_simp [hN0]
    simp [harg, Real.arccos_zero]
  · have ha : 0 < a := hb_pos.trans hba
    have hev_cos := eventually_cos_pow_gt hb_pos.le hba
    have hc_pow1 := tendsto_cos_hopfKernelAngle_pow hb_pos.le hba
    have hc_sub := tendsto_mul_one_sub_cos_hopfKernelAngle_pow hb_pos.le hba
    have hcos_ne := eventually_cos_mul_hopfKernelAngle_ne hb_pos hba
    have hcos_lim : Filter.Tendsto (fun N : ℕ ↦ Real.cos ((N : ℝ) * hopfKernelAngle N a b))
        Filter.atTop (nhds (-b / a)) := by
      have hcont := Real.continuous_cos.continuousAt.tendsto.comp
        (tendsto_mul_hopfKernelAngle hb_pos.le hba)
      rwa [Real.cos_arccos (by rw [le_div_iff₀ ha]; linarith) (by rw [div_le_iff₀ ha]; linarith)]
        at hcont
    have hcos_diff : Filter.Tendsto
        (fun N : ℕ ↦ (N : ℝ) * (Real.cos ((N : ℝ) * hopfKernelAngle N a b) - (-b / a)))
        Filter.atTop (nhds (-(b / a) * ((Real.arccos (-b / a)) ^ 2 / 2))) := by
      have hlim := ((hc_sub.div hc_pow1 one_ne_zero).const_mul (-(b / a)))
      rw [div_one] at hlim
      refine hlim.congr' ?_
      filter_upwards [hev_cos, Filter.eventually_ge_atTop 2] with N hgt hN2
      have hθ0 := hopfKernelAngle_pos hN2 hb_pos.le hba hgt.le
      have hθ2 := hopfKernelAngle_lt_pi_div_two hN2 hb_pos.le hba hgt.le
      have hcos_pos : 0 < Real.cos (hopfKernelAngle N a b) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ2⟩
      have hphase := hopfKernelPhase_hopfKernelAngle hN2 hb_pos.le hba hgt.le
      rw [hopfKernelPhase_def] at hphase
      have hpow_ne : (Real.cos (hopfKernelAngle N a b)) ^ N ≠ 0 := pow_ne_zero N hcos_pos.ne'
      have heq : Real.cos ((N : ℝ) * hopfKernelAngle N a b) =
          -(b / a) / (Real.cos (hopfKernelAngle N a b)) ^ N := by
        have hmul : Real.cos ((N : ℝ) * hopfKernelAngle N a b) *
            (Real.cos (hopfKernelAngle N a b)) ^ N = -(b / a) := by
          linarith [hphase]
        exact eq_div_of_mul_eq hpow_ne hmul
      dsimp only [Pi.div_def]
      rw [heq]
      field_simp [hpow_ne, ha.ne']
      ring
    have harccos_deriv : HasDerivAt Real.arccos
        (-(1 / Real.sqrt (1 - (-b / a) ^ 2))) (-b / a) := by
      refine Real.hasDerivAt_arccos ?_ ?_
      · rw [ne_eq, div_eq_iff ha.ne']
        linarith
      · rw [ne_eq, div_eq_iff ha.ne']
        linarith
    have hcomp_slope : Filter.Tendsto
        (fun N : ℕ ↦ slope Real.arccos (-b / a) (Real.cos ((N : ℝ) * hopfKernelAngle N a b)))
        Filter.atTop (nhds (-(1 / Real.sqrt (1 - (-b / a) ^ 2)))) :=
      harccos_deriv.tendsto_slope.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcos_lim hcos_ne)
    have hprod := hcomp_slope.mul hcos_diff
    have hlimit_eq : -(1 / Real.sqrt (1 - (-b / a) ^ 2)) *
        (-(b / a) * ((Real.arccos (-b / a)) ^ 2 / 2)) =
        b * (Real.arccos (-b / a)) ^ 2 / (2 * Real.sqrt (a ^ 2 - b ^ 2)) := by
      have hsq_eq : Real.sqrt (1 - (-b / a) ^ 2) = Real.sqrt (a ^ 2 - b ^ 2) / a := by
        have h1 : 1 - (-b / a) ^ 2 = (a ^ 2 - b ^ 2) / a ^ 2 := by field_simp [ha.ne']
        rw [h1, Real.sqrt_div (by nlinarith), Real.sqrt_sq ha.le]
      have hq_ne : Real.sqrt (a ^ 2 - b ^ 2) ≠ 0 :=
        (Real.sqrt_pos_of_pos (by nlinarith)).ne'
      rw [hsq_eq]
      field_simp [ha.ne', hq_ne]
    rw [hlimit_eq] at hprod
    refine hprod.congr' ?_
    filter_upwards [hev_cos, Filter.eventually_ge_atTop 2, hcos_ne] with N hgt hN2 hne
    have hmem := mul_hopfKernelAngle_mem_Ioo hN2 hb_pos hba hgt.le
    rw [slope_def_field, Real.arccos_cos (by linarith [Real.pi_pos, hmem.1]) hmem.2.le]
    have hba_sub : b + a * Real.cos ((N : ℝ) * hopfKernelAngle N a b) ≠ 0 := by
      intro h0
      apply hne
      have h1 : a * Real.cos ((N : ℝ) * hopfKernelAngle N a b) = -b := by linarith
      calc Real.cos ((N : ℝ) * hopfKernelAngle N a b)
        _ = (a * Real.cos ((N : ℝ) * hopfKernelAngle N a b)) / a := by field_simp [ha.ne']
        _ = -b / a := by rw [h1]
    have hdiv_eq : Real.cos ((N : ℝ) * hopfKernelAngle N a b) - (-b / a) =
        (b + a * Real.cos ((N : ℝ) * hopfKernelAngle N a b)) / a := by
      field_simp [ha.ne']
      ring
    rw [hdiv_eq]
    field_simp [hba_sub, ha.ne']

private lemma le_tan_of_nonneg_of_lt_pi_div_two {θ : ℝ} (h0 : 0 ≤ θ) (h2 : θ < Real.pi / 2) :
    θ ≤ Real.tan θ := by
  have hmono : MonotoneOn (fun x : ℝ ↦ Real.tan x - x) (Set.Icc 0 θ) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun x : ℝ ↦ 1 / Real.cos x ^ 2 - 1) (convex_Icc 0 θ) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ continuousOn_id
      intro x hx
      refine (Real.continuousAt_tan.mpr ?_).continuousWithinAt
      exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1],
        lt_of_le_of_lt hx.2 h2⟩).ne'
    · intro x hx
      rw [interior_Icc] at hx
      have hcos_ne : Real.cos x ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1],
          lt_trans hx.2 h2⟩).ne'
      exact ((Real.hasDerivAt_tan hcos_ne).sub (hasDerivAt_id x)).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hcos_ne : Real.cos x ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1],
          lt_trans hx.2 h2⟩).ne'
      have h1 : (Real.cos x) ^ 2 ≤ 1 := by
        nlinarith [Real.cos_le_one x, Real.neg_one_le_cos x]
      have h2' : 0 < (Real.cos x) ^ 2 := sq_pos_of_ne_zero hcos_ne
      rw [sub_nonneg, one_div, one_le_inv₀ h2']
      exact h1
  have h00 := hmono ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
  simp only [Real.tan_zero, sub_zero] at h00
  linarith

private lemma tan_hopfKernelAngle_sub_le {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    ∀ᶠ N : ℕ in Filter.atTop,
      0 ≤ Real.tan (hopfKernelAngle N a b) - hopfKernelAngle N a b ∧
        Real.tan (hopfKernelAngle N a b) - hopfKernelAngle N a b ≤ 64 / (N : ℝ) ^ 3 := by
  filter_upwards [eventually_cos_pow_gt hb hba, Filter.eventually_ge_atTop 10] with N hgt hN10
  have hN2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set θ := hopfKernelAngle N a b
  have hθ_pos : 0 < θ := hopfKernelAngle_pos hN2 hb hba hgt.le
  have hθ_lt : θ < Real.pi / 2 := hopfKernelAngle_lt_pi_div_two hN2 hb hba hgt.le
  have hθ_mem := hopfKernelAngle_mem_Icc hN2 hb hba hgt.le
  have hθ_le : θ ≤ 4 / (N : ℝ) := by
    have h1 : Real.pi / ((N : ℝ) + 1) ≤ 4 / (N : ℝ) :=
      div_le_div₀ (by norm_num) Real.pi_lt_four.le hN_pos (by linarith)
    exact hθ_mem.2.trans h1
  have hθ_le_1 : θ ≤ 1 := by
    have h10 : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10
    calc θ ≤ 4 / (N : ℝ) := hθ_le
      _ ≤ 4 / 10 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h10
      _ ≤ 1 := by norm_num
  have hcos_ge : 1 - θ ^ 2 / 2 ≤ Real.cos θ := Real.one_sub_sq_div_two_le_cos
  have hcos_pos : 1 / 2 ≤ Real.cos θ := by nlinarith
  have htan_ge : θ ≤ Real.tan θ := le_tan_of_nonneg_of_lt_pi_div_two hθ_pos.le hθ_lt
  have htan_le : Real.tan θ - θ ≤ θ ^ 3 := by
    rw [Real.tan_eq_sin_div_cos, sub_le_iff_le_add, div_le_iff₀ (by linarith)]
    have hsin_le : Real.sin θ ≤ θ := Real.sin_le hθ_pos.le
    have hmul : θ * (1 - θ ^ 2 / 2) ≤ θ * Real.cos θ :=
      mul_le_mul_of_nonneg_left hcos_ge hθ_pos.le
    have hdiff : θ - θ ^ 3 / 2 ≤ θ * Real.cos θ := by linarith
    nlinarith [sq_nonneg θ, mul_nonneg (pow_nonneg hθ_pos.le 3) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  refine ⟨sub_nonneg.mpr htan_ge, ?_⟩
  calc Real.tan θ - θ
    _ ≤ θ ^ 3 := htan_le
    _ ≤ (4 / (N : ℝ)) ^ 3 := by gcongr
    _ = 64 / (N : ℝ) ^ 3 := by ring

private lemma tendsto_mul_sq_tan_sub_hopfKernelAngle {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ) * ((N : ℝ) * Real.tan (hopfKernelAngle N a b) -
        (N : ℝ) * hopfKernelAngle N a b))
      Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h0 : Filter.Tendsto (fun N : ℕ ↦ 64 / (N : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0
  filter_upwards [tan_hopfKernelAngle_sub_le hb hba, Filter.eventually_ge_atTop 1] with
    N ⟨htan_nn, htan_le⟩ hN1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.norm_eq_abs, abs_of_nonneg (by
    rw [show (N : ℝ) * ((N : ℝ) * Real.tan (hopfKernelAngle N a b) -
      (N : ℝ) * hopfKernelAngle N a b) =
      (N : ℝ) ^ 2 * (Real.tan (hopfKernelAngle N a b) - hopfKernelAngle N a b) by ring]
    exact mul_nonneg (sq_nonneg _) htan_nn)]
  calc (N : ℝ) * ((N : ℝ) * Real.tan (hopfKernelAngle N a b) - (N : ℝ) * hopfKernelAngle N a b)
    _ = (N : ℝ) ^ 2 * (Real.tan (hopfKernelAngle N a b) - hopfKernelAngle N a b) := by ring
    _ ≤ (N : ℝ) ^ 2 * (64 / (N : ℝ) ^ 3) := by gcongr
    _ = 64 / (N : ℝ) := by field_simp [hN_pos.ne']

/-- Zeroth-order convergence of the finite-$N$ primary Hopf angular frequency $q_N$
(`hopfKernelFreq N a b`) to the single-delay primary Hopf frequency $q = \sqrt{a^2 - b^2}$
(`hopfCriticalFreq a b`) as $N \to \infty$ for $0 \le b < a$. -/
theorem tendsto_hopfKernelFreq {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    Filter.Tendsto (fun N : ℕ ↦ hopfKernelFreq N a b) Filter.atTop
      (nhds (hopfCriticalFreq a b)) := by
  have ha : 0 < a := hb.trans_lt hba
  have hsin_lim : Filter.Tendsto
      (fun N : ℕ ↦ Real.sin ((N : ℝ) * hopfKernelAngle N a b))
      Filter.atTop (nhds (Real.sin (Real.arccos (-b / a)))) :=
    Real.continuous_sin.continuousAt.tendsto.comp (tendsto_mul_hopfKernelAngle hb hba)
  have hprod := (hsin_lim.const_mul a).mul (tendsto_cos_hopfKernelAngle_pow hb hba)
  have hlim_eq : a * Real.sin (Real.arccos (-b / a)) * 1 = hopfCriticalFreq a b := by
    rw [mul_one, Real.sin_arccos, hopfCriticalFreq_def]
    have h1 : 1 - (-b / a) ^ 2 = (a ^ 2 - b ^ 2) / a ^ 2 := by field_simp [ha.ne']
    rw [h1, Real.sqrt_div (by nlinarith), Real.sqrt_sq ha.le, mul_div_cancel₀ _ ha.ne']
  rw [hlim_eq] at hprod
  exact hprod.congr fun N ↦ by simp [hopfKernelFreq_def]

/-- Convergence of the finite-$N$ primary Hopf critical delay (`hopfKernelDelay N a b`) to the
single-delay primary Hopf critical delay $T_{\mathrm{Hopf}}$ as $N \to \infty$ for
$0 \le b < a$. -/
theorem tendsto_hopfKernelDelay {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    Filter.Tendsto (fun N : ℕ ↦ hopfKernelDelay N a b) Filter.atTop
      (nhds (hopfCriticalDelay a b)) := by
  have hα_lim := tendsto_mul_hopfKernelAngle hb hba
  have htan_lim : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * Real.tan (hopfKernelAngle N a b))
      Filter.atTop (nhds (Real.arccos (-b / a))) := by
    have hinv : Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hmul := hinv.mul (tendsto_mul_sq_tan_sub_hopfKernelAngle hb hba)
    rw [zero_mul] at hmul
    have hdiff0 : Filter.Tendsto
        (fun N : ℕ ↦ (N : ℝ) * Real.tan (hopfKernelAngle N a b) - (N : ℝ) * hopfKernelAngle N a b)
        Filter.atTop (nhds 0) := by
      refine hmul.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
      have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      field_simp [hN_ne]
    simpa using hdiff0.add hα_lim
  have hq_ne : hopfCriticalFreq a b ≠ 0 := (hopfCriticalFreq_pos hb hba).ne'
  have hlim_eq : Real.arccos (-b / a) / hopfCriticalFreq a b = hopfCriticalDelay a b := by
    rw [hopfCriticalDelay_def, hopfCriticalFreq_def]
  have hdiv := htan_lim.div (tendsto_hopfKernelFreq hb hba) hq_ne
  rw [hlim_eq] at hdiv
  exact hdiv.congr fun N ↦ by simp [hopfKernelDelay_def]

/-- First-order $1/N$ asymptotic perturbation of the finite-$N$ primary Hopf angular frequency
$q_N$ (`hopfKernelFreq N a b`) around $q = \sqrt{a^2 - b^2}$ (`hopfCriticalFreq a b`) for
$0 \le b < a$:
$$\lim_{N \to \infty} N (q_N - q) = -\frac{a^2 \arccos(-b / a)^2}{2 \sqrt{a^2 - b^2}}.$$ -/
theorem tendsto_mul_hopfKernelFreq_sub {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * (hopfKernelFreq N a b - hopfCriticalFreq a b))
      Filter.atTop
      (nhds (-(a ^ 2 * (Real.arccos (-b / a)) ^ 2) / (2 * Real.sqrt (a ^ 2 - b ^ 2)))) := by
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha : 0 < a := hba
    have hlim := (tendsto_mul_one_sub_cos_hopfKernelAngle_pow le_rfl hba).const_mul (-a)
    have hlim_eq : (-a) * ((Real.arccos (-(0 : ℝ) / a)) ^ 2 / 2) =
        -(a ^ 2 * (Real.arccos (-(0 : ℝ) / a)) ^ 2) / (2 * Real.sqrt (a ^ 2 - 0 ^ 2)) := by
      rw [show a ^ 2 - (0 : ℝ) ^ 2 = a ^ 2 by ring, Real.sqrt_sq ha.le]
      field_simp [ha.ne']
    rw [hlim_eq] at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN2
    rw [hopfKernelFreq_zero_right hN2 ha, hopfCriticalFreq_zero_right ha.le,
      hopfKernelAngle_zero_right hN2 ha]
    ring
  · have ha : 0 < a := hb_pos.trans hba
    have hα_lim := tendsto_mul_hopfKernelAngle hb_pos.le hba
    have hNα_lim := tendsto_mul_hopfKernelAngle_sub_arccos hb_pos.le hba
    have hNc_lim := tendsto_mul_one_sub_cos_hopfKernelAngle_pow hb_pos.le hba
    have hα_ne := eventually_mul_hopfKernelAngle_ne_arccos hb_pos hba
    set α := Real.arccos (-b / a)
    set q := Real.sqrt (a ^ 2 - b ^ 2)
    have hq_pos : 0 < q := Real.sqrt_pos_of_pos (by nlinarith)
    have hsinα_eq : Real.sin α = q / a := by
      rw [show α = Real.arccos (-b / a) from rfl, Real.sin_arccos]
      have h1 : 1 - (-b / a) ^ 2 = (a ^ 2 - b ^ 2) / a ^ 2 := by field_simp [ha.ne']
      rw [h1, Real.sqrt_div (by nlinarith), Real.sqrt_sq ha.le]
    have hcosα_eq : Real.cos α = -b / a :=
      Real.cos_arccos (by rw [le_div_iff₀ ha]; linarith) (by rw [div_le_iff₀ ha]; linarith)
    have hsin_slope : Filter.Tendsto
        (fun N : ℕ ↦ slope Real.sin α ((N : ℝ) * hopfKernelAngle N a b))
        Filter.atTop (nhds (Real.cos α)) :=
      (Real.hasDerivAt_sin α).tendsto_slope.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hα_lim hα_ne)
    have hterm1 : Filter.Tendsto
        (fun N : ℕ ↦ a * (slope Real.sin α ((N : ℝ) * hopfKernelAngle N a b) *
          ((N : ℝ) * ((N : ℝ) * hopfKernelAngle N a b - α))))
        Filter.atTop (nhds (a * (Real.cos α * (b * α ^ 2 / (2 * q))))) :=
      (hsin_slope.mul hNα_lim).const_mul a
    have hsin_lim : Filter.Tendsto
        (fun N : ℕ ↦ Real.sin ((N : ℝ) * hopfKernelAngle N a b))
        Filter.atTop (nhds (Real.sin α)) :=
      Real.continuous_sin.continuousAt.tendsto.comp hα_lim
    have hterm2 : Filter.Tendsto
        (fun N : ℕ ↦ a * Real.sin ((N : ℝ) * hopfKernelAngle N a b) *
          ((N : ℝ) * (1 - (Real.cos (hopfKernelAngle N a b)) ^ N)))
        Filter.atTop (nhds (a * Real.sin α * (α ^ 2 / 2))) :=
      (hsin_lim.const_mul a).mul hNc_lim
    have hdiff := hterm1.sub hterm2
    have hq2 : q ^ 2 = a ^ 2 - b ^ 2 := Real.sq_sqrt (by nlinarith)
    have hdiff_val :
        a * (Real.cos α * (b * α ^ 2 / (2 * q))) - a * Real.sin α * (α ^ 2 / 2) =
          -(a ^ 2 * α ^ 2) / (2 * q) := by
      rw [hcosα_eq, hsinα_eq]
      have hq2_add : q ^ 2 + b ^ 2 = a ^ 2 := by linarith
      have ht1 : a * ((-b / a) * (b * α ^ 2 / (2 * q))) = -(b ^ 2 * α ^ 2) / (2 * q) := by
        field_simp [ha.ne']
      have ht2 : a * (q / a) * (α ^ 2 / 2) = q ^ 2 * α ^ 2 / (2 * q) := by
        field_simp [ha.ne', hq_pos.ne']
      rw [ht1, ht2, ← sub_div]
      congr 1
      linear_combination -α ^ 2 * hq2_add
    rw [hdiff_val] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [hα_ne] with N hne
    have hsub_ne : (N : ℝ) * hopfKernelAngle N a b - α ≠ 0 := sub_ne_zero.mpr hne
    have hq_eq : hopfCriticalFreq a b = a * Real.sin α := by
      rw [hopfCriticalFreq_def, show Real.sqrt (a ^ 2 - b ^ 2) = q from rfl, hsinα_eq]
      field_simp [ha.ne']
    rw [hopfKernelFreq_def, hq_eq, slope_def_field]
    field_simp [hsub_ne]
    ring

/-- For $0 \le b < a$, the scaled critical-delay shift
$N \bigl(T_{\mathrm{Hopf}}^{(N)} - T_{\mathrm{Hopf}}\bigr)$ converges as $N \to \infty$ to the
first-order coefficient $k_1(a, b)$ (`hopfFirstOrderCoeff a b`). -/
theorem tendsto_mul_hopfKernelDelay_sub {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * (hopfKernelDelay N a b - hopfCriticalDelay a b))
      Filter.atTop (nhds (hopfFirstOrderCoeff a b)) := by
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha : 0 < a := hba
    have hq_pos : 0 < hopfCriticalFreq a 0 := hopfCriticalFreq_pos le_rfl hba
    have hq_lim : Filter.Tendsto (fun N : ℕ ↦ hopfKernelFreq N a 0) Filter.atTop
        (nhds (hopfCriticalFreq a 0)) :=
      tendsto_hopfKernelFreq le_rfl hba
    have hterm1 : Filter.Tendsto
        (fun N : ℕ ↦ (N : ℝ) * (((N : ℝ) * Real.tan (hopfKernelAngle N a 0) -
          (N : ℝ) * hopfKernelAngle N a 0) / hopfKernelFreq N a 0))
        Filter.atTop (nhds 0) := by
      have hdiv := (tendsto_mul_sq_tan_sub_hopfKernelAngle le_rfl hba).div hq_lim hq_pos.ne'
      rw [zero_div] at hdiv
      exact hdiv.congr fun N ↦ by dsimp only [Pi.div_def]; ring
    have hterm2 : Filter.Tendsto
        (fun N : ℕ ↦ (N : ℝ) * hopfKernelAngle N a 0 *
          ((N : ℝ) * (1 - (Real.cos (hopfKernelAngle N a 0)) ^ N)) / hopfKernelFreq N a 0)
        Filter.atTop (nhds (hopfFirstOrderCoeff a 0)) := by
      have h := ((tendsto_mul_hopfKernelAngle le_rfl hba).mul
        (tendsto_mul_one_sub_cos_hopfKernelAngle_pow le_rfl hba)).div hq_lim hq_pos.ne'
      have heq : Real.arccos (-0 / a) * ((Real.arccos (-0 / a)) ^ 2 / 2) /
          hopfCriticalFreq a 0 = hopfFirstOrderCoeff a 0 := by
        rw [hopfCriticalFreq_zero_right ha.le, hopfFirstOrderCoeff_zero_right ha]
        simp [Real.arccos_zero]
        ring
      rwa [heq] at h
    have hsum := hterm1.add hterm2
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_cos_pow_gt le_rfl hba, Filter.eventually_ge_atTop 2] with N hgt hN2
    have hqN_pos : 0 < hopfKernelFreq N a 0 := hopfKernelFreq_pos hN2 le_rfl hba hgt.le
    have hθ_eq : hopfKernelAngle N a 0 = Real.pi / (2 * (N : ℝ)) :=
      hopfKernelAngle_zero_right hN2 ha
    have hqN_eq : hopfKernelFreq N a 0 = a * (Real.cos (hopfKernelAngle N a 0)) ^ N := by
      rw [hopfKernelFreq_zero_right hN2 ha, hθ_eq]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hNθ : (N : ℝ) * hopfKernelAngle N a 0 = Real.pi / 2 := by
      rw [hθ_eq]
      field_simp [hN0]
    have hcos_ne : (Real.cos (hopfKernelAngle N a 0)) ^ N ≠ 0 := by
      have h0 := hopfKernelAngle_pos hN2 le_rfl hba hgt.le
      have h2 := hopfKernelAngle_lt_pi_div_two hN2 le_rfl hba hgt.le
      exact pow_ne_zero N (Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩).ne'
    rw [hopfKernelDelay_def, hopfCriticalDelay_zero_right ha]
    calc (N : ℝ) * (((N : ℝ) * Real.tan (hopfKernelAngle N a 0) -
            (N : ℝ) * hopfKernelAngle N a 0) / hopfKernelFreq N a 0) +
          (N : ℝ) * hopfKernelAngle N a 0 *
            ((N : ℝ) * (1 - (Real.cos (hopfKernelAngle N a 0)) ^ N)) / hopfKernelFreq N a 0
      _ = (N : ℝ) * ((N : ℝ) * Real.tan (hopfKernelAngle N a 0) / hopfKernelFreq N a 0 -
            ((N : ℝ) * hopfKernelAngle N a 0) * (Real.cos (hopfKernelAngle N a 0)) ^ N /
              hopfKernelFreq N a 0) := by
          field_simp [hqN_pos.ne']
          ring
      _ = (N : ℝ) * ((N : ℝ) * Real.tan (hopfKernelAngle N a 0) / hopfKernelFreq N a 0 -
            Real.pi / (2 * a)) := by
          rw [hqN_eq, hNθ]
          field_simp [ha.ne', hcos_ne]
  · have ha : 0 < a := hb_pos.trans hba
    have hα_lim := tendsto_mul_hopfKernelAngle hb_pos.le hba
    have hNα_lim := tendsto_mul_hopfKernelAngle_sub_arccos hb_pos.le hba
    have hNc_lim := tendsto_mul_one_sub_cos_hopfKernelAngle_pow hb_pos.le hba
    have hα_ne := eventually_mul_hopfKernelAngle_ne_arccos hb_pos hba
    have hev_cos := eventually_cos_pow_gt hb_pos.le hba
    set α := Real.arccos (-b / a)
    set q := Real.sqrt (a ^ 2 - b ^ 2)
    have hq_pos : 0 < q := Real.sqrt_pos_of_pos (by nlinarith)
    have hq_lim : Filter.Tendsto (fun N : ℕ ↦ hopfKernelFreq N a b) Filter.atTop (nhds q) := by
      simpa [q, hopfCriticalFreq_def] using tendsto_hopfKernelFreq hb_pos.le hba
    have hsinα_eq : Real.sin α = q / a := by
      rw [show α = Real.arccos (-b / a) from rfl, Real.sin_arccos]
      have h1 : 1 - (-b / a) ^ 2 = (a ^ 2 - b ^ 2) / a ^ 2 := by field_simp [ha.ne']
      rw [h1, Real.sqrt_div (by nlinarith), Real.sqrt_sq ha.le]
    have hcosα_eq : Real.cos α = -b / a :=
      Real.cos_arccos (by rw [le_div_iff₀ ha]; linarith) (by rw [div_le_iff₀ ha]; linarith)
    have hsinα_ne : Real.sin α ≠ 0 := by
      rw [hsinα_eq]
      exact (div_pos hq_pos ha).ne'
    have hterm1 : Filter.Tendsto
        (fun N : ℕ ↦ (N : ℝ) * (((N : ℝ) * Real.tan (hopfKernelAngle N a b) -
          (N : ℝ) * hopfKernelAngle N a b) / hopfKernelFreq N a b))
        Filter.atTop (nhds 0) := by
      have hdiv := (tendsto_mul_sq_tan_sub_hopfKernelAngle hb_pos.le hba).div hq_lim hq_pos.ne'
      rw [zero_div] at hdiv
      exact hdiv.congr fun N ↦ by dsimp only [Pi.div_def]; ring
    have hterm2 : Filter.Tendsto
        (fun N : ℕ ↦ (N : ℝ) * hopfKernelAngle N a b *
          ((N : ℝ) * (1 - (Real.cos (hopfKernelAngle N a b)) ^ N)) / hopfKernelFreq N a b)
        Filter.atTop (nhds (α ^ 3 / (2 * q))) := by
      have h := ((hα_lim.mul hNc_lim).div hq_lim hq_pos.ne')
      have heq : α * (α ^ 2 / 2) / q = α ^ 3 / (2 * q) := by ring
      rwa [heq] at h
    have hf_deriv : HasDerivAt (fun t : ℝ ↦ t / Real.sin t)
        ((1 * Real.sin α - α * Real.cos α) / Real.sin α ^ 2) α :=
      (hasDerivAt_id α).div (Real.hasDerivAt_sin α) hsinα_ne
    have hf_slope : Filter.Tendsto
        (fun t : ℝ ↦ (t / Real.sin t - α / Real.sin α) / (t - α))
        (nhdsWithin α {α}ᶜ)
        (nhds ((1 * Real.sin α - α * Real.cos α) / Real.sin α ^ 2)) :=
      hf_deriv.tendsto_slope.congr fun t ↦ by simp [slope_def_field, div_eq_mul_inv]
    have hterm3 : Filter.Tendsto
        (fun N : ℕ ↦ (N : ℝ) *
          (((N : ℝ) * hopfKernelAngle N a b / Real.sin ((N : ℝ) * hopfKernelAngle N a b) -
            α / Real.sin α) / a))
        Filter.atTop
        (nhds (b * α ^ 2 * (q + b * α) / (2 * q ^ 3))) := by
      have hf_comp : Filter.Tendsto
          (fun N : ℕ ↦ (((N : ℝ) * hopfKernelAngle N a b /
            Real.sin ((N : ℝ) * hopfKernelAngle N a b) - α / Real.sin α) /
            ((N : ℝ) * hopfKernelAngle N a b - α)))
          Filter.atTop (nhds ((1 * Real.sin α - α * Real.cos α) / Real.sin α ^ 2)) :=
        hf_slope.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hα_lim hα_ne)
      have hmul := (hf_comp.mul hNα_lim).div_const a
      have heq_val : ((1 * Real.sin α - α * Real.cos α) / Real.sin α ^ 2) *
          (b * α ^ 2 / (2 * q)) / a =
          b * α ^ 2 * (q + b * α) / (2 * q ^ 3) := by
        rw [hsinα_eq, hcosα_eq]
        field_simp [ha.ne', hq_pos.ne']
        ring
      rw [heq_val] at hmul
      refine hmul.congr' ?_
      filter_upwards [hα_ne] with N hne
      have hsub_ne : (N : ℝ) * hopfKernelAngle N a b - α ≠ 0 := sub_ne_zero.mpr hne
      field_simp [hsub_ne, ha.ne']
    have hsum := (hterm1.add hterm2).add hterm3
    have hsum_val : 0 + α ^ 3 / (2 * q) + b * α ^ 2 * (q + b * α) / (2 * q ^ 3) =
        hopfFirstOrderCoeff a b := by
      rw [hopfFirstOrderCoeff_def, show Real.arccos (-b / a) = α from rfl,
        show Real.sqrt (a ^ 2 - b ^ 2) = q from rfl]
      have hq2 : q ^ 2 = a ^ 2 - b ^ 2 := Real.sq_sqrt (by nlinarith)
      rw [zero_add]
      field_simp [hq_pos.ne']
      calc α ^ 2 * (α * q ^ 2 + b * (q + α * b))
        _ = α ^ 2 * (α * (a ^ 2 - b ^ 2) + b * (q + α * b)) := by rw [hq2]
        _ = α ^ 2 * (q * b + α * a ^ 2) := by ring
    rw [hsum_val] at hsum
    refine hsum.congr' ?_
    filter_upwards [hev_cos, Filter.eventually_ge_atTop 2] with N hgt hN2
    have hqN_pos : 0 < hopfKernelFreq N a b := hopfKernelFreq_pos hN2 hb_pos.le hba hgt.le
    have hsinN_ne : Real.sin ((N : ℝ) * hopfKernelAngle N a b) ≠ 0 := by
      have hmem := mul_hopfKernelAngle_mem_Ioo hN2 hb_pos hba hgt.le
      exact (Real.sin_pos_of_pos_of_lt_pi (lt_trans (by positivity) hmem.1) hmem.2).ne'
    have hcos_ne : (Real.cos (hopfKernelAngle N a b)) ^ N ≠ 0 := by
      have h0 := hopfKernelAngle_pos hN2 hb_pos.le hba hgt.le
      have h2 := hopfKernelAngle_lt_pi_div_two hN2 hb_pos.le hba hgt.le
      have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩
      exact pow_ne_zero N hcos.ne'
    have hTc : hopfCriticalDelay a b = α / (a * Real.sin α) := by
      rw [hopfCriticalDelay_def, show α = Real.arccos (-b / a) from rfl,
        show Real.sqrt (a ^ 2 - b ^ 2) = q from rfl, hsinα_eq]
      field_simp [ha.ne', hq_pos.ne']
    have hTN : hopfKernelDelay N a b =
        (N : ℝ) * Real.tan (hopfKernelAngle N a b) / hopfKernelFreq N a b :=
      hopfKernelDelay_def N a b
    have hqN : hopfKernelFreq N a b =
        a * Real.sin ((N : ℝ) * hopfKernelAngle N a b) *
          (Real.cos (hopfKernelAngle N a b)) ^ N :=
      hopfKernelFreq_def N a b
    rw [hTN, hTc]
    calc (N : ℝ) * (((N : ℝ) * Real.tan (hopfKernelAngle N a b) -
            (N : ℝ) * hopfKernelAngle N a b) / hopfKernelFreq N a b) +
          (N : ℝ) * hopfKernelAngle N a b *
            ((N : ℝ) * (1 - (Real.cos (hopfKernelAngle N a b)) ^ N)) / hopfKernelFreq N a b +
          (N : ℝ) * (((N : ℝ) * hopfKernelAngle N a b /
            Real.sin ((N : ℝ) * hopfKernelAngle N a b) - α / Real.sin α) / a)
      _ = (N : ℝ) * ((N : ℝ) * Real.tan (hopfKernelAngle N a b) / hopfKernelFreq N a b -
            (N : ℝ) * hopfKernelAngle N a b / (a * Real.sin ((N : ℝ) * hopfKernelAngle N a b)) +
            ((N : ℝ) * hopfKernelAngle N a b / (a * Real.sin ((N : ℝ) * hopfKernelAngle N a b)) -
              α / (a * Real.sin α))) := by
          rw [hqN]
          field_simp [hqN_pos.ne', hsinN_ne, hcos_ne, ha.ne', hsinα_ne]
          ring
      _ = (N : ℝ) * ((N : ℝ) * Real.tan (hopfKernelAngle N a b) / hopfKernelFreq N a b -
            α / (a * Real.sin α)) := by ring

/-- For $0 \le b < a$, the scaled relative critical-delay deviation
$N \mu(T_{\mathrm{Hopf}})$ converges as $N \to \infty$ to
$k_1(a, b) / T_{\mathrm{Hopf}}(a, b)$. -/
theorem tendsto_mul_hopfRelDeviation {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * hopfRelDeviation N a b) Filter.atTop
      (nhds (hopfFirstOrderCoeff a b / hopfCriticalDelay a b)) := by
  have hTc_pos : 0 < hopfCriticalDelay a b := hopfCriticalDelay_pos hb hba
  have hk1_pos : 0 < hopfFirstOrderCoeff a b := hopfFirstOrderCoeff_pos hb hba
  have hmul := tendsto_mul_hopfKernelDelay_sub hb hba
  have hpos_ev : ∀ᶠ N : ℕ in Filter.atTop,
      0 < (N : ℝ) * (hopfKernelDelay N a b - hopfCriticalDelay a b) :=
    hmul.eventually (Ioi_mem_nhds hk1_pos)
  have hdiv := hmul.div_const (hopfCriticalDelay a b)
  refine hdiv.congr' ?_
  filter_upwards [hpos_ev, Filter.eventually_ge_atTop 1] with N hpos hN1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hdiff_pos : 0 < hopfKernelDelay N a b - hopfCriticalDelay a b := by nlinarith
  rw [hopfRelDeviation_def, abs_sub_comm, abs_of_pos hdiff_pos]
  ring

/-- Numerical benchmark at the linearized Mackey–Glass parameters $a = 0.4$ and $b = 0.1$:
$|k_1(2/5, 1/10) - 9.458| < 5 \times 10^{-4}$. -/
theorem abs_hopfFirstOrderCoeff_benchmark_sub_lt :
    |hopfFirstOrderCoeff (2 / 5) (1 / 10) - 9458 / 1000| < 5 / 10000 := by
  rw [hopfFirstOrderCoeff_def]
  have harg : (-(1 / 10 : ℝ)) / (2 / 5 : ℝ) = -(1 / 4 : ℝ) := by norm_num
  have hsq : (2 / 5 : ℝ) ^ 2 - (1 / 10 : ℝ) ^ 2 = 3 / 20 := by norm_num
  rw [harg, hsq]
  obtain ⟨ha_lo, ha_hi⟩ := arccos_neg_one_fourth_bounds
  obtain ⟨hs_lo, hs_hi⟩ := sqrt_three_twentieths_bounds
  have hs_pos : 0 < Real.sqrt (3 / 20 : ℝ) := by linarith
  set α := Real.arccos (-(1 / 4 : ℝ))
  set q := Real.sqrt (3 / 20 : ℝ)
  have hnum_lo : (1823474 / 1000000 : ℝ) ^ 2 *
      ((1 / 10) * (387298 / 1000000) + (2 / 5) ^ 2 * (1823474 / 1000000)) <
      α ^ 2 * ((1 / 10) * q + (2 / 5) ^ 2 * α) := by
    gcongr
  have hnum_hi : α ^ 2 * ((1 / 10) * q + (2 / 5) ^ 2 * α) <
      (1823499 / 1000000 : ℝ) ^ 2 *
      ((1 / 10) * (387299 / 1000000) + (2 / 5) ^ 2 * (1823499 / 1000000)) := by
    gcongr
  have hden_lo : 2 * (387298 / 1000000 : ℝ) ^ 3 < 2 * q ^ 3 := by gcongr
  have hden_hi : 2 * q ^ 3 < 2 * (387299 / 1000000 : ℝ) ^ 3 := by gcongr
  rw [abs_lt]
  constructor
  · have hdiv : ((1823474 / 1000000 : ℝ) ^ 2 *
        ((1 / 10) * (387298 / 1000000) + (2 / 5) ^ 2 * (1823474 / 1000000))) /
        (2 * (387299 / 1000000 : ℝ) ^ 3) <
        α ^ 2 * ((1 / 10) * q + (2 / 5) ^ 2 * α) / (2 * q ^ 3) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    norm_num at hdiv
    linarith
  · have hdiv : α ^ 2 * ((1 / 10) * q + (2 / 5) ^ 2 * α) / (2 * q ^ 3) <
        ((1823499 / 1000000 : ℝ) ^ 2 *
        ((1 / 10) * (387299 / 1000000) + (2 / 5) ^ 2 * (1823499 / 1000000))) /
        (2 * (387298 / 1000000 : ℝ) ^ 3) := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    norm_num at hdiv
    linarith

/-- Joint intended-domain non-vacuity witness at the benchmark parameters $a = 2/5, b = 1/10$:
combines strict positivity of the $1/N$ shift coefficient $k_1(2/5, 1/10) > 0$, zeroth- and
first-order convergence of $T_{\mathrm{Hopf}}^{(N)}(2/5, 1/10)$, and the numerical bound
$|k_1(2/5, 1/10) - 9.458| < 5 \times 10^{-4}$. -/
theorem hopfAsymptotics_nonvacuity_witness :
    0 < hopfFirstOrderCoeff (2 / 5) (1 / 10) ∧
      Filter.Tendsto (fun N : ℕ ↦ hopfKernelDelay N (2 / 5) (1 / 10)) Filter.atTop
        (nhds (hopfCriticalDelay (2 / 5) (1 / 10))) ∧
      Filter.Tendsto
        (fun N : ℕ ↦
          (N : ℝ) * (hopfKernelDelay N (2 / 5) (1 / 10) - hopfCriticalDelay (2 / 5) (1 / 10)))
        Filter.atTop (nhds (hopfFirstOrderCoeff (2 / 5) (1 / 10))) ∧
      |hopfFirstOrderCoeff (2 / 5) (1 / 10) - 9458 / 1000| < 5 / 10000 := by
  have hb : (0 : ℝ) ≤ 1 / 10 := by norm_num
  have hba : (1 / 10 : ℝ) < 2 / 5 := by norm_num
  exact ⟨hopfFirstOrderCoeff_pos hb hba, tendsto_hopfKernelDelay hb hba,
    tendsto_mul_hopfKernelDelay_sub hb hba, abs_hopfFirstOrderCoeff_benchmark_sub_lt⟩

end Papers.arxiv_2303_14815
