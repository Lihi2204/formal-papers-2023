module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhargav R. Karamched, Christopher E. Miles,
   "Stochastic switching of delayed feedback suppresses oscillations in genetic regulatory
   systems", arXiv:2302.04754 (v2), https://arxiv.org/abs/2302.04754v2, DOI:
   https://doi.org/10.1098/rsif.2023.0059. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Pi.Bounds
public import Papers.arxiv_2302_04754.TwoDelayStabilization

/-!
# Two-Delay Stabilization Benchmarks and Hill Parameter Realizations

This module formalizes the Figure 4 numerical stabilization benchmarks and the concrete
Hill-feedback parameter specializations from Section 2.1 (`main.tex:110, 117, 139`) and
Subsection 4.1 (`main.tex:321-326, 340-342`) of Bhargav R. Karamched and Christopher E. Miles,
*"Stochastic switching of delayed feedback suppresses oscillations in genetic regulatory
systems"* (`arXiv:2302.04754v2`), verified under standard Lean axioms.

## Main results

- `Papers.arxiv_2302_04754.fig4_star_supercritical_and_hopf_free`: Figure 4 linearized-gain
  benchmark ($\gamma = 1$, $a = 5/2$, $\alpha = \beta = 1$) showing $\tau_c < 1 < 3$, full
  complex-plane stability ($\mathrm{Re}(\lambda) < 0$), and absence of positive two-delay Hopf
  frequencies at $(\tau_1, \tau_2) = (1, 3)$ (`main.tex:321-326, 340-342`).
- `Papers.arxiv_2302_04754.fig4_K2_equilibrium_and_star_hopf_free`: exact Hill-equilibrium
  realization of the Figure 1b / Figure 4 parameter set ($I = 10$, $K = 2$, $\gamma = 1$, $n = 4$,
  $w = 19/2$, $\alpha = \beta = 1$), establishing $2.699 < y^* < 2.700$, $5/2 < a < 251/100$,
  single-delay instability at $\tau_1 = 1$ and $\tau_2 = 3$, and full left-half-plane stability
  and Hopf-freedom of the two-delay system at $(1, 3)$ (`main.tex:139, 321-326`).
- `Papers.arxiv_2302_04754.paper_benchmark_equilibrium_and_twoDelay_stabilization`: end-to-end
  specialization to the printed Hill parameters ($I = 10$, $K = 19/2$, $\gamma = 1$, $n = 4$,
  $w = 19/2$, $\alpha = \beta = 1$), proving $7.42 < y^* < 7.43$, $1 < a < 16/9$, $\tau_c > 12$,
  and existence of supercritical delays $\tau_1, \tau_2 > \tau_c$ with full complex-plane
  left-half-plane stabilization (`main.tex:110, 117, 139, 321-326, 340-342`).

## Source correspondence

- `main.tex:321-326, 340-342` ↔
  `fig4_star_supercritical_and_hopf_free`
- `main.tex:139, 321-326` ↔ `fig4_K2_equilibrium_and_star_hopf_free`
- `main.tex:110, 117, 139, 321-326, 340-342` ↔
  `paper_benchmark_equilibrium_and_twoDelay_stabilization`

## References

- Bhargav R. Karamched and Christopher E. Miles, *Stochastic switching of delayed feedback
  suppresses oscillations in genetic regulatory systems*, `arXiv:2302.04754v2`, *Journal of the
  Royal Society Interface*, 20:20230059, 2023, `https://doi.org/10.1098/rsif.2023.0059`.
-/

public section

namespace Papers.arxiv_2302_04754

/-- Figure 4 illustrative linearized-gain benchmark (Figure 4, `main.tex:321-326, 340-341`):
for $\gamma = 1$, linearized feedback gain $a = 5 / 2 = 2.5$ (matching Figure 4's plotted Hopf
boundary $\tau_c \approx 0.86 \approx 0.9$, corresponding to $K = 2$ rather than the misprinted
$K = 9.5$ in `main.tex:139`; see `README.md` and `fig4_K2_equilibrium_and_star_hopf_free`), and
symmetric switching rates $\alpha = 1, \beta = 1$, the starred delay pair $(\tau_1, \tau_2) =
(1, 3)$ lies strictly above the single-delay Hopf threshold ($\tau_c < 1 < 3$), yet every complex
eigenvalue $\lambda \in \mathbb{C}$ of the effective two-delay system at $(\tau_1, \tau_2) = (1, 3)$
satisfies $\mathrm{Re}(\lambda) < 0$ (and no positive Hopf bifurcation frequency $\omega > 0$
exists). -/
theorem fig4_star_supercritical_and_hopf_free :
    singleDelayHopfDelay 1 (5 / 2) < 1 ∧
      singleDelayHopfDelay 1 (5 / 2) < 3 ∧
      (∀ lam : ℂ, IsTwoDelayEigenvalue 1 (5 / 2) 1 1 1 3 lam → lam.re < 0) ∧
      ∀ ω > 0, ¬ IsTwoDelayHopf 1 (5 / 2) 1 1 1 3 ω := by
  have hwc_gt : (9 / 4 : ℝ) < singleDelayHopfFreq 1 (5 / 2) := by
    rw [singleDelayHopfFreq_apply]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hwc_lt : singleDelayHopfFreq 1 (5 / 2) < 23 / 10 := by
    rw [singleDelayHopfFreq_apply, Real.sqrt_lt' (by norm_num)]
    norm_num
  have harc_lt : Real.arccos (-1 / (5 / 2)) < 2 * Real.pi / 3 := by
    have hcos_2pi3 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]; ring
    rw [← Real.arccos_cos (by positivity : (0 : ℝ) ≤ 2 * Real.pi / 3)
      (by linarith [Real.pi_pos] : 2 * Real.pi / 3 ≤ Real.pi), hcos_2pi3]
    exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
  have htc_lt_one : singleDelayHopfDelay 1 (5 / 2) < 1 := by
    rw [singleDelayHopfDelay_apply, div_lt_one (by linarith)]
    linarith [Real.pi_lt_d2]
  have hstab : ∀ lam : ℂ, IsTwoDelayEigenvalue 1 (5 / 2) 1 1 1 3 lam → lam.re < 0 :=
    fun _ heig ↦ twoDelayEigenvalue_re_neg_at_one_three
      (by norm_num) (by norm_num) zero_lt_one heig
  refine ⟨htc_lt_one, by linarith, hstab, fun ω hω ↦ ?_⟩
  rw [show (3 : ℝ) = 3 * 1 by norm_num]
  refine not_isTwoDelayHopf_triple_delay_of_le_threshold
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ hω
  rw [twoDelayTripleRayThreshold_apply, le_div_iff₀ (by linarith), one_mul]
  have hcos_3pi4 : Real.cos (3 * Real.pi / 4) = -Real.sqrt (1 / 2) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
    have hsqrt2 : Real.sqrt 2 / 2 = Real.sqrt (1 / 2) := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, div_eq_div_iff (by norm_num) (by positivity)]
      simp [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have harc_gt : 3 * Real.pi / 4 < Real.arccos (-Real.sqrt ((1 + 1 / (5 / 2)) / 2)) := by
    rw [← Real.arccos_cos (by positivity : (0 : ℝ) ≤ 3 * Real.pi / 4)
      (by linarith [Real.pi_pos] : 3 * Real.pi / 4 ≤ Real.pi), hcos_3pi4]
    have hsqrt_lt : Real.sqrt (1 / 2) < Real.sqrt ((1 + 1 / (5 / 2)) / 2) :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsqrt_le : Real.sqrt ((1 + 1 / (5 / 2)) / 2) ≤ 1 := by rw [Real.sqrt_le_one]; norm_num
    exact Real.arccos_lt_arccos (by linarith) (by linarith) (by linarith [Real.sqrt_nonneg (1 / 2)])
  linarith [Real.pi_gt_d2]

/-- Exact Hill-equilibrium version of the Figure 1b / Figure 4 parameter set
($I = 10$, $K = 2$, $\gamma = 1$, $n = 4$, $w = 9.5 = 19 / 2$, $\alpha = \beta = 1$; see
`main.tex:139, 321-326` and `README.md`):
1. The unique nonnegative equilibrium $y^*$ satisfies $2.699 < y^* < 2.700$ (matching Figure 1b);
2. At $y^*$, the linearized gain $a = w f'(y^*)$ satisfies $5 / 2 < a < 251 / 100$ and
   $\tau_c < 1 < 3$ ($\tau_c \approx 0.86 \approx 0.9$);
3. Both single-delay subsystems at $\tau_1 = 1$ and $\tau_2 = 3$ admit unstable eigenvalues with
   $\mathrm{Re}(\lambda) > 0$, whereas every complex eigenvalue $\lambda \in \mathbb{C}$ of the
   effective two-delay system at $(\tau_1, \tau_2) = (1, 3)$ lies strictly in the open left
   half-plane $\mathrm{Re}(\lambda) < 0$ (and in particular no positive Hopf bifurcation frequency
   $\omega > 0$ exists). -/
theorem fig4_K2_equilibrium_and_star_hopf_free :
    ∃! yStar : ℝ, 0 ≤ yStar ∧
      IsDNFEquilibrium 10 1 (19 / 2) (hillFunction 2 4) yStar ∧
      2699 / 1000 < yStar ∧ yStar < 27 / 10 ∧
      singleDelayHopfDelay 1 ((19 / 2) * deriv (hillFunction 2 4) yStar) < 1 ∧
      singleDelayHopfDelay 1 ((19 / 2) * deriv (hillFunction 2 4) yStar) < 3 ∧
      (∃ lam₁ : ℂ,
        IsSingleDelayEigenvalue 1 ((19 / 2) * deriv (hillFunction 2 4) yStar) 1 lam₁ ∧
        0 < lam₁.re) ∧
      (∃ lam₂ : ℂ,
        IsSingleDelayEigenvalue 1 ((19 / 2) * deriv (hillFunction 2 4) yStar) 3 lam₂ ∧
        0 < lam₂.re) ∧
      (∀ lam : ℂ,
        IsTwoDelayEigenvalue 1 ((19 / 2) * deriv (hillFunction 2 4) yStar) 1 1 1 3 lam →
        lam.re < 0) ∧
      ∀ ω > 0, ¬ IsTwoDelayHopf 1 ((19 / 2) * deriv (hillFunction 2 4) yStar) 1 1 1 3 ω := by
  obtain ⟨yStar, ⟨hy0, heq⟩, huniq⟩ :=
    existsUnique_isDNFEquilibrium_hillFunction
      (I := 10) (γ := 1) (w := 19 / 2) (K := 2) (n := 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have heq_val : 1 * yStar + (19 / 2) * hillFunction 2 4 yStar = 10 := isDNFEquilibrium_iff.mp heq
  have hmono := strictMonoOn_hillFunction (K := 2) (n := 4) (by norm_num) (by decide)
  have hy_gt : 2699 / 1000 < yStar := by
    by_contra hle; push Not at hle
    have hf_le : hillFunction 2 4 yStar ≤ hillFunction 2 4 (2699 / 1000) := by
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact (hmono hy0 (by norm_num) hlt).le
    have : hillFunction 2 4 (2699 / 1000) < (10 - 2699 / 1000) / (19 / 2) := by
      rw [hillFunction_apply]; norm_num
    linarith
  have hy_lt : yStar < 27 / 10 := by
    by_contra hge; push Not at hge
    have hf_ge : hillFunction 2 4 (27 / 10) ≤ hillFunction 2 4 yStar := by
      rcases eq_or_lt_of_le hge with hEq | hgt
      · rw [hEq]
      · exact (hmono (by norm_num) hy0 hgt).le
    have : (10 - 27 / 10) / (19 / 2) < hillFunction 2 4 (27 / 10) := by
      rw [hillFunction_apply]; norm_num
    linarith
  have hderiv_eq : deriv (hillFunction 2 4) yStar =
      (4 : ℝ) * (2 : ℝ) ^ 4 * yStar ^ 3 / ((2 : ℝ) ^ 4 + yStar ^ 4) ^ 2 := by
    rw [deriv_hillFunction (by decide) (hillFunction_denom_pos (by norm_num) hy0 4).ne',
      hillFunctionDeriv_apply]
    rfl
  set a : ℝ := (19 / 2) * deriv (hillFunction 2 4) yStar
  have hy3_gt : (2699 / 1000 : ℝ) ^ 3 < yStar ^ 3 :=
    pow_lt_pow_left₀ hy_gt (by norm_num) (by decide)
  have hy3_lt : yStar ^ 3 < (27 / 10 : ℝ) ^ 3 := pow_lt_pow_left₀ hy_lt hy0 (by decide)
  have hy4_gt : (2699 / 1000 : ℝ) ^ 4 < yStar ^ 4 :=
    pow_lt_pow_left₀ hy_gt (by norm_num) (by decide)
  have hy4_lt : yStar ^ 4 < (27 / 10 : ℝ) ^ 4 := pow_lt_pow_left₀ hy_lt hy0 (by decide)
  have hden_sq_lt : ((2 : ℝ) ^ 4 + yStar ^ 4) ^ 2 < ((2 : ℝ) ^ 4 + (27 / 10) ^ 4) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
  have hden_sq_gt : ((2 : ℝ) ^ 4 + (2699 / 1000) ^ 4) ^ 2 < ((2 : ℝ) ^ 4 + yStar ^ 4) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
  have ha_gt : 5 / 2 < a := by
    dsimp [a]; rw [hderiv_eq, ← mul_div_assoc, lt_div_iff₀ (by positivity)]
    have : (5 / 2 : ℝ) * ((2 : ℝ) ^ 4 + (27 / 10) ^ 4) ^ 2 <
        19 / 2 * (4 * (2 : ℝ) ^ 4 * (2699 / 1000) ^ 3) := by norm_num
    linarith
  have ha_lt : a < 251 / 100 := by
    dsimp [a]; rw [hderiv_eq, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    have : 19 / 2 * (4 * (2 : ℝ) ^ 4 * (27 / 10) ^ 3) <
        (251 / 100 : ℝ) * ((2 : ℝ) ^ 4 + (2699 / 1000) ^ 4) ^ 2 := by norm_num
    linarith
  have hwc_gt : (9 / 4 : ℝ) < singleDelayHopfFreq 1 a := by
    rw [singleDelayHopfFreq_apply]; exact Real.lt_sqrt_of_sq_lt (by nlinarith)
  have hwc_lt : singleDelayHopfFreq 1 a < 231 / 100 := by
    rw [singleDelayHopfFreq_apply, Real.sqrt_lt' (by norm_num)]; nlinarith
  have harc_lt : Real.arccos (-1 / a) < 2 * Real.pi / 3 := by
    have hcos_2pi3 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]; ring
    rw [← Real.arccos_cos (by positivity : (0 : ℝ) ≤ 2 * Real.pi / 3)
      (by linarith [Real.pi_pos] : 2 * Real.pi / 3 ≤ Real.pi), hcos_2pi3]
    have hgt : -1 / 2 < -1 / a := by
      rw [neg_div, neg_div, neg_lt_neg_iff, div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    exact Real.arccos_lt_arccos (by norm_num) hgt (by rw [div_le_iff₀ (by linarith)]; linarith)
  have htc_lt_one : singleDelayHopfDelay 1 a < 1 := by
    rw [singleDelayHopfDelay_apply, div_lt_one (by linarith)]; linarith [Real.pi_lt_d2]
  have hlam1 := exists_isSingleDelayEigenvalue_re_pos_of_gt_hopfDelay
    zero_lt_one (by linarith) htc_lt_one
  have hlam2 := exists_isSingleDelayEigenvalue_re_pos_of_gt_hopfDelay
    zero_lt_one (by linarith) (by linarith : singleDelayHopfDelay 1 a < 3)
  have hstab : ∀ lam : ℂ, IsTwoDelayEigenvalue 1 a 1 1 1 3 lam → lam.re < 0 :=
    fun _ heig ↦ twoDelayEigenvalue_re_neg_at_one_three
      (by linarith) ha_lt.le zero_lt_one heig
  have hhopf_free : ∀ ω > 0, ¬ IsTwoDelayHopf 1 a 1 1 1 3 ω := by
    intro ω hω
    rw [show (3 : ℝ) = 3 * 1 by norm_num]
    have hratio : 125 / 432 < 1 / a := by rw [lt_div_iff₀ (by linarith)]; linarith
    refine not_isTwoDelayHopf_triple_delay_of_le_threshold
      zero_lt_one (by linarith) hratio zero_lt_one zero_lt_one ?_ hω
    rw [twoDelayTripleRayThreshold_apply, le_div_iff₀ (by linarith), one_mul]
    have hcos_3pi4 : Real.cos (3 * Real.pi / 4) = -Real.sqrt (1 / 2) := by
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_four]
      have hsqrt2 : Real.sqrt 2 / 2 = Real.sqrt (1 / 2) := by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one, div_eq_div_iff (by norm_num) (by positivity)]
        simp [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    have harc_gt : 3 * Real.pi / 4 < Real.arccos (-Real.sqrt ((1 + 1 / a) / 2)) := by
      rw [← Real.arccos_cos (by positivity : (0 : ℝ) ≤ 3 * Real.pi / 4)
        (by linarith [Real.pi_pos] : 3 * Real.pi / 4 ≤ Real.pi), hcos_3pi4]
      have hdiv_pos : 0 < 1 / a := div_pos zero_lt_one (by linarith)
      have hdiv_lt : 1 / a < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hsqrt_lt : Real.sqrt (1 / 2) < Real.sqrt ((1 + 1 / a) / 2) :=
        Real.sqrt_lt_sqrt (by norm_num) (by linarith)
      have hsqrt_le : Real.sqrt ((1 + 1 / a) / 2) ≤ 1 := by rw [Real.sqrt_le_one]; linarith
      have hsq0 : 0 ≤ Real.sqrt (1 / 2) := Real.sqrt_nonneg (1 / 2)
      exact Real.arccos_lt_arccos (by linarith) (by linarith) (by linarith)
    linarith [Real.pi_gt_d2]
  refine ⟨yStar,
    ⟨hy0, heq, hy_gt, hy_lt, htc_lt_one, by linarith, hlam1, hlam2, hstab, hhopf_free⟩, ?_⟩
  rintro y ⟨hy0', heq', _⟩
  exact huniq y ⟨hy0', heq'⟩

/-- End-to-end specialization to the paper's printed Hill feedback parameters
$I = 10$, $K = 9.5 = 19/2$, $\gamma = 1$, $n = 4$, $w = 9.5 = 19/2$, and symmetric switching
$\alpha = \beta = 1$ (`main.tex:110, 117, 139, 324, 340-342`):
1. There exists a unique nonnegative equilibrium $y^*$ satisfying
   $\gamma y^* + w f(y^*) = I$ (Eq. (2.2)), with $7.42 < y^* < 7.43$;
2. At $y^*$, the linearized feedback gain $a = w f'(y^*)$ satisfies $1 < a < 1017 / 1000 < 16 / 9$,
   so the single-delay critical delay satisfies $\tau_c > 12$ (refuting the printed value
   $\tau_c \approx 0.9$ in `main.tex:139`; see `README.md`);
3. There exist supercritical delays $\tau_1 > \tau_c$ and $\tau_2 > \tau_c$ for which **both**
   single-delay subsystems (at $\tau_1$ and $\tau_2$) have unstable eigenvalues
   $\lambda_1, \lambda_2 \in \mathbb{C}$ with $\mathrm{Re}(\lambda_1) > 0$ and
   $\mathrm{Re}(\lambda_2) > 0$, whereas every complex eigenvalue $\lambda \in \mathbb{C}$ of the
   fast-switching effective two-delay system at $(\tau_1, \tau_2)$ has
   $\mathrm{Re}(\lambda) < 0$. -/
theorem paper_benchmark_equilibrium_and_twoDelay_stabilization :
    ∃! yStar : ℝ, 0 ≤ yStar ∧
      IsDNFEquilibrium 10 1 (19 / 2) (hillFunction (19 / 2) 4) yStar ∧
      742 / 100 < yStar ∧ yStar < 743 / 100 ∧
      1 < (19 / 2) * deriv (hillFunction (19 / 2) 4) yStar ∧
      (19 / 2) * deriv (hillFunction (19 / 2) 4) yStar < 16 / 9 ∧
      12 < singleDelayHopfDelay 1 ((19 / 2) * deriv (hillFunction (19 / 2) 4) yStar) ∧
      ∃ τ₁ > singleDelayHopfDelay 1 ((19 / 2) * deriv (hillFunction (19 / 2) 4) yStar),
      ∃ τ₂ > singleDelayHopfDelay 1 ((19 / 2) * deriv (hillFunction (19 / 2) 4) yStar),
        (∃ lam₁ : ℂ,
          IsSingleDelayEigenvalue 1 ((19 / 2) * deriv (hillFunction (19 / 2) 4) yStar) τ₁ lam₁ ∧
          0 < lam₁.re) ∧
        (∃ lam₂ : ℂ,
          IsSingleDelayEigenvalue 1 ((19 / 2) * deriv (hillFunction (19 / 2) 4) yStar) τ₂ lam₂ ∧
          0 < lam₂.re) ∧
        (∀ lam : ℂ,
          IsTwoDelayEigenvalue 1 ((19 / 2) * deriv (hillFunction (19 / 2) 4) yStar) 1 1 τ₁ τ₂ lam →
          lam.re < 0) ∧
        (∀ ω > 0,
          ¬ IsTwoDelayHopf 1 ((19 / 2) * deriv (hillFunction (19 / 2) 4) yStar) 1 1 τ₁ τ₂ ω) := by
  obtain ⟨yStar, ⟨hy0, heq⟩, huniq⟩ :=
    existsUnique_isDNFEquilibrium_hillFunction
      (I := 10) (γ := 1) (w := 19 / 2) (K := 19 / 2) (n := 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have heq_val : 1 * yStar + (19 / 2) * hillFunction (19 / 2) 4 yStar = 10 :=
    isDNFEquilibrium_iff.mp heq
  have hmono := strictMonoOn_hillFunction (K := 19 / 2) (n := 4) (by norm_num) (by decide)
  have hy_gt : 742 / 100 < yStar := by
    by_contra hle; push Not at hle
    have hf_le : hillFunction (19 / 2) 4 yStar ≤ hillFunction (19 / 2) 4 (742 / 100) := by
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact (hmono hy0 (by norm_num) hlt).le
    have : hillFunction (19 / 2) 4 (742 / 100) < (10 - 742 / 100) / (19 / 2) := by
      rw [hillFunction_apply]; norm_num
    linarith
  have hy_lt : yStar < 743 / 100 := by
    by_contra hge; push Not at hge
    have hf_ge : hillFunction (19 / 2) 4 (743 / 100) ≤ hillFunction (19 / 2) 4 yStar := by
      rcases eq_or_lt_of_le hge with hEq | hgt
      · rw [hEq]
      · exact (hmono (by norm_num) hy0 hgt).le
    have : (10 - 743 / 100) / (19 / 2) < hillFunction (19 / 2) 4 (743 / 100) := by
      rw [hillFunction_apply]; norm_num
    linarith
  have hderiv_eq : deriv (hillFunction (19 / 2) 4) yStar =
      (4 : ℝ) * (19 / 2) ^ 4 * yStar ^ 3 / ((19 / 2) ^ 4 + yStar ^ 4) ^ 2 := by
    rw [deriv_hillFunction (by decide) (hillFunction_denom_pos (by norm_num) hy0 4).ne',
      hillFunctionDeriv_apply]
    rfl
  have hy3_gt : (742 / 100 : ℝ) ^ 3 < yStar ^ 3 := pow_lt_pow_left₀ hy_gt (by norm_num) (by decide)
  have hy3_lt : yStar ^ 3 < (743 / 100 : ℝ) ^ 3 := pow_lt_pow_left₀ hy_lt hy0 (by decide)
  have hy4_gt : (742 / 100 : ℝ) ^ 4 < yStar ^ 4 := pow_lt_pow_left₀ hy_gt (by norm_num) (by decide)
  have hy4_lt : yStar ^ 4 < (743 / 100 : ℝ) ^ 4 := pow_lt_pow_left₀ hy_lt hy0 (by decide)
  have hden_sq_lt :
      ((19 / 2 : ℝ) ^ 4 + yStar ^ 4) ^ 2 < ((19 / 2 : ℝ) ^ 4 + (743 / 100) ^ 4) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
  have hden_sq_gt :
      ((19 / 2 : ℝ) ^ 4 + (742 / 100) ^ 4) ^ 2 < ((19 / 2 : ℝ) ^ 4 + yStar ^ 4) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
  set a : ℝ := (19 / 2) * deriv (hillFunction (19 / 2) 4) yStar
  have ha_gt : 1 < a := by
    dsimp [a]; rw [hderiv_eq, ← mul_div_assoc, one_lt_div (by positivity)]
    have : ((19 / 2 : ℝ) ^ 4 + (743 / 100) ^ 4) ^ 2 <
        19 / 2 * (4 * (19 / 2) ^ 4 * (742 / 100) ^ 3) := by norm_num
    linarith
  have ha_lt_tight : a < 1017 / 1000 := by
    dsimp [a]; rw [hderiv_eq, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    have : 19 / 2 * (4 * (19 / 2) ^ 4 * (743 / 100) ^ 3) <
        (1017 / 1000 : ℝ) * ((19 / 2) ^ 4 + (742 / 100) ^ 4) ^ 2 := by norm_num
    linarith
  have ha_lt : a < 16 / 9 := by linarith
  have htc_gt : 12 < singleDelayHopfDelay 1 a := by
    rw [singleDelayHopfDelay_apply]
    have hwc_pos : 0 < singleDelayHopfFreq 1 a := singleDelayHopfFreq_pos zero_le_one ha_gt
    have hwc_lt : singleDelayHopfFreq 1 a < 1 / 5 := by
      rw [singleDelayHopfFreq_apply, Real.sqrt_lt' (by norm_num)]; nlinarith
    have hcos_5pi6 : Real.cos (5 * Real.pi / 6) = -Real.sqrt 3 / 2 := by
      rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_six]; ring
    have harc_gt : 5 * Real.pi / 6 < Real.arccos (-1 / a) := by
      rw [← Real.arccos_cos (by positivity : (0 : ℝ) ≤ 5 * Real.pi / 6)
        (by linarith [Real.pi_pos] : 5 * Real.pi / 6 ≤ Real.pi), hcos_5pi6]
      have hsqrt3_lt : Real.sqrt 3 / 2 < 1000 / 1017 := by
        rw [div_lt_iff₀ two_pos]
        exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      have hinv_gt : 1000 / 1017 < 1 / a := by rw [lt_div_iff₀ (by linarith)]; linarith
      have hlt : -1 / a < -Real.sqrt 3 / 2 := by rw [neg_div, neg_div]; linarith
      have hge1 : -1 ≤ -1 / a := by rw [le_div_iff₀ (by linarith)]; linarith
      exact Real.arccos_lt_arccos hge1 hlt (by linarith [Real.sqrt_nonneg 3])
    rw [lt_div_iff₀ hwc_pos]; linarith [Real.pi_gt_d2]
  have hstab := exists_supercritical_delays_singleDelay_unstable_twoDelay_stable
    (γ := 1) (a := a) (α := 1) zero_lt_one ha_gt (by linarith) zero_lt_one
  refine ⟨yStar, ⟨hy0, heq, hy_gt, hy_lt, ha_gt, ha_lt, htc_gt, hstab⟩, ?_⟩
  rintro y ⟨hy0', heq', _⟩
  exact huniq y ⟨hy0', heq'⟩

end Papers.arxiv_2302_04754

end
