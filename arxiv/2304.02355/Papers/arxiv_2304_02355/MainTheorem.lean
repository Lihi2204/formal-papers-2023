module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatiana Tatarenko and Maryam Kamgarpour,
   "Convergence Rate of Learning a Strongly Variationally Stable Equilibrium", arXiv:2304.02355
   (v2), https://arxiv.org/abs/2304.02355. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2304_02355.ConvergenceRate
public import Papers.arxiv_2304_02355.Example3Player

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Process.LimitProcess
import Mathlib.Probability.ProductMeasure
import Papers.arxiv_2304_02355.ChungLemma
import Papers.arxiv_2304_02355.GaussianGrowth

/-!
# Theorem 1: Convergence Rates and Almost-Sure / In-Probability Convergence

Formalization of **Theorem 1** and concrete joint instantiation on the
non-monotone 3-player game from Section V of Tatarenko and Kamgarpour
(`arXiv:2304.02355v2`):

1. **Mean-square convergence rates (`zerothOrder_l2_rate_onePoint`,
   `zerothOrder_l2_rate_twoPoint`)**:
   under Assumptions 1–5 with $\gamma_t = c / t$ ($c \ge 1 / \nu$) and $\sigma_t = a / t^{1/4}$
   ($j = 1$) or $\sigma_t = a / t^s$ ($j = 2, s \ge 1$),
   $\mathbb{E}\|\mu(t) - a^*\|^2 = O(Nd / t^{1/2})$ for one-point feedback and
   $\mathbb{E}\|\mu(t) - a^*\|^2 = O(N^2 d^2 / t)$ for two-point feedback.
2. **Almost-sure state convergence (`ae_tendsto_zerothOrderIter`)**:
   via the Robbins–Siegmund theorem (`MeasureTheory.IsAlmostSupermartingale`), $\mu(t) \to a^*$
   almost surely as $t \to \infty$ in both feedback regimes.
3. **Query convergence in probability (`tendstoInMeasure_zerothOrderQuery`)**:
   via mean-square convergence of $\xi(t) = \mu(t) + \sigma_t Z(t)$ to $a^*$ and Markov's
   inequality, $\xi(t) \to a^*$ in probability (`MeasureTheory.TendstoInMeasure`).
4. **Unified Theorem 1 (`zerothOrder_convergence_main`)** and **Section V non-vacuity witness
   (`threePlayer_zerothOrder_nonvacuity`)**: explicit realization on the canonical infinite product
   Gaussian probability space for the 3-player non-monotone game on `[-1, 2]^3`.

## Main declarations

- `Papers.arxiv_2304_02355.zerothOrder_l2_rate_onePoint`,
  `Papers.arxiv_2304_02355.zerothOrder_l2_rate_onePoint_of_lt`,
  `Papers.arxiv_2304_02355.zerothOrder_l2_rate_twoPoint`,
  `Papers.arxiv_2304_02355.zerothOrder_l2_rate_twoPoint_eq`: mean-square convergence rates
  $O(Nd / t^{1/2})$, $O(N^2 d^2 / t)$, and critical $O(N^2 d^2 \ln t / t)$ (Theorem 1).
- `Papers.arxiv_2304_02355.ae_tendsto_zerothOrderIter`,
  `Papers.arxiv_2304_02355.ae_tendsto_zerothOrderIter_of_pos`: almost-sure convergence
  `Tendsto (fun t ↦ μ t ω) atTop (𝓝 aStar)` (Theorem 1, and for arbitrary `c > 0`).
- `Papers.arxiv_2304_02355.tendstoInMeasure_zerothOrderQuery`,
  `Papers.arxiv_2304_02355.tendstoInMeasure_zerothOrderQuery_of_pos`: convergence in probability
  `TendstoInMeasure P ξ atTop aStar` (Theorem 1, and for arbitrary `c > 0`).
- `Papers.arxiv_2304_02355.zerothOrder_convergence_main`: unified statement of **Theorem 1**.
- `Papers.arxiv_2304_02355.zerothOrder_l2_rate_onePoint_of_c2`,
  `Papers.arxiv_2304_02355.zerothOrder_l2_rate_twoPoint_of_c2`,
  `Papers.arxiv_2304_02355.zerothOrder_convergence_main_of_c2`: direct $C^2$ (`HasC2PseudoGrad`)
  corollaries of Theorem 1 via `HasC2PseudoGrad.hasLocallyLipschitzGradPseudoGrad`.
- `Papers.arxiv_2304_02355.threePlayer_zerothOrder_nonvacuity`,
  `Papers.arxiv_2304_02355.threePlayerUnit_zerothOrder_nonvacuity`,
  `Papers.arxiv_2304_02355.threePlayer_zerothOrder_sectionV_literal`: concrete joint
  instantiations of Theorem 1 (`c = 2`) and Section V's literal parameters
  (`c = 1, a = 1, s = 1`, `μ(0) ~ 𝒩(0, I)`) on `[-1, 2]^3` and `[0, 1]^3`.

## Source correspondence

Anchored to `ECC2024_Arxiv.tex` (`arXiv:2304.02355v2`),
Sections IV–V:

- Theorem 1 (L460–479): `zerothOrder_l2_rate_onePoint`,
  `zerothOrder_l2_rate_twoPoint`, `ae_tendsto_zerothOrderIter`,
  `tendstoInMeasure_zerothOrderQuery`, `zerothOrder_convergence_main`,
  `zerothOrder_l2_rate_onePoint_of_c2`, `zerothOrder_l2_rate_twoPoint_of_c2`,
  `zerothOrder_convergence_main_of_c2`.
- Section V (L637–638): `threePlayer_zerothOrder_nonvacuity`,
  `threePlayerUnit_zerothOrder_nonvacuity`, `threePlayer_zerothOrder_sectionV_literal`.

## Formalization notes

- Assumption 5 (`ECC2024_Arxiv.tex:455-458`) states only twice
  differentiability of the pseudo-gradient while asserting Lipschitz continuity of its Jacobian;
  Theorem 1 is proved under local Lipschitz continuity of the Fréchet derivative
  (`HasLocallyLipschitzGradPseudoGrad`), with $C^2$ regularity (`HasC2PseudoGrad`) covered directly
  by `zerothOrder_convergence_main_of_c2` (see `README.md` `## Formalization Notes` and the
  formal counterexamples in `Assumption5Counterexample.lean`).
- In Theorem 1 (L463–470), `γ 0`, `σ 0`, and the `ℱ 0`-measurable initial
  state `μ(0) ∈ ℝ^{Nd}` are unconstrained at `t = 0` (matching Algorithm 1, L346), while the
  exact Theorem 1 schedules $\gamma_t = c / t$ and $\sigma_t = a / t^{1/4}$ (or
  $\sigma_t = a / t^s$) are enforced for all $t \ge 1$.
- Section V (`ECC2024_Arxiv.tex:638`) sets $c = 1 < 1 / \nu = 2$ in
  Example 1 (with $s = 1$ in two-point mode and $\mu(0) \sim \mathcal{N}(0, I)$ on both
  $[-1, 2]^3$ and $[0, 1]^3$), whereas Theorem 1 requires $c \ge 1 / \nu$;
  `threePlayer_zerothOrder_nonvacuity` and `threePlayerUnit_zerothOrder_nonvacuity` set $c = 2$
  to satisfy Theorem 1 literally, while `threePlayer_zerothOrder_sectionV_literal` formalizes
  the literal $c = 1, a = 1, s = 1$ regime (where a.s. and in-probability convergence as well as
  the $O(t^{-1/2})$ one-point rate hold, and two-point feedback lies in Chung's critical
  $O(\ln t / t)$ regime; see `README.md` `## Formalization Notes`).
-/

public section

open Asymptotics Bornology Filter MeasureTheory Metric ProbabilityTheory Set GameTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2304_02355

/-! ### Mean-Square Convergence Rates (Theorem 1, Quantitative Bounds) -/

section MeanSquareRates

private lemma sigma_mem_Ioc {σ : ℕ → ℝ} {a p : ℝ}
    (ha : 0 < a) (hp : 0 ≤ p) (hσ : ∀ t ≥ 1, σ t = a / (t : ℝ) ^ p)
    {t : ℕ} (ht : 1 ≤ t) :
    σ t ∈ Set.Ioc 0 a := by
  rw [hσ t ht]
  have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
  have hrpow_ge1 : (1 : ℝ) ≤ (t : ℝ) ^ p := Real.one_le_rpow ht_ge1 hp
  have hrpow_pos : 0 < (t : ℝ) ^ p := lt_of_lt_of_le zero_lt_one hrpow_ge1
  exact ⟨div_pos ha hrpow_pos, div_le_self ha.le hrpow_ge1⟩

private lemma zero_dim_l2_rate
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {N d : ℕ} {P : Measure Ω}
    {μ : ℕ → Ω → JointAction N d}
    {aStar : JointAction N d} (h0 : N = 0 ∨ d = 0) {t₀ : ℕ}
    {g : ℕ → ℝ} (hg : ∀ t ≥ t₀, 0 ≤ g t) :
    (∃ C > 0, ∀ t ≥ t₀, ∫ ω, ‖μ t ω - aStar‖ ^ 2 ∂P ≤ C * g t) ∧
      ((fun t : ℕ ↦ ∫ ω, ‖μ t ω - aStar‖ ^ 2 ∂P) =O[atTop] g) := by
  have hsub : Subsingleton (JointAction N d) := by
    rcases h0 with rfl | rfl
    · exact ⟨fun x y ↦ PiLp.ext fun i ↦ Fin.elim0 i⟩
    · exact ⟨fun x y ↦ PiLp.ext fun i ↦ PiLp.ext fun k ↦ Fin.elim0 k⟩
  have hint0 : ∀ t : ℕ, ∫ ω, ‖μ t ω - aStar‖ ^ 2 ∂P = 0 := fun t ↦ by
    have hμ : ∀ ω, μ t ω = aStar := fun ω ↦ Subsingleton.elim (μ t ω) aStar
    simp [hμ]
  refine ⟨⟨1, zero_lt_one, fun t ht ↦ ?_⟩, ?_⟩
  · rw [hint0 t, one_mul]
    exact hg t ht
  · rw [isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop t₀] with t ht
    rw [hint0 t, norm_zero, Real.norm_of_nonneg (hg t ht), one_mul]
    exact hg t ht

/-- **One-point mean-square convergence rate for `1 / (4 ν) < c`**:
under Assumptions 1–5, with $\gamma_t = c / t$ ($c > 1 / (4 \nu)$) and $\sigma_t = a / t^{1/4}$
($a > 0$) for $t \ge 1$, the expected squared distance satisfies
`𝔼[‖μ(t) - a*‖²] = O(N d / t^{1/2})`. -/
theorem zerothOrder_l2_rate_onePoint_of_lt
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {N d : ℕ}
    {A : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    {hne : ∀ i, (A i).Nonempty} {hclosed : ∀ i, IsClosed (A i)}
    {hconv : ∀ i, Convex ℝ (A i)}
    {J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    {ν : ℝ} {aStar : JointAction N d}
    {γ σ : ℕ → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ Z ξ : ℕ → Ω → JointAction N d}
    (htraj : IsZerothOrderTraj A hne hclosed hconv J .onePoint γ σ ℱ P μ Z ξ)
    (hgame : IsCompactConvexGame A J)
    (hsvs : IsStronglyVariationallyStableOn A J ν aStar)
    (hgrowth : ∀ j, HasSubGaussianExpGrowth (fun x : JointAction N d ↦ J j (WithLp.ofLp x)))
    (hlip : HasLocallyLipschitzGradPseudoGrad J)
    {c a : ℝ} (hc : 1 / (4 * ν) < c) (ha : 0 < a)
    (hγ : ∀ t ≥ 1, γ t = c / (t : ℝ))
    (hσ : ∀ t ≥ 1, σ t = a / (t : ℝ) ^ ((1 : ℝ) / 4)) :
    (∃ C > 0, ∀ t ≥ 1,
      ∫ ω, ‖μ t ω - aStar‖ ^ 2 ∂P ≤ C * (N : ℝ) * (d : ℝ) / (t : ℝ) ^ ((1 : ℝ) / 2)) ∧
    ((fun t : ℕ ↦ ∫ ω, ‖μ t ω - aStar‖ ^ 2 ∂P) =O[atTop]
      (fun t : ℕ ↦ (N : ℝ) * (d : ℝ) / (t : ℝ) ^ ((1 : ℝ) / 2))) := by
  have hν : 0 < ν := hsvs.pos
  have hc_pos : 0 < c := lt_of_lt_of_le (by positivity) hc.le
  let σ_max : ℝ := a
  have hσ_max : 0 < σ_max := ha
  have hσ_mem : ∀ t ≥ 1, σ t ∈ Set.Ioc 0 σ_max := fun t ht ↦
    sigma_mem_Ioc ha (by norm_num) hσ ht
  obtain ⟨C_bias, hC_bias, C_var, hC_var, hdrift⟩ :=
    condExp_norm_zerothOrderIter_succ_sub_sq_ae_le_onePoint
      htraj hgame hsvs hgrowth hlip hσ_max
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simpa using zero_dim_l2_rate (μ := μ) (aStar := aStar) (P := P)
      (Or.inl rfl) (t₀ := 1) (g := fun _ ↦ (0 : ℝ)) (fun _ _ ↦ le_rfl)
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simpa using zero_dim_l2_rate (μ := μ) (aStar := aStar) (P := P)
      (Or.inr rfl) (t₀ := 1) (g := fun _ ↦ (0 : ℝ)) (fun _ _ ↦ le_rfl)
  let u : ℕ → ℝ := fun t ↦ ∫ ω, ‖μ t ω - aStar‖ ^ 2 ∂P
  have hu_nn : ∀ t, 0 ≤ u t := fun t ↦ integral_nonneg fun _ ↦ sq_nonneg _
  let K₁ : ℝ := C_bias * c * a ^ 2 + C_var * c ^ 2 / a ^ 2
  have hK₁_pos : 0 < K₁ := by positivity
  let D_const : ℝ := K₁ * (N : ℝ) * (d : ℝ)
  have hD_pos : 0 < D_const := by positivity
  let t₀ : ℕ := max 1 (Nat.ceil (2 * ν * c) + 1)
  have ht₀_ge1 : 1 ≤ t₀ := le_max_left _ _
  have hrec : ∃ k₀ ≥ 1, ∀ t ≥ k₀,
      u (t + 1) ≤ (1 - (2 * ν * c) / (t : ℝ)) * u t +
        D_const / (t : ℝ) ^ (1 + (1 : ℝ) / 2) := by
    refine ⟨t₀, ht₀_ge1, fun t ht ↦ ?_⟩
    have ht1 : 1 ≤ t := ht₀_ge1.trans ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    have hγt_pos : 0 < γ t := by rw [hγ t ht1]; positivity
    have hce := hdrift t ht1 hγt_pos (hσ_mem t ht1)
    have hint_cur := htraj.integrable_dist_sq hgame aStar ht1
    have h_ce_int : ∫ ω, P[fun ω' ↦ ‖μ (t + 1) ω' - aStar‖ ^ 2 | ℱ t] ω ∂P = u (t + 1) :=
      integral_condExp (ℱ.le t)
    have h_rhs_int : Integrable (fun ω ↦
        (1 - 2 * ν * γ t) * ‖μ t ω - aStar‖ ^ 2 +
          C_bias * (N : ℝ) * (d : ℝ) * γ t * σ t ^ 2 +
          C_var * (N : ℝ) * (d : ℝ) * γ t ^ 2 / σ t ^ 2) P :=
      ((hint_cur.const_mul _).add (integrable_const _)).add (integrable_const _)
    have h_int_le := integral_mono_ae integrable_condExp h_rhs_int hce
    have h_rhs_val :
        (∫ ω, ((1 - 2 * ν * γ t) * ‖μ t ω - aStar‖ ^ 2 +
            C_bias * (N : ℝ) * (d : ℝ) * γ t * σ t ^ 2 +
            C_var * (N : ℝ) * (d : ℝ) * γ t ^ 2 / σ t ^ 2) ∂P) =
        (1 - 2 * ν * γ t) * u t +
          (C_bias * (N : ℝ) * (d : ℝ) * γ t * σ t ^ 2 +
            C_var * (N : ℝ) * (d : ℝ) * γ t ^ 2 / σ t ^ 2) := by
      simp only [integral_add (hint_cur.const_mul _) (integrable_const _), integral_const_mul,
        integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul,
        add_assoc, u]
    rw [h_ce_int, h_rhs_val] at h_int_le
    have hγ_eq : γ t = c / (t : ℝ) := hγ t ht1
    have hσ_sq : σ t ^ 2 = a ^ 2 / (t : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [hσ t ht1, div_pow, ← Real.rpow_natCast ((t : ℝ) ^ ((1 : ℝ) / 4)) 2,
        ← Real.rpow_mul ht_pos.le]
      norm_num
    have hpow_32 : (t : ℝ) ^ (1 + (1 : ℝ) / 2) = (t : ℝ) * (t : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [Real.rpow_add ht_pos, Real.rpow_one]
    have hp12_sq : ((t : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (t : ℝ) := by
      rw [← Real.rpow_natCast ((t : ℝ) ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul ht_pos.le]
      norm_num
    have h_step_eq :
        C_bias * (N : ℝ) * (d : ℝ) * γ t * σ t ^ 2 +
          C_var * (N : ℝ) * (d : ℝ) * γ t ^ 2 / σ t ^ 2 =
        D_const / (t : ℝ) ^ (1 + (1 : ℝ) / 2) := by
      rw [hγ_eq, hσ_sq, hpow_32]
      dsimp [D_const, K₁]
      have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
      have hp12_ne : (t : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
      have ha_ne : a ≠ 0 := ha.ne'
      field_simp
      rw [hp12_sq]
      ring
    have h_contr : 1 - 2 * ν * γ t = 1 - (2 * ν * c) / (t : ℝ) := by rw [hγ_eq]; ring
    rw [h_contr, h_step_eq] at h_int_le
    exact h_int_le
  have hcp : (1 : ℝ) / 2 < 2 * ν * c := by
    have h4vc : 1 < 4 * ν * c := (div_lt_iff₀' (by positivity)).mp hc
    linarith
  obtain ⟨M, _, hM_bound⟩ := chung_lemma_gt_bound hu_nn hD_pos (by norm_num) hcp hrec
  let C_fin : ℝ := M / ((N : ℝ) * (d : ℝ)) + 1
  have hNd_pos : 0 < (N : ℝ) * (d : ℝ) := by positivity
  have h_pt_bound : ∀ t ≥ 1,
      u t ≤ (C_fin * (N : ℝ) * (d : ℝ)) / (t : ℝ) ^ ((1 : ℝ) / 2) := by
    intro t ht
    calc u t ≤ M / (t : ℝ) ^ ((1 : ℝ) / 2) := hM_bound t ht
      _ ≤ (C_fin * (N : ℝ) * (d : ℝ)) / (t : ℝ) ^ ((1 : ℝ) / 2) := by
          gcongr
          dsimp [C_fin]
          have : M ≤ M + (N : ℝ) * (d : ℝ) := by linarith
          calc M ≤ M + (N : ℝ) * (d : ℝ) := this
            _ = (M / ((N : ℝ) * (d : ℝ)) + 1) * (N : ℝ) * (d : ℝ) := by
                field_simp [hNd_pos.ne']
  refine ⟨⟨C_fin, by positivity, h_pt_bound⟩, ?_⟩
  rw [isBigO_iff]
  refine ⟨C_fin, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with t ht
  rw [Real.norm_of_nonneg (hu_nn t), Real.norm_of_nonneg (by positivity)]
  calc u t ≤ (C_fin * (N : ℝ) * (d : ℝ)) / (t : ℝ) ^ ((1 : ℝ) / 2) := h_pt_bound t ht
    _ = C_fin * ((N : ℝ) * (d : ℝ) / (t : ℝ) ^ ((1 : ℝ) / 2)) := by ring

/-- **Mean-square convergence rate in the one-point setting (Theorem 1, `j = 1`)**:
under Assumptions 1–5, with $\gamma_t = c / t$ ($c \ge 1 / \nu$) and $\sigma_t = a / t^{1/4}$
($a > 0$) for $t \ge 1$, the expected squared distance satisfies
`𝔼[‖μ(t) - a*‖²] = O(N d / t^{1/2})`. -/
theorem zerothOrder_l2_rate_onePoint
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {N d : ℕ}
    {A : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    {hne : ∀ i, (A i).Nonempty} {hclosed : ∀ i, IsClosed (A i)}
    {hconv : ∀ i, Convex ℝ (A i)}
    {J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    {ν : ℝ} {aStar : JointAction N d}
    {γ σ : ℕ → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ Z ξ : ℕ → Ω → JointAction N d}
    (htraj : IsZerothOrderTraj A hne hclosed hconv J .onePoint γ σ ℱ P μ Z ξ)
    (hgame : IsCompactConvexGame A J)
    (hsvs : IsStronglyVariationallyStableOn A J ν aStar)
    (hgrowth : ∀ j, HasSubGaussianExpGrowth (fun x : JointAction N d ↦ J j (WithLp.ofLp x)))
    (hlip : HasLocallyLipschitzGradPseudoGrad J)
    {c a : ℝ} (hc : 1 / ν ≤ c) (ha : 0 < a)
    (hγ : ∀ t ≥ 1, γ t = c / (t : ℝ))
    (hσ : ∀ t ≥ 1, σ t = a / (t : ℝ) ^ ((1 : ℝ) / 4)) :
    (∃ C > 0, ∀ t ≥ 1,
      ∫ ω, ‖μ t ω - aStar‖ ^ 2 ∂P ≤ C * (N : ℝ) * (d : ℝ) / (t : ℝ) ^ ((1 : ℝ) / 2)) ∧
    ((fun t : ℕ ↦ ∫ ω, ‖μ t ω - aStar‖ ^ 2 ∂P) =O[atTop]
      (fun t : ℕ ↦ (N : ℝ) * (d : ℝ) / (t : ℝ) ^ ((1 : ℝ) / 2))) :=
  zerothOrder_l2_rate_onePoint_of_lt htraj hgame hsvs hgrowth hlip
    ((div_lt_iff₀' (mul_pos (by norm_num) hsvs.pos)).mpr
      (by linarith [(div_le_iff₀' hsvs.pos).mp hc])) ha hγ hσ

private lemma twoPoint_l2_recurrence
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {N d : ℕ}
    {A : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    {hne : ∀ i, (A i).Nonempty} {hclosed : ∀ i, IsClosed (A i)}
    {hconv : ∀ i, Convex ℝ (A i)}
    {J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    {ν : ℝ} {aStar : JointAction N d}
    {γ σ : ℕ → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ Z ξ : ℕ → Ω → JointAction N d}
    (htraj : IsZerothOrderTraj A hne hclosed hconv J .twoPoint γ σ ℱ P μ Z ξ)
    (hgame : IsCompactConvexGame A J)
    (hsvs : IsStronglyVariationallyStableOn A J ν aStar)
    (hgrowth : ∀ j, HasSubGaussianExpGrowth (fun x : JointAction N d ↦ J j (WithLp.ofLp x)))
    (hlip : HasLocallyLipschitzGradPseudoGrad J)
    (hN_pos : 0 < N) (hd_pos : 0 < d)
    {c a s : ℝ} (hc_pos : 0 < c) (ha : 0 < a) (hs : 1 ≤ s)
    (hγ : ∀ t ≥ 1, γ t = c / (t : ℝ))
    (hσ : ∀ t ≥ 1, σ t = a / (t : ℝ) ^ s) :
    ∃ D_const > 0, ∃ k₀ ≥ 1, ∀ t ≥ k₀,
      (∫ ω, ‖μ (t + 1) ω - aStar‖ ^ 2 ∂P) ≤
        (1 - (2 * ν * c) / (t : ℝ)) * (∫ ω, ‖μ t ω - aStar‖ ^ 2 ∂P) +
          D_const / (t : ℝ) ^ (1 + (1 : ℝ)) := by
  let σ_max : ℝ := a
  have hσ_max : 0 < σ_max := ha
  have hσ_mem : ∀ t ≥ 1, σ t ∈ Set.Ioc 0 σ_max := fun t ht ↦
    sigma_mem_Ioc ha (by linarith) hσ ht
  obtain ⟨C_bias, hC_bias, C_var, hC_var, hdrift⟩ :=
    condExp_norm_zerothOrderIter_succ_sub_sq_ae_le_twoPoint
      htraj hgame hsvs hgrowth hlip hσ_max
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN_pos
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd_pos
  let K₂ : ℝ := C_bias * c * a ^ 2 + C_var * c ^ 2
  have hK₂_pos : 0 < K₂ := by positivity
  let D_const : ℝ := K₂ * (N : ℝ) ^ 2 * (d : ℝ) ^ 2
  have hD_pos : 0 < D_const := by positivity
  let t₀ : ℕ := max 1 (Nat.ceil (2 * ν * c) + 1)
  have ht₀_ge1 : 1 ≤ t₀ := le_max_left _ _
  refine ⟨D_const, hD_pos, t₀, ht₀_ge1, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := ht₀_ge1.trans ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht1
  have hγt_pos : 0 < γ t := by rw [hγ t ht1]; positivity
  have hce := hdrift t ht1 hγt_pos (hσ_mem t ht1)
  have hint_cur := htraj.integrable_dist_sq hgame aStar ht1
  have h_ce_int : ∫ ω, P[fun ω' ↦ ‖μ (t + 1) ω' - aStar‖ ^ 2 | ℱ t] ω ∂P =
      ∫ ω, ‖μ (t + 1) ω - aStar‖ ^ 2 ∂P :=
    integral_condExp (ℱ.le t)
  have h_rhs_int : Integrable (fun ω ↦
      (1 - 2 * ν * γ t) * ‖μ t ω - aStar‖ ^ 2 +
        C_bias * (N : ℝ) * (d : ℝ) * γ t * σ t ^ 2 +
        C_var * (N : ℝ) ^ 2 * (d : ℝ) ^ 2 * γ t ^ 2) P :=
    ((hint_cur.const_mul _).add (integrable_const _)).add (integrable_const _)
  have h_int_le := integral_mono_ae integrable_condExp h_rhs_int hce
  have h_rhs_val :
      (∫ ω, ((1 - 2 * ν * γ t) * ‖μ t ω - aStar‖ ^ 2 +
          C_bias * (N : ℝ) * (d : ℝ) * γ t * σ t ^ 2 +
          C_var * (N : ℝ) ^ 2 * (d : ℝ) ^ 2 * γ t ^ 2) ∂P) =
      (1 - 2 * ν * γ t) * (∫ ω, ‖μ t ω - aStar‖ ^ 2 ∂P) +
        (C_bias * (N : ℝ) * (d : ℝ) * γ t * σ t ^ 2 +
          C_var * (N : ℝ) ^ 2 * (d : ℝ) ^ 2 * γ t ^ 2) := by
    simp only [integral_add (hint_cur.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul,
      add_assoc]
  rw [h_ce_int, h_rhs_val] at h_int_le
  have hγ_eq : γ t = c / (t : ℝ) := hγ t ht1
  have hσ_sq_le : σ t ^ 2 ≤ a ^ 2 / (t : ℝ) := by
    rw [hσ t ht1, div_pow]
    have hts_ge : (t : ℝ) ≤ ((t : ℝ) ^ s) ^ 2 := by
      rw [← Real.rpow_natCast ((t : ℝ) ^ s) 2, ← Real.rpow_mul ht_pos.le]
      calc (t : ℝ) = (t : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (t : ℝ) ^ (s * (2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le ht_ge1 (by linarith)
    exact div_le_div_of_nonneg_left (sq_nonneg a) ht_pos hts_ge
  have hpow2 : (t : ℝ) ^ (1 + (1 : ℝ)) = (t : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast (t : ℝ) 2]; norm_num
  have h_bias_le : C_bias * (N : ℝ) * (d : ℝ) * γ t * σ t ^ 2 ≤
      (C_bias * c * a ^ 2) * (N : ℝ) ^ 2 * (d : ℝ) ^ 2 / (t : ℝ) ^ 2 := by
    have h_coeff : 0 ≤ C_bias * (N : ℝ) * (d : ℝ) * γ t := by positivity
    calc C_bias * (N : ℝ) * (d : ℝ) * γ t * σ t ^ 2
        ≤ C_bias * (N : ℝ) * (d : ℝ) * (c / (t : ℝ)) * (a ^ 2 / (t : ℝ)) := by
          rw [hγ_eq]; exact mul_le_mul_of_nonneg_left hσ_sq_le (by rw [← hγ_eq]; exact h_coeff)
      _ = (C_bias * c * a ^ 2) * ((N : ℝ) * (d : ℝ)) / (t : ℝ) ^ 2 := by ring
      _ ≤ (C_bias * c * a ^ 2) * ((N : ℝ) ^ 2 * (d : ℝ) ^ 2) / (t : ℝ) ^ 2 := by
          gcongr <;> nlinarith
      _ = (C_bias * c * a ^ 2) * (N : ℝ) ^ 2 * (d : ℝ) ^ 2 / (t : ℝ) ^ 2 := by ring
  have h_var_eq : C_var * (N : ℝ) ^ 2 * (d : ℝ) ^ 2 * γ t ^ 2 =
      (C_var * c ^ 2) * (N : ℝ) ^ 2 * (d : ℝ) ^ 2 / (t : ℝ) ^ 2 := by
    rw [hγ_eq]; ring
  have h_contr : 1 - 2 * ν * γ t = 1 - (2 * ν * c) / (t : ℝ) := by rw [hγ_eq]; ring
  rw [h_contr] at h_int_le
  rw [hpow2]
  dsimp [D_const, K₂]
  linarith [show ((C_bias * c * a ^ 2 + C_var * c ^ 2) * (N : ℝ) ^ 2 * (d : ℝ) ^ 2) /
      (t : ℝ) ^ 2 =
    (C_bias * c * a ^ 2) * (N : ℝ) ^ 2 * (d : ℝ) ^ 2 / (t : ℝ) ^ 2 +
      (C_var * c ^ 2) * (N : ℝ) ^ 2 * (d : ℝ) ^ 2 / (t : ℝ) ^ 2 by ring]

/-- **Mean-square convergence rate in the two-point setting (Theorem 1, `j = 2`)**:
under Assumptions 1–5, with $\gamma_t = c / t$ ($c \ge 1 / \nu$) and $\sigma_t = a / t^s$
($a > 0, s \ge 1$) for $t \ge 1$, the expected squared distance satisfies
`𝔼[‖μ(t) - a*‖²] = O(N² d² / t)`. -/
theorem zerothOrder_l2_rate_twoPoint
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {N d : ℕ}
    {A : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    {hne : ∀ i, (A i).Nonempty} {hclosed : ∀ i, IsClosed (A i)}
    {hconv : ∀ i, Convex ℝ (A i)}
    {J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    {ν : ℝ} {aStar : JointAction N d}
    {γ σ : ℕ → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ Z ξ : ℕ → Ω → JointAction N d}
    (htraj : IsZerothOrderTraj A hne hclosed hconv J .twoPoint γ σ ℱ P μ Z ξ)
    (hgame : IsCompactConvexGame A J)
    (hsvs : IsStronglyVariationallyStableOn A J ν aStar)
    (hgrowth : ∀ j, HasSubGaussianExpGrowth (fun x : JointAction N d ↦ J j (WithLp.ofLp x)))
    (hlip : HasLocallyLipschitzGradPseudoGrad J)
    {c a s : ℝ} (hc : 1 / ν ≤ c) (ha : 0 < a) (hs : 1 ≤ s)
    (hγ : ∀ t ≥ 1, γ t = c / (t : ℝ))
    (hσ : ∀ t ≥ 1, σ t = a / (t : ℝ) ^ s) :
    (∃ C > 0, ∀ t ≥ 1,
      ∫ ω, ‖μ t ω - aStar‖ ^ 2 ∂P ≤ C * (N : ℝ) ^ 2 * (d : ℝ) ^ 2 / (t : ℝ)) ∧
    ((fun t : ℕ ↦ ∫ ω, ‖μ t ω - aStar‖ ^ 2 ∂P) =O[atTop]
      (fun t : ℕ ↦ (N : ℝ) ^ 2 * (d : ℝ) ^ 2 / (t : ℝ))) := by
  have hν : 0 < ν := hsvs.pos
  have hc_pos : 0 < c := lt_of_lt_of_le (one_div_pos.mpr hν) hc
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simpa using zero_dim_l2_rate (μ := μ) (aStar := aStar) (P := P)
      (Or.inl rfl) (t₀ := 1) (g := fun _ ↦ (0 : ℝ)) (fun _ _ ↦ le_rfl)
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simpa using zero_dim_l2_rate (μ := μ) (aStar := aStar) (P := P)
      (Or.inr rfl) (t₀ := 1) (g := fun _ ↦ (0 : ℝ)) (fun _ _ ↦ le_rfl)
  let u : ℕ → ℝ := fun t ↦ ∫ ω, ‖μ t ω - aStar‖ ^ 2 ∂P
  have hu_nn : ∀ t, 0 ≤ u t := fun t ↦ integral_nonneg fun _ ↦ sq_nonneg _
  obtain ⟨D_const, hD_pos, hrec⟩ := twoPoint_l2_recurrence
    htraj hgame hsvs hgrowth hlip hN_pos hd_pos hc_pos ha hs hγ hσ
  have hcp : (1 : ℝ) < 2 * ν * c := by
    have hvc : 1 ≤ ν * c := (div_le_iff₀' hν).mp hc
    linarith
  obtain ⟨M, _, hM_bound⟩ := chung_lemma_gt_bound hu_nn hD_pos zero_lt_one hcp hrec
  let C_fin : ℝ := M / ((N : ℝ) ^ 2 * (d : ℝ) ^ 2) + 1
  have hN2d2_pos : 0 < (N : ℝ) ^ 2 * (d : ℝ) ^ 2 := by positivity
  have h_pt_bound : ∀ t ≥ 1,
      u t ≤ (C_fin * (N : ℝ) ^ 2 * (d : ℝ) ^ 2) / (t : ℝ) := by
    intro t ht
    have hMt : u t ≤ M / (t : ℝ) := by simpa only [Real.rpow_one] using hM_bound t ht
    calc u t ≤ M / (t : ℝ) := hMt
      _ ≤ (C_fin * (N : ℝ) ^ 2 * (d : ℝ) ^ 2) / (t : ℝ) := by
          gcongr
          dsimp [C_fin]
          have : M ≤ M + (N : ℝ) ^ 2 * (d : ℝ) ^ 2 := by linarith
          calc M ≤ M + (N : ℝ) ^ 2 * (d : ℝ) ^ 2 := this
            _ = (M / ((N : ℝ) ^ 2 * (d : ℝ) ^ 2) + 1) * (N : ℝ) ^ 2 * (d : ℝ) ^ 2 := by
                field_simp [hN2d2_pos.ne']
  refine ⟨⟨C_fin, by positivity, h_pt_bound⟩, ?_⟩
  rw [isBigO_iff]
  refine ⟨C_fin, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with t ht
  rw [Real.norm_of_nonneg (hu_nn t), Real.norm_of_nonneg (by positivity)]
  calc u t ≤ (C_fin * (N : ℝ) ^ 2 * (d : ℝ) ^ 2) / (t : ℝ) := h_pt_bound t ht
    _ = C_fin * ((N : ℝ) ^ 2 * (d : ℝ) ^ 2 / (t : ℝ)) := by ring

/-- **Critical two-point mean-square rate (`2 ν c = 1`, e.g., Section V with `c = 1, ν = 1/2`)**:
when `2 * ν * c = 1`, Chung's critical regime (`chung_lemma_eq`, `c' = p = 1`) yields
`𝔼[‖μ(t) - a*‖²] = O(N² d² ln t / t)`. -/
theorem zerothOrder_l2_rate_twoPoint_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {N d : ℕ}
    {A : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    {hne : ∀ i, (A i).Nonempty} {hclosed : ∀ i, IsClosed (A i)}
    {hconv : ∀ i, Convex ℝ (A i)}
    {J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    {ν : ℝ} {aStar : JointAction N d}
    {γ σ : ℕ → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ Z ξ : ℕ → Ω → JointAction N d}
    (htraj : IsZerothOrderTraj A hne hclosed hconv J .twoPoint γ σ ℱ P μ Z ξ)
    (hgame : IsCompactConvexGame A J)
    (hsvs : IsStronglyVariationallyStableOn A J ν aStar)
    (hgrowth : ∀ j, HasSubGaussianExpGrowth (fun x : JointAction N d ↦ J j (WithLp.ofLp x)))
    (hlip : HasLocallyLipschitzGradPseudoGrad J)
    {c a s : ℝ} (hvc : 2 * ν * c = 1) (ha : 0 < a) (hs : 1 ≤ s)
    (hγ : ∀ t ≥ 1, γ t = c / (t : ℝ))
    (hσ : ∀ t ≥ 1, σ t = a / (t : ℝ) ^ s) :
    (∃ M > 0, ∀ t ≥ 2,
      ∫ ω, ‖μ t ω - aStar‖ ^ 2 ∂P ≤
        M * (N : ℝ) ^ 2 * (d : ℝ) ^ 2 * Real.log (t : ℝ) / (t : ℝ)) ∧
    ((fun t : ℕ ↦ ∫ ω, ‖μ t ω - aStar‖ ^ 2 ∂P) =O[atTop]
      (fun t : ℕ ↦ (N : ℝ) ^ 2 * (d : ℝ) ^ 2 * Real.log (t : ℝ) / (t : ℝ))) := by
  have hν : 0 < ν := hsvs.pos
  have hc_pos : 0 < c := by
    by_contra hc_le
    push Not at hc_le
    have : 2 * ν * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hc_le
    linarith
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simpa using zero_dim_l2_rate (μ := μ) (aStar := aStar) (P := P)
      (Or.inl rfl) (t₀ := 2) (g := fun _ ↦ (0 : ℝ)) (fun _ _ ↦ le_rfl)
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simpa using zero_dim_l2_rate (μ := μ) (aStar := aStar) (P := P)
      (Or.inr rfl) (t₀ := 2) (g := fun _ ↦ (0 : ℝ)) (fun _ _ ↦ le_rfl)
  let u : ℕ → ℝ := fun t ↦ ∫ ω, ‖μ t ω - aStar‖ ^ 2 ∂P
  have hu_nn : ∀ t, 0 ≤ u t := fun t ↦ integral_nonneg fun _ ↦ sq_nonneg _
  obtain ⟨D_const, hD_pos, k₀, hk₀, hrec⟩ := twoPoint_l2_recurrence
    htraj hgame hsvs hgrowth hlip hN_pos hd_pos hc_pos ha hs hγ hσ
  have hrec_eq : ∃ k₀ ≥ 1, ∀ t ≥ k₀,
      u (t + 1) ≤ (1 - (1 : ℝ) / (t : ℝ)) * u t + D_const / (t : ℝ) ^ (1 + (1 : ℝ)) :=
    ⟨k₀, hk₀, fun t ht ↦ by simpa [hvc] using hrec t ht⟩
  obtain ⟨⟨M, _, hM_bound⟩, _⟩ := chung_lemma_eq hu_nn one_pos hD_pos rfl hrec_eq
  let M_fin : ℝ := M / ((N : ℝ) ^ 2 * (d : ℝ) ^ 2) + 1
  have hN2d2_pos : 0 < (N : ℝ) ^ 2 * (d : ℝ) ^ 2 := by positivity
  have h_pt_bound : ∀ t ≥ 2,
      u t ≤ M_fin * (N : ℝ) ^ 2 * (d : ℝ) ^ 2 * Real.log (t : ℝ) / (t : ℝ) := by
    intro t ht
    have hMt : u t ≤ M * Real.log (t : ℝ) / (t : ℝ) := by
      simpa only [Real.rpow_one] using hM_bound t ht
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hlog_nn : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg ht1
    have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
    have hM_le : M ≤ M_fin * (N : ℝ) ^ 2 * (d : ℝ) ^ 2 := by
      dsimp [M_fin]
      calc M ≤ M + (N : ℝ) ^ 2 * (d : ℝ) ^ 2 := by linarith
        _ = (M / ((N : ℝ) ^ 2 * (d : ℝ) ^ 2) + 1) * (N : ℝ) ^ 2 * (d : ℝ) ^ 2 := by
            field_simp [hN2d2_pos.ne']
    calc u t ≤ M * Real.log (t : ℝ) / (t : ℝ) := hMt
      _ ≤ (M_fin * (N : ℝ) ^ 2 * (d : ℝ) ^ 2) * Real.log (t : ℝ) / (t : ℝ) := by gcongr
      _ = M_fin * (N : ℝ) ^ 2 * (d : ℝ) ^ 2 * Real.log (t : ℝ) / (t : ℝ) := by ring
  refine ⟨⟨M_fin, by positivity, h_pt_bound⟩, ?_⟩
  rw [isBigO_iff]
  refine ⟨M_fin, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with t ht
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg ht1
  rw [Real.norm_of_nonneg (hu_nn t), Real.norm_of_nonneg (by positivity)]
  calc u t ≤ M_fin * (N : ℝ) ^ 2 * (d : ℝ) ^ 2 * Real.log (t : ℝ) / (t : ℝ) := h_pt_bound t ht
    _ = M_fin * ((N : ℝ) ^ 2 * (d : ℝ) ^ 2 * Real.log (t : ℝ) / (t : ℝ)) := by ring

end MeanSquareRates

/-! ### Almost-Sure Convergence, Convergence in Probability, and Main Theorem 1 -/

section AlmostSureAndInProbability

private def shiftFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (t₀ : ℕ) : Filtration ℕ mΩ where
  seq n := ℱ (n + t₀)
  mono' _ _ h := ℱ.mono (Nat.add_le_add_right h t₀)
  le' n := ℱ.le (n + t₀)

private lemma ae_summable_and_exists_tendsto_of_supermartingale_pert
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ' : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {V D : ℕ → Ω → ℝ} {c : ℕ → ℝ}
    (hV_adp : StronglyAdapted ℱ' V)
    (hV_int : ∀ n, Integrable (V n) P)
    (hD_int : ∀ n, Integrable (D n) P)
    (hV_nn : ∀ n ω, 0 ≤ V n ω)
    (hD_nn : ∀ n ω, 0 ≤ D n ω)
    (hc_nn : ∀ n, 0 ≤ c n)
    (hc_sum : Summable c)
    (h_drift : ∀ n, P[V (n + 1) | ℱ' n] ≤ᵐ[P] fun ω ↦ V n ω - D n ω + c n) :
    (∀ᵐ ω ∂P, Summable (fun n ↦ D n ω)) ∧
      (∀ᵐ ω ∂P, ∃ v ≥ 0, Tendsto (fun n ↦ V n ω) atTop (𝓝 v)) := by
  let R : ℕ → ℝ := fun n ↦ ∑' k : ℕ, c (n + k)
  have hR_nn : ∀ n, 0 ≤ R n := fun n ↦ tsum_nonneg fun k ↦ hc_nn (n + k)
  have hR_sum : ∀ n, Summable (fun k ↦ c (n + k)) := fun n ↦ by
    simpa only [add_comm n] using (summable_nat_add_iff n).mpr hc_sum
  have hR_succ : ∀ n, R n = c n + R (n + 1) := fun n ↦ by
    dsimp [R]
    rw [(hR_sum n).tsum_eq_zero_add, add_zero]
    congr 1
    exact tsum_congr fun k ↦ by congr 1; omega
  have hR_tendsto : Tendsto R atTop (𝓝 0) :=
    (tendsto_sum_nat_add c).congr fun n ↦ tsum_congr fun k ↦ by rw [add_comm]
  let Z : ℕ → Ω → ℝ := fun n ω ↦ V n ω + R n
  have hZ_adp : StronglyAdapted ℱ' Z := fun n ↦ (hV_adp n).add stronglyMeasurable_const
  have hZ_int : ∀ n, Integrable (Z n) P := fun n ↦ (hV_int n).add (integrable_const _)
  have hZ_nn : ∀ n ω, 0 ≤ Z n ω := fun n ω ↦ add_nonneg (hV_nn n ω) (hR_nn n)
  have hZ_step : ∀ n, P[Z (n + 1) | ℱ' n] ≤ᵐ[P] Z n := fun n ↦ by
    have hadd :
        P[Z (n + 1) | ℱ' n] =ᵐ[P] P[V (n + 1) | ℱ' n] + P[fun _ ↦ R (n + 1) | ℱ' n] :=
      condExp_add (hV_int (n + 1)) (integrable_const (R (n + 1))) (ℱ' n)
    have hconst : P[fun _ ↦ R (n + 1) | ℱ' n] = fun _ ↦ R (n + 1) :=
      condExp_const (ℱ'.le n) (R (n + 1))
    filter_upwards [hadd, h_drift n] with ω hω1 hω2
    rw [hω1, Pi.add_apply, hconst]
    have hD0 : 0 ≤ D n ω := hD_nn n ω
    have hR_eq : R n = c n + R (n + 1) := hR_succ n
    dsimp [Z]
    linarith
  have hZ : Supermartingale Z ℱ' P := supermartingale_nat hZ_adp hZ_int hZ_step
  have hbdd : ∀ n, eLpNorm ((-Z) n) 1 P ≤ (Real.toNNReal (∫ ω, Z 0 ω ∂P) : ℝ≥0∞) := by
    intro n
    rw [Pi.neg_apply, eLpNorm_neg,
      eLpNorm_one_eq_lintegral_eNorm (hZ.integrable n).aestronglyMeasurable]
    have h_enorm : (∫⁻ ω, ‖Z n ω‖ₑ ∂P) = ENNReal.ofReal (∫ ω, Z n ω ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hZ.integrable n) (ae_of_all _ (hZ_nn n))]
      exact lintegral_congr_ae (ae_of_all _ fun ω ↦ Real.eNorm_eq_ofReal (hZ_nn n ω))
    rw [h_enorm, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle : ∫ ω in Set.univ, Z n ω ∂P ≤ ∫ ω in Set.univ, Z 0 ω ∂P :=
      hZ.setIntegral_le (Nat.zero_le n) MeasurableSet.univ
    simp only [Measure.restrict_univ] at hle
    exact hle.trans (Real.le_coe_toNNReal (∫ ω, Z 0 ω ∂P))
  have hZ_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z n ω) atTop (𝓝 (ℱ'.limitProcess Z P ω)) := by
    filter_upwards [hZ.neg.ae_tendsto_limitProcess ((iSup_le hbdd).trans_lt ENNReal.coe_lt_top),
      ℱ'.limitProcess_neg Z] with ω h_lim h_neg
    have h_lim' : Tendsto (fun n ↦ -Z n ω) atTop (𝓝 (-ℱ'.limitProcess Z P ω)) := by
      simpa only [Pi.neg_apply, h_neg] using h_lim
    simpa only [neg_neg] using h_lim'.neg
  have hV_ae_tendsto : ∀ᵐ ω ∂P, ∃ v ≥ 0, Tendsto (fun n ↦ V n ω) atTop (𝓝 v) := by
    filter_upwards [hZ_lim] with ω hω
    have hVω : Tendsto (fun n ↦ V n ω) atTop (𝓝 (ℱ'.limitProcess Z P ω)) := by
      have hsub : (fun n ↦ V n ω) = fun n ↦ Z n ω - R n := funext fun n ↦ by dsimp [Z]; ring
      simpa only [hsub, sub_zero] using hω.sub hR_tendsto
    exact ⟨ℱ'.limitProcess Z P ω, ge_of_tendsto' hVω (fun n ↦ hV_nn n ω), hVω⟩
  have h_int_step : ∀ n : ℕ,
      ∫ ω, V (n + 1) ω ∂P + ∫ ω, D n ω ∂P ≤ ∫ ω, V n ω ∂P + c n := by
    intro n
    have h_rhs_int : Integrable (fun ω ↦ V n ω - D n ω + c n) P :=
      ((hV_int n).sub (hD_int n)).add (integrable_const _)
    have h_le := integral_mono_ae integrable_condExp h_rhs_int (h_drift n)
    have h_lhs : ∫ ω, P[V (n + 1) | ℱ' n] ω ∂P = ∫ ω, V (n + 1) ω ∂P :=
      integral_condExp (ℱ'.le n)
    have h_rhs :
        (∫ ω, (V n ω - D n ω + c n) ∂P) =
          ∫ ω, V n ω ∂P - ∫ ω, D n ω ∂P + c n := by
      have h_sub_int : Integrable (fun ω ↦ V n ω - D n ω) P := (hV_int n).sub (hD_int n)
      rw [integral_add h_sub_int (integrable_const (c n)), integral_sub (hV_int n) (hD_int n)]
      simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
        one_mul]
    linarith [h_le, h_lhs, h_rhs]
  have h_tele : ∀ m : ℕ,
      ∑ n ∈ Finset.range m, ∫ ω, D n ω ∂P + ∫ ω, V m ω ∂P ≤
        ∫ ω, V 0 ω ∂P + ∑ n ∈ Finset.range m, c n := by
    intro m
    induction m with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, zero_add, add_zero, le_refl]
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith [h_int_step m]
  have hD_int_sum : Summable (fun n ↦ ∫ ω, D n ω ∂P) := by
    refine summable_of_sum_range_le (fun n ↦ integral_nonneg (hD_nn n))
      (c := ∫ ω, V 0 ω ∂P + ∑' n, c n) fun m ↦ ?_
    have hVm : 0 ≤ ∫ ω, V m ω ∂P := integral_nonneg (hV_nn m)
    have hcm : ∑ n ∈ Finset.range m, c n ≤ ∑' n, c n :=
      hc_sum.sum_le_tsum (Finset.range m) fun k _ ↦ hc_nn k
    linarith [h_tele m]
  have hmeas : ∀ n, AEMeasurable (fun ω ↦ ENNReal.ofReal (D n ω)) P :=
    fun n ↦ (hD_int n).aemeasurable.ennreal_ofReal
  have hlint_lt : (∫⁻ ω, (∑' n, ENNReal.ofReal (D n ω)) ∂P) < ⊤ := by
    rw [lintegral_tsum hmeas]
    have heq : (fun n ↦ ∫⁻ ω, ENNReal.ofReal (D n ω) ∂P) =
        fun n ↦ ENNReal.ofReal (∫ ω, D n ω ∂P) :=
      funext fun n ↦ (ofReal_integral_eq_lintegral_ofReal (hD_int n) (ae_of_all _ (hD_nn n))).symm
    exact heq ▸ hD_int_sum.tsum_ofReal_lt_top
  have hD_ae_sum : ∀ᵐ ω ∂P, Summable (fun n ↦ D n ω) := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas) hlint_lt.ne] with ω hlt
    simpa only [ENNReal.toReal_ofReal (hD_nn _ ω)] using ENNReal.summable_toReal hlt.ne
  exact ⟨hD_ae_sum, hV_ae_tendsto⟩

/-- **Almost-sure convergence of the state iterates for any positive step-size constant `c > 0`**:
in both one-point and two-point modes under Assumptions 1–5 with `γ_t = c / t` (`c > 0`),
`Tendsto (fun t ↦ μ t ω) atTop (𝓝 aStar)` for `P`-almost every `ω`. -/
theorem ae_tendsto_zerothOrderIter_of_pos
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {N d : ℕ}
    {A : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    {hne : ∀ i, (A i).Nonempty} {hclosed : ∀ i, IsClosed (A i)}
    {hconv : ∀ i, Convex ℝ (A i)}
    {J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    {mode : FeedbackMode} {ν : ℝ} {aStar : JointAction N d}
    {γ σ : ℕ → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ Z ξ : ℕ → Ω → JointAction N d}
    (htraj : IsZerothOrderTraj A hne hclosed hconv J mode γ σ ℱ P μ Z ξ)
    (hgame : IsCompactConvexGame A J)
    (hsvs : IsStronglyVariationallyStableOn A J ν aStar)
    (hgrowth : ∀ j, HasSubGaussianExpGrowth (fun x : JointAction N d ↦ J j (WithLp.ofLp x)))
    (hlip : HasLocallyLipschitzGradPseudoGrad J)
    {c a s : ℝ} (hc_pos : 0 < c) (ha : 0 < a) (hs : 1 ≤ s)
    (hγ : ∀ t ≥ 1, γ t = c / (t : ℝ))
    (hσ : match mode with
      | .onePoint => ∀ t ≥ 1, σ t = a / (t : ℝ) ^ ((1 : ℝ) / 4)
      | .twoPoint => ∀ t ≥ 1, σ t = a / (t : ℝ) ^ s) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ μ t ω) atTop (𝓝 aStar) := by
  have hν : 0 < ν := hsvs.pos
  let σ_max : ℝ := a
  have hσ_max : 0 < σ_max := ha
  have hσ_mem : ∀ t ≥ 1, σ t ∈ Set.Ioc 0 σ_max := by
    cases mode
    · exact fun t ht ↦ sigma_mem_Ioc ha (by norm_num) hσ ht
    · exact fun t ht ↦ sigma_mem_Ioc ha (by linarith) hσ ht
  obtain ⟨K_add, hK_pos, q, hq_gt1, h_drift_rpow⟩ :
      ∃ K_add > 0, ∃ q > (1 : ℝ), ∀ t ≥ 1,
        P[fun ω ↦ ‖μ (t + 1) ω - aStar‖ ^ 2 | ℱ t] ≤ᵐ[P] fun ω ↦
          (1 - 2 * ν * γ t) * ‖μ t ω - aStar‖ ^ 2 + K_add * ((t : ℝ) ^ q)⁻¹ := by
    cases mode
    · obtain ⟨C_bias, hC_bias, C_var, hC_var, hdrift⟩ :=
        condExp_norm_zerothOrderIter_succ_sub_sq_ae_le_onePoint
          htraj hgame hsvs hgrowth hlip hσ_max
      let K_add : ℝ := (C_bias * c * a ^ 2 + C_var * c ^ 2 / a ^ 2) * (N : ℝ) * (d : ℝ) + 1
      refine ⟨K_add, by positivity, (3 : ℝ) / 2, by norm_num, fun t ht ↦ ?_⟩
      have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
      have hγt_pos : 0 < γ t := by rw [hγ t ht]; positivity
      filter_upwards [hdrift t ht hγt_pos (hσ_mem t ht)] with ω hω
      refine hω.trans ?_
      have hγ_eq : γ t = c / (t : ℝ) := hγ t ht
      have hσ_sq : σ t ^ 2 = a ^ 2 / (t : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [hσ t ht, div_pow, ← Real.rpow_natCast ((t : ℝ) ^ ((1 : ℝ) / 4)) 2,
          ← Real.rpow_mul ht_pos.le]
        norm_num
      have hpow_32 : (t : ℝ) ^ ((3 : ℝ) / 2) = (t : ℝ) * (t : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add ht_pos, Real.rpow_one]
      have hp12_sq : ((t : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (t : ℝ) := by
        rw [← Real.rpow_natCast ((t : ℝ) ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul ht_pos.le]
        norm_num
      have h_eq :
          C_bias * (N : ℝ) * (d : ℝ) * γ t * σ t ^ 2 +
            C_var * (N : ℝ) * (d : ℝ) * γ t ^ 2 / σ t ^ 2 =
          ((C_bias * c * a ^ 2 + C_var * c ^ 2 / a ^ 2) * (N : ℝ) * (d : ℝ)) *
            ((t : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
        rw [hγ_eq, hσ_sq, hpow_32]
        have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
        have hp12_ne : (t : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
        have ha_ne : a ≠ 0 := ha.ne'
        field_simp
        rw [hp12_sq]
        ring
      rw [add_assoc, h_eq]
      have hinv_nn : 0 ≤ ((t : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by positivity
      dsimp [K_add]
      nlinarith
    · obtain ⟨C_bias, hC_bias, C_var, hC_var, hdrift⟩ :=
        condExp_norm_zerothOrderIter_succ_sub_sq_ae_le_twoPoint
          htraj hgame hsvs hgrowth hlip hσ_max
      let K_add : ℝ :=
        (C_bias * c * a ^ 2) * (N : ℝ) * (d : ℝ) +
          (C_var * c ^ 2) * (N : ℝ) ^ 2 * (d : ℝ) ^ 2 + 1
      refine ⟨K_add, by positivity, (2 : ℝ), by norm_num, fun t ht ↦ ?_⟩
      have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
      have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
      have hγt_pos : 0 < γ t := by rw [hγ t ht]; positivity
      filter_upwards [hdrift t ht hγt_pos (hσ_mem t ht)] with ω hω
      refine hω.trans ?_
      have hγ_eq : γ t = c / (t : ℝ) := hγ t ht
      have hσ_sq_le : σ t ^ 2 ≤ a ^ 2 / (t : ℝ) := by
        rw [hσ t ht, div_pow]
        have hts_ge : (t : ℝ) ≤ ((t : ℝ) ^ s) ^ 2 := by
          rw [← Real.rpow_natCast ((t : ℝ) ^ s) 2, ← Real.rpow_mul ht_pos.le]
          calc (t : ℝ) = (t : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (t : ℝ) ^ (s * (2 : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le ht_ge1 (by linarith)
        exact div_le_div_of_nonneg_left (sq_nonneg a) ht_pos hts_ge
      have hpow2 : (t : ℝ) ^ (2 : ℝ) = (t : ℝ) ^ 2 := Real.rpow_natCast (t : ℝ) 2
      have h_bias_le : C_bias * (N : ℝ) * (d : ℝ) * γ t * σ t ^ 2 ≤
          ((C_bias * c * a ^ 2) * (N : ℝ) * (d : ℝ)) * ((t : ℝ) ^ (2 : ℝ))⁻¹ := by
        rw [hpow2, hγ_eq]
        have h1 : C_bias * (N : ℝ) * (d : ℝ) * (c / (t : ℝ)) * σ t ^ 2 ≤
            C_bias * (N : ℝ) * (d : ℝ) * (c / (t : ℝ)) * (a ^ 2 / (t : ℝ)) :=
          mul_le_mul_of_nonneg_left hσ_sq_le (by positivity)
        have h2 : C_bias * (N : ℝ) * (d : ℝ) * (c / (t : ℝ)) * (a ^ 2 / (t : ℝ)) =
            ((C_bias * c * a ^ 2) * (N : ℝ) * (d : ℝ)) * ((t : ℝ) ^ 2)⁻¹ := by ring
        linarith
      have h_var_eq : C_var * (N : ℝ) ^ 2 * (d : ℝ) ^ 2 * γ t ^ 2 =
          ((C_var * c ^ 2) * (N : ℝ) ^ 2 * (d : ℝ) ^ 2) * ((t : ℝ) ^ (2 : ℝ))⁻¹ := by
        rw [hpow2, hγ_eq]; ring
      rw [h_var_eq]
      have hinv_nn : 0 ≤ ((t : ℝ) ^ (2 : ℝ))⁻¹ := by positivity
      dsimp [K_add]
      nlinarith
  let t₀ : ℕ := max 1 (Nat.ceil (2 * ν * c) + 1)
  have ht₀_ge1 : 1 ≤ t₀ := le_max_left _ _
  let ℱ' : Filtration ℕ mΩ := shiftFiltration ℱ t₀
  let V : ℕ → Ω → ℝ := fun n ω ↦ ‖μ (n + t₀) ω - aStar‖ ^ 2
  let D : ℕ → Ω → ℝ := fun n ω ↦ 2 * ν * γ (n + t₀) * V n ω
  let c_seq : ℕ → ℝ := fun n ↦ K_add * (((n + t₀ : ℕ) : ℝ) ^ q)⁻¹
  have hJ_cont : ∀ j, Continuous (fun x : JointAction N d ↦ J j (WithLp.ofLp x)) :=
    fun j ↦ (hgame.isConvexGame.contDiff j).continuous
  have hV_adp : StronglyAdapted ℱ' V := fun n ↦
    ((htraj.stronglyAdapted_state hJ_cont (n + t₀)).sub stronglyMeasurable_const).norm.pow 2
  have hV_int : ∀ n, Integrable (V n) P :=
    fun n ↦ htraj.integrable_dist_sq hgame aStar (ht₀_ge1.trans (Nat.le_add_left t₀ n))
  have hD_int : ∀ n, Integrable (D n) P :=
    fun n ↦ (hV_int n).const_mul (2 * ν * γ (n + t₀))
  have hD_nn : ∀ n ω, 0 ≤ D n ω := fun n ω ↦ by
    have ht1 : 1 ≤ n + t₀ := by omega
    have hγ_pos : 0 < γ (n + t₀) := by rw [hγ _ ht1]; positivity
    dsimp [D, V]
    positivity
  have hc_sum : Summable c_seq := by
    have hsum0 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ q)⁻¹) :=
      Real.summable_nat_rpow_inv.mpr hq_gt1
    exact ((summable_nat_add_iff t₀).mpr hsum0).mul_left K_add
  have h_drift : ∀ n, P[V (n + 1) | ℱ' n] ≤ᵐ[P] fun ω ↦ V n ω - D n ω + c_seq n := fun n ↦ by
    have ht1 : 1 ≤ n + t₀ := by omega
    have h_succ_eq : n + 1 + t₀ = (n + t₀) + 1 := by omega
    change P[fun ω ↦ ‖μ (n + 1 + t₀) ω - aStar‖ ^ 2 | ℱ (n + t₀)] ≤ᵐ[P] _
    rw [h_succ_eq]
    filter_upwards [h_drift_rpow (n + t₀) ht1] with ω hω
    refine hω.trans (le_of_eq ?_)
    dsimp [V, D, c_seq]
    ring
  obtain ⟨hD_ae_sum, hV_ae_tendsto⟩ :=
    ae_summable_and_exists_tendsto_of_supermartingale_pert hV_adp hV_int hD_int
      (fun _ _ ↦ sq_nonneg _) hD_nn (fun _ ↦ by positivity) hc_sum h_drift
  filter_upwards [hD_ae_sum, hV_ae_tendsto] with ω hD_sum ⟨v, hv_nn, hv_tendsto⟩
  have hv_zero : v = 0 := by
    by_contra hv_ne
    have hv_pos : 0 < v := lt_of_le_of_ne hv_nn (Ne.symm hv_ne)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      (hv_tendsto.eventually (le_mem_nhds (half_lt_self hv_pos)))
    have h_inv_tail : Summable (fun m : ℕ ↦ (((m + N₀ + t₀ : ℕ) : ℝ))⁻¹) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
        (((summable_nat_add_iff N₀).mpr hD_sum).mul_left (ν * c * v)⁻¹)
      have hm1 : 1 ≤ m + N₀ + t₀ := by omega
      have hγ_eq : γ (m + N₀ + t₀) = c / ((m + N₀ + t₀ : ℕ) : ℝ) := hγ _ hm1
      have hV_ge : v / 2 ≤ V (m + N₀) ω := hN₀ (m + N₀) (Nat.le_add_left N₀ m)
      have hD_eq : D (m + N₀) ω =
          (2 * ν * c) * ((m + N₀ + t₀ : ℕ) : ℝ)⁻¹ * V (m + N₀) ω := by
        dsimp [D, V]
        rw [hγ_eq]
        ring
      rw [hD_eq]
      have hpos_coeff : 0 < ν * c * v := by positivity
      calc (((m + N₀ + t₀ : ℕ) : ℝ))⁻¹
          = (ν * c * v)⁻¹ * ((2 * ν * c) * ((m + N₀ + t₀ : ℕ) : ℝ)⁻¹ * (v / 2)) := by
              field_simp [hpos_coeff.ne']
        _ ≤ (ν * c * v)⁻¹ * ((2 * ν * c) * ((m + N₀ + t₀ : ℕ) : ℝ)⁻¹ * V (m + N₀) ω) := by
              gcongr
    have h_nat_sum : Summable (fun m : ℕ ↦ (m : ℝ)⁻¹) :=
      (summable_nat_add_iff (N₀ + t₀)).mp (by simpa [Nat.add_assoc] using h_inv_tail)
    exact Real.not_summable_natCast_inv h_nat_sum
  rw [hv_zero] at hv_tendsto
  have hnorm_shift : Tendsto (fun n : ℕ ↦ ‖μ (n + t₀) ω - aStar‖) atTop (𝓝 0) := by
    have hsqrt := hv_tendsto.sqrt
    simpa [V, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hnorm_all : Tendsto (fun t : ℕ ↦ ‖μ t ω - aStar‖) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat t₀).mp hnorm_shift
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_all

/-- **Almost-sure convergence of the state iterates**:
in both one-point and two-point modes under Assumptions 1–5 and the Theorem 1 step-size and
smoothing schedules, `Tendsto (fun t ↦ μ t ω) atTop (𝓝 aStar)` for `P`-almost every `ω`. -/
theorem ae_tendsto_zerothOrderIter
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {N d : ℕ}
    {A : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    {hne : ∀ i, (A i).Nonempty} {hclosed : ∀ i, IsClosed (A i)}
    {hconv : ∀ i, Convex ℝ (A i)}
    {J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    {mode : FeedbackMode} {ν : ℝ} {aStar : JointAction N d}
    {γ σ : ℕ → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ Z ξ : ℕ → Ω → JointAction N d}
    (htraj : IsZerothOrderTraj A hne hclosed hconv J mode γ σ ℱ P μ Z ξ)
    (hgame : IsCompactConvexGame A J)
    (hsvs : IsStronglyVariationallyStableOn A J ν aStar)
    (hgrowth : ∀ j, HasSubGaussianExpGrowth (fun x : JointAction N d ↦ J j (WithLp.ofLp x)))
    (hlip : HasLocallyLipschitzGradPseudoGrad J)
    {c a s : ℝ} (hc : 1 / ν ≤ c) (ha : 0 < a) (hs : 1 ≤ s)
    (hγ : ∀ t ≥ 1, γ t = c / (t : ℝ))
    (hσ : match mode with
      | .onePoint => ∀ t ≥ 1, σ t = a / (t : ℝ) ^ ((1 : ℝ) / 4)
      | .twoPoint => ∀ t ≥ 1, σ t = a / (t : ℝ) ^ s) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ μ t ω) atTop (𝓝 aStar) :=
  ae_tendsto_zerothOrderIter_of_pos htraj hgame hsvs hgrowth hlip
    (lt_of_lt_of_le (one_div_pos.mpr hsvs.pos) hc) ha hs hγ hσ

private lemma tendstoInMeasure_zerothOrderQuery_of_l2_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {N d : ℕ}
    {A : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    {hne : ∀ i, (A i).Nonempty} {hclosed : ∀ i, IsClosed (A i)}
    {hconv : ∀ i, Convex ℝ (A i)}
    {J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    {mode : FeedbackMode} {aStar : JointAction N d}
    {γ σ : ℕ → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ Z ξ : ℕ → Ω → JointAction N d}
    (htraj : IsZerothOrderTraj A hne hclosed hconv J mode γ σ ℱ P μ Z ξ)
    (hgame : IsCompactConvexGame A J)
    (hμ_l2_zero : Tendsto (fun t : ℕ ↦ ∫ ω, ‖μ t ω - aStar‖ ^ 2 ∂P) atTop (𝓝 0))
    (hσ_zero : Tendsto σ atTop (𝓝 0)) :
    TendstoInMeasure P ξ atTop (fun _ ↦ aStar) := by
  have hσ_sq_zero : Tendsto (fun t : ℕ ↦ σ t ^ 2) atTop (𝓝 0) := by
    simpa using hσ_zero.pow 2
  have hZ_sq_int : ∀ t : ℕ, Integrable (fun ω ↦ ‖Z t ω‖ ^ 2) P := by
    intro t
    have hZ_meas : Measurable (Z t) :=
      ((htraj.stronglyMeasurable_noise t).mono (ℱ.le (t + 1))).measurable
    have hdom : Integrable (fun z : JointAction N d ↦ ‖z‖ ^ 2)
        (stdGaussian (JointAction N d)) := by
      have h0 := integrable_norm_pow_mul_exp_subGaussian_stdGaussian
        (E := JointAction N d) le_rfl zero_le_one one_lt_two 2
      refine h0.congr (ae_of_all _ fun z ↦ by simp)
    rw [← htraj.law_noise t] at hdom
    exact (integrable_map_measure (by fun_prop) hZ_meas.aemeasurable).mp hdom
  have hZ_sq_val : ∀ t : ℕ, ∫ ω, ‖Z t ω‖ ^ 2 ∂P = (N : ℝ) * (d : ℝ) := by
    intro t
    have hZ_meas : Measurable (Z t) :=
      ((htraj.stronglyMeasurable_noise t).mono (ℱ.le (t + 1))).measurable
    calc ∫ ω, ‖Z t ω‖ ^ 2 ∂P
        = ∫ z : JointAction N d, ‖z‖ ^ 2 ∂(P.map (Z t)) :=
          (integral_map (φ := Z t) (f := fun z : JointAction N d ↦ ‖z‖ ^ 2)
            hZ_meas.aemeasurable (by fun_prop)).symm
      _ = ∫ z : JointAction N d, ‖z‖ ^ 2 ∂(stdGaussian (JointAction N d)) := by
          rw [htraj.law_noise t]
      _ = (Module.finrank ℝ (JointAction N d) : ℝ) := integral_norm_sq_stdGaussian
      _ = (N : ℝ) * (d : ℝ) := by rw [finrank_jointAction, Nat.cast_mul]
  have hJ_cont : ∀ j, Continuous (fun x : JointAction N d ↦ J j (WithLp.ofLp x)) :=
    fun j ↦ (hgame.isConvexGame.contDiff j).continuous
  have h_dom : ∀ t ≥ 1, Integrable (fun ω ↦
      2 * ‖μ t ω - aStar‖ ^ 2 + 2 * σ t ^ 2 * ‖Z t ω‖ ^ 2) P := fun t ht ↦
    ((htraj.integrable_dist_sq hgame aStar ht).const_mul 2).add
      ((hZ_sq_int t).const_mul (2 * σ t ^ 2))
  have h_pt : ∀ t ω, ‖ξ t ω - aStar‖ ^ 2 ≤
      2 * ‖μ t ω - aStar‖ ^ 2 + 2 * σ t ^ 2 * ‖Z t ω‖ ^ 2 := fun t ω ↦ by
    rw [htraj.query_eq t ω]
    have h1 : ‖μ t ω + σ t • Z t ω - aStar‖ ≤ ‖μ t ω - aStar‖ + |σ t| * ‖Z t ω‖ := by
      calc ‖μ t ω + σ t • Z t ω - aStar‖
          = ‖(μ t ω - aStar) + σ t • Z t ω‖ := by congr 1; abel
        _ ≤ ‖μ t ω - aStar‖ + ‖σ t • Z t ω‖ := norm_add_le _ _
        _ = ‖μ t ω - aStar‖ + |σ t| * ‖Z t ω‖ := by rw [norm_smul, Real.norm_eq_abs]
    have h2 : ‖μ t ω + σ t • Z t ω - aStar‖ ^ 2 ≤
        (‖μ t ω - aStar‖ + |σ t| * ‖Z t ω‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖μ t ω - aStar‖ - |σ t| * ‖Z t ω‖), sq_abs (σ t)]
  have hξ_int : ∀ t ≥ 1, Integrable (fun ω ↦ ‖ξ t ω - aStar‖ ^ 2) P := fun t ht ↦ by
    have hZ_meas : Measurable (Z t) :=
      ((htraj.stronglyMeasurable_noise t).mono (ℱ.le (t + 1))).measurable
    have hξ_meas : Measurable (ξ t) := by
      have heq : ξ t = fun ω ↦ μ t ω + σ t • Z t ω := funext (htraj.query_eq t)
      rw [heq]
      exact ((htraj.stronglyAdapted_state hJ_cont t).mono (ℱ.le t)).measurable.add
        (hZ_meas.const_smul (σ t))
    exact (h_dom t ht).mono' ((hξ_meas.sub measurable_const).norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact h_pt t ω)
  have hξ_l2_zero : Tendsto (fun t : ℕ ↦ ∫ ω, ‖ξ t ω - aStar‖ ^ 2 ∂P) atTop (𝓝 0) := by
    have h_ub : Tendsto (fun t : ℕ ↦
        2 * ∫ ω, ‖μ t ω - aStar‖ ^ 2 ∂P + 2 * σ t ^ 2 * ((N : ℝ) * (d : ℝ))) atTop (𝓝 0) := by
      simpa using (hμ_l2_zero.const_mul 2).add ((hσ_sq_zero.const_mul 2).mul_const _)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_ub
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      ((eventually_ge_atTop 1).mono fun t ht ↦ ?_)
    calc ∫ ω, ‖ξ t ω - aStar‖ ^ 2 ∂P
        ≤ ∫ ω, (2 * ‖μ t ω - aStar‖ ^ 2 + 2 * σ t ^ 2 * ‖Z t ω‖ ^ 2) ∂P :=
          integral_mono (hξ_int t ht) (h_dom t ht) (h_pt t)
      _ = 2 * ∫ ω, ‖μ t ω - aStar‖ ^ 2 ∂P + 2 * σ t ^ 2 * ((N : ℝ) * (d : ℝ)) := by
          rw [integral_add ((htraj.integrable_dist_sq hgame aStar ht).const_mul 2)
            ((hZ_sq_int t).const_mul (2 * σ t ^ 2)), integral_const_mul, integral_const_mul,
            hZ_sq_val t]
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
  have h_real_zero :
      Tendsto (fun t : ℕ ↦ P.real {ω | ε ≤ ‖ξ t ω - aStar‖}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hξ_l2_zero.div_const (ε ^ 2))
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      ((eventually_ge_atTop 1).mono fun t ht ↦ ?_)
    have h_markov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun _ ↦ sq_nonneg _) (hξ_int t ht) (ε ^ 2)
    have h_sub : {ω | ε ≤ ‖ξ t ω - aStar‖} ⊆ {ω | ε ^ 2 ≤ ‖ξ t ω - aStar‖ ^ 2} :=
      fun ω hω ↦ pow_le_pow_left₀ hε.le hω 2
    have h_meas_le : P.real {ω | ε ≤ ‖ξ t ω - aStar‖} ≤
        P.real {ω | ε ^ 2 ≤ ‖ξ t ω - aStar‖ ^ 2} :=
      ENNReal.toReal_mono (measure_ne_top P _) (measure_mono h_sub)
    rw [le_div_iff₀' hε2_pos]
    exact (mul_le_mul_of_nonneg_left h_meas_le hε2_pos.le).trans h_markov
  have h_enn : Tendsto (fun t : ℕ ↦ ENNReal.ofReal (P.real {ω | ε ≤ ‖ξ t ω - aStar‖}))
      atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal h_real_zero
  refine h_enn.congr fun t ↦ ?_
  exact ENNReal.ofReal_toReal (measure_ne_top P _)

/-- **Convergence in probability of the query points for any positive step-size constant `c > 0`**:
in both one-point and two-point modes under Assumptions 1–5 with `γ_t = c / t` (`c > 0`),
`TendstoInMeasure P ξ atTop (fun _ ↦ aStar)`. -/
theorem tendstoInMeasure_zerothOrderQuery_of_pos
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {N d : ℕ}
    {A : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    {hne : ∀ i, (A i).Nonempty} {hclosed : ∀ i, IsClosed (A i)}
    {hconv : ∀ i, Convex ℝ (A i)}
    {J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    {mode : FeedbackMode} {ν : ℝ} {aStar : JointAction N d}
    {γ σ : ℕ → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ Z ξ : ℕ → Ω → JointAction N d}
    (htraj : IsZerothOrderTraj A hne hclosed hconv J mode γ σ ℱ P μ Z ξ)
    (hgame : IsCompactConvexGame A J)
    (hsvs : IsStronglyVariationallyStableOn A J ν aStar)
    (hgrowth : ∀ j, HasSubGaussianExpGrowth (fun x : JointAction N d ↦ J j (WithLp.ofLp x)))
    (hlip : HasLocallyLipschitzGradPseudoGrad J)
    {c a s : ℝ} (hc_pos : 0 < c) (ha : 0 < a) (hs : 1 ≤ s)
    (hγ : ∀ t ≥ 1, γ t = c / (t : ℝ))
    (hσ : match mode with
      | .onePoint => ∀ t ≥ 1, σ t = a / (t : ℝ) ^ ((1 : ℝ) / 4)
      | .twoPoint => ∀ t ≥ 1, σ t = a / (t : ℝ) ^ s) :
    TendstoInMeasure P ξ atTop (fun _ ↦ aStar) := by
  have hae : ∀ᵐ ω ∂P, Tendsto (fun t ↦ μ t ω) atTop (𝓝 aStar) :=
    ae_tendsto_zerothOrderIter_of_pos htraj hgame hsvs hgrowth hlip hc_pos ha hs hγ hσ
  obtain ⟨R_A, hR_A_pos, hR_A⟩ :=
    (isCompact_piLpStrategySet hgame.isCompact).isBounded.exists_pos_norm_le
  let B : ℝ := (R_A + ‖aStar‖) ^ 2
  have hJ_cont : ∀ j, Continuous (fun x : JointAction N d ↦ J j (WithLp.ofLp x)) :=
    fun j ↦ (hgame.isConvexGame.contDiff j).continuous
  have hμ_l2_zero : Tendsto (fun t : ℕ ↦ ∫ ω, ‖μ t ω - aStar‖ ^ 2 ∂P) atTop (𝓝 0) := by
    have h0_lim : Tendsto (fun t : ℕ ↦ ∫ ω, ‖μ t ω - aStar‖ ^ 2 ∂P) atTop
        (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (F := fun t ω ↦ ‖μ t ω - aStar‖ ^ 2) (f := fun _ ↦ (0 : ℝ))
        (l := (atTop : Filter ℕ)) (μ := P) (fun _ ↦ B) ?_ ?_ (integrable_const B) ?_
      · filter_upwards [eventually_ge_atTop 1] with t _
        exact (((htraj.stronglyAdapted_state hJ_cont t).mono (ℱ.le t)).sub
          stronglyMeasurable_const).norm.pow 2 |>.aestronglyMeasurable
      · filter_upwards [eventually_ge_atTop 1] with t ht
        refine ae_of_all _ fun ω ↦ ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 : ‖μ t ω - aStar‖ ≤ R_A + ‖aStar‖ := by
          linarith [norm_sub_le (μ t ω) aStar, hR_A _ (htraj.state_mem ht ω)]
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      · filter_upwards [hae] with ω hω
        simpa using ((hω.sub_const aStar).norm.pow 2)
    simpa using h0_lim
  have hσ_zero : Tendsto σ atTop (𝓝 0) := by
    cases mode
    · refine ((tendsto_const_nhds (x := a)).div_atTop
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
          tendsto_natCast_atTop_atTop)).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with t ht using (hσ t ht).symm
    · refine ((tendsto_const_nhds (x := a)).div_atTop
        ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < s)).comp
          tendsto_natCast_atTop_atTop)).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with t ht using (hσ t ht).symm
  exact tendstoInMeasure_zerothOrderQuery_of_l2_zero htraj hgame hμ_l2_zero hσ_zero

/-- **Convergence in probability of the query points**:
in both one-point and two-point modes under Assumptions 1–5 and the Theorem 1 step-size and
smoothing schedules, the joint query process `ξ t = μ t + σ t • Z t` converges in probability
(`MeasureTheory.TendstoInMeasure`) to the unique Nash equilibrium `aStar`. -/
theorem tendstoInMeasure_zerothOrderQuery
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {N d : ℕ}
    {A : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    {hne : ∀ i, (A i).Nonempty} {hclosed : ∀ i, IsClosed (A i)}
    {hconv : ∀ i, Convex ℝ (A i)}
    {J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    {mode : FeedbackMode} {ν : ℝ} {aStar : JointAction N d}
    {γ σ : ℕ → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ Z ξ : ℕ → Ω → JointAction N d}
    (htraj : IsZerothOrderTraj A hne hclosed hconv J mode γ σ ℱ P μ Z ξ)
    (hgame : IsCompactConvexGame A J)
    (hsvs : IsStronglyVariationallyStableOn A J ν aStar)
    (hgrowth : ∀ j, HasSubGaussianExpGrowth (fun x : JointAction N d ↦ J j (WithLp.ofLp x)))
    (hlip : HasLocallyLipschitzGradPseudoGrad J)
    {c a s : ℝ} (hc : 1 / ν ≤ c) (ha : 0 < a) (hs : 1 ≤ s)
    (hγ : ∀ t ≥ 1, γ t = c / (t : ℝ))
    (hσ : match mode with
      | .onePoint => ∀ t ≥ 1, σ t = a / (t : ℝ) ^ ((1 : ℝ) / 4)
      | .twoPoint => ∀ t ≥ 1, σ t = a / (t : ℝ) ^ s) :
    TendstoInMeasure P ξ atTop (fun _ ↦ aStar) :=
  tendstoInMeasure_zerothOrderQuery_of_pos htraj hgame hsvs hgrowth hlip
    (lt_of_lt_of_le (one_div_pos.mpr hsvs.pos) hc) ha hs hγ hσ

/-- **Theorem 1**: let the states $\mu^i(t)$, $i \in [N]$, evolve according to
Algorithm 1 with one-point (`j = 1`) or two-point (`j = 2`) Gaussian gradient estimators under
Assumptions 1–5, with $\gamma_t = c / t$ ($c \ge 1 / \nu$) and $\sigma_t = a / t^{1/4}$
($j = 1$) or $\sigma_t = a / t^s$ ($j = 2, s \ge 1$) for $t \ge 1$. Then:
1. the joint state $\mu(t)$ converges almost surely to the unique Nash equilibrium $a^*$,
2. the joint query point $\xi(t)$ converges in probability to $a^*$, and
3. the mean-square distance $\mathbb{E}\|\mu(t) - a^*\|^2$ is $O(Nd / t^{1/2})$ in the one-point
   setting and $O(N^2 d^2 / t)$ in the two-point setting. -/
theorem zerothOrder_convergence_main
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {N d : ℕ}
    {A : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    {hne : ∀ i, (A i).Nonempty} {hclosed : ∀ i, IsClosed (A i)}
    {hconv : ∀ i, Convex ℝ (A i)}
    {J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    {mode : FeedbackMode} {ν : ℝ} {aStar : JointAction N d}
    {γ σ : ℕ → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ Z ξ : ℕ → Ω → JointAction N d}
    (htraj : IsZerothOrderTraj A hne hclosed hconv J mode γ σ ℱ P μ Z ξ)
    (hgame : IsCompactConvexGame A J)
    (hsvs : IsStronglyVariationallyStableOn A J ν aStar)
    (hgrowth : ∀ j, HasSubGaussianExpGrowth (fun x : JointAction N d ↦ J j (WithLp.ofLp x)))
    (hlip : HasLocallyLipschitzGradPseudoGrad J)
    {c a s : ℝ} (hc : 1 / ν ≤ c) (ha : 0 < a) (hs : 1 ≤ s)
    (hγ : ∀ t ≥ 1, γ t = c / (t : ℝ))
    (hσ : match mode with
      | .onePoint => ∀ t ≥ 1, σ t = a / (t : ℝ) ^ ((1 : ℝ) / 4)
      | .twoPoint => ∀ t ≥ 1, σ t = a / (t : ℝ) ^ s) :
    (∀ᵐ ω ∂P, Tendsto (fun t ↦ μ t ω) atTop (𝓝 aStar)) ∧
    TendstoInMeasure P ξ atTop (fun _ ↦ aStar) ∧
    (match mode with
      | .onePoint =>
          (fun t : ℕ ↦ ∫ ω, ‖μ t ω - aStar‖ ^ 2 ∂P) =O[atTop]
            (fun t : ℕ ↦ (N : ℝ) * (d : ℝ) / (t : ℝ) ^ ((1 : ℝ) / 2))
      | .twoPoint =>
          (fun t : ℕ ↦ ∫ ω, ‖μ t ω - aStar‖ ^ 2 ∂P) =O[atTop]
            (fun t : ℕ ↦ (N : ℝ) ^ 2 * (d : ℝ) ^ 2 / (t : ℝ))) := by
  refine ⟨ae_tendsto_zerothOrderIter htraj hgame hsvs hgrowth hlip hc ha hs hγ hσ,
    tendstoInMeasure_zerothOrderQuery htraj hgame hsvs hgrowth hlip hc ha hs hγ hσ, ?_⟩
  cases mode
  · exact (zerothOrder_l2_rate_onePoint htraj hgame hsvs hgrowth hlip hc ha hγ hσ).2
  · exact (zerothOrder_l2_rate_twoPoint htraj hgame hsvs hgrowth hlip hc ha hs hγ hσ).2

/-- **One-point mean-square convergence rate under `C²` pseudo-gradient regularity
(Theorem 1, `j = 1`)**: direct `HasC2PseudoGrad` specialization of
`zerothOrder_l2_rate_onePoint`. -/
theorem zerothOrder_l2_rate_onePoint_of_c2
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {N d : ℕ}
    {A : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    {hne : ∀ i, (A i).Nonempty} {hclosed : ∀ i, IsClosed (A i)}
    {hconv : ∀ i, Convex ℝ (A i)}
    {J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    {ν : ℝ} {aStar : JointAction N d}
    {γ σ : ℕ → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ Z ξ : ℕ → Ω → JointAction N d}
    (htraj : IsZerothOrderTraj A hne hclosed hconv J .onePoint γ σ ℱ P μ Z ξ)
    (hgame : IsCompactConvexGame A J)
    (hsvs : IsStronglyVariationallyStableOn A J ν aStar)
    (hgrowth : ∀ j, HasSubGaussianExpGrowth (fun x : JointAction N d ↦ J j (WithLp.ofLp x)))
    (hc2 : HasC2PseudoGrad J)
    {c a : ℝ} (hc : 1 / ν ≤ c) (ha : 0 < a)
    (hγ : ∀ t ≥ 1, γ t = c / (t : ℝ))
    (hσ : ∀ t ≥ 1, σ t = a / (t : ℝ) ^ ((1 : ℝ) / 4)) :
    (∃ C > 0, ∀ t ≥ 1,
      ∫ ω, ‖μ t ω - aStar‖ ^ 2 ∂P ≤ C * (N : ℝ) * (d : ℝ) / (t : ℝ) ^ ((1 : ℝ) / 2)) ∧
    ((fun t : ℕ ↦ ∫ ω, ‖μ t ω - aStar‖ ^ 2 ∂P) =O[atTop]
      (fun t : ℕ ↦ (N : ℝ) * (d : ℝ) / (t : ℝ) ^ ((1 : ℝ) / 2))) :=
  zerothOrder_l2_rate_onePoint htraj hgame hsvs hgrowth
    hc2.hasLocallyLipschitzGradPseudoGrad hc ha hγ hσ

/-- **Two-point mean-square convergence rate under `C²` pseudo-gradient regularity
(Theorem 1, `j = 2`)**: direct `HasC2PseudoGrad` specialization of
`zerothOrder_l2_rate_twoPoint`. -/
theorem zerothOrder_l2_rate_twoPoint_of_c2
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {N d : ℕ}
    {A : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    {hne : ∀ i, (A i).Nonempty} {hclosed : ∀ i, IsClosed (A i)}
    {hconv : ∀ i, Convex ℝ (A i)}
    {J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    {ν : ℝ} {aStar : JointAction N d}
    {γ σ : ℕ → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ Z ξ : ℕ → Ω → JointAction N d}
    (htraj : IsZerothOrderTraj A hne hclosed hconv J .twoPoint γ σ ℱ P μ Z ξ)
    (hgame : IsCompactConvexGame A J)
    (hsvs : IsStronglyVariationallyStableOn A J ν aStar)
    (hgrowth : ∀ j, HasSubGaussianExpGrowth (fun x : JointAction N d ↦ J j (WithLp.ofLp x)))
    (hc2 : HasC2PseudoGrad J)
    {c a s : ℝ} (hc : 1 / ν ≤ c) (ha : 0 < a) (hs : 1 ≤ s)
    (hγ : ∀ t ≥ 1, γ t = c / (t : ℝ))
    (hσ : ∀ t ≥ 1, σ t = a / (t : ℝ) ^ s) :
    (∃ C > 0, ∀ t ≥ 1,
      ∫ ω, ‖μ t ω - aStar‖ ^ 2 ∂P ≤ C * (N : ℝ) ^ 2 * (d : ℝ) ^ 2 / (t : ℝ)) ∧
    ((fun t : ℕ ↦ ∫ ω, ‖μ t ω - aStar‖ ^ 2 ∂P) =O[atTop]
      (fun t : ℕ ↦ (N : ℝ) ^ 2 * (d : ℝ) ^ 2 / (t : ℝ))) :=
  zerothOrder_l2_rate_twoPoint htraj hgame hsvs hgrowth
    hc2.hasLocallyLipschitzGradPseudoGrad hc ha hs hγ hσ

/-- **Theorem 1 under `C²` pseudo-gradient regularity**: direct specialization
of `zerothOrder_convergence_main` from `HasC2PseudoGrad J` via
`HasC2PseudoGrad.hasLocallyLipschitzGradPseudoGrad`. -/
theorem zerothOrder_convergence_main_of_c2
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {N d : ℕ}
    {A : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    {hne : ∀ i, (A i).Nonempty} {hclosed : ∀ i, IsClosed (A i)}
    {hconv : ∀ i, Convex ℝ (A i)}
    {J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    {mode : FeedbackMode} {ν : ℝ} {aStar : JointAction N d}
    {γ σ : ℕ → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ Z ξ : ℕ → Ω → JointAction N d}
    (htraj : IsZerothOrderTraj A hne hclosed hconv J mode γ σ ℱ P μ Z ξ)
    (hgame : IsCompactConvexGame A J)
    (hsvs : IsStronglyVariationallyStableOn A J ν aStar)
    (hgrowth : ∀ j, HasSubGaussianExpGrowth (fun x : JointAction N d ↦ J j (WithLp.ofLp x)))
    (hc2 : HasC2PseudoGrad J)
    {c a s : ℝ} (hc : 1 / ν ≤ c) (ha : 0 < a) (hs : 1 ≤ s)
    (hγ : ∀ t ≥ 1, γ t = c / (t : ℝ))
    (hσ : match mode with
      | .onePoint => ∀ t ≥ 1, σ t = a / (t : ℝ) ^ ((1 : ℝ) / 4)
      | .twoPoint => ∀ t ≥ 1, σ t = a / (t : ℝ) ^ s) :
    (∀ᵐ ω ∂P, Tendsto (fun t ↦ μ t ω) atTop (𝓝 aStar)) ∧
    TendstoInMeasure P ξ atTop (fun _ ↦ aStar) ∧
    (match mode with
      | .onePoint =>
          (fun t : ℕ ↦ ∫ ω, ‖μ t ω - aStar‖ ^ 2 ∂P) =O[atTop]
            (fun t : ℕ ↦ (N : ℝ) * (d : ℝ) / (t : ℝ) ^ ((1 : ℝ) / 2))
      | .twoPoint =>
          (fun t : ℕ ↦ ∫ ω, ‖μ t ω - aStar‖ ^ 2 ∂P) =O[atTop]
            (fun t : ℕ ↦ (N : ℝ) ^ 2 * (d : ℝ) ^ 2 / (t : ℝ))) :=
  zerothOrder_convergence_main htraj hgame hsvs hgrowth
    hc2.hasLocallyLipschitzGradPseudoGrad hc ha hs hγ hσ

end AlmostSureAndInProbability

/-! ### Joint Non-Vacuity Instantiation on the Non-Monotone 3-Player Game (Section V) -/

section NonVacuityWitness

/-- Canonical infinite-product standard Gaussian probability measure on trajectories of i.i.d.
innovations in `JointAction 3 1`. -/
noncomputable def threePlayerCanonicalMeasure : Measure (ℕ → JointAction 3 1) :=
  Measure.infinitePi fun _ : ℕ ↦ stdGaussian (JointAction 3 1)

/-- Canonical coordinate filtration generated by the first `t` Gaussian innovations
`ω 0, …, ω (t - 1)` on `ℕ → JointAction 3 1`. -/
noncomputable def threePlayerCanonicalFiltration :
    Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → JointAction 3 1)) where
  seq t := ⨆ k < t,
    MeasurableSpace.comap (fun ω : ℕ → JointAction 3 1 ↦ ω k) inferInstance
  mono' _ _ h := iSup_le fun k ↦ iSup_le fun hk ↦
    le_iSup_of_le k (le_iSup_of_le (lt_of_lt_of_le hk h) le_rfl)
  le' _ := iSup_le fun k ↦ iSup_le fun _ ↦ (measurable_pi_apply k).comap_le

/-- Canonical deterministic state trajectory of Algorithm 1 initialized at `(5, 5, 5)` (outside
`[-1, 2]^3`, witnessing arbitrary infeasible `μ(0)`) on the non-monotone 3-player game driven by
innovations `ω : ℕ → JointAction 3 1`. -/
noncomputable def threePlayerCanonicalState
    (mode : FeedbackMode) (γ σ : ℕ → ℝ) : ℕ → (ℕ → JointAction 3 1) → JointAction 3 1
  | 0, _ => WithLp.toLp 2 (fun _ : Fin 3 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (5 : ℝ)))
  | t + 1, ω =>
      zerothOrderStep threePlayerActionSet
        isCompactConvexGame_threePlayerActionSet.isConvexGame.nonempty
        isCompactConvexGame_threePlayerActionSet.isConvexGame.isClosed
        isCompactConvexGame_threePlayerActionSet.isConvexGame.convex
        threePlayerCost mode (γ t) (σ t) (threePlayerCanonicalState mode γ σ t ω) (ω t)

private lemma threePlayer_zerothOrder_nonvacuity_aux
    {A : Fin 3 → Set (EuclideanSpace ℝ (Fin 1))}
    (hgame : IsCompactConvexGame A threePlayerCost)
    (hsvs : IsStronglyVariationallyStableOn A threePlayerCost (1 / 2) 0)
    (mode : FeedbackMode) :
    let γ : ℕ → ℝ := fun t ↦ if t = 0 then 1 else 2 / (t : ℝ)
    let σ : ℕ → ℝ := match mode with
      | .onePoint => fun t ↦ if t = 0 then 1 else 1 / (t : ℝ) ^ ((1 : ℝ) / 4)
      | .twoPoint => fun t ↦ if t = 0 then 1 else 1 / (t : ℝ) ^ (1 : ℝ)
    ∃ (μ Z ξ : ℕ → (ℕ → JointAction 3 1) → JointAction 3 1),
      IsZerothOrderTraj A hgame.isConvexGame.nonempty hgame.isConvexGame.isClosed
        hgame.isConvexGame.convex threePlayerCost mode γ σ
        threePlayerCanonicalFiltration threePlayerCanonicalMeasure μ Z ξ ∧
      (∀ᵐ ω ∂threePlayerCanonicalMeasure, Tendsto (fun t ↦ μ t ω) atTop (𝓝 0)) ∧
      TendstoInMeasure threePlayerCanonicalMeasure ξ atTop
        (fun _ ↦ (0 : JointAction 3 1)) := by
  intro γ σ
  let μ : ℕ → (ℕ → JointAction 3 1) → JointAction 3 1 := Nat.rec
    (fun _ ↦ WithLp.toLp 2 (fun _ : Fin 3 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (5 : ℝ))))
    (fun k prev ω ↦ zerothOrderStep A hgame.isConvexGame.nonempty hgame.isConvexGame.isClosed
      hgame.isConvexGame.convex threePlayerCost mode (γ k) (σ k) (prev ω) (ω k))
  let Z : ℕ → (ℕ → JointAction 3 1) → JointAction 3 1 := fun t ω ↦ ω t
  let ξ : ℕ → (ℕ → JointAction 3 1) → JointAction 3 1 := fun t ω ↦ μ t ω + σ t • Z t ω
  have hprob : IsProbabilityMeasure threePlayerCanonicalMeasure := by
    dsimp [threePlayerCanonicalMeasure]
    infer_instance
  have h_iindep : iIndep (fun t : ℕ ↦
      MeasurableSpace.comap (fun ω : ℕ → JointAction 3 1 ↦ ω t) inferInstance)
      threePlayerCanonicalMeasure :=
    (iIndepFun_infinitePi (X := fun _ : ℕ ↦ (id : JointAction 3 1 → JointAction 3 1))
      (fun _ ↦ measurable_id)).iIndep
  have htraj : IsZerothOrderTraj A hgame.isConvexGame.nonempty hgame.isConvexGame.isClosed
      hgame.isConvexGame.convex threePlayerCost mode γ σ
      threePlayerCanonicalFiltration threePlayerCanonicalMeasure μ Z ξ := by
    refine ⟨stronglyMeasurable_const, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_,
      fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    · have hle : MeasurableSpace.comap (Z t) inferInstance ≤
          threePlayerCanonicalFiltration (t + 1) :=
        le_iSup_of_le t (le_iSup_of_le (Nat.lt_succ_self t) le_rfl)
      have hZ_self : Measurable[MeasurableSpace.comap (Z t) inferInstance] (Z t) :=
        fun s hs ↦ ⟨s, hs, rfl⟩
      exact (hZ_self.mono hle le_rfl).stronglyMeasurable
    · have hdisj : Disjoint ({t} : Set ℕ) {k : ℕ | k < t} := by
        rw [Set.disjoint_singleton_left]
        exact Nat.lt_irrefl t
      have hind := indep_iSup_of_disjoint
        (fun k ↦ (measurable_pi_apply k).comap_le) h_iindep hdisj
      simp only [iSup_singleton, Set.mem_ofPred_eq] at hind
      exact hind
    · exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ stdGaussian (JointAction 3 1)) t
  have hmain := zerothOrder_convergence_main htraj hgame hsvs
    hasSubGaussianExpGrowth_threePlayerCost
    hasC2PseudoGrad_threePlayerCost.hasLocallyLipschitzGradPseudoGrad
    (c := 2) (a := 1) (s := 1) (by norm_num) zero_lt_one le_rfl
    (fun t ht ↦ by simp [γ, Nat.ne_of_gt ht])
    (by
      cases mode
      · intro t ht; simp [σ, Nat.ne_of_gt ht]
      · intro t ht; simp [σ, Nat.ne_of_gt ht])
  exact ⟨μ, Z, ξ, htraj, hmain.1, hmain.2.1⟩

/-- **Joint intended-domain non-vacuity witness (Section V)**:
for the non-monotone 3-player game (`threePlayerActionSet` `[-1, 2]^3`, `threePlayerCost`) with
unique `(1 / 2)`-strongly variationally stable Nash equilibrium `0`, parameters `c = 2`, `a = 1`,
`s = 1`, and canonical infinite-product standard Gaussian innovations on `ℕ → JointAction 3 1`,
every structural, regularity, and trajectory hypothesis of `zerothOrder_convergence_main` is
simultaneously inhabited in both one-point and two-point feedback modes. -/
theorem threePlayer_zerothOrder_nonvacuity (mode : FeedbackMode) :
    let γ : ℕ → ℝ := fun t ↦ if t = 0 then 1 else 2 / (t : ℝ)
    let σ : ℕ → ℝ := match mode with
      | .onePoint => fun t ↦ if t = 0 then 1 else 1 / (t : ℝ) ^ ((1 : ℝ) / 4)
      | .twoPoint => fun t ↦ if t = 0 then 1 else 1 / (t : ℝ) ^ (1 : ℝ)
    ∃ (μ Z ξ : ℕ → (ℕ → JointAction 3 1) → JointAction 3 1),
      IsZerothOrderTraj threePlayerActionSet
        isCompactConvexGame_threePlayerActionSet.isConvexGame.nonempty
        isCompactConvexGame_threePlayerActionSet.isConvexGame.isClosed
        isCompactConvexGame_threePlayerActionSet.isConvexGame.convex
        threePlayerCost mode γ σ threePlayerCanonicalFiltration threePlayerCanonicalMeasure
        μ Z ξ ∧
      (∀ᵐ ω ∂threePlayerCanonicalMeasure, Tendsto (fun t ↦ μ t ω) atTop (𝓝 0)) ∧
      TendstoInMeasure threePlayerCanonicalMeasure ξ atTop
        (fun _ ↦ (0 : JointAction 3 1)) :=
  threePlayer_zerothOrder_nonvacuity_aux isCompactConvexGame_threePlayerActionSet
    isStronglyVariationallyStableOn_threePlayer_zero mode

/-- **Joint intended-domain non-vacuity witness on `[0, 1]^3` (Section V)**:
for the 3-player game restricted to `threePlayerUnitSet` (`[0, 1]^3`), with unique
`(1 / 2)`-strongly variationally stable Nash equilibrium `0` on the boundary and parameters
`c = 2`, `a = 1`, `s = 1`, every hypothesis of `zerothOrder_convergence_main` is simultaneously
inhabited in both one-point and two-point feedback modes. -/
theorem threePlayerUnit_zerothOrder_nonvacuity (mode : FeedbackMode) :
    let γ : ℕ → ℝ := fun t ↦ if t = 0 then 1 else 2 / (t : ℝ)
    let σ : ℕ → ℝ := match mode with
      | .onePoint => fun t ↦ if t = 0 then 1 else 1 / (t : ℝ) ^ ((1 : ℝ) / 4)
      | .twoPoint => fun t ↦ if t = 0 then 1 else 1 / (t : ℝ) ^ (1 : ℝ)
    ∃ (μ Z ξ : ℕ → (ℕ → JointAction 3 1) → JointAction 3 1),
      IsZerothOrderTraj threePlayerUnitSet
        isCompactConvexGame_threePlayerUnitSet.isConvexGame.nonempty
        isCompactConvexGame_threePlayerUnitSet.isConvexGame.isClosed
        isCompactConvexGame_threePlayerUnitSet.isConvexGame.convex
        threePlayerCost mode γ σ threePlayerCanonicalFiltration threePlayerCanonicalMeasure
        μ Z ξ ∧
      (∀ᵐ ω ∂threePlayerCanonicalMeasure, Tendsto (fun t ↦ μ t ω) atTop (𝓝 0)) ∧
      TendstoInMeasure threePlayerCanonicalMeasure ξ atTop
        (fun _ ↦ (0 : JointAction 3 1)) :=
  threePlayer_zerothOrder_nonvacuity_aux isCompactConvexGame_threePlayerUnitSet
    isStronglyVariationallyStableOn_threePlayerUnit_zero mode

/-- Canonical coordinate filtration generated by coordinates `ω 0, …, ω t`, used when `ω 0`
provides the standard Gaussian initial state `μ(0) ~ 𝒩(0, I)` in Section V. -/
noncomputable def threePlayerGaussianInitFiltration :
    Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → JointAction 3 1)) where
  seq t := ⨆ k ≤ t,
    MeasurableSpace.comap (fun ω : ℕ → JointAction 3 1 ↦ ω k) inferInstance
  mono' _ _ h := iSup_le fun k ↦ iSup_le fun hk ↦
    le_iSup_of_le k (le_iSup_of_le (le_trans hk h) le_rfl)
  le' _ := iSup_le fun k ↦ iSup_le fun _ ↦ (measurable_pi_apply k).comap_le

private lemma threePlayer_zerothOrder_sectionV_literal_aux
    {A : Fin 3 → Set (EuclideanSpace ℝ (Fin 1))}
    (hgame : IsCompactConvexGame A threePlayerCost)
    (hsvs : IsStronglyVariationallyStableOn A threePlayerCost (1 / 2) 0)
    (mode : FeedbackMode) :
    let γ : ℕ → ℝ := fun t ↦ if t = 0 then 1 else 1 / (t : ℝ)
    let σ : ℕ → ℝ := match mode with
      | .onePoint => fun t ↦ if t = 0 then 1 else 1 / (t : ℝ) ^ ((1 : ℝ) / 4)
      | .twoPoint => fun t ↦ if t = 0 then 1 else 1 / (t : ℝ) ^ (1 : ℝ)
    ∃ (μ Z ξ : ℕ → (ℕ → JointAction 3 1) → JointAction 3 1),
      IsZerothOrderTraj A hgame.isConvexGame.nonempty hgame.isConvexGame.isClosed
        hgame.isConvexGame.convex threePlayerCost mode γ σ
        threePlayerGaussianInitFiltration threePlayerCanonicalMeasure μ Z ξ ∧
      threePlayerCanonicalMeasure.map (μ 0) = stdGaussian (JointAction 3 1) ∧
      (∀ᵐ ω ∂threePlayerCanonicalMeasure, Tendsto (fun t ↦ μ t ω) atTop (𝓝 0)) ∧
      TendstoInMeasure threePlayerCanonicalMeasure ξ atTop (fun _ ↦ (0 : JointAction 3 1)) ∧
      (match mode with
        | .onePoint =>
            (fun t : ℕ ↦ ∫ ω, ‖μ t ω - 0‖ ^ 2 ∂threePlayerCanonicalMeasure) =O[atTop]
              (fun t : ℕ ↦ (3 : ℝ) * (1 : ℝ) / (t : ℝ) ^ ((1 : ℝ) / 2))
        | .twoPoint =>
            (fun t : ℕ ↦ ∫ ω, ‖μ t ω - 0‖ ^ 2 ∂threePlayerCanonicalMeasure) =O[atTop]
              (fun t : ℕ ↦ (3 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * Real.log (t : ℝ) / (t : ℝ))) := by
  intro γ σ
  let μ : ℕ → (ℕ → JointAction 3 1) → JointAction 3 1 := Nat.rec
    (fun ω ↦ ω 0)
    (fun k prev ω ↦ zerothOrderStep A hgame.isConvexGame.nonempty hgame.isConvexGame.isClosed
      hgame.isConvexGame.convex threePlayerCost mode (γ k) (σ k) (prev ω) (ω (k + 1)))
  let Z : ℕ → (ℕ → JointAction 3 1) → JointAction 3 1 := fun t ω ↦ ω (t + 1)
  let ξ : ℕ → (ℕ → JointAction 3 1) → JointAction 3 1 := fun t ω ↦ μ t ω + σ t • Z t ω
  have hprob : IsProbabilityMeasure threePlayerCanonicalMeasure := by
    dsimp [threePlayerCanonicalMeasure]
    infer_instance
  have h_iindep : iIndep (fun t : ℕ ↦
      MeasurableSpace.comap (fun ω : ℕ → JointAction 3 1 ↦ ω t) inferInstance)
      threePlayerCanonicalMeasure :=
    (iIndepFun_infinitePi (X := fun _ : ℕ ↦ (id : JointAction 3 1 → JointAction 3 1))
      (fun _ ↦ measurable_id)).iIndep
  have htraj : IsZerothOrderTraj A hgame.isConvexGame.nonempty hgame.isConvexGame.isClosed
      hgame.isConvexGame.convex threePlayerCost mode γ σ
      threePlayerGaussianInitFiltration threePlayerCanonicalMeasure μ Z ξ := by
    refine ⟨?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    · have hle : MeasurableSpace.comap (fun ω : ℕ → JointAction 3 1 ↦ ω 0) inferInstance ≤
          threePlayerGaussianInitFiltration 0 :=
        le_iSup_of_le 0 (le_iSup_of_le le_rfl le_rfl)
      have h0_self : Measurable[MeasurableSpace.comap
          (fun ω : ℕ → JointAction 3 1 ↦ ω 0) inferInstance]
          (fun ω : ℕ → JointAction 3 1 ↦ ω 0) :=
        fun s hs ↦ ⟨s, hs, rfl⟩
      exact (h0_self.mono hle le_rfl).stronglyMeasurable
    · have hle : MeasurableSpace.comap (Z t) inferInstance ≤
          threePlayerGaussianInitFiltration (t + 1) :=
        le_iSup_of_le (t + 1) (le_iSup_of_le le_rfl le_rfl)
      have hZ_self : Measurable[MeasurableSpace.comap (Z t) inferInstance] (Z t) :=
        fun s hs ↦ ⟨s, hs, rfl⟩
      exact (hZ_self.mono hle le_rfl).stronglyMeasurable
    · have hdisj : Disjoint ({t + 1} : Set ℕ) {k : ℕ | k ≤ t} := by
        rw [Set.disjoint_singleton_left]
        exact Nat.not_succ_le_self t
      have hind := indep_iSup_of_disjoint
        (fun k ↦ (measurable_pi_apply k).comap_le) h_iindep hdisj
      simp only [iSup_singleton, Set.mem_ofPred_eq] at hind
      exact hind
    · exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ stdGaussian (JointAction 3 1)) (t + 1)
  have hμ0_law : threePlayerCanonicalMeasure.map (μ 0) = stdGaussian (JointAction 3 1) :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ stdGaussian (JointAction 3 1)) 0
  have hlip : HasLocallyLipschitzGradPseudoGrad threePlayerCost :=
    hasC2PseudoGrad_threePlayerCost.hasLocallyLipschitzGradPseudoGrad
  have hγ_spec : ∀ t ≥ 1, γ t = (1 : ℝ) / (t : ℝ) := fun t ht ↦ by simp [γ, Nat.ne_of_gt ht]
  have hae : ∀ᵐ ω ∂threePlayerCanonicalMeasure, Tendsto (fun t ↦ μ t ω) atTop (𝓝 0) := by
    refine ae_tendsto_zerothOrderIter_of_pos htraj hgame hsvs
      hasSubGaussianExpGrowth_threePlayerCost hlip zero_lt_one zero_lt_one le_rfl hγ_spec ?_
    cases mode
    · intro t ht; simp [σ, Nat.ne_of_gt ht]
    · intro t ht; simp [σ, Nat.ne_of_gt ht]
  have hprob_conv : TendstoInMeasure threePlayerCanonicalMeasure ξ atTop
      (fun _ ↦ (0 : JointAction 3 1)) := by
    refine tendstoInMeasure_zerothOrderQuery_of_pos htraj hgame hsvs
      hasSubGaussianExpGrowth_threePlayerCost hlip zero_lt_one zero_lt_one le_rfl hγ_spec ?_
    cases mode
    · intro t ht; simp [σ, Nat.ne_of_gt ht]
    · intro t ht; simp [σ, Nat.ne_of_gt ht]
  refine ⟨μ, Z, ξ, htraj, hμ0_law, hae, hprob_conv, ?_⟩
  cases mode
  · simpa using (zerothOrder_l2_rate_onePoint_of_lt htraj hgame hsvs
      hasSubGaussianExpGrowth_threePlayerCost hlip (c := 1) (a := 1)
      (by norm_num) zero_lt_one hγ_spec (fun t ht ↦ by simp [σ, Nat.ne_of_gt ht])).2
  · simpa using (zerothOrder_l2_rate_twoPoint_eq htraj hgame hsvs
      hasSubGaussianExpGrowth_threePlayerCost hlip (c := 1) (a := 1) (s := 1)
      (by norm_num) zero_lt_one le_rfl hγ_spec (fun t ht ↦ by simp [σ, Nat.ne_of_gt ht])).2

/-- **Section V literal simulation parameters (`c = 1, a = 1, s = 1`, `μ(0) ~ 𝒩(0, I)`)**:
for both `[-1, 2]^3` (`threePlayerActionSet`) and `[0, 1]^3` (`threePlayerUnitSet`), under the
literal Section V parameters (`γ_t = 1/t`, `σ_t = 1/t^{1/4}` for one-point and `σ_t = 1/t` for
two-point) and standard Gaussian initial state `μ(0)`, the iterates converge almost surely to `0`,
the query points converge in probability to `0`, one-point feedback achieves the `O(1/t^{1/2})`
mean-square rate (`2 ν c = 1 > 1/2`), and two-point feedback achieves Chung's critical
`O(ln t / t)` mean-square bound (`2 ν c = 1 = p`). -/
theorem threePlayer_zerothOrder_sectionV_literal
    (useUnit : Bool) (mode : FeedbackMode) :
    let A := if useUnit then threePlayerUnitSet else threePlayerActionSet
    let hgame : IsCompactConvexGame A threePlayerCost := by
      cases useUnit
      · exact isCompactConvexGame_threePlayerActionSet
      · exact isCompactConvexGame_threePlayerUnitSet
    let γ : ℕ → ℝ := fun t ↦ if t = 0 then 1 else 1 / (t : ℝ)
    let σ : ℕ → ℝ := match mode with
      | .onePoint => fun t ↦ if t = 0 then 1 else 1 / (t : ℝ) ^ ((1 : ℝ) / 4)
      | .twoPoint => fun t ↦ if t = 0 then 1 else 1 / (t : ℝ) ^ (1 : ℝ)
    ∃ (μ Z ξ : ℕ → (ℕ → JointAction 3 1) → JointAction 3 1),
      IsZerothOrderTraj A hgame.isConvexGame.nonempty hgame.isConvexGame.isClosed
        hgame.isConvexGame.convex threePlayerCost mode γ σ
        threePlayerGaussianInitFiltration threePlayerCanonicalMeasure μ Z ξ ∧
      threePlayerCanonicalMeasure.map (μ 0) = stdGaussian (JointAction 3 1) ∧
      (∀ᵐ ω ∂threePlayerCanonicalMeasure, Tendsto (fun t ↦ μ t ω) atTop (𝓝 0)) ∧
      TendstoInMeasure threePlayerCanonicalMeasure ξ atTop (fun _ ↦ (0 : JointAction 3 1)) ∧
      (match mode with
        | .onePoint =>
            (fun t : ℕ ↦ ∫ ω, ‖μ t ω - 0‖ ^ 2 ∂threePlayerCanonicalMeasure) =O[atTop]
              (fun t : ℕ ↦ (3 : ℝ) * (1 : ℝ) / (t : ℝ) ^ ((1 : ℝ) / 2))
        | .twoPoint =>
            (fun t : ℕ ↦ ∫ ω, ‖μ t ω - 0‖ ^ 2 ∂threePlayerCanonicalMeasure) =O[atTop]
              (fun t : ℕ ↦ (3 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * Real.log (t : ℝ) / (t : ℝ))) := by
  cases useUnit
  · exact threePlayer_zerothOrder_sectionV_literal_aux isCompactConvexGame_threePlayerActionSet
      isStronglyVariationallyStableOn_threePlayer_zero mode
  · exact threePlayer_zerothOrder_sectionV_literal_aux isCompactConvexGame_threePlayerUnitSet
      isStronglyVariationallyStableOn_threePlayerUnit_zero mode

end NonVacuityWitness

end Papers.arxiv_2304_02355
