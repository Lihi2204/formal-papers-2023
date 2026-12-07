module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Barret, Niccolò Torri,
   "Hydrodynamic limit of the Schelling model with spontaneous Glauber and Kawasaki dynamics",
   arXiv:2302.09866v4, https://arxiv.org/abs/2302.09866, DOI: https://doi.org/10.1214/24-ejp1078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09866.DiscretePDELimit
public import Papers.arxiv_2302_09866.EntropyMethod
public import Papers.arxiv_2302_09866.LimitPDEUniqueness

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Main Hydrodynamic Limit of the Schelling–Glauber–Kawasaki Particle System

Formalizes Section 3 (Theorem 3.1 `\label{thm:convergence}`, `\label{eq:conv_emp_meas}`, and
Remark 3.2) and Section 7.2 of Florent Barret and Niccolò Torri (`arXiv:2302.09866v4`) under
standard Lean axioms:

1. **Main hydrodynamic limit (`schelling_hydrodynamic_limit`, `\label{thm:convergence}`,
   `\label{eq:conv_emp_meas}`)**: in every spatial dimension $d \ge 1$, under the scaling and
   initial-profile assumptions together with $u_0 \in C^1(\mathbb{T}^d)$ having Lipschitz gradient
   and non-vanishing gradient on the threshold level sets $\{u_0 = \min(T, 1 - T)\}$ and
   $\{u_0 = 1 - \min(T, 1 - T)\}$, there exist $\tau > 0$ and a unique density mild solution $u$ of
   $\partial_t u = 2\alpha \Delta u + \beta(1 - 2u) + g_\infty(u)$ on $[0, \tau] \times
   \mathbb{T}^d$, and the rescaled empirical measure $\pi^N$ converges in probability (in both
   `Measure.real` and `ENNReal`, as well as in expectation) to $u(t, x)\,\mathrm{d}x$ for all
   $t \in [0, \tau]$. Also provides the one-dimensional `IsNegHalfLine` specialization
   `schelling_hydrodynamic_limit_dim1_isNegHalfLine`.
2. **Subsequential hydrodynamic limit without uniqueness (`schelling_hydrodynamic_limit_subseq`,
   `exists_isGlobalLimitDensityMildSolution_eq_of_empMeasure_tendsto`, Remark 3.2)**: without any
   $C^1$, Lipschitz-gradient, or level-set regularity assumptions on $u_0$, every subsequence admits
   a further subsequence along which $\pi^N$ converges in probability and expectation on $[0, \tau]$
   to a global subdifferential density mild solution $u_\infty$, and every weak-in-probability
   accumulation functional agrees on $[0, \tau]$ with such a global mild solution.
3. **Finite-$K$ hydrodynamic limit companion (`schelling_hydrodynamic_limit_const_card`)**: when
   $|\mathcal{V}_N| = K > 0$ eventually instead of $|\mathcal{V}_N| \to \infty$, $\pi^N$ converges
   in probability and expectation on $[0, \tau]$ to the smooth $g_K$-reaction-diffusion mild
   solution `schellingApproxDensitySol K T α β u₀Lim` without level-set regularity hypotheses.
4. **Joint intended-domain threshold-crossing witness across all dimensions $d \ge 1$
   (`exists_hydrodynamicLimit_threshold_crossing_witness`)**: constructs an explicit smooth
   ($C^\infty$), non-constant initial profile $u_0(x) = \frac{1}{2} + \frac{1}{4}\sin(2\pi x_0)$
   with $T = \frac{3}{8}$, $\alpha = \beta = 1$, neighbourhood sets $\mathcal{V}_N$ (`V 1 = ∅`,
   `0 ∉ V N`, `IsLogBoundedRadius 1 V`, `(V N).card → ∞`), discrete profiles $u_0^N$, and initial
   laws $\mu_0^N$ that simultaneously cross both threshold levels $\frac{3}{8}$ and $\frac{5}{8}$
   non-vacuously and satisfy all hypotheses and conclusions of `schelling_hydrodynamic_limit`.

## Main declarations

- `schelling_hydrodynamic_limit`: hydrodynamic limit in probability and expectation on $[0, \tau]$
  for all dimensions $d \ge 1$.
- `schelling_hydrodynamic_limit_dim1_isNegHalfLine`: $d = 1$ specialization under `IsNegHalfLine`.
- `schelling_hydrodynamic_limit_subseq`: subsequential hydrodynamic limit without uniqueness
  assumptions on $u_0$.
- `exists_isGlobalLimitDensityMildSolution_eq_of_empMeasure_tendsto`: identification of any
  subsequential empirical-measure limit in probability on $[0, \tau]$ with a global mild solution.
- `schelling_hydrodynamic_limit_const_card`: finite-$K$ companion hydrodynamic limit when
  `(V N).card = K` eventually (`0 < K`).
- `exists_hydrodynamicLimit_threshold_crossing_witness`: explicit $C^\infty$ threshold-crossing
  witness in every dimension $d \ge 1$.

## Source correspondence

Corresponds to `schelling_fin1_arxiv_fev2023_v2.tex`:
- Section 3, Theorem 3.1 (`\label{thm:convergence}`, `\label{eq:hydrlimit}`,
  `\label{eq:conv_emp_meas}`, lines 408–427) and Section 7.2 (lines 2326–2330):
  `schelling_hydrodynamic_limit`, `schelling_hydrodynamic_limit_dim1_isNegHalfLine`,
  `schelling_hydrodynamic_limit_const_card`,
  `exists_hydrodynamicLimit_threshold_crossing_witness`.
- Section 3, Remark 3.2 (lines 428–431): `schelling_hydrodynamic_limit_subseq`,
  `exists_isGlobalLimitDensityMildSolution_eq_of_empMeasure_tendsto`.

## Formalization notes

1. **Growing neighbourhood cardinality $|\mathcal{V}_N| \to \infty$ (`README.md#formalization-notes`
   §12)**:
   convergence to the discontinuous threshold PDE with drift $g_\infty$ requires
   `Tendsto (fun N : ℕ+ ↦ (V N).card) atTop atTop`; when `(V N).card = K > 0` eventually, the
   empirical measure instead converges to `schellingApproxDensitySol K T α β u₀Lim`
   (`schelling_hydrodynamic_limit_const_card`).
2. **Removal of `IsNegHalfLine` in dimension $d = 1$ (`README.md#formalization-notes` §10)**: thanks
   to the shifted
   lattice-flow bound in `CurrentBounds`, `schelling_hydrodynamic_limit` requires only `0 ∉ V N` in
   every dimension $d \ge 1$ rather than `IsNegHalfLine` in $d = 1$, while every `IsNegHalfLine`
   family automatically satisfies `0 ∉ V N` (`zero_notMem_of_isNegHalfLine`,
   `schelling_hydrodynamic_limit_dim1_isNegHalfLine`).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_09866

open Filter Function MeasureTheory Metric ProbabilityTheory Real Set Topology WithLp
open scoped BigOperators ContDiff ENNReal NNReal

/-! ### 1. Probability and Expectation Convergence Glue Lemmas -/

private lemma eventually_nonempty_of_card_atTop {d : ℕ}
    {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)}
    (hK : Tendsto (fun N : ℕ+ ↦ (V N).card) atTop atTop) :
    ∀ᶠ N : ℕ+ in atTop, (V N).Nonempty :=
  (Filter.tendsto_atTop.mp hK 1).mono fun _ hN ↦
    Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)

private lemma strictMono_pnat_atTop {φ : ℕ → ℕ+} (hφ : StrictMono φ) :
    Tendsto φ atTop atTop := by
  have hge (n : ℕ) : n ≤ (φ n : ℕ) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.succ_le_of_lt (ih.trans_lt (hφ (Nat.lt_succ_self k)))
  exact Filter.tendsto_atTop.mpr fun a ↦
    eventually_atTop.mpr ⟨(a : ℕ), fun n hn ↦ show (a : ℕ) ≤ (φ n : ℕ) from hn.trans (hge n)⟩

private lemma mem_Icc_zero_one_of_margin {d : ℕ} {ε_m : ℝ}
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ} (hu₀ : HasUniformDensityMargin ε_m u₀)
    (N : ℕ+) (i : Fin d → ZMod N) : u₀ N i ∈ Icc 0 1 := by
  have hε := hu₀.1
  have hm := hu₀.2 N i
  exact ⟨by linarith [hm.1], by linarith [hm.2]⟩

private lemma abs_integral_schellingEmpMeasure_le {d N : ℕ} [NeZero N]
    {ϕ : UnitAddTorus (Fin d) → ℝ} (hϕ : Continuous ϕ) (η : (Fin d → ZMod N) → Bool) :
    |∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d)))| ≤
      ‖(⟨ϕ, hϕ⟩ : C(UnitAddTorus (Fin d), ℝ))‖ := by
  set M : ℝ := ‖(⟨ϕ, hϕ⟩ : C(UnitAddTorus (Fin d), ℝ))‖
  have hM_nn : 0 ≤ M := norm_nonneg _
  have hN_pos : (0 : ℝ) < (N : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) d
  rw [integral_schellingEmpMeasure η hϕ, abs_mul, abs_of_pos (inv_pos.mpr hN_pos),
    inv_mul_le_iff₀ hN_pos]
  calc |∑ i : Fin d → ZMod N, (if η i then (1 : ℝ) else 0) * ϕ (torusEmbed i)|
      ≤ ∑ i : Fin d → ZMod N, |(if η i then (1 : ℝ) else 0) * ϕ (torusEmbed i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d → ZMod N, M := Finset.sum_le_sum fun i _ ↦ by
        have hb : |ϕ (torusEmbed i)| ≤ M := (ContinuousMap.mk ϕ hϕ).norm_coe_le_norm _
        split_ifs <;> simp [hb, hM_nn]
    _ = (N : ℝ) ^ d * M := by
        simp [Finset.sum_const, Fintype.card_pi, ZMod.card, nsmul_eq_mul]

private lemma tendsto_integral_empMeasure_of_prob {ι : Type*} {l : Filter ι} {d : ℕ}
    {idx : ι → ℕ+} {T α β t : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (ht : 0 ≤ t)
    {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)}
    {μ₀ : ∀ N : ℕ+, Measure ((Fin d → ZMod N) → Bool)} [∀ N, IsProbabilityMeasure (μ₀ N)]
    {ϕ : UnitAddTorus (Fin d) → ℝ} (hϕ : Continuous ϕ) {L : ℝ}
    (hprob : ∀ {ε : ℝ}, 0 < ε → Tendsto
      (fun k : ι ↦ (schellingLaw (V (idx k)) T α β (μ₀ (idx k)) t).real {η | ε <
        |(∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d)))) - L|})
      l (𝓝 0)) :
    Tendsto (fun k : ι ↦ ∫ η,
      (∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d))))
        ∂schellingLaw (V (idx k)) T α β (μ₀ (idx k)) t) l (𝓝 L) := by
  set M : ℝ := ‖(⟨ϕ, hϕ⟩ : C(UnitAddTorus (Fin d), ℝ))‖
  set B : ℝ := M + |L| + 1
  have hB_pos : 0 < B := by positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlim := (Metric.tendsto_nhds.mp (hprob (half_pos hε))) (ε / (2 * B)) (by positivity)
  filter_upwards [hlim] with k hk
  let N : ℕ+ := idx k
  let μ : Measure ((Fin d → ZMod N) → Bool) := schellingLaw (V N) T α β (μ₀ N) t
  have hprob_μ : IsProbabilityMeasure μ := isProbabilityMeasure_schellingLaw (V N) T hα hβ ht
  let X : ((Fin d → ZMod N) → Bool) → ℝ :=
    fun η ↦ ∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d)))
  let S : Set ((Fin d → ZMod N) → Bool) := {η | ε / 2 < |X η - L|}
  have hX_int : Integrable X μ := Integrable.of_finite
  have hsub_eq : (∫ η, X η ∂μ) - L = ∫ η, (X η - L) ∂μ := by
    rw [integral_sub hX_int (integrable_const L), integral_const, probReal_univ, one_smul]
  have hpt (η : (Fin d → ZMod N) → Bool) :
      |X η - L| ≤ ε / 2 + B * S.indicator (1 : ((Fin d → ZMod N) → Bool) → ℝ) η := by
    by_cases hη : η ∈ S
    · have hX_bd : |X η - L| ≤ B := (abs_sub _ _).trans (by
        have h1 := abs_integral_schellingEmpMeasure_le (N := N) hϕ η
        dsimp only [M, B] at h1 ⊢; linarith)
      simp only [Set.indicator_of_mem hη, Pi.one_apply, mul_one]; linarith
    · have hle : |X η - L| ≤ ε / 2 := not_lt.mp hη
      simp only [Set.indicator_of_notMem hη, mul_zero, add_zero]; exact hle
  have hint_ind : Integrable (fun η ↦ B * S.indicator (1 : ((Fin d → ZMod N) → Bool) → ℝ) η) μ :=
    Integrable.of_finite
  have hint_dom :
      Integrable (fun η ↦ ε / 2 + B * S.indicator (1 : ((Fin d → ZMod N) → Bool) → ℝ) η) μ :=
    (integrable_const (ε / 2)).add hint_ind
  have habs_le : |(∫ η, X η ∂μ) - L| ≤ ε / 2 + B * μ.real S := by
    rw [hsub_eq, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hint_dom (ae_of_all _ fun η ↦ ?_)).trans ?_
    · rw [Real.norm_eq_abs]; exact hpt η
    · rw [integral_add (integrable_const _) hint_ind, integral_const, probReal_univ, one_smul,
        integral_const_mul, integral_indicator_one MeasurableSet.of_discrete]
  have hμS_lt : μ.real S < ε / (2 * B) := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hk; exact hk
  have hBμS : B * μ.real S < ε / 2 :=
    (mul_lt_mul_of_pos_left hμS_lt hB_pos).trans_eq (by field_simp [hB_pos.ne'])
  rw [Real.dist_eq]; linarith

private lemma tendsto_empMeasure_of_discreteProfile_tendsto {ι : Type*} {l : Filter ι} {d : ℕ}
    {idx : ι → ℕ+} {T α β t : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (ht : 0 ≤ t)
    {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)}
    {μ₀ : ∀ N : ℕ+, Measure ((Fin d → ZMod N) → Bool)} [∀ N, IsProbabilityMeasure (μ₀ N)]
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ}
    {ϕ : UnitAddTorus (Fin d) → ℝ} (hϕ : Continuous ϕ) {L : ℝ}
    (hemp : ∀ {δ : ℝ}, 0 < δ → Tendsto
      (fun k : ι ↦ (schellingLaw (V (idx k)) T α β (μ₀ (idx k)) t).real {η | δ <
        |(∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d)))) -
          (∫ x, ϕ x ∂(discreteProfileMeasure
            (schellingDiscreteSol (V (idx k)) T α β (u₀ (idx k)) t) :
              Measure (UnitAddTorus (Fin d))))|}) l (𝓝 0))
    (hprof : Tendsto
      (fun k : ι ↦ ∫ x, ϕ x ∂(discreteProfileMeasure
        (schellingDiscreteSol (V (idx k)) T α β (u₀ (idx k)) t) :
          Measure (UnitAddTorus (Fin d)))) l (𝓝 L)) :
    (∀ {ε : ℝ}, 0 < ε → Tendsto
      (fun k : ι ↦ (schellingLaw (V (idx k)) T α β (μ₀ (idx k)) t).real {η | ε <
        |(∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d)))) - L|})
      l (𝓝 0)) ∧
    (∀ {ε : ℝ}, 0 < ε → Tendsto
      (fun k : ι ↦ schellingLaw (V (idx k)) T α β (μ₀ (idx k)) t {η | ε <
        |(∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d)))) - L|})
      l (𝓝 0)) ∧
    Tendsto (fun k : ι ↦ ∫ η,
      (∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d))))
        ∂schellingLaw (V (idx k)) T α β (μ₀ (idx k)) t) l (𝓝 L) := by
  have hreal : ∀ {ε : ℝ}, 0 < ε → Tendsto
      (fun k : ι ↦ (schellingLaw (V (idx k)) T α β (μ₀ (idx k)) t).real {η | ε <
        |(∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d)))) - L|})
      l (𝓝 0) := by
    intro ε hε
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (hemp (half_pos hε))
    filter_upwards [(Metric.tendsto_nhds.mp hprof) (ε / 2) (half_pos hε)] with k hk
    have hprob_μ : IsProbabilityMeasure (schellingLaw (V (idx k)) T α β (μ₀ (idx k)) t) :=
      isProbabilityMeasure_schellingLaw _ T hα hβ ht
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun η hη ↦ ?_)
    rw [Real.dist_eq] at hk
    have htri := abs_sub_le
      (∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d))))
      (∫ x, ϕ x ∂(discreteProfileMeasure
        (schellingDiscreteSol (V (idx k)) T α β (u₀ (idx k)) t) :
          Measure (UnitAddTorus (Fin d))))
      L
    change ε < _ at hη; change ε / 2 < _; linarith
  refine ⟨hreal, fun {ε} hε ↦ ?_, tendsto_integral_empMeasure_of_prob hα hβ ht hϕ hreal⟩
  have hofReal := (ENNReal.continuous_ofReal.tendsto 0).comp (hreal hε)
  rw [ENNReal.ofReal_zero] at hofReal
  refine hofReal.congr fun k ↦ ?_
  have : IsProbabilityMeasure (schellingLaw (V (idx k)) T α β (μ₀ (idx k)) t) :=
    isProbabilityMeasure_schellingLaw _ T hα hβ ht
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

/-! ### 2. Main Hydrodynamic Limit in Probability and Expectation -/

/-- **Main hydrodynamic limit**: in every dimension $d \ge 1$, under logarithmic radius growth,
growing neighbourhood cardinality $|\mathcal{V}_N| \to \infty$, $0 \notin \mathcal{V}_N$, uniform
strict interior density margin, $O(1/N)$ discrete initial gradient, sub-volume initial relative
entropy, uniform multilinear convergence $\tilde{u}_0^N \to u_0$, $u_0 \in C^1(\mathbb{T}^d)$ with
Lipschitz gradient, and non-vanishing gradient on the threshold level sets $\{u_0 = p_0(T)\}$ and
$\{u_0 = 1 - p_0(T)\}$, there exist a positive time horizon $\tau > 0$ and a unique density mild
solution $u$ of $\partial_t u = 2\alpha \Delta u + \beta(1 - 2u) + g_\infty(u)$ on
$[0, \tau] \times \mathbb{T}^d$ toward which the empirical measure $\pi^N$ converges in probability
(in both `Measure.real` and `ENNReal`) and in expectation for every $t \in [0, \tau]$. -/
theorem schelling_hydrodynamic_limit {d : ℕ} [NeZero d] {T α β δ_rad ε_m C₀ : ℝ}
    (hT : T ∈ Icc 0 1) (hα : 0 < α) (hβ : 0 < β)
    {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)}
    (h0 : ∀ N : ℕ+, (0 : Fin d → ZMod N) ∉ V N)
    (hV_rad : IsLogBoundedRadius δ_rad V)
    (hK : Tendsto (fun N : ℕ+ ↦ (V N).card) atTop atTop)
    {μ₀ : ∀ N : ℕ+, Measure ((Fin d → ZMod N) → Bool)} [∀ N, IsProbabilityMeasure (μ₀ N)]
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ} {u₀Lim : UnitAddTorus (Fin d) → ℝ}
    (hu₀_margin : HasUniformDensityMargin ε_m u₀)
    (hu₀_grad : HasUniformDiscreteGradBound C₀ u₀)
    (hinit_ent : HasSubvolumeInitEntropy μ₀ u₀)
    (hu₀_init : TendstoDiscreteInit u₀ u₀Lim)
    (hu₀_c1 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin d) ↦ u₀Lim (torusProj z)))
    {L' : ℝ≥0} (hL' : LipschitzWith L'
      (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ u₀Lim (torusProj z))))
    (hreg_min : IsRegularAtLevel (thresholdMin T) u₀Lim)
    (hreg_max : IsRegularAtLevel (1 - thresholdMin T) u₀Lim) :
    ∃ (τ : ℝ) (u : ℝ → UnitAddTorus (Fin d) → ℝ), 0 < τ ∧
      IsLimitDensityMildSolution T α β τ u₀Lim u ∧
      IsGlobalLimitDensityMildSolution T α β u₀Lim u ∧
      (∀ x, u 0 x = u₀Lim x) ∧
      (∀ t ∈ Icc 0 τ, ∀ x, u t x ∈ Icc 0 1) ∧
      ContinuousOn (Function.uncurry u) (Icc 0 τ ×ˢ univ) ∧
      (∀ t ∈ Icc 0 τ, ∀ x,
        u t x = torusDuhamel (2 * β) (4 * α) u₀Lim
          (fun s y ↦ β + schellingGInf T (u s y)) t x) ∧
      (∀ {u' : ℝ → UnitAddTorus (Fin d) → ℝ},
        IsLimitDensityMildSolution T α β τ u₀Lim u' →
        ∀ t ∈ Icc 0 τ, ∀ x, u' t x = u t x) ∧
      (∀ {ϕ : UnitAddTorus (Fin d) → ℝ}, Continuous ϕ →
        ∀ {ε : ℝ}, 0 < ε → ∀ t ∈ Icc 0 τ,
        Tendsto (fun N : ℕ+ ↦ (schellingLaw (V N) T α β (μ₀ N) t).real {η | ε <
          |(∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d)))) -
            (∫ x, ϕ x * u t x)|}) atTop (𝓝 0)) ∧
      (∀ {ϕ : UnitAddTorus (Fin d) → ℝ}, Continuous ϕ →
        ∀ {ε : ℝ}, 0 < ε → ∀ t ∈ Icc 0 τ,
        Tendsto (fun N : ℕ+ ↦ schellingLaw (V N) T α β (μ₀ N) t {η | ε <
          |(∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d)))) -
            (∫ x, ϕ x * u t x)|}) atTop (𝓝 0)) ∧
      (∀ {ϕ : UnitAddTorus (Fin d) → ℝ}, Continuous ϕ → ∀ t ∈ Icc 0 τ,
        Tendsto (fun N : ℕ+ ↦ ∫ η,
          (∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d))))
            ∂schellingLaw (V N) T α β (μ₀ N) t) atTop (𝓝 (∫ x, ϕ x * u t x))) := by
  have hu₀_01 : ∀ (N : ℕ+) (i : Fin d → ZMod N), u₀ N i ∈ Icc 0 1 :=
    mem_Icc_zero_one_of_margin hu₀_margin
  have hu₀Lim_b : ∀ x, u₀Lim x ∈ Icc 0 1 := hu₀_init.mem_Icc hu₀_01
  have hV_ne : ∀ᶠ N : ℕ+ in atTop, (V N).Nonempty := eventually_nonempty_of_card_atTop hK
  obtain ⟨τ₀, u, hτ₀, hu_glob, hu_zero, hu_Icc, hu_cont, hloc⟩ :=
    exists_local_unique_isLimitDensityMildSolution hT hα hβ.le hu₀Lim_b hu₀_c1 hL'
      hreg_min hreg_max
  obtain ⟨τ₁, hτ₁, hemp⟩ :=
    exists_horizon_tendsto_schellingEmpMeasure_sub_discreteProfileMeasure hα hβ h0 hV_ne
      hV_rad hu₀_margin hu₀_grad hinit_ent
  set τ : ℝ := min τ₀ τ₁
  have hτ_pos : 0 < τ := lt_min hτ₀ hτ₁
  obtain ⟨hu_duh, -, huniq⟩ := hloc ⟨hτ_pos, min_le_left _ _⟩
  have hu_sol : IsLimitDensityMildSolution T α β τ u₀Lim u := hu_glob τ hτ_pos
  have hglue {ϕ : UnitAddTorus (Fin d) → ℝ} (hϕ : Continuous ϕ) {t : ℝ} (ht : t ∈ Icc 0 τ) :=
    tendsto_empMeasure_of_discreteProfile_tendsto (idx := id) hα.le hβ.le ht.1 hϕ
      (fun {δ} hδ ↦ hemp T hϕ hδ t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩)
      (tendsto_integral_discreteProfileMeasure_schellingDiscreteSol_of_unique hT hα hβ.le
        hV_rad hK hu₀_01 hu₀_grad.tendsto_discreteGradSup hu₀_init hu_sol huniq ht ⟨ϕ, hϕ⟩)
  exact ⟨τ, u, hτ_pos, hu_sol, hu_glob, hu_zero,
    fun t ht x ↦ hu_Icc t ht.1 x,
    hu_cont.mono (Set.prod_mono (fun _ ht ↦ ht.1) Subset.rfl),
    hu_duh, huniq,
    fun {ϕ} hϕ {ε} hε t ht ↦ (hglue hϕ ht).1 hε,
    fun {ϕ} hϕ {ε} hε t ht ↦ (hglue hϕ ht).2.1 hε,
    fun {ϕ} hϕ t ht ↦ (hglue hϕ ht).2.2⟩

/-- One-dimensional specialization of `schelling_hydrodynamic_limit` replacing $0 \notin
\mathcal{V}_N$ with the negative half-line condition `IsNegHalfLine (V N)`. -/
theorem schelling_hydrodynamic_limit_dim1_isNegHalfLine {T α β δ_rad ε_m C₀ : ℝ}
    (hT : T ∈ Icc 0 1) (hα : 0 < α) (hβ : 0 < β)
    {V : ∀ N : ℕ+, Finset (Fin 1 → ZMod N)}
    (hneg : ∀ N : ℕ+, IsNegHalfLine (V N))
    (hV_rad : IsLogBoundedRadius δ_rad V)
    (hK : Tendsto (fun N : ℕ+ ↦ (V N).card) atTop atTop)
    {μ₀ : ∀ N : ℕ+, Measure ((Fin 1 → ZMod N) → Bool)} [∀ N, IsProbabilityMeasure (μ₀ N)]
    {u₀ : ∀ N : ℕ+, (Fin 1 → ZMod N) → ℝ} {u₀Lim : UnitAddTorus (Fin 1) → ℝ}
    (hu₀_margin : HasUniformDensityMargin ε_m u₀)
    (hu₀_grad : HasUniformDiscreteGradBound C₀ u₀)
    (hinit_ent : HasSubvolumeInitEntropy μ₀ u₀)
    (hu₀_init : TendstoDiscreteInit u₀ u₀Lim)
    (hu₀_c1 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 1) ↦ u₀Lim (torusProj z)))
    {L' : ℝ≥0} (hL' : LipschitzWith L'
      (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ u₀Lim (torusProj z))))
    (hreg_min : IsRegularAtLevel (thresholdMin T) u₀Lim)
    (hreg_max : IsRegularAtLevel (1 - thresholdMin T) u₀Lim) :
    ∃ (τ : ℝ) (u : ℝ → UnitAddTorus (Fin 1) → ℝ), 0 < τ ∧
      IsLimitDensityMildSolution T α β τ u₀Lim u ∧
      IsGlobalLimitDensityMildSolution T α β u₀Lim u ∧
      (∀ x, u 0 x = u₀Lim x) ∧
      (∀ t ∈ Icc 0 τ, ∀ x, u t x ∈ Icc 0 1) ∧
      ContinuousOn (Function.uncurry u) (Icc 0 τ ×ˢ univ) ∧
      (∀ t ∈ Icc 0 τ, ∀ x,
        u t x = torusDuhamel (2 * β) (4 * α) u₀Lim
          (fun s y ↦ β + schellingGInf T (u s y)) t x) ∧
      (∀ {u' : ℝ → UnitAddTorus (Fin 1) → ℝ},
        IsLimitDensityMildSolution T α β τ u₀Lim u' →
        ∀ t ∈ Icc 0 τ, ∀ x, u' t x = u t x) ∧
      (∀ {ϕ : UnitAddTorus (Fin 1) → ℝ}, Continuous ϕ →
        ∀ {ε : ℝ}, 0 < ε → ∀ t ∈ Icc 0 τ,
        Tendsto (fun N : ℕ+ ↦ (schellingLaw (V N) T α β (μ₀ N) t).real {η | ε <
          |(∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin 1)))) -
            (∫ x, ϕ x * u t x)|}) atTop (𝓝 0)) ∧
      (∀ {ϕ : UnitAddTorus (Fin 1) → ℝ}, Continuous ϕ →
        ∀ {ε : ℝ}, 0 < ε → ∀ t ∈ Icc 0 τ,
        Tendsto (fun N : ℕ+ ↦ schellingLaw (V N) T α β (μ₀ N) t {η | ε <
          |(∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin 1)))) -
            (∫ x, ϕ x * u t x)|}) atTop (𝓝 0)) ∧
      (∀ {ϕ : UnitAddTorus (Fin 1) → ℝ}, Continuous ϕ → ∀ t ∈ Icc 0 τ,
        Tendsto (fun N : ℕ+ ↦ ∫ η,
          (∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin 1))))
            ∂schellingLaw (V N) T α β (μ₀ N) t) atTop (𝓝 (∫ x, ϕ x * u t x))) :=
  schelling_hydrodynamic_limit hT hα hβ (fun N ↦ zero_notMem_of_isNegHalfLine (hneg N))
    hV_rad hK hu₀_margin hu₀_grad hinit_ent hu₀_init hu₀_c1 hL' hreg_min hreg_max

/-! ### 3. Subsequential Hydrodynamic Limit Without Uniqueness -/

private lemma tendsto_integral_discreteProfileMeasure_subseq {d : ℕ}
    {NSeq : ℕ → ℕ+} (hN_top : Tendsto NSeq atTop atTop)
    {uSeq : ∀ k : ℕ, (Fin d → ZMod (NSeq k)) → ℝ}
    (hu_nn : ∀ᶠ k : ℕ in atTop, ∀ i : Fin d → ZMod (NSeq k), 0 ≤ uSeq k i)
    (hu_bd : ∀ᶠ k : ℕ in atTop, ∀ i : Fin d → ZMod (NSeq k), uSeq k i ≤ 1)
    {u : UnitAddTorus (Fin d) → ℝ} (hu_cont : Continuous u)
    (hunif : TendstoUniformly (fun k : ℕ ↦ torusMultilinearInterp (uSeq k)) u atTop)
    {ϕ : UnitAddTorus (Fin d) → ℝ} (hϕ : Continuous ϕ) :
    Tendsto
      (fun k : ℕ ↦ ∫ x, ϕ x ∂(discreteProfileMeasure (uSeq k) : Measure (UnitAddTorus (Fin d))))
      atTop (𝓝 (∫ x : UnitAddTorus (Fin d), ϕ x * u x)) := by
  set Cϕ : ℝ := ‖(⟨ϕ, hϕ⟩ : C(UnitAddTorus (Fin d), ℝ))‖
  have hCϕ1_pos : 0 < Cϕ + 1 := by linarith [norm_nonneg (⟨ϕ, hϕ⟩ : C(UnitAddTorus (Fin d), ℝ))]
  have hϕ_bd (x : UnitAddTorus (Fin d)) : |ϕ x| ≤ Cϕ :=
    (ContinuousMap.mk ϕ hϕ).norm_coe_le_norm x
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δϕ, hδϕ, hδϕ_spec⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hϕ) (ε / 3) (by positivity)
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt (1 / δϕ)
  have hev_N : ∀ᶠ k : ℕ in atTop, max (M₁ + 1) 2 ≤ (NSeq k : ℕ) :=
    hN_top.eventually (eventually_atTop.mpr ⟨⟨max (M₁ + 1) 2, by omega⟩, fun _ hN ↦ hN⟩)
  have hev_u := Metric.tendstoUniformly_iff.mp hunif (ε / (3 * (Cϕ + 1))) (by positivity)
  filter_upwards [hu_nn, hu_bd, hev_N, hev_u] with k hnn_k hbd_k hNk hu_k
  have hN1 : (NSeq k : ℕ) ≠ 1 := by
    have : 2 ≤ (NSeq k : ℕ) := (le_max_right (M₁ + 1) 2).trans hNk; omega
  have hinv_lt : 1 / ((NSeq k : ℕ) : ℝ) < δϕ :=
    (one_div_lt (Nat.cast_pos.mpr (NSeq k).pos) hδϕ).mpr
      (hM₁.trans_le (by exact_mod_cast Nat.le_of_succ_le ((le_max_left (M₁ + 1) 2).trans hNk)))
  have hp1 : |(∫ x, ϕ x ∂(discreteProfileMeasure (uSeq k) : Measure (UnitAddTorus (Fin d)))) -
      ∫ x : UnitAddTorus (Fin d), ϕ x * torusMultilinearInterp (uSeq k) x| ≤ ε / 3 := by
    simpa only [one_mul] using
      abs_integral_discreteProfileMeasure_sub_torusMultilinearInterp_le hN1 hnn_k hbd_k hϕ
        (by positivity : 0 ≤ ε / 3) fun z₁ z₂ hdz ↦ by
          simpa [Real.dist_eq] using (hδϕ_spec (hdz.trans_lt hinv_lt)).le
  have hi1 : Integrable (fun x : UnitAddTorus (Fin d) ↦ ϕ x * torusMultilinearInterp (uSeq k) x) :=
    (hϕ.mul (continuous_torusMultilinearInterp (uSeq k))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hi2 : Integrable (fun x : UnitAddTorus (Fin d) ↦ ϕ x * u x) :=
    (hϕ.mul hu_cont).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hp2 : |(∫ x : UnitAddTorus (Fin d), ϕ x * torusMultilinearInterp (uSeq k) x) -
      ∫ x : UnitAddTorus (Fin d), ϕ x * u x| ≤ ε / 3 := by
    rw [← integral_sub hi1 hi2, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_const (ε / 3))
      (ae_of_all _ fun x ↦ ?_)).trans_eq (by simp)
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
    have hx : |torusMultilinearInterp (uSeq k) x - u x| < ε / (3 * (Cϕ + 1)) := by
      simpa [Real.dist_eq, abs_sub_comm] using hu_k x
    exact (mul_le_mul (hϕ_bd x) hx.le (abs_nonneg _)
      (norm_nonneg (⟨ϕ, hϕ⟩ : C(UnitAddTorus (Fin d), ℝ)))).trans
      ((mul_le_mul_of_nonneg_right (by linarith : Cϕ ≤ Cϕ + 1) (by positivity)).trans_eq
        (by field_simp [hCϕ1_pos.ne']))
  have htri := abs_sub_le
    (∫ x, ϕ x ∂(discreteProfileMeasure (uSeq k) : Measure (UnitAddTorus (Fin d))))
    (∫ x : UnitAddTorus (Fin d), ϕ x * torusMultilinearInterp (uSeq k) x)
    (∫ x : UnitAddTorus (Fin d), ϕ x * u x)
  rw [Real.dist_eq]; linarith

/-- **Subsequential hydrodynamic limit without uniqueness**: without any $C^1$, Lipschitz-gradient,
or level-set regularity hypotheses on $u_0$, there exists $\tau > 0$ such that every strictly
increasing subsequence $\varphi : \mathbb{N} \to \mathbb{N}_+$ admits a further strictly increasing
subsequence $\psi : \mathbb{N} \to \mathbb{N}$ and a global subdifferential density mild solution
$u_\infty$ toward which the empirical measure converges in probability (in both `Measure.real` and
`ENNReal`) and in expectation at every time $t \in [0, \tau]$. -/
theorem schelling_hydrodynamic_limit_subseq {d : ℕ} [NeZero d] {T α β δ_rad ε_m C₀ : ℝ}
    (hT : T ∈ Icc 0 1) (hα : 0 < α) (hβ : 0 < β)
    {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)}
    (h0 : ∀ N : ℕ+, (0 : Fin d → ZMod N) ∉ V N)
    (hV_rad : IsLogBoundedRadius δ_rad V)
    (hK : Tendsto (fun N : ℕ+ ↦ (V N).card) atTop atTop)
    {μ₀ : ∀ N : ℕ+, Measure ((Fin d → ZMod N) → Bool)} [∀ N, IsProbabilityMeasure (μ₀ N)]
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ} {u₀Lim : UnitAddTorus (Fin d) → ℝ}
    (hu₀_margin : HasUniformDensityMargin ε_m u₀)
    (hu₀_grad : HasUniformDiscreteGradBound C₀ u₀)
    (hinit_ent : HasSubvolumeInitEntropy μ₀ u₀)
    (hu₀_init : TendstoDiscreteInit u₀ u₀Lim) :
    ∃ τ > 0, ∀ {φ : ℕ → ℕ+}, StrictMono φ →
      ∃ (ψ : ℕ → ℕ) (u_inf : ℝ → UnitAddTorus (Fin d) → ℝ),
        StrictMono ψ ∧
        IsGlobalLimitDensityMildSolution T α β u₀Lim u_inf ∧
        (∀ x, u_inf 0 x = u₀Lim x) ∧
        (∀ t ≥ 0, ∀ x, u_inf t x ∈ Icc 0 1) ∧
        ContinuousOn (Function.uncurry u_inf) (Ioi 0 ×ˢ univ) ∧
        (∀ {ϕ : UnitAddTorus (Fin d) → ℝ}, Continuous ϕ →
          ∀ {ε : ℝ}, 0 < ε → ∀ t ∈ Icc 0 τ,
          Tendsto (fun k : ℕ ↦
            (schellingLaw (V (φ (ψ k))) T α β (μ₀ (φ (ψ k))) t).real {η | ε <
              |(∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d)))) -
                (∫ x, ϕ x * u_inf t x)|}) atTop (𝓝 0)) ∧
        (∀ {ϕ : UnitAddTorus (Fin d) → ℝ}, Continuous ϕ →
          ∀ {ε : ℝ}, 0 < ε → ∀ t ∈ Icc 0 τ,
          Tendsto (fun k : ℕ ↦
            schellingLaw (V (φ (ψ k))) T α β (μ₀ (φ (ψ k))) t {η | ε <
              |(∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d)))) -
                (∫ x, ϕ x * u_inf t x)|}) atTop (𝓝 0)) ∧
        (∀ {ϕ : UnitAddTorus (Fin d) → ℝ}, Continuous ϕ → ∀ t ∈ Icc 0 τ,
          Tendsto (fun k : ℕ ↦ ∫ η,
            (∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d))))
              ∂schellingLaw (V (φ (ψ k))) T α β (μ₀ (φ (ψ k))) t)
            atTop (𝓝 (∫ x, ϕ x * u_inf t x))) := by
  have hu₀_01 : ∀ (N : ℕ+) (i : Fin d → ZMod N), u₀ N i ∈ Icc 0 1 :=
    mem_Icc_zero_one_of_margin hu₀_margin
  have hV_ne : ∀ᶠ N : ℕ+ in atTop, (V N).Nonempty := eventually_nonempty_of_card_atTop hK
  obtain ⟨τ, hτ, hemp⟩ :=
    exists_horizon_tendsto_schellingEmpMeasure_sub_discreteProfileMeasure hα hβ h0 hV_ne
      hV_rad hu₀_margin hu₀_grad hinit_ent
  refine ⟨τ, hτ, fun {φ} hφ ↦ ?_⟩
  obtain ⟨ψ, u_inf, hψ, hu_glob, hu_zero, hu_bdd, hu_cont, hu_unif⟩ :=
    exists_subseq_isGlobalLimitDensityMildSolution_schellingDiscreteSol hT hα hβ.le hV_rad hK
      hu₀_01 hu₀_grad.tendsto_discreteGradSup hu₀_init hφ
  set idx : ℕ → ℕ+ := fun k ↦ φ (ψ k)
  have hidx_top : Tendsto idx atTop atTop := strictMono_pnat_atTop (hφ.comp hψ)
  have hglue {ϕ : UnitAddTorus (Fin d) → ℝ} (hϕ : Continuous ϕ) {t : ℝ} (ht : t ∈ Icc 0 τ) := by
    have hunif_t : TendstoUniformly
        (fun k : ℕ ↦ torusMultilinearInterp
          (schellingDiscreteSol (V (idx k)) T α β (u₀ (idx k)) t)) (u_inf t) atTop := by
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · rw [show (fun k : ℕ ↦ torusMultilinearInterp
              (schellingDiscreteSol (V (idx k)) T α β (u₀ (idx k)) 0)) =
            fun k : ℕ ↦ torusMultilinearInterp (u₀ (idx k)) from funext fun k ↦
              congrArg torusMultilinearInterp
                (funext (schellingDiscreteSol_zero (V (idx k)) T α β (u₀ (idx k)))),
          funext hu_zero]
        rw [Metric.tendstoUniformly_iff]; intro η_e hη_e
        exact hidx_top.eventually
          (Metric.tendstoUniformly_iff.mp (tendstoDiscreteInit_iff.mp hu₀_init).2 η_e hη_e)
      · have h := hu_unif ht_pos le_rfl
        rw [Metric.tendstoUniformly_iff]; intro η_e hη_e
        exact (Metric.tendstoUniformlyOn_iff.mp h η_e hη_e).mono fun k hk x ↦
          hk (t, x) ⟨⟨le_rfl, le_rfl⟩, trivial⟩
    have hu_t_cont : Continuous (u_inf t) := by
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · simpa only [funext hu_zero] using (tendstoDiscreteInit_iff.mp hu₀_init).1
      · exact hu_cont.comp_continuous (continuous_const.prodMk continuous_id)
          fun x ↦ ⟨ht_pos, trivial⟩
    have hev_V : ∀ᶠ k : ℕ in atTop, (V (idx k)).Nonempty := hidx_top.eventually hV_ne
    have hprof := tendsto_integral_discreteProfileMeasure_subseq hidx_top
      (hev_V.mono fun k hVk i ↦
        (schellingDiscreteSol_mem_Icc_zero_one hVk T hα.le hβ.le (hu₀_01 _) ht.1 i).1)
      (hev_V.mono fun k hVk i ↦
        (schellingDiscreteSol_mem_Icc_zero_one hVk T hα.le hβ.le (hu₀_01 _) ht.1 i).2)
      hu_t_cont hunif_t hϕ
    exact tendsto_empMeasure_of_discreteProfile_tendsto (idx := idx) hα.le hβ.le ht.1 hϕ
      (fun {δ} hδ ↦ (hemp T hϕ hδ t ht).comp hidx_top) hprof
  exact ⟨ψ, u_inf, hψ, hu_glob, hu_zero, hu_bdd, hu_cont,
    fun {ϕ} hϕ {ε} hε t ht ↦ (hglue hϕ ht).1 hε,
    fun {ϕ} hϕ {ε} hε t ht ↦ (hglue hϕ ht).2.1 hε,
    fun {ϕ} hϕ t ht ↦ (hglue hϕ ht).2.2⟩

/-- Identification of empirical-measure accumulation points: if along a strictly increasing
subsequence $\varphi : \mathbb{N} \to \mathbb{N}_+$ the empirical pairings $\langle \pi^{\varphi_k},
\phi \rangle$ converge in probability on $[0, \tau_0]$ ($\tau_0 > 0$) to a linear functional
$\Lambda(t, \phi)$, then on a positive sub-horizon $[0, \tau] \subseteq [0, \tau_0]$ there exists a
global limiting density mild solution $u_\infty$ such that
$\Lambda(t, \phi) = \int \phi(x) u_\infty(t, x)\,\mathrm{d}x$ for all continuous $\phi$ and all
$t \in [0, \tau]$. -/
theorem exists_isGlobalLimitDensityMildSolution_eq_of_empMeasure_tendsto {d : ℕ} [NeZero d]
    {T α β δ_rad ε_m C₀ τ₀ : ℝ} (hT : T ∈ Icc 0 1) (hα : 0 < α) (hβ : 0 < β) (hτ₀ : 0 < τ₀)
    {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)}
    (h0 : ∀ N : ℕ+, (0 : Fin d → ZMod N) ∉ V N)
    (hV_rad : IsLogBoundedRadius δ_rad V)
    (hK : Tendsto (fun N : ℕ+ ↦ (V N).card) atTop atTop)
    {μ₀ : ∀ N : ℕ+, Measure ((Fin d → ZMod N) → Bool)} [∀ N, IsProbabilityMeasure (μ₀ N)]
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ} {u₀Lim : UnitAddTorus (Fin d) → ℝ}
    (hu₀_margin : HasUniformDensityMargin ε_m u₀)
    (hu₀_grad : HasUniformDiscreteGradBound C₀ u₀)
    (hinit_ent : HasSubvolumeInitEntropy μ₀ u₀)
    (hu₀_init : TendstoDiscreteInit u₀ u₀Lim)
    {φ : ℕ → ℕ+} (hφ : StrictMono φ)
    {Λ : ℝ → (UnitAddTorus (Fin d) → ℝ) → ℝ}
    (hacc : ∀ {ϕ : UnitAddTorus (Fin d) → ℝ}, Continuous ϕ →
      ∀ {ε : ℝ}, 0 < ε → ∀ t ∈ Icc 0 τ₀,
      Tendsto (fun k : ℕ ↦ (schellingLaw (V (φ k)) T α β (μ₀ (φ k)) t).real {η | ε <
        |(∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d)))) - Λ t ϕ|})
        atTop (𝓝 0)) :
    ∃ (τ : ℝ) (u_inf : ℝ → UnitAddTorus (Fin d) → ℝ),
      τ ∈ Ioc 0 τ₀ ∧
      IsGlobalLimitDensityMildSolution T α β u₀Lim u_inf ∧
      ∀ t ∈ Icc 0 τ, ∀ {ϕ : UnitAddTorus (Fin d) → ℝ}, Continuous ϕ →
        Λ t ϕ = ∫ x, ϕ x * u_inf t x := by
  obtain ⟨τ₁, hτ₁, hsub⟩ := schelling_hydrodynamic_limit_subseq hT hα hβ h0 hV_rad hK
    hu₀_margin hu₀_grad hinit_ent hu₀_init
  obtain ⟨ψ, u_inf, hψ, hu_glob, -, -, -, -, -, hexp_u⟩ := hsub hφ
  refine ⟨min τ₀ τ₁, u_inf, ⟨lt_min hτ₀ hτ₁, min_le_left _ _⟩, hu_glob, fun t ht {ϕ} hϕ ↦ ?_⟩
  have hexp_Λ := tendsto_integral_empMeasure_of_prob (idx := fun k ↦ φ (ψ k)) hα.le hβ.le ht.1 hϕ
    fun {ε} hε ↦ (hacc hϕ hε t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩).comp hψ.tendsto_atTop
  exact tendsto_nhds_unique hexp_Λ (hexp_u hϕ t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩)

/-! ### 4. Finite-`K` Hydrodynamic Limit Companion -/

/-- **Finite-$K$ hydrodynamic limit companion**: when $|\mathcal{V}_N| = K > 0$ eventually (rather
than $|\mathcal{V}_N| \to \infty$), without any $C^1$ or level-set regularity assumptions on $u_0$,
there exists $\tau > 0$ such that on $[0, \tau]$ the empirical measure converges in probability (in
both `Measure.real` and `ENNReal`) and in expectation to the smooth $g_K$-reaction-diffusion density
mild solution `schellingApproxDensitySol K T α β u₀Lim`. -/
theorem schelling_hydrodynamic_limit_const_card {d : ℕ} [NeZero d] {K : ℕ} (hK_pos : 0 < K)
    (T : ℝ) {α β δ_rad ε_m C₀ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)}
    (h0 : ∀ N : ℕ+, (0 : Fin d → ZMod N) ∉ V N)
    (hV_rad : IsLogBoundedRadius δ_rad V)
    (hK_eq : ∀ᶠ N : ℕ+ in atTop, (V N).card = K)
    {μ₀ : ∀ N : ℕ+, Measure ((Fin d → ZMod N) → Bool)} [∀ N, IsProbabilityMeasure (μ₀ N)]
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ} {u₀Lim : UnitAddTorus (Fin d) → ℝ}
    (hu₀_margin : HasUniformDensityMargin ε_m u₀)
    (hu₀_grad : HasUniformDiscreteGradBound C₀ u₀)
    (hinit_ent : HasSubvolumeInitEntropy μ₀ u₀)
    (hu₀_init : TendstoDiscreteInit u₀ u₀Lim) :
    ∃ τ > 0,
      (∀ x, schellingApproxDensitySol K T α β u₀Lim 0 x = u₀Lim x) ∧
      (∀ t ≥ 0, ∀ x, schellingApproxDensitySol K T α β u₀Lim t x ∈ Icc 0 1) ∧
      ContinuousOn (Function.uncurry (schellingApproxDensitySol K T α β u₀Lim))
        (Ici 0 ×ˢ univ) ∧
      (∀ t ≥ 0, ∀ x, schellingApproxDensitySol K T α β u₀Lim t x =
        torusDuhamel (2 * β) (4 * α) u₀Lim
          (fun s y ↦ β + schellingG K T (schellingApproxDensitySol K T α β u₀Lim s y)) t x) ∧
      (∀ {ϕ : UnitAddTorus (Fin d) → ℝ}, Continuous ϕ →
        ∀ {ε : ℝ}, 0 < ε → ∀ t ∈ Icc 0 τ,
        Tendsto (fun N : ℕ+ ↦ (schellingLaw (V N) T α β (μ₀ N) t).real {η | ε <
          |(∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d)))) -
            (∫ x, ϕ x * schellingApproxDensitySol K T α β u₀Lim t x)|}) atTop (𝓝 0)) ∧
      (∀ {ϕ : UnitAddTorus (Fin d) → ℝ}, Continuous ϕ →
        ∀ {ε : ℝ}, 0 < ε → ∀ t ∈ Icc 0 τ,
        Tendsto (fun N : ℕ+ ↦ schellingLaw (V N) T α β (μ₀ N) t {η | ε <
          |(∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d)))) -
            (∫ x, ϕ x * schellingApproxDensitySol K T α β u₀Lim t x)|}) atTop (𝓝 0)) ∧
      (∀ {ϕ : UnitAddTorus (Fin d) → ℝ}, Continuous ϕ → ∀ t ∈ Icc 0 τ,
        Tendsto (fun N : ℕ+ ↦ ∫ η,
          (∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d))))
            ∂schellingLaw (V N) T α β (μ₀ N) t)
          atTop (𝓝 (∫ x, ϕ x * schellingApproxDensitySol K T α β u₀Lim t x))) := by
  have hu₀_01 : ∀ (N : ℕ+) (i : Fin d → ZMod N), u₀ N i ∈ Icc 0 1 :=
    mem_Icc_zero_one_of_margin hu₀_margin
  have hu₀Lim_b : ∀ x, u₀Lim x ∈ Icc 0 1 := hu₀_init.mem_Icc hu₀_01
  have hV_ne : ∀ᶠ N : ℕ+ in atTop, (V N).Nonempty :=
    hK_eq.mono fun _ hN ↦ Finset.card_pos.mp (hN ▸ hK_pos)
  obtain ⟨τ, hτ, hemp⟩ :=
    exists_horizon_tendsto_schellingEmpMeasure_sub_discreteProfileMeasure hα hβ h0 hV_ne
      hV_rad hu₀_margin hu₀_grad hinit_ent
  have hu₀Lim_cont : Continuous u₀Lim := (tendstoDiscreteInit_iff.mp hu₀_init).1
  have huK_cont : ContinuousOn
      (Function.uncurry (schellingApproxDensitySol K T α β u₀Lim)) (Ici 0 ×ˢ univ) := by
    have hc := continuousOn_schellingApproxSol_Ici hK_pos T hα (β := β) (by linarith)
      hu₀_init.centered.1
    exact ((hc.add (continuousOn_const (c := (1 : ℝ)))).div_const 2).congr fun ⟨t, x⟩ _ ↦
      schellingApproxDensitySol_def K T α β u₀Lim t x
  have hglue {ϕ : UnitAddTorus (Fin d) → ℝ} (hϕ : Continuous ϕ) {t : ℝ} (ht : t ∈ Icc 0 τ) :=
    tendsto_empMeasure_of_discreteProfile_tendsto (idx := id) hα.le hβ.le ht.1 hϕ
      (fun {δ} hδ ↦ hemp T hϕ hδ t ht)
      (tendsto_integral_discreteProfileMeasure_schellingDiscreteSol_of_card_eq hK_pos T hα hβ.le
        ht.1 hV_rad hK_eq hu₀_01 hu₀_grad.tendsto_discreteGradSup hu₀_init ⟨ϕ, hϕ⟩)
  exact ⟨τ, hτ, schellingApproxDensitySol_zero K T α β u₀Lim,
    fun _ ht x ↦ schellingApproxDensitySol_mem_Icc hK_pos T hα hβ.le
      hu₀Lim_cont.aestronglyMeasurable hu₀Lim_b ht x,
    huK_cont,
    fun _ ht x ↦ schellingApproxDensitySol_eq_torusDuhamel hK_pos T hα hβ.le
      hu₀Lim_cont.aestronglyMeasurable hu₀Lim_b ht x,
    fun {ϕ} hϕ {ε} hε t ht ↦ (hglue hϕ ht).1 hε,
    fun {ϕ} hϕ {ε} hε t ht ↦ (hglue hϕ ht).2.1 hε,
    fun {ϕ} hϕ t ht ↦ (hglue hϕ ht).2.2⟩

/-! ### 5. Smooth Threshold-Crossing Witness Across All Dimensions `d ≥ 1` -/

private lemma periodic_sin_two_pi :
    Function.Periodic (fun r : ℝ ↦ Real.sin (2 * Real.pi * r)) 1 := by
  intro r
  dsimp only
  rw [show 2 * Real.pi * (r + 1) = 2 * Real.pi * r + 2 * Real.pi by ring]
  exact Real.sin_add_two_pi (2 * Real.pi * r)

private def witnessInitLim {d : ℕ} [NeZero d] (x : UnitAddTorus (Fin d)) : ℝ :=
  1 / 2 + (1 / 4 : ℝ) * periodic_sin_two_pi.lift (x ⟨0, NeZero.pos d⟩)

private lemma witnessInitLim_torusProj {d : ℕ} [NeZero d] (z : EuclideanSpace ℝ (Fin d)) :
    witnessInitLim (torusProj z) =
      1 / 2 + (1 / 4 : ℝ) * Real.sin (2 * Real.pi * z.ofLp ⟨0, NeZero.pos d⟩) := by
  dsimp only [witnessInitLim]
  rw [torusProj_apply]
  exact congrArg (fun s ↦ 1 / 2 + (1 / 4 : ℝ) * s) (periodic_sin_two_pi.lift_coe _)

private lemma hasFDerivAt_witnessInitLim_torusProj {d : ℕ} [NeZero d]
    (z : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ witnessInitLim (torusProj y))
      (((Real.pi / 2) * Real.cos (2 * Real.pi * z.ofLp ⟨0, NeZero.pos d⟩)) •
        (EuclideanSpace.proj (⟨0, NeZero.pos d⟩ : Fin d) :
          EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) z := by
  let k₀ : Fin d := ⟨0, NeZero.pos d⟩
  let c : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj k₀
  have hc : ∀ y : EuclideanSpace ℝ (Fin d), c y = y.ofLp k₀ := fun _ ↦ rfl
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ 2 * Real.pi * c y)
      ((2 * Real.pi) • c) z := by
    simpa only [smul_eq_mul] using c.hasFDerivAt.const_mul (2 * Real.pi)
  have hsin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.sin (2 * Real.pi * c y))
      (Real.cos (2 * Real.pi * c z) • ((2 * Real.pi) • c)) z := by
    change HasFDerivAt (Real.sin ∘ fun y : EuclideanSpace ℝ (Fin d) ↦ 2 * Real.pi * c y) _ z
    exact (Real.hasDerivAt_sin (2 * Real.pi * c z)).comp_hasFDerivAt z hlin
  have haff : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        (1 / 2 : ℝ) + (1 / 4 : ℝ) * Real.sin (2 * Real.pi * c y))
      ((1 / 4 : ℝ) • (Real.cos (2 * Real.pi * c z) • ((2 * Real.pi) • c))) z := by
    simpa using (hsin.const_mul (1 / 4 : ℝ)).const_add (1 / 2 : ℝ)
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ witnessInitLim (torusProj y)) =
      fun y ↦ (1 / 2 : ℝ) + (1 / 4 : ℝ) * Real.sin (2 * Real.pi * c y) :=
    funext witnessInitLim_torusProj
  rw [hfun]
  refine haff.congr_fderiv ?_
  ext v
  change (1 / 4 : ℝ) * (Real.cos (2 * Real.pi * z.ofLp k₀) * (2 * Real.pi * v.ofLp k₀)) =
    ((Real.pi / 2) * Real.cos (2 * Real.pi * z.ofLp k₀)) * v.ofLp k₀
  ring

private lemma witnessNeighborhood_props (d : ℕ) [NeZero d] :
    ∃ V : ∀ N : ℕ+, Finset (Fin d → ZMod N),
      V 1 = ∅ ∧
      (∀ N : ℕ+, (0 : Fin d → ZMod N) ∉ V N) ∧
      IsLogBoundedRadius 1 V ∧
      Tendsto (fun N : ℕ+ ↦ (V N).card) atTop atTop := by
  let k₀ : Fin d := ⟨0, NeZero.pos d⟩
  let L : ℕ+ → ℕ := fun N ↦ min (((N : ℕ) - 1) / 2) ⌊Real.log (N : ℝ) ^ (1 / (d : ℝ))⌋₊
  let V : ∀ N : ℕ+, Finset (Fin d → ZMod N) := fun N ↦
    (Finset.Icc 1 (L N)).image fun r : ℕ ↦ Pi.single k₀ (-(r : ZMod N))
  have hvalMin (N : ℕ+) {r : ℕ} (hr : r ∈ Finset.Icc 1 (L N)) :
      ((-(r : ZMod N)).valMinAbs : ℤ) = -(r : ℤ) := by
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrL : r ≤ ((N : ℕ) - 1) / 2 := (Finset.mem_Icc.mp hr).2.trans (min_le_left _ _)
    have h2r : 2 * r < (N : ℕ) := by have := N.pos; omega
    have hval : ((r : ZMod N)).val = r := ZMod.val_natCast_of_lt (by omega)
    rw [ZMod.valMinAbs_neg_of_ne_half (by rw [hval]; omega), ZMod.valMinAbs_def_pos, hval,
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega : r ≤ (N : ℕ) / 2) h]
  have hL1 : L 1 = 0 := Nat.eq_zero_of_le_zero ((min_le_left _ _).trans (by decide))
  have hV1 : V 1 = ∅ := Finset.eq_empty_of_forall_notMem fun _ hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨r, hr, -⟩; simp [hL1] at hr
  have h0not (N : ℕ+) : (0 : Fin d → ZMod N) ∉ V N := fun hmem ↦ by
    rcases Finset.mem_image.mp hmem with ⟨r, hr, heq⟩
    have hk := congrFun heq k₀
    simp only [Pi.single_eq_same, Pi.zero_apply] at hk
    have hv := hvalMin N hr
    rw [hk, ZMod.valMinAbs_zero] at hv
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    omega
  have hrad : IsLogBoundedRadius 1 V := by
    refine ⟨zero_lt_one, fun N ↦ ?_⟩
    have hbox : torusBoxRadius (V N) ≤ ⌊Real.log (N : ℝ) ^ (1 / (d : ℝ))⌋₊ :=
      Finset.sup_le fun s hs ↦ Finset.sup_le fun k _ ↦ by
        rcases Finset.mem_image.mp hs with ⟨r, hr, rfl⟩
        by_cases hk : k = k₀
        · subst hk; simp only [Pi.single_eq_same]
          rw [hvalMin N hr, Int.natAbs_neg, Int.natAbs_natCast]
          exact (Finset.mem_Icc.mp hr).2.trans (min_le_right _ _)
        · simp [Pi.single_eq_of_ne hk, ZMod.valMinAbs_zero]
    have hrpow_nn : 0 ≤ Real.log (N : ℝ) ^ (1 / (d : ℝ)) :=
      Real.rpow_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr N.pos)) _
    exact (Nat.cast_le.mpr hbox).trans ((Nat.floor_le hrpow_nn).trans_eq (one_mul _).symm)
  have hcard (N : ℕ+) : (V N).card = L N := by
    dsimp only [V]
    rw [Finset.card_image_of_injOn fun r₁ hr₁ r₂ hr₂ heq ↦ by
      have hk := congrFun heq k₀
      simp only [Pi.single_eq_same] at hk
      have hv : (-(r₁ : ℤ)) = -(r₂ : ℤ) := by rw [← hvalMin N hr₁, ← hvalMin N hr₂, hk]
      omega, Nat.card_Icc]
    omega
  have hK : Tendsto (fun N : ℕ+ ↦ (V N).card) atTop atTop := by
    simp_rw [hcard]; refine Filter.tendsto_atTop.mpr fun b ↦ ?_
    obtain ⟨M, hM⟩ := exists_nat_gt (Real.exp ((b : ℝ) ^ d))
    refine eventually_atTop.mpr ⟨⟨max (2 * b + 1) (M + 1), by positivity⟩, fun N hN ↦ ?_⟩
    have hN1 : 2 * b + 1 ≤ (N : ℕ) := (le_max_left _ _).trans hN
    have hNM : M + 1 ≤ (N : ℕ) := (le_max_right _ _).trans hN
    refine le_min (by omega) (Nat.le_floor ?_)
    have hbd_le : (b : ℝ) ^ d ≤ Real.log (N : ℝ) :=
      (Real.le_log_iff_exp_le (Nat.cast_pos.mpr N.pos)).mpr
        (hM.le.trans (by exact_mod_cast (Nat.lt_of_succ_le hNM).le))
    have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
    have hpow_eq : ((b : ℝ) ^ d) ^ (1 / (d : ℝ)) = (b : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg b),
        mul_one_div_cancel hd_pos.ne', Real.rpow_one]
    exact hpow_eq ▸ Real.rpow_le_rpow (by positivity) hbd_le (by positivity)
  exact ⟨V, hV1, h0not, hrad, hK⟩

/-- **Joint intended-domain threshold-crossing witness across all dimensions $d \ge 1$**: constructs
an explicit parameter tuple $(T, \alpha, \beta) = (\frac{3}{8}, 1, 1)$, growing neighbourhoods
$\mathcal{V}_N$ with $\mathcal{V}_1 = \emptyset$ and $0 \notin \mathcal{V}_N$, initial probability
laws $\mu_0^N$, discrete initial profiles $u_0^N$, and a smooth ($C^\infty$) non-constant limiting
profile $u_0(x) = \frac{1}{2} + \frac{1}{4}\sin(2\pi x_0)$ that attains both threshold levels
$p_0(T) = \frac{3}{8}$ and $1 - p_0(T) = \frac{5}{8}$ non-vacuously while satisfying all hypotheses
and conclusions of `schelling_hydrodynamic_limit`. -/
theorem exists_hydrodynamicLimit_threshold_crossing_witness (d : ℕ) [NeZero d] :
    ∃ (T α β : ℝ) (V : ∀ N : ℕ+, Finset (Fin d → ZMod N))
      (μ₀ : ∀ N : ℕ+, Measure ((Fin d → ZMod N) → Bool))
      (u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ)
      (u₀Lim : UnitAddTorus (Fin d) → ℝ) (C₀ : ℝ) (L' : ℝ≥0),
      T ∈ Icc 0 1 ∧ 0 < α ∧ 0 < β ∧
      (∃ x₁ : UnitAddTorus (Fin d), u₀Lim x₁ = thresholdMin T) ∧
      (∃ x₂ : UnitAddTorus (Fin d), u₀Lim x₂ = 1 - thresholdMin T) ∧
      V 1 = ∅ ∧
      (∀ N : ℕ+, (0 : Fin d → ZMod N) ∉ V N) ∧
      IsLogBoundedRadius 1 V ∧
      Tendsto (fun N : ℕ+ ↦ (V N).card) atTop atTop ∧
      (∀ N, IsProbabilityMeasure (μ₀ N)) ∧
      HasUniformDensityMargin (1 / 4) u₀ ∧
      HasUniformDiscreteGradBound C₀ u₀ ∧
      HasSubvolumeInitEntropy μ₀ u₀ ∧
      TendstoDiscreteInit u₀ u₀Lim ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun z : EuclideanSpace ℝ (Fin d) ↦ u₀Lim (torusProj z)) ∧
      ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin d) ↦ u₀Lim (torusProj z)) ∧
      LipschitzWith L' (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ u₀Lim (torusProj z))) ∧
      IsRegularAtLevel (thresholdMin T) u₀Lim ∧
      IsRegularAtLevel (1 - thresholdMin T) u₀Lim ∧
      ∃ (τ : ℝ) (u : ℝ → UnitAddTorus (Fin d) → ℝ), 0 < τ ∧
        IsLimitDensityMildSolution T α β τ u₀Lim u ∧
        IsGlobalLimitDensityMildSolution T α β u₀Lim u ∧
        (∀ x, u 0 x = u₀Lim x) ∧
        (∀ t ∈ Icc 0 τ, ∀ x, u t x ∈ Icc 0 1) ∧
        ContinuousOn (Function.uncurry u) (Icc 0 τ ×ˢ univ) ∧
        (∀ t ∈ Icc 0 τ, ∀ x,
          u t x = torusDuhamel (2 * β) (4 * α) u₀Lim
            (fun s y ↦ β + schellingGInf T (u s y)) t x) ∧
        (∀ {u' : ℝ → UnitAddTorus (Fin d) → ℝ},
          IsLimitDensityMildSolution T α β τ u₀Lim u' →
          ∀ t ∈ Icc 0 τ, ∀ x, u' t x = u t x) ∧
        (∀ {ϕ : UnitAddTorus (Fin d) → ℝ}, Continuous ϕ →
          ∀ {ε : ℝ}, 0 < ε → ∀ t ∈ Icc 0 τ,
          Tendsto (fun N : ℕ+ ↦ (schellingLaw (V N) T α β (μ₀ N) t).real {η | ε <
            |(∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d)))) -
              (∫ x, ϕ x * u t x)|}) atTop (𝓝 0)) ∧
        (∀ {ϕ : UnitAddTorus (Fin d) → ℝ}, Continuous ϕ →
          ∀ {ε : ℝ}, 0 < ε → ∀ t ∈ Icc 0 τ,
          Tendsto (fun N : ℕ+ ↦ schellingLaw (V N) T α β (μ₀ N) t {η | ε <
            |(∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d)))) -
              (∫ x, ϕ x * u t x)|}) atTop (𝓝 0)) ∧
        (∀ {ϕ : UnitAddTorus (Fin d) → ℝ}, Continuous ϕ → ∀ t ∈ Icc 0 τ,
          Tendsto (fun N : ℕ+ ↦ ∫ η,
            (∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d))))
              ∂schellingLaw (V N) T α β (μ₀ N) t) atTop (𝓝 (∫ x, ϕ x * u t x))) := by
  obtain ⟨V, hV1, h0not, hrad, hK⟩ := witnessNeighborhood_props d
  let k₀ : Fin d := ⟨0, NeZero.pos d⟩
  let u₀Lim : UnitAddTorus (Fin d) → ℝ := witnessInitLim
  let u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ := fun N i ↦ u₀Lim (torusEmbed i)
  let μ₀ : ∀ N : ℕ+, Measure ((Fin d → ZMod N) → Bool) := fun N ↦ bernoulliProdProfile (u₀ N)
  let C₀ : ℝ := (Real.pi / 2) * Real.sqrt d
  let L' : ℝ≥0 := ⟨Real.pi ^ 2, sq_nonneg Real.pi⟩
  have hT : (3 / 8 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have hthresh : thresholdMin (3 / 8 : ℝ) = 3 / 8 := by rw [thresholdMin_def]; norm_num
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : EuclideanSpace ℝ (Fin d) ↦ u₀Lim (torusProj z)) := by
    let c : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj k₀
    have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ u₀Lim (torusProj z)) =
        fun z ↦ (1 / 2 : ℝ) + (1 / 4 : ℝ) * Real.sin (2 * Real.pi * c z) :=
      funext witnessInitLim_torusProj
    rw [hfun]
    exact contDiff_const.add (contDiff_const.mul
      (Real.contDiff_sin.comp (contDiff_const.mul c.contDiff)))
  have hc1 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin d) ↦ u₀Lim (torusProj z)) :=
    hsmooth.of_le (by simp)
  have hu₀Lim_cont : Continuous u₀Lim :=
    (isOpenQuotientMap_torusProj d).isQuotientMap.continuous_iff.2 hc1.continuous
  have hx₁ : ∃ x₁ : UnitAddTorus (Fin d), u₀Lim x₁ = thresholdMin (3 / 8) := by
    refine ⟨torusProj (toLp 2 (fun _ : Fin d ↦ (-1 / 12 : ℝ))), ?_⟩
    dsimp only [u₀Lim]
    rw [witnessInitLim_torusProj, hthresh]
    change 1 / 2 + (1 / 4 : ℝ) * Real.sin (2 * Real.pi * (-1 / 12 : ℝ)) = 3 / 8
    rw [show 2 * Real.pi * (-1 / 12 : ℝ) = -(Real.pi / 6) by ring,
      Real.sin_neg, Real.sin_pi_div_six]
    norm_num
  have hx₂ : ∃ x₂ : UnitAddTorus (Fin d), u₀Lim x₂ = 1 - thresholdMin (3 / 8) := by
    refine ⟨torusProj (toLp 2 (fun _ : Fin d ↦ (1 / 12 : ℝ))), ?_⟩
    dsimp only [u₀Lim]
    rw [witnessInitLim_torusProj, hthresh]
    change 1 / 2 + (1 / 4 : ℝ) * Real.sin (2 * Real.pi * (1 / 12 : ℝ)) = 1 - 3 / 8
    rw [show 2 * Real.pi * (1 / 12 : ℝ) = Real.pi / 6 by ring, Real.sin_pi_div_six]
    norm_num
  have hmargin : HasUniformDensityMargin (1 / 4) u₀ := by
    refine ⟨by norm_num, fun N i ↦ ?_⟩
    obtain ⟨z, hz⟩ := surjective_torusProj d (torusEmbed i)
    dsimp only [u₀, u₀Lim]
    rw [← hz, witnessInitLim_torusProj]
    exact ⟨by linarith [Real.neg_one_le_sin (2 * Real.pi * z.ofLp k₀)],
      by linarith [Real.sin_le_one (2 * Real.pi * z.ofLp k₀)]⟩
  have hgrad : HasUniformDiscreteGradBound C₀ u₀ := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
    have hC₀_pos : 0 < C₀ := mul_pos (half_pos Real.pi_pos) (Real.sqrt_pos.mpr hd_pos)
    refine ⟨hC₀_pos, fun N ↦ (discreteGradSup_le_iff (by positivity)).mpr fun i k ↦ ?_⟩
    obtain ⟨x', y', hx', hy', hxy_norm⟩ :=
      exists_torusProj_eq_and_norm_sub_le (torusEmbed (i + Pi.single k 1)) (torusEmbed i)
    have hdiff : |u₀ N (i + Pi.single k 1) - u₀ N i| ≤ C₀ *
        dist (torusEmbed (i + Pi.single k 1)) (torusEmbed i) := by
      dsimp only [u₀, u₀Lim]
      conv_lhs => rw [← hx', ← hy', witnessInitLim_torusProj, witnessInitLim_torusProj]
      rw [show (1 / 2 + 1 / 4 * Real.sin (2 * Real.pi * x'.ofLp k₀)) -
            (1 / 2 + 1 / 4 * Real.sin (2 * Real.pi * y'.ofLp k₀)) =
            (1 / 4) * (Real.sin (2 * Real.pi * x'.ofLp k₀) -
              Real.sin (2 * Real.pi * y'.ofLp k₀)) by ring,
        abs_mul, abs_of_pos (by norm_num)]
      have hsin_sub : |Real.sin (2 * Real.pi * x'.ofLp k₀) -
            Real.sin (2 * Real.pi * y'.ofLp k₀)| ≤
          2 * Real.pi * |x'.ofLp k₀ - y'.ofLp k₀| := by
        refine (Real.abs_sin_sub_sin_le _ _).trans_eq ?_
        rw [← mul_sub, abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]
      have hcoord_le : |x'.ofLp k₀ - y'.ofLp k₀| ≤ ‖x' - y'‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x' - y') k₀
      calc (1 / 4 : ℝ) * |Real.sin (2 * Real.pi * x'.ofLp k₀) -
              Real.sin (2 * Real.pi * y'.ofLp k₀)|
          ≤ (1 / 4) * (2 * Real.pi * ‖x' - y'‖) :=
            mul_le_mul_of_nonneg_left
              (hsin_sub.trans (mul_le_mul_of_nonneg_left hcoord_le
                (mul_pos two_pos Real.pi_pos).le)) (by norm_num)
        _ ≤ (Real.pi / 2) * (Real.sqrt d *
              dist (torusEmbed (i + Pi.single k 1)) (torusEmbed i)) := by
            have := mul_le_mul_of_nonneg_left hxy_norm (half_pos Real.pi_pos).le
            linarith
        _ = C₀ * dist (torusEmbed (i + Pi.single k 1)) (torusEmbed i) := by
            dsimp only [C₀]; ring
    have hdist_step : dist (torusEmbed (i + Pi.single k 1)) (torusEmbed i) ≤ 1 / (N : ℝ) := by
      rw [torusEmbed_add, dist_eq_norm, add_sub_cancel_left, ← dist_zero_right]
      have hb := dist_torusEmbed_zero_le_torusBoxRadius
        (V := ({Pi.single k (1 : ZMod N)} : Finset (Fin d → ZMod N)))
        (Finset.mem_singleton_self _)
      refine hb.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
      rw [torusBoxRadius_singleton]
      exact_mod_cast (Finset.sup_le fun l _ ↦ by
        by_cases hlk : l = k
        · subst hlk; simp only [Pi.single_eq_same]
          by_cases hN1 : (N : ℕ) = 1
          · have hN_eq : N = 1 := Subtype.ext hN1; subst hN_eq; decide
          · have : NeZero (N : ℕ) := ⟨N.ne_zero⟩
            rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.val_one'' hN1]
            exact Nat.min_le_left 1 _
        · simp [Pi.single_eq_of_ne hlk, ZMod.valMinAbs_zero])
    exact hdiff.trans ((mul_le_mul_of_nonneg_left hdist_step hC₀_pos.le).trans_eq
      (mul_one_div C₀ (N : ℝ)))
  have hinit_ent : HasSubvolumeInitEntropy μ₀ u₀ :=
    ⟨1 / 2, by norm_num, 0, le_rfl, fun _ ↦ by simp [μ₀]⟩
  have hu₀_init : TendstoDiscreteInit u₀ u₀Lim :=
    tendstoDiscreteInit_torusEmbed_of_continuous hu₀Lim_cont
  have hfderiv_eq (z : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ u₀Lim (torusProj y)) z =
        ((Real.pi / 2) * Real.cos (2 * Real.pi * z.ofLp k₀)) •
          (EuclideanSpace.proj k₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    (hasFDerivAt_witnessInitLim_torusProj z).fderiv
  have hL' : LipschitzWith L'
      (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ u₀Lim (torusProj z))) := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, hfderiv_eq z₁, hfderiv_eq z₂, ← sub_smul]
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (sq_nonneg Real.pi) (norm_nonneg _)) fun v ↦ ?_
    change |((Real.pi / 2) * Real.cos (2 * Real.pi * z₁.ofLp k₀) -
        (Real.pi / 2) * Real.cos (2 * Real.pi * z₂.ofLp k₀)) * v.ofLp k₀| ≤
      Real.pi ^ 2 * ‖z₁ - z₂‖ * ‖v‖
    rw [abs_mul]
    have hcos_sub : |(Real.pi / 2) * Real.cos (2 * Real.pi * z₁.ofLp k₀) -
          (Real.pi / 2) * Real.cos (2 * Real.pi * z₂.ofLp k₀)| ≤ Real.pi ^ 2 * ‖z₁ - z₂‖ := by
      rw [← mul_sub, abs_mul, abs_of_pos (half_pos Real.pi_pos)]
      have hc1 : |Real.cos (2 * Real.pi * z₁.ofLp k₀) - Real.cos (2 * Real.pi * z₂.ofLp k₀)| ≤
          2 * Real.pi * ‖z₁ - z₂‖ := by
        refine (Real.abs_cos_sub_cos_le _ _).trans ?_
        rw [← mul_sub, abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]
        exact mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z₁ - z₂) k₀)
          (mul_pos two_pos Real.pi_pos).le
      calc (Real.pi / 2) * |Real.cos (2 * Real.pi * z₁.ofLp k₀) -
              Real.cos (2 * Real.pi * z₂.ofLp k₀)|
          ≤ (Real.pi / 2) * (2 * Real.pi * ‖z₁ - z₂‖) :=
            mul_le_mul_of_nonneg_left hc1 (half_pos Real.pi_pos).le
        _ = Real.pi ^ 2 * ‖z₁ - z₂‖ := by ring
    have hv_le : |v.ofLp k₀| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v k₀
    exact mul_le_mul hcos_sub hv_le (abs_nonneg _) (mul_nonneg (sq_nonneg Real.pi) (norm_nonneg _))
  have hreg_aux {q : ℝ} (hq : q = 3 / 8 ∨ q = 5 / 8) : IsRegularAtLevel q u₀Lim := by
    rw [isRegularAtLevel_iff_exists_single_ne_zero]
    intro z hz
    refine ⟨k₀, ?_⟩
    rw [hfderiv_eq z]
    have hproj1 : ((EuclideanSpace.proj k₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
        (EuclideanSpace.single k₀ 1)) = 1 := by
      change (EuclideanSpace.single k₀ (1 : ℝ)).ofLp k₀ = 1
      simp [EuclideanSpace.single]
    rw [smul_apply, hproj1, smul_eq_mul, mul_one]
    dsimp only [u₀Lim] at hz
    rw [witnessInitLim_torusProj] at hz
    have hsin_sq : Real.sin (2 * Real.pi * z.ofLp k₀) ^ 2 = 1 / 4 := by
      rcases hq with rfl | rfl
      · have hs : Real.sin (2 * Real.pi * z.ofLp k₀) = -1 / 2 := by linarith
        rw [hs]; norm_num
      · have hs : Real.sin (2 * Real.pi * z.ofLp k₀) = 1 / 2 := by linarith
        rw [hs]; norm_num
    have hcos_ne : Real.cos (2 * Real.pi * z.ofLp k₀) ≠ 0 := fun hc0 ↦ by
      have hid := Real.sin_sq_add_cos_sq (2 * Real.pi * z.ofLp k₀)
      rw [hsin_sq, hc0] at hid; norm_num at hid
    exact mul_ne_zero (half_pos Real.pi_pos).ne' hcos_ne
  have hreg_min : IsRegularAtLevel (thresholdMin (3 / 8)) u₀Lim := by
    rw [hthresh]; exact hreg_aux (Or.inl rfl)
  have hreg_max : IsRegularAtLevel (1 - thresholdMin (3 / 8)) u₀Lim := by
    rw [hthresh, show (1 : ℝ) - 3 / 8 = 5 / 8 by norm_num]
    exact hreg_aux (Or.inr rfl)
  exact ⟨3 / 8, 1, 1, V, μ₀, u₀, u₀Lim, C₀, L', hT, zero_lt_one, zero_lt_one, hx₁, hx₂,
    hV1, h0not, hrad, hK, fun _ ↦ inferInstance, hmargin, hgrad, hinit_ent, hu₀_init,
    hsmooth, hc1, hL', hreg_min, hreg_max,
    schelling_hydrodynamic_limit hT zero_lt_one zero_lt_one h0not hrad hK hmargin hgrad
      hinit_ent hu₀_init hc1 hL' hreg_min hreg_max⟩

end Papers.arxiv_2302_09866
