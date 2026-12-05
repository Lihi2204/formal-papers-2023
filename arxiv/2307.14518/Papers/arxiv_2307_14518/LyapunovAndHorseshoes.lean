module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Carter Hinsley, James Scully,
Andrey L. Shilnikov, "Bifurcation structure of interval maps with orbits homoclinic to a
saddle-focus", arXiv:2307.14518 (v1), https://arxiv.org/abs/2307.14518v1. Original paper
copyright (c) 2023 Carter Hinsley, James Scully, Andrey L. Shilnikov, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors or copyright holders is implied. See README.md. -/

public import PaperLib.Dynamics.IntervalMap.Horseshoe
public import PaperLib.Dynamics.IntervalMap.Sharkovskii
public import Papers.arxiv_2307_14518.InvariantWindows

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Finite-Time Lyapunov Exponents, Shilnikov Horseshoes, and Multistability

Formalization of finite-time Lyapunov exponents along orbits, topological horseshoes at primary
homoclinic splitting, persistent period-$3$ orbits and Sharkovskii multistable coexistence above
$1$, and concrete intended-domain non-vacuity checks for the $\mathbb{Z}_2$-symmetric
saddle-focus return map `Papers.arxiv_2307_14518.saddleFocusMap` in Section III of Carter Hinsley,
James Scully, and Andrey L. Shilnikov, *Bifurcation structure of interval maps with orbits
homoclinic to a saddle-focus* (`arXiv:2307.14518v1`).

## Main declarations

- `Papers.arxiv_2307_14518.finiteLyapunovExponent`,
  `Papers.arxiv_2307_14518.finiteLyapunovExponent_neg_of_lt_gammaP`: finite-time Lyapunov
  exponent along an orbit and strict negativity inside the purple stability window.
- `Papers.arxiv_2307_14518.exists_isHorseshoePair_saddleFocusMap_zero`,
  `Papers.arxiv_2307_14518.exists_minimalPeriod_eq_saddleFocusMap_zero`: disjoint topological
  horseshoe pairs and periodic orbits of every minimal period $n \ge 1$ in every neighborhood
  $(0, \varepsilon)$ for $0 < \rho < 1$, $\omega > 0$, $\mu = 0$.
- `Papers.arxiv_2307_14518.exists_isHorseshoePair_saddleFocusMap_gt_one`,
  `Papers.arxiv_2307_14518.exists_minimalPeriod_three_gt_one`,
  `Papers.arxiv_2307_14518.exists_minimalPeriod_eq_gt_one`,
  `Papers.arxiv_2307_14518.multistability_fixedPt_and_periodThree_of_lt_gammaP`: multistable
  coexistence of the attracting fixed point along $x_1 = \mu$ with a period-$3$ orbit above $1$
  and periodic orbits of all minimal periods in the Sharkovskii order.
- `Papers.arxiv_2307_14518.purpleWindow_nonvacuous_three_halves_five`,
  `Papers.arxiv_2307_14518.shilnikovWindow_nonvacuous_half_ten`: concrete intended-domain
  non-vacuity witnesses for the purple contraction window and the Shilnikov regime.

## Source correspondence

Corresponds to `sharkovsky_submission.tex` (`arXiv:2307.14518v1`):
- Finite-time Lyapunov exponent (Eq. 5, line 283): `finiteLyapunovExponent`,
  `finiteLyapunovExponent_neg_of_lt_gammaP`.
- Horseshoes, Sharkovskii order, and multistable period-$3$ coexistence (lines 97, 136–138, 372,
  378–380): `exists_isHorseshoePair_saddleFocusMap_zero`,
  `exists_minimalPeriod_eq_saddleFocusMap_zero`, `exists_minimalPeriod_three_gt_one`,
  `exists_minimalPeriod_eq_gt_one`, `multistability_fixedPt_and_periodThree_of_lt_gammaP`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2307_14518

open Filter Function Set Dynamics
open scoped Topology

/-! ### 1. Finite-time Lyapunov exponent and negativity in stability windows -/

section LyapunovExponent

/-- Finite-time Lyapunov exponent
$LE(\mu, \rho, \omega, \phi, x_1, N) = \frac{1}{N} \sum_{i=0}^{N-1} \ln |f'(f^i(x_1))|$
of `saddleFocusMap μ ρ ω φ` along the first $N$ iterates starting at $x_1$. -/
noncomputable def finiteLyapunovExponent (μ ρ ω φ x₁ : ℝ) (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i ∈ Finset.range N,
    Real.log |deriv (saddleFocusMap μ ρ ω φ) ((saddleFocusMap μ ρ ω φ)^[i] x₁)|

theorem finiteLyapunovExponent_def (μ ρ ω φ x₁ : ℝ) (N : ℕ) :
    finiteLyapunovExponent μ ρ ω φ x₁ N =
      (1 / (N : ℝ)) * ∑ i ∈ Finset.range N,
        Real.log |deriv (saddleFocusMap μ ρ ω φ) ((saddleFocusMap μ ρ ω φ)^[i] x₁)| := rfl

@[simp, grind =]
theorem finiteLyapunovExponent_apply (μ ρ ω φ x₁ : ℝ) (N : ℕ) :
    finiteLyapunovExponent μ ρ ω φ x₁ N =
      (1 / (N : ℝ)) * ∑ i ∈ Finset.range N,
        Real.log |deriv (saddleFocusMap μ ρ ω φ) ((saddleFocusMap μ ρ ω φ)^[i] x₁)| := rfl

/-- Inside the purple stability window ($1 < \rho$, $\omega > 0$,
$0 < |\mu| < \gamma_p(\rho, \omega)$), the finite-time Lyapunov exponent starting at $x_1 = \mu$
over any horizon $N \ge 1$ avoiding critical points is strictly negative. -/
theorem finiteLyapunovExponent_neg_of_lt_gammaP {μ ρ ω φ : ℝ} (hρ : 1 < ρ) (hω : 0 < ω)
    (hμ0 : μ ≠ 0) (hμp : |μ| < gammaP ρ ω) {N : ℕ} (hN : 1 ≤ N)
    (hnoncrit : ∀ i < N, deriv (saddleFocusMap μ ρ ω φ) ((saddleFocusMap μ ρ ω φ)^[i] μ) ≠ 0) :
    finiteLyapunovExponent μ ρ ω φ μ N < 0 := by
  rw [finiteLyapunovExponent_apply]
  refine mul_neg_of_pos_of_neg (div_pos zero_lt_one (by exact_mod_cast hN)) ?_
  refine Finset.sum_neg (fun i hi ↦ ?_) (Finset.nonempty_range_iff.mpr (by omega))
  rw [Finset.mem_range] at hi
  refine Real.log_neg (abs_pos.mpr (hnoncrit i hi)) ?_
  rcases lt_or_gt_of_ne hμ0 with hneg | hpos
  · have hμabs : 0 < |μ| := abs_pos.mpr hμ0
    have hmu : μ = -|μ| := by rw [abs_of_neg hneg, neg_neg]
    obtain ⟨_, _, _, _, hpos_it, _, _, _, _, _, _⟩ :=
      tendsto_iterate_mu_of_pos_lt_gammaP (μ := |μ|) (ρ := ρ) (ω := ω) (φ := φ + Real.pi)
        hρ hω hμabs hμp
    have hit : (saddleFocusMap μ ρ ω φ)^[i] μ =
        -((-1 : ℝ) ^ i) * (saddleFocusMap |μ| ρ ω (φ + Real.pi))^[i] |μ| := by
      conv_lhs => rw [hmu]
      rw [iterate_saddleFocusMap_neg, iterate_saddleFocusMap_neg_mu]; ring
    have heq : |(saddleFocusMap μ ρ ω φ)^[i] μ| =
        (saddleFocusMap |μ| ρ ω (φ + Real.pi))^[i] |μ| := by
      rw [hit, abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (hpos_it i).1]
    have hne : (saddleFocusMap μ ρ ω φ)^[i] μ ≠ 0 := abs_pos.mp (heq ▸ (hpos_it i).1)
    have hrpow := Real.rpow_le_rpow (abs_nonneg _) (heq ▸ (hpos_it i).2) (sub_pos.mpr hρ).le
    calc |deriv (saddleFocusMap μ ρ ω φ) ((saddleFocusMap μ ρ ω φ)^[i] μ)|
        ≤ |(saddleFocusMap μ ρ ω φ)^[i] μ| ^ (ρ - 1) * √(ρ ^ 2 + ω ^ 2) :=
          abs_deriv_saddleFocusMap_le (zero_lt_one.trans hρ) hne
      _ ≤ envelopeRoot |μ| ρ ^ (ρ - 1) * √(ρ ^ 2 + ω ^ 2) :=
          mul_le_mul_of_nonneg_right hrpow (Real.sqrt_nonneg _)
      _ < 1 := (envelopeRoot_lt_contractionThreshold hρ hω hμabs hμp).2
  · have hμ_lt : μ < gammaP ρ ω := by rwa [abs_of_pos hpos] at hμp
    obtain ⟨_, _, _, _, hpos_it, _, _, _, _, _, _⟩ :=
      tendsto_iterate_mu_of_pos_lt_gammaP (φ := φ) hρ hω hpos hμ_lt
    exact (abs_deriv_saddleFocusMap_lt_one_on_Ioc hρ hω hpos hμ_lt (hpos_it i)).2

end LyapunovExponent

/-! ### 2. Shilnikov horseshoes, Sharkovskii ordering, and multistable period-3 coexistence -/

section HorseshoesAndMultistability

/-- Continuous clamping helper equal to `saddleFocusMap μ ρ ω φ` on `[a₀, ∞)`. -/
private noncomputable def clampedSaddleFocusMap (μ ρ ω φ a₀ x : ℝ) : ℝ :=
  saddleFocusMap μ ρ ω φ (max a₀ x)

private lemma continuous_clampedSaddleFocusMap {μ ρ ω φ a₀ : ℝ} (ha₀ : 0 < a₀) :
    Continuous (clampedSaddleFocusMap μ ρ ω φ a₀) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have hmax_pos : max a₀ x ≠ 0 := (ha₀.trans_le (le_max_left a₀ x)).ne'
  exact (continuousAt_saddleFocusMap_of_ne_zero hmax_pos).comp
    (continuous_const.max continuous_id).continuousAt

private lemma clampedSaddleFocusMap_eq_of_ge {μ ρ ω φ a₀ x : ℝ} (hx : a₀ ≤ x) :
    clampedSaddleFocusMap μ ρ ω φ a₀ x = saddleFocusMap μ ρ ω φ x := by
  rw [clampedSaddleFocusMap, max_eq_right hx]

private lemma iterate_clampedSaddleFocusMap_eq {μ ρ ω φ a₀ b₀ a₁ b₁ z : ℝ}
    (ha₀ : a₀ ≤ b₀) (ha₀a₁ : b₀ < a₁)
    (hz : z ∈ horseshoeRepeller (clampedSaddleFocusMap μ ρ ω φ a₀) a₀ b₀ a₁ b₁) :
    ∀ m : ℕ, (clampedSaddleFocusMap μ ρ ω φ a₀)^[m] z = (saddleFocusMap μ ρ ω φ)^[m] z := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    have hm_mem : (clampedSaddleFocusMap μ ρ ω φ a₀)^[m] z ∈ Icc a₀ b₀ ∪ Icc a₁ b₁ :=
      (mem_horseshoeRepeller_iff.mp hz) m
    have hm_ge : a₀ ≤ (clampedSaddleFocusMap μ ρ ω φ a₀)^[m] z := by
      rcases hm_mem with h0 | h1
      · exact h0.1
      · exact (ha₀.trans_lt ha₀a₁).le.trans h1.1
    rw [Function.iterate_succ_apply', ih]
    rw [← ih, clampedSaddleFocusMap_eq_of_ge hm_ge, ih, Function.iterate_succ_apply']

/-- Helper: transfer `IsHorseshoePair` from `saddleFocusMap` to its continuous clamp above `a₀`,
and realize a point of minimal period `n` in `[a₀, b₀] ∪ [a₁, b₁]`. -/
private lemma exists_minimalPeriod_of_isHorseshoePair_gt_zero {μ ρ ω φ a₀ b₀ a₁ b₁ : ℝ}
    (ha₀ : 0 < a₀) (ha₀b₀ : a₀ < b₀) (hb₀a₁ : b₀ < a₁)
    (hhorse : IsHorseshoePair (saddleFocusMap μ ρ ω φ) a₀ b₀ a₁ b₁) {n : ℕ} (hn : 1 ≤ n) :
    ∃ z ∈ Icc a₀ b₀ ∪ Icc a₁ b₁, minimalPeriod (saddleFocusMap μ ρ ω φ) z = n := by
  set f_clamp := clampedSaddleFocusMap μ ρ ω φ a₀
  have hcov_clamp : ∀ {I J : Set ℝ}, (∀ x ∈ I, a₀ ≤ x) →
      CoversInterval (saddleFocusMap μ ρ ω φ) I J → CoversInterval f_clamp I J := by
    intro I J hI hcov y hy
    obtain ⟨x, hxI, hfx⟩ := hcov hy
    exact ⟨x, hxI, (clampedSaddleFocusMap_eq_of_ge (hI x hxI)).trans hfx⟩
  have hhorse_clamp : IsHorseshoePair f_clamp a₀ b₀ a₁ b₁ := by
    rcases isHorseshoePair_iff.mp hhorse with ⟨hsemi, hdisj⟩
    rcases isSemiHorseshoePair_iff.mp hsemi with ⟨h0, h1, h00, h01, h10, h11⟩
    exact isHorseshoePair_iff.mpr ⟨isSemiHorseshoePair_iff.mpr
      ⟨h0, h1, hcov_clamp (fun _ hx ↦ hx.1) h00, hcov_clamp (fun _ hx ↦ hx.1) h01,
        hcov_clamp (fun _ hx ↦ (ha₀b₀.le.trans hb₀a₁.le).trans hx.1) h10,
        hcov_clamp (fun _ hx ↦ (ha₀b₀.le.trans hb₀a₁.le).trans hx.1) h11⟩, hdisj⟩
  let ω_seq : ℕ → Fin 2 := fun k ↦ if k % n = 0 then 0 else 1
  have hper_ω : IsPeriodicPt oneSidedShift n ω_seq := by
    rw [isPeriodicPt_oneSidedShift_iff]; intro k; simp [ω_seq, Nat.add_mod_right]
  have hmin_ω : minimalPeriod oneSidedShift ω_seq = n := by
    refine Nat.le_antisymm (hper_ω.minimalPeriod_le hn) ?_
    by_contra! hlt
    have hm0 := isPeriodicPt_oneSidedShift_iff.mp (isPeriodicPt_minimalPeriod oneSidedShift ω_seq) 0
    simp only [zero_add] at hm0
    have hmod : minimalPeriod oneSidedShift ω_seq % n ≠ 0 := by
      rw [Nat.mod_eq_of_lt hlt]; exact (hper_ω.minimalPeriod_pos hn).ne'
    change (if minimalPeriod oneSidedShift ω_seq % n = 0 then (0 : Fin 2) else 1) =
      if 0 % n = 0 then 0 else 1 at hm0
    simp [hmod] at hm0
  obtain ⟨z, _, hz_min, hz_itin⟩ :=
    exists_minimalPeriod_and_hasInfiniteItinerary_of_isMarkovAdmissible hn
      hhorse_clamp.isSemiHorseshoePair.isNondegenerateIntervalFamily
      hhorse_clamp.isPairwiseDisjointIntervalFamily (continuous_clampedSaddleFocusMap ha₀)
      hhorse_clamp.isSemiHorseshoePair.isMarkovCoveringRel_top
      (isMarkovAdmissible_iff.mpr fun _ ↦ trivial) hmin_ω
  have hz_rep := mem_horseshoeRepeller_of_hasInfiniteItinerary hz_itin
  have hit_eq := iterate_clampedSaddleFocusMap_eq ha₀b₀.le hb₀a₁ hz_rep
  refine ⟨z, horseshoeRepeller_subset_union f_clamp a₀ b₀ a₁ b₁ hz_rep, ?_⟩
  have hper_n : IsPeriodicPt (saddleFocusMap μ ρ ω φ) n z := by
    rw [IsPeriodicPt, IsFixedPt, ← hit_eq n]; exact hz_min ▸ isPeriodicPt_minimalPeriod f_clamp z
  refine Nat.le_antisymm (hper_n.minimalPeriod_le hn) ?_
  by_contra! hlt
  have hper_clamp : IsPeriodicPt f_clamp (minimalPeriod (saddleFocusMap μ ρ ω φ) z) z := by
    rw [IsPeriodicPt, IsFixedPt, hit_eq]
    exact isPeriodicPt_minimalPeriod (saddleFocusMap μ ρ ω φ) z
  have hle : minimalPeriod f_clamp z ≤ minimalPeriod (saddleFocusMap μ ρ ω φ) z :=
    hper_clamp.minimalPeriod_le (hper_n.minimalPeriod_pos hn)
  change minimalPeriod f_clamp z = n at hz_min
  omega

/-- Helper: construct a horseshoe pair from four ordered points with alternating endpoint images. -/
private lemma isHorseshoePair_of_alternating_endpoints {f : ℝ → ℝ} {a₀ b₀ a₁ b₁ : ℝ}
    (ha₀b₀ : a₀ < b₀) (hb₀a₁ : b₀ < a₁) (ha₁b₁ : a₁ < b₁)
    (h0_cov : CoversInterval f (Icc a₀ b₀) (Icc a₀ b₁))
    (h1_cov : CoversInterval f (Icc a₁ b₁) (Icc a₀ b₁)) :
    IsHorseshoePair f a₀ b₀ a₁ b₁ := by
  have hsub0 : Icc a₀ b₀ ⊆ Icc a₀ b₁ := Icc_subset_Icc le_rfl (hb₀a₁.le.trans ha₁b₁.le)
  have hsub1 : Icc a₁ b₁ ⊆ Icc a₀ b₁ := Icc_subset_Icc (ha₀b₀.le.trans hb₀a₁.le) le_rfl
  have hdisj : Disjoint (Icc a₀ b₀) (Icc a₁ b₁) := by
    rw [Set.disjoint_left]; intro x hx0 hx1; linarith [hx0.2, hx1.1]
  exact ⟨⟨ha₀b₀.le, ha₁b₁.le, h0_cov.mono Subset.rfl hsub0, h0_cov.mono Subset.rfl hsub1,
    h1_cov.mono Subset.rfl hsub0, h1_cov.mono Subset.rfl hsub1⟩, hdisj⟩

/-- **Shilnikov primary homoclinic horseshoes** ($0 < \rho < 1$, $\omega > 0$, $\mu = 0$):
for every $\varepsilon > 0$, `saddleFocusMap 0 ρ ω φ` is continuous at the origin and there exist
disjoint compact subintervals $[a_0, b_0], [a_1, b_1] \subseteq (0, \varepsilon)$ forming a
topological horseshoe pair `Dynamics.IsHorseshoePair` for `saddleFocusMap 0 ρ ω φ`. -/
theorem exists_isHorseshoePair_saddleFocusMap_zero {ρ ω : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hω : 0 < ω) (φ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ContinuousAt (saddleFocusMap 0 ρ ω φ) 0 ∧
    ∃ a₀ b₀ a₁ b₁ : ℝ,
      0 < a₀ ∧ a₀ < b₀ ∧ b₀ < a₁ ∧ a₁ < b₁ ∧ b₁ < ε ∧
      IsHorseshoePair (saddleFocusMap 0 ρ ω φ) a₀ b₀ a₁ b₁ := by
  refine ⟨(continuousAt_saddleFocusMap_zero_iff hρ₀).mpr rfl, ?_⟩
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  let p : ℕ → ℝ := fun k ↦ Real.exp ((-2 * Real.pi * k - φ) / ω)
  let q : ℕ → ℝ := fun k ↦ Real.exp ((-2 * Real.pi * k + Real.pi - φ) / ω)
  let r : ℕ → ℝ := fun k ↦ Real.exp ((-2 * Real.pi * k + 2 * Real.pi - φ) / ω)
  have hp_pos : ∀ k, 0 < p k := fun k ↦ Real.exp_pos _
  have hq_pos : ∀ k, 0 < q k := fun k ↦ Real.exp_pos _
  have hr_pos : ∀ k, 0 < r k := fun k ↦ Real.exp_pos _
  have hpq : ∀ k, p k < q k := fun k ↦
    Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hω)
  have hqr : ∀ k, q k < r k := fun k ↦
    Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hω)
  have hr_tendsto : Tendsto r atTop (𝓝 0) := by
    have hlin : Tendsto (fun k : ℕ ↦ (-2 * Real.pi / ω) * (k : ℝ) + (2 * Real.pi - φ) / ω)
        atTop atBot := Tendsto.atBot_add (Tendsto.const_mul_atTop_of_neg
      (div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hω) tendsto_natCast_atTop_atTop)
      tendsto_const_nhds
    refine (Real.tendsto_exp_atBot.comp hlin).congr fun k ↦ ?_
    simp only [Function.comp_def, r]; congr 1; ring
  let C : ℝ := Real.exp (4 * Real.pi / ω)
  have hC_pos : 0 < C := Real.exp_pos _
  have hr_rpow : Tendsto (fun k : ℕ ↦ r k ^ (1 - ρ)) atTop (𝓝 0) := by
    have hcomp : Tendsto (fun k : ℕ ↦ r k ^ (1 - ρ)) atTop (𝓝 ((0 : ℝ) ^ (1 - ρ))) :=
      ((continuous_id.rpow_const fun _ ↦ Or.inr h1mρ.le).tendsto 0).comp hr_tendsto
    rwa [Real.zero_rpow h1mρ.ne'] at hcomp
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((hr_tendsto.eventually (gt_mem_nhds hε)).and
    (hr_rpow.eventually (gt_mem_nhds (one_div_pos.mpr hC_pos))))
  obtain ⟨hrε, hr_ltC⟩ := hK K le_rfl
  set a₀ := p (K + 1); set b₀ := q (K + 1); set a₁ := q K; set b₁ := r K
  have ha₀_pos : 0 < a₀ := hp_pos (K + 1); have hb₀_pos : 0 < b₀ := hq_pos (K + 1)
  have ha₁_pos : 0 < a₁ := hq_pos K; have hb₁_pos : 0 < b₁ := hr_pos K
  have ha₀b₀ : a₀ < b₀ := hpq (K + 1)
  have hb₀a₁ : b₀ < a₁ := Real.exp_lt_exp.mpr
    (div_lt_div_of_pos_right (by push_cast; linarith [Real.pi_pos]) hω)
  have ha₁b₁ : a₁ < b₁ := hqr K
  have hb₁_eq_Ca₀ : b₁ = C * a₀ := by
    dsimp only [b₁, r, a₀, p, C]; rw [← Real.exp_add]; congr 1; push_cast
    field_simp [hω.ne']; ring
  have hb₁_le_rpow_a₀ : b₁ ≤ a₀ ^ ρ := by
    have h_a₀_lt : a₀ ^ (1 - ρ) < 1 / C :=
      (Real.rpow_lt_rpow ha₀_pos.le (ha₀b₀.trans (hb₀a₁.trans ha₁b₁)) h1mρ).trans hr_ltC
    have h_eq : a₀ ^ ρ * a₀ ^ (1 - ρ) = a₀ := by
      rw [← Real.rpow_add ha₀_pos, add_sub_cancel, Real.rpow_one]
    have h_mul : a₀ < a₀ ^ ρ * (1 / C) := by
      calc a₀ = a₀ ^ ρ * a₀ ^ (1 - ρ) := h_eq.symm
        _ < a₀ ^ ρ * (1 / C) := mul_lt_mul_of_pos_left h_a₀_lt (Real.rpow_pos_of_pos ha₀_pos ρ)
    exact (calc b₁ = C * a₀ := hb₁_eq_Ca₀
      _ < C * (a₀ ^ ρ * (1 / C)) := mul_lt_mul_of_pos_left h_mul hC_pos
      _ = a₀ ^ ρ := by field_simp [hC_pos.ne']).le
  have hθ_a₀ : ω * Real.log a₀ + φ = -(((K + 1 : ℕ) : ℝ) * (2 * Real.pi)) := by
    dsimp only [a₀, p]; rw [Real.log_exp, mul_div_cancel₀ _ hω.ne']; push_cast; ring
  have hθ_b₀ : ω * Real.log b₀ + φ = Real.pi - ((K + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
    dsimp only [b₀, q]; rw [Real.log_exp, mul_div_cancel₀ _ hω.ne']; push_cast; ring
  have hθ_a₁ : ω * Real.log a₁ + φ = Real.pi - (K : ℝ) * (2 * Real.pi) := by
    dsimp only [a₁, q]; rw [Real.log_exp, mul_div_cancel₀ _ hω.ne']; ring
  have hθ_b₁ : ω * Real.log b₁ + φ = (2 * Real.pi) - (K : ℝ) * (2 * Real.pi) := by
    dsimp only [b₁, r]; rw [Real.log_exp, mul_div_cancel₀ _ hω.ne']; ring
  have hfa₀ : b₁ ≤ saddleFocusMap 0 ρ ω φ a₀ := by
    rw [saddleFocusMap_of_pos ha₀_pos, oneSidedSaddleFocusMap_apply, zero_add,
      show Real.cos (ω * Real.log a₀ + φ) = 1 by rw [hθ_a₀, Real.cos_neg, Real.cos_nat_mul_two_pi],
      mul_one]
    exact hb₁_le_rpow_a₀
  have hfb₀ : saddleFocusMap 0 ρ ω φ b₀ ≤ a₀ := by
    have hcos : Real.cos (ω * Real.log b₀ + φ) = -1 := by
      have hsub : Real.pi - ((K + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          -(((K + 1 : ℕ) : ℝ) * (2 * Real.pi) - Real.pi) := by ring
      rw [hθ_b₀, hsub, Real.cos_neg, Real.cos_nat_mul_two_pi_sub_pi]
    rw [saddleFocusMap_of_pos hb₀_pos, oneSidedSaddleFocusMap_apply, zero_add, hcos, mul_neg_one]
    linarith [Real.rpow_pos_of_pos hb₀_pos ρ]
  have hfa₁ : saddleFocusMap 0 ρ ω φ a₁ ≤ a₀ := by
    have hcos : Real.cos (ω * Real.log a₁ + φ) = -1 := by
      have hsub : Real.pi - (K : ℝ) * (2 * Real.pi) = -((K : ℝ) * (2 * Real.pi) - Real.pi) := by
        ring
      rw [hθ_a₁, hsub, Real.cos_neg, Real.cos_nat_mul_two_pi_sub_pi]
    rw [saddleFocusMap_of_pos ha₁_pos, oneSidedSaddleFocusMap_apply, zero_add, hcos, mul_neg_one]
    linarith [Real.rpow_pos_of_pos ha₁_pos ρ]
  have hfb₁ : b₁ ≤ saddleFocusMap 0 ρ ω φ b₁ := by
    have hcos : Real.cos (ω * Real.log b₁ + φ) = 1 := by
      have hsub : 2 * Real.pi - (K : ℝ) * (2 * Real.pi) =
          -((K : ℝ) * (2 * Real.pi) - 2 * Real.pi) := by ring
      rw [hθ_b₁, hsub, Real.cos_neg, Real.cos_sub_two_pi, Real.cos_nat_mul_two_pi]
    rw [saddleFocusMap_of_pos hb₁_pos, oneSidedSaddleFocusMap_apply, zero_add, hcos, mul_one]
    have h1 : b₁ ^ (1 - ρ) < 1 := hr_ltC.trans_le ((div_le_one hC_pos).mpr
      (Real.one_le_exp (div_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hω.le)))
    have h_eq : b₁ ^ ρ * b₁ ^ (1 - ρ) = b₁ := by
      rw [← Real.rpow_add hb₁_pos, add_sub_cancel, Real.rpow_one]
    have hlt : b₁ < b₁ ^ ρ := by
      calc b₁ = b₁ ^ ρ * b₁ ^ (1 - ρ) := h_eq.symm
        _ < b₁ ^ ρ * 1 := mul_lt_mul_of_pos_left h1 (Real.rpow_pos_of_pos hb₁_pos ρ)
        _ = b₁ ^ ρ := mul_one _
    exact hlt.le
  have hcont0 : ContinuousOn (saddleFocusMap 0 ρ ω φ) (Icc a₀ b₀) := fun x hx ↦
    (continuousAt_saddleFocusMap_of_ne_zero (ha₀_pos.trans_le hx.1).ne').continuousWithinAt
  have hcont1 : ContinuousOn (saddleFocusMap 0 ρ ω φ) (Icc a₁ b₁) := fun x hx ↦
    (continuousAt_saddleFocusMap_of_ne_zero (ha₁_pos.trans_le hx.1).ne').continuousWithinAt
  exact ⟨a₀, b₀, a₁, b₁, ha₀_pos, ha₀b₀, hb₀a₁, ha₁b₁, hrε,
    isHorseshoePair_of_alternating_endpoints ha₀b₀ hb₀a₁ ha₁b₁
      (coversInterval_Icc_of_ge_of_le ha₀b₀.le hcont0 hfb₀ hfa₀)
      (coversInterval_Icc_of_le_of_le ha₁b₁.le hcont1 hfa₁ hfb₁)⟩

/-- **All positive minimal periods arbitrarily close to the origin in the Shilnikov regime**
($0 < \rho < 1$, $\omega > 0$, $\mu = 0$): for every $\varepsilon > 0$ and every $n \ge 1$, there
exists $z \in (0, \varepsilon)$ with `minimalPeriod (saddleFocusMap 0 ρ ω φ) z = n`. -/
theorem exists_minimalPeriod_eq_saddleFocusMap_zero {ρ ω : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hω : 0 < ω) (φ : ℝ) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    ∃ z ∈ Ioo 0 ε, minimalPeriod (saddleFocusMap 0 ρ ω φ) z = n := by
  obtain ⟨_, a₀, b₀, a₁, b₁, ha₀, ha₀b₀, hb₀a₁, ha₁b₁, hb₁ε, hhorse⟩ :=
    exists_isHorseshoePair_saddleFocusMap_zero hρ₀ hρ₁ hω φ hε
  obtain ⟨z, hz_union, hz_min⟩ :=
    exists_minimalPeriod_of_isHorseshoePair_gt_zero ha₀ ha₀b₀ hb₀a₁ hhorse hn
  have hz_Ioo : z ∈ Ioo 0 ε := by
    rcases hz_union with h0 | h1
    · exact ⟨ha₀.trans_le h0.1, h0.2.trans_lt (hb₀a₁.trans (ha₁b₁.trans hb₁ε))⟩
    · exact ⟨(ha₀.trans (ha₀b₀.trans hb₀a₁)).trans_le h1.1, h1.2.trans_lt hb₁ε⟩
  exact ⟨z, hz_Ioo, hz_min⟩

/-- **Persistent topological horseshoe above `1` for any $\rho > 1$, $\omega > 0$, $\mu$, $\phi$**:
for large $x > 1$, the superlinear amplitude $x^\rho$ overwhelms $|\mu| + x$, creating a
disjoint horseshoe pair $[a_0, b_0], [a_1, b_1] \subseteq (1, \infty)$ for
`saddleFocusMap μ ρ ω φ`. -/
theorem exists_isHorseshoePair_saddleFocusMap_gt_one {μ ρ ω φ : ℝ} (hρ : 1 < ρ) (hω : 0 < ω) :
    ∃ a₀ b₀ a₁ b₁ : ℝ,
      1 < a₀ ∧ a₀ < b₀ ∧ b₀ < a₁ ∧ a₁ < b₁ ∧
      IsHorseshoePair (saddleFocusMap μ ρ ω φ) a₀ b₀ a₁ b₁ := by
  have hρ₁ : 0 < ρ - 1 := sub_pos.mpr hρ
  let p : ℕ → ℝ := fun k ↦ Real.exp ((2 * Real.pi * k - φ) / ω)
  let q : ℕ → ℝ := fun k ↦ Real.exp ((2 * Real.pi * k + Real.pi - φ) / ω)
  have hp_pos : ∀ k, 0 < p k := fun k ↦ Real.exp_pos _
  have hq_pos : ∀ k, 0 < q k := fun k ↦ Real.exp_pos _
  have hpq : ∀ k, p k < q k := fun k ↦
    Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hω)
  have hp_tendsto : Tendsto p atTop atTop := by
    have hlin : Tendsto (fun k : ℕ ↦ (2 * Real.pi / ω) * (k : ℝ) + (-φ) / ω) atTop atTop :=
      Tendsto.atTop_add ((tendsto_const_mul_atTop_of_pos
        (div_pos (mul_pos two_pos Real.pi_pos) hω)).mpr tendsto_natCast_atTop_atTop)
        tendsto_const_nhds
    refine (Real.tendsto_exp_atTop.comp hlin).congr fun k ↦ ?_
    simp only [Function.comp_def, p]; congr 1; ring
  let C : ℝ := Real.exp (4 * Real.pi / ω)
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((hp_tendsto.eventually_gt_atTop 1).and
    (((tendsto_rpow_atTop hρ₁).comp hp_tendsto).eventually_gt_atTop (C + |μ|)))
  obtain ⟨hp1, hp_rpow_gt⟩ := hK K le_rfl
  set a₀ := p K; set b₀ := q K; set a₁ := p (K + 1); set b₁ := q (K + 1)
  have ha₀_pos : 0 < a₀ := hp_pos K; have hb₀_pos : 0 < b₀ := hq_pos K
  have ha₁_pos : 0 < a₁ := hp_pos (K + 1); have hb₁_pos : 0 < b₁ := hq_pos (K + 1)
  have ha₀b₀ : a₀ < b₀ := hpq K
  have hb₀a₁ : b₀ < a₁ := Real.exp_lt_exp.mpr
    (div_lt_div_of_pos_right (by push_cast; linarith [Real.pi_pos]) hω)
  have ha₁b₁ : a₁ < b₁ := hpq (K + 1)
  have hb₁_le_Ca₀ : b₁ ≤ C * a₀ := by
    have hb₁_eq : b₁ = Real.exp (3 * Real.pi / ω) * a₀ := by
      dsimp only [b₁, q, a₀, p]; rw [← Real.exp_add]; congr 1; push_cast
      field_simp [hω.ne']; ring
    rw [hb₁_eq]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hω.le))
      ha₀_pos.le
  have hθ_a₀ : ω * Real.log a₀ + φ = (K : ℝ) * (2 * Real.pi) := by
    dsimp only [a₀, p]; rw [Real.log_exp, mul_div_cancel₀ _ hω.ne']; ring
  have hθ_b₀ : ω * Real.log b₀ + φ = (K : ℝ) * (2 * Real.pi) + Real.pi := by
    dsimp only [b₀, q]; rw [Real.log_exp, mul_div_cancel₀ _ hω.ne']; ring
  have hθ_a₁ : ω * Real.log a₁ + φ = ((K + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
    dsimp only [a₁, p]; rw [Real.log_exp, mul_div_cancel₀ _ hω.ne']; push_cast; ring
  have hθ_b₁ : ω * Real.log b₁ + φ = ((K + 1 : ℕ) : ℝ) * (2 * Real.pi) + Real.pi := by
    dsimp only [b₁, q]; rw [Real.log_exp, mul_div_cancel₀ _ hω.ne']; push_cast; ring
  have h_rpow_ge_any : ∀ {x : ℝ}, a₀ ≤ x → b₁ + |μ| ≤ x ^ ρ := by
    intro x hx
    have hx_pos : 0 < x := ha₀_pos.trans_le hx
    have hx_rpow_gt : C + |μ| < x ^ (ρ - 1) :=
      hp_rpow_gt.trans_le (Real.rpow_le_rpow ha₀_pos.le hx hρ₁.le)
    have hmul : (C + |μ|) * a₀ ≤ x ^ (ρ - 1) * x :=
      mul_le_mul hx_rpow_gt.le hx ha₀_pos.le (by positivity)
    have hrpow_x : x ^ (ρ - 1) * x = x ^ ρ := by
      calc x ^ (ρ - 1) * x = x ^ (ρ - 1) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = x ^ ((ρ - 1) + 1) := (Real.rpow_add hx_pos _ _).symm
        _ = x ^ ρ := by ring_nf
    have h_abs_le : |μ| ≤ |μ| * a₀ := le_mul_of_one_le_right (abs_nonneg μ) hp1.le
    calc b₁ + |μ| ≤ C * a₀ + |μ| := add_le_add_left hb₁_le_Ca₀ _
      _ ≤ C * a₀ + |μ| * a₀ := add_le_add_right h_abs_le (C * a₀)
      _ = (C + |μ|) * a₀ := by ring
      _ ≤ x ^ (ρ - 1) * x := hmul
      _ = x ^ ρ := hrpow_x
  have hlt_b₁ : a₀ < b₁ := ha₀b₀.trans (hb₀a₁.trans ha₁b₁)
  have hfa₀ : b₁ ≤ saddleFocusMap μ ρ ω φ a₀ := by
    rw [saddleFocusMap_of_pos ha₀_pos, oneSidedSaddleFocusMap_apply,
      show Real.cos (ω * Real.log a₀ + φ) = 1 by rw [hθ_a₀, Real.cos_nat_mul_two_pi], mul_one]
    linarith [h_rpow_ge_any le_rfl, neg_abs_le μ]
  have hfb₀ : saddleFocusMap μ ρ ω φ b₀ ≤ a₀ := by
    rw [saddleFocusMap_of_pos hb₀_pos, oneSidedSaddleFocusMap_apply,
      show Real.cos (ω * Real.log b₀ + φ) = -1 by rw [hθ_b₀, Real.cos_nat_mul_two_pi_add_pi],
      mul_neg_one]
    linarith [h_rpow_ge_any ha₀b₀.le, le_abs_self μ]
  have hfa₁ : b₁ ≤ saddleFocusMap μ ρ ω φ a₁ := by
    rw [saddleFocusMap_of_pos ha₁_pos, oneSidedSaddleFocusMap_apply,
      show Real.cos (ω * Real.log a₁ + φ) = 1 by rw [hθ_a₁, Real.cos_nat_mul_two_pi], mul_one]
    linarith [h_rpow_ge_any (ha₀b₀.le.trans hb₀a₁.le), neg_abs_le μ]
  have hfb₁ : saddleFocusMap μ ρ ω φ b₁ ≤ a₀ := by
    rw [saddleFocusMap_of_pos hb₁_pos, oneSidedSaddleFocusMap_apply,
      show Real.cos (ω * Real.log b₁ + φ) = -1 by rw [hθ_b₁, Real.cos_nat_mul_two_pi_add_pi],
      mul_neg_one]
    linarith [h_rpow_ge_any (ha₀b₀.le.trans (hb₀a₁.le.trans ha₁b₁.le)), le_abs_self μ]
  have hcont0 : ContinuousOn (saddleFocusMap μ ρ ω φ) (Icc a₀ b₀) := fun x hx ↦
    (continuousAt_saddleFocusMap_of_ne_zero (ha₀_pos.trans_le hx.1).ne').continuousWithinAt
  have hcont1 : ContinuousOn (saddleFocusMap μ ρ ω φ) (Icc a₁ b₁) := fun x hx ↦
    (continuousAt_saddleFocusMap_of_ne_zero (ha₁_pos.trans_le hx.1).ne').continuousWithinAt
  exact ⟨a₀, b₀, a₁, b₁, hp1, ha₀b₀, hb₀a₁, ha₁b₁,
    isHorseshoePair_of_alternating_endpoints ha₀b₀ hb₀a₁ ha₁b₁
      (coversInterval_Icc_of_ge_of_le ha₀b₀.le hcont0 hfb₀ hfa₀)
      (coversInterval_Icc_of_ge_of_le ha₁b₁.le hcont1 hfb₁ hfa₁)⟩

/-- **All positive minimal periods above `1` for $\rho > 1$, $\omega > 0$**: for every $\mu, \phi$
and every $n \ge 1$, `saddleFocusMap μ ρ ω φ` possesses a periodic point $z > 1$ of minimal
period $n$ (and in particular a period-$3$ orbit forcing all periods in the Sharkovskii order). -/
theorem exists_minimalPeriod_eq_gt_one {μ ρ ω φ : ℝ} (hρ : 1 < ρ) (hω : 0 < ω)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ z : ℝ, 1 < z ∧ minimalPeriod (saddleFocusMap μ ρ ω φ) z = n := by
  obtain ⟨a₀, b₀, a₁, b₁, ha₀_gt1, ha₀b₀, hb₀a₁, _, hhorse⟩ :=
    exists_isHorseshoePair_saddleFocusMap_gt_one (μ := μ) (φ := φ) hρ hω
  obtain ⟨z, hz_union, hz_min⟩ :=
    exists_minimalPeriod_of_isHorseshoePair_gt_zero (zero_lt_one.trans ha₀_gt1)
      ha₀b₀ hb₀a₁ hhorse hn
  have hz_gt1 : 1 < z := by
    rcases hz_union with h0 | h1
    · exact ha₀_gt1.trans_le h0.1
    · exact (ha₀_gt1.trans (ha₀b₀.trans hb₀a₁)).trans_le h1.1
  exact ⟨z, hz_gt1, hz_min⟩

/-- **Persistent period-3 orbit above `1` and Sharkovskii ordering for $\rho > 1$, $\omega > 0$**:
`saddleFocusMap μ ρ ω φ` admits a point $z_3 > 1$ of minimal period $3$, and every period
$n \ge 1$ satisfies $3 \preceq_{\mathrm{Sh}} n$ in Sharkovskii's ordering and is realized by a
periodic orbit of `saddleFocusMap μ ρ ω φ` above $1$. -/
theorem exists_minimalPeriod_three_gt_one {μ ρ ω φ : ℝ} (hρ : 1 < ρ) (hω : 0 < ω) :
    (∃ z₃ : ℝ, 1 < z₃ ∧ minimalPeriod (saddleFocusMap μ ρ ω φ) z₃ = 3) ∧
      (∀ n : ℕ, 1 ≤ n → SharkovskiiLe 3 n ∧
        ∃ z : ℝ, 1 < z ∧ minimalPeriod (saddleFocusMap μ ρ ω φ) z = n) :=
  ⟨exists_minimalPeriod_eq_gt_one hρ hω (by decide),
    fun n hn ↦ ⟨sharkovskiiLe_of_three hn, exists_minimalPeriod_eq_gt_one hρ hω hn⟩⟩

/-- **Multistable coexistence of attracting orbits and persistent period-3 chaos inside the
purple stability window**:
for $1 < \rho$, $\omega > 0$, and $0 < \mu < \gamma_p(\rho, \omega)$, the orbit starting at
$x_1 = \mu$ converges to the unique stable fixed point
$x^* \in (0, \mathrm{envelopeRoot}\,\mu\,\rho]$ with vanishing normalized Lempel–Ziv complexity,
while `saddleFocusMap μ ρ ω φ` simultaneously possesses a point $z_3 > 1$ of minimal period $3$
distinct from $x^*$ (and points of every minimal period $n \ge 1$ in Sharkovskii's ordering). -/
theorem multistability_fixedPt_and_periodThree_of_lt_gammaP {μ ρ ω φ : ℝ} (hρ : 1 < ρ)
    (hω : 0 < ω) (hμ : 0 < μ) (hμp : μ < gammaP ρ ω) :
    (∃ xStar ∈ Ioc 0 (envelopeRoot μ ρ),
      IsFixedPt (saddleFocusMap μ ρ ω φ) xStar ∧
      |deriv (saddleFocusMap μ ρ ω φ) xStar| < 1 ∧
      Tendsto (fun n ↦ (saddleFocusMap μ ρ ω φ)^[n] μ) atTop (𝓝 xStar)) ∧
    (∃ z₃ : ℝ, 1 < z₃ ∧ minimalPeriod (saddleFocusMap μ ρ ω φ) z₃ = 3) ∧
    (∀ n : ℕ, 1 ≤ n → SharkovskiiLe 3 n ∧
      ∃ z : ℝ, 1 < z ∧ minimalPeriod (saddleFocusMap μ ρ ω φ) z = n) := by
  obtain ⟨xStar, hx_ioc, hx_fix, hx_deriv, _, _, hlim, _, _, _, _⟩ :=
    tendsto_iterate_mu_of_pos_lt_gammaP (φ := φ) hρ hω hμ hμp
  obtain ⟨hz3, hall⟩ := exists_minimalPeriod_three_gt_one (μ := μ) (φ := φ) hρ hω
  exact ⟨⟨xStar, hx_ioc, hx_fix, hx_deriv, hlim⟩, hz3, hall⟩

end HorseshoesAndMultistability

/-! ### 3. Concrete intended-domain non-vacuity checks -/

section NonVacuityChecks

/-- Concrete intended-domain non-vacuity for the purple stability window ($\rho = 3/2, \omega = 5$,
$\phi = 0$): `gammaP (3 / 2) 5 > 0`, so concrete $\mu > 0$ and $\mu < 0$ satisfy all purple-window,
Lyapunov-exponent, Lempel–Ziv, and multistability hypotheses simultaneously. -/
theorem purpleWindow_nonvacuous_three_halves_five :
    0 < gammaP (3 / 2 : ℝ) 5 ∧
    (∃ μ : ℝ, 0 < μ ∧ μ < gammaP (3 / 2 : ℝ) 5 ∧ μ < gammaG (3 / 2 : ℝ) ∧
      (∃ xStar ∈ Ioc 0 (envelopeRoot μ (3 / 2 : ℝ)),
        IsFixedPt (saddleFocusMap μ (3 / 2 : ℝ) 5 0) xStar ∧
        |deriv (saddleFocusMap μ (3 / 2 : ℝ) 5 0) xStar| < 1 ∧
        Tendsto (fun n ↦ (saddleFocusMap μ (3 / 2 : ℝ) 5 0)^[n] μ) atTop (𝓝 xStar)) ∧
      (∃ z₃ : ℝ, 1 < z₃ ∧ minimalPeriod (saddleFocusMap μ (3 / 2 : ℝ) 5 0) z₃ = 3)) ∧
    (∃ μ : ℝ, μ < 0 ∧ |μ| < gammaP (3 / 2 : ℝ) 5 ∧
      ∃ xStar ∈ Ioc 0 (envelopeRoot |μ| (3 / 2 : ℝ)),
        minimalPeriod (saddleFocusMap μ (3 / 2 : ℝ) 5 0) xStar = 2 ∧
        Tendsto (fun k ↦ (saddleFocusMap μ (3 / 2 : ℝ) 5 0)^[2 * k] μ) atTop (𝓝 (-xStar)) ∧
        Tendsto (fun k ↦ (saddleFocusMap μ (3 / 2 : ℝ) 5 0)^[2 * k + 1] μ) atTop (𝓝 xStar)) := by
  have hρ : (1 : ℝ) < 3 / 2 := by norm_num
  have hω : (0 : ℝ) < 5 := by norm_num
  have hgp_pos : 0 < gammaP (3 / 2 : ℝ) 5 := gammaP_pos hρ 5
  have hgp_lt_gg : gammaP (3 / 2 : ℝ) 5 < gammaG (3 / 2 : ℝ) := gammaP_lt_gammaG hρ hω
  set μ₀ : ℝ := gammaP (3 / 2 : ℝ) 5 / 2
  have hμ₀_pos : 0 < μ₀ := half_pos hgp_pos
  have hμ₀_lt : μ₀ < gammaP (3 / 2 : ℝ) 5 := half_lt_self hgp_pos
  have hμ₀_lt_g : μ₀ < gammaG (3 / 2 : ℝ) := hμ₀_lt.trans hgp_lt_gg
  obtain ⟨hfix, hz3, _⟩ :=
    multistability_fixedPt_and_periodThree_of_lt_gammaP (φ := 0) hρ hω hμ₀_pos hμ₀_lt
  have hneg_lt : -μ₀ < 0 := neg_lt_zero.mpr hμ₀_pos
  have hneg_abs : |-μ₀| < gammaP (3 / 2 : ℝ) 5 := by rwa [abs_neg, abs_of_pos hμ₀_pos]
  obtain ⟨yStar, hy_ioc, _, _, hy_min2, _, hy_even, hy_odd, _⟩ :=
    tendsto_even_odd_iterate_mu_of_neg_lt_gammaP (φ := 0) hρ hω hneg_lt hneg_abs
  exact ⟨hgp_pos,
    ⟨μ₀, hμ₀_pos, hμ₀_lt, hμ₀_lt_g, hfix, hz3⟩,
    ⟨-μ₀, hneg_lt, hneg_abs, yStar, hy_ioc, hy_min2, hy_even, hy_odd⟩⟩

/-- Concrete intended-domain non-vacuity for the Shilnikov regime ($\rho = 1/2, \omega = 10$,
$\phi = 0$): global invariant bound and Shilnikov horseshoe realization of every minimal period
$n \ge 1$ in $(0, 1)$. -/
theorem shilnikovWindow_nonvacuous_half_ten :
    (∀ μ : ℝ, ∀ n : ℕ, |(saddleFocusMap μ (1 / 2 : ℝ) 10 0)^[n] μ| ≤
      shilnikovBound μ (1 / 2 : ℝ)) ∧
    (∀ n : ℕ, 1 ≤ n →
      ∃ z ∈ Ioo (0 : ℝ) 1, minimalPeriod (saddleFocusMap 0 (1 / 2 : ℝ) 10 0) z = n) :=
  ⟨fun _ n ↦ abs_iterate_saddleFocusMap_le_shilnikovBound (by norm_num) (by norm_num) n,
    fun _ hn ↦ exists_minimalPeriod_eq_saddleFocusMap_zero (by norm_num) (by norm_num)
      (by norm_num) 0 zero_lt_one hn⟩

end NonVacuityChecks

end Papers.arxiv_2307_14518
end
