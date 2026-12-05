module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blanquicett, Janko Gravner, David
   Sivakoff, Luke Wilson, "Two-dimensional supercritical growth dynamics with one-dimensional
   nucleation", arXiv:2305.04378, https://arxiv.org/abs/2305.04378v1, DOI:
   https://doi.org/10.1214/25-aap2198. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.ENatENNReal
public import Papers.arxiv_2305_04378.GrowthProperties
public import Papers.arxiv_2305_04378.ProbBounds

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic

/-!
# Critical Power Exponents, Comparison Bridges, and Set-Bernoulli Percolation Tools

This module bridges the cross-neighborhood growth dynamics with the small-probability asymptotic
framework and proves the foundational comparison lemmas and threshold-1 bootstrap percolation:

1. **Critical powers and critical length**: `IsLowerPower`, `IsUpperPower`, `IsCriticalPower`,
   `IsPureCriticalPower`, `criticalLength`, monotonicity under zero-set inclusion, and transpose
   invariance.
2. **Easy box-spanning and periodic-density bridges**: `lemma-ub-easy` (upper bound from
   $0$-boundary box spanning at time $C n$) and `lemma-lb-easy` (lower bound $T \ge n / (2 \rho)$
   and non-spanning from low periodic-boundary density via torus translation invariance).
3. **Threshold-$1$ bootstrap percolation (`r = 1`)**: `isPureCriticalPower_bootstrapZeroSet_one`
   proving $\gamma_c = 1 / 2$ (pure) for all $\rho \ge 1$.

## Main declarations

- `Papers.arxiv_2305_04378.IsLowerPower`, `Papers.arxiv_2305_04378.IsUpperPower`,
  `Papers.arxiv_2305_04378.IsCriticalPower`, `Papers.arxiv_2305_04378.IsPureCriticalPower`,
  `Papers.arxiv_2305_04378.criticalLength`.
- `Papers.arxiv_2305_04378.withHighProb_crossOriginHitTime_le_of_isBoxSpannedAt`,
  `Papers.arxiv_2305_04378.stochLe_crossOriginHitTime_of_withHighProb_isBoxSpannedAt`,
  `Papers.arxiv_2305_04378.withHighProb_crossOriginHitTime_ge_of_periodic_density`,
  `Papers.arxiv_2305_04378.stochGe_crossOriginHitTime_of_periodic_density`,
  `Papers.arxiv_2305_04378.not_isBoxSpanned_prob_tendsto_zero_of_periodic_density`.
- `Papers.arxiv_2305_04378.isPureCriticalPower_bootstrapZeroSet_one`.

## Source correspondence

`lng2.tex` (`arXiv:2305.04378v1`):
- `\label{sec-intro}` (lines 343–351, 409–438): $T$, $L_c$, lower/upper/critical/pure critical
  powers.
- `\label{sec-prelim}` (`\label{lemma-ub-easy}`, lines 624–648):
  $0$-boundary spanning upper bound and periodic-boundary lower bound.
- `\label{sec-examples}` and `\label{table-bp}` (lines 687–689, 980): $r = 1$ bootstrap percolation
  with $\gamma_c = 1/2$ pure.

## Formalization Notes

None (in `criticalLength`, the vacuous empty box $n = 0$ is excluded by requiring $1 \le n$).
-/

public section

namespace Papers.arxiv_2305_04378

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Finset unitInterval

/-! ### 1. Critical powers, critical length, and structural comparison -/

section CriticalPowers

/-- $\gamma > 0$ is a lower power for $(\mathcal{Z}, \rho)$ if
$T \gtrsim p^{-(\gamma - \varepsilon)}$ for every $\varepsilon > 0$. -/
def IsLowerPower (Z : Set (ℕ × ℕ)) (ρ : ℕ) (γ : ℝ) : Prop :=
  0 < γ ∧ ∀ ε > 0, StochGe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
    (fun _ ξ₀ ↦ (crossOriginHitTime Z ρ ξ₀ : ℝ≥0∞)) (fun p ↦ (p : ℝ) ^ (-(γ - ε)))

/-- $\gamma > 0$ is an upper power for $(\mathcal{Z}, \rho)$ if
$T \lesssim p^{-(\gamma + \varepsilon)}$ for every $\varepsilon > 0$. -/
def IsUpperPower (Z : Set (ℕ × ℕ)) (ρ : ℕ) (γ : ℝ) : Prop :=
  0 < γ ∧ ∀ ε > 0, StochLe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
    (fun _ ξ₀ ↦ (crossOriginHitTime Z ρ ξ₀ : ℝ≥0∞)) (fun p ↦ (p : ℝ) ^ (-(γ + ε)))

/-- $\gamma$ is the critical power for $(\mathcal{Z}, \rho)$ if it is both a lower power and an
upper power. -/
def IsCriticalPower (Z : Set (ℕ × ℕ)) (ρ : ℕ) (γ : ℝ) : Prop :=
  IsLowerPower Z ρ γ ∧ IsUpperPower Z ρ γ

/-- $\gamma$ is the pure critical power for $(\mathcal{Z}, \rho)$ if it is a critical power and
$T \asymp p^{-\gamma}$. -/
def IsPureCriticalPower (Z : Set (ℕ × ℕ)) (ρ : ℕ) (γ : ℝ) : Prop :=
  IsCriticalPower Z ρ γ ∧ StochAsymp (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
    (fun _ ξ₀ ↦ (crossOriginHitTime Z ρ ξ₀ : ℝ≥0∞)) (fun p ↦ (p : ℝ) ^ (-γ))

theorem isLowerPower_def (Z : Set (ℕ × ℕ)) (ρ : ℕ) (γ : ℝ) :
    IsLowerPower Z ρ γ ↔ 0 < γ ∧ ∀ ε > 0, StochGe
      (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime Z ρ ξ₀ : ℝ≥0∞)) (fun p ↦ (p : ℝ) ^ (-(γ - ε))) := by
  exact Iff.rfl

theorem isUpperPower_def (Z : Set (ℕ × ℕ)) (ρ : ℕ) (γ : ℝ) :
    IsUpperPower Z ρ γ ↔ 0 < γ ∧ ∀ ε > 0, StochLe
      (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime Z ρ ξ₀ : ℝ≥0∞)) (fun p ↦ (p : ℝ) ^ (-(γ + ε))) := by
  exact Iff.rfl

theorem isCriticalPower_def (Z : Set (ℕ × ℕ)) (ρ : ℕ) (γ : ℝ) :
    IsCriticalPower Z ρ γ ↔ IsLowerPower Z ρ γ ∧ IsUpperPower Z ρ γ := by exact Iff.rfl

theorem isPureCriticalPower_def (Z : Set (ℕ × ℕ)) (ρ : ℕ) (γ : ℝ) :
    IsPureCriticalPower Z ρ γ ↔ IsCriticalPower Z ρ γ ∧
      StochAsymp (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
        (fun _ ξ₀ ↦ (crossOriginHitTime Z ρ ξ₀ : ℝ≥0∞)) (fun p ↦ (p : ℝ) ^ (-γ)) := by
  exact Iff.rfl

theorem isPureCriticalPower_of_stochAsymp {Z : Set (ℕ × ℕ)} {ρ : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (hasymp : StochAsymp (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime Z ρ ξ₀ : ℝ≥0∞)) (fun p ↦ (p : ℝ) ^ (-γ))) :
    IsPureCriticalPower Z ρ γ := by
  rw [isPureCriticalPower_def, isCriticalPower_def, isLowerPower_def, isUpperPower_def]
  have hle : StochLe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime Z ρ ξ₀ : ℝ≥0∞)) (fun p ↦ (p : ℝ) ^ (-γ)) :=
    (stochAsymp_def _ _ _).mp hasymp |>.1
  have hge : StochGe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime Z ρ ξ₀ : ℝ≥0∞)) (fun p ↦ (p : ℝ) ^ (-γ)) :=
    (stochAsymp_def _ _ _).mp hasymp |>.2
  refine ⟨⟨⟨hγ, fun ε hε ↦ ?_⟩, ⟨hγ, fun ε hε ↦ ?_⟩⟩, hasymp⟩
  · refine hge.mono_scale (eventually_pos_smallProbFilter.mono fun p hp ↦ ?_)
    exact Real.rpow_le_rpow_of_exponent_ge hp (unitInterval.le_one p) (by linarith)
  · rw [stochLe_def] at hle ⊢
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hle
      (Eventually.of_forall fun _ ↦ limsup_measureReal_nonneg_smallProbFilter _) ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with c hc
    refine limsup_measureReal_mono_smallProbFilter
      (eventually_pos_smallProbFilter.mono fun p hp _ hω ↦ hω.mono le_rfl ?_)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hp (unitInterval.le_one p) (by linarith)) hc.le

theorem crossOriginHitTime_anti_zeroSet {Z₁ Z₂ : Set (ℕ × ℕ)} (hZ₁ : IsLowerSet Z₁)
    (hsub : Z₁ ⊆ Z₂) (ρ : ℕ) (ξ₀ : Set (ℤ × ℤ)) :
    crossOriginHitTime Z₁ ρ ξ₀ ≤ crossOriginHitTime Z₂ ρ ξ₀ := by
  rw [crossOriginHitTime_def Z₂ ρ ξ₀]
  refine le_iInf fun t ↦ le_iInf fun ht ↦ ?_
  rw [crossOriginHitTime_le_coe_iff]
  exact crossGrowth_anti_zeroSet hZ₁ hsub ρ ξ₀ t ht

theorem IsLowerPower.mono_zeroSet {Z₁ Z₂ : Set (ℕ × ℕ)} (hZ₁ : IsLowerSet Z₁)
    (hsub : Z₁ ⊆ Z₂) {ρ : ℕ} {γ : ℝ} (h : IsLowerPower Z₁ ρ γ) : IsLowerPower Z₂ ρ γ := by
  rw [isLowerPower_def] at h ⊢
  refine ⟨h.1, fun ε hε ↦ (h.2 ε hε).mono (Eventually.of_forall fun _ ξ₀ ↦ ?_)⟩
  exact ENat.toENNReal_mono (crossOriginHitTime_anti_zeroSet hZ₁ hsub ρ ξ₀)

theorem IsUpperPower.mono_zeroSet {Z₁ Z₂ : Set (ℕ × ℕ)} (hZ₁ : IsLowerSet Z₁)
    (hsub : Z₁ ⊆ Z₂) {ρ : ℕ} {γ : ℝ} (h : IsUpperPower Z₂ ρ γ) : IsUpperPower Z₁ ρ γ := by
  rw [isUpperPower_def] at h ⊢
  refine ⟨h.1, fun ε hε ↦ (h.2 ε hε).mono (Eventually.of_forall fun _ ξ₀ ↦ ?_)⟩
  exact ENat.toENNReal_mono (crossOriginHitTime_anti_zeroSet hZ₁ hsub ρ ξ₀)

/-- Pushing `setBer(Set.univ, p)` forward along any bijection $f : \iota \to \iota$ leaves it
invariant. -/
theorem map_image_setBernoulli_univ_of_bijective {ι : Type*} {f : ι → ι}
    (hf : Function.Bijective f) (p : unitInterval) :
    (setBer((Set.univ : Set ι), p)).map (Set.image f) = setBer((Set.univ : Set ι), p) := by
  rw [map_image_setBernoulli_of_injective hf.injective Set.univ p,
    Set.image_univ, hf.surjective.range_eq]

theorem crossOriginHitTime_preimage_swap (Z : Set (ℕ × ℕ)) (ρ : ℕ) (ξ₀ : Set (ℤ × ℤ)) :
    crossOriginHitTime (Prod.swap ⁻¹' Z) ρ (Prod.swap '' ξ₀) = crossOriginHitTime Z ρ ξ₀ := by
  simp_rw [crossOriginHitTime_def, crossGrowth_swap_image]
  refine iInf_congr fun t ↦ iInf_congr_Prop ?_ fun _ ↦ rfl
  exact ⟨fun ⟨x, hx, h0⟩ ↦ (show x = (0, 0) from Prod.swap_eq_iff_eq_swap.mp h0) ▸ hx,
    fun h ↦ ⟨(0, 0), h, rfl⟩⟩

theorem crossGrowth_add_image_eq (Z : Set (ℕ × ℕ)) (ρ : ℕ) (v : ℤ × ℤ)
    (ξ₀ : Set (ℤ × ℤ)) :
    ∀ t, v ∈ crossGrowth Z ρ ((· + v) '' ξ₀) t ↔ (0, 0) ∈ crossGrowth Z ρ ξ₀ t := by
  intro t
  rw [crossGrowth_add_image]
  refine ⟨fun ⟨x, hx, hv⟩ ↦ ?_, fun h ↦ ⟨(0, 0), h, zero_add v⟩⟩
  have h1 := congrArg Prod.fst hv
  have h2 := congrArg Prod.snd hv
  have hxeq : x = (0, 0) := by ext <;> dsimp at h1 h2 ⊢ <;> omega
  exact hxeq ▸ hx

theorem isLowerPower_preimage_swap_iff (Z : Set (ℕ × ℕ)) (ρ : ℕ) (γ : ℝ) :
    IsLowerPower (Prod.swap ⁻¹' Z) ρ γ ↔ IsLowerPower Z ρ γ := by
  have hbi : Function.Bijective (Prod.swap : ℤ × ℤ → ℤ × ℤ) := Prod.swap_bijective
  have hmeas : Measurable (Set.image (Prod.swap : ℤ × ℤ → ℤ × ℤ)) :=
    measurable_image_set_of_injective hbi.injective
  have heq : ∀ p c a, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      {ξ₀ | ennrealLeReal (crossOriginHitTime (Prod.swap ⁻¹' Z) ρ ξ₀ : ℝ≥0∞) (c * a)} =
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | ennrealLeReal (crossOriginHitTime Z ρ ξ₀ : ℝ≥0∞) (c * a)} := by
    intro p c a
    have hm : MeasurableSet
        {ξ₀ : Set (ℤ × ℤ) | ennrealLeReal
          (crossOriginHitTime (Prod.swap ⁻¹' Z) ρ ξ₀ : ℝ≥0∞) (c * a)} :=
      measurableSet_ennrealLeReal
        ((measurable_of_countable _).comp (measurable_crossOriginHitTime _ _)) (c * a)
    calc
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
          {ξ₀ | ennrealLeReal (crossOriginHitTime (Prod.swap ⁻¹' Z) ρ ξ₀ : ℝ≥0∞) (c * a)}
        = ((setBer((Set.univ : Set (ℤ × ℤ)), p)).map (Set.image Prod.swap)).real
            {ξ₀ | ennrealLeReal (crossOriginHitTime (Prod.swap ⁻¹' Z) ρ ξ₀ : ℝ≥0∞) (c * a)} := by
            rw [map_image_setBernoulli_univ_of_bijective hbi p]
      _ = (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
            (Set.image Prod.swap ⁻¹'
              {ξ₀ | ennrealLeReal (crossOriginHitTime (Prod.swap ⁻¹' Z) ρ ξ₀ : ℝ≥0∞) (c * a)}) :=
            map_measureReal_apply hmeas hm
      _ = (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
            {ξ₀ | ennrealLeReal (crossOriginHitTime Z ρ ξ₀ : ℝ≥0∞) (c * a)} := by
            congr 1; ext ξ₀; simp [crossOriginHitTime_preimage_swap]
  simp only [isLowerPower_def, stochGe_def, heq]

theorem isUpperPower_preimage_swap_iff (Z : Set (ℕ × ℕ)) (ρ : ℕ) (γ : ℝ) :
    IsUpperPower (Prod.swap ⁻¹' Z) ρ γ ↔ IsUpperPower Z ρ γ := by
  have hbi : Function.Bijective (Prod.swap : ℤ × ℤ → ℤ × ℤ) := Prod.swap_bijective
  have hmeas : Measurable (Set.image (Prod.swap : ℤ × ℤ → ℤ × ℤ)) :=
    measurable_image_set_of_injective hbi.injective
  have heq : ∀ p c a, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      {ξ₀ | ennrealGeReal (crossOriginHitTime (Prod.swap ⁻¹' Z) ρ ξ₀ : ℝ≥0∞) (c * a)} =
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | ennrealGeReal (crossOriginHitTime Z ρ ξ₀ : ℝ≥0∞) (c * a)} := by
    intro p c a
    have hm : MeasurableSet
        {ξ₀ : Set (ℤ × ℤ) | ennrealGeReal
          (crossOriginHitTime (Prod.swap ⁻¹' Z) ρ ξ₀ : ℝ≥0∞) (c * a)} :=
      measurableSet_ennrealGeReal
        ((measurable_of_countable _).comp (measurable_crossOriginHitTime _ _)) (c * a)
    calc
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
          {ξ₀ | ennrealGeReal (crossOriginHitTime (Prod.swap ⁻¹' Z) ρ ξ₀ : ℝ≥0∞) (c * a)}
        = ((setBer((Set.univ : Set (ℤ × ℤ)), p)).map (Set.image Prod.swap)).real
            {ξ₀ | ennrealGeReal (crossOriginHitTime (Prod.swap ⁻¹' Z) ρ ξ₀ : ℝ≥0∞) (c * a)} := by
            rw [map_image_setBernoulli_univ_of_bijective hbi p]
      _ = (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
            (Set.image Prod.swap ⁻¹'
              {ξ₀ | ennrealGeReal (crossOriginHitTime (Prod.swap ⁻¹' Z) ρ ξ₀ : ℝ≥0∞) (c * a)}) :=
            map_measureReal_apply hmeas hm
      _ = (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
            {ξ₀ | ennrealGeReal (crossOriginHitTime Z ρ ξ₀ : ℝ≥0∞) (c * a)} := by
            congr 1; ext ξ₀; simp [crossOriginHitTime_preimage_swap]
  simp only [isUpperPower_def, stochLe_def, heq]

/-- Critical length $L_c = \inf \{n \ge 1 : \mathbb{P}(B_n \text{ is spanned}) \ge 1 / 2\}$,
excluding the degenerate empty box $n = 0$. -/
noncomputable def criticalLength (Z : Set (ℕ × ℕ)) (ρ : ℕ) (p : unitInterval) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : 1 ≤ n)
    (_ : (1 / 2 : ℝ) ≤ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ | IsBoxSpanned Z ρ n ξ₀}),
    (n : ℕ∞)

theorem criticalLength_def (Z : Set (ℕ × ℕ)) (ρ : ℕ) (p : unitInterval) :
    criticalLength Z ρ p = ⨅ (n : ℕ) (_ : 1 ≤ n)
      (_ : (1 / 2 : ℝ) ≤
        (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ | IsBoxSpanned Z ρ n ξ₀}), (n : ℕ∞) := by
  rfl

theorem criticalLength_le_of_half_le_prob {Z : Set (ℕ × ℕ)} {ρ n : ℕ} {p : unitInterval}
    (hn : 1 ≤ n) (hprob : (1 / 2 : ℝ) ≤
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ | IsBoxSpanned Z ρ n ξ₀}) :
    criticalLength Z ρ p ≤ (n : ℕ∞) := by
  rw [criticalLength_def]
  exact (iInf_le _ n).trans ((iInf_le _ hn).trans (iInf_le _ hprob))

theorem le_criticalLength_of_forall_lt {Z : Set (ℕ × ℕ)} {ρ m : ℕ} {p : unitInterval}
    (h : ∀ n : ℕ, 1 ≤ n → n < m →
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ | IsBoxSpanned Z ρ n ξ₀} < 1 / 2) :
    (m : ℕ∞) ≤ criticalLength Z ρ p := by
  rw [criticalLength_def]
  refine le_iInf fun n ↦ le_iInf fun hn ↦ le_iInf fun hprob ↦ ?_
  exact Nat.cast_le.mpr (not_lt.mp fun hlt ↦ not_le_of_gt (h n hn hlt) hprob)

end CriticalPowers

/-! ### 2. Box-spanning and periodic-density bounds (`lemma-ub-easy`, `lemma-lb-easy`) -/

section BoxAndPeriodicBounds

theorem crossGrowthOn_add_image (Z : Set (ℕ × ℕ)) (ρ : ℕ) (v : ℤ × ℤ) (S ξ₀ : Set (ℤ × ℤ))
    (t : ℕ) :
    crossGrowthOn Z ρ ((· + v) '' S) ((· + v) '' ξ₀) t =
      (· + v) '' crossGrowthOn Z ρ S ξ₀ t := by
  have hinj : Function.Injective (· + v : ℤ × ℤ → ℤ × ℤ) := add_left_injective v
  induction t with
  | zero => simp only [crossGrowthOn_zero, Set.image_inter hinj]
  | succ t ih =>
    rw [crossGrowthOn_succ, ih, crossGrowthOn_succ, Set.image_inter hinj]
    congr 1
    have hstep := crossGrowth_add_image Z ρ v (crossGrowthOn Z ρ S ξ₀ t) 1
    simpa [crossGrowth_succ, crossGrowth_zero] using hstep

theorem crossOriginHitTime_le_of_mem_crossGrowthOn {Z : Set (ℕ × ℕ)} (hZ : IsLowerSet Z)
    {ρ t : ℕ} {S ξ₀ : Set (ℤ × ℤ)} (hmem : (0, 0) ∈ crossGrowthOn Z ρ S ξ₀ t) :
    crossOriginHitTime Z ρ ξ₀ ≤ (t : ℕ∞) := by
  rw [crossOriginHitTime_le_coe_iff]
  exact crossGrowthOn_subset_crossGrowth hZ ρ S ξ₀ t hmem

theorem crossOriginHitTime_le_of_isBoxSpannedAt {Z : Set (ℕ × ℕ)} (hZ : IsLowerSet Z)
    {ρ n t : ℕ} (hn : 1 ≤ n) {ξ₀ : Set (ℤ × ℤ)} (hspan : IsBoxSpannedAt Z ρ n t ξ₀) :
    crossOriginHitTime Z ρ ξ₀ ≤ (t : ℕ∞) := by
  rw [isBoxSpannedAt_def] at hspan
  refine crossOriginHitTime_le_of_mem_crossGrowthOn hZ
    (S := (latticeBox2D n : Set (ℤ × ℤ))) ?_
  rw [hspan, Finset.mem_coe, mem_latticeBox2D]
  omega

/-- **`\label{lemma-ub-easy}` (`WithHighProb` form)**: if $1 \le n(p)$, $t(p) \le C \, n(p)$, and
$B_{n(p)}$ is spanned at time $t(p)$ with high probability, then $T \le C \, n(p)$ with high
probability. -/
theorem withHighProb_crossOriginHitTime_le_of_isBoxSpannedAt {Z : Set (ℕ × ℕ)} (hZ : IsLowerSet Z)
    {ρ : ℕ} {n t : unitInterval → ℕ} {C : ℝ}
    (hn : ∀ᶠ p in smallProbFilter, 1 ≤ n p)
    (ht : ∀ᶠ p in smallProbFilter, (t p : ℝ) ≤ C * (n p : ℝ))
    (hspan : WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ↦ {ξ₀ | IsBoxSpannedAt Z ρ (n p) (t p) ξ₀})) :
    WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ↦ {ξ₀ | ennrealLeReal (crossOriginHitTime Z ρ ξ₀ : ℝ≥0∞) (C * (n p : ℝ))}) := by
  have hm_span : ∀ p, MeasurableSet {ξ₀ : Set (ℤ × ℤ) | IsBoxSpannedAt Z ρ (n p) (t p) ξ₀} :=
    fun p ↦ measurableSet_isBoxSpannedAt Z ρ (n p) (t p)
  have hm_hit : ∀ p, MeasurableSet
      {ξ₀ : Set (ℤ × ℤ) | ennrealLeReal (crossOriginHitTime Z ρ ξ₀ : ℝ≥0∞) (C * (n p : ℝ))} :=
    fun p ↦ measurableSet_ennrealLeReal
      ((measurable_of_countable _).comp (measurable_crossOriginHitTime Z ρ)) _
  rw [withHighProb_iff_tendsto_compl_zero (Eventually.of_forall hm_hit)]
  refine tendsto_measureReal_zero_of_eventually_subset
    ((withHighProb_iff_tendsto_compl_zero (Eventually.of_forall hm_span)).mp hspan) ?_
  filter_upwards [hn, ht] with p hpn hpt ξ₀ hnot_hit hsp
  apply hnot_hit
  have hle_t := crossOriginHitTime_le_of_isBoxSpannedAt hZ hpn hsp
  have hnn : 0 ≤ C * (n p : ℝ) := (Nat.cast_nonneg (t p)).trans hpt
  refine (ennrealLeReal_of_nonneg hnn).mpr ?_
  calc
    (crossOriginHitTime Z ρ ξ₀ : ℝ≥0∞) ≤ ((t p : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_mono hle_t
    _ = (t p : ℝ≥0∞) := ENat.toENNReal_coe (t p)
    _ = ENNReal.ofReal (t p : ℝ) := (ENNReal.ofReal_natCast (t p)).symm
    _ ≤ ENNReal.ofReal (C * (n p : ℝ)) := ENNReal.ofReal_le_ofReal hpt

/-- **`\label{lemma-ub-easy}` (`StochLe` form)**: if $1 \le n(p)$, $0 < n(p)$ eventually, and
$B_{n(p)}$ is spanned at time $\lfloor C \, n(p) \rfloor_+$ with high probability, then
$T \lesssim n(p)$. -/
theorem stochLe_crossOriginHitTime_of_withHighProb_isBoxSpannedAt {Z : Set (ℕ × ℕ)}
    (hZ : IsLowerSet Z) {ρ : ℕ} {n t : unitInterval → ℕ} {C : ℝ}
    (hn : ∀ᶠ p in smallProbFilter, 1 ≤ n p)
    (ht : ∀ᶠ p in smallProbFilter, (t p : ℝ) ≤ C * (n p : ℝ))
    (hspan : WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ↦ {ξ₀ | IsBoxSpannedAt Z ρ (n p) (t p) ξ₀})) :
    StochLe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime Z ρ ξ₀ : ℝ≥0∞)) (fun p ↦ (n p : ℝ)) := by
  have ha : ∀ᶠ p in smallProbFilter, (0 : ℝ) < (n p : ℝ) :=
    hn.mono fun _ h ↦ Nat.cast_pos.mpr h
  have hm : ∀ᶠ p in smallProbFilter,
      MeasurableSet {ξ₀ | ennrealLeReal (crossOriginHitTime Z ρ ξ₀ : ℝ≥0∞) (C * (n p : ℝ))} :=
    Eventually.of_forall fun p ↦ measurableSet_ennrealLeReal
      ((measurable_of_countable _).comp (measurable_crossOriginHitTime Z ρ)) _
  exact stochLe_of_withHighProb_le ha hm
    (withHighProb_crossOriginHitTime_le_of_isBoxSpannedAt hZ hn ht hspan)

theorem probReal_mem_crossGrowthPeriodicInf_eq (Z : Set (ℕ × ℕ)) (ρ n : ℕ) (p : unitInterval)
    {x : ℤ × ℤ} (hx : x ∈ latticeBox2D n) :
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | x ∈ crossGrowthPeriodicInf Z ρ n ξ₀} =
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | ((0 : ℤ), (0 : ℤ)) ∈ crossGrowthPeriodicInf Z ρ n ξ₀} := by
  have hn : (0 : ℤ) < (n : ℤ) := by rw [mem_latticeBox2D] at hx; omega
  have h0B : ((0 : ℤ), (0 : ℤ)) ∈ (latticeBox2D n : Set (ℤ × ℤ)) := by
    rw [Finset.mem_coe, mem_latticeBox2D]; omega
  have hshift0 : torusShift2D n x (0, 0) = x := by
    rw [torusShift2D_def]; simp only [h0B, ↓reduceIte, zero_add]
    rw [mem_latticeBox2D] at hx
    ext <;> [exact Int.emod_eq_of_lt hx.1.1 hx.1.2; exact Int.emod_eq_of_lt hx.2.1 hx.2.2]
  have hbi := torusShift2D_bijective n x
  have hmeas := measurable_image_set_of_injective hbi.injective
  have hm : MeasurableSet {ξ₀ : Set (ℤ × ℤ) | x ∈ crossGrowthPeriodicInf Z ρ n ξ₀} :=
    measurableSet_mem_crossGrowthPeriodicInf Z ρ n x
  calc
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ | x ∈ crossGrowthPeriodicInf Z ρ n ξ₀}
      = ((setBer((Set.univ : Set (ℤ × ℤ)), p)).map (Set.image (torusShift2D n x))).real
          {ξ₀ | x ∈ crossGrowthPeriodicInf Z ρ n ξ₀} := by
          rw [map_image_setBernoulli_univ_of_bijective hbi p]
    _ = (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
          (Set.image (torusShift2D n x) ⁻¹' {ξ₀ | x ∈ crossGrowthPeriodicInf Z ρ n ξ₀}) :=
          map_measureReal_apply hmeas hm
    _ = (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
          {ξ₀ | ((0 : ℤ), (0 : ℤ)) ∈ crossGrowthPeriodicInf Z ρ n ξ₀} := by
          congr 1; ext ξ₀
          simp only [Set.mem_preimage, Set.mem_ofPred_eq,
            crossGrowthPeriodicInf_torusShift2D_image]
          refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun h0 ↦ ⟨(0, 0), h0, hshift0⟩⟩
          exact (hbi.injective (hyx.trans hshift0.symm)) ▸ hy

theorem probReal_mem_crossGrowthPeriodicInf_zero_le {Z : Set (ℕ × ℕ)} {ρ n : ℕ}
    (hn : 1 ≤ n) (p : unitInterval) {ε : ℝ} (hε : 0 < ε) :
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | ((0 : ℤ), (0 : ℤ)) ∈ crossGrowthPeriodicInf Z ρ n ξ₀} ≤
      ε + (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | ε * (n : ℝ) ^ 2 ≤ ((crossGrowthPeriodicInf Z ρ n ξ₀).ncard : ℝ)} := by
  let μ := setBer((Set.univ : Set (ℤ × ℤ)), p)
  let A : ℤ × ℤ → Set (Set (ℤ × ℤ)) := fun x ↦ {ξ₀ | x ∈ crossGrowthPeriodicInf Z ρ n ξ₀}
  have hmA : ∀ x, MeasurableSet (A x) := fun x ↦ measurableSet_mem_crossGrowthPeriodicInf Z ρ n x
  let N : Set (ℤ × ℤ) → ℝ := fun ξ₀ ↦ ((crossGrowthPeriodicInf Z ρ n ξ₀).ncard : ℝ)
  have hN_eq : N = fun ξ₀ ↦ ∑ x ∈ latticeBox2D n, (A x).indicator (1 : Set (ℤ × ℤ) → ℝ) ξ₀ := by
    ext ξ₀
    have hsub : crossGrowthPeriodicInf Z ρ n ξ₀ ⊆ (latticeBox2D n : Set (ℤ × ℤ)) :=
      crossGrowthPeriodicInf_subset Z ρ n ξ₀
    have hinter : (latticeBox2D n : Set (ℤ × ℤ)) ∩ crossGrowthPeriodicInf Z ρ n ξ₀ =
        crossGrowthPeriodicInf Z ρ n ξ₀ := Set.inter_eq_right.mpr hsub
    have hfin : (crossGrowthPeriodicInf Z ρ n ξ₀).Finite :=
      (latticeBox2D n).finite_toSet.subset hsub
    classical
    calc
      N ξ₀ = (((latticeBox2D n).filter fun x ↦ x ∈ crossGrowthPeriodicInf Z ρ n ξ₀).card : ℝ) := by
            dsimp only [N]
            rw [← hinter, ← Set.ncard_coe_finset]
            congr 2; ext x; simp
      _ = ∑ x ∈ latticeBox2D n, (A x).indicator (1 : Set (ℤ × ℤ) → ℝ) ξ₀ := by
            rw [Finset.sum_indicator_eq_sum_filter]; simp [A]
  have hint_ind : ∀ x, Integrable ((A x).indicator (1 : Set (ℤ × ℤ) → ℝ)) μ := fun x ↦
    (integrable_const (1 : ℝ)).indicator (hmA x)
  have hN_int : Integrable N μ := by
    rw [hN_eq]; exact integrable_finsetSum _ fun x _ ↦ hint_ind x
  have h0B : ((0 : ℤ), (0 : ℤ)) ∈ latticeBox2D n := by rw [mem_latticeBox2D]; omega
  have hint_eq : ∫ ξ₀, N ξ₀ ∂μ = (n : ℝ) ^ 2 * μ.real (A (0, 0)) := by
    rw [hN_eq, integral_finsetSum _ fun x _ ↦ hint_ind x]
    have hterm : ∀ x ∈ latticeBox2D n,
        ∫ ξ₀, (A x).indicator (1 : Set (ℤ × ℤ) → ℝ) ξ₀ ∂μ = μ.real (A (0, 0)) := fun x hx ↦ by
      rw [integral_indicator_one (hmA x)]
      exact probReal_mem_crossGrowthPeriodicInf_eq Z ρ n p hx
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_latticeBox2D, nsmul_eq_mul]
    push_cast; rfl
  let B : Set (Set (ℤ × ℤ)) :=
    {ξ₀ | ε * (n : ℝ) ^ 2 ≤ ((crossGrowthPeriodicInf Z ρ n ξ₀).ncard : ℝ)}
  have hmN : Measurable N := by
    rw [hN_eq]; exact Finset.measurable_sum _ fun x _ ↦ measurable_one.indicator (hmA x)
  have hmB : MeasurableSet B := measurableSet_le measurable_const hmN
  have hupper : N ≤ fun ξ₀ ↦ ε * (n : ℝ) ^ 2 + (n : ℝ) ^ 2 * B.indicator (1 : Set (ℤ × ℤ) → ℝ) ξ₀ :=
    fun ξ₀ ↦ by
      dsimp only [N]
      have hcard : ((crossGrowthPeriodicInf Z ρ n ξ₀).ncard : ℝ) ≤ (n : ℝ) ^ 2 := by
        have hc := Set.ncard_le_ncard (crossGrowthPeriodicInf_subset Z ρ n ξ₀)
          (latticeBox2D n).finite_toSet
        rw [Set.ncard_coe_finset, card_latticeBox2D] at hc
        exact_mod_cast hc
      by_cases hξ : ξ₀ ∈ B
      · have hnn : 0 ≤ ε * (n : ℝ) ^ 2 := by positivity
        simp only [hξ, Set.indicator_of_mem, Pi.one_apply, mul_one]; linarith
      · have hlt : ((crossGrowthPeriodicInf Z ρ n ξ₀).ncard : ℝ) < ε * (n : ℝ) ^ 2 :=
          lt_of_not_ge hξ
        have hnn : 0 ≤ (n : ℝ) ^ 2 * B.indicator (1 : Set (ℤ × ℤ) → ℝ) ξ₀ :=
          mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        linarith
  have hint_ub : ∫ ξ₀, N ξ₀ ∂μ ≤ ε * (n : ℝ) ^ 2 + (n : ℝ) ^ 2 * μ.real B := by
    have hconst := integrable_const (ε * (n : ℝ) ^ 2) (μ := μ)
    have hind : Integrable (fun ξ₀ ↦ (n : ℝ) ^ 2 * B.indicator (1 : Set (ℤ × ℤ) → ℝ) ξ₀) μ :=
      ((integrable_const (1 : ℝ)).indicator hmB).const_mul _
    calc
      ∫ ξ₀, N ξ₀ ∂μ ≤ ∫ ξ₀, (ε * (n : ℝ) ^ 2 + (n : ℝ) ^ 2 * B.indicator 1 ξ₀) ∂μ :=
        integral_mono hN_int (hconst.add hind) hupper
      _ = ε * (n : ℝ) ^ 2 + (n : ℝ) ^ 2 * μ.real B := by
        rw [integral_add hconst hind, integral_const, probReal_univ, smul_eq_mul, one_mul,
          integral_const_mul, integral_indicator_one hmB]
  rw [hint_eq] at hint_ub
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hn)
  exact le_of_mul_le_mul_left (by nlinarith) hn2_pos

/-- **`\label{lemma-lb-easy}` (`WithHighProb` form)**: if $1 \le \rho$, $1 \le n(p)$ eventually,
and the periodic-boundary occupied density $|\xi_\infty| / |B_{n(p)}|$ converges to $0$ in
probability, then $T \ge n(p) / (2 \rho)$ with high probability. -/
theorem withHighProb_crossOriginHitTime_ge_of_periodic_density {Z : Set (ℕ × ℕ)} {ρ : ℕ}
    (hρ : 1 ≤ ρ) {n : unitInterval → ℕ} (hn : ∀ᶠ p in smallProbFilter, 1 ≤ n p)
    (hdens : ∀ ε > 0, Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | ε * (n p : ℝ) ^ 2 ≤ ((crossGrowthPeriodicInf Z ρ (n p) ξ₀).ncard : ℝ)})
      smallProbFilter (nhds 0)) :
    WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ↦ {ξ₀ | ennrealGeReal (crossOriginHitTime Z ρ ξ₀ : ℝ≥0∞)
        ((n p : ℝ) / (2 * (ρ : ℝ)))}) := by
  have hm_hit : ∀ p, MeasurableSet {ξ₀ : Set (ℤ × ℤ) |
      ennrealGeReal (crossOriginHitTime Z ρ ξ₀ : ℝ≥0∞) ((n p : ℝ) / (2 * (ρ : ℝ)))} :=
    fun p ↦ measurableSet_ennrealGeReal
      ((measurable_of_countable _).comp (measurable_crossOriginHitTime Z ρ)) _
  have hm_zero : ∀ p, MeasurableSet
      {ξ₀ : Set (ℤ × ℤ) | ((0 : ℤ), (0 : ℤ)) ∈ crossGrowthPeriodicInf Z ρ (n p) ξ₀} :=
    fun p ↦ measurableSet_mem_crossGrowthPeriodicInf Z ρ (n p) (0, 0)
  have hzero_tend : Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      {ξ₀ | ((0 : ℤ), (0 : ℤ)) ∈ crossGrowthPeriodicInf Z ρ (n p) ξ₀})
      smallProbFilter (nhds 0) := by
    rw [Metric.tendsto_nhds]; intro δ hδ
    have hlt := ((hdens (δ / 2) (half_pos hδ)).eventually
      (gt_mem_nhds (half_pos hδ))).and hn
    filter_upwards [hlt] with p ⟨hp_dens, hpn⟩
    rw [Real.dist_0_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact (probReal_mem_crossGrowthPeriodicInf_zero_le hpn p (half_pos hδ)).trans_lt (by linarith)
  rw [withHighProb_iff_tendsto_compl_zero (Eventually.of_forall hm_hit)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero_tend
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hn] with p hpn
  let c : ℤ × ℤ := ((n p / 2 : ℤ), (n p / 2 : ℤ))
  have hcB : c ∈ latticeBox2D (n p) := center_mem_latticeBox2D hpn
  have hbi : Function.Bijective (fun x : ℤ × ℤ ↦ x + c) :=
    ⟨add_left_injective c, fun y ↦ ⟨y - c, sub_add_cancel y c⟩⟩
  have hmeas_img := measurable_image_set_of_injective hbi.injective
  have hprob_shift : (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      {ξ₀ | ennrealGeReal (crossOriginHitTime Z ρ ξ₀ : ℝ≥0∞)
        ((n p : ℝ) / (2 * (ρ : ℝ)))}ᶜ ≤
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | c ∈ crossGrowthPeriodicInf Z ρ (n p) ξ₀} := by
    calc
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
          {ξ₀ | ennrealGeReal (crossOriginHitTime Z ρ ξ₀ : ℝ≥0∞)
            ((n p : ℝ) / (2 * (ρ : ℝ)))}ᶜ
        ≤ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
            {ξ₀ | c ∈ crossGrowthPeriodicInf Z ρ (n p) ((· + c) '' ξ₀)} := by
            refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ξ₀ hξ ↦ ?_)
            rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_ennrealGeReal_iff] at hξ
            obtain ⟨_, hlt⟩ := hξ
            have hne_top : (crossOriginHitTime Z ρ ξ₀ : ℝ≥0∞) ≠ ⊤ :=
              (hlt.trans ENNReal.ofReal_lt_top).ne
            have hcoe_ne_top : crossOriginHitTime Z ρ ξ₀ ≠ ⊤ := fun htop ↦
              hne_top (by simp [htop])
            lift crossOriginHitTime Z ρ ξ₀ to ℕ using hcoe_ne_top with t ht_eq
            rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast t,
              ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hlt
            have hmul : 2 * (t * ρ) < n p := by
              have hρ_pos : (0 : ℝ) < 2 * (ρ : ℝ) := by positivity
              have hlt' : (t : ℝ) * (2 * (ρ : ℝ)) < (n p : ℝ) := (lt_div_iff₀ hρ_pos).mp hlt
              exact_mod_cast show ((2 * (t * ρ) : ℕ) : ℝ) < (n p : ℝ) by push_cast; linarith
            have hmem0 : ((0 : ℤ), (0 : ℤ)) ∈ crossGrowth Z ρ ξ₀ t :=
              crossOriginHitTime_le_coe_iff.mp (by rw [← ht_eq])
            have hmemc : c ∈ crossGrowth Z ρ ((· + c) '' ξ₀) t :=
              (crossGrowth_add_image_eq Z ρ c ξ₀ t).mpr hmem0
            have hper := (mem_crossGrowth_center_iff_periodic hmul ((· + c) '' ξ₀)).mp hmemc
            exact mem_crossGrowthPeriodicInf.mpr ⟨t, hper⟩
      _ = (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
            (Set.image (· + c) ⁻¹' {ξ₀ | c ∈ crossGrowthPeriodicInf Z ρ (n p) ξ₀}) := rfl
      _ = ((setBer((Set.univ : Set (ℤ × ℤ)), p)).map (Set.image (· + c))).real
            {ξ₀ | c ∈ crossGrowthPeriodicInf Z ρ (n p) ξ₀} :=
            (map_measureReal_apply hmeas_img
              (measurableSet_mem_crossGrowthPeriodicInf _ _ _ c)).symm
      _ = (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
            {ξ₀ | c ∈ crossGrowthPeriodicInf Z ρ (n p) ξ₀} := by
            rw [map_image_setBernoulli_univ_of_bijective hbi p]
  rwa [probReal_mem_crossGrowthPeriodicInf_eq Z ρ (n p) p hcB] at hprob_shift

/-- **`\label{lemma-lb-easy}` (`StochGe` form)**: under the periodic-density hypothesis,
$T \gtrsim n(p)$. -/
theorem stochGe_crossOriginHitTime_of_periodic_density {Z : Set (ℕ × ℕ)} {ρ : ℕ} (hρ : 1 ≤ ρ)
    {n : unitInterval → ℕ} (hn : ∀ᶠ p in smallProbFilter, 1 ≤ n p)
    (hdens : ∀ ε > 0, Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | ε * (n p : ℝ) ^ 2 ≤ ((crossGrowthPeriodicInf Z ρ (n p) ξ₀).ncard : ℝ)})
      smallProbFilter (nhds 0)) :
    StochGe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime Z ρ ξ₀ : ℝ≥0∞)) (fun p ↦ (n p : ℝ)) := by
  have ha : ∀ᶠ p in smallProbFilter, (0 : ℝ) < (n p : ℝ) :=
    hn.mono fun _ h ↦ Nat.cast_pos.mpr h
  have hc₀ : (0 : ℝ) < 1 / (2 * (ρ : ℝ)) := by positivity
  have hwhp := withHighProb_crossOriginHitTime_ge_of_periodic_density (Z := Z) hρ hn hdens
  have hwhp' : WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ↦ {ξ₀ | ennrealGeReal (crossOriginHitTime Z ρ ξ₀ : ℝ≥0∞)
        ((1 / (2 * (ρ : ℝ))) * (n p : ℝ))}) := by
    convert hwhp using 3 with p ξ₀
    ring_nf
  refine stochGe_of_withHighProb_ge hc₀ ha (Eventually.of_forall fun p ↦ ?_) hwhp'
  exact measurableSet_ennrealGeReal
    ((measurable_of_countable _).comp (measurable_crossOriginHitTime Z ρ)) _

/-- Non-spanning of $B_{n(p)}$ follows from low periodic-boundary density whenever
$\mathcal{Z}$ is a lower set and $1 \le n(p)$. -/
theorem not_isBoxSpanned_prob_tendsto_zero_of_periodic_density {Z : Set (ℕ × ℕ)}
    (hZ : IsLowerSet Z) (ρ : ℕ) {n : unitInterval → ℕ}
    (hn : ∀ᶠ p in smallProbFilter, 1 ≤ n p)
    (hdens : ∀ ε > 0, Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | ε * (n p : ℝ) ^ 2 ≤ ((crossGrowthPeriodicInf Z ρ (n p) ξ₀).ncard : ℝ)})
      smallProbFilter (nhds 0)) :
    Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | IsBoxSpanned Z ρ (n p) ξ₀})
      smallProbFilter (nhds 0) := by
  refine tendsto_measureReal_zero_of_eventually_subset (hdens (1 / 2) (by norm_num)) ?_
  filter_upwards [hn] with p hpn ξ₀ hspan
  rw [Set.mem_ofPred_eq, isBoxSpanned_def, crossGrowthOnInf_latticeBox2D_eq] at hspan
  have hsub : (latticeBox2D (n p) : Set (ℤ × ℤ)) ⊆ crossGrowthPeriodicInf Z ρ (n p) ξ₀ := by
    rw [← hspan]
    refine (crossGrowthOn_subset_crossGrowthPeriodic hZ ρ (n p) ξ₀ _).trans ?_
    intro x hx
    exact mem_crossGrowthPeriodicInf.mpr ⟨n p ^ 2, hx⟩
  have heq : crossGrowthPeriodicInf Z ρ (n p) ξ₀ = (latticeBox2D (n p) : Set (ℤ × ℤ)) :=
    Set.Subset.antisymm (crossGrowthPeriodicInf_subset Z ρ (n p) ξ₀) hsub
  rw [Set.mem_ofPred_eq, heq, Set.ncard_coe_finset, card_latticeBox2D]
  push_cast
  have hnn : (0 : ℝ) ≤ (n p : ℝ) ^ 2 := sq_nonneg _
  linarith

end BoxAndPeriodicBounds

/-! ### 3. Threshold-1 bootstrap percolation (`r = 1`, `γ_c = 1/2` pure) -/

section BootstrapOne

private lemma crossGrowthOn_bootstrapZeroSet_one_mem_of_l1 {ρ n : ℕ} (hρ : 1 ≤ ρ)
    {ξ₀ : Set (ℤ × ℤ)} {x₀ : ℤ × ℤ} (hx₀ : x₀ ∈ ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ))) :
    ∀ (d : ℕ) (x : ℤ × ℤ), x ∈ (latticeBox2D n : Set (ℤ × ℤ)) →
      (x.1 - x₀.1).natAbs + (x.2 - x₀.2).natAbs ≤ d →
      x ∈ crossGrowthOn (bootstrapZeroSet 1) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ d := by
  intro d; induction d with
  | zero =>
    intro x _ hx
    have hxeq : x = x₀ := by ext <;> omega
    rw [crossGrowthOn_zero]; exact hxeq ▸ hx₀
  | succ d ih =>
    intro x hxB hx
    by_cases hle : (x.1 - x₀.1).natAbs + (x.2 - x₀.2).natAbs ≤ d
    · exact crossGrowthOn_mono_time _ _ _ _ (Nat.le_succ d) (ih x hxB hle)
    · rw [crossGrowthOn_succ]
      refine ⟨?_, hxB⟩
      rw [mem_crossStep]
      by_cases hxA : x ∈ crossGrowthOn (bootstrapZeroSet 1) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ d
      · exact Or.inl hxA
      · refine Or.inr ?_
        rw [notMem_bootstrapZeroSet_crossCount_iff hxA]
        let y : ℤ × ℤ :=
          if x.1 = x₀.1 then (x.1, if x₀.2 < x.2 then x.2 - 1 else x.2 + 1)
          else (if x₀.1 < x.1 then x.1 - 1 else x.1 + 1, x.2)
        have hyB : y ∈ (latticeBox2D n : Set (ℤ × ℤ)) := by
          have hx0B := hx₀.2
          rw [Finset.mem_coe, mem_latticeBox2D] at hxB hx0B ⊢
          dsimp only [y]; split_ifs <;> omega
        have hyA :
            y ∈ crossGrowthOn (bootstrapZeroSet 1) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ d := by
          apply ih y hyB; dsimp only [y]; split_ifs <;> omega
        have hyN : y ∈ crossNhd ρ x := by
          rw [mem_crossNhd]; dsimp only [y]; split_ifs <;> simp <;> omega
        exact Set.Nonempty.ncard_pos ((crossNhd ρ x).finite_toSet.inter_of_left _) ⟨y, hyN, hyA⟩

theorem isBoxSpannedAt_bootstrapZeroSet_one_of_nonempty {ρ n : ℕ} (hρ : 1 ≤ ρ)
    {ξ₀ : Set (ℤ × ℤ)} (hne : (ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ))).Nonempty) :
    IsBoxSpannedAt (bootstrapZeroSet 1) ρ n (2 * n) ξ₀ := by
  obtain ⟨x₀, hx₀⟩ := hne
  rw [isBoxSpannedAt_def]
  refine Set.Subset.antisymm (crossGrowthOn_subset _ _ _ _ _) fun x hxB ↦ ?_
  refine crossGrowthOn_bootstrapZeroSet_one_mem_of_l1 hρ hx₀ (2 * n) x hxB ?_
  have hx0B := hx₀.2
  rw [Finset.mem_coe, mem_latticeBox2D] at hxB hx0B
  omega

private lemma crossGrowth_bootstrapZeroSet_one_empty (ρ t : ℕ) :
    crossGrowth (bootstrapZeroSet 1) ρ ∅ t = ∅ := by
  induction t with
  | zero => rw [crossGrowth_zero]
  | succ _ ih =>
    rw [crossGrowth_succ, ih, crossStep_def]
    ext x
    simp [crossHorizCount_def, crossVertCount_def]

private lemma not_hit_le_bootstrap_one_of_disjoint_ball {ρ t0 : ℕ} {ξ₀ : Set (ℤ × ℤ)}
    (hdisj : ∀ z : ℤ × ℤ, max |z.1| |z.2| ≤ ((t0 * ρ : ℕ) : ℤ) → z ∉ ξ₀) :
    (t0 : ℕ∞) < crossOriginHitTime (bootstrapZeroSet 1) ρ ξ₀ := by
  rw [coe_lt_crossOriginHitTime_iff]
  have heq : ∀ z : ℤ × ℤ,
      max |z.1 - ((0 : ℤ), (0 : ℤ)).1| |z.2 - ((0 : ℤ), (0 : ℤ)).2| ≤ ((t0 * ρ : ℕ) : ℤ) →
        (z ∈ ξ₀ ↔ z ∈ (∅ : Set (ℤ × ℤ))) := by
    intro z hz
    simp only [sub_zero] at hz
    exact ⟨fun hzx ↦ absurd hzx (hdisj z hz), False.elim⟩
  have hiff := crossGrowth_mem_iff_of_eq_on_ball (Z := bootstrapZeroSet 1) (ρ := ρ)
    (t := t0) (x := ((0 : ℤ), (0 : ℤ))) heq
  rw [hiff, crossGrowth_bootstrapZeroSet_one_empty]
  exact Set.notMem_empty _

private lemma setBernoulli_real_biUnion_singleton_le {ι : Type*} (F : Finset ι)
    (p : unitInterval) :
    (setBer((Set.univ : Set ι), p)).real (⋃ z ∈ F, {S : Set ι | z ∈ S}) ≤
      (#F : ℝ) * (p : ℝ) := by
  have hsingle : ∀ z : ι, (setBer((Set.univ : Set ι), p)).real {S : Set ι | z ∈ S} = (p : ℝ) :=
    fun z ↦ by
      have heq : {S : Set ι | z ∈ S} = {S : Set ι | (({z} : Finset ι) : Set ι) ⊆ S} := by
        ext S; simp
      rw [heq, setBernoulli_real_subset_finset p (Set.subset_univ _)]
      simp
  have hm : (setBer((Set.univ : Set ι), p)) (⋃ z ∈ F, {S : Set ι | z ∈ S}) ≤
      ∑ z ∈ F, (setBer((Set.univ : Set ι), p)) {S : Set ι | z ∈ S} :=
    measure_biUnion_finset_le _ _
  have hfin : ∑ z ∈ F, (setBer((Set.univ : Set ι), p)) {S : Set ι | z ∈ S} ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top _ _).ne
  calc
    (setBer((Set.univ : Set ι), p)).real (⋃ z ∈ F, {S : Set ι | z ∈ S})
      ≤ (∑ z ∈ F, (setBer((Set.univ : Set ι), p)) {S : Set ι | z ∈ S}).toReal :=
          ENNReal.toReal_mono hfin hm
    _ = ∑ z ∈ F, (setBer((Set.univ : Set ι), p)).real {S : Set ι | z ∈ S} :=
          ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _
    _ = ∑ _z ∈ F, (p : ℝ) := Finset.sum_congr rfl fun z _ ↦ hsingle z
    _ = (#F : ℝ) * (p : ℝ) := by simp [nsmul_eq_mul]

/-- Threshold-$1$ bootstrap percolation has pure critical power $\gamma_c = 1 / 2$ for every
range $\rho \ge 1$. -/
theorem isPureCriticalPower_bootstrapZeroSet_one {ρ : ℕ} (hρ : 1 ≤ ρ) :
    IsPureCriticalPower (bootstrapZeroSet 1) ρ (1 / 2) := by
  refine isPureCriticalPower_of_stochAsymp (by norm_num) ?_
  let μ := fun p : unitInterval ↦ setBer((Set.univ : Set (ℤ × ℤ)), p)
  let T : unitInterval → Set (ℤ × ℤ) → ℝ≥0∞ :=
    fun _ ξ₀ ↦ (crossOriginHitTime (bootstrapZeroSet 1) ρ ξ₀ : ℝ≥0∞)
  have hle : StochLe μ T (fun p ↦ (p : ℝ) ^ (-(1 / 2 : ℝ))) := by
    rw [stochLe_def, Metric.tendsto_nhds]; intro ε hε
    obtain ⟨C, hC_pos, hC_exp⟩ : ∃ C : ℝ, 0 < C ∧ Real.exp (-(C ^ 2 / 36)) < ε := by
      obtain ⟨K, hK⟩ := exists_nat_gt (-Real.log ε)
      let C : ℝ := max (6 * Real.sqrt K) 6
      have hC_pos : 0 < C := by positivity
      have hC_sq : (36 : ℝ) * K ≤ C ^ 2 := by
        have hle : 6 * Real.sqrt K ≤ C := le_max_left _ _
        have hsq : (6 * Real.sqrt K) ^ 2 ≤ C ^ 2 :=
          pow_le_pow_left₀ (by positivity) hle 2
        have h6 : (6 * Real.sqrt K) ^ 2 = (36 : ℝ) * K := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)]; ring
        linarith
      refine ⟨C, hC_pos, ?_⟩
      calc
        Real.exp (-(C ^ 2 / 36)) ≤ Real.exp (-(K : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
        _ < Real.exp (Real.log ε) := Real.exp_lt_exp.mpr (by linarith)
        _ = ε := Real.exp_log hε
    rw [Filter.eventually_atTop]
    refine ⟨C, fun c hc ↦ ?_⟩
    have hc_pos : 0 < c := hC_pos.trans_le hc
    let n : unitInterval → ℕ := fun p ↦ ⌊(c / 3) * (p : ℝ) ^ (-(1 / 2 : ℝ))⌋₊
    have hlim_le : Filter.limsup
        (fun p ↦ (μ p).real {ξ₀ | ennrealGeReal (T p ξ₀) (c * (p : ℝ) ^ (-(1 / 2 : ℝ)))})
        smallProbFilter ≤ Real.exp (-(C ^ 2 / 36)) := by
      refine Filter.limsup_le_of_le (isCoboundedUnder_le_measureReal_smallProbFilter μ _) ?_
      have hbig : ∀ᶠ p : unitInterval in smallProbFilter,
          6 ≤ c * (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have htend : Tendsto (fun p : unitInterval ↦ c * (p : ℝ) ^ (-(1 / 2 : ℝ)))
            smallProbFilter atTop :=
          (tendsto_rpow_neg_atTop_smallProbFilter (by norm_num : (0 : ℝ) < 1 / 2)).const_mul_atTop
            hc_pos
        exact htend.eventually (Filter.eventually_ge_atTop 6)
      filter_upwards [eventually_pos_smallProbFilter, hbig] with p hp hcp
      have h2_le : 2 ≤ (c / 3) * (p : ℝ) ^ (-(1 / 2 : ℝ)) := by linarith
      have hn1 : 1 ≤ n p := Nat.le_floor (by norm_num; linarith)
      have h2n_lt : ((2 * n p : ℕ) : ℝ) < c * (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
        push_cast [n]
        have hfl : (⌊(c / 3) * (p : ℝ) ^ (-(1 / 2 : ℝ))⌋₊ : ℝ) ≤
            (c / 3) * (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Nat.floor_le (by positivity)
        have hcp_pos : 0 < c * (p : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
        linarith
      have hn_ge : (c / 6) * (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (n p : ℝ) := by
        have hlt : (c / 3) * (p : ℝ) ^ (-(1 / 2 : ℝ)) < (n p : ℝ) + 1 := by
          simpa [n] using Nat.lt_floor_add_one ((c / 3) * (p : ℝ) ^ (-(1 / 2 : ℝ)))
        have hn_real : (1 : ℝ) ≤ (n p : ℝ) := by exact_mod_cast hn1
        linarith
      have hsubset : {ξ₀ : Set (ℤ × ℤ) |
          ennrealGeReal (T p ξ₀) (c * (p : ℝ) ^ (-(1 / 2 : ℝ)))} ⊆
          {ξ₀ : Set (ℤ × ℤ) | Disjoint (latticeBox2D (n p) : Set (ℤ × ℤ)) ξ₀} := by
        intro ξ₀ hge
        by_contra hnot
        rw [Set.mem_ofPred_eq, Set.not_disjoint_iff_nonempty_inter] at hnot
        have hsp := isBoxSpannedAt_bootstrapZeroSet_one_of_nonempty hρ
          (by rwa [Set.inter_comm] at hnot)
        have hleT := crossOriginHitTime_le_of_isBoxSpannedAt (isLowerSet_bootstrapZeroSet 1) hn1 hsp
        have hT_lt : T p ξ₀ < ENNReal.ofReal (c * (p : ℝ) ^ (-(1 / 2 : ℝ))) := by
          calc
            T p ξ₀ ≤ (((2 * n p : ℕ) : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_mono hleT
            _ = ((2 * n p : ℕ) : ℝ≥0∞) := ENat.toENNReal_coe _
            _ = ENNReal.ofReal ((2 * n p : ℕ) : ℝ) := (ENNReal.ofReal_natCast _).symm
            _ < ENNReal.ofReal (c * (p : ℝ) ^ (-(1 / 2 : ℝ))) :=
              (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr h2n_lt
        have hge' := (ennrealGeReal_of_nonneg (by positivity)).mp hge
        exact not_lt_of_ge hge' hT_lt
      have hprob_le : (μ p).real {ξ₀ | ennrealGeReal (T p ξ₀) (c * (p : ℝ) ^ (-(1 / 2 : ℝ)))} ≤
          (1 - (p : ℝ)) ^ (n p ^ 2) := by
        calc
          (μ p).real {ξ₀ | ennrealGeReal (T p ξ₀) (c * (p : ℝ) ^ (-(1 / 2 : ℝ)))}
            ≤ (μ p).real {ξ₀ | Disjoint (latticeBox2D (n p) : Set (ℤ × ℤ)) ξ₀} :=
              ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsubset)
          _ = (1 - (p : ℝ)) ^ #(latticeBox2D (n p)) :=
              setBernoulli_real_disjoint_finset p (Set.subset_univ _)
          _ = (1 - (p : ℝ)) ^ (n p ^ 2) := by rw [card_latticeBox2D]
      have hexp_le : (1 - (p : ℝ)) ^ (n p ^ 2) ≤ Real.exp (-((n p : ℝ) ^ 2 * (p : ℝ))) := by
        calc
          (1 - (p : ℝ)) ^ (n p ^ 2)
            ≤ (Real.exp (-(p : ℝ))) ^ (n p ^ 2) :=
              pow_le_pow_left₀ (sub_nonneg.mpr (unitInterval.le_one p))
                (Real.one_sub_le_exp_neg (p : ℝ)) _
          _ = Real.exp (((n p ^ 2 : ℕ) : ℝ) * (-(p : ℝ))) := (Real.exp_nat_mul _ _).symm
          _ = Real.exp (-((n p : ℝ) ^ 2 * (p : ℝ))) := by push_cast; ring_nf
      have hrpow_id : ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 * (p : ℝ) = 1 := by
        rw [← Real.rpow_natCast ((p : ℝ) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hp.le]
        norm_num
        rw [Real.rpow_neg_one]
        exact inv_mul_cancel₀ hp.ne'
      have hnp2_ge : C ^ 2 / 36 ≤ (n p : ℝ) ^ 2 * (p : ℝ) := by
        have hsq : ((c / 6) * (p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 ≤ (n p : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hn_ge 2
        calc
          C ^ 2 / 36 ≤ c ^ 2 / 36 := by
            have hcsq : C ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hC_pos.le hc 2
            linarith
          _ = ((c / 6) * (p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 * (p : ℝ) := by
            calc
              c ^ 2 / 36 = (c ^ 2 / 36) * (((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 * (p : ℝ)) := by
                rw [hrpow_id, mul_one]
              _ = ((c / 6) * (p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 * (p : ℝ) := by ring
          _ ≤ (n p : ℝ) ^ 2 * (p : ℝ) := mul_le_mul_of_nonneg_right hsq hp.le
      exact hprob_le.trans (hexp_le.trans (Real.exp_le_exp.mpr (by linarith)))
    rw [Real.dist_0_eq_abs, abs_of_nonneg (limsup_measureReal_nonneg_smallProbFilter _)]
    exact hlim_le.trans_lt hC_exp
  have hge : StochGe μ T (fun p ↦ (p : ℝ) ^ (-(1 / 2 : ℝ))) := by
    rw [stochGe_def, Metric.tendsto_nhds]; intro ε hε
    let δ : ℝ := Real.sqrt (ε / 2) / (2 * (ρ : ℝ))
    have hρ_pos : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr hρ
    have hδ_pos : 0 < δ := by positivity
    have hIoo : Set.Ioo (0 : ℝ) δ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      mem_nhdsWithin.mpr ⟨Set.Iio δ, isOpen_Iio, hδ_pos, fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
    filter_upwards [hIoo] with c ⟨hc_pos, hc_lt⟩
    let t : unitInterval → ℕ := fun p ↦ ⌊c * (p : ℝ) ^ (-(1 / 2 : ℝ))⌋₊
    let B : unitInterval → Finset (ℤ × ℤ) := fun p ↦
      Finset.Icc (-((t p * ρ : ℕ) : ℤ)) ((t p * ρ : ℕ) : ℤ) ×ˢ
        Finset.Icc (-((t p * ρ : ℕ) : ℤ)) ((t p * ρ : ℕ) : ℤ)
    have hlim_ub : Filter.limsup
        (fun p ↦ (μ p).real {ξ₀ | ennrealLeReal (T p ξ₀) (c * (p : ℝ) ^ (-(1 / 2 : ℝ)))})
        smallProbFilter ≤ (2 * (ρ : ℝ) * c) ^ 2 := by
      have htend_rhs :
          Tendsto (fun p : unitInterval ↦ (2 * (ρ : ℝ) * c + (p : ℝ) ^ (1 / 2 : ℝ)) ^ 2)
            smallProbFilter (nhds ((2 * (ρ : ℝ) * c) ^ 2)) := by
        have hsq := ((tendsto_const_nhds (x := 2 * (ρ : ℝ) * c)).add
          (tendsto_rpow_pos_zero_smallProbFilter (by norm_num : (0 : ℝ) < 1 / 2))).pow 2
        simpa using hsq
      refine (Filter.limsup_le_limsup ?_ (isCoboundedUnder_le_measureReal_smallProbFilter μ _)
        htend_rhs.isBoundedUnder_le).trans_eq htend_rhs.limsup_eq
      filter_upwards [eventually_pos_smallProbFilter] with p hp
      have hsub : {ξ₀ : Set (ℤ × ℤ) |
          ennrealLeReal (T p ξ₀) (c * (p : ℝ) ^ (-(1 / 2 : ℝ)))} ⊆
          ⋃ z ∈ B p, {ξ₀ : Set (ℤ × ℤ) | z ∈ ξ₀} := by
        intro ξ₀ hle
        rw [Set.mem_iUnion₂]
        by_contra hnone
        push Not at hnone
        have hle' := (ennrealLeReal_of_nonneg (by positivity)).mp hle
        have hlt_hit := not_hit_le_bootstrap_one_of_disjoint_ball (t0 := t p) (ρ := ρ)
          (fun z hz ↦ hnone z (by
            rw [max_le_iff, abs_le, abs_le] at hz
            exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hz.1, Finset.mem_Icc.mpr hz.2⟩))
        have hT_gt : ENNReal.ofReal (c * (p : ℝ) ^ (-(1 / 2 : ℝ))) < T p ξ₀ := by
          have hlt_nat : c * (p : ℝ) ^ (-(1 / 2 : ℝ)) < ((t p + 1 : ℕ) : ℝ) := by
            push_cast [t]; exact Nat.lt_floor_add_one _
          have hlt_enn :
              ENNReal.ofReal (c * (p : ℝ) ^ (-(1 / 2 : ℝ))) < ((t p + 1 : ℕ) : ℝ≥0∞) := by
            rw [← ENNReal.ofReal_natCast]
            exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt_nat
          have hle_t1 :
              ((t p + 1 : ℕ) : ℕ∞) ≤ crossOriginHitTime (bootstrapZeroSet 1) ρ ξ₀ := by
            cases hT : crossOriginHitTime (bootstrapZeroSet 1) ρ ξ₀ with
            | top => exact le_top
            | coe k =>
              rw [hT, Nat.cast_lt] at hlt_hit
              rw [Nat.cast_le]
              omega
          have hle_enn : ((t p + 1 : ℕ) : ℝ≥0∞) ≤ T p ξ₀ := by
            simpa [T, ENat.toENNReal_coe] using ENat.toENNReal_mono hle_t1
          exact hlt_enn.trans_le hle_enn
        exact not_lt_of_ge hle' hT_gt
      have hcardB : #(B p) = (2 * (t p * ρ) + 1) ^ 2 := by
        have hcardIcc : #(Finset.Icc (-((t p * ρ : ℕ) : ℤ)) ((t p * ρ : ℕ) : ℤ)) =
            2 * (t p * ρ) + 1 := by
          rw [Int.card_Icc]; omega
        dsimp only [B]
        rw [Finset.card_product, hcardIcc, sq]
      have htp_le : (t p : ℝ) ≤ c * (p : ℝ) ^ (-(1 / 2 : ℝ)) := Nat.floor_le (by positivity)
      have hrpow_id : ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 * (p : ℝ) = 1 := by
        rw [← Real.rpow_natCast ((p : ℝ) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hp.le]
        norm_num
        rw [Real.rpow_neg_one]
        exact inv_mul_cancel₀ hp.ne'
      have halg : (2 * (ρ : ℝ) * (c * (p : ℝ) ^ (-(1 / 2 : ℝ))) + 1) ^ 2 * (p : ℝ) =
          (2 * (ρ : ℝ) * c + (p : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
        have h1 : (p : ℝ) ^ (-(1 / 2 : ℝ)) * (p : ℝ) = (p : ℝ) ^ (1 / 2 : ℝ) := by
          conv_lhs => rhs; rw [← Real.rpow_one (p : ℝ)]
          rw [← Real.rpow_add hp]; norm_num
        have h2 : ((p : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (p : ℝ) := by
          rw [← Real.rpow_natCast ((p : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hp.le]
          norm_num
        calc
          (2 * (ρ : ℝ) * (c * (p : ℝ) ^ (-(1 / 2 : ℝ))) + 1) ^ 2 * (p : ℝ)
            = (2 * (ρ : ℝ) * c) ^ 2 * (((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 * (p : ℝ)) +
                4 * (ρ : ℝ) * c * ((p : ℝ) ^ (-(1 / 2 : ℝ)) * (p : ℝ)) + (p : ℝ) := by ring
          _ = (2 * (ρ : ℝ) * c) ^ 2 * 1 +
                4 * (ρ : ℝ) * c * ((p : ℝ) ^ (1 / 2 : ℝ)) + ((p : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
              rw [hrpow_id, h1, h2]
          _ = (2 * (ρ : ℝ) * c + (p : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by ring
      calc
        (μ p).real {ξ₀ | ennrealLeReal (T p ξ₀) (c * (p : ℝ) ^ (-(1 / 2 : ℝ)))}
          ≤ (μ p).real (⋃ z ∈ B p, {ξ₀ : Set (ℤ × ℤ) | z ∈ ξ₀}) :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
        _ ≤ (#(B p) : ℝ) * (p : ℝ) := setBernoulli_real_biUnion_singleton_le (B p) p
        _ = (2 * (t p : ℝ) * (ρ : ℝ) + 1) ^ 2 * (p : ℝ) := by rw [hcardB]; push_cast; ring
        _ ≤ (2 * (ρ : ℝ) * (c * (p : ℝ) ^ (-(1 / 2 : ℝ))) + 1) ^ 2 * (p : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ hp.le
            exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
        _ = (2 * (ρ : ℝ) * c + (p : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := halg
    have hlt_eps : (2 * (ρ : ℝ) * c) ^ 2 < ε := by
      have h1 : 2 * (ρ : ℝ) * c < 2 * (ρ : ℝ) * δ :=
        mul_lt_mul_of_pos_left hc_lt (by positivity)
      have h2 : (2 * (ρ : ℝ) * c) ^ 2 < (2 * (ρ : ℝ) * δ) ^ 2 :=
        pow_lt_pow_left₀ h1 (by positivity) (by decide)
      have h3 : (2 * (ρ : ℝ) * δ) ^ 2 = ε / 2 := by
        dsimp only [δ]
        rw [mul_div_cancel₀ _ (by positivity), Real.sq_sqrt (by positivity)]
      linarith
    rw [Real.dist_0_eq_abs, abs_of_nonneg (limsup_measureReal_nonneg_smallProbFilter _)]
    exact hlim_ub.trans_lt hlt_eps
  exact (stochAsymp_def _ _ _).mpr ⟨hle, hge⟩

end BootstrapOne

end Papers.arxiv_2305_04378
