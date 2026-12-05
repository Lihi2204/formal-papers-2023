module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Z. Kiss, Iacopo Iacopini, Péter L.
   Simon, Nicos Georgiou, "Insights from exact social contagion dynamics on networks with
   higher-order structures", arXiv:2309.12752 (v1), https://arxiv.org/abs/2309.12752v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2309_12752.BifurcationThreeSimplex
public import Papers.arxiv_2309_12752.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Multistability, Basins of Attraction, and Asymptotics on Simplicial 3-Complexes

This module formalizes the nonlinear stability, multistability basins of attraction, and
perturbative asymptotic expansion for the limiting mean-field ODE on a complete simplicial
`3`-complex, verified under standard Lean axioms.

## Main declarations

- `multistability_witness_three_pos_steady_states`: explicit four-steady-state witness at
  `(γ, λ, μ, θ) = (1, 1.003, 1.81, 10)` with alternating linear stability and nonlinear basins
  of attraction (`Fig. 5`).
- `tendsto_largest_pos_steady_state`: stability and convergence from above for the largest
  positive steady state `x_max`.
- `threeSimplexAsymptotic`, `threeSimplexSteadyState_asymptotic`,
  `threeSimplexAsymptotic_correction_isBigO`: perturbative expansion for small `(μ, θ)` and
  `O(1 / λ²)` decay as `λ → ∞` (`Eq. (40)`).

## Source correspondence

- `arXiv:2309.12752v1`, Section 3.2, Equation `(40)`, and Figure `5`.
-/

@[expose] public section

namespace Papers.arxiv_2309_12752

open Filter Topology

/-! ### ODE Invariance and Convergence Helpers -/

private lemma ode_invariant_Ioo {f m : ℝ → ℝ} {a b L : ℝ}
    (hfb : ∀ y ∈ Set.Icc a b, |f y| ≤ L * |y - b|)
    (hf_pos : ∀ y ∈ Set.Ioo a b, 0 < f y)
    (hm : ∀ t ≥ 0, HasDerivAt m (f (m t)) t)
    (hm0 : m 0 ∈ Set.Ioo a b) :
    ∀ t ≥ 0, m t ∈ Set.Ioo a b := by
  have hm_cont : ContinuousOn m (Set.Ici 0) := fun t ht =>
    (hm t ht).continuousAt.continuousWithinAt
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨T, hT0, hT_out⟩
  let S : Set ℝ := {t | 0 ≤ t ∧ (m t ≤ a ∨ b ≤ m t)}
  have hS_ne : S.Nonempty := ⟨T, hT0, by
    by_cases hle : m T ≤ a
    · exact Or.inl hle
    · push Not at hle
      exact Or.inr (le_of_not_gt fun hlt => hT_out ⟨hle, hlt⟩)⟩
  have hS_bdd : BddBelow S := ⟨0, fun t ht => ht.1⟩
  have hS_closed : IsClosed S := by
    have h1 : S = (Set.Ici 0) ∩ ((Set.Ici 0) ∩ m ⁻¹' (Set.Iic a ∪ Set.Ici b)) := by
      ext t; simp [S]
    rw [h1]
    exact isClosed_Ici.inter (hm_cont.preimage_isClosed_of_isClosed isClosed_Ici
      (isClosed_Iic.union isClosed_Ici))
  let t₀ : ℝ := sInf S
  have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₀_pos : 0 < t₀ := by
    rcases eq_or_lt_of_le ht₀_mem.1 with h0 | hpos
    · exfalso
      have hm0' : m 0 ≤ a ∨ b ≤ m 0 := h0 ▸ ht₀_mem.2
      rcases hm0' with ha | hb <;> linarith [hm0.1, hm0.2]
    · exact hpos
  have h_in : ∀ t ∈ Set.Ico 0 t₀, m t ∈ Set.Ioo a b := by
    intro t ht
    by_contra hnot_t
    have htS : t ∈ S := ⟨ht.1, by
      by_cases hle : m t ≤ a
      · exact Or.inl hle
      · push Not at hle
        exact Or.inr (le_of_not_gt fun hlt => hnot_t ⟨hle, hlt⟩)⟩
    exact not_le_of_gt ht.2 (csInf_le hS_bdd htS)
  have hm_mono : StrictMonoOn m (Set.Icc 0 t₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 t₀) (hm_cont.mono Set.Icc_subset_Ici_self) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hm t ht.1.le).deriv]
    exact hf_pos (m t) (h_in t ⟨ht.1.le, ht.2⟩)
  have hmt₀_gt : m 0 < m t₀ := hm_mono ⟨le_rfl, ht₀_pos.le⟩ ⟨ht₀_pos.le, le_rfl⟩ ht₀_pos
  have hmt₀_eq_b : m t₀ = b := by
    rcases ht₀_mem.2 with ha | hb
    · linarith [hm0.1]
    · apply le_antisymm _ hb
      by_contra hgt
      push Not at hgt
      have hmid := intermediate_value_Icc ht₀_pos.le
        (hm_cont.mono Set.Icc_subset_Ici_self) ⟨hm0.2.le, hgt.le⟩
      rcases hmid with ⟨s, hs, hms⟩
      have hs_lt : s < t₀ := lt_of_le_of_ne hs.2 (by rintro rfl; linarith)
      exact (h_in s ⟨hs.1, hs_lt⟩).2.ne hms
  let B : ℝ → ℝ := fun t => (b - m t) * Real.exp (L * t)
  have hB_deriv : ∀ t ∈ Set.Ico 0 t₀,
      HasDerivAt B ((-f (m t) + L * (b - m t)) * Real.exp (L * t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => b - m s) (0 - f (m t)) t :=
      (hasDerivAt_const t b).sub (hm t ht.1)
    have h2 : HasDerivAt (fun s => Real.exp (L * s)) (Real.exp (L * t) * (L * 1)) t :=
      ((hasDerivAt_id t).const_mul L).exp
    convert h1.mul h2 using 1
    ring
  have hB_mono : MonotoneOn B (Set.Icc 0 t₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t₀) ?_ ?_ ?_
    · exact ((continuousOn_const.sub (hm_cont.mono Set.Icc_subset_Ici_self)).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
    · intro t ht
      rw [interior_Icc] at ht
      exact (hB_deriv t ⟨ht.1.le, ht.2⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hB_deriv t ⟨ht.1.le, ht.2⟩).deriv]
      have hm_in := h_in t ⟨ht.1.le, ht.2⟩
      have hlip := hfb (m t) ⟨hm_in.1.le, hm_in.2.le⟩
      rw [abs_of_pos (hf_pos (m t) hm_in), abs_of_neg (sub_neg.mpr hm_in.2), neg_sub] at hlip
      exact mul_nonneg (by linarith) (Real.exp_pos _).le
  have hB_le := hB_mono ⟨le_rfl, ht₀_pos.le⟩ ⟨ht₀_pos.le, le_rfl⟩ ht₀_pos.le
  dsimp [B] at hB_le
  rw [hmt₀_eq_b, mul_zero] at hB_le
  simp only [sub_self, zero_mul, Real.exp_zero, mul_one] at hB_le
  linarith [hm0.2]

private lemma tendsto_of_deriv_pos_on_Ioo {f m : ℝ → ℝ} {a b L : ℝ}
    (hf_cont : Continuous f)
    (hfb : ∀ y ∈ Set.Icc a b, |f y| ≤ L * |y - b|)
    (hf_pos : ∀ y ∈ Set.Ioo a b, 0 < f y)
    (hm : ∀ t ≥ 0, HasDerivAt m (f (m t)) t)
    (hm0 : m 0 ∈ Set.Ioo a b) :
    Tendsto m atTop (nhds b) := by
  have h_inv := ode_invariant_Ioo hfb hf_pos hm hm0
  have hm_cont : ContinuousOn m (Set.Ici 0) := fun t ht =>
    (hm t ht).continuousAt.continuousWithinAt
  have hm_mono : MonotoneOn m (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hm_cont ?_ ?_
    · intro t ht
      rw [interior_Ici] at ht
      exact (hm t ht.le).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hm t ht.le).deriv]
      exact (hf_pos (m t) (h_inv t ht.le)).le
  let g : NNReal → ℝ := fun t => m t
  have hg_mono : Monotone g := fun s t hst => hm_mono s.2 t.2 hst
  have hg_bdd : BddAbove (Set.range g) := ⟨b, by rintro _ ⟨t, rfl⟩; exact (h_inv t t.2).2.le⟩
  have hg_tendsto : Tendsto g atTop (nhds (⨆ t : NNReal, g t)) := tendsto_atTop_ciSup hg_mono hg_bdd
  have hm_tendsto : Tendsto m atTop (nhds (⨆ t : NNReal, g t)) := by
    rw [Metric.tendsto_atTop] at hg_tendsto ⊢
    intro ε hε
    rcases hg_tendsto ε hε with ⟨N, hN⟩
    refine ⟨N, fun t ht => ?_⟩
    exact hN ⟨t, N.2.trans ht⟩ ht
  set ell : ℝ := ⨆ t : NNReal, g t
  have hell_ge : m 0 ≤ ell := le_ciSup hg_bdd ⟨0, le_rfl⟩
  have hell_le : ell ≤ b := ciSup_le fun t => (h_inv t t.2).2.le
  have hell_eq : ell = b := by
    apply le_antisymm hell_le
    by_contra hlt
    push Not at hlt
    have hell_oo : ell ∈ Set.Ioo a b := ⟨lt_of_lt_of_le hm0.1 hell_ge, hlt⟩
    have hf_ell : 0 < f ell := hf_pos ell hell_oo
    have hf_tendsto : Tendsto (fun t => f (m t)) atTop (nhds (f ell)) :=
      (hf_cont.tendsto ell).comp hm_tendsto
    have hev : ∀ᶠ t in atTop, f ell / 2 < f (m t) :=
      hf_tendsto.eventually (Ioi_mem_nhds (half_lt_self hf_ell))
    rcases eventually_atTop.mp hev with ⟨T₀, hT₀⟩
    let T : ℝ := max 0 T₀
    have hT0 : 0 ≤ T := le_max_left _ _
    let t₁ : ℝ := T + 2 * (b - m 0 + 1) / (f ell / 2)
    have ht₁_gt : T < t₁ := by
      have : 0 < 2 * (b - m 0 + 1) / (f ell / 2) := by
        have : 0 < b - m 0 + 1 := by linarith [hm0.2]
        positivity
      dsimp [t₁]
      linarith
    have hm_diff := exists_hasDerivAt_eq_slope m (fun t => f (m t)) ht₁_gt
      (hm_cont.mono fun t ht => hT0.trans ht.1)
      (fun t ht => hm t (hT0.trans ht.1.le))
    rcases hm_diff with ⟨c, hc, hslope⟩
    have hc_ge : T₀ ≤ c := (le_max_right 0 T₀).trans hc.1.le
    have hfc : f ell / 2 < f (m c) := hT₀ c hc_ge
    have hmt₁_le : m t₁ ≤ ell := le_ciSup hg_bdd ⟨t₁, hT0.trans ht₁_gt.le⟩
    have hT_ge : m 0 ≤ m T := hm_mono le_rfl hT0 hT0
    have hcalc : m t₁ - m T = f (m c) * (t₁ - T) :=
      (div_eq_iff (sub_ne_zero.mpr ht₁_gt.ne')).mp hslope.symm
    have hstep : 2 * (b - m 0 + 1) < f (m c) * (t₁ - T) := by
      have hdiff : t₁ - T = 2 * (b - m 0 + 1) / (f ell / 2) := by dsimp [t₁]; ring
      rw [hdiff]
      calc
        2 * (b - m 0 + 1) = (f ell / 2) * (2 * (b - m 0 + 1) / (f ell / 2)) := by
            field_simp
        _ < f (m c) * (2 * (b - m 0 + 1) / (f ell / 2)) :=
            mul_lt_mul_of_pos_right hfc (by
              have : 0 < b - m 0 + 1 := by linarith [hm0.2]
              positivity)
    linarith
  rwa [hell_eq] at hm_tendsto

private lemma tendsto_of_deriv_neg_on_Ioo {f m : ℝ → ℝ} {b d L : ℝ}
    (hf_cont : Continuous f)
    (hfb : ∀ y ∈ Set.Icc b d, |f y| ≤ L * |y - b|)
    (hf_neg : ∀ y ∈ Set.Ioo b d, f y < 0)
    (hm : ∀ t ≥ 0, HasDerivAt m (f (m t)) t)
    (hm0 : m 0 ∈ Set.Ioo b d) :
    Tendsto m atTop (nhds b) := by
  let f' : ℝ → ℝ := fun y => -f (-y)
  let m' : ℝ → ℝ := fun t => -m t
  have hm'0 : m' 0 ∈ Set.Ioo (-d) (-b) :=
    ⟨by dsimp [m']; linarith [hm0.2], by dsimp [m']; linarith [hm0.1]⟩
  have h1 : Tendsto m' atTop (nhds (-b)) := by
    refine tendsto_of_deriv_pos_on_Ioo (L := L) (hf_cont.comp continuous_neg).neg
      (fun y hy => ?_) (fun y hy => ?_) (fun t ht => ?_) hm'0
    · have hny : -y ∈ Set.Icc b d := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      have h1 := hfb (-y) hny
      have habs : |-y - b| = |y - -b| := by
        rw [show -y - b = -(y - -b) by ring, abs_neg]
      simpa [f', habs] using h1
    · dsimp [f']
      rw [neg_pos]
      exact hf_neg (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    · dsimp [f', m']
      rw [neg_neg]
      exact (hm t ht).neg
  have h2 : Tendsto (fun t => -m' t) atTop (nhds (-(-b))) := h1.neg
  simpa [m'] using h2

private lemma cubic_factor_lipschitz_bound {γ lam μ θ a b c : ℝ}
    (ha : a ≤ b) (hb : b ≤ c) (hroot : threeSimplexMeanFieldRhs γ lam μ θ b = 0) :
    ∃ L ≥ 0, ∀ y ∈ Set.Icc a c,
      |threeSimplexMeanFieldRhs γ lam μ θ y| ≤ L * |y - b| := by
  let M : ℝ := max (|a|) (|c|) + 1
  have hM : 0 < M := by positivity
  let L : ℝ := |lam - γ| + 2 * |μ / 2 - lam| * M + 3 * |θ / 6 - μ / 2| * M ^ 2 +
    4 * |θ / 6| * M ^ 3
  refine ⟨L, by positivity, fun y hy => ?_⟩
  have hy_abs : |y| ≤ M := by
    have : |y| ≤ max (|a|) (|c|) := abs_le.mpr
      ⟨by linarith [abs_le.mp (le_max_left (|a|) (|c|)), hy.1],
       by linarith [abs_le.mp (le_max_right (|a|) (|c|)), hy.2]⟩
    linarith
  have hb_abs : |b| ≤ M := by
    have : |b| ≤ max (|a|) (|c|) := abs_le.mpr
      ⟨by linarith [abs_le.mp (le_max_left (|a|) (|c|)), ha],
       by linarith [abs_le.mp (le_max_right (|a|) (|c|)), hb]⟩
    linarith
  have hdiff : threeSimplexMeanFieldRhs γ lam μ θ y =
      (y - b) * ((lam - γ) + (μ / 2 - lam) * (y + b) +
        (θ / 6 - μ / 2) * (y ^ 2 + y * b + b ^ 2) -
        (θ / 6) * (y ^ 3 + y ^ 2 * b + y * b ^ 2 + b ^ 3)) := by
    have hsub : threeSimplexMeanFieldRhs γ lam μ θ y - threeSimplexMeanFieldRhs γ lam μ θ b =
        (y - b) * ((lam - γ) + (μ / 2 - lam) * (y + b) +
          (θ / 6 - μ / 2) * (y ^ 2 + y * b + b ^ 2) -
          (θ / 6) * (y ^ 3 + y ^ 2 * b + y * b ^ 2 + b ^ 3)) := by
      rw [threeSimplexMeanFieldRhs_apply, threeSimplexMeanFieldRhs_apply]
      ring
    linarith
  rw [hdiff, abs_mul, mul_comm L]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hb1 : |y + b| ≤ 2 * M := by
    linarith [abs_add_le y b]
  have hb2 : |y ^ 2 + y * b + b ^ 2| ≤ 3 * M ^ 2 := by
    have h1 := abs_add_le (y ^ 2 + y * b) (b ^ 2)
    have h2 := abs_add_le (y ^ 2) (y * b)
    rw [abs_pow] at h1
    rw [abs_pow, abs_mul] at h2
    nlinarith [abs_nonneg y, abs_nonneg b]
  have hb3 : |y ^ 3 + y ^ 2 * b + y * b ^ 2 + b ^ 3| ≤ 4 * M ^ 3 := by
    have h1 := abs_add_le (y ^ 3 + y ^ 2 * b + y * b ^ 2) (b ^ 3)
    have h2 := abs_add_le (y ^ 3 + y ^ 2 * b) (y * b ^ 2)
    have h3 := abs_add_le (y ^ 3) (y ^ 2 * b)
    rw [abs_pow] at h1
    rw [abs_mul, abs_pow] at h2
    rw [abs_pow, abs_mul, abs_pow] at h3
    have hy2 : |y| ^ 2 ≤ M ^ 2 := by nlinarith [abs_nonneg y]
    have hb2' : |b| ^ 2 ≤ M ^ 2 := by nlinarith [abs_nonneg b]
    have hy3 : |y| ^ 3 ≤ M ^ 3 := by nlinarith [abs_nonneg y, sq_nonneg |y|]
    have hb3' : |b| ^ 3 ≤ M ^ 3 := by nlinarith [abs_nonneg b, sq_nonneg |b|]
    nlinarith [abs_nonneg y, abs_nonneg b, sq_nonneg |y|, sq_nonneg |b|]
  have htri1 := abs_sub
    ((lam - γ) + (μ / 2 - lam) * (y + b) + (θ / 6 - μ / 2) * (y ^ 2 + y * b + b ^ 2))
    ((θ / 6) * (y ^ 3 + y ^ 2 * b + y * b ^ 2 + b ^ 3))
  have htri2 := abs_add_le ((lam - γ) + (μ / 2 - lam) * (y + b))
    ((θ / 6 - μ / 2) * (y ^ 2 + y * b + b ^ 2))
  have htri3 := abs_add_le (lam - γ) ((μ / 2 - lam) * (y + b))
  rw [abs_mul] at htri1
  rw [abs_mul] at htri2
  rw [abs_mul] at htri3
  dsimp [L]
  nlinarith [abs_nonneg (μ / 2 - lam), abs_nonneg (θ / 6 - μ / 2), abs_nonneg (θ / 6)]

private lemma ode_const_of_equilibrium {f m : ℝ → ℝ} {b L : ℝ}
    (hfb : ∀ y, |y - b| ≤ 1 → |f y| ≤ L * |y - b|)
    (hm : ∀ t ≥ 0, HasDerivAt m (f (m t)) t)
    (hm0 : m 0 = b) :
    ∀ t ≥ 0, m t = b := by
  have hm_cont : ContinuousOn m (Set.Ici 0) := fun t ht =>
    (hm t ht).continuousAt.continuousWithinAt
  have h_in : ∀ t ≥ 0, |m t - b| < 1 := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨T, hT0, hT_ge⟩
    let S : Set ℝ := {t | 0 ≤ t ∧ 1 ≤ |m t - b|}
    have hS_ne : S.Nonempty := ⟨T, hT0, hT_ge⟩
    have hS_bdd : BddBelow S := ⟨0, fun t ht => ht.1⟩
    have hS_closed : IsClosed S := by
      have h1 : S = (Set.Ici 0) ∩ ((Set.Ici 0) ∩ (fun t => |m t - b|) ⁻¹' Set.Ici 1) := by
        ext t; simp [S]
      rw [h1]
      exact isClosed_Ici.inter
        (((hm_cont.sub continuousOn_const).norm).preimage_isClosed_of_isClosed isClosed_Ici
          isClosed_Ici)
    let t₀ : ℝ := sInf S
    have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have ht₀_pos : 0 < t₀ := by
      rcases eq_or_lt_of_le ht₀_mem.1 with h0 | hpos
      · exfalso
        have : 1 ≤ |m 0 - b| := h0 ▸ ht₀_mem.2
        rw [hm0, sub_self, abs_zero] at this
        linarith
      · exact hpos
    have h_small : ∀ t ∈ Set.Icc 0 t₀, |m t - b| ≤ 1 := by
      intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · have h_cont_t₀ : ContinuousWithinAt (fun s => |m s - b|) (Set.Ici 0) t₀ :=
          ((hm_cont.sub continuousOn_const).norm) t₀ ht₀_pos.le
        have h_tend : Tendsto (fun s => |m s - b|) (nhdsWithin t₀ (Set.Ioo 0 t₀))
            (nhds |m t₀ - b|) :=
          h_cont_t₀.tendsto.mono_left (nhdsWithin_mono t₀ fun _ hs => hs.1.le)
        have hev : ∀ᶠ s in nhdsWithin t₀ (Set.Ioo 0 t₀), |m s - b| ≤ 1 := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          by_contra hgt
          push Not at hgt
          exact not_le_of_gt hs.2 (csInf_le hS_bdd ⟨hs.1.le, hgt.le⟩)
        have : NeBot (nhdsWithin t₀ (Set.Ioo 0 t₀)) :=
          mem_closure_iff_nhdsWithin_neBot.mp
            (by rw [closure_Ioo ht₀_pos.ne]; exact ⟨ht₀_pos.le, le_rfl⟩)
        exact le_of_tendsto h_tend hev
      · by_contra hgt
        push Not at hgt
        exact not_le_of_gt hlt (csInf_le hS_bdd ⟨ht.1, hgt.le⟩)
    let g : ℝ → ℝ := fun t => (m t - b) ^ 2 * Real.exp (-2 * L * t)
    have hg_deriv : ∀ t ∈ Set.Ioo 0 t₀,
        HasDerivAt g
          ((2 * (m t - b) * f (m t) - 2 * L * (m t - b) ^ 2) * Real.exp (-2 * L * t)) t := by
      intro t ht
      have hsub_d : HasDerivAt (fun s => m s - b) (f (m t)) t := by
        simpa using (hm t ht.1.le).sub_const b
      have h1 : HasDerivAt (fun s => (m s - b) ^ 2) (2 * (m t - b) * f (m t)) t := by
        convert hsub_d.mul hsub_d using 1
        · ext s; simp only [Pi.mul_apply]; ring
        · ring
      have h2 : HasDerivAt (fun s => Real.exp (-2 * L * s))
          (Real.exp (-2 * L * t) * (-2 * L * 1)) t :=
        ((hasDerivAt_id t).const_mul (-2 * L)).exp
      convert h1.mul h2 using 1
      ring
    have hg_anti : AntitoneOn g (Set.Icc 0 t₀) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t₀) ?_ ?_ ?_
      · exact (((hm_cont.mono Set.Icc_subset_Ici_self).sub continuousOn_const).pow 2).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      · intro t ht
        rw [interior_Icc] at ht
        exact (hg_deriv t ht).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hg_deriv t ht).deriv]
        have hlip := hfb (m t) (h_small t ⟨ht.1.le, ht.2.le⟩)
        have hprod : (m t - b) * f (m t) ≤ L * (m t - b) ^ 2 := by
          calc
            (m t - b) * f (m t) ≤ |(m t - b) * f (m t)| := le_abs_self _
            _ = |m t - b| * |f (m t)| := abs_mul _ _
            _ ≤ |m t - b| * (L * |m t - b|) := mul_le_mul_of_nonneg_left hlip (abs_nonneg _)
            _ = L * (m t - b) ^ 2 := by rw [← sq_abs]; ring
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
    have hg_le := hg_anti ⟨le_rfl, ht₀_pos.le⟩ ⟨ht₀_pos.le, le_rfl⟩ ht₀_pos.le
    dsimp [g] at hg_le
    rw [hm0, sub_self] at hg_le
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hg_le
    have hexp_pos : 0 < Real.exp (-2 * L * t₀) := Real.exp_pos _
    have hsq_ge : 1 ≤ (m t₀ - b) ^ 2 := by
      rw [← sq_abs]
      nlinarith [ht₀_mem.2]
    nlinarith
  intro t ht
  let g : ℝ → ℝ := fun s => (m s - b) ^ 2 * Real.exp (-2 * L * s)
  have hg_deriv : ∀ s ∈ Set.Ioo 0 (t + 1),
      HasDerivAt g
        ((2 * (m s - b) * f (m s) - 2 * L * (m s - b) ^ 2) * Real.exp (-2 * L * s)) s := by
    intro s hs
    have hsub_d : HasDerivAt (fun u => m u - b) (f (m s)) s := by
      simpa using (hm s hs.1.le).sub_const b
    have h1 : HasDerivAt (fun u => (m u - b) ^ 2) (2 * (m s - b) * f (m s)) s := by
      convert hsub_d.mul hsub_d using 1
      · ext u; simp only [Pi.mul_apply]; ring
      · ring
    have h2 : HasDerivAt (fun u => Real.exp (-2 * L * u))
        (Real.exp (-2 * L * s) * (-2 * L * 1)) s :=
      ((hasDerivAt_id s).const_mul (-2 * L)).exp
    convert h1.mul h2 using 1
    ring
  have hg_anti : AntitoneOn g (Set.Icc 0 (t + 1)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (t + 1)) ?_ ?_ ?_
    · exact (((hm_cont.mono Set.Icc_subset_Ici_self).sub continuousOn_const).pow 2).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    · intro s hs
      rw [interior_Icc] at hs
      exact (hg_deriv s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hg_deriv s hs).deriv]
      have hlip := hfb (m s) (h_in s hs.1.le).le
      have hprod : (m s - b) * f (m s) ≤ L * (m s - b) ^ 2 := by
        calc
          (m s - b) * f (m s) ≤ |(m s - b) * f (m s)| := le_abs_self _
          _ = |m s - b| * |f (m s)| := abs_mul _ _
          _ ≤ |m s - b| * (L * |m s - b|) := mul_le_mul_of_nonneg_left hlip (abs_nonneg _)
          _ = L * (m s - b) ^ 2 := by rw [← sq_abs]; ring
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  have hg_le := hg_anti ⟨le_rfl, by linarith⟩ ⟨ht, by linarith⟩ ht
  dsimp [g] at hg_le
  rw [hm0, sub_self] at hg_le
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hg_le
  have hexp_pos : 0 < Real.exp (-2 * L * t) := Real.exp_pos _
  have hsq_le : (m t - b) ^ 2 ≤ 0 := by
    by_contra hgt
    push Not at hgt
    nlinarith
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _)))

/-! ### Multistability Witness and Nonlinear Stability of Steady States -/

/-- Explicit multistability witness at `(γ, λ, μ, θ) = (1, 1.003, 1.81, 10)` (`arXiv:2309.12752v1`,
Section 3.2 and Fig. 5): there exist three distinct positive steady states `0 < x₁ < x₂ < x₃ < 1`
with alternating linear stability (`F'(0) > 0`, `F'(x₁) < 0`, `F'(x₂) > 0`, `F'(x₃) < 0`), and
every trajectory of `m_I' = F(m_I)` on `[0, ∞)` with `0 < m_I 0 < x₂` converges to `x₁`, while
every trajectory with `x₂ < m_I 0` converges to `x₃`. -/
theorem multistability_witness_three_pos_steady_states :
    ∃ x₁ x₂ x₃ : ℝ,
      x₁ ∈ Set.Ioo (0.04 : ℝ) 0.05 ∧
      x₂ ∈ Set.Ioo (0.15 : ℝ) 0.17 ∧
      x₃ ∈ Set.Ioo (0.25 : ℝ) 0.26 ∧
      threeSimplexMeanFieldRhs 1 1.003 1.81 10 x₁ = 0 ∧
      threeSimplexMeanFieldRhs 1 1.003 1.81 10 x₂ = 0 ∧
      threeSimplexMeanFieldRhs 1 1.003 1.81 10 x₃ = 0 ∧
      0 < threeSimplexMeanFieldDeriv 1 1.003 1.81 10 0 ∧
      threeSimplexMeanFieldDeriv 1 1.003 1.81 10 x₁ < 0 ∧
      0 < threeSimplexMeanFieldDeriv 1 1.003 1.81 10 x₂ ∧
      threeSimplexMeanFieldDeriv 1 1.003 1.81 10 x₃ < 0 ∧
      (∀ m : ℝ → ℝ,
        (∀ t ≥ 0, HasDerivAt m (threeSimplexMeanFieldRhs 1 1.003 1.81 10 (m t)) t) →
        0 < m 0 → m 0 < x₂ → Tendsto m atTop (nhds x₁)) ∧
      (∀ m : ℝ → ℝ,
        (∀ t ≥ 0, HasDerivAt m (threeSimplexMeanFieldRhs 1 1.003 1.81 10 (m t)) t) →
        x₂ < m 0 → Tendsto m atTop (nhds x₃)) := by
  let f : ℝ → ℝ := threeSimplexCubicFactor 1 1.003 1.81 10
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun x =>
    (hasDerivAt_threeSimplexCubicFactor 1 1.003 1.81 10 x).continuousAt
  have hf004 : 0 < f 0.04 := by dsimp [f]; rw [threeSimplexCubicFactor_apply]; norm_num
  have hf005 : f 0.05 < 0 := by dsimp [f]; rw [threeSimplexCubicFactor_apply]; norm_num
  have hf015 : f 0.15 < 0 := by dsimp [f]; rw [threeSimplexCubicFactor_apply]; norm_num
  have hf017 : 0 < f 0.17 := by dsimp [f]; rw [threeSimplexCubicFactor_apply]; norm_num
  have hf025 : 0 < f 0.25 := by dsimp [f]; rw [threeSimplexCubicFactor_apply]; norm_num
  have hf026 : f 0.26 < 0 := by dsimp [f]; rw [threeSimplexCubicFactor_apply]; norm_num
  obtain ⟨x₁, hx₁_icc, hx₁_root⟩ := intermediate_value_Icc' (by norm_num : (0.04 : ℝ) ≤ 0.05)
    hf_cont.continuousOn ⟨hf005.le, hf004.le⟩
  obtain ⟨x₂, hx₂_icc, hx₂_root⟩ := intermediate_value_Icc (by norm_num : (0.15 : ℝ) ≤ 0.17)
    hf_cont.continuousOn ⟨hf015.le, hf017.le⟩
  obtain ⟨x₃, hx₃_icc, hx₃_root⟩ := intermediate_value_Icc' (by norm_num : (0.25 : ℝ) ≤ 0.26)
    hf_cont.continuousOn ⟨hf026.le, hf025.le⟩
  have hx₁_oo : x₁ ∈ Set.Ioo (0.04 : ℝ) 0.05 :=
    ⟨lt_of_le_of_ne hx₁_icc.1 (by rintro rfl; linarith),
     lt_of_le_of_ne hx₁_icc.2 (by rintro rfl; linarith)⟩
  have hx₂_oo : x₂ ∈ Set.Ioo (0.15 : ℝ) 0.17 :=
    ⟨lt_of_le_of_ne hx₂_icc.1 (by rintro rfl; linarith),
     lt_of_le_of_ne hx₂_icc.2 (by rintro rfl; linarith)⟩
  have hx₃_oo : x₃ ∈ Set.Ioo (0.25 : ℝ) 0.26 :=
    ⟨lt_of_le_of_ne hx₃_icc.1 (by rintro rfl; linarith),
     lt_of_le_of_ne hx₃_icc.2 (by rintro rfl; linarith)⟩
  have hx₁_pos : 0 < x₁ := by linarith [hx₁_oo.1]
  have hx₁₂ : x₁ < x₂ := by linarith [hx₁_oo.2, hx₂_oo.1]
  have hx₂₃ : x₂ < x₃ := by linarith [hx₂_oo.2, hx₃_oo.1]
  have hvieta := threeSimplexCubicFactor_eq_vieta_poly (by norm_num : (10 : ℝ) ≠ 0)
    hx₁_root hx₂_root hx₃_root hx₁₂.ne (hx₁₂.trans hx₂₃).ne hx₂₃.ne
  have hF_fac : ∀ x : ℝ, threeSimplexMeanFieldRhs 1 1.003 1.81 10 x =
      -(10 / 6) * x * (x - x₁) * (x - x₂) * (x - x₃) := by
    intro x
    have hmul : threeSimplexMeanFieldRhs 1 1.003 1.81 10 x =
        x * threeSimplexCubicFactor 1 1.003 1.81 10 x := by
      rw [threeSimplexMeanFieldRhs_apply, threeSimplexCubicFactor_apply]
      ring
    rw [hmul, hvieta x]
    ring
  have hrhs₁ : threeSimplexMeanFieldRhs 1 1.003 1.81 10 x₁ = 0 := by rw [hF_fac]; ring
  have hrhs₂ : threeSimplexMeanFieldRhs 1 1.003 1.81 10 x₂ = 0 := by rw [hF_fac]; ring
  have hrhs₃ : threeSimplexMeanFieldRhs 1 1.003 1.81 10 x₃ = 0 := by rw [hF_fac]; ring
  have hF_cont : Continuous (threeSimplexMeanFieldRhs 1 1.003 1.81 10) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hasDerivAt_threeSimplexMeanFieldRhs 1 1.003 1.81 10 x).continuousAt
  have hF'_x₁ : threeSimplexMeanFieldDeriv 1 1.003 1.81 10 x₁ < 0 := by
    rw [threeSimplexMeanFieldDeriv_eq_mul_cubicDeriv hx₁_root]
    have hcd : threeSimplexCubicDeriv 1.003 1.81 10 x₁ =
        -(10 / 6) * (x₁ - x₂) * (x₁ - x₃) := by
      have hd1 := hasDerivAt_threeSimplexCubicFactor 1 1.003 1.81 10 x₁
      have hd2 : HasDerivAt (fun y => -(10 / 6) * (y - x₁) * (y - x₂) * (y - x₃))
          (-(10 / 6) * (x₁ - x₂) * (x₁ - x₃)) x₁ := by
        have ha : HasDerivAt (fun y => -(10 / 6) * (y - x₁)) (-(10 / 6) * 1) x₁ :=
          ((hasDerivAt_id x₁).sub_const x₁).const_mul (-(10 / 6))
        have hb : HasDerivAt (fun y => (y - x₂) * (y - x₃))
            (1 * (x₁ - x₃) + (x₁ - x₂) * 1) x₁ :=
          ((hasDerivAt_id x₁).sub_const x₂).mul ((hasDerivAt_id x₁).sub_const x₃)
        convert ha.mul hb using 1
        · ext y; simp only [Pi.mul_apply]; ring
        · ring
      have heq : threeSimplexCubicFactor 1 1.003 1.81 10 =
          fun y => -(10 / 6) * (y - x₁) * (y - x₂) * (y - x₃) := funext hvieta
      rw [heq] at hd1
      exact hd1.unique hd2
    rw [hcd]
    have h1 : 0 < x₂ - x₁ := sub_pos.mpr hx₁₂
    have h2 : 0 < x₃ - x₁ := sub_pos.mpr (hx₁₂.trans hx₂₃)
    have hprod : 0 < (10 / 6 : ℝ) * x₁ * (x₂ - x₁) * (x₃ - x₁) := by positivity
    linarith
  have hF'_x₂ : 0 < threeSimplexMeanFieldDeriv 1 1.003 1.81 10 x₂ := by
    rw [threeSimplexMeanFieldDeriv_eq_mul_cubicDeriv hx₂_root]
    have hcd : threeSimplexCubicDeriv 1.003 1.81 10 x₂ =
        -(10 / 6) * (x₂ - x₁) * (x₂ - x₃) := by
      have hd1 := hasDerivAt_threeSimplexCubicFactor 1 1.003 1.81 10 x₂
      have hd2 : HasDerivAt (fun y => -(10 / 6) * (y - x₁) * (y - x₂) * (y - x₃))
          (-(10 / 6) * (x₂ - x₁) * (x₂ - x₃)) x₂ := by
        have ha : HasDerivAt (fun y => -(10 / 6) * (y - x₁) * (y - x₃))
            ((-(10 / 6) * 1) * (x₂ - x₃) + (-(10 / 6) * (x₂ - x₁)) * 1) x₂ :=
          (((hasDerivAt_id x₂).sub_const x₁).const_mul (-(10 / 6))).mul
            ((hasDerivAt_id x₂).sub_const x₃)
        have hb : HasDerivAt (fun y => y - x₂) 1 x₂ := (hasDerivAt_id x₂).sub_const x₂
        convert ha.mul hb using 1
        · ext y; simp only [Pi.mul_apply]; ring
        · ring
      have heq : threeSimplexCubicFactor 1 1.003 1.81 10 =
          fun y => -(10 / 6) * (y - x₁) * (y - x₂) * (y - x₃) := funext hvieta
      rw [heq] at hd1
      exact hd1.unique hd2
    rw [hcd]
    have h1 : 0 < x₂ - x₁ := sub_pos.mpr hx₁₂
    have h2 : 0 < x₃ - x₂ := sub_pos.mpr hx₂₃
    have hx₂_pos : 0 < x₂ := hx₁_pos.trans hx₁₂
    have hprod : 0 < (10 / 6 : ℝ) * x₂ * (x₂ - x₁) * (x₃ - x₂) := by positivity
    linarith
  have hF'_x₃ : threeSimplexMeanFieldDeriv 1 1.003 1.81 10 x₃ < 0 := by
    rw [threeSimplexMeanFieldDeriv_eq_mul_cubicDeriv hx₃_root]
    have hcd : threeSimplexCubicDeriv 1.003 1.81 10 x₃ =
        -(10 / 6) * (x₃ - x₁) * (x₃ - x₂) := by
      have hd1 := hasDerivAt_threeSimplexCubicFactor 1 1.003 1.81 10 x₃
      have hd2 : HasDerivAt (fun y => -(10 / 6) * (y - x₁) * (y - x₂) * (y - x₃))
          (-(10 / 6) * (x₃ - x₁) * (x₃ - x₂)) x₃ := by
        have ha : HasDerivAt (fun y => -(10 / 6) * (y - x₁) * (y - x₂))
            ((-(10 / 6) * 1) * (x₃ - x₂) + (-(10 / 6) * (x₃ - x₁)) * 1) x₃ :=
          (((hasDerivAt_id x₃).sub_const x₁).const_mul (-(10 / 6))).mul
            ((hasDerivAt_id x₃).sub_const x₂)
        have hb : HasDerivAt (fun y => y - x₃) 1 x₃ := (hasDerivAt_id x₃).sub_const x₃
        convert ha.mul hb using 1
        ring
      have heq : threeSimplexCubicFactor 1 1.003 1.81 10 =
          fun y => -(10 / 6) * (y - x₁) * (y - x₂) * (y - x₃) := funext hvieta
      rw [heq] at hd1
      exact hd1.unique hd2
    rw [hcd]
    have h1 : 0 < x₃ - x₁ := sub_pos.mpr (hx₁₂.trans hx₂₃)
    have h2 : 0 < x₃ - x₂ := sub_pos.mpr hx₂₃
    have hx₃_pos : 0 < x₃ := hx₁_pos.trans (hx₁₂.trans hx₂₃)
    have hprod : 0 < (10 / 6 : ℝ) * x₃ * (x₃ - x₁) * (x₃ - x₂) := by positivity
    linarith
  refine ⟨x₁, x₂, x₃, hx₁_oo, hx₂_oo, hx₃_oo, hrhs₁, hrhs₂, hrhs₃, ?_, hF'_x₁, hF'_x₂, hF'_x₃,
    ?_, ?_⟩
  · simp only [threeSimplexMeanFieldDeriv_zero]; norm_num
  · intro m hm hm0_pos hm0_lt
    obtain ⟨L, _, hlip⟩ := cubic_factor_lipschitz_bound (by linarith : x₁ - 1 ≤ x₁)
      (by linarith : x₁ ≤ x₁ + 1) hrhs₁
    rcases lt_trichotomy (m 0) x₁ with hlt | heq | hgt
    · refine tendsto_of_deriv_pos_on_Ioo hF_cont
        (fun y hy => hlip y ⟨by linarith [hy.1, hm0_pos, hx₁_oo.2], by linarith [hy.2]⟩)
        (fun y hy => ?_) hm ⟨hm0_pos, hlt⟩
      rw [hF_fac]
      have h1 : y - x₁ < 0 := sub_neg.mpr hy.2
      have h2 : y - x₂ < 0 := sub_neg.mpr (hy.2.trans hx₁₂)
      have h3 : y - x₃ < 0 := sub_neg.mpr (hy.2.trans (hx₁₂.trans hx₂₃))
      have hp1 : 0 < (10 / 6 : ℝ) * y * (x₁ - y) := mul_pos (by positivity [hy.1]) (by linarith)
      have hp2 : 0 < (x₂ - y) * (x₃ - y) := mul_pos (by linarith) (by linarith)
      nlinarith
    · have hconst := ode_const_of_equilibrium
        (fun y hy => hlip y ⟨by linarith [(abs_le.mp hy).1], by linarith [(abs_le.mp hy).2]⟩)
        hm heq
      exact tendsto_const_nhds.congr'
        ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht => (hconst t ht).symm)
    · have hx₂_le : x₂ ≤ x₁ + 1 := by linarith [hx₁_oo.1, hx₂_oo.2]
      refine tendsto_of_deriv_neg_on_Ioo hF_cont
        (fun y hy => hlip y ⟨by linarith [hy.1], by linarith [hy.2]⟩)
        (fun y hy => ?_) hm ⟨hgt, hm0_lt⟩
      rw [hF_fac]
      have hy_pos : 0 < y := hx₁_pos.trans hy.1
      have h1 : 0 < y - x₁ := sub_pos.mpr hy.1
      have h2 : y - x₂ < 0 := sub_neg.mpr hy.2
      have h3 : y - x₃ < 0 := sub_neg.mpr (hy.2.trans hx₂₃)
      have hp1 : 0 < (10 / 6 : ℝ) * y * (y - x₁) := by positivity
      have hp2 : 0 < (x₂ - y) * (x₃ - y) := mul_pos (by linarith) (by linarith)
      nlinarith
  · intro m hm hm0_gt
    let B : ℝ := max (x₃ + 1) (m 0 + 1)
    have hx₃_lt_B : x₃ < B := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hm0_lt_B : m 0 < B := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    obtain ⟨L, _, hlip⟩ := cubic_factor_lipschitz_bound (by linarith : x₃ - 1 ≤ x₃)
      (by linarith [hx₃_lt_B] : x₃ ≤ B) hrhs₃
    rcases lt_trichotomy (m 0) x₃ with hlt | heq | hgt
    · have hx₃_ge : x₃ - 1 ≤ x₂ := by linarith [hx₂_oo.1, hx₃_oo.2]
      refine tendsto_of_deriv_pos_on_Ioo hF_cont
        (fun y hy => hlip y ⟨by linarith [hy.1], by linarith [hy.2, hx₃_lt_B]⟩)
        (fun y hy => ?_) hm ⟨hm0_gt, hlt⟩
      rw [hF_fac]
      have hy_pos : 0 < y := (hx₁_pos.trans hx₁₂).trans hy.1
      have h1 : 0 < y - x₁ := sub_pos.mpr (hx₁₂.trans hy.1)
      have h2 : 0 < y - x₂ := sub_pos.mpr hy.1
      have h3 : y - x₃ < 0 := sub_neg.mpr hy.2
      have hp1 : 0 < (10 / 6 : ℝ) * y * (y - x₁) * (y - x₂) := by positivity
      nlinarith
    · have hconst := ode_const_of_equilibrium
        (fun y hy => hlip y
          ⟨by linarith [(abs_le.mp hy).1],
           by linarith [(abs_le.mp hy).2, le_max_left (x₃ + 1) (m 0 + 1)]⟩)
        hm heq
      exact tendsto_const_nhds.congr'
        ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht => (hconst t ht).symm)
    · refine tendsto_of_deriv_neg_on_Ioo hF_cont
        (fun y hy => hlip y ⟨by linarith [hy.1], hy.2⟩)
        (fun y hy => ?_) hm ⟨hgt, hm0_lt_B⟩
      rw [hF_fac]
      have hy_pos : 0 < y := ((hx₁_pos.trans hx₁₂).trans hx₂₃).trans hy.1
      have h1 : 0 < y - x₁ := sub_pos.mpr ((hx₁₂.trans hx₂₃).trans hy.1)
      have h2 : 0 < y - x₂ := sub_pos.mpr (hx₂₃.trans hy.1)
      have h3 : 0 < y - x₃ := sub_pos.mpr hy.1
      have hp1 : 0 < (10 / 6 : ℝ) * y * (y - x₁) * (y - x₂) * (y - x₃) := by positivity
      nlinarith

/-- General stability of the largest positive steady state `x_max` (`arXiv:2309.12752v1`, line 550):
whenever `0 < θ`, `0 < x_max`, `F(x_max) = 0`, and `F(x) ≠ 0` for all `x > x_max`, we have
`F(x) < 0` for all `x > x_max`, `F'(x_max) ≤ 0`, and every solution `m` on `[0, ∞)` with
`x_max ≤ m 0` converges to `x_max`. -/
theorem tendsto_largest_pos_steady_state {γ lam μ θ x_max : ℝ} (hθ : 0 < θ) (hx : 0 < x_max)
    (hroot : threeSimplexMeanFieldRhs γ lam μ θ x_max = 0)
    (hlargest : ∀ x > x_max, threeSimplexMeanFieldRhs γ lam μ θ x ≠ 0) :
    (∀ x > x_max, threeSimplexMeanFieldRhs γ lam μ θ x < 0) ∧
      threeSimplexMeanFieldDeriv γ lam μ θ x_max ≤ 0 ∧
      (∀ m : ℝ → ℝ,
        (∀ t ≥ 0, HasDerivAt m (threeSimplexMeanFieldRhs γ lam μ θ (m t)) t) →
        x_max ≤ m 0 → Tendsto m atTop (nhds x_max)) := by
  have hF_cont : Continuous (threeSimplexMeanFieldRhs γ lam μ θ) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hasDerivAt_threeSimplexMeanFieldRhs γ lam μ θ x).continuousAt
  have hneg : ∀ x > x_max, threeSimplexMeanFieldRhs γ lam μ θ x < 0 := by
    intro x hx_gt
    by_contra hge
    push Not at hge
    have hx_pos_val : 0 < threeSimplexMeanFieldRhs γ lam μ θ x :=
      lt_of_le_of_ne hge (hlargest x hx_gt).symm
    let R : ℝ := max (x + 1) (6 * (|lam - γ| + |μ / 2 - lam| + |θ / 6 - μ / 2| + 1) / θ + 2)
    have hR_gt_x : x < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hR_gt_one : 1 < R := by
      have : x + 1 ≤ R := le_max_left _ _
      linarith [hx.trans hx_gt]
    have hR_bound : 6 * (|lam - γ| + |μ / 2 - lam| + |θ / 6 - μ / 2| + 1) / θ < R :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hFR_neg : threeSimplexMeanFieldRhs γ lam μ θ R < 0 := by
      have hR_pos : 0 < R := by linarith
      have hR2 : R ≤ R ^ 2 := by nlinarith
      have hR3 : R ^ 2 ≤ R ^ 3 := by nlinarith
      have h1R2 : 1 ≤ R ^ 2 := by linarith
      have h1 : lam - γ ≤ |lam - γ| * R ^ 2 := by
        have := le_abs_self (lam - γ)
        nlinarith [abs_nonneg (lam - γ)]
      have h2 : (μ / 2 - lam) * R ≤ |μ / 2 - lam| * R ^ 2 := by
        have := le_abs_self (μ / 2 - lam)
        nlinarith [abs_nonneg (μ / 2 - lam)]
      have h3 : (θ / 6 - μ / 2) * R ^ 2 ≤ |θ / 6 - μ / 2| * R ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg R)
      have htheta_R : |lam - γ| + |μ / 2 - lam| + |θ / 6 - μ / 2| < (θ / 6) * R := by
        have := (div_lt_iff₀ hθ).mp hR_bound
        linarith
      have htheta_R3 :
          (|lam - γ| + |μ / 2 - lam| + |θ / 6 - μ / 2|) * R ^ 2 < (θ / 6) * R ^ 3 := by
        nlinarith [sq_pos_of_pos hR_pos]
      have hdist : (|lam - γ| + |μ / 2 - lam| + |θ / 6 - μ / 2|) * R ^ 2 =
          |lam - γ| * R ^ 2 + |μ / 2 - lam| * R ^ 2 + |θ / 6 - μ / 2| * R ^ 2 := by ring
      have hcub_neg : threeSimplexCubicFactor γ lam μ θ R < 0 := by
        rw [threeSimplexCubicFactor_apply]
        linarith
      have hmul : threeSimplexMeanFieldRhs γ lam μ θ R =
          R * threeSimplexCubicFactor γ lam μ θ R := by
        rw [threeSimplexMeanFieldRhs_apply, threeSimplexCubicFactor_apply]
        ring
      rw [hmul]
      exact mul_neg_of_pos_of_neg hR_pos hcub_neg
    obtain ⟨z, hz, hz_root⟩ := intermediate_value_Icc' hR_gt_x.le hF_cont.continuousOn
      ⟨hFR_neg.le, hx_pos_val.le⟩
    have hz_gt : x_max < z := hx_gt.trans_le hz.1
    exact hlargest z hz_gt hz_root
  refine ⟨hneg, ?_, ?_⟩
  · have hslope : Tendsto
        (fun x => (threeSimplexMeanFieldRhs γ lam μ θ x -
            threeSimplexMeanFieldRhs γ lam μ θ x_max) / (x - x_max))
        (nhdsWithin x_max (Set.Ioi x_max))
        (nhds (threeSimplexMeanFieldDeriv γ lam μ θ x_max)) := by
      have hsl : Tendsto
          (fun x => slope (threeSimplexMeanFieldRhs γ lam μ θ) x_max x)
          (nhdsWithin x_max (Set.Ioi x_max))
          (nhds (threeSimplexMeanFieldDeriv γ lam μ θ x_max)) :=
        (hasDerivAt_iff_tendsto_slope.mp
          (hasDerivAt_threeSimplexMeanFieldRhs γ lam μ θ x_max)).mono_left
          (nhdsWithin_mono x_max (s := Set.Ioi x_max) (t := {x | x ≠ x_max})
            (fun _ hx_gt => ne_of_gt hx_gt))
      simp_rw [slope_def_field] at hsl
      exact hsl
    have hev : ∀ᶠ x in nhdsWithin x_max (Set.Ioi x_max),
        (threeSimplexMeanFieldRhs γ lam μ θ x -
          threeSimplexMeanFieldRhs γ lam μ θ x_max) / (x - x_max) ≤ 0 := by
      filter_upwards [self_mem_nhdsWithin] with x hx_gt
      rw [hroot, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg (hneg x hx_gt).le (sub_pos.mpr hx_gt).le
    exact le_of_tendsto hslope hev
  · intro m hm hm0
    let B : ℝ := max (x_max + 1) (m 0 + 1)
    have hxmax_lt_B : x_max < B := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hm0_lt_B : m 0 < B := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    obtain ⟨L, _, hlip⟩ := cubic_factor_lipschitz_bound (by linarith : x_max - 1 ≤ x_max)
      (by linarith [hxmax_lt_B] : x_max ≤ B) hroot
    rcases eq_or_lt_of_le hm0 with hm0_eq | hm0_gt
    · have hconst := ode_const_of_equilibrium
        (fun y hy => hlip y
          ⟨by linarith [(abs_le.mp hy).1],
           by linarith [(abs_le.mp hy).2, le_max_left (x_max + 1) (m 0 + 1)]⟩)
        hm hm0_eq.symm
      exact tendsto_const_nhds.congr'
        ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht => (hconst t ht).symm)
    · exact tendsto_of_deriv_neg_on_Ioo hF_cont
        (fun y hy => hlip y ⟨by linarith [hy.1], hy.2⟩)
        (fun y hy => hneg y hy.1) hm ⟨hm0_gt, hm0_lt_B⟩

/-! ### Asymptotic Expansion for Small `(μ, θ)` -/

/-- First-order perturbative approximation
`x_asymp = 1 - γ / λ + γ (λ - γ) / (2 λ³) μ + γ (λ - γ)² / (6 λ⁴) θ`
to the endemic steady state for small `(μ, θ)` (`arXiv:2309.12752v1`, Eq. (40)). -/
noncomputable def threeSimplexAsymptotic (γ lam μ θ : ℝ) : ℝ :=
  1 - γ / lam + γ * (lam - γ) / (2 * lam ^ 3) * μ + γ * (lam - γ) ^ 2 / (6 * lam ^ 4) * θ

private lemma threeSimplexAsymptotic_residual_bound {γ lam μ θ M₀ : ℝ} (hlam_pos : 0 < lam)
    (hM₀_def : M₀ = |1 - γ / lam| + |γ * (lam - γ) / (2 * lam ^ 3)| +
      |γ * (lam - γ) ^ 2 / (6 * lam ^ 4)| + 2)
    (hμ_half : |μ| < 1 / 2) (hθ_half : |θ| < 1 / 2) :
    |threeSimplexCubicFactor γ lam μ θ (threeSimplexAsymptotic γ lam μ θ)| ≤
      (2 * ((1 / 2) * (1 + 2 * M₀) *
          (|γ * (lam - γ) / (2 * lam ^ 3)| + |γ * (lam - γ) ^ 2 / (6 * lam ^ 4)|) +
        (1 / 2) * (|γ * (lam - γ) / (2 * lam ^ 3)| + |γ * (lam - γ) ^ 2 / (6 * lam ^ 4)|) ^ 2) +
      2 * ((1 / 6) * (|γ * (lam - γ) / (2 * lam ^ 3)| + |γ * (lam - γ) ^ 2 / (6 * lam ^ 4)|) *
        (2 * M₀ + 3 * M₀ ^ 2)) + 1) * (μ ^ 2 + θ ^ 2) := by
  let x₀ : ℝ := 1 - γ / lam
  let c₁ : ℝ := γ * (lam - γ) / (2 * lam ^ 3)
  let c₂ : ℝ := γ * (lam - γ) ^ 2 / (6 * lam ^ 4)
  let xa : ℝ := threeSimplexAsymptotic γ lam μ θ
  let d : ℝ := c₁ * μ + c₂ * θ
  have hxa_eq : xa = x₀ + c₁ * μ + c₂ * θ := rfl
  have hM₀_nn : 0 ≤ M₀ := by
    rw [hM₀_def]
    linarith [abs_nonneg x₀, abs_nonneg c₁, abs_nonneg c₂]
  have hx₀_le : |x₀| ≤ M₀ := by
    rw [hM₀_def]
    linarith [abs_nonneg c₁, abs_nonneg c₂]
  have hxa_le : |xa| ≤ M₀ := by
    have htri1 := abs_add_le (x₀ + c₁ * μ) (c₂ * θ)
    have htri2 := abs_add_le x₀ (c₁ * μ)
    rw [abs_mul] at htri1
    rw [abs_mul] at htri2
    rw [hxa_eq, hM₀_def]
    nlinarith [abs_nonneg c₁, abs_nonneg c₂]
  have hlam_x₀ : lam * x₀ = lam - γ := by
    dsimp [x₀]
    field_simp [hlam_pos.ne']
  have hlam_c₁ : lam * c₁ = (1 / 2) * (x₀ - x₀ ^ 2) := by
    dsimp [c₁, x₀]
    field_simp [hlam_pos.ne']
    ring
  have hlam_c₂ : lam * c₂ = (1 / 6) * (x₀ ^ 2 - x₀ ^ 3) := by
    dsimp [c₂, x₀]
    field_simp [hlam_pos.ne']
    ring
  have hR_id : threeSimplexCubicFactor γ lam μ θ xa =
      ((1 / 2) * (1 - 2 * x₀) * d - (1 / 2) * d ^ 2) * μ +
      ((1 / 6) * d * ((xa + x₀) - (xa ^ 2 + xa * x₀ + x₀ ^ 2))) * θ := by
    have hxa_d : xa = x₀ + d := by rw [hxa_eq]; dsimp [d]; ring
    have hpoly : threeSimplexCubicFactor γ lam μ θ (x₀ + d) =
        ((lam - γ) - lam * x₀) +
        ((1 / 2) * (x₀ - x₀ ^ 2) - lam * c₁) * μ +
        ((1 / 6) * (x₀ ^ 2 - x₀ ^ 3) - lam * c₂) * θ +
        ((1 / 2) * (1 - 2 * x₀) * d - (1 / 2) * d ^ 2) * μ +
        ((1 / 6) * d * (((x₀ + d) + x₀) - ((x₀ + d) ^ 2 + (x₀ + d) * x₀ + x₀ ^ 2))) * θ := by
      have hd_def : d = c₁ * μ + c₂ * θ := rfl
      calc
        threeSimplexCubicFactor γ lam μ θ (x₀ + d)
            = (lam - γ) - lam * x₀ - lam * d +
              (1 / 2) * ((x₀ + d) - (x₀ + d) ^ 2) * μ +
              (1 / 6) * ((x₀ + d) ^ 2 - (x₀ + d) ^ 3) * θ := by
                rw [threeSimplexCubicFactor_apply]
                ring
        _ = ((lam - γ) - lam * x₀) +
            ((1 / 2) * (x₀ - x₀ ^ 2) - lam * c₁) * μ +
            ((1 / 6) * (x₀ ^ 2 - x₀ ^ 3) - lam * c₂) * θ +
            ((1 / 2) * (1 - 2 * x₀) * d - (1 / 2) * d ^ 2) * μ +
            ((1 / 6) * d * (((x₀ + d) + x₀) - ((x₀ + d) ^ 2 + (x₀ + d) * x₀ + x₀ ^ 2))) * θ := by
              rw [hd_def]
              ring
    rw [hxa_d, hpoly, hlam_x₀, hlam_c₁, hlam_c₂]
    ring
  have hd_lin : |d| ≤ (|c₁| + |c₂|) * (|μ| + |θ|) := by
    dsimp [d]
    have htri := abs_add_le (c₁ * μ) (c₂ * θ)
    rw [abs_mul, abs_mul] at htri
    have hmul_le : |c₁| * |μ| + |c₂| * |θ| ≤ (|c₁| + |c₂|) * (|μ| + |θ|) := by
      nlinarith [abs_nonneg c₁, abs_nonneg c₂, abs_nonneg μ, abs_nonneg θ]
    linarith
  have hc_nn : 0 ≤ |c₁| + |c₂| := add_nonneg (abs_nonneg c₁) (abs_nonneg c₂)
  have hd_one : |d| ≤ |c₁| + |c₂| :=
    hd_lin.trans (mul_le_of_le_one_right hc_nn (by linarith))
  have hab_le : |μ| * |θ| ≤ |μ| ^ 2 + |θ| ^ 2 := by
    have h2ab : 2 * |μ| * |θ| ≤ |μ| ^ 2 + |θ| ^ 2 := two_mul_le_add_sq |μ| |θ|
    nlinarith [abs_nonneg μ, abs_nonneg θ]
  have h_sum_mu : (|μ| + |θ|) * |μ| ≤ 2 * (μ ^ 2 + θ ^ 2) := by
    calc
      (|μ| + |θ|) * |μ| = |μ| ^ 2 + |μ| * |θ| := by ring
      _ ≤ (|μ| ^ 2 + |θ| ^ 2) + (|μ| ^ 2 + |θ| ^ 2) :=
          add_le_add (le_add_of_nonneg_right (sq_nonneg _)) hab_le
      _ = 2 * (μ ^ 2 + θ ^ 2) := by rw [sq_abs, sq_abs]; ring
  have h_sum_th : (|μ| + |θ|) * |θ| ≤ 2 * (μ ^ 2 + θ ^ 2) := by
    calc
      (|μ| + |θ|) * |θ| = |θ| ^ 2 + |μ| * |θ| := by ring
      _ ≤ (|μ| ^ 2 + |θ| ^ 2) + (|μ| ^ 2 + |θ| ^ 2) :=
          add_le_add (le_add_of_nonneg_left (sq_nonneg _)) hab_le
      _ = 2 * (μ ^ 2 + θ ^ 2) := by rw [sq_abs, sq_abs]; ring
  have hhalf_nn : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hsixth_nn : (0 : ℝ) ≤ 1 / 6 := by norm_num
  have htwo_nn : (0 : ℝ) ≤ 2 := by norm_num
  have hthree_nn : (0 : ℝ) ≤ 3 := by norm_num
  have hterm3 : |(1 / 2) * (1 - 2 * x₀) * d - (1 / 2) * d ^ 2| ≤
      ((1 / 2) * (1 + 2 * M₀) * (|c₁| + |c₂|) + (1 / 2) * (|c₁| + |c₂|) ^ 2) * (|μ| + |θ|) := by
    have h1 := abs_sub ((1 / 2) * (1 - 2 * x₀) * d) ((1 / 2) * d ^ 2)
    have h2 := abs_sub (1 : ℝ) (2 * x₀)
    rw [abs_mul, abs_mul, abs_mul, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
    rw [abs_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
    have hsq_lin : |d| ^ 2 ≤ (|c₁| + |c₂|) ^ 2 * (|μ| + |θ|) := by
      calc
        |d| ^ 2 = |d| * |d| := sq _
        _ ≤ (|c₁| + |c₂|) * ((|c₁| + |c₂|) * (|μ| + |θ|)) :=
            mul_le_mul hd_one hd_lin (abs_nonneg d) hc_nn
        _ = (|c₁| + |c₂|) ^ 2 * (|μ| + |θ|) := by ring
    have h12x₀_nn : 0 ≤ 1 + 2 * M₀ := add_nonneg zero_le_one (mul_nonneg htwo_nn hM₀_nn)
    have h12x₀ : |1 - 2 * x₀| ≤ 1 + 2 * M₀ := by
      have h2' : 1 + 2 * |x₀| ≤ 1 + 2 * M₀ :=
        add_le_add_right (mul_le_mul_of_nonneg_left hx₀_le htwo_nn) (1 : ℝ)
      exact h2.trans h2'
    calc
      |(1 / 2) * (1 - 2 * x₀) * d - (1 / 2) * d ^ 2|
        ≤ (1 / 2) * |1 - 2 * x₀| * |d| + (1 / 2) * |d| ^ 2 := h1
      _ ≤ (1 / 2) * (1 + 2 * M₀) * ((|c₁| + |c₂|) * (|μ| + |θ|)) +
            (1 / 2) * ((|c₁| + |c₂|) ^ 2 * (|μ| + |θ|)) :=
          add_le_add
            (mul_le_mul (mul_le_mul_of_nonneg_left h12x₀ hhalf_nn) hd_lin
              (abs_nonneg d) (mul_nonneg hhalf_nn h12x₀_nn))
            (mul_le_mul_of_nonneg_left hsq_lin hhalf_nn)
      _ = ((1 / 2) * (1 + 2 * M₀) * (|c₁| + |c₂|) + (1 / 2) * (|c₁| + |c₂|) ^ 2) *
            (|μ| + |θ|) := by ring
  have hpoly_nn : 0 ≤ 2 * M₀ + 3 * M₀ ^ 2 :=
    add_nonneg (mul_nonneg htwo_nn hM₀_nn) (mul_nonneg hthree_nn (sq_nonneg M₀))
  have hterm4 : |(1 / 6) * d * ((xa + x₀) - (xa ^ 2 + xa * x₀ + x₀ ^ 2))| ≤
      (1 / 6) * (|c₁| + |c₂|) * (2 * M₀ + 3 * M₀ ^ 2) * (|μ| + |θ|) := by
    have h1 := abs_sub (xa + x₀) (xa ^ 2 + xa * x₀ + x₀ ^ 2)
    have h2 := abs_add_le xa x₀
    have h3 := abs_add_le (xa ^ 2 + xa * x₀) (x₀ ^ 2)
    have h4 := abs_add_le (xa ^ 2) (xa * x₀)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
    rw [abs_pow] at h3
    rw [abs_pow, abs_mul] at h4
    have hxa2 : |xa| ^ 2 ≤ M₀ ^ 2 := by
      rw [sq, sq]; exact mul_le_mul hxa_le hxa_le (abs_nonneg _) hM₀_nn
    have hx₀2 : |x₀| ^ 2 ≤ M₀ ^ 2 := by
      rw [sq, sq]; exact mul_le_mul hx₀_le hx₀_le (abs_nonneg _) hM₀_nn
    have hxax₀ : |xa| * |x₀| ≤ M₀ ^ 2 := by
      rw [sq]; exact mul_le_mul hxa_le hx₀_le (abs_nonneg _) hM₀_nn
    have hpoly_le : |(xa + x₀) - (xa ^ 2 + xa * x₀ + x₀ ^ 2)| ≤ 2 * M₀ + 3 * M₀ ^ 2 := by
      calc
        |(xa + x₀) - (xa ^ 2 + xa * x₀ + x₀ ^ 2)|
          ≤ (|xa| + |x₀|) + (|xa| ^ 2 + |xa| * |x₀| + |x₀| ^ 2) := by linarith [h1, h2, h3, h4]
        _ ≤ (M₀ + M₀) + (M₀ ^ 2 + M₀ ^ 2 + M₀ ^ 2) :=
            add_le_add (add_le_add hxa_le hx₀_le) (add_le_add (add_le_add hxa2 hxax₀) hx₀2)
        _ = 2 * M₀ + 3 * M₀ ^ 2 := by ring
    calc
      1 / 6 * |d| * |(xa + x₀) - (xa ^ 2 + xa * x₀ + x₀ ^ 2)|
        ≤ 1 / 6 * ((|c₁| + |c₂|) * (|μ| + |θ|)) * (2 * M₀ + 3 * M₀ ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hd_lin hsixth_nn) hpoly_le
            (abs_nonneg _)
            (mul_nonneg hsixth_nn (mul_nonneg hc_nn (add_nonneg (abs_nonneg μ) (abs_nonneg θ))))
      _ = (1 / 6) * (|c₁| + |c₂|) * (2 * M₀ + 3 * M₀ ^ 2) * (|μ| + |θ|) := by ring
  have hA_coeff_nn : 0 ≤ (1 / 2) * (1 + 2 * M₀) * (|c₁| + |c₂|) +
      (1 / 2) * (|c₁| + |c₂|) ^ 2 :=
    add_nonneg
      (mul_nonneg (mul_nonneg hhalf_nn (add_nonneg zero_le_one (mul_nonneg htwo_nn hM₀_nn))) hc_nn)
      (mul_nonneg hhalf_nn (sq_nonneg _))
  have hB_coeff_nn : 0 ≤ (1 / 6) * (|c₁| + |c₂|) * (2 * M₀ + 3 * M₀ ^ 2) :=
    mul_nonneg (mul_nonneg hsixth_nn hc_nn) hpoly_nn
  have hA_term : |(1 / 2) * (1 - 2 * x₀) * d - (1 / 2) * d ^ 2| * |μ| ≤
      2 * ((1 / 2) * (1 + 2 * M₀) * (|c₁| + |c₂|) + (1 / 2) * (|c₁| + |c₂|) ^ 2) *
        (μ ^ 2 + θ ^ 2) := by
    calc
      |(1 / 2) * (1 - 2 * x₀) * d - (1 / 2) * d ^ 2| * |μ|
        ≤ (((1 / 2) * (1 + 2 * M₀) * (|c₁| + |c₂|) + (1 / 2) * (|c₁| + |c₂|) ^ 2) *
            (|μ| + |θ|)) * |μ| :=
          mul_le_mul_of_nonneg_right hterm3 (abs_nonneg μ)
      _ = ((1 / 2) * (1 + 2 * M₀) * (|c₁| + |c₂|) + (1 / 2) * (|c₁| + |c₂|) ^ 2) *
            ((|μ| + |θ|) * |μ|) := by ring
      _ ≤ ((1 / 2) * (1 + 2 * M₀) * (|c₁| + |c₂|) + (1 / 2) * (|c₁| + |c₂|) ^ 2) *
            (2 * (μ ^ 2 + θ ^ 2)) :=
          mul_le_mul_of_nonneg_left h_sum_mu hA_coeff_nn
      _ = 2 * ((1 / 2) * (1 + 2 * M₀) * (|c₁| + |c₂|) + (1 / 2) * (|c₁| + |c₂|) ^ 2) *
            (μ ^ 2 + θ ^ 2) := by ring
  have hB_term : |(1 / 6) * d * ((xa + x₀) - (xa ^ 2 + xa * x₀ + x₀ ^ 2))| * |θ| ≤
      2 * ((1 / 6) * (|c₁| + |c₂|) * (2 * M₀ + 3 * M₀ ^ 2)) * (μ ^ 2 + θ ^ 2) := by
    calc
      |(1 / 6) * d * ((xa + x₀) - (xa ^ 2 + xa * x₀ + x₀ ^ 2))| * |θ|
        ≤ ((1 / 6) * (|c₁| + |c₂|) * (2 * M₀ + 3 * M₀ ^ 2) * (|μ| + |θ|)) * |θ| :=
          mul_le_mul_of_nonneg_right hterm4 (abs_nonneg θ)
      _ = ((1 / 6) * (|c₁| + |c₂|) * (2 * M₀ + 3 * M₀ ^ 2)) * ((|μ| + |θ|) * |θ|) := by ring
      _ ≤ ((1 / 6) * (|c₁| + |c₂|) * (2 * M₀ + 3 * M₀ ^ 2)) * (2 * (μ ^ 2 + θ ^ 2)) :=
          mul_le_mul_of_nonneg_left h_sum_th hB_coeff_nn
      _ = 2 * ((1 / 6) * (|c₁| + |c₂|) * (2 * M₀ + 3 * M₀ ^ 2)) * (μ ^ 2 + θ ^ 2) := by ring
  rw [hR_id]
  have htriA := abs_add_le
    (((1 / 2) * (1 - 2 * x₀) * d - (1 / 2) * d ^ 2) * μ)
    (((1 / 6) * d * ((xa + x₀) - (xa ^ 2 + xa * x₀ + x₀ ^ 2))) * θ)
  rw [abs_mul, abs_mul] at htriA
  have hsq_nn : 0 ≤ μ ^ 2 + θ ^ 2 := add_nonneg (sq_nonneg μ) (sq_nonneg θ)
  dsimp only [c₁, c₂] at hA_term hB_term
  linarith

private lemma threeSimplexAsymptotic_linearization_bound {γ lam μ θ M₀ y : ℝ}
    (hxa_abs : |threeSimplexAsymptotic γ lam μ θ| + 1 ≤ M₀)
    (hsum_ly : (|μ| + |θ|) *
      ((1 / 2) * (1 + 2 * M₀) + (1 / 6) * (2 * M₀ + 3 * M₀ ^ 2) + 1) < lam / 2)
    (hy : |y| ≤ 1) :
    |threeSimplexCubicFactor γ lam μ θ (threeSimplexAsymptotic γ lam μ θ + y) -
      (threeSimplexCubicFactor γ lam μ θ (threeSimplexAsymptotic γ lam μ θ) - lam * y)| ≤
      (lam / 2) * |y| := by
  let xa : ℝ := threeSimplexAsymptotic γ lam μ θ
  have hdiff_id :
      threeSimplexCubicFactor γ lam μ θ (xa + y) -
        (threeSimplexCubicFactor γ lam μ θ xa - lam * y) =
      y * ((μ / 2) * (1 - (2 * xa + y)) +
        (θ / 6) * ((2 * xa + y) - (3 * xa ^ 2 + 3 * xa * y + y ^ 2))) := by
    rw [threeSimplexCubicFactor_apply, threeSimplexCubicFactor_apply]
    ring
  change |threeSimplexCubicFactor γ lam μ θ (xa + y) -
    (threeSimplexCubicFactor γ lam μ θ xa - lam * y)| ≤ (lam / 2) * |y|
  rw [hdiff_id, abs_mul, mul_comm (lam / 2)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg y)
  have hxa_le : |xa| ≤ M₀ - 1 := by linarith
  have h2xay : |2 * xa + y| ≤ 2 * M₀ := by
    have := abs_add_le (2 * xa) y
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
    linarith
  have hquad : |3 * xa ^ 2 + 3 * xa * y + y ^ 2| ≤ 3 * M₀ ^ 2 := by
    have h1 := abs_add_le (3 * xa ^ 2 + 3 * xa * y) (y ^ 2)
    have h2 := abs_add_le (3 * xa ^ 2) (3 * xa * y)
    rw [abs_pow] at h1
    rw [abs_mul, abs_pow, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h2
    nlinarith [abs_nonneg xa, abs_nonneg y]
  have htri := abs_add_le ((μ / 2) * (1 - (2 * xa + y)))
    ((θ / 6) * ((2 * xa + y) - (3 * xa ^ 2 + 3 * xa * y + y ^ 2)))
  rw [abs_mul, abs_mul, abs_div, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (by norm_num : (0 : ℝ) < 6)] at htri
  have h1 : |1 - (2 * xa + y)| ≤ 1 + 2 * M₀ := by
    have := abs_sub (1 : ℝ) (2 * xa + y)
    rw [abs_one] at this
    linarith
  have h2 : |(2 * xa + y) - (3 * xa ^ 2 + 3 * xa * y + y ^ 2)| ≤ 2 * M₀ + 3 * M₀ ^ 2 := by
    linarith [abs_sub (2 * xa + y) (3 * xa ^ 2 + 3 * xa * y + y ^ 2)]
  have h1_mul : |μ| / 2 * |1 - (2 * xa + y)| ≤ |μ| * ((1 / 2) * (1 + 2 * M₀)) := by
    nlinarith [abs_nonneg μ]
  have h2_mul : |θ| / 6 * |(2 * xa + y) - (3 * xa ^ 2 + 3 * xa * y + y ^ 2)| ≤
      |θ| * ((1 / 6) * (2 * M₀ + 3 * M₀ ^ 2)) := by
    nlinarith [abs_nonneg θ]
  have hM₀_nn : 0 ≤ M₀ := by
    have := abs_nonneg xa
    linarith
  have hsum_bound : |μ| * ((1 / 2) * (1 + 2 * M₀)) + |θ| * ((1 / 6) * (2 * M₀ + 3 * M₀ ^ 2)) ≤
      (|μ| + |θ|) * ((1 / 2) * (1 + 2 * M₀) + (1 / 6) * (2 * M₀ + 3 * M₀ ^ 2) + 1) := by
    nlinarith [abs_nonneg μ, abs_nonneg θ]
  linarith

/-- For `0 < γ < λ`, there exist `δ > 0` and `C > 0` such that whenever `|μ| < δ` and `|θ| < δ`,
the complete simplicial `3`-complex mean-field equation admits a steady state `x` within
`C (μ² + θ²)` of `threeSimplexAsymptotic γ lam μ θ` (`arXiv:2309.12752v1`, Eq. (40)). -/
theorem threeSimplexSteadyState_asymptotic {γ lam : ℝ} (hγ : 0 < γ) (hlam : γ < lam) :
    ∃ δ > 0, ∃ C > 0, ∀ μ θ : ℝ, |μ| < δ → |θ| < δ →
      ∃ x : ℝ, threeSimplexMeanFieldRhs γ lam μ θ x = 0 ∧
        |x - threeSimplexAsymptotic γ lam μ θ| ≤ C * (μ ^ 2 + θ ^ 2) := by
  have hlam_pos : 0 < lam := hγ.trans hlam
  let x₀ : ℝ := 1 - γ / lam
  let c₁ : ℝ := γ * (lam - γ) / (2 * lam ^ 3)
  let c₂ : ℝ := γ * (lam - γ) ^ 2 / (6 * lam ^ 4)
  obtain ⟨M₀, hM₀_def⟩ : ∃ M₀ : ℝ, M₀ = |x₀| + |c₁| + |c₂| + 2 := ⟨_, rfl⟩
  have hM₀_pos : 0 < M₀ := by rw [hM₀_def]; positivity
  obtain ⟨K₁, hK₁_def⟩ : ∃ K₁ : ℝ, K₁ =
      2 * ((1 / 2) * (1 + 2 * M₀) * (|c₁| + |c₂|) + (1 / 2) * (|c₁| + |c₂|) ^ 2) +
      2 * ((1 / 6) * (|c₁| + |c₂|) * (2 * M₀ + 3 * M₀ ^ 2)) + 1 := ⟨_, rfl⟩
  have hK₁_pos : 0 < K₁ := by rw [hK₁_def]; positivity
  let C : ℝ := (2 * K₁ + 2) / lam
  have hC_pos : 0 < C := by positivity
  let L_y : ℝ := (1 / 2) * (1 + 2 * M₀) + (1 / 6) * (2 * M₀ + 3 * M₀ ^ 2) + 1
  let δ : ℝ := min (1 / 2) (min (1 / (2 * C + 1)) (lam / (4 * L_y)))
  refine ⟨δ, by positivity, C, hC_pos, fun μ θ hμ hθ => ?_⟩
  have hμ_half : |μ| < 1 / 2 := lt_of_lt_of_le hμ (min_le_left _ _)
  have hθ_half : |θ| < 1 / 2 := lt_of_lt_of_le hθ (min_le_left _ _)
  have hμ_C : |μ| < 1 / (2 * C + 1) :=
    lt_of_lt_of_le hμ ((min_le_right _ _).trans (min_le_left _ _))
  have hθ_C : |θ| < 1 / (2 * C + 1) :=
    lt_of_lt_of_le hθ ((min_le_right _ _).trans (min_le_left _ _))
  have hμ_Ly : |μ| < lam / (4 * L_y) :=
    lt_of_lt_of_le hμ ((min_le_right _ _).trans (min_le_right _ _))
  have hθ_Ly : |θ| < lam / (4 * L_y) :=
    lt_of_lt_of_le hθ ((min_le_right _ _).trans (min_le_right _ _))
  let r : ℝ := C * (μ ^ 2 + θ ^ 2)
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_le_one : r ≤ 1 := by
    have hsq_sum : μ ^ 2 + θ ^ 2 ≤ 1 / (2 * C + 1) := by
      have h1 : μ ^ 2 ≤ |μ| * (1 / (2 * C + 1)) := by
        rw [← sq_abs, sq]
        exact mul_le_mul_of_nonneg_left hμ_C.le (abs_nonneg μ)
      have h2 : θ ^ 2 ≤ |θ| * (1 / (2 * C + 1)) := by
        rw [← sq_abs, sq]
        exact mul_le_mul_of_nonneg_left hθ_C.le (abs_nonneg θ)
      have hsum : |μ| + |θ| ≤ 1 := by linarith
      nlinarith [show (0 : ℝ) ≤ 1 / (2 * C + 1) by positivity]
    calc
      r = C * (μ ^ 2 + θ ^ 2) := rfl
      _ ≤ C * (1 / (2 * C + 1)) := mul_le_mul_of_nonneg_left hsq_sum hC_pos.le
      _ = C / (2 * C + 1) := mul_one_div _ _
      _ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  let xa : ℝ := threeSimplexAsymptotic γ lam μ θ
  have hxa_abs : |xa| + 1 ≤ M₀ := by
    have htri1 := abs_add_le (x₀ + c₁ * μ) (c₂ * θ)
    have htri2 := abs_add_le x₀ (c₁ * μ)
    rw [abs_mul] at htri1
    rw [abs_mul] at htri2
    have hxa_eq : xa = x₀ + c₁ * μ + c₂ * θ := rfl
    rw [hxa_eq, hM₀_def]
    nlinarith [abs_nonneg c₁, abs_nonneg c₂]
  have hR_bound : |threeSimplexCubicFactor γ lam μ θ xa| ≤ K₁ * (μ ^ 2 + θ ^ 2) := by
    rw [hK₁_def]
    exact threeSimplexAsymptotic_residual_bound hlam_pos hM₀_def hμ_half hθ_half
  have hsum_ly : (|μ| + |θ|) * L_y < lam / 2 := by
    have h1' : |μ| * (4 * L_y) < lam := (lt_div_iff₀ (by positivity)).mp hμ_Ly
    have h2' : |θ| * (4 * L_y) < lam := (lt_div_iff₀ (by positivity)).mp hθ_Ly
    linarith
  have hQ_bound : ∀ y : ℝ, |y| ≤ 1 →
      |threeSimplexCubicFactor γ lam μ θ (xa + y) -
        (threeSimplexCubicFactor γ lam μ θ xa - lam * y)| ≤ (lam / 2) * |y| :=
    fun _ hy => threeSimplexAsymptotic_linearization_bound hxa_abs hsum_ly hy
  have hsq_nn : 0 ≤ μ ^ 2 + θ ^ 2 := add_nonneg (sq_nonneg μ) (sq_nonneg θ)
  have hC_cancel : (lam / 2) * r = (K₁ + 1) * (μ ^ 2 + θ ^ 2) := by
    dsimp [r, C]
    field_simp [hlam_pos.ne']
  have h_upper : threeSimplexCubicFactor γ lam μ θ (xa + r) ≤ 0 := by
    have hQ := hQ_bound r (by rw [abs_of_nonneg hr_nonneg]; exact hr_le_one)
    rw [abs_of_nonneg hr_nonneg] at hQ
    have h1 := (abs_le.mp hQ).2
    have h2 := (abs_le.mp hR_bound).2
    have hstep : threeSimplexCubicFactor γ lam μ θ (xa + r) ≤
        threeSimplexCubicFactor γ lam μ θ xa - (lam / 2) * r := by linarith [h1]
    calc
      threeSimplexCubicFactor γ lam μ θ (xa + r)
        ≤ threeSimplexCubicFactor γ lam μ θ xa - (lam / 2) * r := hstep
      _ ≤ K₁ * (μ ^ 2 + θ ^ 2) - (K₁ + 1) * (μ ^ 2 + θ ^ 2) :=
          sub_le_sub h2 (le_of_eq hC_cancel.symm)
      _ = -(μ ^ 2 + θ ^ 2) := by ring
      _ ≤ 0 := neg_nonpos.mpr hsq_nn
  have h_lower : 0 ≤ threeSimplexCubicFactor γ lam μ θ (xa + (-r)) := by
    have hQ := hQ_bound (-r) (by rw [abs_neg, abs_of_nonneg hr_nonneg]; exact hr_le_one)
    rw [abs_neg, abs_of_nonneg hr_nonneg] at hQ
    have h1 := (abs_le.mp hQ).1
    have h2 := (abs_le.mp hR_bound).1
    have hstep : threeSimplexCubicFactor γ lam μ θ xa + (lam / 2) * r ≤
        threeSimplexCubicFactor γ lam μ θ (xa + (-r)) := by linarith [h1]
    calc
      (0 : ℝ) ≤ μ ^ 2 + θ ^ 2 := hsq_nn
      _ = -(K₁ * (μ ^ 2 + θ ^ 2)) + (K₁ + 1) * (μ ^ 2 + θ ^ 2) := by ring
      _ ≤ threeSimplexCubicFactor γ lam μ θ xa + (lam / 2) * r :=
          add_le_add h2 (le_of_eq hC_cancel.symm)
      _ ≤ threeSimplexCubicFactor γ lam μ θ (xa + (-r)) := hstep
  have hcont : Continuous (fun y : ℝ => threeSimplexCubicFactor γ lam μ θ (xa + y)) :=
    (continuous_iff_continuousAt.mpr fun z =>
      (hasDerivAt_threeSimplexCubicFactor γ lam μ θ z).continuousAt).comp
      (continuous_const.add continuous_id)
  obtain ⟨y, hy_icc, hy_root⟩ := intermediate_value_Icc' (by linarith : -r ≤ r)
    hcont.continuousOn ⟨h_upper, h_lower⟩
  dsimp only at hy_root
  refine ⟨xa + y, ?_, ?_⟩
  · have hmul : threeSimplexMeanFieldRhs γ lam μ θ (xa + y) =
        (xa + y) * threeSimplexCubicFactor γ lam μ θ (xa + y) := by
      rw [threeSimplexMeanFieldRhs_apply, threeSimplexCubicFactor_apply]
      ring
    rw [hmul, hy_root, mul_zero]
  · have hsub : (xa + y) - threeSimplexAsymptotic γ lam μ θ = y := by
      dsimp [xa]
      ring
    rw [hsub]
    exact abs_le.mpr hy_icc

/-- As `λ → ∞`, the higher-order simplicial contagion corrections in `threeSimplexAsymptotic`
decay as `O(1 / λ²)` (`arXiv:2309.12752v1`, lines 567–568). -/
theorem threeSimplexAsymptotic_correction_isBigO (γ μ θ : ℝ) :
    (fun lam => γ * (lam - γ) / (2 * lam ^ 3)) =O[atTop] (fun lam : ℝ => 1 / lam ^ 2) ∧
      (fun lam => γ * (lam - γ) ^ 2 / (6 * lam ^ 4)) =O[atTop] (fun lam : ℝ => 1 / lam ^ 2) ∧
      (fun lam => threeSimplexAsymptotic γ lam μ θ - (1 - γ / lam)) =O[atTop]
        (fun lam : ℝ => 1 / lam ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨|γ|, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (max 1 |γ|)] with lam hlam
    have hlam1 : 1 ≤ lam := (le_max_left 1 |γ|).trans hlam
    have hlam_abs : |γ| ≤ lam := (le_max_right 1 |γ|).trans hlam
    have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
    have hsub : |lam - γ| ≤ 2 * lam := by
      linarith [abs_sub lam γ, abs_of_pos hlam_pos]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * lam ^ 3), abs_of_pos (by positivity : 0 < 1 / lam ^ 2)]
    calc
      |γ| * |lam - γ| / (2 * lam ^ 3)
          ≤ |γ| * (2 * lam) / (2 * lam ^ 3) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsub (abs_nonneg γ)) (by positivity)
      _ = |γ| * (1 / lam ^ 2) := by field_simp [hlam_pos.ne']
  · rw [Asymptotics.isBigO_iff]
    refine ⟨2 * |γ| / 3, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (max 1 |γ|)] with lam hlam
    have hlam1 : 1 ≤ lam := (le_max_left 1 |γ|).trans hlam
    have hlam_abs : |γ| ≤ lam := (le_max_right 1 |γ|).trans hlam
    have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
    have hsub : |lam - γ| ≤ 2 * lam := by
      linarith [abs_sub lam γ, abs_of_pos hlam_pos]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
      abs_of_pos (by positivity : 0 < 6 * lam ^ 4), abs_of_pos (by positivity : 0 < 1 / lam ^ 2)]
    calc
      |γ| * |lam - γ| ^ 2 / (6 * lam ^ 4)
          ≤ |γ| * (2 * lam) ^ 2 / (6 * lam ^ 4) := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (abs_nonneg γ))
              (by positivity)
            exact pow_le_pow_left₀ (abs_nonneg _) hsub 2
      _ = (2 * |γ| / 3) * (1 / lam ^ 2) := by field_simp [hlam_pos.ne']; ring
  · rw [Asymptotics.isBigO_iff]
    refine ⟨|γ| * |μ| + (2 * |γ| / 3) * |θ|, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (max 1 |γ|)] with lam hlam
    have hlam1 : 1 ≤ lam := (le_max_left 1 |γ|).trans hlam
    have hlam_abs : |γ| ≤ lam := (le_max_right 1 |γ|).trans hlam
    have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
    have hsub : |lam - γ| ≤ 2 * lam := by
      linarith [abs_sub lam γ, abs_of_pos hlam_pos]
    have hdiff : threeSimplexAsymptotic γ lam μ θ - (1 - γ / lam) =
        γ * (lam - γ) / (2 * lam ^ 3) * μ + γ * (lam - γ) ^ 2 / (6 * lam ^ 4) * θ := by
      dsimp [threeSimplexAsymptotic]
      ring
    rw [hdiff, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 1 / lam ^ 2)]
    have htri := abs_add_le (γ * (lam - γ) / (2 * lam ^ 3) * μ)
      (γ * (lam - γ) ^ 2 / (6 * lam ^ 4) * θ)
    have hterm1 : |γ * (lam - γ) / (2 * lam ^ 3) * μ| =
        (|γ| * |lam - γ| / (2 * lam ^ 3)) * |μ| := by
      rw [abs_mul, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * lam ^ 3)]
    have hterm2 : |γ * (lam - γ) ^ 2 / (6 * lam ^ 4) * θ| =
        (|γ| * |lam - γ| ^ 2 / (6 * lam ^ 4)) * |θ| := by
      rw [abs_mul, abs_div, abs_mul, abs_pow, abs_of_pos (by positivity : 0 < 6 * lam ^ 4)]
    rw [hterm1, hterm2] at htri
    have h1 : |γ| * |lam - γ| / (2 * lam ^ 3) ≤ |γ| * (1 / lam ^ 2) := by
      calc
        |γ| * |lam - γ| / (2 * lam ^ 3)
            ≤ |γ| * (2 * lam) / (2 * lam ^ 3) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsub (abs_nonneg γ))
                (by positivity)
        _ = |γ| * (1 / lam ^ 2) := by field_simp [hlam_pos.ne']
    have h2 : |γ| * |lam - γ| ^ 2 / (6 * lam ^ 4) ≤ (2 * |γ| / 3) * (1 / lam ^ 2) := by
      calc
        |γ| * |lam - γ| ^ 2 / (6 * lam ^ 4)
            ≤ |γ| * (2 * lam) ^ 2 / (6 * lam ^ 4) := by
              refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (abs_nonneg γ))
                (by positivity)
              exact pow_le_pow_left₀ (abs_nonneg _) hsub 2
        _ = (2 * |γ| / 3) * (1 / lam ^ 2) := by field_simp [hlam_pos.ne']; ring
    nlinarith [abs_nonneg μ, abs_nonneg θ]

end Papers.arxiv_2309_12752
