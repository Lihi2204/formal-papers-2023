module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longmei Shu, Feng Fu, "Determinants of
   successful mitigation in coupled social-climate dynamics", arXiv:2309.08026 (v1),
   https://arxiv.org/abs/2309.08026v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.AutonomousFlow
public import PaperLib.Analysis.ODE.GlobalRay
public import PaperLib.Analysis.ODE.LyapunovComparison
public import Papers.arxiv_2309_08026.Defs
public import Papers.arxiv_2309_08026.HumanReplicator
public import Papers.arxiv_2309_08026.UncoupledBifurcation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Order.Compact

/-!
# Global Existence, Uniqueness, and `[0, 1]^2` Invariance for Coupled Delay Dynamics

Formalizes global existence, uniqueness, and forward invariance of `[0, 1] × [0, 1]` on `[0, ∞)`
for the two-phase coupled social-climate delay-differential trajectory predicate
`IsCoupledTrajectory` of Shu and Fu (2023), `arXiv:2309.08026v1`, via the method of steps on
10-year intervals `[10k, 10(k + 1)]`, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Shared barrier, shift, and Lipschitz tools: `hasDerivWithinAt_Ici_of_Icc`,
  `hasDerivWithinAt_shift_Ici`, `le_of_hasDerivWithinAt_at_barrier_neg_Icc`,
  `ge_of_hasDerivWithinAt_at_barrier_pos_Icc`, `coupledField_lipschitz_Icc`,
  `mitigationGrowthFactor`, `continuous_phiUncoupled_local`, `eqOn_uncoupled_phase1`.
- Global well-posedness and `[0, 1]^2` invariance: `coupledTrajectory_invariant_Icc`,
  `coupledTrajectory_unique`, `existsUnique_coupledTrajectory`.

## Source correspondence

- `elsarticle-template-num.tex:222-233` (Eq. `(social-couple)`) and
  `elsarticle-template-num.tex:345-348` (10-year uncoupled pre-history followed by coupled DDE
  evolution).
-/

public section

namespace Papers.arxiv_2309_08026

open Real Set Filter
open scoped Topology

/-! ### Shared Barrier, Multiplier, Shift, and Lipschitz Helpers -/

private theorem hasDerivWithinAt_fst {γ : ℝ → ℝ × ℝ} {p' : ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (hγ : HasDerivWithinAt γ p' s t) : HasDerivWithinAt (fun r ↦ (γ r).1) p'.1 s t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hγ

private theorem hasDerivWithinAt_snd {γ : ℝ → ℝ × ℝ} {p' : ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (hγ : HasDerivWithinAt γ p' s t) : HasDerivWithinAt (fun r ↦ (γ r).2) p'.2 s t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hγ

/-- Restrict a derivative within `[a, b]` at `s ∈ [a, b)` to a right-hand derivative within
`[s, ∞)`. -/
theorem hasDerivWithinAt_Ici_of_Icc {u : ℝ → ℝ} {u' a b s : ℝ}
    (h : HasDerivWithinAt u u' (Icc a b) s) (hs : s ∈ Ico a b) :
    HasDerivWithinAt u u' (Ici s) s :=
  h.mono_of_mem_nhdsWithin (mem_of_superset (inter_mem_nhdsWithin (Ici s) (Iio_mem_nhds hs.2))
    fun _ hr ↦ ⟨hs.1.trans hr.1, hr.2.le⟩)

/-- Translate a right-hand derivative at `a + τ` to a right-hand derivative of `r ↦ u (a + r)` at
`τ`. -/
theorem hasDerivWithinAt_shift_Ici {u : ℝ → ℝ} {u' a τ : ℝ}
    (h : HasDerivWithinAt u u' (Ici (a + τ)) (a + τ)) :
    HasDerivWithinAt (fun r ↦ u (a + r)) u' (Ici τ) τ := by
  have h2 : HasDerivWithinAt (fun r : ℝ ↦ a + r) 1 (Ici τ) τ :=
    ((hasDerivAt_id' τ).const_add a).hasDerivWithinAt
  simpa only [Function.comp_def, one_smul] using h.scomp τ h2 (fun _ hr ↦ add_le_add le_rfl hr)

private theorem nonneg_of_hasDerivWithinAt_mul_Icc {u F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu : ContinuousOn u (Icc a b)) (hF : ContinuousOn F (Icc a b))
    (hd : ∀ s ∈ Ico a b, HasDerivWithinAt u (u s * F s) (Ici s) s) (hua : 0 ≤ u a) :
    ∀ t ∈ Icc a b, 0 ≤ u t := by
  rcases hab.eq_or_lt with rfl | hlt
  · intro t ht; rwa [le_antisymm ht.2 ht.1]
  · obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
    let y : ℝ → ℝ := fun τ ↦ -u (a + τ) * Real.exp (-K * τ)
    have hmap : MapsTo (fun r : ℝ ↦ a + r) (Ico 0 (b - a)) (Icc a b) :=
      fun _ h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩
    have hy_cont : ContinuousOn y (Ico 0 (b - a)) :=
      ((hu.comp (by fun_prop : Continuous fun r : ℝ ↦ a + r).continuousOn hmap).neg).mul
        (Continuous.continuousOn (by fun_prop))
    have hy_deriv : ∀ τ ∈ Ico (0 : ℝ) (b - a),
        HasDerivWithinAt y (y τ * (F (a + τ) - K)) (Ici τ) τ := fun τ hτ ↦ by
      have hu_s :=
        hasDerivWithinAt_shift_Ici (hd (a + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
      have he_s : HasDerivAt (fun r ↦ Real.exp (-K * r)) (-K * Real.exp (-K * τ)) τ := by
        simpa [mul_comm] using ((hasDerivAt_id τ).const_mul (-K)).exp
      convert hu_s.neg.mul he_s.hasDerivWithinAt using 1; dsimp [y]; ring
    have hdec : ∀ τ ∈ Ico (0 : ℝ) (b - a), 0 < y τ → y τ * (F (a + τ) - K) ≤ 0 :=
      fun τ hτ hpos ↦ mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr
        ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hK (a + τ) (hmap hτ))))
    have hIco : ∀ t ∈ Ico a b, 0 ≤ u t := fun t ht ↦ by
      have hyt := ODE.le_of_hasDerivWithinAt_nonpos_of_gt hy_cont hy_deriv
        (by dsimp [y]; simpa using neg_nonpos.mpr hua) hdec (t - a)
        ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
      dsimp [y] at hyt; rw [add_sub_cancel] at hyt; nlinarith [Real.exp_pos (-K * (t - a))]
    intro t ht
    rcases ht.2.lt_or_eq with htb | htb_eq
    · exact hIco t ⟨ht.1, htb⟩
    · rw [htb_eq]
      have hne : (𝓝[Ico a b] b).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hlt]; infer_instance
      exact ge_of_tendsto ((hu b ⟨hab, le_rfl⟩).mono_left (nhdsWithin_mono b Ico_subset_Icc_self))
        (eventually_nhdsWithin_of_forall hIco)

/-- Upper-barrier comparison on `[a, b]`: if `u a ≤ B` and `u' s < 0` whenever `u s = B` on
`[a, b)`, then `u t ≤ B` for all `t ∈ [a, b]`. -/
theorem le_of_hasDerivWithinAt_at_barrier_neg_Icc {u u' : ℝ → ℝ} {a b B : ℝ}
    (hu : ContinuousOn u (Icc a b)) (hd : ∀ s ∈ Ico a b, HasDerivWithinAt u (u' s) (Ici s) s)
    (hua : u a ≤ B) (hneg : ∀ s ∈ Ico a b, u s = B → u' s < 0) :
    ∀ t ∈ Icc a b, u t ≤ B := fun t ht ↦ by
  by_contra hnot
  have hut : B < u t := not_le.mp hnot
  let S : Set ℝ := {s ∈ Icc a t | u s ≤ B}
  have hS_closed : IsClosed S :=
    (hu.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSbdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
  let tstar : ℝ := sSup S
  have htstar_mem : tstar ∈ S := hS_closed.csSup_mem ⟨a, ⟨le_rfl, ht.1⟩, hua⟩ hSbdd
  have htstar_lt : tstar < t :=
    lt_of_le_of_ne htstar_mem.1.2 (fun h ↦ by linarith [h ▸ htstar_mem.2])
  have hgt_after : ∀ s ∈ Ioc tstar t, B < u s := fun s hs ↦ by
    by_contra hle
    exact (not_le_of_gt hs.1)
      (le_csSup hSbdd ⟨⟨htstar_mem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hle⟩)
  have htend_val : Tendsto u (𝓝[>] tstar) (𝓝 (u tstar)) :=
    (hu tstar ⟨htstar_mem.1.1, htstar_mem.1.2.trans ht.2⟩).mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT htstar_lt)
        fun s hs ↦ ⟨htstar_mem.1.1.trans hs.1.le, hs.2.le.trans ht.2⟩))
  have hutstar_eq : u tstar = B := le_antisymm htstar_mem.2
    (ge_of_tendsto htend_val (mem_of_superset (Ioo_mem_nhdsGT htstar_lt)
      fun s hs ↦ (hgt_after s ⟨hs.1, hs.2.le⟩).le))
  have htstar_Ico : tstar ∈ Ico a b := ⟨htstar_mem.1.1, htstar_lt.trans_le ht.2⟩
  have hslope : Tendsto (slope u tstar) (𝓝[>] tstar) (𝓝 (u' tstar)) := by
    have hs := hasDerivWithinAt_iff_tendsto_slope.mp
      ((hd tstar htstar_Ico).mono Ioi_subset_Ici_self)
    rwa [sdiff_eq_left.mpr (by simp)] at hs
  obtain ⟨s, hs_neg, hs_Ioo⟩ := ((hslope.eventually (Iio_mem_nhds (hneg tstar htstar_Ico
    hutstar_eq))).and (Ioo_mem_nhdsGT htstar_lt)).exists
  have hslope_pos : 0 < slope u tstar s := by
    rw [slope_def_field, hutstar_eq]
    exact div_pos (sub_pos.mpr (hgt_after s ⟨hs_Ioo.1, hs_Ioo.2.le⟩)) (sub_pos.mpr hs_Ioo.1)
  linarith

/-- Lower-barrier comparison on `[a, b]`: if `B ≤ u a` and `0 < u' s` whenever `u s = B` on
`[a, b)`, then `B ≤ u t` for all `t ∈ [a, b]`. -/
theorem ge_of_hasDerivWithinAt_at_barrier_pos_Icc {u u' : ℝ → ℝ} {a b B : ℝ}
    (hu : ContinuousOn u (Icc a b)) (hd : ∀ s ∈ Ico a b, HasDerivWithinAt u (u' s) (Ici s) s)
    (hua : B ≤ u a) (hpos : ∀ s ∈ Ico a b, u s = B → 0 < u' s) :
    ∀ t ∈ Icc a b, B ≤ u t := fun t ht ↦ by
  have hle := le_of_hasDerivWithinAt_at_barrier_neg_Icc (u := fun s ↦ -u s) (u' := fun s ↦ -u' s)
    (B := -B) hu.neg (fun s hs ↦ (hd s hs).neg) (neg_le_neg hua)
    (fun s hs heq ↦ neg_lt_zero.mpr (hpos s hs (by linarith))) t ht
  linarith

private theorem abs_sub_le_of_hasDerivAt_Icc {f f' : ℝ → ℝ} {K a b : ℝ}
    (hd : ∀ u, HasDerivAt f (f' u) u) (hbd : ∀ u ∈ Icc a b, |f' u| ≤ K)
    {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Icc a b) (hu₂ : u₂ ∈ Icc a b) :
    |f u₁ - f u₂| ≤ K * |u₁ - u₂| := by
  rcases eq_or_ne u₁ u₂ with rfl | hne
  · simp
  · wlog hlt : u₁ < u₂ generalizing u₁ u₂
    · rw [abs_sub_comm u₁ u₂, abs_sub_comm (f u₁) (f u₂)]
      exact this hu₂ hu₁ hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun u _ ↦ (hd u).continuousAt.continuousWithinAt) (fun u _ ↦ hd u)
    have hsub : f u₂ - f u₁ = f' c * (u₂ - u₁) := by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    rw [abs_sub_comm, hsub, abs_mul, abs_sub_comm u₂ u₁]
    exact mul_le_mul_of_nonneg_right (hbd c ⟨hu₁.1.trans hc.1.le, hc.2.le.trans hu₂.2⟩)
      (abs_nonneg _)

private theorem phiUncoupled_bound_lipschitz_Icc (Tv : ℝ) :
    ∃ M K : ℝ, 0 ≤ M ∧ 0 ≤ K ∧
      (∀ w ∈ Icc (0 : ℝ) 1, |phiUncoupled Tv w| ≤ M) ∧
      (∀ {w₁ w₂ : ℝ}, w₁ ∈ Icc (0 : ℝ) 1 → w₂ ∈ Icc (0 : ℝ) 1 →
        |phiUncoupled Tv w₁ - phiUncoupled Tv w₂| ≤ K * |w₁ - w₂|) := by
  let B : ℝ := |Tv - 23| + 5
  let M : ℝ := 1 + (1 / 100 : ℝ) * B ^ 2
  let K : ℝ := M + (1 / 10 : ℝ) * B
  have hsq : ∀ w ∈ Icc (0 : ℝ) 1, (Tv - 23 - 5 * w) ^ 2 ≤ B ^ 2 := fun w hw ↦ by
    have habs : |Tv - 23 - 5 * w| ≤ B := by
      have := abs_sub_le (Tv - 23) 0 (5 * w)
      rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg hw.1] at this
      norm_num at this
      dsimp [B]; linarith [hw.2]
    nlinarith [sq_abs (Tv - 23 - 5 * w), abs_nonneg (Tv - 23 - 5 * w)]
  have hbd : ∀ w ∈ Icc (0 : ℝ) 1, |phiUncoupled Tv w| ≤ M := fun w hw ↦ by
    rw [phiUncoupled_apply, abs_mul, abs_of_nonneg (sub_nonneg.mpr hw.2)]
    have h1 : |1 - (1 / 100 : ℝ) * (Tv - 23 - 5 * w) ^ 2| ≤ M := by
      have := hsq w hw
      rw [abs_le]; dsimp [M]; constructor <;> nlinarith [sq_nonneg B]
    nlinarith [hw.1, hw.2, abs_nonneg (1 - (1 / 100 : ℝ) * (Tv - 23 - 5 * w) ^ 2)]
  refine ⟨M, K, by dsimp [M]; positivity, by dsimp [K, M, B]; positivity, hbd,
    fun {w₁ w₂} hw₁ hw₂ ↦ abs_sub_le_of_hasDerivAt_Icc (hasDerivAt_phiUncoupled Tv) ?_ hw₁ hw₂⟩
  intro w hw
  have h1 : |-(1 - (1 / 100 : ℝ) * (Tv - 23 - 5 * w) ^ 2)| ≤ M := by
    have := hsq w hw
    rw [abs_neg, abs_le]; dsimp [M]; constructor <;> nlinarith [sq_nonneg B]
  have h2 : |(1 / 10 : ℝ) * (1 - w) * (Tv - 23 - 5 * w)| ≤ (1 / 10 : ℝ) * B := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (sub_nonneg.mpr hw.2)]
    have habs : |Tv - 23 - 5 * w| ≤ B := by
      have := abs_sub_le (Tv - 23) 0 (5 * w)
      rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg hw.1] at this
      norm_num at this
      dsimp [B]; linarith [hw.2]
    nlinarith [hw.1, hw.2, abs_nonneg (Tv - 23 - 5 * w)]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private theorem abs_sub_logistic_le (u₁ u₂ : ℝ) :
    |1 / (1 + Real.exp u₁) - 1 / (1 + Real.exp u₂)| ≤ |u₁ - u₂| := by
  have h := abs_sub_le_of_hasDerivAt_Icc (f := fun u : ℝ ↦ 1 / (1 + Real.exp u))
    (f' := fun u : ℝ ↦ -Real.exp u / (1 + Real.exp u) ^ 2) (K := 1)
    (fun u ↦ by
      have hd := (hasDerivAt_const u (1 : ℝ)).div ((Real.hasDerivAt_exp u).const_add 1)
        (by positivity)
      exact hd.congr_deriv (by ring))
    (fun u _ ↦ by
      have he : 0 < Real.exp u := Real.exp_pos u
      rw [abs_div, abs_neg, abs_of_pos he, abs_of_pos (by positivity)]
      exact (div_le_one (by positivity)).mpr (by nlinarith))
    (a := min u₁ u₂) (b := max u₁ u₂) ⟨min_le_left _ _, le_max_left _ _⟩
    ⟨min_le_right _ _, le_max_right _ _⟩
  simpa only [one_mul] using h

/-- Uniform Lipschitz bound on `[0, 1]^2` for both components of the coupled social-climate vector
field at fixed delayed vegetation `d ∈ [0, 1]`. -/
theorem coupledField_lipschitz_Icc (Tv Tc : ℝ) :
    ∃ K ≥ 0, ∀ {v₁ v₂ x₁ x₂ d : ℝ},
      v₁ ∈ Icc 0 1 → v₂ ∈ Icc 0 1 → x₁ ∈ Icc 0 1 → x₂ ∈ Icc 0 1 → d ∈ Icc 0 1 →
        |coupledVegetationRhs Tv v₁ x₁ - coupledVegetationRhs Tv v₂ x₂| ≤
          K * max |v₁ - v₂| |x₁ - x₂| ∧
        |coupledMitigationRhs Tc x₁ v₁ d - coupledMitigationRhs Tc x₂ v₂ d| ≤
          K * max |v₁ - v₂| |x₁ - x₂| := by
  obtain ⟨M, Kp, hM, hKp, hphi_bd, hphi_lip⟩ := phiUncoupled_bound_lipschitz_Icc Tv
  let K₁ : ℝ := (6 / 5 : ℝ) * (M + Kp) + (4 / 5 : ℝ) * M + 1 / 5
  let K₂ : ℝ := 9 + 225 / 2
  refine ⟨max K₁ K₂, le_trans (by dsimp [K₂]; norm_num) (le_max_right _ _),
    fun {v₁ v₂ x₁ x₂ d} hv₁ hv₂ hx₁ hx₂ _ ↦ ⟨?_, ?_⟩⟩
  · let Δ : ℝ := max |v₁ - v₂| |x₁ - x₂|
    have hΔv : |v₁ - v₂| ≤ Δ := le_max_left _ _
    have hΔx : |x₁ - x₂| ≤ Δ := le_max_right _ _
    have hveg : ∀ v x, coupledVegetationRhs Tv v x =
        ((2 / 5 : ℝ) + (4 / 5 : ℝ) * x) * (v * phiUncoupled Tv v) - (1 / 5 : ℝ) * v :=
      fun v x ↦ by
        rw [coupledVegetationRhs_apply, coupledForestFactor_apply, mitigationFactor_apply,
          phiUncoupled_apply]; ring
    rw [hveg v₁ x₁, hveg v₂ x₂]
    have hg : |v₁ * phiUncoupled Tv v₁ - v₂ * phiUncoupled Tv v₂| ≤ (M + Kp) * Δ := by
      have hsplit : v₁ * phiUncoupled Tv v₁ - v₂ * phiUncoupled Tv v₂ =
          (v₁ - v₂) * phiUncoupled Tv v₁ + v₂ * (phiUncoupled Tv v₁ - phiUncoupled Tv v₂) := by
        ring
      rw [hsplit]
      have h1 : |(v₁ - v₂) * phiUncoupled Tv v₁| ≤ M * Δ := by
        rw [abs_mul, mul_comm M Δ]
        exact mul_le_mul hΔv (hphi_bd v₁ hv₁) (abs_nonneg _) ((abs_nonneg _).trans hΔv)
      have h2 : |v₂ * (phiUncoupled Tv v₁ - phiUncoupled Tv v₂)| ≤ Kp * Δ := by
        rw [abs_mul, abs_of_nonneg hv₂.1]
        calc v₂ * |phiUncoupled Tv v₁ - phiUncoupled Tv v₂|
            ≤ 1 * (Kp * |v₁ - v₂|) :=
              mul_le_mul hv₂.2 (hphi_lip hv₁ hv₂) (abs_nonneg _) zero_le_one
          _ ≤ Kp * Δ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hΔv hKp
      exact (abs_add_le _ _).trans (by linarith)
    have hdiff : ((2 / 5 : ℝ) + (4 / 5 : ℝ) * x₁) * (v₁ * phiUncoupled Tv v₁) - (1 / 5 : ℝ) * v₁ -
        (((2 / 5 : ℝ) + (4 / 5 : ℝ) * x₂) * (v₂ * phiUncoupled Tv v₂) - (1 / 5 : ℝ) * v₂) =
        ((2 / 5 : ℝ) + (4 / 5 : ℝ) * x₁) * (v₁ * phiUncoupled Tv v₁ - v₂ * phiUncoupled Tv v₂) +
          (4 / 5 : ℝ) * (x₁ - x₂) * (v₂ * phiUncoupled Tv v₂) + (-(1 / 5 : ℝ) * (v₁ - v₂)) := by
      ring
    rw [hdiff]
    have ha : |(2 / 5 : ℝ) + (4 / 5 : ℝ) * x₁| ≤ 6 / 5 := by
      rw [abs_of_nonneg (by linarith [hx₁.1])]; linarith [hx₁.2]
    have hb : |v₂ * phiUncoupled Tv v₂| ≤ M := by
      rw [abs_mul, abs_of_nonneg hv₂.1]
      exact (mul_le_mul_of_nonneg_right hv₂.2 (abs_nonneg _)).trans
        (by simpa using hphi_bd v₂ hv₂)
    have h1 : |((2 / 5 : ℝ) + (4 / 5 : ℝ) * x₁) *
        (v₁ * phiUncoupled Tv v₁ - v₂ * phiUncoupled Tv v₂)| ≤ (6 / 5 : ℝ) * (M + Kp) * Δ := by
      rw [abs_mul]; nlinarith [abs_nonneg ((2 / 5 : ℝ) + (4 / 5 : ℝ) * x₁),
        abs_nonneg (v₁ * phiUncoupled Tv v₁ - v₂ * phiUncoupled Tv v₂)]
    have h2 : |(4 / 5 : ℝ) * (x₁ - x₂) * (v₂ * phiUncoupled Tv v₂)| ≤ (4 / 5 : ℝ) * M * Δ := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
      nlinarith [abs_nonneg (x₁ - x₂), abs_nonneg (v₂ * phiUncoupled Tv v₂)]
    have h3 : |-(1 / 5 : ℝ) * (v₁ - v₂)| ≤ (1 / 5 : ℝ) * Δ := by
      rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num)]; linarith
    have htot :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
    have hK₁ : K₁ ≤ max K₁ K₂ := le_max_left _ _
    have hΔ0 : 0 ≤ Δ := le_max_of_le_left (abs_nonneg _)
    calc _ ≤ K₁ * Δ := by dsimp [K₁]; linarith
      _ ≤ max K₁ K₂ * Δ := mul_le_mul_of_nonneg_right hK₁ hΔ0
  · let Δ : ℝ := max |v₁ - v₂| |x₁ - x₂|
    have hΔv : |v₁ - v₂| ≤ Δ := le_max_left _ _
    have hΔx : |x₁ - x₂| ≤ Δ := le_max_right _ _
    let u : ℝ → ℝ := fun w ↦ -3 * (-(15 / 2 : ℝ) * w + (15 / 2 : ℝ) * d - Tc)
    let σ : ℝ → ℝ := fun w ↦ 1 / (1 + Real.exp (u w))
    have hσ_bd : ∀ w, |σ w| ≤ 1 := fun w ↦ by
      have he : 0 < Real.exp (u w) := Real.exp_pos _
      rw [abs_of_pos (by dsimp [σ]; positivity)]
      exact (div_le_one (by linarith)).mpr (by linarith)
    have hσ_lip : |σ v₁ - σ v₂| ≤ (45 / 2 : ℝ) * |v₁ - v₂| := by
      have h1 := abs_sub_logistic_le (u v₁) (u v₂)
      have hu : u v₁ - u v₂ = (45 / 2 : ℝ) * (v₁ - v₂) := by dsimp [u]; ring
      rw [hu, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 45 / 2)] at h1
      exact h1
    rw [coupledMitigationRhs_apply, coupledMitigationRhs_apply]
    have hmit : ∀ x w, x * (1 - x) * (2 * x - 2 + 5 / (1 + Real.exp (u w))) =
        (x * (1 - x)) * (2 * x - 2 + 5 * σ w) := fun x w ↦ by dsimp [σ]; ring
    change |(x₁ * (1 - x₁)) * (2 * x₁ - 2 + 5 / (1 + Real.exp (u v₁))) -
      (x₂ * (1 - x₂)) * (2 * x₂ - 2 + 5 / (1 + Real.exp (u v₂)))| ≤ max K₁ K₂ * Δ
    rw [hmit x₁ v₁, hmit x₂ v₂]
    have hsplit : (x₁ * (1 - x₁)) * (2 * x₁ - 2 + 5 * σ v₁) -
        (x₂ * (1 - x₂)) * (2 * x₂ - 2 + 5 * σ v₂) =
        (x₁ - x₂) * (1 - x₁ - x₂) * (2 * x₂ - 2 + 5 * σ v₂) +
          (x₁ * (1 - x₁)) * (2 * (x₁ - x₂) + 5 * (σ v₁ - σ v₂)) := by ring
    rw [hsplit]
    have ha1 : |1 - x₁ - x₂| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hx₁.1, hx₁.2, hx₂.1, hx₂.2]
    have hb2 : |2 * x₂ - 2 + 5 * σ v₂| ≤ 7 := by
      have h2x : |2 * x₂ - 2| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hx₂.1, hx₂.2]
      have h5σ : |5 * σ v₂| ≤ 5 := by
        rw [abs_mul, abs_of_nonneg (by norm_num)]; linarith [hσ_bd v₂]
      exact (abs_add_le _ _).trans (by linarith)
    have h1 : |(x₁ - x₂) * (1 - x₁ - x₂) * (2 * x₂ - 2 + 5 * σ v₂)| ≤ 7 * Δ := by
      rw [abs_mul, abs_mul]
      have hprod : |x₁ - x₂| * |1 - x₁ - x₂| ≤ Δ := by
        nlinarith [abs_nonneg (x₁ - x₂), abs_nonneg (1 - x₁ - x₂)]
      exact (mul_le_mul hprod hb2 (abs_nonneg _) (le_max_of_le_right (abs_nonneg _))).trans
        (by linarith)
    have ha2 : |x₁ * (1 - x₁)| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg hx₁.1 (sub_nonneg.mpr hx₁.2))]; nlinarith [hx₁.1, hx₁.2]
    have hd2 : |2 * (x₁ - x₂) + 5 * (σ v₁ - σ v₂)| ≤ (2 + 225 / 2 : ℝ) * Δ := by
      have h2x : |2 * (x₁ - x₂)| ≤ 2 * Δ := by
        rw [abs_mul, abs_of_nonneg (by norm_num)]; linarith
      have h5σ : |5 * (σ v₁ - σ v₂)| ≤ (225 / 2 : ℝ) * Δ := by
        rw [abs_mul, abs_of_nonneg (by norm_num)]; nlinarith
      exact (abs_add_le _ _).trans (by linarith)
    have h2 : |(x₁ * (1 - x₁)) * (2 * (x₁ - x₂) + 5 * (σ v₁ - σ v₂))| ≤
        (2 + 225 / 2 : ℝ) * Δ := by
      rw [abs_mul]; nlinarith [abs_nonneg (x₁ * (1 - x₁)),
        abs_nonneg (2 * (x₁ - x₂) + 5 * (σ v₁ - σ v₂))]
    have htot := (abs_add_le _ _).trans (add_le_add h1 h2)
    have hK₂ : K₂ ≤ max K₁ K₂ := le_max_right _ _
    have hΔ0 : 0 ≤ Δ := le_max_of_le_left (abs_nonneg _)
    calc _ ≤ K₂ * Δ := by dsimp [K₂]; linarith
      _ ≤ max K₁ K₂ * Δ := mul_le_mul_of_nonneg_right hK₂ hΔ0

/-! ### 1. Global Existence, Uniqueness, and `[0, 1]^2` Forward Invariance -/

/-- Replicator per-capita growth factor `2 x - 2 + f(T_f)` governing `dx/dt = x (1 - x) g_x`. -/
noncomputable def mitigationGrowthFactor (Tc x v d : ℝ) : ℝ :=
  2 * x - 2 + 5 / (1 + Real.exp (-3 * (-(15 / 2 : ℝ) * v + (15 / 2 : ℝ) * d - Tc)))

/-- Definitional equality for `mitigationGrowthFactor`. -/
theorem mitigationGrowthFactor_def :
    mitigationGrowthFactor = fun Tc x v d : ℝ ↦
      2 * x - 2 + 5 / (1 + Real.exp (-3 * (-(15 / 2 : ℝ) * v + (15 / 2 : ℝ) * d - Tc))) := by
  rfl

/-- Evaluation lemma for `mitigationGrowthFactor`. -/
@[simp]
theorem mitigationGrowthFactor_apply (Tc x v d : ℝ) :
    mitigationGrowthFactor Tc x v d =
      2 * x - 2 + 5 / (1 + Real.exp (-3 * (-(15 / 2 : ℝ) * v + (15 / 2 : ℝ) * d - Tc))) := by
  rfl

/-- Continuity of `phiUncoupled Tv` on `ℝ`. -/
theorem continuous_phiUncoupled_local (Tv : ℝ) : Continuous (phiUncoupled Tv) :=
  continuous_iff_continuousAt.mpr fun w ↦ (hasDerivAt_phiUncoupled Tv w).continuousAt

private theorem continuous_coupledForestFactor (Tv : ℝ) :
    Continuous fun p : ℝ × ℝ ↦ coupledForestFactor Tv p.1 p.2 := by
  have hfn : (fun p : ℝ × ℝ ↦ coupledForestFactor Tv p.1 p.2) = fun p ↦
      2 * (1 - p.1) * (1 / 5 + (2 / 5) * p.2) * (1 - (1 / 100 : ℝ) * (Tv - 23 - 5 * p.1) ^ 2) -
        1 / 5 := funext fun p ↦ by rw [coupledForestFactor_apply, mitigationFactor_apply]
  rw [hfn]; fun_prop

private theorem continuousOn_mitigationGrowthFactor {Tv Tc v₀ x₀ : ℝ} {v x : ℝ → ℝ}
    (h : IsCoupledTrajectory Tv Tc v₀ x₀ v x) (t : ℝ) :
    ContinuousOn (fun s ↦ mitigationGrowthFactor Tc (x s) (v s) (v (s - 10))) (Icc 10 t) := by
  rcases isCoupledTrajectory_iff.mp h with ⟨_, _, hv_cont, hx_cont, _, _⟩
  have hmg : Continuous fun p : ℝ × ℝ × ℝ ↦ 2 * p.1 - 2 + 5 / (1 + Real.exp
      (-3 * (-(15 / 2 : ℝ) * p.2.1 + (15 / 2 : ℝ) * p.2.2 - Tc))) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ ↦ 2 * p.1 - 2).add
      (continuous_const.div (continuous_const.add (Real.continuous_exp.comp (by fun_prop)))
        fun _ ↦ by positivity)
  have hsub : Icc (10 : ℝ) t ⊆ Ici 0 := fun _ hr ↦ (by norm_num : (0 : ℝ) ≤ 10).trans hr.1
  have hfn : (fun s ↦ mitigationGrowthFactor Tc (x s) (v s) (v (s - 10))) =
      fun s ↦ (fun p : ℝ × ℝ × ℝ ↦ 2 * p.1 - 2 + 5 / (1 + Real.exp
        (-3 * (-(15 / 2 : ℝ) * p.2.1 + (15 / 2 : ℝ) * p.2.2 - Tc))))
        (x s, v s, v (s - 10)) :=
    funext fun s ↦ mitigationGrowthFactor_apply _ _ _ _
  rw [hfn]
  exact hmg.comp_continuousOn ((hx_cont.mono hsub).prodMk ((hv_cont.mono hsub).prodMk
    (hv_cont.comp (continuous_id.sub continuous_const).continuousOn
      fun _ hs ↦ sub_nonneg.mpr hs.1)))

/-- Forward invariance of `[0, 1] × [0, 1]` for every coupled social-climate delay
trajectory starting in `[0, 1] × [0, 1]`. -/
theorem coupledTrajectory_invariant_Icc {Tv Tc v₀ x₀ : ℝ}
    (hv₀ : v₀ ∈ Set.Icc (0 : ℝ) 1) (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1)
    {v x : ℝ → ℝ} (htraj : IsCoupledTrajectory Tv Tc v₀ x₀ v x) :
    ∀ t ∈ Set.Ici (0 : ℝ), v t ∈ Set.Icc (0 : ℝ) 1 ∧ x t ∈ Set.Icc (0 : ℝ) 1 := by
  rcases isCoupledTrajectory_iff.mp htraj with ⟨hv0, _, hv_cont, hx_cont, hphase1, hphase2⟩
  have hv10 : ContinuousOn v (Icc 0 10) := hv_cont.mono Icc_subset_Ici_self
  have hphi_cont := continuous_phiUncoupled_local Tv
  have hv_10 : ∀ t ∈ Icc (0 : ℝ) 10, v t ∈ Icc (0 : ℝ) 1 := fun t ht ↦
    ⟨nonneg_of_hasDerivWithinAt_mul_Icc (by norm_num) hv10
      ((by fun_prop : Continuous fun w ↦ 2 * (phiUncoupled Tv w - 1 / 10)).comp_continuousOn hv10)
      (fun s hs ↦
        (hasDerivWithinAt_Ici_of_Icc (hphase1 s (Ico_subset_Icc_self hs)).1 hs).congr_deriv
          (by dsimp; rw [uncoupledRhs_eq, uncoupledReduced_apply]; ring))
      (hv0 ▸ hv₀.1) t ht,
     le_of_hasDerivWithinAt_at_barrier_neg_Icc hv10
       (fun s hs ↦ hasDerivWithinAt_Ici_of_Icc (hphase1 s (Ico_subset_Icc_self hs)).1 hs)
       (hv0 ▸ hv₀.2) (fun s _ hvs ↦ by
         rw [hvs, uncoupledRhs_eq, uncoupledReduced_apply, phiUncoupled_at_one]; norm_num) t ht⟩
  intro t ht; rcases le_or_gt t 10 with ht10 | h10t
  · exact ⟨hv_10 t ⟨ht, ht10⟩, by rw [(hphase1 t ⟨ht, ht10⟩).2]; exact hx₀⟩
  · have hsub : Icc (10 : ℝ) t ⊆ Ici 0 := fun _ hr ↦ (by norm_num : (0 : ℝ) ≤ 10).trans hr.1
    have hv_t := hv_cont.mono hsub; have hx_t := hx_cont.mono hsub
    have hmg := continuousOn_mitigationGrowthFactor htraj t
    have hv10_m := hv_10 10 ⟨by norm_num, le_rfl⟩
    have hx10_m : x 10 ∈ Icc (0 : ℝ) 1 := by rw [(hphase1 10 ⟨by norm_num, le_rfl⟩).2]; exact hx₀
    have ht_m : t ∈ Icc (10 : ℝ) t := ⟨h10t.le, le_rfl⟩
    refine ⟨⟨nonneg_of_hasDerivWithinAt_mul_Icc h10t.le hv_t
        ((continuous_coupledForestFactor Tv).comp_continuousOn (hv_t.prodMk hx_t))
        (fun s hs ↦ ((hphase2 s hs.1).1.mono (Ici_subset_Ici.mpr hs.1)).congr_deriv
          (coupledVegetationRhs_apply Tv (v s) (x s))) hv10_m.1 t ht_m,
      le_of_hasDerivWithinAt_at_barrier_neg_Icc hv_t
        (fun s hs ↦ (hphase2 s hs.1).1.mono (Ici_subset_Ici.mpr hs.1)) hv10_m.2
        (fun s _ hvs ↦ by
          rw [coupledVegetationRhs_apply, hvs, coupledForestFactor_apply]; norm_num) t ht_m⟩,
      ⟨nonneg_of_hasDerivWithinAt_mul_Icc h10t.le hx_t
        (((continuousOn_const (c := (1 : ℝ))).sub hx_t).mul hmg)
        (fun s hs ↦ ((hphase2 s hs.1).2.mono (Ici_subset_Ici.mpr hs.1)).congr_deriv (by
          simp only [Pi.sub_apply, Pi.mul_apply, mitigationGrowthFactor_apply,
            coupledMitigationRhs_apply]
          ring))
        hx10_m.1 t ht_m,
      sub_nonneg.mp (nonneg_of_hasDerivWithinAt_mul_Icc h10t.le
        ((continuousOn_const (c := (1 : ℝ))).sub hx_t)
        (hx_t.mul hmg).neg
        (fun s hs ↦
          (((hphase2 s hs.1).2.mono (Ici_subset_Ici.mpr hs.1)).const_sub 1).congr_deriv (by
          simp only [Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, mitigationGrowthFactor_apply,
            coupledMitigationRhs_apply]
          ring))
        (sub_nonneg.mpr hx10_m.2) t ht_m)⟩⟩

private theorem uncoupledRhs_lipschitz_Icc (Tv : ℝ) :
    ∃ K ≥ 0, ∀ {w₁ w₂ : ℝ}, w₁ ∈ Icc 0 1 → w₂ ∈ Icc 0 1 →
      |uncoupledRhs Tv w₁ - uncoupledRhs Tv w₂| ≤ K * |w₁ - w₂| := by
  have hphi := continuous_phiUncoupled_local Tv
  have hdphi : Continuous (deriv (phiUncoupled Tv)) :=
    continuous_iff_continuousAt.mpr fun w ↦ (hasDerivAt_deriv_phiUncoupled Tv w).continuousAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (by fun_prop : Continuous fun w ↦
      2 * (phiUncoupled Tv w - 1 / 10) + 2 * w * deriv (phiUncoupled Tv) w).continuousOn
  exact ⟨max M 0, le_max_right _ _, fun {w₁ w₂} hw₁ hw₂ ↦
    abs_sub_le_of_hasDerivAt_Icc (hasDerivAt_uncoupledRhs Tv)
      (fun w hw ↦ (Real.norm_eq_abs _ ▸ hM w hw).trans (le_max_left _ _)) hw₁ hw₂⟩

/-- Uniqueness on the `[0, 10]` uncoupled pre-history interval for two `[0, 1]`-valued solutions
starting at `v₀`. -/
theorem eqOn_uncoupled_phase1 {Tv v₀ : ℝ} {v₁ v₂ : ℝ → ℝ}
    (hv₁_0 : v₁ 0 = v₀) (hv₂_0 : v₂ 0 = v₀)
    (hv₁_c : ContinuousOn v₁ (Icc 0 10)) (hv₂_c : ContinuousOn v₂ (Icc 0 10))
    (hv₁_m : ∀ t ∈ Icc (0 : ℝ) 10, v₁ t ∈ Icc (0 : ℝ) 1)
    (hv₂_m : ∀ t ∈ Icc (0 : ℝ) 10, v₂ t ∈ Icc (0 : ℝ) 1)
    (hd₁ : ∀ t ∈ Icc (0 : ℝ) 10, HasDerivWithinAt v₁ (uncoupledRhs Tv (v₁ t)) (Icc 0 10) t)
    (hd₂ : ∀ t ∈ Icc (0 : ℝ) 10, HasDerivWithinAt v₂ (uncoupledRhs Tv (v₂ t)) (Icc 0 10) t) :
    EqOn v₁ v₂ (Icc 0 10) := by
  obtain ⟨K₀, _, hLip₀⟩ := uncoupledRhs_lipschitz_Icc Tv
  intro t ht
  have hbound := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
    (V := fun s ↦ (v₁ s - v₂ s) ^ 2)
    (V' := fun s ↦ 2 * (v₁ s - v₂ s) * (uncoupledRhs Tv (v₁ s) - uncoupledRhs Tv (v₂ s)))
    (lam := -(2 * K₀)) ((hv₁_c.sub hv₂_c).pow 2)
    (fun s hs ↦ (((hasDerivWithinAt_Ici_of_Icc (hd₁ s (Ico_subset_Icc_self hs)) hs).fun_sub
      (hasDerivWithinAt_Ici_of_Icc (hd₂ s (Ico_subset_Icc_self hs)) hs)).fun_pow 2).congr_deriv
      (by norm_num))
    (fun s hs ↦ by
      have hbd := hLip₀ (hv₁_m s (Ico_subset_Icc_self hs)) (hv₂_m s (Ico_subset_Icc_self hs))
      have h1 : 2 * (v₁ s - v₂ s) * (uncoupledRhs Tv (v₁ s) - uncoupledRhs Tv (v₂ s)) ≤
          2 * |v₁ s - v₂ s| * |uncoupledRhs Tv (v₁ s) - uncoupledRhs Tv (v₂ s)| :=
        (le_abs_self _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)])
      have h2 : 2 * |v₁ s - v₂ s| * |uncoupledRhs Tv (v₁ s) - uncoupledRhs Tv (v₂ s)| ≤
          2 * |v₁ s - v₂ s| * (K₀ * |v₁ s - v₂ s|) := by gcongr
      calc _ ≤ 2 * K₀ * |v₁ s - v₂ s| ^ 2 := by linarith
        _ = -(-(2 * K₀)) * (v₁ s - v₂ s) ^ 2 := by rw [sq_abs]; ring) ht
  rw [hv₁_0, hv₂_0, sub_self, zero_pow two_ne_zero, zero_mul] at hbound
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hbound (sq_nonneg _)))

/-- Uniqueness of coupled trajectories on `[0, ∞)` starting from `(v₀, x₀) ∈ [0, 1] × [0, 1]`.
-/
theorem coupledTrajectory_unique {Tv Tc v₀ x₀ : ℝ}
    (hv₀ : v₀ ∈ Set.Icc (0 : ℝ) 1) (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1)
    {v₁ x₁ v₂ x₂ : ℝ → ℝ}
    (h₁ : IsCoupledTrajectory Tv Tc v₀ x₀ v₁ x₁)
    (h₂ : IsCoupledTrajectory Tv Tc v₀ x₀ v₂ x₂) :
    Set.EqOn v₁ v₂ (Set.Ici 0) ∧ Set.EqOn x₁ x₂ (Set.Ici 0) := by
  have hinv₁ := coupledTrajectory_invariant_Icc hv₀ hx₀ h₁
  have hinv₂ := coupledTrajectory_invariant_Icc hv₀ hx₀ h₂
  rcases isCoupledTrajectory_iff.mp h₁ with ⟨hv10, _, hv1_c, hx1_c, hp1_1, hp1_2⟩
  rcases isCoupledTrajectory_iff.mp h₂ with ⟨hv20, _, hv2_c, hx2_c, hp2_1, hp2_2⟩
  obtain ⟨K, _, hLip⟩ := coupledField_lipschitz_Icc Tv Tc
  have hv_10 : EqOn v₁ v₂ (Icc 0 10) := eqOn_uncoupled_phase1 hv10 hv20
    (hv1_c.mono Icc_subset_Ici_self) (hv2_c.mono Icc_subset_Ici_self)
    (fun t ht ↦ (hinv₁ t ht.1).1) (fun t ht ↦ (hinv₂ t ht.1).1)
    (fun t ht ↦ (hp1_1 t ht).1) (fun t ht ↦ (hp2_1 t ht).1)
  have hgrid : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) (10 * ((n : ℝ) + 1)),
      v₁ t = v₂ t ∧ x₁ t = x₂ t := by
    intro n; induction n with
    | zero =>
      intro t ht
      have ht10 : t ∈ Icc (0 : ℝ) 10 := ⟨ht.1, by norm_num at ht; exact ht.2⟩
      exact ⟨hv_10 ht10, by rw [(hp1_1 t ht10).2, (hp2_1 t ht10).2]⟩
    | succ n ih =>
      intro t ht
      let a : ℝ := 10 * ((n : ℝ) + 1); let b : ℝ := 10 * (((n + 1 : ℕ) : ℝ) + 1)
      rcases le_or_gt t a with hta | hat
      · exact ih t ⟨ht.1, hta⟩
      · have ha_nn : 0 ≤ a := by dsimp [a]; positivity
        let V : ℝ → ℝ := fun s ↦ (v₁ s - v₂ s) ^ 2 + (x₁ s - x₂ s) ^ 2
        let V' : ℝ → ℝ := fun s ↦
          2 * (v₁ s - v₂ s) * (coupledVegetationRhs Tv (v₁ s) (x₁ s) -
            coupledVegetationRhs Tv (v₂ s) (x₂ s)) +
          2 * (x₁ s - x₂ s) * (coupledMitigationRhs Tc (x₁ s) (v₁ s) (v₁ (s - 10)) -
            coupledMitigationRhs Tc (x₂ s) (v₂ s) (v₂ (s - 10)))
        have hsub : Icc a b ⊆ Ici 0 := fun _ hr ↦ ha_nn.trans hr.1
        have hV_cont : ContinuousOn V (Icc a b) :=
          (((hv1_c.mono hsub).sub (hv2_c.mono hsub)).pow 2).add
            (((hx1_c.mono hsub).sub (hx2_c.mono hsub)).pow 2)
        have hV_d : ∀ s ∈ Ico a b, HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦ by
          have hs10 : 10 ≤ s := le_trans (by dsimp [a]; nlinarith) hs.1
          exact ((((hp1_2 s hs10).1.sub (hp2_2 s hs10).1).mono
            (Ici_subset_Ici.mpr hs10)).fun_pow 2).add
            ((((hp1_2 s hs10).2.sub (hp2_2 s hs10).2).mono
              (Ici_subset_Ici.mpr hs10)).fun_pow 2) |>.congr_deriv (by dsimp [V']; norm_num)
        have hV_le : ∀ s ∈ Ico a b, V' s ≤ -(-(4 * K)) * V s := fun s hs ↦ by
          have hs_mem : s ∈ Ici (0 : ℝ) := ha_nn.trans hs.1
          have hdel : s - 10 ∈ Icc (0 : ℝ) a :=
            ⟨sub_nonneg.mpr (le_trans (by dsimp [a]; nlinarith) hs.1),
              by dsimp [a, b] at hs ⊢; push_cast at hs; linarith [hs.2]⟩
          obtain ⟨hlv, hlm⟩ := hLip (hinv₁ s hs_mem).1 (hinv₂ s hs_mem).1
            (hinv₁ s hs_mem).2 (hinv₂ s hs_mem).2 (hinv₁ (s - 10) hdel.1).1
          let M : ℝ := max |v₁ s - v₂ s| |x₁ s - x₂ s|
          have hM_sq : M ^ 2 ≤ V s := by
            dsimp [M, V]; rcases le_total |v₁ s - v₂ s| |x₁ s - x₂ s| with h | h <;>
              [rw [max_eq_right h, sq_abs]; rw [max_eq_left h, sq_abs]] <;>
              linarith [sq_nonneg (v₁ s - v₂ s), sq_nonneg (x₁ s - x₂ s)]
          have hterm : ∀ u f : ℝ, |u| ≤ M → |f| ≤ K * M → 2 * u * f ≤ 2 * K * V s :=
            fun u f hu hf ↦ by
              have h1 : 2 * u * f ≤ 2 * |u| * |f| :=
                (le_abs_self _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)])
              have h2 : 2 * |u| * |f| ≤ 2 * M * (K * M) := by gcongr
              nlinarith
          dsimp [V']; rw [← (ih (s - 10) hdel).1]
          linarith [hterm _ _ (le_max_left _ _) hlv, hterm _ _ (le_max_right _ _) hlm]
        have hbd := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := V) (V' := V')
          (lam := -(4 * K)) hV_cont hV_d hV_le ⟨hat.le, ht.2⟩
        have ha_eq := ih a ⟨ha_nn, le_rfl⟩
        have hVa : V a = 0 := by
          dsimp [V]; rw [ha_eq.1, ha_eq.2, sub_self, sub_self]; norm_num
        rw [hVa, zero_mul] at hbd
        have hv_eq : (v₁ t - v₂ t) ^ 2 = 0 := by
          dsimp [V] at hbd; nlinarith [sq_nonneg (x₁ t - x₂ t), sq_nonneg (v₁ t - v₂ t)]
        have hx_eq : (x₁ t - x₂ t) ^ 2 = 0 := by
          dsimp [V] at hbd; nlinarith [sq_nonneg (x₁ t - x₂ t), sq_nonneg (v₁ t - v₂ t)]
        exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hv_eq),
          sub_eq_zero.mp (sq_eq_zero_iff.mp hx_eq)⟩
  have hmem : ∀ t ∈ Ici (0 : ℝ), t ∈ Icc (0 : ℝ) (10 * ((⌊t / 10⌋₊ : ℝ) + 1)) := fun t ht ↦ by
    have hfl := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 10)).mp (Nat.lt_floor_add_one (t / 10))
    exact ⟨ht, by linarith⟩
  exact ⟨fun t ht ↦ (hgrid ⌊t / 10⌋₊ t (hmem t ht)).1,
    fun t ht ↦ (hgrid ⌊t / 10⌋₊ t (hmem t ht)).2⟩

private theorem clamped_Icc_of_Ici {u F : ℝ → ℝ} (hu : ContinuousOn u (Ici 0))
    (hd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt u (F s) (Ici s) s) (hu0 : u 0 ∈ Icc (0 : ℝ) 1)
    (h0 : ∀ s, u s ≤ 0 → F s = 0) (h1 : ∀ s, 1 ≤ u s → F s ≤ 0) :
    ∀ τ ∈ Ici (0 : ℝ), u τ ∈ Icc (0 : ℝ) 1 := fun τ hτ ↦ by
  have hneg := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici hu.neg
    (fun s hs ↦ (hd s hs).neg) (neg_nonpos.mpr hu0.1)
    (fun s _ hgt ↦ by change 0 < -u s at hgt; rw [h0 s (by linarith), neg_zero]) τ hτ
  dsimp only [Pi.neg_apply] at hneg
  exact ⟨by linarith, ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici hu hd hu0.2
    (fun s _ hgt ↦ h1 s hgt.le) τ hτ⟩

private theorem coupledStep_exists (Tv Tc : ℝ) {prev : ℝ → ℝ}
    (hprev_cont : ContinuousOn prev (Icc 0 10))
    (hprev_mem : ∀ τ ∈ Icc (0 : ℝ) 10, prev τ ∈ Icc (0 : ℝ) 1)
    {a₀ b₀ : ℝ} (ha₀ : a₀ ∈ Icc (0 : ℝ) 1) (hb₀ : b₀ ∈ Icc (0 : ℝ) 1) :
    ∃ γ : ℝ → ℝ × ℝ, γ 0 = (a₀, b₀) ∧ ContinuousOn γ (Icc 0 10) ∧
      (∀ τ ∈ Icc (0 : ℝ) 10, (γ τ).1 ∈ Icc (0 : ℝ) 1 ∧ (γ τ).2 ∈ Icc (0 : ℝ) 1) ∧
      (∀ τ ∈ Icc (0 : ℝ) 10, HasDerivWithinAt γ
        (coupledVegetationRhs Tv (γ τ).1 (γ τ).2,
          coupledMitigationRhs Tc (γ τ).2 (γ τ).1 (prev τ)) (Icc 0 10) τ) := by
  let clamp01 : ℝ → ℝ := fun u ↦ (projIcc (0 : ℝ) 1 zero_le_one u : ℝ)
  let clamp010 : ℝ → ℝ := fun τ ↦ (projIcc (0 : ℝ) 10 (by norm_num) τ : ℝ)
  let d : ℝ → ℝ := fun τ ↦ prev (clamp010 τ)
  have hd_mem : ∀ τ, d τ ∈ Icc (0 : ℝ) 1 :=
    fun τ ↦ hprev_mem (clamp010 τ) (projIcc (0 : ℝ) 10 (by norm_num) τ).2
  have hd_cont : Continuous d := hprev_cont.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc)
    (fun τ ↦ (projIcc (0 : ℝ) 10 (by norm_num) τ).2)
  let F : ℝ → ℝ × ℝ → ℝ × ℝ := fun τ p ↦
    (coupledVegetationRhs Tv (clamp01 p.1) (clamp01 p.2),
     coupledMitigationRhs Tc (clamp01 p.2) (clamp01 p.1) (d τ))
  obtain ⟨K, hK, hLip⟩ := coupledField_lipschitz_Icc Tv Tc
  have hF_cont : ∀ p : ℝ × ℝ, ContinuousOn (fun τ ↦ F τ p) (Ici 0) := fun p ↦ by
    refine Continuous.continuousOn (Continuous.prodMk continuous_const ?_)
    have hE : Continuous fun τ ↦
        Real.exp (-3 * (-(15 / 2 : ℝ) * clamp01 p.1 + (15 / 2 : ℝ) * d τ - Tc)) :=
      Real.continuous_exp.comp (by fun_prop)
    have hfn : (fun τ ↦ coupledMitigationRhs Tc (clamp01 p.2) (clamp01 p.1) (d τ)) =
        fun τ ↦ clamp01 p.2 * (1 - clamp01 p.2) * (2 * clamp01 p.2 - 2 + 5 / (1 +
          Real.exp (-3 * (-(15 / 2 : ℝ) * clamp01 p.1 + (15 / 2 : ℝ) * d τ - Tc)))) :=
      funext fun τ ↦ coupledMitigationRhs_apply _ _ _ _
    rw [hfn]; exact continuous_const.mul (continuous_const.add
      (continuous_const.div (continuous_const.add hE) fun _ ↦ by positivity))
  have hclamp_lip : ∀ u w : ℝ, |clamp01 u - clamp01 w| ≤ |u - w| := fun u w ↦ by
    rw [← Real.dist_eq (clamp01 u) (clamp01 w), ← Real.dist_eq u w]
    simpa [clamp01, Subtype.dist_eq] using
      (LipschitzWith.projIcc (a := (0 : ℝ)) (b := 1) zero_le_one).dist_le_mul u w
  have hF_lip : ∀ τ ∈ Ici (0 : ℝ), ∀ p q : ℝ × ℝ, ‖F τ p - F τ q‖ ≤ K * ‖p - q‖ :=
    fun τ _ p q ↦ by
      obtain ⟨h1, h2⟩ := hLip
        (projIcc (0 : ℝ) 1 zero_le_one p.1).2 (projIcc (0 : ℝ) 1 zero_le_one q.1).2
        (projIcc (0 : ℝ) 1 zero_le_one p.2).2 (projIcc (0 : ℝ) 1 zero_le_one q.2).2 (hd_mem τ)
      have hmax : max |clamp01 p.1 - clamp01 q.1| |clamp01 p.2 - clamp01 q.2| ≤ ‖p - q‖ := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        exact max_le_max (hclamp_lip p.1 q.1) (hclamp_lip p.2 q.2)
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le (h1.trans (mul_le_mul_of_nonneg_left hmax hK))
        (h2.trans (mul_le_mul_of_nonneg_left hmax hK))
  obtain ⟨γ, hγ_sol, _⟩ := ODE.existsUnique_isGlobalODESolutionIci (f := F) (L := fun _ ↦ K)
    continuousOn_const hF_cont hF_lip (a₀, b₀)
  have hc0 : ∀ u, u ≤ 0 → clamp01 u = 0 := fun u hu ↦ by
    dsimp [clamp01]; rw [projIcc_eq_zero.mpr hu]; rfl
  have hc1 : ∀ u, 1 ≤ u → clamp01 u = 1 := fun u hu ↦ by
    dsimp [clamp01]; rw [projIcc_eq_one.mpr hu]; rfl
  have hv_mem := clamped_Icc_of_Ici
    (u := fun r ↦ (γ r).1)
    (F := fun s ↦ coupledVegetationRhs Tv (clamp01 (γ s).1) (clamp01 (γ s).2))
    (continuous_fst.comp_continuousOn hγ_sol.continuousOn)
    (fun s hs ↦ hasDerivWithinAt_fst (hγ_sol.hasDerivWithinAt_Ici hs))
    (by rw [hγ_sol.apply_zero]; exact ha₀)
    (fun s hs ↦ by rw [hc0 _ hs, coupledVegetationRhs_apply, zero_mul])
    (fun s hs ↦ by rw [hc1 _ hs, coupledVegetationRhs_apply, coupledForestFactor_apply]; norm_num)
  have hx_mem := clamped_Icc_of_Ici
    (u := fun r ↦ (γ r).2)
    (F := fun s ↦ coupledMitigationRhs Tc (clamp01 (γ s).2) (clamp01 (γ s).1) (d s))
    (continuous_snd.comp_continuousOn hγ_sol.continuousOn)
    (fun s hs ↦ hasDerivWithinAt_snd (hγ_sol.hasDerivWithinAt_Ici hs))
    (by rw [hγ_sol.apply_zero]; exact hb₀)
    (fun s hs ↦ by rw [hc0 _ hs, coupledMitigationRhs_apply, zero_mul, zero_mul])
    (fun s hs ↦ by rw [hc1 _ hs, coupledMitigationRhs_apply, sub_self, mul_zero, zero_mul])
  refine ⟨γ, hγ_sol.apply_zero, hγ_sol.continuousOn.mono Icc_subset_Ici_self,
    fun τ hτ ↦ ⟨hv_mem τ hτ.1, hx_mem τ hτ.1⟩, fun τ hτ ↦ ?_⟩
  have h1 : clamp01 (γ τ).1 = (γ τ).1 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one (hv_mem τ hτ.1))
  have h2 : clamp01 (γ τ).2 = (γ τ).2 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one (hx_mem τ hτ.1))
  have hd_eq : d τ = prev τ :=
    congrArg prev (congrArg Subtype.val (projIcc_of_mem (by norm_num) hτ))
  have hd_orig := hγ_sol.hasDerivWithinAt_Icc 10 hτ; dsimp [F] at hd_orig
  rwa [h1, h2, hd_eq] at hd_orig

/-- Global existence and uniqueness of coupled trajectories on `[0, ∞)` for any
`(v₀, x₀) ∈ [0, 1] × [0, 1]`. -/
theorem existsUnique_coupledTrajectory (Tv Tc : ℝ) {v₀ x₀ : ℝ}
    (hv₀ : v₀ ∈ Set.Icc (0 : ℝ) 1) (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ v x : ℝ → ℝ,
      IsCoupledTrajectory Tv Tc v₀ x₀ v x ∧
      (∀ t ∈ Set.Ici (0 : ℝ), v t ∈ Set.Icc (0 : ℝ) 1 ∧ x t ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ v' x', IsCoupledTrajectory Tv Tc v₀ x₀ v' x' →
        Set.EqOn v' v (Set.Ici 0) ∧ Set.EqOn x' x (Set.Ici 0) := by
  classical
  obtain ⟨u₀, hu₀_sol, hu₀_mem, _⟩ := existsUnique_uncoupled_ode Tv hv₀
  let ValidSeg : (ℝ → ℝ × ℝ) → Prop := fun p ↦ ContinuousOn p (Icc 0 10) ∧
    ∀ τ ∈ Icc (0 : ℝ) 10, (p τ).1 ∈ Icc (0 : ℝ) 1 ∧ (p τ).2 ∈ Icc (0 : ℝ) 1
  let seg0 : { p : ℝ → ℝ × ℝ // ValidSeg p } :=
    ⟨fun τ ↦ (u₀ τ, x₀), (hu₀_sol.continuousOn_Icc 10).prodMk continuousOn_const,
      fun τ hτ ↦ ⟨hu₀_mem τ hτ.1, hx₀⟩⟩
  let stepEx (q : { p : ℝ → ℝ × ℝ // ValidSeg p }) := coupledStep_exists Tv Tc
    (continuous_fst.comp_continuousOn q.2.1) (fun τ hτ ↦ (q.2.2 τ hτ).1)
    (q.2.2 10 ⟨by norm_num, le_rfl⟩).1 (q.2.2 10 ⟨by norm_num, le_rfl⟩).2
  let segSub : ℕ → { p : ℝ → ℝ × ℝ // ValidSeg p } := Nat.rec seg0
    (fun _ q ↦ ⟨(stepEx q).choose, (stepEx q).choose_spec.2.1, (stepEx q).choose_spec.2.2.1⟩)
  let seg : ℕ → ℝ → ℝ × ℝ := fun n ↦ (segSub n).1
  have hseg_glue : ∀ n : ℕ, seg (n + 1) 0 = seg n 10 :=
    fun n ↦ (stepEx (segSub n)).choose_spec.1
  have hseg_deriv : ∀ n : ℕ, ∀ τ ∈ Icc (0 : ℝ) 10, HasDerivWithinAt (seg (n + 1))
      (coupledVegetationRhs Tv (seg (n + 1) τ).1 (seg (n + 1) τ).2,
       coupledMitigationRhs Tc (seg (n + 1) τ).2 (seg (n + 1) τ).1 (seg n τ).1)
      (Icc 0 10) τ := fun n τ hτ ↦ (stepEx (segSub n)).choose_spec.2.2.2 τ hτ
  let γ : ℝ → ℝ × ℝ := fun t ↦ seg ⌊t / 10⌋₊ (t - (⌊t / 10⌋₊ : ℝ) * 10)
  have hγ_on : ∀ n : ℕ, ∀ t ∈ Icc ((n : ℝ) * 10) (((n + 1 : ℕ) : ℝ) * 10),
      γ t = seg n (t - (n : ℝ) * 10) := fun n t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · have hfl : ⌊(((n + 1 : ℕ) : ℝ) * 10) / 10⌋₊ = n + 1 := by
        rw [mul_div_cancel_right₀ _ (by norm_num)]; exact Nat.floor_natCast (n + 1)
      have hsub : (((n + 1 : ℕ) : ℝ) * 10) - (n : ℝ) * 10 = 10 := by push_cast; ring
      simp only [γ, hfl, sub_self, hseg_glue, hsub]
    · have hdiv_lo : (n : ℝ) ≤ t / 10 := (le_div_iff₀ (by norm_num : (0 : ℝ) < 10)).mpr ht.1
      have hfl : ⌊t / 10⌋₊ = n := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) hdiv_lo)).mpr
        ⟨hdiv_lo, by simpa using (div_lt_iff₀ (by norm_num : (0 : ℝ) < 10)).mpr hlt⟩
      simp only [γ, hfl]
  have hγ_deriv_Icc : ∀ n : ℕ, ∀ t ∈ Icc (((n + 1 : ℕ) : ℝ) * 10) (((n + 2 : ℕ) : ℝ) * 10),
      HasDerivWithinAt γ (coupledVegetationRhs Tv (γ t).1 (γ t).2,
        coupledMitigationRhs Tc (γ t).2 (γ t).1 (γ (t - 10)).1)
        (Icc (((n + 1 : ℕ) : ℝ) * 10) (((n + 2 : ℕ) : ℝ) * 10)) t := fun n t ht ↦ by
    let a : ℝ := ((n + 1 : ℕ) : ℝ) * 10; let b : ℝ := ((n + 2 : ℕ) : ℝ) * 10
    have ha_sub : b - a = 10 := by dsimp [a, b]; push_cast; ring
    have hdel : γ (t - 10) = seg n (t - a) := by
      rw [hγ_on n (t - 10)
        (by push_cast at ht ⊢; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
      congr 1; dsimp [a]; push_cast; ring
    have hsub_d : HasDerivWithinAt (fun r : ℝ ↦ r - a) 1 (Icc a b) t :=
      ((hasDerivAt_id' t).sub_const a).hasDerivWithinAt
    have hmaps : MapsTo (fun r : ℝ ↦ r - a) (Icc a b) (Icc 0 10) :=
      fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2, ha_sub]⟩
    have hcomp :=
      ((hseg_deriv n (t - a) ⟨by linarith [ht.1], by linarith [ht.2, ha_sub]⟩).scomp t
        hsub_d hmaps).congr (hγ_on (n + 1)) (hγ_on (n + 1) t ht)
    simpa only [Function.comp_def, one_smul, hγ_on (n + 1) t ht, hdel] using hcomp
  let v : ℝ → ℝ := fun t ↦ (γ t).1; let x : ℝ → ℝ := fun t ↦ (γ t).2
  have hfl_ivl : ∀ t ≥ (0 : ℝ),
      (⌊t / 10⌋₊ : ℝ) * 10 ≤ t ∧ t < ((⌊t / 10⌋₊ + 1 : ℕ) : ℝ) * 10 := fun t ht ↦
    ⟨(le_div_iff₀ (by norm_num : (0 : ℝ) < 10)).mp (Nat.floor_le (by linarith)),
     by have h := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 10)).mp (Nat.lt_floor_add_one (t / 10))
        push_cast at h ⊢; linarith⟩
  have hIcc_Ici : ∀ a b t : ℝ, a ≤ t → t < b → Icc a b ∈ 𝓝[Ici t] t := fun a _ t hta htb ↦
    mem_of_superset (inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds htb))
      fun _ hr ↦ ⟨hta.trans hr.1, hr.2.le⟩
  have hIcc_Iic : ∀ a b t : ℝ, a < t → t = b → Icc a b ∈ 𝓝[Iic t] t := fun _ _ t hat htb ↦
    mem_of_superset (inter_mem_nhdsWithin (Iic t) (Ioi_mem_nhds hat))
      fun _ hr ↦ ⟨hr.2.le, htb ▸ hr.1⟩
  have hγ_seg0 : ∀ r ∈ Icc (0 : ℝ) 10, γ r = seg 0 r :=
    fun r hr ↦ by simpa using hγ_on 0 r ⟨by simpa using hr.1, by simpa using hr.2⟩
  have hγ_d : ∀ t ∈ Ici (10 : ℝ), HasDerivWithinAt γ
      (coupledVegetationRhs Tv (v t) (x t),
       coupledMitigationRhs Tc (x t) (v t) (v (t - 10))) (Ici 10) t := fun t ht ↦ by
    have hn_ge1 : 1 ≤ ⌊t / 10⌋₊ := Nat.le_floor (by norm_num; exact
      (le_div_iff₀ (by norm_num : (0 : ℝ) < 10)).mpr (by linarith [mem_Ici.mp ht]))
    obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, ⌊t / 10⌋₊ = m + 1 :=
      ⟨⌊t / 10⌋₊ - 1, (Nat.sub_add_cancel hn_ge1).symm⟩
    obtain ⟨ht_lo, ht_hi⟩ := hfl_ivl t (by linarith [mem_Ici.mp ht])
    rw [hm_eq] at ht_lo ht_hi; push_cast at ht_lo ht_hi
    have ht_lo' : ((m + 1 : ℕ) : ℝ) * 10 ≤ t := by push_cast; exact ht_lo
    have ht_hi' : t < ((m + 2 : ℕ) : ℝ) * 10 := by push_cast; linarith
    rcases eq_or_lt_of_le ht_lo' with hEq | hgt
    · cases m with
      | zero =>
        have ht10 : t = 10 := by norm_num at hEq; exact hEq.symm
        exact (hγ_deriv_Icc 0 t ⟨ht_lo', ht_hi'.le⟩).mono_of_mem_nhdsWithin
          (by rw [ht10]; norm_num; exact hIcc_Ici 10 20 10 le_rfl (by norm_num))
      | succ k =>
        have hup : (((k + 2 : ℕ) : ℝ) * 10) = t := by simpa only [Nat.add_assoc] using hEq
        have hk_lt : ((k + 1 : ℕ) : ℝ) * 10 < t := by rw [← hup]; push_cast; linarith
        have hunion := ((hγ_deriv_Icc k t ⟨hk_lt.le, hup.ge⟩).mono_of_mem_nhdsWithin
          (hIcc_Iic _ _ t hk_lt hup.symm)).union
          ((hγ_deriv_Icc (k + 1) t ⟨ht_lo', ht_hi'.le⟩).mono_of_mem_nhdsWithin
            (hIcc_Ici _ _ t ht_lo' ht_hi'))
        rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion; exact hunion.hasDerivWithinAt
    · exact ((hγ_deriv_Icc m t ⟨ht_lo', ht_hi'.le⟩).hasDerivAt
        (Icc_mem_nhds hgt ht_hi')).hasDerivWithinAt
  have hγ_cont0 : ContinuousOn γ (Icc 0 10) := (segSub 0).2.1.congr hγ_seg0
  have hγ_cont : ContinuousOn γ (Ici 0) := fun t ht ↦ by
    rcases lt_trichotomy t 10 with hlt | rfl | hgt
    · rcases ht.eq_or_lt with rfl | ht0
      · exact (hγ_cont0 0 ⟨le_rfl, by norm_num⟩).mono_of_mem_nhdsWithin
          (hIcc_Ici 0 10 0 le_rfl (by norm_num))
      · exact (hγ_cont0.continuousAt (Icc_mem_nhds ht0 hlt)).continuousWithinAt
    · have hcl : ContinuousWithinAt γ (Iic 10) 10 :=
        (hγ_cont0 10 ⟨by norm_num, le_rfl⟩).mono_of_mem_nhdsWithin
          (hIcc_Iic 0 10 10 (by norm_num) rfl)
      have hcr : ContinuousWithinAt γ (Ici 10) 10 := (hγ_d 10 le_rfl).continuousWithinAt
      exact (by rw [← continuousWithinAt_univ, ← Iic_union_Ici]; exact hcl.union hcr :
        ContinuousAt γ 10).continuousWithinAt
    · exact (hγ_d t hgt.le).continuousWithinAt.mono_of_mem_nhdsWithin
        (nhdsWithin_le_nhds (mem_of_superset (Ioi_mem_nhds hgt) fun _ (hr : 10 < _) ↦ hr.le))
  have hphase1 : ∀ t ∈ Icc (0 : ℝ) 10,
      HasDerivWithinAt v (uncoupledRhs Tv (v t)) (Icc 0 10) t ∧ x t = x₀ := fun t ht ↦ by
    have heq_on : EqOn v u₀ (Icc 0 10) := fun r hr ↦ by dsimp [v]; rw [hγ_seg0 r hr]; rfl
    refine ⟨?_, by dsimp [x]; rw [hγ_seg0 t ht]; rfl⟩
    rw [heq_on ht]; exact (hu₀_sol.hasDerivWithinAt_Icc 10 ht).congr heq_on (heq_on ht)
  have htraj : IsCoupledTrajectory Tv Tc v₀ x₀ v x := isCoupledTrajectory_iff.mpr
    ⟨by dsimp [v]; rw [hγ_seg0 0 ⟨le_rfl, by norm_num⟩]; exact hu₀_sol.apply_zero,
     by dsimp [x]; rw [hγ_seg0 0 ⟨le_rfl, by norm_num⟩]; rfl,
     continuous_fst.comp_continuousOn hγ_cont, continuous_snd.comp_continuousOn hγ_cont,
     hphase1, fun t ht ↦ ⟨hasDerivWithinAt_fst (hγ_d t ht), hasDerivWithinAt_snd (hγ_d t ht)⟩⟩
  exact ⟨v, x, htraj, coupledTrajectory_invariant_Icc hv₀ hx₀ htraj,
    fun v' x' h' ↦ coupledTrajectory_unique hv₀ hx₀ h' htraj⟩

end Papers.arxiv_2309_08026

end
