module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrica Raheli, Yannick Werner, Jalal
   Kazempour, "A Conic Model for Electrolyzer Scheduling", arXiv:2306.10951,
   https://arxiv.org/abs/2306.10951. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10951.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conic Relaxation Exactness under Non-Binding Demand and Positive Prices (`arXiv:2306.10951v2`)

Formalization of the standby/off exactness lemma, non-binding hydrogen demand exactness theorem,
and positive-electricity-price exactness conditions for `HYP-SOC` from Enrica Raheli, Yannick
Werner, and Jalal Kazempour, *A Conic Model for Electrolyzer Scheduling* (`arXiv:2306.10951v2`,
Section 4 and Appendix A).

## Main declarations

- **Objective and dispatch perturbations**: `profit_update_hydrogen`, `profit_shift_grid_elec`,
  `QuadraticCurve.strictMonoOn_of_monotoneOn`, `mem_hypSocFixedModeFeasibleSet_shift_power`.
- **Standby and off exactness**: `isSocExactAt_of_on_eq_zero`,
  `isSocExactAt_of_sb_add_off_eq_one`, `sum_filter_on_hydrogen`.
- **Non-binding demand exactness**: `isSocExactOn_of_demand_lt_fixedMode`,
  `isSocExactOn_of_demand_lt`, `isSocExact_of_forall_demand_lt`.
- **Positive-price exactness**: `isSocExactAt_of_pos_price_of_minPower_lt_fixedMode`,
  `isSocExactAt_of_pos_price_of_minPower_lt`,
  `isSocExactOn_of_pos_price_of_minPower_lt_fixedMode`, `isSocExactOn_of_pos_price_of_minPower_lt`,
  `isSocExactAt_of_exists_pos_price_interior_fixedMode`,
  `isSocExactOn_of_demand_eq_of_pos_price_of_minLoad_le_fixedMode`,
  `isSocExactOn_of_demand_eq_of_pos_price_of_minLoad_le`,
  `isSocExactOn_of_demand_eq_of_pos_price_of_card_minLoad_le`.

## Source correspondence

Corresponds to `03A_Tightness.tex` and `Appendix_proofs.tex` (`arXiv:2306.10951v2`):
- Lemma 1 (Appendix A, `Appendix_proofs.tex:6–10`): `isSocExactAt_of_sb_add_off_eq_one`.
- Theorem 1 (Section 4, `03A_Tightness.tex:8–10`; Appendix A.1, `Appendix_proofs.tex:15–30`):
  `isSocExactOn_of_demand_lt_fixedMode`, `isSocExactOn_of_demand_lt`,
  `isSocExact_of_forall_demand_lt`.
- Theorem 2 (Section 4, `03A_Tightness.tex:15–17`; Appendix A.2, `Appendix_proofs.tex:32–47`):
  `isSocExactOn_of_pos_price_of_minPower_lt`,
  `isSocExactOn_of_demand_eq_of_pos_price_of_minLoad_le`,
  `isSocExactOn_of_demand_eq_of_pos_price_of_card_minLoad_le`.

## Formalization notes

See `README.md#formalization-notes` and `Papers/arxiv_2306_10951/Witnesses.lean` for the
boundary analysis of Theorem 2 when active operating power sits at the minimum-load bound
`P^{\mathrm{min}}` (`0 < D^{\mathrm{max}}_n < A (P^{\mathrm{min}})^2 + B P^{\mathrm{min}} + C`)
and the sharp amended formulations proved below under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2306_10951

/-! ### Perturbation and strict monotonicity helpers -/

section Perturbations

variable {T : ℕ} {N : Type*}

/-- Updating hydrogen production at a single step `τ` shifts `profit` by
`plant.hydrogenPrice * δ`. -/
theorem profit_update_hydrogen (plant : HybridPlant T N) (x : PlantDispatch T)
    (z : ElectrolyzerModes T) (τ : Fin T) (δ : ℝ) :
    profit plant
        ⟨x.gridPower, x.elecPower, fun t ↦ if t = τ then x.hydrogen t + δ else x.hydrogen t⟩ z =
      profit plant x z + δ * plant.hydrogenPrice := by
  classical
  simp only [profit_apply]
  have hsum :
      (∑ t : Fin T,
        (x.gridPower t * plant.powerPrice t +
          (if t = τ then x.hydrogen t + δ else x.hydrogen t) * plant.hydrogenPrice -
          z.su t * plant.startupCost)) =
        ∑ t : Fin T,
          ((x.gridPower t * plant.powerPrice t + x.hydrogen t * plant.hydrogenPrice -
            z.su t * plant.startupCost) +
            (if t = τ then δ * plant.hydrogenPrice else 0)) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs <;> ring
  have hsingle : (∑ t : Fin T, if t = τ then δ * plant.hydrogenPrice else 0) =
      δ * plant.hydrogenPrice := by
    rw [Finset.sum_eq_single τ (fun t _ ht ↦ by simp [ht])
      (fun h ↦ absurd (Finset.mem_univ τ) h)]
    simp
  rw [hsum, Finset.sum_add_distrib, hsingle]

/-- Shifting electricity dispatch `(f_τ, p_τ)` by `(-δ, +δ)` at a single step `τ` shifts
`profit` by `-δ * plant.powerPrice τ`. -/
theorem profit_shift_grid_elec (plant : HybridPlant T N) (x : PlantDispatch T)
    (z : ElectrolyzerModes T) (τ : Fin T) (δ : ℝ) :
    profit plant
        ⟨fun t ↦ if t = τ then x.gridPower t - δ else x.gridPower t,
          fun t ↦ if t = τ then x.elecPower t + δ else x.elecPower t, x.hydrogen⟩ z =
      profit plant x z - δ * plant.powerPrice τ := by
  classical
  simp only [profit_apply]
  have hsum :
      (∑ t : Fin T,
        ((if t = τ then x.gridPower t - δ else x.gridPower t) * plant.powerPrice t +
          x.hydrogen t * plant.hydrogenPrice - z.su t * plant.startupCost)) =
        ∑ t : Fin T,
          ((x.gridPower t * plant.powerPrice t + x.hydrogen t * plant.hydrogenPrice -
            z.su t * plant.startupCost) -
            (if t = τ then δ * plant.powerPrice τ else 0)) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs with h
    · subst h; ring
    · ring
  have hsingle : (∑ t : Fin T, if t = τ then δ * plant.powerPrice τ else 0) =
      δ * plant.powerPrice τ := by
    rw [Finset.sum_eq_single τ (fun t _ ht ↦ by simp [ht])
      (fun h ↦ absurd (Finset.mem_univ τ) h)]
    simp
  rw [hsum, Finset.sum_sub_distrib, hsingle]

/-- Any `QuadraticCurve` (`A < 0`) that is monotone on `[a, b]` is strictly monotone on `[a, b]`. -/
theorem QuadraticCurve.strictMonoOn_of_monotoneOn (curve : QuadraticCurve) {a b : ℝ}
    (hmono : MonotoneOn curve.eval (Set.Icc a b)) :
    StrictMonoOn curve.eval (Set.Icc a b) := by
  intro p1 hp1 p2 hp2 hlt
  let pMid : ℝ := (p1 + p2) / 2
  have hpMid : pMid ∈ Set.Icc a b :=
    ⟨by dsimp [pMid]; linarith [hp1.1, hp2.1], by dsimp [pMid]; linarith [hp1.2, hp2.2]⟩
  have hle1 : curve.eval p1 ≤ curve.eval pMid :=
    hmono hp1 hpMid (by dsimp [pMid]; linarith)
  have hle2 : curve.eval pMid ≤ curve.eval p2 :=
    hmono hpMid hp2 (by dsimp [pMid]; linarith)
  have hid :
      2 * curve.eval pMid - (curve.eval p1 + curve.eval p2) =
        -curve.quadCoeff * (p2 - p1) ^ 2 / 2 := by
    simp only [QuadraticCurve.eval_apply, pMid]
    ring
  have hpos : 0 < -curve.quadCoeff * (p2 - p1) ^ 2 / 2 := by
    have hA : 0 < -curve.quadCoeff := neg_pos.mpr curve.quadCoeff_neg
    have hsq : 0 < (p2 - p1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hlt)
    positivity
  linarith

private lemma quadraticCurve_exists_pos_eval_sub_le (curve : QuadraticCurve) (p : ℝ) {η : ℝ}
    (hη : 0 < η) :
    ∃ δ > 0, ∀ ε, 0 ≤ ε → ε ≤ δ → curve.eval p - curve.eval (p - ε) ≤ η := by
  let L : ℝ := |2 * curve.quadCoeff * p + curve.linCoeff| + (-curve.quadCoeff) + 1
  have hA : 0 < -curve.quadCoeff := neg_pos.mpr curve.quadCoeff_neg
  have hL : 0 < L := by positivity
  refine ⟨min 1 (η / L), lt_min zero_lt_one (div_pos hη hL), fun ε hε0 hεδ ↦ ?_⟩
  have hε1 : ε ≤ 1 := hεδ.trans (min_le_left _ _)
  have hεL : ε ≤ η / L := hεδ.trans (min_le_right _ _)
  have hid :
      curve.eval p - curve.eval (p - ε) =
        ε * (2 * curve.quadCoeff * p + curve.linCoeff) + (-curve.quadCoeff) * ε ^ 2 := by
    simp only [QuadraticCurve.eval_apply]
    ring
  have hlin : ε * (2 * curve.quadCoeff * p + curve.linCoeff) ≤
      ε * |2 * curve.quadCoeff * p + curve.linCoeff| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) hε0
  have hsq : (-curve.quadCoeff) * ε ^ 2 ≤ (-curve.quadCoeff) * ε := by
    have hεsq : ε ^ 2 ≤ ε := by nlinarith
    exact mul_le_mul_of_nonneg_left hεsq hA.le
  have hLε : L * ε ≤ η := (mul_le_mul_of_nonneg_left hεL hL.le).trans (by
    rw [mul_div_cancel₀ _ hL.ne'])
  have hbound :
      ε * |2 * curve.quadCoeff * p + curve.linCoeff| + (-curve.quadCoeff) * ε ≤ L * ε := by
    simp only [L]
    nlinarith
  linarith

private lemma sum_subperiod_update_add_eq (plant : HybridPlant T N)
    (f : Fin T → ℝ) (n : N) (τ : Fin T) (hτ : τ ∈ plant.subperiod n) (δ : ℝ) :
    (∑ t ∈ plant.subperiod n, if t = τ then f t + δ else f t) =
      (∑ t ∈ plant.subperiod n, f t) + δ := by
  classical
  have hsplit :
      (∑ t ∈ plant.subperiod n, if t = τ then f t + δ else f t) =
        ∑ t ∈ plant.subperiod n, (f t + if t = τ then δ else 0) :=
    Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> ring
  have hsingle : (∑ t ∈ plant.subperiod n, if t = τ then δ else 0) = δ := by
    rw [Finset.sum_eq_single τ (fun t _ ht ↦ by simp [ht]) (fun h ↦ absurd hτ h)]
    simp
  rw [hsplit, Finset.sum_add_distrib, hsingle]

private lemma sum_subperiod_update_add_ne (plant : HybridPlant T N)
    (f : Fin T → ℝ) {n m : N} (τ : Fin T) (hτ : τ ∈ plant.subperiod n) (hmn : m ≠ n) (δ : ℝ) :
    (∑ t ∈ plant.subperiod m, if t = τ then f t + δ else f t) =
      ∑ t ∈ plant.subperiod m, f t := by
  classical
  have hdisj := plant.subperiod_disjoint hmn
  have hnotin : τ ∉ plant.subperiod m := fun hm ↦ Finset.disjoint_left.mp hdisj hm hτ
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  split_ifs with h
  · exact False.elim (hnotin (h ▸ ht))
  · rfl

private lemma sum_subperiod_swap_hydrogen (plant : HybridPlant T N)
    (f : Fin T → ℝ) (n m : N) (τ t2 : Fin T)
    (hτ : τ ∈ plant.subperiod n) (ht2 : t2 ∈ plant.subperiod n) (hne : t2 ≠ τ) (δ : ℝ) :
    (∑ t ∈ plant.subperiod m,
        if t = τ then f t + δ else if t = t2 then f t - δ else f t) =
      ∑ t ∈ plant.subperiod m, f t := by
  classical
  by_cases hmn : m = n
  · subst hmn
    have hsplit :
        (∑ t ∈ plant.subperiod m,
            if t = τ then f t + δ else if t = t2 then f t - δ else f t) =
          ∑ t ∈ plant.subperiod m,
            (f t + ((if t = τ then δ else 0) - (if t = t2 then δ else 0))) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      split_ifs with h1 h2
      · exact False.elim (hne (h2.symm.trans h1))
      · ring
      · ring
      · ring
    have hs1 : (∑ t ∈ plant.subperiod m, if t = τ then δ else 0) = δ := by
      rw [Finset.sum_eq_single τ (fun t _ ht ↦ by simp [ht]) (fun h ↦ absurd hτ h)]
      simp
    have hs2 : (∑ t ∈ plant.subperiod m, if t = t2 then δ else 0) = δ := by
      rw [Finset.sum_eq_single t2 (fun t _ ht ↦ by simp [ht]) (fun h ↦ absurd ht2 h)]
      simp
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, hs1, hs2, sub_self, add_zero]
  · have hdisj := plant.subperiod_disjoint hmn
    have hnotin1 : τ ∉ plant.subperiod m := fun hm ↦ Finset.disjoint_left.mp hdisj hm hτ
    have hnotin2 : t2 ∉ plant.subperiod m := fun hm ↦ Finset.disjoint_left.mp hdisj hm ht2
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    split_ifs with h1 h2
    · exact False.elim (hnotin1 (h1 ▸ ht))
    · exact False.elim (hnotin2 (h2 ▸ ht))
    · rfl

private lemma profit_swap_hydrogen_shift_power (plant : HybridPlant T N)
    (x : PlantDispatch T) (z : ElectrolyzerModes T) (τ t2 : Fin T) (hne : t2 ≠ τ)
    (δ ε : ℝ) :
    profit plant
        ⟨fun t ↦ if t = t2 then x.gridPower t + ε else x.gridPower t,
          fun t ↦ if t = t2 then x.elecPower t - ε else x.elecPower t,
          fun t ↦ if t = τ then x.hydrogen t + δ else if t = t2 then x.hydrogen t - δ else
            x.hydrogen t⟩ z =
      profit plant x z + ε * plant.powerPrice t2 := by
  classical
  let x1 : PlantDispatch T :=
    ⟨x.gridPower, x.elecPower, fun t ↦ if t = τ then x.hydrogen t + δ else x.hydrogen t⟩
  let x2 : PlantDispatch T :=
    ⟨x1.gridPower, x1.elecPower, fun t ↦ if t = t2 then x1.hydrogen t - δ else x1.hydrogen t⟩
  have h1 : profit plant x1 z = profit plant x z + δ * plant.hydrogenPrice :=
    profit_update_hydrogen plant x z τ δ
  have h2 : profit plant x2 z = profit plant x1 z + (-δ) * plant.hydrogenPrice := by
    simpa [x2, sub_eq_add_neg] using profit_update_hydrogen plant x1 z t2 (-δ)
  have h3 := profit_shift_grid_elec plant x2 z t2 (-ε)
  have hx2_eq :
      (⟨fun t ↦ if t = t2 then x2.gridPower t - -ε else x2.gridPower t,
        fun t ↦ if t = t2 then x2.elecPower t + -ε else x2.elecPower t,
        x2.hydrogen⟩ : PlantDispatch T) =
      ⟨fun t ↦ if t = t2 then x.gridPower t + ε else x.gridPower t,
        fun t ↦ if t = t2 then x.elecPower t - ε else x.elecPower t,
        fun t ↦ if t = τ then x.hydrogen t + δ else if t = t2 then x.hydrogen t - δ else
          x.hydrogen t⟩ := by
    ext t
    · simp only [x2, x1, sub_neg_eq_add]
    · simp only [x2, x1, ← sub_eq_add_neg]
    · simp only [x2, x1]
      split_ifs with h1t h2t
      · exact False.elim (hne (h1t.symm.trans h2t))
      · rfl
      · rfl
      · rfl
  rw [← hx2_eq, h3, h2, h1]
  ring

/-- Shifting electricity dispatch `(f_τ, p_τ, \widetilde{p}_τ)` by `(-δ, +δ, +δ)` at an active
step `z^{\mathrm{on}}_τ = 1` preserves `hypSocFixedModeFeasibleSet` whenever grid export, load
bounds, and the quadratic production bound remain satisfied at `τ`. -/
theorem mem_hypSocFixedModeFeasibleSet_shift_power {plant : HybridPlant T N}
    {curve : QuadraticCurve} {x : PlantDispatch T} {z : ElectrolyzerModes T}
    {onPower : Fin T → ℝ} {τ : Fin T} {δ : ℝ}
    (hx : IsPlantFeasible plant x) (hz : IsModeFeasible plant x z)
    (hsoc : IsHypSocFeasible plant curve x z onPower) (hon : z.on τ = 1)
    (hgrid : 0 ≤ x.gridPower τ - δ) (hmin : plant.minPower ≤ onPower τ + δ)
    (hmax : onPower τ + δ ≤ plant.maxPower)
    (heval : x.hydrogen τ ≤ curve.eval (onPower τ + δ)) :
    (⟨fun t ↦ if t = τ then x.gridPower t - δ else x.gridPower t,
        fun t ↦ if t = τ then x.elecPower t + δ else x.elecPower t, x.hydrogen⟩,
      fun t ↦ if t = τ then onPower t + δ else onPower t) ∈
      hypSocFixedModeFeasibleSet plant curve z := by
  classical
  have hsb0 : z.sb τ = 0 := (hz.off_and_sb_eq_zero_of_on hon).2
  have hx' := isPlantFeasible_iff.mp hx
  have hz' := isModeFeasible_iff.mp hz
  have hsoc' := isHypSocFeasible_iff.mp hsoc
  have helec : x.elecPower τ = onPower τ := by
    have := hsoc'.2.2 τ
    rw [hsb0, mul_zero, add_zero] at this
    exact this
  rw [mem_hypSocFixedModeFeasibleSet_iff]
  refine ⟨isPlantFeasible_iff.mpr ⟨fun t ↦ ?_, fun t ↦ ?_, hx'.2.2.1, hx'.2.2.2⟩,
    isModeFeasible_iff.mpr ⟨hz'.1, fun t ↦ ?_, fun t ↦ ?_, hz'.2.2.2.1, hz'.2.2.2.2.1,
      hz'.2.2.2.2.2⟩,
    isHypSocFeasible_iff.mpr ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩⟩
  · dsimp only
    split_ifs <;> linarith [hx'.1 t]
  · dsimp only
    split_ifs with ht
    · exact ht ▸ hgrid
    · exact hx'.2.1 t
  · dsimp only
    split_ifs with ht
    · subst ht
      rw [helec, hon, hsb0, mul_one, mul_zero, add_zero]
      exact hmax
    · exact hz'.2.1 t
  · dsimp only
    split_ifs with ht
    · subst ht
      rw [helec, hon, hsb0, mul_one, mul_zero, add_zero]
      exact hmin
    · exact hz'.2.2.1 t
  · dsimp only
    split_ifs with ht
    · subst ht
      rw [hon, mul_one]
      simpa [QuadraticCurve.eval_apply] using heval
    · exact hsoc'.1 t
  · dsimp only
    split_ifs with ht
    · subst ht
      rw [hon, mul_one, mul_one]
      exact ⟨hmin, hmax⟩
    · exact hsoc'.2.1 t
  · dsimp only
    split_ifs with ht
    · subst ht
      linarith [hsoc'.2.2 t]
    · exact hsoc'.2.2 t

end Perturbations

/-! ### Exactness at standby and off time steps -/

section StandbyAndOff

variable {T : ℕ} {N : Type*}

/-- If `z^{\mathrm{on}}_t = 0` at a feasible `HYP-SOC` point, then `\widetilde{p}_t = 0`,
`h_t = 0`, and the conic production relaxation holds with equality at `t`. -/
theorem isSocExactAt_of_on_eq_zero {plant : HybridPlant T N} {curve : QuadraticCurve}
    {x : PlantDispatch T} {z : ElectrolyzerModes T} {onPower : Fin T → ℝ} {t : Fin T}
    (hx : IsPlantFeasible plant x) (hsoc : IsHypSocFeasible plant curve x z onPower)
    (hon : z.on t = 0) :
    z.on t = 0 ∧ onPower t = 0 ∧ x.hydrogen t = 0 ∧ IsSocExactAt curve x z onPower t := by
  rw [isPlantFeasible_iff] at hx
  rw [isHypSocFeasible_iff] at hsoc
  have hp : onPower t = 0 := by
    have hb := hsoc.2.1 t
    rw [hon] at hb
    linarith [hb.1, hb.2]
  have hh_le : x.hydrogen t ≤ 0 := by
    have hle := hsoc.1 t
    rw [hp, hon] at hle
    linarith
  have hh : x.hydrogen t = 0 := le_antisymm hh_le (hx.2.2.2 t)
  refine ⟨hon, hp, hh, ?_⟩
  rw [isSocExactAt_iff, hh, hp, hon]
  ring

/-- If `z^{\mathrm{sb}}_t + z^{\mathrm{off}}_t = 1` at a feasible `HYP-SOC` point, then
`z^{\mathrm{on}}_t = 0`, `\widetilde{p}_t = 0`, `h_t = 0`, and the conic production relaxation
is exact at `t`. -/
theorem isSocExactAt_of_sb_add_off_eq_one {plant : HybridPlant T N} {curve : QuadraticCurve}
    {x : PlantDispatch T} {z : ElectrolyzerModes T} {onPower : Fin T → ℝ} {t : Fin T}
    (hx : IsPlantFeasible plant x) (hz : IsModeFeasible plant x z)
    (hsoc : IsHypSocFeasible plant curve x z onPower) (h : z.sb t + z.off t = 1) :
    z.on t = 0 ∧ onPower t = 0 ∧ x.hydrogen t = 0 ∧ IsSocExactAt curve x z onPower t :=
  isSocExactAt_of_on_eq_zero hx hsoc (hz.on_eq_zero_of_sb_add_off h)

/-- Total hydrogen production over any subset `I` equals total hydrogen production over the
active steps `z^{\mathrm{on}}_t = 1` in `I`. -/
theorem sum_filter_on_hydrogen {plant : HybridPlant T N} {curve : QuadraticCurve}
    {x : PlantDispatch T} {z : ElectrolyzerModes T} {onPower : Fin T → ℝ}
    (hx : IsPlantFeasible plant x) (hz : IsModeFeasible plant x z)
    (hsoc : IsHypSocFeasible plant curve x z onPower) (I : Finset (Fin T)) :
    ∑ t ∈ I.filter (fun t ↦ z.on t = 1), x.hydrogen t = ∑ t ∈ I, x.hydrogen t := by
  classical
  have hsub : I.filter (fun t ↦ z.on t = 1) ⊆ I := Finset.filter_subset _ _
  rw [← Finset.sum_sdiff hsub]
  have hzero : ∑ t ∈ I \ I.filter (fun t ↦ z.on t = 1), x.hydrogen t = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_filter] at ht
    have hne1 : z.on t ≠ 1 := fun h1 ↦ ht.2 ⟨ht.1, h1⟩
    have hbin := (isModeFeasible_iff.mp hz).2.2.2.2.2 t
    exact (isSocExactAt_of_on_eq_zero hx hsoc (hbin.1.eq_zero_of_ne_one hne1)).2.2.1
  rw [hzero, zero_add]

end StandbyAndOff

/-! ### Non-binding hydrogen demand implies exactness -/

section NonBindingDemand

variable {T : ℕ} {N : Type*}

/-- Under fixed operational modes, if total hydrogen production in sub-period `n` is strictly
below `plant.maxDemand n` at an optimal `HYP-SOC` point, then the conic relaxation is exact on
`plant.subperiod n`. -/
theorem isSocExactOn_of_demand_lt_fixedMode {plant : HybridPlant T N} {curve : QuadraticCurve}
    {z : ElectrolyzerModes T} {x : PlantDispatch T} {onPower : Fin T → ℝ} {n : N}
    (hopt : IsHypSocOptimalFixedMode plant curve z x onPower)
    (hlt : ∑ t ∈ plant.subperiod n, x.hydrogen t < plant.maxDemand n) :
    IsSocExactOn curve x z onPower (plant.subperiod n) := by
  classical
  rw [isHypSocOptimalFixedMode_iff, mem_hypSocFixedModeFeasibleSet_iff] at hopt
  rcases hopt with ⟨⟨hx, hz, hsoc⟩, hmax⟩
  dsimp only at hx hz hsoc
  rw [isSocExactOn_iff]
  intro τ hτ
  by_contra hnot
  have hbin := (isModeFeasible_iff.mp hz).2.2.2.2.2 τ
  rcases (Optimization.isBinary_iff _).mp hbin.1 with hon0 | _
  · exact hnot (isSocExactAt_of_on_eq_zero hx hsoc hon0).2.2.2
  let rhs : ℝ :=
    curve.quadCoeff * (onPower τ) ^ 2 + curve.linCoeff * onPower τ + curve.constCoeff * z.on τ
  have hle_rhs : x.hydrogen τ ≤ rhs := (isHypSocFeasible_iff.mp hsoc).1 τ
  have hlt_rhs : x.hydrogen τ < rhs :=
    lt_of_le_of_ne hle_rhs fun h ↦ hnot (isSocExactAt_iff.mpr h)
  let ε : ℝ := min (rhs - x.hydrogen τ) (plant.maxDemand n - ∑ t ∈ plant.subperiod n, x.hydrogen t)
  have hε_pos : 0 < ε := lt_min (sub_pos.mpr hlt_rhs) (sub_pos.mpr hlt)
  let x' : PlantDispatch T :=
    ⟨x.gridPower, x.elecPower, fun t ↦ if t = τ then x.hydrogen t + ε else x.hydrogen t⟩
  have hfeas' : (x', onPower) ∈ hypSocFixedModeFeasibleSet plant curve z := by
    rw [mem_hypSocFixedModeFeasibleSet_iff]
    have hx' := isPlantFeasible_iff.mp hx
    have hsoc' := isHypSocFeasible_iff.mp hsoc
    refine ⟨isPlantFeasible_iff.mpr ⟨hx'.1, hx'.2.1, fun m ↦ ?_, fun t ↦ ?_⟩,
      isModeFeasible_iff.mpr (by simpa [x'] using isModeFeasible_iff.mp hz),
      isHypSocFeasible_iff.mpr ⟨fun t ↦ ?_, hsoc'.2.1, hsoc'.2.2⟩⟩
    · by_cases hmn : m = n
      · subst hmn
        rw [sum_subperiod_update_add_eq plant x.hydrogen m τ hτ ε]
        linarith [min_le_right (rhs - x.hydrogen τ)
          (plant.maxDemand m - ∑ t ∈ plant.subperiod m, x.hydrogen t)]
      · rw [sum_subperiod_update_add_ne plant x.hydrogen τ hτ hmn ε]
        exact hx'.2.2.1 m
    · dsimp only [x']
      split_ifs <;> linarith [hx'.2.2.2 t]
    · dsimp only [x']
      split_ifs with ht
      · subst ht
        linarith [min_le_left (rhs - x.hydrogen t)
          (plant.maxDemand n - ∑ u ∈ plant.subperiod n, x.hydrogen u)]
      · exact hsoc'.1 t
  have hprof_le : profit plant x' z ≤ profit plant x z := hmax hfeas'
  have hprof_eq : profit plant x' z = profit plant x z + ε * plant.hydrogenPrice :=
    profit_update_hydrogen plant x z τ ε
  have hinc : 0 < ε * plant.hydrogenPrice := mul_pos hε_pos plant.hydrogenPrice_pos
  linarith

/-- If total hydrogen production in sub-period `n` is strictly below `plant.maxDemand n` at a
global `HYP-SOC` optimum, then the conic relaxation is exact on `plant.subperiod n`. -/
theorem isSocExactOn_of_demand_lt {plant : HybridPlant T N} {curve : QuadraticCurve}
    {x : PlantDispatch T} {onPower : Fin T → ℝ} {z : ElectrolyzerModes T} {n : N}
    (hopt : IsHypSocOptimal plant curve x onPower z)
    (hlt : ∑ t ∈ plant.subperiod n, x.hydrogen t < plant.maxDemand n) :
    IsSocExactOn curve x z onPower (plant.subperiod n) :=
  isSocExactOn_of_demand_lt_fixedMode hopt.to_fixedMode hlt

/-- Global exactness of `HYP-SOC` when hydrogen demand is non-binding in every sub-period. -/
theorem isSocExact_of_forall_demand_lt {plant : HybridPlant T N} {curve : QuadraticCurve}
    {x : PlantDispatch T} {onPower : Fin T → ℝ} {z : ElectrolyzerModes T}
    (hopt : IsHypSocOptimal plant curve x onPower z)
    (hlt : ∀ n : N, ∑ t ∈ plant.subperiod n, x.hydrogen t < plant.maxDemand n) :
    IsSocExact curve x z onPower := by
  rw [isSocExact_iff]
  intro t
  obtain ⟨n, hn⟩ := plant.subperiod_cover t
  exact (isSocExactOn_iff.mp (isSocExactOn_of_demand_lt hopt (hlt n))) t hn

end NonBindingDemand

/-! ### Exactness under strictly positive electricity prices -/

section PositivePrices

variable {T : ℕ} {N : Type*}

/-- Pointwise positive-price exactness (fixed-mode): at an optimal `HYP-SOC` point with
`0 < plant.powerPrice τ`, if `z^{\mathrm{on}}_τ = 1` implies `plant.minPower < onPower τ`, then
the conic relaxation is exact at `τ`. -/
theorem isSocExactAt_of_pos_price_of_minPower_lt_fixedMode {plant : HybridPlant T N}
    {curve : QuadraticCurve} {z : ElectrolyzerModes T} {x : PlantDispatch T}
    {onPower : Fin T → ℝ} {τ : Fin T}
    (hopt : IsHypSocOptimalFixedMode plant curve z x onPower)
    (hprice : 0 < plant.powerPrice τ)
    (hmin : z.on τ = 1 → plant.minPower < onPower τ) :
    IsSocExactAt curve x z onPower τ := by
  classical
  rw [isHypSocOptimalFixedMode_iff, mem_hypSocFixedModeFeasibleSet_iff] at hopt
  rcases hopt with ⟨⟨hx, hz, hsoc⟩, hmax⟩
  dsimp only at hx hz hsoc
  by_contra hnot
  have hbin := (isModeFeasible_iff.mp hz).2.2.2.2.2 τ
  rcases (Optimization.isBinary_iff _).mp hbin.1 with hon0 | hon1
  · exact hnot (isSocExactAt_of_on_eq_zero hx hsoc hon0).2.2.2
  have hlt_min : plant.minPower < onPower τ := hmin hon1
  have hle_eval : x.hydrogen τ ≤ curve.eval (onPower τ) := by
    have := (isHypSocFeasible_iff.mp hsoc).1 τ
    simpa [QuadraticCurve.eval_apply, hon1] using this
  have hlt_eval : x.hydrogen τ < curve.eval (onPower τ) := by
    refine lt_of_le_of_ne hle_eval fun h ↦ hnot ?_
    rw [isSocExactAt_iff, h, QuadraticCurve.eval_apply, hon1, mul_one]
  obtain ⟨δ, hδ_pos, hδ_le⟩ :=
    quadraticCurve_exists_pos_eval_sub_le curve (onPower τ) (sub_pos.mpr hlt_eval)
  let ε : ℝ := min δ (onPower τ - plant.minPower)
  have hε_pos : 0 < ε := lt_min hδ_pos (sub_pos.mpr hlt_min)
  have hbounds := (isHypSocFeasible_iff.mp hsoc).2.1 τ
  rw [hon1, mul_one, mul_one] at hbounds
  have hmin_le : plant.minPower ≤ onPower τ + (-ε) := by
    linarith [min_le_right δ (onPower τ - plant.minPower)]
  have hmax_le : onPower τ + (-ε) ≤ plant.maxPower := by linarith [hbounds.2]
  have hgrid : 0 ≤ x.gridPower τ - (-ε) := by
    linarith [(isPlantFeasible_iff.mp hx).2.1 τ]
  have heval_ge : x.hydrogen τ ≤ curve.eval (onPower τ + (-ε)) := by
    rw [← sub_eq_add_neg]
    linarith [hδ_le ε hε_pos.le (min_le_left _ _)]
  have hfeas' :=
    mem_hypSocFixedModeFeasibleSet_shift_power hx hz hsoc hon1 hgrid hmin_le hmax_le heval_ge
  have hprof_le : profit plant
      ⟨fun t ↦ if t = τ then x.gridPower t - -ε else x.gridPower t,
        fun t ↦ if t = τ then x.elecPower t + -ε else x.elecPower t, x.hydrogen⟩ z ≤
      profit plant x z := hmax hfeas'
  have hprof_eq := profit_shift_grid_elec plant x z τ (-ε)
  have hinc : 0 < ε * plant.powerPrice τ := mul_pos hε_pos hprice
  linarith

/-- Pointwise positive-price exactness at a global `HYP-SOC` optimum. -/
theorem isSocExactAt_of_pos_price_of_minPower_lt {plant : HybridPlant T N}
    {curve : QuadraticCurve} {x : PlantDispatch T} {onPower : Fin T → ℝ}
    {z : ElectrolyzerModes T} {τ : Fin T}
    (hopt : IsHypSocOptimal plant curve x onPower z)
    (hprice : 0 < plant.powerPrice τ)
    (hmin : z.on τ = 1 → plant.minPower < onPower τ) :
    IsSocExactAt curve x z onPower τ :=
  isSocExactAt_of_pos_price_of_minPower_lt_fixedMode hopt.to_fixedMode hprice hmin

/-- Sub-period hydrogen-shifting optimality principle: if `τ` and `t2 ≠ τ` belong to
`plant.subperiod n` and `t2` is an active positive-price step operating strictly above
`plant.minPower` with `0 < x.hydrogen t2` under a strictly monotone curve on
`[P^{\mathrm{min}}, P^{\mathrm{max}}]`, then the conic relaxation must be exact at `τ`. -/
theorem isSocExactAt_of_exists_pos_price_interior_fixedMode {plant : HybridPlant T N}
    {curve : QuadraticCurve} {z : ElectrolyzerModes T} {x : PlantDispatch T}
    {onPower : Fin T → ℝ} {n : N} {τ t2 : Fin T}
    (hopt : IsHypSocOptimalFixedMode plant curve z x onPower)
    (hmono : StrictMonoOn curve.eval (Set.Icc plant.minPower plant.maxPower))
    (hτ : τ ∈ plant.subperiod n) (ht2 : t2 ∈ plant.subperiod n) (hne : t2 ≠ τ)
    (hprice : 0 < plant.powerPrice t2) (hon2 : z.on t2 = 1)
    (hmin2 : plant.minPower < onPower t2) (hpos2 : 0 < x.hydrogen t2) :
    IsSocExactAt curve x z onPower τ := by
  classical
  by_contra hinexact
  have hopt' := hopt
  rw [isHypSocOptimalFixedMode_iff, mem_hypSocFixedModeFeasibleSet_iff] at hopt'
  rcases hopt' with ⟨⟨hx, hz, hsoc⟩, hmax⟩
  dsimp only at hx hz hsoc
  have hle_eval2 : x.hydrogen t2 ≤ curve.eval (onPower t2) := by
    have := (isHypSocFeasible_iff.mp hsoc).1 t2
    simpa [QuadraticCurve.eval_apply, hon2] using this
  rcases lt_or_eq_of_le hle_eval2 with hlt_eval2 | heq_eval2
  · have hex := isSocExactAt_of_pos_price_of_minPower_lt_fixedMode hopt hprice (fun _ ↦ hmin2)
    rw [isSocExactAt_iff, hon2, mul_one] at hex
    simp only [QuadraticCurve.eval_apply] at hlt_eval2
    linarith
  have hon_τ : z.on τ = 1 := by
    have hbin := (isModeFeasible_iff.mp hz).2.2.2.2.2 τ
    rcases (Optimization.isBinary_iff _).mp hbin.1 with hon0 | hon1
    · exact False.elim (hinexact (isSocExactAt_of_on_eq_zero hx hsoc hon0).2.2.2)
    · exact hon1
  have hlt_eval_τ : x.hydrogen τ < curve.eval (onPower τ) := by
    have hle := (isHypSocFeasible_iff.mp hsoc).1 τ
    rw [hon_τ, mul_one, ← QuadraticCurve.eval_apply] at hle
    refine lt_of_le_of_ne hle fun h ↦ hinexact ?_
    rw [isSocExactAt_iff, hon_τ, mul_one, ← QuadraticCurve.eval_apply]
    exact h
  let η : ℝ := min (x.hydrogen t2) (curve.eval (onPower τ) - x.hydrogen τ)
  have hη_pos : 0 < η := lt_min hpos2 (sub_pos.mpr hlt_eval_τ)
  obtain ⟨δ, hδ_pos, hδ_le⟩ := quadraticCurve_exists_pos_eval_sub_le curve (onPower t2) hη_pos
  let ε : ℝ := min δ (onPower t2 - plant.minPower)
  have hε_pos : 0 < ε := lt_min hδ_pos (sub_pos.mpr hmin2)
  let p2' : ℝ := onPower t2 - ε
  have hp2'_min : plant.minPower ≤ p2' := by
    dsimp only [p2', ε]
    linarith [min_le_right δ (onPower t2 - plant.minPower)]
  have hp2'_lt : p2' < onPower t2 := sub_lt_self _ hε_pos
  have hp2_bounds := (isHypSocFeasible_iff.mp hsoc).2.1 t2
  rw [hon2, mul_one, mul_one] at hp2_bounds
  have hp2'_mem : p2' ∈ Set.Icc plant.minPower plant.maxPower :=
    ⟨hp2'_min, hp2'_lt.le.trans hp2_bounds.2⟩
  let shift : ℝ := curve.eval (onPower t2) - curve.eval p2'
  have hshift_pos : 0 < shift := sub_pos.mpr (hmono hp2'_mem hp2_bounds hp2'_lt)
  have hshift_le_η : shift ≤ η := hδ_le ε hε_pos.le (min_le_left _ _)
  have hshift_le_h2 : shift ≤ x.hydrogen t2 := hshift_le_η.trans (min_le_left _ _)
  have hshift_le_gap : shift ≤ curve.eval (onPower τ) - x.hydrogen τ :=
    hshift_le_η.trans (min_le_right _ _)
  have hsb2 : z.sb t2 = 0 := (hz.off_and_sb_eq_zero_of_on hon2).2
  let onPower' : Fin T → ℝ := fun t ↦ if t = t2 then p2' else onPower t
  let x' : PlantDispatch T :=
    ⟨fun t ↦ if t = t2 then x.gridPower t + ε else x.gridPower t,
      fun t ↦ if t = t2 then x.elecPower t - ε else x.elecPower t,
      fun t ↦ if t = τ then x.hydrogen t + shift else if t = t2 then x.hydrogen t - shift else
        x.hydrogen t⟩
  have hfeas' : (x', onPower') ∈ hypSocFixedModeFeasibleSet plant curve z := by
    rw [mem_hypSocFixedModeFeasibleSet_iff]
    have hx' := isPlantFeasible_iff.mp hx
    have hz' := isModeFeasible_iff.mp hz
    have hsoc' := isHypSocFeasible_iff.mp hsoc
    refine ⟨isPlantFeasible_iff.mpr ⟨fun t ↦ ?_, fun t ↦ ?_, fun m ↦ ?_, fun t ↦ ?_⟩,
      isModeFeasible_iff.mpr ⟨hz'.1, fun t ↦ ?_, fun t ↦ ?_, hz'.2.2.2.1, hz'.2.2.2.2.1,
        hz'.2.2.2.2.2⟩,
      isHypSocFeasible_iff.mpr ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩⟩
    · dsimp only [x']; split_ifs <;> linarith [hx'.1 t]
    · dsimp only [x']; split_ifs <;> linarith [hx'.2.1 t]
    · dsimp only [x']
      rw [sum_subperiod_swap_hydrogen plant x.hydrogen n m τ t2 hτ ht2 hne shift]
      exact hx'.2.2.1 m
    · dsimp only [x']
      split_ifs with ht1 ht2_eq
      · linarith [hx'.2.2.2 t]
      · subst ht2_eq; linarith
      · exact hx'.2.2.2 t
    · dsimp only [x']; split_ifs <;> linarith [hz'.2.1 t]
    · dsimp only [x']
      split_ifs with ht
      · subst ht
        have helec : x.elecPower t = onPower t := by
          have := hsoc'.2.2 t; rwa [hsb2, mul_zero, add_zero] at this
        rw [helec, hon2, hsb2, mul_one, mul_zero, add_zero]
        exact hp2'_min
      · exact hz'.2.2.1 t
    · dsimp only [x', onPower']
      by_cases ht1 : t = τ
      · subst ht1
        have ht2_ne : t ≠ t2 := fun h ↦ hne h.symm
        simp only [↓reduceIte, ht2_ne, hon_τ, mul_one]
        have : x.hydrogen t + shift ≤ curve.eval (onPower t) := by linarith
        simpa [QuadraticCurve.eval_apply] using this
      · by_cases ht2_eq : t = t2
        · subst ht2_eq
          simp only [ht1, ↓reduceIte, hon2, mul_one]
          have : x.hydrogen t - shift = curve.eval p2' := by dsimp [shift]; linarith [heq_eval2]
          rw [this, QuadraticCurve.eval_apply]
        · simp only [ht1, ht2_eq, ↓reduceIte]
          exact hsoc'.1 t
    · dsimp only [onPower']
      split_ifs with ht
      · subst ht; rw [hon2, mul_one, mul_one]; exact hp2'_mem
      · exact hsoc'.2.1 t
    · dsimp only [x', onPower']
      split_ifs with ht
      · subst ht; dsimp only [p2']; linarith [hsoc'.2.2 t]
      · exact hsoc'.2.2 t
  have hprof_le : profit plant x' z ≤ profit plant x z := hmax hfeas'
  have hprof_eq := profit_swap_hydrogen_shift_power plant x z τ t2 hne shift ε
  have hinc : 0 < ε * plant.powerPrice t2 := mul_pos hε_pos hprice
  linarith

/-- If electricity prices are strictly positive on `plant.subperiod n` and every active step
satisfies `plant.minPower < onPower t`, then the conic production relaxation is exact on
`plant.subperiod n` under fixed operational modes. -/
theorem isSocExactOn_of_pos_price_of_minPower_lt_fixedMode {plant : HybridPlant T N}
    {curve : QuadraticCurve} {z : ElectrolyzerModes T} {x : PlantDispatch T}
    {onPower : Fin T → ℝ} {n : N}
    (hopt : IsHypSocOptimalFixedMode plant curve z x onPower)
    (hprice : ∀ t ∈ plant.subperiod n, 0 < plant.powerPrice t)
    (hmin : ∀ t ∈ plant.subperiod n, z.on t = 1 → plant.minPower < onPower t) :
    IsSocExactOn curve x z onPower (plant.subperiod n) := by
  rw [isSocExactOn_iff]
  intro t ht
  exact isSocExactAt_of_pos_price_of_minPower_lt_fixedMode hopt (hprice t ht) (hmin t ht)

/-- If electricity prices are strictly positive on `plant.subperiod n` and every active step
satisfies `plant.minPower < onPower t`, then the conic production relaxation is exact on
`plant.subperiod n` at a global `HYP-SOC` optimum. -/
theorem isSocExactOn_of_pos_price_of_minPower_lt {plant : HybridPlant T N}
    {curve : QuadraticCurve} {x : PlantDispatch T} {onPower : Fin T → ℝ}
    {z : ElectrolyzerModes T} {n : N}
    (hopt : IsHypSocOptimal plant curve x onPower z)
    (hprice : ∀ t ∈ plant.subperiod n, 0 < plant.powerPrice t)
    (hmin : ∀ t ∈ plant.subperiod n, z.on t = 1 → plant.minPower < onPower t) :
    IsSocExactOn curve x z onPower (plant.subperiod n) :=
  isSocExactOn_of_pos_price_of_minPower_lt_fixedMode hopt.to_fixedMode hprice hmin

/-- When demand is binding on `subperiod n`, electricity prices are strictly positive,
`curve.eval` is strictly monotone on `[P^{\mathrm{min}}, P^{\mathrm{max}}]` with
`0 ≤ curve.eval P^{\mathrm{min}}`, and active steps at `P^{\mathrm{min}}` jointly produce at most
`maxDemand n`, the conic production relaxation is exact on `plant.subperiod n` (fixed-mode). -/
theorem isSocExactOn_of_demand_eq_of_pos_price_of_minLoad_le_fixedMode {plant : HybridPlant T N}
    {curve : QuadraticCurve} {z : ElectrolyzerModes T} {x : PlantDispatch T}
    {onPower : Fin T → ℝ} {n : N}
    (hopt : IsHypSocOptimalFixedMode plant curve z x onPower)
    (hdem : ∑ t ∈ plant.subperiod n, x.hydrogen t = plant.maxDemand n)
    (hprice : ∀ t ∈ plant.subperiod n, 0 < plant.powerPrice t)
    (hmono : StrictMonoOn curve.eval (Set.Icc plant.minPower plant.maxPower))
    (hmin_nn : 0 ≤ curve.eval plant.minPower)
    (hsuff :
      ∑ _t ∈ (plant.subperiod n).filter (fun t ↦ z.on t = 1), curve.eval plant.minPower ≤
        plant.maxDemand n) :
    IsSocExactOn curve x z onPower (plant.subperiod n) := by
  classical
  have hopt' := hopt
  rw [isHypSocOptimalFixedMode_iff, mem_hypSocFixedModeFeasibleSet_iff] at hopt'
  rcases hopt' with ⟨⟨hx, hz, hsoc⟩, _⟩
  dsimp only at hx hz hsoc
  rw [isSocExactOn_iff]
  intro τ hτ
  by_contra hinexact
  have hon_τ : z.on τ = 1 := by
    have hbin := (isModeFeasible_iff.mp hz).2.2.2.2.2 τ
    rcases (Optimization.isBinary_iff _).mp hbin.1 with hon0 | hon1
    · exact False.elim (hinexact (isSocExactAt_of_on_eq_zero hx hsoc hon0).2.2.2)
    · exact hon1
  have hbounds_τ := (isHypSocFeasible_iff.mp hsoc).2.1 τ
  rw [hon_τ, mul_one, mul_one] at hbounds_τ
  rcases lt_or_eq_of_le hbounds_τ.1 with hlt_min | heq_min
  · exact hinexact (isSocExactAt_of_pos_price_of_minPower_lt_fixedMode hopt (hprice τ hτ)
      (fun _ ↦ hlt_min))
  have hh_lt_min : x.hydrogen τ < curve.eval plant.minPower := by
    have hle := (isHypSocFeasible_iff.mp hsoc).1 τ
    rw [hon_τ, mul_one, ← heq_min, ← QuadraticCurve.eval_apply] at hle
    refine lt_of_le_of_ne hle fun h ↦ hinexact ?_
    rw [isSocExactAt_iff, hon_τ, mul_one, ← heq_min, ← QuadraticCurve.eval_apply]
    exact h
  let I_on := (plant.subperiod n).filter (fun t ↦ z.on t = 1)
  have hsum_on := sum_filter_on_hydrogen hx hz hsoc (plant.subperiod n)
  have hsum_le : ∑ _t ∈ I_on, curve.eval plant.minPower ≤ ∑ t ∈ I_on, x.hydrogen t := by
    rw [hsum_on, hdem]; exact hsuff
  have hτ_on : τ ∈ I_on := Finset.mem_filter.mpr ⟨hτ, hon_τ⟩
  have hex_gt : ∃ t2 ∈ I_on, curve.eval plant.minPower < x.hydrogen t2 := by
    by_contra hnone
    push Not at hnone
    have hlt_sum : ∑ t ∈ I_on, x.hydrogen t < ∑ _t ∈ I_on, curve.eval plant.minPower :=
      Finset.sum_lt_sum hnone ⟨τ, hτ_on, hh_lt_min⟩
    linarith
  obtain ⟨t2, ht2_on, ht2_gt⟩ := hex_gt
  have ht2_mem := Finset.mem_filter.mp ht2_on
  have hne : t2 ≠ τ := fun h ↦ by subst h; linarith
  have hbounds2 := (isHypSocFeasible_iff.mp hsoc).2.1 t2
  rw [ht2_mem.2, mul_one, mul_one] at hbounds2
  have heval2_gt : curve.eval plant.minPower < curve.eval (onPower t2) := by
    have hle2 := (isHypSocFeasible_iff.mp hsoc).1 t2
    rw [ht2_mem.2, mul_one] at hle2
    exact lt_of_lt_of_le ht2_gt (by simpa [QuadraticCurve.eval_apply] using hle2)
  have hmin_lt2 : plant.minPower < onPower t2 :=
    lt_of_le_of_ne hbounds2.1 fun h ↦ by rw [← h] at heval2_gt; exact lt_irrefl _ heval2_gt
  exact hinexact (isSocExactAt_of_exists_pos_price_interior_fixedMode hopt hmono hτ ht2_mem.1 hne
    (hprice t2 ht2_mem.1) ht2_mem.2 hmin_lt2 (lt_of_le_of_lt hmin_nn ht2_gt))

/-- Global `IsHypSocOptimal` version of the sufficient-demand exactness theorem under strictly
positive electricity prices. -/
theorem isSocExactOn_of_demand_eq_of_pos_price_of_minLoad_le {plant : HybridPlant T N}
    {curve : QuadraticCurve} {x : PlantDispatch T} {onPower : Fin T → ℝ}
    {z : ElectrolyzerModes T} {n : N}
    (hopt : IsHypSocOptimal plant curve x onPower z)
    (hdem : ∑ t ∈ plant.subperiod n, x.hydrogen t = plant.maxDemand n)
    (hprice : ∀ t ∈ plant.subperiod n, 0 < plant.powerPrice t)
    (hmono : StrictMonoOn curve.eval (Set.Icc plant.minPower plant.maxPower))
    (hmin_nn : 0 ≤ curve.eval plant.minPower)
    (hsuff :
      ∑ _t ∈ (plant.subperiod n).filter (fun t ↦ z.on t = 1), curve.eval plant.minPower ≤
        plant.maxDemand n) :
    IsSocExactOn curve x z onPower (plant.subperiod n) :=
  isSocExactOn_of_demand_eq_of_pos_price_of_minLoad_le_fixedMode hopt.to_fixedMode hdem hprice
    hmono hmin_nn hsuff

/-- Mode-independent sufficient-demand exactness under strictly positive electricity prices: if
`|(plant.subperiod n)| * curve.eval P^{\mathrm{min}} ≤ plant.maxDemand n`, then the conic
relaxation is exact on `plant.subperiod n` at any global `HYP-SOC` optimum with binding demand. -/
theorem isSocExactOn_of_demand_eq_of_pos_price_of_card_minLoad_le {plant : HybridPlant T N}
    {curve : QuadraticCurve} {x : PlantDispatch T} {onPower : Fin T → ℝ}
    {z : ElectrolyzerModes T} {n : N}
    (hopt : IsHypSocOptimal plant curve x onPower z)
    (hdem : ∑ t ∈ plant.subperiod n, x.hydrogen t = plant.maxDemand n)
    (hprice : ∀ t ∈ plant.subperiod n, 0 < plant.powerPrice t)
    (hmono : StrictMonoOn curve.eval (Set.Icc plant.minPower plant.maxPower))
    (hmin_nn : 0 ≤ curve.eval plant.minPower)
    (hsuff : ((plant.subperiod n).card : ℝ) * curve.eval plant.minPower ≤ plant.maxDemand n) :
    IsSocExactOn curve x z onPower (plant.subperiod n) := by
  classical
  refine isSocExactOn_of_demand_eq_of_pos_price_of_minLoad_le hopt hdem hprice hmono hmin_nn ?_
  have hcard :
      (((plant.subperiod n).filter (fun t ↦ z.on t = 1)).card : ℝ) ≤
        ((plant.subperiod n).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
  have hmul := mul_le_mul_of_nonneg_right hcard hmin_nn
  rw [Finset.sum_const, nsmul_eq_mul]
  exact hmul.trans hsuff

end PositivePrices

end Papers.arxiv_2306_10951
