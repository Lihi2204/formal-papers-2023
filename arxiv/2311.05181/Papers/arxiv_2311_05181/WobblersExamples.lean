module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Dykhovychnyi, Alexander
   Panchenko, "Energy-efficient flocking with nonlinear navigational feedback",
   arXiv:2311.05181, https://arxiv.org/abs/2311.05181, DOI:
   https://doi.org/10.1007/s11071-024-10527-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05181.Wobblers
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Wobbler Examples, Dimension Sharpness, and Linear Periodic Wobblers

Formalizes the concrete nonlinear profiles (Example 1), dimension-4 sharpness of Theorem 2, and
Section 4.2 linear existence with Example 2
(`\label{wob:eq:lin-wob}`–`\label{wob:eq:linear-periodic}`) from Dykhovychnyi and Panchenko
(`arXiv:2311.05181`) under standard Lean axioms.

## Main declarations

- **Dimension `d = 4` sharpness**: `exists_isWobbler_dim_four` (sharpness of `d ≤ 3` in
  `\label{wob:thm:non-existence}`).
- **Example 1 profiles**: `hasWobblerEliminationCond_rpow`, `hasWobblerEliminationCond_exp`,
  `hasWobblerEliminationCond_log_add_one`.
- **Linear existence and Example 2**: `posAlignmentForce_linear`, `linearWobblerFreq`,
  `linearWobblerCoeffA`, `linearWobblerCoeffB`, `linearWobblerDisp`, `linearWobblerVel`,
  `linearWobblerDisp_solves_ivp`,
  `norm_linearWobblerDisp_le`, `norm_linearWobblerVel_le`, `linearWobbler_isWobbler`
  (`04_wobblers.tex:364-395`), `exists_linearNonzeroQuasiEquilibriumWobbler`,
  `norm_linearPeriodicWobbler_le`, `linearPeriodicWobbler_isWobbler`, and
  `exists_linearPeriodicWobbler`.

## Formalization notes

- Equation: `-m⁻¹ sin(μ t₀) f⁰` is a typographical slip for
  `-α⁻¹ sin(μ t₀) f⁰`; `linearWobblerCoeffB` uses `P.α⁻¹`.
- General linear quasi-equilibrium wobblers (`linearWobbler_isWobbler`, `04_wobblers.tex:364-395`)
  require `f⁰ ≠ 0 ∨ w₀ ≠ 0` so that `wStar` does not vanish identically on open intervals.
- `exists_isWobbler_dim_four` constructs an explicit 3-agent circular wobbler in `ℝ^4` showing that
  Theorem 2 relies on the physical dimension `d ∈ {2, 3}`.
-/

namespace Papers.arxiv_2311_05181

open Filter Topology

public section

/-! ### 1. Sharpness of `d ≤ 3` in Theorem 2 -/

private lemma hasWobblerEliminationCond_of_pos_derivs {h h' h'' : ℝ → ℝ} {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (hd1 : ∀ s > 0, HasDerivAt h (h' s) s) (hd2 : ∀ s > 0, HasDerivAt h' (h'' s) s)
    (hm1 : StrictMonoOn h (Set.Ioi r₀)) (hm2 : StrictMonoOn (fun s ↦ s * h' s) (Set.Ioi r₀))
    (hm3 : StrictMonoOn (fun s ↦ s * (h' s) ^ 2 / (3 * h' s + s * h'' s)) (Set.Ioi r₀)) :
    HasWobblerEliminationCond h r₀ := by
  have hderiv1 : ∀ s > 0, deriv h s = h' s := fun s hs ↦ (hd1 s hs).deriv
  have hd_h' : ∀ s > 0, HasDerivAt (deriv h) (h'' s) s := fun s hs ↦
    (hd2 s hs).congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hs) hderiv1)
  have hd_sh' : ∀ s > 0, deriv (fun u ↦ u * deriv h u) s = h' s + s * h'' s := fun s hs ↦ by
    rw [← hderiv1 s hs]; simpa [one_mul] using ((hasDerivAt_id s).fun_mul (hd_h' s hs)).deriv
  rw [hasWobblerEliminationCond_iff]
  refine ⟨hr₀, fun s hs ↦ (hd1 s (lt_of_le_of_lt hr₀ hs)).differentiableAt.differentiableWithinAt,
    fun s hs ↦ (hd_h' s (lt_of_le_of_lt hr₀ hs)).differentiableAt.differentiableWithinAt, hm1,
    hm2.congr (fun s hs ↦ by rw [hderiv1 s (lt_of_le_of_lt hr₀ hs)]), hm3.congr fun s hs ↦ ?_⟩
  rw [hderiv1 s (lt_of_le_of_lt hr₀ hs), hd_sh' s (lt_of_le_of_lt hr₀ hs)]
  dsimp only; congr 1; ring

private noncomputable def wBump2 (s : ℝ) : ℝ :=
  if s ≤ 0 then 1 else if 2 ≤ s then 0 else 1 - 3 * (s / 2) ^ 2 + 2 * (s / 2) ^ 3

private lemma wBump2_spec :
    (∀ s, 0 ≤ wBump2 s) ∧ (∀ s, wBump2 s ≤ 1) ∧ AntitoneOn wBump2 (Set.Ici 0) ∧
    ContDiff ℝ 1 wBump2 ∧ (∀ s ≥ 2, wBump2 s = 0) ∧ 0 < wBump2 (Real.sqrt 3) := by
  let p : ℝ → ℝ := fun s ↦ 1 - 3 * (s / 2) ^ 2 + 2 * (s / 2) ^ 3
  let q : ℝ → ℝ := fun s ↦ (3 / 4) * max 0 (min s 2) * (max 0 (min s 2) - 2)
  have hp_d : ∀ s, HasDerivAt p ((3 / 4) * s * (s - 2)) s := fun s ↦ by
    have hid := (hasDerivAt_id' s).div_const (2 : ℝ)
    convert ((hasDerivAt_const s (1 : ℝ)).fun_sub ((hid.fun_pow 2).const_mul (3 : ℝ))).fun_add
      ((hid.fun_pow 3).const_mul (2 : ℝ)) using 1; ring
  have hd_all : ∀ s, HasDerivAt wBump2 (q s) s := fun s ↦ by
    rcases lt_trichotomy s 0 with hs0 | rfl | hs_pos
    · rw [show q s = 0 by simp [q, max_eq_left (le_trans (min_le_left s 2) hs0.le)]]
      exact (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iio_mem_nhds hs0) fun u (hu : u < 0) ↦ by simp [wBump2, hu.le])
    · rw [show q 0 = 0 by simp [q], ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
      refine HasDerivWithinAt.union
        (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).hasDerivWithinAt).congr
          (fun u (hu : u ≤ 0) ↦ by simp [wBump2, hu]) (by simp [wBump2])) ?_
      have hp0 : HasDerivWithinAt p 0 (Set.Ici 0) 0 := by
        simpa using (hp_d 0).hasDerivWithinAt (s := Set.Ici 0)
      refine hp0.congr_of_eventuallyEq ?_ (by simp [wBump2, p])
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 2)),
        self_mem_nhdsWithin] with u (hu2 : u < 2) (hu0 : 0 ≤ u)
      rcases eq_or_lt_of_le hu0 with rfl | hpos <;> simp [wBump2, p, *, not_le.mpr]
    · rcases lt_trichotomy s 2 with hs2 | rfl | hs_gt2
      · rw [show q s = (3 / 4) * s * (s - 2) by
          simp [q, min_eq_left hs2.le, max_eq_right hs_pos.le]]
        refine (hp_d s).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hs_pos hs2] with u ⟨hu0, hu2⟩
        simp [wBump2, p, not_le.mpr hu0, not_le.mpr hu2]
      · rw [show q 2 = 0 by simp [q], ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (2 : ℝ))]
        refine HasDerivWithinAt.union ?_
          (((hasDerivAt_const (2 : ℝ) (0 : ℝ)).hasDerivWithinAt).congr
            (fun u (hu : 2 ≤ u) ↦ by simp [wBump2, not_le.mpr (by linarith : 0 < u), hu])
            (by norm_num [wBump2]))
        have hp2 : HasDerivWithinAt p 0 (Set.Iic 2) 2 := by
          simpa using (hp_d 2).hasDerivWithinAt (s := Set.Iic 2)
        refine hp2.congr_of_eventuallyEq ?_ (by norm_num [wBump2, p])
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 2)),
          self_mem_nhdsWithin] with u (hu0 : 0 < u) (hu2 : u ≤ 2)
        rcases eq_or_lt_of_le hu2 with rfl | hlt2
        · norm_num [wBump2, p]
        · simp [wBump2, p, not_le.mpr hu0, not_le.mpr hlt2]
      · have hm : max 0 (min s 2) = 2 := by simp [min_eq_right hs_gt2.le]
        rw [show q s = 0 by simp [q, hm]]
        refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hs_gt2] with u (hu2 : 2 < u)
        simp [wBump2, not_le.mpr (by linarith : 0 < u), hu2.le]
  have hdiff : Differentiable ℝ wBump2 := fun s ↦ (hd_all s).differentiableAt
  have hderiv_eq : deriv wBump2 = q := funext fun s ↦ (hd_all s).deriv
  have hm_cont : Continuous fun s : ℝ ↦ max 0 (min s 2) :=
    continuous_const.max (continuous_id.min continuous_const)
  have hq_cont : Continuous q := (continuous_const.mul hm_cont).mul (hm_cont.sub continuous_const)
  have hq_nonpos : ∀ s, deriv wBump2 s ≤ 0 := fun s ↦ by
    rw [hderiv_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (le_max_left 0 _))
      (sub_nonpos.mpr (max_le (by norm_num) (min_le_right s 2)))
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_lt2 : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  refine ⟨fun s ↦ ?_, fun s ↦ ?_,
    (antitone_of_deriv_nonpos hdiff hq_nonpos).antitoneOn (Set.Ici 0),
    contDiff_one_iff_deriv.mpr ⟨hdiff, hderiv_eq ▸ hq_cont⟩,
    fun s hs ↦ by simp [wBump2, not_le.mpr (by linarith : 0 < s), hs], ?_⟩
  · dsimp only [wBump2]; split_ifs with h1 h2 <;> try norm_num
    rw [show 1 - 3 * (s / 2) ^ 2 + 2 * (s / 2) ^ 3 = (1 - s / 2) ^ 2 * (1 + s) by ring]
    exact mul_nonneg (sq_nonneg _) (by linarith)
  · dsimp only [wBump2]; split_ifs with h1 h2 <;> try norm_num
    have hnn : 0 ≤ (s / 2) ^ 2 * (3 - s) := mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith [show 1 - (1 - 3 * (s / 2) ^ 2 + 2 * (s / 2) ^ 3) = (s / 2) ^ 2 * (3 - s) by ring]
  · simp only [wBump2, not_le.mpr hs3_pos, not_le.mpr hs3_lt2, ite_false]
    rw [show 1 - 3 * (Real.sqrt 3 / 2) ^ 2 + 2 * (Real.sqrt 3 / 2) ^ 3 =
      (1 - Real.sqrt 3 / 2) ^ 2 * (1 + Real.sqrt 3) by ring]
    exact mul_pos (sq_pos_of_pos (by linarith)) (by linarith)

private noncomputable def vec4 (a b c d_ : ℝ) : AgentVec 4 :=
  a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 +
    c • EuclideanSpace.single 2 1 + d_ • EuclideanSpace.single 3 1

private lemma norm_sq_vec4 (a b c d_ : ℝ) :
    ‖vec4 a b c d_‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + d_ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [vec4]

/-- Sharpness of `d ≤ 3` in Theorem 2: in dimension `d = 4` with
`N = 3` agents, there exist genuine `FlockingParams` with `α > 0`, `β > 0`, `C^1` generating
functions, and `HasWobblerEliminationCond (hGen P) P.r0` admitting an explicit circular-translation
wobbler. -/
theorem exists_isWobbler_dim_four :
    ∃ (P : FlockingParams) (X₀ : AgentConfig 3 4) (xStar wStar : ℝ → AgentVec 4),
      0 < P.α ∧ 0 < P.β ∧ HasSmoothGeneratingFuncs P ∧
      HasWobblerEliminationCond (hGen P) P.r0 ∧ IsWobbler P 0 X₀ xStar wStar := by
  obtain ⟨hw_nn, hw_le1, hw_anti, hw_c1, hw_supp, hw_s3⟩ := wBump2_spec
  let P : FlockingParams :=
    { M := 1, hM := zero_lt_one, A := 1 / (3 * wBump2 (Real.sqrt 3)), hA := by positivity,
      rC := 2, hrC := by norm_num, wC := wBump2, hwC_nonneg := fun s _ ↦ hw_nn s,
      hwC_le_one := fun s _ ↦ hw_le1 s, hwC_anti := hw_anti, hwC_c1 := hw_c1, hwC_supp := hw_supp,
      B := 1, hB := zero_lt_one, rD := 2, hrD := by norm_num, wD := wBump2,
      hwD_nonneg := fun s _ ↦ hw_nn s, hwD_le_one := fun s _ ↦ hw_le1 s, hwD_anti := hw_anti,
      hwD_c1 := hw_c1, hwD_supp := hw_supp, α := 1 / 2, hα := by norm_num,
      r0 := 0, hr0 := le_rfl, k := fun s ↦ s ^ 3, hk_pos := fun s hs ↦ pow_pos hs 3,
      hk_mono := fun s₁ hs₁ s₂ _ h12 ↦ pow_lt_pow_left₀ h12 (le_of_lt hs₁) (by norm_num),
      β := 1, hβ := zero_le_one, v0 := 1, hv0 := zero_le_one, p := fun s ↦ (s - 1) ^ 2,
      hp_pos := fun _ hs ↦ sq_pos_of_pos (sub_pos.mpr hs),
      hp_mono := fun s₁ hs₁ s₂ _ h12 ↦ by
        have h1 : 0 < s₁ - 1 := sub_pos.mpr hs₁
        nlinarith }
  have hh_eq : ∀ s : ℝ, hGen P s = (1 / 2) * max 0 s ^ 2 := fun s ↦ by
    rw [hGen_def]; change (if s ≤ 0 then 0 else (1 / 2) * (s ^ 3 / s)) = _
    split_ifs with hs
    · simp [max_eq_left hs]
    · push Not at hs; rw [max_eq_right hs.le]; field_simp [hs.ne']
  have hh_d : ∀ s : ℝ, HasDerivAt (hGen P) (max 0 s) s := fun s ↦ by
    rcases lt_trichotomy s 0 with hs0 | rfl | hs_pos
    · rw [max_eq_left hs0.le]
      refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hs0] with u (hu : u < 0)
      rw [hh_eq u, max_eq_left hu.le]; ring
    · rw [max_self, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
      refine HasDerivWithinAt.union
        (((hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt).congr
          (fun u (hu : u ≤ 0) ↦ by rw [hh_eq u, max_eq_left hu]; ring)
          (by rw [hh_eq 0]; norm_num)) ?_
      have hq0 : HasDerivWithinAt (fun u : ℝ ↦ (1 / 2) * u ^ 2) 0 (Set.Ici 0) 0 := by
        simpa using (((hasDerivAt_id' (0 : ℝ)).fun_pow 2).const_mul (1 / 2 : ℝ)).hasDerivWithinAt
      exact hq0.congr (fun u (hu : 0 ≤ u) ↦ by rw [hh_eq u, max_eq_right hu])
        (by rw [hh_eq 0]; norm_num)
    · rw [max_eq_right hs_pos.le]
      have hq : HasDerivAt (fun u : ℝ ↦ (1 / 2) * u ^ 2) s s := by
        convert ((hasDerivAt_id' s).fun_pow 2).const_mul (1 / 2 : ℝ) using 1; ring
      refine hq.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hs_pos] with u (hu : 0 < u)
      rw [hh_eq u, max_eq_right hu.le]
  let gDeriv : ℝ → ℝ := fun s ↦ 1 - ((max 1 s) ^ 2)⁻¹
  have hg_expr : ∀ s : ℝ, gGen P s = if s ≤ 1 then 0 else (s - 1) ^ 2 / s := fun s ↦ by
    rw [gGen_def]; change (if s ≤ 1 then 0 else 1 * ((s - 1) ^ 2 / s)) = _
    split_ifs <;> ring
  have hg_d : ∀ s : ℝ, HasDerivAt (gGen P) (gDeriv s) s := fun s ↦ by
    have hrat : ∀ u : ℝ, u ≠ 0 → HasDerivAt (fun x : ℝ ↦ (x - 1) ^ 2 / x) (1 - (u ^ 2)⁻¹) u :=
      fun u hu ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ (x - 1) ^ 2) (2 * (u - 1)) u := by
          convert ((hasDerivAt_id' u).sub_const 1).fun_pow 2 using 1; ring
        convert h1.fun_div (hasDerivAt_id' u) hu using 1
        field_simp [hu]; ring
    rcases lt_trichotomy s 1 with hs1 | rfl | hs_gt1
    · rw [show gDeriv s = 0 by simp [gDeriv, max_eq_left hs1.le]]
      refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hs1] with u (hu : u < 1)
      simp [hg_expr u, hu.le]
    · rw [show gDeriv 1 = 0 by norm_num [gDeriv],
        ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (1 : ℝ))]
      refine HasDerivWithinAt.union
        (((hasDerivAt_const (1 : ℝ) (0 : ℝ)).hasDerivWithinAt).congr
          (fun u (hu : u ≤ 1) ↦ by simp [hg_expr u, hu]) (by simp [hg_expr 1])) ?_
      have hr1 : HasDerivWithinAt (fun x : ℝ ↦ (x - 1) ^ 2 / x) 0 (Set.Ici 1) 1 := by
        simpa using (hrat 1 one_ne_zero).hasDerivWithinAt (s := Set.Ici 1)
      refine hr1.congr (fun u (hu : 1 ≤ u) ↦ ?_) (by rw [hg_expr 1]; norm_num)
      rw [hg_expr u]
      rcases eq_or_lt_of_le hu with rfl | hgt
      · norm_num
      · simp [not_le.mpr hgt]
    · rw [show gDeriv s = 1 - (s ^ 2)⁻¹ by simp [gDeriv, max_eq_right hs_gt1.le]]
      refine (hrat s (by linarith)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hs_gt1] with u (hu : 1 < u)
      simp [hg_expr u, not_le.mpr hu]
  have hsmooth : HasSmoothGeneratingFuncs P := by
    rw [hasSmoothGeneratingFuncs_iff]
    refine ⟨(contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hh_d s).differentiableAt, ?_⟩).contDiffOn,
      (contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hg_d s).differentiableAt, ?_⟩).contDiffOn⟩
    · rw [show deriv (hGen P) = fun s ↦ max 0 s from funext fun s ↦ (hh_d s).deriv]
      exact continuous_const.max continuous_id
    · rw [show deriv (gGen P) = gDeriv from funext fun s ↦ (hg_d s).deriv]
      refine continuous_const.sub (((continuous_const.max continuous_id).pow 2).inv₀ fun s ↦ ?_)
      have h1 : (1 : ℝ) ≤ max 1 s := le_max_left 1 s
      dsimp only [id]
      exact pow_ne_zero 2 (by linarith)
  have helim : HasWobblerEliminationCond (hGen P) P.r0 := by
    refine hasWobblerEliminationCond_of_pos_derivs (h' := id) (h'' := fun _ ↦ 1) le_rfl
      (fun s hs ↦ by simpa [max_eq_right hs.le] using hh_d s) (fun s _ ↦ hasDerivAt_id s) ?_
      (fun s₁ (hs₁ : 0 < s₁) _ _ h12 ↦ by dsimp only [id]; nlinarith) ?_
    · intro s₁ (hs₁ : 0 < s₁) s₂ _ h12
      rw [hh_eq s₁, hh_eq s₂, max_eq_right hs₁.le, max_eq_right (lt_trans hs₁ h12).le]; nlinarith
    · refine StrictMonoOn.congr (f₁ := fun s ↦ (1 / 4 : ℝ) * s ^ 2)
        (fun s₁ (hs₁ : 0 < s₁) _ _ h12 ↦ by dsimp only; nlinarith) fun s (hs : 0 < s) ↦ ?_
      dsimp only [id]; field_simp [hs.ne']; ring
  let uTri : Fin 3 → AgentVec 4
    | 0 => vec4 0 0 1 0
    | 1 => vec4 0 0 (-1 / 2) (Real.sqrt 3 / 2)
    | 2 => vec4 0 0 (-1 / 2) (-(Real.sqrt 3 / 2))
  let X₀ : AgentConfig 3 4 := fun i ↦ vec4 1 0 0 0 + uTri i
  let xStar : ℝ → AgentVec 4 := fun t ↦ vec4 (Real.cos t - 1) (Real.sin t) 0 0
  let wStar : ℝ → AgentVec 4 := fun t ↦ vec4 (-Real.sin t) (Real.cos t) 0 0
  refine ⟨P, X₀, xStar, wStar, by norm_num [P], by norm_num [P], hsmooth, helim, ?_⟩
  rw [isWobbler_iff]
  have hx_deriv : ∀ t : ℝ, HasDerivAt xStar (wStar t) t := fun t ↦ by
    simpa [xStar, wStar, vec4] using
      ((((Real.hasDerivAt_cos t).sub_const 1).smul_const
        (EuclideanSpace.single 0 (1 : ℝ))).fun_add
        ((Real.hasDerivAt_sin t).smul_const (EuclideanSpace.single 1 (1 : ℝ)))).fun_add
        (hasDerivAt_const t (0 : AgentVec 4))
  have hw_deriv_raw : ∀ t : ℝ, HasDerivAt wStar (vec4 (-Real.cos t) (-Real.sin t) 0 0) t :=
    fun t ↦ by
      simpa [wStar, vec4] using
        ((((Real.hasDerivAt_sin t).neg).smul_const (EuclideanSpace.single 0 (1 : ℝ))).fun_add
          ((Real.hasDerivAt_cos t).smul_const (EuclideanSpace.single 1 (1 : ℝ)))).fun_add
          (hasDerivAt_const t (0 : AgentVec 4))
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdist : ∀ i j : Fin 3, i ≠ j → ‖X₀ i - X₀ j‖ = Real.sqrt 3 := fun i j hij ↦ by
    have hsq : ‖X₀ i - X₀ j‖ ^ 2 = 3 := by
      rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      have hne : i ≠ j := fun h ↦ hij (Fin.ext h)
      interval_cases i <;> interval_cases j <;> (first
        | exact False.elim (hne rfl)
        | (rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four];
           simp [X₀, uTri, vec4, abs_of_nonneg (Real.sqrt_nonneg 3)])) <;>
        nlinarith [hs3_sq]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hcons : ∀ i : Fin 3, conservativeForce P X₀ i = uTri i := fun i ↦ by
    rw [conservativeForce_eq_sum_univ, Fin.sum_univ_three]
    have hA_mul : P.A * P.wC (Real.sqrt 3) = 1 / 3 := by
      change 1 / (3 * wBump2 (Real.sqrt 3)) * wBump2 (Real.sqrt 3) = 1 / 3; field_simp [hw_s3.ne']
    fin_cases i
    · rw [pairConservativeForce_self, pairConservativeForce_def, pairConservativeForce_def,
        hdist 0 1 (by decide), hdist 0 2 (by decide), hA_mul]; dsimp only [X₀, uTri, vec4]; module
    · rw [pairConservativeForce_def, pairConservativeForce_self, pairConservativeForce_def,
        hdist 1 0 (by decide), hdist 1 2 (by decide), hA_mul]; dsimp only [X₀, uTri, vec4]; module
    · rw [pairConservativeForce_def, pairConservativeForce_def, pairConservativeForce_self,
        hdist 2 0 (by decide), hdist 2 1 (by decide), hA_mul]; dsimp only [X₀, uTri, vec4]; module
  have hnorm_pos_t : ∀ (t : ℝ) (i : Fin 3), ‖X₀ i + xStar t‖ = Real.sqrt 2 := fun t i ↦ by
    have hsq : ‖X₀ i + xStar t‖ ^ 2 = 2 := by
      rcases i with ⟨i, hi⟩; interval_cases i <;>
        (rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four];
         simp [X₀, uTri, xStar, vec4, abs_of_nonneg (Real.sqrt_nonneg 3)];
         nlinarith [Real.cos_sq_add_sin_sq t, hs3_sq])
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hw_norm : ∀ t : ℝ, ‖wStar t‖ = 1 := fun t ↦ by
    have hsq : ‖wStar t‖ ^ 2 = 1 := by rw [norm_sq_vec4]; linarith [Real.cos_sq_add_sin_sq t]
    nlinarith [norm_nonneg (wStar t)]
  refine ⟨le_rfl, by simp [xStar, vec4], fun t _ ↦ hx_deriv t, fun t _ i ↦ ?_,
    fun t _ ↦ (hw_norm t).le, ?_, ⟨Real.sqrt 2, Real.sqrt_pos.mpr (by norm_num),
      fun t _ i ↦ (hnorm_pos_t t i).le⟩, fun t₁ t₂ _ h12 ↦ ⟨(t₁ + t₂) / 2,
        ⟨by linarith, by linarith⟩, norm_ne_zero_iff.mp (by rw [hw_norm]; exact one_ne_zero)⟩⟩
  · rw [conservativeForce_shift, hcons i, posAlignmentForce_def, hnorm_pos_t t i, hh_eq,
      max_eq_right (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num)]
    have hforce : (P.M)⁻¹ • (uTri i + -((1 / 2 : ℝ) * 2) • (X₀ i + xStar t)) =
        vec4 (-Real.cos t) (-Real.sin t) 0 0 := by
      change (1 : ℝ)⁻¹ • (uTri i + -((1 / 2 : ℝ) * 2) • (vec4 1 0 0 0 + uTri i + xStar t)) = _
      dsimp only [xStar, vec4]; module
    rw [hforce]; exact hw_deriv_raw t
  · intro i j hij; by_contra hne
    have hd0 : ‖X₀ i - X₀ j‖ = 0 := by rw [hij, sub_self, norm_zero]
    exact (Real.sqrt_pos.mpr (by norm_num)).ne' ((hdist i j hne).symm.trans hd0)

/-! ### 2. Example 1: Power-law, exponential, and logarithmic profiles -/

/-- Example 1(a): `h₁(s) = s ^ γ` (`γ > 0`) satisfies `HasWobblerEliminationCond` on `(r₁, ∞)`. -/
theorem hasWobblerEliminationCond_rpow {γ r₁ : ℝ} (hγ : 0 < γ) (hr₁ : 0 ≤ r₁) :
    HasWobblerEliminationCond (fun s ↦ s ^ γ) r₁ := by
  refine hasWobblerEliminationCond_of_pos_derivs
    (h' := fun s ↦ γ * s ^ (γ - 1)) (h'' := fun s ↦ γ * (γ - 1) * s ^ (γ - 2)) hr₁
    (fun s hs ↦ Real.hasDerivAt_rpow_const (Or.inl hs.ne'))
    (fun s hs ↦ by
      rw [show γ - 2 = γ - 1 - 1 by ring]
      convert (Real.hasDerivAt_rpow_const (p := γ - 1) (Or.inl hs.ne')).const_mul γ using 1; ring)
    (fun s₁ hs₁ s₂ _ h12 ↦ Real.rpow_lt_rpow (le_trans hr₁ (Set.mem_Ioi.mp hs₁).le) h12 hγ) ?_ ?_
  · refine StrictMonoOn.congr (f₁ := fun s ↦ γ * s ^ γ)
      (fun s₁ hs₁ s₂ _ h12 ↦ mul_lt_mul_of_pos_left
        (Real.rpow_lt_rpow (le_trans hr₁ (Set.mem_Ioi.mp hs₁).le) h12 hγ) hγ) fun s hs ↦ ?_
    have hs_pos : 0 < s := lt_of_le_of_lt hr₁ hs
    dsimp only; rw [show s ^ γ = s ^ (1 : ℝ) * s ^ (γ - 1) by
      rw [← Real.rpow_add hs_pos]; ring_nf, Real.rpow_one]; ring
  · refine StrictMonoOn.congr (f₁ := fun s ↦ (γ / (γ + 2)) * s ^ γ)
      (fun s₁ hs₁ s₂ _ h12 ↦ mul_lt_mul_of_pos_left
        (Real.rpow_lt_rpow (le_trans hr₁ (Set.mem_Ioi.mp hs₁).le) h12 hγ) (by positivity))
      fun s hs ↦ ?_
    have hs_pos : 0 < s := lt_of_le_of_lt hr₁ hs
    have hp1 : s * s ^ (γ - 1) = s ^ γ := by
      rw [← Real.rpow_one_add' hs_pos.le (by linarith)]; ring_nf
    have hp2 : s * s ^ (γ - 2) = s ^ (γ - 1) := by
      calc s * s ^ (γ - 2) = s ^ (1 : ℝ) * s ^ (γ - 2) := by rw [Real.rpow_one]
        _ = s ^ (γ - 1) := by rw [← Real.rpow_add hs_pos]; ring_nf
    have hpow_ne : s ^ (γ - 1) ≠ 0 := (Real.rpow_pos_of_pos hs_pos _).ne'
    have hγ2_ne : γ + 2 ≠ 0 := by linarith
    dsimp only
    calc γ / (γ + 2) * s ^ γ = γ / (γ + 2) * (s * s ^ (γ - 1)) := by rw [← hp1]
      _ = s * (γ * s ^ (γ - 1)) ^ 2 / (γ * (γ + 2) * s ^ (γ - 1)) := by
            field_simp [hγ.ne', hγ2_ne, hpow_ne]
      _ = s * (γ * s ^ (γ - 1)) ^ 2 /
            (3 * (γ * s ^ (γ - 1)) + s * (γ * (γ - 1) * s ^ (γ - 2))) := by
            congr 1; rw [show s * (γ * (γ - 1) * s ^ (γ - 2)) = γ * (γ - 1) * (s * s ^ (γ - 2))
              by ring, hp2]; ring

/-- Example 1(b): `h₂(s) = exp(s)` satisfies `HasWobblerEliminationCond` on `(r₂, ∞)`. -/
theorem hasWobblerEliminationCond_exp {r₂ : ℝ} (hr₂ : 0 ≤ r₂) :
    HasWobblerEliminationCond Real.exp r₂ := by
  refine hasWobblerEliminationCond_of_pos_derivs (h' := Real.exp) (h'' := Real.exp) hr₂
    (fun s _ ↦ Real.hasDerivAt_exp s) (fun s _ ↦ Real.hasDerivAt_exp s)
    (fun _ _ _ _ h12 ↦ Real.exp_lt_exp.mpr h12)
    (fun s₁ hs₁ s₂ _ h12 ↦ mul_lt_mul'' h12 (Real.exp_lt_exp.mpr h12)
      (lt_of_le_of_lt hr₂ hs₁).le (Real.exp_pos s₁).le) ?_
  refine StrictMonoOn.congr (f₁ := fun s ↦ (s / (s + 3)) * Real.exp s) ?_ fun s hs ↦ ?_
  · intro s₁ hs₁ s₂ hs₂ h12
    have hp1 : 0 < s₁ := lt_of_le_of_lt hr₂ hs₁
    have hp2 : 0 < s₂ := lt_of_le_of_lt hr₂ hs₂
    have hfrac : s₁ / (s₁ + 3) < s₂ / (s₂ + 3) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]; linarith
    exact mul_lt_mul'' hfrac (Real.exp_lt_exp.mpr h12) (by positivity) (Real.exp_pos s₁).le
  · have hs3_ne : s + 3 ≠ 0 := by linarith [lt_of_le_of_lt hr₂ hs]
    dsimp only
    rw [show 3 * Real.exp s + s * Real.exp s = (s + 3) * Real.exp s by ring]
    field_simp [(Real.exp_pos s).ne', hs3_ne]

/-- Example 1(c): `h₃(s) = log(s + 1)` satisfies `HasWobblerEliminationCond` on `(r₃, ∞)`. -/
theorem hasWobblerEliminationCond_log_add_one {r₃ : ℝ} (hr₃ : 0 ≤ r₃) :
    HasWobblerEliminationCond (fun s ↦ Real.log (s + 1)) r₃ := by
  refine hasWobblerEliminationCond_of_pos_derivs
    (h' := fun s ↦ (s + 1)⁻¹) (h'' := fun s ↦ -((s + 1) ^ 2)⁻¹) hr₃
    (fun s hs ↦ by
      have hs1 : s + 1 ≠ 0 := by linarith
      simpa [Function.comp_def] using
        (Real.hasDerivAt_log hs1).comp s ((hasDerivAt_id' s).add_const (1 : ℝ)))
    (fun s hs ↦ by
      have hs1 : s + 1 ≠ 0 := by linarith
      convert ((hasDerivAt_id' s).add_const (1 : ℝ)).fun_inv hs1 using 1; ring)
    (fun s₁ hs₁ s₂ _ h12 ↦ Real.log_lt_log (by linarith [lt_of_le_of_lt hr₃ hs₁]) (by linarith))
    ?_ ?_
  · intro s₁ hs₁ s₂ hs₂ h12
    have hp1 : 0 < s₁ := lt_of_le_of_lt hr₃ hs₁
    have hp2 : 0 < s₂ := lt_of_le_of_lt hr₃ hs₂
    dsimp only; rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_lt_div_iff₀ (by linarith) (by linarith)]
    linarith
  · refine StrictMonoOn.congr (f₁ := fun s ↦ s / (2 * s + 3)) ?_ fun s hs ↦ ?_
    · intro s₁ hs₁ s₂ hs₂ h12
      have hp1 : 0 < s₁ := lt_of_le_of_lt hr₃ hs₁
      have hp2 : 0 < s₂ := lt_of_le_of_lt hr₃ hs₂
      dsimp only; rw [div_lt_div_iff₀ (by linarith) (by linarith)]; linarith
    · have hs_pos : 0 < s := lt_of_le_of_lt hr₃ hs
      have hs1_ne : s + 1 ≠ 0 := by linarith
      have hs23_ne : 2 * s + 3 ≠ 0 := by linarith
      have hden : 3 * (s + 1)⁻¹ + s * -((s + 1) ^ 2)⁻¹ = (2 * s + 3) / (s + 1) ^ 2 := by
        field_simp [hs1_ne]; ring
      dsimp only; rw [hden]; field_simp [hs1_ne, hs23_ne]

/-! ### 3. Linear case and Example 2 (`\label{wob:eq:lin-wob}`–`\label{wob:eq:linear-periodic}`) -/

/-- In the linear regime `r₀ = 0` and `k(s) = s` on `(0, ∞)`, `u^P(y) = -α y` for all `y ∈ ℝ^d`. -/
theorem posAlignmentForce_linear {d : ℕ} (P : FlockingParams) (hr0 : P.r0 = 0)
    (hk : ∀ s > 0, P.k s = s) (y : AgentVec d) : posAlignmentForce P y = -P.α • y := by
  by_cases hy : y = 0
  · simp [hy, posAlignmentForce_def]
  · have hn_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    rw [posAlignmentForce_def, hGen_of_gt P (by rwa [hr0]), hk ‖y‖ hn_pos,
      div_self hn_pos.ne', mul_one, neg_smul]

/-- Natural angular frequency `μ = √(α / M)`. -/
noncomputable def linearWobblerFreq (P : FlockingParams) : ℝ := Real.sqrt (P.α / P.M)

/-- Cosine amplitude vector `a` in. -/
noncomputable def linearWobblerCoeffA {d : ℕ} (P : FlockingParams) (t₀ : ℝ)
    (f0 w0 : AgentVec d) : AgentVec d :=
  -(P.α⁻¹ * Real.cos (linearWobblerFreq P * t₀)) • f0 -
    ((linearWobblerFreq P)⁻¹ * Real.sin (linearWobblerFreq P * t₀)) • w0

/-- Sine amplitude vector `b` in with exact `α⁻¹` factor. -/
noncomputable def linearWobblerCoeffB {d : ℕ} (P : FlockingParams) (t₀ : ℝ)
    (f0 w0 : AgentVec d) : AgentVec d :=
  ((linearWobblerFreq P)⁻¹ * Real.cos (linearWobblerFreq P * t₀)) • w0 -
    (P.α⁻¹ * Real.sin (linearWobblerFreq P * t₀)) • f0

/-- Explicit displacement `x^*(t)` solving. -/
noncomputable def linearWobblerDisp {d : ℕ} (P : FlockingParams) (t₀ : ℝ)
    (f0 w0 : AgentVec d) (t : ℝ) : AgentVec d :=
  Real.cos (linearWobblerFreq P * t) • linearWobblerCoeffA P t₀ f0 w0 +
    Real.sin (linearWobblerFreq P * t) • linearWobblerCoeffB P t₀ f0 w0 + P.α⁻¹ • f0

/-- Explicit velocity `w^*(t) = dx^*/dt` of. -/
noncomputable def linearWobblerVel {d : ℕ} (P : FlockingParams) (t₀ : ℝ)
    (f0 w0 : AgentVec d) (t : ℝ) : AgentVec d :=
  (-linearWobblerFreq P * Real.sin (linearWobblerFreq P * t)) • linearWobblerCoeffA P t₀ f0 w0 +
    (linearWobblerFreq P * Real.cos (linearWobblerFreq P * t)) • linearWobblerCoeffB P t₀ f0 w0

lemma linearWobblerFreq_def (P : FlockingParams) :
    linearWobblerFreq P = Real.sqrt (P.α / P.M) := by rfl

lemma linearWobblerDisp_def {d : ℕ} (P : FlockingParams) (t₀ : ℝ) (f0 w0 : AgentVec d) :
    linearWobblerDisp P t₀ f0 w0 = fun t ↦
      Real.cos (linearWobblerFreq P * t) • linearWobblerCoeffA P t₀ f0 w0 +
        Real.sin (linearWobblerFreq P * t) • linearWobblerCoeffB P t₀ f0 w0 + P.α⁻¹ • f0 := by
  rfl

@[simp]
lemma linearWobblerDisp_apply {d : ℕ} (P : FlockingParams) (t₀ : ℝ) (f0 w0 : AgentVec d) (t : ℝ) :
    linearWobblerDisp P t₀ f0 w0 t =
      Real.cos (linearWobblerFreq P * t) • linearWobblerCoeffA P t₀ f0 w0 +
        Real.sin (linearWobblerFreq P * t) • linearWobblerCoeffB P t₀ f0 w0 + P.α⁻¹ • f0 := by
  rfl

@[simp]
lemma linearWobblerVel_apply {d : ℕ} (P : FlockingParams) (t₀ : ℝ) (f0 w0 : AgentVec d) (t : ℝ) :
    linearWobblerVel P t₀ f0 w0 t =
      (-linearWobblerFreq P * Real.sin (linearWobblerFreq P * t)) •
          linearWobblerCoeffA P t₀ f0 w0 +
        (linearWobblerFreq P * Real.cos (linearWobblerFreq P * t)) •
          linearWobblerCoeffB P t₀ f0 w0 := by
  rfl

/-- `linearWobblerDisp` and `linearWobblerVel` solve the linear wobbler initial-value problem. -/
theorem linearWobblerDisp_solves_ivp {d : ℕ} (P : FlockingParams) (hα : 0 < P.α)
    (t₀ : ℝ) (f0 w0 : AgentVec d) :
    linearWobblerDisp P t₀ f0 w0 t₀ = 0 ∧ linearWobblerVel P t₀ f0 w0 t₀ = w0 ∧
    (∀ t : ℝ, HasDerivAt (linearWobblerDisp P t₀ f0 w0) (linearWobblerVel P t₀ f0 w0 t) t) ∧
    (∀ t : ℝ, HasDerivAt (linearWobblerVel P t₀ f0 w0)
      (-(P.α / P.M) • linearWobblerDisp P t₀ f0 w0 t + P.M⁻¹ • f0) t) := by
  let μ := linearWobblerFreq P
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr (div_pos hα P.hM)
  have hμ_sq : μ ^ 2 = P.α / P.M := Real.sq_sqrt (div_pos hα P.hM).le
  have hcs := Real.cos_sq_add_sin_sq (μ * t₀)
  have hdc : ∀ t, HasDerivAt (fun τ ↦ Real.cos (μ * τ)) (-μ * Real.sin (μ * t)) t := fun t ↦ by
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_cos (μ * t)).comp t (by simpa using (hasDerivAt_id' t).const_mul μ)
  have hds : ∀ t, HasDerivAt (fun τ ↦ Real.sin (μ * τ)) (μ * Real.cos (μ * t)) t := fun t ↦ by
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_sin (μ * t)).comp t (by simpa using (hasDerivAt_id' t).const_mul μ)
  refine ⟨?_, ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · dsimp only [linearWobblerDisp, linearWobblerCoeffA, linearWobblerCoeffB]
    change Real.cos (μ * t₀) • (-(P.α⁻¹ * Real.cos (μ * t₀)) • f0 -
        (μ⁻¹ * Real.sin (μ * t₀)) • w0) + Real.sin (μ * t₀) •
        ((μ⁻¹ * Real.cos (μ * t₀)) • w0 - (P.α⁻¹ * Real.sin (μ * t₀)) • f0) + P.α⁻¹ • f0 = 0
    have hc1 : (1 - (Real.cos (μ * t₀) ^ 2 + Real.sin (μ * t₀) ^ 2)) * P.α⁻¹ = 0 := by
      rw [hcs, sub_self, zero_mul]
    trans (((1 - (Real.cos (μ * t₀) ^ 2 + Real.sin (μ * t₀) ^ 2)) * P.α⁻¹) • f0)
    · module
    · rw [hc1, zero_smul]
  · dsimp only [linearWobblerVel, linearWobblerCoeffA, linearWobblerCoeffB]
    change (-μ * Real.sin (μ * t₀)) • (-(P.α⁻¹ * Real.cos (μ * t₀)) • f0 -
        (μ⁻¹ * Real.sin (μ * t₀)) • w0) + (μ * Real.cos (μ * t₀)) •
        ((μ⁻¹ * Real.cos (μ * t₀)) • w0 - (P.α⁻¹ * Real.sin (μ * t₀)) • f0) = w0
    have hc2 : (μ * μ⁻¹) * (Real.cos (μ * t₀) ^ 2 + Real.sin (μ * t₀) ^ 2) = 1 := by
      rw [mul_inv_cancel₀ hμ_pos.ne', hcs, one_mul]
    trans (((μ * μ⁻¹) * (Real.cos (μ * t₀) ^ 2 + Real.sin (μ * t₀) ^ 2)) • w0)
    · module
    · rw [hc2, one_smul]
  · simpa [linearWobblerDisp_def, linearWobblerVel, μ] using
      (((hdc t).smul_const (linearWobblerCoeffA P t₀ f0 w0)).fun_add
        ((hds t).smul_const (linearWobblerCoeffB P t₀ f0 w0))).add_const (P.α⁻¹ • f0)
  · have hd1 : HasDerivAt (fun τ ↦ -μ * Real.sin (μ * τ)) (-(μ ^ 2) * Real.cos (μ * t)) t := by
      convert (hds t).const_mul (-μ) using 1; ring
    have hd2 : HasDerivAt (fun τ ↦ μ * Real.cos (μ * τ)) (-(μ ^ 2) * Real.sin (μ * t)) t := by
      convert (hdc t).const_mul μ using 1; ring
    have hraw := (hd1.smul_const (linearWobblerCoeffA P t₀ f0 w0)).fun_add
      (hd2.smul_const (linearWobblerCoeffB P t₀ f0 w0))
    have hfn : (fun τ ↦ (-μ * Real.sin (μ * τ)) • linearWobblerCoeffA P t₀ f0 w0 +
        (μ * Real.cos (μ * τ)) • linearWobblerCoeffB P t₀ f0 w0) =
        linearWobblerVel P t₀ f0 w0 := rfl
    have hval : (-(μ ^ 2) * Real.cos (μ * t)) • linearWobblerCoeffA P t₀ f0 w0 +
        (-(μ ^ 2) * Real.sin (μ * t)) • linearWobblerCoeffB P t₀ f0 w0 =
        -(P.α / P.M) • linearWobblerDisp P t₀ f0 w0 t + P.M⁻¹ • f0 := by
      rw [hμ_sq, linearWobblerDisp_apply]
      change (-(P.α / P.M) * Real.cos (μ * t)) • linearWobblerCoeffA P t₀ f0 w0 +
          (-(P.α / P.M) * Real.sin (μ * t)) • linearWobblerCoeffB P t₀ f0 w0 =
        -(P.α / P.M) • (Real.cos (μ * t) • linearWobblerCoeffA P t₀ f0 w0 +
          Real.sin (μ * t) • linearWobblerCoeffB P t₀ f0 w0 + P.α⁻¹ • f0) + P.M⁻¹ • f0
      have hαM : -(P.α / P.M) * P.α⁻¹ + P.M⁻¹ = 0 := by field_simp [hα.ne', P.hM.ne']; ring
      trans (-(P.α / P.M) • (Real.cos (μ * t) • linearWobblerCoeffA P t₀ f0 w0 +
          Real.sin (μ * t) • linearWobblerCoeffB P t₀ f0 w0 + P.α⁻¹ • f0) + P.M⁻¹ • f0 -
        (-(P.α / P.M) * P.α⁻¹ + P.M⁻¹) • f0)
      · module
      · rw [hαM, zero_smul, sub_zero]
    rwa [hfn, hval] at hraw

/-- Time-independent triangle bound on the displacement `linearWobblerDisp`. -/
theorem norm_linearWobblerDisp_le {d : ℕ} (P : FlockingParams) (t₀ : ℝ)
    (f0 w0 : AgentVec d) (t : ℝ) :
    ‖linearWobblerDisp P t₀ f0 w0 t‖ ≤
      ‖linearWobblerCoeffA P t₀ f0 w0‖ + ‖linearWobblerCoeffB P t₀ f0 w0‖ + P.α⁻¹ * ‖f0‖ := by
  rw [linearWobblerDisp_apply]
  refine le_trans (norm_add_le _ _)
    (add_le_add (le_trans (norm_add_le _ _) (add_le_add ?_ ?_)) ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr P.hα)]

/-- Time-independent triangle bound on the velocity `linearWobblerVel`. -/
theorem norm_linearWobblerVel_le {d : ℕ} (P : FlockingParams) (t₀ : ℝ)
    (f0 w0 : AgentVec d) (t : ℝ) :
    ‖linearWobblerVel P t₀ f0 w0 t‖ ≤
      linearWobblerFreq P *
        (‖linearWobblerCoeffA P t₀ f0 w0‖ + ‖linearWobblerCoeffB P t₀ f0 w0‖) := by
  have hμ_nn : 0 ≤ linearWobblerFreq P := Real.sqrt_nonneg _
  rw [linearWobblerVel_apply, mul_add]
  refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hμ_nn, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)) hμ_nn
  · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hμ_nn, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)) hμ_nn

private lemma linearWobblerVel_exists_ne_zero {d : ℕ} (P : FlockingParams) (hα : 0 < P.α)
    (t₀ : ℝ) {f0 w0 : AgentVec d} (hnz : f0 ≠ 0 ∨ w0 ≠ 0) {t₁ t₂ : ℝ} (h12 : t₁ < t₂) :
    ∃ t ∈ Set.Ioo t₁ t₂, linearWobblerVel P t₀ f0 w0 t ≠ 0 := by
  by_contra hall0
  push Not at hall0
  let μ := linearWobblerFreq P
  let a := linearWobblerCoeffA P t₀ f0 w0
  let b := linearWobblerCoeffB P t₀ f0 w0
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr (div_pos hα P.hM)
  have hμ_sq : μ ^ 2 = P.α / P.M := Real.sq_sqrt (div_pos hα P.hM).le
  let tm := (t₁ + t₂) / 2
  have htm : tm ∈ Set.Ioo t₁ t₂ := ⟨by dsimp [tm]; linarith, by dsimp [tm]; linarith⟩
  obtain ⟨hx0, hw0, _, hvd⟩ := linearWobblerDisp_solves_ivp P hα t₀ f0 w0
  have hvel_tm : linearWobblerVel P t₀ f0 w0 tm = 0 := hall0 tm htm
  have hd0 : HasDerivAt (linearWobblerVel P t₀ f0 w0) 0 tm :=
    (hasDerivAt_const tm (0 : AgentVec d)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds htm.1 htm.2) hall0)
  have hderiv_tm : -(P.α / P.M) • linearWobblerDisp P t₀ f0 w0 tm + P.M⁻¹ • f0 = 0 :=
    (hvd tm).unique hd0
  have hderiv_eq : -(P.α / P.M) • linearWobblerDisp P t₀ f0 w0 tm + P.M⁻¹ • f0 =
      -(μ ^ 2) • (Real.cos (μ * tm) • a + Real.sin (μ * tm) • b) := by
    rw [linearWobblerDisp_apply, hμ_sq]
    change -(P.α / P.M) • (Real.cos (μ * tm) • a + Real.sin (μ * tm) • b + P.α⁻¹ • f0) +
        P.M⁻¹ • f0 =
      -(P.α / P.M) • (Real.cos (μ * tm) • a + Real.sin (μ * tm) • b)
    have hαM : -(P.α / P.M) * P.α⁻¹ + P.M⁻¹ = 0 := by
      field_simp [hα.ne', P.hM.ne']; ring
    trans (-(P.α / P.M) • (Real.cos (μ * tm) • a + Real.sin (μ * tm) • b) +
        (-(P.α / P.M) * P.α⁻¹ + P.M⁻¹) • f0)
    · module
    · rw [hαM, zero_smul, add_zero]
  have h1 : Real.cos (μ * tm) • a + Real.sin (μ * tm) • b = 0 := by
    rw [hderiv_eq] at hderiv_tm
    exact smul_right_injective (AgentVec d) (neg_ne_zero.mpr (pow_ne_zero 2 hμ_pos.ne'))
      (hderiv_tm.trans (smul_zero _).symm)
  have hvel_eq : linearWobblerVel P t₀ f0 w0 tm =
      μ • (-Real.sin (μ * tm) • a + Real.cos (μ * tm) • b) := by
    rw [linearWobblerVel_apply]
    change (-μ * Real.sin (μ * tm)) • a + (μ * Real.cos (μ * tm)) • b =
      μ • (-Real.sin (μ * tm) • a + Real.cos (μ * tm) • b)
    module
  have h2 : -Real.sin (μ * tm) • a + Real.cos (μ * tm) • b = 0 := by
    rw [hvel_eq] at hvel_tm
    exact smul_right_injective (AgentVec d) hμ_pos.ne' (hvel_tm.trans (smul_zero _).symm)
  have hcs : Real.cos (μ * tm) ^ 2 + Real.sin (μ * tm) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (μ * tm)
  have ha0 : a = 0 := by
    have hcomb : Real.cos (μ * tm) • (Real.cos (μ * tm) • a + Real.sin (μ * tm) • b) -
        Real.sin (μ * tm) • (-Real.sin (μ * tm) • a + Real.cos (μ * tm) • b) =
        (Real.cos (μ * tm) ^ 2 + Real.sin (μ * tm) ^ 2) • a := by module
    rw [h1, h2, smul_zero, smul_zero, sub_zero, hcs, one_smul] at hcomb
    exact hcomb.symm
  have hb0 : b = 0 := by
    have hcomb : Real.sin (μ * tm) • (Real.cos (μ * tm) • a + Real.sin (μ * tm) • b) +
        Real.cos (μ * tm) • (-Real.sin (μ * tm) • a + Real.cos (μ * tm) • b) =
        (Real.cos (μ * tm) ^ 2 + Real.sin (μ * tm) ^ 2) • b := by module
    rw [h1, h2, smul_zero, smul_zero, add_zero, hcs, one_smul] at hcomb
    exact hcomb.symm
  have hf0 : f0 = 0 := by
    rw [linearWobblerDisp_apply] at hx0
    change Real.cos (μ * t₀) • a + Real.sin (μ * t₀) • b + P.α⁻¹ • f0 = 0 at hx0
    rw [ha0, hb0, smul_zero, smul_zero, zero_add, zero_add] at hx0
    exact smul_right_injective (AgentVec d) (inv_ne_zero hα.ne') (hx0.trans (smul_zero _).symm)
  have hw0_eq : w0 = 0 := by
    rw [linearWobblerVel_apply] at hw0
    change (-μ * Real.sin (μ * t₀)) • a + (μ * Real.cos (μ * t₀)) • b = w0 at hw0
    rw [ha0, hb0, smul_zero, smul_zero, add_zero] at hw0
    exact hw0.symm
  exact hnz.elim (fun h ↦ h hf0) (fun h ↦ h hw0_eq)

/-- General linear wobbler existence (`\label{wob:eq:lin-wob}`–`\label{wob:eq:linear-wob-sol-b}`,
`04_wobblers.tex:364-395`): when `r₀ = 0`, `k(s) = s` on `(0, ∞)`, `α > 0`, and `X₀` is an
injective quasi-equilibrium (`f_i^C(X₀) - α X₀ i = f⁰`) with `(f⁰, w₀) ≠ (0, 0)`, the explicit
IVP trajectory `(linearWobblerDisp P t₀ f0 w0, linearWobblerVel P t₀ f0 w0)` is a wobbler
whenever it satisfies the velocity and position bounds. -/
theorem linearWobbler_isWobbler {N d : ℕ} (P : FlockingParams) (hα : 0 < P.α)
    (hr0 : P.r0 = 0) (hk : ∀ s > 0, P.k s = s) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    {X₀ : AgentConfig N d} (hX_inj : Function.Injective X₀)
    {f0 w0 : AgentVec d} (heq : ∀ i : Fin N, conservativeForce P X₀ i - P.α • X₀ i = f0)
    (hnz : f0 ≠ 0 ∨ w0 ≠ 0)
    (hw_le : ∀ t ≥ t₀, ‖linearWobblerVel P t₀ f0 w0 t‖ ≤ P.v0)
    (hx_le : ∃ R > 0, ∀ t ≥ t₀, ∀ i : Fin N,
      ‖X₀ i + linearWobblerDisp P t₀ f0 w0 t‖ ≤ R) :
    IsWobbler P t₀ X₀ (linearWobblerDisp P t₀ f0 w0) (linearWobblerVel P t₀ f0 w0) := by
  obtain ⟨hx0, _, hxd, hvd⟩ := linearWobblerDisp_solves_ivp P hα t₀ f0 w0
  rw [isWobbler_iff]
  refine ⟨ht₀, hx0, fun t _ ↦ hxd t, fun t _ i ↦ ?_, hw_le, hX_inj, hx_le,
    fun t₁ t₂ _ h12 ↦ linearWobblerVel_exists_ne_zero P hα t₀ hnz h12⟩
  have hfC : conservativeForce P X₀ i = f0 + P.α • X₀ i := eq_add_of_sub_eq (heq i)
  have hforce : P.M⁻¹ • (conservativeForce P (fun j ↦ X₀ j + linearWobblerDisp P t₀ f0 w0 t) i +
      posAlignmentForce P (X₀ i + linearWobblerDisp P t₀ f0 w0 t)) =
      -(P.α / P.M) • linearWobblerDisp P t₀ f0 w0 t + P.M⁻¹ • f0 := by
    rw [conservativeForce_shift, hfC, posAlignmentForce_linear P hr0 hk, div_eq_inv_mul]
    module
  rw [hforce]
  exact hvd t

/-- Convexity position bound for Example 2. -/
theorem norm_linearPeriodicWobbler_le {N d : ℕ} (P : FlockingParams) (X₀ : AgentConfig N d)
    (w0 : AgentVec d) {R : ℝ}
    (hR : ∀ i : Fin N, ‖X₀ i + (linearWobblerFreq P)⁻¹ • w0‖ ≤ R ∧
      ‖X₀ i - (linearWobblerFreq P)⁻¹ • w0‖ ≤ R) (t : ℝ) (i : Fin N) :
    ‖X₀ i + ((linearWobblerFreq P)⁻¹ * Real.sin (linearWobblerFreq P * t)) • w0‖ ≤ R := by
  let s := Real.sin (linearWobblerFreq P * t)
  let μ := linearWobblerFreq P
  have hs1 : -1 ≤ s := Real.neg_one_le_sin _
  have hs2 : s ≤ 1 := Real.sin_le_one _
  rw [show X₀ i + (μ⁻¹ * s) • w0 =
    ((1 + s) / 2) • (X₀ i + μ⁻¹ • w0) + ((1 - s) / 2) • (X₀ i - μ⁻¹ • w0) by module]
  calc ‖((1 + s) / 2) • (X₀ i + μ⁻¹ • w0) + ((1 - s) / 2) • (X₀ i - μ⁻¹ • w0)‖
      ≤ ‖((1 + s) / 2) • (X₀ i + μ⁻¹ • w0)‖ + ‖((1 - s) / 2) • (X₀ i - μ⁻¹ • w0)‖ :=
        norm_add_le _ _
    _ = ((1 + s) / 2) * ‖X₀ i + μ⁻¹ • w0‖ + ((1 + -s) / 2) * ‖X₀ i - μ⁻¹ • w0‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
          Real.norm_of_nonneg (by linarith)]; ring
    _ ≤ ((1 + s) / 2) * R + ((1 + -s) / 2) * R :=
        add_le_add (mul_le_mul_of_nonneg_left (hR i).1 (by linarith))
          (mul_le_mul_of_nonneg_left (hR i).2 (by linarith))
    _ = R := by ring

/-- Example 2: for `t₀ = 0`, `r₀ = 0`, `k(s) = s`, an injective
equilibrium configuration `X₀` (`f_i^C(X₀) - α X₀ i = 0`), and `0 < ‖w₀‖ ≤ v₀`, the periodic rigid
translation `xStar t = (μ⁻¹ sin(μ t)) • w₀` with velocity `wStar t = cos(μ t) • w₀` is a wobbler.
-/
theorem linearPeriodicWobbler_isWobbler {N d : ℕ} (P : FlockingParams) (hα : 0 < P.α)
    (hr0 : P.r0 = 0) (hk : ∀ s > 0, P.k s = s)
    {X₀ : AgentConfig N d} (hX_inj : Function.Injective X₀)
    (heq : ∀ i : Fin N, conservativeForce P X₀ i - P.α • X₀ i = 0)
    {w0 : AgentVec d} (hw0_nz : w0 ≠ 0) (hw0_le : ‖w0‖ ≤ P.v0) {R : ℝ} (hR_pos : 0 < R)
    (hR : ∀ i : Fin N, ‖X₀ i + (linearWobblerFreq P)⁻¹ • w0‖ ≤ R ∧
      ‖X₀ i - (linearWobblerFreq P)⁻¹ • w0‖ ≤ R) :
    IsWobbler P 0 X₀
      (fun t ↦ ((linearWobblerFreq P)⁻¹ * Real.sin (linearWobblerFreq P * t)) • w0)
      (fun t ↦ Real.cos (linearWobblerFreq P * t) • w0) := by
  let μ := linearWobblerFreq P
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr (div_pos hα P.hM)
  have hx_eq : linearWobblerDisp P 0 0 w0 = fun t ↦ (μ⁻¹ * Real.sin (μ * t)) • w0 := by
    funext t
    simp only [linearWobblerDisp, linearWobblerCoeffA, linearWobblerCoeffB, mul_zero, Real.sin_zero,
      Real.cos_zero, mul_one, smul_zero, zero_smul, sub_zero, add_zero, zero_add]
    change Real.sin (μ * t) • (μ⁻¹ • w0) = (μ⁻¹ * Real.sin (μ * t)) • w0
    rw [smul_smul, mul_comm]
  have hv_eq : linearWobblerVel P 0 0 w0 = fun t ↦ Real.cos (μ * t) • w0 := by
    funext t
    simp only [linearWobblerVel, linearWobblerCoeffA, linearWobblerCoeffB, mul_zero, Real.sin_zero,
      Real.cos_zero, mul_one, smul_zero, zero_smul, sub_zero, sub_self, zero_add]
    change (μ * Real.cos (μ * t)) • (μ⁻¹ • w0) = Real.cos (μ * t) • w0
    rw [smul_smul, show μ * Real.cos (μ * t) * μ⁻¹ = Real.cos (μ * t) by
      field_simp [hμ_pos.ne']]
  rw [← hx_eq, ← hv_eq]
  refine linearWobbler_isWobbler P hα hr0 hk le_rfl hX_inj heq (Or.inr hw0_nz) (fun t _ ↦ ?_)
    ⟨R, hR_pos, fun t _ i ↦ ?_⟩
  · rw [hv_eq, norm_smul, Real.norm_eq_abs]
    exact le_trans (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (norm_nonneg _))
      (by rwa [one_mul])
  · rw [hx_eq]
    exact norm_linearPeriodicWobbler_le P X₀ w0 hR t i

private noncomputable def vec2 (a b : ℝ) : AgentVec 2 :=
  a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1

private noncomputable def linearTriangleParams : FlockingParams :=
  { M := 1, hM := zero_lt_one, A := 1 / (3 * wBump2 (Real.sqrt 3)),
    hA := by have := wBump2_spec.2.2.2.2.2; positivity,
    rC := 2, hrC := by norm_num, wC := wBump2, hwC_nonneg := fun s _ ↦ wBump2_spec.1 s,
    hwC_le_one := fun s _ ↦ wBump2_spec.2.1 s, hwC_anti := wBump2_spec.2.2.1,
    hwC_c1 := wBump2_spec.2.2.2.1, hwC_supp := wBump2_spec.2.2.2.2.1,
    B := 1, hB := zero_lt_one, rD := 2, hrD := by norm_num, wD := wBump2,
    hwD_nonneg := fun s _ ↦ wBump2_spec.1 s, hwD_le_one := fun s _ ↦ wBump2_spec.2.1 s,
    hwD_anti := wBump2_spec.2.2.1, hwD_c1 := wBump2_spec.2.2.2.1,
    hwD_supp := wBump2_spec.2.2.2.2.1, α := 1, hα := zero_le_one,
    r0 := 0, hr0 := le_rfl, k := id, hk_pos := fun _ hs ↦ hs,
    hk_mono := fun _ _ _ _ h12 ↦ h12, β := 1, hβ := zero_le_one,
    v0 := 1, hv0 := zero_le_one, p := fun s ↦ (s - 1) ^ 2,
    hp_pos := fun _ hs ↦ sq_pos_of_pos (sub_pos.mpr hs),
    hp_mono := fun s₁ hs₁ _ _ h12 ↦ by have h1 : 0 < s₁ - 1 := sub_pos.mpr hs₁; nlinarith }

private noncomputable def linearTriangleConfig : AgentConfig 3 2
  | 0 => vec2 1 0
  | 1 => vec2 (-1 / 2) (Real.sqrt 3 / 2)
  | 2 => vec2 (-1 / 2) (-(Real.sqrt 3 / 2))

private lemma linearTriangle_spec :
    Function.Injective linearTriangleConfig ∧
    (∀ i : Fin 3, ‖linearTriangleConfig i‖ = 1) ∧
    (∀ i : Fin 3, conservativeForce linearTriangleParams linearTriangleConfig i =
      linearTriangleConfig i) := by
  have hw_s3 : 0 < wBump2 (Real.sqrt 3) := wBump2_spec.2.2.2.2.2
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdist : ∀ i j : Fin 3, i ≠ j →
      ‖linearTriangleConfig i - linearTriangleConfig j‖ = Real.sqrt 3 := fun i j hij ↦ by
    have hsq : ‖linearTriangleConfig i - linearTriangleConfig j‖ ^ 2 = 3 := by
      rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      have hne : i ≠ j := fun h ↦ hij (Fin.ext h)
      interval_cases i <;> interval_cases j <;> (first
        | exact False.elim (hne rfl)
        | (rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two];
           simp [linearTriangleConfig, vec2, abs_of_nonneg (Real.sqrt_nonneg 3)])) <;>
        nlinarith [hs3_sq]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · by_contra hne
    have hd0 : ‖linearTriangleConfig i - linearTriangleConfig j‖ = 0 := by
      rw [hij, sub_self, norm_zero]
    exact (Real.sqrt_pos.mpr (by norm_num)).ne' ((hdist i j hne).symm.trans hd0)
  · have hsq : ‖linearTriangleConfig i‖ ^ 2 = 1 := by
      fin_cases i <;>
        (rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two];
         simp [linearTriangleConfig, vec2, abs_of_nonneg (Real.sqrt_nonneg 3)]) <;>
        nlinarith [hs3_sq]
    nlinarith [norm_nonneg (linearTriangleConfig i)]
  · rw [conservativeForce_eq_sum_univ, Fin.sum_univ_three]
    have hA_mul : linearTriangleParams.A * linearTriangleParams.wC (Real.sqrt 3) = 1 / 3 := by
      change 1 / (3 * wBump2 (Real.sqrt 3)) * wBump2 (Real.sqrt 3) = 1 / 3
      field_simp [hw_s3.ne']
    fin_cases i <;> dsimp
    · rw [pairConservativeForce_self, pairConservativeForce_def, pairConservativeForce_def,
        hdist 0 1 (by decide), hdist 0 2 (by decide), hA_mul]
      dsimp only [linearTriangleConfig, vec2]; module
    · rw [pairConservativeForce_def, pairConservativeForce_self, pairConservativeForce_def,
        hdist 1 0 (by decide), hdist 1 2 (by decide), hA_mul]
      dsimp only [linearTriangleConfig, vec2]; module
    · rw [pairConservativeForce_def, pairConservativeForce_def, pairConservativeForce_self,
        hdist 2 0 (by decide), hdist 2 1 (by decide), hA_mul]
      dsimp only [linearTriangleConfig, vec2]; module

/-- Concrete non-vacuity witness for Example 2 in dimension
`d = 2` with `N = 3` agents arranged in a regular equilateral triangle. -/
theorem exists_linearPeriodicWobbler :
    ∃ (P : FlockingParams) (X₀ : AgentConfig 3 2) (w0 : AgentVec 2) (R : ℝ),
      0 < P.α ∧ 0 < P.β ∧ P.r0 = 0 ∧ (∀ s > 0, P.k s = s) ∧ Function.Injective X₀ ∧
      (∀ i : Fin 3, conservativeForce P X₀ i - P.α • X₀ i = 0) ∧
      w0 ≠ 0 ∧ ‖w0‖ ≤ P.v0 ∧ 0 < R ∧
      (∀ i : Fin 3, ‖X₀ i + (linearWobblerFreq P)⁻¹ • w0‖ ≤ R ∧
        ‖X₀ i - (linearWobblerFreq P)⁻¹ • w0‖ ≤ R) ∧
      IsWobbler P 0 X₀
        (fun t ↦ ((linearWobblerFreq P)⁻¹ * Real.sin (linearWobblerFreq P * t)) • w0)
        (fun t ↦ Real.cos (linearWobblerFreq P * t) • w0) := by
  obtain ⟨hX_inj, hX_norm, hcons⟩ := linearTriangle_spec
  let P := linearTriangleParams
  let X₀ := linearTriangleConfig
  let w0 : AgentVec 2 := vec2 1 0
  have heq : ∀ i : Fin 3, conservativeForce P X₀ i - P.α • X₀ i = 0 := fun i ↦ by
    rw [hcons i]; change X₀ i - (1 : ℝ) • X₀ i = 0; rw [one_smul, sub_self]
  have hw0_norm : ‖w0‖ = 1 := by
    have hsq : ‖w0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [w0, vec2]
    nlinarith [norm_nonneg w0]
  have hw0_nz : w0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hw0_norm]; exact one_ne_zero)
  have hfreq : linearWobblerFreq P = 1 := by
    rw [linearWobblerFreq_def]; change Real.sqrt (1 / 1) = 1; norm_num
  have hR : ∀ i : Fin 3, ‖X₀ i + (linearWobblerFreq P)⁻¹ • w0‖ ≤ 2 ∧
      ‖X₀ i - (linearWobblerFreq P)⁻¹ • w0‖ ≤ 2 := fun i ↦ by
    rw [hfreq, inv_one, one_smul]
    exact ⟨le_trans (norm_add_le _ _) (by rw [hX_norm i, hw0_norm]; norm_num),
      le_trans (norm_sub_le _ _) (by rw [hX_norm i, hw0_norm]; norm_num)⟩
  have hw0_le : ‖w0‖ ≤ P.v0 := hw0_norm.le
  refine ⟨P, X₀, w0, 2, by change (0 : ℝ) < 1; norm_num, by change (0 : ℝ) < 1; norm_num,
    rfl, fun _ _ ↦ rfl, hX_inj, heq, hw0_nz, hw0_le, by norm_num, hR, ?_⟩
  exact linearPeriodicWobbler_isWobbler P (by change (0 : ℝ) < 1; norm_num) rfl
    (fun _ _ ↦ rfl) hX_inj heq hw0_nz hw0_le (by norm_num) hR

/-- Concrete non-vacuity witness for `linearWobbler_isWobbler` with nonzero quasi-equilibrium
force `f⁰ ≠ 0`, zero initial velocity `w₀ = 0`, and positive initial time `t₀ > 0` in dimension
`d = 2` with `N = 3` agents. -/
theorem exists_linearNonzeroQuasiEquilibriumWobbler :
    ∃ (P : FlockingParams) (t₀ : ℝ) (X₀ : AgentConfig 3 2) (f0 w0 : AgentVec 2),
      0 < P.α ∧ 0 < P.β ∧ P.r0 = 0 ∧ (∀ s > 0, P.k s = s) ∧ 0 < t₀ ∧
      Function.Injective X₀ ∧
      (∀ i : Fin 3, conservativeForce P X₀ i - P.α • X₀ i = f0) ∧
      f0 ≠ 0 ∧ w0 = 0 ∧
      IsWobbler P t₀ X₀ (linearWobblerDisp P t₀ f0 w0) (linearWobblerVel P t₀ f0 w0) := by
  obtain ⟨htri_inj, htri_norm, htri_cons⟩ := linearTriangle_spec
  let P := linearTriangleParams
  let f0 : AgentVec 2 := vec2 (1 / 2) 0
  let X₀ : AgentConfig 3 2 := fun i ↦ linearTriangleConfig i + -f0
  have hα1 : P.α = 1 := rfl
  have hf0_norm : ‖f0‖ = 1 / 2 := by
    have hsq : ‖f0‖ ^ 2 = 1 / 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [f0, vec2]; norm_num
    nlinarith [norm_nonneg f0]
  have hf0_nz : f0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hf0_norm]; norm_num)
  have hX_inj : Function.Injective X₀ := fun i j hij ↦ htri_inj (add_right_cancel hij)
  have heq : ∀ i : Fin 3, conservativeForce P X₀ i - P.α • X₀ i = f0 := fun i ↦ by
    rw [show conservativeForce P X₀ i = conservativeForce P linearTriangleConfig i from
      conservativeForce_shift P linearTriangleConfig (-f0) i, htri_cons i, hα1, one_smul]
    module
  have hfreq : linearWobblerFreq P = 1 := by
    rw [linearWobblerFreq_def]; change Real.sqrt (1 / 1) = 1; norm_num
  have ha_le : ‖linearWobblerCoeffA P 1 f0 0‖ ≤ 1 / 2 := by
    rw [linearWobblerCoeffA, hfreq, hα1, inv_one, one_mul, smul_zero, sub_zero, neg_smul,
      norm_neg, norm_smul, Real.norm_eq_abs, hf0_norm]
    exact mul_le_of_le_one_left (by norm_num) (Real.abs_cos_le_one _)
  have hb_le : ‖linearWobblerCoeffB P 1 f0 0‖ ≤ 1 / 2 := by
    rw [linearWobblerCoeffB, hfreq, hα1, inv_one, smul_zero, zero_sub, one_mul, norm_neg,
      norm_smul, Real.norm_eq_abs, hf0_norm]
    exact mul_le_of_le_one_left (by norm_num) (Real.abs_sin_le_one _)
  have hw_le : ∀ t ≥ (1 : ℝ), ‖linearWobblerVel P 1 f0 0 t‖ ≤ P.v0 := fun t _ ↦ by
    have hbound := norm_linearWobblerVel_le P 1 f0 0 t
    rw [hfreq, one_mul] at hbound; change ‖linearWobblerVel P 1 f0 0 t‖ ≤ (1 : ℝ); linarith
  have hx_le : ∃ R > 0, ∀ t ≥ (1 : ℝ), ∀ i : Fin 3,
      ‖X₀ i + linearWobblerDisp P 1 f0 0 t‖ ≤ R := by
    refine ⟨3, by norm_num, fun t _ i ↦ ?_⟩
    have hXi : ‖X₀ i‖ ≤ 3 / 2 := le_trans (norm_add_le _ _)
      (by rw [norm_neg, htri_norm i, hf0_norm]; norm_num)
    have hdisp : ‖linearWobblerDisp P 1 f0 0 t‖ ≤ 3 / 2 := by
      have hbound := norm_linearWobblerDisp_le P 1 f0 0 t
      rw [hα1, inv_one, one_mul, hf0_norm] at hbound; linarith
    exact le_trans (norm_add_le _ _) (by linarith)
  exact ⟨P, 1, X₀, f0, 0, by change (0 : ℝ) < 1; norm_num, by change (0 : ℝ) < 1; norm_num,
    rfl, fun _ _ ↦ rfl, zero_lt_one, hX_inj, heq, hf0_nz, rfl,
    linearWobbler_isWobbler P (by change (0 : ℝ) < 1; norm_num) rfl (fun _ _ ↦ rfl)
      zero_le_one hX_inj heq (Or.inl hf0_nz) hw_le hx_le⟩

end

end Papers.arxiv_2311_05181
