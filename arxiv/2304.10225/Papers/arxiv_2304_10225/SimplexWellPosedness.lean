module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyeong-Ohk Bae, Seung Yeon Cho, Jane Yoo,
   Seok-Bae Yun, "Mathematical modeling of trend cycle: Fad, Fashion and Classic",
   arXiv:2304.10225 (v1), https://arxiv.org/abs/2304.10225. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_10225.Model

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Simplex Invariance and Pre-Transition Global Trajectory for the Trend-Cycle ODE

This module proves simplex invariance, inductive Picard–Lindelöf step-gluing on $[t_0, \infty)$,
global existence of the pre-transition trajectory $(S_1, I_1, R_1)$, and equilibrium
characterization when $t_* = 0$ for the rescaled trend-cycle system of Hyeong-Ohk Bae, Seung Yeon
Cho, Jane Yoo, and Seok-Bae Yun, *"Mathematical modeling of trend cycle: Fad, Fashion and Classic"*
(`arXiv:2304.10225v1`).

## Main declarations

- `Papers.arxiv_2304_10225.exists_global_trendField_sol`: global existence and simplex invariance
  on $[t_0, \infty)$ for the autonomous trend-cycle vector field `trendField`.
- `Papers.arxiv_2304_10225.exists_preTransition_global_sol`: global pre-transition trajectory
  $(S_1, I_1, R_1)$ on $[0, \infty)$ preserving `strictInSimplex`.
- `Papers.arxiv_2304_10225.equilibrium_of_transitionTimeEReal_eq_zero`: equilibrium property at
  $(S_0, I_0, R_0)$ whenever the transition time satisfies $t_* = 0$.

## Source correspondence

- Source file: `fashion_modelling_mono_-_20230201.tex`
  (`arXiv:2304.10225v1`), Section 2
  and Section 3:
  `exists_global_trendField_sol`, `exists_preTransition_global_sol`,
  `equilibrium_of_transitionTimeEReal_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology NNReal

namespace Papers.arxiv_2304_10225

/-! ### 1. Simplex Geometry, Box Bounds, and Lipschitz Calculus Helpers -/

/-- Three-compartment state vector `(S, I, R)` in `ℝ × ℝ × ℝ`. -/
abbrev StateVec := ℝ × ℝ × ℝ

/-- First coordinate projection of `HasDerivWithinAt` on `StateVec`. -/
theorem hasDerivWithinAt_fst {f : ℝ → StateVec} {v : StateVec} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f v s t) : HasDerivWithinAt (fun τ ↦ (f τ).1) v.1 s t := hf.fst

/-- Second coordinate projection of `HasDerivWithinAt` on `StateVec`. -/
theorem hasDerivWithinAt_snd1 {f : ℝ → StateVec} {v : StateVec} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f v s t) : HasDerivWithinAt (fun τ ↦ (f τ).2.1) v.2.1 s t := hf.snd.fst

/-- Third coordinate projection of `HasDerivWithinAt` on `StateVec`. -/
theorem hasDerivWithinAt_snd2 {f : ℝ → StateVec} {v : StateVec} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f v s t) : HasDerivWithinAt (fun τ ↦ (f τ).2.2) v.2.2 s t := hf.snd.snd

/-- First coordinate projection of `HasDerivAt` on `StateVec`. -/
theorem hasDerivAt_fst {f : ℝ → StateVec} {v : StateVec} {t : ℝ}
    (hf : HasDerivAt f v t) : HasDerivAt (fun τ ↦ (f τ).1) v.1 t := hf.fst

/-- Second coordinate projection of `HasDerivAt` on `StateVec`. -/
theorem hasDerivAt_snd1 {f : ℝ → StateVec} {v : StateVec} {t : ℝ}
    (hf : HasDerivAt f v t) : HasDerivAt (fun τ ↦ (f τ).2.1) v.2.1 t := hf.snd.fst

/-- Third coordinate projection of `HasDerivAt` on `StateVec`. -/
theorem hasDerivAt_snd2 {f : ℝ → StateVec} {v : StateVec} {t : ℝ}
    (hf : HasDerivAt f v t) : HasDerivAt (fun τ ↦ (f τ).2.2) v.2.2 t := hf.snd.snd

/-- Closed probability simplex `{ (S, I, R) | 0 ≤ S, 0 ≤ I, 0 ≤ R, S + I + R = 1 }`. -/
def inSimplex (x : StateVec) : Prop :=
  0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2 ∧ x.1 + x.2.1 + x.2.2 = 1

/-- Half-open simplex `{ (S, I, R) | 0 < S, 0 < I, 0 ≤ R, S + I + R = 1 }`. -/
def strictInSimplex (x : StateVec) : Prop :=
  0 < x.1 ∧ 0 < x.2.1 ∧ 0 ≤ x.2.2 ∧ x.1 + x.2.1 + x.2.2 = 1

/-- Every point in `strictInSimplex` lies in the closed simplex `inSimplex`. -/
theorem strictInSimplex.toInSimplex {x : StateVec} (hx : strictInSimplex x) :
    inSimplex x :=
  ⟨hx.1.le, hx.2.1.le, hx.2.2.1, hx.2.2.2⟩

/-- Cube `[-3, 3]^3` in `StateVec` used for local Lipschitz bounds. -/
def stateBox3 : Set StateVec :=
  {x : StateVec | |x.1| ≤ 3 ∧ |x.2.1| ≤ 3 ∧ |x.2.2| ≤ 3}

/-- Upper coordinate bounds `≤ 1` on `inSimplex`. -/
theorem inSimplex.bounds {x : StateVec} (hx : inSimplex x) :
    x.1 ≤ 1 ∧ x.2.1 ≤ 1 ∧ x.2.2 ≤ 1 := by
  rcases hx with ⟨h1, h2, h3, hsum⟩
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Absolute coordinate bounds `≤ 1` on `inSimplex`. -/
theorem inSimplex.abs_bounds {x : StateVec} (hx : inSimplex x) :
    |x.1| ≤ 1 ∧ |x.2.1| ≤ 1 ∧ |x.2.2| ≤ 1 := by
  have hb := hx.bounds
  rcases hx with ⟨h1, h2, h3, _⟩
  exact ⟨by rw [abs_of_nonneg h1]; exact hb.1,
    by rw [abs_of_nonneg h2]; exact hb.2.1,
    by rw [abs_of_nonneg h3]; exact hb.2.2⟩

/-- The closed ball of radius `2` around any simplex point lies inside `stateBox3`. -/
theorem closedBall_two_subset_stateBox3 {x₀ : StateVec} (hx₀ : inSimplex x₀) :
    Metric.closedBall x₀ 2 ⊆ stateBox3 := by
  intro z hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have h1 : |z.1 - x₀.1| ≤ 2 := (le_max_left _ _).trans hz
  have h2 : |z.2.1 - x₀.2.1| ≤ 2 := (le_max_left _ _).trans ((le_max_right _ _).trans hz)
  have h3 : |z.2.2 - x₀.2.2| ≤ 2 := (le_max_right _ _).trans ((le_max_right _ _).trans hz)
  have ha := hx₀.abs_bounds
  refine ⟨?_, ?_, ?_⟩
  · calc |z.1| = |(z.1 - x₀.1) + x₀.1| := by ring_nf
      _ ≤ |z.1 - x₀.1| + |x₀.1| := abs_add_le _ _
      _ ≤ 2 + 1 := add_le_add h1 ha.1
      _ = 3 := by norm_num
  · calc |z.2.1| = |(z.2.1 - x₀.2.1) + x₀.2.1| := by ring_nf
      _ ≤ |z.2.1 - x₀.2.1| + |x₀.2.1| := abs_add_le _ _
      _ ≤ 2 + 1 := add_le_add h2 ha.2.1
      _ = 3 := by norm_num
  · calc |z.2.2| = |(z.2.2 - x₀.2.2) + x₀.2.2| := by ring_nf
      _ ≤ |z.2.2 - x₀.2.2| + |x₀.2.2| := abs_add_le _ _
      _ ≤ 2 + 1 := add_le_add h3 ha.2.2
      _ = 3 := by norm_num

/-- Mean-value Lipschitz criterion on closed intervals `Set.Icc a b`. -/
theorem lipschitzOnWith_Icc_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ} {K : ℝ≥0}
    (hfc : ContinuousOn f (Set.Icc a b))
    (hff' : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hbound : ∀ x ∈ Set.Ioo a b, |f' x| ≤ K) :
    LipschitzOnWith K f (Set.Icc a b) := by
  have hle : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y → dist (f x) (f y) ≤ K * dist x y := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
        (hfc.mono (Set.Icc_subset_Icc hx.1 hy.2))
        fun z hz ↦ hff' z ⟨hx.1.trans_lt hz.1, hz.2.trans_le hy.2⟩
      have hdiff : f y - f x = f' c * (y - x) := by
        rw [hslope]; exact (div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')).symm
      rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (f x) (f y), abs_sub_comm x y, hdiff, abs_mul,
        abs_of_pos (sub_pos.mpr hlt)]
      exact mul_le_mul_of_nonneg_right (hbound c ⟨hx.1.trans_lt hc.1, hc.2.trans_le hy.2⟩)
        (sub_nonneg.mpr hlt.le)
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rcases le_total x y with hxy | hyx
  · exact hle x hx y hy hxy
  · rw [dist_comm, dist_comm x y]; exact hle y hy x hx hyx

/-- Mean-value Lipschitz criterion on closed rays `Set.Ici a`. -/
theorem lipschitzOnWith_Ici_of_hasDerivAt {f f' : ℝ → ℝ} {a : ℝ} {K : ℝ≥0}
    (hfc : ContinuousOn f (Set.Ici a))
    (hff' : ∀ x ∈ Set.Ioi a, HasDerivAt f (f' x) x)
    (hbound : ∀ x ∈ Set.Ioi a, |f' x| ≤ K) :
    LipschitzOnWith K f (Set.Ici a) := by
  have hle : ∀ x ∈ Set.Ici a, ∀ y ∈ Set.Ici a, x ≤ y → dist (f x) (f y) ≤ K * dist x y := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
        (hfc.mono fun z hz ↦ hx.trans hz.1) fun z hz ↦ hff' z (hx.trans_lt hz.1)
      have hdiff : f y - f x = f' c * (y - x) := by
        rw [hslope]; exact (div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')).symm
      rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (f x) (f y), abs_sub_comm x y, hdiff, abs_mul,
        abs_of_pos (sub_pos.mpr hlt)]
      exact mul_le_mul_of_nonneg_right (hbound c (hx.trans_lt hc.1)) (sub_nonneg.mpr hlt.le)
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rcases le_total x y with hxy | hyx
  · exact hle x hx y hy hxy
  · rw [dist_comm, dist_comm x y]; exact hle y hy x hx hyx

private lemma lipschitzWith_of_hasDerivAt {f f' : ℝ → ℝ} {K : ℝ≥0}
    (hff' : ∀ x, HasDerivAt f (f' x) x)
    (hbound : ∀ x, |f' x| ≤ K) :
    LipschitzWith K f := by
  have hle : ∀ x y : ℝ, x ≤ y → dist (f x) (f y) ≤ K * dist x y := by
    intro x y hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
        (fun z _ ↦ (hff' z).continuousAt.continuousWithinAt) fun z _ ↦ hff' z
      have hdiff : f y - f x = f' c * (y - x) := by
        rw [hslope]; exact (div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')).symm
      rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (f x) (f y), abs_sub_comm x y, hdiff, abs_mul,
        abs_of_pos (sub_pos.mpr hlt)]
      exact mul_le_mul_of_nonneg_right (hbound c) (sub_nonneg.mpr hlt.le)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rcases le_total x y with hxy | hyx
  · exact hle x y hxy
  · rw [dist_comm, dist_comm x y]; exact hle y x hyx

private lemma lipschitzWith_adoptionRate {m₁ m₂ ℓα : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    LipschitzWith ⟨m₁ * m₂, mul_nonneg hm₁.le hm₂.le⟩ (adoptionRate m₁ m₂ ℓα) := by
  refine lipschitzWith_of_hasDerivAt (hasDerivAt_adoptionRate m₁ m₂ ℓα) fun x ↦ ?_
  set e := Real.exp (-m₂ * (x - ℓα))
  have hden_pos : 0 < 1 + e := by linarith [Real.exp_pos (-m₂ * (x - ℓα))]
  have hfrac : e / (1 + e) ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hden_pos)).mpr (by nlinarith)
  rw [abs_of_nonneg (by positivity)]
  calc m₁ * m₂ * e / (1 + e) ^ 2
      = (m₁ * m₂) * (e / (1 + e) ^ 2) := by ring
    _ ≤ (m₁ * m₂) * 1 := mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = m₁ * m₂ := mul_one _

/-- Autonomous vector field of the rescaled trend-cycle ODE for rejection flux `φ`. -/
def trendField (m₁ m₂ ℓα δ : ℝ) (φ : ℝ → ℝ) (x : StateVec) : StateVec :=
  (-adoptionRate m₁ m₂ ℓα x.2.1 * x.2.1 * x.1 + δ * x.2.2,
   adoptionRate m₁ m₂ ℓα x.2.1 * x.2.1 * x.1 - φ x.2.1,
   φ x.2.1 - δ * x.2.2)

theorem trendField_def (m₁ m₂ ℓα δ : ℝ) (φ : ℝ → ℝ) :
    trendField m₁ m₂ ℓα δ φ = fun x : StateVec ↦
      (-adoptionRate m₁ m₂ ℓα x.2.1 * x.2.1 * x.1 + δ * x.2.2,
       adoptionRate m₁ m₂ ℓα x.2.1 * x.2.1 * x.1 - φ x.2.1,
       φ x.2.1 - δ * x.2.2) := rfl

@[simp, grind =] theorem trendField_apply (m₁ m₂ ℓα δ : ℝ) (φ : ℝ → ℝ) (x : StateVec) :
    trendField m₁ m₂ ℓα δ φ x =
      (-adoptionRate m₁ m₂ ℓα x.2.1 * x.2.1 * x.1 + δ * x.2.2,
       adoptionRate m₁ m₂ ℓα x.2.1 * x.2.1 * x.1 - φ x.2.1,
       φ x.2.1 - δ * x.2.2) := rfl

/-- Uniform bound and Lipschitz constant for `trendField` on `stateBox3`. -/
theorem exists_lipschitz_bound_trendField
    {m₁ m₂ ℓα δ Mφ : ℝ} {Kφ : ℝ≥0} {φ : ℝ → ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hδ : 0 ≤ δ) (hMφ : 0 ≤ Mφ)
    (hφ_bound : ∀ i ∈ Set.Icc (-3 : ℝ) 3, |φ i| ≤ Mφ)
    (hφ_lip : LipschitzOnWith Kφ φ (Set.Icc (-3 : ℝ) 3)) :
    ∃ L K : ℝ≥0, 0 < L ∧
      (∀ x ∈ stateBox3, ‖trendField m₁ m₂ ℓα δ φ x‖ ≤ L) ∧
      LipschitzOnWith K (trendField m₁ m₂ ℓα δ φ) stateBox3 := by
  let Mα : ℝ := 3 * m₁
  let Kα : ℝ := 3 * m₁ * m₂ + m₁
  let Lval : ℝ := 3 * Mα + Mφ + 3 * δ + 1
  let Kval : ℝ := 3 * Kα + Mα + Kφ + δ
  have hL_pos : 0 < Lval := by positivity
  have hK_nonneg : 0 ≤ Kval := by positivity
  refine ⟨⟨Lval, hL_pos.le⟩, ⟨Kval, hK_nonneg⟩, hL_pos, ?_, ?_⟩
  · intro x ⟨hs, hi, hr⟩
    have hi_mem : x.2.1 ∈ Set.Icc (-3 : ℝ) 3 := abs_le.mp hi
    have hα_abs : |adoptionRate m₁ m₂ ℓα x.2.1 * x.2.1| ≤ Mα := by
      rw [abs_mul, abs_of_pos (adoptionRate_pos hm₁)]
      have hα := adoptionRate_le (m₁ := m₁) (m₂ := m₂) (ℓα := ℓα) (x := x.2.1) hm₁.le
      dsimp [Mα]; nlinarith [abs_nonneg x.2.1]
    have h1 : |-adoptionRate m₁ m₂ ℓα x.2.1 * x.2.1 * x.1 + δ * x.2.2| ≤ Lval := by
      have heq : -adoptionRate m₁ m₂ ℓα x.2.1 * x.2.1 * x.1 + δ * x.2.2 =
          -(adoptionRate m₁ m₂ ℓα x.2.1 * x.2.1) * x.1 + δ * x.2.2 := by ring
      rw [heq]
      calc |-(adoptionRate m₁ m₂ ℓα x.2.1 * x.2.1) * x.1 + δ * x.2.2|
          ≤ |-(adoptionRate m₁ m₂ ℓα x.2.1 * x.2.1) * x.1| + |δ * x.2.2| := abs_add_le _ _
        _ = |adoptionRate m₁ m₂ ℓα x.2.1 * x.2.1| * |x.1| + δ * |x.2.2| := by
            simp only [abs_mul, abs_neg, abs_of_nonneg hδ]
        _ ≤ Mα * 3 + δ * 3 := add_le_add
            (mul_le_mul hα_abs hs (abs_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_left hr hδ)
        _ ≤ Lval := by dsimp [Lval]; linarith
    have h2 : |adoptionRate m₁ m₂ ℓα x.2.1 * x.2.1 * x.1 - φ x.2.1| ≤ Lval := by
      calc |adoptionRate m₁ m₂ ℓα x.2.1 * x.2.1 * x.1 - φ x.2.1|
          ≤ |adoptionRate m₁ m₂ ℓα x.2.1 * x.2.1 * x.1| + |φ x.2.1| := abs_sub _ _
        _ = |adoptionRate m₁ m₂ ℓα x.2.1 * x.2.1| * |x.1| + |φ x.2.1| := by rw [abs_mul]
        _ ≤ Mα * 3 + Mφ := add_le_add
            (mul_le_mul hα_abs hs (abs_nonneg _) (by positivity)) (hφ_bound x.2.1 hi_mem)
        _ ≤ Lval := by dsimp [Lval]; linarith
    have h3 : |φ x.2.1 - δ * x.2.2| ≤ Lval := by
      calc |φ x.2.1 - δ * x.2.2|
          ≤ |φ x.2.1| + |δ * x.2.2| := abs_sub _ _
        _ = |φ x.2.1| + δ * |x.2.2| := by rw [abs_mul, abs_of_nonneg hδ]
        _ ≤ Mφ + δ * 3 := add_le_add (hφ_bound x.2.1 hi_mem) (mul_le_mul_of_nonneg_left hr hδ)
        _ ≤ Lval := by dsimp [Lval]; linarith
    rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le h1 (max_le h2 h3)
  · refine LipschitzOnWith.of_dist_le_mul fun x ⟨hsx, hix, hrx⟩ y ⟨hsy, hiy, hry⟩ ↦ ?_
    have hix_mem : x.2.1 ∈ Set.Icc (-3 : ℝ) 3 := abs_le.mp hix
    have hiy_mem : y.2.1 ∈ Set.Icc (-3 : ℝ) 3 := abs_le.mp hiy
    have hds : |x.1 - y.1| ≤ dist x y := (le_max_left _ _).trans (dist_eq_norm x y).ge
    have hdi : |x.2.1 - y.2.1| ≤ dist x y :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (dist_eq_norm x y).ge)
    have hdr : |x.2.2 - y.2.2| ≤ dist x y :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (dist_eq_norm x y).ge)
    have hα_lip := (lipschitzWith_adoptionRate hm₁ hm₂ (ℓα := ℓα)).dist_le_mul x.2.1 y.2.1
    rw [Real.dist_eq, Real.dist_eq] at hα_lip
    change |adoptionRate m₁ m₂ ℓα x.2.1 - adoptionRate m₁ m₂ ℓα y.2.1| ≤
      m₁ * m₂ * |x.2.1 - y.2.1| at hα_lip
    set αx := adoptionRate m₁ m₂ ℓα x.2.1
    set αy := adoptionRate m₁ m₂ ℓα y.2.1
    have hαi_diff : |αx * x.2.1 - αy * y.2.1| ≤ Kα * dist x y := by
      calc |αx * x.2.1 - αy * y.2.1|
          = |(αx - αy) * x.2.1 + αy * (x.2.1 - y.2.1)| := by ring_nf
        _ ≤ |(αx - αy) * x.2.1| + |αy * (x.2.1 - y.2.1)| := abs_add_le _ _
        _ = |αx - αy| * |x.2.1| + αy * |x.2.1 - y.2.1| := by
            rw [abs_mul, abs_mul, abs_of_pos (adoptionRate_pos hm₁)]
        _ ≤ (m₁ * m₂ * |x.2.1 - y.2.1|) * 3 + m₁ * |x.2.1 - y.2.1| :=
            add_le_add (mul_le_mul hα_lip hix (abs_nonneg _) (by positivity))
              (mul_le_mul_of_nonneg_right (adoptionRate_le hm₁.le) (abs_nonneg _))
        _ = Kα * |x.2.1 - y.2.1| := by dsimp [Kα]; ring
        _ ≤ Kα * dist x y := mul_le_mul_of_nonneg_left hdi (by positivity)
    have hαis_diff : |αx * x.2.1 * x.1 - αy * y.2.1 * y.1| ≤ (3 * Kα + Mα) * dist x y := by
      have hαy_abs : |αy * y.2.1| ≤ Mα := by
        rw [abs_mul, abs_of_pos (adoptionRate_pos hm₁)]
        have hα := adoptionRate_le (m₁ := m₁) (m₂ := m₂) (ℓα := ℓα) (x := y.2.1) hm₁.le
        dsimp [Mα]; nlinarith [abs_nonneg y.2.1]
      calc |αx * x.2.1 * x.1 - αy * y.2.1 * y.1|
          = |(αx * x.2.1 - αy * y.2.1) * x.1 + (αy * y.2.1) * (x.1 - y.1)| := by ring_nf
        _ ≤ |(αx * x.2.1 - αy * y.2.1) * x.1| + |(αy * y.2.1) * (x.1 - y.1)| := abs_add_le _ _
        _ = |αx * x.2.1 - αy * y.2.1| * |x.1| + |αy * y.2.1| * |x.1 - y.1| := by
            rw [abs_mul, abs_mul]
        _ ≤ (Kα * dist x y) * 3 + Mα * dist x y :=
            add_le_add (mul_le_mul hαi_diff hsx (abs_nonneg _) (by positivity))
              (mul_le_mul hαy_abs hds (abs_nonneg _) (by positivity))
        _ = (3 * Kα + Mα) * dist x y := by ring
    have hφ_diff : |φ x.2.1 - φ y.2.1| ≤ Kφ * dist x y := by
      have hlip : |φ x.2.1 - φ y.2.1| ≤ Kφ * |x.2.1 - y.2.1| := by
        simpa [Real.dist_eq] using hφ_lip.dist_le_mul x.2.1 hix_mem y.2.1 hiy_mem
      exact hlip.trans (mul_le_mul_of_nonneg_left hdi Kφ.2)
    have hMα : 0 ≤ Mα := by dsimp [Mα]; positivity
    have hKα : 0 ≤ Kα := by dsimp [Kα]; positivity
    have hKφ : 0 ≤ (Kφ : ℝ) := Kφ.2
    have hdist0 : 0 ≤ dist x y := dist_nonneg
    have hd1 : |(-αx * x.2.1 * x.1 + δ * x.2.2) - (-αy * y.2.1 * y.1 + δ * y.2.2)| ≤
        Kval * dist x y := by
      calc |(-αx * x.2.1 * x.1 + δ * x.2.2) - (-αy * y.2.1 * y.1 + δ * y.2.2)|
          = |-(αx * x.2.1 * x.1 - αy * y.2.1 * y.1) + δ * (x.2.2 - y.2.2)| := by ring_nf
        _ ≤ |-(αx * x.2.1 * x.1 - αy * y.2.1 * y.1)| + |δ * (x.2.2 - y.2.2)| := abs_add_le _ _
        _ = |αx * x.2.1 * x.1 - αy * y.2.1 * y.1| + δ * |x.2.2 - y.2.2| := by
            rw [abs_neg, abs_mul, abs_of_nonneg hδ]
        _ ≤ (3 * Kα + Mα) * dist x y + δ * dist x y :=
            add_le_add hαis_diff (mul_le_mul_of_nonneg_left hdr hδ)
        _ ≤ Kval * dist x y := by
            have : 3 * Kα + Mα + δ ≤ Kval := by dsimp [Kval]; linarith
            nlinarith
    have hd2 : |(αx * x.2.1 * x.1 - φ x.2.1) - (αy * y.2.1 * y.1 - φ y.2.1)| ≤
        Kval * dist x y := by
      calc |(αx * x.2.1 * x.1 - φ x.2.1) - (αy * y.2.1 * y.1 - φ y.2.1)|
          = |(αx * x.2.1 * x.1 - αy * y.2.1 * y.1) - (φ x.2.1 - φ y.2.1)| := by ring_nf
        _ ≤ |αx * x.2.1 * x.1 - αy * y.2.1 * y.1| + |φ x.2.1 - φ y.2.1| := abs_sub _ _
        _ ≤ (3 * Kα + Mα) * dist x y + Kφ * dist x y := add_le_add hαis_diff hφ_diff
        _ ≤ Kval * dist x y := by
            have : 3 * Kα + Mα + Kφ ≤ Kval := by dsimp [Kval]; linarith
            nlinarith
    have hd3 : |(φ x.2.1 - δ * x.2.2) - (φ y.2.1 - δ * y.2.2)| ≤ Kval * dist x y := by
      calc |(φ x.2.1 - δ * x.2.2) - (φ y.2.1 - δ * y.2.2)|
          = |(φ x.2.1 - φ y.2.1) - δ * (x.2.2 - y.2.2)| := by ring_nf
        _ ≤ |φ x.2.1 - φ y.2.1| + |δ * (x.2.2 - y.2.2)| := abs_sub _ _
        _ = |φ x.2.1 - φ y.2.1| + δ * |x.2.2 - y.2.2| := by rw [abs_mul, abs_of_nonneg hδ]
        _ ≤ Kφ * dist x y + δ * dist x y :=
            add_le_add hφ_diff (mul_le_mul_of_nonneg_left hdr hδ)
        _ ≤ Kval * dist x y := by
            have : (Kφ : ℝ) + δ ≤ Kval := by dsimp [Kval]; linarith
            nlinarith
    rw [dist_eq_norm, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs,
      Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le hd1 (max_le hd2 hd3)

/-! ### 2. Simplex Invariance and Inductive Step-Gluing on `[t₀, ∞)` -/

private lemma trendField_simplex_invariance_Icc
    {m₁ m₂ ℓα δ Mφ a b : ℝ} {φ : ℝ → ℝ} {X : ℝ → StateVec}
    (hab : a < b) (hm₁ : 0 < m₁) (hδ : 0 ≤ δ)
    (hφ_pos : ∀ i > 0, 0 < φ i)
    (hφ_bound : ∀ i ∈ Set.Icc (-3 : ℝ) 3, |φ i| ≤ Mφ * |i|)
    (hX : ∀ t ∈ Set.Icc a b, HasDerivWithinAt X (trendField m₁ m₂ ℓα δ φ (X t)) (Set.Icc a b) t)
    (ha : strictInSimplex (X a)) :
    (∀ t ∈ Set.Icc a b, strictInSimplex (X t)) ∧
      (∀ t ∈ Set.Ioc a b, 0 < (X t).2.2) := by
  have hcont : ContinuousOn X (Set.Icc a b) := fun t ht ↦ (hX t ht).continuousWithinAt
  have hsum : ∀ t ∈ Set.Icc a b, (X t).1 + (X t).2.1 + (X t).2.2 = 1 := by
    have hd0 : ∀ t ∈ Set.Icc a b,
        HasDerivWithinAt (fun τ ↦ (X τ).1 + (X τ).2.1 + (X τ).2.2) 0 (Set.Icc a b) t := by
      intro t ht
      have h123 := (hasDerivWithinAt_fst (hX t ht)).add
        ((hasDerivWithinAt_snd1 (hX t ht)).add (hasDerivWithinAt_snd2 (hX t ht)))
      have hzero : (trendField m₁ m₂ ℓα δ φ (X t)).1 +
          ((trendField m₁ m₂ ℓα δ φ (X t)).2.1 + (trendField m₁ m₂ ℓα δ φ (X t)).2.2) = 0 := by
        unfold trendField; ring
      rw [hzero] at h123
      have hfn : ((fun τ ↦ (X τ).1) + ((fun τ ↦ (X τ).2.1) + fun τ ↦ (X τ).2.2)) =
          fun τ ↦ (X τ).1 + (X τ).2.1 + (X τ).2.2 := by
        ext τ
        simp [add_assoc]
      rwa [hfn] at h123
    have hdiff : DifferentiableOn ℝ (fun τ ↦ (X τ).1 + (X τ).2.1 + (X τ).2.2) (Set.Icc a b) :=
      fun t ht ↦ (hd0 t ht).differentiableWithinAt
    have hfd : ∀ t ∈ Set.Icc a b,
        fderivWithin ℝ (fun τ ↦ (X τ).1 + (X τ).2.1 + (X τ).2.2) (Set.Icc a b) t = 0 := by
      intro t ht
      simp [(hd0 t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hab t ht)]
    intro t ht
    rw [Convex.is_const_of_fderivWithin_eq_zero (convex_Icc a b) hdiff hfd ht
      ⟨le_rfl, hab.le⟩, ha.2.2.2]
  have hSI_pos : ∀ t ∈ Set.Icc a b, 0 < (X t).1 ∧ 0 < (X t).2.1 := by
    by_contra hnot
    push Not at hnot
    let Z : Set ℝ := Set.Icc a b ∩ (fun t ↦ min (X t).1 (X t).2.1) ⁻¹' Set.Iic 0
    have hZ_ne : Z.Nonempty := by
      obtain ⟨t, ht, hle⟩ := hnot
      refine ⟨t, ht, ?_⟩
      simp only [Set.mem_preimage, Set.mem_Iic, min_le_iff]
      by_cases hS : (X t).1 ≤ 0
      · exact Or.inl hS
      · exact Or.inr (hle (not_le.mp hS))
    have hZ_cont : ContinuousOn (fun t ↦ min (X t).1 (X t).2.1) (Set.Icc a b) :=
      fun t ht ↦ ((hcont t ht).fst).min ((hcont t ht).snd.fst)
    have hZ_closed : IsClosed Z := hZ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    let t₁ := sInf Z
    have ht₁_mem : t₁ ∈ Z := hZ_closed.csInf_mem hZ_ne ⟨a, fun _ (h : _ ∈ Z) ↦ h.1.1⟩
    have ha_not : a ∉ Z := by
      simp only [Z, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, min_le_iff, not_and, not_or]
      intro _
      exact ⟨not_le.mpr ha.1, not_le.mpr ha.2.1⟩
    have hat₁ : a < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h ↦ ha_not (h ▸ ht₁_mem)
    have hsub₁ : Set.Icc a t₁ ⊆ Set.Icc a b := Set.Icc_subset_Icc_right ht₁_mem.1.2
    have hpos_left : ∀ t ∈ Set.Ico a t₁, 0 < (X t).1 ∧ 0 < (X t).2.1 := by
      intro t ht
      have ht_not : t ∉ Z := fun hz ↦ (csInf_le ⟨a, fun _ (h : _ ∈ Z) ↦ h.1.1⟩ hz).not_gt ht.2
      have ht_icc : t ∈ Set.Icc a b := hsub₁ ⟨ht.1, ht.2.le⟩
      simp only [Z, Set.mem_inter_iff, ht_icc, true_and, Set.mem_preimage, Set.mem_Iic,
        min_le_iff, not_or, not_le] at ht_not
      exact ht_not
    have hR_mono : StrictMonoOn (fun t ↦ (X t).2.2 * Real.exp (δ * (t - a))) (Set.Icc a t₁) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos
        (f' := fun t ↦ φ (X t).2.1 * Real.exp (δ * (t - a))) (convex_Icc a t₁) ?_ ?_ ?_
      · refine ContinuousOn.mul (fun t ht ↦ ((hcont t (hsub₁ ht)).snd.snd).mono hsub₁) ?_
        exact (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
      · intro t ht
        rw [interior_Icc] at ht
        have ht_nhds : Set.Icc a b ∈ 𝓝 t :=
          Icc_mem_nhds ht.1 (ht.2.trans_le ht₁_mem.1.2)
        have hdR : HasDerivAt (fun τ ↦ (X τ).2.2) (φ (X t).2.1 - δ * (X t).2.2) t :=
          (hasDerivWithinAt_snd2 (hX t (hsub₁ ⟨ht.1.le, ht.2.le⟩))).hasDerivAt ht_nhds
        have hexp : HasDerivAt (fun τ ↦ Real.exp (δ * (τ - a)))
            (δ * Real.exp (δ * (t - a))) t := by
          simpa [mul_comm] using (((hasDerivAt_id t).sub_const a).const_mul δ).exp
        convert (hdR.mul hexp).hasDerivWithinAt using 1; ring
      · intro t ht
        rw [interior_Icc] at ht
        exact mul_pos (hφ_pos _ (hpos_left t ⟨ht.1.le, ht.2⟩).2) (Real.exp_pos _)
    have hR_nonneg : ∀ t ∈ Set.Icc a t₁, 0 ≤ (X t).2.2 := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · exact ha.2.2.1
      · have hlt := hR_mono ⟨le_rfl, hat₁.le⟩ ht hgt
        simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at hlt
        exact (pos_of_mul_pos_left (ha.2.2.1.trans_lt hlt) (Real.exp_pos _).le).le
    have hSI_le_one : ∀ t ∈ Set.Ico a t₁, (X t).1 ≤ 1 ∧ (X t).2.1 ≤ 1 := by
      intro t ht
      have hp := hpos_left t ht
      have hr := hR_nonneg t ⟨ht.1, ht.2.le⟩
      have hs := hsum t (hsub₁ ⟨ht.1, ht.2.le⟩)
      exact ⟨by linarith, by linarith⟩
    have hS_mono : MonotoneOn (fun t ↦ (X t).1 * Real.exp (m₁ * (t - a))) (Set.Icc a t₁) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun t ↦
          (-adoptionRate m₁ m₂ ℓα (X t).2.1 * (X t).2.1 * (X t).1 + δ * (X t).2.2 + m₁ * (X t).1) *
            Real.exp (m₁ * (t - a)))
        (convex_Icc a t₁) ?_ ?_ ?_
      · refine ContinuousOn.mul (fun t ht ↦ ((hcont t (hsub₁ ht)).fst).mono hsub₁) ?_
        exact (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
      · intro t ht
        rw [interior_Icc] at ht
        have ht_nhds : Set.Icc a b ∈ 𝓝 t :=
          Icc_mem_nhds ht.1 (ht.2.trans_le ht₁_mem.1.2)
        have hdS : HasDerivAt (fun τ ↦ (X τ).1)
            (-adoptionRate m₁ m₂ ℓα (X t).2.1 * (X t).2.1 * (X t).1 + δ * (X t).2.2) t :=
          (hasDerivWithinAt_fst (hX t (hsub₁ ⟨ht.1.le, ht.2.le⟩))).hasDerivAt ht_nhds
        have hexp : HasDerivAt (fun τ ↦ Real.exp (m₁ * (τ - a)))
            (m₁ * Real.exp (m₁ * (t - a))) t := by
          simpa [mul_comm] using (((hasDerivAt_id t).sub_const a).const_mul m₁).exp
        convert (hdS.mul hexp).hasDerivWithinAt using 1; ring
      · intro t ht
        rw [interior_Icc] at ht
        have hp := hpos_left t ⟨ht.1.le, ht.2⟩
        have hle := hSI_le_one t ⟨ht.1.le, ht.2⟩
        have hr := hR_nonneg t ⟨ht.1.le, ht.2.le⟩
        have hα_le : adoptionRate m₁ m₂ ℓα (X t).2.1 * (X t).2.1 ≤ m₁ := by
          nlinarith [adoptionRate_le (m₁ := m₁) (m₂ := m₂) (ℓα := ℓα) (x := (X t).2.1) hm₁.le]
        have hcoef : 0 ≤ -adoptionRate m₁ m₂ ℓα (X t).2.1 * (X t).2.1 * (X t).1 +
            δ * (X t).2.2 + m₁ * (X t).1 := by
          nlinarith [mul_nonneg hδ hr]
        exact mul_nonneg hcoef (Real.exp_pos _).le
    have hI_mono : MonotoneOn (fun t ↦ (X t).2.1 * Real.exp (Mφ * (t - a))) (Set.Icc a t₁) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun t ↦
          (adoptionRate m₁ m₂ ℓα (X t).2.1 * (X t).2.1 * (X t).1 - φ (X t).2.1 + Mφ * (X t).2.1) *
            Real.exp (Mφ * (t - a)))
        (convex_Icc a t₁) ?_ ?_ ?_
      · refine ContinuousOn.mul (fun t ht ↦ ((hcont t (hsub₁ ht)).snd.fst).mono hsub₁) ?_
        exact (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
      · intro t ht
        rw [interior_Icc] at ht
        have ht_nhds : Set.Icc a b ∈ 𝓝 t :=
          Icc_mem_nhds ht.1 (ht.2.trans_le ht₁_mem.1.2)
        have hdI : HasDerivAt (fun τ ↦ (X τ).2.1)
            (adoptionRate m₁ m₂ ℓα (X t).2.1 * (X t).2.1 * (X t).1 - φ (X t).2.1) t :=
          (hasDerivWithinAt_snd1 (hX t (hsub₁ ⟨ht.1.le, ht.2.le⟩))).hasDerivAt ht_nhds
        have hexp : HasDerivAt (fun τ ↦ Real.exp (Mφ * (τ - a)))
            (Mφ * Real.exp (Mφ * (t - a))) t := by
          simpa [mul_comm] using (((hasDerivAt_id t).sub_const a).const_mul Mφ).exp
        convert (hdI.mul hexp).hasDerivWithinAt using 1; ring
      · intro t ht
        rw [interior_Icc] at ht
        have hp := hpos_left t ⟨ht.1.le, ht.2⟩
        have hle := hSI_le_one t ⟨ht.1.le, ht.2⟩
        have hb := hφ_bound (X t).2.1 ⟨by linarith, by linarith⟩
        rw [abs_of_pos hp.2] at hb
        have hφ_le : φ (X t).2.1 ≤ Mφ * (X t).2.1 := (le_abs_self _).trans hb
        have hα_nonneg : 0 ≤ adoptionRate m₁ m₂ ℓα (X t).2.1 * (X t).2.1 * (X t).1 :=
          mul_nonneg (mul_nonneg (adoptionRate_pos hm₁).le hp.2.le) hp.1.le
        exact mul_nonneg (by linarith) (Real.exp_pos _).le
    have ht₁_S : 0 < (X t₁).1 := by
      have hle := hS_mono ⟨le_rfl, hat₁.le⟩ ⟨hat₁.le, le_rfl⟩ hat₁.le
      simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at hle
      exact pos_of_mul_pos_left (ha.1.trans_le hle) (Real.exp_pos _).le
    have ht₁_I : 0 < (X t₁).2.1 := by
      have hle := hI_mono ⟨le_rfl, hat₁.le⟩ ⟨hat₁.le, le_rfl⟩ hat₁.le
      simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at hle
      exact pos_of_mul_pos_left (ha.2.1.trans_le hle) (Real.exp_pos _).le
    rcases min_le_iff.mp ht₁_mem.2 with hbad | hbad
    · exact ht₁_S.not_ge hbad
    · exact ht₁_I.not_ge hbad
  have hR_mono_all : StrictMonoOn (fun t ↦ (X t).2.2 * Real.exp (δ * (t - a))) (Set.Icc a b) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos
      (f' := fun t ↦ φ (X t).2.1 * Real.exp (δ * (t - a))) (convex_Icc a b) ?_ ?_ ?_
    · refine ContinuousOn.mul (fun t ht ↦ (hcont t ht).snd.snd) ?_
      exact (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      have hdR : HasDerivAt (fun τ ↦ (X τ).2.2) (φ (X t).2.1 - δ * (X t).2.2) t :=
        (hasDerivWithinAt_snd2 (hX t ⟨ht.1.le, ht.2.le⟩)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      have hexp : HasDerivAt (fun τ ↦ Real.exp (δ * (τ - a))) (δ * Real.exp (δ * (t - a))) t := by
        simpa [mul_comm] using (((hasDerivAt_id t).sub_const a).const_mul δ).exp
      convert (hdR.mul hexp).hasDerivWithinAt using 1; ring
    · intro t ht
      rw [interior_Icc] at ht
      exact mul_pos (hφ_pos _ (hSI_pos t ⟨ht.1.le, ht.2.le⟩).2) (Real.exp_pos _)
  have hR_pos_ioc : ∀ t ∈ Set.Ioc a b, 0 < (X t).2.2 := by
    intro t ht
    have hlt := hR_mono_all ⟨le_rfl, hab.le⟩ ⟨ht.1.le, ht.2⟩ ht.1
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at hlt
    exact pos_of_mul_pos_left (ha.2.2.1.trans_lt hlt) (Real.exp_pos _).le
  refine ⟨fun t ht ↦ ?_, hR_pos_ioc⟩
  have hR0 : 0 ≤ (X t).2.2 := by
    rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · exact ha.2.2.1
    · exact (hR_pos_ioc t ⟨hgt, ht.2⟩).le
  exact ⟨(hSI_pos t ht).1, (hSI_pos t ht).2, hR0, hsum t ht⟩

/-- Global forward existence and simplex invariance for `trendField` on `[t₀, ∞)`. -/
theorem exists_global_trendField_sol
    {m₁ m₂ ℓα δ Mφ : ℝ} {Kφ : ℝ≥0} {φ : ℝ → ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hδ : 0 ≤ δ) (hMφ : 0 ≤ Mφ)
    (hφ_pos : ∀ i > 0, 0 < φ i)
    (hφ_bound : ∀ i ∈ Set.Icc (-3 : ℝ) 3, |φ i| ≤ Mφ * |i|)
    (hφ_lip : LipschitzOnWith Kφ φ (Set.Icc (-3 : ℝ) 3))
    (t₀ : ℝ) (x₀ : StateVec) (hx₀ : strictInSimplex x₀) :
    ∃ X : ℝ → StateVec,
      X t₀ = x₀ ∧
      (∀ t ∈ Set.Ici t₀, HasDerivWithinAt X (trendField m₁ m₂ ℓα δ φ (X t)) (Set.Ici t₀) t) ∧
      (∀ t ∈ Set.Ioi t₀, HasDerivAt X (trendField m₁ m₂ ℓα δ φ (X t)) t) ∧
      (∀ t ∈ Set.Ici t₀, strictInSimplex (X t) ∧ (t₀ < t → 0 < (X t).2.2)) := by
  have hφ_abs : ∀ i ∈ Set.Icc (-3 : ℝ) 3, |φ i| ≤ Mφ * 3 := fun i hi ↦
    (hφ_bound i hi).trans (mul_le_mul_of_nonneg_left (abs_le.mpr hi) hMφ)
  obtain ⟨L, K, hL_pos, hL_bound, hK_lip⟩ :=
    exists_lipschitz_bound_trendField hm₁ hm₂ hδ (by positivity) hφ_abs hφ_lip
  let h : ℝ := 1 / (L : ℝ)
  have hh_pos : 0 < h := one_div_pos.mpr (NNReal.coe_pos.mpr hL_pos)
  have hstep : ∀ (τ : ℝ) (x : StateVec) (_ : strictInSimplex x),
      ∃ γ : ℝ → StateVec,
        γ τ = x ∧
        (∀ t ∈ Set.Icc τ (τ + h),
          HasDerivWithinAt γ (trendField m₁ m₂ ℓα δ φ (γ t)) (Set.Icc τ (τ + h)) t) ∧
        (∀ t ∈ Set.Icc τ (τ + h), strictInSimplex (γ t)) ∧
        (∀ t ∈ Set.Ioc τ (τ + h), 0 < (γ t).2.2) := by
    intro τ x hx
    have hpl : IsPicardLindelof (fun _ ↦ trendField m₁ m₂ ℓα δ φ)
        (tmin := τ) (tmax := τ + h) ⟨τ, le_rfl, by linarith⟩ x 2 0 L K := by
      refine IsPicardLindelof.of_time_independent ?_ ?_ ?_
      · intro z hz
        exact hL_bound z (closedBall_two_subset_stateBox3 hx.toInSimplex hz)
      · exact hK_lip.mono (closedBall_two_subset_stateBox3 hx.toInSimplex)
      · simp only [add_sub_cancel_left, sub_self, max_eq_left hh_pos.le,
          NNReal.coe_ofNat, NNReal.coe_zero, sub_zero, h]
        rw [mul_one_div_cancel (NNReal.coe_ne_zero.mpr hL_pos.ne')]
        norm_num
    obtain ⟨γ, hγ0, hγd⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    obtain ⟨hinv, hRpos⟩ := trendField_simplex_invariance_Icc (by linarith) hm₁ hδ
      hφ_pos hφ_bound hγd (hγ0.symm ▸ hx)
    exact ⟨γ, hγ0, hγd, hinv, hRpos⟩
  let StepState := {x : StateVec // strictInSimplex x}
  have hstep' : ∀ (n : ℕ) (s : StepState), ∃ γ : ℝ → StateVec,
      γ (t₀ + n * h) = s.1 ∧
      (∀ t ∈ Set.Icc (t₀ + n * h) (t₀ + (n + 1 : ℕ) * h),
        HasDerivWithinAt γ (trendField m₁ m₂ ℓα δ φ (γ t))
          (Set.Icc (t₀ + n * h) (t₀ + (n + 1 : ℕ) * h)) t) ∧
      (∀ t ∈ Set.Icc (t₀ + n * h) (t₀ + (n + 1 : ℕ) * h), strictInSimplex (γ t)) ∧
      (∀ t ∈ Set.Ioc (t₀ + n * h) (t₀ + (n + 1 : ℕ) * h), 0 < (γ t).2.2) := by
    intro n s
    have heq_end : (t₀ + n * h) + h = t₀ + (n + 1 : ℕ) * h := by push_cast; ring
    simpa only [heq_end] using hstep (t₀ + n * h) s.1 s.2
  let nextCurve : ℕ → StepState → ℝ → StateVec := fun n s ↦ Classical.choose (hstep' n s)
  have hnext_spec : ∀ (n : ℕ) (s : StepState),
      nextCurve n s (t₀ + n * h) = s.1 ∧
      (∀ t ∈ Set.Icc (t₀ + n * h) (t₀ + (n + 1 : ℕ) * h),
        HasDerivWithinAt (nextCurve n s) (trendField m₁ m₂ ℓα δ φ (nextCurve n s t))
          (Set.Icc (t₀ + n * h) (t₀ + (n + 1 : ℕ) * h)) t) ∧
      (∀ t ∈ Set.Icc (t₀ + n * h) (t₀ + (n + 1 : ℕ) * h), strictInSimplex (nextCurve n s t)) ∧
      (∀ t ∈ Set.Ioc (t₀ + n * h) (t₀ + (n + 1 : ℕ) * h), 0 < (nextCurve n s t).2.2) :=
    fun n s ↦ Classical.choose_spec (hstep' n s)
  let states : ℕ → StepState := Nat.rec ⟨x₀, hx₀⟩ fun n s ↦
    ⟨nextCurve n s (t₀ + (n + 1 : ℕ) * h),
      (hnext_spec n s).2.2.1 _ ⟨by push_cast; linarith, le_rfl⟩⟩
  let curves : ℕ → ℝ → StateVec := fun n ↦ nextCurve n (states n)
  let X : ℝ → StateVec := fun t ↦ curves ⌊(t - t₀) / h⌋₊ t
  have hfloor_mem : ∀ {t : ℝ}, t₀ ≤ t →
      t ∈ Set.Ico (t₀ + ⌊(t - t₀) / h⌋₊ * h) (t₀ + (⌊(t - t₀) / h⌋₊ + 1 : ℕ) * h) := by
    intro t ht
    have hq_nonneg : 0 ≤ (t - t₀) / h := div_nonneg (sub_nonneg.mpr ht) hh_pos.le
    have hle : (⌊(t - t₀) / h⌋₊ : ℝ) ≤ (t - t₀) / h := Nat.floor_le hq_nonneg
    have hlt : (t - t₀) / h < (⌊(t - t₀) / h⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    refine ⟨?_, ?_⟩
    · have := (le_div_iff₀ hh_pos).mp hle
      linarith
    · have := (div_lt_iff₀ hh_pos).mp hlt
      push_cast
      linarith
  have hfloor_eq_of_mem : ∀ {n : ℕ} {t : ℝ},
      t ∈ Set.Ico (t₀ + n * h) (t₀ + (n + 1 : ℕ) * h) → ⌊(t - t₀) / h⌋₊ = n := by
    intro n t ht
    have hnonneg : 0 ≤ t - t₀ := by
      have := mul_nonneg (Nat.cast_nonneg n) hh_pos.le
      linarith [ht.1]
    rw [Nat.floor_eq_iff (div_nonneg hnonneg hh_pos.le)]
    refine ⟨(le_div_iff₀ hh_pos).mpr (by linarith [ht.1]), (div_lt_iff₀ hh_pos).mpr ?_⟩
    have ht2 := ht.2
    push_cast at ht2
    linarith
  have hX0 : X t₀ = x₀ := by
    simpa [X, curves, states] using (hnext_spec 0 (states 0)).1
  have hX_at : ∀ t ∈ Set.Ioi t₀, HasDerivAt X (trendField m₁ m₂ ℓα δ φ (X t)) t := by
    intro t ht
    have hmem := hfloor_mem ht.out.le
    have hcurve := (hnext_spec ⌊(t - t₀) / h⌋₊ (states ⌊(t - t₀) / h⌋₊)).2.1 t
      ⟨hmem.1, hmem.2.le⟩
    rcases eq_or_lt_of_le hmem.1 with heq_left | hgt_left
    · have hn0 : ⌊(t - t₀) / h⌋₊ ≠ 0 := by
        intro h0
        rw [h0, Nat.cast_zero, zero_mul, add_zero] at heq_left
        linarith [ht.out]
      obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      have h_eq_end : t₀ + ((k + 1 : ℕ) : ℝ) * h = t := by
        rw [← Nat.succ_eq_add_one, ← hk_eq]
        exact heq_left
      have h_eq_end' : t₀ + (↑k + 1) * h = t := by simpa using h_eq_end
      have h_junction : curves (k + 1) t = curves k t := by
        rw [← h_eq_end]
        exact (hnext_spec (k + 1) (states (k + 1))).1
      have h_xt : X t = curves (k + 1) t := by simp only [X, hk_eq]
      have hleft_congr : Set.EqOn X (curves k)
          (Set.Icc (t₀ + k * h) (t₀ + (k + 1 : ℕ) * h)) := by
        intro τ hτ
        rcases eq_or_lt_of_le hτ.2 with heq_r | hlt_r
        · rw [heq_r, h_eq_end, h_xt, h_junction]
        · simp only [X, hfloor_eq_of_mem ⟨hτ.1, hlt_r⟩]
      have hleft_nhds : Set.Icc (t₀ + k * h) (t₀ + (k + 1 : ℕ) * h) ∈ 𝓝[Set.Iic t] t := by
        refine Filter.mem_of_superset
          (inter_mem_nhdsWithin (Set.Iic t)
            (Ioo_mem_nhds (a := t - h) (b := t + h) (by linarith) (by linarith))) ?_
        intro τ hτ
        have hτ1 : τ ≤ t := hτ.1
        have hτ2 : t - h < τ ∧ τ < t + h := hτ.2
        push_cast
        exact ⟨by linarith, by linarith⟩
      have hleft_d : HasDerivWithinAt X (trendField m₁ m₂ ℓα δ φ (X t)) (Set.Iic t) t := by
        have hk : HasDerivWithinAt (curves k) (trendField m₁ m₂ ℓα δ φ (curves k t))
            (Set.Icc (t₀ + k * h) (t₀ + (k + 1 : ℕ) * h)) t :=
          (hnext_spec k (states k)).2.1 t ⟨by linarith, by linarith⟩
        rw [← h_junction, ← h_xt] at hk
        exact (hk.congr_of_mem hleft_congr
          (by rw [h_eq_end]; exact ⟨by linarith, le_rfl⟩)).mono_of_mem_nhdsWithin hleft_nhds
      have hright_congr : Set.EqOn X (curves (k + 1))
          (Set.Ico (t₀ + (k + 1 : ℕ) * h) (t₀ + (k + 2 : ℕ) * h)) :=
        fun τ hτ ↦ by simp only [X, hfloor_eq_of_mem hτ]
      have hright_nhds : Set.Ico (t₀ + (k + 1 : ℕ) * h) (t₀ + (k + 2 : ℕ) * h) ∈
          𝓝[Set.Ici t] t := by
        refine Filter.mem_of_superset
          (inter_mem_nhdsWithin (Set.Ici t)
            (Ioo_mem_nhds (a := t - h) (b := t + h) (by linarith) (by linarith))) ?_
        intro τ hτ
        have hτ1 : t ≤ τ := hτ.1
        have hτ2 : t - h < τ ∧ τ < t + h := hτ.2
        push_cast
        exact ⟨by linarith, by linarith⟩
      have hright_d : HasDerivWithinAt X (trendField m₁ m₂ ℓα δ φ (X t)) (Set.Ici t) t := by
        have hk1 : HasDerivWithinAt (curves (k + 1))
            (trendField m₁ m₂ ℓα δ φ (curves (k + 1) t))
            (Set.Ico (t₀ + (k + 1 : ℕ) * h) (t₀ + (k + 2 : ℕ) * h)) t :=
          ((hnext_spec (k + 1) (states (k + 1))).2.1 t
            ⟨by linarith, by push_cast; linarith⟩).mono Set.Ico_subset_Icc_self
        rw [← h_xt] at hk1
        exact (hk1.congr_of_mem hright_congr
          (by rw [h_eq_end]; refine ⟨le_rfl, ?_⟩; push_cast; linarith)).mono_of_mem_nhdsWithin
            hright_nhds
      have hunion := hleft_d.union hright_d
      rw [Set.Iic_union_Ici] at hunion
      exact hasDerivWithinAt_univ.mp hunion
    · have hioo_nhds : Set.Ioo (t₀ + ⌊(t - t₀) / h⌋₊ * h)
          (t₀ + (⌊(t - t₀) / h⌋₊ + 1 : ℕ) * h) ∈ 𝓝 t :=
        Ioo_mem_nhds hgt_left hmem.2
      have hcongr : Set.EqOn X (curves ⌊(t - t₀) / h⌋₊)
          (Set.Ioo (t₀ + ⌊(t - t₀) / h⌋₊ * h) (t₀ + (⌊(t - t₀) / h⌋₊ + 1 : ℕ) * h)) :=
        fun τ hτ ↦ by simp only [X, hfloor_eq_of_mem ⟨hτ.1.le, hτ.2⟩]
      have hd_at : HasDerivAt (curves ⌊(t - t₀) / h⌋₊)
          (trendField m₁ m₂ ℓα δ φ (curves ⌊(t - t₀) / h⌋₊ t)) t :=
        hcurve.hasDerivAt (Icc_mem_nhds hgt_left hmem.2)
      have hxt : X t = curves ⌊(t - t₀) / h⌋₊ t := rfl
      rw [hxt]
      exact hd_at.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hioo_nhds hcongr)
  refine ⟨X, hX0, ?_, hX_at, ?_⟩
  · intro t ht
    rcases eq_or_lt_of_le ht with rfl | hgt
    · have hnhds : Set.Ico (t₀ + (0 : ℕ) * h) (t₀ + (1 : ℕ) * h) ∈ 𝓝[Set.Ici t₀] t₀ := by
        refine Filter.mem_of_superset
          (inter_mem_nhdsWithin (Set.Ici t₀)
            (Ioo_mem_nhds (a := t₀ - h) (b := t₀ + h) (by linarith) (by linarith))) ?_
        intro τ hτ
        have hτ1 : t₀ ≤ τ := hτ.1
        have hτ2 : t₀ - h < τ ∧ τ < t₀ + h := hτ.2
        simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul, Set.mem_Ico]
        exact ⟨hτ1, hτ2.2⟩
      have hcongr : Set.EqOn X (curves 0) (Set.Ico (t₀ + (0 : ℕ) * h) (t₀ + (1 : ℕ) * h)) :=
        fun τ hτ ↦ by simp only [X, hfloor_eq_of_mem hτ]
      have h0_mem : t₀ ∈ Set.Ico (t₀ + (0 : ℕ) * h) (t₀ + (1 : ℕ) * h) := by
        simp [hh_pos]
      have hX_0 : X t₀ = curves 0 t₀ := by simp [X]
      have hd0 := ((hnext_spec 0 (states 0)).2.1 t₀ (Set.Ico_subset_Icc_self h0_mem)).mono
        Set.Ico_subset_Icc_self
      rw [hX_0]
      exact (hd0.congr_of_mem hcongr h0_mem).mono_of_mem_nhdsWithin hnhds
    · exact (hX_at t hgt).hasDerivWithinAt
  · intro t ht
    have hmem := hfloor_mem ht
    refine ⟨(hnext_spec ⌊(t - t₀) / h⌋₊ (states ⌊(t - t₀) / h⌋₊)).2.2.1 t ⟨hmem.1, hmem.2.le⟩,
      fun hgt ↦ ?_⟩
    rcases eq_or_lt_of_le hmem.1 with heq_left | hgt_left
    · have hn0 : ⌊(t - t₀) / h⌋₊ ≠ 0 := by
        intro h0
        rw [h0, Nat.cast_zero, zero_mul, add_zero] at heq_left
        linarith
      obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      have h_eq_end : t₀ + ((k + 1 : ℕ) : ℝ) * h = t := by
        rw [← Nat.succ_eq_add_one, ← hk_eq]
        exact heq_left
      have h_eq_end' : t₀ + (↑k + 1) * h = t := by simpa using h_eq_end
      have h_junction : curves (k + 1) t = curves k t := by
        rw [← h_eq_end]
        exact (hnext_spec (k + 1) (states (k + 1))).1
      have h_xt : X t = curves (k + 1) t := by simp only [X, hk_eq]
      rw [h_xt, h_junction]
      exact (hnext_spec k (states k)).2.2.2 t ⟨by linarith, by linarith⟩
    · exact (hnext_spec ⌊(t - t₀) / h⌋₊ (states ⌊(t - t₀) / h⌋₊)).2.2.2 t
        ⟨hgt_left, hmem.2.le⟩

/-! ### 3. Pre-Transition Global Trajectory and Equilibrium at `t_* = 0` -/

/-- Pre-transition rejection flux `preRejectionRate m₃ m₄ ℓβ i * i`. -/
def preFlux (m₃ m₄ ℓβ i : ℝ) : ℝ :=
  preRejectionRate m₃ m₄ ℓβ i * i

theorem preFlux_def (m₃ m₄ ℓβ : ℝ) :
    preFlux m₃ m₄ ℓβ = fun i : ℝ ↦ preRejectionRate m₃ m₄ ℓβ i * i := rfl

@[simp, grind =] theorem preFlux_apply (m₃ m₄ ℓβ i : ℝ) :
    preFlux m₃ m₄ ℓβ i = preRejectionRate m₃ m₄ ℓβ i * i := rfl

private lemma lipschitzOnWith_preFlux {m₃ m₄ ℓβ : ℝ} (hm₃ : 0 < m₃) (hm₄ : 0 < m₄) :
    LipschitzOnWith ⟨3 * m₃ * m₄ + m₃, by positivity⟩
      (preFlux m₃ m₄ ℓβ) (Set.Icc (-3 : ℝ) 3) := by
  refine LipschitzOnWith.of_dist_le_mul fun i₁ hi₁ i₂ hi₂ ↦ ?_
  have hlip := (lipschitzWith_adoptionRate hm₃ hm₄ (ℓα := ℓβ)).dist_le_mul i₁ i₂
  rw [Real.dist_eq, Real.dist_eq] at hlip ⊢
  change |preRejectionRate m₃ m₄ ℓβ i₁ - preRejectionRate m₃ m₄ ℓβ i₂| ≤
    m₃ * m₄ * |i₁ - i₂| at hlip
  have hi₁_abs : |i₁| ≤ 3 := abs_le.mpr hi₁
  dsimp [preFlux]
  calc |preRejectionRate m₃ m₄ ℓβ i₁ * i₁ - preRejectionRate m₃ m₄ ℓβ i₂ * i₂|
      = |(preRejectionRate m₃ m₄ ℓβ i₁ - preRejectionRate m₃ m₄ ℓβ i₂) * i₁ +
          preRejectionRate m₃ m₄ ℓβ i₂ * (i₁ - i₂)| := by ring_nf
    _ ≤ |(preRejectionRate m₃ m₄ ℓβ i₁ - preRejectionRate m₃ m₄ ℓβ i₂) * i₁| +
          |preRejectionRate m₃ m₄ ℓβ i₂ * (i₁ - i₂)| := abs_add_le _ _
    _ = |preRejectionRate m₃ m₄ ℓβ i₁ - preRejectionRate m₃ m₄ ℓβ i₂| * |i₁| +
          preRejectionRate m₃ m₄ ℓβ i₂ * |i₁ - i₂| := by
        rw [abs_mul, abs_mul, abs_of_pos (preRejectionRate_pos hm₃)]
    _ ≤ (m₃ * m₄ * |i₁ - i₂|) * 3 + m₃ * |i₁ - i₂| :=
        add_le_add (mul_le_mul hlip hi₁_abs (abs_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_right (preRejectionRate_le hm₃.le) (abs_nonneg _))
    _ = (3 * m₃ * m₄ + m₃) * |i₁ - i₂| := by ring

/-- Global pre-transition trajectory `(S₁, I₁, R₁)` on `[0, ∞)` staying in `strictInSimplex`. -/
theorem exists_preTransition_global_sol
    {m₁ m₂ m₃ m₄ ℓα ℓβ δ S₀ I₀ R₀ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃) (hm₄ : 0 < m₄)
    (hδ : 0 ≤ δ) (hS₀ : 0 < S₀) (hI₀ : 0 < I₀) (hR₀ : 0 ≤ R₀)
    (hsum : S₀ + I₀ + R₀ = 1) :
    ∃ S₁ I₁ R₁ : ℝ → ℝ,
      (S₁ 0 = S₀ ∧ I₁ 0 = I₀ ∧ R₁ 0 = R₀) ∧
      (∀ t ∈ Set.Ici 0,
        HasDerivWithinAt (fun τ ↦ (S₁ τ, I₁ τ, R₁ τ))
          (trendField m₁ m₂ ℓα δ (preFlux m₃ m₄ ℓβ) (S₁ t, I₁ t, R₁ t)) (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Ioi 0,
        HasDerivAt (fun τ ↦ (S₁ τ, I₁ τ, R₁ τ))
          (trendField m₁ m₂ ℓα δ (preFlux m₃ m₄ ℓβ) (S₁ t, I₁ t, R₁ t)) t) ∧
      (∀ t ∈ Set.Ici 0,
        strictInSimplex (S₁ t, I₁ t, R₁ t) ∧ (0 < t → 0 < R₁ t)) := by
  have hflux_bound : ∀ i ∈ Set.Icc (-3 : ℝ) 3, |preFlux m₃ m₄ ℓβ i| ≤ m₃ * |i| := by
    intro i _
    dsimp [preFlux]
    rw [abs_mul, abs_of_pos (preRejectionRate_pos hm₃)]
    exact mul_le_mul_of_nonneg_right (preRejectionRate_le hm₃.le) (abs_nonneg _)
  obtain ⟨X, hX0, hXd_ici, hXd_ioi, hX_inv⟩ := exists_global_trendField_sol
    hm₁ hm₂ hδ hm₃.le (fun i hi ↦ mul_pos (preRejectionRate_pos hm₃) hi)
    hflux_bound (lipschitzOnWith_preFlux hm₃ hm₄) 0 (S₀, I₀, R₀) ⟨hS₀, hI₀, hR₀, hsum⟩
  refine ⟨fun t ↦ (X t).1, fun t ↦ (X t).2.1, fun t ↦ (X t).2.2, ?_, hXd_ici, hXd_ioi, hX_inv⟩
  exact ⟨congrArg Prod.fst hX0, congrArg (fun x : StateVec ↦ x.2.1) hX0,
    congrArg (fun x : StateVec ↦ x.2.2) hX0⟩

/-- If the peak transition time `t_* = 0`, the initial state is an equilibrium of `trendField`. -/
theorem equilibrium_of_transitionTimeEReal_eq_zero
    {m₁ m₂ m₃ m₄ ℓα ℓβ δ S₀ I₀ R₀ : ℝ} {S₁ I₁ R₁ : ℝ → ℝ}
    (hm₁ : 0 < m₁) (hI₀ : 0 < I₀)
    (hinit : S₁ 0 = S₀ ∧ I₁ 0 = I₀ ∧ R₁ 0 = R₀)
    (hd_ici : ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt (fun τ ↦ (S₁ τ, I₁ τ, R₁ τ))
        (trendField m₁ m₂ ℓα δ (preFlux m₃ m₄ ℓβ) (S₁ t, I₁ t, R₁ t)) (Set.Ici 0) t)
    (hd_ioi : ∀ t ∈ Set.Ioi 0,
      HasDerivAt (fun τ ↦ (S₁ τ, I₁ τ, R₁ τ))
        (trendField m₁ m₂ ℓα δ (preFlux m₃ m₄ ℓβ) (S₁ t, I₁ t, R₁ t)) t)
    (ht0 : transitionTimeEReal I₁ ⊤ = (0 : EReal)) :
    trendField m₁ m₂ ℓα δ (preFlux m₃ m₄ ℓβ) (S₀, I₀, R₀) = (0, 0, 0) := by
  let F := trendField m₁ m₂ ℓα δ (preFlux m₃ m₄ ℓβ)
  let X₁ : ℝ → StateVec := fun t ↦ (S₁ t, I₁ t, R₁ t)
  let g : StateVec → ℝ := fun x ↦ (F x).2.1
  have hg_c1 : ContDiff ℝ 1 g := by
    dsimp [g, F, trendField, preFlux]
    have h1 : ContDiff ℝ 1 (fun x : StateVec ↦ x.1) := contDiff_fst
    have h2 : ContDiff ℝ 1 (fun x : StateVec ↦ x.2.1) := contDiff_fst.comp contDiff_snd
    have hα : ContDiff ℝ 1 (fun x : StateVec ↦ adoptionRate m₁ m₂ ℓα x.2.1) :=
      ((contDiff_adoptionRate m₁ m₂ ℓα).of_le le_top).comp h2
    have hβ : ContDiff ℝ 1 (fun x : StateVec ↦ preRejectionRate m₃ m₄ ℓβ x.2.1) :=
      ((contDiff_preRejectionRate m₃ m₄ ℓβ).of_le le_top).comp h2
    exact ((hα.mul h2).mul h1).sub (hβ.mul h2)
  have hX₁_cont : ContinuousOn X₁ (Set.Ici 0) := fun t ht ↦ (hd_ici t ht).continuousWithinAt
  have hψ_cont : ContinuousOn (fun t ↦ g (X₁ t)) (Set.Ici 0) :=
    hg_c1.continuous.comp_continuousOn hX₁_cont
  have hψ_eq_deriv : ∀ t > 0, deriv I₁ t = g (X₁ t) := fun t ht ↦
    (hasDerivAt_snd1 (hd_ioi t ht)).deriv
  have hex_zero : ∀ ε > 0, ∃ t ∈ Set.Ioo 0 ε, deriv I₁ t = 0 := by
    intro ε hε
    by_contra hnone
    push Not at hnone
    have hle : (ε : EReal) ≤ transitionTimeEReal I₁ ⊤ := by
      refine le_sInf ?_
      rintro _ ⟨t, ⟨ht0', _, hdt⟩, rfl⟩
      apply EReal.coe_le_coe_iff.mpr
      by_contra hlt
      push Not at hlt
      exact hnone t ⟨ht0', hlt⟩ hdt
    rw [ht0] at hle
    exact (EReal.coe_lt_coe_iff.mpr hε).not_ge hle
  let stepZero : ∀ (n : ℕ) (tPrev : ℝ) (_ : 0 < tPrev),
      {t : ℝ // 0 < t ∧ t < min tPrev (1 / (n + 2 : ℝ)) ∧ deriv I₁ t = 0} := by
    intro n tPrev htPrev
    have hmin : 0 < min tPrev (1 / (n + 2 : ℝ)) := lt_min htPrev (by positivity)
    have hex := hex_zero (min tPrev (1 / (n + 2 : ℝ))) hmin
    exact ⟨Classical.choose hex, (Classical.choose_spec hex).1.1,
      (Classical.choose_spec hex).1.2, (Classical.choose_spec hex).2⟩
  let tSeqSub : ℕ → {t : ℝ // 0 < t} := Nat.rec
    ⟨Classical.choose (hex_zero 1 zero_lt_one),
      (Classical.choose_spec (hex_zero 1 zero_lt_one)).1.1⟩
    fun n s ↦ ⟨(stepZero n s.1 s.2).1, (stepZero n s.1 s.2).2.1⟩
  let tSeq : ℕ → ℝ := fun n ↦ (tSeqSub n).1
  have htSeq_pos : ∀ n, 0 < tSeq n := fun n ↦ (tSeqSub n).2
  have htSeq_anti : ∀ n, tSeq (n + 1) < tSeq n := fun n ↦
    ((stepZero n (tSeqSub n).1 (tSeqSub n).2).2.2.1).trans_le (min_le_left _ _)
  have htSeq_ub : ∀ n, tSeq n ≤ 1 / (n + 1 : ℝ) := by
    intro n
    cases n with
    | zero =>
      norm_num
      exact (Classical.choose_spec (hex_zero 1 zero_lt_one)).1.2.le
    | succ k =>
      have hle := ((stepZero k (tSeqSub k).1 (tSeqSub k).2).2.2.1.le).trans (min_le_right _ _)
      convert hle using 2
      push_cast
      ring
  have htSeq_deriv : ∀ n, deriv I₁ (tSeq n) = 0 := by
    intro n
    cases n with
    | zero => exact (Classical.choose_spec (hex_zero 1 zero_lt_one)).2
    | succ k => exact (stepZero k (tSeqSub k).1 (tSeqSub k).2).2.2.2
  have htSeq_tendsto : Tendsto tSeq atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat) (fun n ↦ (htSeq_pos n).le) htSeq_ub
  have hX₁0 : X₁ 0 = (S₀, I₀, R₀) := by simp [X₁, hinit.1, hinit.2.1, hinit.2.2]
  have hg0 : g (S₀, I₀, R₀) = 0 := by
    have ht_within : Tendsto tSeq atTop (𝓝[Set.Ici 0] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htSeq_tendsto
        (Eventually.of_forall fun n ↦ (htSeq_pos n).le)
    have hlim1 : Tendsto (fun n ↦ g (X₁ (tSeq n))) atTop (𝓝 (g (X₁ 0))) :=
      (hψ_cont 0 le_rfl).tendsto.comp ht_within
    have hlim2 : Tendsto (fun n ↦ g (X₁ (tSeq n))) atTop (𝓝 0) := by
      have h0seq : (fun n ↦ g (X₁ (tSeq n))) = fun _ ↦ 0 := by
        ext n
        rw [← hψ_eq_deriv (tSeq n) (htSeq_pos n), htSeq_deriv n]
      rw [h0seq]
      exact tendsto_const_nhds
    rw [← hX₁0]
    exact tendsto_nhds_unique hlim1 hlim2
  let ψ' : ℝ → ℝ := fun t ↦ fderiv ℝ g (X₁ t) (F (X₁ t))
  have hψ_deriv : ∀ t > 0, HasDerivAt (fun τ ↦ g (X₁ τ)) (ψ' t) t := fun t ht ↦
    ((hg_c1.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt t (hd_ioi t
      ht)
  have hψ'_cont : ContinuousOn ψ' (Set.Ici 0) := by
    have hfd_cont : Continuous (fderiv ℝ g) := (contDiff_one_iff_fderiv.mp hg_c1).2
    have hF_cont : Continuous F := by
      unfold F trendField preFlux
      have hα := continuous_adoptionRate m₁ m₂ ℓα
      have hβ := continuous_preRejectionRate m₃ m₄ ℓβ
      fun_prop
    exact (hfd_cont.comp_continuousOn hX₁_cont).clm_apply (hF_cont.comp_continuousOn hX₁_cont)
  have hex_s : ∀ n : ℕ, ∃ s ∈ Set.Ioo (tSeq (n + 1)) (tSeq n), ψ' s = 0 := by
    intro n
    have hsub : Set.Icc (tSeq (n + 1)) (tSeq n) ⊆ Set.Ioi 0 := fun τ hτ ↦
      (htSeq_pos (n + 1)).trans_le hτ.1
    have hcont_seg : ContinuousOn (fun τ ↦ g (X₁ τ)) (Set.Icc (tSeq (n + 1)) (tSeq n)) :=
      hψ_cont.mono (fun τ hτ ↦ (hsub hτ).out.le)
    have heq_ends : g (X₁ (tSeq (n + 1))) = g (X₁ (tSeq n)) := by
      rw [← hψ_eq_deriv _ (htSeq_pos (n + 1)), ← hψ_eq_deriv _ (htSeq_pos n),
        htSeq_deriv (n + 1), htSeq_deriv n]
    exact exists_hasDerivAt_eq_zero (htSeq_anti n) hcont_seg heq_ends
      fun τ hτ ↦ hψ_deriv τ (hsub ⟨hτ.1.le, hτ.2.le⟩)
  let sSeq : ℕ → ℝ := fun n ↦ Classical.choose (hex_s n)
  have hsSeq_mem : ∀ n, sSeq n ∈ Set.Ioo (tSeq (n + 1)) (tSeq n) := fun n ↦
    (Classical.choose_spec (hex_s n)).1
  have hsSeq_zero : ∀ n, ψ' (sSeq n) = 0 := fun n ↦ (Classical.choose_spec (hex_s n)).2
  have hsSeq_tendsto : Tendsto sSeq atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (htSeq_tendsto.comp (tendsto_add_atTop_nat 1)) htSeq_tendsto
      (fun n ↦ (hsSeq_mem n).1.le) (fun n ↦ (hsSeq_mem n).2.le)
  have hψ'0 : ψ' 0 = 0 := by
    have hs_within : Tendsto sSeq atTop (𝓝[Set.Ici 0] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsSeq_tendsto
        (Eventually.of_forall fun n ↦ ((htSeq_pos (n + 1)).trans (hsSeq_mem n).1).le)
    have hlim1 : Tendsto (fun n ↦ ψ' (sSeq n)) atTop (𝓝 (ψ' 0)) :=
      (hψ'_cont 0 le_rfl).tendsto.comp hs_within
    have hlim2 : Tendsto (fun n ↦ ψ' (sSeq n)) atTop (𝓝 0) := by
      simp only [hsSeq_zero]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim1 hlim2
  have hF_dir : fderiv ℝ g (S₀, I₀, R₀) (F (S₀, I₀, R₀)) =
      adoptionRate m₁ m₂ ℓα I₀ * I₀ * (F (S₀, I₀, R₀)).1 := by
    set v := F (S₀, I₀, R₀)
    have hv2 : v.2.1 = 0 := hg0
    let γ : ℝ → StateVec := fun s ↦ (S₀ + s * v.1, I₀ + s * v.2.1, R₀ + s * v.2.2)
    have hγd : HasDerivAt γ v 0 := by
      have hd1 : HasDerivAt (fun s : ℝ ↦ S₀ + s * v.1) v.1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add S₀
      have hd2 : HasDerivAt (fun s : ℝ ↦ I₀ + s * v.2.1) v.2.1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.1).const_add I₀
      have hd3 : HasDerivAt (fun s : ℝ ↦ R₀ + s * v.2.2) v.2.2 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.2).const_add R₀
      exact hd1.prodMk (hd2.prodMk hd3)
    have hγ0 : γ 0 = (S₀, I₀, R₀) := by simp [γ]
    have hd_chain : HasDerivAt (fun s ↦ g (γ s)) (fderiv ℝ g (S₀, I₀, R₀) v) 0 := by
      have h :=
        ((hg_c1.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt 0 hγd
      rwa [hγ0] at h
    have hcomp_eq : (fun s ↦ g (γ s)) =
        fun s ↦ adoptionRate m₁ m₂ ℓα I₀ * I₀ * (S₀ + s * v.1) - preFlux m₃ m₄ ℓβ I₀ := by
      ext s
      dsimp [g, F, trendField, γ]
      simp [hv2]
    have hd_direct : HasDerivAt (fun s ↦ g (γ s)) (adoptionRate m₁ m₂ ℓα I₀ * I₀ * v.1) 0 := by
      rw [hcomp_eq]
      have hdS : HasDerivAt (fun s : ℝ ↦ S₀ + s * v.1) v.1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add S₀
      simpa using (hdS.const_mul (adoptionRate m₁ m₂ ℓα I₀ * I₀)).sub_const (preFlux m₃ m₄ ℓβ I₀)
    exact hd_chain.unique hd_direct
  have hF1_zero : (F (S₀, I₀, R₀)).1 = 0 := by
    have hprod0 : adoptionRate m₁ m₂ ℓα I₀ * I₀ * (F (S₀, I₀, R₀)).1 = 0 := by
      rw [← hF_dir, ← hX₁0]
      exact hψ'0
    exact (mul_eq_zero.mp hprod0).resolve_left
      (mul_ne_zero (adoptionRate_pos hm₁).ne' hI₀.ne')
  have hF3_zero : (F (S₀, I₀, R₀)).2.2 = 0 := by
    have hsumF : (F (S₀, I₀, R₀)).1 + (F (S₀, I₀, R₀)).2.1 + (F (S₀, I₀, R₀)).2.2 = 0 := by
      dsimp [F, trendField]
      ring
    linarith [hg0, hF1_zero]
  exact Prod.ext hF1_zero (Prod.ext hg0 hF3_zero)


end Papers.arxiv_2304_10225
