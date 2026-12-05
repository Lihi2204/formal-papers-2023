module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyunjoong Kim, Yoichiro Mori, Joshua B
   Plotkin, "Finite population effects on optimal communication for social foragers",
   arXiv:2308.00298 (v1), https://arxiv.org/abs/2308.00298. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Infinite-Population Social Foraging Model

Formalization of the discrete-time deterministic infinite-population foraging model of Kim, Mori,
and Plotkin (`arXiv:2308.00298v1`, Section 2).

## Main declarations

- `probSimplex`: the standard probability simplex in `Fin m → ℝ` defined as the range of weights of
  `Convexity.StdSimplex ℝ (Fin m)`.
- `foragingProb`, `foragingRate`: per-forager success probability `K / (K + x)` and total
  successful foraging rate `K * x / (K + x)` under resource abundance `K`.
- `IsAdmissibleForagingProfile`: structural assumptions on foraging rate functions `f i : ℝ → ℝ`
  (`f i 0 = 0`, `0 < f i x < x` for `x > 0`, `f i' > 0`, `f i'' < 0`, and saturation at `K i > 0`).
- `infStep`, `infStep_mem_probSimplex`: discrete-time population update map on `probSimplex m`
  and simplex invariance.
- `IsInfSteadyState`, `componentEquil`, `existsUnique_isInfSteadyState`, `infSteadyState`,
  `infRewardRate`, `infRateK`: existence and uniqueness of the interior steady state and long-term
  reward rate for recruitment probability `0 ≤ ρ < 1`.
- `supportSteadyState`, `supportRewardRate`, `isInfSteadyState_supportSteadyState`,
  `eq_supportSteadyState_of_isInfSteadyState_one`, `tendsto_infSteadyState_one`,
  `tendsto_infRewardRate_one`: classification of all steady states at `ρ = 1` and convergence of
  the `ρ < 1` steady state to the full-support equilibrium as `ρ → 1⁻`.
- `sum_foragingRate_le`, `sum_foragingRate_eq_iff`, `infRateK_le_limit`, `infRateK_const_eq`,
  `hasDerivWithinAt_infRateK_one`: global optimality of `ρ = 1`, invariance under uniform resource
  abundances, and vanishing left-hand derivative of the reward rate at `ρ = 1`.

## Source correspondence

- `ex_article_final.tex` (`arXiv:2308.00298v1`):
  - Section 2, Eqs. `\label{udef}`, and simplex conservation (`\langle \mathbf{1},
    \mathbf{u}_{n+1} \rangle = 1`).
  - Section 2.1.1, Eqs. `\label{phicond}`, and `\label{hlim}`.
  - Section 2.2, Eqs. `\label{sss_gencond1}`, and `\label{uss_rho1}`.
  - Section 2.3, Eq. `\label{wmaximization}`, uniform resource invariance, and boundary derivative
    `\partial \mu / \partial \rho |_{\rho = 1} = 0`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2308_00298

open Filter Topology

public section

noncomputable section

/-- The standard probability simplex `{u : Fin m → ℝ | (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1}`,
realized via `Convexity.StdSimplex ℝ (Fin m)`. -/
abbrev probSimplex (m : ℕ) : Set (Fin m → ℝ) :=
  Set.range (fun t : Convexity.StdSimplex ℝ (Fin m) ↦ (t.weights : Fin m → ℝ))

lemma mem_probSimplex_iff {m : ℕ} {u : Fin m → ℝ} :
    u ∈ probSimplex m ↔ (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1 :=
  Convexity.StdSimplex.mem_range_toFun_comp_weights_iff

/-! ### Foraging probability and foraging rate functions -/

/-- Individual probability `K / (K + x)` of successfully foraging at a site with resource
abundance `K` when a proportion `x` of foragers visits the site. -/
@[expose] def foragingProb (K x : ℝ) : ℝ := K / (K + x)

theorem foragingProb_def (K x : ℝ) : foragingProb K x = K / (K + x) := rfl

/-- Total proportion `K * x / (K + x)` of foragers successfully foraging at a site with
resource abundance `K` and visitor fraction `x`. -/
@[expose] def foragingRate (K x : ℝ) : ℝ := K * x / (K + x)

theorem foragingRate_def (K x : ℝ) : foragingRate K x = K * x / (K + x) := rfl

lemma foragingRate_eq_mul_foragingProb (K x : ℝ) :
    foragingRate K x = x * foragingProb K x := by
  rw [foragingRate_def, foragingProb_def]
  ring

@[simp]
lemma foragingRate_zero (K : ℝ) : foragingRate K 0 = 0 := by
  simp [foragingRate_def]

lemma foragingProb_pos {K x : ℝ} (hK : 0 < K) (hx : 0 ≤ x) : 0 < foragingProb K x := by
  rw [foragingProb_def]
  exact div_pos hK (by linarith)

lemma foragingProb_lt_one {K x : ℝ} (hK : 0 < K) (hx : 0 < x) : foragingProb K x < 1 := by
  rw [foragingProb_def, div_lt_one (by linarith)]
  linarith

lemma foragingRate_pos {K x : ℝ} (hK : 0 < K) (hx : 0 < x) : 0 < foragingRate K x := by
  rw [foragingRate_def]
  exact div_pos (mul_pos hK hx) (by linarith)

lemma foragingRate_nonneg {K x : ℝ} (hK : 0 < K) (hx : 0 ≤ x) : 0 ≤ foragingRate K x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · exact le_of_lt (foragingRate_pos hK hpos)

lemma foragingRate_lt_self {K x : ℝ} (hK : 0 < K) (hx : 0 < x) : foragingRate K x < x := by
  rw [foragingRate_eq_mul_foragingProb]
  nlinarith [foragingProb_lt_one hK hx]

lemma foragingRate_lt_cap {K x : ℝ} (hK : 0 < K) (hx : 0 ≤ x) : foragingRate K x < K := by
  rw [foragingRate_def, div_lt_iff₀ (by linarith)]
  nlinarith

/-- First derivative of `x ↦ K * x / (K + x)` away from `x = -K`. -/
theorem hasDerivAt_foragingRate {K x : ℝ} (hKx : K + x ≠ 0) :
    HasDerivAt (foragingRate K) (K ^ 2 / (K + x) ^ 2) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ K * y) K x := by
    simpa using (hasDerivAt_id x).const_mul K
  have h2 : HasDerivAt (fun y : ℝ ↦ K + y) 1 x := by
    simpa using (hasDerivAt_id x).const_add K
  have hdiv : HasDerivAt (foragingRate K) ((K * (K + x) - K * x * 1) / (K + x) ^ 2) x :=
    h1.div h2 hKx
  convert hdiv using 1
  field_simp [hKx]
  ring

theorem deriv_foragingRate {K x : ℝ} (hKx : K + x ≠ 0) :
    deriv (foragingRate K) x = K ^ 2 / (K + x) ^ 2 :=
  (hasDerivAt_foragingRate hKx).deriv

/-- Second derivative of `x ↦ K * x / (K + x)` away from `x = -K`. -/
theorem hasDerivAt_deriv_foragingRate {K x : ℝ} (hKx : K + x ≠ 0) :
    HasDerivAt (deriv (foragingRate K)) (-2 * K ^ 2 / (K + x) ^ 3) x := by
  have h2 : HasDerivAt (fun y : ℝ ↦ K + y) 1 x := by
    simpa using (hasDerivAt_id x).const_add K
  have hsq : HasDerivAt (fun y : ℝ ↦ (K + y) ^ 2) (1 * (K + x) + (K + x) * 1) x := by
    convert h2.mul h2 using 1
    ext y
    exact sq (K + y)
  have hdiv : HasDerivAt (fun y : ℝ ↦ K ^ 2 / (K + y) ^ 2)
      ((0 * (K + x) ^ 2 - K ^ 2 * (1 * (K + x) + (K + x) * 1)) /
        ((K + x) ^ 2) ^ 2) x :=
    (hasDerivAt_const x (K ^ 2)).div hsq (pow_ne_zero 2 hKx)
  have hev : deriv (foragingRate K) =ᶠ[nhds x] fun y : ℝ ↦ K ^ 2 / (K + y) ^ 2 := by
    have hopen : IsOpen {y : ℝ | K + y ≠ 0} :=
      isOpen_ne.preimage (continuous_const.add continuous_id)
    filter_upwards [hopen.mem_nhds hKx] with y hy
    exact deriv_foragingRate hy
  convert hdiv.congr_of_eventuallyEq hev using 1
  field_simp [hKx]
  ring

theorem deriv_deriv_foragingRate {K x : ℝ} (hKx : K + x ≠ 0) :
    deriv (deriv (foragingRate K)) x = -2 * K ^ 2 / (K + x) ^ 3 :=
  (hasDerivAt_deriv_foragingRate hKx).deriv

/-- For `K > 0`, `x ↦ foragingRate K x` is strictly increasing on `[0, ∞)`. -/
theorem foragingRate_strictMonoOn {K : ℝ} (hK : 0 < K) :
    StrictMonoOn (foragingRate K) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
  · intro x hx
    have hKx : K + x ≠ 0 := by have := Set.mem_Ici.mp hx; linarith
    exact (hasDerivAt_foragingRate hKx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hpos : 0 < K + x := by have := Set.mem_Ioi.mp hx; linarith
    rw [deriv_foragingRate hpos.ne']
    exact div_pos (sq_pos_of_pos hK) (sq_pos_of_pos hpos)

/-- Saturation limit `lim_{x → ∞} K * x / (K + x) = K`. -/
theorem tendsto_foragingRate_atTop (K : ℝ) :
    Tendsto (foragingRate K) atTop (nhds K) := by
  have hden : Tendsto (fun x : ℝ ↦ K / x + 1) atTop (nhds (0 + 1)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
  rw [zero_add] at hden
  have hquot : Tendsto (fun x : ℝ ↦ K / (K / x + 1)) atTop (nhds (K / 1)) :=
    tendsto_const_nhds.div hden one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-K))] with x hx
  have hx0 : x ≠ 0 := (lt_of_le_of_lt (le_max_left 0 (-K)) hx).ne'
  have hKx : K + x ≠ 0 := by have := lt_of_le_of_lt (le_max_right 0 (-K)) hx; linarith
  rw [foragingRate_def]
  field_simp [hx0, hKx]

/-! ### General admissible foraging profiles -/

/-- Structural conditions on foraging rate profiles `f : Fin m → ℝ → ℝ`:
1. `f i 0 = 0`,
2. `0 < f i x < x` for all `x > 0`,
3. `f i` and `deriv (f i)` are differentiable on `[0, ∞)`,
4. `0 < deriv (f i) x` and `deriv (deriv (f i)) x < 0` for all `x ≥ 0`,
5. `f i x` converges to a finite positive limit `K > 0` as `x → ∞`. -/
structure IsAdmissibleForagingProfile {m : ℕ} (f : Fin m → ℝ → ℝ) : Prop where
  map_zero : ∀ i, f i 0 = 0
  pos_and_lt_self : ∀ i, ∀ x > 0, 0 < f i x ∧ f i x < x
  differentiableOn : ∀ i, DifferentiableOn ℝ (f i) (Set.Ici 0)
  differentiableOn_deriv : ∀ i, DifferentiableOn ℝ (deriv (f i)) (Set.Ici 0)
  deriv_pos : ∀ i, ∀ x ≥ 0, 0 < deriv (f i) x
  deriv_deriv_neg : ∀ i, ∀ x ≥ 0, deriv (deriv (f i)) x < 0
  tendsto_atTop : ∀ i, ∃ K > 0, Tendsto (f i) atTop (nhds K)

namespace IsAdmissibleForagingProfile

variable {m : ℕ} {f : Fin m → ℝ → ℝ} (hf : IsAdmissibleForagingProfile f)

include hf

lemma nonneg (i : Fin m) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f i x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · rw [hf.map_zero]
  · exact le_of_lt (hf.pos_and_lt_self i x hpos).1

lemma pos (i : Fin m) {x : ℝ} (hx : 0 < x) : 0 < f i x :=
  (hf.pos_and_lt_self i x hx).1

lemma lt_self (i : Fin m) {x : ℝ} (hx : 0 < x) : f i x < x :=
  (hf.pos_and_lt_self i x hx).2

lemma continuousOn (i : Fin m) : ContinuousOn (f i) (Set.Ici 0) :=
  (hf.differentiableOn i).continuousOn

lemma hasDerivAt (i : Fin m) {x : ℝ} (hx : 0 < x) : HasDerivAt (f i) (deriv (f i) x) x :=
  ((hf.differentiableOn i).differentiableAt (Ici_mem_nhds hx)).hasDerivAt

lemma strictMonoOn (i : Fin m) : StrictMonoOn (f i) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (hf.continuousOn i) ?_
  intro x hx
  rw [interior_Ici] at hx
  exact hf.deriv_pos i x (le_of_lt hx)

lemma strictAntiOn_deriv (i : Fin m) : StrictAntiOn (deriv (f i)) (Set.Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) (hf.differentiableOn_deriv i).continuousOn ?_
  intro x hx
  rw [interior_Ici] at hx
  exact hf.deriv_deriv_neg i x (le_of_lt hx)

lemma strictConcaveOn (i : Fin m) : StrictConcaveOn ℝ (Set.Ici 0) (f i) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) (hf.continuousOn i) ?_
  rw [interior_Ici]
  exact (hf.strictAntiOn_deriv i).mono Set.Ioi_subset_Ici_self

/-- Equation `\eqref{phiderivinf}`: if `f i` is strictly increasing, strictly concave, and
converges to a finite limit as `x → ∞`, then `deriv (f i) x → 0` as `x → ∞`. -/
theorem tendsto_deriv_atTop_zero (i : Fin m) :
    Tendsto (deriv (f i)) atTop (nhds 0) := by
  obtain ⟨K, _, hK⟩ := hf.tendsto_atTop i
  have hdiff : Tendsto (fun x : ℝ ↦ f i (x + 1) - f i x) atTop (nhds (K - K)) :=
    (hK.comp (tendsto_id.atTop_add tendsto_const_nhds)).sub hK
  rw [sub_self] at hdiff
  have hshift : Tendsto (fun x : ℝ ↦ deriv (f i) (x + 1)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiff ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact le_of_lt (hf.deriv_pos i (x + 1) (by linarith))
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      have hcont : ContinuousOn (f i) (Set.Icc x (x + 1)) :=
        (hf.continuousOn i).mono (fun y hy ↦ le_trans hx hy.1)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (f i) (deriv (f i)) (by linarith)
        hcont (fun y hy ↦ hf.hasDerivAt i (lt_of_le_of_lt hx hy.1))
      have hc_nn : 0 ≤ c := le_of_lt (lt_of_le_of_lt hx hc.1)
      have hx1_nn : 0 ≤ x + 1 := by linarith
      have hanti : deriv (f i) (x + 1) ≤ deriv (f i) c :=
        (hf.strictAntiOn_deriv i).antitoneOn hc_nn hx1_nn (le_of_lt hc.2)
      have hval : deriv (f i) c = f i (x + 1) - f i x := by rw [hslope]; ring
      linarith
  exact (hshift.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))).congr
    fun x ↦ by simp

end IsAdmissibleForagingProfile

/-- The Michaelis-Menten foraging rates `f i x = K i * x / (K i + x)` form an admissible
foraging profile whenever `K i > 0` for all `i`. -/
theorem isAdmissibleForagingProfile_foragingRate {m : ℕ} {K : Fin m → ℝ}
    (hK : ∀ i, 0 < K i) :
    IsAdmissibleForagingProfile (fun i ↦ foragingRate (K i)) where
  map_zero i := foragingRate_zero (K i)
  pos_and_lt_self i x hx := ⟨foragingRate_pos (hK i) hx, foragingRate_lt_self (hK i) hx⟩
  differentiableOn i x hx := by
    have hKx : K i + x ≠ 0 := by have := Set.mem_Ici.mp hx; linarith [hK i]
    exact (hasDerivAt_foragingRate hKx).differentiableAt.differentiableWithinAt
  differentiableOn_deriv i x hx := by
    have hKx : K i + x ≠ 0 := by have := Set.mem_Ici.mp hx; linarith [hK i]
    exact (hasDerivAt_deriv_foragingRate hKx).differentiableAt.differentiableWithinAt
  deriv_pos i x hx := by
    have hpos : 0 < K i + x := by linarith [hK i]
    rw [deriv_foragingRate hpos.ne']
    exact div_pos (sq_pos_of_pos (hK i)) (sq_pos_of_pos hpos)
  deriv_deriv_neg i x hx := by
    have hpos : 0 < K i + x := by linarith [hK i]
    rw [deriv_deriv_foragingRate hpos.ne']
    exact div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_pos (hK i)]) (pow_pos hpos 3)
  tendsto_atTop i := ⟨K i, hK i, tendsto_foragingRate_atTop (K i)⟩

/-! ### Discrete-time infinite-population update map -/

/-- One step of the discrete-time deterministic infinite-population dynamics `\eqref{veceqn}`. -/
@[expose] def infStep {m : ℕ} (f : Fin m → ℝ → ℝ) (ρ : ℝ) (u : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ f i (u i) + (1 - ∑ j, f j (u j)) *
    (ρ * f i (u i) / (∑ j, f j (u j)) + (1 - ρ) / (m : ℝ))

theorem infStep_def {m : ℕ} (f : Fin m → ℝ → ℝ) (ρ : ℝ) (u : Fin m → ℝ) :
    infStep f ρ u = fun i ↦ f i (u i) + (1 - ∑ j, f j (u j)) *
      (ρ * f i (u i) / (∑ j, f j (u j)) + (1 - ρ) / (m : ℝ)) := rfl

@[simp]
lemma infStep_apply {m : ℕ} (f : Fin m → ℝ → ℝ) (ρ : ℝ) (u : Fin m → ℝ) (i : Fin m) :
    infStep f ρ u i = f i (u i) + (1 - ∑ j, f j (u j)) *
      (ρ * f i (u i) / (∑ j, f j (u j)) + (1 - ρ) / (m : ℝ)) := rfl

private lemma exists_pos_of_mem_probSimplex {m : ℕ} {u : Fin m → ℝ}
    (hu : u ∈ probSimplex m) :
    ∃ i ∈ (Finset.univ : Finset (Fin m)), 0 < u i := by
  rw [mem_probSimplex_iff] at hu
  by_contra! hall
  have hle : ∑ i : Fin m, u i ≤ 0 := Finset.sum_nonpos (fun i _ ↦ hall i (Finset.mem_univ i))
  linarith [hu.2]

lemma sum_f_pos_of_mem_probSimplex {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hf : IsAdmissibleForagingProfile f) {u : Fin m → ℝ} (hu : u ∈ probSimplex m) :
    0 < ∑ j, f j (u j) := by
  obtain ⟨i₀, hi₀_mem, hi₀⟩ := exists_pos_of_mem_probSimplex hu
  rw [mem_probSimplex_iff] at hu
  exact Finset.sum_pos' (fun i _ ↦ hf.nonneg i (hu.1 i)) ⟨i₀, hi₀_mem, hf.pos i₀ hi₀⟩

lemma sum_f_lt_one_of_mem_probSimplex {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hf : IsAdmissibleForagingProfile f) {u : Fin m → ℝ} (hu : u ∈ probSimplex m) :
    ∑ j, f j (u j) < 1 := by
  obtain ⟨i₀, hi₀_mem, hi₀⟩ := exists_pos_of_mem_probSimplex hu
  rw [mem_probSimplex_iff] at hu
  have hlt : ∑ j : Fin m, f j (u j) < ∑ j : Fin m, u j := by
    refine Finset.sum_lt_sum ?_ ⟨i₀, hi₀_mem, hf.lt_self i₀ hi₀⟩
    intro i _
    rcases eq_or_lt_of_le (hu.1 i) with h0 | hpos
    · rw [← h0, hf.map_zero]
    · exact le_of_lt (hf.lt_self i hpos)
  linarith [hu.2]

/-- Total mass conservation `(153)`: `∑ i, infStep f ρ u i = 1` whenever `∑ i, u i = 1`,
`∑ j, f j (u j) ≠ 0`, and `0 < m`. -/
theorem sum_infStep {m : ℕ} (hm : 0 < m) (f : Fin m → ℝ → ℝ) (ρ : ℝ) {u : Fin m → ℝ}
    (_hu : ∑ i, u i = 1) (hr : ∑ j, f j (u j) ≠ 0) :
    ∑ i, infStep f ρ u i = 1 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp only [infStep_apply, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hr, hm_ne]
  ring

/-- Simplex invariance of the deterministic update map `infStep` for `ρ ∈ [0, 1]`. -/
theorem infStep_mem_probSimplex {m : ℕ} (hm : 0 < m) {f : Fin m → ℝ → ℝ}
    (hf : IsAdmissibleForagingProfile f) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    {u : Fin m → ℝ} (hu : u ∈ probSimplex m) :
    infStep f ρ u ∈ probSimplex m := by
  have hr_pos : 0 < ∑ j, f j (u j) := sum_f_pos_of_mem_probSimplex hf hu
  have hr_lt : ∑ j, f j (u j) < 1 := sum_f_lt_one_of_mem_probSimplex hf hu
  rw [mem_probSimplex_iff] at hu ⊢
  refine ⟨fun i ↦ ?_, sum_infStep hm f ρ hu.2 hr_pos.ne'⟩
  rw [infStep_apply]
  have hf_nn : 0 ≤ f i (u i) := hf.nonneg i (hu.1 i)
  have h1 : 0 ≤ 1 - ∑ j, f j (u j) := sub_nonneg.mpr (le_of_lt hr_lt)
  have h2 : 0 ≤ ρ * f i (u i) / ∑ j, f j (u j) :=
    div_nonneg (mul_nonneg hρ.1 hf_nn) (le_of_lt hr_pos)
  have h3 : 0 ≤ (1 - ρ) / (m : ℝ) := div_nonneg (sub_nonneg.mpr hρ.2) (Nat.cast_nonneg m)
  positivity

/-! ### Steady states for `0 ≤ ρ < 1` -/

/-- A probability vector `u ∈ probSimplex m` is a steady state of the infinite-population
model at recruitment probability `ρ` if `infStep f ρ u = u`. -/
@[expose] def IsInfSteadyState {m : ℕ} (f : Fin m → ℝ → ℝ) (ρ : ℝ) (u : Fin m → ℝ) : Prop :=
  u ∈ probSimplex m ∧ infStep f ρ u = u

theorem isInfSteadyState_def {m : ℕ} (f : Fin m → ℝ → ℝ) (ρ : ℝ) (u : Fin m → ℝ) :
    IsInfSteadyState f ρ u ↔ u ∈ probSimplex m ∧ infStep f ρ u = u := Iff.rfl

@[simp]
lemma isInfSteadyState_iff {m : ℕ} (f : Fin m → ℝ → ℝ) (ρ : ℝ) (u : Fin m → ℝ) :
    IsInfSteadyState f ρ u ↔ u ∈ probSimplex m ∧ infStep f ρ u = u := Iff.rfl

/-- Componentwise steady-state equation `\eqref{uss}` on the simplex. -/
theorem isInfSteadyState_iff_uss {m : ℕ} (hm : 0 < m) {f : Fin m → ℝ → ℝ}
    (hf : IsAdmissibleForagingProfile f) (ρ : ℝ) {u : Fin m → ℝ}
    (hu : u ∈ probSimplex m) :
    IsInfSteadyState f ρ u ↔
      ∀ i, u i = (1 - ρ + ρ / ∑ j, f j (u j)) * f i (u i) +
        (1 - ρ) / (m : ℝ) * (1 - ∑ j, f j (u j)) := by
  have hr_ne : ∑ j, f j (u j) ≠ 0 := (sum_f_pos_of_mem_probSimplex hf hu).ne'
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [isInfSteadyState_iff, and_iff_right hu, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [infStep_apply, eq_comm]
  have hid : f i (u i) + (1 - ∑ j, f j (u j)) *
      (ρ * f i (u i) / ∑ j, f j (u j) + (1 - ρ) / (m : ℝ)) =
      (1 - ρ + ρ / ∑ j, f j (u j)) * f i (u i) +
      (1 - ρ) / (m : ℝ) * (1 - ∑ j, f j (u j)) := by
    field_simp [hr_ne, hm_ne]
    ring
  rw [hid]

/-- Componentwise fixed-point map `g_{μ, i}(x)` from eq. `\eqref{uieqn}`. -/
@[expose] def componentStep {m : ℕ} (f : Fin m → ℝ → ℝ) (ρ μ : ℝ) (i : Fin m) (x : ℝ) : ℝ :=
  (1 - ρ + ρ / μ) * f i x + (1 - ρ) / (m : ℝ) * (1 - μ)

theorem componentStep_def {m : ℕ} (f : Fin m → ℝ → ℝ) (ρ μ : ℝ) (i : Fin m) (x : ℝ) :
    componentStep f ρ μ i x =
      (1 - ρ + ρ / μ) * f i x + (1 - ρ) / (m : ℝ) * (1 - μ) := rfl

@[simp]
lemma componentStep_apply {m : ℕ} (f : Fin m → ℝ → ℝ) (ρ μ : ℝ) (i : Fin m) (x : ℝ) :
    componentStep f ρ μ i x =
      (1 - ρ + ρ / μ) * f i x + (1 - ρ) / (m : ℝ) * (1 - μ) := rfl

private lemma coeff_pos {ρ μ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < 1 - ρ + ρ / μ := by
  have h1 : 1 ≤ 1 / μ := one_le_one_div hμ.1 (le_of_lt hμ.2)
  have h2 : ρ ≤ ρ / μ := by
    rw [div_eq_mul_one_div]
    exact le_mul_of_one_le_right hρ.1 h1
  linarith

private lemma componentStep_zero_pos {m : ℕ} (hm : 0 < m) {f : Fin m → ℝ → ℝ}
    (hf : IsAdmissibleForagingProfile f) {ρ μ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (i : Fin m) :
    0 < componentStep f ρ μ i 0 := by
  rw [componentStep_apply, hf.map_zero, mul_zero, zero_add]
  exact mul_pos (div_pos (sub_pos.mpr hρ.2) (Nat.cast_pos.mpr hm)) (sub_pos.mpr hμ.2)

private lemma hasDerivAt_componentStep {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hf : IsAdmissibleForagingProfile f) (ρ μ : ℝ) (i : Fin m) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (componentStep f ρ μ i) ((1 - ρ + ρ / μ) * deriv (f i) x) x :=
  ((hf.hasDerivAt i hx).const_mul (1 - ρ + ρ / μ)).add_const ((1 - ρ) / (m : ℝ) * (1 - μ))

private lemma continuousAt_componentStep {m : ℕ} (f : Fin m → ℝ → ℝ) (ρ : ℝ) (i : Fin m)
    (x : ℝ) {μ₀ : ℝ} (hμ₀ : μ₀ ≠ 0) :
    ContinuousAt (fun μ ↦ componentStep f ρ μ i x) μ₀ := by
  unfold componentStep
  refine ((continuousAt_const.add (continuousAt_const.div continuousAt_id hμ₀)).mul
    continuousAt_const).add (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))

private lemma componentStep_sub_id_strictConcaveOn {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hf : IsAdmissibleForagingProfile f) {ρ μ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (i : Fin m) :
    StrictConcaveOn ℝ (Set.Ici 0) (fun x ↦ componentStep f ρ μ i x - x) := by
  have hc : 0 < 1 - ρ + ρ / μ := coeff_pos hρ hμ
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hf_sc := (hf.strictConcaveOn i).2 hx hy hxy ha hb hab
  simp only [smul_eq_mul, componentStep_apply] at hf_sc ⊢
  have hlin : (1 - ρ) / (m : ℝ) * (1 - μ) - (a * x + b * y) =
      a * ((1 - ρ) / (m : ℝ) * (1 - μ) - x) + b * ((1 - ρ) / (m : ℝ) * (1 - μ) - y) := by
    calc
      (1 - ρ) / (m : ℝ) * (1 - μ) - (a * x + b * y)
          = (a + b) * ((1 - ρ) / (m : ℝ) * (1 - μ)) - (a * x + b * y) := by rw [hab, one_mul]
      _ = a * ((1 - ρ) / (m : ℝ) * (1 - μ) - x) + b * ((1 - ρ) / (m : ℝ) * (1 - μ) - y) := by
        ring
  nlinarith

private lemma strictConcaveOn_Ici_zero_unique_root {ψ : ℝ → ℝ}
    (hconc : StrictConcaveOn ℝ (Set.Ici 0) ψ) (hψ0 : 0 < ψ 0)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hψa : ψ a = 0) (hψb : ψ b = 0) :
    a = b := by
  by_contra hne
  wlog hlt : a < b with H
  · exact H hconc hψ0 hb ha hψb hψa (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · linarith
  · have hb_pos : 0 < b := lt_trans ha_pos hlt
    have ht : a / b ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos ha_pos hb_pos, (div_lt_one hb_pos).mpr hlt⟩
    have hcomb : (1 - a / b) * 0 + (a / b) * b = a := by
      field_simp [hb_pos.ne']
      ring
    have hgt := hconc.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hb hb_pos.ne
      (sub_pos.mpr ht.2) ht.1 (sub_add_cancel 1 (a / b))
    simp only [smul_eq_mul] at hgt
    rw [hcomb, hψa, hψb, mul_zero, add_zero] at hgt
    linarith [mul_pos (sub_pos.mpr ht.2) hψ0]

/-- Existence and uniqueness of a nonnegative fixed point of `g_{μ, i}` for `0 ≤ ρ < 1`
and `0 < μ < 1`. -/
theorem existsUnique_componentStep_fixedPoint {m : ℕ} (hm : 0 < m) {f : Fin m → ℝ → ℝ}
    (hf : IsAdmissibleForagingProfile f) {ρ μ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (i : Fin m) :
    ∃! x ∈ Set.Ici (0 : ℝ), componentStep f ρ μ i x = x := by
  set ψ : ℝ → ℝ := fun x ↦ componentStep f ρ μ i x - x
  have hψ0 : 0 < ψ 0 := by
    simpa [ψ] using componentStep_zero_pos hm hf hρ hμ i
  obtain ⟨K, _, hK⟩ := hf.tendsto_atTop i
  have hneg : Tendsto (fun x : ℝ ↦ -x) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_id
  have hlim : Tendsto ψ atTop atBot :=
    ((tendsto_const_nhds.mul hK).add tendsto_const_nhds).add_atBot hneg
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim.eventually (eventually_lt_atBot 0))
  set B : ℝ := max 1 R
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left 1 R)
  have hcont : ContinuousOn ψ (Set.Icc 0 B) :=
    ((continuousOn_const.mul ((hf.continuousOn i).mono Set.Icc_subset_Ici_self)).add
      continuousOn_const).sub continuousOn_id
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc' (le_of_lt hB_pos) hcont
    ⟨le_of_lt (hR B (le_max_right 1 R)), le_of_lt hψ0⟩
  refine ⟨x₀, ⟨hx₀_mem.1, sub_eq_zero.mp hx₀_eq⟩, fun y ⟨hy_nn, hy_eq⟩ ↦ ?_⟩
  exact strictConcaveOn_Ici_zero_unique_root (componentStep_sub_id_strictConcaveOn hf hρ hμ i)
    hψ0 hy_nn hx₀_mem.1 (sub_eq_zero.mpr hy_eq) hx₀_eq

/-- Unique nonnegative equilibrium coordinate `h_i(μ)` solving `g_{μ, i}(x) = x` (`(200)`). -/
def componentEquil {m : ℕ} (f : Fin m → ℝ → ℝ) (ρ μ : ℝ) (i : Fin m) : ℝ := by
  classical
  exact if h : 0 < m ∧ IsAdmissibleForagingProfile f ∧ ρ ∈ Set.Ico (0 : ℝ) 1 ∧
      μ ∈ Set.Ioo (0 : ℝ) 1 then
    (existsUnique_componentStep_fixedPoint h.1 h.2.1 h.2.2.1 h.2.2.2 i).choose
  else 0

theorem componentEquil_spec {m : ℕ} (hm : 0 < m) {f : Fin m → ℝ → ℝ}
    (hf : IsAdmissibleForagingProfile f) {ρ μ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (i : Fin m) :
    componentStep f ρ μ i (componentEquil f ρ μ i) = componentEquil f ρ μ i := by
  classical
  have h : 0 < m ∧ IsAdmissibleForagingProfile f ∧ ρ ∈ Set.Ico (0 : ℝ) 1 ∧ μ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hm, hf, hρ, hμ⟩
  simp only [componentEquil, h, and_self, ↓reduceDIte]
  exact (existsUnique_componentStep_fixedPoint hm hf hρ hμ i).choose_spec.1.2

theorem componentEquil_nonneg {m : ℕ} (hm : 0 < m) {f : Fin m → ℝ → ℝ}
    (hf : IsAdmissibleForagingProfile f) {ρ μ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (i : Fin m) :
    0 ≤ componentEquil f ρ μ i := by
  classical
  have h : 0 < m ∧ IsAdmissibleForagingProfile f ∧ ρ ∈ Set.Ico (0 : ℝ) 1 ∧ μ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hm, hf, hρ, hμ⟩
  simp only [componentEquil, h, and_self, ↓reduceDIte]
  exact (existsUnique_componentStep_fixedPoint hm hf hρ hμ i).choose_spec.1.1

theorem componentEquil_pos {m : ℕ} (hm : 0 < m) {f : Fin m → ℝ → ℝ}
    (hf : IsAdmissibleForagingProfile f) {ρ μ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (i : Fin m) :
    0 < componentEquil f ρ μ i := by
  rcases eq_or_lt_of_le (componentEquil_nonneg hm hf hρ hμ i) with h0 | hpos
  · have hfix := componentEquil_spec hm hf hρ hμ i
    rw [← h0] at hfix
    linarith [componentStep_zero_pos hm hf hρ hμ i]
  · exact hpos

theorem componentEquil_eq {m : ℕ} (hm : 0 < m) {f : Fin m → ℝ → ℝ}
    (hf : IsAdmissibleForagingProfile f) {ρ μ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (i : Fin m) {x : ℝ} (hx : 0 ≤ x)
    (hfix : componentStep f ρ μ i x = x) :
    x = componentEquil f ρ μ i := by
  classical
  have h : 0 < m ∧ IsAdmissibleForagingProfile f ∧ ρ ∈ Set.Ico (0 : ℝ) 1 ∧ μ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hm, hf, hρ, hμ⟩
  simp only [componentEquil, h, and_self, ↓reduceDIte]
  exact (existsUnique_componentStep_fixedPoint hm hf hρ hμ i).choose_spec.2 x ⟨hx, hfix⟩

private lemma componentStep_lt_self_of_gt {m : ℕ} (hm : 0 < m) {f : Fin m → ℝ → ℝ}
    (hf : IsAdmissibleForagingProfile f) {ρ μ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (i : Fin m) {x : ℝ}
    (hx : componentEquil f ρ μ i < x) :
    componentStep f ρ μ i x < x := by
  set x₀ := componentEquil f ρ μ i
  have hx₀_pos : 0 < x₀ := componentEquil_pos hm hf hρ hμ i
  have hx_pos : 0 < x := lt_trans hx₀_pos hx
  have ht : x₀ / x ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos hx₀_pos hx_pos, (div_lt_one hx_pos).mpr hx⟩
  have hcomb : (1 - x₀ / x) * 0 + (x₀ / x) * x = x₀ := by
    field_simp [hx_pos.ne']
    ring
  have hgt := (componentStep_sub_id_strictConcaveOn hf hρ hμ i).2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
    (le_of_lt hx_pos) hx_pos.ne (sub_pos.mpr ht.2) ht.1 (sub_add_cancel 1 (x₀ / x))
  simp only [smul_eq_mul] at hgt
  rw [hcomb, componentEquil_spec hm hf hρ hμ i, sub_self] at hgt
  have h0 : 0 < (1 - x₀ / x) * (componentStep f ρ μ i 0 - 0) :=
    mul_pos (sub_pos.mpr ht.2) (by linarith [componentStep_zero_pos hm hf hρ hμ i])
  nlinarith [ht.1]

private lemma componentStep_gt_self_of_lt {m : ℕ} (hm : 0 < m) {f : Fin m → ℝ → ℝ}
    (hf : IsAdmissibleForagingProfile f) {ρ μ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (i : Fin m) {x : ℝ} (hx_nn : 0 ≤ x)
    (hx : x < componentEquil f ρ μ i) :
    x < componentStep f ρ μ i x := by
  rcases eq_or_lt_of_le hx_nn with rfl | hx_pos
  · exact componentStep_zero_pos hm hf hρ hμ i
  · set x₀ := componentEquil f ρ μ i
    have hx₀_pos : 0 < x₀ := componentEquil_pos hm hf hρ hμ i
    have ht : x / x₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos hx_pos hx₀_pos, (div_lt_one hx₀_pos).mpr hx⟩
    have hcomb : (1 - x / x₀) * 0 + (x / x₀) * x₀ = x := by
      field_simp [hx₀_pos.ne']
      ring
    have hgt := (componentStep_sub_id_strictConcaveOn hf hρ hμ i).2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
      (le_of_lt hx₀_pos) hx₀_pos.ne (sub_pos.mpr ht.2) ht.1 (sub_add_cancel 1 (x / x₀))
    simp only [smul_eq_mul] at hgt
    rw [hcomb, componentEquil_spec hm hf hρ hμ i, sub_self, mul_zero, add_zero] at hgt
    have h0 : 0 < (1 - x / x₀) * (componentStep f ρ μ i 0 - 0) :=
      mul_pos (sub_pos.mpr ht.2) (by linarith [componentStep_zero_pos hm hf hρ hμ i])
    linarith

/-- Equation `\eqref{sigma}`: `0 < deriv (componentStep f ρ μ i) (componentEquil f ρ μ i) < 1`. -/
theorem deriv_componentStep_componentEquil_pos {m : ℕ} (hm : 0 < m) {f : Fin m → ℝ → ℝ}
    (hf : IsAdmissibleForagingProfile f) {ρ μ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (i : Fin m) :
    0 < deriv (componentStep f ρ μ i) (componentEquil f ρ μ i) := by
  set x₀ := componentEquil f ρ μ i
  have hx₀_pos : 0 < x₀ := componentEquil_pos hm hf hρ hμ i
  rw [(hasDerivAt_componentStep hf ρ μ i hx₀_pos).deriv]
  exact mul_pos (coeff_pos hρ hμ) (hf.deriv_pos i x₀ (le_of_lt hx₀_pos))

theorem deriv_g_componentEquil_lt_one {m : ℕ} (hm : 0 < m) {f : Fin m → ℝ → ℝ}
    (hf : IsAdmissibleForagingProfile f) {ρ μ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (i : Fin m) :
    deriv (componentStep f ρ μ i) (componentEquil f ρ μ i) < 1 := by
  set x₀ := componentEquil f ρ μ i
  set ψ : ℝ → ℝ := fun x ↦ componentStep f ρ μ i x - x
  have hx₀_pos : 0 < x₀ := componentEquil_pos hm hf hρ hμ i
  have hcont : ContinuousOn ψ (Set.Icc 0 x₀) :=
    ((continuousOn_const.mul ((hf.continuousOn i).mono Set.Icc_subset_Ici_self)).add
      continuousOn_const).sub continuousOn_id
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ
    (fun x ↦ (1 - ρ + ρ / μ) * deriv (f i) x - 1) hx₀_pos hcont
    (fun x hx ↦ (hasDerivAt_componentStep hf ρ μ i hx.1).sub (hasDerivAt_id x))
  have hψ0 : 0 < ψ 0 := by
    simpa [ψ] using componentStep_zero_pos hm hf hρ hμ i
  have hψx₀ : ψ x₀ = 0 := sub_eq_zero.mpr (componentEquil_spec hm hf hρ hμ i)
  have hc_neg : (1 - ρ + ρ / μ) * deriv (f i) c - 1 < 0 := by
    rw [hslope, hψx₀, zero_sub, sub_zero, div_neg_iff]
    exact Or.inr ⟨neg_lt_zero.mpr hψ0, hx₀_pos⟩
  have hanti : deriv (f i) x₀ < deriv (f i) c :=
    hf.strictAntiOn_deriv i (le_of_lt hc.1) (le_of_lt hx₀_pos) hc.2
  rw [(hasDerivAt_componentStep hf ρ μ i hx₀_pos).deriv]
  nlinarith [coeff_pos hρ hμ]

/-- Strict antitonicity of `μ ↦ componentEquil f ρ μ i` on `(0, 1)`. -/
theorem componentEquil_strictAnti {m : ℕ} (hm : 0 < m) {f : Fin m → ℝ → ℝ}
    (hf : IsAdmissibleForagingProfile f) {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) (i : Fin m) :
    StrictAntiOn (fun μ ↦ componentEquil f ρ μ i) (Set.Ioo 0 1) := by
  intro μ₁ hμ₁ μ₂ hμ₂ hlt
  set x₂ := componentEquil f ρ μ₂ i
  have hx₂_pos : 0 < x₂ := componentEquil_pos hm hf hρ hμ₂ i
  have hstep_gt : x₂ < componentStep f ρ μ₁ i x₂ := by
    have hfix2 := componentEquil_spec hm hf hρ hμ₂ i
    rw [componentStep_apply] at hfix2 ⊢
    have h1 : ρ * f i x₂ / μ₂ ≤ ρ * f i x₂ / μ₁ :=
      div_le_div_of_nonneg_left (mul_nonneg hρ.1 (le_of_lt (hf.pos i hx₂_pos))) hμ₁.1 (le_of_lt hlt)
    have h2 : (1 - ρ) / (m : ℝ) * (1 - μ₂) < (1 - ρ) / (m : ℝ) * (1 - μ₁) :=
      mul_lt_mul_of_pos_left (by linarith) (div_pos (sub_pos.mpr hρ.2) (Nat.cast_pos.mpr hm))
    have hrew1 : (1 - ρ + ρ / μ₁) * f i x₂ = (1 - ρ) * f i x₂ + ρ * f i x₂ / μ₁ := by ring
    have hrew2 : (1 - ρ + ρ / μ₂) * f i x₂ = (1 - ρ) * f i x₂ + ρ * f i x₂ / μ₂ := by ring
    dsimp [x₂] at hfix2 ⊢
    linarith
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hgt
  · have hfix := componentEquil_spec hm hf hρ hμ₁ i
    rw [heq] at hfix
    linarith
  · linarith [componentStep_lt_self_of_gt hm hf hρ hμ₁ i hgt]

/-- Continuity of `μ ↦ componentEquil f ρ μ i` on `(0, 1)`. -/
theorem componentEquil_continuousOn {m : ℕ} (hm : 0 < m) {f : Fin m → ℝ → ℝ}
    (hf : IsAdmissibleForagingProfile f) {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) (i : Fin m) :
    ContinuousOn (fun μ ↦ componentEquil f ρ μ i) (Set.Ioo 0 1) := by
  rw [Metric.continuousOn_iff]
  intro μ₀ hμ₀ ε hε
  set x₀ := componentEquil f ρ μ₀ i
  have hx₀_pos : 0 < x₀ := componentEquil_pos hm hf hρ hμ₀ i
  set δx : ℝ := min (ε / 2) (x₀ / 2)
  have hδx_pos : 0 < δx := lt_min (half_pos hε) (half_pos hx₀_pos)
  have hlow_nn : 0 ≤ x₀ - δx := by linarith [min_le_right (ε / 2) (x₀ / 2)]
  have hgt_low : x₀ - δx < componentStep f ρ μ₀ i (x₀ - δx) :=
    componentStep_gt_self_of_lt hm hf hρ hμ₀ i hlow_nn (by linarith)
  have hlt_high : componentStep f ρ μ₀ i (x₀ + δx) < x₀ + δx :=
    componentStep_lt_self_of_gt hm hf hρ hμ₀ i (by linarith)
  have hev_low := (continuousAt_componentStep f ρ i (x₀ - δx) hμ₀.1.ne').eventually
    (eventually_gt_nhds hgt_low)
  have hev_high := (continuousAt_componentStep f ρ i (x₀ + δx) hμ₀.1.ne').eventually
    (eventually_lt_nhds hlt_high)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp (hev_low.and hev_high)
  refine ⟨δ, hδ_pos, fun μ hμ hdist ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hball hdist
  have h_above : x₀ - δx < componentEquil f ρ μ i := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hfix := componentEquil_spec hm hf hρ hμ i; rw [heq] at hfix; linarith
    · linarith [componentStep_lt_self_of_gt hm hf hρ hμ i hlt]
  have h_below : componentEquil f ρ μ i < x₀ + δx := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hgt
    · have hfix := componentEquil_spec hm hf hρ hμ i; rw [← heq] at hfix; linarith
    · linarith [componentStep_gt_self_of_lt hm hf hρ hμ i (by linarith) hgt]
  rw [Real.dist_eq, abs_lt]
  have hδx_le : δx ≤ ε / 2 := min_le_left (ε / 2) (x₀ / 2)
  constructor <;> linarith

/-- Equation `\eqref{hlim}`: `lim_{μ → 1⁻} h_i(μ) = 0`. -/
theorem tendsto_componentEquil_one {m : ℕ} (hm : 0 < m) {f : Fin m → ℝ → ℝ}
    (hf : IsAdmissibleForagingProfile f) {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) (i : Fin m) :
    Tendsto (fun μ ↦ componentEquil f ρ μ i) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hlt1 : componentStep f ρ 1 i ε < ε := by
    rw [componentStep_apply]
    have hsimp : (1 - ρ + ρ / 1) * f i ε + (1 - ρ) / (m : ℝ) * (1 - 1) = f i ε := by ring
    rw [hsimp]
    exact hf.lt_self i hε
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp
    ((continuousAt_componentStep f ρ i ε one_ne_zero).eventually (eventually_lt_nhds hlt1))
  refine ⟨min δ (1 / 2), lt_min hδ_pos (by norm_num), fun μ hμ hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hdist
  have hμ_mem : μ ∈ Set.Ioo (0 : ℝ) 1 := by
    have := min_le_right δ (1 / 2 : ℝ)
    exact ⟨by linarith [Set.mem_Iio.mp hμ], Set.mem_Iio.mp hμ⟩
  have hstep_ε : componentStep f ρ μ i ε < ε := by
    refine hball ?_
    rw [Real.dist_eq, abs_lt]
    have := min_le_left δ (1 / 2 : ℝ)
    exact ⟨by linarith, by linarith⟩
  have h_pos : 0 < componentEquil f ρ μ i := componentEquil_pos hm hf hρ hμ_mem i
  have h_lt : componentEquil f ρ μ i < ε := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hgt
    · have hfix := componentEquil_spec hm hf hρ hμ_mem i; rw [← heq] at hfix; linarith
    · linarith [componentStep_gt_self_of_lt hm hf hρ hμ_mem i (le_of_lt hε) hgt]
  rw [Real.dist_eq, sub_zero, abs_of_pos h_pos]
  exact h_lt

/-- When `0 < ρ < 1`, `lim_{μ → 0⁺} h_i(μ) = +∞`. -/
theorem tendsto_componentEquil_zero {m : ℕ} (hm : 0 < m) {f : Fin m → ℝ → ℝ}
    (hf : IsAdmissibleForagingProfile f) {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1) (i : Fin m) :
    Tendsto (fun μ ↦ componentEquil f ρ μ i) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hρ : ρ ∈ Set.Ico (0 : ℝ) 1 := ⟨le_of_lt hρ_pos, hρ_lt⟩
  rw [tendsto_atTop]
  intro B
  set M : ℝ := max 1 B
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 B)
  have hM1_pos : 0 < M + 1 := by linarith
  have hfM_pos : 0 < f i M := hf.pos i hM_pos
  set δ : ℝ := min (1 / 2) (ρ * f i M / (M + 1))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (mul_pos hρ_pos hfM_pos) hM1_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun μ hdist hμ_pos ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hμ_pos] at hdist
  have hμ_mem : μ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hμ_pos, lt_of_lt_of_le (lt_of_lt_of_le hdist (min_le_left _ _)) (by norm_num)⟩
  have hμ_bound : μ < ρ * f i M / (M + 1) := lt_of_lt_of_le hdist (min_le_right _ _)
  have hstep_M : M < componentStep f ρ μ i M := by
    rw [componentStep_apply]
    have h1 : 0 < (1 - ρ) * f i M := mul_pos (sub_pos.mpr hρ_lt) hfM_pos
    have h2 : 0 < (1 - ρ) / (m : ℝ) * (1 - μ) :=
      mul_pos (div_pos (sub_pos.mpr hρ_lt) (Nat.cast_pos.mpr hm)) (sub_pos.mpr hμ_mem.2)
    have h3 : M + 1 < ρ * f i M / μ := by
      rw [lt_div_iff₀ hμ_pos]
      have := (lt_div_iff₀ hM1_pos).mp hμ_bound
      linarith
    have hrew : (1 - ρ + ρ / μ) * f i M = (1 - ρ) * f i M + ρ * f i M / μ := by ring
    linarith
  have hM_lt : M < componentEquil f ρ μ i := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hgt
    · have hfix := componentEquil_spec hm hf hρ hμ_mem i; rw [heq] at hfix; linarith
    · linarith [componentStep_lt_self_of_gt hm hf hρ hμ_mem i hgt]
  exact le_trans (le_max_right 1 B) (le_of_lt hM_lt)

private lemma continuousOn_sum_univ {m : ℕ} {g : Fin m → ℝ → ℝ} {s : Set ℝ}
    (hg : ∀ i, ContinuousOn (g i) s) :
    ContinuousOn (fun x ↦ ∑ i : Fin m, g i x) s := by
  classical
  have hfin : ∀ t : Finset (Fin m), ContinuousOn (fun x ↦ ∑ i ∈ t, g i x) s := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hg a).add ih
  exact hfin Finset.univ

private lemma tendsto_sum_finset {ι α : Type*} {l : Filter α} (t : Finset ι) {g : ι → α → ℝ}
    {c : ι → ℝ} (hg : ∀ i ∈ t, Tendsto (g i) l (nhds (c i))) :
    Tendsto (fun x ↦ ∑ i ∈ t, g i x) l (nhds (∑ i ∈ t, c i)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Existence and uniqueness of the steady state `u ∈ probSimplex m` for `0 ≤ ρ < 1`
under any admissible foraging profile `f`. -/
theorem existsUnique_isInfSteadyState {m : ℕ} (hm : 0 < m) {f : Fin m → ℝ → ℝ}
    (hf : IsAdmissibleForagingProfile f) {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) :
    ∃! u : Fin m → ℝ, IsInfSteadyState f ρ u := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have huniv : (Finset.univ : Finset (Fin m)).Nonempty := by
    rw [Finset.univ_nonempty_iff]; exact Fin.pos_iff_nonempty.mp hm
  set Φ : ℝ → ℝ := fun μ ↦ ∑ i : Fin m, f i (componentEquil f ρ μ i) - μ
  have hΦ_cont : ContinuousOn Φ (Set.Ioo 0 1) :=
    (continuousOn_sum_univ fun i ↦ (hf.continuousOn i).comp
      (componentEquil_continuousOn hm hf hρ i)
      (fun μ hμ ↦ componentEquil_nonneg hm hf hρ hμ i)).sub continuousOn_id
  have hΦ_anti : StrictAntiOn Φ (Set.Ioo 0 1) := by
    intro μ₁ hμ₁ μ₂ hμ₂ hlt
    dsimp [Φ]
    have hsum_lt : ∑ i : Fin m, f i (componentEquil f ρ μ₂ i) <
        ∑ i : Fin m, f i (componentEquil f ρ μ₁ i) :=
      Finset.sum_lt_sum_of_nonempty huniv fun i _ ↦ hf.strictMonoOn i
        (componentEquil_nonneg hm hf hρ hμ₂ i) (componentEquil_nonneg hm hf hρ hμ₁ i)
        (componentEquil_strictAnti hm hf hρ i hμ₁ hμ₂ hlt)
    linarith
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set c₀ : ℝ := ∑ i : Fin m, f i (componentEquil f ρ (1 / 2) i)
  have hc₀_pos : 0 < c₀ := Finset.sum_pos (fun i _ ↦
    hf.pos i (componentEquil_pos hm hf hρ hhalf i)) huniv
  set μ_a : ℝ := min (1 / 2) (c₀ / 2)
  have hμa_pos : 0 < μ_a := lt_min (by norm_num) (half_pos hc₀_pos)
  have hμa_mem : μ_a ∈ Set.Ioo (0 : ℝ) 1 := ⟨hμa_pos, by linarith [min_le_left (1 / 2) (c₀ / 2)]⟩
  have hΦ_a_pos : 0 < Φ μ_a := by
    dsimp [Φ]
    have hsum_ge : c₀ ≤ ∑ i : Fin m, f i (componentEquil f ρ μ_a i) :=
      Finset.sum_le_sum fun i _ ↦ (hf.strictMonoOn i).monotoneOn
        (componentEquil_nonneg hm hf hρ hhalf i) (componentEquil_nonneg hm hf hρ hμa_mem i)
        ((componentEquil_strictAnti hm hf hρ i).antitoneOn hμa_mem hhalf (min_le_left _ _))
    linarith [min_le_right (1 / 2 : ℝ) (c₀ / 2)]
  have hΦ_lim : Tendsto Φ (nhdsWithin 1 (Set.Iio 1)) (nhds (0 - 1)) := by
    have hev_pos : ∀ᶠ μ in nhdsWithin 1 (Set.Iio 1), (0 : ℝ) < μ :=
      nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
    have hsum_lim : Tendsto (fun μ ↦ ∑ i : Fin m, f i (componentEquil f ρ μ i))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (∑ _i : Fin m, (0 : ℝ))) := by
      refine tendsto_sum_finset Finset.univ fun i _ ↦ ?_
      have hcont0 : ContinuousWithinAt (f i) (Set.Ici 0) 0 :=
        (hf.continuousOn i) 0 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
      have ht0 : Tendsto (f i) (nhdsWithin 0 (Set.Ici 0)) (nhds 0) := by
        have h := hcont0.tendsto
        rwa [hf.map_zero] at h
      refine ht0.comp ?_
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_componentEquil_one hm hf hρ i, ?_⟩
      filter_upwards [hev_pos, self_mem_nhdsWithin] with μ hμ0 hμ1
      exact componentEquil_nonneg hm hf hρ ⟨hμ0, Set.mem_Iio.mp hμ1⟩ i
    rw [Finset.sum_const_zero] at hsum_lim
    exact hsum_lim.sub continuousWithinAt_id
  have hev_all : ∀ᶠ μ in nhdsWithin 1 (Set.Iio 1), μ ∈ Set.Iio 1 ∧ Φ μ < 0 ∧ μ_a < μ :=
    Filter.Eventually.and self_mem_nhdsWithin
      (Filter.Eventually.and (hΦ_lim.eventually (eventually_lt_nhds (by norm_num)))
        (nhdsWithin_le_nhds (Ioi_mem_nhds hμa_mem.2)))
  obtain ⟨μ_b, hμb_lt1, hΦ_b_neg, hμa_lt_b⟩ := hev_all.exists
  have hcont_ab : ContinuousOn Φ (Set.Icc μ_a μ_b) :=
    hΦ_cont.mono (fun μ hμ ↦ ⟨lt_of_lt_of_le hμa_pos hμ.1, lt_of_le_of_lt hμ.2 hμb_lt1⟩)
  obtain ⟨μ_star, hμs_ab, hΦ_star⟩ := intermediate_value_Icc' (le_of_lt hμa_lt_b) hcont_ab
    ⟨le_of_lt hΦ_b_neg, le_of_lt hΦ_a_pos⟩
  have hμs_mem : μ_star ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le hμa_pos hμs_ab.1, lt_of_le_of_lt hμs_ab.2 hμb_lt1⟩
  have hsum_f_star : ∑ i : Fin m, f i (componentEquil f ρ μ_star i) = μ_star :=
    sub_eq_zero.mp hΦ_star
  set u_star : Fin m → ℝ := fun i ↦ componentEquil f ρ μ_star i
  have hu_sum : ∑ i : Fin m, u_star i = 1 := by
    calc
      ∑ i : Fin m, u_star i
          = ∑ i : Fin m, componentStep f ρ μ_star i (u_star i) :=
        Finset.sum_congr rfl fun i _ ↦ (componentEquil_spec hm hf hρ hμs_mem i).symm
      _ = (1 - ρ + ρ / μ_star) * (∑ i : Fin m, f i (u_star i)) +
          (m : ℝ) * ((1 - ρ) / (m : ℝ) * (1 - μ_star)) := by
        simp only [componentStep_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ = 1 := by
        rw [hsum_f_star]
        field_simp [hμs_mem.1.ne', hm_ne]
        ring
  have hu_simp : u_star ∈ probSimplex m :=
    mem_probSimplex_iff.mpr ⟨fun i ↦ componentEquil_nonneg hm hf hρ hμs_mem i, hu_sum⟩
  have hu_ss : IsInfSteadyState f ρ u_star := by
    rw [isInfSteadyState_iff_uss hm hf ρ hu_simp]
    intro i; rw [hsum_f_star]; exact (componentEquil_spec hm hf hρ hμs_mem i).symm
  refine ⟨u_star, hu_ss, fun u hu ↦ ?_⟩
  set μ := ∑ j : Fin m, f j (u j)
  have hμ_mem : μ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨sum_f_pos_of_mem_probSimplex hf hu.1, sum_f_lt_one_of_mem_probSimplex hf hu.1⟩
  have hu_eq_h : ∀ i : Fin m, u i = componentEquil f ρ μ i := fun i ↦
    componentEquil_eq hm hf hρ hμ_mem i ((mem_probSimplex_iff.mp hu.1).1 i)
      ((isInfSteadyState_iff_uss hm hf ρ hu.1).mp hu i).symm
  have hΦ_μ : Φ μ = 0 := by
    dsimp [Φ]
    have hsum_eq : ∑ i : Fin m, f i (componentEquil f ρ μ i) = μ := by
      simp_rw [← hu_eq_h]
      rfl
    linarith
  have hμ_eq : μ = μ_star := hΦ_anti.injOn hμ_mem hμs_mem (hΦ_μ.trans hΦ_star.symm)
  ext i
  rw [hu_eq_h i, hμ_eq]

/-- Unique steady state `u(ρ) ∈ probSimplex m` for `0 ≤ ρ < 1`. -/
def infSteadyState {m : ℕ} (f : Fin m → ℝ → ℝ) (ρ : ℝ) : Fin m → ℝ := by
  classical
  exact if h : 0 < m ∧ IsAdmissibleForagingProfile f ∧ ρ ∈ Set.Ico (0 : ℝ) 1 then
    (existsUnique_isInfSteadyState h.1 h.2.1 h.2.2).choose
  else fun _ ↦ 0

theorem infSteadyState_spec {m : ℕ} (hm : 0 < m) {f : Fin m → ℝ → ℝ}
    (hf : IsAdmissibleForagingProfile f) {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) :
    IsInfSteadyState f ρ (infSteadyState f ρ) := by
  classical
  have h : 0 < m ∧ IsAdmissibleForagingProfile f ∧ ρ ∈ Set.Ico (0 : ℝ) 1 := ⟨hm, hf, hρ⟩
  simp only [infSteadyState, h, and_self, ↓reduceDIte]
  exact (existsUnique_isInfSteadyState hm hf hρ).choose_spec.1

theorem infSteadyState_eq {m : ℕ} (hm : 0 < m) {f : Fin m → ℝ → ℝ}
    (hf : IsAdmissibleForagingProfile f) {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1)
    {u : Fin m → ℝ} (hu : IsInfSteadyState f ρ u) :
    u = infSteadyState f ρ := by
  classical
  have h : 0 < m ∧ IsAdmissibleForagingProfile f ∧ ρ ∈ Set.Ico (0 : ℝ) 1 := ⟨hm, hf, hρ⟩
  simp only [infSteadyState, h, and_self, ↓reduceDIte]
  exact (existsUnique_isInfSteadyState hm hf hρ).choose_spec.2 u hu

theorem infSteadyState_mem_probSimplex {m : ℕ} (hm : 0 < m) {f : Fin m → ℝ → ℝ}
    (hf : IsAdmissibleForagingProfile f) {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) :
    infSteadyState f ρ ∈ probSimplex m :=
  (infSteadyState_spec hm hf hρ).1

theorem infSteadyState_pos {m : ℕ} (hm : 0 < m) {f : Fin m → ℝ → ℝ}
    (hf : IsAdmissibleForagingProfile f) {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) (i : Fin m) :
    0 < infSteadyState f ρ i := by
  set u := infSteadyState f ρ
  have hu := infSteadyState_spec hm hf hρ
  set μ := ∑ j : Fin m, f j (u j)
  have hμ : μ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨sum_f_pos_of_mem_probSimplex hf hu.1, sum_f_lt_one_of_mem_probSimplex hf hu.1⟩
  have heq : u i = componentEquil f ρ μ i :=
    componentEquil_eq hm hf hρ hμ i ((mem_probSimplex_iff.mp hu.1).1 i)
      ((isInfSteadyState_iff_uss hm hf ρ hu.1).mp hu i).symm
  rw [heq]
  exact componentEquil_pos hm hf hρ hμ i

/-- Long-term steady-state reward rate `μ(ρ) = ∑ i, f i (u_i(ρ))` for `0 ≤ ρ < 1`. -/
@[expose] def infRewardRate {m : ℕ} (f : Fin m → ℝ → ℝ) (ρ : ℝ) : ℝ :=
  ∑ i : Fin m, f i (infSteadyState f ρ i)

theorem infRewardRate_def {m : ℕ} (f : Fin m → ℝ → ℝ) (ρ : ℝ) :
    infRewardRate f ρ = ∑ i : Fin m, f i (infSteadyState f ρ i) := rfl

lemma infRewardRate_pos {m : ℕ} (hm : 0 < m) {f : Fin m → ℝ → ℝ}
    (hf : IsAdmissibleForagingProfile f) {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) :
    0 < infRewardRate f ρ :=
  sum_f_pos_of_mem_probSimplex hf (infSteadyState_mem_probSimplex hm hf hρ)

lemma infRewardRate_lt_one {m : ℕ} (hm : 0 < m) {f : Fin m → ℝ → ℝ}
    (hf : IsAdmissibleForagingProfile f) {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) :
    infRewardRate f ρ < 1 :=
  sum_f_lt_one_of_mem_probSimplex hf (infSteadyState_mem_probSimplex hm hf hρ)

/-- Infinite-population steady-state reward rate specialized to Michaelis-Menten foraging rates
`f i x = K i * x / (K i + x)`. -/
@[expose] def infRateK {m : ℕ} (K : Fin m → ℝ) (ρ : ℝ) : ℝ :=
  infRewardRate (fun i ↦ foragingRate (K i)) ρ

theorem infRateK_def {m : ℕ} (K : Fin m → ℝ) (ρ : ℝ) :
    infRateK K ρ = infRewardRate (fun i ↦ foragingRate (K i)) ρ := rfl

/-! ### Steady states at `ρ = 1` and the `ρ → 1⁻` limit -/

/-- Support-restricted equilibrium `\eqref{ssrho1}` at `ρ = 1` supported on a nonempty site
subset `I : Finset (Fin m)`. -/
@[expose] def supportSteadyState {m : ℕ} (K : Fin m → ℝ) (I : Finset (Fin m)) (i : Fin m) : ℝ :=
  if i ∈ I then K i / ∑ j ∈ I, K j else 0

theorem supportSteadyState_def {m : ℕ} (K : Fin m → ℝ) (I : Finset (Fin m)) (i : Fin m) :
    supportSteadyState K I i = if i ∈ I then K i / ∑ j ∈ I, K j else 0 := rfl

@[simp]
lemma supportSteadyState_apply {m : ℕ} (K : Fin m → ℝ) (I : Finset (Fin m)) (i : Fin m) :
    supportSteadyState K I i = if i ∈ I then K i / ∑ j ∈ I, K j else 0 := rfl

/-- Steady-state reward rate `\eqref{mu_rho1}` associated with the support `I` at `ρ = 1`. -/
@[expose] def supportRewardRate {m : ℕ} (K : Fin m → ℝ) (I : Finset (Fin m)) : ℝ :=
  (∑ i ∈ I, K i) / (1 + ∑ i ∈ I, K i)

theorem supportRewardRate_def {m : ℕ} (K : Fin m → ℝ) (I : Finset (Fin m)) :
    supportRewardRate K I = (∑ i ∈ I, K i) / (1 + ∑ i ∈ I, K i) := rfl

lemma supportSteadyState_mem_probSimplex {m : ℕ} {K : Fin m → ℝ} (hK : ∀ i, 0 < K i)
    {I : Finset (Fin m)} (hI : I.Nonempty) :
    supportSteadyState K I ∈ probSimplex m := by
  have hS : 0 < ∑ j ∈ I, K j := Finset.sum_pos (fun i _ ↦ hK i) hI
  rw [mem_probSimplex_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [supportSteadyState_apply]
    split_ifs
    · exact div_nonneg (le_of_lt (hK i)) (le_of_lt hS)
    · exact le_rfl
  · simp only [supportSteadyState_apply, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div]
    exact div_self hS.ne'

lemma sum_foragingRate_supportSteadyState {m : ℕ} {K : Fin m → ℝ} (hK : ∀ i, 0 < K i)
    {I : Finset (Fin m)} (hI : I.Nonempty) :
    ∑ i : Fin m, foragingRate (K i) (supportSteadyState K I i) = supportRewardRate K I := by
  have hS : 0 < ∑ j ∈ I, K j := Finset.sum_pos (fun i _ ↦ hK i) hI
  have h1S : 1 + ∑ j ∈ I, K j ≠ 0 := by linarith
  have hterm : ∀ i : Fin m, foragingRate (K i) (supportSteadyState K I i) =
      if i ∈ I then K i / (1 + ∑ j ∈ I, K j) else 0 := by
    intro i
    rw [supportSteadyState_apply, foragingRate_def]
    split_ifs with hi
    · field_simp [(hK i).ne', hS.ne', h1S]; ring
    · simp
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_div,
    supportRewardRate_def]

/-- Every nonempty subset `I ⊆ Finset.univ` defines a steady state `supportSteadyState K I`
at `ρ = 1`. -/
theorem isInfSteadyState_supportSteadyState {m : ℕ} (hm : 0 < m) {K : Fin m → ℝ}
    (hK : ∀ i, 0 < K i) {I : Finset (Fin m)} (hI : I.Nonempty) :
    IsInfSteadyState (fun i ↦ foragingRate (K i)) 1 (supportSteadyState K I) := by
  rw [isInfSteadyState_iff_uss hm (isAdmissibleForagingProfile_foragingRate hK) 1
    (supportSteadyState_mem_probSimplex hK hI), sum_foragingRate_supportSteadyState hK hI]
  have hS : 0 < ∑ j ∈ I, K j := Finset.sum_pos (fun i _ ↦ hK i) hI
  have h1S : 1 + ∑ j ∈ I, K j ≠ 0 := by linarith
  intro i
  rw [supportSteadyState_apply, supportRewardRate_def, foragingRate_def]
  split_ifs with hi
  · field_simp [(hK i).ne', hS.ne', h1S]; ring
  · simp

/-- Classification of all steady states at `ρ = 1` (`\label{sss_gencond1}`–`\label{mu_rho1}`):
every steady state `u` at `ρ = 1` equals `supportSteadyState K I` on its support
`I = Finset.univ.filter (fun i ↦ u i ≠ 0)`. -/
theorem eq_supportSteadyState_of_isInfSteadyState_one {m : ℕ} (hm : 0 < m) {K : Fin m → ℝ}
    (hK : ∀ i, 0 < K i) {u : Fin m → ℝ}
    (hu : IsInfSteadyState (fun i ↦ foragingRate (K i)) 1 u) :
    (Finset.univ.filter (fun i ↦ u i ≠ 0)).Nonempty ∧
      u = supportSteadyState K (Finset.univ.filter (fun i ↦ u i ≠ 0)) := by
  have hf := isAdmissibleForagingProfile_foragingRate hK
  have hu_mem := mem_probSimplex_iff.mp hu.1
  set I : Finset (Fin m) := Finset.univ.filter (fun i ↦ u i ≠ 0)
  have hI : I.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hall0 : ∀ i : Fin m, u i = 0 := by
      intro i; by_contra hne
      have hmem : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [hempty] at hmem; exact Finset.notMem_empty i hmem
    have hsum := hu_mem.2
    simp [hall0] at hsum
  set μ : ℝ := ∑ j : Fin m, foragingRate (K j) (u j)
  have hμ_pos : 0 < μ := sum_f_pos_of_mem_probSimplex hf hu.1
  have huss := (isInfSteadyState_iff_uss hm hf 1 hu.1).mp hu
  have hcomp : ∀ i ∈ I, u i = K i * (1 - μ) / μ := by
    intro i hi
    have hui_ne : u i ≠ 0 := (Finset.mem_filter.mp hi).2
    have h1 := huss i
    rw [foragingRate_def] at h1
    have hsimp : (1 - 1 + 1 / μ) * (K i * u i / (K i + u i)) +
        (1 - 1) / (m : ℝ) * (1 - μ) = (1 / μ) * (K i * u i / (K i + u i)) := by ring
    rw [hsimp] at h1
    have hden : K i + u i ≠ 0 := by linarith [hK i, hu_mem.1 i]
    have h2 : μ * (K i + u i) = K i := by
      refine mul_left_cancel₀ hui_ne ?_
      calc
        u i * (μ * (K i + u i)) = ((1 / μ) * (K i * u i / (K i + u i))) * (μ * (K i + u i)) := by
          nth_rw 1 [h1]
        _ = u i * K i := by field_simp [hμ_pos.ne', hden]
    field_simp [hμ_pos.ne']; linarith
  have hsum_I : ∑ i ∈ I, u i = 1 := by
    rw [← hu_mem.2]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by simpa [I] using hi
  have hS_pos : 0 < ∑ j ∈ I, K j := Finset.sum_pos (fun i _ ↦ hK i) hI
  have hratio : (1 - μ) / μ = 1 / ∑ j ∈ I, K j := by
    have h1 : (∑ j ∈ I, K j) * ((1 - μ) / μ) = 1 := by
      calc
        (∑ j ∈ I, K j) * ((1 - μ) / μ) = ∑ i ∈ I, K i * (1 - μ) / μ := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
        _ = ∑ i ∈ I, u i := Finset.sum_congr rfl fun i hi ↦ (hcomp i hi).symm
        _ = 1 := hsum_I
    field_simp [hS_pos.ne', hμ_pos.ne'] at h1 ⊢; linarith
  refine ⟨hI, funext fun i ↦ ?_⟩
  rw [supportSteadyState_apply]
  by_cases hi : i ∈ I
  · simp only [hi, ↓reduceIte]
    rw [hcomp i hi, mul_div_assoc, hratio, one_div, div_eq_mul_inv]
  · simp [hi]; simpa [I] using hi

/-- Exact sum-of-squares identity measuring the gap between `S / (1 + S)` and the total
foraging rate on the simplex. -/
private lemma sum_foragingRate_sq_identity {m : ℕ} {K : Fin m → ℝ} (hK : ∀ i, 0 < K i)
    {u : Fin m → ℝ} (hu : u ∈ probSimplex m) :
    (∑ i : Fin m, K i) / (1 + ∑ i : Fin m, K i) -
      ∑ i : Fin m, foragingRate (K i) (u i) =
      (1 / (1 + ∑ i : Fin m, K i) ^ 2) *
        ∑ i : Fin m, (K i - (∑ j : Fin m, K j) * u i) ^ 2 / (K i + u i) := by
  have hu_mem := mem_probSimplex_iff.mp hu
  set S : ℝ := ∑ i : Fin m, K i
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ le_of_lt (hK i)
  have h1S : 1 + S ≠ 0 := by linarith
  have hterm : ∀ i : Fin m,
      (K i - S * u i) ^ 2 / (K i + u i) =
        (1 + S) ^ 2 * (K i - foragingRate (K i) (u i)) + S ^ 2 * u i - S * (S + 2) * K i := by
    intro i
    have hden : K i + u i ≠ 0 := by linarith [hK i, hu_mem.1 i]
    rw [foragingRate_def]; field_simp [hden]; ring
  have hsum_sq : ∑ i : Fin m, (K i - S * u i) ^ 2 / (K i + u i) =
      (1 + S) ^ 2 * (S - ∑ i : Fin m, foragingRate (K i) (u i)) +
        S ^ 2 * (∑ i : Fin m, u i) - S * (S + 2) * S := by
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_sub_distrib]
    dsimp [S]
  rw [hu_mem.2, mul_one] at hsum_sq
  rw [hsum_sq]; field_simp [h1S]; ring

/-- Global upper bound `\eqref{wmaximization}`: on `probSimplex m`, the total foraging
rate never exceeds `(∑ i, K i) / (1 + ∑ i, K i)`. -/
theorem sum_foragingRate_le {m : ℕ} {K : Fin m → ℝ} (hK : ∀ i, 0 < K i)
    {u : Fin m → ℝ} (hu : u ∈ probSimplex m) :
    ∑ i : Fin m, foragingRate (K i) (u i) ≤ (∑ i : Fin m, K i) / (1 + ∑ i : Fin m, K i) := by
  have hu_mem := mem_probSimplex_iff.mp hu
  have hid := sum_foragingRate_sq_identity hK hu
  have hrhs : 0 ≤ (1 / (1 + ∑ i : Fin m, K i) ^ 2) *
      ∑ i : Fin m, (K i - (∑ j : Fin m, K j) * u i) ^ 2 / (K i + u i) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
      div_nonneg (sq_nonneg _) (by linarith [hK i, hu_mem.1 i]))
  linarith

/-- Equality characterization in `sum_foragingRate_le`: equality holds if and only if
`u i = K i / ∑ j, K j` for every `i`. -/
theorem sum_foragingRate_eq_iff {m : ℕ} (hm : 0 < m) {K : Fin m → ℝ} (hK : ∀ i, 0 < K i)
    {u : Fin m → ℝ} (hu : u ∈ probSimplex m) :
    ∑ i : Fin m, foragingRate (K i) (u i) = (∑ i : Fin m, K i) / (1 + ∑ i : Fin m, K i) ↔
      ∀ i : Fin m, u i = K i / ∑ j : Fin m, K j := by
  have hu_mem := mem_probSimplex_iff.mp hu
  have huniv : (Finset.univ : Finset (Fin m)).Nonempty := by
    rw [Finset.univ_nonempty_iff]; exact Fin.pos_iff_nonempty.mp hm
  have hS_pos : 0 < ∑ j : Fin m, K j := Finset.sum_pos (fun i _ ↦ hK i) huniv
  have h1S_pos : 0 < 1 + ∑ j : Fin m, K j := by linarith
  rw [eq_comm, ← sub_eq_zero, sum_foragingRate_sq_identity hK hu, mul_eq_zero,
    or_iff_right (by positivity), Finset.sum_eq_zero_iff_of_nonneg]
  · simp only [Finset.mem_univ, forall_true_left]
    refine forall_congr' fun i ↦ ?_
    have hden : K i + u i ≠ 0 := by linarith [hK i, hu_mem.1 i]
    rw [div_eq_zero_iff, or_iff_left hden, sq_eq_zero_iff, sub_eq_zero]
    exact ⟨fun h ↦ by field_simp [hS_pos.ne']; linarith,
      fun h ↦ by rw [h]; field_simp [hS_pos.ne']⟩
  · intro i _
    exact div_nonneg (sq_nonneg _) (by linarith [hK i, hu_mem.1 i])

/-- Optimality of `ρ = 1`: `infRateK K ρ ≤ (∑ i, K i) / (1 + ∑ i, K i)` for all `0 ≤ ρ < 1`. -/
theorem infRateK_le_limit {m : ℕ} (hm : 0 < m) {K : Fin m → ℝ} (hK : ∀ i, 0 < K i)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) :
    infRateK K ρ ≤ (∑ i : Fin m, K i) / (1 + ∑ i : Fin m, K i) := by
  rw [infRateK_def, infRewardRate_def]
  exact sum_foragingRate_le hK
    (infSteadyState_mem_probSimplex hm (isAdmissibleForagingProfile_foragingRate hK) hρ)

private lemma infSteadyState_lower_bound {m : ℕ} (hm : 0 < m) {K : Fin m → ℝ} (hK : ∀ i, 0 < K i)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) (i : Fin m) :
    ρ * K i / infRateK K ρ - K i < infSteadyState (fun j ↦ foragingRate (K j)) ρ i := by
  have hf := isAdmissibleForagingProfile_foragingRate hK
  set u := infSteadyState (fun j ↦ foragingRate (K j)) ρ
  set μ := infRateK K ρ
  have hu_ss := infSteadyState_spec hm hf hρ
  have hu_pos : 0 < u i := infSteadyState_pos hm hf hρ i
  have hμ_pos : 0 < μ := infRewardRate_pos hm hf hρ
  have huss := (isInfSteadyState_iff_uss hm hf ρ hu_ss.1).mp hu_ss i
  change u i = (1 - ρ + ρ / μ) * foragingRate (K i) (u i) +
    (1 - ρ) / (m : ℝ) * (1 - μ) at huss
  have hrem_pos : 0 < (1 - ρ) / (m : ℝ) * (1 - μ) :=
    mul_pos (div_pos (sub_pos.mpr hρ.2) (Nat.cast_pos.mpr hm))
      (sub_pos.mpr (infRewardRate_lt_one hm hf hρ))
  have h1 : (1 - ρ + ρ / μ) * foragingRate (K i) (u i) < u i := by linarith
  have h2 : (ρ / μ) * foragingRate (K i) (u i) ≤ (1 - ρ + ρ / μ) * foragingRate (K i) (u i) := by
    have hnn : 0 ≤ (1 - ρ) * foragingRate (K i) (u i) :=
      mul_nonneg (sub_nonneg.mpr (le_of_lt hρ.2)) (foragingRate_nonneg (hK i) (le_of_lt hu_pos))
    linarith [show (1 - ρ + ρ / μ) * foragingRate (K i) (u i) =
      (1 - ρ) * foragingRate (K i) (u i) + (ρ / μ) * foragingRate (K i) (u i) by ring]
  have h3 : (ρ / μ) * (K i * u i / (K i + u i)) < u i := by
    rw [← foragingRate_def]; exact lt_of_le_of_lt h2 h1
  have hden : 0 < K i + u i := by linarith [hK i]
  have h4 : ρ * K i * u i < (μ * (K i + u i)) * u i := by
    have hmul := mul_lt_mul_of_pos_right h3 (mul_pos hμ_pos hden)
    convert hmul using 1
    · field_simp [hμ_pos.ne', hden.ne']
    · ring
  have h5 : ρ * K i < μ * (K i + u i) := lt_of_mul_lt_mul_right h4 (le_of_lt hu_pos)
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hμ_pos]; linarith

private lemma infRateK_lower_bound {m : ℕ} (hm : 0 < m) {K : Fin m → ℝ} (hK : ∀ i, 0 < K i)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) :
    ρ * (∑ i : Fin m, K i) / (1 + ∑ i : Fin m, K i) < infRateK K ρ := by
  have hf := isAdmissibleForagingProfile_foragingRate hK
  set u := infSteadyState (fun j ↦ foragingRate (K j)) ρ
  set μ := infRateK K ρ
  set S : ℝ := ∑ i : Fin m, K i
  have huniv : (Finset.univ : Finset (Fin m)).Nonempty := by
    rw [Finset.univ_nonempty_iff]; exact Fin.pos_iff_nonempty.mp hm
  have hS_pos : 0 < S := Finset.sum_pos (fun i _ ↦ hK i) huniv
  have hμ_pos : 0 < μ := infRewardRate_pos hm hf hρ
  have hcomp : ∀ i : Fin m, ρ * K i < μ * (K i + u i) := fun i ↦ by
    have hlb := infSteadyState_lower_bound hm hK hρ i
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hμ_pos] at hlb; linarith
  have hsum : ρ * S < μ * (S + 1) := by
    calc
      ρ * S = ∑ i : Fin m, ρ * K i := by rw [Finset.mul_sum]
      _ < ∑ i : Fin m, μ * (K i + u i) := Finset.sum_lt_sum_of_nonempty huniv fun i _ ↦ hcomp i
      _ = μ * (S + ∑ i : Fin m, u i) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]; dsimp [S]
      _ = μ * (S + 1) := by
        rw [(mem_probSimplex_iff.mp (infSteadyState_mem_probSimplex hm hf hρ)).2]
  rw [div_lt_iff₀ (by linarith)]; linarith

private lemma eventually_Ico_nhdsWithin_one :
    ∀ᶠ ρ in nhdsWithin (1 : ℝ) (Set.Iio 1), ρ ∈ Set.Ico (0 : ℝ) 1 := by
  filter_upwards [nhdsWithin_le_nhds (Ici_mem_nhds zero_lt_one), self_mem_nhdsWithin] with ρ h0 h1
  exact ⟨h0, Set.mem_Iio.mp h1⟩

/-- Continuity limit `\eqref{uss_rho1}` for the reward rate:
`lim_{ρ → 1⁻} μ(ρ) = (∑ i, K i) / (1 + ∑ i, K i)`. -/
theorem tendsto_infRewardRate_one {m : ℕ} (hm : 0 < m) {K : Fin m → ℝ} (hK : ∀ i, 0 < K i) :
    Tendsto (infRateK K) (nhdsWithin 1 (Set.Iio 1))
      (nhds ((∑ i : Fin m, K i) / (1 + ∑ i : Fin m, K i))) := by
  set S : ℝ := ∑ i : Fin m, K i
  have hS_pos : 0 < S := Finset.sum_pos (fun i _ ↦ hK i)
    (by rw [Finset.univ_nonempty_iff]; exact Fin.pos_iff_nonempty.mp hm)
  have hlow : Tendsto (fun ρ : ℝ ↦ ρ * S / (1 + S)) (nhdsWithin 1 (Set.Iio 1))
      (nhds (1 * S / (1 + S))) :=
    ((continuousWithinAt_id (s := Set.Iio (1 : ℝ)) (x := 1)).mul tendsto_const_nhds).div
      tendsto_const_nhds (by linarith)
  rw [one_mul] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_Ico_nhdsWithin_one] with ρ hρ
    exact le_of_lt (infRateK_lower_bound hm hK hρ)
  · filter_upwards [eventually_Ico_nhdsWithin_one] with ρ hρ
    exact infRateK_le_limit hm hK hρ

/-- Continuity limit `\eqref{uss_rho1}` for the steady-state distribution:
`lim_{ρ → 1⁻} u_i(ρ) = K i / ∑ j, K j`. -/
theorem tendsto_infSteadyState_one {m : ℕ} (hm : 0 < m) {K : Fin m → ℝ} (hK : ∀ i, 0 < K i)
    (i : Fin m) :
    Tendsto (fun ρ ↦ infSteadyState (fun j ↦ foragingRate (K j)) ρ i)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (K i / ∑ j : Fin m, K j)) := by
  set S : ℝ := ∑ j : Fin m, K j
  have hS_pos : 0 < S := Finset.sum_pos (fun j _ ↦ hK j)
    (by rw [Finset.univ_nonempty_iff]; exact Fin.pos_iff_nonempty.mp hm)
  have hμ_lim := tendsto_infRewardRate_one hm hK
  have hlb_lim : ∀ j : Fin m,
      Tendsto (fun ρ ↦ ρ * K j / infRateK K ρ - K j)
        (nhdsWithin 1 (Set.Iio 1)) (nhds (K j / S)) := fun j ↦ by
    have hnum : Tendsto (fun ρ : ℝ ↦ ρ * K j) (nhdsWithin 1 (Set.Iio 1)) (nhds (1 * K j)) :=
      (continuousWithinAt_id (s := Set.Iio (1 : ℝ)) (x := 1)).mul tendsto_const_nhds
    have h1 : Tendsto (fun ρ ↦ ρ * K j / infRateK K ρ - K j)
        (nhdsWithin 1 (Set.Iio 1)) (nhds (1 * K j / (S / (1 + S)) - K j)) :=
      (hnum.div hμ_lim (div_ne_zero hS_pos.ne' (by linarith))).sub tendsto_const_nhds
    have heq : 1 * K j / (S / (1 + S)) - K j = K j / S := by
      field_simp [hS_pos.ne', (by linarith : 1 + S ≠ 0)]; ring
    rwa [heq] at h1
  have hub_lim : Tendsto (fun ρ ↦ 1 - ∑ j ∈ Finset.univ.erase i, (ρ * K j / infRateK K ρ - K j))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (1 - ∑ j ∈ Finset.univ.erase i, K j / S)) :=
    tendsto_const_nhds.sub (tendsto_sum_finset _ fun j _ ↦ hlb_lim j)
  have hub_eq : 1 - ∑ j ∈ Finset.univ.erase i, K j / S = K i / S := by
    have hsum_all : ∑ j : Fin m, K j / S = 1 := by rw [← Finset.sum_div]; exact div_self hS_pos.ne'
    linarith [Finset.add_sum_erase Finset.univ (fun j : Fin m ↦ K j / S) (Finset.mem_univ i)]
  rw [hub_eq] at hub_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlb_lim i) hub_lim ?_ ?_
  · filter_upwards [eventually_Ico_nhdsWithin_one] with ρ hρ
    exact le_of_lt (infSteadyState_lower_bound hm hK hρ i)
  · filter_upwards [eventually_Ico_nhdsWithin_one] with ρ hρ
    have hf := isAdmissibleForagingProfile_foragingRate hK
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun j : Fin m ↦ infSteadyState (fun k ↦ foragingRate (K k)) ρ j) (Finset.mem_univ i)
    have hsum_ge : ∑ j ∈ Finset.univ.erase i, (ρ * K j / infRateK K ρ - K j) ≤
        ∑ j ∈ Finset.univ.erase i, infSteadyState (fun k ↦ foragingRate (K k)) ρ j :=
      Finset.sum_le_sum fun j _ ↦ le_of_lt (infSteadyState_lower_bound hm hK hρ j)
    linarith [(mem_probSimplex_iff.mp (infSteadyState_mem_probSimplex hm hf hρ)).2]

/-! ### Uniform resource invariance and boundary derivative saturation -/

/-- Uniform resource invariance `(355)`: when all sites have identical resource abundance
`K i = c > 0`, the steady-state reward rate `infRateK K ρ` is independent of `ρ ∈ [0, 1)` and
equals `(m * c) / (1 + m * c)`. -/
theorem infRateK_const_eq {m : ℕ} (hm : 0 < m) {c : ℝ} (hc : 0 < c) {K : Fin m → ℝ}
    (hK : ∀ i, K i = c) {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) :
    infRateK K ρ = ((m : ℝ) * c) / (1 + (m : ℝ) * c) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hK_pos : ∀ i, 0 < K i := fun i ↦ by rw [hK i]; exact hc
  have hf := isAdmissibleForagingProfile_foragingRate hK_pos
  set u_unif : Fin m → ℝ := fun _ ↦ 1 / (m : ℝ)
  have hu_simp : u_unif ∈ probSimplex m := by
    rw [mem_probSimplex_iff]
    refine ⟨fun _ ↦ by positivity, ?_⟩
    simp [u_unif, hm_pos.ne']
  have h1mc : 1 + (m : ℝ) * c ≠ 0 := by linarith [mul_pos hm_pos hc]
  have hsum_f : ∑ j : Fin m, foragingRate (K j) (u_unif j) = ((m : ℝ) * c) / (1 + (m : ℝ) * c) := by
    have hterm : ∀ j : Fin m, foragingRate (K j) (u_unif j) = c / (1 + (m : ℝ) * c) := fun j ↦ by
      rw [hK j, foragingRate_def]; dsimp [u_unif]; field_simp [hm_pos.ne', h1mc]; ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hu_ss : IsInfSteadyState (fun i ↦ foragingRate (K i)) ρ u_unif := by
    rw [isInfSteadyState_iff_uss hm hf ρ hu_simp]
    intro i
    rw [hsum_f, hK i, foragingRate_def]
    dsimp [u_unif]
    field_simp [hm_pos.ne', (mul_pos hm_pos hc).ne', h1mc]; ring
  rw [infRateK_def, infRewardRate_def, (infSteadyState_eq hm hf hρ hu_ss).symm, hsum_f]

/-- Boundary derivative saturation `(365)`: extending `infRateK K` continuously to `ρ = 1` by
`(∑ i, K i) / (1 + ∑ i, K i)`, its left-hand derivative at `ρ = 1` vanishes. -/
theorem hasDerivWithinAt_infRateK_one {m : ℕ} (hm : 0 < m) {K : Fin m → ℝ} (hK : ∀ i, 0 < K i) :
    HasDerivWithinAt
      (fun ρ ↦ if ρ = 1 then (∑ i : Fin m, K i) / (1 + ∑ i : Fin m, K i) else infRateK K ρ)
      0 (Set.Iic 1) 1 := by
  set S : ℝ := ∑ i : Fin m, K i
  have hS_pos : 0 < S := Finset.sum_pos (fun i _ ↦ hK i)
    (by rw [Finset.univ_nonempty_iff]; exact Fin.pos_iff_nonempty.mp hm)
  have h1S_pos : 0 < 1 + S := by linarith
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hnhds : nhdsWithin (1 : ℝ) (Set.Iic 1 \ {1}) = nhdsWithin 1 (Set.Iio 1) := by
    congr 1; ext x; simp
  rw [hnhds]
  set C : ℝ := ∑ i : Fin m, S ^ 2 / K i
  have hbound_lim : Tendsto (fun ρ : ℝ ↦ C * (1 - ρ)) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have h1 : Tendsto (fun ρ : ℝ ↦ C * (1 - ρ))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (C * (1 - 1))) :=
      tendsto_const_nhds.mul
        (tendsto_const_nhds.sub (continuousWithinAt_id (s := Set.Iio (1 : ℝ)) (x := 1)))
    simpa using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim ?_ ?_
  · filter_upwards [eventually_Ico_nhdsWithin_one] with ρ hρ
    rw [slope_def_field]
    simp only [hρ.2.ne, ↓reduceIte]
    exact div_nonneg_of_nonpos (by linarith [infRateK_le_limit hm hK hρ]) (by linarith [hρ.2])
  · filter_upwards [eventually_Ico_nhdsWithin_one] with ρ hρ
    have h1ρ : 0 ≤ 1 - ρ := by linarith [hρ.2]
    have hf := isAdmissibleForagingProfile_foragingRate hK
    have hu_mem := mem_probSimplex_iff.mp (infSteadyState_mem_probSimplex hm hf hρ)
    set u := infSteadyState (fun j ↦ foragingRate (K j)) ρ
    set μ := infRateK K ρ
    have hμ_pos : 0 < μ := infRewardRate_pos hm hf hρ
    have hinv_ge : (1 + S) / S ≤ μ⁻¹ := by
      rw [← one_div, div_le_div_iff₀ hS_pos hμ_pos, one_mul]
      linarith [(le_div_iff₀ h1S_pos).mp (infRateK_le_limit hm hK hρ)]
    have hdiff_lower : ∀ j : Fin m, -(K j * (1 + S) / S * (1 - ρ)) ≤ u j - K j / S := fun j ↦ by
      have hlb := infSteadyState_lower_bound hm hK hρ j
      have h1 : ρ * K j * ((1 + S) / S) ≤ ρ * K j / μ := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hinv_ge (mul_nonneg hρ.1 (le_of_lt (hK j)))
      have hid_j : ρ * K j * ((1 + S) / S) - K j - K j / S =
          -(K j * (1 + S) / S * (1 - ρ)) := by
        field_simp [hS_pos.ne']; ring
      linarith
    have hdiff_upper : ∀ j : Fin m, u j - K j / S ≤ (1 + S) * (1 - ρ) := fun j ↦ by
      have hsum_K : ∑ k : Fin m, K k / S = 1 := by rw [← Finset.sum_div]; exact div_self hS_pos.ne'
      have hsum0 : ∑ k : Fin m, (u k - K k / S) = 0 := by
        rw [Finset.sum_sub_distrib, hu_mem.2, hsum_K, sub_self]
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun k : Fin m ↦ u k - K k / S) (Finset.mem_univ j)
      have herase_lb : -(∑ k ∈ Finset.univ.erase j, K k * (1 + S) / S * (1 - ρ)) ≤
          ∑ k ∈ Finset.univ.erase j, (u k - K k / S) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_le_sum fun k _ ↦ hdiff_lower k
      have herase_le_S : ∑ k ∈ Finset.univ.erase j, K k ≤ S :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun k _ _ ↦ le_of_lt (hK k)
      have herase_bound :
          ∑ k ∈ Finset.univ.erase j, K k * (1 + S) / S * (1 - ρ) ≤ (1 + S) * (1 - ρ) := by
        have hfact : ∑ k ∈ Finset.univ.erase j, K k * (1 + S) / S * (1 - ρ) =
            (∑ k ∈ Finset.univ.erase j, K k) * ((1 + S) / S * (1 - ρ)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
        rw [hfact]
        have h1 : (∑ k ∈ Finset.univ.erase j, K k) * ((1 + S) / S * (1 - ρ)) ≤
            S * ((1 + S) / S * (1 - ρ)) :=
          mul_le_mul_of_nonneg_right herase_le_S (by positivity)
        have h2 : S * ((1 + S) / S * (1 - ρ)) = (1 + S) * (1 - ρ) := by field_simp [hS_pos.ne']
        linarith
      linarith
    have hsq_bound : ∀ j : Fin m, (K j - S * u j) ^ 2 / (K j + u j) ≤
        (S ^ 2 / K j) * ((1 + S) ^ 2 * (1 - ρ) ^ 2) := fun j ↦ by
      have habs : |u j - K j / S| ≤ (1 + S) * (1 - ρ) := by
        rw [abs_le]
        refine ⟨?_, hdiff_upper j⟩
        have hKj_le : K j ≤ S :=
          Finset.single_le_sum (fun k _ ↦ le_of_lt (hK k)) (Finset.mem_univ j)
        have h1 : K j * (1 + S) / S * (1 - ρ) ≤ S * (1 + S) / S * (1 - ρ) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hKj_le (le_of_lt h1S_pos)) (le_of_lt hS_pos)) h1ρ
        have h2 : S * (1 + S) / S * (1 - ρ) = (1 + S) * (1 - ρ) := by field_simp [hS_pos.ne']
        linarith [hdiff_lower j]
      have hnum : (K j - S * u j) ^ 2 ≤ S ^ 2 * ((1 + S) ^ 2 * (1 - ρ) ^ 2) := by
        have hrew : K j - S * u j = -S * (u j - K j / S) := by field_simp [hS_pos.ne']; ring
        rw [hrew, mul_pow, neg_sq]
        have hnn : 0 ≤ (1 + S) * (1 - ρ) := mul_nonneg (by linarith) h1ρ
        have hsq_le : (u j - K j / S) ^ 2 ≤ ((1 + S) * (1 - ρ)) ^ 2 := by
          rw [← sq_abs]
          exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hnn]; exact habs)
        have : ((1 + S) * (1 - ρ)) ^ 2 = (1 + S) ^ 2 * (1 - ρ) ^ 2 := by ring
        nlinarith [sq_nonneg S]
      have hden_ge : K j ≤ K j + u j := by linarith [hu_mem.1 j]
      calc
        (K j - S * u j) ^ 2 / (K j + u j)
            ≤ (S ^ 2 * ((1 + S) ^ 2 * (1 - ρ) ^ 2)) / (K j + u j) :=
          div_le_div_of_nonneg_right hnum (by linarith [hK j, hu_mem.1 j])
        _ ≤ (S ^ 2 * ((1 + S) ^ 2 * (1 - ρ) ^ 2)) / K j :=
          div_le_div_of_nonneg_left (by positivity) (hK j) hden_ge
        _ = (S ^ 2 / K j) * ((1 + S) ^ 2 * (1 - ρ) ^ 2) := by ring
    have hgap : S / (1 + S) - μ ≤ C * (1 - ρ) ^ 2 := by
      have hid := sum_foragingRate_sq_identity hK (infSteadyState_mem_probSimplex hm hf hρ)
      have hsum_le : ∑ j : Fin m, (K j - S * u j) ^ 2 / (K j + u j) ≤
          C * ((1 + S) ^ 2 * (1 - ρ) ^ 2) :=
        (Finset.sum_le_sum fun j _ ↦ hsq_bound j).trans_eq (Finset.sum_mul _ _ _).symm
      have hmul : (1 / (1 + S) ^ 2) * ∑ j : Fin m, (K j - S * u j) ^ 2 / (K j + u j) ≤
          (1 / (1 + S) ^ 2) * (C * ((1 + S) ^ 2 * (1 - ρ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
      have hcancel : (1 / (1 + S) ^ 2) * (C * ((1 + S) ^ 2 * (1 - ρ) ^ 2)) =
          C * (1 - ρ) ^ 2 := by
        field_simp [h1S_pos.ne']
      dsimp [S, u, μ, infRateK, infRewardRate] at hid ⊢
      linarith
    rw [slope_def_field]
    simp only [hρ.2.ne, ↓reduceIte]
    have hslope_eq : (μ - S / (1 + S)) / (ρ - 1) = (S / (1 + S) - μ) / (1 - ρ) := by
      field_simp [(by linarith [hρ.2] : ρ - 1 ≠ 0), (by linarith [hρ.2] : 1 - ρ ≠ 0)]; ring
    rw [hslope_eq, div_le_iff₀ (by linarith [hρ.2])]
    nlinarith [hρ.2]

end

end

end Papers.arxiv_2308_00298
