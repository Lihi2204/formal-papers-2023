module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erica Scantamburlo, Giovanni F. Gronchi,
   Giulio Baù, "Orbit determination from one position vector and a very short arc of optical
   observations", arXiv:2312.14764 (v1), https://arxiv.org/abs/2312.14764. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2312_14764.Kepler

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local and Global Existence and Uniqueness for Kepler's Two-Body IVP

First-order phase-space formulation of Kepler's two-body differential equation
`\ddot{\mathbf{r}} = -\mu \mathbf{r}/|\mathbf{r}|^3`, `C^1` regularity away from the
collision locus `\mathbf{r} = \mathbf{0}`, Picard–Lindelöf local existence and uniqueness on
open intervals, explicit global circular orbit solutions, and global existence and uniqueness on
`Set.univ` for `\mu > 0` and non-collinear initial data `\mathbf{r}_0 \times \mathbf{v}_0 \ne 0`
(via conservation of energy and angular momentum).

## Main declarations

- `keplerField`, `keplerField_def`: first-order phase-space vector field on
  `(Fin 3 → ℝ) × (Fin 3 → ℝ)`.
- `isKeplerSolution_iff_hasDerivAt_keplerField`,
  `isKeplerSolution_univ_iff_hasDerivAt_keplerField`: equivalence between `IsKeplerSolution` and
  integral curves of `keplerField`.
- `contDiffAt_keplerField`: `C^1` smoothness of `keplerField μ` away from `x.1 = 0`.
- `exists_isKeplerSolution_Ioo`: Picard–Lindelöf local IVP existence on an open interval around
  `t₀` from any non-collision position `r₀ ≠ 0`.
- `isKeplerSolution_unique_on_Ioo`, `isKeplerSolution_unique_univ`: uniqueness of solutions on
  open intervals and on `Set.univ`.
- `circularKeplerPos`, `circularKeplerPos_def`, `circularKeplerVel`, `circularKeplerVel_def`,
  `isKeplerSolution_circular`, `exists_global_circular_keplerSolution`: explicit global circular
  Keplerian orbits on `Set.univ`.
- `existsUnique_isKeplerSolution_univ`: global IVP existence and uniqueness on `Set.univ` for
  `μ > 0` and `angularMomentum r₀ v₀ ≠ 0`.

## Source correspondence

- `OD_mixed.tex:180-204` (`s:kepint`, eqs. `kepeq`, `integrals`): well-posedness and conservation
  laws underlying Kepler's two-body initial value problem.
-/

namespace Papers.arxiv_2312_14764

open scoped Matrix NNReal

public section

/-! ### First-Order Vector Field and ODE Equivalence -/

/-- First-order phase-space vector field `(r, v) ↦ (v, -(μ / |r|³) r)` for Kepler's ODE. -/
noncomputable def keplerField (μ : ℝ) (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  (x.2, -(μ / euclidNorm x.1 ^ 3) • x.1)

lemma keplerField_def (μ : ℝ) (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    keplerField μ x = (x.2, -(μ / euclidNorm x.1 ^ 3) • x.1) := by rfl

/-- A pair `(r, v)` solves Kepler's second-order ODE on `Set.Ioo a b` if and only if `r t ≠ 0`
and `(r, v)` is an integral curve of `keplerField μ` on `Set.Ioo a b`. -/
theorem isKeplerSolution_iff_hasDerivAt_keplerField {μ : ℝ} {r v : ℝ → Fin 3 → ℝ} {a b : ℝ} :
    IsKeplerSolution μ r v (Set.Ioo a b) ↔
      ∀ t ∈ Set.Ioo a b,
        r t ≠ 0 ∧ HasDerivAt (fun s ↦ (r s, v s)) (keplerField μ (r t, v t)) t := by
  constructor
  · intro hsol t ht
    rcases (isKeplerSolution_iff μ r v (Set.Ioo a b)).mp hsol t ht with ⟨hr0, hr, hv⟩
    exact ⟨hr0, hr.prodMk hv⟩
  · intro h
    rw [isKeplerSolution_iff]
    intro t ht
    rcases h t ht with ⟨hr0, hrv⟩
    exact ⟨hr0,
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).hasFDerivAt.comp_hasDerivAt t hrv,
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).hasFDerivAt.comp_hasDerivAt t hrv⟩

/-- Global version of `isKeplerSolution_iff_hasDerivAt_keplerField` on `Set.univ`. -/
theorem isKeplerSolution_univ_iff_hasDerivAt_keplerField {μ : ℝ} {r v : ℝ → Fin 3 → ℝ} :
    IsKeplerSolution μ r v Set.univ ↔
      ∀ t : ℝ, r t ≠ 0 ∧ HasDerivAt (fun s ↦ (r s, v s)) (keplerField μ (r t, v t)) t := by
  constructor
  · intro hsol t
    rcases (isKeplerSolution_iff μ r v Set.univ).mp hsol t trivial with ⟨hr0, hr, hv⟩
    exact ⟨hr0, hr.prodMk hv⟩
  · intro h
    rw [isKeplerSolution_iff]
    intro t _
    rcases h t with ⟨hr0, hrv⟩
    exact ⟨hr0,
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).hasFDerivAt.comp_hasDerivAt t hrv,
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).hasFDerivAt.comp_hasDerivAt t hrv⟩

/-! ### `C¹` Regularity and Local Picard–Lindelöf Existence -/

private lemma dotProduct_self_nonneg' (r : Fin 3 → ℝ) : 0 ≤ r ⬝ᵥ r := by
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (r 0), sq_nonneg (r 1), sq_nonneg (r 2)]

private lemma euclidNorm_pow_three_eq_rpow (r : Fin 3 → ℝ) :
    euclidNorm r ^ 3 = (r ⬝ᵥ r) ^ (3 / 2 : ℝ) := by
  rw [euclidNorm_eq_sqrt, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (dotProduct_self_nonneg' r)]
  norm_num

private lemma contDiff_dotProduct_self :
    ContDiff ℝ ⊤ (fun r : Fin 3 → ℝ ↦ r ⬝ᵥ r) := by
  have hcoord : ∀ i : Fin 3, ContDiff ℝ ⊤ (fun r : Fin 3 → ℝ ↦ r i) :=
    fun i ↦ contDiff_pi.mp contDiff_id i
  have hfun : (fun r : Fin 3 → ℝ ↦ r ⬝ᵥ r) =
      fun r ↦ r 0 * r 0 + r 1 * r 1 + r 2 * r 2 := by
    ext r
    simp [dotProduct, Fin.sum_univ_three]
  rw [hfun]
  exact (((hcoord 0).mul (hcoord 0)).add ((hcoord 1).mul (hcoord 1))).add
    ((hcoord 2).mul (hcoord 2))

/-- The Kepler phase-space vector field `keplerField μ` is `C¹` at every non-collision state
`x.1 ≠ 0`. -/
theorem contDiffAt_keplerField (μ : ℝ) {x : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (hx : x.1 ≠ 0) :
    ContDiffAt ℝ 1 (keplerField μ) x := by
  have hdot_ne : x.1 ⬝ᵥ x.1 ≠ 0 := (dotProduct_self_eq_zero_iff x.1).not.mpr hx
  have hdot_pos : 0 < x.1 ⬝ᵥ x.1 :=
    lt_of_le_of_ne (dotProduct_self_nonneg' x.1) (Ne.symm hdot_ne)
  have hdot_cd : ContDiffAt ℝ 1 (fun r : Fin 3 → ℝ ↦ r ⬝ᵥ r) x.1 :=
    (contDiff_dotProduct_self.of_le le_top).contDiffAt
  have hpow_cd : ContDiffAt ℝ 1 (fun r : Fin 3 → ℝ ↦ (r ⬝ᵥ r) ^ (3 / 2 : ℝ)) x.1 :=
    hdot_cd.rpow_const_of_ne hdot_ne
  have hpow_ne : (x.1 ⬝ᵥ x.1) ^ (3 / 2 : ℝ) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos hdot_pos _)
  have hcoeff_cd : ContDiffAt ℝ 1 (fun r : Fin 3 → ℝ ↦ -(μ / (r ⬝ᵥ r) ^ (3 / 2 : ℝ))) x.1 :=
    (contDiffAt_const.div hpow_cd hpow_ne).neg
  have hacc_cd : ContDiffAt ℝ 1 (fun r : Fin 3 → ℝ ↦ -(μ / euclidNorm r ^ 3) • r) x.1 := by
    have heq : (fun r : Fin 3 → ℝ ↦ -(μ / euclidNorm r ^ 3) • r) =
        fun r ↦ (-(μ / (r ⬝ᵥ r) ^ (3 / 2 : ℝ))) • r := by
      ext r
      rw [euclidNorm_pow_three_eq_rpow]
    rw [heq]
    exact hcoeff_cd.smul contDiffAt_id
  exact contDiffAt_snd.prodMk (hacc_cd.comp x contDiffAt_fst)

/-- Picard–Lindelöf local existence for Kepler's initial value problem from any non-collision
initial position `r₀ ≠ 0`. -/
theorem exists_isKeplerSolution_Ioo (μ t₀ : ℝ) {r₀ : Fin 3 → ℝ} (hr₀ : r₀ ≠ 0) (v₀ : Fin 3 → ℝ) :
    ∃ ε > 0, ∃ r v : ℝ → Fin 3 → ℝ, r t₀ = r₀ ∧ v t₀ = v₀ ∧
      IsKeplerSolution μ r v (Set.Ioo (t₀ - ε) (t₀ + ε)) := by
  obtain ⟨α, hα0, ε₁, hε₁, hα⟩ :=
    (contDiffAt_keplerField μ (x := (r₀, v₀))
      hr₀).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t₀
  have hα_cont : ContinuousAt α t₀ :=
    (hα t₀ ⟨by linarith, by linarith⟩).continuousAt
  have hr_cont : ContinuousAt (fun t ↦ (α t).1) t₀ := continuousAt_fst.comp hα_cont
  have hr_t₀ : (α t₀).1 = r₀ := congr_arg Prod.fst hα0
  have hne_nhds : ∀ᶠ t in nhds t₀, (α t).1 ≠ 0 :=
    hr_cont.eventually_ne (hr_t₀.symm ▸ hr₀)
  obtain ⟨δ, hδ, hδ_ne⟩ := Metric.eventually_nhds_iff.mp hne_nhds
  refine ⟨min ε₁ δ, lt_min hε₁ hδ, fun t ↦ (α t).1, fun t ↦ (α t).2,
    congr_arg Prod.fst hα0, congr_arg Prod.snd hα0, ?_⟩
  rw [isKeplerSolution_iff_hasDerivAt_keplerField]
  intro t ht
  have ht₁ : t ∈ Set.Ioo (t₀ - ε₁) (t₀ + ε₁) :=
    ⟨lt_of_le_of_lt (by linarith [min_le_left ε₁ δ]) ht.1,
     lt_of_lt_of_le ht.2 (by linarith [min_le_left ε₁ δ])⟩
  have hdist : dist t t₀ < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, min_le_right ε₁ δ]
  exact ⟨hδ_ne hdist, hα t ht₁⟩

/-! ### Uniqueness of Solutions on Open Intervals and `Set.univ` -/

/-- Uniqueness of solutions to Kepler's initial value problem on any open interval `Set.Ioo a b`. -/
theorem isKeplerSolution_unique_on_Ioo {μ a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo a b)
    {r₁ v₁ r₂ v₂ : ℝ → Fin 3 → ℝ} (hsol₁ : IsKeplerSolution μ r₁ v₁ (Set.Ioo a b))
    (hsol₂ : IsKeplerSolution μ r₂ v₂ (Set.Ioo a b)) (hr₀ : r₁ t₀ = r₂ t₀) (hv₀ : v₁ t₀ = v₂ t₀) :
    ∀ t ∈ Set.Ioo a b, r₁ t = r₂ t ∧ v₁ t = v₂ t := by
  have hab : a < b := ht₀.1.trans ht₀.2
  have : ConnectedSpace (Set.Ioo a b) :=
    Subtype.connectedSpace (isConnected_Ioo hab)
  let f₁ : ℝ → (Fin 3 → ℝ) × (Fin 3 → ℝ) := fun t ↦ (r₁ t, v₁ t)
  let f₂ : ℝ → (Fin 3 → ℝ) × (Fin 3 → ℝ) := fun t ↦ (r₂ t, v₂ t)
  have hf₁_ode := isKeplerSolution_iff_hasDerivAt_keplerField.mp hsol₁
  have hf₂_ode := isKeplerSolution_iff_hasDerivAt_keplerField.mp hsol₂
  let S : Set (Set.Ioo a b) := {t | f₁ t.1 = f₂ t.1}
  have hS_closed : IsClosed S := by
    have hc₁ : Continuous (fun t : Set.Ioo a b ↦ f₁ t.1) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (hf₁_ode t.1 t.2).2.continuousAt.comp continuous_subtype_val.continuousAt
    have hc₂ : Continuous (fun t : Set.Ioo a b ↦ f₂ t.1) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (hf₂_ode t.1 t.2).2.continuousAt.comp continuous_subtype_val.continuousAt
    exact isClosed_eq hc₁ hc₂
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t htS
    obtain ⟨K, U, hU, hlip⟩ :=
      (contDiffAt_keplerField μ (x := f₁ t.1) (hf₁_ode t.1 t.2).1).exists_lipschitzOnWith
    have hc₁ : ContinuousAt f₁ t.1 := (hf₁_ode t.1 t.2).2.continuousAt
    have hc₂ : ContinuousAt f₂ t.1 := (hf₂_ode t.1 t.2).2.continuousAt
    have heq_t : f₁ t.1 = f₂ t.1 := htS
    have hmem₁ : ∀ᶠ s in nhds t.1, f₁ s ∈ U := hc₁ hU
    have hmem₂ : ∀ᶠ s in nhds t.1, f₂ s ∈ U := by
      rw [heq_t] at hU
      exact hc₂ hU
    have hIoo : ∀ᶠ s in nhds t.1, s ∈ Set.Ioo a b := isOpen_Ioo.mem_nhds t.2
    have hev : f₁ =ᶠ[nhds t.1] f₂ :=
      ODE_solution_unique_of_eventually
        (Filter.Eventually.of_forall fun _ ↦ hlip)
        (hIoo.and hmem₁ |>.mono fun s ⟨hs, hsu⟩ ↦ ⟨(hf₁_ode s hs).2, hsu⟩)
        (hIoo.and hmem₂ |>.mono fun s ⟨hs, hsu⟩ ↦ ⟨(hf₂_ode s hs).2, hsu⟩)
        heq_t
    exact continuous_subtype_val.continuousAt hev
  have hS_univ : S = Set.univ :=
    IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨⟨t₀, ht₀⟩, Prod.ext hr₀ hv₀⟩
  intro t ht
  have hft : f₁ t = f₂ t := by
    have : (⟨t, ht⟩ : Set.Ioo a b) ∈ S := by rw [hS_univ]; trivial
    exact this
  exact ⟨congr_arg Prod.fst hft, congr_arg Prod.snd hft⟩

/-- Global uniqueness of solutions to Kepler's initial value problem on `Set.univ`. -/
theorem isKeplerSolution_unique_univ {μ : ℝ} (t₀ : ℝ) {r₁ v₁ r₂ v₂ : ℝ → Fin 3 → ℝ}
    (hsol₁ : IsKeplerSolution μ r₁ v₁ Set.univ) (hsol₂ : IsKeplerSolution μ r₂ v₂ Set.univ)
    (hr₀ : r₁ t₀ = r₂ t₀) (hv₀ : v₁ t₀ = v₂ t₀) :
    ∀ t : ℝ, r₁ t = r₂ t ∧ v₁ t = v₂ t := by
  intro t
  let a := min t t₀ - 1
  let b := max t t₀ + 1
  have ht₀ : t₀ ∈ Set.Ioo a b := ⟨by linarith [min_le_right t t₀], by linarith [le_max_right t t₀]⟩
  have ht : t ∈ Set.Ioo a b := ⟨by linarith [min_le_left t t₀], by linarith [le_max_left t t₀]⟩
  exact isKeplerSolution_unique_on_Ioo ht₀
    ((isKeplerSolution_iff _ _ _ _).mpr fun s _ ↦ (isKeplerSolution_iff _ _ _ _).mp hsol₁ s trivial)
    ((isKeplerSolution_iff _ _ _ _).mpr fun s _ ↦ (isKeplerSolution_iff _ _ _ _).mp hsol₂ s trivial)
    hr₀ hv₀ t ht

/-! ### Explicit Global Circular Orbit Solutions -/

/-- Position curve `t ↦ R (cos(ω t) u + sin(ω t) w)` of a circular Keplerian orbit. -/
noncomputable def circularKeplerPos (R ω : ℝ) (u w : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  R • (Real.cos (ω * t) • u + Real.sin (ω * t) • w)

lemma circularKeplerPos_def (R ω : ℝ) (u w : Fin 3 → ℝ) (t : ℝ) :
    circularKeplerPos R ω u w t = R • (Real.cos (ω * t) • u + Real.sin (ω * t) • w) := by rfl

/-- Velocity curve `t ↦ R ω (-sin(ω t) u + cos(ω t) w)` of a circular Keplerian orbit. -/
noncomputable def circularKeplerVel (R ω : ℝ) (u w : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  (R * ω) • (-Real.sin (ω * t) • u + Real.cos (ω * t) • w)

lemma circularKeplerVel_def (R ω : ℝ) (u w : Fin 3 → ℝ) (t : ℝ) :
    circularKeplerVel R ω u w t =
      (R * ω) • (-Real.sin (ω * t) • u + Real.cos (ω * t) • w) := by rfl

private lemma circularKeplerPos_dot_self (R ω : ℝ) {u w : Fin 3 → ℝ}
    (hu : u ⬝ᵥ u = 1) (hw : w ⬝ᵥ w = 1) (huw : u ⬝ᵥ w = 0) (t : ℝ) :
    circularKeplerPos R ω u w t ⬝ᵥ circularKeplerPos R ω u w t = R ^ 2 := by
  simp only [circularKeplerPos, smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add,
    smul_eq_mul, hu, hw, huw, dotProduct_comm w u]
  have htrig : Real.cos (ω * t) ^ 2 + Real.sin (ω * t) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (ω * t)
  linear_combination R ^ 2 * htrig

private lemma euclidNorm_circularKeplerPos {R : ℝ} (hR : 0 < R) (ω : ℝ) {u w : Fin 3 → ℝ}
    (hu : u ⬝ᵥ u = 1) (hw : w ⬝ᵥ w = 1) (huw : u ⬝ᵥ w = 0) (t : ℝ) :
    euclidNorm (circularKeplerPos R ω u w t) = R := by
  have hsq : euclidNorm (circularKeplerPos R ω u w t) ^ 2 = R ^ 2 := by
    rw [euclidNorm_sq, circularKeplerPos_dot_self R ω hu hw huw t]
  nlinarith [euclidNorm_nonneg (circularKeplerPos R ω u w t)]

/-- Any orthonormal pair `(u, w)` with radius `R > 0` and mean motion `ω` satisfying
`ω² R³ = μ` generates a global circular Keplerian orbit on `Set.univ`. -/
theorem isKeplerSolution_circular {μ R ω : ℝ} (hR : 0 < R) (hω : ω ^ 2 * R ^ 3 = μ)
    {u w : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (hw : w ⬝ᵥ w = 1) (huw : u ⬝ᵥ w = 0) :
    IsKeplerSolution μ (circularKeplerPos R ω u w) (circularKeplerVel R ω u w) Set.univ := by
  rw [isKeplerSolution_iff]
  intro t _
  have hnorm : euclidNorm (circularKeplerPos R ω u w t) = R :=
    euclidNorm_circularKeplerPos hR ω hu hw huw t
  have hr0 : circularKeplerPos R ω u w t ≠ 0 := by
    intro h0
    rw [h0, (euclidNorm_eq_zero_iff 0).mpr rfl] at hnorm
    linarith
  have harg : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t :=
    (Real.hasDerivAt_cos (ω * t)).comp t harg
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
    (Real.hasDerivAt_sin (ω * t)).comp t harg
  have hpos_deriv : HasDerivAt (circularKeplerPos R ω u w) (circularKeplerVel R ω u w t) t := by
    have h1 := ((hcos.smul_const u).add (hsin.smul_const w)).const_smul R
    convert h1 using 1
    · ext s i
      simp only [circularKeplerPos, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    · ext i
      simp only [circularKeplerVel, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
  have hvel_deriv : HasDerivAt (circularKeplerVel R ω u w)
      (-(μ / euclidNorm (circularKeplerPos R ω u w t) ^ 3) • circularKeplerPos R ω u w t) t := by
    have h1 := (((hsin.neg).smul_const u).add (hcos.smul_const w)).const_smul (R * ω)
    have hfn : circularKeplerVel R ω u w =
        (R * ω) • ((fun y ↦ (-fun s ↦ Real.sin (ω * s)) y • u) +
          fun y ↦ Real.cos (ω * y) • w) := by
      ext s i
      simp only [circularKeplerVel, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
    rw [hfn, hnorm]
    convert h1 using 1
    have hR_ne : R ≠ 0 := ne_of_gt hR
    ext i
    simp only [circularKeplerPos, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    calc
      -(μ / R ^ 3) * (R * (Real.cos (ω * t) * u i + Real.sin (ω * t) * w i))
        = -((ω ^ 2 * R ^ 3) / R ^ 3) * (R * (Real.cos (ω * t) * u i + Real.sin (ω * t) * w i)) := by
          rw [hω]
      _ = R * ω * (-(Real.cos (ω * t) * ω) * u i + -Real.sin (ω * t) * ω * w i) := by
          field_simp [hR_ne]
          ring
  exact ⟨hr0, hpos_deriv, hvel_deriv⟩

/-- Explicit global circular Keplerian orbit on `Set.univ` of radius `R > 0` in the `xy`-plane
with non-zero angular momentum. -/
theorem exists_global_circular_keplerSolution {μ R : ℝ} (hμ : 0 < μ) (hR : 0 < R) :
    ∃ r v : ℝ → Fin 3 → ℝ, IsKeplerSolution μ r v Set.univ ∧
      r 0 = ![R, 0, 0] ∧ v 0 = ![0, R * Real.sqrt (μ / R ^ 3), 0] ∧
      angularMomentum (r 0) (v 0) ≠ 0 := by
  let u : Fin 3 → ℝ := ![1, 0, 0]
  let w : Fin 3 → ℝ := ![0, 1, 0]
  let ω : ℝ := Real.sqrt (μ / R ^ 3)
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (by positivity)
  have hω_eq : ω ^ 2 * R ^ 3 = μ := by
    have hsq : ω ^ 2 = μ / R ^ 3 := Real.sq_sqrt (by positivity)
    rw [hsq, div_mul_cancel₀ _ (pow_ne_zero 3 (ne_of_gt hR))]
  have hu : u ⬝ᵥ u = 1 := by simp [u, dotProduct, Fin.sum_univ_three]
  have hw : w ⬝ᵥ w = 1 := by simp [w, dotProduct, Fin.sum_univ_three]
  have huw : u ⬝ᵥ w = 0 := by simp [u, w, dotProduct, Fin.sum_univ_three]
  refine ⟨circularKeplerPos R ω u w, circularKeplerVel R ω u w,
    isKeplerSolution_circular hR hω_eq hu hw huw, ?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [circularKeplerPos, u, w]
  · ext i
    fin_cases i <;> simp [circularKeplerVel, u, w, ω]
  · intro hc0
    have h2 : angularMomentum (circularKeplerPos R ω u w 0) (circularKeplerVel R ω u w 0) 2 = 0 :=
      congr_fun hc0 2
    simp only [angularMomentum_apply, circularKeplerPos, circularKeplerVel, mul_zero,
      Real.cos_zero, Real.sin_zero, neg_zero, one_smul, zero_smul, add_zero, zero_add,
      cross_apply, u, w, Matrix.smul_cons, Matrix.smul_empty, smul_eq_mul, mul_one, mul_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, sub_zero] at h2
    nlinarith [sq_pos_of_pos hR]

/-! ### Global Existence and Uniqueness on `Set.univ` for Non-Collinear Initial Data -/

private noncomputable def keplerRadiusMin (μ : ℝ) (r₀ v₀ : Fin 3 → ℝ) : ℝ :=
  let C₀ := euclidNorm (angularMomentum r₀ v₀) ^ 2
  let E₀ := keplerEnergy μ r₀ v₀
  min 1 (C₀ / (2 * (max E₀ 0 + μ)))

private noncomputable def keplerVelMax (μ : ℝ) (r₀ v₀ : Fin 3 → ℝ) : ℝ :=
  let E₀ := keplerEnergy μ r₀ v₀
  Real.sqrt (2 * (max E₀ 0 + μ / keplerRadiusMin μ r₀ v₀)) + 1

private noncomputable def keplerInvariantBox (μ : ℝ) (r₀ v₀ : Fin 3 → ℝ) (B : ℝ) :
    Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  {x | keplerRadiusMin μ r₀ v₀ ≤ euclidNorm x.1 ∧
    euclidNorm x.1 ≤ euclidNorm r₀ + keplerVelMax μ r₀ v₀ * B + 1 ∧
    euclidNorm x.2 ≤ keplerVelMax μ r₀ v₀}

private lemma keplerRadiusMin_pos {μ : ℝ} (hμ : 0 < μ) {r₀ v₀ : Fin 3 → ℝ}
    (hc₀ : angularMomentum r₀ v₀ ≠ 0) :
    0 < keplerRadiusMin μ r₀ v₀ := by
  have hC₀ : 0 < euclidNorm (angularMomentum r₀ v₀) ^ 2 :=
    sq_pos_of_pos ((euclidNorm_pos_iff _).mpr hc₀)
  have hME : 0 < max (keplerEnergy μ r₀ v₀) 0 + μ := by
    linarith [le_max_right (keplerEnergy μ r₀ v₀) 0]
  exact lt_min zero_lt_one (div_pos hC₀ (by positivity))

private lemma keplerVelMax_pos (μ : ℝ) (r₀ v₀ : Fin 3 → ℝ) :
    0 < keplerVelMax μ r₀ v₀ := by
  unfold keplerVelMax
  linarith [Real.sqrt_nonneg (2 * (max (keplerEnergy μ r₀ v₀) 0 + μ / keplerRadiusMin μ r₀ v₀))]

private lemma angmom_sq_le_norm_sq_mul {r v : Fin 3 → ℝ} :
    euclidNorm (angularMomentum r v) ^ 2 ≤ euclidNorm r ^ 2 * euclidNorm v ^ 2 := by
  rw [euclidNorm_sq, euclidNorm_sq, euclidNorm_sq, angularMomentum_def, cross_dot_cross,
    dotProduct_comm v r]
  nlinarith [sq_nonneg (r ⬝ᵥ v)]

private lemma kepler_apriori_bounds {μ : ℝ} (hμ : 0 < μ) {r₀ v₀ : Fin 3 → ℝ}
    (hc₀ : angularMomentum r₀ v₀ ≠ 0) {r v : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hsol : IsKeplerSolution μ r v I) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ I) (ht : t ∈ I) (hr₀ : r t₀ = r₀) (hv₀ : v t₀ = v₀) :
    keplerRadiusMin μ r₀ v₀ ≤ euclidNorm (r t) ∧
      euclidNorm (v t) ≤ keplerVelMax μ r₀ v₀ := by
  obtain ⟨hc_eq, hE_eq, _⟩ := keplerIntegrals_const (ne_of_gt hμ) hI hsol ht₀ ht
  rw [hr₀, hv₀] at hc_eq hE_eq
  rcases (isKeplerSolution_iff μ r v I).mp hsol t ht with ⟨hrt0, _, _⟩
  have hρ_pos : 0 < euclidNorm (r t) := (euclidNorm_pos_iff (r t)).mpr hrt0
  have hρ_ne : euclidNorm (r t) ≠ 0 := ne_of_gt hρ_pos
  set C₀ := euclidNorm (angularMomentum r₀ v₀) ^ 2
  set E₀ := keplerEnergy μ r₀ v₀
  set ρ := euclidNorm (r t)
  have hC₀_pos : 0 < C₀ := sq_pos_of_pos ((euclidNorm_pos_iff _).mpr hc₀)
  have hC_le : C₀ ≤ ρ ^ 2 * euclidNorm (v t) ^ 2 := by
    have h1 := angmom_sq_le_norm_sq_mul (r := r t) (v := v t)
    rwa [← hc_eq] at h1
  have hv_sq : euclidNorm (v t) ^ 2 = 2 * (E₀ + μ / ρ) := by
    have hE : (1 / 2) * euclidNorm (v t) ^ 2 - μ / ρ = E₀ := by
      simpa only [keplerEnergy_def, euclidNorm_sq] using hE_eq.symm
    linarith
  have hr_min_le : keplerRadiusMin μ r₀ v₀ ≤ ρ := by
    by_contra hlt
    push Not at hlt
    have hρ_lt1 : ρ < 1 := lt_of_lt_of_le hlt (min_le_left _ _)
    have hME : 0 < max E₀ 0 + μ := by linarith [le_max_right E₀ 0]
    have hρ_lt_div : ρ < C₀ / (2 * (max E₀ 0 + μ)) := lt_of_lt_of_le hlt (min_le_right _ _)
    have hquad : C₀ / 2 ≤ E₀ * ρ ^ 2 + μ * ρ := by
      have h2 : C₀ ≤ ρ ^ 2 * (2 * (E₀ + μ / ρ)) := by rwa [hv_sq] at hC_le
      have h3 : ρ ^ 2 * (2 * (E₀ + μ / ρ)) = 2 * (E₀ * ρ ^ 2 + μ * ρ) := by
        field_simp [hρ_ne]
      linarith
    have hρ_sq_le : ρ ^ 2 ≤ ρ := by nlinarith
    have hE_le : E₀ * ρ ^ 2 ≤ max E₀ 0 * ρ := by
      have h1 : E₀ * ρ ^ 2 ≤ max E₀ 0 * ρ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_left E₀ 0) (sq_nonneg ρ)
      have h2 : max E₀ 0 * ρ ^ 2 ≤ max E₀ 0 * ρ :=
        mul_le_mul_of_nonneg_left hρ_sq_le (le_max_right E₀ 0)
      exact h1.trans h2
    have hbound : E₀ * ρ ^ 2 + μ * ρ < C₀ / 2 := by
      have hmul : (max E₀ 0 + μ) * ρ < C₀ / 2 := by
        have h1 : (max E₀ 0 + μ) * ρ < (max E₀ 0 + μ) * (C₀ / (2 * (max E₀ 0 + μ))) :=
          mul_lt_mul_of_pos_left hρ_lt_div hME
        have h2 : (max E₀ 0 + μ) * (C₀ / (2 * (max E₀ 0 + μ))) = C₀ / 2 := by
          field_simp [ne_of_gt hME]
        linarith
      linarith
    linarith
  refine ⟨hr_min_le, ?_⟩
  have hdiv_le : μ / ρ ≤ μ / keplerRadiusMin μ r₀ v₀ :=
    div_le_div_of_nonneg_left (le_of_lt hμ) (keplerRadiusMin_pos hμ hc₀) hr_min_le
  have hv_le_sq : euclidNorm (v t) ^ 2 ≤
      2 * (max E₀ 0 + μ / keplerRadiusMin μ r₀ v₀) := by
    linarith [le_max_left E₀ 0]
  have hnonneg_rhs : 0 ≤ 2 * (max E₀ 0 + μ / keplerRadiusMin μ r₀ v₀) := by
    have := keplerRadiusMin_pos hμ hc₀
    positivity [le_max_right E₀ 0]
  have hsqrt : euclidNorm (v t) ≤
      Real.sqrt (2 * (max E₀ 0 + μ / keplerRadiusMin μ r₀ v₀)) := by
    rw [← Real.sqrt_sq (euclidNorm_nonneg (v t))]
    exact Real.sqrt_le_sqrt hv_le_sq
  unfold keplerVelMax
  linarith

private lemma euclidNorm_eq_norm_equiv (v : Fin 3 → ℝ) :
    euclidNorm v = ‖(WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv v‖ :=
  euclidNorm_def v

private lemma kepler_mem_invariantBox {μ : ℝ} (hμ : 0 < μ) {r₀ v₀ : Fin 3 → ℝ}
    (hc₀ : angularMomentum r₀ v₀ ≠ 0) {r v : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hsol : IsKeplerSolution μ r v I) {t₀ t B : ℝ}
    (ht₀ : t₀ ∈ I) (ht : t ∈ I) (hr₀ : r t₀ = r₀) (hv₀ : v t₀ = v₀)
    (htB : |t - t₀| ≤ B) :
    (r t, v t) ∈ keplerInvariantBox μ r₀ v₀ B := by
  obtain ⟨hr_min, hv_max⟩ := kepler_apriori_bounds hμ hc₀ hI hsol ht₀ ht hr₀ hv₀
  refine ⟨hr_min, ?_, hv_max⟩
  let toLpEquiv : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv
  let rLp : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ toLpEquiv (r s)
  let vLp : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ toLpEquiv (v s)
  have hderiv_lp : ∀ s ∈ I, HasDerivAt rLp (vLp s) s := by
    intro s hs
    rcases (isKeplerSolution_iff μ r v I).mp hsol s hs with ⟨_, hr_s, _⟩
    exact toLpEquiv.hasFDerivAt.comp_hasDerivAt s hr_s
  have hnorm_vLp : ∀ s ∈ I, ‖vLp s‖ ≤ keplerVelMax μ r₀ v₀ := by
    intro s hs
    have hv_s := (kepler_apriori_bounds hμ hc₀ hI hsol ht₀ hs hr₀ hv₀).2
    rwa [euclidNorm_eq_norm_equiv] at hv_s
  have hdiff_le : euclidNorm (r t - r t₀) ≤ keplerVelMax μ r₀ v₀ * |t - t₀| := by
    rw [euclidNorm_eq_norm_equiv]
    rcases le_total t₀ t with hle | hle
    · have hsub : Set.Icc t₀ t ⊆ I := hI.out ht₀ ht
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs ↦ (hderiv_lp s (hsub hs)).hasDerivWithinAt)
        (fun s hs ↦ hnorm_vLp s (hsub hs))
        (convex_Icc t₀ t) ⟨hle, le_rfl⟩ ⟨le_rfl, hle⟩
      rw [Real.norm_eq_abs, abs_sub_comm, norm_sub_rev] at hmvt
      have heq : toLpEquiv (r t - r t₀) = rLp t - rLp t₀ := map_sub toLpEquiv (r t) (r t₀)
      rwa [heq]
    · have hsub : Set.Icc t t₀ ⊆ I := hI.out ht ht₀
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs ↦ (hderiv_lp s (hsub hs)).hasDerivWithinAt)
        (fun s hs ↦ hnorm_vLp s (hsub hs))
        (convex_Icc t t₀) ⟨hle, le_rfl⟩ ⟨le_rfl, hle⟩
      rw [Real.norm_eq_abs] at hmvt
      have heq : toLpEquiv (r t - r t₀) = rLp t - rLp t₀ := map_sub toLpEquiv (r t) (r t₀)
      rwa [heq]
  have htri : euclidNorm (r t) ≤ euclidNorm r₀ + euclidNorm (r t - r₀) := by
    rw [euclidNorm_eq_norm_equiv (r t), euclidNorm_eq_norm_equiv r₀,
      euclidNorm_eq_norm_equiv (r t - r₀), ← hr₀, map_sub]
    exact norm_le_insert' (rLp t) (rLp t₀)
  rw [hr₀] at hdiff_le
  have hmul : keplerVelMax μ r₀ v₀ * |t - t₀| ≤ keplerVelMax μ r₀ v₀ * B :=
    mul_le_mul_of_nonneg_left htB (le_of_lt (keplerVelMax_pos μ r₀ v₀))
  linarith

private lemma isCompact_keplerInvariantBox (μ : ℝ) (r₀ v₀ : Fin 3 → ℝ) (B : ℝ) :
    IsCompact (keplerInvariantBox μ r₀ v₀ B) := by
  have hcont_norm : Continuous euclidNorm := by
    have heq : euclidNorm = fun v ↦
        ‖(WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv v‖ :=
      funext euclidNorm_eq_norm_equiv
    rw [heq]
    exact continuous_norm.comp
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous
  have hclosed : IsClosed (keplerInvariantBox μ r₀ v₀ B) := by
    have hc1 : IsClosed {x : (Fin 3 → ℝ) × (Fin 3 → ℝ) |
        keplerRadiusMin μ r₀ v₀ ≤ euclidNorm x.1} :=
      isClosed_le continuous_const (hcont_norm.comp continuous_fst)
    have hc2 : IsClosed {x : (Fin 3 → ℝ) × (Fin 3 → ℝ) |
        euclidNorm x.1 ≤ euclidNorm r₀ + keplerVelMax μ r₀ v₀ * B + 1} :=
      isClosed_le (hcont_norm.comp continuous_fst) continuous_const
    have hc3 : IsClosed {x : (Fin 3 → ℝ) × (Fin 3 → ℝ) |
        euclidNorm x.2 ≤ keplerVelMax μ r₀ v₀} :=
      isClosed_le (hcont_norm.comp continuous_snd) continuous_const
    exact hc1.inter (hc2.inter hc3)
  have hbdd : Bornology.IsBounded (keplerInvariantBox μ r₀ v₀ B) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    let R := max (max (euclidNorm r₀ + keplerVelMax μ r₀ v₀ * B + 1) (keplerVelMax μ r₀ v₀)) 0
    refine ⟨R, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    constructor
    · rw [pi_norm_le_iff_of_nonneg (le_max_right _ _)]
      intro i
      have hi : |x.1 i| ≤ euclidNorm x.1 := by
        rw [← sq_le_sq₀ (abs_nonneg _) (euclidNorm_nonneg x.1), sq_abs, euclidNorm_sq]
        simp only [dotProduct, Fin.sum_univ_three]
        fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
          nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1), sq_nonneg (x.1 2)]
      exact (Real.norm_eq_abs _).le.trans
        (hi.trans (hx.2.1.trans ((le_max_left _ _).trans (le_max_left _ _))))
    · rw [pi_norm_le_iff_of_nonneg (le_max_right _ _)]
      intro i
      have hi : |x.2 i| ≤ euclidNorm x.2 := by
        rw [← sq_le_sq₀ (abs_nonneg _) (euclidNorm_nonneg x.2), sq_abs, euclidNorm_sq]
        simp only [dotProduct, Fin.sum_univ_three]
        fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
          nlinarith [sq_nonneg (x.2 0), sq_nonneg (x.2 1), sq_nonneg (x.2 2)]
      exact (Real.norm_eq_abs _).le.trans
        (hi.trans (hx.2.2.trans ((le_max_right _ _).trans (le_max_left _ _))))
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

private lemma picard_traj_mem_closedBall_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {τ ε : ℝ} (hε : 0 < ε) {x y : E} {a r L K : ℝ≥0}
    (hf : IsPicardLindelof (fun _ ↦ f) (tmin := τ - ε) (tmax := τ + ε)
      ⟨τ, ⟨by linarith, by linarith⟩⟩ x a r L K)
    (hra : r < a) (hy : y ∈ Metric.closedBall x r) {α : ℝ → E}
    (hατ : α τ = y)
    (hα : ∀ t ∈ Set.Icc (τ - ε) (τ + ε),
      HasDerivWithinAt α (f (α t)) (Set.Icc (τ - ε) (τ + ε)) t)
    {t : ℝ} (hle : τ ≤ t) (ht : t < τ + ε) :
    α t ∈ Metric.closedBall x a := by
  have hα_cont : ContinuousOn α (Set.Icc (τ - ε) (τ + ε)) := HasDerivWithinAt.continuousOn hα
  have hy_le : dist (α τ) x ≤ a := by
    rw [hατ]
    exact (Metric.mem_closedBall.mp hy).trans (NNReal.coe_le_coe.mpr (le_of_lt hra))
  by_contra hnot
  rw [Metric.mem_closedBall, not_le] at hnot
  have hsub_t : Set.Icc τ t ⊆ Set.Icc (τ - ε) (τ + ε) :=
    fun u hu ↦ ⟨by linarith [hu.1], le_of_lt (lt_of_le_of_lt hu.2 ht)⟩
  have hcomp : IsCompact {u : ℝ | u ∈ Set.Icc τ t ∧ (a : ℝ) ≤ dist (α u) x} := by
    have : CompactSpace (Set.Icc τ t) := isCompact_iff_compactSpace.mp isCompact_Icc
    have hcont_sub : Continuous (fun u : Set.Icc τ t ↦ dist (α u.1) x) :=
      ((hα_cont.mono hsub_t).comp_continuous continuous_subtype_val fun u ↦ u.2).dist
        continuous_const
    have hcl : IsClosed {u : Set.Icc τ t | (a : ℝ) ≤ dist (α u.1) x} :=
      isClosed_le continuous_const hcont_sub
    convert hcl.isCompact.image continuous_subtype_val using 1
    ext u
    simp [and_comm]
  have hne : {u : ℝ | u ∈ Set.Icc τ t ∧ (a : ℝ) ≤ dist (α u) x}.Nonempty :=
    ⟨t, ⟨hle, le_rfl⟩, le_of_lt hnot⟩
  obtain ⟨s₁, hs₁_mem, hs₁_least⟩ := hcomp.exists_isLeast hne
  have hsub_s₁ : Set.Icc τ s₁ ⊆ Set.Icc (τ - ε) (τ + ε) :=
    fun u hu ↦ hsub_t ⟨hu.1, hu.2.trans hs₁_mem.1.2⟩
  have hall_closed : ∀ u ∈ Set.Icc τ s₁, α u ∈ Metric.closedBall x a := by
    intro u hu
    rcases eq_or_lt_of_le hu.2 with hu_eq | hlt_u
    · subst hu_eq
      by_cases hτs : τ = u
      · rw [← hτs, Metric.mem_closedBall]
        exact hy_le
      · have hlt_τs : τ < u := lt_of_le_of_ne hu.1 hτs
        let seq : ℕ → ℝ := fun n ↦ u - (u - τ) / (n + 2 : ℝ)
        have hseq_mem : ∀ n : ℕ, seq n ∈ Set.Ico τ u := by
          intro n
          have hn2 : (1 : ℝ) < n + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have hdiv_pos : 0 < (u - τ) / (n + 2 : ℝ) := div_pos (sub_pos.mpr hlt_τs) (by linarith)
          have hdiv_lt : (u - τ) / (n + 2 : ℝ) < u - τ :=
            div_lt_self (sub_pos.mpr hlt_τs) hn2
          exact ⟨by dsimp [seq]; linarith, by dsimp [seq]; linarith⟩
        have hseq_lim : Filter.Tendsto seq Filter.atTop (nhds u) := by
          have h0 : Filter.Tendsto (fun n : ℕ ↦ (u - τ) / (n + 2 : ℝ)) Filter.atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop
              (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
          simpa [seq] using tendsto_const_nhds.sub h0
        have hcont_seq : Filter.Tendsto (fun n ↦ dist (α (seq n)) x) Filter.atTop
            (nhds (dist (α u) x)) := by
          have hc_at : ContinuousWithinAt (fun w ↦ dist (α w) x) (Set.Icc τ u) u :=
            ((hα_cont.mono hsub_s₁) u ⟨hu.1, le_rfl⟩).dist continuousWithinAt_const
          exact hc_at.tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
              (Filter.Eventually.of_forall fun n ↦ ⟨(hseq_mem n).1, le_of_lt (hseq_mem n).2⟩))
        have hle_seq : ∀ n : ℕ, dist (α (seq n)) x ≤ a := by
          intro n
          by_contra hgt
          push Not at hgt
          have hw := hseq_mem n
          have hw_mem : seq n ∈ {v : ℝ | v ∈ Set.Icc τ t ∧ (a : ℝ) ≤ dist (α v) x} :=
            ⟨⟨hw.1, (le_of_lt hw.2).trans hs₁_mem.1.2⟩, le_of_lt hgt⟩
          linarith [hs₁_least hw_mem, hw.2]
        rw [Metric.mem_closedBall]
        exact le_of_tendsto hcont_seq (Filter.Eventually.of_forall hle_seq)
    · rw [Metric.mem_closedBall]
      by_contra hgt
      push Not at hgt
      have hu_mem : u ∈ {v : ℝ | v ∈ Set.Icc τ t ∧ (a : ℝ) ≤ dist (α v) x} :=
        ⟨⟨hu.1, (le_of_lt hlt_u).trans hs₁_mem.1.2⟩, le_of_lt hgt⟩
      linarith [hs₁_least hu_mem]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu ↦ ((hα u (hsub_s₁ hu)).mono hsub_s₁))
    (fun u hu ↦ hf.norm_le u (hsub_s₁ hu) (α u) (hall_closed u hu))
    (convex_Icc τ s₁) ⟨le_rfl, hs₁_mem.1.1⟩ ⟨hs₁_mem.1.1, le_rfl⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs₁_mem.1.1), hατ] at hmvt
  have hs₁_lt : s₁ - τ < ε := by linarith [hs₁_mem.1.2, ht]
  have hmul_lt : (L : ℝ) * (s₁ - τ) < (a : ℝ) - (r : ℝ) := by
    rcases eq_or_lt_of_le (NNReal.coe_nonneg L) with hL0 | hLpos
    · rw [← hL0, zero_mul]
      exact sub_pos.mpr (NNReal.coe_lt_coe.mpr hra)
    · have hmax_eq : max ((τ + ε) - τ) (τ - (τ - ε)) = ε := by simp
      calc (L : ℝ) * (s₁ - τ)
        _ < L * ε := mul_lt_mul_of_pos_left hs₁_lt hLpos
        _ = L * max ((τ + ε) - τ) (τ - (τ - ε)) := by rw [hmax_eq]
        _ ≤ (a : ℝ) - (r : ℝ) := hf.mul_max_le
  have hdist_le : ‖α s₁ - x‖ ≤ ‖α s₁ - y‖ + ‖y - x‖ := by
    simpa only [dist_eq_norm, hατ] using dist_triangle (α s₁) (α τ) x
  have hy_r : ‖y - x‖ ≤ r := by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hy
  have hs₁_ge : (a : ℝ) ≤ ‖α s₁ - x‖ := by simpa only [dist_eq_norm] using hs₁_mem.2
  linarith

private lemma picard_traj_mem_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {τ ε : ℝ} (hε : 0 < ε) {x y : E} {a r L K : ℝ≥0}
    (hf : IsPicardLindelof (fun _ ↦ f) (tmin := τ - ε) (tmax := τ + ε)
      ⟨τ, ⟨by linarith, by linarith⟩⟩ x a r L K)
    (hra : r < a) (hy : y ∈ Metric.closedBall x r) {α : ℝ → E}
    (hατ : α τ = y)
    (hα : ∀ t ∈ Set.Icc (τ - ε) (τ + ε),
      HasDerivWithinAt α (f (α t)) (Set.Icc (τ - ε) (τ + ε)) t)
    {t : ℝ} (ht : t ∈ Set.Ioo (τ - ε) (τ + ε)) :
    α t ∈ Metric.closedBall x a := by
  rcases le_total τ t with hle | hle
  · exact picard_traj_mem_closedBall_right hε hf hra hy hατ hα hle ht.2
  · let β : ℝ → E := fun s ↦ α (2 * τ - s)
    have hf_neg : IsPicardLindelof (fun _ ↦ -f) (tmin := τ - ε) (tmax := τ + ε)
        ⟨τ, ⟨by linarith, by linarith⟩⟩ x a r L K := by
      apply IsPicardLindelof.of_time_independent
      · intro z hz
        simpa only [Pi.neg_apply, norm_neg] using hf.norm_le τ ⟨by linarith, by linarith⟩ z hz
      · refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
        simpa only [Pi.neg_apply, dist_neg_neg] using
          (hf.lipschitzOnWith τ ⟨by linarith, by linarith⟩).dist_le_mul u hu v hv
      · exact hf.mul_max_le
    have hβτ : β τ = y := by
      dsimp [β]
      ring_nf
      exact hατ
    have hβ : ∀ s ∈ Set.Icc (τ - ε) (τ + ε),
        HasDerivWithinAt β (-f (β s)) (Set.Icc (τ - ε) (τ + ε)) s := by
      intro s hs
      have hs' : 2 * τ - s ∈ Set.Icc (τ - ε) (τ + ε) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hmaps : Set.MapsTo (fun u : ℝ ↦ 2 * τ - u) (Set.Icc (τ - ε) (τ + ε))
          (Set.Icc (τ - ε) (τ + ε)) :=
        fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hlin : HasDerivAt (fun u : ℝ ↦ 2 * τ - u) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub (2 * τ)
      have hcomp := (hα (2 * τ - s) hs').scomp s hlin.hasDerivWithinAt hmaps
      convert hcomp using 1
      · rfl
      · simp [β]
    have hres := picard_traj_mem_closedBall_right hε hf_neg hra hy hβτ hβ
      (t := 2 * τ - t) (by linarith) (by linarith [ht.1])
    have hβt : β (2 * τ - t) = α t := by
      dsimp [β]
      ring_nf
    rwa [hβt] at hres

private lemma uniform_local_step_on_box {μ : ℝ} (hμ : 0 < μ) {r₀ v₀ : Fin 3 → ℝ}
    (hc₀ : angularMomentum r₀ v₀ ≠ 0) (B : ℝ) :
    ∃ δ > 0, ∀ (τ : ℝ) (y : (Fin 3 → ℝ) × (Fin 3 → ℝ)),
      y ∈ keplerInvariantBox μ r₀ v₀ B →
      ∃ r v : ℝ → Fin 3 → ℝ, r τ = y.1 ∧ v τ = y.2 ∧
        IsKeplerSolution μ r v (Set.Ioo (τ - 2 * δ) (τ + 2 * δ)) := by
  have hrmin := keplerRadiusMin_pos hμ hc₀
  have hpoint : ∀ (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)), x ∈ keplerInvariantBox μ r₀ v₀ B →
      ∃ (ε : ℝ) (r : ℝ≥0), 0 < ε ∧ 0 < r ∧ ∀ (τ : ℝ) (y : (Fin 3 → ℝ) × (Fin 3 → ℝ)),
        y ∈ Metric.closedBall x r →
        ∃ r_f v_f : ℝ → Fin 3 → ℝ, r_f τ = y.1 ∧ v_f τ = y.2 ∧
          IsKeplerSolution μ r_f v_f (Set.Ioo (τ - ε) (τ + ε)) := by
    intro x hx
    have hx0 : x.1 ≠ 0 := (euclidNorm_pos_iff x.1).mp (lt_of_lt_of_le hrmin hx.1)
    obtain ⟨ε₀, hε₀, a₀, r₀_rad, L, K, hr₀_rad, hpl₀⟩ :=
      IsPicardLindelof.of_contDiffAt_one (E := (Fin 3 → ℝ) × (Fin 3 → ℝ))
        (contDiffAt_keplerField μ hx0)
    have ha₀_pos : 0 < a₀ := by
      have hm := (hpl₀ 0).mul_max_le
      have h0 : 0 ≤ (L : ℝ) * max ((0 + ε₀) - 0) (0 - (0 - ε₀)) :=
        mul_nonneg (NNReal.coe_nonneg L) (le_max_of_le_left (by linarith))
      have hle : (r₀_rad : ℝ) ≤ (a₀ : ℝ) := by linarith
      exact lt_of_lt_of_le hr₀_rad (NNReal.coe_le_coe.mp hle)
    let r_cap : ℝ≥0 := ⟨keplerRadiusMin μ r₀ v₀ / 4, by positivity⟩
    have hr_cap_pos : 0 < r_cap :=
      NNReal.coe_pos.mp (by change 0 < keplerRadiusMin μ r₀ v₀ / 4; positivity)
    let a' : ℝ≥0 := min a₀ r_cap
    have ha'_pos : 0 < a' := lt_min ha₀_pos hr_cap_pos
    let r' : ℝ≥0 := a' / 2
    have hr'_pos : 0 < r' := half_pos ha'_pos
    have hr'_lt_a' : r' < a' := NNReal.half_lt_self (ne_of_gt ha'_pos)
    obtain ⟨ε', hε', hpl'⟩ :=
      (hpl₀ 0).exists_shrink_radius hε₀ (min_le_left _ _) hr'_lt_a'
    refine ⟨ε', r', hε', hr'_pos, fun τ y hy ↦ ?_⟩
    have hpl_τ : IsPicardLindelof (fun _ ↦ keplerField μ) (tmin := τ - ε') (tmax := τ + ε')
        ⟨τ, ⟨by linarith, by linarith⟩⟩ x a' r' L K := by
      apply IsPicardLindelof.of_time_independent
      · intro z hz
        exact hpl'.norm_le 0 ⟨by linarith, by linarith⟩ z hz
      · exact hpl'.lipschitzOnWith 0 ⟨by linarith, by linarith⟩
      · simpa [a'] using hpl'.mul_max_le
    obtain ⟨(α : ℝ → (Fin 3 → ℝ) × (Fin 3 → ℝ)), hατ, hα⟩ :=
      hpl_τ.exists_eq_forall_mem_Icc_hasDerivWithinAt hy
    refine ⟨fun s ↦ (α s).1, fun s ↦ (α s).2, congr_arg Prod.fst hατ, congr_arg Prod.snd hατ, ?_⟩
    rw [isKeplerSolution_iff_hasDerivAt_keplerField]
    intro t ht
    have hmem_a' : α t ∈ Metric.closedBall x a' :=
      picard_traj_mem_closedBall hε' hpl_τ hr'_lt_a' hy hατ hα ht
    have hne0 : (α t).1 ≠ 0 := by
      have hdist_le : ‖(α t).1 - x.1‖ ≤ keplerRadiusMin μ r₀ v₀ / 4 := by
        have h1 : ‖α t - x‖ ≤ a' := Metric.mem_closedBall.mp hmem_a'
        have h2 : (a' : ℝ) ≤ keplerRadiusMin μ r₀ v₀ / 4 :=
          NNReal.coe_le_coe.mpr (min_le_right _ _)
        exact (norm_fst_le (α t - x)).trans (h1.trans h2)
      have heuclid_diff : euclidNorm ((α t).1 - x.1) ≤ keplerRadiusMin μ r₀ v₀ / 2 := by
        have hpos4 : 0 ≤ keplerRadiusMin μ r₀ v₀ / 4 := by positivity
        have hsq : euclidNorm ((α t).1 - x.1) ^ 2 ≤ 3 * (keplerRadiusMin μ r₀ v₀ / 4) ^ 2 := by
          rw [euclidNorm_sq]
          simp only [dotProduct, Fin.sum_univ_three, ← sq]
          have h0 : ((α t).1 - x.1) 0 ^ 2 ≤ (keplerRadiusMin μ r₀ v₀ / 4) ^ 2 := by
            have habs : |((α t).1 - x.1) 0| ≤ keplerRadiusMin μ r₀ v₀ / 4 :=
              (norm_le_pi_norm ((α t).1 - x.1) 0).trans hdist_le
            nlinarith [sq_abs (((α t).1 - x.1) 0), abs_nonneg (((α t).1 - x.1) 0)]
          have h1 : ((α t).1 - x.1) 1 ^ 2 ≤ (keplerRadiusMin μ r₀ v₀ / 4) ^ 2 := by
            have habs : |((α t).1 - x.1) 1| ≤ keplerRadiusMin μ r₀ v₀ / 4 :=
              (norm_le_pi_norm ((α t).1 - x.1) 1).trans hdist_le
            nlinarith [sq_abs (((α t).1 - x.1) 1), abs_nonneg (((α t).1 - x.1) 1)]
          have h2 : ((α t).1 - x.1) 2 ^ 2 ≤ (keplerRadiusMin μ r₀ v₀ / 4) ^ 2 := by
            have habs : |((α t).1 - x.1) 2| ≤ keplerRadiusMin μ r₀ v₀ / 4 :=
              (norm_le_pi_norm ((α t).1 - x.1) 2).trans hdist_le
            nlinarith [sq_abs (((α t).1 - x.1) 2), abs_nonneg (((α t).1 - x.1) 2)]
          linarith
        nlinarith [euclidNorm_nonneg ((α t).1 - x.1)]
      have htri : euclidNorm x.1 ≤ euclidNorm (α t).1 + euclidNorm ((α t).1 - x.1) := by
        rw [euclidNorm_def, euclidNorm_def, euclidNorm_def]
        change ‖WithLp.toLp 2 x.1‖ ≤
          ‖WithLp.toLp 2 (α t).1‖ + ‖WithLp.toLp 2 (α t).1 - WithLp.toLp 2 x.1‖
        rw [norm_sub_rev (WithLp.toLp 2 (α t).1) (WithLp.toLp 2 x.1)]
        exact norm_le_insert' (WithLp.toLp 2 x.1) (WithLp.toLp 2 (α t).1)
      have hpos_t : 0 < euclidNorm (α t).1 := by linarith [hx.1]
      exact (euclidNorm_pos_iff _).mp hpos_t
    exact ⟨hne0, (hα t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  classical
  choose ε_fn r_fn hε_fn hr_fn hsol_fn using hpoint
  obtain ⟨F, hF_box, hF_cov⟩ := (isCompact_keplerInvariantBox μ r₀ v₀ B).elim_nhds_subcover
    (fun x ↦ if hx : x ∈ keplerInvariantBox μ r₀ v₀ B then Metric.ball x (r_fn x hx) else Set.univ)
    (fun x hx ↦ by
      simp only [hx, ↓reduceDIte]
      exact Metric.ball_mem_nhds x ((NNReal.coe_pos (r := r_fn x hx)).mpr (hr_fn x hx)))
  by_cases hF_empty : F = ∅
  · refine ⟨1, zero_lt_one, fun τ y hy ↦ ?_⟩
    have hy' := hF_cov hy
    rw [Set.mem_iUnion₂] at hy'
    rcases hy' with ⟨x, hxF, _⟩
    rw [hF_empty] at hxF
    exact absurd hxF (Finset.notMem_empty x)
  · have hF_ne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hF_empty
    let ε_min : ℝ := F.inf' hF_ne fun x ↦
      if hx : x ∈ keplerInvariantBox μ r₀ v₀ B then ε_fn x hx else 1
    have hε_min_pos : 0 < ε_min := by
      rw [Finset.lt_inf'_iff]
      intro x hxF
      have hbox : x ∈ keplerInvariantBox μ r₀ v₀ B := hF_box x hxF
      simp only [hbox, ↓reduceDIte]
      exact hε_fn x hbox
    refine ⟨ε_min / 2, half_pos hε_min_pos, fun τ y hy ↦ ?_⟩
    have hy' := hF_cov hy
    rw [Set.mem_iUnion₂] at hy'
    rcases hy' with ⟨x, hxF, hy_ball⟩
    have hbox : x ∈ keplerInvariantBox μ r₀ v₀ B := hF_box x hxF
    simp only [hbox, ↓reduceDIte] at hy_ball
    have hε_le : ε_min ≤ ε_fn x hbox := by
      have h1 := Finset.inf'_le (f := fun z ↦
        if hz : z ∈ keplerInvariantBox μ r₀ v₀ B then ε_fn z hz else 1) hxF
      simpa only [hbox, ↓reduceDIte] using h1
    obtain ⟨r_f, v_f, hr_eq, hv_eq, hsol_f⟩ :=
      hsol_fn x hbox τ y (Metric.ball_subset_closedBall hy_ball)
    refine ⟨r_f, v_f, hr_eq, hv_eq, (isKeplerSolution_iff _ _ _ _).mpr fun t ht ↦ ?_⟩
    exact (isKeplerSolution_iff _ _ _ _).mp hsol_f t ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma isKeplerSolution_congr_eventually {μ : ℝ} {r₁ v₁ r₂ v₂ : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hsol : IsKeplerSolution μ r₁ v₁ I)
    (h : ∀ t ∈ I, r₂ =ᶠ[nhds t] r₁ ∧ v₂ =ᶠ[nhds t] v₁) :
    IsKeplerSolution μ r₂ v₂ I := by
  rw [isKeplerSolution_iff]
  intro t ht
  rcases (isKeplerSolution_iff _ _ _ _).mp hsol t ht with ⟨hr0, hr, hv⟩
  rcases h t ht with ⟨hevr, hevv⟩
  have hrt : r₂ t = r₁ t := hevr.eq_of_nhds
  have hvt : v₂ t = v₁ t := hevv.eq_of_nhds
  exact ⟨hrt ▸ hr0, hvt ▸ hr.congr_of_eventuallyEq hevr, hrt ▸ hv.congr_of_eventuallyEq hevv⟩

private lemma exists_isKeplerSolution_Ioo_nat_step {μ : ℝ} (hμ : 0 < μ) (t₀ : ℝ)
    {r₀ v₀ : Fin 3 → ℝ} (hc₀ : angularMomentum r₀ v₀ ≠ 0) {B δ : ℝ} (hδ : 0 < δ)
    (hstep : ∀ (τ : ℝ) (y : (Fin 3 → ℝ) × (Fin 3 → ℝ)),
      y ∈ keplerInvariantBox μ r₀ v₀ B →
      ∃ r v : ℝ → Fin 3 → ℝ, r τ = y.1 ∧ v τ = y.2 ∧
        IsKeplerSolution μ r v (Set.Ioo (τ - 2 * δ) (τ + 2 * δ))) :
    ∀ k : ℕ, (k : ℝ) * δ ≤ B →
      ∃ r v : ℝ → Fin 3 → ℝ, r t₀ = r₀ ∧ v t₀ = v₀ ∧
        IsKeplerSolution μ r v (Set.Ioo (t₀ - (k + 1 : ℕ) * δ) (t₀ + (k + 1 : ℕ) * δ)) := by
  have hr₀ : r₀ ≠ 0 := by
    intro h0
    apply hc₀
    simp [angularMomentum_def, h0]
  intro k
  induction k with
  | zero =>
    intro hB0
    simp only [Nat.cast_zero, zero_mul] at hB0
    obtain ⟨ε_loc, hε_loc, r_loc, v_loc, hr_loc0, hv_loc0, hsol_loc⟩ :=
      exists_isKeplerSolution_Ioo μ t₀ hr₀ v₀
    have ht₀_loc : t₀ ∈ Set.Ioo (t₀ - ε_loc) (t₀ + ε_loc) := ⟨by linarith, by linarith⟩
    have h0_mem : (r₀, v₀) ∈ keplerInvariantBox μ r₀ v₀ B := by
      have hm := kepler_mem_invariantBox hμ hc₀ Set.ordConnected_Ioo hsol_loc
        ht₀_loc ht₀_loc hr_loc0 hv_loc0 (by simpa using hB0)
      rwa [hr_loc0, hv_loc0] at hm
    obtain ⟨r, v, hr_eq, hv_eq, hsol⟩ := hstep t₀ (r₀, v₀) h0_mem
    refine ⟨r, v, hr_eq, hv_eq, (isKeplerSolution_iff _ _ _ _).mpr fun t ht ↦ ?_⟩
    simp only [zero_add, Nat.cast_one, one_mul] at ht
    exact (isKeplerSolution_iff _ _ _ _).mp hsol t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  | succ k ih =>
    intro hBk1
    have hk_le : (k : ℝ) * δ ≤ B := by
      have h1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      nlinarith
    obtain ⟨r_k, v_k, hrk0, hvk0, hsol_k⟩ := ih hk_le
    let span : ℝ := ((k + 1 : ℕ) : ℝ) * δ
    have hspan_ge : δ ≤ span := by
      have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      nlinarith
    have hspan_next : ((k + 2 : ℕ) : ℝ) * δ = span + δ := by
      have h1 : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      dsimp [span]
      rw [h1]
      ring
    let t_m : ℝ := t₀ - (span - δ / 2)
    let t_p : ℝ := t₀ + (span - δ / 2)
    have htm_mem_k : t_m ∈ Set.Ioo (t₀ - span) (t₀ + span) :=
      ⟨by dsimp [t_m]; linarith, by dsimp [t_m]; linarith⟩
    have htp_mem_k : t_p ∈ Set.Ioo (t₀ - span) (t₀ + span) :=
      ⟨by dsimp [t_p]; linarith, by dsimp [t_p]; linarith⟩
    have htm_box : (r_k t_m, v_k t_m) ∈ keplerInvariantBox μ r₀ v₀ B := by
      apply kepler_mem_invariantBox hμ hc₀ Set.ordConnected_Ioo hsol_k
        ⟨by linarith, by linarith⟩ htm_mem_k hrk0 hvk0
      have hdiff : |t_m - t₀| = span - δ / 2 := by
        dsimp [t_m]
        rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by linarith)]
      linarith
    have htp_box : (r_k t_p, v_k t_p) ∈ keplerInvariantBox μ r₀ v₀ B := by
      apply kepler_mem_invariantBox hμ hc₀ Set.ordConnected_Ioo hsol_k
        ⟨by linarith, by linarith⟩ htp_mem_k hrk0 hvk0
      have hdiff : |t_p - t₀| = span - δ / 2 := by
        dsimp [t_p]
        rw [add_sub_cancel_left, abs_of_pos (by linarith)]
      linarith
    obtain ⟨r_m, v_m, hrm0, hvm0, hsol_m⟩ := hstep t_m (r_k t_m, v_k t_m) htm_box
    obtain ⟨r_p, v_p, hrp0, hvp0, hsol_p⟩ := hstep t_p (r_k t_p, v_k t_p) htp_box
    let mid_m : ℝ := t_m + δ / 2
    let mid_p : ℝ := t_p - δ / 2
    have htm_eq : t_m = t₀ - (span - δ / 2) := rfl
    have htp_eq : t_p = t₀ + (span - δ / 2) := rfl
    have hmidm_eq : mid_m = t_m + δ / 2 := rfl
    have hmidp_eq : mid_p = t_p - δ / 2 := rfl
    have hmid_le : mid_m ≤ mid_p := by linarith
    have hagree_m : ∀ s ∈ Set.Ioo (t_m - δ / 2) mid_m, r_m s = r_k s ∧ v_m s = v_k s := by
      apply isKeplerSolution_unique_on_Ioo (μ := μ) (t₀ := t_m)
        ⟨by linarith, by linarith⟩
      · rw [isKeplerSolution_iff]
        intro s hs
        exact (isKeplerSolution_iff _ _ _ _).mp hsol_m s ⟨by linarith [hs.1], by linarith [hs.2]⟩
      · rw [isKeplerSolution_iff]
        intro s hs
        exact (isKeplerSolution_iff _ _ _ _).mp hsol_k s ⟨by linarith [hs.1], by linarith [hs.2]⟩
      · exact hrm0
      · exact hvm0
    have hagree_p : ∀ s ∈ Set.Ioo mid_p (t_p + δ / 2), r_p s = r_k s ∧ v_p s = v_k s := by
      apply isKeplerSolution_unique_on_Ioo (μ := μ) (t₀ := t_p)
        ⟨by linarith, by linarith⟩
      · rw [isKeplerSolution_iff]
        intro s hs
        exact (isKeplerSolution_iff _ _ _ _).mp hsol_p s ⟨by linarith [hs.1], by linarith [hs.2]⟩
      · rw [isKeplerSolution_iff]
        intro s hs
        exact (isKeplerSolution_iff _ _ _ _).mp hsol_k s ⟨by linarith [hs.1], by linarith [hs.2]⟩
      · exact hrp0
      · exact hvp0
    let r_next : ℝ → Fin 3 → ℝ := fun t ↦
      if t ≤ t_m then r_m t else if t < t_p then r_k t else r_p t
    let v_next : ℝ → Fin 3 → ℝ := fun t ↦
      if t ≤ t_m then v_m t else if t < t_p then v_k t else v_p t
    have ht₀_m : ¬ (t₀ ≤ t_m) := by linarith
    have ht₀_p : t₀ < t_p := by linarith
    refine ⟨r_next, v_next, ?_, ?_, ?_⟩
    · simp only [r_next, ht₀_m, ↓reduceIte, ht₀_p, hrk0]
    · simp only [v_next, ht₀_m, ↓reduceIte, ht₀_p, hvk0]
    · rw [hspan_next, isKeplerSolution_iff]
      intro t ht
      by_cases h1 : t < mid_m
      · let U₁ : Set ℝ := Set.Ioo (t₀ - (span + δ)) mid_m
        have htU₁ : t ∈ U₁ := ⟨ht.1, h1⟩
        have heq_U₁ : ∀ s ∈ U₁, r_next s = r_m s ∧ v_next s = v_m s := by
          intro s hs
          by_cases hsm : s ≤ t_m
          · simp [r_next, v_next, hsm]
          · have hsm_gt : t_m < s := lt_of_not_ge hsm
            have hsp_lt : s < t_p := by linarith [hs.2, hmid_le]
            have hmem_ov : s ∈ Set.Ioo (t_m - δ / 2) mid_m := ⟨by linarith, hs.2⟩
            simp only [r_next, v_next, hsm, ↓reduceIte, hsp_lt]
            exact ⟨(hagree_m s hmem_ov).1.symm, (hagree_m s hmem_ov).2.symm⟩
        have hloc : IsKeplerSolution μ r_next v_next U₁ :=
          isKeplerSolution_congr_eventually
            ((isKeplerSolution_iff _ _ _ _).mpr fun s hs ↦
              (isKeplerSolution_iff _ _ _ _).mp hsol_m s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
            fun s hs ↦
              ⟨Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) fun u hu ↦ (heq_U₁ u hu).1,
               Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) fun u hu ↦ (heq_U₁ u hu).2⟩
        exact (isKeplerSolution_iff _ _ _ _).mp hloc t htU₁
      · push Not at h1
        by_cases h2 : t < t_p
        · let U₂ : Set ℝ := Set.Ioo t_m t_p
          have htU₂ : t ∈ U₂ := ⟨by have : mid_m = t_m + δ / 2 := rfl; linarith, h2⟩
          have heq_U₂ : ∀ s ∈ U₂, r_next s = r_k s ∧ v_next s = v_k s := by
            intro s hs
            have hsm : ¬ (s ≤ t_m) := not_le.mpr hs.1
            simp [r_next, v_next, hsm, hs.2]
          have hloc : IsKeplerSolution μ r_next v_next U₂ :=
            isKeplerSolution_congr_eventually
              ((isKeplerSolution_iff _ _ _ _).mpr fun s hs ↦
                (isKeplerSolution_iff _ _ _ _).mp hsol_k s
                  ⟨by have : t_m = t₀ - (span - δ / 2) := rfl; linarith [hs.1],
                   by have : t_p = t₀ + (span - δ / 2) := rfl; linarith [hs.2]⟩)
              fun s hs ↦
                ⟨Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) fun u hu ↦ (heq_U₂ u hu).1,
                 Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) fun u hu ↦ (heq_U₂ u hu).2⟩
          exact (isKeplerSolution_iff _ _ _ _).mp hloc t htU₂
        · push Not at h2
          let U₃ : Set ℝ := Set.Ioo mid_p (t₀ + (span + δ))
          have htU₃ : t ∈ U₃ := ⟨by have : mid_p = t_p - δ / 2 := rfl; linarith, ht.2⟩
          have heq_U₃ : ∀ s ∈ U₃, r_next s = r_p s ∧ v_next s = v_p s := by
            intro s hs
            have hsm : ¬ (s ≤ t_m) := by linarith [hs.1, hmid_le]
            by_cases hsp : s < t_p
            · have hmem_ov : s ∈ Set.Ioo mid_p (t_p + δ / 2) := ⟨hs.1, by linarith⟩
              simp only [r_next, v_next, hsm, ↓reduceIte, hsp]
              exact ⟨(hagree_p s hmem_ov).1.symm, (hagree_p s hmem_ov).2.symm⟩
            · simp [r_next, v_next, hsm, hsp]
          have hloc : IsKeplerSolution μ r_next v_next U₃ :=
            isKeplerSolution_congr_eventually
              ((isKeplerSolution_iff _ _ _ _).mpr fun s hs ↦
                (isKeplerSolution_iff _ _ _ _).mp hsol_p s
                  ⟨by have : mid_p = t_p - δ / 2 := rfl; linarith [hs.1],
                   by have : t_p = t₀ + (span - δ / 2) := rfl; linarith [hs.2]⟩)
              fun s hs ↦
                ⟨Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) fun u hu ↦ (heq_U₃ u hu).1,
                 Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) fun u hu ↦ (heq_U₃ u hu).2⟩
          exact (isKeplerSolution_iff _ _ _ _).mp hloc t htU₃

private lemma exists_isKeplerSolution_Ioo_radius {μ : ℝ} (hμ : 0 < μ) (t₀ : ℝ)
    {r₀ v₀ : Fin 3 → ℝ} (hc₀ : angularMomentum r₀ v₀ ≠ 0) (R : ℝ) :
    ∃ r v : ℝ → Fin 3 → ℝ, r t₀ = r₀ ∧ v t₀ = v₀ ∧
      IsKeplerSolution μ r v (Set.Ioo (t₀ - R) (t₀ + R)) := by
  let B : ℝ := max R 0 + 1
  have hB_pos : 0 < B := by positivity
  obtain ⟨δ, hδ, hstep⟩ := uniform_local_step_on_box hμ hc₀ B
  let m : ℕ := Nat.floor (B / δ)
  have hm_le : (m : ℝ) * δ ≤ B :=
    (le_div_iff₀ hδ).mp (Nat.floor_le (by positivity))
  have hm_gt : B < ((m + 1 : ℕ) : ℝ) * δ := by
    have hlt : B / δ < (m : ℝ) + 1 := Nat.lt_floor_add_one (B / δ)
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    exact (div_lt_iff₀ hδ).mp hlt
  obtain ⟨r, v, hr0, hv0, hsol⟩ :=
    exists_isKeplerSolution_Ioo_nat_step hμ t₀ hc₀ hδ hstep m hm_le
  refine ⟨r, v, hr0, hv0, (isKeplerSolution_iff _ _ _ _).mpr fun t ht ↦ ?_⟩
  have hR_lt : R < ((m + 1 : ℕ) : ℝ) * δ := by
    have hRB : R < B := lt_of_le_of_lt (le_max_left R 0) (by linarith)
    exact lt_trans hRB hm_gt
  exact (isKeplerSolution_iff _ _ _ _).mp hsol t ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Global existence and uniqueness of solutions to Kepler's initial value problem on `Set.univ`
for any `μ > 0` and non-collinear initial data `angularMomentum r₀ v₀ ≠ 0`. -/
theorem existsUnique_isKeplerSolution_univ {μ : ℝ} (hμ : 0 < μ) (t₀ : ℝ)
    {r₀ v₀ : Fin 3 → ℝ} (hc₀ : angularMomentum r₀ v₀ ≠ 0) :
    ∃! sol : (ℝ → Fin 3 → ℝ) × (ℝ → Fin 3 → ℝ),
      sol.1 t₀ = r₀ ∧ sol.2 t₀ = v₀ ∧ IsKeplerSolution μ sol.1 sol.2 Set.univ := by
  classical
  have hex_n : ∀ n : ℕ, ∃ r v : ℝ → Fin 3 → ℝ, r t₀ = r₀ ∧ v t₀ = v₀ ∧
      IsKeplerSolution μ r v (Set.Ioo (t₀ - (n + 1 : ℝ)) (t₀ + (n + 1 : ℝ))) :=
    fun n ↦ exists_isKeplerSolution_Ioo_radius hμ t₀ hc₀ (n + 1 : ℝ)
  choose r_n v_n hr_n0 hv_n0 hsol_n using hex_n
  let idx : ℝ → ℕ := fun t ↦ Nat.ceil |t - t₀|
  let r_glob : ℝ → Fin 3 → ℝ := fun t ↦ r_n (idx t) t
  let v_glob : ℝ → Fin 3 → ℝ := fun t ↦ v_n (idx t) t
  have hmem_idx : ∀ t : ℝ, t ∈ Set.Ioo (t₀ - (idx t + 1 : ℝ)) (t₀ + (idx t + 1 : ℝ)) := by
    intro t
    have hle : |t - t₀| ≤ (idx t : ℝ) := Nat.le_ceil |t - t₀|
    rw [abs_le] at hle
    exact ⟨by linarith [hle.1], by linarith [hle.2]⟩
  have hcompat : ∀ (n m : ℕ) (s : ℝ),
      s ∈ Set.Ioo (t₀ - (n + 1 : ℝ)) (t₀ + (n + 1 : ℝ)) →
      s ∈ Set.Ioo (t₀ - (m + 1 : ℝ)) (t₀ + (m + 1 : ℝ)) →
      r_n n s = r_n m s ∧ v_n n s = v_n m s := by
    intro n m s hsn hsm
    let k := max n m
    have ht₀_n : t₀ ∈ Set.Ioo (t₀ - (n + 1 : ℝ)) (t₀ + (n + 1 : ℝ)) :=
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by linarith [Nat.cast_nonneg (α := ℝ) n]⟩
    have ht₀_m : t₀ ∈ Set.Ioo (t₀ - (m + 1 : ℝ)) (t₀ + (m + 1 : ℝ)) :=
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) m], by linarith [Nat.cast_nonneg (α := ℝ) m]⟩
    have hsol_k_n : IsKeplerSolution μ (r_n k) (v_n k)
        (Set.Ioo (t₀ - (n + 1 : ℝ)) (t₀ + (n + 1 : ℝ))) := by
      rw [isKeplerSolution_iff]
      intro u hu
      have hnk : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left n m
      exact (isKeplerSolution_iff _ _ _ _).mp (hsol_n k) u ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hsol_k_m : IsKeplerSolution μ (r_n k) (v_n k)
        (Set.Ioo (t₀ - (m + 1 : ℝ)) (t₀ + (m + 1 : ℝ))) := by
      rw [isKeplerSolution_iff]
      intro u hu
      have hmk : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right n m
      exact (isKeplerSolution_iff _ _ _ _).mp (hsol_n k) u ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h1 := isKeplerSolution_unique_on_Ioo ht₀_n (hsol_n n) hsol_k_n
      ((hr_n0 n).trans (hr_n0 k).symm) ((hv_n0 n).trans (hv_n0 k).symm) s hsn
    have h2 := isKeplerSolution_unique_on_Ioo ht₀_m (hsol_n m) hsol_k_m
      ((hr_n0 m).trans (hr_n0 k).symm) ((hv_n0 m).trans (hv_n0 k).symm) s hsm
    exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
  have hsol_glob : IsKeplerSolution μ r_glob v_glob Set.univ := by
    rw [isKeplerSolution_iff]
    intro t _
    let N := idx t
    let U : Set ℝ := Set.Ioo (t₀ - (N + 1 : ℝ)) (t₀ + (N + 1 : ℝ))
    have htU : t ∈ U := hmem_idx t
    have heq_U : ∀ s ∈ U, r_glob s = r_n N s ∧ v_glob s = v_n N s :=
      fun s hs ↦ hcompat (idx s) N s (hmem_idx s) hs
    have hloc := isKeplerSolution_congr_eventually (hsol_n N) fun s hs ↦
      ⟨Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) fun u hu ↦ (heq_U u hu).1,
       Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) fun u hu ↦ (heq_U u hu).2⟩
    exact (isKeplerSolution_iff _ _ _ _).mp hloc t htU
  refine ⟨(r_glob, v_glob), ⟨hr_n0 (idx t₀), hv_n0 (idx t₀), hsol_glob⟩, ?_⟩
  rintro ⟨r', v'⟩ ⟨hr'0, hv'0, hsol'⟩
  have huniq := isKeplerSolution_unique_univ (r₁ := r') (v₁ := v') (r₂ := r_glob) (v₂ := v_glob)
    t₀ hsol' hsol_glob
    (hr'0.trans (hr_n0 (idx t₀)).symm) (hv'0.trans (hv_n0 (idx t₀)).symm)
  ext t i
  · exact congr_fun (huniq t).1 i
  · exact congr_fun (huniq t).2 i

end

end Papers.arxiv_2312_14764
