module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Carlo Morelli, Carmine Giordano, Riccardo Bonalli, Francesco Topputo,
"Characterization of Singular Arcs in Spacecraft Trajectory Optimization", arXiv:2311.04123
(2023-11-07), https://arxiv.org/abs/2311.04123. Original paper copyright (c) 2023 the author(s),
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2311_04123.SingularCostate
public import Papers.arxiv_2311_04123.AlgebraicSurface
public import PaperLib.Dynamics.Kepler.Basic
public import PaperLib.Dynamics.Kepler.GaussVariational

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Planar Singular-Arc Kinematics and Algebraic Necessary Surface

Formalization of the planar singular-arc angular rate relation, the angular
domain inequality, and the closed-form algebraic surface theorem
$\Psi(e, \theta, \beta) = 0$ in Morelli, Giordano, Bonalli, and Topputo,
*Characterization of Singular Arcs in Spacecraft Trajectory Optimization*
(`03_strategy.tex`, `arXiv:2311.04123`).

## Main declarations

- `IsPolarAngleOn`, `IsThrustAngleOn`, `IsTrueAnomalyOn`: polar-angle, thrust-angle
  ($\delta = \alpha + \beta$), and conic true-anomaly predicates along planar trajectories.
- `planarThrustAccel`, `IsTwoBodyStateSol2D.toPerturbedKeplerSol`: bridge from planar low-thrust
  two-body solutions to `Dynamics.IsPerturbedKeplerSol`.
- `lemma3_costate_pr_eq`, `lemma3_singular_arc_rate_sq`: exact costate frame formula and angular
  rate relation $-\|r\|^3(\dot{\alpha} + \dot{\beta})^2 + \mu(1 - 3\cos^2\beta) = 0$.
- `corollary1_one_sub_three_cos_sq_nonneg`: necessary angular inequality
  $1 - 3\cos^2\beta \ge 0$.
- `singular_arc_third_order_costate_eq`, `singular_arc_beta_deriv_signed`,
  `theorem1_singular_arc_algebraic_surface`, `theorem1_singular_arc_reduced_branches`:
  third-order singular-arc identity (`D_3 = 0`), signed $\dot{\beta}$ equation, and closed-form
  algebraic surface $\Psi(e, \theta, \beta) = 0$.
- `theorem1_circular_singular_witness`: intended-domain non-vacuity witness on circular
  singular motion.

## Source correspondence

- `03_strategy.tex` (`arXiv:2311.04123`):
  - `\label{lemma3}` (lines 55–116, Eqs. (58)–(115)): `lemma3_costate_pr_eq`,
    `lemma3_singular_arc_rate_sq`.
  - `\label{corollary1}` (lines 117–126, Eq. (120)): `corollary1_one_sub_three_cos_sq_nonneg`.
  - `\label{theorem1}`, `\label{algebraici}` (lines 5–13, proof lines 145–252, Eqs. (7)–(11),
    (147)–(251)): `singular_arc_third_order_costate_eq`, `singular_arc_beta_deriv_signed`,
    `theorem1_singular_arc_algebraic_surface`, `theorem1_singular_arc_reduced_branches`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_04123

open Dynamics
open scoped InnerProductSpace Topology

/-! ### Planar angles, unit-vector trigonometry, and Kepler bridge -/

section PlanarAngles

/-- `α : ℝ → ℝ` is a polar angle for `r : ℝ → EuclideanSpace ℝ (Fin 2)` on `I` if
`‖r t‖⁻¹ • r t = !₂[cos (α t), sin (α t)]` for all `t ∈ I`. -/
def IsPolarAngleOn (r : ℝ → EuclideanSpace ℝ (Fin 2)) (α : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ‖r t‖⁻¹ • r t = !₂[Real.cos (α t), Real.sin (α t)]

/-- Definitional unfolding of `IsPolarAngleOn`. -/
lemma isPolarAngleOn_def (r : ℝ → EuclideanSpace ℝ (Fin 2)) (α : ℝ → ℝ) (I : Set ℝ) :
    IsPolarAngleOn r α I = ∀ t ∈ I, ‖r t‖⁻¹ • r t = !₂[Real.cos (α t), Real.sin (α t)] := rfl

@[simp, grind =]
lemma isPolarAngleOn_iff {r : ℝ → EuclideanSpace ℝ (Fin 2)} {α : ℝ → ℝ} {I : Set ℝ} :
    IsPolarAngleOn r α I ↔ ∀ t ∈ I, ‖r t‖⁻¹ • r t = !₂[Real.cos (α t), Real.sin (α t)] := Iff.rfl

/-- `β : ℝ → ℝ` is the thrust-to-radius angle relative to polar angle `α` along `pv` on `I` if
`‖pv t‖⁻¹ • pv t = !₂[cos (α t + β t), sin (α t + β t)]` (so `δ = α + β`). -/
def IsThrustAngleOn (pv : ℝ → EuclideanSpace ℝ (Fin 2)) (α β : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ‖pv t‖⁻¹ • pv t = !₂[Real.cos (α t + β t), Real.sin (α t + β t)]

/-- Definitional unfolding of `IsThrustAngleOn`. -/
lemma isThrustAngleOn_def (pv : ℝ → EuclideanSpace ℝ (Fin 2)) (α β : ℝ → ℝ) (I : Set ℝ) :
    IsThrustAngleOn pv α β I =
      ∀ t ∈ I, ‖pv t‖⁻¹ • pv t = !₂[Real.cos (α t + β t), Real.sin (α t + β t)] := rfl

@[simp, grind =]
lemma isThrustAngleOn_iff {pv : ℝ → EuclideanSpace ℝ (Fin 2)} {α β : ℝ → ℝ} {I : Set ℝ} :
    IsThrustAngleOn pv α β I ↔
      ∀ t ∈ I, ‖pv t‖⁻¹ • pv t = !₂[Real.cos (α t + β t), Real.sin (α t + β t)] := Iff.rfl

/-- `θ : ℝ → ℝ` is a true anomaly along `(r, v)` on `I` (with parameter `μ`) if
`eccentricityCos μ (r t) (v t) = e * cos (θ t)` and `eccentricitySin μ (r t) (v t) = e * sin (θ t)`
for all `t ∈ I` (including `e = 0`). -/
def IsTrueAnomalyOn (μ : ℝ) (r v : ℝ → EuclideanSpace ℝ (Fin 2)) (θ : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I,
    eccentricityCos μ (r t) (v t) = eccentricity μ (r t) (v t) * Real.cos (θ t) ∧
    eccentricitySin μ (r t) (v t) = eccentricity μ (r t) (v t) * Real.sin (θ t)

/-- Definitional unfolding of `IsTrueAnomalyOn`. -/
lemma isTrueAnomalyOn_def (μ : ℝ) (r v : ℝ → EuclideanSpace ℝ (Fin 2)) (θ : ℝ → ℝ) (I : Set ℝ) :
    IsTrueAnomalyOn μ r v θ I = ∀ t ∈ I,
      eccentricityCos μ (r t) (v t) = eccentricity μ (r t) (v t) * Real.cos (θ t) ∧
      eccentricitySin μ (r t) (v t) = eccentricity μ (r t) (v t) * Real.sin (θ t) := rfl

@[simp, grind =]
lemma isTrueAnomalyOn_iff {μ : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : ℝ → ℝ} {I : Set ℝ} :
    IsTrueAnomalyOn μ r v θ I ↔ ∀ t ∈ I,
      eccentricityCos μ (r t) (v t) = eccentricity μ (r t) (v t) * Real.cos (θ t) ∧
      eccentricitySin μ (r t) (v t) = eccentricity μ (r t) (v t) * Real.sin (θ t) := Iff.rfl

/-- Planar thrust acceleration vector `(T_max * c t / m t) • n t`. -/
noncomputable def planarThrustAccel (P : SpacecraftParams) (m c : ℝ → ℝ)
    (n : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (P.Tmax * c t / m t) • n t

/-- Definitional characterization of `planarThrustAccel`. -/
lemma planarThrustAccel_def (P : SpacecraftParams) (m c : ℝ → ℝ)
    (n : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planarThrustAccel P m c n t = (P.Tmax * c t / m t) • n t := rfl

/-- Any planar low-thrust state solution is a perturbed Kepler trajectory with perturbing
acceleration `planarThrustAccel P m c n`. -/
theorem IsTwoBodyStateSol2D.toPerturbedKeplerSol {P : SpacecraftParams}
    {r v n : ℝ → EuclideanSpace ℝ (Fin 2)} {m c : ℝ → ℝ} {I : Set ℝ}
    (h : IsTwoBodyStateSol2D P r v m c n I) :
    IsPerturbedKeplerSol P.mu r v (planarThrustAccel P m c n) I := fun t ht ↦ by
  obtain ⟨hr, _, hdr, hdv, _⟩ := h t ht
  rw [planarThrustAccel_def]
  rw [div_mul_eq_mul_div] at hdv
  exact ⟨hr, hdr, hdv⟩

private noncomputable abbrev unitVec2D (φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos φ, Real.sin φ]

private lemma norm_unitVec2D (φ : ℝ) : ‖unitVec2D φ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [Real.cos_sq_add_sin_sq]

private lemma hasDerivAt_euclidean2_iff {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {f' : EuclideanSpace ℝ (Fin 2)} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i, HasDerivAt (fun s ↦ f s i) (f' i) t :=
  ⟨fun hf i ↦ (PiLp.hasFDerivAt_apply 2 (f t) i).comp_hasDerivAt t hf, fun h ↦ by
    convert (PiLp.hasFDerivAt_toLp 2 (WithLp.ofLp (f t))).comp_hasDerivAt t
      (hasDerivAt_pi.mpr h) <;> rfl⟩

private lemma hasDerivAt_unitVec2D {φ : ℝ → ℝ} {φ' t : ℝ} (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun s ↦ unitVec2D (φ s)) (φ' • rot90 (unitVec2D (φ t))) t := by
  rw [hasDerivAt_euclidean2_iff]; intro i; fin_cases i
  · have hc : HasDerivAt (fun s ↦ Real.cos (φ s)) (φ' * -Real.sin (φ t)) t :=
      ((Real.hasDerivAt_cos (φ t)).comp t hφ).congr_deriv (mul_comm _ _)
    simpa [rot90_apply_zero] using hc
  · have hs : HasDerivAt (fun s ↦ Real.sin (φ s)) (φ' * Real.cos (φ t)) t :=
      ((Real.hasDerivAt_sin (φ t)).comp t hφ).congr_deriv (mul_comm _ _)
    simpa [rot90_apply_one] using hs

private lemma inner_unitVec2D_add (a b : ℝ) :
    ⟪unitVec2D a, unitVec2D (a + b)⟫_ℝ = Real.cos b := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.cos_add, Real.sin_add]
  linear_combination Real.cos b * Real.cos_sq_add_sin_sq a

private lemma inner_unitVec2D_rot90_add (a b : ℝ) :
    ⟪unitVec2D a, rot90 (unitVec2D (a + b))⟫_ℝ = -Real.sin b := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, rot90_apply_zero, rot90_apply_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.sin_add, Real.cos_add]
  linear_combination -Real.sin b * Real.sin_sq_add_cos_sq a

private lemma inner_r_pv_of_angles {r pv : ℝ → EuclideanSpace ℝ (Fin 2)} {α β : ℝ → ℝ} {I : Set ℝ}
    (hα : IsPolarAngleOn r α I) (hβ : IsThrustAngleOn pv α β I) {t : ℝ} (ht : t ∈ I)
    (hr : r t ≠ 0) (hpv : pv t ≠ 0) :
    ⟪r t, pv t⟫_ℝ = ‖r t‖ * ‖pv t‖ * Real.cos (β t) := by
  have hr_eq : r t = ‖r t‖ • unitVec2D (α t) := by
    change r t = ‖r t‖ • !₂[Real.cos (α t), Real.sin (α t)]
    rw [← hα t ht, smul_inv_smul₀ (norm_ne_zero_iff.mpr hr)]
  have hpv_eq : pv t = ‖pv t‖ • unitVec2D (α t + β t) := by
    change pv t = ‖pv t‖ • !₂[Real.cos (α t + β t), Real.sin (α t + β t)]
    rw [← hβ t ht, smul_inv_smul₀ (norm_ne_zero_iff.mpr hpv)]
  calc ⟪r t, pv t⟫_ℝ
      = ⟪‖r t‖ • unitVec2D (α t), ‖pv t‖ • unitVec2D (α t + β t)⟫_ℝ := by
          conv_lhs => rw [hr_eq, hpv_eq]
    _ = ‖r t‖ * ‖pv t‖ * ⟪unitVec2D (α t), unitVec2D (α t + β t)⟫_ℝ := by
          rw [real_inner_smul_left, real_inner_smul_right]; ring
    _ = ‖r t‖ * ‖pv t‖ * Real.cos (β t) := by rw [inner_unitVec2D_add]

end PlanarAngles

/-! ### Lemma 3 and Corollary 1 -/

section Lemma3AndCorollary1

variable {P : SpacecraftParams} {r v n pr pv : ℝ → EuclideanSpace ℝ (Fin 2)}
  {m c pm α β : ℝ → ℝ} {I : Set ℝ}

/-- **Lemma 3 (intermediate costate frame identities)**: along a planar singular extremal on `I`
with polar angle `α` and thrust angle `β`, differentiating `pv(s) = ‖pv s‖ • u(α s + β s)` yields
`pr t = -(‖pv t‖ * (α' + β')) • rot90 !₂[cos(α t + β t), sin(α t + β t)]`,
`‖pr t‖ = ‖pv t‖ * |α' + β'|`, and `⟪r t, pr t⟫_ℝ = ‖r t‖ * ‖pv t‖ * (α' + β') * sin(β t)`. -/
theorem lemma3_costate_pr_eq
    (h : IsSingularExtremal2DOn P r v m c n pr pv pm I)
    (hα : IsPolarAngleOn r α I) (hβ : IsThrustAngleOn pv α β I)
    {t : ℝ} (ht : t ∈ I) {α' β' : ℝ} (hα' : HasDerivAt α α' t) (hβ' : HasDerivAt β β' t) :
    pr t = -(‖pv t‖ * (α' + β')) • rot90 !₂[Real.cos (α t + β t), Real.sin (α t + β t)] ∧
      ‖pr t‖ = ‖pv t‖ * |α' + β'| ∧
      ⟪r t, pr t⟫_ℝ = ‖r t‖ * ‖pv t‖ * (α' + β') * Real.sin (β t) := by
  have hr_ne : r t ≠ 0 := (h.2.2.1 t ht).1
  have hpv_eq : ∀ s ∈ I, pv s = ‖pv s‖ • unitVec2D (α s + β s) := fun s hs ↦ by
    change pv s = ‖pv s‖ • !₂[Real.cos (α s + β s), Real.sin (α s + β s)]
    rw [← hβ s hs, smul_inv_smul₀ (norm_ne_zero_iff.mpr (h.pv_ne_zero hs))]
  have hunit_der : HasDerivAt (fun s ↦ unitVec2D (α s + β s))
      ((α' + β') • rot90 (unitVec2D (α t + β t))) t :=
    hasDerivAt_unitVec2D (hα'.add hβ')
  have hprod_der : HasDerivAt (fun s ↦ ‖pv s‖ • unitVec2D (α s + β s))
      ((‖pv t‖ * (α' + β')) • rot90 (unitVec2D (α t + β t))) t :=
    ((h.hasDerivAt_norm_pv ht).smul hunit_der).congr_deriv (by simp [smul_smul])
  have hd1 : HasDerivWithinAt pv (-pr t) I t := (h.2.2.2.1 t ht).2.1.hasDerivWithinAt
  have hd2 : HasDerivWithinAt pv
      ((‖pv t‖ * (α' + β')) • rot90 (unitVec2D (α t + β t))) I t :=
    hprod_der.hasDerivWithinAt.congr hpv_eq (hpv_eq t ht)
  have heq_neg : -pr t = (‖pv t‖ * (α' + β')) • rot90 (unitVec2D (α t + β t)) :=
    (uniqueDiffOn_of_ordConnected_nontrivial h.1 h.2.1 t ht).eq_deriv I hd1 hd2
  have hpr : pr t =
      -(‖pv t‖ * (α' + β')) • rot90 !₂[Real.cos (α t + β t), Real.sin (α t + β t)] := by
    simpa only [neg_neg, neg_smul] using congrArg Neg.neg heq_neg
  have hnorm_pr : ‖pr t‖ = ‖pv t‖ * |α' + β'| := by
    rw [hpr, norm_smul, norm_rot90, norm_unitVec2D, mul_one, Real.norm_eq_abs, abs_neg,
      abs_mul, abs_of_nonneg (norm_nonneg _)]
  have hr_eq : r t = ‖r t‖ • unitVec2D (α t) := by
    change r t = ‖r t‖ • !₂[Real.cos (α t), Real.sin (α t)]
    rw [← hα t ht, smul_inv_smul₀ (norm_ne_zero_iff.mpr hr_ne)]
  have hinner_r_pr : ⟪r t, pr t⟫_ℝ = ‖r t‖ * ‖pv t‖ * (α' + β') * Real.sin (β t) := by
    calc ⟪r t, pr t⟫_ℝ
        = ⟪‖r t‖ • unitVec2D (α t),
            -(‖pv t‖ * (α' + β')) • rot90 (unitVec2D (α t + β t))⟫_ℝ := by
          conv_lhs => rw [hr_eq, hpr]; rfl
      _ = -(‖r t‖ * (‖pv t‖ * (α' + β'))) *
            ⟪unitVec2D (α t), rot90 (unitVec2D (α t + β t))⟫_ℝ := by
          rw [real_inner_smul_left, real_inner_smul_right]; ring
      _ = -(‖r t‖ * ‖pv t‖ * (α' + β')) * (-Real.sin (β t)) := by
          rw [inner_unitVec2D_rot90_add]; ring
      _ = ‖r t‖ * ‖pv t‖ * (α' + β') * Real.sin (β t) := by ring
  exact ⟨hpr, hnorm_pr, hinner_r_pr⟩

/-- **Lemma 3 (`\label{lemma3}`, Eq. (58))**: along a planar singular extremal on `I` with polar
angle `α` and thrust angle `β`,
`-‖r t‖ ^ 3 * (α' + β') ^ 2 + P.mu * (1 - 3 * cos^2 (β t)) = 0`. -/
theorem lemma3_singular_arc_rate_sq
    (h : IsSingularExtremal2DOn P r v m c n pr pv pm I)
    (hα : IsPolarAngleOn r α I) (hβ : IsThrustAngleOn pv α β I)
    {t : ℝ} (ht : t ∈ I) {α' β' : ℝ} (hα' : HasDerivAt α α' t) (hβ' : HasDerivAt β β' t) :
    -‖r t‖ ^ 3 * (α' + β') ^ 2 + P.mu * (1 - 3 * (Real.cos (β t)) ^ 2) = 0 := by
  have hr_ne : r t ≠ 0 := (h.2.2.1 t ht).1
  have hpv_ne : pv t ≠ 0 := h.pv_ne_zero ht
  have hrn_ne : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr hr_ne
  have hpvn_ne : ‖pv t‖ ≠ 0 := norm_ne_zero_iff.mpr hpv_ne
  obtain ⟨_, hnorm_pr, _⟩ := lemma3_costate_pr_eq h hα hβ ht hα' hβ'
  have hrpv : ⟪r t, pv t⟫_ℝ = ‖r t‖ * ‖pv t‖ * Real.cos (β t) :=
    inner_r_pv_of_angles hα hβ ht hr_ne hpv_ne
  have hdot_zero : HasDerivWithinAt (fun s ↦ ⟪pv s, pr s⟫_ℝ) 0 I t :=
    (hasDerivWithinAt_const t I (0 : ℝ)).congr (fun s hs ↦ h.inner_pv_pr_eq_zero hs)
      (h.inner_pv_pr_eq_zero ht)
  have hdot_prod : HasDerivWithinAt (fun s ↦ ⟪pv s, pr s⟫_ℝ)
      (⟪-pr t, pr t⟫_ℝ +
        ⟪pv t, -(3 * P.mu / ‖r t‖ ^ 5 * ⟪r t, pv t⟫_ℝ) • r t +
          (P.mu / ‖r t‖ ^ 3) • pv t⟫_ℝ) I t :=
    (((h.2.2.2.1 t ht).2.1.inner ℝ (h.2.2.2.1 t ht).1).congr_deriv (add_comm _ _)).hasDerivWithinAt
  have hd1 : ⟪-pr t, pr t⟫_ℝ +
      ⟪pv t, -(3 * P.mu / ‖r t‖ ^ 5 * ⟪r t, pv t⟫_ℝ) • r t +
        (P.mu / ‖r t‖ ^ 3) • pv t⟫_ℝ = 0 :=
    (uniqueDiffOn_of_ordConnected_nontrivial h.1 h.2.1 t ht).eq_deriv I hdot_prod hdot_zero
  rw [inner_neg_left, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (r t) (pv t)] at hd1
  have hpr_sq : ‖pr t‖ ^ 2 = ‖pv t‖ ^ 2 * (α' + β') ^ 2 := by
    rw [hnorm_pr, mul_pow, sq_abs]
  rw [hpr_sq, hrpv] at hd1
  have hscaled : ‖pv t‖ ^ 2 *
      (-(α' + β') ^ 2 - 3 * P.mu / ‖r t‖ ^ 3 * (Real.cos (β t)) ^ 2 + P.mu / ‖r t‖ ^ 3) = 0 := by
    have hmul : -(‖pv t‖ ^ 2 * (α' + β') ^ 2) +
        (-(3 * P.mu / ‖r t‖ ^ 5 * (‖r t‖ * ‖pv t‖ * Real.cos (β t))) *
            (‖r t‖ * ‖pv t‖ * Real.cos (β t)) +
          P.mu / ‖r t‖ ^ 3 * ‖pv t‖ ^ 2) =
        ‖pv t‖ ^ 2 *
          (-(α' + β') ^ 2 - 3 * P.mu / ‖r t‖ ^ 3 * (Real.cos (β t)) ^ 2 + P.mu / ‖r t‖ ^ 3) := by
      field_simp [hrn_ne]; ring
    rwa [hmul] at hd1
  have hquot : -(α' + β') ^ 2 - 3 * P.mu / ‖r t‖ ^ 3 * (Real.cos (β t)) ^ 2 +
      P.mu / ‖r t‖ ^ 3 = 0 :=
    (mul_eq_zero.mp hscaled).resolve_left (pow_ne_zero 2 hpvn_ne)
  calc -‖r t‖ ^ 3 * (α' + β') ^ 2 + P.mu * (1 - 3 * (Real.cos (β t)) ^ 2)
      = ‖r t‖ ^ 3 * (-(α' + β') ^ 2 - 3 * P.mu / ‖r t‖ ^ 3 * (Real.cos (β t)) ^ 2 +
          P.mu / ‖r t‖ ^ 3) := by field_simp [hrn_ne]; ring
    _ = ‖r t‖ ^ 3 * 0 := by rw [hquot]
    _ = 0 := mul_zero _

/-- **Corollary 1 (`\label{corollary1}`, Eq. (120))**: along a planar singular extremal on `I`,
`0 ≤ 1 - 3 * cos^2 (β t)` (and hence `β t` lies in `betaDomain1 k ∪ betaDomain2 k` for some
`k : ℤ`). -/
theorem corollary1_one_sub_three_cos_sq_nonneg
    (h : IsSingularExtremal2DOn P r v m c n pr pv pm I)
    (hα : IsPolarAngleOn r α I) (hβ : IsThrustAngleOn pv α β I)
    {t : ℝ} (ht : t ∈ I) {α' β' : ℝ} (hα' : HasDerivAt α α' t) (hβ' : HasDerivAt β β' t) :
    0 ≤ 1 - 3 * (Real.cos (β t)) ^ 2 ∧ ∃ k : ℤ, β t ∈ betaDomain1 k ∪ betaDomain2 k := by
  have hrate := lemma3_singular_arc_rate_sq h hα hβ ht hα' hβ'
  have hnonneg : 0 ≤ 1 - 3 * (Real.cos (β t)) ^ 2 := by
    have hprod : 0 ≤ P.mu * (1 - 3 * (Real.cos (β t)) ^ 2) := by
      have h1 : P.mu * (1 - 3 * (Real.cos (β t)) ^ 2) = ‖r t‖ ^ 3 * (α' + β') ^ 2 := by linarith
      rw [h1]; positivity
    exact nonneg_of_mul_nonneg_right hprod P.mu_pos
  exact ⟨hnonneg, (one_sub_three_cos_sq_nonneg_iff_exists_int (β t)).mp hnonneg⟩

end Lemma3AndCorollary1

/-! ### Theorem 1: Algebraic Singular-Arc Surface -/

section Theorem1

variable {P : SpacecraftParams} {r v n pr pv : ℝ → EuclideanSpace ℝ (Fin 2)}
  {m c pm α β θ : ℝ → ℝ} {I : Set ℝ}

/-- **Third-order singular-arc condition (`D_3 = 0`, Eq. (159))**: differentiating Lemma 3 along `I`
yields
`-2 ‖r t‖^3 ⟪pr t, pr_dot⟫ - 3 ‖r t‖ ‖pr t‖^2 ⟪r t, v t⟫`
`+ 6 μ ‖pv t‖^2 cos(β t) sin(β t) β' = 0`. -/
theorem singular_arc_third_order_costate_eq
    (h : IsSingularExtremal2DOn P r v m c n pr pv pm I)
    (hα : IsPolarAngleOn r α I) (hβ : IsThrustAngleOn pv α β I)
    (hα_diff : ∀ s ∈ I, ∃ αs', HasDerivAt α αs' s)
    (hβ_diff : ∀ s ∈ I, ∃ βs', HasDerivAt β βs' s)
    {t : ℝ} (ht : t ∈ I) {β' : ℝ} (hβ' : HasDerivAt β β' t) :
    -2 * ‖r t‖ ^ 3 *
        ⟪pr t, -(3 * P.mu / ‖r t‖ ^ 5 * ⟪r t, pv t⟫_ℝ) • r t +
          (P.mu / ‖r t‖ ^ 3) • pv t⟫_ℝ -
      3 * ‖r t‖ * ‖pr t‖ ^ 2 * ⟪r t, v t⟫_ℝ +
      6 * P.mu * ‖pv t‖ ^ 2 * Real.cos (β t) * Real.sin (β t) * β' = 0 := by
  have hr_ne : r t ≠ 0 := (h.2.2.1 t ht).1
  have hrn_ne : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr hr_ne
  let F : ℝ → ℝ := fun s ↦
    -‖r s‖ ^ 3 * ‖pr s‖ ^ 2 + P.mu * ‖pv s‖ ^ 2 * (1 - 3 * (Real.cos (β s)) ^ 2)
  have hF_zero : ∀ s ∈ I, F s = 0 := fun s hs ↦ by
    obtain ⟨αs', hαs'⟩ := hα_diff s hs
    obtain ⟨βs', hβs'⟩ := hβ_diff s hs
    obtain ⟨_, hnorm_pr_s, _⟩ := lemma3_costate_pr_eq h hα hβ hs hαs' hβs'
    have hrate_s := lemma3_singular_arc_rate_sq h hα hβ hs hαs' hβs'
    have hpr_sq_s : ‖pr s‖ ^ 2 = ‖pv s‖ ^ 2 * (αs' + βs') ^ 2 := by
      rw [hnorm_pr_s, mul_pow, sq_abs]
    dsimp only [F]; rw [hpr_sq_s]
    calc -‖r s‖ ^ 3 * (‖pv s‖ ^ 2 * (αs' + βs') ^ 2) +
          P.mu * ‖pv s‖ ^ 2 * (1 - 3 * (Real.cos (β s)) ^ 2)
        = ‖pv s‖ ^ 2 * (-‖r s‖ ^ 3 * (αs' + βs') ^ 2 +
            P.mu * (1 - 3 * (Real.cos (β s)) ^ 2)) := by ring
      _ = ‖pv s‖ ^ 2 * 0 := by rw [hrate_s]
      _ = 0 := mul_zero _
  have hd_r3 : HasDerivAt (fun s ↦ ‖r s‖ ^ 3) (3 * ‖r t‖ * ⟪r t, v t⟫_ℝ) t := by
    have hnr := hasDerivAt_norm_of_ne_zero (h.2.2.1 t ht).2.2.1 hr_ne
    refine (hnr.pow 3).congr_deriv ?_
    norm_num
    field_simp [hrn_ne]
  have hd_pr2 : HasDerivAt (fun s ↦ ‖pr s‖ ^ 2)
      (2 * ⟪pr t, -(3 * P.mu / ‖r t‖ ^ 5 * ⟪r t, pv t⟫_ℝ) • r t +
        (P.mu / ‖r t‖ ^ 3) • pv t⟫_ℝ) t :=
    (h.2.2.2.1 t ht).1.norm_sq
  have hd_pv2 : HasDerivAt (fun s ↦ ‖pv s‖ ^ 2) 0 t := by
    have h1 := (h.2.2.2.1 t ht).2.1.norm_sq
    rwa [inner_neg_right, h.inner_pv_pr_eq_zero ht, neg_zero, mul_zero] at h1
  have hd_trig : HasDerivAt (fun s ↦ 1 - 3 * (Real.cos (β s)) ^ 2)
      (6 * Real.cos (β t) * Real.sin (β t) * β') t := by
    have hc : HasDerivAt (fun s ↦ Real.cos (β s)) (-Real.sin (β t) * β') t :=
      (Real.hasDerivAt_cos (β t)).comp t hβ'
    refine (((hc.pow 2).const_mul 3).const_sub (1 : ℝ)).congr_deriv ?_; ring
  have hd_F : HasDerivAt F
      (-2 * ‖r t‖ ^ 3 *
          ⟪pr t, -(3 * P.mu / ‖r t‖ ^ 5 * ⟪r t, pv t⟫_ℝ) • r t + (P.mu / ‖r t‖ ^ 3) • pv t⟫_ℝ -
        3 * ‖r t‖ * ‖pr t‖ ^ 2 * ⟪r t, v t⟫_ℝ +
        6 * P.mu * ‖pv t‖ ^ 2 * Real.cos (β t) * Real.sin (β t) * β') t := by
    refine (((hd_r3.neg.mul hd_pr2).add ((hd_pv2.const_mul P.mu).mul hd_trig))).congr_deriv ?_
    simp only [Pi.neg_apply]; ring
  have hd_zero : HasDerivWithinAt F 0 I t :=
    (hasDerivWithinAt_const t I (0 : ℝ)).congr hF_zero (hF_zero t ht)
  exact (uniqueDiffOn_of_ordConnected_nontrivial h.1 h.2.1 t ht).eq_deriv I
    hd_F.hasDerivWithinAt hd_zero

/-- **Signed thrust-angle rate equation (Eqs. (218), (230), (235))**: at an interior point
`I ∈ 𝓝 t` of a planar singular extremal with positive angular momentum
`0 < specificAngMom (r t) (v t)` and true anomaly `θ`, `α' = √(μ / ‖r‖^3 * (1 + e cos θ))`,
`⟪r, v⟫ = e sin θ √(μ ‖r‖ / (1 + e cos θ))`, and
`β' = √(μ / ‖r‖^3 * (1 + e cos θ)) * (-1 + sRed * √((1 - 3 cos^2 β) / (1 + e cos θ)))` for
`sRed ∈ {-1, 1}`. -/
theorem singular_arc_beta_deriv_signed
    (h : IsSingularExtremal2DOn P r v m c n pr pv pm I)
    (hα : IsPolarAngleOn r α I) (hβ : IsThrustAngleOn pv α β I)
    (hθ : IsTrueAnomalyOn P.mu r v θ I)
    {t : ℝ} (ht_mem : I ∈ 𝓝 t) {α' β' : ℝ} (hα' : HasDerivAt α α' t) (hβ' : HasDerivAt β β' t)
    (hh : 0 < specificAngMom (r t) (v t)) :
    let e := eccentricity P.mu (r t) (v t)
    0 < 1 + e * Real.cos (θ t) ∧
      α' = Real.sqrt (P.mu / ‖r t‖ ^ 3 * (1 + e * Real.cos (θ t))) ∧
      ⟪r t, v t⟫_ℝ = e * Real.sin (θ t) *
        Real.sqrt (P.mu * ‖r t‖ / (1 + e * Real.cos (θ t))) ∧
      ∃ sRed ∈ ({-1, 1} : Set ℝ),
        α' + β' = sRed * Real.sqrt (P.mu / ‖r t‖ ^ 3 * (1 - 3 * (Real.cos (β t)) ^ 2)) ∧
        β' = Real.sqrt (P.mu / ‖r t‖ ^ 3 * (1 + e * Real.cos (θ t))) *
          (-1 + sRed * Real.sqrt ((1 - 3 * (Real.cos (β t)) ^ 2) /
            (1 + e * Real.cos (θ t)))) := by
  intro e
  have ht : t ∈ I := mem_of_mem_nhds ht_mem
  have hr_ne : r t ≠ 0 := (h.2.2.1 t ht).1
  have hrn_pos : 0 < ‖r t‖ := norm_pos_iff.mpr hr_ne
  have hrn_ne : ‖r t‖ ≠ 0 := hrn_pos.ne'
  obtain ⟨hcos_e, hsin_e⟩ := hθ t ht
  have h1c_eq : 1 + e * Real.cos (θ t) = specificAngMom (r t) (v t) ^ 2 / (P.mu * ‖r t‖) := by
    rw [← hcos_e, one_add_eccentricityCos_eq P.mu_ne_zero hr_ne]
  have h1c_pos : 0 < 1 + e * Real.cos (θ t) := by
    rw [h1c_eq]; exact div_pos (sq_pos_of_pos hh) (mul_pos P.mu_pos hrn_pos)
  have h1c_nn : 0 ≤ 1 + e * Real.cos (θ t) := h1c_pos.le
  have hmu_r_nn : 0 ≤ P.mu * ‖r t‖ := mul_nonneg P.mu_pos.le hrn_pos.le
  have hmu_r3_nn : 0 ≤ P.mu / ‖r t‖ ^ 3 := div_nonneg P.mu_pos.le (pow_nonneg hrn_pos.le 3)
  have hh_sqrt : specificAngMom (r t) (v t) =
      Real.sqrt (P.mu * ‖r t‖ * (1 + e * Real.cos (θ t))) := by
    rw [← hcos_e]; exact specificAngMom_eq_sqrt P.mu_pos hh hr_ne
  have hα'_ang : α' = specificAngMom (r t) (v t) / ‖r t‖ ^ 2 := by
    have hd := (hasDerivAt_polar_angle (h.2.2.1 t ht).2.2.1 hr_ne hα'
      (Filter.eventually_of_mem ht_mem fun s hs ↦ hα s hs)).1
    rw [specificAngMom_def]; exact hd
  have hα'_sqrt : α' = Real.sqrt (P.mu / ‖r t‖ ^ 3 * (1 + e * Real.cos (θ t))) := by
    have hnum_nn : 0 ≤ P.mu * ‖r t‖ * (1 + e * Real.cos (θ t)) := mul_nonneg hmu_r_nn h1c_nn
    rw [hα'_ang, hh_sqrt, ← Real.sqrt_sq (sq_nonneg ‖r t‖), ← Real.sqrt_div hnum_nn]
    congr 1; field_simp [hrn_ne]
  have hrv : ⟪r t, v t⟫_ℝ = e * Real.sin (θ t) *
      Real.sqrt (P.mu * ‖r t‖ / (1 + e * Real.cos (θ t))) := by
    have hvr := radial_velocity_eq P.mu_ne_zero hr_ne hh.ne'
    rw [hsin_e] at hvr
    have h1 : ⟪r t, v t⟫_ℝ =
        (P.mu * ‖r t‖ / specificAngMom (r t) (v t)) * (e * Real.sin (θ t)) := by
      have h2 := congrArg (fun x ↦ ‖r t‖ * x) hvr
      rw [mul_div_cancel₀ _ hrn_ne] at h2
      rw [h2]; ring
    rw [h1, hh_sqrt, Real.sqrt_div hmu_r_nn, div_mul_eq_mul_div,
      Real.sqrt_mul hmu_r_nn (1 + e * Real.cos (θ t))]
    have hne1 : Real.sqrt (1 + e * Real.cos (θ t)) ≠ 0 := (Real.sqrt_pos.mpr h1c_pos).ne'
    have hne_mr : Real.sqrt (P.mu * ‖r t‖) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos P.mu_pos hrn_pos)).ne'
    nth_rw 1 [← Real.sq_sqrt hmu_r_nn]
    field_simp [hne1, hne_mr]
  have hrate := lemma3_singular_arc_rate_sq h hα hβ ht hα' hβ'
  have hsq_ab : (α' + β') ^ 2 = P.mu / ‖r t‖ ^ 3 * (1 - 3 * (Real.cos (β t)) ^ 2) := by
    have h1 : ‖r t‖ ^ 3 * (α' + β') ^ 2 = P.mu * (1 - 3 * (Real.cos (β t)) ^ 2) := by linarith
    calc (α' + β') ^ 2 = (‖r t‖ ^ 3 * (α' + β') ^ 2) / ‖r t‖ ^ 3 := by field_simp [hrn_ne]
      _ = P.mu * (1 - 3 * (Real.cos (β t)) ^ 2) / ‖r t‖ ^ 3 := by rw [h1]
      _ = P.mu / ‖r t‖ ^ 3 * (1 - 3 * (Real.cos (β t)) ^ 2) := by ring
  let R : ℝ := Real.sqrt (P.mu / ‖r t‖ ^ 3 * (1 - 3 * (Real.cos (β t)) ^ 2))
  have hR_sq : R ^ 2 = (α' + β') ^ 2 := by
    rw [hsq_ab]; exact Real.sq_sqrt (hsq_ab ▸ sq_nonneg (α' + β'))
  have hab_cases : α' + β' = R ∨ α' + β' = -R := sq_eq_sq_iff_eq_or_eq_neg.mp hR_sq.symm
  let sRed : ℝ := if 0 ≤ α' + β' then 1 else -1
  have hsRed_mem : sRed ∈ ({-1, 1} : Set ℝ) := by
    dsimp only [sRed]; split_ifs <;> simp
  have hab_eq : α' + β' = sRed * R := by
    dsimp only [sRed]; split_ifs with hnn
    · rcases hab_cases with hpos | hneg
      · rw [one_mul]; exact hpos
      · have hR0 : R = 0 := by linarith [Real.sqrt_nonneg (P.mu / ‖r t‖ ^ 3 *
          (1 - 3 * (Real.cos (β t)) ^ 2))]
        linarith
    · rcases hab_cases with hpos | hneg
      · exfalso; exact hnn (hpos ▸ Real.sqrt_nonneg _)
      · linarith
  have hR_factor : R = Real.sqrt (P.mu / ‖r t‖ ^ 3 * (1 + e * Real.cos (θ t))) *
      Real.sqrt ((1 - 3 * (Real.cos (β t)) ^ 2) / (1 + e * Real.cos (θ t))) := by
    dsimp only [R]
    rw [← Real.sqrt_mul (mul_nonneg hmu_r3_nn h1c_nn)]
    congr 1; field_simp [h1c_pos.ne']
  have hβ'_eq : β' = Real.sqrt (P.mu / ‖r t‖ ^ 3 * (1 + e * Real.cos (θ t))) *
      (-1 + sRed * Real.sqrt ((1 - 3 * (Real.cos (β t)) ^ 2) / (1 + e * Real.cos (θ t)))) := by
    calc β' = (α' + β') - α' := by ring
      _ = sRed * R - Real.sqrt (P.mu / ‖r t‖ ^ 3 * (1 + e * Real.cos (θ t))) := by
          rw [hab_eq, hα'_sqrt]
      _ = _ := by rw [hR_factor]; ring
  exact ⟨h1c_pos, hα'_sqrt, hrv, sRed, hsRed_mem, hab_eq, hβ'_eq⟩

/-- **Theorem 1 (`\label{theorem1}`, Eq. (7))**: at an interior point `I ∈ 𝓝 t` of a planar singular
extremal with positive angular momentum `0 < specificAngMom (r t) (v t)`, polar angle `α`, thrust
angle `β`, and true anomaly `θ`, the tuple `(e, θ t, β t)` lies on the closed-form algebraic
singular-arc surface `psiGeneral sRed sBlue e (θ t) (β t) = 0` for signs `sRed, sBlue ∈ {-1, 1}`. -/
theorem theorem1_singular_arc_algebraic_surface
    (h : IsSingularExtremal2DOn P r v m c n pr pv pm I)
    (hα : IsPolarAngleOn r α I) (hβ : IsThrustAngleOn pv α β I)
    (hθ : IsTrueAnomalyOn P.mu r v θ I)
    (hα_diff : ∀ s ∈ I, ∃ αs', HasDerivAt α αs' s)
    (hβ_diff : ∀ s ∈ I, ∃ βs', HasDerivAt β βs' s)
    {t : ℝ} (ht_mem : I ∈ 𝓝 t) {α' β' : ℝ} (hα' : HasDerivAt α α' t) (hβ' : HasDerivAt β β' t)
    (hh : 0 < specificAngMom (r t) (v t)) :
    ∃ sRed sBlue : ℝ, sRed ∈ ({-1, 1} : Set ℝ) ∧ sBlue ∈ ({-1, 1} : Set ℝ) ∧
      psiGeneral sRed sBlue (eccentricity P.mu (r t) (v t)) (θ t) (β t) = 0 := by
  have ht : t ∈ I := mem_of_mem_nhds ht_mem
  have hr_ne : r t ≠ 0 := (h.2.2.1 t ht).1
  have hrn_pos : 0 < ‖r t‖ := norm_pos_iff.mpr hr_ne
  have hpv_ne : pv t ≠ 0 := h.pv_ne_zero ht
  have hrn_ne : ‖r t‖ ≠ 0 := hrn_pos.ne'
  have hpvn_ne : ‖pv t‖ ≠ 0 := norm_ne_zero_iff.mpr hpv_ne
  obtain ⟨_, hnorm_pr, hinner_r_pr⟩ := lemma3_costate_pr_eq h hα hβ ht hα' hβ'
  have hrpv : ⟪r t, pv t⟫_ℝ = ‖r t‖ * ‖pv t‖ * Real.cos (β t) :=
    inner_r_pv_of_angles hα hβ ht hr_ne hpv_ne
  have hD3 := singular_arc_third_order_costate_eq h hα hβ hα_diff hβ_diff ht hβ'
  have hpr_prdot :
      ⟪pr t, -(3 * P.mu / ‖r t‖ ^ 5 * ⟪r t, pv t⟫_ℝ) • r t + (P.mu / ‖r t‖ ^ 3) • pv t⟫_ℝ =
        -(3 * P.mu / ‖r t‖ ^ 3) * ‖pv t‖ ^ 2 * Real.cos (β t) * Real.sin (β t) * (α' + β') := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (pv t) (pr t), h.inner_pv_pr_eq_zero ht, mul_zero, add_zero,
      real_inner_comm (r t) (pr t), hrpv, hinner_r_pr]
    field_simp [hrn_ne]
  have hpr_sq : ‖pr t‖ ^ 2 = ‖pv t‖ ^ 2 * (α' + β') ^ 2 := by
    rw [hnorm_pr, mul_pow, sq_abs]
  rw [hpr_prdot, hpr_sq] at hD3
  have hD3_red : 2 * P.mu * Real.cos (β t) * Real.sin (β t) * (α' + β') -
      ‖r t‖ * (α' + β') ^ 2 * ⟪r t, v t⟫_ℝ +
      2 * P.mu * Real.cos (β t) * Real.sin (β t) * β' = 0 := by
    have hfac : -2 * ‖r t‖ ^ 3 *
          (-(3 * P.mu / ‖r t‖ ^ 3) * ‖pv t‖ ^ 2 * Real.cos (β t) * Real.sin (β t) * (α' + β')) -
        3 * ‖r t‖ * (‖pv t‖ ^ 2 * (α' + β') ^ 2) * ⟪r t, v t⟫_ℝ +
        6 * P.mu * ‖pv t‖ ^ 2 * Real.cos (β t) * Real.sin (β t) * β' =
        (3 * ‖pv t‖ ^ 2) * (2 * P.mu * Real.cos (β t) * Real.sin (β t) * (α' + β') -
          ‖r t‖ * (α' + β') ^ 2 * ⟪r t, v t⟫_ℝ +
          2 * P.mu * Real.cos (β t) * Real.sin (β t) * β') := by
      field_simp [hrn_ne]; ring
    rw [hfac] at hD3
    exact (mul_eq_zero.mp hD3).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hpvn_ne))
  set e := eccentricity P.mu (r t) (v t)
  obtain ⟨h1c_pos, _, hrv, sRed, hsRed_mem, hab_eq, hβ'_eq⟩ :=
    singular_arc_beta_deriv_signed h hα hβ hθ ht_mem hα' hβ' hh
  have h1c_nn : 0 ≤ 1 + e * Real.cos (θ t) := h1c_pos.le
  have hmu_r3_nn : 0 ≤ P.mu / ‖r t‖ ^ 3 := div_nonneg P.mu_pos.le (pow_nonneg hrn_pos.le 3)
  have hrate := lemma3_singular_arc_rate_sq h hα hβ ht hα' hβ'
  have hsq_ab : (α' + β') ^ 2 = P.mu / ‖r t‖ ^ 3 * (1 - 3 * (Real.cos (β t)) ^ 2) := by
    have h1 : ‖r t‖ ^ 3 * (α' + β') ^ 2 = P.mu * (1 - 3 * (Real.cos (β t)) ^ 2) := by linarith
    calc (α' + β') ^ 2 = (‖r t‖ ^ 3 * (α' + β') ^ 2) / ‖r t‖ ^ 3 := by field_simp [hrn_ne]
      _ = P.mu * (1 - 3 * (Real.cos (β t)) ^ 2) / ‖r t‖ ^ 3 := by rw [h1]
      _ = P.mu / ‖r t‖ ^ 3 * (1 - 3 * (Real.cos (β t)) ^ 2) := by ring
  let A0 : ℝ := Real.sqrt (P.mu / ‖r t‖ ^ 3 * (1 + e * Real.cos (θ t)))
  let Q0 : ℝ := Real.sqrt ((1 - 3 * (Real.cos (β t)) ^ 2) / (1 + e * Real.cos (θ t)))
  have hA0_pos : 0 < A0 :=
    Real.sqrt_pos.mpr (mul_pos (div_pos P.mu_pos (pow_pos hrn_pos 3)) h1c_pos)
  have hab_AQ : α' + β' = sRed * (A0 * Q0) := by
    rw [hab_eq]; dsimp only [A0, Q0]
    rw [← Real.sqrt_mul (mul_nonneg hmu_r3_nn h1c_nn)]
    congr 2
    calc P.mu / ‖r t‖ ^ 3 * (1 - 3 * (Real.cos (β t)) ^ 2)
        = (P.mu / ‖r t‖ ^ 3 * (1 - 3 * (Real.cos (β t)) ^ 2)) * (1 + e * Real.cos (θ t)) /
            (1 + e * Real.cos (θ t)) := (mul_div_cancel_right₀ _ h1c_pos.ne').symm
      _ = P.mu / ‖r t‖ ^ 3 * (1 + e * Real.cos (θ t)) *
            ((1 - 3 * (Real.cos (β t)) ^ 2) / (1 + e * Real.cos (θ t))) := by ring
  have hrv_A0 : ‖r t‖ * (α' + β') ^ 2 * ⟪r t, v t⟫_ℝ =
      P.mu * A0 * ((1 - 3 * (Real.cos (β t)) ^ 2) * (e * Real.sin (θ t) /
        (1 + e * Real.cos (θ t)))) := by
    have hnum_nn : 0 ≤ P.mu * ‖r t‖ / (1 + e * Real.cos (θ t)) :=
      div_nonneg (mul_nonneg P.mu_pos.le hrn_pos.le) h1c_nn
    have hrad_nn : 0 ≤ P.mu / ‖r t‖ ^ 3 * (1 + e * Real.cos (θ t)) := mul_nonneg hmu_r3_nn h1c_nn
    have hrhs_nn : 0 ≤ ‖r t‖ ^ 2 * A0 / (1 + e * Real.cos (θ t)) :=
      div_nonneg (mul_nonneg (sq_nonneg _) hA0_pos.le) h1c_nn
    have hsqrt_rel : Real.sqrt (P.mu * ‖r t‖ / (1 + e * Real.cos (θ t))) =
        ‖r t‖ ^ 2 * A0 / (1 + e * Real.cos (θ t)) := by
      dsimp only [A0]
      rw [← sq_eq_sq₀ (Real.sqrt_nonneg _) hrhs_nn,
        Real.sq_sqrt hnum_nn, div_pow, mul_pow, Real.sq_sqrt hrad_nn]
      field_simp [hrn_ne, h1c_pos.ne']
    rw [hsq_ab, hrv, hsqrt_rel]
    field_simp [hrn_ne, h1c_pos.ne']; ring
  have hscaled_psi : (P.mu * A0) * psiGeneral sRed sRed e (θ t) (β t) = 0 := by
    have h1 := hD3_red
    rw [hrv_A0, hab_AQ, hβ'_eq] at h1
    change 2 * P.mu * Real.cos (β t) * Real.sin (β t) * (sRed * (A0 * Q0)) -
        P.mu * A0 * ((1 - 3 * Real.cos (β t) ^ 2) *
          (e * Real.sin (θ t) / (1 + e * Real.cos (θ t)))) +
        2 * P.mu * Real.cos (β t) * Real.sin (β t) * (A0 * (-1 + sRed * Q0)) = 0 at h1
    rw [psiGeneral_def]
    change P.mu * A0 *
      (2 * Real.cos (β t) * Real.sin (β t) * (-1 + sRed * Q0 + sRed * Q0) -
        (1 - 3 * Real.cos (β t) ^ 2) * (e * Real.sin (θ t) / (1 + e * Real.cos (θ t)))) = 0
    linarith
  exact ⟨sRed, sRed, hsRed_mem, hsRed_mem,
    (mul_eq_zero.mp hscaled_psi).resolve_left (mul_ne_zero P.mu_ne_zero hA0_pos.ne')⟩

/-- **Corollary to Theorem 1 (reduced branches)**: under the hypotheses of Theorem 1,
`(e, θ t, β t)` satisfies at least one of the three reduced branch equations `psiPos`, `psiNeg`,
or `psiOpp`. -/
theorem theorem1_singular_arc_reduced_branches
    (h : IsSingularExtremal2DOn P r v m c n pr pv pm I)
    (hα : IsPolarAngleOn r α I) (hβ : IsThrustAngleOn pv α β I)
    (hθ : IsTrueAnomalyOn P.mu r v θ I)
    (hα_diff : ∀ s ∈ I, ∃ αs', HasDerivAt α αs' s)
    (hβ_diff : ∀ s ∈ I, ∃ βs', HasDerivAt β βs' s)
    {t : ℝ} (ht_mem : I ∈ 𝓝 t) {α' β' : ℝ} (hα' : HasDerivAt α α' t) (hβ' : HasDerivAt β β' t)
    (hh : 0 < specificAngMom (r t) (v t)) :
    let e := eccentricity P.mu (r t) (v t)
    psiPos e (θ t) (β t) = 0 ∨ psiNeg e (θ t) (β t) = 0 ∨ psiOpp e (θ t) (β t) = 0 := by
  obtain ⟨sRed, sBlue, hs1, hs2, hpsi⟩ :=
    theorem1_singular_arc_algebraic_surface h hα hβ hθ hα_diff hβ_diff ht_mem hα' hβ' hh
  rcases psiGeneral_branch_reduction hs1 hs2 (eccentricity P.mu (r t) (v t)) (θ t) (β t) with
    hb | hb | hb
  · exact Or.inl (hb ▸ hpsi)
  · exact Or.inr (Or.inl (hb ▸ hpsi))
  · exact Or.inr (Or.inr (hb ▸ hpsi))

end Theorem1

/-! ### Non-vacuity witness for Lemma 3 and Theorem 1 on circular singular motion -/

section Witness

private lemma norm_circPos2D_surf (t : ℝ) : ‖circPos2D t‖ = 1 := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  change √(‖Real.cos t‖ ^ 2 + ‖Real.sin t‖ ^ 2) = 1; simp [Real.cos_sq_add_sin_sq]

private lemma norm_circVel2D_surf (t : ℝ) : ‖circVel2D t‖ = 1 := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  change √(‖-Real.sin t‖ ^ 2 + ‖Real.cos t‖ ^ 2) = 1; simp [Real.sin_sq_add_cos_sq]

/-- Joint non-vacuity witness for Lemma 3, Corollary 1, and Theorem 1 on the unit circular
singular extremal (`r(t) = [cos t, sin t]ᵀ`, `v(t) = [-sin t, cos t]ᵀ`, `α(t) = t`, `β(t) = π/2`,
`θ(t) = 0`, `e = 0`). -/
theorem theorem1_circular_singular_witness :
    let α : ℝ → ℝ := fun t ↦ t
    let β : ℝ → ℝ := fun _ ↦ Real.pi / 2
    let θ : ℝ → ℝ := fun _ ↦ 0
    IsSingularExtremal2DOn SpacecraftParams.unit circPos2D circVel2D (fun _ ↦ 1) (fun _ ↦ 0)
        circVel2D circPos2D circVel2D (fun _ ↦ 1) (Set.Icc 0 1) ∧
      IsPolarAngleOn circPos2D α (Set.Icc 0 1) ∧
      IsThrustAngleOn circVel2D α β (Set.Icc 0 1) ∧
      IsTrueAnomalyOn SpacecraftParams.unit.mu circPos2D circVel2D θ (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < specificAngMom (circPos2D t) (circVel2D t)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        psiGeneral 1 (-1) (eccentricity SpacecraftParams.unit.mu (circPos2D t) (circVel2D t))
          (θ t) (β t) = 0) := by
  intro α β θ
  have hα : IsPolarAngleOn circPos2D α (Set.Icc 0 1) := fun t _ ↦ by
    rw [norm_circPos2D_surf t, inv_one, one_smul]; rfl
  have hβ : IsThrustAngleOn circVel2D α β (Set.Icc 0 1) := fun t _ ↦ by
    rw [norm_circVel2D_surf t, inv_one, one_smul]
    ext i; fin_cases i
    · change -Real.sin t = Real.cos (t + Real.pi / 2)
      exact (Real.cos_add_pi_div_two t).symm
    · change Real.cos t = Real.sin (t + Real.pi / 2)
      exact (Real.sin_add_pi_div_two t).symm
  have hang : ∀ t, specificAngMom (circPos2D t) (circVel2D t) = 1 := fun t ↦ by
    rw [specificAngMom_def, planarCross_apply]
    change Real.cos t * Real.cos t - Real.sin t * -Real.sin t = 1
    calc Real.cos t * Real.cos t - Real.sin t * -Real.sin t
        = Real.cos t ^ 2 + Real.sin t ^ 2 := by ring
      _ = 1 := Real.cos_sq_add_sin_sq t
  have hevec : ∀ t, eccentricityVec 1 (circPos2D t) (circVel2D t) = 0 := fun t ↦ by
    rw [eccentricityVec_def, hang t, norm_circPos2D_surf t]
    ext i; match i with
    | 0 =>
      rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.neg_apply, rot90_apply_zero,
        PiLp.zero_apply]
      change (1 / 1) * - -(Real.cos t) - 1⁻¹ * Real.cos t = 0
      ring
    | 1 =>
      rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.neg_apply, rot90_apply_one,
        PiLp.zero_apply]
      change (1 / 1) * -(-Real.sin t) - 1⁻¹ * Real.sin t = 0
      ring
  have hθ : IsTrueAnomalyOn SpacecraftParams.unit.mu circPos2D circVel2D θ (Set.Icc 0 1) :=
    fun t _ ↦ by
      rw [SpacecraftParams.unit_mu, eccentricityCos_def, eccentricitySin_def, eccentricity_def,
        hevec t]
      simp
  refine ⟨singularExtremal2D_circular_witness, hα, hβ, hθ,
    fun t _ ↦ by rw [hang t]; exact zero_lt_one, fun t _ ↦ ?_⟩
  rw [SpacecraftParams.unit_mu, eccentricity_def, hevec t, psiGeneral_def]
  simp [β, Real.cos_pi_div_two]

end Witness

end Papers.arxiv_2311_04123
