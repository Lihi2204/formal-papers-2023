module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatoly Neishtadt, "On change of slow
   variables at crossing the separatrices", arXiv:2306.05765, https://arxiv.org/abs/2306.05765.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2306_05765.DuffingWitness
public import Papers.arxiv_2306_05765.JumpFormula
public import Papers.arxiv_2306_05765.PerturbedSystem

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Jump of Adiabatic Invariant at Crossing the Separatrices

Formalization of Section 4 of Anatoly Neishtadt, "On change of slow variables at crossing the
separatrices" (`arXiv:2306.05765`), establishing in Lean with standard Lean axioms:

1. **Time-dependent one-DOF Hamiltonian systems** (Section 4.1):
   canonical system `timeDepHamSystem` ($\dot\tau = \varepsilon$), exact identity
   `timeDepHamSystem_fh` ($f_h = \partial_\tau H_0 - \partial_\tau h_C$), first-order Taylor
   bounds (`abs_sub_adiabaticTaylorLinear_le`, `abs_sub_adiabaticTaylorLinear_quad_le`), the
   adiabatic invariant jump formula `adiabaticJumpTimeDep` with its derivation from
   `slowTimeShift` (`adiabaticJumpTimeDep_eq_taylor`) and $\varepsilon \to 0^+$ limit, and the
   outer area approximation `adiabaticOuterAreaApprox` with quadratic remainder bounds.
2. **Slow-fast two-DOF Hamiltonian systems** (Section 4.2):
   canonical system `slowFastHamSystem` matching eq. `\eqref{slow-fast}`, exact energy
   conservation $d/dt\, H_0(\gamma(t)) = 0$ along perturbed trajectories, saddle slow velocity
   `slowFastHamSystem_fzSaddle`, inner-product identities for `grad2D`, `fzC2D`, and
   `slowFastAVec` against `slowFastPoisson`, equivalence `adiabaticJumpSlowFast_eq_slowVarJump`
   for eq. `\eqref{J_sf}`, the $2 \times 2$ energy-level Cramer identity `cramer_grad2D_inner_eq`,
   and Taylor remainder bounds on $C^1$ / Lipschitz maps.
3. **Joint intended-domain non-vacuity and source discrepancy witnesses**:
   joint instantiation on `asymmDuffingSystem` and `slowFastDuffingSystem`, plus formal
   counterexamples for the omitted $\varepsilon$ factors in Section 4.1 and Section 3.2(b) and for
   asymmetric well constants $b_1 \neq b_2$ in `asymmDuffingSystem`.

## Main declarations

- `Papers.arxiv_2306_05765.timeDepHamSystem`, `timeDepHamSystem_fh`,
  `adiabaticTaylorLinear`, `adiabaticJumpTimeDep`, `adiabaticJumpTimeDep_eq_taylor`,
  `adiabaticOuterAreaApprox`, `abs_adiabaticOuterAreaApprox_sub_le`.
- `Papers.arxiv_2306_05765.slowFastHamSystem`, `slowFastHamSystem_hasDerivAt_H_zero`,
  `slowFastHamSystem_H_eq_const`, `slowFastHamSystem_fzSaddle`, `grad2D`, `fzC2D`, `slowFastAVec`,
  `adiabaticJumpSlowFast`, `adiabaticJumpSlowFast_eq_slowVarJump`, `cramer_grad2D_inner_eq`,
  `abs_slowFastOuterAreaApprox_sub_le`.
- `Papers.arxiv_2306_05765.asymmDuffing_joint_witness`, `slowFastDuffing_joint_witness`,
  `adiabaticJumpTimeDepMisprint`, `erratum_adiabaticJumpTimeDep_missing_eps_witness`,
  `erratum_xi3_missing_eps_witness`, `erratum_asymmDuffing_b1_ne_b2`.

## Source correspondence

From `slow_jump.tex`:
- Section 4.1 (time-dependent Hamiltonian systems): `timeDepHamSystem`, `adiabaticTaylorLinear`,
  `adiabaticJumpTimeDep`, `adiabaticOuterAreaApprox`.
- Section 4.2 (slow-fast two-DOF Hamiltonian systems, `\eqref{slow-fast}`, `\eqref{J_sf}`):
  `slowFastHamSystem`, `grad2D`, `fzC2D`, `slowFastAVec`, `adiabaticJumpSlowFast`,
  `cramer_grad2D_inner_eq`.
- Sections 2 and 3.2(b) (`\eqref{combined_outer}`) errata witnesses:
  `erratum_adiabaticJumpTimeDep_missing_eps_witness`, `erratum_xi3_missing_eps_witness`,
  `erratum_asymmDuffing_b1_ne_b2`.

## Formalization Notes

- Section 4.1: omitted $\varepsilon$ on $-\Theta_i(\xi_i - 1/2)(b_i - \theta_{i3} b_3)$, corrected
  in `adiabaticJumpTimeDep` and refuted in `erratum_adiabaticJumpTimeDep_missing_eps_witness`.
- Section 4.2: misprinted second component $\partial_x h_C$ for $\partial_y h_C$ in $f_{z,C}$,
  corrected in `slowFastHamSystem_fzSaddle` and `fzC2D`.
- Section 3.2(b): omitted $\varepsilon$ in $\xi_3 = h_0 / (\varepsilon \Theta_3)$, refuted in
  `erratum_xi3_missing_eps_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2306_05765

open Filter Topology
open scoped InnerProductSpace

/-! ### Private analytic and two-dimensional helpers -/

private lemma abs_sub_le_of_hasDerivAt_bound {g g' : ℝ → ℝ} {C : ℝ}
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (hC : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g' t| ≤ C) :
    |g 1 - g 0| ≤ C := by
  have hcont : ContinuousOn g (Set.Icc 0 1) :=
    fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt
  have hmvt := exists_hasDerivAt_eq_slope g g' (by norm_num : (0 : ℝ) < 1) hcont
    (fun t ht ↦ hg t (Set.Ioo_subset_Icc_self ht))
  obtain ⟨c, hc, hslope⟩ := hmvt
  have hc_bd := hC c (Set.Ioo_subset_Icc_self hc)
  rw [hslope, sub_zero, div_one] at hc_bd
  exact hc_bd

private lemma abs_sub_le_of_hasDerivAt_linear_bound {g g' : ℝ → ℝ} {C : ℝ}
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (hC : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g' t| ≤ C * t) :
    |g 1 - g 0| ≤ C / 2 := by
  let u : ℝ → ℝ := fun t ↦ g t - (C / 2) * t ^ 2
  let v : ℝ → ℝ := fun t ↦ g t + (C / 2) * t ^ 2
  have hu_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt u (g' t - C * t) t := by
    intro t ht
    refine ((hg t ht).sub (((hasDerivAt_pow 2 t).const_mul (C / 2)))).congr_deriv ?_
    ring
  have hv_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt v (g' t + C * t) t := by
    intro t ht
    refine ((hg t ht).add (((hasDerivAt_pow 2 t).const_mul (C / 2)))).congr_deriv ?_
    ring
  have hu_anti : AntitoneOn u (Set.Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun t ht ↦ (hu_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hu_deriv t (Set.Ioo_subset_Icc_self ht)).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have hbd := hC t (Set.Ioo_subset_Icc_self ht)
        linarith [(abs_le.mp hbd).2])
  have hv_mono : MonotoneOn v (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hv_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hv_deriv t (Set.Ioo_subset_Icc_self ht)).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have hbd := hC t (Set.Ioo_subset_Icc_self ht)
        linarith [(abs_le.mp hbd).1])
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl 0, by norm_num⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, le_refl 1⟩
  have hu_le : u 1 ≤ u 0 := hu_anti h0 h1 (by norm_num)
  have hv_le : v 0 ≤ v 1 := hv_mono h0 h1 (by norm_num)
  simp only [u, v, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, sub_zero, add_zero,
    one_pow, mul_one] at hu_le hv_le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma add_mul_mem_uIcc {a Δ t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    a + t * Δ ∈ Set.uIcc a (a + Δ) := by
  rcases le_total 0 Δ with hΔ | hΔ
  · rw [Set.uIcc_of_le (by linarith)]
    exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  · rw [Set.uIcc_of_ge (by linarith)]
    exact ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Fin.sum_univ_two, star_trivial]
  ring

private lemma vec2_eq_basis (v : EuclideanSpace ℝ (Fin 2)) :
    v = v.ofLp 0 • WithLp.toLp 2 ![1, 0] + v.ofLp 1 • WithLp.toLp 2 ![0, 1] := by
  ext i
  fin_cases i <;> simp

/-! ### Section 4.1: Time-dependent Hamiltonian systems -/

section TimeDepAdiabaticInvariant

/-- Canonical `PerturbedHamSystem 1` representing a time-dependent one-DOF Hamiltonian system
$H(p, q, \tau)$ with slow time $\tau = \varepsilon t$ ($\dot\tau = \varepsilon$), zero fast
perturbations $f_p = f_q = 0$, and saddle curve $\tau \mapsto (p_C(\tau), q_C(\tau))$. -/
def timeDepHamSystem (H₀ : ℝ × ℝ × ℝ → ℝ) (pC qC : ℝ → ℝ) : PerturbedHamSystem 1 where
  H := fun x ↦ H₀ (x.1, x.2.1, x.2.2.ofLp 0)
  fp := fun _ _ ↦ 0
  fq := fun _ _ ↦ 0
  fz := fun _ _ ↦ WithLp.toLp 2 ![1]
  saddleP := fun z ↦ pC (z.ofLp 0)
  saddleQ := fun z ↦ qC (z.ofLp 0)

/-- Definitional equality for `timeDepHamSystem`. -/
lemma timeDepHamSystem_def (H₀ : ℝ × ℝ × ℝ → ℝ) (pC qC : ℝ → ℝ) :
    timeDepHamSystem H₀ pC qC =
      { H := fun x ↦ H₀ (x.1, x.2.1, x.2.2.ofLp 0)
        fp := fun _ _ ↦ 0
        fq := fun _ _ ↦ 0
        fz := fun _ _ ↦ WithLp.toLp 2 ![1]
        saddleP := fun z ↦ pC (z.ofLp 0)
        saddleQ := fun z ↦ qC (z.ofLp 0) } := rfl

/-- Hamiltonian evaluation of `timeDepHamSystem`. -/
@[simp, grind =]
lemma timeDepHamSystem_H (H₀ : ℝ × ℝ × ℝ → ℝ) (pC qC : ℝ → ℝ)
    (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 1)) :
    (timeDepHamSystem H₀ pC qC).H x = H₀ (x.1, x.2.1, x.2.2.ofLp 0) := rfl

/-- Fast momentum perturbation of `timeDepHamSystem` vanishes identically. -/
@[simp, grind =]
lemma timeDepHamSystem_fp (H₀ : ℝ × ℝ × ℝ → ℝ) (pC qC : ℝ → ℝ)
    (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 1)) (ε : ℝ) :
    (timeDepHamSystem H₀ pC qC).fp x ε = 0 := rfl

/-- Fast position perturbation of `timeDepHamSystem` vanishes identically. -/
@[simp, grind =]
lemma timeDepHamSystem_fq (H₀ : ℝ × ℝ × ℝ → ℝ) (pC qC : ℝ → ℝ)
    (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 1)) (ε : ℝ) :
    (timeDepHamSystem H₀ pC qC).fq x ε = 0 := rfl

/-- Slow perturbation of `timeDepHamSystem` is constantly `(1)`. -/
@[simp, grind =]
lemma timeDepHamSystem_fz (H₀ : ℝ × ℝ × ℝ → ℝ) (pC qC : ℝ → ℝ)
    (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 1)) (ε : ℝ) :
    (timeDepHamSystem H₀ pC qC).fz x ε = WithLp.toLp 2 ![1] := rfl

/-- Saddle momentum coordinate of `timeDepHamSystem`. -/
@[simp, grind =]
lemma timeDepHamSystem_saddleP (H₀ : ℝ × ℝ × ℝ → ℝ) (pC qC : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin 1)) :
    (timeDepHamSystem H₀ pC qC).saddleP z = pC (z.ofLp 0) := rfl

/-- Saddle position coordinate of `timeDepHamSystem`. -/
@[simp, grind =]
lemma timeDepHamSystem_saddleQ (H₀ : ℝ × ℝ × ℝ → ℝ) (pC qC : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin 1)) :
    (timeDepHamSystem H₀ pC qC).saddleQ z = qC (z.ofLp 0) := rfl

/-- Saddle slow velocity `fzSaddle` of `timeDepHamSystem` equals `(1)`. -/
@[grind =]
lemma timeDepHamSystem_fzSaddle (H₀ : ℝ × ℝ × ℝ → ℝ) (pC qC : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin 1)) :
    (timeDepHamSystem H₀ pC qC).fzSaddle z = WithLp.toLp 2 ![1] := by
  rw [PerturbedHamSystem.fzSaddle_apply, timeDepHamSystem_fz]

/-- Centered slow perturbation `Fz` of `timeDepHamSystem` vanishes identically. -/
@[grind =]
lemma timeDepHamSystem_Fz (H₀ : ℝ × ℝ × ℝ → ℝ) (pC qC : ℝ → ℝ)
    (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 1)) :
    (timeDepHamSystem H₀ pC qC).Fz x = 0 := by
  rw [PerturbedHamSystem.Fz_apply, timeDepHamSystem_fz, timeDepHamSystem_fz, sub_self]

/-- The slow-time coordinate of `(timeDepHamSystem H₀ pC qC).perturbedField ε x` equals
$\varepsilon$, encoding $\dot\tau = \varepsilon$. -/
@[grind =]
lemma timeDepHamSystem_perturbedField_last (H₀ : ℝ × ℝ × ℝ → ℝ) (pC qC : ℝ → ℝ)
    (ε : ℝ) (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 1)) :
    ((timeDepHamSystem H₀ pC qC).perturbedField ε x).2.2.ofLp 0 = ε := by
  rw [PerturbedHamSystem.perturbedField_snd_snd, timeDepHamSystem_fz]
  simp

private lemma hasDerivAt_fin1_basis (τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ WithLp.toLp 2 ![t]) (WithLp.toLp 2 ![(1 : ℝ)]) τ := by
  refine (((hasDerivAt_id τ).smul_const (WithLp.toLp 2 ![(1 : ℝ)])).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ ?_)).congr_deriv (by simp)
  ext i
  fin_cases i
  simp

/-- Exact formula $f_h(p, q, \tau) = \partial_\tau H_0(p, q, \tau) - \frac{d}{d\tau} h_C(\tau)$
for `timeDepHamSystem`, derived via `PerturbedHamSystem.partial_relEnergy` and
`PerturbedHamSystem.hasFDerivAt_saddleEnergy`. -/
theorem timeDepHamSystem_fh {H₀ : ℝ × ℝ × ℝ → ℝ} {pC qC : ℝ → ℝ}
    {x : ℝ × ℝ × EuclideanSpace ℝ (Fin 1)}
    (hHx : DifferentiableAt ℝ (timeDepHamSystem H₀ pC qC).H x)
    (hS : (timeDepHamSystem H₀ pC qC).IsSaddleAt x.2.2)
    (hp : DifferentiableAt ℝ pC (x.2.2.ofLp 0))
    (hq : DifferentiableAt ℝ qC (x.2.2.ofLp 0)) :
    (timeDepHamSystem H₀ pC qC).fh x =
      deriv (fun τ ↦ H₀ (x.1, x.2.1, τ)) (x.2.2.ofLp 0) -
        deriv (fun τ ↦ H₀ (pC τ, qC τ, τ)) (x.2.2.ofLp 0) := by
  set S := timeDepHamSystem H₀ pC qC
  have hproj : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) x.2.2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).differentiableAt
  have hp' : DifferentiableAt ℝ S.saddleP x.2.2 := by
    change DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ pC (z.ofLp 0)) x.2.2
    exact hp.comp x.2.2 hproj
  have hq' : DifferentiableAt ℝ S.saddleQ x.2.2 := by
    change DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ qC (z.ofLp 0)) x.2.2
    exact hq.comp x.2.2 hproj
  obtain ⟨_, _, hzE⟩ := S.partial_relEnergy hHx hS hp' hq'
  have hfh : S.fh x = partialZ S.H x (WithLp.toLp 2 ![1]) -
      partialZ S.H (S.saddlePt x.2.2) (WithLp.toLp 2 ![1]) := by
    rw [PerturbedHamSystem.fh_apply, timeDepHamSystem_fp, timeDepHamSystem_fq,
      timeDepHamSystem_fz, mul_zero, mul_zero, add_zero, zero_add]
    exact hzE (WithLp.toLp 2 ![1])
  have hx_eq : (x.1, x.2.1, WithLp.toLp 2 ![x.2.2.ofLp 0]) = x := by
    ext i
    · rfl
    · rfl
    · fin_cases i; simp
  have hpath : HasDerivAt (fun τ : ℝ ↦ (x.1, x.2.1, WithLp.toLp 2 ![τ]))
      (0, 0, WithLp.toLp 2 ![1]) (x.2.2.ofLp 0) :=
    (hasDerivAt_const (x.2.2.ofLp 0) x.1).prodMk
      ((hasDerivAt_const (x.2.2.ofLp 0) x.2.1).prodMk
        (hasDerivAt_fin1_basis (x.2.2.ofLp 0)))
  have hH_tau : HasDerivAt (fun τ ↦ H₀ (x.1, x.2.1, τ))
      (partialZ S.H x (WithLp.toLp 2 ![1])) (x.2.2.ofLp 0) := by
    have hcomp := (hx_eq ▸ hHx.hasFDerivAt).comp_hasDerivAt (x.2.2.ofLp 0) hpath
    rw [hx_eq, ← partialZ_apply] at hcomp
    exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hhC := S.hasFDerivAt_saddleEnergy hS.differentiableAt hS.partialP_eq_zero
    hS.partialQ_eq_zero hp' hq'
  have hC_tau : HasDerivAt (fun τ ↦ H₀ (pC τ, qC τ, τ))
      (partialZ S.H (S.saddlePt x.2.2) (WithLp.toLp 2 ![1])) (x.2.2.ofLp 0) := by
    have hz_eq : WithLp.toLp 2 ![x.2.2.ofLp 0] = x.2.2 := by ext i; fin_cases i; simp
    have hcomp := (hz_eq ▸ hhC).comp_hasDerivAt (x.2.2.ofLp 0)
      (hasDerivAt_fin1_basis (x.2.2.ofLp 0))
    rw [hz_eq] at hcomp
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)
    change S.saddleEnergy (WithLp.toLp 2 ![τ]) = H₀ (pC τ, qC τ, τ)
    rw [PerturbedHamSystem.saddleEnergy_apply, timeDepHamSystem_H, timeDepHamSystem_saddleP,
      timeDepHamSystem_saddleQ]
    simp
  rw [hfh, hH_tau.deriv, hC_tau.deriv]

/-- Along any perturbed trajectory of `timeDepHamSystem`, the relative energy satisfies
$\frac{d}{dt} E(\gamma(t)) = \varepsilon f_h(\gamma(t))$. -/
theorem timeDepHamSystem_hasDerivAt_relEnergy {H₀ : ℝ × ℝ × ℝ → ℝ} {pC qC : ℝ → ℝ} {ε : ℝ}
    {I : Set ℝ} {γ : ℝ → ℝ × ℝ × EuclideanSpace ℝ (Fin 1)}
    (hγ : (timeDepHamSystem H₀ pC qC).IsPerturbedTrajectory ε I γ)
    {t : ℝ} (ht : t ∈ interior I)
    (hH : DifferentiableAt ℝ (timeDepHamSystem H₀ pC qC).H (γ t))
    (hS : (timeDepHamSystem H₀ pC qC).IsSaddleAt (γ t).2.2)
    (hp : DifferentiableAt ℝ pC ((γ t).2.2.ofLp 0))
    (hq : DifferentiableAt ℝ qC ((γ t).2.2.ofLp 0)) :
    HasDerivAt (fun s ↦ (timeDepHamSystem H₀ pC qC).relEnergy (γ s))
      (ε * (timeDepHamSystem H₀ pC qC).fh (γ t)) t := by
  have hproj : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) (γ t).2.2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).differentiableAt
  have hp' : DifferentiableAt ℝ (timeDepHamSystem H₀ pC qC).saddleP (γ t).2.2 := by
    change DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ pC (z.ofLp 0)) (γ t).2.2
    exact hp.comp (γ t).2.2 hproj
  have hq' : DifferentiableAt ℝ (timeDepHamSystem H₀ pC qC).saddleQ (γ t).2.2 := by
    change DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ qC (z.ofLp 0)) (γ t).2.2
    exact hq.comp (γ t).2.2 hproj
  exact (timeDepHamSystem H₀ pC qC).hasDerivAt_relEnergy_of_indep hγ ht hH hS hp' hq' rfl rfl rfl

/-- First-order linear Taylor approximation $S_i(\hat\tau_{3,*}) + \Theta_i \Delta\tau$ for the
separatrix loop area in a time-dependent Hamiltonian system. -/
def adiabaticTaylorLinear (Sᵢ : ℝ → ℝ) (Θᵢ τHat₃ Δτ : ℝ) : ℝ :=
  Sᵢ τHat₃ + Θᵢ * Δτ

/-- Definitional equality for `adiabaticTaylorLinear`. -/
lemma adiabaticTaylorLinear_def (Sᵢ : ℝ → ℝ) (Θᵢ τHat₃ Δτ : ℝ) :
    adiabaticTaylorLinear Sᵢ Θᵢ τHat₃ Δτ = Sᵢ τHat₃ + Θᵢ * Δτ := rfl

/-- First-order linear Taylor remainder bound for $S_i(\hat\tau_{3,*} + \Delta\tau) -
(S_i(\hat\tau_{3,*}) + \Theta_i \Delta\tau)$ when $|S_i'(\tau) - \Theta_i| \le M$ on the
interval between $\hat\tau_{3,*}$ and $\hat\tau_{3,*} + \Delta\tau$. -/
theorem abs_sub_adiabaticTaylorLinear_le {Sᵢ Sᵢ' : ℝ → ℝ} {Θᵢ τHat₃ Δτ M : ℝ}
    (hS : ∀ τ ∈ Set.uIcc τHat₃ (τHat₃ + Δτ), HasDerivAt Sᵢ (Sᵢ' τ) τ)
    (hM : ∀ τ ∈ Set.uIcc τHat₃ (τHat₃ + Δτ), |Sᵢ' τ - Θᵢ| ≤ M) :
    |Sᵢ (τHat₃ + Δτ) - adiabaticTaylorLinear Sᵢ Θᵢ τHat₃ Δτ| ≤ M * |Δτ| := by
  let g : ℝ → ℝ := fun t ↦ Sᵢ (τHat₃ + t * Δτ) - Θᵢ * (t * Δτ)
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g ((Sᵢ' (τHat₃ + t * Δτ) - Θᵢ) * Δτ) t := by
    intro t ht
    have hlin : HasDerivAt (fun s : ℝ ↦ τHat₃ + s * Δτ) Δτ t :=
      ((hasDerivAt_const t τHat₃).add ((hasDerivAt_id t).mul_const Δτ)).congr_deriv (by ring)
    have hcomp := (hS (τHat₃ + t * Δτ) (add_mul_mem_uIcc ht)).comp t hlin
    refine (hcomp.sub (((hasDerivAt_id t).mul_const Δτ).const_mul Θᵢ)).congr_deriv ?_
    ring
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |(Sᵢ' (τHat₃ + t * Δτ) - Θᵢ) * Δτ| ≤ M * |Δτ| := by
    intro t ht
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hM (τHat₃ + t * Δτ) (add_mul_mem_uIcc ht)) (abs_nonneg Δτ)
  have hres := abs_sub_le_of_hasDerivAt_bound hg hbd
  convert hres using 2
  simp [g, adiabaticTaylorLinear_def]
  ring

/-- Quadratic Taylor remainder bound for $S_i(\hat\tau_{3,*} + \Delta\tau) -
(S_i(\hat\tau_{3,*}) + \Theta_i \Delta\tau)$ when $|S_i'(\tau) - \Theta_i| \le L |\tau -
\hat\tau_{3,*}|$ on the interval between $\hat\tau_{3,*}$ and $\hat\tau_{3,*} + \Delta\tau$. -/
theorem abs_sub_adiabaticTaylorLinear_quad_le {Sᵢ Sᵢ' : ℝ → ℝ} {Θᵢ τHat₃ Δτ L : ℝ}
    (hS : ∀ τ ∈ Set.uIcc τHat₃ (τHat₃ + Δτ), HasDerivAt Sᵢ (Sᵢ' τ) τ)
    (hL : ∀ τ ∈ Set.uIcc τHat₃ (τHat₃ + Δτ), |Sᵢ' τ - Θᵢ| ≤ L * |τ - τHat₃|) :
    |Sᵢ (τHat₃ + Δτ) - adiabaticTaylorLinear Sᵢ Θᵢ τHat₃ Δτ| ≤ L / 2 * Δτ ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ Sᵢ (τHat₃ + t * Δτ) - Θᵢ * (t * Δτ)
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g ((Sᵢ' (τHat₃ + t * Δτ) - Θᵢ) * Δτ) t := by
    intro t ht
    have hlin : HasDerivAt (fun s : ℝ ↦ τHat₃ + s * Δτ) Δτ t :=
      ((hasDerivAt_const t τHat₃).add ((hasDerivAt_id t).mul_const Δτ)).congr_deriv (by ring)
    have hcomp := (hS (τHat₃ + t * Δτ) (add_mul_mem_uIcc ht)).comp t hlin
    refine (hcomp.sub (((hasDerivAt_id t).mul_const Δτ).const_mul Θᵢ)).congr_deriv ?_
    ring
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |(Sᵢ' (τHat₃ + t * Δτ) - Θᵢ) * Δτ| ≤ (L * Δτ ^ 2) * t := by
    intro t ht
    have hlip := hL (τHat₃ + t * Δτ) (add_mul_mem_uIcc ht)
    rw [show τHat₃ + t * Δτ - τHat₃ = t * Δτ by ring, abs_mul, abs_of_nonneg ht.1] at hlip
    rw [abs_mul]
    calc |Sᵢ' (τHat₃ + t * Δτ) - Θᵢ| * |Δτ|
        ≤ (L * (t * |Δτ|)) * |Δτ| := mul_le_mul_of_nonneg_right hlip (abs_nonneg Δτ)
      _ = (L * Δτ ^ 2) * t := by rw [← sq_abs Δτ]; ring
  have hres := abs_sub_le_of_hasDerivAt_linear_bound hg hbd
  convert hres using 1
  · congr 1
    simp [g, adiabaticTaylorLinear_def]
    ring
  · ring

/-- Asymptotic formula for $2\pi J_+$ after crossing the separatrix from $G_3$ to $G_i$ ($i = 1$
or $2$) in a time-dependent one-DOF Hamiltonian system (with the restored factor $\varepsilon$ on
$-\varepsilon \Theta_i (\xi_i - 1/2)(b_i - \theta_{i3} b_3)$). -/
noncomputable def adiabaticJumpTimeDep (Sᵢ_hat3 ε a bᵢ b₃ Θᵢ Θ₃ dᵢ d₃ ξᵢ : ℝ) : ℝ :=
  let θᵢ₃ := Θᵢ / Θ₃
  Sᵢ_hat3 +
    ε * a * Θᵢ * (ξᵢ - 1 / 2) * (Real.log (ε * Θᵢ) - 2 * θᵢ₃ * Real.log (ε * Θ₃)) -
    ε * a * Θᵢ * Real.log ((2 * Real.pi) ^ (3 / 2 : ℝ) /
      (Real.Gamma ξᵢ * Real.Gamma (θᵢ₃ * (1 - ξᵢ)) * Real.Gamma (1 - θᵢ₃ * ξᵢ))) -
    ε * Θᵢ * (ξᵢ - 1 / 2) * (bᵢ - θᵢ₃ * b₃) +
    ε * (dᵢ - θᵢ₃ * d₃)

/-- Definitional equality for `adiabaticJumpTimeDep`. -/
lemma adiabaticJumpTimeDep_def (Sᵢ_hat3 ε a bᵢ b₃ Θᵢ Θ₃ dᵢ d₃ ξᵢ : ℝ) :
    adiabaticJumpTimeDep Sᵢ_hat3 ε a bᵢ b₃ Θᵢ Θ₃ dᵢ d₃ ξᵢ =
      let θᵢ₃ := Θᵢ / Θ₃
      Sᵢ_hat3 +
        ε * a * Θᵢ * (ξᵢ - 1 / 2) * (Real.log (ε * Θᵢ) - 2 * θᵢ₃ * Real.log (ε * Θ₃)) -
        ε * a * Θᵢ * Real.log ((2 * Real.pi) ^ (3 / 2 : ℝ) /
          (Real.Gamma ξᵢ * Real.Gamma (θᵢ₃ * (1 - ξᵢ)) * Real.Gamma (1 - θᵢ₃ * ξᵢ))) -
        ε * Θᵢ * (ξᵢ - 1 / 2) * (bᵢ - θᵢ₃ * b₃) +
        ε * (dᵢ - θᵢ₃ * d₃) := rfl

/-- Exact derivation of `adiabaticJumpTimeDep` from the linearized Taylor expansion
$S_i(\hat\tau_{3,*}) + \Theta_i \Delta\hat\tau_*$ and `slowTimeShift`. -/
theorem adiabaticJumpTimeDep_eq_taylor {Sᵢ_hat3 ε a bᵢ b₃ Θᵢ Θ₃ dᵢ d₃ ξᵢ : ℝ}
    (hΘᵢ : Θᵢ ≠ 0) :
    Sᵢ_hat3 + Θᵢ * slowTimeShift ε a bᵢ b₃ Θᵢ Θ₃ dᵢ d₃ ξᵢ =
      adiabaticJumpTimeDep Sᵢ_hat3 ε a bᵢ b₃ Θᵢ Θ₃ dᵢ d₃ ξᵢ := by
  rw [slowTimeShift_def, adiabaticJumpTimeDep_def]
  field_simp [hΘᵢ]
  ring

private lemma tendsto_mul_log_const_nhdsGT {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ ε * Real.log (ε * c)) (𝓝[>] 0) (𝓝 0) := by
  have hmul_log : Tendsto (fun ε : ℝ ↦ ε * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using
      (Real.continuous_mul_log.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_id : Tendsto (fun ε : ℝ ↦ ε) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds
  have hconst : Tendsto (fun ε : ℝ ↦ ε * Real.log c) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using hid.mul_const (Real.log c)
  have hadd : Tendsto (fun ε : ℝ ↦ ε * Real.log ε + ε * Real.log c) (𝓝[>] 0) (𝓝 0) := by
    simpa using hmul_log.add hconst
  refine hadd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [Real.log_mul (ne_of_gt hε) hc.ne']
  ring

/-- As $\varepsilon \to 0^+$, `adiabaticJumpTimeDep` converges to the unperturbed outer separatrix
area $S_i(\hat\tau_{3,*})$ when $0 < \Theta_i < \Theta_3$ and $0 < \xi_i < 1$. -/
theorem tendsto_adiabaticJumpTimeDep_zero (Sᵢ_hat3 a bᵢ b₃ : ℝ) {Θᵢ Θ₃ : ℝ}
    (hΘᵢ : 0 < Θᵢ) (hΘlt : Θᵢ < Θ₃) (dᵢ d₃ : ℝ) {ξᵢ : ℝ} (hξᵢ₀ : 0 < ξᵢ) (hξᵢ₁ : ξᵢ < 1) :
    Tendsto (fun ε : ℝ ↦ adiabaticJumpTimeDep Sᵢ_hat3 ε a bᵢ b₃ Θᵢ Θ₃ dᵢ d₃ ξᵢ)
      (𝓝[>] 0) (𝓝 Sᵢ_hat3) := by
  have hΘ₃ : 0 < Θ₃ := lt_trans hΘᵢ hΘlt
  let θᵢ₃ := Θᵢ / Θ₃
  have hθᵢ₃_pos : 0 < θᵢ₃ := div_pos hΘᵢ hΘ₃
  have hθᵢ₃_lt : θᵢ₃ < 1 := (div_lt_one hΘ₃).mpr hΘlt
  have hG1 : 0 < Real.Gamma ξᵢ := Real.Gamma_pos_of_pos hξᵢ₀
  have hG2 : 0 < Real.Gamma (θᵢ₃ * (1 - ξᵢ)) :=
    Real.Gamma_pos_of_pos (mul_pos hθᵢ₃_pos (sub_pos.mpr hξᵢ₁))
  have hG3 : 0 < Real.Gamma (1 - θᵢ₃ * ξᵢ) :=
    Real.Gamma_pos_of_pos (sub_pos.mpr (by nlinarith))
  have hpi : (0 : ℝ) < (2 * Real.pi) ^ (3 / 2 : ℝ) := by positivity
  let L : ℝ := Real.log ((2 * Real.pi) ^ (3 / 2 : ℝ)) -
    (Real.log (Real.Gamma ξᵢ) + Real.log (Real.Gamma (θᵢ₃ * (1 - ξᵢ))) +
      Real.log (Real.Gamma (1 - θᵢ₃ * ξᵢ)))
  have hL : Real.log ((2 * Real.pi) ^ (3 / 2 : ℝ) /
      (Real.Gamma ξᵢ * Real.Gamma (θᵢ₃ * (1 - ξᵢ)) * Real.Gamma (1 - θᵢ₃ * ξᵢ))) = L := by
    rw [Real.log_div hpi.ne' (mul_pos (mul_pos hG1 hG2) hG3).ne',
      Real.log_mul (mul_pos hG1 hG2).ne' hG3.ne', Real.log_mul hG1.ne' hG2.ne']
  let C : ℝ := -(a * Θᵢ * L) - Θᵢ * (ξᵢ - 1 / 2) * (bᵢ - θᵢ₃ * b₃) + (dᵢ - θᵢ₃ * d₃)
  have h1 : Tendsto (fun ε : ℝ ↦
      a * Θᵢ * (ξᵢ - 1 / 2) * (ε * Real.log (ε * Θᵢ))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_mul_log_const_nhdsGT hΘᵢ).const_mul (a * Θᵢ * (ξᵢ - 1 / 2))
  have h2 : Tendsto (fun ε : ℝ ↦
      a * Θᵢ * (ξᵢ - 1 / 2) * (2 * θᵢ₃) * (ε * Real.log (ε * Θ₃))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_mul_log_const_nhdsGT hΘ₃).const_mul (a * Θᵢ * (ξᵢ - 1 / 2) * (2 * θᵢ₃))
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_id : Tendsto (fun ε : ℝ ↦ ε) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun ε : ℝ ↦ ε * C) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using hid.mul_const C
  have htot := ((tendsto_const_nhds (x := Sᵢ_hat3)).add (h1.sub h2)).add h3
  rw [sub_self, add_zero, add_zero] at htot
  refine htot.congr fun ε ↦ ?_
  rw [adiabaticJumpTimeDep_def]
  dsimp only [C, θᵢ₃]
  rw [hL]
  dsimp only [L, θᵢ₃]
  ring

/-- Outer area replacement $S_i(\tau_*) + \theta_{i3}(2\pi J_- - S_3(\tau_*))$ for
$S_i(\hat\tau_{3,*})$ using the first-order averaged crossing time $\tau_*$. -/
def adiabaticOuterAreaApprox (Sᵢ_star S₃_star θᵢ₃ twoPiJMinus : ℝ) : ℝ :=
  Sᵢ_star + θᵢ₃ * (twoPiJMinus - S₃_star)

/-- Definitional equality for `adiabaticOuterAreaApprox`. -/
lemma adiabaticOuterAreaApprox_def (Sᵢ_star S₃_star θᵢ₃ twoPiJMinus : ℝ) :
    adiabaticOuterAreaApprox Sᵢ_star S₃_star θᵢ₃ twoPiJMinus =
      Sᵢ_star + θᵢ₃ * (twoPiJMinus - S₃_star) := rfl

/-- Quadratic error bound on $|S_i(\hat\tau_{3,*}) - (S_i(\tau_*) + \theta_{i3}(S_3(\hat\tau_{3,*})
- S_3(\tau_*)))|$ under Lipschitz derivative bounds on $S_i'$ and $S_3'$ with $\Theta_3 \neq 0$. -/
theorem abs_adiabaticOuterAreaApprox_sub_le {Sᵢ Sᵢ' S₃ S₃' : ℝ → ℝ}
    {Θᵢ Θ₃ τ_star τHat₃ Lᵢ L₃ : ℝ} (hΘ₃ : Θ₃ ≠ 0)
    (hSi : ∀ τ ∈ Set.uIcc τ_star τHat₃, HasDerivAt Sᵢ (Sᵢ' τ) τ)
    (hS3 : ∀ τ ∈ Set.uIcc τ_star τHat₃, HasDerivAt S₃ (S₃' τ) τ)
    (hLi : ∀ τ ∈ Set.uIcc τ_star τHat₃, |Sᵢ' τ - Θᵢ| ≤ Lᵢ * |τ - τ_star|)
    (hL3 : ∀ τ ∈ Set.uIcc τ_star τHat₃, |S₃' τ - Θ₃| ≤ L₃ * |τ - τ_star|) :
    |Sᵢ τHat₃ -
        adiabaticOuterAreaApprox (Sᵢ τ_star) (S₃ τ_star) (Θᵢ / Θ₃) (S₃ τHat₃)| ≤
      (Lᵢ + |Θᵢ / Θ₃| * L₃) / 2 * (τHat₃ - τ_star) ^ 2 := by
  let Δτ := τHat₃ - τ_star
  have hτ : τ_star + Δτ = τHat₃ := by simp [Δτ]
  have hi := abs_sub_adiabaticTaylorLinear_quad_le (τHat₃ := τ_star) (Δτ := Δτ)
    (by simpa [hτ] using hSi) (by simpa [hτ] using hLi)
  have h3 := abs_sub_adiabaticTaylorLinear_quad_le (τHat₃ := τ_star) (Δτ := Δτ)
    (by simpa [hτ] using hS3) (by simpa [hτ] using hL3)
  rw [hτ] at hi h3
  have hsplit : Sᵢ τHat₃ - adiabaticOuterAreaApprox (Sᵢ τ_star) (S₃ τ_star) (Θᵢ / Θ₃) (S₃ τHat₃) =
      (Sᵢ τHat₃ - adiabaticTaylorLinear Sᵢ Θᵢ τ_star Δτ) -
        (Θᵢ / Θ₃) * (S₃ τHat₃ - adiabaticTaylorLinear S₃ Θ₃ τ_star Δτ) := by
    rw [adiabaticOuterAreaApprox_def, adiabaticTaylorLinear_def, adiabaticTaylorLinear_def]
    simp only [Δτ]
    field_simp [hΘ₃]
    ring
  rw [hsplit]
  have htri : |(Sᵢ τHat₃ - adiabaticTaylorLinear Sᵢ Θᵢ τ_star Δτ) -
      (Θᵢ / Θ₃) * (S₃ τHat₃ - adiabaticTaylorLinear S₃ Θ₃ τ_star Δτ)| ≤
      |Sᵢ τHat₃ - adiabaticTaylorLinear Sᵢ Θᵢ τ_star Δτ| +
        |Θᵢ / Θ₃| * |S₃ τHat₃ - adiabaticTaylorLinear S₃ Θ₃ τ_star Δτ| := by
    simpa [abs_mul] using abs_sub (Sᵢ τHat₃ - adiabaticTaylorLinear Sᵢ Θᵢ τ_star Δτ)
      ((Θᵢ / Θ₃) * (S₃ τHat₃ - adiabaticTaylorLinear S₃ Θ₃ τ_star Δτ))
  calc _ ≤ _ := htri
    _ ≤ Lᵢ / 2 * Δτ ^ 2 + |Θᵢ / Θ₃| * (L₃ / 2 * Δτ ^ 2) := by
        gcongr
    _ = (Lᵢ + |Θᵢ / Θ₃| * L₃) / 2 * (τHat₃ - τ_star) ^ 2 := by
        simp only [Δτ]; ring

/-- Error bound for $|S_i(\hat\tau_{3,*}) - (S_i(\tau_*) + \theta_{i3}(2\pi J_- - S_3(\tau_*)))|$
when $2\pi J_- = S_3(\hat\tau_{3,*}) + r_-$. -/
theorem abs_adiabaticOuterAreaApprox_sub_inv_le {Sᵢ Sᵢ' S₃ S₃' : ℝ → ℝ}
    {Θᵢ Θ₃ τ_star τHat₃ Lᵢ L₃ twoPiJMinus rMinus : ℝ} (hΘ₃ : Θ₃ ≠ 0)
    (hJ : twoPiJMinus = S₃ τHat₃ + rMinus)
    (hSi : ∀ τ ∈ Set.uIcc τ_star τHat₃, HasDerivAt Sᵢ (Sᵢ' τ) τ)
    (hS3 : ∀ τ ∈ Set.uIcc τ_star τHat₃, HasDerivAt S₃ (S₃' τ) τ)
    (hLi : ∀ τ ∈ Set.uIcc τ_star τHat₃, |Sᵢ' τ - Θᵢ| ≤ Lᵢ * |τ - τ_star|)
    (hL3 : ∀ τ ∈ Set.uIcc τ_star τHat₃, |S₃' τ - Θ₃| ≤ L₃ * |τ - τ_star|) :
    |Sᵢ τHat₃ -
        adiabaticOuterAreaApprox (Sᵢ τ_star) (S₃ τ_star) (Θᵢ / Θ₃) twoPiJMinus| ≤
      (Lᵢ + |Θᵢ / Θ₃| * L₃) / 2 * (τHat₃ - τ_star) ^ 2 + |Θᵢ / Θ₃| * |rMinus| := by
  have hmain := abs_adiabaticOuterAreaApprox_sub_le hΘ₃ hSi hS3 hLi hL3
  have hsplit : Sᵢ τHat₃ -
      adiabaticOuterAreaApprox (Sᵢ τ_star) (S₃ τ_star) (Θᵢ / Θ₃) twoPiJMinus =
      (Sᵢ τHat₃ - adiabaticOuterAreaApprox (Sᵢ τ_star) (S₃ τ_star) (Θᵢ / Θ₃) (S₃ τHat₃)) -
        (Θᵢ / Θ₃) * rMinus := by
    rw [adiabaticOuterAreaApprox_def, adiabaticOuterAreaApprox_def, hJ]
    ring
  rw [hsplit]
  have htri : |(Sᵢ τHat₃ - adiabaticOuterAreaApprox (Sᵢ τ_star) (S₃ τ_star) (Θᵢ / Θ₃) (S₃ τHat₃)) -
      (Θᵢ / Θ₃) * rMinus| ≤
      |Sᵢ τHat₃ - adiabaticOuterAreaApprox (Sᵢ τ_star) (S₃ τ_star) (Θᵢ / Θ₃) (S₃ τHat₃)| +
        |Θᵢ / Θ₃| * |rMinus| := by
    simpa [abs_mul] using
      abs_sub (Sᵢ τHat₃ - adiabaticOuterAreaApprox (Sᵢ τ_star) (S₃ τ_star) (Θᵢ / Θ₃) (S₃ τHat₃))
        ((Θᵢ / Θ₃) * rMinus)
  linarith

end TimeDepAdiabaticInvariant

/-! ### Section 4.2: Slow-fast two-DOF Hamiltonian systems -/

section SlowFastAdiabaticInvariant

/-- Canonical `PerturbedHamSystem 2` representing a slow-fast two-degree-of-freedom Hamiltonian
system with conjugate pairs $(p, q)$ and $(y, \varepsilon^{-1} x)$, where $z = (y, x) = (z_0, z_1)$,
$f_p = f_q = 0$, and $f_z = (-\partial_x H_0, \partial_y H_0)$. -/
noncomputable def slowFastHamSystem (H₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ)
    (pC qC : EuclideanSpace ℝ (Fin 2) → ℝ) : PerturbedHamSystem 2 where
  H := H₀
  fp := fun _ _ ↦ 0
  fq := fun _ _ ↦ 0
  fz := fun x _ ↦ WithLp.toLp 2
    ![-partialZ H₀ x (WithLp.toLp 2 ![0, 1]), partialZ H₀ x (WithLp.toLp 2 ![1, 0])]
  saddleP := pC
  saddleQ := qC

/-- Definitional equality for `slowFastHamSystem`. -/
lemma slowFastHamSystem_def (H₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ)
    (pC qC : EuclideanSpace ℝ (Fin 2) → ℝ) :
    slowFastHamSystem H₀ pC qC =
      { H := H₀
        fp := fun _ _ ↦ 0
        fq := fun _ _ ↦ 0
        fz := fun x _ ↦ WithLp.toLp 2
          ![-partialZ H₀ x (WithLp.toLp 2 ![0, 1]), partialZ H₀ x (WithLp.toLp 2 ![1, 0])]
        saddleP := pC
        saddleQ := qC } := rfl

/-- Hamiltonian evaluation of `slowFastHamSystem`. -/
@[simp, grind =]
lemma slowFastHamSystem_H (H₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ)
    (pC qC : EuclideanSpace ℝ (Fin 2) → ℝ) (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 2)) :
    (slowFastHamSystem H₀ pC qC).H x = H₀ x := rfl

/-- Fast momentum perturbation of `slowFastHamSystem` vanishes identically. -/
@[simp, grind =]
lemma slowFastHamSystem_fp (H₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ)
    (pC qC : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    (slowFastHamSystem H₀ pC qC).fp x ε = 0 := rfl

/-- Fast position perturbation of `slowFastHamSystem` vanishes identically. -/
@[simp, grind =]
lemma slowFastHamSystem_fq (H₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ)
    (pC qC : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    (slowFastHamSystem H₀ pC qC).fq x ε = 0 := rfl

/-- Slow perturbation of `slowFastHamSystem` equals $(-\partial_x H_0, \partial_y H_0)$. -/
@[grind =]
lemma slowFastHamSystem_fz (H₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ)
    (pC qC : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    (slowFastHamSystem H₀ pC qC).fz x ε =
      WithLp.toLp 2
        ![-partialZ H₀ x (WithLp.toLp 2 ![0, 1]), partialZ H₀ x (WithLp.toLp 2 ![1, 0])] := rfl

/-- Saddle momentum coordinate of `slowFastHamSystem`. -/
@[simp, grind =]
lemma slowFastHamSystem_saddleP (H₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ)
    (pC qC : EuclideanSpace ℝ (Fin 2) → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    (slowFastHamSystem H₀ pC qC).saddleP z = pC z := rfl

/-- Saddle position coordinate of `slowFastHamSystem`. -/
@[simp, grind =]
lemma slowFastHamSystem_saddleQ (H₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ)
    (pC qC : EuclideanSpace ℝ (Fin 2) → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    (slowFastHamSystem H₀ pC qC).saddleQ z = qC z := rfl

/-- Exact evaluation of the perturbed slow-fast vector field:
$(\dot p, \dot q, \dot y, \dot x) = (-\partial_q H_0, \partial_p H_0, -\varepsilon \partial_x H_0,
\varepsilon \partial_y H_0)$. -/
theorem slowFastHamSystem_perturbedField_eq (H₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ)
    (pC qC : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ε : ℝ) (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 2)) :
    (slowFastHamSystem H₀ pC qC).perturbedField ε x =
      (-partialQ H₀ x, partialP H₀ x,
        WithLp.toLp 2
          ![-ε * partialZ H₀ x (WithLp.toLp 2 ![0, 1]),
            ε * partialZ H₀ x (WithLp.toLp 2 ![1, 0])]) := by
  rw [PerturbedHamSystem.perturbedField_def]
  simp only [slowFastHamSystem_fp, slowFastHamSystem_fq,
    slowFastHamSystem_fz, mul_zero, add_zero]
  ext i
  · rfl
  · rfl
  · fin_cases i <;> simp [smul_eq_mul]

private lemma fderiv_slowFastHamSystem_perturbedField_eq_zero
    (H₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ)
    (pC qC : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ε : ℝ) (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ H₀ x ((slowFastHamSystem H₀ pC qC).perturbedField ε x) = 0 := by
  rw [slowFastHamSystem_perturbedField_eq, fderiv_apply_eq_partials]
  have hvec :
      (WithLp.toLp 2
          ![-ε * partialZ H₀ x (WithLp.toLp 2 ![0, 1]),
            ε * partialZ H₀ x (WithLp.toLp 2 ![1, 0])]) =
        (-ε * partialZ H₀ x (WithLp.toLp 2 ![0, 1])) • WithLp.toLp 2 ![1, 0] +
          (ε * partialZ H₀ x (WithLp.toLp 2 ![1, 0])) • WithLp.toLp 2 ![0, 1] := by
    conv_lhs => rw [vec2_eq_basis (WithLp.toLp 2
      ![-ε * partialZ H₀ x (WithLp.toLp 2 ![0, 1]),
        ε * partialZ H₀ x (WithLp.toLp 2 ![1, 0])])]
    simp
  rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Along any $\varepsilon$-perturbed trajectory $\gamma$ of `slowFastHamSystem`, $H_0(\gamma(t))$
has within-set derivative $0$ at every $t \in I$ where $H_0$ is differentiable at $\gamma(t)$. -/
theorem slowFastHamSystem_hasDerivWithinAt_H_zero
    {H₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    {pC qC : EuclideanSpace ℝ (Fin 2) → ℝ} {ε : ℝ} {I : Set ℝ}
    {γ : ℝ → ℝ × ℝ × EuclideanSpace ℝ (Fin 2)}
    (hγ : (slowFastHamSystem H₀ pC qC).IsPerturbedTrajectory ε I γ)
    {t : ℝ} (ht : t ∈ I) (hH : DifferentiableAt ℝ H₀ (γ t)) :
    HasDerivWithinAt (fun s ↦ H₀ (γ s)) 0 I t := by
  have hcomp := hH.hasFDerivAt.comp_hasDerivWithinAt t (hγ.hasDerivWithinAt ht)
  rwa [fderiv_slowFastHamSystem_perturbedField_eq_zero] at hcomp

/-- Exact energy derivative $\frac{d}{dt} H_0(\gamma(t)) = 0$ at interior times $t$ along any
$\varepsilon$-perturbed trajectory of `slowFastHamSystem`. -/
theorem slowFastHamSystem_hasDerivAt_H_zero
    {H₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    {pC qC : EuclideanSpace ℝ (Fin 2) → ℝ} {ε : ℝ} {I : Set ℝ}
    {γ : ℝ → ℝ × ℝ × EuclideanSpace ℝ (Fin 2)}
    (hγ : (slowFastHamSystem H₀ pC qC).IsPerturbedTrajectory ε I γ)
    {t : ℝ} (ht : t ∈ interior I) (hH : DifferentiableAt ℝ H₀ (γ t)) :
    HasDerivAt (fun s ↦ H₀ (γ s)) 0 t :=
  ((slowFastHamSystem_hasDerivWithinAt_H_zero hγ (interior_subset ht) hH).mono
    interior_subset).hasDerivAt (isOpen_interior.mem_nhds ht)

/-- **Exact energy conservation** in a slow-fast two-DOF Hamiltonian system: on any preconnected
time set $I$, $H_0(\gamma(t)) = H_0(\gamma(t_0))$ along every $\varepsilon$-perturbed
trajectory $\gamma$. -/
theorem slowFastHamSystem_H_eq_const
    {H₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    {pC qC : EuclideanSpace ℝ (Fin 2) → ℝ} {ε : ℝ} {I : Set ℝ}
    {γ : ℝ → ℝ × ℝ × EuclideanSpace ℝ (Fin 2)}
    (hγ : (slowFastHamSystem H₀ pC qC).IsPerturbedTrajectory ε I γ)
    (hI : IsPreconnected I) (hH : ∀ t ∈ I, DifferentiableAt ℝ H₀ (γ t))
    {t t₀ : ℝ} (ht : t ∈ I) (ht₀ : t₀ ∈ I) :
    H₀ (γ t) = H₀ (γ t₀) := by
  have hconv : Convex ℝ I := hI.convex
  have hbound : ‖H₀ (γ t) - H₀ (γ t₀)‖ ≤ 0 * ‖t - t₀‖ :=
    hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun s hs ↦ (slowFastHamSystem_hasDerivWithinAt_H_zero hγ hs (hH s hs)).hasFDerivWithinAt)
      (fun _ _ ↦ by simp) ht₀ ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hbound
  exact hbound

/-- Two-dimensional gradient $\nabla f(y, x) = (\partial_y f, \partial_x f)$ in
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2)$. -/
noncomputable def grad2D (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![fderiv ℝ f z (WithLp.toLp 2 ![1, 0]), fderiv ℝ f z (WithLp.toLp 2 ![0, 1])]

/-- Definitional equality for `grad2D`. -/
lemma grad2D_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    grad2D f = fun z ↦
      WithLp.toLp 2
        ![fderiv ℝ f z (WithLp.toLp 2 ![1, 0]), fderiv ℝ f z (WithLp.toLp 2 ![0, 1])] := rfl

/-- Pointwise evaluation of `grad2D`. -/
@[simp, grind =]
lemma grad2D_apply (f : EuclideanSpace ℝ (Fin 2) → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    grad2D f z =
      WithLp.toLp 2
        ![fderiv ℝ f z (WithLp.toLp 2 ![1, 0]), fderiv ℝ f z (WithLp.toLp 2 ![0, 1])] := rfl

/-- Inner product with `grad2D f z` recovers the Fréchet derivative `fderiv ℝ f z Δz`. -/
lemma inner_grad2D_eq_fderiv (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z Δz : EuclideanSpace ℝ (Fin 2)) :
    ⟪grad2D f z, Δz⟫_ℝ = fderiv ℝ f z Δz := by
  conv_rhs => rw [vec2_eq_basis Δz]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, inner_fin2, grad2D_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Slow saddle vector field $f_{z,C}(y, x) = (-\partial_x h_C, \partial_y h_C)$ associated with
the saddle energy $h_C(y, x)$. -/
noncomputable def fzC2D (hC : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-fderiv ℝ hC z (WithLp.toLp 2 ![0, 1]), fderiv ℝ hC z (WithLp.toLp 2 ![1, 0])]

/-- Definitional equality for `fzC2D`. -/
lemma fzC2D_def (hC : EuclideanSpace ℝ (Fin 2) → ℝ) :
    fzC2D hC = fun z ↦
      WithLp.toLp 2
        ![-fderiv ℝ hC z (WithLp.toLp 2 ![0, 1]), fderiv ℝ hC z (WithLp.toLp 2 ![1, 0])] := rfl

/-- Pointwise evaluation of `fzC2D`. -/
@[simp, grind =]
lemma fzC2D_apply (hC : EuclideanSpace ℝ (Fin 2) → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    fzC2D hC z =
      WithLp.toLp 2
        ![-fderiv ℝ hC z (WithLp.toLp 2 ![0, 1]), fderiv ℝ hC z (WithLp.toLp 2 ![1, 0])] := rfl

/-- Hamiltonian skew-gradient vector $A_j = (\partial_x S_j, -\partial_y S_j)$ in slow variables
$z = (y, x)$. -/
noncomputable def slowFastAVec (S : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![fderiv ℝ S z (WithLp.toLp 2 ![0, 1]), -fderiv ℝ S z (WithLp.toLp 2 ![1, 0])]

/-- Definitional equality for `slowFastAVec`. -/
lemma slowFastAVec_def (S : EuclideanSpace ℝ (Fin 2) → ℝ) :
    slowFastAVec S = fun z ↦
      WithLp.toLp 2
        ![fderiv ℝ S z (WithLp.toLp 2 ![0, 1]), -fderiv ℝ S z (WithLp.toLp 2 ![1, 0])] := rfl

/-- Pointwise evaluation of `slowFastAVec`. -/
@[simp, grind =]
lemma slowFastAVec_apply (S : EuclideanSpace ℝ (Fin 2) → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    slowFastAVec S z =
      WithLp.toLp 2
        ![fderiv ℝ S z (WithLp.toLp 2 ![0, 1]), -fderiv ℝ S z (WithLp.toLp 2 ![1, 0])] := rfl

/-- Exact evaluation of `(slowFastHamSystem H₀ pC qC).fzSaddle z`, proved directly via
`PerturbedHamSystem.hasFDerivAt_saddleEnergy`, giving $(-\partial_x h_C(z), \partial_y h_C(z))$
(with the corrected second component $\partial_y h_C$). -/
theorem slowFastHamSystem_fzSaddle {H₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    {pC qC : EuclideanSpace ℝ (Fin 2) → ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hHC : DifferentiableAt ℝ H₀ ((slowFastHamSystem H₀ pC qC).saddlePt z))
    (hp0 : partialP H₀ ((slowFastHamSystem H₀ pC qC).saddlePt z) = 0)
    (hq0 : partialQ H₀ ((slowFastHamSystem H₀ pC qC).saddlePt z) = 0)
    (hp : DifferentiableAt ℝ pC z) (hq : DifferentiableAt ℝ qC z) :
    (slowFastHamSystem H₀ pC qC).fzSaddle z =
      fzC2D (slowFastHamSystem H₀ pC qC).saddleEnergy z := by
  set S := slowFastHamSystem H₀ pC qC
  have hhC := S.hasFDerivAt_saddleEnergy hHC hp0 hq0 hp hq
  rw [PerturbedHamSystem.fzSaddle_apply, slowFastHamSystem_fz, fzC2D_apply, hhC.fderiv]
  simp only [partialZ_apply]
  rfl

/-- Specialization of `slowFastHamSystem_fzSaddle` at any `S.IsSaddleAt z` point. -/
lemma slowFastHamSystem_fzSaddle_of_isSaddleAt {H₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    {pC qC : EuclideanSpace ℝ (Fin 2) → ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hS : (slowFastHamSystem H₀ pC qC).IsSaddleAt z)
    (hp : DifferentiableAt ℝ pC z) (hq : DifferentiableAt ℝ qC z) :
    (slowFastHamSystem H₀ pC qC).fzSaddle z =
      fzC2D (slowFastHamSystem H₀ pC qC).saddleEnergy z :=
  slowFastHamSystem_fzSaddle hS.differentiableAt hS.partialP_eq_zero hS.partialQ_eq_zero hp hq

/-- Inner product identity $(\nabla S_i \cdot f_{z,C}) = \{S_i, h_C\} = \Theta_i$. -/
theorem inner_grad2D_fzC2D (Sᵢ hC : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    ⟪grad2D Sᵢ z, fzC2D hC z⟫_ℝ = slowFastPoisson Sᵢ hC z := by
  rw [inner_fin2, grad2D_apply, fzC2D_apply, slowFastPoisson_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Inner product identity $(\nabla S_i \cdot A_i) = \{S_i, S_i\} = 0$. -/
theorem inner_grad2D_slowFastAVec_self (Sᵢ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    ⟪grad2D Sᵢ z, slowFastAVec Sᵢ z⟫_ℝ = 0 := by
  rw [inner_fin2, grad2D_apply, slowFastAVec_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Inner product identity $(\nabla S_i \cdot A_3) = -\{S_i, S_3\}$. -/
theorem inner_grad2D_slowFastAVec (Sᵢ S₃ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    ⟪grad2D Sᵢ z, slowFastAVec S₃ z⟫_ℝ = -slowFastPoisson Sᵢ S₃ z := by
  rw [inner_fin2, grad2D_apply, slowFastAVec_apply, slowFastPoisson_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Asymptotic formula for $2\pi J_+$ after crossing the separatrix from $G_3$ to $G_i$ ($i = 1$
or $2$) in a slow-fast two-DOF Hamiltonian system. -/
noncomputable def adiabaticJumpSlowFast
    (Sᵢ_hat3 ε a bᵢ b₃ Θᵢ Θ₃ dᵢ d₃ ξᵢ poissonSiS3 : ℝ) : ℝ :=
  let θᵢ₃ := Θᵢ / Θ₃
  Sᵢ_hat3 +
    ε * Θᵢ * a * (ξᵢ - 1 / 2) * (Real.log (ε * Θᵢ) - 2 * θᵢ₃ * Real.log (ε * Θ₃)) -
    ε * a * Θᵢ * Real.log ((2 * Real.pi) ^ (3 / 2 : ℝ) /
      (Real.Gamma ξᵢ * Real.Gamma (θᵢ₃ * (1 - ξᵢ)) * Real.Gamma (1 - θᵢ₃ * ξᵢ))) -
    ε * Θᵢ * (ξᵢ - 1 / 2) * (bᵢ - θᵢ₃ * b₃) -
    ε * θᵢ₃ * (ξᵢ - 1 / 2) * poissonSiS3 +
    ε * (dᵢ - θᵢ₃ * d₃)

/-- Definitional equality for `adiabaticJumpSlowFast`. -/
lemma adiabaticJumpSlowFast_def
    (Sᵢ_hat3 ε a bᵢ b₃ Θᵢ Θ₃ dᵢ d₃ ξᵢ poissonSiS3 : ℝ) :
    adiabaticJumpSlowFast Sᵢ_hat3 ε a bᵢ b₃ Θᵢ Θ₃ dᵢ d₃ ξᵢ poissonSiS3 =
      let θᵢ₃ := Θᵢ / Θ₃
      Sᵢ_hat3 +
        ε * Θᵢ * a * (ξᵢ - 1 / 2) * (Real.log (ε * Θᵢ) - 2 * θᵢ₃ * Real.log (ε * Θ₃)) -
        ε * a * Θᵢ * Real.log ((2 * Real.pi) ^ (3 / 2 : ℝ) /
          (Real.Gamma ξᵢ * Real.Gamma (θᵢ₃ * (1 - ξᵢ)) * Real.Gamma (1 - θᵢ₃ * ξᵢ))) -
        ε * Θᵢ * (ξᵢ - 1 / 2) * (bᵢ - θᵢ₃ * b₃) -
        ε * θᵢ₃ * (ξᵢ - 1 / 2) * poissonSiS3 +
        ε * (dᵢ - θᵢ₃ * d₃) := rfl

/-- Exact derivation of `adiabaticJumpSlowFast` from $S_i(\hat z_{3,*}) + (\nabla S_i \cdot
\Delta\hat z_*)$ via `slowVarJump` and the Poisson-bracket inner-product identities. -/
theorem adiabaticJumpSlowFast_eq_slowVarJump
    {Sᵢ S₃ hC : EuclideanSpace ℝ (Fin 2) → ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    {Sᵢ_hat3 ε a bᵢ b₃ Θᵢ Θ₃ dᵢ d₃ ξᵢ : ℝ}
    (hΘᵢ_eq : Θᵢ = slowFastPoisson Sᵢ hC z) (hΘᵢ : Θᵢ ≠ 0) :
    Sᵢ_hat3 + ⟪grad2D Sᵢ z, slowVarJump ε a bᵢ b₃ Θᵢ Θ₃ dᵢ d₃ ξᵢ
        (fzC2D hC z) (slowFastAVec Sᵢ z) (slowFastAVec S₃ z)⟫_ℝ =
      adiabaticJumpSlowFast Sᵢ_hat3 ε a bᵢ b₃ Θᵢ Θ₃ dᵢ d₃ ξᵢ (slowFastPoisson Sᵢ S₃ z) := by
  rw [slowVarJump_def]
  simp only [inner_add_right, inner_sub_right, inner_smul_right]
  rw [inner_grad2D_fzC2D, inner_grad2D_slowFastAVec_self, inner_grad2D_slowFastAVec, ← hΘᵢ_eq,
    adiabaticJumpSlowFast_def]
  field_simp [hΘᵢ]
  ring

/-- Exact $2 \times 2$ energy-level Cramer identity expressing $(\nabla S_i \cdot \Delta z)$ in
terms of $(\nabla S_3 \cdot \Delta z)$ and $(\nabla h_C \cdot \Delta z)$ whenever
$\Theta_3 = \{S_3, h_C\} \neq 0$. -/
theorem cramer_grad2D_inner_eq (Sᵢ S₃ hC : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z Δz : EuclideanSpace ℝ (Fin 2)) (hΘ₃ : slowFastPoisson S₃ hC z ≠ 0) :
    let Θᵢ := slowFastPoisson Sᵢ hC z
    let Θ₃ := slowFastPoisson S₃ hC z
    ⟪grad2D Sᵢ z, Δz⟫_ℝ =
      (Θᵢ / Θ₃) * ⟪grad2D S₃ z, Δz⟫_ℝ -
        (slowFastPoisson Sᵢ S₃ z / Θ₃) * ⟪grad2D hC z, Δz⟫_ℝ := by
  intro Θᵢ Θ₃
  have hdet : Θ₃ * ⟪grad2D Sᵢ z, Δz⟫_ℝ =
      Θᵢ * ⟪grad2D S₃ z, Δz⟫_ℝ - slowFastPoisson Sᵢ S₃ z * ⟪grad2D hC z, Δz⟫_ℝ := by
    simp only [Θᵢ, Θ₃, inner_fin2, grad2D_apply, slowFastPoisson_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hΘ₃' : Θ₃ ≠ 0 := hΘ₃
  calc ⟪grad2D Sᵢ z, Δz⟫_ℝ = (Θ₃ * ⟪grad2D Sᵢ z, Δz⟫_ℝ) / Θ₃ := by
        field_simp [hΘ₃']
    _ = (Θᵢ * ⟪grad2D S₃ z, Δz⟫_ℝ - slowFastPoisson Sᵢ S₃ z * ⟪grad2D hC z, Δz⟫_ℝ) / Θ₃ := by
        rw [hdet]
    _ = (Θᵢ / Θ₃) * ⟪grad2D S₃ z, Δz⟫_ℝ -
          (slowFastPoisson Sᵢ S₃ z / Θ₃) * ⟪grad2D hC z, Δz⟫_ℝ := by
        ring

/-- Specialization of `cramer_grad2D_inner_eq` on the level set $\nabla h_C \cdot \Delta z = 0$
with $\nabla S_3 \cdot \Delta z = 2\pi J_- - S_3(z)$, yielding `adiabaticOuterAreaApprox`. -/
theorem cramer_adiabaticOuterAreaApprox_eq (Sᵢ S₃ hC : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z Δz : EuclideanSpace ℝ (Fin 2)) {twoPiJMinus : ℝ}
    (hΘ₃ : slowFastPoisson S₃ hC z ≠ 0)
    (hhC : ⟪grad2D hC z, Δz⟫_ℝ = 0)
    (hS3 : ⟪grad2D S₃ z, Δz⟫_ℝ = twoPiJMinus - S₃ z) :
    Sᵢ z + ⟪grad2D Sᵢ z, Δz⟫_ℝ =
      adiabaticOuterAreaApprox (Sᵢ z) (S₃ z)
        (slowFastPoisson Sᵢ hC z / slowFastPoisson S₃ hC z) twoPiJMinus := by
  rw [cramer_grad2D_inner_eq Sᵢ S₃ hC z Δz hΘ₃, hhC, hS3, mul_zero, sub_zero,
    adiabaticOuterAreaApprox_def]

/-- First-order linear Taylor remainder bound for $|f(z_1) - (f(z_0) + \langle\nabla f(z_0), z_1 -
z_0\rangle)|$ when $\|Df(z) - Df(z_0)\| \le M$ along the segment from $z_0$ to $z_1$. -/
theorem abs_sub_grad2D_inner_le {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z₀ z₁ : EuclideanSpace ℝ (Fin 2)} {M : ℝ}
    (hf : ∀ z ∈ segment ℝ z₀ z₁, DifferentiableAt ℝ f z)
    (hM : ∀ z ∈ segment ℝ z₀ z₁, ‖fderiv ℝ f z - fderiv ℝ f z₀‖ ≤ M) :
    |f z₁ - (f z₀ + ⟪grad2D f z₀, z₁ - z₀⟫_ℝ)| ≤ M * ‖z₁ - z₀‖ := by
  let Δz := z₁ - z₀
  let g : ℝ → ℝ := fun t ↦ f (z₀ + t • Δz) - t * ⟪grad2D f z₀, Δz⟫_ℝ
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, z₀ + t • Δz ∈ segment ℝ z₀ z₁ := fun t ht ↦ by
    rw [segment_eq_image_lineMap]
    refine ⟨t, ht, ?_⟩
    rw [AffineMap.lineMap_apply_module]
    simp only [Δz, sub_smul, one_smul]
    module
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g ((fderiv ℝ f (z₀ + t • Δz) - fderiv ℝ f z₀) Δz) t := by
    intro t ht
    have hline : HasDerivAt (fun s : ℝ ↦ z₀ + s • Δz) Δz t := by
      have h0 := (hasDerivAt_const t z₀).add ((hasDerivAt_id t).smul_const Δz)
      exact h0.congr_deriv (by simp)
    have hcomp := (hf _ (hseg t ht)).hasFDerivAt.comp_hasDerivAt t hline
    have hlin := (hasDerivAt_id t).mul_const ⟪grad2D f z₀, Δz⟫_ℝ
    refine (hcomp.sub hlin).congr_deriv ?_
    simp only [FunLike.coe_sub, Pi.sub_apply, inner_grad2D_eq_fderiv, one_mul]
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(fderiv ℝ f (z₀ + t • Δz) - fderiv ℝ f z₀) Δz| ≤ M * ‖z₁ - z₀‖ := by
    intro t ht
    have hle := ContinuousLinearMap.le_opNorm (fderiv ℝ f (z₀ + t • Δz) - fderiv ℝ f z₀) Δz
    have hM' := hM _ (hseg t ht)
    have hmul : ‖fderiv ℝ f (z₀ + t • Δz) - fderiv ℝ f z₀‖ * ‖Δz‖ ≤ M * ‖Δz‖ :=
      mul_le_mul_of_nonneg_right hM' (norm_nonneg Δz)
    exact (Real.norm_eq_abs _ ▸ hle).trans hmul
  have hres := abs_sub_le_of_hasDerivAt_bound hg hbd
  convert hres using 2
  simp only [g, Δz, one_smul, add_sub_cancel, zero_smul, add_zero, zero_mul, sub_zero]
  ring

/-- Quadratic Taylor remainder bound for $|f(z_1) - (f(z_0) + \langle\nabla f(z_0), z_1 -
z_0\rangle)|$ when $\|Df(z) - Df(z_0)\| \le L \|z - z_0\|$ along the segment from $z_0$ to
$z_1$. -/
theorem abs_sub_grad2D_inner_quad_le {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z₀ z₁ : EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hf : ∀ z ∈ segment ℝ z₀ z₁, DifferentiableAt ℝ f z)
    (hL : ∀ z ∈ segment ℝ z₀ z₁, ‖fderiv ℝ f z - fderiv ℝ f z₀‖ ≤ L * ‖z - z₀‖) :
    |f z₁ - (f z₀ + ⟪grad2D f z₀, z₁ - z₀⟫_ℝ)| ≤ L / 2 * ‖z₁ - z₀‖ ^ 2 := by
  let Δz := z₁ - z₀
  let g : ℝ → ℝ := fun t ↦ f (z₀ + t • Δz) - t * ⟪grad2D f z₀, Δz⟫_ℝ
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, z₀ + t • Δz ∈ segment ℝ z₀ z₁ := fun t ht ↦ by
    rw [segment_eq_image_lineMap]
    refine ⟨t, ht, ?_⟩
    rw [AffineMap.lineMap_apply_module]
    simp only [Δz, sub_smul, one_smul]
    module
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g ((fderiv ℝ f (z₀ + t • Δz) - fderiv ℝ f z₀) Δz) t := by
    intro t ht
    have hline : HasDerivAt (fun s : ℝ ↦ z₀ + s • Δz) Δz t := by
      have h0 := (hasDerivAt_const t z₀).add ((hasDerivAt_id t).smul_const Δz)
      exact h0.congr_deriv (by simp)
    have hcomp := (hf _ (hseg t ht)).hasFDerivAt.comp_hasDerivAt t hline
    have hlin := (hasDerivAt_id t).mul_const ⟪grad2D f z₀, Δz⟫_ℝ
    refine (hcomp.sub hlin).congr_deriv ?_
    simp only [FunLike.coe_sub, Pi.sub_apply, inner_grad2D_eq_fderiv, one_mul]
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(fderiv ℝ f (z₀ + t • Δz) - fderiv ℝ f z₀) Δz| ≤ (L * ‖z₁ - z₀‖ ^ 2) * t := by
    intro t ht
    have hle := ContinuousLinearMap.le_opNorm (fderiv ℝ f (z₀ + t • Δz) - fderiv ℝ f z₀) Δz
    have hL' := hL _ (hseg t ht)
    rw [show z₀ + t • Δz - z₀ = t • Δz by abel, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1] at hL'
    calc |(fderiv ℝ f (z₀ + t • Δz) - fderiv ℝ f z₀) Δz|
        ≤ ‖fderiv ℝ f (z₀ + t • Δz) - fderiv ℝ f z₀‖ * ‖Δz‖ := Real.norm_eq_abs _ ▸ hle
      _ ≤ (L * (t * ‖Δz‖)) * ‖Δz‖ := mul_le_mul_of_nonneg_right hL' (norm_nonneg Δz)
      _ = (L * ‖z₁ - z₀‖ ^ 2) * t := by simp only [Δz]; ring
  have hres := abs_sub_le_of_hasDerivAt_linear_bound hg hbd
  convert hres using 1
  · congr 1
    simp only [g, Δz, one_smul, add_sub_cancel, zero_smul, add_zero, zero_mul, sub_zero]
    ring
  · ring

private lemma abs_slowFastOuterAreaApprox_sub_core
    {Sᵢ S₃ hC : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z_star zHat₃ : EuclideanSpace ℝ (Fin 2)} {Eᵢ E₃ Eh twoPiJMinus : ℝ}
    (hΘ₃ : slowFastPoisson S₃ hC z_star ≠ 0)
    (hRi : |Sᵢ zHat₃ - (Sᵢ z_star + ⟪grad2D Sᵢ z_star, zHat₃ - z_star⟫_ℝ)| ≤ Eᵢ)
    (hR3 : |S₃ zHat₃ - (S₃ z_star + ⟪grad2D S₃ z_star, zHat₃ - z_star⟫_ℝ)| ≤ E₃)
    (hRh : |hC zHat₃ - (hC z_star + ⟪grad2D hC z_star, zHat₃ - z_star⟫_ℝ)| ≤ Eh) :
    let Θᵢ := slowFastPoisson Sᵢ hC z_star
    let Θ₃ := slowFastPoisson S₃ hC z_star
    let θᵢ₃ := Θᵢ / Θ₃
    let c := slowFastPoisson Sᵢ S₃ z_star / Θ₃
    |Sᵢ zHat₃ - adiabaticOuterAreaApprox (Sᵢ z_star) (S₃ z_star) θᵢ₃ twoPiJMinus| ≤
      Eᵢ + |θᵢ₃| * E₃ + |c| * Eh + |θᵢ₃| * |twoPiJMinus - S₃ zHat₃| +
        |c| * |hC zHat₃ - hC z_star| := by
  intro Θᵢ Θ₃ θᵢ₃ c
  let Δz := zHat₃ - z_star
  let Rᵢ := Sᵢ zHat₃ - (Sᵢ z_star + ⟪grad2D Sᵢ z_star, Δz⟫_ℝ)
  let R₃ := S₃ zHat₃ - (S₃ z_star + ⟪grad2D S₃ z_star, Δz⟫_ℝ)
  let Rh := hC zHat₃ - (hC z_star + ⟪grad2D hC z_star, Δz⟫_ℝ)
  have hcramer := cramer_grad2D_inner_eq Sᵢ S₃ hC z_star Δz hΘ₃
  have hsplit : Sᵢ zHat₃ - adiabaticOuterAreaApprox (Sᵢ z_star) (S₃ z_star) θᵢ₃ twoPiJMinus =
      Rᵢ - θᵢ₃ * R₃ + c * Rh - θᵢ₃ * (twoPiJMinus - S₃ zHat₃) - c * (hC zHat₃ - hC z_star) := by
    rw [adiabaticOuterAreaApprox_def]
    simp only [Rᵢ, R₃, Rh, θᵢ₃, c, Θᵢ, Θ₃] at hcramer ⊢
    linarith [hcramer]
  rw [hsplit]
  have h1 : |Rᵢ - θᵢ₃ * R₃ + c * Rh - θᵢ₃ * (twoPiJMinus - S₃ zHat₃) - c * (hC zHat₃ - hC z_star)| ≤
      |Rᵢ| + |θᵢ₃| * |R₃| + |c| * |Rh| + |θᵢ₃| * |twoPiJMinus - S₃ zHat₃| +
        |c| * |hC zHat₃ - hC z_star| := by
    have htri1 := abs_sub (Rᵢ - θᵢ₃ * R₃ + c * Rh - θᵢ₃ * (twoPiJMinus - S₃ zHat₃))
      (c * (hC zHat₃ - hC z_star))
    have htri2 := abs_sub (Rᵢ - θᵢ₃ * R₃ + c * Rh) (θᵢ₃ * (twoPiJMinus - S₃ zHat₃))
    have htri3 := abs_add_le (Rᵢ - θᵢ₃ * R₃) (c * Rh)
    have htri4 := abs_sub Rᵢ (θᵢ₃ * R₃)
    simp only [abs_mul] at htri1 htri2 htri3 htri4
    linarith
  calc _ ≤ _ := h1
    _ ≤ Eᵢ + |θᵢ₃| * E₃ + |c| * Eh + |θᵢ₃| * |twoPiJMinus - S₃ zHat₃| +
          |c| * |hC zHat₃ - hC z_star| := by
        gcongr

/-- First-order Taylor error bound for the slow-fast outer area substitution
$S_i(\hat z_{3,*}) \simeq S_i(z_*) + \theta_{i3}(2\pi J_- - S_3(z_*))$ on $C^1$ maps with bounded
derivative oscillation along the segment $[z_*, \hat z_{3,*}]$. -/
theorem abs_slowFastOuterAreaApprox_sub_linear_le
    {Sᵢ S₃ hC : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z_star zHat₃ : EuclideanSpace ℝ (Fin 2)} {Mᵢ M₃ Mh twoPiJMinus : ℝ}
    (hΘ₃ : slowFastPoisson S₃ hC z_star ≠ 0)
    (hSi : ∀ z ∈ segment ℝ z_star zHat₃, DifferentiableAt ℝ Sᵢ z)
    (hS3 : ∀ z ∈ segment ℝ z_star zHat₃, DifferentiableAt ℝ S₃ z)
    (hhC : ∀ z ∈ segment ℝ z_star zHat₃, DifferentiableAt ℝ hC z)
    (hMi : ∀ z ∈ segment ℝ z_star zHat₃, ‖fderiv ℝ Sᵢ z - fderiv ℝ Sᵢ z_star‖ ≤ Mᵢ)
    (hM3 : ∀ z ∈ segment ℝ z_star zHat₃, ‖fderiv ℝ S₃ z - fderiv ℝ S₃ z_star‖ ≤ M₃)
    (hMh : ∀ z ∈ segment ℝ z_star zHat₃, ‖fderiv ℝ hC z - fderiv ℝ hC z_star‖ ≤ Mh) :
    let Θᵢ := slowFastPoisson Sᵢ hC z_star
    let Θ₃ := slowFastPoisson S₃ hC z_star
    let θᵢ₃ := Θᵢ / Θ₃
    let c := slowFastPoisson Sᵢ S₃ z_star / Θ₃
    |Sᵢ zHat₃ - adiabaticOuterAreaApprox (Sᵢ z_star) (S₃ z_star) θᵢ₃ twoPiJMinus| ≤
      (Mᵢ + |θᵢ₃| * M₃ + |c| * Mh) * ‖zHat₃ - z_star‖ +
        |θᵢ₃| * |twoPiJMinus - S₃ zHat₃| + |c| * |hC zHat₃ - hC z_star| := by
  have hcore := abs_slowFastOuterAreaApprox_sub_core hΘ₃ (twoPiJMinus := twoPiJMinus)
    (abs_sub_grad2D_inner_le hSi hMi) (abs_sub_grad2D_inner_le hS3 hM3)
    (abs_sub_grad2D_inner_le hhC hMh)
  refine hcore.trans_eq ?_
  ring

/-- Quadratic error bound for the slow-fast outer area substitution
$S_i(\hat z_{3,*}) \simeq S_i(z_*) + \theta_{i3}(2\pi J_- - S_3(z_*))$ on maps with Lipschitz
Fréchet derivatives, combining `cramer_grad2D_inner_eq` and quadratic Taylor remainders for
$S_i, S_3, h_C$. -/
theorem abs_slowFastOuterAreaApprox_sub_le
    {Sᵢ S₃ hC : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z_star zHat₃ : EuclideanSpace ℝ (Fin 2)} {Lᵢ L₃ Lh twoPiJMinus : ℝ}
    (hΘ₃ : slowFastPoisson S₃ hC z_star ≠ 0)
    (hSi : ∀ z ∈ segment ℝ z_star zHat₃, DifferentiableAt ℝ Sᵢ z)
    (hS3 : ∀ z ∈ segment ℝ z_star zHat₃, DifferentiableAt ℝ S₃ z)
    (hhC : ∀ z ∈ segment ℝ z_star zHat₃, DifferentiableAt ℝ hC z)
    (hLi : ∀ z ∈ segment ℝ z_star zHat₃, ‖fderiv ℝ Sᵢ z - fderiv ℝ Sᵢ z_star‖ ≤ Lᵢ * ‖z - z_star‖)
    (hL3 : ∀ z ∈ segment ℝ z_star zHat₃, ‖fderiv ℝ S₃ z - fderiv ℝ S₃ z_star‖ ≤ L₃ * ‖z - z_star‖)
    (hLh : ∀ z ∈ segment ℝ z_star zHat₃, ‖fderiv ℝ hC z - fderiv ℝ hC z_star‖ ≤ Lh * ‖z - z_star‖) :
    let Θᵢ := slowFastPoisson Sᵢ hC z_star
    let Θ₃ := slowFastPoisson S₃ hC z_star
    let θᵢ₃ := Θᵢ / Θ₃
    let c := slowFastPoisson Sᵢ S₃ z_star / Θ₃
    |Sᵢ zHat₃ - adiabaticOuterAreaApprox (Sᵢ z_star) (S₃ z_star) θᵢ₃ twoPiJMinus| ≤
      (Lᵢ + |θᵢ₃| * L₃ + |c| * Lh) / 2 * ‖zHat₃ - z_star‖ ^ 2 +
        |θᵢ₃| * |twoPiJMinus - S₃ zHat₃| + |c| * |hC zHat₃ - hC z_star| := by
  have hcore := abs_slowFastOuterAreaApprox_sub_core hΘ₃ (twoPiJMinus := twoPiJMinus)
    (abs_sub_grad2D_inner_quad_le hSi hLi) (abs_sub_grad2D_inner_quad_le hS3 hL3)
    (abs_sub_grad2D_inner_quad_le hhC hLh)
  refine hcore.trans_eq ?_
  ring

end SlowFastAdiabaticInvariant

/-! ### Joint intended-domain non-vacuity and remaining source discrepancies -/

section JointWitnessesAndErrata

/-- Joint intended-domain non-vacuity witness instantiating `adiabaticJumpTimeDep`,
`adiabaticJumpTimeDep_eq_taylor`, and `tendsto_adiabaticJumpTimeDep_zero` on
`asymmDuffingSystem` at $\tau = 0$, verifying that the saddle hypothesis, homoclinic orbits,
positive area rates $\Theta_1 = 8/3$, $\Theta_2 = 4/3$, $\Theta_3 = 4$, logarithmic period constant
$b_1 = b_2 = \ln 16$, $a = 1 \neq 0$, and crossing parameter $0 < \xi_2 < 1$ are jointly
satisfied. -/
theorem asymmDuffing_joint_witness :
    let Θ₁ := deriv asymmArea₁ 0
    let Θ₂ := deriv asymmArea₂ 0
    let Θ₃ := deriv asymmArea₃ 0
    let b₁ := Real.log 16
    let b₂ := Real.log 16
    let b₃ := b₁ + b₂
    let a : ℝ := 1
    let ξ₂ : ℝ := 1 / 4
    let S₂₀ := asymmArea₂ 0
    asymmDuffingSystem.IsSaddleAt 0 ∧
      asymmDuffingSystem.IsPerturbedTrajectory 0 Set.univ (asymmRightOrbit 0) ∧
      (∀ t : ℝ, asymmDuffingSystem.relEnergy (asymmRightOrbit 0 t) = 0) ∧
      asymmDuffingSystem.IsPerturbedTrajectory 0 Set.univ (asymmLeftOrbit 0) ∧
      (∀ t : ℝ, asymmDuffingSystem.relEnergy (asymmLeftOrbit 0 t) = 0) ∧
      0 < Θ₁ ∧ 0 < Θ₂ ∧ 0 < Θ₃ ∧ Θ₁ = 8 / 3 ∧ Θ₂ = 4 / 3 ∧ Θ₃ = 4 ∧ Θ₃ = Θ₁ + Θ₂ ∧
      Tendsto (fun r ↦ duffingLoopPeriod 1 (-r) + Real.log r) (𝓝[>] 0) (𝓝 (Real.log 16)) ∧
      a ≠ 0 ∧ 0 < ξ₂ ∧ ξ₂ < 1 ∧
      (∀ ε : ℝ, S₂₀ + Θ₂ * slowTimeShift ε a b₂ b₃ Θ₂ Θ₃ 0 0 ξ₂ =
        adiabaticJumpTimeDep S₂₀ ε a b₂ b₃ Θ₂ Θ₃ 0 0 ξ₂) ∧
      Tendsto (fun ε : ℝ ↦ adiabaticJumpTimeDep S₂₀ ε a b₂ b₃ Θ₂ Θ₃ 0 0 ξ₂) (𝓝[>] 0) (𝓝 S₂₀) := by
  have hsad := (asymmDuffingSystem_isSaddleAt 0).1
  have hR := asymmRightOrbit_spec 0
  have hL := asymmLeftOrbit_spec 0
  have hrates := asymmArea_rates 0
  have hper := tendsto_duffingLoopPeriod_add_log
  refine ⟨hsad, hR.1, hR.2.1, hL.1, hL.2.1, hrates.1, hrates.2.1, hrates.2.2.1, hrates.2.2.2.1,
    hrates.2.2.2.2.1, hrates.2.2.2.2.2, by linarith [hrates.2.2.2.1, hrates.2.2.2.2.1,
    hrates.2.2.2.2.2], hper, one_ne_zero, by norm_num, by norm_num, ?_, ?_⟩
  · intro ε
    exact adiabaticJumpTimeDep_eq_taylor (hrates.2.1).ne'
  · exact tendsto_adiabaticJumpTimeDep_zero (asymmArea₂ 0) 1 (Real.log 16)
      (Real.log 16 + Real.log 16) hrates.2.1 (by linarith [hrates.2.2.2.2.1, hrates.2.2.2.2.2])
      0 0 (by norm_num) (by norm_num)

/-- Joint intended-domain non-vacuity witness instantiating `adiabaticJumpSlowFast_eq_slowVarJump`
and `cramer_grad2D_inner_eq` on `slowFastDuffingSystem` at $z = 0$, verifying the hyperbolic saddle,
both homoclinic orbits, positive Poisson brackets $\Theta_1 = \Theta_2 = 2\sqrt{2} > 0$,
$\Theta_3 = 4\sqrt{2} > 0$, and the exact slow saddle velocity `fzC2D`. -/
theorem slowFastDuffing_joint_witness :
    let S₁ := slowFastArea
    let S₃ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ 2 * slowFastArea z
    let hC := slowFastDuffingSystem.saddleEnergy
    let Θ₁ := slowFastPoisson S₁ hC 0
    let Θ₃ := slowFastPoisson S₃ hC 0
    slowFastDuffingSystem.IsSaddleAt 0 ∧
      slowFastDuffingSystem.IsPerturbedTrajectory 0 Set.univ slowFastZeroOrbitPos ∧
      (∀ t : ℝ, slowFastDuffingSystem.relEnergy (slowFastZeroOrbitPos t) = 0) ∧
      slowFastDuffingSystem.IsPerturbedTrajectory 0 Set.univ slowFastZeroOrbitNeg ∧
      (∀ t : ℝ, slowFastDuffingSystem.relEnergy (slowFastZeroOrbitNeg t) = 0) ∧
      Θ₁ = 2 * Real.sqrt 2 ∧ 0 < Θ₁ ∧ Θ₃ = 4 * Real.sqrt 2 ∧ 0 < Θ₃ ∧
      slowFastPoisson S₁ S₃ 0 = 0 ∧
      slowFastDuffingSystem.fzSaddle 0 = fzC2D hC 0 ∧
      (∀ ε a b₁ b₃ d₁ d₃ ξ₁ : ℝ,
        S₁ 0 + ⟪grad2D S₁ 0, slowVarJump ε a b₁ b₃ Θ₁ Θ₃ d₁ d₃ ξ₁
            (fzC2D hC 0) (slowFastAVec S₁ 0) (slowFastAVec S₃ 0)⟫_ℝ =
          adiabaticJumpSlowFast (S₁ 0) ε a b₁ b₃ Θ₁ Θ₃ d₁ d₃ ξ₁ (slowFastPoisson S₁ S₃ 0)) ∧
      (∀ Δz : EuclideanSpace ℝ (Fin 2),
        ⟪grad2D S₁ 0, Δz⟫_ℝ =
          (Θ₁ / Θ₃) * ⟪grad2D S₃ 0, Δz⟫_ℝ -
            (slowFastPoisson S₁ S₃ 0 / Θ₃) * ⟪grad2D hC 0, Δz⟫_ℝ) := by
  have hpos := slowFastZeroOrbitPos_spec
  have hneg := slowFastZeroOrbitNeg_spec
  obtain ⟨hP1, hP1_pos⟩ := slowFastPoisson_area_saddleEnergy (z := 0) (by simp)
  simp only [PiLp.zero_apply, add_zero] at hP1 hP1_pos
  have hS3_deriv : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * slowFastArea z) 0 =
      (2 : ℝ) • fderiv ℝ slowFastArea 0 := by
    have hd : DifferentiableAt ℝ slowFastArea (0 : EuclideanSpace ℝ (Fin 2)) := by
      refine DifferentiableAt.mul (differentiableAt_const _) ?_
      have hα : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 + z.ofLp 0 + z.ofLp 1)
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
            EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (0 : EuclideanSpace ℝ (Fin 2)) :=
        ((((hasFDerivAt_const (2 : ℝ) (0 : EuclideanSpace ℝ (Fin 2))).add
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).add
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv
          (ContinuousLinearMap.ext fun _ ↦ by simp)
      have hr : HasDerivAt (fun t : ℝ ↦ t ^ (3 / 2 : ℝ))
          ((3 / 2 : ℝ) * (2 : ℝ) ^ (3 / 2 - 1 : ℝ)) (2 + (0 : EuclideanSpace ℝ (Fin 2)).ofLp 0 +
            (0 : EuclideanSpace ℝ (Fin 2)).ofLp 1) := by
        simpa using Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (Or.inl (by norm_num))
      exact (hr.comp_hasFDerivAt 0 hα).differentiableAt
    exact (hd.hasFDerivAt.const_mul 2).fderiv
  have hP3 : slowFastPoisson (fun z ↦ 2 * slowFastArea z) slowFastDuffingSystem.saddleEnergy 0 =
      4 * Real.sqrt 2 := by
    rw [slowFastPoisson_apply, hS3_deriv]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hP1' : fderiv ℝ slowFastArea 0 (WithLp.toLp 2 ![0, 1]) *
        fderiv ℝ slowFastDuffingSystem.saddleEnergy 0 (WithLp.toLp 2 ![1, 0]) -
        fderiv ℝ slowFastArea 0 (WithLp.toLp 2 ![1, 0]) *
          fderiv ℝ slowFastDuffingSystem.saddleEnergy 0 (WithLp.toLp 2 ![0, 1]) =
        2 * Real.sqrt 2 := by
      simpa [slowFastPoisson_apply] using hP1
    linarith
  have hP3_pos : 0 < slowFastPoisson (fun z ↦ 2 * slowFastArea z)
      slowFastDuffingSystem.saddleEnergy 0 := by
    rw [hP3]; positivity
  have hP13 : slowFastPoisson slowFastArea (fun z ↦ 2 * slowFastArea z) 0 = 0 := by
    rw [slowFastPoisson_apply, hS3_deriv]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have hfzC : slowFastDuffingSystem.fzSaddle 0 = fzC2D slowFastDuffingSystem.saddleEnergy 0 := by
    have hhC : fderiv ℝ slowFastDuffingSystem.saddleEnergy 0 =
        (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
      have heq : slowFastDuffingSystem.saddleEnergy =
          fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * z.ofLp 0 + z.ofLp 1 :=
        funext slowFastDuffingSystem_saddleEnergy
      rw [heq]
      exact ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := 0)).const_mul 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := 0))).fderiv
    rw [slowFastDuffingSystem_fzSaddle, fzC2D_apply, hhC]
    ext i
    fin_cases i <;> simp
  refine ⟨slowFastDuffingSystem_isSaddleAt_zero, hpos.1, hpos.2.1, hneg.1, hneg.2.1, hP1, hP1_pos,
    hP3, hP3_pos, hP13, hfzC, ?_, ?_⟩
  · intro ε a b₁ b₃ d₁ d₃ ξ₁
    exact adiabaticJumpSlowFast_eq_slowVarJump rfl hP1_pos.ne'
  · intro Δz
    exact cramer_grad2D_inner_eq _ _ _ 0 Δz hP3_pos.ne'

/-- Misprinted time-dependent adiabatic invariant jump formula lacking the factor $\varepsilon$
on $-\Theta_i(\xi_i - 1/2)(b_i - \theta_{i3} b_3)$. -/
noncomputable def adiabaticJumpTimeDepMisprint
    (Sᵢ_hat3 ε a bᵢ b₃ Θᵢ Θ₃ dᵢ d₃ ξᵢ : ℝ) : ℝ :=
  let θᵢ₃ := Θᵢ / Θ₃
  Sᵢ_hat3 +
    ε * a * Θᵢ * (ξᵢ - 1 / 2) * (Real.log (ε * Θᵢ) - 2 * θᵢ₃ * Real.log (ε * Θ₃)) -
    ε * a * Θᵢ * Real.log ((2 * Real.pi) ^ (3 / 2 : ℝ) /
      (Real.Gamma ξᵢ * Real.Gamma (θᵢ₃ * (1 - ξᵢ)) * Real.Gamma (1 - θᵢ₃ * ξᵢ))) -
    Θᵢ * (ξᵢ - 1 / 2) * (bᵢ - θᵢ₃ * b₃) +
    ε * (dᵢ - θᵢ₃ * d₃)

/-- Definitional equality for `adiabaticJumpTimeDepMisprint`. -/
lemma adiabaticJumpTimeDepMisprint_def (Sᵢ_hat3 ε a bᵢ b₃ Θᵢ Θ₃ dᵢ d₃ ξᵢ : ℝ) :
    adiabaticJumpTimeDepMisprint Sᵢ_hat3 ε a bᵢ b₃ Θᵢ Θ₃ dᵢ d₃ ξᵢ =
      let θᵢ₃ := Θᵢ / Θ₃
      Sᵢ_hat3 +
        ε * a * Θᵢ * (ξᵢ - 1 / 2) * (Real.log (ε * Θᵢ) - 2 * θᵢ₃ * Real.log (ε * Θ₃)) -
        ε * a * Θᵢ * Real.log ((2 * Real.pi) ^ (3 / 2 : ℝ) /
          (Real.Gamma ξᵢ * Real.Gamma (θᵢ₃ * (1 - ξᵢ)) * Real.Gamma (1 - θᵢ₃ * ξᵢ))) -
        Θᵢ * (ξᵢ - 1 / 2) * (bᵢ - θᵢ₃ * b₃) +
        ε * (dᵢ - θᵢ₃ * d₃) := rfl

/-- Exact discrepancy between `adiabaticJumpTimeDepMisprint` and `adiabaticJumpTimeDep`. -/
theorem adiabaticJumpTimeDepMisprint_sub (Sᵢ_hat3 ε a bᵢ b₃ Θᵢ Θ₃ dᵢ d₃ ξᵢ : ℝ) :
    adiabaticJumpTimeDepMisprint Sᵢ_hat3 ε a bᵢ b₃ Θᵢ Θ₃ dᵢ d₃ ξᵢ -
        adiabaticJumpTimeDep Sᵢ_hat3 ε a bᵢ b₃ Θᵢ Θ₃ dᵢ d₃ ξᵢ =
      -(1 - ε) * Θᵢ * (ξᵢ - 1 / 2) * (bᵢ - (Θᵢ / Θ₃) * b₃) := by
  rw [adiabaticJumpTimeDepMisprint_def, adiabaticJumpTimeDep_def]
  ring

/-- Counterexample on `asymmDuffingSystem` at $\tau = 0$, $i = 2$, $\xi_2 = 1/4$ refuting the
omission of $\varepsilon$ in the $-\Theta_i(\xi_i - 1/2)(b_i - \theta_{i3} b_3)$ term: the exact
discrepancy equals $(1 - \varepsilon)\ln(16)/9 > 0$ for $0 < \varepsilon < 1$, so the misprinted
expression fails to tend to $S_2(0)$ as $\varepsilon \to 0^+$. -/
theorem erratum_adiabaticJumpTimeDep_missing_eps_witness :
    let Θ₂ := deriv asymmArea₂ 0
    let Θ₃ := deriv asymmArea₃ 0
    let b₂ := Real.log 16
    let b₃ := 2 * Real.log 16
    let S₂₀ := asymmArea₂ 0
    (∀ ε : ℝ,
      adiabaticJumpTimeDepMisprint S₂₀ ε 1 b₂ b₃ Θ₂ Θ₃ 0 0 (1 / 4) -
          adiabaticJumpTimeDep S₂₀ ε 1 b₂ b₃ Θ₂ Θ₃ 0 0 (1 / 4) =
        (1 - ε) * (Real.log 16 / 9)) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 →
        0 < adiabaticJumpTimeDepMisprint S₂₀ ε 1 b₂ b₃ Θ₂ Θ₃ 0 0 (1 / 4) -
          adiabaticJumpTimeDep S₂₀ ε 1 b₂ b₃ Θ₂ Θ₃ 0 0 (1 / 4)) ∧
      ¬ Tendsto (fun ε : ℝ ↦ adiabaticJumpTimeDepMisprint S₂₀ ε 1 b₂ b₃ Θ₂ Θ₃ 0 0 (1 / 4))
        (𝓝[>] 0) (𝓝 S₂₀) := by
  have hrates := asymmArea_rates 0
  have hΘ₂ : deriv asymmArea₂ 0 = 4 / 3 := hrates.2.2.2.2.1
  have hΘ₃ : deriv asymmArea₃ 0 = 4 := hrates.2.2.2.2.2
  have hdisc : ∀ ε : ℝ,
      adiabaticJumpTimeDepMisprint (asymmArea₂ 0) ε 1 (Real.log 16) (2 * Real.log 16)
          (deriv asymmArea₂ 0) (deriv asymmArea₃ 0) 0 0 (1 / 4) -
        adiabaticJumpTimeDep (asymmArea₂ 0) ε 1 (Real.log 16) (2 * Real.log 16)
          (deriv asymmArea₂ 0) (deriv asymmArea₃ 0) 0 0 (1 / 4) =
      (1 - ε) * (Real.log 16 / 9) := by
    intro ε
    rw [adiabaticJumpTimeDepMisprint_sub, hΘ₂, hΘ₃]
    ring
  refine ⟨hdisc, ?_, ?_⟩
  · intro ε hε0 hε1
    rw [hdisc ε]
    have hlog : 0 < Real.log 16 := Real.log_pos (by norm_num)
    exact mul_pos (sub_pos.mpr hε1) (by positivity)
  · intro hlim
    have htrue := tendsto_adiabaticJumpTimeDep_zero (asymmArea₂ 0) 1 (Real.log 16)
      (2 * Real.log 16) hrates.2.1 (by linarith [hΘ₂, hΘ₃]) 0 0
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
    have hsub : Tendsto (fun ε : ℝ ↦
        adiabaticJumpTimeDepMisprint (asymmArea₂ 0) ε 1 (Real.log 16) (2 * Real.log 16)
            (deriv asymmArea₂ 0) (deriv asymmArea₃ 0) 0 0 (1 / 4) -
          adiabaticJumpTimeDep (asymmArea₂ 0) ε 1 (Real.log 16) (2 * Real.log 16)
            (deriv asymmArea₂ 0) (deriv asymmArea₃ 0) 0 0 (1 / 4))
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [sub_self] using hlim.sub htrue
    have hdiff : Tendsto (fun ε : ℝ ↦ (1 - ε) * (Real.log 16 / 9)) (𝓝[>] 0) (𝓝 0) :=
      hsub.congr fun ε ↦ hdisc ε
    have hlim2 : Tendsto (fun ε : ℝ ↦ (1 - ε) * (Real.log 16 / 9))
        (𝓝[>] 0) (𝓝 (Real.log 16 / 9)) := by
      have h0 : Tendsto (fun ε : ℝ ↦ (1 - ε) * (Real.log 16 / 9)) (𝓝 0)
          (𝓝 ((1 - 0) * (Real.log 16 / 9))) :=
        ((tendsto_const_nhds.sub tendsto_id).mul_const _)
      simpa using h0.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have heq := tendsto_nhds_unique hdiff hlim2
    have hlog : 0 < Real.log 16 := Real.log_pos (by norm_num)
    linarith

/-- Counterexample on `asymmDuffingSystem` at $\tau = 0$ refuting the misprint $\xi_3 = h_0 /
\Theta_3$ (omitting $\varepsilon$): the cancellation $-h_0 / \Theta_3 + \varepsilon \xi_3 = 0$
fails for every $\varepsilon \neq 1$, and at $\Theta_3 = 4, h_0 = 1/2, \varepsilon = 1/4$ the
unsimplified and simplified outer expansions disagree by $-(3/16 + \ln 2 / 16) < 0$. -/
theorem erratum_xi3_missing_eps_witness :
    (∀ ε h₀ Θ₃ : ℝ, ε ≠ 1 → h₀ ≠ 0 → Θ₃ ≠ 0 →
      -h₀ / Θ₃ + ε * (h₀ / Θ₃) = (ε - 1) * h₀ / Θ₃ ∧
        -h₀ / Θ₃ + ε * (h₀ / Θ₃) ≠ 0) ∧
    (let Θ₁ := deriv asymmArea₁ 0
     let Θ₂ := deriv asymmArea₂ 0
     let Θ₃ := deriv asymmArea₃ 0
     let θ₁₃ := Θ₁ / Θ₃
     let θ₂₃ := Θ₂ / Θ₃
     let a : ℝ := 1
     let b₁ := Real.log 16
     let b₂ := Real.log 16
     let b₃ := b₁ + b₂
     let d₃ : ℝ := 0
     let fzC := asymmDuffingSystem.fzSaddle 0
     let A₁ : EuclideanSpace ℝ (Fin 1) := 0
     let A₂ : EuclideanSpace ℝ (Fin 1) := 0
     let A₃ : EuclideanSpace ℝ (Fin 1) := 0
     let h₀ : ℝ := 1 / 2
     let ε : ℝ := 1 / 4
     let ξ₃True := h₀ / (ε * Θ₃)
     let ξ₃Mis := h₀ / Θ₃
     let outerUnsimplified (ξ : ℝ) : EuclideanSpace ℝ (Fin 1) :=
       -(1 / Θ₃) • ((-2 * a * (h₀ * Real.log h₀ - h₀) + b₃ * h₀) • fzC + h₀ • A₃) +
         (2 * ε * a *
           (-1 / 2 * Real.log (2 * Real.pi / (Real.Gamma ξ * Real.Gamma (ξ + θ₁₃))) +
             ξ + (-ξ + 1 / 2 * θ₂₃) * Real.log ξ)) • fzC -
         (ε / 2 * a * (θ₂₃ - θ₁₃) * Real.log h₀) • fzC -
         (ε / 2 * ((θ₁₃ * b₂ - θ₂₃ * b₁) + 2 * d₃ / Θ₃)) • fzC +
         (ε / 4 * (θ₂₃ - θ₁₃)) • A₃ + (ε / 4) • (A₁ - A₂)
     let outerSimplified (ξ : ℝ) : EuclideanSpace ℝ (Fin 1) :=
       -(1 / Θ₃) • ((-2 * a * h₀ * Real.log (ε * Θ₃) + b₃ * h₀) • fzC + h₀ • A₃) +
         (2 * ε * a *
           (-1 / 2 * Real.log (2 * Real.pi / (Real.Gamma ξ * Real.Gamma (ξ + θ₁₃))) +
             1 / 2 * θ₂₃ * Real.log ξ)) • fzC -
         (ε / 2 * a * (θ₂₃ - θ₁₃) * Real.log h₀) • fzC -
         (ε / 2 * ((θ₁₃ * b₂ - θ₂₃ * b₁) + 2 * d₃ / Θ₃)) • fzC +
         (ε / 4 * (θ₂₃ - θ₁₃)) • A₃ + (ε / 4) • (A₁ - A₂);
     -h₀ / Θ₃ + ε * ξ₃True = 0 ∧
       -h₀ / Θ₃ + ε * ξ₃Mis = -3 / 32 ∧
       outerUnsimplified ξ₃True = outerSimplified ξ₃True ∧
       (outerUnsimplified ξ₃Mis - outerSimplified ξ₃Mis).ofLp 0 = -(3 / 16 + Real.log 2 / 16) ∧
       outerUnsimplified ξ₃Mis ≠ outerSimplified ξ₃Mis) := by
  refine ⟨?_, ?_⟩
  · intro ε h₀ Θ₃ hε hh₀ hΘ₃
    have heq : -h₀ / Θ₃ + ε * (h₀ / Θ₃) = (ε - 1) * h₀ / Θ₃ := by ring
    refine ⟨heq, ?_⟩
    rw [heq]
    exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hε) hh₀) hΘ₃
  · intro Θ₁ Θ₂ Θ₃ θ₁₃ θ₂₃ a b₁ b₂ b₃ d₃ fzC A₁ A₂ A₃ h₀ ε ξ₃True ξ₃Mis
      outerUnsimplified outerSimplified
    have hrates := asymmArea_rates 0
    have hΘ₃ : deriv asymmArea₃ 0 = 4 := hrates.2.2.2.2.2
    have hlog_18 : Real.log (1 / 8 : ℝ) = -3 * Real.log 2 := by
      rw [show (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℤ) by norm_num, Real.log_zpow]
      norm_num
    have hlog_12 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num, Real.log_zpow]
      norm_num
    have hfz : (asymmDuffingSystem.fzSaddle 0).ofLp 0 = 1 := by
      rw [asymmDuffingSystem_fzSaddle]
      simp
    have hdiff : (outerUnsimplified ξ₃Mis - outerSimplified ξ₃Mis).ofLp 0 =
        -(3 / 16 + Real.log 2 / 16) := by
      dsimp only [outerUnsimplified, outerSimplified, ξ₃Mis, Θ₁, Θ₂, Θ₃, θ₁₃, θ₂₃, a, b₁, b₂,
        b₃, d₃, fzC, A₁, A₂, A₃, h₀, ε]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
        sub_zero, mul_zero, add_zero]
      rw [hΘ₃, hfz]
      norm_num
      rw [hlog_18, hlog_12]
      ring
    refine ⟨?_, ?_, ?_, hdiff, ?_⟩
    · dsimp only [ξ₃True, Θ₃, h₀, ε]
      rw [hΘ₃]
      norm_num
    · dsimp only [ξ₃Mis, Θ₃, h₀, ε]
      rw [hΘ₃]
      norm_num
    · ext i
      fin_cases i
      dsimp only [outerUnsimplified, outerSimplified, ξ₃True, Θ₁, Θ₂, Θ₃, θ₁₃, θ₂₃, a, b₁, b₂,
        b₃, d₃, fzC, A₁, A₂, A₃, h₀, ε]
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
        sub_zero, mul_zero, add_zero]
      rw [hΘ₃]
      norm_num
      ring
    · intro heq
      rw [heq, sub_self, PiLp.zero_apply] at hdiff
      have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
      linarith

/-- Connection between `DuffingWitness.erratum_innerAvgUh1_blowup` and `asymmDuffingSystem` at
$\tau = 1$: the scaled single-loop period asymptotics (`tendsto_duffingLoopPeriod_add_log_scaled`)
yield distinct constants $b_1 = \ln(16 / e^{-2})$ and $b_2 = \ln(16 / e^{-1})$ for the left and
right wells, so the misprinted inner $u_{h,1}$ denominator fails to match the $O(\sqrt{|h|})$
bound for any $d_2 \neq 0$. -/
theorem erratum_asymmDuffing_b1_ne_b2 :
    let b₁ := Real.log (16 / Real.exp (-2))
    let b₂ := Real.log (16 / Real.exp (-1))
    Tendsto (fun r ↦ duffingLoopPeriod (Real.exp (-2)) (-r) + Real.log r) (𝓝[>] 0) (𝓝 b₁) ∧
      Tendsto (fun r ↦ duffingLoopPeriod (Real.exp (-1)) (-r) + Real.log r) (𝓝[>] 0) (𝓝 b₂) ∧
      b₁ - b₂ = 1 ∧ b₁ ≠ b₂ ∧
      ∀ {d₂ : ℝ}, d₂ ≠ 0 →
        Tendsto (fun h : ℝ ↦ |innerAvgUh1 1 b₁ d₂ h - innerAvgUh1 1 b₂ d₂ h| / Real.sqrt |h|)
          (𝓝[<] 0) atTop ∧
          ¬ ∃ C : ℝ, ∀ᶠ h in 𝓝[<] (0 : ℝ),
            |innerAvgUh1 1 b₁ d₂ h - innerAvgUh1 1 b₂ d₂ h| ≤ C * Real.sqrt |h| := by
  intro b₁ b₂
  have hb1 : b₁ = Real.log 16 + 2 := by
    simp only [b₁]
    rw [Real.log_div (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hb2 : b₂ = Real.log 16 + 1 := by
    simp only [b₂]
    rw [Real.log_div (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hdiff : b₁ - b₂ = 1 := by rw [hb1, hb2]; ring
  have hne : b₁ ≠ b₂ := fun heq ↦ by rw [heq, sub_self] at hdiff; norm_num at hdiff
  refine ⟨tendsto_duffingLoopPeriod_add_log_scaled (Real.exp_pos _),
    tendsto_duffingLoopPeriod_add_log_scaled (Real.exp_pos _), hdiff, hne, ?_⟩
  intro d₂ hd₂
  have hblow := erratum_innerAvgUh1_blowup (a := 1) (b₁ := b₁) (b₂ := b₂) (d₂ := d₂)
    one_ne_zero hne hd₂
  refine ⟨hblow, fun ⟨C, hC⟩ ↦ ?_⟩
  obtain ⟨_, hgt, hle⟩ := ((hblow.eventually_gt_atTop C).and
    (((eventually_nhdsWithin_of_forall fun _ hh ↦ hh).and hC).mono fun _ ⟨hh, hle⟩ ↦
      (div_le_iff₀ (Real.sqrt_pos.mpr (abs_pos.mpr hh.ne))).mpr hle)).exists
  linarith

end JointWitnessesAndErrata

end Papers.arxiv_2306_05765
