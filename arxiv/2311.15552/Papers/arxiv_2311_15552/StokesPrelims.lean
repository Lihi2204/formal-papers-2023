module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Stan, "Role of partial functionals
   in the study of variational systems", arXiv:2311.15552 (v1),
   https://arxiv.org/abs/2311.15552v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.PDE.SteadyNavierStokes.SobolevVelocity
public import Papers.arxiv_2311_15552.EllipticPrelims
public import Papers.arxiv_2311_15552.Nemytskii

import PaperLib.Analysis.EllipticBoundarySystems.BogovskiiGluing
import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum

/-!
# Stationary Stokes-Type Equation, First Dirichlet Eigenvalue, and De Rham Pressure Recovery

This module formalizes, under standard Lean axioms, the stationary Stokes-type preliminaries from
Subsection 1.4 of Andrei Stan, *"Role of partial functionals in the study of variational systems"*
(`arXiv:2311.15552v1`), together with the Bochner `L²(Ω'; ℝ^N)` projection and Riesz forcing lift
used in the coupled Stokes application of Subsection 3.2:

1. **Shifted Stokes energy bilinear form and norm**: defines `stokesBilinForm`, `stokesInner`, and
   `stokesNorm` representing `(v, w)_V = ∫_{Ω'} ∇v : ∇w + μ ∫_{Ω'} v · w` and `|v|_V = √(v, v)_V`
   on the solenoidal Sobolev subspace `V(Ω') = solenoidalH10Submodule Ω'`, and proves positive
   definiteness `isInnerProductForm_stokesBilinForm` on bounded domains for `μ ≥ 0`.
2. **First Dirichlet eigenvalue**: defines `dirichletFirstEigenvalue Ω'` via the Rayleigh quotient
   on `H¹₀(Ω')^N = SobolevH10Vec Ω'`, establishes the sharp Rayleigh–Poincaré inequality
   `dirichletFirstEigenvalue_mul_l2_sq_le_grad_sq`, and proves strict positivity and eigenpair
   attainment `exists_dirichletFirstEigenvalue_eigenpair` on nonempty bounded open domains via
   Rellich–Kondrachov compactness and compact self-adjoint spectral theory.
3. **Repaired Stokes `L²`–energy Poincaré inequality and unit-ball counterexample**: proves the
   sharp squared and unsquared bounds `‖v‖_{(L²)^N}² ≤ (1 / (λ₁ + μ)) |v|_V²` and
   `‖v‖_{(L²)^N} ≤ (1 / √(λ₁ + μ)) |v|_V`, and constructs an explicit solenoidal velocity witness
   on the open unit ball `unitBall3` in `ℝ³` refuting the un-square-rooted bound
   `‖v‖_{(L²)³} ≤ (1 / (λ₁ + μ)) |v|_V`.
4. **Complete Stokes energy Hilbert space, Riesz isomorphism, and Bochner `L²` lift**: constructs
   the concrete complete Hilbert space `StokesEnergySpace hb hμ`, its continuous linear equivalence
   `stokesEnergyEquivSolenoidal` with `solenoidalH10Submodule Ω'`, the Bochner `L²(Ω'; ℝ^N)` value
   projection `stokesEnergyValueCLM`, the Riesz solution operators `stokesEnergySolutionOp` and
   `stokesSolutionOp`, the `L²(Ω'; ℝ^N) → (H¹₀(Ω')^N)'` duality embedding `l2VecToSobolevDual`,
   and the solenoidal Riesz lift `stokesEnergyL2Lift`.
5. **De Rham zero-mean `L²` pressure recovery**: proves unique recovery of a zero-mean pressure
   `p ∈ L²₀(Ω')` on connected bounded Lipschitz domains via Bogovskii's divergence right-inverse
   (`existsUnique_stokes_pressure`, `existsUnique_stokes_weak_solution_with_pressure`,
   `existsUnique_stokes_pressure_of_stokesEnergyL2Lift`) and verifies all domain hypotheses on
   `unitBall3`.

## Main declarations

* Shifted Stokes form and norm: `stokesBilinForm`, `stokesInner`, `stokesInner_def`,
  `stokesInner_apply`, `stokesInner_comm`, `stokesInner_self_eq`, `stokesInner_self_nonneg`,
  `isInnerProductForm_stokesBilinForm`, `stokesNorm`, `stokesNorm_def`, `stokesNorm_nonneg`,
  `stokesNorm_zero`, `stokesNorm_smul`, `stokesNorm_neg`, `stokesNorm_sq_of_nonneg`,
  `stokesNorm_sq`, `stokesNorm_le_sqrt_one_add_mul_norm`.
* First Dirichlet eigenvalue and repaired Stokes Poincaré estimates: `dirichletFirstEigenvalue`,
  `dirichletFirstEigenvalue_def`, `dirichletFirstEigenvalue_nonneg`,
  `dirichletFirstEigenvalue_mul_l2_sq_le_grad_sq`, `exists_dirichletFirstEigenvalue_eigenpair`,
  `dirichletFirstEigenvalue_pos`, `stokes_l2_sq_le_inv_add_mul_stokesNorm_sq_of_pos`,
  `stokes_l2_sq_le_inv_add_mul_stokesNorm_sq`, `stokes_l2_le_one_div_sqrt_add_mul_stokesNorm`,
  `not_forall_stokes_l2_le_inv_add_mul_stokesNorm_ball3`.
* Stokes energy Hilbert space, Riesz solution operator, and `L²` lift: `StokesEnergySpace`,
  `stokesEnergySpace_inner`, `stokesEnergySpace_norm`, `stokesEnergyEquivSolenoidal`,
  `instCompleteStokesEnergySpace`, `unitBall3StokesEnergySpace`,
  `nontrivial_unitBall3StokesEnergySpace`, `stokesEnergyValueCLM`,
  `norm_stokesEnergyValueCLM_eq`, `norm_stokesEnergyValueCLM_sq_le`,
  `norm_stokesEnergyValueCLM_le`, `stokesEnergySolutionOp`, `stokesSolutionOp`,
  `existsUnique_stokesInner_eq`, `stokesNorm_stokesSolutionOp_eq_dualNorm`,
  `stokesNorm_stokesSolutionOp_le_dualNorm`, `l2VecToSobolevDual`, `stokesEnergyL2Lift`,
  `inner_stokesEnergyL2Lift_left`, `stokesInner_val_stokesEnergyL2Lift`.
* De Rham pressure recovery and unit-ball witness: `existsUnique_stokes_pressure`,
  `existsUnique_stokes_weak_solution_with_pressure`,
  `existsUnique_stokes_pressure_of_stokesEnergyL2Lift`, `isBoundedLipschitzDomain_unitBall3`,
  `isConnected_unitBall3`, `existsUnique_stokes_weak_solution_with_pressure_unitBall3`.

## Source correspondence

Read against `elsarticle-template-harv.tex` (`arXiv:2311.15552v1`):

* Subsection 1.4 (, lines 263–279): `stokesBilinForm`, `stokesInner`,
  `stokesNorm`, `isInnerProductForm_stokesBilinForm`, `StokesEnergySpace`,
  `stokesEnergyEquivSolenoidal`, `stokesEnergyValueCLM`.
* Subsection 1.4 (Poincaré inequality and first Dirichlet eigenvalue, lines 280–283):
  `dirichletFirstEigenvalue`, `dirichletFirstEigenvalue_mul_l2_sq_le_grad_sq`,
  `exists_dirichletFirstEigenvalue_eigenpair`, `dirichletFirstEigenvalue_pos`,
  `stokes_l2_sq_le_inv_add_mul_stokesNorm_sq`, `stokes_l2_le_one_div_sqrt_add_mul_stokesNorm`,
  `not_forall_stokes_l2_le_inv_add_mul_stokesNorm_ball3`.
* Subsection 1.4 (, De Rham remark, Riesz solution operator `S`,
  lines 285–309): `stokesEnergySolutionOp`, `stokesSolutionOp`, `existsUnique_stokesInner_eq`,
  `stokesNorm_stokesSolutionOp_eq_dualNorm`, `stokesNorm_stokesSolutionOp_le_dualNorm`,
  `l2VecToSobolevDual`, `stokesEnergyL2Lift`, `existsUnique_stokes_pressure`,
  `existsUnique_stokes_weak_solution_with_pressure`,
  `existsUnique_stokes_pressure_of_stokesEnergyL2Lift`,
  `existsUnique_stokes_weak_solution_with_pressure_unitBall3`.

## Formalization Notes

* Subsection 1.4, unnumbered display on line 281 of `arXiv:2311.15552v1` (also noting the boundary
  symbol typo `\textbf{v} = 0 \text{ on } \Omega^\prime` for `\partial\Omega^\prime` on line 269,
  clarified on line 283): the text states `|v|_{(L²)^N} ≤ (1 / (λ₁ + μ)) |v|_V` for all `v ∈ V`,
  omitting the square root on `λ₁ + μ`. Because
  `|v|_V² = ‖∇v‖_{(L²)^{N×N}}² + μ ‖v‖_{(L²)^N}² ≥ (λ₁ + μ) ‖v‖_{(L²)^N}²`, the squared estimate
  holds with factor `1 / (λ₁ + μ)` (`stokes_l2_sq_le_inv_add_mul_stokesNorm_sq`), whereas taking
  square roots gives `|v|_{(L²)^N} ≤ (1 / √(λ₁ + μ)) |v|_V`
  (`stokes_l2_le_one_div_sqrt_add_mul_stokesNorm`). On the open unit ball in `ℝ³`,
  `not_forall_stokes_l2_le_inv_add_mul_stokesNorm_ball3` exhibits `μ > 0` and a nonzero solenoidal
  field `v ∈ V(B(0, 1))` for which the un-square-rooted bound does not hold.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_15552

open Bornology Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Abstract Spectral, Inf-Sup Pressure, and Arithmetic Helpers -/

section AbstractStokesHelpers

private lemma inner_comm_real {E : Type} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : ⟪x, y⟫_ℝ = ⟪y, x⟫_ℝ :=
  real_inner_comm y x

private lemma inner_self_sq_real {E : Type} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) : ⟪x, x⟫_ℝ = ‖x‖ ^ 2 :=
  real_inner_self_eq_norm_sq x

private lemma inner_zero_right_real {E : Type} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) : ⟪x, (0 : E)⟫_ℝ = 0 :=
  inner_zero_right x

private lemma completeSpace_of_continuousLinearEquiv {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (e : X ≃L[ℝ] Y) : CompleteSpace X := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨w, hw⟩ :=
    cauchySeq_tendsto_of_complete (e.toContinuousLinearMap.uniformContinuous.comp_cauchySeq hu)
  refine ⟨e.symm w, ?_⟩
  exact (e.symm.continuous.continuousAt.tendsto.comp hw).congr
    fun k ↦ e.symm_apply_apply (u k)

private lemma isCoercive_of_norm_sq_le {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {B : V →L[ℝ] V →L[ℝ] ℝ} {C : ℝ} (hC : 0 < C) (h : ∀ u : V, C * ‖u‖ ^ 2 ≤ B u u) :
    IsCoercive B := by
  refine ⟨C, hC, fun u ↦ ?_⟩
  rw [mul_assoc, ← sq]
  exact h u

private lemma rayleigh_quotient_nonneg {V H G : Type*}
    [SeminormedAddCommGroup H] [SeminormedAddCommGroup G] (grad : V → G) (val : V → H) :
    ∀ q ∈ {q : ℝ | ∃ v : V, val v ≠ 0 ∧ q = ‖grad v‖ ^ 2 / ‖val v‖ ^ 2}, 0 ≤ q := by
  rintro q ⟨v, -, rfl⟩
  exact div_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma abstract_rayleigh_mul_sq_le {V H G : Type*}
    [NormedAddCommGroup H] [SeminormedAddCommGroup G] (grad : V → G) (val : V → H) (v : V) :
    sInf {q : ℝ | ∃ w : V, val w ≠ 0 ∧ q = ‖grad w‖ ^ 2 / ‖val w‖ ^ 2} * ‖val v‖ ^ 2 ≤
      ‖grad v‖ ^ 2 := by
  by_cases hv : val v = 0
  · rw [hv, norm_zero, sq, mul_zero, mul_zero]
    exact sq_nonneg _
  · have hpos : 0 < ‖val v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    rw [← le_div_iff₀ hpos]
    exact csInf_le ⟨0, rayleigh_quotient_nonneg grad val⟩ ⟨v, hv, rfl⟩

private lemma abstract_rayleigh_firstEigenvalue {V H G : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (grad : V →L[ℝ] G) (val : V →L[ℝ] H) (hnt : Nontrivial V)
    (hval_inj : Function.Injective val) (hval_comp : IsCompactOperator val)
    {c : ℝ} (hc : 0 < c) (hpoinc : ∀ u : V, c * ‖u‖ ≤ ‖grad u‖) :
    let lam₁ := sInf {q : ℝ | ∃ v : V, val v ≠ 0 ∧ q = ‖grad v‖ ^ 2 / ‖val v‖ ^ 2}
    0 < lam₁ ∧
    ∃ u₁ : V, u₁ ≠ 0 ∧ ‖grad u₁‖ ^ 2 / ‖val u₁‖ ^ 2 = lam₁ ∧
      ∀ w : V, ⟪grad u₁, grad w⟫_ℝ = lam₁ * ⟪val u₁, val w⟫_ℝ := by
  intro lam₁
  let B : V →L[ℝ] V →L[ℝ] ℝ := (innerSL ℝ).bilinearComp grad grad
  have hB_app (u w : V) : B u w = ⟪grad u, grad w⟫_ℝ := by
    rw [ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply]
  have hB : IsCoercive B := by
    refine isCoercive_of_norm_sq_le (sq_pos_of_pos hc) fun u ↦ ?_
    rw [hB_app, real_inner_self_eq_norm_sq, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg u)) (hpoinc u) 2
  have hsymm : ∀ u w : V, B u w = B w u := fun u w ↦ by
    rw [hB_app, hB_app, real_inner_comm]
  obtain ⟨w₀, hw₀⟩ := @exists_ne V hnt 0
  have hval_ne : val ≠ 0 := fun h0 ↦ hw₀ (hval_inj (by
    have h1 : val w₀ = 0 := DFunLike.congr_fun h0 w₀
    exact h1.trans (map_zero val).symm))
  let S := hB.formSolutionOperator val
  have hS_pos : 0 < ‖S‖ := norm_pos_iff.mpr (hB.formSolutionOperator_ne_zero hval_ne)
  obtain ⟨u₁, hu₁_ne, hu₁_eq⟩ :=
    hB.exists_ne_zero_forall_apply_eq_inv_norm_smul_inner hval_comp hsymm hval_ne
  have hJu₁_ne : val u₁ ≠ 0 :=
    hB.apply_ne_zero_of_forall_apply_eq_smul_inner val hu₁_ne hu₁_eq
  have hJu₁_sq_pos : 0 < ‖val u₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hJu₁_ne)
  have hu₁_rayleigh : ‖grad u₁‖ ^ 2 / ‖val u₁‖ ^ 2 = ‖S‖⁻¹ := by
    have hself := hu₁_eq u₁
    rw [hB_app, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hself
    rw [hself, mul_div_cancel_right₀ _ hJu₁_sq_pos.ne']
  have hleast : IsLeast
      {q : ℝ | ∃ v : V, val v ≠ 0 ∧ q = ‖grad v‖ ^ 2 / ‖val v‖ ^ 2} ‖S‖⁻¹ := by
    refine ⟨⟨u₁, hJu₁_ne, hu₁_rayleigh.symm⟩, ?_⟩
    rintro q ⟨v, hv_ne, rfl⟩
    have hJv_sq_pos : 0 < ‖val v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    let z := hB.formSolutionMap val (val v)
    have hcs : ‖val v‖ ^ 2 ≤ ‖grad z‖ * ‖grad v‖ := by
      have hBzv : B z v = ‖val v‖ ^ 2 := by
        rw [hB.apply_formSolutionMap, real_inner_self_eq_norm_sq]
      rw [← hBzv, hB_app]
      exact real_inner_le_norm _ _
    have hcs_sq : (‖val v‖ ^ 2) ^ 2 ≤ ‖grad z‖ ^ 2 * ‖grad v‖ ^ 2 :=
      (pow_le_pow_left₀ (sq_nonneg _) hcs 2).trans_eq (mul_pow _ _ 2)
    have hBzz : ‖grad z‖ ^ 2 ≤ ‖S‖ * ‖val v‖ ^ 2 := by
      have hid : ‖grad z‖ ^ 2 = ⟪val v, S (val v)⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq, ← hB_app]
        exact (hB.inner_formSolutionOperator_self val (val v)).symm
      rw [hid]
      calc ⟪val v, S (val v)⟫_ℝ ≤ ‖val v‖ * ‖S (val v)‖ := real_inner_le_norm _ _
        _ ≤ ‖val v‖ * (‖S‖ * ‖val v‖) :=
            mul_le_mul_of_nonneg_left (S.le_opNorm (val v)) (norm_nonneg _)
        _ = ‖S‖ * ‖val v‖ ^ 2 := by ring
    have hcomb : (‖val v‖ ^ 2) ^ 2 ≤ (‖S‖ * ‖val v‖ ^ 2) * ‖grad v‖ ^ 2 :=
      hcs_sq.trans (mul_le_mul_of_nonneg_right hBzz (sq_nonneg _))
    have hdiv : ‖val v‖ ^ 2 ≤ ‖S‖ * ‖grad v‖ ^ 2 :=
      le_of_mul_le_mul_right (by linarith) hJv_sq_pos
    rw [le_div_iff₀ hJv_sq_pos, inv_mul_le_iff₀ hS_pos]
    exact hdiv
  have hlam_eq : lam₁ = ‖S‖⁻¹ := hleast.csInf_eq
  refine ⟨hlam_eq ▸ inv_pos.mpr hS_pos, u₁, hu₁_ne, hu₁_rayleigh.trans hlam_eq.symm, fun w ↦ ?_⟩
  rw [hlam_eq, ← hB_app]
  exact hu₁_eq w

private lemma abstract_stokes_pressure {V Q H G : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    [SeminormedAddCommGroup G] [InnerProductSpace ℝ G]
    (grad : V →L[ℝ] G) (val : V →L[ℝ] H) (div : V →L[ℝ] Q) (hQ : CompleteSpace Q)
    (B : Q →L[ℝ] V) (hB : ∀ g : Q, div (B g) = g)
    (μ : ℝ) (f : StrongDual ℝ V) (u : V)
    (hsol : ∀ w : V, div w = 0 → ⟪grad u, grad w⟫_ℝ + μ * ⟪val u, val w⟫_ℝ = f w) :
    ∃! p : Q, ∀ w : V, ⟪grad u, grad w⟫_ℝ + μ * ⟪val u, val w⟫_ℝ - ⟪p, div w⟫_ℝ = f w := by
  let L : StrongDual ℝ V :=
    (innerSL ℝ (grad u)).comp grad + μ • ((innerSL ℝ (val u)).comp val) - f
  have hL (w : V) : L w = ⟪grad u, grad w⟫_ℝ + μ * ⟪val u, val w⟫_ℝ - f w := by
    simp [L]
  let toDualQ := @InnerProductSpace.toDual ℝ Q _ _ _ hQ
  let p : Q := toDualQ.symm (L.comp B)
  have hp (g : Q) : ⟪p, g⟫_ℝ = L (B g) :=
    @InnerProductSpace.toDual_symm_apply ℝ Q _ _ _ hQ g (L.comp B)
  refine ⟨p, fun w ↦ ?_, fun q hq ↦ ?_⟩
  · have h0 : L (w - B (div w)) = 0 := by
      rw [hL]
      exact sub_eq_zero.mpr (hsol _ (by rw [map_sub, hB, sub_self]))
    rw [map_sub, ← hp (div w)] at h0
    linarith [hL w]
  · apply ext_inner_right ℝ
    intro g
    have hqg := hq (B g)
    rw [hB g] at hqg
    have hLBg := hL (B g)
    linarith [hp g]

private lemma l2_sq_le_inv_add_of_rayleigh {lam μ valNorm gradNorm sn : ℝ}
    (hpos : 0 < lam + μ) (hray : lam * valNorm ^ 2 ≤ gradNorm ^ 2)
    (hsn : sn = Real.sqrt (gradNorm ^ 2 + μ * valNorm ^ 2)) :
    valNorm ^ 2 ≤ (1 / (lam + μ)) * sn ^ 2 := by
  have hlow : (lam + μ) * valNorm ^ 2 ≤ gradNorm ^ 2 + μ * valNorm ^ 2 := by linarith
  have hnonneg : 0 ≤ gradNorm ^ 2 + μ * valNorm ^ 2 :=
    (mul_nonneg hpos.le (sq_nonneg _)).trans hlow
  rw [hsn, Real.sq_sqrt hnonneg, one_div, le_inv_mul_iff₀ hpos]
  exact hlow

private lemma l2_le_one_div_sqrt_of_sq {c valNorm sn : ℝ}
    (hc : 0 < c) (hsn : 0 ≤ sn) (hsq : valNorm ^ 2 ≤ (1 / c) * sn ^ 2) :
    valNorm ≤ (1 / Real.sqrt c) * sn := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) hsn)
  rwa [mul_pow, div_pow, one_pow, Real.sq_sqrt hc.le]

private lemma exists_shift_refuting_unsquared_bound {lam vn gn : ℝ}
    (hlam : 0 < lam) (hvn : 0 < vn) :
    ∃ μ : ℝ, 0 < μ ∧ ¬ (vn ≤ (1 / (lam + μ)) * Real.sqrt (gn ^ 2 + μ * vn ^ 2)) := by
  let a : ℝ := vn ^ 2
  let g : ℝ := gn ^ 2
  have ha : 0 < a := sq_pos_of_pos hvn
  let μ : ℝ := g / a + 2
  have hμ_ge : 2 ≤ μ := by dsimp [μ]; linarith [div_nonneg (sq_nonneg gn) ha.le]
  have hμ_pos : 0 < μ := by linarith
  refine ⟨μ, hμ_pos, fun hle ↦ ?_⟩
  have hden : 0 < lam + μ := by linarith
  have hmul : (lam + μ) * vn ≤ Real.sqrt (g + μ * a) := by
    rwa [one_div, le_inv_mul_iff₀ hden] at hle
  have hsq : (lam + μ) ^ 2 * a ≤ g + μ * a := by
    have h1 := pow_le_pow_left₀ (by positivity) hmul 2
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at h1
  have hga : g = (μ - 2) * a := by dsimp [μ]; field_simp [ha.ne']; ring
  have hquad : (2 * μ - 2) * a < (lam + μ) ^ 2 * a :=
    mul_lt_mul_of_pos_right (by nlinarith [sq_nonneg (μ - 1), sq_nonneg lam]) ha
  linarith

private lemma ne_zero_of_apply_ne_zero {X Y : Type*} [Zero X] [Zero Y] (L : X → Y)
    (h0 : L 0 = 0) (hinj : Function.Injective L) {x : X} (hx : x ≠ 0) : L x ≠ 0 :=
  fun hLx ↦ hx (hinj (hLx.trans h0.symm))

private lemma sqrt_grad_add_l2_le {μ g vn un : ℝ} (hμ : 0 ≤ μ) (hg : 0 ≤ g) (hvn : 0 ≤ vn)
    (hun : 0 ≤ un) (hgu : g ≤ un) (hvu : vn ≤ un) :
    Real.sqrt (g ^ 2 + μ * vn ^ 2) ≤ Real.sqrt (1 + μ) * un := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hun)
  rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  have hg2 : g ^ 2 ≤ un ^ 2 := pow_le_pow_left₀ hg hgu 2
  have hv2 : vn ^ 2 ≤ un ^ 2 := pow_le_pow_left₀ hvn hvu 2
  nlinarith

private lemma sqrt_poincare_stokes_lower {C μ un gn vn sn : ℝ}
    (hC : 0 < C) (hμ : 0 ≤ μ) (hsn_nn : 0 ≤ sn) (hp : C * un ^ 2 ≤ gn ^ 2)
    (hsn_sq : sn ^ 2 = gn ^ 2 + μ * vn ^ 2) :
    Real.sqrt C * un ≤ sn := by
  refine le_of_sq_le_sq ?_ hsn_nn
  rw [mul_pow, Real.sq_sqrt hC.le, hsn_sq]
  linarith [mul_nonneg hμ (sq_nonneg vn)]

end AbstractStokesHelpers

/-! ### 2. Stationary Stokes Form, First Eigenvalue, Energy Space, and De Rham Pressure -/

section StationaryStokes

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

variable {N : ℕ}

/-! #### Shifted Stokes bilinear form and energy norm -/

/-- Shifted Stokes algebraic bilinear form on the divergence-free velocity space
`TauCeti.PDE.solenoidalH10Submodule Ω'`. -/
def stokesBilinForm (Ω' : Opens (EuclideanSpace ℝ (Fin N))) (μ : ℝ) :
    TauCeti.PDE.solenoidalH10Submodule Ω' →ₗ[ℝ]
      TauCeti.PDE.solenoidalH10Submodule Ω' →ₗ[ℝ] ℝ :=
  LinearMap.compl₁₂ (TauCeti.PDE.velocityGradForm Ω' + μ • TauCeti.PDE.velocityL2Form Ω')
    (TauCeti.PDE.solenoidalH10Submodule Ω').subtype
    (TauCeti.PDE.solenoidalH10Submodule Ω').subtype

/-- Definitional unfolding of `stokesBilinForm`. -/
theorem stokesBilinForm_def (Ω' : Opens (EuclideanSpace ℝ (Fin N))) (μ : ℝ) :
    stokesBilinForm Ω' μ =
      LinearMap.compl₁₂ (TauCeti.PDE.velocityGradForm Ω' + μ • TauCeti.PDE.velocityL2Form Ω')
        (TauCeti.PDE.solenoidalH10Submodule Ω').subtype
        (TauCeti.PDE.solenoidalH10Submodule Ω').subtype := by rfl

/-- Shifted Stokes energy scalar product
`(v, w)_V := ∫_{Ω'} ∇v : ∇w + μ ∫_{Ω'} v · w` on `TauCeti.PDE.solenoidalH10Submodule Ω'`. -/
def stokesInner (Ω' : Opens (EuclideanSpace ℝ (Fin N))) (μ : ℝ)
    (v w : TauCeti.PDE.solenoidalH10Submodule Ω') : ℝ :=
  stokesBilinForm Ω' μ v w

/-- Definitional unfolding of `stokesInner`. -/
theorem stokesInner_def (Ω' : Opens (EuclideanSpace ℝ (Fin N))) (μ : ℝ) :
    stokesInner Ω' μ = fun v w ↦
      TauCeti.PDE.velocityGradForm Ω' v.1 w.1 + μ * TauCeti.PDE.velocityL2Form Ω' v.1 w.1 := by rfl

/-- Explicit inner-product expansion of `stokesInner Ω' μ v w`. -/
@[simp, grind =]
theorem stokesInner_apply (Ω' : Opens (EuclideanSpace ℝ (Fin N))) (μ : ℝ)
    (v w : TauCeti.PDE.solenoidalH10Submodule Ω') :
    stokesInner Ω' μ v w =
      ⟪TauCeti.PDE.sobolevH10VecGradL v.1, TauCeti.PDE.sobolevH10VecGradL w.1⟫_ℝ +
        μ * ⟪TauCeti.PDE.sobolevH10VecValueL v.1, TauCeti.PDE.sobolevH10VecValueL w.1⟫_ℝ :=
  congrArg₂ (· + ·) (TauCeti.PDE.velocityGradForm_apply v.1 w.1)
    (congrArg (μ * ·) (TauCeti.PDE.velocityL2Form_apply v.1 w.1))

/-- Symmetry of `stokesInner Ω' μ`. -/
theorem stokesInner_comm (Ω' : Opens (EuclideanSpace ℝ (Fin N))) (μ : ℝ)
    (v w : TauCeti.PDE.solenoidalH10Submodule Ω') :
    stokesInner Ω' μ v w = stokesInner Ω' μ w v :=
  (stokesInner_apply Ω' μ v w).trans
    ((congrArg₂ (· + ·)
      (inner_comm_real (TauCeti.PDE.sobolevH10VecGradL v.1)
        (TauCeti.PDE.sobolevH10VecGradL w.1))
      (congrArg (μ * ·)
        (inner_comm_real (TauCeti.PDE.sobolevH10VecValueL v.1)
          (TauCeti.PDE.sobolevH10VecValueL w.1)))).trans
      (stokesInner_apply Ω' μ w v).symm)

/-- Left additivity of `stokesInner Ω' μ`. -/
theorem stokesInner_add_left (Ω' : Opens (EuclideanSpace ℝ (Fin N))) (μ : ℝ)
    (u v w : TauCeti.PDE.solenoidalH10Submodule Ω') :
    stokesInner Ω' μ (u + v) w = stokesInner Ω' μ u w + stokesInner Ω' μ v w :=
  congrFun (congrArg DFunLike.coe ((stokesBilinForm Ω' μ).map_add u v)) w

/-- Right additivity of `stokesInner Ω' μ`. -/
theorem stokesInner_add_right (Ω' : Opens (EuclideanSpace ℝ (Fin N))) (μ : ℝ)
    (u v w : TauCeti.PDE.solenoidalH10Submodule Ω') :
    stokesInner Ω' μ u (v + w) = stokesInner Ω' μ u v + stokesInner Ω' μ u w :=
  (stokesBilinForm Ω' μ u).map_add v w

/-- Left scalar linearity of `stokesInner Ω' μ`. -/
theorem stokesInner_smul_left (Ω' : Opens (EuclideanSpace ℝ (Fin N))) (μ r : ℝ)
    (v w : TauCeti.PDE.solenoidalH10Submodule Ω') :
    stokesInner Ω' μ (r • v) w = r * stokesInner Ω' μ v w :=
  (congrFun (congrArg DFunLike.coe ((stokesBilinForm Ω' μ).map_smul r v)) w).trans
    (smul_eq_mul r _)

/-- Right scalar linearity of `stokesInner Ω' μ`. -/
theorem stokesInner_smul_right (Ω' : Opens (EuclideanSpace ℝ (Fin N))) (μ r : ℝ)
    (v w : TauCeti.PDE.solenoidalH10Submodule Ω') :
    stokesInner Ω' μ v (r • w) = r * stokesInner Ω' μ v w :=
  ((stokesBilinForm Ω' μ v).map_smul r w).trans (smul_eq_mul r _)

/-- Diagonal evaluation `stokesInner Ω' μ v v = ‖∇v‖_{L²}² + μ ‖v‖_{L²}²`. -/
theorem stokesInner_self_eq (Ω' : Opens (EuclideanSpace ℝ (Fin N))) (μ : ℝ)
    (v : TauCeti.PDE.solenoidalH10Submodule Ω') :
    stokesInner Ω' μ v v =
      ‖TauCeti.PDE.sobolevH10VecGradL v.1‖ ^ 2 +
        μ * ‖TauCeti.PDE.sobolevH10VecValueL v.1‖ ^ 2 :=
  (stokesInner_apply Ω' μ v v).trans
    (congrArg₂ (· + ·) (inner_self_sq_real (TauCeti.PDE.sobolevH10VecGradL v.1))
      (congrArg (μ * ·) (inner_self_sq_real (TauCeti.PDE.sobolevH10VecValueL v.1))))

/-- Nonnegativity of `stokesInner Ω' μ v v` for `0 ≤ μ`. -/
theorem stokesInner_self_nonneg {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ} (hμ : 0 ≤ μ)
    (v : TauCeti.PDE.solenoidalH10Submodule Ω') :
    0 ≤ stokesInner Ω' μ v v :=
  (add_nonneg (sq_nonneg _) (mul_nonneg hμ (sq_nonneg _))).trans_eq
    (stokesInner_self_eq Ω' μ v).symm

/-- On a bounded open set `Ω'` with `0 ≤ μ`, `stokesBilinForm Ω' μ` is a symmetric
positive-definite inner-product form. -/
theorem isInnerProductForm_stokesBilinForm {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ) :
    IsInnerProductForm (stokesBilinForm Ω' μ) := by
  refine ⟨stokesInner_comm Ω' μ, fun v hv ↦ ?_⟩
  have hv1 : v.1 ≠ 0 := fun h0 ↦ hv (Subtype.ext h0)
  have hg : 0 < TauCeti.PDE.velocityGradForm Ω' v.1 v.1 :=
    (TauCeti.PDE.isInnerProductForm_velocityGradForm hb).apply_self_pos hv1
  have hl : 0 ≤ TauCeti.PDE.velocityL2Form Ω' v.1 v.1 :=
    TauCeti.PDE.isInnerProductForm_velocityL2Form.apply_self_nonneg v.1
  exact add_pos_of_pos_of_nonneg hg (mul_nonneg hμ hl)

/-- Definite vanishing `stokesInner Ω' μ v v = 0 ↔ v = 0` on a bounded open set for `0 ≤ μ`. -/
theorem stokesInner_self_eq_zero_iff {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    (v : TauCeti.PDE.solenoidalH10Submodule Ω') :
    stokesInner Ω' μ v v = 0 ↔ v = 0 :=
  (isInnerProductForm_stokesBilinForm hb hμ).apply_self_eq_zero_iff

/-- Shifted Stokes energy norm `|v|_V := √(stokesInner Ω' μ v v)` on
`TauCeti.PDE.solenoidalH10Submodule Ω'`. -/
def stokesNorm (Ω' : Opens (EuclideanSpace ℝ (Fin N))) (μ : ℝ)
    (v : TauCeti.PDE.solenoidalH10Submodule Ω') : ℝ :=
  formNorm (stokesBilinForm Ω' μ) v

/-- Definitional unfolding of `stokesNorm`. -/
theorem stokesNorm_def (Ω' : Opens (EuclideanSpace ℝ (Fin N))) (μ : ℝ)
    (v : TauCeti.PDE.solenoidalH10Submodule Ω') :
    stokesNorm Ω' μ v = Real.sqrt (stokesInner Ω' μ v v) := by rfl

/-- Nonnegativity of `stokesNorm Ω' μ v`. -/
theorem stokesNorm_nonneg (Ω' : Opens (EuclideanSpace ℝ (Fin N))) (μ : ℝ)
    (v : TauCeti.PDE.solenoidalH10Submodule Ω') :
    0 ≤ stokesNorm Ω' μ v := formNorm_nonneg _ _

/-- Evaluation of `stokesNorm Ω' μ` at `0`. -/
@[simp, grind =]
theorem stokesNorm_zero (Ω' : Opens (EuclideanSpace ℝ (Fin N))) (μ : ℝ) :
    stokesNorm Ω' μ 0 = 0 := formNorm_zero _

/-- Positive homogeneity `stokesNorm Ω' μ (c • v) = |c| * stokesNorm Ω' μ v`. -/
theorem stokesNorm_smul (Ω' : Opens (EuclideanSpace ℝ (Fin N))) (μ c : ℝ)
    (v : TauCeti.PDE.solenoidalH10Submodule Ω') :
    stokesNorm Ω' μ (c • v) = |c| * stokesNorm Ω' μ v := formNorm_smul _ _ _

/-- Negation invariance of `stokesNorm Ω' μ`. -/
@[simp, grind =]
theorem stokesNorm_neg (Ω' : Opens (EuclideanSpace ℝ (Fin N))) (μ : ℝ)
    (v : TauCeti.PDE.solenoidalH10Submodule Ω') :
    stokesNorm Ω' μ (-v) = stokesNorm Ω' μ v := formNorm_neg _ _

/-- Squaring `stokesNorm Ω' μ v` recovers `stokesInner Ω' μ v v` whenever nonnegative. -/
theorem stokesNorm_sq_of_nonneg {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
    {v : TauCeti.PDE.solenoidalH10Submodule Ω'} (hv : 0 ≤ stokesInner Ω' μ v v) :
    stokesNorm Ω' μ v ^ 2 = stokesInner Ω' μ v v := Real.sq_sqrt hv

/-- For `0 ≤ μ`, `(stokesNorm Ω' μ v)² = stokesInner Ω' μ v v`. -/
theorem stokesNorm_sq {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ} (hμ : 0 ≤ μ)
    (v : TauCeti.PDE.solenoidalH10Submodule Ω') :
    stokesNorm Ω' μ v ^ 2 = stokesInner Ω' μ v v :=
  stokesNorm_sq_of_nonneg (stokesInner_self_nonneg hμ v)

/-- Upper bound `stokesNorm Ω' μ v ≤ √(1 + μ) * ‖v‖` on `solenoidalH10Submodule Ω'` for `0 ≤ μ`. -/
theorem stokesNorm_le_sqrt_one_add_mul_norm {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
    (hμ : 0 ≤ μ) (v : TauCeti.PDE.solenoidalH10Submodule Ω') :
    stokesNorm Ω' μ v ≤ Real.sqrt (1 + μ) * ‖v‖ :=
  (congrArg Real.sqrt (stokesInner_self_eq Ω' μ v)).trans_le
    ((sqrt_grad_add_l2_le hμ (norm_nonneg _) (norm_nonneg _) (norm_nonneg v.1)
      (TauCeti.PDE.norm_sobolevH10VecGradL_le v.1)
      (TauCeti.PDE.norm_sobolevH10VecValueL_le v.1)).trans_eq
      (congrArg (Real.sqrt (1 + μ) * ·) (Submodule.norm_coe v)))

/-! #### First Dirichlet eigenvalue via the Rayleigh quotient on `SobolevH10Vec Ω'` -/

/-- **First Dirichlet eigenvalue** `λ₁(Ω')` of `-Δ v = λ v` in `H¹₀(Ω')^N`, defined as the
Rayleigh-quotient infimum `inf { ‖∇v‖_{L²}² / ‖v‖_{L²}² | v ∈ H¹₀(Ω')^N, v ≠ 0 }`. -/
def dirichletFirstEigenvalue (Ω' : Opens (EuclideanSpace ℝ (Fin N))) : ℝ :=
  sInf {q : ℝ | ∃ v : TauCeti.PDE.SobolevH10Vec Ω',
    TauCeti.PDE.sobolevH10VecValueL v ≠ 0 ∧
    q = ‖TauCeti.PDE.sobolevH10VecGradL v‖ ^ 2 / ‖TauCeti.PDE.sobolevH10VecValueL v‖ ^ 2}

/-- Definitional unfolding of `dirichletFirstEigenvalue`. -/
theorem dirichletFirstEigenvalue_def (Ω' : Opens (EuclideanSpace ℝ (Fin N))) :
    dirichletFirstEigenvalue Ω' =
      sInf {q : ℝ | ∃ v : TauCeti.PDE.SobolevH10Vec Ω',
        TauCeti.PDE.sobolevH10VecValueL v ≠ 0 ∧
        q = ‖TauCeti.PDE.sobolevH10VecGradL v‖ ^ 2 /
          ‖TauCeti.PDE.sobolevH10VecValueL v‖ ^ 2} := by rfl

/-- Nonnegativity `0 ≤ dirichletFirstEigenvalue Ω'` on every open set `Ω'`. -/
theorem dirichletFirstEigenvalue_nonneg (Ω' : Opens (EuclideanSpace ℝ (Fin N))) :
    0 ≤ dirichletFirstEigenvalue Ω' :=
  Real.sInf_nonneg (rayleigh_quotient_nonneg
    (TauCeti.PDE.sobolevH10VecGradL (Ω := Ω'))
    (TauCeti.PDE.sobolevH10VecValueL (Ω := Ω')))

/-- Lower bound of any nonzero Rayleigh quotient by `dirichletFirstEigenvalue Ω'`. -/
theorem dirichletFirstEigenvalue_le_rayleigh {Ω' : Opens (EuclideanSpace ℝ (Fin N))}
    {v : TauCeti.PDE.SobolevH10Vec Ω'} (hv : TauCeti.PDE.sobolevH10VecValueL v ≠ 0) :
    dirichletFirstEigenvalue Ω' ≤
      ‖TauCeti.PDE.sobolevH10VecGradL v‖ ^ 2 / ‖TauCeti.PDE.sobolevH10VecValueL v‖ ^ 2 :=
  csInf_le ⟨0, rayleigh_quotient_nonneg
    (TauCeti.PDE.sobolevH10VecGradL (Ω := Ω'))
    (TauCeti.PDE.sobolevH10VecValueL (Ω := Ω'))⟩ ⟨v, hv, rfl⟩

/-- **Sharp Rayleigh–Poincaré inequality**:
`dirichletFirstEigenvalue Ω' * ‖v‖_{L²(Ω')}² ≤ ‖∇v‖_{L²(Ω')}²` for every `v ∈ H¹₀(Ω')^N`. -/
theorem dirichletFirstEigenvalue_mul_l2_sq_le_grad_sq
    {Ω' : Opens (EuclideanSpace ℝ (Fin N))} (v : TauCeti.PDE.SobolevH10Vec Ω') :
    dirichletFirstEigenvalue Ω' * ‖TauCeti.PDE.sobolevH10VecValueL v‖ ^ 2 ≤
      ‖TauCeti.PDE.sobolevH10VecGradL v‖ ^ 2 :=
  abstract_rayleigh_mul_sq_le
    (TauCeti.PDE.sobolevH10VecGradL (Ω := Ω'))
    (TauCeti.PDE.sobolevH10VecValueL (Ω := Ω')) v

private lemma poincare_sobolevH10Vec_grad {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {C : ℝ}
    (hp : ∀ u : TauCeti.PDE.SobolevH10Vec Ω',
      C * ‖u‖ ^ 2 ≤ ‖TauCeti.PDE.sobolevGradL (TauCeti.PDE.sobolevH10VecInclL u)‖ ^ 2)
    (u : TauCeti.PDE.SobolevH10Vec Ω') :
    C * ‖u‖ ^ 2 ≤ ‖TauCeti.PDE.sobolevH10VecGradL u‖ ^ 2 :=
  (hp u).trans_eq
    (congrArg (fun g : TauCeti.PDE.SobolevH10Vec Ω' →L[ℝ] _ ↦ ‖g u‖ ^ 2)
      TauCeti.PDE.sobolevH10VecGradL_def.symm)

/-- **Attainment and positivity of the first Dirichlet eigenvalue**: on any nonempty bounded open
set `Ω' ⊆ ℝ^N` (`0 < N`), `0 < dirichletFirstEigenvalue Ω'` and there exists `u₁ ∈ H¹₀(Ω')^N`
with `u₁ ≠ 0` attaining the Rayleigh quotient `dirichletFirstEigenvalue Ω'` and solving the weak
Dirichlet eigenvalue equation
`∀ w ∈ H¹₀(Ω')^N, ⟪∇u₁, ∇w⟫_{L²} = dirichletFirstEigenvalue Ω' * ⟪u₁, w⟫_{L²}`. -/
theorem exists_dirichletFirstEigenvalue_eigenpair (hN : 0 < N)
    {Ω' : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ' : (Ω' : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) :
    0 < dirichletFirstEigenvalue Ω' ∧
    ∃ u₁ : TauCeti.PDE.SobolevH10Vec Ω',
      u₁ ≠ 0 ∧
      ‖TauCeti.PDE.sobolevH10VecGradL u₁‖ ^ 2 /
        ‖TauCeti.PDE.sobolevH10VecValueL u₁‖ ^ 2 = dirichletFirstEigenvalue Ω' ∧
      ∀ w : TauCeti.PDE.SobolevH10Vec Ω',
        TauCeti.PDE.velocityGradForm Ω' u₁ w =
          dirichletFirstEigenvalue Ω' * TauCeti.PDE.velocityL2Form Ω' u₁ w := by
  let hp := TauCeti.PDE.poincare_sobolevH10Vec hb
  have hc_pos : 0 < Real.sqrt hp.choose := Real.sqrt_pos.mpr hp.choose_spec.1
  have hpoinc' : ∀ u : TauCeti.PDE.SobolevH10Vec Ω',
      Real.sqrt hp.choose * ‖u‖ ≤ ‖TauCeti.PDE.sobolevH10VecGradL u‖ := fun u ↦
    le_of_sq_le_sq
      ((mul_pow (Real.sqrt hp.choose) ‖u‖ 2).trans_le
        ((congrArg (· * ‖u‖ ^ 2) (Real.sq_sqrt hp.choose_spec.1.le)).trans_le
          (poincare_sobolevH10Vec_grad hp.choose_spec.2 u)))
      (norm_nonneg _)
  let heig := abstract_rayleigh_firstEigenvalue
    (TauCeti.PDE.sobolevH10VecGradL (Ω := Ω'))
    (TauCeti.PDE.sobolevH10VecValueL (Ω := Ω'))
    (TauCeti.PDE.nontrivial_sobolevH10Vec hN hΩ')
    TauCeti.PDE.sobolevH10VecValueL_injective
    (TauCeti.PDE.isCompactOperator_sobolevH10VecValueL hb) hc_pos hpoinc'
  exact ⟨heig.1, heig.2.choose, heig.2.choose_spec.1, heig.2.choose_spec.2.1, fun w ↦
    (TauCeti.PDE.velocityGradForm_apply heig.2.choose w).trans
      ((heig.2.choose_spec.2.2 w).trans
        (congrArg (dirichletFirstEigenvalue Ω' * ·)
          (TauCeti.PDE.velocityL2Form_apply heig.2.choose w).symm))⟩

/-- Strict positivity `0 < dirichletFirstEigenvalue Ω'` on any nonempty bounded open domain
`Ω' ⊆ ℝ^N` (`0 < N`). -/
theorem dirichletFirstEigenvalue_pos (hN : 0 < N)
    {Ω' : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ' : (Ω' : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) :
    0 < dirichletFirstEigenvalue Ω' :=
  (exists_dirichletFirstEigenvalue_eigenpair hN hΩ' hb).1

/-! #### Repaired Stokes Poincaré inequality and unit-ball counterexample -/

/-- **Repaired squared Stokes `L²`–energy inequality** for any shift `μ` with
`0 < dirichletFirstEigenvalue Ω' + μ`:
`‖v‖_{(L²)^N}² ≤ (1 / (λ₁ + μ)) |v|_V²` for all `v ∈ V(Ω')`. -/
theorem stokes_l2_sq_le_inv_add_mul_stokesNorm_sq_of_pos
    {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
    (hpos : 0 < dirichletFirstEigenvalue Ω' + μ)
    (v : TauCeti.PDE.solenoidalH10Submodule Ω') :
    ‖TauCeti.PDE.sobolevH10VecValueL v.1‖ ^ 2 ≤
      (1 / (dirichletFirstEigenvalue Ω' + μ)) * stokesNorm Ω' μ v ^ 2 :=
  l2_sq_le_inv_add_of_rayleigh hpos (dirichletFirstEigenvalue_mul_l2_sq_le_grad_sq v.1)
    (congrArg Real.sqrt (stokesInner_self_eq Ω' μ v))

/-- **Repaired squared Stokes `L²`–energy inequality** on a nonempty bounded open domain
`Ω' ⊆ ℝ^N` (`0 < N`) for `0 ≤ μ`:
`‖v‖_{(L²)^N}² ≤ (1 / (λ₁ + μ)) |v|_V²` for all `v ∈ V(Ω')`. -/
theorem stokes_l2_sq_le_inv_add_mul_stokesNorm_sq (hN : 0 < N)
    {Ω' : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ' : (Ω' : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N))))
    {μ : ℝ} (hμ : 0 ≤ μ) (v : TauCeti.PDE.solenoidalH10Submodule Ω') :
    ‖TauCeti.PDE.sobolevH10VecValueL v.1‖ ^ 2 ≤
      (1 / (dirichletFirstEigenvalue Ω' + μ)) * stokesNorm Ω' μ v ^ 2 :=
  stokes_l2_sq_le_inv_add_mul_stokesNorm_sq_of_pos
    (add_pos_of_pos_of_nonneg (dirichletFirstEigenvalue_pos hN hΩ' hb) hμ) v

/-- **Repaired Stokes `L²`–energy Poincaré inequality** for any shift `μ` with
`0 < dirichletFirstEigenvalue Ω' + μ`:
`‖v‖_{(L²)^N} ≤ (1 / √(λ₁ + μ)) |v|_V` for all `v ∈ V(Ω')`. -/
theorem stokes_l2_le_one_div_sqrt_add_mul_stokesNorm_of_pos
    {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
    (hpos : 0 < dirichletFirstEigenvalue Ω' + μ)
    (v : TauCeti.PDE.solenoidalH10Submodule Ω') :
    ‖TauCeti.PDE.sobolevH10VecValueL v.1‖ ≤
      (1 / Real.sqrt (dirichletFirstEigenvalue Ω' + μ)) * stokesNorm Ω' μ v :=
  l2_le_one_div_sqrt_of_sq hpos (stokesNorm_nonneg Ω' μ v)
    (stokes_l2_sq_le_inv_add_mul_stokesNorm_sq_of_pos hpos v)

/-- **Repaired Stokes `L²`–energy Poincaré inequality** on a nonempty bounded open domain
`Ω' ⊆ ℝ^N` (`0 < N`) for `0 ≤ μ`:
`‖v‖_{(L²)^N} ≤ (1 / √(λ₁ + μ)) |v|_V` for all `v ∈ V(Ω')`. -/
theorem stokes_l2_le_one_div_sqrt_add_mul_stokesNorm (hN : 0 < N)
    {Ω' : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ' : (Ω' : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N))))
    {μ : ℝ} (hμ : 0 ≤ μ) (v : TauCeti.PDE.solenoidalH10Submodule Ω') :
    ‖TauCeti.PDE.sobolevH10VecValueL v.1‖ ≤
      (1 / Real.sqrt (dirichletFirstEigenvalue Ω' + μ)) * stokesNorm Ω' μ v :=
  stokes_l2_le_one_div_sqrt_add_mul_stokesNorm_of_pos
    (add_pos_of_pos_of_nonneg (dirichletFirstEigenvalue_pos hN hΩ' hb) hμ) v

/-- **Counterexample to the un-square-rooted Stokes Poincaré constant on `B(0, 1) ⊆ ℝ³`**: there
exist `μ > 0` and a nonzero solenoidal velocity field `v ∈ V(B(0, 1))` (`N = 3`) for which
`‖v‖_{(L²)³} ≤ (1 / (λ₁ + μ)) |v|_V` does not hold. -/
theorem not_forall_stokes_l2_le_inv_add_mul_stokesNorm_ball3 :
    ∃ (μ : ℝ) (v : TauCeti.PDE.solenoidalH10Submodule unitBall3),
      0 < μ ∧ v ≠ 0 ∧
      ¬ (‖TauCeti.PDE.sobolevH10VecValueL v.1‖ ≤
          (1 / (dirichletFirstEigenvalue unitBall3 + μ)) * stokesNorm unitBall3 μ v) := by
  let hex :=
    TauCeti.PDE.exists_ne_zero_mem_solenoidalH10Submodule (by omega : 2 ≤ 3) nonempty_unitBall3
  let v : TauCeti.PDE.solenoidalH10Submodule unitBall3 := ⟨hex.choose, hex.choose_spec.2⟩
  have hv_ne : v ≠ 0 := fun h0 ↦ hex.choose_spec.1 (congrArg Subtype.val h0)
  have hval_ne : TauCeti.PDE.sobolevH10VecValueL v.1 ≠ 0 :=
    ne_zero_of_apply_ne_zero _ (map_zero _) TauCeti.PDE.sobolevH10VecValueL_injective
      hex.choose_spec.1
  let hce := exists_shift_refuting_unsquared_bound
    (dirichletFirstEigenvalue_pos (by omega) nonempty_unitBall3 isBounded_unitBall3)
    (norm_pos_iff.mpr hval_ne)
    (gn := ‖TauCeti.PDE.sobolevH10VecGradL v.1‖)
  refine ⟨hce.choose, v, hce.choose_spec.1, hv_ne, fun hle ↦ hce.choose_spec.2 ?_⟩
  exact hle.trans_eq
    (congrArg ((1 / (dirichletFirstEigenvalue unitBall3 + hce.choose)) * ·)
      (congrArg Real.sqrt (stokesInner_self_eq unitBall3 hce.choose v)))

/-! #### Complete Stokes energy Hilbert space `StokesEnergySpace` -/

/-- **Stokes energy Hilbert space `StokesEnergySpace hb hμ`**: the solenoidal Sobolev space
`TauCeti.PDE.solenoidalH10Submodule Ω'` on a bounded open set `Ω' ⊆ ℝ^N` (`0 ≤ μ`), equipped with
the scalar product `stokesInner Ω' μ` and norm `stokesNorm Ω' μ`. -/
@[ext]
structure StokesEnergySpace {N : ℕ} {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ) where
  /-- Underlying solenoidal `H¹₀(Ω')^N` velocity field. -/
  val : TauCeti.PDE.solenoidalH10Submodule Ω'

namespace StokesEnergySpace

section Core

variable {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
  {hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))} {hμ : 0 ≤ μ}

instance : Zero (StokesEnergySpace hb hμ) := ⟨⟨0⟩⟩
instance : Add (StokesEnergySpace hb hμ) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance : Neg (StokesEnergySpace hb hμ) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance : Sub (StokesEnergySpace hb hμ) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance : SMul ℝ (StokesEnergySpace hb hμ) := ⟨fun c x ↦ ⟨c • x.val⟩⟩
instance : SMul ℕ (StokesEnergySpace hb hμ) := ⟨fun m x ↦ ⟨m • x.val⟩⟩
instance : SMul ℤ (StokesEnergySpace hb hμ) := ⟨fun m x ↦ ⟨m • x.val⟩⟩

/-- Underlying solenoidal field of `0 : StokesEnergySpace hb hμ`. -/
@[simp, grind =]
theorem val_zero : (0 : StokesEnergySpace hb hμ).val = 0 := by rfl

/-- Underlying solenoidal field of `x + y` in `StokesEnergySpace hb hμ`. -/
@[simp, grind =]
theorem val_add (x y : StokesEnergySpace hb hμ) : (x + y).val = x.val + y.val := by rfl

/-- Underlying solenoidal field of `-x` in `StokesEnergySpace hb hμ`. -/
@[simp, grind =]
theorem val_neg (x : StokesEnergySpace hb hμ) : (-x).val = -x.val := by rfl

/-- Underlying solenoidal field of `x - y` in `StokesEnergySpace hb hμ`. -/
@[simp, grind =]
theorem val_sub (x y : StokesEnergySpace hb hμ) : (x - y).val = x.val - y.val := by rfl

/-- Underlying solenoidal field of `c • x` in `StokesEnergySpace hb hμ`. -/
@[simp, grind =]
theorem val_smul (c : ℝ) (x : StokesEnergySpace hb hμ) : (c • x).val = c • x.val := by rfl

instance : AddCommGroup (StokesEnergySpace hb hμ) where
  add_assoc x y z := by ext1; exact add_assoc x.val y.val z.val
  zero_add x := by ext1; exact zero_add x.val
  add_zero x := by ext1; exact add_zero x.val
  nsmul m x := m • x
  nsmul_zero x := by ext1; exact zero_nsmul x.val
  nsmul_succ m x := by ext1; exact succ_nsmul x.val m
  zsmul m x := m • x
  zsmul_zero' x := by ext1; exact zero_zsmul x.val
  zsmul_succ' m x := by ext1; exact SubNegMonoid.zsmul_succ' m x.val
  zsmul_neg' m x := by ext1; exact SubNegMonoid.zsmul_neg' m x.val
  neg_add_cancel x := by ext1; exact neg_add_cancel x.val
  add_comm x y := by ext1; exact add_comm x.val y.val
  sub_eq_add_neg x y := by ext1; exact sub_eq_add_neg x.val y.val

instance : Module ℝ (StokesEnergySpace hb hμ) where
  one_smul x := by ext1; exact one_smul ℝ x.val
  mul_smul c d x := by ext1; exact mul_smul c d x.val
  smul_zero c := by ext1; exact smul_zero c
  smul_add c x y := by ext1; exact smul_add c x.val y.val
  add_smul c d x := by ext1; exact add_smul c d x.val
  zero_smul x := by ext1; exact zero_smul ℝ x.val

variable (hb hμ) in
/-- `InnerProductSpace.Core` on `StokesEnergySpace hb hμ` with inner product
`⟪x, y⟫_ℝ = stokesInner Ω' μ x.val y.val`. -/
@[instance_reducible]
def innerCore : InnerProductSpace.Core ℝ (StokesEnergySpace hb hμ) where
  inner x y := stokesInner Ω' μ x.val y.val
  conj_inner_symm x y := by
    simp only [starRingEnd_apply, star_trivial]
    exact stokesInner_comm Ω' μ y.val x.val
  re_inner_nonneg x := by
    rw [RCLike.re_to_real]
    exact stokesInner_self_nonneg hμ x.val
  add_left x y z := stokesInner_add_left Ω' μ x.val y.val z.val
  smul_left x y r := by
    simp only [starRingEnd_apply, star_trivial]
    exact stokesInner_smul_left Ω' μ r x.val y.val
  definite x hx := by
    ext1
    exact (stokesInner_self_eq_zero_iff hb hμ x.val).mp hx

instance : NormedAddCommGroup (StokesEnergySpace hb hμ) :=
  (innerCore hb hμ).toNormedAddCommGroup

instance : InnerProductSpace ℝ (StokesEnergySpace hb hμ) :=
  InnerProductSpace.ofCore (innerCore hb hμ).toCore

end Core

end StokesEnergySpace

/-- Evaluation of the inner product on `StokesEnergySpace hb hμ` (expanding directly when paired
with `stokesInner_apply`). -/
@[simp, grind =]
theorem stokesEnergySpace_inner {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    (x y : StokesEnergySpace hb hμ) :
    ⟪x, y⟫_ℝ = stokesInner Ω' μ x.val y.val := by rfl

/-- Evaluation of the norm on `StokesEnergySpace hb hμ` as `stokesNorm Ω' μ x.val`. -/
theorem stokesEnergySpace_norm {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    (x : StokesEnergySpace hb hμ) :
    ‖x‖ = stokesNorm Ω' μ x.val :=
  (Real.sqrt_sq (norm_nonneg x)).symm.trans
    ((congrArg Real.sqrt (real_inner_self_eq_norm_sq x).symm).trans
      (stokesNorm_def Ω' μ x.val).symm)

/-- Squared norm identity `‖x‖² = stokesInner Ω' μ x.val x.val` on `StokesEnergySpace hb hμ`. -/
theorem stokesEnergySpace_norm_sq {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    (x : StokesEnergySpace hb hμ) :
    ‖x‖ ^ 2 = stokesInner Ω' μ x.val x.val := by
  rw [← real_inner_self_eq_norm_sq, stokesEnergySpace_inner]

/-- Continuous linear isomorphism `StokesEnergySpace hb hμ ≃L[ℝ] solenoidalH10Submodule Ω'`
witnessing equivalence of `stokesNorm Ω' μ` and the ambient `H¹₀(Ω')^N` Sobolev norm on `V(Ω')`. -/
def stokesEnergyEquivSolenoidal {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ) :
    StokesEnergySpace hb hμ ≃L[ℝ] TauCeti.PDE.solenoidalH10Submodule Ω' :=
  let hp := TauCeti.PDE.poincare_sobolevH10Vec hb
  ContinuousLinearEquiv.equivOfInverse
    (LinearMap.mkContinuous
      ({ toFun := StokesEnergySpace.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
        StokesEnergySpace hb hμ →ₗ[ℝ] TauCeti.PDE.solenoidalH10Submodule Ω')
      (Real.sqrt hp.choose)⁻¹ fun x ↦
        (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hp.choose_spec.1)).mpr
          ((congrArg (Real.sqrt hp.choose * ·) (Submodule.norm_coe x.val).symm).trans_le
            ((sqrt_poincare_stokes_lower hp.choose_spec.1 hμ (stokesNorm_nonneg Ω' μ x.val)
              (poincare_sobolevH10Vec_grad hp.choose_spec.2 x.val.1)
              ((stokesNorm_sq hμ x.val).trans (stokesInner_self_eq Ω' μ x.val))).trans_eq
              (stokesEnergySpace_norm hb hμ x).symm)))
    (LinearMap.mkContinuous
      ({ toFun := StokesEnergySpace.mk, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
        TauCeti.PDE.solenoidalH10Submodule Ω' →ₗ[ℝ] StokesEnergySpace hb hμ)
      (Real.sqrt (1 + μ)) fun v ↦
        (stokesEnergySpace_norm hb hμ ⟨v⟩).trans_le (stokesNorm_le_sqrt_one_add_mul_norm hμ v))
    (fun _ ↦ rfl)
    (fun _ ↦ rfl)

/-- Forward evaluation of `stokesEnergyEquivSolenoidal hb hμ` extracts `x.val`. -/
@[simp, grind =]
theorem stokesEnergyEquivSolenoidal_apply {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    (x : StokesEnergySpace hb hμ) :
    stokesEnergyEquivSolenoidal hb hμ x = x.val := by rfl

/-- Inverse evaluation of `stokesEnergyEquivSolenoidal hb hμ` wraps `v` as `⟨v⟩`. -/
@[simp, grind =]
theorem stokesEnergyEquivSolenoidal_symm_apply {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    (v : TauCeti.PDE.solenoidalH10Submodule Ω') :
    (stokesEnergyEquivSolenoidal hb hμ).symm v = ⟨v⟩ := by rfl

/-- Completeness of the Stokes energy Hilbert space `StokesEnergySpace hb hμ`. -/
instance instCompleteStokesEnergySpace {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
    {hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))} {hμ : 0 ≤ μ} :
    CompleteSpace (StokesEnergySpace hb hμ) :=
  @completeSpace_of_continuousLinearEquiv
    (StokesEnergySpace hb hμ) (TauCeti.PDE.solenoidalH10Submodule Ω') _ _ _ _
    TauCeti.PDE.completeSpace_solenoidalH10Submodule (stokesEnergyEquivSolenoidal hb hμ)

/-- Concrete instantiation of `StokesEnergySpace` on the open unit ball `B(0, 1) ⊆ ℝ³`. -/
abbrev unitBall3StokesEnergySpace {μ : ℝ} (hμ : 0 ≤ μ) :=
  StokesEnergySpace isBounded_unitBall3 hμ

/-- Non-vacuity witness: for every `μ ≥ 0`, `unitBall3StokesEnergySpace hμ` is a nontrivial
complete real Hilbert space. -/
theorem nontrivial_unitBall3StokesEnergySpace {μ : ℝ} (hμ : 0 ≤ μ) :
    Nontrivial (unitBall3StokesEnergySpace hμ) :=
  let hex :=
    TauCeti.PDE.exists_ne_zero_mem_solenoidalH10Submodule (Ω := unitBall3) (by omega : 2 ≤ 3)
      nonempty_unitBall3
  ⟨⟨⟨⟨hex.choose, hex.choose_spec.2⟩⟩, 0, fun h ↦
    hex.choose_spec.1 (congrArg Subtype.val (congrArg StokesEnergySpace.val h))⟩⟩

/-! #### Bochner `L²(Ω'; ℝ^N)` projection on `StokesEnergySpace` -/

private def sobolevVecValueEuclideanCLM (Ω' : Opens (EuclideanSpace ℝ (Fin N))) :
    TauCeti.PDE.SobolevH10Vec Ω' →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin N)) 2
        (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))) :=
  (piLp2LpEquivLpEuclidean
      (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N))))).toContinuousLinearEquiv
    |>.toContinuousLinearMap.comp (TauCeti.PDE.sobolevH10VecValueL (Ω := Ω'))

/-- Continuous linear Bochner `L²(Ω'; ℝ^N)`-value projection on `StokesEnergySpace hb hμ`,
composing `piLp2LpEquivLpEuclidean`, `TauCeti.PDE.sobolevH10VecValueL`, the solenoidal subtype
inclusion, and `stokesEnergyEquivSolenoidal hb hμ`. -/
def stokesEnergyValueCLM {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ) :
    StokesEnergySpace hb hμ →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin N)) 2
        (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))) :=
  (sobolevVecValueEuclideanCLM Ω').comp
    ((TauCeti.PDE.solenoidalH10Submodule Ω').subtypeL.comp
      (stokesEnergyEquivSolenoidal hb hμ).toContinuousLinearMap)

/-- Definitional unfolding of `stokesEnergyValueCLM`. -/
theorem stokesEnergyValueCLM_def {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ) :
    stokesEnergyValueCLM hb hμ =
      ((piLp2LpEquivLpEuclidean
          (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N))))).toContinuousLinearEquiv
        |>.toContinuousLinearMap.comp (TauCeti.PDE.sobolevH10VecValueL (Ω := Ω'))).comp
        ((TauCeti.PDE.solenoidalH10Submodule Ω').subtypeL.comp
          (stokesEnergyEquivSolenoidal hb hμ).toContinuousLinearMap) := by rfl

/-- Pointwise evaluation of `stokesEnergyValueCLM hb hμ x`. -/
@[simp, grind =]
theorem stokesEnergyValueCLM_apply {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    (x : StokesEnergySpace hb hμ) :
    stokesEnergyValueCLM hb hμ x =
      piLp2LpEquivLpEuclidean (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N))))
        (TauCeti.PDE.sobolevH10VecValueL x.val.1) := by rfl

/-- Isometric equality between the Bochner `L²(Ω'; ℝ^N)` norm of `stokesEnergyValueCLM hb hμ x`
and the componentwise `L²` norm `‖sobolevH10VecValueL x.val.1‖`. -/
theorem norm_stokesEnergyValueCLM_eq {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    (x : StokesEnergySpace hb hμ) :
    ‖stokesEnergyValueCLM hb hμ x‖ = ‖TauCeti.PDE.sobolevH10VecValueL x.val.1‖ :=
  (congrArg norm (stokesEnergyValueCLM_apply hb hμ x)).trans
    ((piLp2LpEquivLpEuclidean (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N))))).norm_map
      (TauCeti.PDE.sobolevH10VecValueL x.val.1))

/-- Squared `L²(Ω'; ℝ^N)`–energy bound on `StokesEnergySpace hb hμ` whenever
`0 < dirichletFirstEigenvalue Ω' + μ`. -/
theorem norm_stokesEnergyValueCLM_sq_le_of_pos {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    (hpos : 0 < dirichletFirstEigenvalue Ω' + μ) (x : StokesEnergySpace hb hμ) :
    ‖stokesEnergyValueCLM hb hμ x‖ ^ 2 ≤
      (1 / (dirichletFirstEigenvalue Ω' + μ)) * ‖x‖ ^ 2 := by
  rw [norm_stokesEnergyValueCLM_eq, stokesEnergySpace_norm hb hμ x]
  exact stokes_l2_sq_le_inv_add_mul_stokesNorm_sq_of_pos hpos x.val

/-- Squared `L²(Ω'; ℝ^N)`–energy bound
`‖stokesEnergyValueCLM hb hμ x‖² ≤ (1 / (dirichletFirstEigenvalue Ω' + μ)) * ‖x‖²` on a nonempty
bounded open domain `Ω' ⊆ ℝ^N` (`0 < N`). -/
theorem norm_stokesEnergyValueCLM_sq_le (hN : 0 < N)
    {Ω' : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ' : (Ω' : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N))))
    {μ : ℝ} (hμ : 0 ≤ μ) (x : StokesEnergySpace hb hμ) :
    ‖stokesEnergyValueCLM hb hμ x‖ ^ 2 ≤
      (1 / (dirichletFirstEigenvalue Ω' + μ)) * ‖x‖ ^ 2 :=
  norm_stokesEnergyValueCLM_sq_le_of_pos hb hμ
    (add_pos_of_pos_of_nonneg (dirichletFirstEigenvalue_pos hN hΩ' hb) hμ) x

/-- `L²(Ω'; ℝ^N)`–energy Poincaré bound on `StokesEnergySpace hb hμ` whenever
`0 < dirichletFirstEigenvalue Ω' + μ`. -/
theorem norm_stokesEnergyValueCLM_le_of_pos {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    (hpos : 0 < dirichletFirstEigenvalue Ω' + μ) (x : StokesEnergySpace hb hμ) :
    ‖stokesEnergyValueCLM hb hμ x‖ ≤
      (1 / Real.sqrt (dirichletFirstEigenvalue Ω' + μ)) * ‖x‖ := by
  rw [norm_stokesEnergyValueCLM_eq, stokesEnergySpace_norm hb hμ x]
  exact stokes_l2_le_one_div_sqrt_add_mul_stokesNorm_of_pos hpos x.val

/-- `L²(Ω'; ℝ^N)`–energy Poincaré bound
`‖stokesEnergyValueCLM hb hμ x‖ ≤ (1 / √(dirichletFirstEigenvalue Ω' + μ)) * ‖x‖` on a nonempty
bounded open domain `Ω' ⊆ ℝ^N` (`0 < N`). -/
theorem norm_stokesEnergyValueCLM_le (hN : 0 < N)
    {Ω' : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ' : (Ω' : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N))))
    {μ : ℝ} (hμ : 0 ≤ μ) (x : StokesEnergySpace hb hμ) :
    ‖stokesEnergyValueCLM hb hμ x‖ ≤
      (1 / Real.sqrt (dirichletFirstEigenvalue Ω' + μ)) * ‖x‖ :=
  norm_stokesEnergyValueCLM_le_of_pos hb hμ
    (add_pos_of_pos_of_nonneg (dirichletFirstEigenvalue_pos hN hΩ' hb) hμ) x

/-- Operator-norm bound
`‖stokesEnergyValueCLM hb hμ‖ ≤ 1 / √(dirichletFirstEigenvalue Ω' + μ)` on a nonempty bounded open
domain `Ω' ⊆ ℝ^N` (`0 < N`). -/
theorem norm_stokesEnergyValueCLM_opNorm_le (hN : 0 < N)
    {Ω' : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ' : (Ω' : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N))))
    {μ : ℝ} (hμ : 0 ≤ μ) :
    ‖stokesEnergyValueCLM hb hμ‖ ≤ 1 / Real.sqrt (dirichletFirstEigenvalue Ω' + μ) :=
  ContinuousLinearMap.opNorm_le_bound _
    (by have := dirichletFirstEigenvalue_pos hN hΩ' hb; positivity)
    (norm_stokesEnergyValueCLM_le hN hΩ' hb hμ)

/-! #### Stokes Riesz solution operators and Bochner `L²` lift -/

/-- **Isometric Riesz solution operator** `S_E : V_E' ≃ₗᵢ[ℝ] V_E` on `StokesEnergySpace hb hμ`,
sending a continuous linear functional `F` to the unique `x` with `⟪x, y⟫_ℝ = F y` and
`‖S_E F‖ = ‖F‖`. -/
def stokesEnergySolutionOp {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ) :
    StrongDual ℝ (StokesEnergySpace hb hμ) ≃ₗᵢ[ℝ] StokesEnergySpace hb hμ :=
  (InnerProductSpace.toDual ℝ (StokesEnergySpace hb hμ)).symm

/-- Definitional unfolding of `stokesEnergySolutionOp`. -/
theorem stokesEnergySolutionOp_def {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ) :
    stokesEnergySolutionOp hb hμ =
      (InnerProductSpace.toDual ℝ (StokesEnergySpace hb hμ)).symm := by rfl

/-- Riesz representation identity `⟪stokesEnergySolutionOp hb hμ F, y⟫_ℝ = F y`. -/
@[simp high, grind =]
theorem inner_stokesEnergySolutionOp {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    (F : StrongDual ℝ (StokesEnergySpace hb hμ)) (y : StokesEnergySpace hb hμ) :
    ⟪stokesEnergySolutionOp hb hμ F, y⟫_ℝ = F y :=
  InnerProductSpace.toDual_symm_apply

/-- Isometric norm identity `‖stokesEnergySolutionOp hb hμ F‖ = ‖F‖`. -/
@[grind =]
theorem norm_stokesEnergySolutionOp {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    (F : StrongDual ℝ (StokesEnergySpace hb hμ)) :
    ‖stokesEnergySolutionOp hb hμ F‖ = ‖F‖ :=
  (stokesEnergySolutionOp hb hμ).norm_map F

/-- **Stokes Riesz solution isomorphism** `S : V(Ω')' ≃L[ℝ] V(Ω')` sending `f ∈ V(Ω')'` to the
unique solenoidal velocity field `v_f ∈ V(Ω')` solving `(v_f, w)_V = ⟨f, w⟩` for all `w ∈ V(Ω')`. -/
def stokesSolutionOp {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ) :
    StrongDual ℝ (TauCeti.PDE.solenoidalH10Submodule Ω') ≃L[ℝ]
      TauCeti.PDE.solenoidalH10Submodule Ω' :=
  (dualPullbackEquiv (stokesEnergyEquivSolenoidal hb hμ)).trans
    ((stokesEnergySolutionOp hb hμ).toContinuousLinearEquiv.trans
      (stokesEnergyEquivSolenoidal hb hμ))

/-- Definitional unfolding of `stokesSolutionOp`. -/
theorem stokesSolutionOp_def {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ) :
    stokesSolutionOp hb hμ =
      (dualPullbackEquiv (stokesEnergyEquivSolenoidal hb hμ)).trans
        ((stokesEnergySolutionOp hb hμ).toContinuousLinearEquiv.trans
          (stokesEnergyEquivSolenoidal hb hμ)) := by rfl

/-- Explicit evaluation of `stokesSolutionOp hb hμ f` through `stokesEnergySolutionOp`. -/
theorem stokesSolutionOp_apply_eq {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    (f : StrongDual ℝ (TauCeti.PDE.solenoidalH10Submodule Ω')) :
    stokesSolutionOp hb hμ f =
      (stokesEnergySolutionOp hb hμ
        (f.comp (stokesEnergyEquivSolenoidal hb hμ).toContinuousLinearMap)).val :=
  congrArg (fun g ↦ (stokesEnergySolutionOp hb hμ g).val)
    (dualPullbackEquiv_apply (stokesEnergyEquivSolenoidal hb hμ) f)

/-- Variational equation `(S f, w)_V = f w` satisfied by `stokesSolutionOp hb hμ f`. -/
@[simp high, grind =]
theorem stokesInner_stokesSolutionOp {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    (f : StrongDual ℝ (TauCeti.PDE.solenoidalH10Submodule Ω'))
    (w : TauCeti.PDE.solenoidalH10Submodule Ω') :
    stokesInner Ω' μ (stokesSolutionOp hb hμ f) w = f w :=
  (congrArg (fun u ↦ stokesInner Ω' μ u w) (stokesSolutionOp_apply_eq hb hμ f)).trans
    (inner_stokesEnergySolutionOp hb hμ
      (f.comp (stokesEnergyEquivSolenoidal hb hμ).toContinuousLinearMap) ⟨w⟩)

/-- Inverse evaluation `((stokesSolutionOp hb hμ).symm v) w = (v, w)_V`. -/
@[simp, grind =]
theorem stokesSolutionOp_symm_apply {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    (v w : TauCeti.PDE.solenoidalH10Submodule Ω') :
    (stokesSolutionOp hb hμ).symm v w = stokesInner Ω' μ v w :=
  (stokesInner_stokesSolutionOp hb hμ ((stokesSolutionOp hb hμ).symm v) w).symm.trans
    (congrArg (fun u ↦ stokesInner Ω' μ u w) ((stokesSolutionOp hb hμ).apply_symm_apply v))

/-- Unique weak solvability of `(v, w)_V = ⟨f, w⟩` in `solenoidalH10Submodule Ω'`. -/
theorem existsUnique_stokesInner_eq {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    (f : StrongDual ℝ (TauCeti.PDE.solenoidalH10Submodule Ω')) :
    ∃! v : TauCeti.PDE.solenoidalH10Submodule Ω',
      ∀ w : TauCeti.PDE.solenoidalH10Submodule Ω', stokesInner Ω' μ v w = f w := by
  refine ⟨stokesSolutionOp hb hμ f, stokesInner_stokesSolutionOp hb hμ f, fun v hv ↦ ?_⟩
  apply (stokesSolutionOp hb hμ).symm.injective
  ext w
  exact ((stokesSolutionOp_symm_apply hb hμ v w).trans (hv w)).trans
    ((stokesInner_stokesSolutionOp hb hμ f w).symm.trans
      (stokesSolutionOp_symm_apply hb hμ (stokesSolutionOp hb hμ f) w).symm)

/-- Isometric energy estimate `|S f|_V = ‖f‖_{V_E'}` (where `f` is pulled back to a continuous
linear functional on `StokesEnergySpace hb hμ`). -/
theorem stokesNorm_stokesSolutionOp_eq_dualNorm {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    (f : StrongDual ℝ (TauCeti.PDE.solenoidalH10Submodule Ω')) :
    stokesNorm Ω' μ (stokesSolutionOp hb hμ f) =
      ‖(f.comp (stokesEnergyEquivSolenoidal hb hμ).toContinuousLinearMap :
        StrongDual ℝ (StokesEnergySpace hb hμ))‖ :=
  (congrArg (stokesNorm Ω' μ) (stokesSolutionOp_apply_eq hb hμ f)).trans
    ((stokesEnergySpace_norm hb hμ
      (stokesEnergySolutionOp hb hμ
        (f.comp (stokesEnergyEquivSolenoidal hb hμ).toContinuousLinearMap))).symm.trans
      (norm_stokesEnergySolutionOp hb hμ
        (f.comp (stokesEnergyEquivSolenoidal hb hμ).toContinuousLinearMap)))

/-- Energy a priori bound `|S f|_V ≤ ‖f‖_{V_E'}` for the Stokes weak solution `S f`. -/
theorem stokesNorm_stokesSolutionOp_le_dualNorm {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    (f : StrongDual ℝ (TauCeti.PDE.solenoidalH10Submodule Ω')) :
    stokesNorm Ω' μ (stokesSolutionOp hb hμ f) ≤
      ‖(f.comp (stokesEnergyEquivSolenoidal hb hμ).toContinuousLinearMap :
        StrongDual ℝ (StokesEnergySpace hb hμ))‖ :=
  (stokesNorm_stokesSolutionOp_eq_dualNorm hb hμ f).le

/-- Canonical continuous linear embedding `L²(Ω'; ℝ^N) →L[ℝ] (H¹₀(Ω')^N)'` sending a Bochner
square-integrable vector field `h` to `w ↦ ⟪h, w⟫_{L²(Ω'; ℝ^N)}`. -/
def l2VecToSobolevDual (Ω' : Opens (EuclideanSpace ℝ (Fin N))) :
    Lp (EuclideanSpace ℝ (Fin N)) 2
        (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))) →L[ℝ]
      StrongDual ℝ (TauCeti.PDE.SobolevH10Vec Ω') :=
  embedViaInnerCLM (sobolevVecValueEuclideanCLM Ω')

/-- Definitional unfolding of `l2VecToSobolevDual`. -/
theorem l2VecToSobolevDual_def (Ω' : Opens (EuclideanSpace ℝ (Fin N))) :
    l2VecToSobolevDual Ω' =
      embedViaInnerCLM
        ((piLp2LpEquivLpEuclidean
            (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N))))).toContinuousLinearEquiv
          |>.toContinuousLinearMap.comp (TauCeti.PDE.sobolevH10VecValueL (Ω := Ω'))) := by rfl

/-- Evaluation of `l2VecToSobolevDual Ω' h w` as the Bochner `L²(Ω'; ℝ^N)` inner product. -/
@[simp, grind =]
theorem l2VecToSobolevDual_apply {Ω' : Opens (EuclideanSpace ℝ (Fin N))}
    (h : Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))))
    (w : TauCeti.PDE.SobolevH10Vec Ω') :
    l2VecToSobolevDual Ω' h w =
      ⟪h, piLp2LpEquivLpEuclidean
        (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N))))
        (TauCeti.PDE.sobolevH10VecValueL w)⟫_ℝ :=
  embedViaInnerCLM_apply _ h w

/-- Integral representation of `l2VecToSobolevDual Ω' h w` over `Ω'`. -/
theorem l2VecToSobolevDual_apply_eq_setIntegral {Ω' : Opens (EuclideanSpace ℝ (Fin N))}
    (h : Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))))
    (w : TauCeti.PDE.SobolevH10Vec Ω') :
    l2VecToSobolevDual Ω' h w =
      ∫ x in (Ω' : Set (EuclideanSpace ℝ (Fin N))),
        ⟪h x, piLp2LpEquivLpEuclidean
          (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N))))
          (TauCeti.PDE.sobolevH10VecValueL w) x⟫_ℝ :=
  (l2VecToSobolevDual_apply h w).trans (L2.inner_def h _)

private def restrictDualToSolenoidalCLM (Ω' : Opens (EuclideanSpace ℝ (Fin N))) :
    StrongDual ℝ (TauCeti.PDE.SobolevH10Vec Ω') →L[ℝ]
      StrongDual ℝ (TauCeti.PDE.solenoidalH10Submodule Ω') :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.comp (TauCeti.PDE.solenoidalH10Submodule Ω').subtypeL
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ‖(TauCeti.PDE.solenoidalH10Submodule Ω').subtypeL‖ fun f ↦
      (f.opNorm_comp_le _).trans_eq (mul_comm _ _)

/-- Continuous linear Riesz lift `L²(Ω'; ℝ^N) →L[ℝ] StokesEnergySpace hb hμ` sending a Bochner
`L²` forcing field `h` to `S(h|_{V(Ω')})` inside `StokesEnergySpace hb hμ`. -/
def stokesEnergyL2Lift {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ) :
    Lp (EuclideanSpace ℝ (Fin N)) 2
        (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))) →L[ℝ]
      StokesEnergySpace hb hμ :=
  (stokesEnergyEquivSolenoidal hb hμ).symm.toContinuousLinearMap.comp
    ((stokesSolutionOp hb hμ).toContinuousLinearMap.comp
      ((restrictDualToSolenoidalCLM Ω').comp (l2VecToSobolevDual Ω')))

/-- Pointwise evaluation of `stokesEnergyL2Lift hb hμ h` via `stokesSolutionOp`. -/
theorem stokesEnergyL2Lift_apply {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    (h : Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N))))) :
    stokesEnergyL2Lift hb hμ h =
      (stokesEnergyEquivSolenoidal hb hμ).symm
        (stokesSolutionOp hb hμ
          ((l2VecToSobolevDual Ω' h).comp
            (TauCeti.PDE.solenoidalH10Submodule Ω').subtypeL)) := by rfl

/-- Underlying solenoidal velocity field of `stokesEnergyL2Lift hb hμ h`. -/
@[simp, grind =]
theorem val_stokesEnergyL2Lift {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    (h : Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N))))) :
    (stokesEnergyL2Lift hb hμ h).val =
      stokesSolutionOp hb hμ
        ((l2VecToSobolevDual Ω' h).comp (TauCeti.PDE.solenoidalH10Submodule Ω').subtypeL) := by rfl

/-- Solenoidal variational equation satisfied by `(stokesEnergyL2Lift hb hμ h).val`. -/
theorem stokesInner_val_stokesEnergyL2Lift {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    (h : Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))))
    (w : TauCeti.PDE.solenoidalH10Submodule Ω') :
    stokesInner Ω' μ (stokesEnergyL2Lift hb hμ h).val w = l2VecToSobolevDual Ω' h w.1 :=
  stokesInner_stokesSolutionOp hb hμ
    ((l2VecToSobolevDual Ω' h).comp (TauCeti.PDE.solenoidalH10Submodule Ω').subtypeL) w

/-- Riesz/adjoint identity
`⟪stokesEnergyL2Lift hb hμ h, y⟫_ℝ = ⟪h, stokesEnergyValueCLM hb hμ y⟫_{L²(Ω'; ℝ^N)}`. -/
@[grind =]
theorem inner_stokesEnergyL2Lift_left {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    (h : Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))))
    (y : StokesEnergySpace hb hμ) :
    ⟪stokesEnergyL2Lift hb hμ h, y⟫_ℝ = ⟪h, stokesEnergyValueCLM hb hμ y⟫_ℝ :=
  (stokesInner_val_stokesEnergyL2Lift hb hμ h y.val).trans (l2VecToSobolevDual_apply h y.val.1)

/-- Symmetric Riesz/adjoint identity
`⟪y, stokesEnergyL2Lift hb hμ h⟫_ℝ = ⟪stokesEnergyValueCLM hb hμ y, h⟫_{L²(Ω'; ℝ^N)}`. -/
@[grind =]
theorem inner_stokesEnergyL2Lift_right {Ω' : Opens (EuclideanSpace ℝ (Fin N))} {μ : ℝ}
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) (hμ : 0 ≤ μ)
    (y : StokesEnergySpace hb hμ)
    (h : Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N))))) :
    ⟪y, stokesEnergyL2Lift hb hμ h⟫_ℝ = ⟪stokesEnergyValueCLM hb hμ y, h⟫_ℝ :=
  (real_inner_comm (stokesEnergyL2Lift hb hμ h) y).trans
    ((inner_stokesEnergyL2Lift_left hb hμ h y).trans
      (real_inner_comm (stokesEnergyValueCLM hb hμ y) h))

/-! #### De Rham zero-mean `L²` pressure recovery via Bogovskii's divergence right-inverse -/

private def divZeroMeanCLM {Ω' : Opens (EuclideanSpace ℝ (Fin N))}
    (hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))) :
    TauCeti.PDE.SobolevH10Vec Ω' →L[ℝ] TauCeti.PDE.l2ZeroMeanSubmodule Ω' :=
  (TauCeti.PDE.sobolevDivH10L (Ω := Ω')).codRestrict (TauCeti.PDE.l2ZeroMeanSubmodule Ω')
    (TauCeti.PDE.sobolevDivH10L_mem_l2ZeroMeanSubmodule hb)

/-- **De Rham zero-mean `L²` pressure recovery** for the stationary Stokes-type equation on a
connected bounded Lipschitz domain `Ω' ⊆ ℝ^N` (`0 < N`): if `v ∈ V(Ω')` solves the pressure-free
variational equation `(v, w)_V = ⟨f, w⟩` for all `w ∈ V(Ω')`, then there exists a unique zero-mean
pressure `p ∈ L²₀(Ω')` solving the full Stokes variational equation
`⟪∇v, ∇w⟫_{L²} + μ ⟪v, w⟫_{L²} - ⟪p, \mathrm{div} w⟫_{L²} = ⟨f, w⟩` for all `w ∈ H¹₀(Ω')^N`. -/
theorem existsUnique_stokes_pressure (hN : 0 < N)
    {Ω' : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ' : IsBoundedLipschitzDomain (Ω' : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsConnected (Ω' : Set (EuclideanSpace ℝ (Fin N))))
    (μ : ℝ) (f : StrongDual ℝ (TauCeti.PDE.SobolevH10Vec Ω'))
    (v : TauCeti.PDE.solenoidalH10Submodule Ω')
    (hv : ∀ w : TauCeti.PDE.solenoidalH10Submodule Ω', stokesInner Ω' μ v w = f w.1) :
    ∃! p : TauCeti.PDE.l2ZeroMeanSubmodule Ω',
      ∀ w : TauCeti.PDE.SobolevH10Vec Ω',
        TauCeti.PDE.velocityGradForm Ω' v.1 w + μ * TauCeti.PDE.velocityL2Form Ω' v.1 w -
          ⟪p.1, TauCeti.PDE.sobolevDivH10L w⟫_ℝ = f w := by
  have hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N))) :=
    (isBoundedLipschitzDomain_iff.mp hΩ').1
  let hbog := TauCeti.PDE.exists_bogovskii_boundedLipschitz hN hΩ' hconn
  let B := hbog.choose
  have hB' (g : TauCeti.PDE.l2ZeroMeanSubmodule Ω') : divZeroMeanCLM hb (B g) = g :=
    Subtype.ext (hbog.choose_spec.1 g)
  have hsol (w : TauCeti.PDE.SobolevH10Vec Ω') (hw : divZeroMeanCLM hb w = 0) :
      ⟪TauCeti.PDE.sobolevH10VecGradL v.1, TauCeti.PDE.sobolevH10VecGradL w⟫_ℝ +
        μ * ⟪TauCeti.PDE.sobolevH10VecValueL v.1, TauCeti.PDE.sobolevH10VecValueL w⟫_ℝ = f w := by
    have hmem : w ∈ TauCeti.PDE.solenoidalH10Submodule Ω' :=
      (TauCeti.PDE.mem_solenoidalH10Submodule_iff w).mpr (congrArg Subtype.val hw)
    exact (stokesInner_apply Ω' μ v ⟨w, hmem⟩).symm.trans (hv ⟨w, hmem⟩)
  let hpres := abstract_stokes_pressure
    (TauCeti.PDE.sobolevH10VecGradL (Ω := Ω'))
    (TauCeti.PDE.sobolevH10VecValueL (Ω := Ω'))
    (divZeroMeanCLM hb)
    (TauCeti.PDE.completeSpace_l2ZeroMeanSubmodule hb.measure_lt_top)
    B hB' μ f v.1 hsol
  have hlhs (q : TauCeti.PDE.l2ZeroMeanSubmodule Ω') (w : TauCeti.PDE.SobolevH10Vec Ω') :
      TauCeti.PDE.velocityGradForm Ω' v.1 w + μ * TauCeti.PDE.velocityL2Form Ω' v.1 w -
        ⟪q.1, TauCeti.PDE.sobolevDivH10L w⟫_ℝ =
      ⟪TauCeti.PDE.sobolevH10VecGradL v.1, TauCeti.PDE.sobolevH10VecGradL w⟫_ℝ +
        μ * ⟪TauCeti.PDE.sobolevH10VecValueL v.1, TauCeti.PDE.sobolevH10VecValueL w⟫_ℝ -
        ⟪q, divZeroMeanCLM hb w⟫_ℝ :=
    congrArg₂ (· - ·)
      (congrArg₂ (· + ·) (TauCeti.PDE.velocityGradForm_apply v.1 w)
        (congrArg (μ * ·) (TauCeti.PDE.velocityL2Form_apply v.1 w)))
      rfl
  exact ⟨hpres.choose, fun w ↦ (hlhs hpres.choose w).trans (hpres.choose_spec.1 w),
    fun q hq ↦ hpres.choose_spec.2 q fun w ↦ (hlhs q w).symm.trans (hq w)⟩

/-- **Complete weak solvability with pressure** for the stationary Stokes-type system on a
connected bounded Lipschitz domain `Ω' ⊆ ℝ^N` (`0 < N`) with `0 ≤ μ`: for every forcing functional
`f ∈ (H¹₀(Ω')^N)'`, there exists a unique pair `(v, p) ∈ V(Ω') × L²₀(Ω')` solving the full Stokes
variational problem. -/
theorem existsUnique_stokes_weak_solution_with_pressure (hN : 0 < N)
    {Ω' : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ' : IsBoundedLipschitzDomain (Ω' : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsConnected (Ω' : Set (EuclideanSpace ℝ (Fin N))))
    {μ : ℝ} (hμ : 0 ≤ μ) (f : StrongDual ℝ (TauCeti.PDE.SobolevH10Vec Ω')) :
    ∃! vp : TauCeti.PDE.solenoidalH10Submodule Ω' × TauCeti.PDE.l2ZeroMeanSubmodule Ω',
      ∀ w : TauCeti.PDE.SobolevH10Vec Ω',
        TauCeti.PDE.velocityGradForm Ω' vp.1.1 w + μ * TauCeti.PDE.velocityL2Form Ω' vp.1.1 w -
          ⟪vp.2.1, TauCeti.PDE.sobolevDivH10L w⟫_ℝ = f w := by
  have hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N))) :=
    (isBoundedLipschitzDomain_iff.mp hΩ').1
  let fV : StrongDual ℝ (TauCeti.PDE.solenoidalH10Submodule Ω') :=
    f.comp (TauCeti.PDE.solenoidalH10Submodule Ω').subtypeL
  let v := stokesSolutionOp hb hμ fV
  have hv : ∀ w : TauCeti.PDE.solenoidalH10Submodule Ω', stokesInner Ω' μ v w = f w.1 :=
    fun w ↦ stokesInner_stokesSolutionOp hb hμ fV w
  let hpres := existsUnique_stokes_pressure hN hΩ' hconn μ f v hv
  refine ⟨(v, hpres.choose), hpres.choose_spec.1, fun vp' hvp' ↦ ?_⟩
  have hv' : ∀ w : TauCeti.PDE.solenoidalH10Submodule Ω', stokesInner Ω' μ vp'.1 w = fV w := by
    intro w
    have hw := hvp' w.1
    have hdiv0 : TauCeti.PDE.sobolevDivH10L w.1 = 0 :=
      (TauCeti.PDE.mem_solenoidalH10Submodule_iff w.1).mp w.2
    have hp0 : ⟪vp'.2.1, TauCeti.PDE.sobolevDivH10L w.1⟫_ℝ = 0 :=
      (congrArg (inner ℝ vp'.2.1) hdiv0).trans (inner_zero_right_real vp'.2.1)
    change TauCeti.PDE.velocityGradForm Ω' vp'.1.1 w.1 +
        μ * TauCeti.PDE.velocityL2Form Ω' vp'.1.1 w.1 = f w.1
    linarith [hw, hp0]
  have hv_eq : vp'.1 = v :=
    (existsUnique_stokesInner_eq hb hμ fV).unique hv'
      (stokesInner_stokesSolutionOp hb hμ fV)
  have hvp_v : ∀ w : TauCeti.PDE.SobolevH10Vec Ω',
      TauCeti.PDE.velocityGradForm Ω' v.1 w + μ * TauCeti.PDE.velocityL2Form Ω' v.1 w -
        ⟪vp'.2.1, TauCeti.PDE.sobolevDivH10L w⟫_ℝ = f w := fun w ↦
    (congrArg (fun u : TauCeti.PDE.solenoidalH10Submodule Ω' ↦
      TauCeti.PDE.velocityGradForm Ω' u.1 w + μ * TauCeti.PDE.velocityL2Form Ω' u.1 w -
        ⟪vp'.2.1, TauCeti.PDE.sobolevDivH10L w⟫_ℝ) hv_eq.symm).trans (hvp' w)
  exact Prod.ext hv_eq (hpres.choose_spec.2 vp'.2 hvp_v)

/-- Zero-mean `L²` pressure recovery directly for an element `u : StokesEnergySpace hb hμ` solving
the lifted `L²(Ω'; ℝ^N)` Riesz equation `u = stokesEnergyL2Lift hb hμ h`. -/
theorem existsUnique_stokes_pressure_of_stokesEnergyL2Lift (hN : 0 < N)
    {Ω' : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ' : IsBoundedLipschitzDomain (Ω' : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsConnected (Ω' : Set (EuclideanSpace ℝ (Fin N))))
    {hb : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin N)))}
    {μ : ℝ} (hμ : 0 ≤ μ)
    (h : Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin N)))))
    (u : StokesEnergySpace hb hμ)
    (hu : u = stokesEnergyL2Lift hb hμ h) :
    ∃! p : TauCeti.PDE.l2ZeroMeanSubmodule Ω',
      ∀ w : TauCeti.PDE.SobolevH10Vec Ω',
        TauCeti.PDE.velocityGradForm Ω' u.val.1 w + μ * TauCeti.PDE.velocityL2Form Ω' u.val.1 w -
          ⟪p.1, TauCeti.PDE.sobolevDivH10L w⟫_ℝ = l2VecToSobolevDual Ω' h w :=
  existsUnique_stokes_pressure hN hΩ' hconn μ (l2VecToSobolevDual Ω' h) u.val fun w ↦
    (congrArg (fun z : StokesEnergySpace hb hμ ↦ stokesInner Ω' μ z.val w) hu).trans
      (stokesInner_val_stokesEnergyL2Lift hb hμ h w)

/-- The open Euclidean unit ball `unitBall3` in `ℝ³` is a bounded Lipschitz domain. -/
theorem isBoundedLipschitzDomain_unitBall3 :
    IsBoundedLipschitzDomain (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [coe_unitBall3]
  exact (TauCeti.PDE.isBoundedCkHolderDomain_ball (d := 3) (k := 1) (γ := 0)
    (by omega) le_rfl le_rfl zero_le_one zero_lt_one 0).isBoundedLipschitzDomain

/-- The open Euclidean unit ball `unitBall3` in `ℝ³` is connected. -/
theorem isConnected_unitBall3 :
    IsConnected (unitBall3 : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [coe_unitBall3]
  exact (convex_ball (0 : EuclideanSpace ℝ (Fin 3)) 1).isConnected
    ⟨0, Metric.mem_ball_self zero_lt_one⟩

/-- Joint intended-domain non-vacuity check on `B(0, 1) ⊆ ℝ³`: `unitBall3` satisfies all geometric
hypotheses (`0 < 3`, `IsBoundedLipschitzDomain`, `IsConnected`), so every forcing functional
`f ∈ (H¹₀(B(0, 1); ℝ³))'` admits a unique Stokes velocity-pressure solution pair `(v, p)`. -/
theorem existsUnique_stokes_weak_solution_with_pressure_unitBall3
    {μ : ℝ} (hμ : 0 ≤ μ) (f : StrongDual ℝ (TauCeti.PDE.SobolevH10Vec unitBall3)) :
    ∃! vp : TauCeti.PDE.solenoidalH10Submodule unitBall3 ×
        TauCeti.PDE.l2ZeroMeanSubmodule unitBall3,
      ∀ w : TauCeti.PDE.SobolevH10Vec unitBall3,
        TauCeti.PDE.velocityGradForm unitBall3 vp.1.1 w +
          μ * TauCeti.PDE.velocityL2Form unitBall3 vp.1.1 w -
          ⟪vp.2.1, TauCeti.PDE.sobolevDivH10L w⟫_ℝ = f w :=
  existsUnique_stokes_weak_solution_with_pressure (by omega)
    isBoundedLipschitzDomain_unitBall3 isConnected_unitBall3 hμ f

end StationaryStokes

end Papers.arxiv_2311_15552
