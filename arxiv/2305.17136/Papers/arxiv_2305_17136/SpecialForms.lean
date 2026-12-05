module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Talamucci, "A simple approach to
   nonlinear nonholonomic systems with several examples", arXiv:2305.17136 (v1),
   https://arxiv.org/abs/2305.17136. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.Nonholonomic.Basic
public import PaperLib.Dynamics.Hamiltonian.Nonholonomic.Nonlinear
public import Papers.arxiv_2305_17136.AmbientMechanics
public import Papers.arxiv_2305_17136.VirtualDisplacements
public import Papers.arxiv_2305_17136.KineticProjection
public import Papers.arxiv_2305_17136.VoronecEquations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Special Forms of the Nonlinear Voronec Equations

Formalizes the special forms of Section 3.2 of Talamucci's paper `arXiv:2305.17136v1` (excluding
the acceleration-vector / Gibbs--Appell formulation and worked examples):

1. **The linear case**: Voronec's equations for `(LNC)`
   systems, including the affine and time-dependent repair for `\label{constrlinexpl}` and the
   homogeneous stationary specialization matching `\label{voronec}` verbatim.
2. **The stationary case**: vanishing gyroscopic and scalar kinetic terms in `T^*` and vanishing
   explicit time derivative in `B_r^\nu`.
3. **Čaplygin's systems**: reduction lemmas
   `linearVoronecCoeff_caplygin` and `posPartial_restrictedFn_caplygin_natAdd` (the full
   Čaplygin equation and decoupling theorems reside in `CaplyginSystems.lean`).
4. **Further special forms**: Case `(a)` (with discrepancy check and explicit
   polynomial counterexample), Case `(b)`, combined `(a)+(b)`,
   equivalence `\label{tequiv}`, and diagonal quadratic kinetic energy `\label{tquadr}`--
   `\label{vnlquadr}`.

## Source correspondence

`nonolesempi.tex`, Section 3.2 (lines 1282--1305, 1381--1398,
1418--1491).

## Formalization Notes

- `nonolesempi.tex:1284`: index typo `\sum_{r=1}^m b_{r,j}^\nu \dot{q}_j` (should sum over
  `j = 1, \dots, m`).
- `nonolesempi.tex:1288-1304`: `\label{blin}` drops the `t`-argument and `\label{voronec}` omits
  both the `\partial_t \alpha_{\nu,r}` term (written in line 1285) and the affine `\beta_\nu`
  terms from `\label{constrlinexpl}`; the repaired `(LNC)` equation is proved in
  `linearVoronecEquations_of_newton`, while `\label{voronec}` holds in the homogeneous stationary
  case (`linearHomogStationaryVoronecEquations_of_newton`).
- `nonolesempi.tex:1423-1425`: statement `(a)` asserts that `T = T(\dot{q}_1, \dots, \dot{q}_n)`
  alone reduces the LHS of `\label{vnl}` by dropping
  `-\sum_{\nu=1}^k (\partial_{q_{m+\nu}} T^*)(\partial_{\dot{q}_r} \alpha_\nu)`; this fails when
  `\alpha` depends on `q_{m+\nu}`, as witnessed by `statementA_counterexample`, and holds once
  `\alpha` is also independent of `q_{m+\nu}` (`voronecLHS_statementA_of_indep_natAdd`).
- `nonolesempi.tex:1469`: index typo `\dot{q}_{k+1}, \dots, \dot{q}_n` instead of
  `\dot{q}_{m+1}, \dots, \dot{q}_n`.
- `nonolesempi.tex:1482`: subscript typo `M^{(\nu)} \alpha_\nu^2` instead of
  `M^{(m+\nu)} \alpha_\nu^2` in `\label{tstarcart}`.
-/

public section

namespace Papers.arxiv_2305_17136

open PaperLib.Dynamics
open scoped Topology

section Helpers

private lemma partialDeriv_natAdd_eq_zero_of_projFirst_eq {m κ : ℕ}
    {g : (Fin (m + κ) → ℝ) → ℝ} {q : Fin (m + κ) → ℝ}
    (hg : ∀ q' : Fin (m + κ) → ℝ, projFirst m κ q' = projFirst m κ q → g q' = g q)
    (μ : Fin κ) :
    partialDeriv (Fin.natAdd m μ) g q = 0 := by
  rw [partialDeriv_apply]
  by_cases hd : DifferentiableAt ℝ g q
  · let e : Fin (m + κ) → ℝ := Pi.single (Fin.natAdd m μ) (1 : ℝ)
    let γ : ℝ → Fin (m + κ) → ℝ := fun s ↦ q + s • e
    have hγ : HasDerivAt γ e 0 := by
      have h : HasDerivAt (fun s : ℝ ↦ q + s • e) (0 + (1 : ℝ) • e) 0 :=
        (hasDerivAt_const (0 : ℝ) q).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const e)
      simpa [γ, zero_add, one_smul] using h
    have hcomp : HasDerivAt (g ∘ γ) (fderiv ℝ g q e) 0 := by
      have hγ0 : γ 0 = q := by simp [γ]
      have hd0 : DifferentiableAt ℝ g (γ 0) := by rwa [hγ0]
      simpa [hγ0] using hd0.hasFDerivAt.comp_hasDerivAt 0 hγ
    have hconst : g ∘ γ = fun _ ↦ g q := by
      ext s
      refine hg (γ s) (funext fun r ↦ ?_)
      have hne : Fin.castAdd κ r ≠ Fin.natAdd m μ := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
        omega
      simp [γ, e, projFirst_apply, Pi.single_eq_of_ne hne]
    have hzero : HasDerivAt (g ∘ γ) 0 0 := by
      rw [hconst]
      exact hasDerivAt_const 0 (g q)
    exact hcomp.unique hzero
  · rw [fderiv_zero_of_not_differentiableAt hd]
    rfl

private lemma deriv_along_state_time {d : ℕ} {f : (Fin d → ℝ) → ℝ → ℝ}
    {q : ℝ → Fin d → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ (fun p : (Fin d → ℝ) × ℝ ↦ f p.1 p.2) (q t, t))
    (hq : DifferentiableAt ℝ q t) :
    deriv (fun s ↦ f (q s) s) t =
      ∑ i : Fin d, partialDeriv i (fun q' ↦ f q' t) (q t) * deriv q t i +
        deriv (fun s ↦ f (q t) s) t := by
  let g : (Fin d → ℝ) × ℝ → ℝ := fun p ↦ f p.1 p.2
  have hc := HasFDerivAt.comp (f := fun s : ℝ ↦ (q s, s)) t hf.hasFDerivAt
    (hq.hasDerivAt.hasFDerivAt.prodMk (hasDerivAt_id t).hasFDerivAt)
  have hd : deriv (fun s ↦ f (q s) s) t = fderiv ℝ g (q t, t) (deriv q t, 1) := by
    simpa [Function.comp_def, g] using hc.hasDerivAt.deriv
  have hdecomp : (deriv q t, (1 : ℝ)) =
      (∑ i : Fin d, deriv q t i • ((Pi.single i (1 : ℝ) : Fin d → ℝ), (0 : ℝ))) +
        ((0 : Fin d → ℝ), (1 : ℝ)) := by
    apply Prod.ext
    · ext j; simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum]
  rw [hd, hdecomp]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) ?_
  · have hpos := congrArg (fun L ↦ L (Pi.single i (1 : ℝ)))
      (HasFDerivAt.comp (f := fun q' : Fin d → ℝ ↦ (q', t)) (q t) hf.hasFDerivAt
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) (q t) t)).fderiv
    rw [mul_comm]
    refine congrArg (· * deriv q t i) ?_
    simpa [Function.comp_def, partialDeriv_apply, g] using hpos.symm
  · have htime := (HasFDerivAt.comp (f := fun s : ℝ ↦ (q t, s)) t hf.hasFDerivAt
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (q t) t)).hasDerivAt.deriv
    simpa [Function.comp_def, g] using htime.symm

end Helpers

section LinearVoronec

variable {D m κ : ℕ}

/-- Linear Voronec coefficients `b_{r,j}^\nu` for an explicit linear constraint matrix
`\alpha_{\nu,j}(q, t)`. -/
noncomputable def linearVoronecCoeff
    (αMat : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (ν : Fin κ) (r j : Fin m) (q : Fin (m + κ) → ℝ) (t : ℝ) : ℝ :=
  partialDeriv (Fin.castAdd κ j) (fun q' ↦ αMat ν r q' t) q -
    partialDeriv (Fin.castAdd κ r) (fun q' ↦ αMat ν j q' t) q +
    ∑ μ : Fin κ,
      (partialDeriv (Fin.natAdd m μ) (fun q' ↦ αMat ν r q' t) q * αMat μ j q t -
        partialDeriv (Fin.natAdd m μ) (fun q' ↦ αMat ν j q' t) q * αMat μ r q t)

theorem linearVoronecCoeff_def
    (αMat : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (ν : Fin κ) (r j : Fin m) (q : Fin (m + κ) → ℝ) (t : ℝ) :
    linearVoronecCoeff αMat ν r j q t =
      partialDeriv (Fin.castAdd κ j) (fun q' ↦ αMat ν r q' t) q -
        partialDeriv (Fin.castAdd κ r) (fun q' ↦ αMat ν j q' t) q +
        ∑ μ : Fin κ,
          (partialDeriv (Fin.natAdd m μ) (fun q' ↦ αMat ν r q' t) q * αMat μ j q t -
            partialDeriv (Fin.natAdd m μ) (fun q' ↦ αMat ν j q' t) q * αMat μ r q t) := by
  rfl

@[simp] theorem linearVoronecCoeff_apply
    (αMat : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (ν : Fin κ) (r j : Fin m) (q : Fin (m + κ) → ℝ) (t : ℝ) :
    linearVoronecCoeff αMat ν r j q t =
      partialDeriv (Fin.castAdd κ j) (fun q' ↦ αMat ν r q' t) q -
        partialDeriv (Fin.castAdd κ r) (fun q' ↦ αMat ν j q' t) q +
        ∑ μ : Fin κ,
          (partialDeriv (Fin.natAdd m μ) (fun q' ↦ αMat ν r q' t) q * αMat μ j q t -
            partialDeriv (Fin.natAdd m μ) (fun q' ↦ αMat ν j q' t) q * αMat μ r q t) := by
  rfl

/-- Antisymmetry of `linearVoronecCoeff`: `b_{r,j}^\nu = -b_{j,r}^\nu`. -/
theorem linearVoronecCoeff_antisymm
    (αMat : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (ν : Fin κ) (r j : Fin m) (q : Fin (m + κ) → ℝ) (t : ℝ) :
    linearVoronecCoeff αMat ν r j q t = -linearVoronecCoeff αMat ν j r q t := by
  simp only [linearVoronecCoeff_apply]
  have hsum :
      (∑ μ : Fin κ,
        (partialDeriv (Fin.natAdd m μ) (fun q' ↦ αMat ν r q' t) q * αMat μ j q t -
          partialDeriv (Fin.natAdd m μ) (fun q' ↦ αMat ν j q' t) q * αMat μ r q t)) =
      -(∑ μ : Fin κ,
        (partialDeriv (Fin.natAdd m μ) (fun q' ↦ αMat ν j q' t) q * αMat μ r q t -
          partialDeriv (Fin.natAdd m μ) (fun q' ↦ αMat ν r q' t) q * αMat μ j q t)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun μ _ ↦ by ring
  rw [hsum]
  ring

/-- Coincidence with Hamel--Boltzmann symbols `hamelBoltzmannCoeff αMat ν j r q t`. -/
theorem linearVoronecCoeff_eq_hamelBoltzmannCoeff
    (αMat : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (ν : Fin κ) (r j : Fin m) (q : Fin (m + κ) → ℝ) (t : ℝ) :
    linearVoronecCoeff αMat ν r j q t = hamelBoltzmannCoeff αMat ν j r q t := by
  rw [linearVoronecCoeff_apply, hamelBoltzmannCoeff_apply]

/-- Velocity partial derivative of `explicitLinearAlpha` equals `αMat ν r q t`. -/
theorem partialDeriv_vel_explicitLinearAlpha
    (αMat : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (β : Fin κ → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (ν : Fin κ) (r : Fin m) (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) :
    partialDeriv r (fun w ↦ explicitLinearAlpha αMat β ν q w t) v_m = αMat ν r q t := by
  have hterm : ∀ j : Fin m, DifferentiableAt ℝ (fun w : Fin m → ℝ ↦ αMat ν j q t * w j) v_m :=
    fun j ↦ (differentiableAt_pi.mp differentiableAt_id j).const_mul _
  have hex : (fun w ↦ explicitLinearAlpha αMat β ν q w t) =
      fun w ↦ ∑ j : Fin m, αMat ν j q t * w j + β ν q t := by
    ext w; exact explicitLinearAlpha_apply αMat β ν q w t
  rw [hex,
    partialDeriv_add (f := fun w ↦ ∑ j : Fin m, αMat ν j q t * w j) (g := fun _ ↦ β ν q t)
      r (DifferentiableAt.fun_sum fun j _ ↦ hterm j) (differentiableAt_const _),
    partialDeriv_const, add_zero, partialDeriv_finset_sum Finset.univ r (fun j _ ↦ hterm j),
    Finset.sum_eq_single_of_mem r (Finset.mem_univ r) fun j _ hjr ↦ by
      rw [partialDeriv_const_mul, partialDeriv_coord_of_ne hjr.symm, mul_zero],
    partialDeriv_const_mul, partialDeriv_coord_self, mul_one]

/-- Specialization of `nncVirtualDisp` to `explicitLinearAlpha` equals `lncVirtualDisp`. -/
theorem nncVirtualDisp_explicitLinearAlpha
    (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (αMat : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (β : Fin κ → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) (w : Fin m → ℝ) :
    nncVirtualDisp X (explicitLinearAlpha αMat β) q v_m t w = lncVirtualDisp X αMat q t w := by
  ext a
  simp only [nncVirtualDisp_apply, lncVirtualDisp_apply, nncTangentVec_explicitLinearAlpha]

private lemma contDiffAt_explicitLinearAlpha
    {αMat : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ}
    {β : Fin κ → (Fin (m + κ) → ℝ) → ℝ → ℝ}
    {ν : Fin κ} {q : Fin (m + κ) → ℝ} {v_m : Fin m → ℝ} {t : ℝ}
    (hαMat : ∀ j : Fin m, ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × ℝ ↦ αMat ν j p.1 p.2) (q, t))
    (hβ : ContDiffAt ℝ 2 (fun p : (Fin (m + κ) → ℝ) × ℝ ↦ β ν p.1 p.2) (q, t)) :
    ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦
        explicitLinearAlpha αMat β ν p.1 p.2.1 p.2.2) (q, v_m, t) := by
  have hqt : ContDiff ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ (p.1, p.2.2)) :=
    contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  have hex : (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦
      explicitLinearAlpha αMat β ν p.1 p.2.1 p.2.2) =
      fun p ↦ ∑ j : Fin m, αMat ν j p.1 p.2.2 * p.2.1 j + β ν p.1 p.2.2 := by
    ext p; exact explicitLinearAlpha_apply αMat β ν p.1 p.2.1 p.2.2
  rw [hex]
  have hβ' : ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ β ν p.1 p.2.2) (q, v_m, t) :=
    ContDiffAt.comp (f := fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ (p.1, p.2.2))
      (q, v_m, t) hβ hqt.contDiffAt
  refine (ContDiffAt.sum fun j _ ↦ ?_).add hβ'
  have hα' : ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ αMat ν j p.1 p.2.2) (q, v_m, t) :=
    ContDiffAt.comp (f := fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ (p.1, p.2.2))
      (q, v_m, t) (hαMat j) hqt.contDiffAt
  exact hα'.mul
    (((contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) j).comp
      (contDiff_fst.comp contDiff_snd)).contDiffAt)

/-- Computation of `voronecCoeff (explicitLinearAlpha αMat β)` along a differentiable
constrained trajectory, retaining the explicit time derivative of `αMat` and the affine `β`
terms. -/
theorem voronecCoeff_explicitLinearAlpha_eq
    (αMat : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (β : Fin κ → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    {q : ℝ → Fin (m + κ) → ℝ} {t : ℝ} (ν : Fin κ) (r : Fin m)
    (hα_diff : DifferentiableAt ℝ (fun p : (Fin (m + κ) → ℝ) × ℝ ↦ αMat ν r p.1 p.2) (q t, t))
    (hα_q : ∀ j : Fin m, DifferentiableAt ℝ (fun q' ↦ αMat ν j q' t) (q t))
    (hβ_q : DifferentiableAt ℝ (fun q' ↦ β ν q' t) (q t))
    (hq : DifferentiableAt ℝ q t)
    (hconstr : ∀ μ : Fin κ,
      explicitConstraint (explicitLinearAlpha αMat β) μ (q t) (deriv q t) t = 0) :
    voronecCoeff (explicitLinearAlpha αMat β) ν r q t =
      ∑ j : Fin m, linearVoronecCoeff αMat ν r j (q t) t * deriv q t (Fin.castAdd κ j) +
        deriv (fun s ↦ αMat ν r (q t) s) t -
        partialDeriv (Fin.castAdd κ r) (fun q' ↦ β ν q' t) (q t) +
        ∑ μ : Fin κ,
          (β μ (q t) t * partialDeriv (Fin.natAdd m μ) (fun q' ↦ αMat ν r q' t) (q t) -
            αMat μ r (q t) t * partialDeriv (Fin.natAdd m μ) (fun q' ↦ β ν q' t) (q t)) := by
  have hvel : ∀ μ s,
      partialDeriv r (fun w ↦ explicitLinearAlpha αMat β μ (q s) w s)
          (projFirst m κ (deriv q s)) =
        αMat μ r (q s) s :=
    fun μ s ↦ partialDeriv_vel_explicitLinearAlpha αMat β μ r (q s) (projFirst m κ (deriv q s)) s
  have hderiv : deriv (fun s ↦ αMat ν r (q s) s) t =
      ∑ i : Fin (m + κ), partialDeriv i (fun q' ↦ αMat ν r q' t) (q t) * deriv q t i +
        deriv (fun s ↦ αMat ν r (q t) s) t :=
    deriv_along_state_time hα_diff hq
  have hq_nat : ∀ μ : Fin κ, deriv q t (Fin.natAdd m μ) =
      ∑ j : Fin m, αMat μ j (q t) t * deriv q t (Fin.castAdd κ j) + β μ (q t) t := fun μ ↦ by
    have hμ := hconstr μ
    simp only [explicitConstraint_apply, explicitLinearAlpha_apply, projFirst_apply,
      sub_eq_zero] at hμ
    exact hμ
  have hpos_α : ∀ i : Fin (m + κ),
      partialDeriv i (fun q' ↦ explicitLinearAlpha αMat β ν q' (projFirst m κ (deriv q t)) t)
          (q t) =
        ∑ j : Fin m, partialDeriv i (fun q' ↦ αMat ν j q' t) (q t) *
          deriv q t (Fin.castAdd κ j) +
          partialDeriv i (fun q' ↦ β ν q' t) (q t) := fun i ↦ by
    let v_m := projFirst m κ (deriv q t)
    have hterm : ∀ j : Fin m,
        DifferentiableAt ℝ (fun q' : Fin (m + κ) → ℝ ↦ αMat ν j q' t * v_m j) (q t) :=
      fun j ↦ (hα_q j).mul_const (v_m j)
    have hex : (fun q' ↦ explicitLinearAlpha αMat β ν q' v_m t) =
        fun q' ↦ ∑ j : Fin m, αMat ν j q' t * v_m j + β ν q' t := by
      ext q'; exact explicitLinearAlpha_apply αMat β ν q' v_m t
    rw [hex, partialDeriv_add i (DifferentiableAt.fun_sum fun j _ ↦ hterm j) hβ_q,
      partialDeriv_finset_sum Finset.univ i fun j _ ↦ hterm j]
    refine congrArg (· + partialDeriv i (fun q' ↦ β ν q' t) (q t))
      (Finset.sum_congr rfl fun j _ ↦ ?_)
    have hmul : (fun q' : Fin (m + κ) → ℝ ↦ αMat ν j q' t * v_m j) =
        fun q' ↦ v_m j * αMat ν j q' t := funext fun q' ↦ mul_comm _ _
    rw [hmul, partialDeriv_const_mul, mul_comm]
    simp only [v_m, projFirst_apply]
  rw [voronecCoeff_apply]
  simp only [hvel, hderiv, Fin.sum_univ_add, hq_nat, hpos_α, linearVoronecCoeff_apply, mul_add,
    add_mul, sub_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  have h1 :
      (∑ μ : Fin κ, ∑ j : Fin m,
        partialDeriv (Fin.natAdd m μ) (fun q' ↦ αMat ν r q' t) (q t) *
          (αMat μ j (q t) t * deriv q t (Fin.castAdd κ j))) =
      ∑ j : Fin m, ∑ μ : Fin κ,
        partialDeriv (Fin.natAdd m μ) (fun q' ↦ αMat ν r q' t) (q t) * αMat μ j (q t) t *
          deriv q t (Fin.castAdd κ j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun μ _ ↦ by ring
  have h2 :
      (∑ μ : Fin κ, ∑ j : Fin m,
        αMat μ r (q t) t *
          (partialDeriv (Fin.natAdd m μ) (fun q' ↦ αMat ν j q' t) (q t) *
            deriv q t (Fin.castAdd κ j))) =
      ∑ j : Fin m, ∑ μ : Fin κ,
        partialDeriv (Fin.natAdd m μ) (fun q' ↦ αMat ν j q' t) (q t) * αMat μ r (q t) t *
          deriv q t (Fin.castAdd κ j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun μ _ ↦ by ring
  have h3 :
      (∑ μ : Fin κ,
        partialDeriv (Fin.natAdd m μ) (fun q' ↦ αMat ν r q' t) (q t) * β μ (q t) t) =
      ∑ μ : Fin κ,
        β μ (q t) t * partialDeriv (Fin.natAdd m μ) (fun q' ↦ αMat ν r q' t) (q t) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [h1, h2, h3]
  ring

/-- Repaired linear Voronec equations of motion for `(LNC)` systems with affine/time-dependent
explicit constraints `\dot{q}_{m+\nu} = \sum_j \alpha_{\nu,j}(q,t)\dot{q}_j + \beta_\nu(q,t)`.
-/
theorem linearVoronecEquations_of_newton
    (mMass : Fin D → ℝ) (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (αMat : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (β : Fin κ → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin (m + κ) → ℝ) (F Φ : ℝ → Fin D → ℝ) (t : ℝ)
    (hX : ∀ a : Fin D,
      ContDiffAt ℝ 3 (fun p : (Fin (m + κ) → ℝ) × ℝ ↦ X p.1 p.2 a) (q t, t))
    (hαMat : ∀ ν : Fin κ, ∀ j : Fin m,
      ContDiffAt ℝ 2 (fun p : (Fin (m + κ) → ℝ) × ℝ ↦ αMat ν j p.1 p.2) (q t, t))
    (hβ : ∀ ν : Fin κ,
      ContDiffAt ℝ 2 (fun p : (Fin (m + κ) → ℝ) × ℝ ↦ β ν p.1 p.2) (q t, t))
    (hq : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ q s)
    (hdq : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (deriv q) s)
    (hconstr : ∀ᶠ s in 𝓝 t, ∀ ν : Fin κ,
      explicitConstraint (explicitLinearAlpha αMat β) ν (q s) (deriv q s) s = 0)
    (hnewton : SatisfiesNewton mMass (fun s ↦ X (q s) s) F Φ t)
    (hideal : ∀ w : Fin m → ℝ, dotProduct (Φ t) (lncVirtualDisp X αMat (q t) t w) = 0)
    (r : Fin m) :
    let T := lagrangianKineticEnergy mMass X
    let α := explicitLinearAlpha αMat β
    deriv (fun s ↦
      partialDeriv r (fun w ↦ restrictedFn T α (q s) w s) (projFirst m κ (deriv q s))) t -
      partialDeriv (Fin.castAdd κ r)
        (fun q' ↦ restrictedFn T α q' (projFirst m κ (deriv q t)) t) (q t) -
      ∑ ν : Fin κ,
        partialDeriv (Fin.natAdd m ν)
          (fun q' ↦ restrictedFn T α q' (projFirst m κ (deriv q t)) t) (q t) *
          αMat ν r (q t) t -
      ∑ ν : Fin κ,
        (∑ j : Fin m, linearVoronecCoeff αMat ν r j (q t) t * deriv q t (Fin.castAdd κ j) +
          deriv (fun s ↦ αMat ν r (q t) s) t -
          partialDeriv (Fin.castAdd κ r) (fun q' ↦ β ν q' t) (q t) +
          ∑ μ : Fin κ,
            (β μ (q t) t * partialDeriv (Fin.natAdd m μ) (fun q' ↦ αMat ν r q' t) (q t) -
              αMat μ r (q t) t *
                partialDeriv (Fin.natAdd m μ) (fun q' ↦ β ν q' t) (q t))) *
          velPartial (Fin.natAdd m ν) T (q t) (deriv q t) t =
      generalizedForce (F t) X (q t) t (Fin.castAdd κ r) +
        ∑ ν : Fin κ, αMat ν r (q t) t * generalizedForce (F t) X (q t) t (Fin.natAdd m ν) := by
  intro T α
  have hα_c2 : ∀ ν : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ α ν p.1 p.2.1 p.2.2)
      (q t, projFirst m κ (deriv q t), t) :=
    fun ν ↦ contDiffAt_explicitLinearAlpha (hαMat ν) (hβ ν)
  have hideal_nnc : ∀ w : Fin m → ℝ,
      dotProduct (Φ t) (nncVirtualDisp X α (q t) (projFirst m κ (deriv q t)) t w) = 0 :=
    fun w ↦ by rw [nncVirtualDisp_explicitLinearAlpha]; exact hideal w
  have hv := voronecEquations_of_newton mMass X α q F Φ t hX hα_c2 hq hdq hconstr hnewton
    hideal_nnc r
  have hvel_eq : ∀ ν,
      partialDeriv r (fun w ↦ α ν (q t) w t) (projFirst m κ (deriv q t)) = αMat ν r (q t) t :=
    fun ν ↦ partialDeriv_vel_explicitLinearAlpha αMat β ν r (q t) (projFirst m κ (deriv q t)) t
  have hcoeff : ∀ ν : Fin κ,
      voronecCoeff α ν r q t =
        ∑ j : Fin m, linearVoronecCoeff αMat ν r j (q t) t * deriv q t (Fin.castAdd κ j) +
          deriv (fun s ↦ αMat ν r (q t) s) t -
          partialDeriv (Fin.castAdd κ r) (fun q' ↦ β ν q' t) (q t) +
          ∑ μ : Fin κ,
            (β μ (q t) t * partialDeriv (Fin.natAdd m μ) (fun q' ↦ αMat ν r q' t) (q t) -
              αMat μ r (q t) t *
                partialDeriv (Fin.natAdd m μ) (fun q' ↦ β ν q' t) (q t)) := fun ν ↦
    voronecCoeff_explicitLinearAlpha_eq αMat β ν r
      ((hαMat ν r).differentiableAt (by norm_num))
      (fun j ↦ DifferentiableAt.comp (f := fun q' : Fin (m + κ) → ℝ ↦ (q', t)) (q t)
        ((hαMat ν j).differentiableAt (by norm_num))
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) (q t) t).differentiableAt)
      (DifferentiableAt.comp (f := fun q' : Fin (m + κ) → ℝ ↦ (q', t)) (q t)
        ((hβ ν).differentiableAt (by norm_num))
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) (q t) t).differentiableAt)
      hq.self_of_nhds hconstr.self_of_nhds
  rw [voronecLHS_apply] at hv
  simpa only [T, α, hvel_eq, hcoeff] using hv

/-- Verbatim Voronec equations in the homogeneous (`\beta = 0`) and
time-independent (`\partial_t \alpha_{\nu,r} = 0`) linear case. -/
theorem linearHomogStationaryVoronecEquations_of_newton
    (mMass : Fin D → ℝ) (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (αMat : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (β : Fin κ → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin (m + κ) → ℝ) (F Φ : ℝ → Fin D → ℝ) (t : ℝ) (r : Fin m)
    (hX : ∀ a : Fin D,
      ContDiffAt ℝ 3 (fun p : (Fin (m + κ) → ℝ) × ℝ ↦ X p.1 p.2 a) (q t, t))
    (hαMat : ∀ ν : Fin κ, ∀ j : Fin m,
      ContDiffAt ℝ 2 (fun p : (Fin (m + κ) → ℝ) × ℝ ↦ αMat ν j p.1 p.2) (q t, t))
    (hβ : ∀ ν : Fin κ,
      ContDiffAt ℝ 2 (fun p : (Fin (m + κ) → ℝ) × ℝ ↦ β ν p.1 p.2) (q t, t))
    (hβ0 : ∀ μ : Fin κ, ∀ q' : Fin (m + κ) → ℝ, β μ q' t = 0)
    (hα_t : ∀ ν : Fin κ, deriv (fun s ↦ αMat ν r (q t) s) t = 0)
    (hq : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ q s)
    (hdq : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (deriv q) s)
    (hconstr : ∀ᶠ s in 𝓝 t, ∀ ν : Fin κ,
      explicitConstraint (explicitLinearAlpha αMat β) ν (q s) (deriv q s) s = 0)
    (hnewton : SatisfiesNewton mMass (fun s ↦ X (q s) s) F Φ t)
    (hideal : ∀ w : Fin m → ℝ, dotProduct (Φ t) (lncVirtualDisp X αMat (q t) t w) = 0) :
    let T := lagrangianKineticEnergy mMass X
    let α := explicitLinearAlpha αMat β
    deriv (fun s ↦
      partialDeriv r (fun w ↦ restrictedFn T α (q s) w s) (projFirst m κ (deriv q s))) t -
      partialDeriv (Fin.castAdd κ r)
        (fun q' ↦ restrictedFn T α q' (projFirst m κ (deriv q t)) t) (q t) -
      ∑ ν : Fin κ,
        αMat ν r (q t) t *
          partialDeriv (Fin.natAdd m ν)
            (fun q' ↦ restrictedFn T α q' (projFirst m κ (deriv q t)) t) (q t) -
      ∑ ν : Fin κ, ∑ j : Fin m,
        linearVoronecCoeff αMat ν r j (q t) t * deriv q t (Fin.castAdd κ j) *
          velPartial (Fin.natAdd m ν) T (q t) (deriv q t) t =
      generalizedForce (F t) X (q t) t (Fin.castAdd κ r) +
        ∑ ν : Fin κ, αMat ν r (q t) t * generalizedForce (F t) X (q t) t (Fin.natAdd m ν) := by
  have hv := linearVoronecEquations_of_newton mMass X αMat β q F Φ t hX hαMat hβ hq hdq hconstr
    hnewton hideal r
  dsimp only at hv ⊢
  have hsimp1 :
      (∑ ν : Fin κ,
        partialDeriv (Fin.natAdd m ν)
          (fun q' ↦ restrictedFn (lagrangianKineticEnergy mMass X) (explicitLinearAlpha αMat β)
            q' (projFirst m κ (deriv q t)) t) (q t) *
          αMat ν r (q t) t) =
      ∑ ν : Fin κ,
        αMat ν r (q t) t *
          partialDeriv (Fin.natAdd m ν)
            (fun q' ↦ restrictedFn (lagrangianKineticEnergy mMass X) (explicitLinearAlpha αMat β)
              q' (projFirst m κ (deriv q t)) t) (q t) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hsimp2 :
      (∑ ν : Fin κ,
        (∑ j : Fin m, linearVoronecCoeff αMat ν r j (q t) t * deriv q t (Fin.castAdd κ j) +
          deriv (fun s ↦ αMat ν r (q t) s) t -
          partialDeriv (Fin.castAdd κ r) (fun q' ↦ β ν q' t) (q t) +
          ∑ μ : Fin κ,
            (β μ (q t) t * partialDeriv (Fin.natAdd m μ) (fun q' ↦ αMat ν r q' t) (q t) -
              αMat μ r (q t) t *
                partialDeriv (Fin.natAdd m μ) (fun q' ↦ β ν q' t) (q t))) *
          velPartial (Fin.natAdd m ν) (lagrangianKineticEnergy mMass X) (q t) (deriv q t) t) =
      ∑ ν : Fin κ, ∑ j : Fin m,
        linearVoronecCoeff αMat ν r j (q t) t * deriv q t (Fin.castAdd κ j) *
          velPartial (Fin.natAdd m ν) (lagrangianKineticEnergy mMass X) (q t) (deriv q t) t := by
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    simp only [hα_t ν, partialDeriv_const, hβ0, zero_mul, mul_zero, sub_zero, add_zero,
      Finset.sum_const_zero, Finset.sum_mul]
  rwa [hsimp1, hsimp2] at hv

end LinearVoronec

section StationaryCase

variable {D m κ : ℕ}

/-- In a scleronomic system (`timeParamPartial X q t = 0`), the gyroscopic kinetic coefficients
`gyroCoeff mMass X q t i` vanish. -/
theorem gyroCoeff_eq_zero_of_stationary
    (mMass : Fin D → ℝ) (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (q : Fin (m + κ) → ℝ) (t : ℝ) (i : Fin (m + κ))
    (htime : timeParamPartial X q t = 0) :
    gyroCoeff mMass X q t i = 0 := by
  simp only [gyroCoeff_apply, htime, dotProduct_zero]

/-- In a scleronomic system (`timeParamPartial X q t = 0`), the scalar kinetic term
`scalarKineticCoeff mMass X q t` vanishes. -/
theorem scalarKineticCoeff_eq_zero_of_stationary
    (mMass : Fin D → ℝ) (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (q : Fin (m + κ) → ℝ) (t : ℝ) (htime : timeParamPartial X q t = 0) :
    scalarKineticCoeff mMass X q t = 0 := by
  simp only [scalarKineticCoeff_apply, htime, dotProduct_zero, mul_zero]

/-- Restricted kinetic energy `T^*` in the stationary (scleronomic) case. -/
theorem restrictedKineticEnergy_stationary
    (mMass : Fin D → ℝ) (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ)
    (htime : timeParamPartial X q t = 0) :
    restrictedKineticEnergy mMass X α q v_m t =
      (1 / 2 : ℝ) *
        (∑ r : Fin m, ∑ s : Fin m,
          metricCoeff mMass X q t (Fin.castAdd κ r) (Fin.castAdd κ s) * v_m r * v_m s +
          ∑ ν : Fin κ, ∑ μ : Fin κ,
            metricCoeff mMass X q t (Fin.natAdd m ν) (Fin.natAdd m μ) *
              α ν q v_m t * α μ q v_m t) +
        ∑ r : Fin m, ∑ ν : Fin κ,
          metricCoeff mMass X q t (Fin.castAdd κ r) (Fin.natAdd m ν) * v_m r * α ν q v_m t := by
  rw [restrictedKineticEnergy_eq_quadratic]
  simp only [gyroCoeff_eq_zero_of_stationary mMass X q t _ htime,
    scalarKineticCoeff_eq_zero_of_stationary mMass X q t htime,
    zero_mul, Finset.sum_const_zero, add_zero]

/-- In the stationary case (`\partial_t(\partial_{\dot{q}_r} \alpha_\nu) = 0`), the explicit time
derivative vanishes in the expanded formula for `voronecCoeff`. -/
theorem voronecCoeff_stationary
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    {q : ℝ → Fin (m + κ) → ℝ} {t : ℝ} (ν : Fin κ) (r : Fin m)
    (hα : ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ α ν p.1 p.2.1 p.2.2)
      (q t, projFirst m κ (deriv q t), t))
    (hq : DifferentiableAt ℝ q t) (hdq : DifferentiableAt ℝ (deriv q) t)
    (hconstr : ∀ μ : Fin κ, explicitConstraint α μ (q t) (deriv q t) t = 0)
    (hα_t : deriv (fun s ↦
      partialDeriv r (fun u ↦ α ν (q t) u s) (projFirst m κ (deriv q t))) t = 0) :
    let v_m := projFirst m κ (deriv q t)
    let f : (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ :=
      fun q' w s ↦ partialDeriv r (fun u ↦ α ν q' u s) w
    voronecCoeff α ν r q t =
      ∑ j : Fin m,
        (partialDeriv (Fin.castAdd κ j) (fun q' ↦ f q' v_m t) (q t) *
            deriv q t (Fin.castAdd κ j) +
          partialDeriv j (fun w ↦ f (q t) w t) v_m *
            deriv (fun s ↦ deriv q s (Fin.castAdd κ j)) t) -
        partialDeriv (Fin.castAdd κ r) (fun q' ↦ α ν q' v_m t) (q t) +
        ∑ μ : Fin κ,
          (partialDeriv (Fin.natAdd m μ) (fun q' ↦ f q' v_m t) (q t) * α μ (q t) v_m t -
            partialDeriv r (fun w ↦ α μ (q t) w t) v_m *
              partialDeriv (Fin.natAdd m μ) (fun q' ↦ α ν q' v_m t) (q t)) := by
  intro v_m f
  have hex := voronecCoeff_eq_expanded α ν r hα hq hdq hconstr
  dsimp only at hex
  rw [hex, hα_t, add_zero]

end StationaryCase

section CaplyginSystems

variable {D m κ : ℕ}

/-- Simplification of `linearVoronecCoeff` for Caplygin systems (`αMat` independent of
`q_{m+1}, ..., q_n`). -/
theorem linearVoronecCoeff_caplygin
    (αMat : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (ν : Fin κ) (r j : Fin m) (q : Fin (m + κ) → ℝ) (t : ℝ)
    (hα_indep : ∀ q' : Fin (m + κ) → ℝ, projFirst m κ q' = projFirst m κ q →
      αMat ν r q' t = αMat ν r q t ∧ αMat ν j q' t = αMat ν j q t) :
    linearVoronecCoeff αMat ν r j q t =
      partialDeriv (Fin.castAdd κ j) (fun q' ↦ αMat ν r q' t) q -
        partialDeriv (Fin.castAdd κ r) (fun q' ↦ αMat ν j q' t) q := by
  rw [linearVoronecCoeff_apply]
  have h1 : ∀ μ : Fin κ, partialDeriv (Fin.natAdd m μ) (fun q' ↦ αMat ν r q' t) q = 0 :=
    fun μ ↦ partialDeriv_natAdd_eq_zero_of_projFirst_eq (fun q' h ↦ (hα_indep q' h).1) μ
  have h2 : ∀ μ : Fin κ, partialDeriv (Fin.natAdd m μ) (fun q' ↦ αMat ν j q' t) q = 0 :=
    fun μ ↦ partialDeriv_natAdd_eq_zero_of_projFirst_eq (fun q' h ↦ (hα_indep q' h).2) μ
  simp only [h1, h2, zero_mul, sub_self, Finset.sum_const_zero, add_zero]

/-- In a Caplygin system (`T` and `α` independent of `q_{m+1}, ..., q_n`), the partial derivatives
`\partial_{q_{m+\nu}} T^*` vanish. -/
theorem posPartial_restrictedFn_caplygin_natAdd
    (T : (Fin (m + κ) → ℝ) → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ)
    (hT_indep : ∀ q' : Fin (m + κ) → ℝ, ∀ v : Fin (m + κ) → ℝ,
      projFirst m κ q' = projFirst m κ q → T q' v t = T q v t)
    (hα_indep : ∀ μ : Fin κ, ∀ q' : Fin (m + κ) → ℝ,
      projFirst m κ q' = projFirst m κ q → α μ q' v_m t = α μ q v_m t)
    (ν : Fin κ) :
    partialDeriv (Fin.natAdd m ν) (fun q' ↦ restrictedFn T α q' v_m t) q = 0 := by
  refine partialDeriv_natAdd_eq_zero_of_projFirst_eq (fun q' hq' ↦ ?_) ν
  simp only [restrictedFn_apply]
  have hαeq : (fun μ ↦ α μ q' v_m t) = fun μ ↦ α μ q v_m t :=
    funext fun μ ↦ hα_indep μ q' hq'
  rw [hαeq]
  exact hT_indep q' _ hq'

end CaplyginSystems

section FurtherSpecialForms

variable {D m κ : ℕ}

/-- When `T` is independent of configuration `q`, `\partial_{q_j} T^*` still carries the
`\sum_\nu (\partial_{q_j} \alpha_\nu) \partial_{\dot{q}_{m+\nu}} T` chain-rule terms. -/
theorem partialDeriv_restrictedFn_of_posPartial_T_eq_zero
    (T : (Fin (m + κ) → ℝ) → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    {q : Fin (m + κ) → ℝ} {v_m : Fin m → ℝ} {t : ℝ}
    (hT : DifferentiableAt ℝ (fun p : (Fin (m + κ) → ℝ) × (Fin (m + κ) → ℝ) ↦ T p.1 p.2 t)
      (q, Fin.addCases v_m fun ν ↦ α ν q v_m t))
    (hα_q : ∀ ν : Fin κ, DifferentiableAt ℝ (fun q' ↦ α ν q' v_m t) q)
    (j : Fin (m + κ))
    (hT_q : posPartial j T q (Fin.addCases v_m fun ν ↦ α ν q v_m t) t = 0) :
    partialDeriv j (fun q' ↦ restrictedFn T α q' v_m t) q =
      ∑ ν : Fin κ, partialDeriv j (fun q' ↦ α ν q' v_m t) q *
        velPartial (Fin.natAdd m ν) T q (Fin.addCases v_m fun ν ↦ α ν q v_m t) t := by
  have h := posPartial_eq_partialDeriv_restrictedFn_sub T α hT hα_q j
  linarith

/-- Criterion for statement `(a)` of the further special forms: the `-\sum_\nu
(\partial_{q_{m+\nu}} T^*)(\partial_{\dot{q}_r} \alpha_\nu)` sum in `voronecLHS` drops out if and
only if that sum vanishes. -/
theorem voronecLHS_eq_statementA_iff
    (T : (Fin (m + κ) → ℝ) → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (r : Fin m) (q : ℝ → Fin (m + κ) → ℝ) (t : ℝ) :
    voronecLHS T α r q t =
      deriv (fun s ↦
        partialDeriv r (fun w ↦ restrictedFn T α (q s) w s) (projFirst m κ (deriv q s))) t -
        partialDeriv (Fin.castAdd κ r)
          (fun q' ↦ restrictedFn T α q' (projFirst m κ (deriv q t)) t) (q t) -
        ∑ ν : Fin κ,
          voronecCoeff α ν r q t * velPartial (Fin.natAdd m ν) T (q t) (deriv q t) t ↔
      ∑ ν : Fin κ,
        partialDeriv (Fin.natAdd m ν)
          (fun q' ↦ restrictedFn T α q' (projFirst m κ (deriv q t)) t) (q t) *
          partialDeriv r (fun w ↦ α ν (q t) w t) (projFirst m κ (deriv q t)) = 0 := by
  rw [voronecLHS_apply]
  constructor <;> intro h <;> linarith

/-- Exact sufficient condition for statement `(a)`: both `T` and `α` are independent of the
dependent coordinates `q_{m+1}, ..., q_n`. -/
theorem voronecLHS_statementA_of_indep_natAdd
    (T : (Fin (m + κ) → ℝ) → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (r : Fin m) (q : ℝ → Fin (m + κ) → ℝ) (t : ℝ)
    (hT_indep : ∀ q' : Fin (m + κ) → ℝ, ∀ v : Fin (m + κ) → ℝ,
      projFirst m κ q' = projFirst m κ (q t) → T q' v t = T (q t) v t)
    (hα_indep : ∀ ν : Fin κ, ∀ q' : Fin (m + κ) → ℝ,
      projFirst m κ q' = projFirst m κ (q t) →
        α ν q' (projFirst m κ (deriv q t)) t = α ν (q t) (projFirst m κ (deriv q t)) t) :
    voronecLHS T α r q t =
      deriv (fun s ↦
        partialDeriv r (fun w ↦ restrictedFn T α (q s) w s) (projFirst m κ (deriv q s))) t -
        partialDeriv (Fin.castAdd κ r)
          (fun q' ↦ restrictedFn T α q' (projFirst m κ (deriv q t)) t) (q t) -
        ∑ ν : Fin κ,
          voronecCoeff α ν r q t * velPartial (Fin.natAdd m ν) T (q t) (deriv q t) t := by
  rw [voronecLHS_eq_statementA_iff]
  refine Finset.sum_eq_zero fun ν _ ↦ ?_
  rw [posPartial_restrictedFn_caplygin_natAdd T α (q t) (projFirst m κ (deriv q t)) t
    hT_indep hα_indep ν, zero_mul]

/-- Explicit counterexample showing that `T = T(\dot{q}_1, ..., \dot{q}_n)` alone does NOT
justify dropping `-\sum_\nu (\partial_{q_{m+\nu}} T^*)(\partial_{\dot{q}_r} \alpha_\nu)` in
statement `(a)`: taking `T(q, \dot{q}, t) = \frac{1}{2}(\dot{q}_0^2 + \dot{q}_1^2)` and
`\alpha_0(q, \dot{q}_0, t) = (q_1 - q_0)\dot{q}_0` along `q(s) = (s, s + 1)` satisfies all
hypotheses of `voronecEquations_of_newton`, yet the truncated statement `(a)` fails (`1 \neq 0`).
-/
theorem statementA_counterexample :
    ∃ (mMass : Fin 2 → ℝ) (X : (Fin (1 + 1) → ℝ) → ℝ → Fin 2 → ℝ)
      (α : Fin 1 → (Fin (1 + 1) → ℝ) → (Fin 1 → ℝ) → ℝ → ℝ)
      (q : ℝ → Fin (1 + 1) → ℝ) (F Φ : ℝ → Fin 2 → ℝ) (t : ℝ),
      (∀ a : Fin 2, 0 < mMass a) ∧
      (posParamJacobian X (q t) t).rank = 2 ∧
      (∀ q₁ q₂ v t₁ t₂,
        lagrangianKineticEnergy mMass X q₁ v t₁ = lagrangianKineticEnergy mMass X q₂ v t₂) ∧
      (∀ a : Fin 2,
        ContDiffAt ℝ 3 (fun p : (Fin (1 + 1) → ℝ) × ℝ ↦ X p.1 p.2 a) (q t, t)) ∧
      (∀ ν : Fin 1, ContDiffAt ℝ 2
        (fun p : (Fin (1 + 1) → ℝ) × (Fin 1 → ℝ) × ℝ ↦ α ν p.1 p.2.1 p.2.2)
        (q t, projFirst 1 1 (deriv q t), t)) ∧
      (∀ s : ℝ, DifferentiableAt ℝ q s) ∧
      (∀ s : ℝ, DifferentiableAt ℝ (deriv q) s) ∧
      (∀ s : ℝ, ∀ ν : Fin 1, explicitConstraint α ν (q s) (deriv q s) s = 0) ∧
      SatisfiesNewton mMass (fun s ↦ X (q s) s) F Φ t ∧
      (∀ w : Fin 1 → ℝ,
        dotProduct (Φ t) (nncVirtualDisp X α (q t) (projFirst 1 1 (deriv q t)) t w) = 0) ∧
      (let T := lagrangianKineticEnergy mMass X
      deriv (fun s ↦
        partialDeriv 0 (fun w ↦ restrictedFn T α (q s) w s) (projFirst 1 1 (deriv q s))) t -
        partialDeriv (Fin.castAdd 1 0)
          (fun q' ↦ restrictedFn T α q' (projFirst 1 1 (deriv q t)) t) (q t) -
        ∑ ν : Fin 1, voronecCoeff α ν 0 q t * velPartial (Fin.natAdd 1 ν) T (q t) (deriv q t) t ≠
        generalizedForce (F t) X (q t) t (Fin.castAdd 1 0) +
          ∑ ν : Fin 1, partialDeriv 0 (fun w ↦ α ν (q t) w t) (projFirst 1 1 (deriv q t)) *
            generalizedForce (F t) X (q t) t (Fin.natAdd 1 ν)) := by
  let mMass : Fin 2 → ℝ := fun _ ↦ 1
  let X : (Fin 2 → ℝ) → ℝ → Fin 2 → ℝ := fun q _ ↦ q
  let α : Fin 1 → (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ → ℝ := fun _ q w _ ↦ (q 1 - q 0) * w 0
  let q : ℝ → Fin 2 → ℝ := fun s ↦ ![s, s + 1]
  let F : ℝ → Fin 2 → ℝ := fun _ _ ↦ 0
  let Φ : ℝ → Fin 2 → ℝ := fun _ _ ↦ 0
  have hvel : ∀ q' v' s', lagrangianVel X q' v' s' = v' := fun q' v' s' ↦ by
    ext a
    have hpos : ∀ i : Fin 2, posParamPartial X q' s' i a = if i = a then 1 else 0 := fun i ↦ by
      rw [posParamPartial_apply]; exact partialDeriv_coord i a q'
    have htm : timeParamPartial X q' s' a = 0 := by rw [timeParamPartial_apply, deriv_const]
    rw [lagrangianVel_apply, htm, add_zero]
    simp only [hpos, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hX_cd : ∀ a : Fin 2,
      ContDiffAt ℝ 3 (fun p : (Fin (1 + 1) → ℝ) × ℝ ↦ X p.1 p.2 a) (q 0, 0) := fun a ↦
    ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) a).comp contDiff_fst).contDiffAt
  have hα_cd : ∀ ν : Fin 1, ContDiffAt ℝ 2
      (fun p : (Fin (1 + 1) → ℝ) × (Fin 1 → ℝ) × ℝ ↦ α ν p.1 p.2.1 p.2.2)
      (q 0, projFirst 1 1 (deriv q 0), 0) := fun _ ↦ by
    have hp1 : ContDiff ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) × ℝ ↦ p.1 1) :=
      (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp contDiff_fst
    have hp0 : ContDiff ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) × ℝ ↦ p.1 0) :=
      (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp contDiff_fst
    have hw0 : ContDiff ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) × ℝ ↦ p.2.1 0) :=
      (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp (contDiff_fst.comp contDiff_snd)
    exact ((hp1.sub hp0).mul hw0).contDiffAt
  have hq_all : ∀ s : ℝ, DifferentiableAt ℝ q s := fun s ↦ differentiableAt_pi.mpr fun i ↦ by
    fin_cases i
    · exact differentiableAt_id
    · exact differentiableAt_id.add (differentiableAt_const 1)
  have hdq_eq : deriv q = fun _ ↦ ![1, 1] := by
    ext s i
    rw [← deriv_coord_apply (hq_all s) i]
    fin_cases i
    · change deriv (fun τ : ℝ ↦ τ) s = 1; simp
    · change deriv (fun τ : ℝ ↦ τ + 1) s = 1; simp
  have hdq_all : ∀ s : ℝ, DifferentiableAt ℝ (deriv q) s := fun s ↦ by
    rw [hdq_eq]; exact differentiableAt_const _
  have hconstr_all : ∀ s : ℝ, ∀ ν : Fin 1, explicitConstraint α ν (q s) (deriv q s) s = 0 :=
    fun s ν ↦ by
      fin_cases ν; rw [explicitConstraint_apply, hdq_eq]
      simp [Fin.natAdd, projFirst_apply, α, q]
  have hnewton0 : SatisfiesNewton mMass (fun s ↦ X (q s) s) F Φ 0 := by
    rw [satisfiesNewton_iff]
    have hconst : (fun s ↦ linearMomentum mMass (deriv (fun τ ↦ X (q τ) τ) s)) =
        fun _ ↦ ![1, 1] := by
      ext s i
      have hX_eq : (fun τ ↦ X (q τ) τ) = q := rfl
      rw [linearMomentum_apply, hX_eq, hdq_eq]; fin_cases i <;> simp [mMass]
    rw [hconst, deriv_const]; ext i; simp [F, Φ]
  have hideal0 : ∀ w : Fin 1 → ℝ,
      dotProduct (Φ 0) (nncVirtualDisp X α (q 0) (projFirst 1 1 (deriv q 0)) 0 w) = 0 :=
    fun _ ↦ by simp [dotProduct, Φ]
  have hrank : (posParamJacobian X (q 0) 0).rank = 2 := by
    have hJ : posParamJacobian X (q 0) 0 = 1 := by
      ext a i
      rw [posParamJacobian_apply, posParamPartial_apply, partialDeriv_coord, Matrix.one_apply]
      simp [eq_comm]
    rw [hJ, Matrix.rank_one, Fintype.card_fin]
  refine ⟨mMass, X, α, q, F, Φ, 0, fun _ ↦ zero_lt_one, hrank,
    fun q₁ q₂ v t₁ t₂ ↦ by simp only [lagrangianKineticEnergy_def, hvel],
    hX_cd, hα_cd, hq_all, hdq_all, hconstr_all, hnewton0, hideal0, ?_⟩
  have hv := voronecEquations_of_newton mMass X α q F Φ 0 hX_cd hα_cd
    (Filter.Eventually.of_forall hq_all) (Filter.Eventually.of_forall hdq_all)
    (Filter.Eventually.of_forall hconstr_all) hnewton0 hideal0 0
  rw [voronecLHS_apply] at hv
  have hvm : projFirst 1 1 (deriv q 0) = ![1] := by
    ext j; fin_cases j; simp [projFirst_apply, hdq_eq]
  have hq0 : q 0 = ![0, 1] := by ext i; fin_cases i <;> simp [q]
  have hpd_α : partialDeriv 0 (fun w ↦ α 0 (q 0) w 0) (projFirst 1 1 (deriv q 0)) = 1 := by
    have hfn : (fun w : Fin 1 → ℝ ↦ α 0 (q 0) w 0) = fun w ↦ w 0 := by
      ext w; simp [α, hq0]
    rw [hfn, partialDeriv_coord_self]
  have hpd_Tstar : partialDeriv (Fin.natAdd 1 0)
      (fun q' ↦ restrictedFn (lagrangianKineticEnergy mMass X) α q'
        (projFirst 1 1 (deriv q 0)) 0) (q 0) = 1 := by
    have hfn : (fun q' : Fin (1 + 1) → ℝ ↦ restrictedFn (lagrangianKineticEnergy mMass X) α q'
        (projFirst 1 1 (deriv q 0)) 0) =
        fun q' ↦ (1 / 2 : ℝ) *
          (1 + (q' (Fin.natAdd 1 0) - q' (Fin.castAdd 1 0)) *
            (q' (Fin.natAdd 1 0) - q' (Fin.castAdd 1 0))) := by
      ext q'
      rw [restrictedFn_apply, lagrangianKineticEnergy_apply, hvel, hvm]
      simp only [mMass, α, Matrix.cons_val_zero]
      rw [Fin.sum_univ_two]
      have h0 : Fin.addCases (motive := fun _ ↦ ℝ) ![(1 : ℝ)]
          (fun _ : Fin 1 ↦ (q' 1 - q' 0) * 1) (Fin.castAdd 1 (0 : Fin 1)) = 1 :=
        Fin.addCases_left _
      have h1 : Fin.addCases (motive := fun _ ↦ ℝ) ![(1 : ℝ)]
          (fun _ : Fin 1 ↦ (q' 1 - q' 0) * 1) (Fin.natAdd 1 (0 : Fin 1)) = (q' 1 - q' 0) * 1 :=
        Fin.addCases_right _
      change (1 / 2 : ℝ) * (1 * (Fin.addCases (motive := fun _ ↦ ℝ) ![(1 : ℝ)]
          (fun _ : Fin 1 ↦ (q' 1 - q' 0) * 1) (Fin.castAdd 1 (0 : Fin 1))) ^ 2 +
        1 * (Fin.addCases (motive := fun _ ↦ ℝ) ![(1 : ℝ)]
          (fun _ : Fin 1 ↦ (q' 1 - q' 0) * 1) (Fin.natAdd 1 (0 : Fin 1))) ^ 2) = _
      rw [h0, h1]
      have hq0' : q' (Fin.castAdd 1 (0 : Fin 1)) = q' 0 := rfl
      have hq1' : q' (Fin.natAdd 1 (0 : Fin 1)) = q' 1 := rfl
      rw [hq0', hq1']
      ring
    rw [hfn, partialDeriv_const_mul]
    have hc1 : DifferentiableAt ℝ (fun q' : Fin (1 + 1) → ℝ ↦ q' (Fin.natAdd 1 (0 : Fin 1)))
        (q 0) :=
      differentiableAt_pi.mp differentiableAt_id (Fin.natAdd 1 (0 : Fin 1))
    have hc0 : DifferentiableAt ℝ (fun q' : Fin (1 + 1) → ℝ ↦ q' (Fin.castAdd 1 (0 : Fin 1)))
        (q 0) :=
      differentiableAt_pi.mp differentiableAt_id (Fin.castAdd 1 (0 : Fin 1))
    have hd_sub : DifferentiableAt ℝ
        (fun q' : Fin (1 + 1) → ℝ ↦
          q' (Fin.natAdd 1 (0 : Fin 1)) - q' (Fin.castAdd 1 (0 : Fin 1))) (q 0) :=
      hc1.fun_sub hc0
    rw [partialDeriv_add (Fin.natAdd 1 (0 : Fin 1)) (differentiableAt_const (1 : ℝ))
        (hd_sub.fun_mul hd_sub),
      partialDeriv_const, zero_add, partialDeriv_mul (Fin.natAdd 1 (0 : Fin 1)) hd_sub hd_sub,
      partialDeriv_sub (Fin.natAdd 1 (0 : Fin 1)) hc1 hc0,
      partialDeriv_coord (d := 1 + 1) (Fin.natAdd 1 (0 : Fin 1)) (Fin.natAdd 1 (0 : Fin 1))
        (q 0 : Fin (1 + 1) → ℝ),
      partialDeriv_coord (d := 1 + 1) (Fin.natAdd 1 (0 : Fin 1)) (Fin.castAdd 1 (0 : Fin 1))
        (q 0 : Fin (1 + 1) → ℝ)]
    have hq0_0 : (q 0 : Fin (1 + 1) → ℝ) (Fin.castAdd 1 (0 : Fin 1)) = 0 := by simp [hq0]
    have hq0_1 : (q 0 : Fin (1 + 1) → ℝ) (Fin.natAdd 1 (0 : Fin 1)) = 1 := by simp [hq0]
    have hne : (Fin.natAdd 1 (0 : Fin 1) : Fin (1 + 1)) ≠ Fin.castAdd 1 (0 : Fin 1) := by decide
    simp only [↓reduceIte, hne, hq0_0, hq0_1]
    norm_num
  intro heq
  have hsum : (∑ ν : Fin 1,
      partialDeriv (Fin.natAdd 1 ν) (fun q' ↦ restrictedFn (lagrangianKineticEnergy mMass X) α
        q' (projFirst 1 1 (deriv q 0)) 0) (q 0) *
        partialDeriv 0 (fun w ↦ α ν (q 0) w 0) (projFirst 1 1 (deriv q 0))) = 1 := by
    simp only [Fin.sum_univ_one, hpd_Tstar, hpd_α, mul_one]
  linarith [hv, heq, hsum]

/-- Case `(b)`: when `\alpha_\nu` is independent of `q`, `voronecCoeff`
reduces to `\frac{d}{dt}(\partial_{\dot{q}_r} \alpha_\nu)`. -/
theorem voronecCoeff_velOnly_eq
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (ν : Fin κ) (r : Fin m) (q : ℝ → Fin (m + κ) → ℝ) (t : ℝ)
    (hα_q : ∀ q' : Fin (m + κ) → ℝ,
      α ν q' (projFirst m κ (deriv q t)) t = α ν (q t) (projFirst m κ (deriv q t)) t) :
    voronecCoeff α ν r q t =
      deriv (fun s ↦ partialDeriv r (fun w ↦ α ν (q s) w s) (projFirst m κ (deriv q s))) t := by
  have hconst : (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) =
      fun _ ↦ α ν (q t) (projFirst m κ (deriv q t)) t := funext hα_q
  rw [voronecCoeff_apply, hconst]
  simp only [partialDeriv_const, mul_zero, Finset.sum_const_zero, sub_zero]

/-- Combined `(a) + (b)` reduction of `voronecLHS` (`\label{vnlab}` LHS) when both `T` and `α`
are independent of `q`. -/
theorem voronecLHS_velOnly_eq
    (T : (Fin (m + κ) → ℝ) → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (r : Fin m) (q : ℝ → Fin (m + κ) → ℝ) (t : ℝ)
    (hT_q : ∀ q' : Fin (m + κ) → ℝ, ∀ v : Fin (m + κ) → ℝ, T q' v t = T (q t) v t)
    (hα_q : ∀ ν : Fin κ, ∀ q' : Fin (m + κ) → ℝ,
      α ν q' (projFirst m κ (deriv q t)) t = α ν (q t) (projFirst m κ (deriv q t)) t) :
    voronecLHS T α r q t =
      deriv (fun s ↦
        partialDeriv r (fun w ↦ restrictedFn T α (q s) w s) (projFirst m κ (deriv q s))) t -
        ∑ ν : Fin κ,
          deriv (fun s ↦ partialDeriv r (fun w ↦ α ν (q s) w s) (projFirst m κ (deriv q s))) t *
            velPartial (Fin.natAdd m ν) T (q t) (deriv q t) t := by
  have hTstar_const : (fun q' ↦ restrictedFn T α q' (projFirst m κ (deriv q t)) t) =
      fun _ ↦ restrictedFn T α (q t) (projFirst m κ (deriv q t)) t := by
    ext q'
    simp only [restrictedFn_apply]
    have hαeq : (fun ν ↦ α ν q' (projFirst m κ (deriv q t)) t) =
        fun ν ↦ α ν (q t) (projFirst m κ (deriv q t)) t := funext fun ν ↦ hα_q ν q'
    rw [hαeq]
    exact hT_q q' _
  rw [voronecLHS_apply, hTstar_const]
  simp only [partialDeriv_const, zero_mul, Finset.sum_const_zero, sub_zero]
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun ν _ ↦ ?_)
  rw [voronecCoeff_velOnly_eq α ν r q t (hα_q ν)]

/-- Voronec equations when both `T` and `α` are independent of `q`. -/
theorem voronecEquations_velOnly_of_newton
    (mMass : Fin D → ℝ) (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin (m + κ) → ℝ) (F Φ : ℝ → Fin D → ℝ) (t : ℝ)
    (hX : ∀ a : Fin D,
      ContDiffAt ℝ 3 (fun p : (Fin (m + κ) → ℝ) × ℝ ↦ X p.1 p.2 a) (q t, t))
    (hα : ∀ ν : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ α ν p.1 p.2.1 p.2.2)
      (q t, projFirst m κ (deriv q t), t))
    (hT_q : ∀ q' : Fin (m + κ) → ℝ, ∀ v : Fin (m + κ) → ℝ,
      lagrangianKineticEnergy mMass X q' v t = lagrangianKineticEnergy mMass X (q t) v t)
    (hα_q : ∀ ν : Fin κ, ∀ q' : Fin (m + κ) → ℝ,
      α ν q' (projFirst m κ (deriv q t)) t = α ν (q t) (projFirst m κ (deriv q t)) t)
    (hq : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ q s)
    (hdq : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (deriv q) s)
    (hconstr : ∀ᶠ s in 𝓝 t, ∀ ν : Fin κ, explicitConstraint α ν (q s) (deriv q s) s = 0)
    (hnewton : SatisfiesNewton mMass (fun s ↦ X (q s) s) F Φ t)
    (hideal : ∀ w : Fin m → ℝ,
      dotProduct (Φ t) (nncVirtualDisp X α (q t) (projFirst m κ (deriv q t)) t w) = 0)
    (r : Fin m) :
    let T := lagrangianKineticEnergy mMass X
    deriv (fun s ↦
      partialDeriv r (fun w ↦ restrictedFn T α (q s) w s) (projFirst m κ (deriv q s))) t -
      ∑ ν : Fin κ,
        deriv (fun s ↦ partialDeriv r (fun w ↦ α ν (q s) w s) (projFirst m κ (deriv q s))) t *
          velPartial (Fin.natAdd m ν) T (q t) (deriv q t) t =
      generalizedForce (F t) X (q t) t (Fin.castAdd κ r) +
        ∑ ν : Fin κ,
          partialDeriv r (fun w ↦ α ν (q t) w t) (projFirst m κ (deriv q t)) *
            generalizedForce (F t) X (q t) t (Fin.natAdd m ν) := by
  have hv := voronecEquations_of_newton mMass X α q F Φ t hX hα hq hdq hconstr hnewton hideal r
  rw [voronecLHS_velOnly_eq (lagrangianKineticEnergy mMass X) α r q t hT_q hα_q] at hv
  exact hv

/-- Equivalence `\label{tequiv}` along any constrained `C^2` trajectory:
`\frac{d}{dt}\frac{\partial T^*}{\partial \dot{q}_r} - \sum_\nu \frac{d}{dt}(\frac{\partial
\alpha_\nu}{\partial \dot{q}_r})\frac{\partial T}{\partial \dot{q}_{m+\nu}} =
\frac{d}{dt}\frac{\partial T}{\partial \dot{q}_r} + \sum_\nu \frac{\partial \alpha_\nu}{\partial
\dot{q}_r}\frac{d}{dt}(\frac{\partial T}{\partial \dot{q}_{m+\nu}})`. -/
theorem deriv_partialDeriv_restrictedFn_sub_eq
    (T : (Fin (m + κ) → ℝ) → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    {q : ℝ → Fin (m + κ) → ℝ} {t : ℝ}
    (hT : ContDiffAt ℝ 2 (fun p : (Fin (m + κ) → ℝ) × (Fin (m + κ) → ℝ) × ℝ ↦
      T p.1 p.2.1 p.2.2) (q t, deriv q t, t))
    (hα : ∀ ν : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ α ν p.1 p.2.1 p.2.2)
      (q t, projFirst m κ (deriv q t), t))
    (hq : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ q s)
    (hdq : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (deriv q) s)
    (hconstr : ∀ᶠ s in 𝓝 t, ∀ ν : Fin κ, explicitConstraint α ν (q s) (deriv q s) s = 0)
    (r : Fin m) :
    deriv (fun s ↦
      partialDeriv r (fun w ↦ restrictedFn T α (q s) w s) (projFirst m κ (deriv q s))) t -
      ∑ ν : Fin κ,
        deriv (fun s ↦ partialDeriv r (fun w ↦ α ν (q s) w s) (projFirst m κ (deriv q s))) t *
          velPartial (Fin.natAdd m ν) T (q t) (deriv q t) t =
      deriv (fun s ↦ velPartial (Fin.castAdd κ r) T (q s) (deriv q s) s) t +
        ∑ ν : Fin κ,
          partialDeriv r (fun w ↦ α ν (q t) w t) (projFirst m κ (deriv q t)) *
            deriv (fun s ↦ velPartial (Fin.natAdd m ν) T (q s) (deriv q s) s) t := by
  have hred := lagrangianDeriv_add_sum_velPartial_eq_voronecLHS T α hT hα hq hdq hconstr r
  have hfull : Fin.addCases (projFirst m κ (deriv q t))
      (fun ν ↦ α ν (q t) (projFirst m κ (deriv q t)) t) = deriv q t :=
    ((explicitConstraint_eq_zero_iff α (q t) (deriv q t) t).mp hconstr.self_of_nhds).symm
  have hT_pv : DifferentiableAt ℝ
      (fun p : (Fin (m + κ) → ℝ) × (Fin (m + κ) → ℝ) ↦ T p.1 p.2 t)
      (q t, Fin.addCases (projFirst m κ (deriv q t))
        (fun ν ↦ α ν (q t) (projFirst m κ (deriv q t)) t)) := by
    rw [hfull]
    exact DifferentiableAt.comp
      (f := fun p : (Fin (m + κ) → ℝ) × (Fin (m + κ) → ℝ) ↦ (p.1, p.2, t))
      (q t, deriv q t) (hT.differentiableAt (by norm_num))
      (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk
        (hasFDerivAt_const (𝕜 := ℝ) t _))).differentiableAt
  have hα_q : ∀ ν : Fin κ,
      DifferentiableAt ℝ (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t) := fun ν ↦
    DifferentiableAt.comp (f := fun q' : Fin (m + κ) → ℝ ↦ (q', projFirst m κ (deriv q t), t))
      (q t) ((hα ν).differentiableAt (by norm_num))
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (q t) (projFirst m κ (deriv q t), t)).differentiableAt
  have hpos_cast := posPartial_eq_partialDeriv_restrictedFn_sub T α hT_pv hα_q (Fin.castAdd κ r)
  have hpos_nat : ∀ μ : Fin κ,
      posPartial (Fin.natAdd m μ) T (q t) (deriv q t) t =
        partialDeriv (Fin.natAdd m μ)
          (fun q' ↦ restrictedFn T α q' (projFirst m κ (deriv q t)) t) (q t) -
          ∑ ν : Fin κ, partialDeriv (Fin.natAdd m μ)
            (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t) *
            velPartial (Fin.natAdd m ν) T (q t) (deriv q t) t := fun μ ↦ by
    have hp := posPartial_eq_partialDeriv_restrictedFn_sub T α hT_pv hα_q (Fin.natAdd m μ)
    rwa [hfull] at hp
  rw [hfull] at hpos_cast
  simp only [lagrangianDeriv_apply, voronecLHS_apply, voronecCoeff_apply, hpos_cast,
    hpos_nat] at hred
  have hswap :
      (∑ μ : Fin κ, partialDeriv r (fun w ↦ α μ (q t) w t) (projFirst m κ (deriv q t)) *
        ∑ ν : Fin κ,
          partialDeriv (Fin.natAdd m μ) (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t) *
            velPartial (Fin.natAdd m ν) T (q t) (deriv q t) t) =
      ∑ ν : Fin κ,
        (∑ μ : Fin κ, partialDeriv r (fun w ↦ α μ (q t) w t) (projFirst m κ (deriv q t)) *
          partialDeriv (Fin.natAdd m μ) (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t)) *
          velPartial (Fin.natAdd m ν) T (q t) (deriv q t) t := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun μ _ ↦ by ring
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, hswap] at hred
  simp only [mul_comm (partialDeriv r _ _) (partialDeriv (Fin.natAdd m _) _ _)] at hred
  linarith

/-- Diagonal quadratic kinetic energy `T(v) = \frac{1}{2} \sum_i M_i v_i^2`. -/
noncomputable def diagQuadKineticEnergy {n : ℕ} (M : Fin n → ℝ) (v : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, M i * v i ^ 2

theorem diagQuadKineticEnergy_def {n : ℕ} (M : Fin n → ℝ) (v : Fin n → ℝ) :
    diagQuadKineticEnergy M v = (1 / 2 : ℝ) * ∑ i : Fin n, M i * v i ^ 2 := by rfl

@[simp] theorem diagQuadKineticEnergy_apply {n : ℕ} (M : Fin n → ℝ) (v : Fin n → ℝ) :
    diagQuadKineticEnergy M v = (1 / 2 : ℝ) * ∑ i : Fin n, M i * v i ^ 2 := by rfl

/-- In Cartesian coordinates (`X q t = q`, `D = n`), `lagrangianKineticEnergy` reduces to
`diagQuadKineticEnergy`. -/
theorem lagrangianKineticEnergy_id_eq_diagQuadKineticEnergy {n : ℕ}
    (M : Fin n → ℝ) (q v : Fin n → ℝ) (t : ℝ) :
    lagrangianKineticEnergy M (fun q' _ ↦ q') q v t = diagQuadKineticEnergy M v := by
  have hvel : lagrangianVel (fun q' _ ↦ q') q v t = v := by
    ext a
    have hpos : ∀ i : Fin n, posParamPartial (fun q' _ ↦ q') q t i a = if i = a then 1 else 0 :=
      fun i ↦ by rw [posParamPartial_apply]; exact partialDeriv_coord i a q
    have htm : timeParamPartial (fun q' _ ↦ q') q t a = 0 := by
      rw [timeParamPartial_apply, deriv_const]
    rw [lagrangianVel_apply, htm, add_zero]
    simp only [hpos, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [lagrangianKineticEnergy_apply, hvel, diagQuadKineticEnergy_apply]

/-- Restricted diagonal quadratic kinetic energy (`\label{tstarcart}`, with repaired mass index
`M (Fin.natAdd m ν)`). -/
theorem restrictedFn_diagQuadKineticEnergy
    (M : Fin (m + κ) → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) :
    restrictedFn (fun _ v _ ↦ diagQuadKineticEnergy M v) α q v_m t =
      (1 / 2 : ℝ) * ∑ r : Fin m, M (Fin.castAdd κ r) * v_m r ^ 2 +
        (1 / 2 : ℝ) * ∑ ν : Fin κ, M (Fin.natAdd m ν) * (α ν q v_m t) ^ 2 := by
  simp only [restrictedFn_apply, diagQuadKineticEnergy_apply, Fin.sum_univ_add,
    Fin.addCases_left, Fin.addCases_right, mul_add]

/-- Velocity partial derivative of `diagQuadKineticEnergy M`: `\partial_{v_i} T = M_i v_i`. -/
theorem velPartial_diagQuadKineticEnergy {n : ℕ}
    (M : Fin n → ℝ) (q v : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    velPartial i (fun _ v' _ ↦ diagQuadKineticEnergy M v') q v t = M i * v i := by
  rw [velPartial_apply]
  have hfun : (fun v' : Fin n → ℝ ↦ diagQuadKineticEnergy M v') =
      fun v' ↦ (1 / 2 : ℝ) * ∑ j : Fin n, M j * (v' j * v' j) := by
    ext v'; rw [diagQuadKineticEnergy_apply]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ by rw [sq])
  have hterm : ∀ j : Fin n, DifferentiableAt ℝ (fun v' : Fin n → ℝ ↦ M j * (v' j * v' j)) v :=
    fun j ↦ ((differentiableAt_pi.mp differentiableAt_id j).mul
      (differentiableAt_pi.mp differentiableAt_id j)).const_mul _
  rw [hfun, partialDeriv_const_mul, partialDeriv_finset_sum Finset.univ i fun j _ ↦ hterm j,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hji ↦ by
      rw [partialDeriv_const_mul,
        partialDeriv_mul i (differentiableAt_pi.mp differentiableAt_id j)
          (differentiableAt_pi.mp differentiableAt_id j),
        partialDeriv_coord_of_ne hji.symm, mul_zero, zero_mul, add_zero, mul_zero],
    partialDeriv_const_mul,
    partialDeriv_mul i (differentiableAt_pi.mp differentiableAt_id i)
      (differentiableAt_pi.mp differentiableAt_id i),
    partialDeriv_coord_self]
  ring

/-- Voronec equations for velocity-only constraints `\alpha` and diagonal
quadratic kinetic energy `T = \frac{1}{2}\sum_i M_i \dot{q}_i^2`. -/
theorem diagQuad_voronecEquations_of_newton
    (mMass : Fin D → ℝ) (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (M : Fin (m + κ) → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin (m + κ) → ℝ) (F Φ : ℝ → Fin D → ℝ) (t : ℝ)
    (hX : ∀ a : Fin D,
      ContDiffAt ℝ 3 (fun p : (Fin (m + κ) → ℝ) × ℝ ↦ X p.1 p.2 a) (q t, t))
    (hα : ∀ ν : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ α ν p.1 p.2.1 p.2.2)
      (q t, projFirst m κ (deriv q t), t))
    (hT_eq : ∀ q' v' s', lagrangianKineticEnergy mMass X q' v' s' = diagQuadKineticEnergy M v')
    (hα_q : ∀ ν : Fin κ, ∀ q' : Fin (m + κ) → ℝ,
      α ν q' (projFirst m κ (deriv q t)) t = α ν (q t) (projFirst m κ (deriv q t)) t)
    (hq : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ q s)
    (hdq : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (deriv q) s)
    (hconstr : ∀ᶠ s in 𝓝 t, ∀ ν : Fin κ, explicitConstraint α ν (q s) (deriv q s) s = 0)
    (hnewton : SatisfiesNewton mMass (fun s ↦ X (q s) s) F Φ t)
    (hideal : ∀ w : Fin m → ℝ,
      dotProduct (Φ t) (nncVirtualDisp X α (q t) (projFirst m κ (deriv q t)) t w) = 0)
    (r : Fin m) :
    M (Fin.castAdd κ r) * deriv (fun s ↦ deriv q s (Fin.castAdd κ r)) t +
      ∑ ν : Fin κ,
        M (Fin.natAdd m ν) *
          partialDeriv r (fun w ↦ α ν (q t) w t) (projFirst m κ (deriv q t)) *
          deriv (fun s ↦ α ν (q s) (projFirst m κ (deriv q s)) s) t =
      generalizedForce (F t) X (q t) t (Fin.castAdd κ r) +
        ∑ ν : Fin κ,
          partialDeriv r (fun w ↦ α ν (q t) w t) (projFirst m κ (deriv q t)) *
            generalizedForce (F t) X (q t) t (Fin.natAdd m ν) := by
  have hT_q : ∀ q' v',
      lagrangianKineticEnergy mMass X q' v' t = lagrangianKineticEnergy mMass X (q t) v' t :=
    fun q' v' ↦ by rw [hT_eq q' v' t, hT_eq (q t) v' t]
  have hvn := voronecEquations_velOnly_of_newton mMass X α q F Φ t hX hα hT_q hα_q
    hq hdq hconstr hnewton hideal r
  have hT2 := contDiffAt_lagrangianKineticEnergy mMass X hX
  have hteq := deriv_partialDeriv_restrictedFn_sub_eq
    (lagrangianKineticEnergy mMass X) α hT2 hα hq hdq hconstr r
  dsimp only at hvn
  rw [hteq] at hvn
  have hT_fun : lagrangianKineticEnergy mMass X = fun _ v' _ ↦ diagQuadKineticEnergy M v' := by
    ext q' v' s'; exact hT_eq q' v' s'
  have hvel_cast :
      deriv (fun s ↦ velPartial (Fin.castAdd κ r) (lagrangianKineticEnergy mMass X)
        (q s) (deriv q s) s) t =
      M (Fin.castAdd κ r) * deriv (fun s ↦ deriv q s (Fin.castAdd κ r)) t := by
    have hcurve :
        (fun s ↦ velPartial (Fin.castAdd κ r) (lagrangianKineticEnergy mMass X)
          (q s) (deriv q s) s) =
        fun s ↦ M (Fin.castAdd κ r) * deriv q s (Fin.castAdd κ r) := by
      ext s; rw [hT_fun, velPartial_diagQuadKineticEnergy]
    rw [hcurve, deriv_const_mul _ (differentiableAt_pi.mp hdq.self_of_nhds (Fin.castAdd κ r))]
  have hvel_nat : ∀ ν : Fin κ,
      deriv (fun s ↦ velPartial (Fin.natAdd m ν) (lagrangianKineticEnergy mMass X)
        (q s) (deriv q s) s) t =
      M (Fin.natAdd m ν) * deriv (fun s ↦ α ν (q s) (projFirst m κ (deriv q s)) s) t := by
    intro ν
    have hcurve :
        (fun s ↦ velPartial (Fin.natAdd m ν) (lagrangianKineticEnergy mMass X)
          (q s) (deriv q s) s) =
        fun s ↦ M (Fin.natAdd m ν) * deriv q s (Fin.natAdd m ν) := by
      ext s; rw [hT_fun, velPartial_diagQuadKineticEnergy]
    have hα_ev : (fun s ↦ deriv q s (Fin.natAdd m ν)) =ᶠ[𝓝 t]
        fun s ↦ α ν (q s) (projFirst m κ (deriv q s)) s :=
      hconstr.mono fun s hs ↦ by
        have hν := hs ν
        simp only [explicitConstraint_apply, sub_eq_zero] at hν
        exact hν
    rw [hcurve, deriv_const_mul _ (differentiableAt_pi.mp hdq.self_of_nhds (Fin.natAdd m ν)),
      hα_ev.deriv_eq]
  rw [hvel_cast] at hvn
  have hsum :
      (∑ ν : Fin κ,
        partialDeriv r (fun w ↦ α ν (q t) w t) (projFirst m κ (deriv q t)) *
          deriv (fun s ↦ velPartial (Fin.natAdd m ν) (lagrangianKineticEnergy mMass X)
            (q s) (deriv q s) s) t) =
      ∑ ν : Fin κ,
        M (Fin.natAdd m ν) *
          partialDeriv r (fun w ↦ α ν (q t) w t) (projFirst m κ (deriv q t)) *
          deriv (fun s ↦ α ν (q s) (projFirst m κ (deriv q s)) s) t :=
    Finset.sum_congr rfl fun ν _ ↦ by rw [hvel_nat ν]; ring
  rw [hsum] at hvn
  exact hvn

end FurtherSpecialForms

end Papers.arxiv_2305_17136
