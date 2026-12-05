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

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Virtual Displacements, Ideal Constraints, and d'Alembert Equations

Formalizes Section 3 (d'Alembert's principle `\label{dalamb}`–`\label{idconstr}`, compatible
instantaneous virtual displacements for `(HC)`, `(LNC)`, and `(NNC)` systems `\label{hatxnnc}`,
Remark `\label{baralphaalpha}`, and the projected equations of motion `\label{hlnc}`) of
Talamucci's paper `arXiv:2305.17136v1`.

## Main declarations

- `Papers.arxiv_2305_17136.hcVirtualDisp`,
  `Papers.arxiv_2305_17136.lncTangentVec`, `Papers.arxiv_2305_17136.lncVirtualDisp`,
  `Papers.arxiv_2305_17136.nncTangentVec`, `Papers.arxiv_2305_17136.nncVirtualDisp`:
  compatible instantaneous virtual displacements for `(HC)`, `(LNC)`, and `(NNC)` systems.
- `Papers.arxiv_2305_17136.partialDeriv_explicitVel_eq_nncTangentVec`,
  `Papers.arxiv_2305_17136.pushforward_mem_cetaevSubspace_eq_nncVirtualDisp`,
  `Papers.arxiv_2305_17136.lift_nncVirtualDisp_mem_cetaevSubspace`:
  velocity-derivative formula `\label{hatxnnc}` and correspondence with Četaev variations.
- `Papers.arxiv_2305_17136.baralphaalpha_iff_vel_mem_nncVirtualDisp`,
  `Papers.arxiv_2305_17136.vel_sub_timeParamPartial_eq_nncVirtualDisp_of_homog`:
  Remark `\label{baralphaalpha}` and degree-1 positive homogeneity corollary.
- `Papers.arxiv_2305_17136.hcEquationsOfMotion_of_newton`,
  `Papers.arxiv_2305_17136.lncEquationsOfMotion_of_newton`,
  `Papers.arxiv_2305_17136.nncEquationsOfMotion_of_newton`:
  projected d'Alembert equations of motion `\label{hlnc}`.

## Source correspondence

`nonolesempi.tex`, Section 3 (lines 982–1127).

## Formalization Notes

- `nonolesempi.tex:1084`: the mobility-free comparison expression derived from `\label{vellagrm}`
  minus `\partial_t X` misprints `\partial \alpha_\nu / \partial \dot{q}_r` (carrying an unbound
  index `r`) instead of `\alpha_\nu`; Remark `\label{baralphaalpha}` states the intended Euler
  identity.
- `nonolesempi.tex:1111, 1120`: subscript typo `\dot{q}_\nu` instead of `\dot{q}_{m+\nu}`.
-/

public section

namespace Papers.arxiv_2305_17136

open PaperLib.Dynamics

section DAlembertAndVirtualDisplacements

variable {D n m κ : ℕ}

/-- Instantaneous compatible virtual displacement for holonomic constraints `(HC)`:
`\sum_{j=1}^n w_j \partial_{q_j} X(q, t)`. -/
noncomputable def hcVirtualDisp (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    (q : Fin n → ℝ) (t : ℝ) (w : Fin n → ℝ) : Fin D → ℝ :=
  fun a ↦ ∑ j : Fin n, posParamPartial X q t j a * w j

theorem hcVirtualDisp_def (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    (q : Fin n → ℝ) (t : ℝ) (w : Fin n → ℝ) :
    hcVirtualDisp X q t w = fun a ↦ ∑ j : Fin n, posParamPartial X q t j a * w j := by rfl

@[simp] theorem hcVirtualDisp_apply (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    (q : Fin n → ℝ) (t : ℝ) (w : Fin n → ℝ) (a : Fin D) :
    hcVirtualDisp X q t w a = ∑ j : Fin n, posParamPartial X q t j a * w j := by rfl

/-- Tangent displacement direction `X_r` for linear nonholonomic constraints `(LNC)`:
`\partial_{q_r} X + \sum_{\nu=1}^k \alpha_{\nu,r} \partial_{q_{m+\nu}} X`. -/
noncomputable def lncTangentVec (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (αMat : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (t : ℝ) (r : Fin m) : Fin D → ℝ :=
  fun a ↦ posParamPartial X q t (Fin.castAdd κ r) a +
    ∑ ν : Fin κ, αMat ν r q t * posParamPartial X q t (Fin.natAdd m ν) a

theorem lncTangentVec_def (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (αMat : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (t : ℝ) (r : Fin m) :
    lncTangentVec X αMat q t r = fun a ↦ posParamPartial X q t (Fin.castAdd κ r) a +
      ∑ ν : Fin κ, αMat ν r q t * posParamPartial X q t (Fin.natAdd m ν) a := by rfl

@[simp] theorem lncTangentVec_apply (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (αMat : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (t : ℝ) (r : Fin m) (a : Fin D) :
    lncTangentVec X αMat q t r a = posParamPartial X q t (Fin.castAdd κ r) a +
      ∑ ν : Fin κ, αMat ν r q t * posParamPartial X q t (Fin.natAdd m ν) a := by rfl

/-- Instantaneous compatible virtual displacement for linear nonholonomic constraints `(LNC)`:
`\sum_{r=1}^m w_r X_r^{\mathrm{LNC}}`. -/
noncomputable def lncVirtualDisp (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (αMat : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (t : ℝ) (w : Fin m → ℝ) : Fin D → ℝ :=
  fun a ↦ ∑ r : Fin m, lncTangentVec X αMat q t r a * w r

theorem lncVirtualDisp_def (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (αMat : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (t : ℝ) (w : Fin m → ℝ) :
    lncVirtualDisp X αMat q t w =
      fun a ↦ ∑ r : Fin m, lncTangentVec X αMat q t r a * w r := by rfl

@[simp] theorem lncVirtualDisp_apply (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (αMat : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (t : ℝ) (w : Fin m → ℝ) (a : Fin D) :
    lncVirtualDisp X αMat q t w a = ∑ r : Fin m, lncTangentVec X αMat q t r a * w r := by rfl

/-- Tangent displacement direction `X_r` for nonlinear nonholonomic constraints `(NNC)`:
`\partial_{q_r} X + \sum_{\nu=1}^k (\partial_{\dot{q}_r} \alpha_\nu) \partial_{q_{m+\nu}} X`.
-/
noncomputable def nncTangentVec (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) (r : Fin m) : Fin D → ℝ :=
  fun a ↦ posParamPartial X q t (Fin.castAdd κ r) a +
    ∑ ν : Fin κ, partialDeriv r (fun w ↦ α ν q w t) v_m *
      posParamPartial X q t (Fin.natAdd m ν) a

theorem nncTangentVec_def (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) (r : Fin m) :
    nncTangentVec X α q v_m t r = fun a ↦ posParamPartial X q t (Fin.castAdd κ r) a +
      ∑ ν : Fin κ, partialDeriv r (fun w ↦ α ν q w t) v_m *
        posParamPartial X q t (Fin.natAdd m ν) a := by rfl

@[simp] theorem nncTangentVec_apply (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) (r : Fin m) (a : Fin D) :
    nncTangentVec X α q v_m t r a = posParamPartial X q t (Fin.castAdd κ r) a +
      ∑ ν : Fin κ, partialDeriv r (fun w ↦ α ν q w t) v_m *
        posParamPartial X q t (Fin.natAdd m ν) a := by rfl

/-- Instantaneous compatible virtual displacement for nonlinear nonholonomic constraints `(NNC)`:
`\sum_{r=1}^m w_r X_r^{\mathrm{NNC}}`. -/
noncomputable def nncVirtualDisp (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) (w : Fin m → ℝ) : Fin D → ℝ :=
  fun a ↦ ∑ r : Fin m, nncTangentVec X α q v_m t r a * w r

theorem nncVirtualDisp_def (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) (w : Fin m → ℝ) :
    nncVirtualDisp X α q v_m t w =
      fun a ↦ ∑ r : Fin m, nncTangentVec X α q v_m t r a * w r := by rfl

@[simp] theorem nncVirtualDisp_apply (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) (w : Fin m → ℝ) (a : Fin D) :
    nncVirtualDisp X α q v_m t w a =
      ∑ r : Fin m, nncTangentVec X α q v_m t r a * w r := by rfl

/-- Velocity derivative of the explicit ambient velocity `explicitVel` equals `nncTangentVec`. -/
theorem partialDeriv_explicitVel_eq_nncTangentVec
    (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    {q : Fin (m + κ) → ℝ} {v_m : Fin m → ℝ} {t : ℝ}
    (hα : ∀ ν : Fin κ, DifferentiableAt ℝ (fun w ↦ α ν q w t) v_m)
    (r : Fin m) (a : Fin D) :
    partialDeriv r (fun w ↦ explicitVel X α q w t a) v_m =
      nncTangentVec X α q v_m t r a := by
  let f1 : (Fin m → ℝ) → ℝ :=
    fun w ↦ ∑ s : Fin m, posParamPartial X q t (Fin.castAdd κ s) a * w s
  let f2 : (Fin m → ℝ) → ℝ :=
    fun w ↦ ∑ ν : Fin κ, posParamPartial X q t (Fin.natAdd m ν) a * α ν q w t
  have hfun : (fun w ↦ explicitVel X α q w t a) =
      fun w ↦ (f1 w + f2 w) + timeParamPartial X q t a := by
    ext w; exact explicitVel_apply X α q w t a
  have h1 : ∀ s : Fin m,
      DifferentiableAt ℝ (fun w : Fin m → ℝ ↦ posParamPartial X q t (Fin.castAdd κ s) a * w s)
        v_m :=
    fun s ↦ DifferentiableAt.const_mul
      (differentiableAt_pi.mp (differentiableAt_id : DifferentiableAt ℝ id v_m) s) _
  have h2 : ∀ ν : Fin κ,
      DifferentiableAt ℝ (fun w : Fin m → ℝ ↦ posParamPartial X q t (Fin.natAdd m ν) a * α ν q w t)
        v_m :=
    fun ν ↦ (hα ν).const_mul _
  have hf1 : DifferentiableAt ℝ f1 v_m := DifferentiableAt.fun_sum fun s _ ↦ h1 s
  have hf2 : DifferentiableAt ℝ f2 v_m := DifferentiableAt.fun_sum fun ν _ ↦ h2 ν
  rw [hfun,
    partialDeriv_add (f := fun w ↦ f1 w + f2 w) (g := fun _ ↦ timeParamPartial X q t a)
      r (hf1.add hf2) (differentiableAt_const _),
    partialDeriv_const, add_zero, partialDeriv_add r hf1 hf2,
    partialDeriv_finset_sum Finset.univ r (fun s _ ↦ h1 s),
    partialDeriv_finset_sum Finset.univ r (fun ν _ ↦ h2 ν),
    Finset.sum_eq_single_of_mem r (Finset.mem_univ r) fun s _ hsr ↦ by
      rw [partialDeriv_const_mul, partialDeriv_coord_of_ne hsr.symm, mul_zero],
    partialDeriv_const_mul, partialDeriv_coord_self, mul_one, nncTangentVec_apply]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun ν _ ↦ ?_)
  rw [partialDeriv_const_mul, mul_comm]

/-- Specialization of `nncTangentVec` to `explicitLinearAlpha` equals `lncTangentVec`. -/
theorem nncTangentVec_explicitLinearAlpha
    (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (αMat : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (β : Fin κ → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) (r : Fin m) :
    nncTangentVec X (explicitLinearAlpha αMat β) q v_m t r = lncTangentVec X αMat q t r := by
  ext a
  simp only [nncTangentVec_apply, lncTangentVec_apply]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun ν _ ↦ ?_)
  have hterm : ∀ j : Fin m, DifferentiableAt ℝ (fun w : Fin m → ℝ ↦ αMat ν j q t * w j) v_m :=
    fun j ↦ DifferentiableAt.const_mul
      (differentiableAt_pi.mp (differentiableAt_id : DifferentiableAt ℝ id v_m) j) _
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

/-- Pushforward of any Četaev variation `dq ∈ cetaevSubspace (explicitConstraint α) q v t`
along `posParamJacobian X q t` equals `nncVirtualDisp X α q (projFirst m κ v) t
(projFirst m κ dq)`. -/
theorem pushforward_mem_cetaevSubspace_eq_nncVirtualDisp
    (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    {q v dq : Fin (m + κ) → ℝ} {t : ℝ}
    (hα : ∀ ν : Fin κ, DifferentiableAt ℝ (fun w ↦ α ν q w t) (projFirst m κ v))
    (hdq : dq ∈ cetaevSubspace (explicitConstraint α) q v t) :
    (fun a ↦ ∑ i : Fin (m + κ), posParamPartial X q t i a * dq i) =
      nncVirtualDisp X α q (projFirst m κ v) t (projFirst m κ dq) := by
  rw [mem_cetaevSubspace_iff_dotProduct] at hdq
  have hdq_nat : ∀ ν : Fin κ, dq (Fin.natAdd m ν) =
      ∑ r : Fin m, partialDeriv r (fun w ↦ α ν q w t) (projFirst m κ v) *
        dq (Fin.castAdd κ r) := by
    intro ν
    have hν := hdq ν
    simp only [dotProduct, Fin.sum_univ_add, velPartial_explicitConstraint_castAdd,
      velPartial_explicitConstraint_natAdd α ν _ (hα ν), ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_mul, Finset.sum_neg_distrib] at hν
    linarith
  ext a
  rw [nncVirtualDisp_apply, Fin.sum_univ_add]
  simp only [nncTangentVec_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul, projFirst_apply]
  refine congrArg₂ (· + ·) rfl ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [hdq_nat ν, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

/-- Every `w : Fin m → ℝ` lifts canonically to a Četaev virtual displacement in
`cetaevSubspace (explicitConstraint α) q v t` whose pushforward is `nncVirtualDisp`. -/
theorem lift_nncVirtualDisp_mem_cetaevSubspace
    (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    {q v : Fin (m + κ) → ℝ} {t : ℝ}
    (hα : ∀ ν : Fin κ, DifferentiableAt ℝ (fun w ↦ α ν q w t) (projFirst m κ v))
    (w : Fin m → ℝ) :
    let dq : Fin (m + κ) → ℝ := Fin.addCases w fun ν ↦
      ∑ r : Fin m, partialDeriv r (fun u ↦ α ν q u t) (projFirst m κ v) * w r
    dq ∈ cetaevSubspace (explicitConstraint α) q v t ∧
      (fun a ↦ ∑ i : Fin (m + κ), posParamPartial X q t i a * dq i) =
        nncVirtualDisp X α q (projFirst m κ v) t w := by
  intro dq
  have hmem : dq ∈ cetaevSubspace (explicitConstraint α) q v t := by
    rw [mem_cetaevSubspace_iff_dotProduct]
    intro ν
    simp only [dotProduct, Fin.sum_univ_add, velPartial_explicitConstraint_castAdd,
      velPartial_explicitConstraint_natAdd α ν _ (hα ν), ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, dq, Fin.addCases_left, Fin.addCases_right,
      neg_mul, Finset.sum_neg_distrib, neg_add_cancel]
  refine ⟨hmem, ?_⟩
  have hpf := pushforward_mem_cetaevSubspace_eq_nncVirtualDisp X α hα hmem
  have hproj : projFirst m κ dq = w := by
    ext r; simp [dq, projFirst_apply, Fin.addCases_left]
  rwa [hproj] at hpf

/-- Criterion for equality between the velocity shift `explicitVel X α q v_m t -
timeParamPartial X q t` and `nncVirtualDisp X α q v_m t v_m`: they coincide whenever the Euler
identity `\sum_{i=1}^m \dot{q}_i \partial_{\dot{q}_i} \alpha_\nu = \alpha_\nu` holds. -/
theorem baralphaalpha_iff_vel_mem_nncVirtualDisp
    (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) :
    (∀ a : Fin D, explicitVel X α q v_m t a - timeParamPartial X q t a =
        nncVirtualDisp X α q v_m t v_m a) ↔
      (∀ a : Fin D, ∑ ν : Fin κ,
        (α ν q v_m t - ∑ r : Fin m, partialDeriv r (fun w ↦ α ν q w t) v_m * v_m r) *
          posParamPartial X q t (Fin.natAdd m ν) a = 0) := by
  refine forall_congr' fun a ↦ ?_
  rw [explicitVel_apply, nncVirtualDisp_apply]
  simp only [nncTangentVec_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  have hswap :
      (∑ r : Fin m, ∑ ν : Fin κ,
        partialDeriv r (fun w ↦ α ν q w t) v_m * posParamPartial X q t (Fin.natAdd m ν) a *
          v_m r) =
      ∑ ν : Fin κ,
        (∑ r : Fin m, partialDeriv r (fun w ↦ α ν q w t) v_m * v_m r) *
          posParamPartial X q t (Fin.natAdd m ν) a := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  rw [hswap]
  have hdiff :
      (∑ ν : Fin κ,
        (α ν q v_m t - ∑ r : Fin m, partialDeriv r (fun w ↦ α ν q w t) v_m * v_m r) *
          posParamPartial X q t (Fin.natAdd m ν) a) =
      (∑ ν : Fin κ, posParamPartial X q t (Fin.natAdd m ν) a * α ν q v_m t) -
      (∑ ν : Fin κ,
        (∑ r : Fin m, partialDeriv r (fun w ↦ α ν q w t) v_m * v_m r) *
          posParamPartial X q t (Fin.natAdd m ν) a) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    ring
  rw [hdiff, sub_eq_zero]
  constructor <;> intro h <;> linarith

/-- Under positive homogeneity of degree `1` in `v_m`, `\label{baralphaalpha}` holds and the
velocity shift `explicitVel X α q v_m t - timeParamPartial X q t` belongs to the `(NNC)` virtual
displacement space. -/
theorem vel_sub_timeParamPartial_eq_nncVirtualDisp_of_homog
    (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    {q : Fin (m + κ) → ℝ} {v_m : Fin m → ℝ} {t : ℝ}
    (hhom : ∀ (ν : Fin κ) (w : Fin m → ℝ) (lam : ℝ),
      0 < lam → α ν q (lam • w) t = lam * α ν q w t)
    (hdα : ∀ ν : Fin κ, DifferentiableAt ℝ (fun w ↦ α ν q w t) v_m) :
    (∀ ν : Fin κ, ∑ r : Fin m, v_m r * partialDeriv r (fun w ↦ α ν q w t) v_m = α ν q v_m t) ∧
      (∀ a : Fin D,
        explicitVel X α q v_m t a - timeParamPartial X q t a =
          nncVirtualDisp X α q v_m t v_m a) := by
  have heuler : ∀ ν : Fin κ,
      ∑ r : Fin m, v_m r * partialDeriv r (fun w ↦ α ν q w t) v_m = α ν q v_m t := by
    intro ν
    let F : (Fin m → ℝ) → (Fin m → ℝ) → ℝ → ℝ := fun _ w _ ↦ α ν q w t
    have hF : IsPositiveHomogeneousVel 1 F :=
      isPositiveHomogeneousVel_iff.mpr fun _ w _ lam hlam ↦ by
        simp only [F, Real.rpow_one]
        exact hhom ν w lam hlam
    simpa [F, velPartial_apply, Real.rpow_one] using
      euler_homogeneous_velPartial_eq (F := F) (q := v_m) (v := v_m) (t := t) hF (hdα ν)
  refine ⟨heuler, (baralphaalpha_iff_vel_mem_nncVirtualDisp X α q v_m t).mpr fun a ↦ ?_⟩
  refine Finset.sum_eq_zero fun ν _ ↦ ?_
  have hν := heuler ν
  have hswap : (∑ r : Fin m, partialDeriv r (fun w ↦ α ν q w t) v_m * v_m r) = α ν q v_m t := by
    rw [← hν]
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  rw [hswap, sub_self, zero_mul]

/-- Holonomic d'Alembert equations `(HC)`: Newton's law plus ideal holonomic virtual work yields
`(\dot{Q} - F) \cdot \partial_{q_j} X = 0`. -/
theorem hcEquationsOfMotion_of_newton
    (mMass : Fin D → ℝ) (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    (q : ℝ → Fin n → ℝ) (F Φ : ℝ → Fin D → ℝ) (t : ℝ)
    (hnewton : SatisfiesNewton mMass (fun s ↦ X (q s) s) F Φ t)
    (hideal : ∀ w : Fin n → ℝ, dotProduct (Φ t) (hcVirtualDisp X (q t) t w) = 0)
    (j : Fin n) :
    dotProduct
      (deriv (fun s ↦ linearMomentum mMass (deriv (fun τ ↦ X (q τ) τ) s)) t - F t)
      (posParamPartial X (q t) t j) = 0 := by
  have hΦj : dotProduct (Φ t) (posParamPartial X (q t) t j) = 0 := by
    have hw := hideal (Pi.single j (1 : ℝ))
    have heq : hcVirtualDisp X (q t) t (Pi.single j (1 : ℝ)) = posParamPartial X (q t) t j := by
      ext a
      rw [hcVirtualDisp_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun i _ hij ↦ by
        rw [Pi.single_eq_of_ne hij, mul_zero], Pi.single_eq_same, mul_one]
    rwa [heq] at hw
  have hdiff : deriv (fun s ↦ linearMomentum mMass (deriv (fun τ ↦ X (q τ) τ) s)) t - F t =
      Φ t := by
    rw [satisfiesNewton_iff.mp hnewton]; abel
  rw [hdiff, hΦj]

/-- Linear nonholonomic d'Alembert equations `(LNC)` from Newton's law and ideal constraints. -/
theorem lncEquationsOfMotion_of_newton
    (mMass : Fin D → ℝ) (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (αMat : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin (m + κ) → ℝ) (F Φ : ℝ → Fin D → ℝ) (t : ℝ)
    (hnewton : SatisfiesNewton mMass (fun s ↦ X (q s) s) F Φ t)
    (hideal : ∀ w : Fin m → ℝ, dotProduct (Φ t) (lncVirtualDisp X αMat (q t) t w) = 0)
    (r : Fin m) :
    dotProduct
      (deriv (fun s ↦ linearMomentum mMass (deriv (fun τ ↦ X (q τ) τ) s)) t - F t)
      (lncTangentVec X αMat (q t) t r) = 0 := by
  have hΦr : dotProduct (Φ t) (lncTangentVec X αMat (q t) t r) = 0 := by
    have hw := hideal (Pi.single r (1 : ℝ))
    have heq : lncVirtualDisp X αMat (q t) t (Pi.single r (1 : ℝ)) =
        lncTangentVec X αMat (q t) t r := by
      ext a
      rw [lncVirtualDisp_apply, Finset.sum_eq_single_of_mem r (Finset.mem_univ r) fun i _ hir ↦ by
        rw [Pi.single_eq_of_ne hir, mul_zero], Pi.single_eq_same, mul_one]
    rwa [heq] at hw
  have hdiff : deriv (fun s ↦ linearMomentum mMass (deriv (fun τ ↦ X (q τ) τ) s)) t - F t =
      Φ t := by
    rw [satisfiesNewton_iff.mp hnewton]; abel
  rw [hdiff, hΦr]

/-- Nonlinear nonholonomic d'Alembert equations `(NNC)` from Newton's law and ideal
constraints. -/
theorem nncEquationsOfMotion_of_newton
    (mMass : Fin D → ℝ) (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin (m + κ) → ℝ) (F Φ : ℝ → Fin D → ℝ) (t : ℝ)
    (hnewton : SatisfiesNewton mMass (fun s ↦ X (q s) s) F Φ t)
    (hideal : ∀ w : Fin m → ℝ,
      dotProduct (Φ t) (nncVirtualDisp X α (q t) (projFirst m κ (deriv q t)) t w) = 0)
    (r : Fin m) :
    dotProduct
      (deriv (fun s ↦ linearMomentum mMass (deriv (fun τ ↦ X (q τ) τ) s)) t - F t)
      (nncTangentVec X α (q t) (projFirst m κ (deriv q t)) t r) = 0 := by
  have hΦr : dotProduct (Φ t) (nncTangentVec X α (q t) (projFirst m κ (deriv q t)) t r) = 0 := by
    have hw := hideal (Pi.single r (1 : ℝ))
    have heq : nncVirtualDisp X α (q t) (projFirst m κ (deriv q t)) t (Pi.single r (1 : ℝ)) =
        nncTangentVec X α (q t) (projFirst m κ (deriv q t)) t r := by
      ext a
      rw [nncVirtualDisp_apply, Finset.sum_eq_single_of_mem r (Finset.mem_univ r) fun i _ hir ↦ by
        rw [Pi.single_eq_of_ne hir, mul_zero], Pi.single_eq_same, mul_one]
    rwa [heq] at hw
  have hdiff : deriv (fun s ↦ linearMomentum mMass (deriv (fun τ ↦ X (q τ) τ) s)) t - F t =
      Φ t := by
    rw [satisfiesNewton_iff.mp hnewton]; abel
  rw [hdiff, hΦr]

end DAlembertAndVirtualDisplacements

end Papers.arxiv_2305_17136
