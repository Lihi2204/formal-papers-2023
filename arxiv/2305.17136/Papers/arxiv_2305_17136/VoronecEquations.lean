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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Nonlinear Voronec Equations of Motion (Proposition 1)

Formalizes the second half of Section 3.1 of Talamucci's paper `arXiv:2305.17136v1`: derivative
interrelations between `T` and `T^*`, general `T \leftrightarrow T^*` Voronec
reduction, Proposition 1, and the
expanded formula `\label{b2}` for `B_r^\nu`.

## Main declarations

- `Papers.arxiv_2305_17136.generalizedForce`:
  generalized active force `\mathcal{F}^{(q_j)} = F \cdot \partial_{q_j} X`.
- `Papers.arxiv_2305_17136.voronecCoeff`, `Papers.arxiv_2305_17136.voronecLHS`:
  Voronec transpositional coefficient `B_r^\nu` and LHS of `\label{vnl}`.
- `Papers.arxiv_2305_17136.velPartial_eq_partialDeriv_restrictedFn_sub`,
  `Papers.arxiv_2305_17136.posPartial_eq_partialDeriv_restrictedFn_sub`:
  derivative interrelations between `T` and `T^*`.
- `Papers.arxiv_2305_17136.lagrangianDeriv_add_sum_velPartial_eq_voronecLHS`:
  general `T \leftrightarrow T^*` reduction.
- `Papers.arxiv_2305_17136.voronecEquations_of_newton`,
  `Papers.arxiv_2305_17136.voronecCoeff_eq_expanded`:
  Proposition 1 and expanded coefficient `B_r^\nu`.

## Source correspondence

`nonolesempi.tex`, Section 3.1 (lines 1200–1267).

## Formalization Notes

- `nonolesempi.tex:1254`: prose says `\dot{q}_{k+1}` instead of `\dot{q}_{m+1}`.
-/

public section

namespace Papers.arxiv_2305_17136

open PaperLib.Dynamics
open scoped Topology

section VoronecReduction

variable {D n m κ : ℕ}

/-- Generalized active force `\mathcal{F}^{(q_j)} = F \cdot \partial_{q_j} X`. -/
noncomputable def generalizedForce (F : Fin D → ℝ) (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    (q : Fin n → ℝ) (t : ℝ) (j : Fin n) : ℝ :=
  dotProduct F (posParamPartial X q t j)

theorem generalizedForce_def (F : Fin D → ℝ) (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    (q : Fin n → ℝ) (t : ℝ) (j : Fin n) :
    generalizedForce F X q t j = dotProduct F (posParamPartial X q t j) := by rfl

@[simp] theorem generalizedForce_apply (F : Fin D → ℝ) (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    (q : Fin n → ℝ) (t : ℝ) (j : Fin n) :
    generalizedForce F X q t j = dotProduct F (posParamPartial X q t j) := by rfl

/-- Nonlinear Voronec transpositional coefficient `B_r^\nu`. -/
noncomputable def voronecCoeff
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (ν : Fin κ) (r : Fin m) (q : ℝ → Fin (m + κ) → ℝ) (t : ℝ) : ℝ :=
  deriv (fun s ↦ partialDeriv r (fun w ↦ α ν (q s) w s) (projFirst m κ (deriv q s))) t -
    partialDeriv (Fin.castAdd κ r) (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t) -
    ∑ μ : Fin κ,
      partialDeriv r (fun w ↦ α μ (q t) w t) (projFirst m κ (deriv q t)) *
        partialDeriv (Fin.natAdd m μ)
          (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t)

theorem voronecCoeff_def
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (ν : Fin κ) (r : Fin m) (q : ℝ → Fin (m + κ) → ℝ) (t : ℝ) :
    voronecCoeff α ν r q t =
      deriv (fun s ↦ partialDeriv r (fun w ↦ α ν (q s) w s) (projFirst m κ (deriv q s))) t -
        partialDeriv (Fin.castAdd κ r) (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t) -
        ∑ μ : Fin κ,
          partialDeriv r (fun w ↦ α μ (q t) w t) (projFirst m κ (deriv q t)) *
            partialDeriv (Fin.natAdd m μ)
              (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t) := by rfl

@[simp] theorem voronecCoeff_apply
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (ν : Fin κ) (r : Fin m) (q : ℝ → Fin (m + κ) → ℝ) (t : ℝ) :
    voronecCoeff α ν r q t =
      deriv (fun s ↦ partialDeriv r (fun w ↦ α ν (q s) w s) (projFirst m κ (deriv q s))) t -
        partialDeriv (Fin.castAdd κ r) (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t) -
        ∑ μ : Fin κ,
          partialDeriv r (fun w ↦ α μ (q t) w t) (projFirst m κ (deriv q t)) *
            partialDeriv (Fin.natAdd m μ)
              (fun q' ↦ α ν q' (projFirst m κ (deriv q t)) t) (q t) := by rfl

/-- Left-hand side of the nonlinear Voronec equation `\label{vnl}` for an arbitrary function
`T(q, \dot{q}, t)`. -/
noncomputable def voronecLHS
    (T : (Fin (m + κ) → ℝ) → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (r : Fin m) (q : ℝ → Fin (m + κ) → ℝ) (t : ℝ) : ℝ :=
  deriv (fun s ↦
    partialDeriv r (fun w ↦ restrictedFn T α (q s) w s) (projFirst m κ (deriv q s))) t -
    partialDeriv (Fin.castAdd κ r)
      (fun q' ↦ restrictedFn T α q' (projFirst m κ (deriv q t)) t) (q t) -
    ∑ ν : Fin κ,
      partialDeriv (Fin.natAdd m ν)
        (fun q' ↦ restrictedFn T α q' (projFirst m κ (deriv q t)) t) (q t) *
        partialDeriv r (fun w ↦ α ν (q t) w t) (projFirst m κ (deriv q t)) -
    ∑ ν : Fin κ, voronecCoeff α ν r q t * velPartial (Fin.natAdd m ν) T (q t) (deriv q t) t

theorem voronecLHS_def
    (T : (Fin (m + κ) → ℝ) → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (r : Fin m) (q : ℝ → Fin (m + κ) → ℝ) (t : ℝ) :
    voronecLHS T α r q t =
      deriv (fun s ↦
        partialDeriv r (fun w ↦ restrictedFn T α (q s) w s) (projFirst m κ (deriv q s))) t -
        partialDeriv (Fin.castAdd κ r)
          (fun q' ↦ restrictedFn T α q' (projFirst m κ (deriv q t)) t) (q t) -
        ∑ ν : Fin κ,
          partialDeriv (Fin.natAdd m ν)
            (fun q' ↦ restrictedFn T α q' (projFirst m κ (deriv q t)) t) (q t) *
            partialDeriv r (fun w ↦ α ν (q t) w t) (projFirst m κ (deriv q t)) -
        ∑ ν : Fin κ, voronecCoeff α ν r q t *
          velPartial (Fin.natAdd m ν) T (q t) (deriv q t) t := by rfl

@[simp] theorem voronecLHS_apply
    (T : (Fin (m + κ) → ℝ) → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (r : Fin m) (q : ℝ → Fin (m + κ) → ℝ) (t : ℝ) :
    voronecLHS T α r q t =
      deriv (fun s ↦
        partialDeriv r (fun w ↦ restrictedFn T α (q s) w s) (projFirst m κ (deriv q s))) t -
        partialDeriv (Fin.castAdd κ r)
          (fun q' ↦ restrictedFn T α q' (projFirst m κ (deriv q t)) t) (q t) -
        ∑ ν : Fin κ,
          partialDeriv (Fin.natAdd m ν)
            (fun q' ↦ restrictedFn T α q' (projFirst m κ (deriv q t)) t) (q t) *
            partialDeriv r (fun w ↦ α ν (q t) w t) (projFirst m κ (deriv q t)) -
        ∑ ν : Fin κ, voronecCoeff α ν r q t *
          velPartial (Fin.natAdd m ν) T (q t) (deriv q t) t := by rfl

/-- Velocity-partial relation between `T` and `T^*` (`\label{relder}`, part 1):
`\partial_{\dot{q}_r} T = \partial_{\dot{q}_r} T^* -
\sum_\nu (\partial_{\dot{q}_r}\alpha_\nu)\,\partial_{\dot{q}_{m+\nu}} T`. -/
theorem velPartial_eq_partialDeriv_restrictedFn_sub
    (T : (Fin (m + κ) → ℝ) → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    {q : Fin (m + κ) → ℝ} {v_m : Fin m → ℝ} {t : ℝ}
    (hT_v : DifferentiableAt ℝ (fun v' ↦ T q v' t) (Fin.addCases v_m fun ν ↦ α ν q v_m t))
    (hα_v : ∀ ν : Fin κ, DifferentiableAt ℝ (fun w ↦ α ν q w t) v_m)
    (r : Fin m) :
    velPartial (Fin.castAdd κ r) T q (Fin.addCases v_m fun ν ↦ α ν q v_m t) t =
      partialDeriv r (fun w ↦ restrictedFn T α q w t) v_m -
        ∑ ν : Fin κ, partialDeriv r (fun w ↦ α ν q w t) v_m *
          velPartial (Fin.natAdd m ν) T q (Fin.addCases v_m fun ν ↦ α ν q v_m t) t := by
  let φ : (Fin m → ℝ) → Fin (m + κ) → ℝ := fun w ↦ Fin.addCases w fun ν ↦ α ν q w t
  have hφ : DifferentiableAt ℝ φ v_m := by
    rw [differentiableAt_pi]
    intro i
    induction i using Fin.addCases with
    | left s =>
      simpa only [φ, Fin.addCases_left] using differentiableAt_pi.mp differentiableAt_id s
    | right ν =>
      simpa only [φ, Fin.addCases_right] using hα_v ν
  have hcomp : partialDeriv r (fun w ↦ restrictedFn T α q w t) v_m =
      ∑ i : Fin (m + κ), partialDeriv i (fun v' ↦ T q v' t) (φ v_m) *
        partialDeriv r (fun w ↦ φ w i) v_m := by
    have hr : (fun w ↦ restrictedFn T α q w t) = fun w ↦ T q (φ w) t := by
      ext w; exact restrictedFn_apply T α q w t
    rw [hr]
    exact partialDeriv_comp_fin hT_v hφ r
  rw [hcomp, Fin.sum_univ_add]
  have hleft :
      (∑ s : Fin m, partialDeriv (Fin.castAdd κ s) (fun v' ↦ T q v' t) (φ v_m) *
        partialDeriv r (fun w ↦ φ w (Fin.castAdd κ s)) v_m) =
      velPartial (Fin.castAdd κ r) T q (φ v_m) t := by
    rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ r)]
    · have hid : (fun w ↦ φ w (Fin.castAdd κ r)) = fun w ↦ w r := by
        ext w; simp [φ, Fin.addCases_left]
      rw [hid, partialDeriv_coord_self, mul_one, velPartial_apply]
    · intro s _ hsr
      have hid : (fun w ↦ φ w (Fin.castAdd κ s)) = fun w ↦ w s := by
        ext w; simp [φ, Fin.addCases_left]
      rw [hid, partialDeriv_coord_of_ne hsr.symm, mul_zero]
  have hright :
      (∑ ν : Fin κ, partialDeriv (Fin.natAdd m ν) (fun v' ↦ T q v' t) (φ v_m) *
        partialDeriv r (fun w ↦ φ w (Fin.natAdd m ν)) v_m) =
      ∑ ν : Fin κ, partialDeriv r (fun w ↦ α ν q w t) v_m *
        velPartial (Fin.natAdd m ν) T q (φ v_m) t := by
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    have hαfun : (fun w ↦ φ w (Fin.natAdd m ν)) = fun w ↦ α ν q w t := by
      ext w; simp [φ, Fin.addCases_right]
    rw [hαfun, velPartial_apply, mul_comm]
  rw [hleft, hright]
  change _ = velPartial (Fin.castAdd κ r) T q (φ v_m) t + _ - _
  ring

/-- Configuration-partial relation between `T` and `T^*` (`\label{relder}`, part 2):
`\partial_{q_j} T = \partial_{q_j} T^* -
\sum_\nu (\partial_{q_j}\alpha_\nu)\,\partial_{\dot{q}_{m+\nu}} T`. -/
theorem posPartial_eq_partialDeriv_restrictedFn_sub
    (T : (Fin (m + κ) → ℝ) → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    {q : Fin (m + κ) → ℝ} {v_m : Fin m → ℝ} {t : ℝ}
    (hT : DifferentiableAt ℝ (fun p : (Fin (m + κ) → ℝ) × (Fin (m + κ) → ℝ) ↦ T p.1 p.2 t)
      (q, Fin.addCases v_m fun ν ↦ α ν q v_m t))
    (hα_q : ∀ ν : Fin κ, DifferentiableAt ℝ (fun q' ↦ α ν q' v_m t) q)
    (j : Fin (m + κ)) :
    posPartial j T q (Fin.addCases v_m fun ν ↦ α ν q v_m t) t =
      partialDeriv j (fun q' ↦ restrictedFn T α q' v_m t) q -
        ∑ ν : Fin κ, partialDeriv j (fun q' ↦ α ν q' v_m t) q *
          velPartial (Fin.natAdd m ν) T q (Fin.addCases v_m fun ν ↦ α ν q v_m t) t := by
  let vFull : Fin (m + κ) → ℝ := Fin.addCases v_m fun ν ↦ α ν q v_m t
  let ψ2 : (Fin (m + κ) → ℝ) → Fin (m + κ) → ℝ :=
    fun q' ↦ Fin.addCases v_m fun ν ↦ α ν q' v_m t
  have hψ2 : DifferentiableAt ℝ ψ2 q := by
    rw [differentiableAt_pi]
    intro i
    induction i using Fin.addCases with
    | left s =>
      simpa only [ψ2, Fin.addCases_left] using differentiableAt_const (v_m s)
    | right ν =>
      simpa only [ψ2, Fin.addCases_right] using hα_q ν
  have hcomp := (hT.hasFDerivAt.comp q
    ((hasFDerivAt_id q).prodMk hψ2.hasFDerivAt)).fderiv
  have hfd_eval := congrArg (fun L ↦ L (Pi.single j (1 : ℝ))) hcomp
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply] at hfd_eval
  have hlhs : partialDeriv j (fun q' ↦ restrictedFn T α q' v_m t) q =
      fderiv ℝ (fun p : (Fin (m + κ) → ℝ) × (Fin (m + κ) → ℝ) ↦ T p.1 p.2 t) (q, vFull)
        (Pi.single j 1, fderiv ℝ ψ2 q (Pi.single j 1)) := by
    have hr : (fun q' ↦ restrictedFn T α q' v_m t) = fun q' ↦ T q' (ψ2 q') t := by
      ext q'; exact restrictedFn_apply T α q' v_m t
    rw [hr, partialDeriv_apply]
    simpa [Function.comp_def, ψ2, vFull] using hfd_eval
  let u : Fin (m + κ) → ℝ := fderiv ℝ ψ2 q (Pi.single j 1)
  have hu_left : ∀ r : Fin m, u (Fin.castAdd κ r) = 0 := fun r ↦ by
    have hcoord := ((hasFDerivAt_apply (𝕜 := ℝ) (Fin.castAdd κ r) (ψ2 q)).comp q
      hψ2.hasFDerivAt).fderiv
    have heval := congrArg (fun L ↦ L (Pi.single j (1 : ℝ))) hcoord
    have hconst : (fun q' : Fin (m + κ) → ℝ ↦ ψ2 q' (Fin.castAdd κ r)) =
        fun _ ↦ v_m r := funext fun _ ↦ Fin.addCases_left _
    simpa [u, Function.comp_def, hconst] using heval.symm
  have hu_right : ∀ ν : Fin κ, u (Fin.natAdd m ν) = partialDeriv j (fun q' ↦ α ν q' v_m t) q :=
    fun ν ↦ by
      have hcoord := ((hasFDerivAt_apply (𝕜 := ℝ) (Fin.natAdd m ν) (ψ2 q)).comp q
        hψ2.hasFDerivAt).fderiv
      have heval := congrArg (fun L ↦ L (Pi.single j (1 : ℝ))) hcoord
      have hfn : (fun q' : Fin (m + κ) → ℝ ↦ ψ2 q' (Fin.natAdd m ν)) =
          fun q' ↦ α ν q' v_m t := funext fun _ ↦ Fin.addCases_right _
      simpa [u, Function.comp_def, partialDeriv_apply, hfn] using heval.symm
  have hsplit : (Pi.single j (1 : ℝ), u) =
      (Pi.single j (1 : ℝ), (0 : Fin (m + κ) → ℝ)) +
        ((0 : Fin (m + κ) → ℝ), ∑ ν : Fin κ, u (Fin.natAdd m ν) •
          Pi.single (Fin.natAdd m ν) (1 : ℝ)) := by
    apply Prod.ext
    · ext s; simp
    · ext i
      induction i using Fin.addCases with
      | left r =>
        have hne : ∀ x : Fin κ, Fin.castAdd κ r ≠ Fin.natAdd m x := fun x h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        simp [hu_left r, Finset.sum_apply, hne]
      | right ν => simp [Finset.sum_apply, Pi.single_apply]
  have hsum_pair :
      ((0 : Fin (m + κ) → ℝ), ∑ ν : Fin κ, u (Fin.natAdd m ν) •
        Pi.single (Fin.natAdd m ν) (1 : ℝ)) =
      ∑ ν : Fin κ, u (Fin.natAdd m ν) •
        ((0 : Fin (m + κ) → ℝ), Pi.single (Fin.natAdd m ν) (1 : ℝ)) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · simp only [Prod.snd_sum, Prod.smul_snd]
  have hpos_term :
      fderiv ℝ (fun p : (Fin (m + κ) → ℝ) × (Fin (m + κ) → ℝ) ↦ T p.1 p.2 t) (q, vFull)
        (Pi.single j 1, 0) = posPartial j T q vFull t := by
    have hcomp1 := congrArg (fun L ↦ L (Pi.single j (1 : ℝ)))
      (hT.hasFDerivAt.comp q (hasFDerivAt_prodMk_left (𝕜 := ℝ) q vFull)).fderiv
    simpa [Function.comp_def, posPartial_apply, partialDeriv_apply] using hcomp1.symm
  have hvel_term : ∀ ν : Fin κ,
      fderiv ℝ (fun p : (Fin (m + κ) → ℝ) × (Fin (m + κ) → ℝ) ↦ T p.1 p.2 t) (q, vFull)
        (u (Fin.natAdd m ν) • ((0 : Fin (m + κ) → ℝ), Pi.single (Fin.natAdd m ν) (1 : ℝ))) =
      partialDeriv j (fun q' ↦ α ν q' v_m t) q * velPartial (Fin.natAdd m ν) T q vFull t :=
    fun ν ↦ by
      rw [map_smul, smul_eq_mul, hu_right ν]
      have hcomp2 := congrArg (fun L ↦ L (Pi.single (Fin.natAdd m ν) (1 : ℝ)))
        (hT.hasFDerivAt.comp vFull (hasFDerivAt_prodMk_right (𝕜 := ℝ) q vFull)).fderiv
      have heq : fderiv ℝ (fun p : (Fin (m + κ) → ℝ) × (Fin (m + κ) → ℝ) ↦ T p.1 p.2 t)
          (q, vFull) (0, Pi.single (Fin.natAdd m ν) 1) =
          velPartial (Fin.natAdd m ν) T q vFull t := by
        simpa [Function.comp_def, velPartial_apply, partialDeriv_apply] using hcomp2.symm
      rw [heq]
  change posPartial j T q vFull t =
    partialDeriv j (fun q' ↦ restrictedFn T α q' v_m t) q -
      ∑ ν : Fin κ, partialDeriv j (fun q' ↦ α ν q' v_m t) q *
        velPartial (Fin.natAdd m ν) T q vFull t
  rw [hlhs, hsplit, map_add, hsum_pair, map_sum, hpos_term,
    Finset.sum_congr rfl fun ν _ ↦ hvel_term ν]
  ring

private lemma differentiableAt_partialDeriv_vel_alpha
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    {q : ℝ → Fin (m + κ) → ℝ} {t : ℝ}
    (hα : ∀ ν : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ α ν p.1 p.2.1 p.2.2)
      (q t, projFirst m κ (deriv q t), t))
    (hq : DifferentiableAt ℝ q t) (hdq : DifferentiableAt ℝ (deriv q) t)
    (ν : Fin κ) (r : Fin m) :
    DifferentiableAt ℝ (fun s ↦
      partialDeriv r (fun w ↦ α ν (q s) w s) (projFirst m κ (deriv q s))) t := by
  let g : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ → ℝ := fun p ↦ α ν p.1 p.2.1 p.2.2
  let e : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ := (0, Pi.single r 1, 0)
  have hgev : ∀ᶠ p in 𝓝 (q t, projFirst m κ (deriv q t), t), DifferentiableAt ℝ g p :=
    ((hα ν).eventually (by norm_num)).mono fun _ hp ↦ hp.differentiableAt (by norm_num)
  have hcurve_ev :
      (fun s ↦ partialDeriv r (fun w ↦ α ν (q s) w s) (projFirst m κ (deriv q s))) =ᶠ[𝓝 t]
        fun s ↦ fderiv ℝ g (q s, projFirst m κ (deriv q s), s) e := by
    have hcont_proj : Continuous (projFirst m κ) :=
      continuous_pi fun j ↦ by
        simpa [projFirst_apply] using
          (continuous_apply (Fin.castAdd κ j) :
            Continuous fun v : Fin (m + κ) → ℝ ↦ v (Fin.castAdd κ j))
    have hcont : ContinuousAt (fun s : ℝ ↦ (q s, projFirst m κ (deriv q s), s)) t :=
      hq.continuousAt.prodMk
        ((hcont_proj.continuousAt.comp hdq.continuousAt).prodMk continuousAt_id)
    exact (hcont.tendsto.eventually hgev).mono fun s hs ↦ by
      dsimp only
      rw [partialDeriv_apply]
      have harg := (hasFDerivAt_const (𝕜 := ℝ) (q s) (projFirst m κ (deriv q s))).prodMk
        ((hasFDerivAt_id (𝕜 := ℝ) (projFirst m κ (deriv q s))).prodMk
          (hasFDerivAt_const (𝕜 := ℝ) s (projFirst m κ (deriv q s))))
      simpa [Function.comp_def, e] using congrArg (fun L ↦ L (Pi.single r (1 : ℝ)))
        (hs.hasFDerivAt.comp (projFirst m κ (deriv q s)) harg).fderiv
  have hproj_diff : DifferentiableAt ℝ (fun s ↦ projFirst m κ (deriv q s)) t :=
    differentiableAt_pi.mpr fun j ↦ by
      simpa [projFirst_apply] using differentiableAt_pi.mp hdq (Fin.castAdd κ j)
  have hfd : DifferentiableAt ℝ
      (fun s ↦ fderiv ℝ g (q s, projFirst m κ (deriv q s), s) e) t :=
    DifferentiableAt.comp (f := fun s : ℝ ↦ (q s, projFirst m κ (deriv q s), s)) t
      ((((hα ν).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const _))
      (hq.prodMk (hproj_diff.prodMk differentiableAt_id))
  exact hfd.congr_of_eventuallyEq hcurve_ev

/-- Fundamental `T <-> T^*` Voronec reduction identity:
for any `C^2` Lagrangian `T(q, v, t)` along a `C^2` constrained trajectory `q`,
`\mathcal{D}_r T + \sum_\nu (\partial_{\dot{q}_r}\alpha_\nu)\,\mathcal{D}_{m+\nu} T =
\mathrm{voronecLHS}\,T\,\alpha\,r\,q\,t`. -/
theorem lagrangianDeriv_add_sum_velPartial_eq_voronecLHS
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
    lagrangianDeriv (Fin.castAdd κ r) T q t +
        ∑ ν : Fin κ, partialDeriv r (fun w ↦ α ν (q t) w t) (projFirst m κ (deriv q t)) *
          lagrangianDeriv (Fin.natAdd m ν) T q t =
      voronecLHS T α r q t := by
  let v_m : ℝ → Fin m → ℝ := fun s ↦ projFirst m κ (deriv q s)
  let A : ℝ → ℝ := fun s ↦ partialDeriv r (fun w ↦ restrictedFn T α (q s) w s) (v_m s)
  let B : Fin κ → ℝ → ℝ := fun ν s ↦ partialDeriv r (fun w ↦ α ν (q s) w s) (v_m s)
  let C : Fin κ → ℝ → ℝ := fun ν s ↦ velPartial (Fin.natAdd m ν) T (q s) (deriv q s) s
  have hfull_ev : ∀ᶠ s in 𝓝 t,
      Fin.addCases (v_m s) (fun ν ↦ α ν (q s) (v_m s) s) = deriv q s :=
    hconstr.mono fun s hs ↦ ((explicitConstraint_eq_zero_iff α (q s) (deriv q s) s).mp hs).symm
  have hT_ev : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ
      (fun p : (Fin (m + κ) → ℝ) × (Fin (m + κ) → ℝ) × ℝ ↦ T p.1 p.2.1 p.2.2)
      (q s, deriv q s, s) :=
    ((hq.self_of_nhds.continuousAt.prodMk
      (hdq.self_of_nhds.continuousAt.prodMk continuousAt_id)).tendsto.eventually
      ((hT.eventually (by norm_num)).mono fun _ hp ↦ hp.differentiableAt (by norm_num)))
  have hα_ev : ∀ ν : Fin κ, ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ α ν p.1 p.2.1 p.2.2)
      (q s, v_m s, s) := fun ν ↦ by
    have hcont_proj : Continuous (projFirst m κ) :=
      continuous_pi fun j ↦ by
        simpa [projFirst_apply] using
          (continuous_apply (Fin.castAdd κ j) :
            Continuous fun v : Fin (m + κ) → ℝ ↦ v (Fin.castAdd κ j))
    have hcont : ContinuousAt (fun s : ℝ ↦ (q s, v_m s, s)) t :=
      hq.self_of_nhds.continuousAt.prodMk
        ((hcont_proj.continuousAt.comp hdq.self_of_nhds.continuousAt).prodMk continuousAt_id)
    exact hcont.tendsto.eventually
      (((hα ν).eventually (by norm_num)).mono fun _ hp ↦ hp.differentiableAt (by norm_num))
  have hT_vel_ev : ∀ᶠ s in 𝓝 t,
      DifferentiableAt ℝ (fun v' ↦ T (q s) v' s) (deriv q s) :=
    hT_ev.mono fun s hs ↦ by
      rw [show (fun v' ↦ T (q s) v' s) =
        (fun p : (Fin (m + κ) → ℝ) × (Fin (m + κ) → ℝ) × ℝ ↦ T p.1 p.2.1 p.2.2) ∘
          (fun v' ↦ (q s, v', s)) from rfl]
      exact DifferentiableAt.comp (f := fun v' : Fin (m + κ) → ℝ ↦ (q s, v', s)) (deriv q s) hs
        ((hasFDerivAt_const (𝕜 := ℝ) (q s) (deriv q s)).prodMk
          ((hasFDerivAt_id (𝕜 := ℝ) (deriv q s)).prodMk
            (hasFDerivAt_const (𝕜 := ℝ) s (deriv q s)))).differentiableAt
  have hα_vel_ev : ∀ᶠ s in 𝓝 t, ∀ ν : Fin κ,
      DifferentiableAt ℝ (fun w ↦ α ν (q s) w s) (v_m s) :=
    (Filter.eventually_all.mpr hα_ev).mono fun s hs ν ↦ by
      rw [show (fun w ↦ α ν (q s) w s) =
        (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ α ν p.1 p.2.1 p.2.2) ∘
          (fun w ↦ (q s, w, s)) from rfl]
      exact DifferentiableAt.comp (f := fun w : Fin m → ℝ ↦ (q s, w, s)) (v_m s) (hs ν)
        ((hasFDerivAt_const (𝕜 := ℝ) (q s) (v_m s)).prodMk
          ((hasFDerivAt_id (𝕜 := ℝ) (v_m s)).prodMk
            (hasFDerivAt_const (𝕜 := ℝ) s (v_m s)))).differentiableAt
  have hvel_ev :
      (fun s ↦ velPartial (Fin.castAdd κ r) T (q s) (deriv q s) s) =ᶠ[𝓝 t]
        fun s ↦ A s - ∑ ν : Fin κ, B ν s * C ν s :=
    (hfull_ev.and (hT_vel_ev.and hα_vel_ev)).mono fun s ⟨hfs, hTs, hαs⟩ ↦ by
      have hTs' : DifferentiableAt ℝ (fun v' ↦ T (q s) v' s)
          (Fin.addCases (v_m s) (fun ν ↦ α ν (q s) (v_m s) s)) := by rwa [hfs]
      have hre := velPartial_eq_partialDeriv_restrictedFn_sub T α hTs' hαs r
      simp only [A, B, C]
      rwa [hfs] at hre
  have hB_diff : ∀ ν : Fin κ, DifferentiableAt ℝ (B ν) t :=
    fun ν ↦ differentiableAt_partialDeriv_vel_alpha α hα hq.self_of_nhds hdq.self_of_nhds ν r
  have hC_diff : ∀ ν : Fin κ, DifferentiableAt ℝ (C ν) t :=
    fun ν ↦ differentiableAt_velPartial_along (Fin.natAdd m ν) hT hq.self_of_nhds hdq.self_of_nhds
  have hvel_diff :
      DifferentiableAt ℝ (fun s ↦ velPartial (Fin.castAdd κ r) T (q s) (deriv q s) s) t :=
    differentiableAt_velPartial_along (Fin.castAdd κ r) hT hq.self_of_nhds hdq.self_of_nhds
  have hA_diff : DifferentiableAt ℝ A t := by
    have hA_ev : A =ᶠ[𝓝 t]
        fun s ↦ velPartial (Fin.castAdd κ r) T (q s) (deriv q s) s + ∑ ν : Fin κ, B ν s * C ν s :=
      hvel_ev.mono fun s hs ↦ by linarith
    exact (hvel_diff.fun_add
      (DifferentiableAt.fun_sum fun ν _ ↦ (hB_diff ν).fun_mul (hC_diff ν))).congr_of_eventuallyEq
      hA_ev
  have hderiv_vel :
      deriv (fun s ↦ velPartial (Fin.castAdd κ r) T (q s) (deriv q s) s) t =
        deriv A t - ∑ ν : Fin κ, (deriv (B ν) t * C ν t + B ν t * deriv (C ν) t) := by
    rw [hvel_ev.deriv_eq,
      (hA_diff.hasDerivAt.fun_sub (HasDerivAt.fun_sum (u := Finset.univ) fun ν _ ↦
        (hB_diff ν).hasDerivAt.fun_mul (hC_diff ν).hasDerivAt)).deriv]
  have hT_posvel_at :
      DifferentiableAt ℝ (fun p : (Fin (m + κ) → ℝ) × (Fin (m + κ) → ℝ) ↦ T p.1 p.2 t)
        (q t, Fin.addCases (v_m t) (fun ν ↦ α ν (q t) (v_m t) t)) := by
    rw [hfull_ev.self_of_nhds]
    have hTt := hT.differentiableAt (by norm_num)
    rw [show (fun p : (Fin (m + κ) → ℝ) × (Fin (m + κ) → ℝ) ↦ T p.1 p.2 t) =
      (fun p : (Fin (m + κ) → ℝ) × (Fin (m + κ) → ℝ) × ℝ ↦ T p.1 p.2.1 p.2.2) ∘
        (fun p ↦ (p.1, p.2, t)) from rfl]
    exact DifferentiableAt.comp
      (f := fun p : (Fin (m + κ) → ℝ) × (Fin (m + κ) → ℝ) ↦ (p.1, p.2, t))
      (q t, deriv q t) hTt
      (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk
        (hasFDerivAt_const (𝕜 := ℝ) t _))).differentiableAt
  have hα_q_at : ∀ ν : Fin κ, DifferentiableAt ℝ (fun q' ↦ α ν q' (v_m t) t) (q t) := fun ν ↦ by
    have hαt := (hα ν).differentiableAt (by norm_num)
    rw [show (fun q' ↦ α ν q' (v_m t) t) =
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ α ν p.1 p.2.1 p.2.2) ∘
        (fun q' ↦ (q', v_m t, t)) from rfl]
    exact DifferentiableAt.comp (f := fun q' : Fin (m + κ) → ℝ ↦ (q', v_m t, t)) (q t) hαt
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (q t) (v_m t, t)).differentiableAt
  have hpos_cast := posPartial_eq_partialDeriv_restrictedFn_sub T α hT_posvel_at hα_q_at
    (Fin.castAdd κ r)
  have hpos_nat : ∀ μ : Fin κ,
      posPartial (Fin.natAdd m μ) T (q t) (deriv q t) t =
        partialDeriv (Fin.natAdd m μ) (fun q' ↦ restrictedFn T α q' (v_m t) t) (q t) -
          ∑ ν : Fin κ, partialDeriv (Fin.natAdd m μ) (fun q' ↦ α ν q' (v_m t) t) (q t) * C ν t :=
    fun μ ↦ by
      have hp := posPartial_eq_partialDeriv_restrictedFn_sub T α hT_posvel_at hα_q_at
        (Fin.natAdd m μ)
      rwa [hfull_ev.self_of_nhds] at hp
  rw [hfull_ev.self_of_nhds] at hpos_cast
  simp only [lagrangianDeriv_apply, voronecLHS_apply, voronecCoeff_apply, hderiv_vel,
    hpos_cast, hpos_nat]
  change deriv A t - ∑ ν : Fin κ, (deriv (B ν) t * C ν t + B ν t * deriv (C ν) t) -
      (partialDeriv (Fin.castAdd κ r) (fun q' ↦ restrictedFn T α q' (v_m t) t) (q t) -
        ∑ ν : Fin κ, partialDeriv (Fin.castAdd κ r) (fun q' ↦ α ν q' (v_m t) t) (q t) * C ν t) +
      ∑ ν : Fin κ, B ν t * (deriv (C ν) t -
        (partialDeriv (Fin.natAdd m ν) (fun q' ↦ restrictedFn T α q' (v_m t) t) (q t) -
          ∑ μ : Fin κ,
            partialDeriv (Fin.natAdd m ν) (fun q' ↦ α μ q' (v_m t) t) (q t) * C μ t)) =
    deriv A t - partialDeriv (Fin.castAdd κ r)
        (fun q' ↦ restrictedFn T α q' (v_m t) t) (q t) -
      ∑ ν : Fin κ, partialDeriv (Fin.natAdd m ν)
        (fun q' ↦ restrictedFn T α q' (v_m t) t) (q t) * B ν t -
      ∑ ν : Fin κ, (deriv (B ν) t -
        partialDeriv (Fin.castAdd κ r) (fun q' ↦ α ν q' (v_m t) t) (q t) -
        ∑ μ : Fin κ, B μ t *
          partialDeriv (Fin.natAdd m μ) (fun q' ↦ α ν q' (v_m t) t) (q t)) * C ν t
  have hswap_sum :
      (∑ μ : Fin κ, B μ t *
        ∑ ν : Fin κ, partialDeriv (Fin.natAdd m μ) (fun q' ↦ α ν q' (v_m t) t) (q t) * C ν t) =
      ∑ ν : Fin κ,
        (∑ μ : Fin κ, B μ t *
          partialDeriv (Fin.natAdd m μ) (fun q' ↦ α ν q' (v_m t) t) (q t)) * C ν t := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    ring
  simp only [mul_sub, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, hswap_sum]
  simp only [mul_comm (B _ t) (partialDeriv (Fin.natAdd m _) _ _)]
  ring

/-- **Proposition 1: Nonlinear Voronec equations of motion** from Newton's
equation, ideal `(NNC)` virtual displacements, and the `T <-> T^*` reduction. -/
theorem voronecEquations_of_newton
    (mMass : Fin D → ℝ) (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin (m + κ) → ℝ) (F Φ : ℝ → Fin D → ℝ) (t : ℝ)
    (hX : ∀ a : Fin D,
      ContDiffAt ℝ 3 (fun p : (Fin (m + κ) → ℝ) × ℝ ↦ X p.1 p.2 a) (q t, t))
    (hα : ∀ ν : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ α ν p.1 p.2.1 p.2.2)
      (q t, projFirst m κ (deriv q t), t))
    (hq : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ q s)
    (hdq : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (deriv q) s)
    (hconstr : ∀ᶠ s in 𝓝 t, ∀ ν : Fin κ, explicitConstraint α ν (q s) (deriv q s) s = 0)
    (hnewton : SatisfiesNewton mMass (fun s ↦ X (q s) s) F Φ t)
    (hideal : ∀ w : Fin m → ℝ,
      dotProduct (Φ t) (nncVirtualDisp X α (q t) (projFirst m κ (deriv q t)) t w) = 0)
    (r : Fin m) :
    voronecLHS (lagrangianKineticEnergy mMass X) α r q t =
      generalizedForce (F t) X (q t) t (Fin.castAdd κ r) +
        ∑ ν : Fin κ,
          partialDeriv r (fun w ↦ α ν (q t) w t) (projFirst m κ (deriv q t)) *
            generalizedForce (F t) X (q t) t (Fin.natAdd m ν) := by
  have hX2 : ∀ a : Fin D,
      ContDiffAt ℝ 2 (fun p : (Fin (m + κ) → ℝ) × ℝ ↦ X p.1 p.2 a) (q t, t) :=
    fun a ↦ (hX a).of_le (by norm_num)
  have hT2 := contDiffAt_lagrangianKineticEnergy mMass X hX
  have heq_vnl := lagrangianDeriv_add_sum_velPartial_eq_voronecLHS
    (lagrangianKineticEnergy mMass X) α hT2 hα hq hdq hconstr r
  have hqxr := dotProduct_deriv_momentum_nncTangentVec_eq mMass X α hX2 hq hdq.self_of_nhds r
  have hnnc := nncEquationsOfMotion_of_newton mMass X α q F Φ t hnewton hideal r
  have hF_split :
      dotProduct (F t) (nncTangentVec X α (q t) (projFirst m κ (deriv q t)) t r) =
        generalizedForce (F t) X (q t) t (Fin.castAdd κ r) +
          ∑ ν : Fin κ,
            partialDeriv r (fun w ↦ α ν (q t) w t) (projFirst m κ (deriv q t)) *
              generalizedForce (F t) X (q t) t (Fin.natAdd m ν) := by
    simp only [dotProduct, nncTangentVec_apply, generalizedForce_apply, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    refine congrArg₂ (· + ·) rfl ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  have hsplit_sub :
      dotProduct (deriv (fun s ↦ linearMomentum mMass (deriv (fun τ ↦ X (q τ) τ) s)) t - F t)
          (nncTangentVec X α (q t) (projFirst m κ (deriv q t)) t r) =
        dotProduct (deriv (fun s ↦ linearMomentum mMass (deriv (fun τ ↦ X (q τ) τ) s)) t)
            (nncTangentVec X α (q t) (projFirst m κ (deriv q t)) t r) -
          dotProduct (F t) (nncTangentVec X α (q t) (projFirst m κ (deriv q t)) t r) := by
    simp only [dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  linarith [heq_vnl, hqxr, hnnc, hF_split, hsplit_sub]

/-- Explicit expansion of `voronecCoeff \alpha \nu r q t` along a `C^2`
constrained trajectory. -/
theorem voronecCoeff_eq_expanded
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    {q : ℝ → Fin (m + κ) → ℝ} {t : ℝ} (ν : Fin κ) (r : Fin m)
    (hα : ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ α ν p.1 p.2.1 p.2.2)
      (q t, projFirst m κ (deriv q t), t))
    (hq : DifferentiableAt ℝ q t) (hdq : DifferentiableAt ℝ (deriv q) t)
    (hconstr : ∀ μ : Fin κ, explicitConstraint α μ (q t) (deriv q t) t = 0) :
    let v_m := projFirst m κ (deriv q t)
    let f : (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ :=
      fun q' w s ↦ partialDeriv r (fun u ↦ α ν q' u s) w
    voronecCoeff α ν r q t =
      ∑ j : Fin m,
        (partialDeriv (Fin.castAdd κ j) (fun q' ↦ f q' v_m t) (q t) * deriv q t (Fin.castAdd κ j) +
          partialDeriv j (fun w ↦ f (q t) w t) v_m *
            deriv (fun s ↦ deriv q s (Fin.castAdd κ j)) t) -
        partialDeriv (Fin.castAdd κ r) (fun q' ↦ α ν q' v_m t) (q t) +
        ∑ μ : Fin κ,
          (partialDeriv (Fin.natAdd m μ) (fun q' ↦ f q' v_m t) (q t) * α μ (q t) v_m t -
            partialDeriv r (fun w ↦ α μ (q t) w t) v_m *
              partialDeriv (Fin.natAdd m μ) (fun q' ↦ α ν q' v_m t) (q t)) +
        deriv (fun s ↦ f (q t) v_m s) t := by
  intro v_m f
  let g : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ → ℝ := fun p ↦ α ν p.1 p.2.1 p.2.2
  let e : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ := (0, Pi.single r 1, 0)
  have hgev : ∀ᶠ p in 𝓝 (q t, v_m, t), DifferentiableAt ℝ g p :=
    (hα.eventually (by norm_num)).mono fun _ hp ↦ hp.differentiableAt (by norm_num)
  have hΦ_ev :
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ f p.1 p.2.1 p.2.2) =ᶠ[𝓝 (q t, v_m, t)]
        fun p ↦ fderiv ℝ g p e :=
    hgev.mono fun ⟨q', w', s'⟩ hp ↦ by
      dsimp only [f]
      rw [partialDeriv_apply]
      have harg := (hasFDerivAt_const (𝕜 := ℝ) q' w').prodMk
        ((hasFDerivAt_id (𝕜 := ℝ) w').prodMk (hasFDerivAt_const (𝕜 := ℝ) s' w'))
      simpa [Function.comp_def, e] using congrArg (fun L ↦ L (Pi.single r (1 : ℝ)))
        (hp.hasFDerivAt.comp w' harg).fderiv
  have hfd_diff : DifferentiableAt ℝ (fun p ↦ fderiv ℝ g p e) (q t, v_m, t) :=
    (((hα.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const e))
  have hΦ_diff : DifferentiableAt ℝ
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ f p.1 p.2.1 p.2.2) (q t, v_m, t) :=
    hfd_diff.congr_of_eventuallyEq hΦ_ev
  have hvm_diff : DifferentiableAt ℝ (fun s ↦ projFirst m κ (deriv q s)) t :=
    differentiableAt_pi.mpr fun j ↦ by
      simpa [projFirst_apply] using differentiableAt_pi.mp hdq (Fin.castAdd κ j)
  have hcurve := (hΦ_diff.hasFDerivAt.comp t
    (hq.hasDerivAt.hasFDerivAt.prodMk
      (hvm_diff.hasDerivAt.hasFDerivAt.prodMk (hasDerivAt_id t).hasFDerivAt))).hasDerivAt.deriv
  have hderiv_f : deriv (fun s ↦ f (q s) (projFirst m κ (deriv q s)) s) t =
      fderiv ℝ (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ f p.1 p.2.1 p.2.2)
        (q t, v_m, t) (deriv q t, deriv (fun s ↦ projFirst m κ (deriv q s)) t, 1) := by
    simpa [Function.comp_def] using hcurve
  have hdecomp :
      (deriv q t, deriv (fun s ↦ projFirst m κ (deriv q s)) t, (1 : ℝ)) =
        (∑ i : Fin (m + κ), deriv q t i • ((Pi.single i (1 : ℝ) : Fin (m + κ) → ℝ),
          (0 : Fin m → ℝ), (0 : ℝ))) +
        (∑ j : Fin m, deriv (fun s ↦ deriv q s (Fin.castAdd κ j)) t •
          ((0 : Fin (m + κ) → ℝ), (Pi.single j (1 : ℝ) : Fin m → ℝ), (0 : ℝ))) +
        ((0 : Fin (m + κ) → ℝ), (0 : Fin m → ℝ), (1 : ℝ)) := by
    apply Prod.ext
    · ext i; simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · apply Prod.ext
      · ext j
        have hj : deriv (fun s ↦ projFirst m κ (deriv q s)) t j =
            deriv (fun s ↦ deriv q s (Fin.castAdd κ j)) t := by
          simpa [projFirst_apply] using (deriv_coord_apply hvm_diff j).symm
        simp [hj, Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum]
  rw [hdecomp] at hderiv_f
  simp only [map_add, map_sum, map_smul, smul_eq_mul] at hderiv_f
  have hpos_pd : ∀ i : Fin (m + κ),
      fderiv ℝ (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ f p.1 p.2.1 p.2.2)
          (q t, v_m, t) (Pi.single i 1, 0, 0) =
        partialDeriv i (fun q' ↦ f q' v_m t) (q t) := fun i ↦ by
    have hcomp := congrArg (fun L ↦ L (Pi.single i (1 : ℝ)))
      (hΦ_diff.hasFDerivAt.comp (q t) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (q t) (v_m, t))).fderiv
    have hmk : ((0 : Fin m → ℝ), (0 : ℝ)) = (0 : (Fin m → ℝ) × ℝ) := rfl
    rw [hmk]
    simpa [Function.comp_def, partialDeriv_apply] using hcomp.symm
  have hvel_pd : ∀ j : Fin m,
      fderiv ℝ (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ f p.1 p.2.1 p.2.2)
          (q t, v_m, t) (0, Pi.single j 1, 0) =
        partialDeriv j (fun w ↦ f (q t) w t) v_m := fun j ↦ by
    have harg := (hasFDerivAt_const (𝕜 := ℝ) (q t) v_m).prodMk
      ((hasFDerivAt_id (𝕜 := ℝ) v_m).prodMk (hasFDerivAt_const (𝕜 := ℝ) t v_m))
    have hcomp := congrArg (fun L ↦ L (Pi.single j (1 : ℝ)))
      (hΦ_diff.hasFDerivAt.comp v_m harg).fderiv
    simpa [Function.comp_def, partialDeriv_apply] using hcomp.symm
  have htime_pd :
      fderiv ℝ (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ f p.1 p.2.1 p.2.2)
          (q t, v_m, t) (0, 0, 1) =
        deriv (fun s ↦ f (q t) v_m s) t := by
    have harg := (hasFDerivAt_const (𝕜 := ℝ) (q t) t).prodMk
      ((hasFDerivAt_const (𝕜 := ℝ) v_m t).prodMk (hasFDerivAt_id (𝕜 := ℝ) t))
    have hcomp := (hΦ_diff.hasFDerivAt.comp t harg).hasDerivAt.deriv
    simpa [Function.comp_def] using hcomp.symm
  have hq_nat : ∀ μ : Fin κ, deriv q t (Fin.natAdd m μ) = α μ (q t) v_m t := fun μ ↦ by
    have hc := hconstr μ
    simp only [explicitConstraint_apply, sub_eq_zero] at hc
    exact hc
  rw [voronecCoeff_apply]
  change deriv (fun s ↦ f (q s) (projFirst m κ (deriv q s)) s) t -
      partialDeriv (Fin.castAdd κ r) (fun q' ↦ α ν q' v_m t) (q t) -
      ∑ μ : Fin κ, partialDeriv r (fun w ↦ α μ (q t) w t) v_m *
        partialDeriv (Fin.natAdd m μ) (fun q' ↦ α ν q' v_m t) (q t) = _
  rw [hderiv_f]
  simp only [hpos_pd, hvel_pd, htime_pd, Fin.sum_univ_add, hq_nat, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  have hs1 :
      (∑ x : Fin m, deriv q t (Fin.castAdd κ x) *
        partialDeriv (Fin.castAdd κ x) (fun q' ↦ f q' v_m t) (q t)) =
      ∑ x : Fin m, partialDeriv (Fin.castAdd κ x) (fun q' ↦ f q' v_m t) (q t) *
        deriv q t (Fin.castAdd κ x) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hs2 :
      (∑ x : Fin κ, α x (q t) v_m t *
        partialDeriv (Fin.natAdd m x) (fun q' ↦ f q' v_m t) (q t)) =
      ∑ x : Fin κ, partialDeriv (Fin.natAdd m x) (fun q' ↦ f q' v_m t) (q t) *
        α x (q t) v_m t :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hs3 :
      (∑ x : Fin m, deriv (fun s ↦ deriv q s (Fin.castAdd κ x)) t *
        partialDeriv x (fun w ↦ f (q t) w t) v_m) =
      ∑ x : Fin m, partialDeriv x (fun w ↦ f (q t) w t) v_m *
        deriv (fun s ↦ deriv q s (Fin.castAdd κ x)) t :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hs1, hs2, hs3]
  ring

end VoronecReduction

end Papers.arxiv_2305_17136
