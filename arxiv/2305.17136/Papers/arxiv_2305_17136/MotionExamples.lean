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
public import Papers.arxiv_2305_17136.SpecialForms
public import Papers.arxiv_2305_17136.AccelerationEquations
public import Papers.arxiv_2305_17136.NonlinearConstraintExamples
public import Papers.arxiv_2305_17136.LinearConstraintExamples

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Worked Motion Examples for Voronec and Acceleration Equations

Formalizes all six worked motion examples of Section 3.2 of `arXiv:2305.17136v1`: planar two-point
system (`ex10`), prescribed-speed particle under gravity (`ex11`), equal-speed and
parallel-velocity N-particle systems (`ex12`),
perpendicular two-particle velocities (`ex13`), nonholonomic pendulum via Cartesian acceleration
coefficients (`ex14`), and the constant-speed comparison (`\label{velcost}`, `ex15`).

## Main declarations

- `ex10AlphaMat`, `ex10Coords`, `ex10MassVec`, `ex10Force`,
  `ex10_constraints_iff_explicitLinearAlpha`, `ex10_restrictedKineticEnergy`,
  `ex10_linearVoronecCoeff`, `ex10_equationsOfMotion`; `ex11_equationsOfMotion`.
- `ex12SameSpeedAlpha`, `ex12SameSpeedCoords`, `ex12SameSpeedR`,
  `ex12SameSpeed_equationsOfMotion`, `ex12ParallelCoords`, `ex12Parallel_jacobian`,
  `ex12Parallel_equationsOfMotion`.
- `ex13Alpha`, `ex13Mass`, `ex13_perpVelConstraint_iff_explicit`, `ex13_alpha_partials`,
  `ex13_equationsOfMotion`.
- `nonolPendN`, `nonolPendD`, `nonolPendP`, `ex14Psi`, `ex14_alpha_partials`,
  `ex14_equationsOfMotion`.
- `ex15_cartesianCoeffC`, `ex15_equationsOfMotion_via_accel`, `ex15_restrictedKineticEnergy_eq`,
  `ex15_voronecLHS_eq`, `ex15_equationsOfMotion_via_voronec`.

## Source correspondence & errata

`nonolesempi.tex`, Section 3.2 (lines 1307--1340, 1493--1626,
1759--1837):
- `1309,1314,1317,1333-1334`: `y_2=_4`, `k-2`, omitted `M_2` in `T^*`, duplicated `M_2` with
  `\dot{q}_1^2` for `\dot{q}_1 \dot{q}_2` in eq. 2.
- `1498,1501,1504`: `\pm g \dot{q}_i R` for `\sqrt{R}` and factor `R^2/M` for `R/M`.
- `1510,1519-1520,1595`: `\label{velparallexpl}`, omitted `M^{(r)}` and wrong force index in
  `\label{eqsamevel}` (`r ≥ 4`), missing underscore in `q{N+1+j}`.
- `1614-1621,1763,1795`: `\mathcal{F}^{(q_1)}` across eqs. 2--5 and sign in eq. 3 (`ex13`);
  missing dots on `(bq_1 - aq_2)`, missing `\dot{q}_3`, and `D - (N/D)\dot{q}_3` in `\Psi`
  (`ex14`).
- `1807,1810,1825,1830,1833`: `m`, spurious `M` in `C_i^i`, `\mathcal{F}^{(q_1)}` in eq. 2 of
  `\label{velcost}`, and `\partial^2_{\dot{q}_i^2}` for `\partial^2_{\dot{q}_i \dot{q}_1}`.
-/

public section

namespace Papers.arxiv_2305_17136

open PaperLib.Dynamics
open scoped Topology

section Helpers

private lemma coord_diffAt {d : ℕ} (j : Fin d) (v : Fin d → ℝ) :
    DifferentiableAt ℝ (fun w : Fin d → ℝ ↦ w j) v := differentiableAt_pi.mp differentiableAt_id j
private lemma coord_sq_diffAt {d : ℕ} (j : Fin d) (v : Fin d → ℝ) :
    DifferentiableAt ℝ (fun w : Fin d → ℝ ↦ w j ^ 2) v := (coord_diffAt j v).pow 2
private lemma fun_div_diffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}
    {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hx : g x ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ f y / g y) x := by
  simpa [div_eq_mul_inv] using hf.fun_mul (hg.fun_inv hx)
private lemma sum_eq_single_univ {n : ℕ} (i₀ : Fin n) {f : Fin n → ℝ}
    (hf : ∀ i, i ≠ i₀ → f i = 0) : (∑ i, f i) = f i₀ :=
  Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ i₀) fun i _ hne ↦ hf i hne
private lemma partialDeriv_sq {d : ℕ} {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (i : Fin d)
    (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (fun y ↦ f y ^ 2) x = 2 * f x * partialDeriv i f x := by
  simp_rw [sq]; rw [partialDeriv_mul i hf hf]; ring
private lemma partialDeriv_sq_coord {d : ℕ} (k j : Fin d) (v : Fin d → ℝ) :
    partialDeriv k (fun w : Fin d → ℝ ↦ (w j) ^ 2) v = if k = j then 2 * v j else 0 := by
  rw [partialDeriv_sq k (coord_diffAt j v), partialDeriv_coord]; split_ifs <;> ring
private lemma partialDeriv_sq_coord_nat {d : ℕ} (r : Fin d) {k : ℕ} (hk : k < d) (v : Fin d → ℝ) :
    partialDeriv r (fun w : Fin d → ℝ ↦ w ⟨k, hk⟩ ^ 2) v = if r.val = k then 2 * v r else 0 := by
  rw [partialDeriv_sq_coord]; by_cases h : r.val = k
  · simp only [↓reduceIte, show r = ⟨k, hk⟩ from Fin.ext h]
  · simp only [h, ↓reduceIte, show r ≠ ⟨k, hk⟩ from fun he ↦ h (congrArg Fin.val he)]
private lemma partialDeriv_mul_coord {d : ℕ} (k a b : Fin d) (v : Fin d → ℝ) :
    partialDeriv k (fun w : Fin d → ℝ ↦ w a * w b) v =
      (if k = a then v b else 0) + (if k = b then v a else 0) := by
  rw [partialDeriv_mul k (coord_diffAt a v) (coord_diffAt b v), partialDeriv_coord,
    partialDeriv_coord]; split_ifs <;> ring
private lemma partialDeriv_mul_div_coord {d : ℕ} (r a b c : Fin d) {v : Fin d → ℝ}
    (hvc : v c ≠ 0) : partialDeriv r (fun w : Fin d → ℝ ↦ (w a * w b) / w c) v =
      (((if r = a then v b else 0) + (if r = b then v a else 0)) * v c -
        v a * v b * (if r = c then 1 else 0)) / v c ^ 2 := by
  rw [partialDeriv_div r ((coord_diffAt a v).fun_mul (coord_diffAt b v)) (coord_diffAt c v) hvc,
    partialDeriv_mul_coord, partialDeriv_coord]
private lemma partialDeriv_sqrt_comp {d : ℕ} {g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (i : Fin d)
    (hg : DifferentiableAt ℝ g x) (hgx : g x ≠ 0) :
    partialDeriv i (fun y ↦ Real.sqrt (g y)) x = partialDeriv i g x / (2 * Real.sqrt (g x)) := by
  rw [show (fun y ↦ Real.sqrt (g y)) = Real.sqrt ∘ g from rfl, partialDeriv_comp_real i
    (Real.hasDerivAt_sqrt hgx).differentiableAt hg, (Real.hasDerivAt_sqrt hgx).deriv]; ring
private lemma partialDeriv_div_sqrt {d : ℕ} {f g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (i : Fin d)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hgx : 0 < g x) :
    partialDeriv i (fun y ↦ f y / Real.sqrt (g y)) x = (partialDeriv i f x * g x -
      (1 / 2 : ℝ) * f x * partialDeriv i g x) / (g x * Real.sqrt (g x)) := by
  have hsq := Real.sqrt_ne_zero'.mpr hgx; rw [partialDeriv_div i hf (hg.sqrt hgx.ne') hsq,
    partialDeriv_sqrt_comp i hg hgx.ne']; field_simp [hgx.ne', hsq]
  rw [Real.sq_sqrt hgx.le]; ring
private lemma contDiffAt_sqrt_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x : E} {n : WithTop ℕ∞} (hg : ContDiffAt ℝ n g x) (hgx : g x ≠ 0) :
    ContDiffAt ℝ n (fun y ↦ Real.sqrt (g y)) x :=
  ((Real.contDiffAt_rpow_const_of_ne hgx).congr_of_eventuallyEq
    (Filter.Eventually.of_forall Real.sqrt_eq_rpow)).comp x hg
private lemma contDiffAt_proj2_coord {d m : ℕ} (i : Fin m) (p : (Fin d → ℝ) × (Fin m → ℝ) × ℝ) :
    ContDiffAt ℝ 2 (fun u : (Fin d → ℝ) × (Fin m → ℝ) × ℝ ↦ u.2.1 i) p :=
  ((contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) i).comp (contDiff_fst.comp contDiff_snd)).contDiffAt
private lemma permCoords_contDiffAt {D n : ℕ} (σ : Fin D ≃ Fin n) (p : (Fin n → ℝ) × ℝ)
    (a : Fin D) : ContDiffAt ℝ 3 (fun u : (Fin n → ℝ) × ℝ ↦ u.1 (σ a)) p :=
  ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) (σ a)).comp contDiff_fst).contDiffAt
private lemma contDiffAt_id_coords {D : ℕ} (q : Fin D → ℝ) (t : ℝ) :
    ∀ a : Fin D, ContDiffAt ℝ 3 (fun p : (Fin D → ℝ) × ℝ ↦ p.1 a) (q, t) :=
  permCoords_contDiffAt (Equiv.refl (Fin D)) (q, t)
private lemma partialDeriv_lin2 {d : ℕ} (c₀ c₁ : ℝ) (i j₀ j₁ : Fin d) (x : Fin d → ℝ) :
    partialDeriv i (fun y : Fin d → ℝ ↦ c₀ * y j₀ + c₁ * y j₁) x =
      (if i = j₀ then c₀ else 0) + (if i = j₁ then c₁ else 0) := by
  rw [partialDeriv_add i ((coord_diffAt j₀ x).const_mul _) ((coord_diffAt j₁ x).const_mul _),
    partialDeriv_const_mul, partialDeriv_const_mul, partialDeriv_coord, partialDeriv_coord]
  split_ifs <;> ring
private lemma partialDeriv_lin3 {d : ℕ} (c₀ c₁ c₂ : ℝ) (i j₀ j₁ j₂ : Fin d) (x : Fin d → ℝ) :
    partialDeriv i (fun y : Fin d → ℝ ↦ c₀ * y j₀ + c₁ * y j₁ + c₂ * y j₂) x =
      (if i = j₀ then c₀ else 0) + (if i = j₁ then c₁ else 0) + (if i = j₂ then c₂ else 0) := by
  rw [partialDeriv_add i (((coord_diffAt j₀ x).const_mul _).fun_add
      ((coord_diffAt j₁ x).const_mul _)) ((coord_diffAt j₂ x).const_mul _),
    partialDeriv_lin2, partialDeriv_const_mul, partialDeriv_coord]; split_ifs <;> ring
private lemma posParamPartial_permCoords {D n : ℕ} (σ : Fin D ≃ Fin n)
    (q : Fin n → ℝ) (t : ℝ) (i : Fin n) (k : Fin D) :
    posParamPartial (fun q' (_ : ℝ) k' ↦ q' (σ k')) q t i k = if i = σ k then 1 else 0 :=
  posParamPartial_apply (fun q' (_ : ℝ) k' ↦ q' (σ k')) q t i k ▸ partialDeriv_coord i (σ k) q
private lemma lagrangianVel_permCoords {D n : ℕ} (σ : Fin D ≃ Fin n) (q v : Fin n → ℝ) (t : ℝ) :
    lagrangianVel (fun q' (_ : ℝ) k' ↦ q' (σ k')) q v t = fun k ↦ v (σ k) := by
  ext k; rw [lagrangianVel_apply, timeParamPartial_apply, deriv_const, add_zero]
  simp only [posParamPartial_permCoords, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
private lemma lagrangianKineticEnergy_permCoords {D n : ℕ} (σ : Fin D ≃ Fin n)
    (mMass : Fin D → ℝ) (q v : Fin n → ℝ) (t : ℝ) :
    lagrangianKineticEnergy mMass (fun q' (_ : ℝ) k' ↦ q' (σ k')) q v t =
      diagQuadKineticEnergy (fun i ↦ mMass (σ.symm i)) v := by
  rw [lagrangianKineticEnergy_apply, lagrangianVel_permCoords, diagQuadKineticEnergy_apply,
    ← Equiv.sum_comp σ.symm fun k ↦ mMass k * v (σ k) ^ 2]; simp only [Equiv.apply_symm_apply]
private lemma lagrangianKineticEnergy_id_fun {n : ℕ} (M : Fin n → ℝ) :
    lagrangianKineticEnergy M (fun q' _ ↦ q') = fun _ v' _ ↦ diagQuadKineticEnergy M v' := by
  ext; exact lagrangianKineticEnergy_id_eq_diagQuadKineticEnergy ..
private lemma generalizedForce_permCoords {D n : ℕ} (σ : Fin D ≃ Fin n)
    (F : Fin D → ℝ) (q : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    generalizedForce F (fun q' (_ : ℝ) k' ↦ q' (σ k')) q t i = F (σ.symm i) := by
  rw [generalizedForce_apply, dotProduct]; simp only [posParamPartial_permCoords, mul_ite,
    mul_one, mul_zero, show ∀ k : Fin D, (i = σ k) ↔ k = σ.symm i from fun k ↦
      eq_comm.trans (Equiv.eq_symm_apply σ).symm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
private lemma generalizedForce_id {D : ℕ} (F q : Fin D → ℝ) (t : ℝ) (i : Fin D) :
    generalizedForce F (fun q' _ ↦ q') q t i = F i :=
  generalizedForce_permCoords (Equiv.refl (Fin D)) F q t i
private lemma constSpeedAlpha_partialDeriv (s : ℝ) (C : ℝ → ℝ) (q : Fin 3 → ℝ) (v_m : Fin 2 → ℝ)
    (t : ℝ) (hR : 0 < (C t) ^ 2 - (v_m 0 ^ 2 + v_m 1 ^ 2)) (r : Fin 2) :
    partialDeriv r (fun w ↦ constSpeedAlpha s C 0 q w t) v_m =
      -s * v_m r / Real.sqrt ((C t) ^ 2 - (v_m 0 ^ 2 + v_m 1 ^ 2)) := by
  have h01 := (coord_sq_diffAt 0 v_m).fun_add (coord_sq_diffAt 1 v_m)
  rw [show (fun w ↦ constSpeedAlpha s C 0 q w t) = fun w ↦ s * Real.sqrt _ from
      funext fun w ↦ constSpeedAlpha_apply s C 0 q w t, partialDeriv_const_mul,
    partialDeriv_sqrt_comp r ((differentiableAt_const (C t ^ 2)).fun_sub h01) hR.ne',
    partialDeriv_sub r (differentiableAt_const _) h01, partialDeriv_const, zero_sub,
    partialDeriv_add r (coord_sq_diffAt 0 v_m) (coord_sq_diffAt 1 v_m), partialDeriv_sq_coord,
    partialDeriv_sq_coord]; fin_cases r <;> (norm_num; ring)
private lemma constSpeedAlpha_contDiffAt (s : ℝ) (C : ℝ → ℝ) {q : Fin 3 → ℝ} {v_m : Fin 2 → ℝ}
    {t : ℝ} (hC : ContDiffAt ℝ 2 C t) (hR : 0 < (C t) ^ 2 - (v_m 0 ^ 2 + v_m 1 ^ 2)) (ν : Fin 1) :
    ContDiffAt ℝ 2 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) × ℝ ↦
      constSpeedAlpha s C ν p.1 p.2.1 p.2.2) (q, v_m, t) := by
  obtain rfl := Subsingleton.elim ν 0
  have hg := ((hC.comp (q, v_m, t) (contDiff_snd.comp contDiff_snd).contDiffAt).pow 2).sub
    (((contDiffAt_proj2_coord 0 _).pow 2).add ((contDiffAt_proj2_coord 1 _).pow 2))
  exact ((contDiffAt_const (c := s)).mul (contDiffAt_sqrt_comp hg hR.ne')).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ constSpeedAlpha_apply s C 0 ..)

end Helpers

/-! ### Planar two-point Voronec example -/

section Example10

/-- Explicit linear constraint matrix for the planar two-point perpendicular/parallel system. -/
noncomputable def ex10AlphaMat : Fin 2 → Fin 2 → (Fin (2 + 2) → ℝ) → ℝ → ℝ :=
  fun ν r q _ ↦ if ν = 0 ∧ r = 0 then -(q 0 - q 1) / (q 2 - q 3)
    else if ν = 1 ∧ r = 1 then (q 2 - q 3) / (q 0 - q 1) else 0
theorem ex10AlphaMat_def : ex10AlphaMat = fun ν r q _ ↦
    if ν = 0 ∧ r = 0 then -(q 0 - q 1) / (q 2 - q 3)
    else if ν = 1 ∧ r = 1 then (q 2 - q 3) / (q 0 - q 1) else 0 := by rfl
@[simp] theorem ex10AlphaMat_apply (ν r : Fin 2) (q : Fin (2 + 2) → ℝ) (t : ℝ) :
    ex10AlphaMat ν r q t = if ν = 0 ∧ r = 0 then -(q 0 - q 1) / (q 2 - q 3)
      else if ν = 1 ∧ r = 1 then (q 2 - q 3) / (q 0 - q 1) else 0 := by rfl

/-- Holonomic coordinate map `(q₀, q₁, q₂, q₃) ↦ (q₀, q₂, q₁, q₃) = (x₁, y₁, x₂, y₂)`. -/
def ex10Coords : (Fin (2 + 2) → ℝ) → ℝ → Fin 4 → ℝ := fun q _ ↦ ![q 0, q 2, q 1, q 3]
theorem ex10Coords_def : ex10Coords = fun q _ ↦ ![q 0, q 2, q 1, q 3] := by rfl
@[simp] theorem ex10Coords_apply (q : Fin (2 + 2) → ℝ) (t : ℝ) (a : Fin 4) :
    ex10Coords q t a = ![q 0, q 2, q 1, q 3] a := by rfl

/-- Ambient mass vector `(M₁, M₁, M₂, M₂)` for two planar particles. -/
def ex10MassVec (M₁ M₂ : ℝ) : Fin 4 → ℝ := ![M₁, M₁, M₂, M₂]
theorem ex10MassVec_def (M₁ M₂ : ℝ) : ex10MassVec M₁ M₂ = ![M₁, M₁, M₂, M₂] := by rfl
@[simp] theorem ex10MassVec_apply (M₁ M₂ : ℝ) (a : Fin 4) :
    ex10MassVec M₁ M₂ a = ![M₁, M₁, M₂, M₂] a := by rfl

/-- Spring force `-κ(P₁ - P₂)` and downward gravity `(0, -Mᵢ g)` on two planar particles. -/
def ex10Force (M₁ M₂ κ_s g : ℝ) (X : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-κ_s * (X 0 - X 2), -κ_s * (X 1 - X 3) - M₁ * g,
    κ_s * (X 0 - X 2), κ_s * (X 1 - X 3) - M₂ * g]
theorem ex10Force_def (M₁ M₂ κ_s g : ℝ) : ex10Force M₁ M₂ κ_s g = fun X ↦
    ![-κ_s * (X 0 - X 2), -κ_s * (X 1 - X 3) - M₁ * g,
      κ_s * (X 0 - X 2), κ_s * (X 1 - X 3) - M₂ * g] := by rfl
@[simp] theorem ex10Force_apply (M₁ M₂ κ_s g : ℝ) (X : Fin 4 → ℝ) (a : Fin 4) :
    ex10Force M₁ M₂ κ_s g X a = ![-κ_s * (X 0 - X 2), -κ_s * (X 1 - X 3) - M₁ * g,
      κ_s * (X 0 - X 2), κ_s * (X 1 - X 3) - M₂ * g] a := by rfl

private lemma ex10Coords_eq_perm :
    ex10Coords = fun q (_ : ℝ) k ↦ q (Equiv.swap (1 : Fin 4) 2 k) := by
  ext q _ k; fin_cases k <;> rfl

/-- Equivalence between ambient constraints and explicit linear formulation in `ex10Coords`. -/
theorem ex10_constraints_iff_explicitLinearAlpha {q v : Fin 4 → ℝ} {t : ℝ}
    (hq01 : q 0 - q 1 ≠ 0) (hq23 : q 2 - q 3 ≠ 0) :
    (ex8ConstraintB2 (ex10Coords q 0) (lagrangianVel ex10Coords q v t) t = 0 ∧
      ex8ConstraintC2 (ex10Coords q 0) (lagrangianVel ex10Coords q v t) t = 0) ↔
      ∀ ν : Fin 2,
        explicitConstraint (explicitLinearAlpha ex10AlphaMat (fun _ _ _ ↦ 0)) ν q v t = 0 := by
  have hv_perm : lagrangianVel ex10Coords q v t = ![v 0, v 2, v 1, v 3] := by
    rw [ex10Coords_eq_perm, lagrangianVel_permCoords]; ext i; fin_cases i <;> rfl
  rw [ex8ConstraintB2_apply, ex8ConstraintC2_apply, hv_perm]
  simp only [Fin.isValue, ex10Coords_apply, Nat.succ_eq_add_one, Nat.reduceAdd,
    Matrix.cons_val_zero, Matrix.cons_val, Matrix.cons_val_one, explicitConstraint_apply,
    Fin.natAdd_eq_addNat, explicitLinearAlpha_apply, ex10AlphaMat_apply, neg_sub, projFirst_apply,
    ite_mul, zero_mul, Fin.sum_univ_two, and_true, Fin.reduceCastAdd, zero_ne_one, and_false,
    ↓reduceIte, one_ne_zero, add_zero, Fin.forall_fin_two, Fin.reduceAddNat, zero_add]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;>
    (rw [sub_eq_zero, div_mul_eq_mul_div, eq_div_iff (by assumption)] at *; linarith)

/-- Repaired restricted kinetic energy `T^*` restoring the mass `M₂` in the second term. -/
theorem ex10_restrictedKineticEnergy (M₁ M₂ : ℝ) (q : Fin 4 → ℝ) (v_m : Fin 2 → ℝ) (t : ℝ) :
    restrictedKineticEnergy (ex10MassVec M₁ M₂) ex10Coords
        (explicitLinearAlpha ex10AlphaMat (fun _ _ _ ↦ 0)) q v_m t =
      (1 / 2 : ℝ) * M₁ * (1 + (ex10AlphaMat 0 0 q t) ^ 2) * v_m 0 ^ 2 +
        (1 / 2 : ℝ) * M₂ * (1 + (ex10AlphaMat 1 1 q t) ^ 2) * v_m 1 ^ 2 := by
  rw [restrictedKineticEnergy_eq_restrictedFn, restrictedFn_apply, ex10Coords_eq_perm,
    lagrangianKineticEnergy_permCoords]
  simp only [diagQuadKineticEnergy_apply, Fin.sum_univ_add, Fin.sum_univ_two, Fin.addCases_left,
    Fin.addCases_right, ex10MassVec_apply, Equiv.symm_swap, Equiv.swap_apply_def,
    explicitLinearAlpha_apply, ex10AlphaMat_apply, add_zero]; norm_num; ring

private lemma partialDeriv_sub_div_sub {q : Fin 4 → ℝ} (s : ℝ) (a b c d : Fin 4)
    (hcd : q c - q d ≠ 0) (i : Fin 4) :
    partialDeriv i (fun q' : Fin 4 → ℝ ↦ s * (q' a - q' b) / (q' c - q' d)) q =
      s * (((if i = a then 1 else 0) - (if i = b then 1 else 0)) * (q c - q d) -
        (q a - q b) * ((if i = c then 1 else 0) - (if i = d then 1 else 0))) /
        (q c - q d) ^ 2 := by
  rw [partialDeriv_div i (((coord_diffAt a q).fun_sub (coord_diffAt b q)).const_mul s)
      ((coord_diffAt c q).fun_sub (coord_diffAt d q)) hcd, partialDeriv_const_mul,
    partialDeriv_sub i (coord_diffAt a q) (coord_diffAt b q),
    partialDeriv_sub i (coord_diffAt c q) (coord_diffAt d q),
    partialDeriv_coord, partialDeriv_coord, partialDeriv_coord, partialDeriv_coord]; ring
private lemma ex10_partial_alpha00 {q : Fin 4 → ℝ} (hq23 : q 2 - q 3 ≠ 0) (t : ℝ) (i : Fin 4) :
    partialDeriv i (fun q' : Fin 4 → ℝ ↦ ex10AlphaMat 0 0 q' t) q =
      if i = 0 then -1 / (q 2 - q 3) else if i = 1 then 1 / (q 2 - q 3)
      else if i = 2 then (q 0 - q 1) / (q 2 - q 3) ^ 2 else -(q 0 - q 1) / (q 2 - q 3) ^ 2 := by
  rw [show (fun q' ↦ ex10AlphaMat 0 0 q' t) = fun q' ↦ (-1 : ℝ) * (q' 0 - q' 1) / (q' 2 - q' 3)
    from funext fun _ ↦ by simp, partialDeriv_sub_div_sub (-1) 0 1 2 3 hq23 i]
  fin_cases i <;> simp <;> field_simp [hq23]; ring
private lemma ex10_partial_alpha11 {q : Fin 4 → ℝ} (hq01 : q 0 - q 1 ≠ 0) (t : ℝ) (i : Fin 4) :
    partialDeriv i (fun q' : Fin 4 → ℝ ↦ ex10AlphaMat 1 1 q' t) q =
      if i = 0 then -(q 2 - q 3) / (q 0 - q 1) ^ 2
      else if i = 1 then (q 2 - q 3) / (q 0 - q 1) ^ 2
      else if i = 2 then 1 / (q 0 - q 1) else -1 / (q 0 - q 1) := by
  rw [show (fun q' ↦ ex10AlphaMat 1 1 q' t) = fun q' ↦ (1 : ℝ) * (q' 2 - q' 3) / (q' 0 - q' 1)
    from funext fun _ ↦ by simp, partialDeriv_sub_div_sub 1 2 3 0 1 hq01 i]
  fin_cases i <;> simp <;> field_simp [hq01]; ring

/-- Explicit values of all eight linear Voronec coefficients `b_{r,j}^ν` for `ex10AlphaMat`. -/
theorem ex10_linearVoronecCoeff {q : Fin 4 → ℝ} {t : ℝ}
    (hq01 : q 0 - q 1 ≠ 0) (hq23 : q 2 - q 3 ≠ 0) :
    linearVoronecCoeff ex10AlphaMat 0 0 0 q t = 0 ∧
      linearVoronecCoeff ex10AlphaMat 0 0 1 q t = 0 ∧
      linearVoronecCoeff ex10AlphaMat 0 1 0 q t = 0 ∧
      linearVoronecCoeff ex10AlphaMat 0 1 1 q t = 0 ∧
      linearVoronecCoeff ex10AlphaMat 1 0 0 q t = 0 ∧
      linearVoronecCoeff ex10AlphaMat 1 1 1 q t = 0 ∧
      linearVoronecCoeff ex10AlphaMat 1 0 1 q t = (1 + (ex10AlphaMat 1 1 q t) ^ 2) / (q 2 - q 3) ∧
      linearVoronecCoeff ex10AlphaMat 1 1 0 q t =
        -((1 + (ex10AlphaMat 1 1 q t) ^ 2) / (q 2 - q 3)) := by
  have hdiag (ν r : Fin 2) : linearVoronecCoeff ex10AlphaMat ν r r q t = 0 := by
    linarith [linearVoronecCoeff_antisymm ex10AlphaMat ν r r q t]
  have hb01_0 : linearVoronecCoeff ex10AlphaMat 0 0 1 q t = 0 := by
    rw [linearVoronecCoeff_apply, Fin.sum_univ_two]
    simp only [Fin.reduceCastAdd, Fin.reduceNatAdd]
    rw [ex10_partial_alpha00 hq23, ex10_partial_alpha00 hq23, ex10_partial_alpha00 hq23,
      show (fun q' : Fin 4 → ℝ ↦ ex10AlphaMat 0 1 q' t) = fun _ ↦ 0 from rfl,
      partialDeriv_const]; simp; field_simp [hq01, hq23]; ring
  have hb01_1 : linearVoronecCoeff ex10AlphaMat 1 0 1 q t =
      (1 + (ex10AlphaMat 1 1 q t) ^ 2) / (q 2 - q 3) := by
    rw [linearVoronecCoeff_apply, Fin.sum_univ_two]
    simp only [Fin.reduceCastAdd, Fin.reduceNatAdd]
    rw [ex10_partial_alpha11 hq01, ex10_partial_alpha11 hq01, ex10_partial_alpha11 hq01,
      show (fun q' : Fin 4 → ℝ ↦ ex10AlphaMat 1 0 q' t) = fun _ ↦ 0 from rfl,
      partialDeriv_const]; simp; field_simp [hq01, hq23]; ring
  exact ⟨hdiag 0 0, hb01_0, by rw [linearVoronecCoeff_antisymm, hb01_0, neg_zero], hdiag 0 1,
    hdiag 1 0, hdiag 1 1, hb01_1, by rw [linearVoronecCoeff_antisymm, hb01_1]⟩

/-- Repaired Voronec equations of motion for the two-point planar system under spring and
gravitational forces, repairing the missing mass and mixed-velocity shift in the second equation.
-/
theorem ex10_equationsOfMotion (M₁ M₂ κ_s g : ℝ) (q : ℝ → Fin (2 + 2) → ℝ)
    (Φ : ℝ → Fin 4 → ℝ) (t : ℝ) (hq01 : q t 0 - q t 1 ≠ 0) (hq23 : q t 2 - q t 3 ≠ 0)
    (hq : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ q s)
    (hdq : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (deriv q) s)
    (hconstr : ∀ᶠ s in 𝓝 t, ∀ ν : Fin 2,
      explicitConstraint (explicitLinearAlpha ex10AlphaMat (fun _ _ _ ↦ 0))
        ν (q s) (deriv q s) s = 0)
    (hnewton : SatisfiesNewton (ex10MassVec M₁ M₂) (fun s ↦ ex10Coords (q s) s)
      (fun s ↦ ex10Force M₁ M₂ κ_s g (ex10Coords (q s) s)) Φ t)
    (hideal : ∀ w : Fin 2 → ℝ,
      dotProduct (Φ t) (lncVirtualDisp ex10Coords ex10AlphaMat (q t) t w) = 0) :
    let α₁₁ := ex10AlphaMat 0 0 (q t) t; let α₂₂ := ex10AlphaMat 1 1 (q t) t
    let v₀ := deriv q t 0; let v₁ := deriv q t 1
    let a₀ := deriv (fun s ↦ deriv q s 0) t; let a₁ := deriv (fun s ↦ deriv q s 1) t
    M₁ * (1 + α₁₁ ^ 2) * a₀ +
        M₁ * ((q t 0 - q t 1) / (q t 2 - q t 3) ^ 2) * (1 + α₁₁ ^ 2) * v₀ ^ 2 =
      -κ_s * ((q t 0 - q t 1) + α₁₁ * (q t 2 - q t 3)) - M₁ * α₁₁ * g ∧
    M₂ * (1 + α₂₂ ^ 2) * a₁ - M₂ * ((1 + α₂₂ ^ 2) / (q t 0 - q t 1)) * v₀ * v₁ =
      κ_s * ((q t 0 - q t 1) + α₂₂ * (q t 2 - q t 3)) - M₂ * α₂₂ * g := by
  intro α₁₁ α₂₂ v₀ v₁ a₀ a₁
  have hαMat (ν j : Fin 2) :
      ContDiffAt ℝ 2 (fun p : (Fin 4 → ℝ) × ℝ ↦ ex10AlphaMat ν j p.1 p.2) (q t, t) := by
    have hc := contDiffAt_id_coords (q t) t
    fin_cases ν <;> fin_cases j <;> simp only [ex10AlphaMat_apply] <;>
      first | exact (((hc 0).sub (hc 1)).neg.div ((hc 2).sub (hc 3)) hq23).of_le (by norm_num)
            | exact (((hc 2).sub (hc 3)).div ((hc 0).sub (hc 1)) hq01).of_le (by norm_num)
            | exact contDiffAt_const
  have hv_eq := fun r : Fin 2 ↦ linearHomogStationaryVoronecEquations_of_newton
    (ex10MassVec M₁ M₂) ex10Coords ex10AlphaMat (fun _ _ _ ↦ 0) q
    (fun s ↦ ex10Force M₁ M₂ κ_s g (ex10Coords (q s) s)) Φ t r
    (ex10Coords_eq_perm ▸ permCoords_contDiffAt (Equiv.swap (1 : Fin 4) 2) (q t, t))
    hαMat (fun _ ↦ contDiffAt_const) (fun _ _ ↦ rfl) (fun _ ↦ deriv_const t _)
    hq hdq hconstr hnewton hideal
  let T := lagrangianKineticEnergy (ex10MassVec M₁ M₂) ex10Coords
  let α := explicitLinearAlpha ex10AlphaMat (fun _ _ _ ↦ 0)
  have hTstar (q' : Fin 4 → ℝ) (w' : Fin 2 → ℝ) (s' : ℝ) :=
    (restrictedKineticEnergy_eq_restrictedFn (ex10MassVec M₁ M₂) ex10Coords α q' w' s').symm.trans
      (ex10_restrictedKineticEnergy M₁ M₂ q' w' s')
  have hTstar_w (r : Fin 2) (s' : ℝ) :
      partialDeriv r (fun u ↦ restrictedFn T α (q s') u s') (projFirst 2 2 (deriv q s')) =
        (if r = 0 then M₁ * (1 + (ex10AlphaMat 0 0 (q s') s') ^ 2)
          else M₂ * (1 + (ex10AlphaMat 1 1 (q s') s') ^ 2)) * deriv q s' (Fin.castAdd 2 r) := by
    rw [show (fun u ↦ restrictedFn T α (q s') u s') = fun u ↦ _ from funext fun u ↦ hTstar _ u s',
      partialDeriv_add r ((coord_sq_diffAt 0 _).const_mul _) ((coord_sq_diffAt 1 _).const_mul _),
      partialDeriv_const_mul, partialDeriv_const_mul, partialDeriv_sq_coord,
      partialDeriv_sq_coord]; fin_cases r <;> (simp only [projFirst_apply]; norm_num; ring)
  have hTstar_q (i : Fin 4) :
      partialDeriv i (fun q' ↦ restrictedFn T α q' (projFirst 2 2 (deriv q t)) t) (q t) =
        M₁ * α₁₁ * partialDeriv i (fun q' ↦ ex10AlphaMat 0 0 q' t) (q t) * v₀ ^ 2 +
          M₂ * α₂₂ * partialDeriv i (fun q' ↦ ex10AlphaMat 1 1 q' t) (q t) * v₁ ^ 2 := by
    have hd (ν : Fin 2) : DifferentiableAt ℝ (fun q' ↦ ex10AlphaMat ν ν q' t) (q t) :=
      ((hαMat ν ν).comp (q t) (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
        (by norm_num)
    rw [show (fun q' ↦ restrictedFn T α q' (projFirst 2 2 (deriv q t)) t) = fun q' ↦
          (1 / 2 : ℝ) * M₁ * v₀ ^ 2 * (1 + ex10AlphaMat 0 0 q' t ^ 2) + (1 / 2 : ℝ) * M₂ *
            v₁ ^ 2 * (1 + ex10AlphaMat 1 1 q' t ^ 2) from funext fun q' ↦ by
          rw [hTstar q' _ t]; simp only [projFirst_apply, Fin.reduceCastAdd]
          dsimp [v₀, v₁]; ring,
      partialDeriv_add i (((differentiableAt_const _).fun_add ((hd 0).fun_pow 2)).const_mul _)
        (((differentiableAt_const _).fun_add ((hd 1).fun_pow 2)).const_mul _),
      partialDeriv_const_mul, partialDeriv_const_mul,
      partialDeriv_add i (differentiableAt_const _) ((hd 0).fun_pow 2),
      partialDeriv_add i (differentiableAt_const _) ((hd 1).fun_pow 2),
      partialDeriv_const, zero_add, partialDeriv_sq i (hd 0), partialDeriv_sq i (hd 1)]; ring
  have hF_eval (i : Fin 4) : generalizedForce (ex10Force M₁ M₂ κ_s g (ex10Coords (q t) t))
      ex10Coords (q t) t i = ex10Force M₁ M₂ κ_s g (ex10Coords (q t) t)
      (Equiv.swap (1 : Fin 4) 2 i) := by rw [ex10Coords_eq_perm, generalizedForce_permCoords]; rfl
  have hqd (i : Fin 4) : HasDerivAt (fun s ↦ q s i) (deriv q t i) t :=
    deriv_coord_apply hq.self_of_nhds i ▸ (differentiableAt_pi.mp hq.self_of_nhds i).hasDerivAt
  have hc0 : deriv q t 2 = α₁₁ * v₀ :=
    sub_eq_zero.mp (by simpa [Fin.sum_univ_two, α₁₁] using hconstr.self_of_nhds 0)
  have hc1 : deriv q t 3 = α₂₂ * v₁ :=
    sub_eq_zero.mp (by simpa [Fin.sum_univ_two, α₂₂] using hconstr.self_of_nhds 1)
  have hvelT : velPartial 2 T (q t) (deriv q t) t = M₁ * (α₁₁ * v₀) ∧
      velPartial 3 T (q t) (deriv q t) t = M₂ * (α₂₂ * v₁) := by
    have hTd : T = fun _ v' _ ↦ diagQuadKineticEnergy ![M₁, M₂, M₁, M₂] v' := by
      ext q' v' s'; rw [show T = lagrangianKineticEnergy (ex10MassVec M₁ M₂) ex10Coords from rfl,
        ex10Coords_eq_perm, lagrangianKineticEnergy_permCoords]
      congr 1; ext i; fin_cases i <;> rfl
    constructor <;> (rw [hTd, velPartial_diagQuadKineticEnergy]; simp [hc0, hc1])
  have hder_div (M : ℝ) {f g : ℝ → ℝ} {df dg : ℝ} (hf : HasDerivAt f df t)
      (hg : HasDerivAt g dg t) (hgt : g t ≠ 0) (k : Fin 4) :
      deriv (fun s ↦ M * (1 + (f s / g s) ^ 2) * deriv q s k) t =
        M * (2 * (f t / g t) * ((df * g t - f t * dg) / g t ^ 2)) * deriv q t k +
          M * (1 + (f t / g t) ^ 2) * deriv (fun s ↦ deriv q s k) t := by
    rw [((((hasDerivAt_const t (1 : ℝ)).fun_add ((hf.fun_div hg hgt).fun_pow 2)).const_mul
      M).fun_mul (differentiableAt_pi.mp hdq.self_of_nhds k).hasDerivAt).deriv]; norm_num
  rcases ex10_linearVoronecCoeff (t := t) hq01 hq23 with
    ⟨hb000, hb001, hb010, hb011, hb100, hb111, hb101, hb110⟩
  have hα0 (q' : Fin 4 → ℝ) (s' : ℝ) :
      ex10AlphaMat 0 0 q' s' = -(q' 0 - q' 1) / (q' 2 - q' 3) := by simp
  have hα1 (q' : Fin 4 → ℝ) (s' : ℝ) :
      ex10AlphaMat 1 1 q' s' = (q' 2 - q' 3) / (q' 0 - q' 1) := by simp
  dsimp only [T, α] at hTstar_w hTstar_q hvelT
  constructor <;> [have hv := hv_eq 0; have hv := hv_eq 1] <;>
    (dsimp only at hv; simp only [hTstar_w, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
       Fin.reduceCastAdd, Fin.reduceNatAdd, Fin.sum_univ_two, hTstar_q, hvelT.1, hvelT.2, hF_eval,
       hb000, hb001, hb010, hb011, hb100, hb101, hb110, hb111, ex10_partial_alpha00 hq23,
       ex10_partial_alpha11 hq01, ex10Force_apply, ex10Coords_apply, Equiv.swap_apply_def] at hv;
     dsimp only [α₁₁, α₂₂, v₀, v₁, a₀, a₁] at hc0 hc1 hv ⊢;
     simp only [hα0, hα1] at hc0 hc1 hv ⊢;
     first
     | rw [hder_div M₁ ((hqd 0).fun_sub (hqd 1)).fun_neg ((hqd 2).fun_sub (hqd 3)) hq23 0] at hv
     | rw [hder_div M₂ ((hqd 2).fun_sub (hqd 3)) ((hqd 0).fun_sub (hqd 1)) hq01 1] at hv;
     rw [hc0, hc1] at hv; norm_num at hv ⊢; field_simp [hq01, hq23] at hv ⊢)
  · exact mul_left_cancel₀ (pow_ne_zero 3 hq01) (by linear_combination hv)
  · exact mul_left_cancel₀ (pow_ne_zero 2 hq23) (by linear_combination hv)

end Example10

/-! ### Prescribed-speed particle in space under gravity -/

section Example11

/-- Equations of motion for a point of mass `M` with prescribed speed `|\dot{P}| = C(t)` under
gravity `(0, 0, -M g)`, repairing `R` to `\sqrt{R}` on the right-hand side. -/
theorem ex11_equationsOfMotion {M g s : ℝ} (hM : M ≠ 0) (hs : s ^ 2 = 1) (C : ℝ → ℝ)
    (q : ℝ → Fin (2 + 1) → ℝ) (Φ : ℝ → Fin 3 → ℝ) (t : ℝ) (hC : ContDiffAt ℝ 2 C t)
    (hR : 0 < (C t) ^ 2 - (deriv q t 0 ^ 2 + deriv q t 1 ^ 2))
    (hq : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ q τ)
    (hdq : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ (deriv q) τ)
    (hconstr : ∀ᶠ τ in 𝓝 t, explicitConstraint (constSpeedAlpha s C) 0 (q τ) (deriv q τ) τ = 0)
    (hnewton : SatisfiesNewton (fun _ : Fin 3 ↦ M) q (fun _ ↦ ![0, 0, -M * g]) Φ t)
    (hideal : ∀ w : Fin 2 → ℝ, dotProduct (Φ t)
      (nncVirtualDisp (fun q' _ ↦ q') (constSpeedAlpha s C) (q t) (projFirst 2 1 (deriv q t))
        t w) = 0) :
    let v₀ := deriv q t 0; let v₁ := deriv q t 1
    let a₀ := deriv (fun τ ↦ deriv q τ 0) t; let a₁ := deriv (fun τ ↦ deriv q τ 1) t
    let R := (C t) ^ 2 - (v₀ ^ 2 + v₁ ^ 2)
    ((C t) ^ 2 - v₁ ^ 2) * a₀ + v₀ * (v₁ * a₁ - C t * deriv C t) = s * g * v₀ * Real.sqrt R ∧
      ((C t) ^ 2 - v₀ ^ 2) * a₁ + v₁ * (v₀ * a₀ - C t * deriv C t) =
        s * g * v₁ * Real.sqrt R := by
  intro v₀ v₁ a₀ a₁ R
  have hR' : 0 < (C t) ^ 2 - (projFirst 2 1 (deriv q t) 0 ^ 2 +
      projFirst 2 1 (deriv q t) 1 ^ 2) := by simpa [projFirst_apply] using hR
  have hv_eq := fun r : Fin 2 ↦ diagQuad_voronecEquations_of_newton (fun _ : Fin 3 ↦ M)
    (fun q' _ ↦ q') (fun _ ↦ M) (constSpeedAlpha s C) q (fun _ ↦ ![0, 0, -M * g]) Φ t
    (contDiffAt_id_coords (q t) t) (constSpeedAlpha_contDiffAt s C hC hR')
    (lagrangianKineticEnergy_id_eq_diagQuadKineticEnergy _) (fun _ _ ↦ by simp) hq hdq
    (hconstr.mono fun τ hτ ν ↦ Subsingleton.elim ν 0 ▸ hτ) hnewton hideal r
  have hd_α : deriv (fun τ ↦ constSpeedAlpha s C 0 (q τ) (projFirst 2 1 (deriv q τ)) τ) t =
      s * (2 * C t * deriv C t - (2 * v₀ * a₀ + 2 * v₁ * a₁)) / (2 * Real.sqrt R) := by
    have hder := ((((hC.differentiableAt (by norm_num)).hasDerivAt.fun_pow 2).fun_sub
      (((differentiableAt_pi.mp hdq.self_of_nhds 0).hasDerivAt.fun_pow 2).fun_add
        ((differentiableAt_pi.mp hdq.self_of_nhds 1).hasDerivAt.fun_pow 2))).sqrt
        hR.ne').const_mul s
    rw [show (fun τ ↦ constSpeedAlpha s C 0 (q τ) (projFirst 2 1 (deriv q τ)) τ) =
        fun τ ↦ s * Real.sqrt ((C τ) ^ 2 - (deriv q τ 0 ^ 2 + deriv q τ 1 ^ 2)) from
      funext fun _ ↦ by simp only [constSpeedAlpha_apply, projFirst_apply]; rfl,
      hder.deriv]; norm_num; ring
  constructor <;> [have hv := hv_eq 0; have hv := hv_eq 1] <;>
    (rw [Fin.sum_univ_one, Fin.sum_univ_one, constSpeedAlpha_partialDeriv s C (q t) _ t hR', hd_α,
       generalizedForce_id, generalizedForce_id] at hv;
     simp only [projFirst_apply, Fin.reduceCastAdd, Fin.reduceNatAdd] at hv;
     rw [show (![0, 0, -M * g] : Fin 3 → ℝ) 2 = -M * g from rfl] at hv;
     dsimp only [v₀, v₁, a₀, a₁, R] at hv ⊢; change M * _ + _ = 0 + _ at hv;
     field_simp [hR.ne', Real.sqrt_ne_zero'.mpr hR] at hv; rw [Real.sq_sqrt hR.le, hs] at hv;
     exact mul_left_cancel₀ hM (by linear_combination hv))

end Example11

/-! ### Same-speed and parallel-velocity N-particle systems -/

section Example12

/-- Uniform-sign explicit resolution `α_j` for the `N`-particle equal-speed system. -/
noncomputable def ex12SameSpeedAlpha (N : ℕ) (s : ℝ) :
    Fin (N - 1) → (Fin (2 * N + 1 + (N - 1)) → ℝ) → (Fin (2 * N + 1) → ℝ) → ℝ → ℝ :=
  sameSpeedAlpha N (fun _ ↦ s)
theorem ex12SameSpeedAlpha_def (N : ℕ) (s : ℝ) :
    ex12SameSpeedAlpha N s = sameSpeedAlpha N (fun _ ↦ s) := by rfl
@[simp] theorem ex12SameSpeedAlpha_apply (N : ℕ) (s : ℝ) (j : Fin (N - 1))
    (q : Fin (2 * N + 1 + (N - 1)) → ℝ) (v_m : Fin (2 * N + 1) → ℝ) (t : ℝ) :
    ex12SameSpeedAlpha N s j q v_m t =
      s * Real.sqrt ((v_m ⟨0, by have := j.isLt; omega⟩) ^ 2 +
        (v_m ⟨1, by have := j.isLt; omega⟩) ^ 2 + (v_m ⟨2, by have := j.isLt; omega⟩) ^ 2 -
        ((v_m ⟨2 * j.val + 3, by have := j.isLt; omega⟩) ^ 2 +
          (v_m ⟨2 * j.val + 4, by have := j.isLt; omega⟩) ^ 2)) :=
  sameSpeedAlpha_apply N (fun _ ↦ s) j q v_m t

/-- Holonomic coordinate permutation mapping equal-speed generalized coordinates to `ℝ^{3N}`. -/
def ex12SameSpeedCoords (N : ℕ) (hN : 1 ≤ N) :
    (Fin (2 * N + 1 + (N - 1)) → ℝ) → ℝ → Fin (3 * N) → ℝ :=
  fun q _ k ↦ q (Fin.cast (by omega) ((sameSpeedPerm N).symm k))
theorem ex12SameSpeedCoords_def (N : ℕ) (hN : 1 ≤ N) : ex12SameSpeedCoords N hN =
    fun q _ k ↦ q (Fin.cast (by omega) ((sameSpeedPerm N).symm k)) := by rfl
@[simp] theorem ex12SameSpeedCoords_apply (N : ℕ) (hN : 1 ≤ N)
    (q : Fin (2 * N + 1 + (N - 1)) → ℝ) (t : ℝ) (k : Fin (3 * N)) :
    ex12SameSpeedCoords N hN q t k =
      q (Fin.cast (by omega) ((sameSpeedPerm N).symm k)) := by rfl

/-- Square-root speed-difference function `R_j` for the `N`-particle equal-speed system. -/
noncomputable def ex12SameSpeedR (N : ℕ) (j : Fin (N - 1)) (v_m : Fin (2 * N + 1) → ℝ) : ℝ :=
  Real.sqrt ((v_m ⟨0, by have := j.isLt; omega⟩) ^ 2 +
    (v_m ⟨1, by have := j.isLt; omega⟩) ^ 2 + (v_m ⟨2, by have := j.isLt; omega⟩) ^ 2 -
    ((v_m ⟨2 * j.val + 3, by have := j.isLt; omega⟩) ^ 2 +
      (v_m ⟨2 * j.val + 4, by have := j.isLt; omega⟩) ^ 2))
theorem ex12SameSpeedR_def (N : ℕ) (j : Fin (N - 1)) (v_m : Fin (2 * N + 1) → ℝ) :
    ex12SameSpeedR N j v_m = Real.sqrt ((v_m ⟨0, by have := j.isLt; omega⟩) ^ 2 +
      (v_m ⟨1, by have := j.isLt; omega⟩) ^ 2 + (v_m ⟨2, by have := j.isLt; omega⟩) ^ 2 -
      ((v_m ⟨2 * j.val + 3, by have := j.isLt; omega⟩) ^ 2 +
        (v_m ⟨2 * j.val + 4, by have := j.isLt; omega⟩) ^ 2)) := by rfl
@[simp] theorem ex12SameSpeedR_apply (N : ℕ) (j : Fin (N - 1)) (v_m : Fin (2 * N + 1) → ℝ) :
    ex12SameSpeedR N j v_m = Real.sqrt ((v_m ⟨0, by have := j.isLt; omega⟩) ^ 2 +
      (v_m ⟨1, by have := j.isLt; omega⟩) ^ 2 + (v_m ⟨2, by have := j.isLt; omega⟩) ^ 2 -
      ((v_m ⟨2 * j.val + 3, by have := j.isLt; omega⟩) ^ 2 +
        (v_m ⟨2 * j.val + 4, by have := j.isLt; omega⟩) ^ 2)) := by rfl

private def sameSpeed_equiv {N : ℕ} (hN : 1 ≤ N) : Fin (3 * N) ≃ Fin (2 * N + 1 + (N - 1)) :=
  (sameSpeedPerm N).symm.trans (finCongr (by omega))
private lemma sameSpeed_mass_perm {N : ℕ} (hN : 1 ≤ N) (M : Fin N → ℝ)
    (i : Fin (2 * N + 1 + (N - 1))) : massOfCoord M ((sameSpeed_equiv hN).symm i) =
      if hi0 : i.val < 3 then M ⟨0, by omega⟩
      else if hi1 : i.val < 2 * N + 1 then M ⟨(i.val - 3) / 2 + 1, by omega⟩
      else M ⟨i.val - (2 * N + 1) + 1, by have := i.isLt; omega⟩ := by
  have hi := i.isLt; rw [show (sameSpeed_equiv hN).symm i =
    sameSpeedPerm N (Fin.cast (by omega) i) from rfl, massOfCoord_apply]
  simp only [sameSpeedPerm_apply, Fin.val_cast]; split_ifs <;> congr 1 <;> ext <;> dsimp <;> omega
private lemma sameSpeed_partialDeriv_alpha {N : ℕ} {s : ℝ} {j : Fin (N - 1)}
    {q : Fin (2 * N + 1 + (N - 1)) → ℝ} (v_m : Fin (2 * N + 1) → ℝ) {t : ℝ}
    (hpos : 0 < (v_m ⟨0, by have := j.isLt; omega⟩) ^ 2 +
      (v_m ⟨1, by have := j.isLt; omega⟩) ^ 2 + (v_m ⟨2, by have := j.isLt; omega⟩) ^ 2 -
      ((v_m ⟨2 * j.val + 3, by have := j.isLt; omega⟩) ^ 2 +
        (v_m ⟨2 * j.val + 4, by have := j.isLt; omega⟩) ^ 2)) (r : Fin (2 * N + 1)) :
    partialDeriv r (fun w ↦ ex12SameSpeedAlpha N s j q w t) v_m =
      if r.val < 3 then s * v_m r / ex12SameSpeedR N j v_m
      else if r.val = 2 * j.val + 3 ∨ r.val = 2 * j.val + 4 then
        -s * v_m r / ex12SameSpeedR N j v_m else 0 := by
  have hj := j.isLt; have hsq (k : ℕ) (hk : k < 2 * N + 1) := coord_sq_diffAt ⟨k, hk⟩ v_m
  have h012 := ((hsq 0 (by omega)).fun_add (hsq 1 (by omega))).fun_add (hsq 2 (by omega))
  have h34 := (hsq (2 * j.val + 3) (by omega)).fun_add (hsq (2 * j.val + 4) (by omega))
  rw [show (fun w ↦ ex12SameSpeedAlpha N s j q w t) = fun w ↦ s * Real.sqrt _ from
      funext fun _ ↦ ex12SameSpeedAlpha_apply N s j .., partialDeriv_const_mul,
    partialDeriv_sqrt_comp r (h012.fun_sub h34) hpos.ne', partialDeriv_sub r h012 h34,
    partialDeriv_add r ((hsq 0 _).fun_add (hsq 1 _)) (hsq 2 _), partialDeriv_add r (hsq 0 _)
      (hsq 1 _), partialDeriv_add r (hsq (2 * j.val + 3) _) (hsq (2 * j.val + 4) _),
    partialDeriv_sq_coord_nat, partialDeriv_sq_coord_nat, partialDeriv_sq_coord_nat,
    partialDeriv_sq_coord_nat, partialDeriv_sq_coord_nat]
  change s * (_ / (2 * ex12SameSpeedR N j v_m)) = _; by_cases hlt : r.val < 3
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]; rcases (by omega : r.val = 0 ∨ r.val = 1 ∨
      r.val = 2) with h | h | h <;> (simp only [h]; split_ifs <;> first | (exfalso; omega) | ring)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]; simp only [show r.val ≠ 0 by omega, show
      r.val ≠ 1 by omega, show r.val ≠ 2 by omega, ↓reduceIte, zero_add, zero_sub]
    split_ifs <;> first | (exfalso; omega) | ring

/-- Equations of motion for the `N`-particle equal-speed system, repairing
both the omitted mass `M^{(r)}` on the left-hand side and the force index on the right-hand side.
-/
theorem ex12SameSpeed_equationsOfMotion {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ^ 2 = 1)
    (M : Fin N → ℝ) (q : ℝ → Fin (2 * N + 1 + (N - 1)) → ℝ)
    (F Φ : ℝ → Fin (3 * N) → ℝ) (t : ℝ)
    (hpos : ∀ j : Fin (N - 1),
      0 < (deriv q t ⟨0, by omega⟩) ^ 2 + (deriv q t ⟨1, by omega⟩) ^ 2 +
        (deriv q t ⟨2, by omega⟩) ^ 2 -
        ((deriv q t ⟨2 * j.val + 3, by have := j.isLt; omega⟩) ^ 2 +
          (deriv q t ⟨2 * j.val + 4, by have := j.isLt; omega⟩) ^ 2))
    (hq : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ q τ)
    (hdq : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ (deriv q) τ)
    (hconstr : ∀ᶠ τ in 𝓝 t, ∀ j : Fin (N - 1),
      explicitConstraint (ex12SameSpeedAlpha N s) j (q τ) (deriv q τ) τ = 0)
    (hnewton : SatisfiesNewton (massOfCoord M) (fun τ ↦ ex12SameSpeedCoords N hN (q τ) τ) F Φ t)
    (hideal : ∀ w : Fin (2 * N + 1) → ℝ, dotProduct (Φ t) (nncVirtualDisp
      (ex12SameSpeedCoords N hN) (ex12SameSpeedAlpha N s)
      (q t) (projFirst (2 * N + 1) (N - 1) (deriv q t)) t w) = 0) :
    let v_m := projFirst (2 * N + 1) (N - 1) (deriv q t)
    let R := fun j : Fin (N - 1) ↦ ex12SameSpeedR N j v_m
    let dR := fun j : Fin (N - 1) ↦
      deriv (fun τ ↦ ex12SameSpeedR N j (projFirst (2 * N + 1) (N - 1) (deriv q τ))) t
    let Fq := fun k : Fin (2 * N + 1 + (N - 1)) ↦
      generalizedForce (F t) (ex12SameSpeedCoords N hN) (q t) t k
    (∀ r : Fin (2 * N + 1), r.val < 3 →
      M ⟨0, by omega⟩ * deriv (fun τ ↦ deriv q τ (Fin.castAdd (N - 1) r)) t +
        v_m r * ∑ j : Fin (N - 1), (M ⟨j.val + 1, by have := j.isLt; omega⟩ / R j) * dR j =
      Fq (Fin.castAdd (N - 1) r) +
        s * v_m r * ∑ j : Fin (N - 1), (1 / R j) * Fq (Fin.natAdd (2 * N + 1) j)) ∧
    (∀ (r : Fin (2 * N + 1)) (hr : 3 ≤ r.val),
      let j : Fin (N - 1) := ⟨(r.val - 3) / 2, by have := r.isLt; omega⟩
      M ⟨j.val + 1, by have := j.isLt; omega⟩ *
          deriv (fun τ ↦ deriv q τ (Fin.castAdd (N - 1) r)) t -
        M ⟨j.val + 1, by have := j.isLt; omega⟩ * (v_m r / R j) * dR j =
      Fq (Fin.castAdd (N - 1) r) - s * (v_m r / R j) * Fq (Fin.natAdd (2 * N + 1) j)) := by
  intro v_m R dR Fq
  have hpos' : ∀ j : Fin (N - 1),
      0 < v_m ⟨0, by omega⟩ ^ 2 + v_m ⟨1, by omega⟩ ^ 2 + v_m ⟨2, by omega⟩ ^ 2 -
        (v_m ⟨2 * j.val + 3, by omega⟩ ^ 2 + v_m ⟨2 * j.val + 4, by omega⟩ ^ 2) := fun j ↦ by
    simp only [v_m, projFirst_apply]; exact hpos j
  have hα (j : Fin (N - 1)) : ContDiffAt ℝ 2 (fun p : (Fin (2 * N + 1 + (N - 1)) → ℝ) ×
      (Fin (2 * N + 1) → ℝ) × ℝ ↦ ex12SameSpeedAlpha N s j p.1 p.2.1 p.2.2) (q t, v_m, t) := by
    have hj := j.isLt; have hc (k : ℕ) (hk : k < 2 * N + 1) :=
      (contDiffAt_proj2_coord ⟨k, hk⟩ (q t, v_m, t)).pow 2
    exact ((contDiffAt_const (c := s)).mul (contDiffAt_sqrt_comp ((((hc 0 (by omega)).add
      (hc 1 _)).add (hc 2 _)).sub ((hc (2 * j.val + 3) _) |>.add (hc (2 * j.val + 4) _)))
      (hpos' j).ne')).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p ↦ ex12SameSpeedAlpha_apply N s j p.1 p.2.1 p.2.2)
  let Mperm : Fin (2 * N + 1 + (N - 1)) → ℝ := fun i ↦ massOfCoord M ((sameSpeed_equiv hN).symm i)
  have hv := fun r : Fin (2 * N + 1) ↦ diagQuad_voronecEquations_of_newton (massOfCoord M)
    (ex12SameSpeedCoords N hN) Mperm (ex12SameSpeedAlpha N s) q F Φ t (permCoords_contDiffAt
    (sameSpeed_equiv hN) (q t, t)) hα (fun q' v' s' ↦ lagrangianKineticEnergy_permCoords
    (sameSpeed_equiv hN) (massOfCoord M) q' v' s') (fun _ _ ↦ by simp) hq hdq hconstr hnewton
    hideal r
  have hderiv_α (j : Fin (N - 1)) : deriv (fun τ ↦ ex12SameSpeedAlpha N s j (q τ)
      (projFirst (2 * N + 1) (N - 1) (deriv q τ)) τ) t = s * dR j := by
    have hj := j.isLt; have hvm (k : ℕ) (hk : k < 2 * N + 1) :=
      (differentiableAt_pi.mp hdq.self_of_nhds (Fin.castAdd (N - 1) ⟨k, hk⟩)).pow 2
    rw [show (fun τ ↦ ex12SameSpeedAlpha N s j (q τ) (projFirst (2 * N + 1) (N - 1) (deriv q τ))
        τ) = fun τ ↦ s * ex12SameSpeedR N j (projFirst (2 * N + 1) (N - 1) (deriv q τ)) from
      funext fun _ ↦ ex12SameSpeedAlpha_apply N s j .., deriv_const_mul s ((((((hvm 0
      (by omega)).fun_add (hvm 1 _)).fun_add (hvm 2 _)).fun_sub ((hvm (2 * j.val + 3) _) |>.fun_add
      (hvm (2 * j.val + 4) _))).sqrt (hpos j).ne').congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ by
        simp only [ex12SameSpeedR_apply, projFirst_apply]; rfl))]
  have hM_cast (r : Fin (2 * N + 1)) : Mperm (Fin.castAdd (N - 1) r) = M ⟨if r.val < 3 then 0
      else (r.val - 3) / 2 + 1, by have := r.isLt; split_ifs <;> omega⟩ := by
    dsimp [Mperm]; rw [sameSpeed_mass_perm hN M]; simp only [Fin.val_castAdd]
    split_ifs <;> first | (exfalso; omega) | rfl
  have hM_nat (j : Fin (N - 1)) : Mperm (Fin.natAdd (2 * N + 1) j) =
      M ⟨j.val + 1, by have := j.isLt; omega⟩ := by
    dsimp [Mperm]; rw [sameSpeed_mass_perm hN M]; simp only [Fin.val_natAdd, show ¬(2 * N + 1 +
      j.val < 3) by omega, show ¬(2 * N + 1 + j.val < 2 * N + 1) by omega, ↓reduceDIte]
    congr 1; ext; dsimp; omega
  refine ⟨fun r hr3 ↦ ?_, fun r hr3 ↦ ?_⟩
  · have hvr := hv r
    have hpd (j : Fin (N - 1)) : partialDeriv r (fun w ↦ ex12SameSpeedAlpha N s j (q t) w t)
        (projFirst (2 * N + 1) (N - 1) (deriv q t)) = s * v_m r / R j := by
      rw [sameSpeed_partialDeriv_alpha v_m (hpos' j) r, ite_eq_left_iff.mpr fun h ↦ absurd hr3 h]
    simp only [hM_cast, hr3, ↓reduceIte, hM_nat, hderiv_α, hpd] at hvr
    have hswap (j : Fin (N - 1)) : M ⟨j.val + 1, by have := j.isLt; omega⟩ * (s * v_m r / R j) *
        (s * dR j) = v_m r * ((M ⟨j.val + 1, by have := j.isLt; omega⟩ / R j) * dR j) := by
      rw [← one_mul (v_m r * _), ← hs]; ring
    simp_rw [hswap] at hvr; rw [Finset.mul_sum, Finset.mul_sum]
    exact Eq.trans (congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring))
      (hvr.trans (congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)))
  · have hvr := hv r; let j₀ : Fin (N - 1) := ⟨(r.val - 3) / 2, by omega⟩
    have hpd (j : Fin (N - 1)) : partialDeriv r (fun w ↦ ex12SameSpeedAlpha N s j (q t) w t)
        (projFirst (2 * N + 1) (N - 1) (deriv q t)) = if j = j₀ then -s * v_m r / R j else 0 := by
      rw [sameSpeed_partialDeriv_alpha v_m (hpos' j) r, ite_eq_right_iff.mpr fun h ↦ absurd h
        (by omega)]; simp only [show (r.val = 2 * j.val + 3 ∨ r.val = 2 * j.val + 4) ↔ j = j₀ by
        simp only [Fin.ext_iff, j₀]; omega]; rfl
    simp only [hM_cast, show ¬(r.val < 3) by omega, ↓reduceIte, hM_nat, hderiv_α, hpd] at hvr
    rw [sum_eq_single_univ j₀ (fun _ hne ↦ by simp [hne]), sum_eq_single_univ j₀ (fun _ hne ↦ by
      simp [hne]), ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hvr; dsimp only [j₀, Fq] at hvr ⊢
    linear_combination (M ⟨(r.val - 3) / 2 + 1, by omega⟩ * (v_m r / R j₀) * dR j₀) * hs + hvr

/-- Holonomic coordinate permutation mapping parallel-velocity generalized coordinates to
`ℝ^{3N}`. -/
def ex12ParallelCoords (N : ℕ) (hN : 1 ≤ N) :
    (Fin (N + 2 + 2 * (N - 1)) → ℝ) → ℝ → Fin (3 * N) → ℝ :=
  fun q _ k ↦ q (Fin.cast (by omega) ((parallelVelPerm N).symm k))
theorem ex12ParallelCoords_def (N : ℕ) (hN : 1 ≤ N) : ex12ParallelCoords N hN =
    fun q _ k ↦ q (Fin.cast (by omega) ((parallelVelPerm N).symm k)) := by rfl
@[simp] theorem ex12ParallelCoords_apply (N : ℕ) (hN : 1 ≤ N)
    (q : Fin (N + 2 + 2 * (N - 1)) → ℝ) (t : ℝ) (k : Fin (3 * N)) :
    ex12ParallelCoords N hN q t k = q (Fin.cast (by omega) ((parallelVelPerm N).symm k)) := by rfl

private def parallel_equiv {N : ℕ} (hN : 1 ≤ N) : Fin (3 * N) ≃ Fin (N + 2 + 2 * (N - 1)) :=
  (parallelVelPerm N).symm.trans (finCongr (by omega))
private lemma parallel_mass_perm {N : ℕ} (hN : 1 ≤ N) (M : Fin N → ℝ)
    (i : Fin (N + 2 + 2 * (N - 1))) : massOfCoord M ((parallel_equiv hN).symm i) =
      if hi0 : i.val < N then M ⟨i.val, by omega⟩ else if hi1 : i.val = N then M ⟨0, by omega⟩
      else if hi2 : i.val = N + 1 then M ⟨0, by omega⟩
      else if hi3 : i.val < 2 * N + 1 then M ⟨i.val - (N + 2) + 1, by omega⟩
      else M ⟨i.val - (2 * N + 1) + 1, by have := i.isLt; omega⟩ := by
  have hi := i.isLt; rw [show (parallel_equiv hN).symm i =
    parallelVelPerm N (Fin.cast (by omega) i) from rfl, massOfCoord_apply]
  simp only [parallelVelPerm_apply, Fin.val_cast]
  split_ifs <;> congr 1 <;> ext <;> dsimp <;> omega
private lemma parallelVelAlpha_eq_mul_div {N : ℕ} (hN : 1 ≤ N) (i : Fin (N - 1))
    (q : Fin (N + 2 + 2 * (N - 1)) → ℝ) (t : ℝ) :
    (∀ w : Fin (N + 2) → ℝ, parallelVelAlpha N ⟨i.val, by have := i.isLt; omega⟩ q w t =
      (w ⟨N, by omega⟩ * w ⟨i.val + 1, by have := i.isLt; omega⟩) / w ⟨0, by omega⟩) ∧
    (∀ w : Fin (N + 2) → ℝ, parallelVelAlpha N ⟨N - 1 + i.val, by have := i.isLt; omega⟩ q w t =
      (w ⟨N + 1, by omega⟩ * w ⟨i.val + 1, by have := i.isLt; omega⟩) / w ⟨0, by omega⟩) := by
  have hi := i.isLt; refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
    simp [parallelVelAlpha_apply, hi, show ¬(N - 1 + i.val < N - 1) by omega] <;> ring
private lemma parallel_jac_block {N : ℕ} (hN : 1 ≤ N) {αf : (Fin (N + 2) → ℝ) → ℝ}
    (col : Fin (N + 2)) (i : Fin (N - 1)) (v_m : Fin (N + 2) → ℝ)
    (hx0 : v_m ⟨0, by omega⟩ ≠ 0) (hcol : col.val = N ∨ col.val = N + 1)
    (hα : ∀ w, αf w = (w col * w ⟨i.val + 1, by have := i.isLt; omega⟩) / w ⟨0, by omega⟩) :
    partialDeriv ⟨0, by omega⟩ αf v_m = (1 / v_m ⟨0, by omega⟩) *
        (-(v_m col / v_m ⟨0, by omega⟩) * v_m ⟨i.val + 1, by have := i.isLt; omega⟩) ∧
      (∀ (r : Fin (N + 2)), 1 ≤ r.val → r.val < N → partialDeriv r αf v_m =
        if r.val = i.val + 1 then (1 / v_m ⟨0, by omega⟩) * v_m col else 0) ∧
      (∀ (c : Fin (N + 2)), c.val = N ∨ c.val = N + 1 → partialDeriv c αf v_m =
        if c = col then (1 / v_m ⟨0, by omega⟩) * v_m ⟨i.val + 1, by have := i.isLt; omega⟩
        else 0) := by
  have hi := i.isLt; have hpd (r : Fin (N + 2)) :=
    (funext hα) ▸ partialDeriv_mul_div_coord r col ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ hx0
  refine ⟨?_, fun r hr1 hrN ↦ ?_, fun c hc ↦ ?_⟩ <;>
    (rw [hpd]; simp only [Fin.ext_iff]
     split_ifs <;> first | (exfalso; omega) | (field_simp [hx0]; ring))

/-- Entries of the velocity Jacobian matrix of `parallelVelAlpha N` organized into its two
`(N - 1) × (N + 2)` horizontal blocks. -/
theorem ex12Parallel_jacobian {N : ℕ} (hN : 1 ≤ N) (q : Fin (N + 2 + 2 * (N - 1)) → ℝ)
    (v_m : Fin (N + 2) → ℝ) (t : ℝ) (hx0 : v_m ⟨0, by omega⟩ ≠ 0) :
    (∀ (i : Fin (N - 1)),
      partialDeriv ⟨0, by omega⟩
          (fun w ↦ parallelVelAlpha N ⟨i.val, by have := i.isLt; omega⟩ q w t) v_m =
        (1 / v_m ⟨0, by omega⟩) * (-(v_m ⟨N, by omega⟩ / v_m ⟨0, by omega⟩) *
            v_m ⟨i.val + 1, by have := i.isLt; omega⟩) ∧
      (∀ (r : Fin (N + 2)), 1 ≤ r.val → r.val < N →
        partialDeriv r
            (fun w ↦ parallelVelAlpha N ⟨i.val, by have := i.isLt; omega⟩ q w t) v_m =
          if r.val = i.val + 1 then (1 / v_m ⟨0, by omega⟩) * v_m ⟨N, by omega⟩ else 0) ∧
      partialDeriv ⟨N, by omega⟩
          (fun w ↦ parallelVelAlpha N ⟨i.val, by have := i.isLt; omega⟩ q w t) v_m =
        (1 / v_m ⟨0, by omega⟩) * v_m ⟨i.val + 1, by have := i.isLt; omega⟩ ∧
      partialDeriv ⟨N + 1, by omega⟩
          (fun w ↦ parallelVelAlpha N ⟨i.val, by have := i.isLt; omega⟩ q w t) v_m = 0) ∧
    (∀ (i : Fin (N - 1)),
      partialDeriv ⟨0, by omega⟩
          (fun w ↦ parallelVelAlpha N ⟨N - 1 + i.val, by have := i.isLt; omega⟩ q w t) v_m =
        (1 / v_m ⟨0, by omega⟩) * (-(v_m ⟨N + 1, by omega⟩ / v_m ⟨0, by omega⟩) *
            v_m ⟨i.val + 1, by have := i.isLt; omega⟩) ∧
      (∀ (r : Fin (N + 2)), 1 ≤ r.val → r.val < N →
        partialDeriv r
            (fun w ↦ parallelVelAlpha N ⟨N - 1 + i.val, by have := i.isLt; omega⟩ q w t) v_m =
          if r.val = i.val + 1 then (1 / v_m ⟨0, by omega⟩) * v_m ⟨N + 1, by omega⟩ else 0) ∧
      partialDeriv ⟨N, by omega⟩
          (fun w ↦ parallelVelAlpha N ⟨N - 1 + i.val, by have := i.isLt; omega⟩ q w t) v_m = 0 ∧
      partialDeriv ⟨N + 1, by omega⟩
          (fun w ↦ parallelVelAlpha N ⟨N - 1 + i.val, by have := i.isLt; omega⟩ q w t) v_m =
        (1 / v_m ⟨0, by omega⟩) * v_m ⟨i.val + 1, by have := i.isLt; omega⟩) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have hb := parallel_jac_block hN ⟨N, by omega⟩ i v_m hx0 (Or.inl rfl)
      (parallelVelAlpha_eq_mul_div hN i q t).1
    have hN0 := hb.2.2 ⟨N, by omega⟩ (Or.inl rfl)
    have hN1 := hb.2.2 ⟨N + 1, by omega⟩ (Or.inr rfl)
    simp only [Fin.ext_iff, ↓reduceIte, show N + 1 ≠ N by omega] at hN0 hN1
    exact ⟨hb.1, hb.2.1, hN0, hN1⟩
  · have hb := parallel_jac_block hN ⟨N + 1, by omega⟩ i v_m hx0 (Or.inr rfl)
      (parallelVelAlpha_eq_mul_div hN i q t).2
    have hN0 := hb.2.2 ⟨N, by omega⟩ (Or.inl rfl)
    have hN1 := hb.2.2 ⟨N + 1, by omega⟩ (Or.inr rfl)
    simp only [Fin.ext_iff, ↓reduceIte, show N ≠ N + 1 by omega] at hN0 hN1
    exact ⟨hb.1, hb.2.1, hN0, hN1⟩

/-- All four families of equations of motion for the `N`-particle
parallel-velocity system. -/
theorem ex12Parallel_equationsOfMotion {N : ℕ} (hN : 1 ≤ N) (M : Fin N → ℝ)
    (q : ℝ → Fin (N + 2 + 2 * (N - 1)) → ℝ) (F Φ : ℝ → Fin (3 * N) → ℝ) (t : ℝ)
    (hx0 : deriv q t (Fin.castAdd (2 * (N - 1)) ⟨0, by omega⟩) ≠ 0)
    (hq : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ q τ)
    (hdq : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ (deriv q) τ)
    (hconstr : ∀ᶠ τ in 𝓝 t, ∀ ν : Fin (2 * (N - 1)),
      explicitConstraint (parallelVelAlpha N) ν (q τ) (deriv q τ) τ = 0)
    (hnewton : SatisfiesNewton (massOfCoord M) (fun τ ↦ ex12ParallelCoords N hN (q τ) τ) F Φ t)
    (hideal : ∀ w : Fin (N + 2) → ℝ, dotProduct (Φ t) (nncVirtualDisp
      (ex12ParallelCoords N hN) (parallelVelAlpha N)
      (q t) (projFirst (N + 2) (2 * (N - 1)) (deriv q t)) t w) = 0) :
    let v_m : ℝ → Fin (N + 2) → ℝ := fun τ ↦ projFirst (N + 2) (2 * (N - 1)) (deriv q τ)
    let v₀ := v_m t ⟨0, by omega⟩
    let vN := v_m t ⟨N, by omega⟩
    let vN1 := v_m t ⟨N + 1, by omega⟩
    let Fq := fun k : Fin (N + 2 + 2 * (N - 1)) ↦
      generalizedForce (F t) (ex12ParallelCoords N hN) (q t) t k
    (M ⟨0, by omega⟩ * deriv (fun τ ↦ v_m τ ⟨0, by omega⟩) t -
        (1 / v₀ ^ 2) * ∑ i : Fin (N - 1),
          M ⟨i.val + 1, by have := i.isLt; omega⟩ * v_m t ⟨i.val + 1, by have := i.isLt; omega⟩ *
            (vN * deriv (fun τ ↦ (v_m τ ⟨N, by omega⟩ / v_m τ ⟨0, by omega⟩) *
                v_m τ ⟨i.val + 1, by have := i.isLt; omega⟩) t +
              vN1 * deriv (fun τ ↦ (v_m τ ⟨N + 1, by omega⟩ / v_m τ ⟨0, by omega⟩) *
                v_m τ ⟨i.val + 1, by have := i.isLt; omega⟩) t) =
      Fq (Fin.castAdd (2 * (N - 1)) ⟨0, by omega⟩) -
        (1 / v₀ ^ 2) * ∑ i : Fin (N - 1), v_m t ⟨i.val + 1, by have := i.isLt; omega⟩ *
          (vN * Fq (Fin.natAdd (N + 2) ⟨i.val, by have := i.isLt; omega⟩) +
            vN1 * Fq (Fin.natAdd (N + 2) ⟨N - 1 + i.val, by have := i.isLt; omega⟩))) ∧
    (∀ (r : Fin (N + 2)) (hr1 : 1 ≤ r.val) (hrN : r.val < N),
      M ⟨r.val, hrN⟩ * deriv (fun τ ↦ v_m τ r) t +
        M ⟨r.val, hrN⟩ *
          ((vN / v₀) * deriv (fun τ ↦ (v_m τ ⟨N, by omega⟩ / v_m τ ⟨0, by omega⟩) * v_m τ r) t +
            (vN1 / v₀) *
              deriv (fun τ ↦ (v_m τ ⟨N + 1, by omega⟩ / v_m τ ⟨0, by omega⟩) * v_m τ r) t) =
      Fq (Fin.castAdd (2 * (N - 1)) r) +
        (1 / v₀) * (vN * Fq (Fin.natAdd (N + 2) ⟨r.val - 1, by omega⟩) +
          vN1 * Fq (Fin.natAdd (N + 2) ⟨N - 1 + (r.val - 1), by omega⟩))) ∧
    (M ⟨0, by omega⟩ * deriv (fun τ ↦ v_m τ ⟨N, by omega⟩) t +
        ∑ i : Fin (N - 1),
          M ⟨i.val + 1, by have := i.isLt; omega⟩ *
            (v_m t ⟨i.val + 1, by have := i.isLt; omega⟩ / v₀) *
            deriv (fun τ ↦ (v_m τ ⟨i.val + 1, by have := i.isLt; omega⟩ / v_m τ ⟨0, by omega⟩) *
              v_m τ ⟨N, by omega⟩) t =
      Fq (Fin.castAdd (2 * (N - 1)) ⟨N, by omega⟩) +
        (1 / v₀) * ∑ i : Fin (N - 1), v_m t ⟨i.val + 1, by have := i.isLt; omega⟩ *
          Fq (Fin.natAdd (N + 2) ⟨i.val, by have := i.isLt; omega⟩)) ∧
    (M ⟨0, by omega⟩ * deriv (fun τ ↦ v_m τ ⟨N + 1, by omega⟩) t +
        ∑ i : Fin (N - 1),
          M ⟨i.val + 1, by have := i.isLt; omega⟩ *
            (v_m t ⟨i.val + 1, by have := i.isLt; omega⟩ / v₀) *
            deriv (fun τ ↦ (v_m τ ⟨i.val + 1, by have := i.isLt; omega⟩ / v_m τ ⟨0, by omega⟩) *
              v_m τ ⟨N + 1, by omega⟩) t =
      Fq (Fin.castAdd (2 * (N - 1)) ⟨N + 1, by omega⟩) +
        (1 / v₀) * ∑ i : Fin (N - 1), v_m t ⟨i.val + 1, by have := i.isLt; omega⟩ *
          Fq (Fin.natAdd (N + 2) ⟨N - 1 + i.val, by have := i.isLt; omega⟩)) := by
  intro v_m v₀ vN vN1 Fq
  have hx0_vm : v_m t ⟨0, by omega⟩ ≠ 0 := by simpa [v_m, projFirst_apply] using hx0
  have hv_m_eq (k : Fin (N + 2)) :
      (fun τ ↦ projFirst (N + 2) (2 * (N - 1)) (deriv q τ) k) =
        fun τ ↦ deriv q τ (Fin.castAdd (2 * (N - 1)) k) :=
    funext fun τ ↦ projFirst_apply (N + 2) (2 * (N - 1)) (deriv q τ) k
  have hterm (a b : Fin (N + 2)) := ((contDiffAt_proj2_coord a (q t, v_m t, t)).div
    (contDiffAt_proj2_coord ⟨0, by omega⟩ _) hx0_vm).mul (contDiffAt_proj2_coord b _)
  have hα (ν : Fin (2 * (N - 1))) : ContDiffAt ℝ 2 (fun p : (Fin (N + 2 + 2 * (N - 1)) → ℝ) ×
      (Fin (N + 2) → ℝ) × ℝ ↦ parallelVelAlpha N ν p.1 p.2.1 p.2.2) (q t, v_m t, t) := by
    have hνlt := ν.isLt; by_cases hν : ν.val < N - 1
    · exact (hterm ⟨N, by omega⟩ ⟨ν.val + 1, by omega⟩).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by simp [hν])
    · exact (hterm ⟨N + 1, by omega⟩ ⟨ν.val - (N - 1) + 1, by omega⟩).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by simp [hν])
  let Mperm : Fin (N + 2 + 2 * (N - 1)) → ℝ := fun i ↦ massOfCoord M ((parallel_equiv hN).symm i)
  have hv := fun r : Fin (N + 2) ↦ diagQuad_voronecEquations_of_newton (massOfCoord M)
    (ex12ParallelCoords N hN) Mperm (parallelVelAlpha N) q F Φ t (permCoords_contDiffAt
    (parallel_equiv hN) (q t, t)) hα (fun q' v' s' ↦ lagrangianKineticEnergy_permCoords
    (parallel_equiv hN) (massOfCoord M) q' v' s') (fun _ _ ↦ by simp) hq hdq hconstr hnewton
    hideal r
  have hM_cast (k : Fin (N + 2)) : Mperm (Fin.castAdd (2 * (N - 1)) k) =
      M ⟨if k.val < N then k.val else 0, by split_ifs <;> omega⟩ := by
    dsimp [Mperm]; rw [parallel_mass_perm hN M]; have := k.isLt; simp only [Fin.val_castAdd]
    split_ifs <;> first | (exfalso; omega) | rfl
  have hM_nat (i : Fin (N - 1)) : Mperm (Fin.natAdd (N + 2) ⟨i.val, by have := i.isLt; omega⟩) =
      M ⟨i.val + 1, by have := i.isLt; omega⟩ ∧
      Mperm (Fin.natAdd (N + 2) ⟨N - 1 + i.val, by have := i.isLt; omega⟩) =
      M ⟨i.val + 1, by have := i.isLt; omega⟩ := by
    have hi := i.isLt; constructor <;> (
      dsimp [Mperm]; rw [parallel_mass_perm hN M]; dsimp only
      split_ifs <;> first | (exfalso; omega) | (congr 1; ext; dsimp; omega))
  have hsplit_sum (f : Fin (2 * (N - 1)) → ℝ) : (∑ ν : Fin (2 * (N - 1)), f ν) =
      ∑ i : Fin (N - 1), (f ⟨i.val, by have := i.isLt; omega⟩ +
        f ⟨N - 1 + i.val, by have := i.isLt; omega⟩) := by
    rw [(Equiv.sum_comp (finCongr (by omega : (N - 1) + (N - 1) = 2 * (N - 1))) f).symm,
      Fin.sum_univ_add, ← Finset.sum_add_distrib]; rfl
  have hder_l (i : Fin (N - 1)) : deriv (fun τ ↦ parallelVelAlpha N ⟨i.val,
        by have := i.isLt; omega⟩ (q τ) (projFirst (N + 2) (2 * (N - 1)) (deriv q τ)) τ) t =
      deriv (fun τ ↦ (v_m τ ⟨N, by omega⟩ / v_m τ ⟨0, by omega⟩) * v_m τ ⟨i.val + 1,
        by have := i.isLt; omega⟩) t := congrArg (deriv · t)
    (funext fun τ ↦ by rw [(parallelVelAlpha_eq_mul_div hN i (q τ) τ).1]; ring)
  have hder_r (i : Fin (N - 1)) : deriv (fun τ ↦ parallelVelAlpha N ⟨N - 1 + i.val,
        by have := i.isLt; omega⟩ (q τ) (projFirst (N + 2) (2 * (N - 1)) (deriv q τ)) τ) t =
      deriv (fun τ ↦ (v_m τ ⟨N + 1, by omega⟩ / v_m τ ⟨0, by omega⟩) * v_m τ ⟨i.val + 1,
        by have := i.isLt; omega⟩) t := congrArg (deriv · t)
    (funext fun τ ↦ by rw [(parallelVelAlpha_eq_mul_div hN i (q τ) τ).2]; ring)
  have hder_l_swap (i : Fin (N - 1)) : deriv (fun τ ↦ parallelVelAlpha N ⟨i.val,
        by have := i.isLt; omega⟩ (q τ) (projFirst (N + 2) (2 * (N - 1)) (deriv q τ)) τ) t =
      deriv (fun τ ↦ (v_m τ ⟨i.val + 1, by have := i.isLt; omega⟩ / v_m τ ⟨0, by omega⟩) *
        v_m τ ⟨N, by omega⟩) t := congrArg (deriv · t)
    (funext fun τ ↦ by rw [(parallelVelAlpha_eq_mul_div hN i (q τ) τ).1]; ring)
  have hder_r_swap (i : Fin (N - 1)) : deriv (fun τ ↦ parallelVelAlpha N ⟨N - 1 + i.val,
        by have := i.isLt; omega⟩ (q τ) (projFirst (N + 2) (2 * (N - 1)) (deriv q τ)) τ) t =
      deriv (fun τ ↦ (v_m τ ⟨i.val + 1, by have := i.isLt; omega⟩ / v_m τ ⟨0, by omega⟩) *
        v_m τ ⟨N + 1, by omega⟩) t := congrArg (deriv · t)
    (funext fun τ ↦ by rw [(parallelVelAlpha_eq_mul_div hN i (q τ) τ).2]; ring)
  have hJ := ex12Parallel_jacobian hN (q t) (v_m t) t hx0_vm; dsimp only [v_m] at hJ
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hv0 := hv ⟨0, by omega⟩
    simp only [hM_cast, show (0 : ℕ) < N by omega, ↓reduceIte, hsplit_sum, fun i ↦ (hM_nat i).1,
      fun i ↦ (hM_nat i).2, hder_l, hder_r, fun i ↦ (hJ.1 i).1, fun i ↦ (hJ.2 i).1] at hv0
    dsimp only [v_m, v₀, vN, vN1, Fq] at hv0 ⊢; rw [hv_m_eq ⟨0, by omega⟩]
    rw [sub_eq_add_neg, sub_eq_add_neg (generalizedForce
      _ _ _ _ _), ← neg_mul, ← neg_mul, Finset.mul_sum, Finset.mul_sum]
    exact Eq.trans (congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)) (hv0.trans
      (congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)))
  · intro r hr1 hrN; have hvr := hv r; let i₀ : Fin (N - 1) := ⟨r.val - 1, by omega⟩
    have hmatch (i : Fin (N - 1)) : (r.val = i.val + 1) ↔ i = i₀ := by
      simp [Fin.ext_iff, i₀]; omega
    have hpd1 := fun i ↦ (hJ.1 i).2.1 r hr1 hrN; have hpd2 := fun i ↦ (hJ.2 i).2.1 r hr1 hrN
    simp_rw [hmatch] at hpd1 hpd2
    simp only [hM_cast, hrN, ↓reduceIte, hsplit_sum, fun i ↦ (hM_nat i).1, fun i ↦ (hM_nat i).2,
      hder_l, hder_r, hpd1, hpd2] at hvr
    rw [sum_eq_single_univ i₀ (fun _ hne ↦ by simp [hne]), sum_eq_single_univ i₀ (fun _ hne ↦ by
      simp [hne])] at hvr
    simp only [↓reduceIte] at hvr
    rw [show (⟨i₀.val + 1, by have := i₀.isLt; omega⟩ : Fin (N + 2)) = r from Fin.ext (by
      dsimp [i₀]; omega), show M ⟨i₀.val + 1, by have := i₀.isLt; omega⟩ = M ⟨r.val, hrN⟩ from
      congrArg M (Fin.ext (by dsimp [i₀]; omega))] at hvr
    dsimp only [v_m, v₀, vN, vN1, Fq, i₀] at hvr ⊢; rw [hv_m_eq r]
    linear_combination hvr
  · have hvN := hv ⟨N, by omega⟩
    simp only [hM_cast, lt_irrefl, ↓reduceIte, hsplit_sum, fun i ↦ (hM_nat i).1, fun i ↦
      (hM_nat i).2, hder_l_swap, hder_r, fun i ↦ (hJ.1 i).2.2.1, fun i ↦ (hJ.2 i).2.2.1, mul_zero,
      zero_mul, add_zero] at hvN
    dsimp only [v_m, v₀, Fq] at hvN ⊢
    rw [hv_m_eq ⟨N, by omega⟩, Finset.mul_sum]
    exact Eq.trans (congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)) (hvN.trans
      (congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)))
  · have hvN1 := hv ⟨N + 1, by omega⟩
    simp only [hM_cast, show ¬(N + 1 < N) by omega, ↓reduceIte, hsplit_sum, fun i ↦ (hM_nat i).1,
      fun i ↦ (hM_nat i).2, hder_l, hder_r_swap, fun i ↦ (hJ.1 i).2.2.2, fun i ↦ (hJ.2 i).2.2.2,
      mul_zero, zero_mul, zero_add] at hvN1
    dsimp only [v_m, v₀, Fq] at hvN1 ⊢
    rw [hv_m_eq ⟨N + 1, by omega⟩, Finset.mul_sum]
    exact Eq.trans (congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)) (hvN1.trans
      (congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)))

end Example12

/-! ### Perpendicular two-particle velocities -/

section Example13

/-- Explicit resolution `\alpha_1` for `N = 2` perpendicular velocities in `ℝ³`. -/
noncomputable def ex13Alpha : Fin 1 → (Fin (5 + 1) → ℝ) → (Fin 5 → ℝ) → ℝ → ℝ :=
  fun _ _ v_m _ ↦ -(v_m 0 * v_m 3 + v_m 1 * v_m 4) / v_m 2
theorem ex13Alpha_def : ex13Alpha = fun _ _ v_m _ ↦
    -(v_m 0 * v_m 3 + v_m 1 * v_m 4) / v_m 2 := by rfl
@[simp] theorem ex13Alpha_apply (ν : Fin 1) (q : Fin 6 → ℝ) (v_m : Fin 5 → ℝ) (t : ℝ) :
    ex13Alpha ν q v_m t = -(v_m 0 * v_m 3 + v_m 1 * v_m 4) / v_m 2 := by rfl

/-- Mass vector `(M₁, M₁, M₁, M₂, M₂, M₂)` for two points in `ℝ³`. -/
def ex13Mass (M₁ M₂ : ℝ) : Fin 6 → ℝ := ![M₁, M₁, M₁, M₂, M₂, M₂]
theorem ex13Mass_def (M₁ M₂ : ℝ) : ex13Mass M₁ M₂ = ![M₁, M₁, M₁, M₂, M₂, M₂] := by rfl
@[simp] theorem ex13Mass_apply (M₁ M₂ : ℝ) (i : Fin 6) :
    ex13Mass M₁ M₂ i = ![M₁, M₁, M₁, M₂, M₂, M₂] i := by rfl

/-- Equivalence between `perpVelConstraint 2` and `explicitConstraint ex13Alpha` when
`v 2 ≠ 0`. -/
theorem ex13_perpVelConstraint_iff_explicit (q v : Fin 6 → ℝ) (t : ℝ) (hv2 : v 2 ≠ 0) :
    perpVelConstraint 2 0 q v t = 0 ↔ explicitConstraint ex13Alpha 0 q v t = 0 := by
  rw [perpVelConstraint_apply, explicitConstraint_apply, ex13Alpha_apply]; simp only [dotProduct,
    Fin.sum_univ_three, particleVecEquiv_symm_apply, projFirst_apply]
  change (v 0 * v 3 + v 1 * v 4 + v 2 * v 5 = 0) ↔ (v 5 - -(v 0 * v 3 + v 1 * v 4) / v 2 = 0)
  rw [sub_eq_zero, eq_div_iff hv2]; constructor <;> intro h <;> linarith

/-- Velocity partial derivatives of `ex13Alpha` when `v_m 2 ≠ 0`. -/
theorem ex13_alpha_partials (q : Fin 6 → ℝ) {v_m : Fin 5 → ℝ} (t : ℝ) (hv2 : v_m 2 ≠ 0) :
    partialDeriv 0 (fun w ↦ ex13Alpha 0 q w t) v_m = -v_m 3 / v_m 2 ∧
    partialDeriv 1 (fun w ↦ ex13Alpha 0 q w t) v_m = -v_m 4 / v_m 2 ∧
    partialDeriv 2 (fun w ↦ ex13Alpha 0 q w t) v_m = -ex13Alpha 0 q v_m t / v_m 2 ∧
    partialDeriv 3 (fun w ↦ ex13Alpha 0 q w t) v_m = -v_m 0 / v_m 2 ∧
    partialDeriv 4 (fun w ↦ ex13Alpha 0 q w t) v_m = -v_m 1 / v_m 2 := by
  have hpd (r : Fin 5) : partialDeriv r (fun w ↦ ex13Alpha 0 q w t) v_m =
      ((-(if r = 0 then v_m 3 else 0) - (if r = 3 then v_m 0 else 0) -
        (if r = 1 then v_m 4 else 0) - (if r = 4 then v_m 1 else 0)) * v_m 2 +
        (v_m 0 * v_m 3 + v_m 1 * v_m 4) * (if r = 2 then 1 else 0)) / v_m 2 ^ 2 := by
    rw [show (fun w ↦ ex13Alpha 0 q w t) = fun w ↦ -(w 0 * w 3 + w 1 * w 4) / w 2 from rfl,
      partialDeriv_div r (((coord_diffAt 0 v_m).fun_mul (coord_diffAt 3 v_m)).fun_add
        ((coord_diffAt 1 v_m).fun_mul (coord_diffAt 4 v_m))).fun_neg (coord_diffAt 2 v_m) hv2,
      partialDeriv_neg, partialDeriv_add r ((coord_diffAt 0 _).fun_mul (coord_diffAt 3 _))
        ((coord_diffAt 1 _).fun_mul (coord_diffAt 4 _)),
      partialDeriv_mul_coord, partialDeriv_mul_coord, partialDeriv_coord]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> [rw [hpd 0]; rw [hpd 1]; rw [hpd 2]; rw [hpd 3]; rw [hpd 4]] <;>
    (simp only [ex13Alpha_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]; field_simp [hv2]; ring)

/-- Repaired Voronec equations of motion for two particles with perpendicular velocities,
fixing the force indices on the second through fifth equations and the sign of the third
equation. -/
theorem ex13_equationsOfMotion (M₁ M₂ : ℝ) (q : ℝ → Fin (5 + 1) → ℝ) (F Φ : ℝ → Fin 6 → ℝ)
    (t : ℝ) (hv2 : deriv q t 2 ≠ 0)
    (hq : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ q τ)
    (hdq : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ (deriv q) τ)
    (hconstr : ∀ᶠ τ in 𝓝 t, explicitConstraint ex13Alpha 0 (q τ) (deriv q τ) τ = 0)
    (hnewton : SatisfiesNewton (ex13Mass M₁ M₂) q F Φ t)
    (hideal : ∀ w : Fin 5 → ℝ, dotProduct (Φ t)
      (nncVirtualDisp (fun q' _ ↦ q') ex13Alpha (q t) (projFirst 5 1 (deriv q t)) t w) = 0) :
    let v₀ := deriv q t 0; let v₁ := deriv q t 1; let v₂ := deriv q t 2
    let v₃ := deriv q t 3; let v₄ := deriv q t 4
    let a := fun i : Fin 5 ↦ deriv (fun τ ↦ deriv q τ (Fin.castAdd 1 i)) t
    let α₁ := ex13Alpha 0 (q t) (projFirst 5 1 (deriv q t)) t
    let dα₁ := deriv (fun τ ↦ ex13Alpha 0 (q τ) (projFirst 5 1 (deriv q τ)) τ) t
    M₁ * a 0 - M₂ * (v₃ / v₂) * dα₁ = F t 0 - (v₃ / v₂) * F t 5 ∧
    M₁ * a 1 - M₂ * (v₄ / v₂) * dα₁ = F t 1 - (v₄ / v₂) * F t 5 ∧
    M₁ * a 2 - M₂ * (α₁ / v₂) * dα₁ = F t 2 - (α₁ / v₂) * F t 5 ∧
    M₂ * a 3 - M₂ * (v₀ / v₂) * dα₁ = F t 3 - (v₀ / v₂) * F t 5 ∧
    M₂ * a 4 - M₂ * (v₁ / v₂) * dα₁ = F t 4 - (v₁ / v₂) * F t 5 := by
  have hv2' : projFirst 5 1 (deriv q t) 2 ≠ 0 := by simpa [projFirst_apply] using hv2
  have hα (ν : Fin 1) : ContDiffAt ℝ 2 (fun p : (Fin 6 → ℝ) × (Fin 5 → ℝ) × ℝ ↦
      ex13Alpha ν p.1 p.2.1 p.2.2) (q t, projFirst 5 1 (deriv q t), t) := by
    obtain rfl := Subsingleton.elim ν 0
    exact ((((contDiffAt_proj2_coord 0 _).mul (contDiffAt_proj2_coord 3 _)).add
      ((contDiffAt_proj2_coord 1 _).mul (contDiffAt_proj2_coord 4 _))).neg).div
      (contDiffAt_proj2_coord 2 _) hv2'
  have hv := fun r : Fin 5 ↦ diagQuad_voronecEquations_of_newton (ex13Mass M₁ M₂)
    (fun q' _ ↦ q') (ex13Mass M₁ M₂) ex13Alpha q F Φ t (contDiffAt_id_coords (q t) t) hα
    (lagrangianKineticEnergy_id_eq_diagQuadKineticEnergy _) (fun _ _ ↦ rfl) hq hdq
    (hconstr.mono fun τ hτ ν ↦ Subsingleton.elim ν 0 ▸ hτ) hnewton hideal r
  rcases ex13_alpha_partials (q t) (v_m := projFirst 5 1 (deriv q t)) t hv2' with
    ⟨hp0, hp1, hp2, hp3, hp4⟩
  simp only [projFirst_apply, Fin.reduceCastAdd] at hp0 hp1 hp2 hp3 hp4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> [have h := hv 0; have h := hv 1; have h := hv 2;
      have h := hv 3; have h := hv 4] <;>
    (simp only [Fin.sum_univ_one, generalizedForce_id, hp0, hp1, hp2, hp3, hp4, ex13Mass_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceCastAdd,
        Fin.reduceNatAdd] at h ⊢; linear_combination h)

end Example13

/-! ### Nonholonomic pendulum via Cartesian acceleration equations -/

section Example14

/-- Numerator `N(q, v_m)` in `\alpha_1 = (N / D) \dot{q}_3` for the nonholonomic pendulum. -/
def nonolPendN (a b : ℝ) (q : Fin 4 → ℝ) (v_m : Fin 3 → ℝ) : ℝ :=
  b * (q 0 - q 2) * v_m 0 + (b * q 1 + a * q 2) * v_m 1
theorem nonolPendN_def (a b : ℝ) :
    nonolPendN a b = fun q v_m ↦ b * (q 0 - q 2) * v_m 0 + (b * q 1 + a * q 2) * v_m 1 := by rfl
@[simp] theorem nonolPendN_apply (a b : ℝ) (q : Fin 4 → ℝ) (v_m : Fin 3 → ℝ) :
    nonolPendN a b q v_m = b * (q 0 - q 2) * v_m 0 + (b * q 1 + a * q 2) * v_m 1 := by rfl

/-- Denominator `D(q, v_m)` in `\alpha_1 = (N / D) \dot{q}_3` for the nonholonomic pendulum. -/
def nonolPendD (a b : ℝ) (q : Fin 4 → ℝ) (v_m : Fin 3 → ℝ) : ℝ :=
  (a * q 0 + b * q 3) * v_m 0 + a * (q 1 - q 3) * v_m 1
theorem nonolPendD_def (a b : ℝ) :
    nonolPendD a b = fun q v_m ↦ (a * q 0 + b * q 3) * v_m 0 + a * (q 1 - q 3) * v_m 1 := by rfl
@[simp] theorem nonolPendD_apply (a b : ℝ) (q : Fin 4 → ℝ) (v_m : Fin 3 → ℝ) :
    nonolPendD a b q v_m = (a * q 0 + b * q 3) * v_m 0 + a * (q 1 - q 3) * v_m 1 := by rfl

/-- Determinant factor `P(q) = (a q_0 + b q_1)(a q_2 + b q_3)` for the nonholonomic pendulum. -/
def nonolPendP (a b : ℝ) (q : Fin 4 → ℝ) : ℝ := (a * q 0 + b * q 1) * (a * q 2 + b * q 3)
theorem nonolPendP_def (a b : ℝ) :
    nonolPendP a b = fun q ↦ (a * q 0 + b * q 1) * (a * q 2 + b * q 3) := by rfl
@[simp] theorem nonolPendP_apply (a b : ℝ) (q : Fin 4 → ℝ) :
    nonolPendP a b q = (a * q 0 + b * q 1) * (a * q 2 + b * q 3) := by rfl

/-- Repaired auxiliary acceleration term `\Psi` for the nonholonomic pendulum. -/
noncomputable def ex14Psi (a b M₄ : ℝ) (q : Fin 4 → ℝ) (v_m a_m : Fin 3 → ℝ) : ℝ :=
  let N := nonolPendN a b q v_m; let D := nonolPendD a b q v_m; let P := nonolPendP a b q
  M₄ * (P / D ^ 4) * (P * v_m 2 * (v_m 1 * a_m 0 - v_m 0 * a_m 1) - N * D * a_m 2 -
    v_m 2 * (b * v_m 0 - a * v_m 1) *
      ((a * q 2 + b * q 3) * (v_m 0 ^ 2 + v_m 1 ^ 2) - v_m 2 * (D + N ^ 2 / D)))
theorem ex14Psi_def (a b M₄ : ℝ) : ex14Psi a b M₄ = fun q v_m a_m ↦
    let N := nonolPendN a b q v_m; let D := nonolPendD a b q v_m; let P := nonolPendP a b q
    M₄ * (P / D ^ 4) * (P * v_m 2 * (v_m 1 * a_m 0 - v_m 0 * a_m 1) - N * D * a_m 2 -
      v_m 2 * (b * v_m 0 - a * v_m 1) *
        ((a * q 2 + b * q 3) * (v_m 0 ^ 2 + v_m 1 ^ 2) - v_m 2 * (D + N ^ 2 / D))) := by rfl
@[simp] theorem ex14Psi_apply (a b M₄ : ℝ) (q : Fin 4 → ℝ) (v_m a_m : Fin 3 → ℝ) :
    ex14Psi a b M₄ q v_m a_m =
      let N := nonolPendN a b q v_m; let D := nonolPendD a b q v_m; let P := nonolPendP a b q
      M₄ * (P / D ^ 4) * (P * v_m 2 * (v_m 1 * a_m 0 - v_m 0 * a_m 1) - N * D * a_m 2 -
        v_m 2 * (b * v_m 0 - a * v_m 1) *
          ((a * q 2 + b * q 3) * (v_m 0 ^ 2 + v_m 1 ^ 2) - v_m 2 * (D + N ^ 2 / D))) := by rfl

/-- Velocity partial derivatives of `nonolPendAlpha a b` when `nonolPendD a b q v_m ≠ 0`. -/
theorem ex14_alpha_partials (a b : ℝ) (q : Fin 4 → ℝ) (v_m : Fin 3 → ℝ) (t : ℝ)
    (hD : nonolPendD a b q v_m ≠ 0) :
    let N := nonolPendN a b q v_m; let D := nonolPendD a b q v_m; let P := nonolPendP a b q
    partialDeriv 0 (fun w ↦ nonolPendAlpha a b 0 q w t) v_m = -v_m 1 * v_m 2 * (P / D ^ 2) ∧
    partialDeriv 1 (fun w ↦ nonolPendAlpha a b 0 q w t) v_m = v_m 0 * v_m 2 * (P / D ^ 2) ∧
    partialDeriv 2 (fun w ↦ nonolPendAlpha a b 0 q w t) v_m = N / D := by
  have hNeq := funext (nonolPendN_apply a b q); have hDeq := funext (nonolPendD_apply a b q)
  have hfn : DifferentiableAt ℝ (nonolPendN a b q) v_m :=
    hNeq ▸ ((coord_diffAt 0 v_m).const_mul _).fun_add ((coord_diffAt 1 v_m).const_mul _)
  have hfd : DifferentiableAt ℝ (nonolPendD a b q) v_m :=
    hDeq ▸ ((coord_diffAt 0 v_m).const_mul _).fun_add ((coord_diffAt 1 v_m).const_mul _)
  have hpn i : partialDeriv i (nonolPendN a b q) v_m = (if i = 0 then b * (q 0 - q 2) else 0) +
    (if i = 1 then b * q 1 + a * q 2 else 0) := by rw [hNeq, partialDeriv_lin2]
  have hpd i : partialDeriv i (nonolPendD a b q) v_m = (if i = 0 then a * q 0 + b * q 3 else 0) +
    (if i = 1 then a * (q 1 - q 3) else 0) := by rw [hDeq, partialDeriv_lin2]
  refine ⟨?_, ?_, ?_⟩ <;> (
    rw [show (fun w ↦ nonolPendAlpha a b 0 q w t) = fun w ↦ (nonolPendN a b q w /
      nonolPendD a b q w) * w 2 from funext fun _ ↦ nonolPendAlpha_apply ..,
      partialDeriv_mul _ (fun_div_diffAt hfn hfd hD) (coord_diffAt 2 v_m),
      partialDeriv_div _ hfn hfd hD, partialDeriv_coord, hpn, hpd]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    field_simp [hD]
    first | ring1 | (simp only [nonolPendP_apply, nonolPendN_apply, nonolPendD_apply]; ring1))

private lemma ex14_alpha_q_partials (a b : ℝ) (q : Fin 4 → ℝ) (v_m : Fin 3 → ℝ) (t : ℝ)
    (hD : nonolPendD a b q v_m ≠ 0) :
    let N := nonolPendN a b q v_m; let D := nonolPendD a b q v_m
    partialDeriv 0 (fun q' ↦ nonolPendAlpha a b 0 q' v_m t) q =
      v_m 0 * v_m 2 * (a * q 2 + b * q 3) * (b * v_m 0 - a * v_m 1) / D ^ 2 ∧
    partialDeriv 1 (fun q' ↦ nonolPendAlpha a b 0 q' v_m t) q =
      v_m 1 * v_m 2 * (a * q 2 + b * q 3) * (b * v_m 0 - a * v_m 1) / D ^ 2 ∧
    partialDeriv 2 (fun q' ↦ nonolPendAlpha a b 0 q' v_m t) q =
      -v_m 2 * (b * v_m 0 - a * v_m 1) / D ∧
    partialDeriv 3 (fun q' ↦ nonolPendAlpha a b 0 q' v_m t) q =
      -N * v_m 2 * (b * v_m 0 - a * v_m 1) / D ^ 2 := by
  have hNeq : (fun q' ↦ nonolPendN a b q' v_m) = fun q' ↦ b * v_m 0 * q' 0 + b * v_m 1 * q' 1 +
      (a * v_m 1 - b * v_m 0) * q' 2 := funext fun _ ↦ by simp only [nonolPendN_apply]; ring
  have hDeq : (fun q' ↦ nonolPendD a b q' v_m) = fun q' ↦ a * v_m 0 * q' 0 + a * v_m 1 * q' 1 +
      (b * v_m 0 - a * v_m 1) * q' 3 := funext fun _ ↦ by simp only [nonolPendD_apply]; ring
  have hfn : DifferentiableAt ℝ (fun q' ↦ nonolPendN a b q' v_m) q := hNeq ▸
    (((coord_diffAt 0 q).const_mul _).fun_add ((coord_diffAt 1 q).const_mul _)).fun_add
      ((coord_diffAt 2 q).const_mul _)
  have hfd : DifferentiableAt ℝ (fun q' ↦ nonolPendD a b q' v_m) q := hDeq ▸
    (((coord_diffAt 0 q).const_mul _).fun_add ((coord_diffAt 1 q).const_mul _)).fun_add
      ((coord_diffAt 3 q).const_mul _)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (
    rw [show (fun q' ↦ nonolPendAlpha a b 0 q' v_m t) = fun q' ↦ v_m 2 *
        (nonolPendN a b q' v_m / nonolPendD a b q' v_m) from funext fun _ ↦
        (nonolPendAlpha_apply ..).trans (mul_comm _ _), partialDeriv_const_mul,
      partialDeriv_div _ hfn hfd hD, hNeq, hDeq, partialDeriv_lin3, partialDeriv_lin3]
    field_simp [hD]
    simp only [nonolPendN_apply, nonolPendD_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    ring)

/-- Acceleration-vector equations of motion for the nonholonomic pendulum using the repaired
expression `ex14Psi`. -/
theorem ex14_equationsOfMotion (a b : ℝ) (M : Fin 4 → ℝ) (q : ℝ → Fin (3 + 1) → ℝ)
    (F Φ : ℝ → Fin 4 → ℝ) (t : ℝ)
    (hD : nonolPendD a b (q t) (projFirst 3 1 (deriv q t)) ≠ 0)
    (hP : nonolPendP a b (q t) ≠ 0)
    (hq : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ q τ) (hdq : DifferentiableAt ℝ (deriv q) t)
    (hconstr : ∀ᶠ τ in 𝓝 t, explicitConstraint (nonolPendAlpha a b) 0 (q τ) (deriv q τ) τ = 0)
    (hnewton : SatisfiesNewton M q F Φ t)
    (hideal : ∀ w : Fin 3 → ℝ, dotProduct (Φ t) (nncVirtualDisp (fun q' _ ↦ q')
      (nonolPendAlpha a b) (q t) (projFirst 3 1 (deriv q t)) t w) = 0) :
    let v_m := projFirst 3 1 (deriv q t)
    let a_m := fun j : Fin 3 ↦ deriv (fun τ ↦ deriv q τ (Fin.castAdd 1 j)) t
    let N := nonolPendN a b (q t) v_m; let D := nonolPendD a b (q t) v_m
    let P := nonolPendP a b (q t); let Ψ := ex14Psi a b (M 3) (q t) v_m a_m
    M 0 * a_m 0 + v_m 1 * v_m 2 * (Ψ + (P / D ^ 2) * F t 3) = F t 0 ∧
    M 1 * a_m 1 - v_m 0 * v_m 2 * (Ψ + (P / D ^ 2) * F t 3) = F t 1 ∧
    M 2 * a_m 2 - (N * D / P) * (Ψ + (P / D ^ 2) * F t 3) = F t 2 := by
  intro v_m a_m N D P Ψ
  have hα (ν : Fin 1) : DifferentiableAt ℝ (fun u : (Fin 4 → ℝ) × (Fin 3 → ℝ) × ℝ ↦
      nonolPendAlpha a b ν u.1 u.2.1 u.2.2) (q t, v_m, t) := by
    obtain rfl := Subsingleton.elim ν 0
    let f (i : Fin 4) := (differentiableAt_pi.mp differentiableAt_fst i :
      DifferentiableAt ℝ (fun u : (Fin 4 → ℝ) × (Fin 3 → ℝ) × ℝ ↦ u.1 i) (q t, v_m, t))
    let s (j : Fin 3) := (contDiffAt_proj2_coord j (q t, v_m, t)).differentiableAt (by norm_num)
    exact ((fun_div_diffAt (((((f 0).fun_sub (f 2)).const_mul b).fun_mul (s 0)).fun_add
      ((((f 1).const_mul b).fun_add ((f 2).const_mul a)).fun_mul (s 1))) (((((f 0).const_mul
      a).fun_add ((f 3).const_mul b)).fun_mul (s 0)).fun_add ((((f 1).fun_sub (f 3)).const_mul
      a).fun_mul (s 1))) hD).fun_mul (s 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ nonolPendAlpha_apply ..)
  have heq (r : Fin 3) := accelVoronecEquations_of_newton M (fun q' _ ↦ q') (nonolPendAlpha a b)
    q F Φ t (fun i ↦ (contDiffAt_id_coords (q t) t i).of_le (by norm_num)) hα hq hdq
    (hconstr.mono fun τ hτ ν ↦ Subsingleton.elim ν 0 ▸ hτ) hnewton hideal r
  rcases ex14_alpha_partials a b (q t) v_m t hD with ⟨hv0, hv1, hv2⟩
  rcases ex14_alpha_q_partials a b (q t) v_m t hD with ⟨hq0, hq1, hq2, hq3⟩
  have hα_val : nonolPendAlpha a b 0 (q t) v_m t = (N / D) * v_m 2 := nonolPendAlpha_apply ..
  have hG (r : Fin 3) := accelCoeffG_cartesian_scleronomic M (nonolPendAlpha a b) (q t)
    (projFirst 3 1 (deriv q t)) t r fun _ ↦ by simp only [nonolPendAlpha_apply, deriv_const]
  dsimp only [v_m] at hv0 hv1 hv2 hq0 hq1 hq2 hq3 hα_val
  refine ⟨?_, ?_, ?_⟩ <;> [have h := heq 0; have h := heq 1; have h := heq 2] <;>
    (simp only [Fin.sum_univ_one, Fin.sum_univ_three, accelCoeffD_cartesian, zero_mul, add_zero,
       Finset.sum_const_zero, Finset.sum_add_distrib, generalizedForce_id] at h
     rw [accelCoeffC_cartesian_diag, accelCoeffC_cartesian_offDiag _ _ _ _ _ (by decide),
       accelCoeffC_cartesian_offDiag _ _ _ _ _ (by decide)] at h
     simp only [accelCoeffE_cartesian, hG, hα_val, Fin.sum_univ_one, Fin.reduceCastAdd,
       Fin.reduceNatAdd, hv0, hv1, hv2, hq0, hq1, hq2, hq3] at h
     dsimp only [Ψ, N, D, P] at h ⊢; rw [ex14Psi_apply]; dsimp only [v_m, a_m] at h ⊢
     simp only [Fin.reduceCastAdd] at h ⊢; change _ = _ at h; field_simp [hD, hP] at h ⊢
     linear_combination h)

end Example14

/-! ### Constant-speed particle comparison (acceleration vs. Voronec equations) -/

section Example15

private lemma constSpeed_const_open (C : ℝ) {w₀ : Fin 2 → ℝ}
    (hw₀ : 0 < C ^ 2 - (w₀ 0 ^ 2 + w₀ 1 ^ 2)) :
    ∀ᶠ w : Fin 2 → ℝ in 𝓝 w₀, 0 < C ^ 2 - (w 0 ^ 2 + w 1 ^ 2) :=
  (isOpen_Ioi.preimage (continuous_const.sub (((continuous_apply 0).pow 2).add
    ((continuous_apply 1).pow 2)))).mem_nhds hw₀

/-- Cartesian acceleration-matrix coefficients `C_r^j` for a constant-speed particle `|v| = C`,
repairing the spurious `M` factor in the numerator of `C_i^i`. -/
theorem ex15_cartesianCoeffC (M C s : ℝ) (hs : s ^ 2 = 1) (q : Fin 3 → ℝ)
    (v_m : Fin 2 → ℝ) (t : ℝ) (hR : 0 < C ^ 2 - (v_m 0 ^ 2 + v_m 1 ^ 2)) :
    let α := constSpeedAlpha s (fun _ ↦ C); let R := C ^ 2 - (v_m 0 ^ 2 + v_m 1 ^ 2)
    (∀ i : Fin 2, accelCoeffC (fun _ ↦ M) (fun q' _ ↦ q') α q v_m t i i =
      M * (1 + v_m i ^ 2 / R)) ∧
    accelCoeffC (fun _ ↦ M) (fun q' _ ↦ q') α q v_m t 0 1 = M * (v_m 0 * v_m 1) / R ∧
    accelCoeffC (fun _ ↦ M) (fun q' _ ↦ q') α q v_m t 1 0 = M * (v_m 0 * v_m 1) / R := by
  intro α R; have hsq := Real.sq_sqrt hR.le
  have hpd := constSpeedAlpha_partialDeriv s (fun _ ↦ C) q v_m t hR
  have hoff (i j : Fin 2) (hne : i ≠ j) : accelCoeffC (fun _ ↦ M) (fun q' _ ↦ q') α q v_m t i j =
      M * (v_m i * v_m j) / R := by rw [accelCoeffC_cartesian_offDiag _ _ _ _ _ hne,
    Fin.sum_univ_one, hpd i, hpd j, show M * (-s * v_m i / Real.sqrt R) * (-s * v_m j /
      Real.sqrt R) = s ^ 2 * (M * (v_m i * v_m j)) / Real.sqrt R ^ 2 from by ring, hsq, hs, one_mul]
  refine ⟨fun i ↦ ?_, hoff 0 1 (by decide), by rw [hoff 1 0 (by decide)]; ring⟩
  rw [accelCoeffC_cartesian_diag, Fin.sum_univ_one, hpd i, div_pow, show (-s * v_m i) ^ 2 =
    s ^ 2 * v_m i ^ 2 from by ring, hsq, hs, one_mul]; ring

/-- Constant-speed equations of motion derived from the acceleration-vector
equations, repairing the force index `\mathcal{F}^{(q_2)}` in the second equation. -/
theorem ex15_equationsOfMotion_via_accel (M C s : ℝ) (hs : s ^ 2 = 1)
    (q : ℝ → Fin (2 + 1) → ℝ) (F Φ : ℝ → Fin 3 → ℝ) (t : ℝ)
    (hR : 0 < C ^ 2 - (deriv q t 0 ^ 2 + deriv q t 1 ^ 2))
    (hq : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ q τ) (hdq : DifferentiableAt ℝ (deriv q) t)
    (hconstr : ∀ᶠ τ in 𝓝 t,
      explicitConstraint (constSpeedAlpha s (fun _ ↦ C)) 0 (q τ) (deriv q τ) τ = 0)
    (hnewton : SatisfiesNewton (fun _ : Fin 3 ↦ M) q F Φ t)
    (hideal : ∀ w : Fin 2 → ℝ, dotProduct (Φ t) (nncVirtualDisp (fun q' _ ↦ q')
      (constSpeedAlpha s (fun _ ↦ C)) (q t) (projFirst 2 1 (deriv q t)) t w) = 0) :
    let v₀ := deriv q t 0; let v₁ := deriv q t 1
    let a₀ := deriv (fun τ ↦ deriv q τ 0) t; let a₁ := deriv (fun τ ↦ deriv q τ 1) t
    let R := C ^ 2 - (v₀ ^ 2 + v₁ ^ 2)
    M * ((C ^ 2 - v₁ ^ 2) / R) * a₀ + M * ((v₀ * v₁) / R) * a₁ =
      F t 0 - s * F t 2 * (v₀ / Real.sqrt R) ∧
    M * ((v₀ * v₁) / R) * a₀ + M * ((C ^ 2 - v₀ ^ 2) / R) * a₁ =
      F t 1 - s * F t 2 * (v₁ / Real.sqrt R) := by
  intro v₀ v₁ a₀ a₁ R
  have hR' : 0 < C ^ 2 - (projFirst 2 1 (deriv q t) 0 ^ 2 +
      projFirst 2 1 (deriv q t) 1 ^ 2) := by simpa [projFirst_apply] using hR
  have heq (r : Fin 2) := accelVoronecEquations_of_newton (fun _ ↦ M) (fun q' _ ↦ q')
    (constSpeedAlpha s (fun _ ↦ C)) q F Φ t (fun i ↦ (contDiffAt_id_coords (q t) t i).of_le
      (by norm_num)) (fun ν ↦ (constSpeedAlpha_contDiffAt s (fun _ ↦ C) contDiffAt_const hR' ν
      ).differentiableAt (by norm_num)) hq hdq (hconstr.mono fun τ hτ ν ↦
      Subsingleton.elim ν 0 ▸ hτ) hnewton hideal r
  rcases ex15_cartesianCoeffC M C s hs (q t) (projFirst 2 1 (deriv q t)) t hR' with
    ⟨hCii, hC01, hC10⟩
  have hpd := constSpeedAlpha_partialDeriv s (fun _ ↦ C) (q t) (projFirst 2 1 (deriv q t)) t hR'
  have hqc (k : Fin 3) : partialDeriv k (fun q' ↦ constSpeedAlpha s (fun _ ↦ C) 0 q'
      (projFirst 2 1 (deriv q t)) t) (q t) = 0 := by rw [show (fun q' ↦ constSpeedAlpha s
      (fun _ ↦ C) 0 q' (projFirst 2 1 (deriv q t)) t) = fun _ ↦ constSpeedAlpha s (fun _ ↦ C) 0
      (q t) (projFirst 2 1 (deriv q t)) t from funext fun _ ↦ by simp only [constSpeedAlpha_apply],
    partialDeriv_const]
  have hG (r : Fin 2) := accelCoeffG_cartesian_scleronomic (fun _ ↦ M)
    (constSpeedAlpha s (fun _ ↦ C)) (q t) (projFirst 2 1 (deriv q t)) t r
    fun _ ↦ by simp only [constSpeedAlpha_apply, deriv_const]
  constructor <;> [have h := heq 0; have h := heq 1] <;>
    (simp only [Fin.sum_univ_two, Fin.sum_univ_one, accelCoeffD_cartesian, accelCoeffE_cartesian,
       hG, hqc, zero_mul, mul_zero, add_zero, Finset.sum_const_zero, generalizedForce_id, hCii,
       hC01, hC10, hpd, projFirst_apply, Fin.reduceCastAdd, Fin.reduceNatAdd] at h
     dsimp only [v₀, v₁, a₀, a₁, R] at h ⊢; change _ = _ at h
     field_simp [hR.ne'] at h ⊢; linear_combination h)

/-- For constant speed `C`, the restricted kinetic energy degenerates to the constant
`\frac{1}{2} M C^2` whenever `v_m 0 ^ 2 + v_m 1 ^ 2 ≤ C ^ 2`. -/
theorem ex15_restrictedKineticEnergy_eq (M C s : ℝ) (hs : s ^ 2 = 1) (q : Fin 3 → ℝ)
    (v_m : Fin 2 → ℝ) (t : ℝ) (hle : v_m 0 ^ 2 + v_m 1 ^ 2 ≤ C ^ 2) :
    restrictedFn (lagrangianKineticEnergy (fun _ : Fin 3 ↦ M) (fun q' _ ↦ q'))
      (constSpeedAlpha s (fun _ ↦ C)) q v_m t = (1 / 2 : ℝ) * M * C ^ 2 := by
  rw [lagrangianKineticEnergy_id_fun, restrictedFn_diagQuadKineticEnergy, Fin.sum_univ_two,
    Fin.sum_univ_one, constSpeedAlpha_apply, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hle), show s ^ 2
      * (C ^ 2 - (v_m 0 ^ 2 + v_m 1 ^ 2)) = C ^ 2 - (v_m 0 ^ 2 + v_m 1 ^ 2) by rw [hs, one_mul]]
  ring

/-- Reduction of `voronecLHS` for the constant-speed system: because `T^* = \frac{1}{2} M C^2`
is locally constant around the constrained trajectory, `voronecLHS` reduces to
`-B_r^1 (M \alpha_1)` and equals the second-derivative expression in `\dot{q}_3`. -/
theorem ex15_voronecLHS_eq (M C s : ℝ) (hs : s ^ 2 = 1) (q : ℝ → Fin (2 + 1) → ℝ) (t : ℝ)
    (hR : 0 < C ^ 2 - (deriv q t 0 ^ 2 + deriv q t 1 ^ 2)) (hdq : DifferentiableAt ℝ (deriv q) t)
    (hconstr : explicitConstraint (constSpeedAlpha s (fun _ ↦ C)) 0 (q t) (deriv q t) t = 0)
    (r : Fin 2) :
    let T := lagrangianKineticEnergy (fun _ : Fin 3 ↦ M) (fun q' _ ↦ q')
    let α := constSpeedAlpha s (fun _ ↦ C); let v_m := projFirst 2 1 (deriv q t)
    let a₀ := deriv (fun τ ↦ deriv q τ 0) t; let a₁ := deriv (fun τ ↦ deriv q τ 1) t
    voronecLHS T α r q t = -voronecCoeff α 0 r q t * (M * α 0 (q t) v_m t) ∧
    voronecLHS T α r q t =
      -M * (partialDeriv 0 (fun w ↦ partialDeriv r (fun u ↦ α 0 (q t) u t) w) v_m * a₀ +
        partialDeriv 1 (fun w ↦ partialDeriv r (fun u ↦ α 0 (q t) u t) w) v_m * a₁) *
        α 0 (q t) v_m t := by
  intro T α v_m a₀ a₁
  have hR' : 0 < C ^ 2 - (v_m 0 ^ 2 + v_m 1 ^ 2) := by simpa [v_m, projFirst_apply] using hR
  have hvm_d : DifferentiableAt ℝ (fun τ ↦ projFirst 2 1 (deriv q τ)) t :=
    differentiableAt_pi.mpr fun i ↦ by
      simpa [projFirst_apply] using differentiableAt_pi.mp hdq (Fin.castAdd 1 i)
  have hpd_zero : (fun τ ↦ partialDeriv r (fun w ↦ restrictedFn T α (q τ) w τ)
      (projFirst 2 1 (deriv q τ))) =ᶠ[𝓝 t] fun _ ↦ 0 :=
    (hvm_d.continuousAt.eventually (constSpeed_const_open C hR')).mono fun τ hτ ↦ by
      have hev : (fun w ↦ restrictedFn T α (q τ) w τ) =ᶠ[𝓝 (projFirst 2 1 (deriv q τ))]
          fun _ ↦ (1 / 2 : ℝ) * M * C ^ 2 := (constSpeed_const_open C hτ).mono fun w hw ↦
        ex15_restrictedKineticEnergy_eq M C s hs (q τ) w τ (sub_pos.mp hw).le
      dsimp only; rw [partialDeriv_apply, hev.fderiv_eq, fderiv_const_apply, zero_apply]
  have hpart1 : voronecLHS T α r q t = -voronecCoeff α 0 r q t * (M * α 0 (q t) v_m t) := by
    rw [voronecLHS_apply, hpd_zero.deriv_eq, deriv_const, show (fun q' ↦ restrictedFn T α q' v_m t)
        = fun _ ↦ (1 / 2 : ℝ) * M * C ^ 2 from funext fun q' ↦
        ex15_restrictedKineticEnergy_eq M C s hs q' _ t (sub_pos.mp hR').le, partialDeriv_const,
      Fin.sum_univ_one, Fin.sum_univ_one, partialDeriv_const, show velPartial (Fin.natAdd 2 0) T
        (q t) (deriv q t) t = M * α 0 (q t) v_m t by dsimp only [T]; rw [
        lagrangianKineticEnergy_id_fun, velPartial_diagQuadKineticEnergy, show deriv q t (Fin.natAdd
          2 0) = α 0 (q t) v_m t from sub_eq_zero.mp (explicitConstraint_apply α 0 (q t) (deriv q t)
          t ▸ hconstr)]]; ring
  let g : (Fin 2 → ℝ) → ℝ := fun w ↦ partialDeriv r (fun u ↦ α 0 (q t) u t) w
  have hg_diff : DifferentiableAt ℝ g v_m := (fun_div_diffAt ((coord_diffAt r v_m).const_mul (-s))
    (((differentiableAt_const (C ^ 2)).fun_sub ((coord_sq_diffAt 0 v_m).fun_add
      (coord_sq_diffAt 1 v_m))).sqrt hR'.ne') (Real.sqrt_ne_zero'.mpr hR')).congr_of_eventuallyEq
    ((constSpeed_const_open C hR').mono fun w hw ↦ constSpeedAlpha_partialDeriv s _ (q t) w t hw r)
  have hdecomp : deriv (fun τ ↦ projFirst 2 1 (deriv q τ)) t = a₀ • Pi.single 0 (1 : ℝ) +
      a₁ • Pi.single 1 (1 : ℝ) := by ext i; fin_cases i <;> simp [a₀, a₁, ← deriv_coord_apply hvm_d]
  refine ⟨hpart1, ?_⟩
  rw [hpart1, voronecCoeff_velOnly_eq α 0 r q t (fun _ ↦ by simp only [α, constSpeedAlpha_apply]),
    show (fun τ ↦ partialDeriv r (fun w ↦ α 0 (q τ) w τ) (projFirst 2 1 (deriv q τ))) = g ∘
      fun τ ↦ projFirst 2 1 (deriv q τ) from
      funext fun τ ↦ by dsimp only [g, α]; simp only [constSpeedAlpha_apply]; rfl,
    (hg_diff.hasFDerivAt.comp_hasDerivAt t hvm_d.hasDerivAt).deriv,
    hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← partialDeriv_apply,
    ← partialDeriv_apply]; dsimp only [g]; ring

/-- Second derivation of `\label{velcost}` directly from `voronecEquations_of_newton` and
`ex15_voronecLHS_eq`, calculating the second velocity partials of `\alpha_1` explicitly. -/
theorem ex15_equationsOfMotion_via_voronec (M C s : ℝ) (hs : s ^ 2 = 1)
    (q : ℝ → Fin (2 + 1) → ℝ) (F Φ : ℝ → Fin 3 → ℝ) (t : ℝ)
    (hR : 0 < C ^ 2 - (deriv q t 0 ^ 2 + deriv q t 1 ^ 2))
    (hq : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ q τ)
    (hdq : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ (deriv q) τ)
    (hconstr : ∀ᶠ τ in 𝓝 t,
      explicitConstraint (constSpeedAlpha s (fun _ ↦ C)) 0 (q τ) (deriv q τ) τ = 0)
    (hnewton : SatisfiesNewton (fun _ : Fin 3 ↦ M) q F Φ t)
    (hideal : ∀ w : Fin 2 → ℝ, dotProduct (Φ t) (nncVirtualDisp (fun q' _ ↦ q')
      (constSpeedAlpha s (fun _ ↦ C)) (q t) (projFirst 2 1 (deriv q t)) t w) = 0) :
    let v₀ := deriv q t 0; let v₁ := deriv q t 1
    let a₀ := deriv (fun τ ↦ deriv q τ 0) t; let a₁ := deriv (fun τ ↦ deriv q τ 1) t
    let R := C ^ 2 - (v₀ ^ 2 + v₁ ^ 2)
    M * ((C ^ 2 - v₁ ^ 2) / R) * a₀ + M * ((v₀ * v₁) / R) * a₁ =
      F t 0 - s * F t 2 * (v₀ / Real.sqrt R) ∧
    M * ((v₀ * v₁) / R) * a₀ + M * ((C ^ 2 - v₀ ^ 2) / R) * a₁ =
      F t 1 - s * F t 2 * (v₁ / Real.sqrt R) := by
  intro v₀ v₁ a₀ a₁ R; let v_m := projFirst 2 1 (deriv q t)
  have hR' : 0 < C ^ 2 - (v_m 0 ^ 2 + v_m 1 ^ 2) := by simpa [v_m, projFirst_apply] using hR
  have hv (r : Fin 2) := voronecEquations_of_newton (fun _ ↦ M) (fun q' _ ↦ q')
    (constSpeedAlpha s (fun _ ↦ C)) q F Φ t (contDiffAt_id_coords (q t) t)
    (constSpeedAlpha_contDiffAt s (fun _ ↦ C) contDiffAt_const hR') hq hdq
    (hconstr.mono fun τ hτ ν ↦ Subsingleton.elim ν 0 ▸ hτ) hnewton hideal r
  have hpd2 (r i : Fin 2) : partialDeriv i (fun w ↦ partialDeriv r (fun u ↦ constSpeedAlpha s
      (fun _ ↦ C) 0 (q t) u t) w) v_m =
      -s * ((if i = r then R else 0) + v_m r * v_m i) / (R * Real.sqrt R) := by
    have hev : (fun w ↦ partialDeriv r (fun u ↦ constSpeedAlpha s (fun _ ↦ C) 0 (q t) u t) w) =ᶠ[𝓝
        v_m] fun w ↦ -s * w r / Real.sqrt (C ^ 2 - (w 0 ^ 2 + w 1 ^ 2)) := (constSpeed_const_open
      C hR').mono fun w hw ↦ constSpeedAlpha_partialDeriv s (fun _ ↦ C) (q t) w t hw r
    have hg := (differentiableAt_const (C ^ 2)).fun_sub
      ((coord_sq_diffAt 0 v_m).fun_add (coord_sq_diffAt 1 v_m))
    rw [partialDeriv_apply, hev.fderiv_eq, ← partialDeriv_apply, partialDeriv_div_sqrt i
        ((coord_diffAt r v_m).const_mul (-s)) hg hR', partialDeriv_const_mul, partialDeriv_coord,
      partialDeriv_sub i (differentiableAt_const _) ((coord_sq_diffAt 0 v_m).fun_add
        (coord_sq_diffAt 1 v_m)), partialDeriv_const, zero_sub, partialDeriv_add i
        (coord_sq_diffAt 0 v_m) (coord_sq_diffAt 1 v_m), partialDeriv_sq_coord,
      partialDeriv_sq_coord]; fin_cases i <;> fin_cases r <;> simp [v_m, v₀, v₁, R] <;> ring
  have hpd1 := constSpeedAlpha_partialDeriv s (fun _ ↦ C) (q t) v_m t hR'
  have hLHS r := (ex15_voronecLHS_eq M C s hs q t hR hdq.self_of_nhds hconstr.self_of_nhds r).2
  constructor <;> [have h := hv 0; have h := hv 1] <;>
    (first | rw [hLHS 0, Fin.sum_univ_one, hpd2 0 0, hpd2 0 1, hpd1 0] at h
           | rw [hLHS 1, Fin.sum_univ_one, hpd2 1 0, hpd2 1 1, hpd1 1] at h) <;>
    (dsimp only [v_m, v₀, v₁, a₀, a₁, R] at h ⊢
     simp only [generalizedForce_id, constSpeedAlpha_apply, ↓reduceIte, Fin.reduceEq,
       projFirst_apply, Fin.reduceCastAdd, Fin.reduceNatAdd] at h
     field_simp [hR.ne', Real.sqrt_ne_zero'.mpr hR] at h ⊢; ring_nf at h ⊢
     rw [hs] at h; linear_combination h)

end Example15

end Papers.arxiv_2305_17136
