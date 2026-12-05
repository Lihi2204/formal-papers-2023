module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp L. Kinon, Peter Betsch,
   "Energy-consistent integration of mechanical systems based on Livens principle",
   arXiv:2312.02825 (v1), https://arxiv.org/abs/2312.02825v1, DOI:
   https://doi.org/10.1007/s11044-024-10001-9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.GonzalezDiscreteGradient
public import Mathlib.Topology.Algebra.Module.Equiv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Mechanical Lagrangians, Legendre Transformation, and Hamiltonian Dynamics

Formalizes Section 2 of Philipp L. Kinon and Peter Betsch,
*Energy-consistent integration of mechanical systems based on Livens principle*
(`arXiv:2312.02825v1`):

1. Kinetic energy `kineticEnergy`, mechanical Lagrangian `mechanicalLagrangian`
   (`L(q, v) = T(q, v) - V(q)` with `T(q, v) = (1 / 2) * ⟪v, M q v⟫`), and total energy
   `totalEnergy` (`E_tot(q, v) = T(q, v) + V(q)`).
2. Fiber derivative `fiberDerivative` (`p = D₂ L(q, v)`), Legendre transformation
   `legendreTransform`, and mechanical Hamiltonian `mechanicalHamiltonian`
   (`H(q, p) = (1 / 2) * ⟪p, M(q)⁻¹ p⟫ + V(q)`) when `M(q)` is invertible.
3. Canonical Hamiltonian equations `IsCanonicalHamiltonianSolution` and their specialized
   mechanical form `IsMechanicalHamiltonianSolution`, together with the configuration-gradient
   identity relating `D₁ ((1 / 2) * ⟪p, M(q)⁻¹ p⟫)` and `-D₁ ((1 / 2) * ⟪v, M(q) v⟫)` at
   `p = M(q) v`.

## Main declarations

- `Papers.arxiv_2312_02825.kineticEnergy`,
  `Papers.arxiv_2312_02825.mechanicalLagrangian`,
  `Papers.arxiv_2312_02825.totalEnergy`.
- `Papers.arxiv_2312_02825.fiberDerivative`,
  `Papers.arxiv_2312_02825.fiberDerivative_mechanicalLagrangian`,
  `Papers.arxiv_2312_02825.legendreTransform`,
  `Papers.arxiv_2312_02825.hamiltonianFromVelocity`,
  `Papers.arxiv_2312_02825.mechanicalHamiltonian`,
  `Papers.arxiv_2312_02825.mechanicalHamiltonian_eq_legendre`.
- `Papers.arxiv_2312_02825.IsCanonicalHamiltonianSolution`,
  `Papers.arxiv_2312_02825.IsMechanicalHamiltonianSolution`,
  `Papers.arxiv_2312_02825.isCanonicalHamiltonianSolution_mechanical_iff`,
  `Papers.arxiv_2312_02825.inner_rieszGrad_kineticEnergy_fst`,
  `Papers.arxiv_2312_02825.inner_rieszGrad_inv_kinetic_fst_eq_neg`.

## Source correspondence

- `main.tex` (`arXiv:2312.02825v1`, Section 2):
  - `\label{lagrangefunction}` (`main.tex:112-118`): `kineticEnergy`, `mechanicalLagrangian`.
  - `\label{total_energy}` (`main.tex:121`): `totalEnergy`.
  - `\label{legendre}` (`main.tex:125-134`): `fiberDerivative`, `legendreTransform`,
    `hamiltonianFromVelocity`.
  - `\label{hamiltonian}` (`main.tex:137`): `mechanicalHamiltonian`,
    `mechanicalHamiltonian_eq_legendre`.
  - `\label{canonical_Ham_EL}` (`main.tex:141-145`) and `\label{canonical_Ham_EL_2}`
    (`main.tex:149-153`): `IsCanonicalHamiltonianSolution`,
    `IsMechanicalHamiltonianSolution`, `isCanonicalHamiltonianSolution_mechanical_iff`,
    `inner_rieszGrad_inv_kinetic_fst_eq_neg`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace
open NumericalAnalysis
open PaperLib.NumericalAnalysis

namespace Papers.arxiv_2312_02825

local notation "rieszGrad" => gradient

private lemma inner_rieszGrad_left {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x y : E) :
    ⟪gradient f x, y⟫_ℝ = fderiv ℝ f x y := by
  change ⟪(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x), y⟫_ℝ = fderiv ℝ f x y
  rw [← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]

private lemma rieszGrad_add' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun u ↦ f u + g u) x = gradient f x + gradient g x := by
  change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun u ↦ f u + g u) x) =
    (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x) +
    (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ g x)
  have h : fderiv ℝ (fun u ↦ f u + g u) x = fderiv ℝ f x + fderiv ℝ g x :=
    (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  rw [h, map_add]

section MechanicalEnergy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Kinetic energy `T(q, v) = (1 / 2) * ⟪v, M q v⟫` of a mechanical system with configuration-
dependent mass operator `M : E → E →L[ℝ] E`. -/
noncomputable def kineticEnergy (M : E → E →L[ℝ] E) (q v : E) : ℝ :=
  (1 / 2 : ℝ) * ⟪v, M q v⟫_ℝ

lemma kineticEnergy_def (M : E → E →L[ℝ] E) (q v : E) :
    kineticEnergy M q v = (1 / 2 : ℝ) * ⟪v, M q v⟫_ℝ :=
  rfl

/-- Mechanical Lagrangian `L(q, v) = T(q, v) - V(q)`. -/
noncomputable def mechanicalLagrangian (M : E → E →L[ℝ] E) (V : E → ℝ) (q v : E) : ℝ :=
  kineticEnergy M q v - V q

lemma mechanicalLagrangian_def (M : E → E →L[ℝ] E) (V : E → ℝ) (q v : E) :
    mechanicalLagrangian M V q v = kineticEnergy M q v - V q :=
  rfl

/-- Total mechanical energy `E_tot(q, v) = T(q, v) + V(q)`. -/
noncomputable def totalEnergy (M : E → E →L[ℝ] E) (V : E → ℝ) (q v : E) : ℝ :=
  kineticEnergy M q v + V q

lemma totalEnergy_def (M : E → E →L[ℝ] E) (V : E → ℝ) (q v : E) :
    totalEnergy M V q v = kineticEnergy M q v + V q :=
  rfl

@[simp]
lemma kineticEnergy_zero_vel (M : E → E →L[ℝ] E) (q : E) :
    kineticEnergy M q 0 = 0 := by
  simp [kineticEnergy_def]

@[simp]
lemma mechanicalLagrangian_zero_vel (M : E → E →L[ℝ] E) (V : E → ℝ) (q : E) :
    mechanicalLagrangian M V q 0 = -V q := by
  simp [mechanicalLagrangian_def]

@[simp]
lemma totalEnergy_zero_vel (M : E → E →L[ℝ] E) (V : E → ℝ) (q : E) :
    totalEnergy M V q 0 = V q := by
  simp [totalEnergy_def]

lemma totalEnergy_sub_mechanicalLagrangian (M : E → E →L[ℝ] E) (V : E → ℝ) (q v : E) :
    totalEnergy M V q v - mechanicalLagrangian M V q v = 2 * V q := by
  rw [totalEnergy_def, mechanicalLagrangian_def]
  ring

end MechanicalEnergy

section LegendreAndHamiltonian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Fiber derivative `p = D₂ L(q, v)` of a Lagrangian `L : E → E → ℝ` represented in the
Hilbert space `E` via the Riesz gradient. -/
noncomputable def fiberDerivative (L : E → E → ℝ) (q v : E) : E :=
  rieszGrad (L q) v

lemma fiberDerivative_def (L : E → E → ℝ) (q v : E) :
    fiberDerivative L q v = rieszGrad (L q) v :=
  rfl

/-- Legendre transformation `𝔽_L(q, v) = (q, D₂ L(q, v))`. -/
noncomputable def legendreTransform (L : E → E → ℝ) (q v : E) : E × E :=
  (q, fiberDerivative L q v)

lemma legendreTransform_def (L : E → E → ℝ) (q v : E) :
    legendreTransform L q v = (q, fiberDerivative L q v) :=
  rfl

/-- For the mechanical Lagrangian `L(q, v) = (1 / 2) * ⟪v, M q v⟫ - V(q)` with self-adjoint
mass operator `M q`, the fiber derivative equals `M q v`. -/
@[simp]
theorem fiberDerivative_mechanicalLagrangian (M : E → E →L[ℝ] E) (V : E → ℝ)
    (hM : ∀ q, IsSelfAdjoint (M q)) (q v : E) :
    fiberDerivative (mechanicalLagrangian M V) q v = M q v := by
  change rieszGrad (fun w ↦ mechanicalLagrangian M V q w) v = M q v
  have hsub : (fun w ↦ mechanicalLagrangian M V q w) =
      fun w ↦ kineticEnergy M q w + (-V q) :=
    funext fun w ↦ by rw [mechanicalLagrangian_def, sub_eq_add_neg]
  have hconst : ∀ w, fderiv ℝ (fun u ↦ kineticEnergy M q u + (-V q)) w =
      fderiv ℝ (kineticEnergy M q) w := fun _ ↦ fderiv_add_const (-V q)
  rw [hsub]
  change (InnerProductSpace.toDual ℝ E).symm
      (fderiv ℝ (fun u ↦ kineticEnergy M q u + (-V q)) v) = M q v
  rw [hconst v]
  exact gradient_quadratic (M q) (hM q) v

omit [CompleteSpace E] in
/-- Hamiltonian obtained from a Lagrangian `L` and inverse velocity map `vOf : E → E → E` via
`H(q, p) = ⟪p, vOf q p⟫ - L(q, vOf q p)`. -/
noncomputable def hamiltonianFromVelocity (L : E → E → ℝ) (vOf : E → E → E) (q p : E) : ℝ :=
  ⟪p, vOf q p⟫_ℝ - L q (vOf q p)

omit [CompleteSpace E] in
lemma hamiltonianFromVelocity_def (L : E → E → ℝ) (vOf : E → E → E) (q p : E) :
    hamiltonianFromVelocity L vOf q p = ⟪p, vOf q p⟫_ℝ - L q (vOf q p) :=
  rfl

omit [CompleteSpace E] in
/-- Canonical mechanical Hamiltonian `H(q, p) = (1 / 2) * ⟪p, MInv q p⟫ + V(q)`. -/
noncomputable def mechanicalHamiltonian (MInv : E → E →L[ℝ] E) (V : E → ℝ) (q p : E) : ℝ :=
  (1 / 2 : ℝ) * ⟪p, MInv q p⟫_ℝ + V q

omit [CompleteSpace E] in
lemma mechanicalHamiltonian_def (MInv : E → E →L[ℝ] E) (V : E → ℝ) (q p : E) :
    mechanicalHamiltonian MInv V q p = (1 / 2 : ℝ) * ⟪p, MInv q p⟫_ℝ + V q :=
  rfl

omit [CompleteSpace E] in
/-- When `M q` is invertible with self-adjoint inverse `MInv q` (`M q (MInv q p) = p`), the
Legendre-transformed mechanical Lagrangian coincides with `mechanicalHamiltonian MInv V`. -/
theorem mechanicalHamiltonian_eq_legendre (M MInv : E → E →L[ℝ] E) (V : E → ℝ)
    (hInv : ∀ q p, M q (MInv q p) = p) (q p : E) :
    hamiltonianFromVelocity (mechanicalLagrangian M V) (fun q' p' ↦ MInv q' p') q p =
      mechanicalHamiltonian MInv V q p := by
  rw [hamiltonianFromVelocity_def, mechanicalLagrangian_def, kineticEnergy_def,
    mechanicalHamiltonian_def, hInv q p, real_inner_comm (MInv q p) p]
  ring

/-- Canonical Hamiltonian equations of motion `\dot{q} = D₂ H(q, p)`, `\dot{p} = -D₁ H(q, p)`
along a trajectory `(q, p)` on a time set `s`. -/
def IsCanonicalHamiltonianSolution (H : E → E → ℝ) (q p : ℝ → E) (s : Set ℝ) : Prop :=
  ∀ t ∈ s,
    HasDerivAt q (rieszGrad (H (q t)) (p t)) t ∧
    HasDerivAt p (-rieszGrad (fun u ↦ H u (p t)) (q t)) t

/-- Mechanical form of the canonical Hamiltonian equations:
`\dot{q} = M(q)⁻¹ p` and `\dot{p} = -D₁ ((1 / 2) * ⟪p, M(q)⁻¹ p⟫) - DV(q)`. -/
def IsMechanicalHamiltonianSolution (MInv : E → E →L[ℝ] E) (V : E → ℝ)
    (q p : ℝ → E) (s : Set ℝ) : Prop :=
  ∀ t ∈ s,
    HasDerivAt q (MInv (q t) (p t)) t ∧
    HasDerivAt p
      (-rieszGrad (fun u ↦ (1 / 2 : ℝ) * ⟪p t, MInv u (p t)⟫_ℝ) (q t) - rieszGrad V (q t)) t

/-- Equivalence of `\label{canonical_Ham_EL}` and `\label{canonical_Ham_EL_2}` for mechanical
Hamiltonians with self-adjoint inverse mass operator `MInv`. -/
theorem isCanonicalHamiltonianSolution_mechanical_iff (MInv : E → E →L[ℝ] E) (V : E → ℝ)
    (hMInv : ∀ q, IsSelfAdjoint (MInv q))
    (hT : ∀ q p, DifferentiableAt ℝ (fun u ↦ (1 / 2 : ℝ) * ⟪p, MInv u p⟫_ℝ) q)
    (hV : ∀ q, DifferentiableAt ℝ V q) (q p : ℝ → E) (s : Set ℝ) :
    IsCanonicalHamiltonianSolution (mechanicalHamiltonian MInv V) q p s ↔
      IsMechanicalHamiltonianSolution MInv V q p s := by
  refine forall₂_congr fun t _ ↦ ?_
  have hq : rieszGrad (mechanicalHamiltonian MInv V (q t)) (p t) = MInv (q t) (p t) := by
    change rieszGrad (fun u ↦ (1 / 2 : ℝ) * ⟪u, MInv (q t) u⟫_ℝ + V (q t)) (p t) =
      MInv (q t) (p t)
    have hconst : ∀ w,
        fderiv ℝ (fun u ↦ (1 / 2 : ℝ) * ⟪u, MInv (q t) u⟫_ℝ + V (q t)) w =
          fderiv ℝ (fun u ↦ (1 / 2 : ℝ) * ⟪u, MInv (q t) u⟫_ℝ) w :=
      fun _ ↦ fderiv_add_const (V (q t))
    change (InnerProductSpace.toDual ℝ E).symm
        (fderiv ℝ (fun u ↦ (1 / 2 : ℝ) * ⟪u, MInv (q t) u⟫_ℝ + V (q t)) (p t)) =
      MInv (q t) (p t)
    rw [hconst (p t)]
    exact gradient_quadratic (MInv (q t)) (hMInv (q t)) (p t)
  have hp : rieszGrad (fun u ↦ mechanicalHamiltonian MInv V u (p t)) (q t) =
      rieszGrad (fun u ↦ (1 / 2 : ℝ) * ⟪p t, MInv u (p t)⟫_ℝ) (q t) + rieszGrad V (q t) :=
    rieszGrad_add' (hT (q t) (p t)) (hV (q t))
  rw [hq, hp, neg_add, sub_eq_add_neg]

/-- Configuration directional derivative of kinetic energy `T(q, v) = (1 / 2) * ⟪v, M q v⟫`:
when `M : E → E →L[ℝ] E` has Fréchet derivative `DM` at `q`, the directional gradient satisfies
`⟪D₁ T(q, v), δq⟫ = (1 / 2) * ⟪v, (DM δq) v⟫`. -/
theorem inner_rieszGrad_kineticEnergy_fst {M : E → E →L[ℝ] E} {DM : E →L[ℝ] (E →L[ℝ] E)}
    {q : E} (hM : HasFDerivAt M DM q) (v δq : E) :
    ⟪rieszGrad (fun u ↦ kineticEnergy M u v) q, δq⟫_ℝ = (1 / 2 : ℝ) * ⟪v, DM δq v⟫_ℝ := by
  have hMv : HasFDerivAt (fun u ↦ M u v) (DM.flip v) q :=
    (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp q hM
  have hinner : HasFDerivAt (fun u ↦ ⟪v, M u v⟫_ℝ)
      ((fderivInnerCLM ℝ (v, M q v)).comp
        ((0 : E →L[ℝ] E).prod (DM.flip v))) q :=
    (hasFDerivAt_const v q).inner ℝ hMv
  have hkin : HasFDerivAt (fun u ↦ kineticEnergy M u v)
      ((1 / 2 : ℝ) • ((fderivInnerCLM ℝ (v, M q v)).comp
        ((0 : E →L[ℝ] E).prod (DM.flip v)))) q :=
    hinner.const_mul (1 / 2 : ℝ)
  rw [inner_rieszGrad_left, hkin.fderiv]
  simp [fderivInnerCLM_apply]

/-- Configuration-gradient identity connecting Hamiltonian and Lagrangian kinetic energies:
for a differentiable family of mass operators `M : E → E →L[ℝ] E` that is invertible and
self-adjoint at `q`, differentiating `u ↦ (1 / 2) * ⟪p, (M u).inverse p⟫` yields
`⟪D₁ ((1 / 2) * ⟪p, M(q)⁻¹ p⟫), δq⟫ = -⟪D₁ ((1 / 2) * ⟪v, M(q) v⟫), δq⟫` at `v = M(q)⁻¹ p`. -/
theorem inner_rieszGrad_inv_kinetic_fst_eq_neg {M : E → E →L[ℝ] E} {DM : E →L[ℝ] (E →L[ℝ] E)}
    {q : E} (hM : HasFDerivAt M DM q) (hqInv : (M q).IsInvertible)
    (hSymm : IsSelfAdjoint (M q)) (p δq : E) :
    ⟪rieszGrad (fun u ↦ (1 / 2 : ℝ) * ⟪p, (M u).inverse p⟫_ℝ) q, δq⟫_ℝ =
      -⟪rieszGrad (fun u ↦ kineticEnergy M u ((M q).inverse p)) q, δq⟫_ℝ := by
  let v : E := (M q).inverse p
  have hinvDiff : DifferentiableAt ℝ (fun u ↦ (M u).inverse) q :=
    ((hqInv.contDiffAt_map_inverse (𝕜 := ℝ) (n := 1)).differentiableAt one_ne_zero).comp q
      hM.differentiableAt
  have hinvpDiff : DifferentiableAt ℝ (fun u ↦ (M u).inverse p) q :=
    (ContinuousLinearMap.apply ℝ E p).differentiableAt.comp q hinvDiff
  have hinner : HasFDerivAt (fun u ↦ ⟪p, (M u).inverse p⟫_ℝ)
      ((fderivInnerCLM ℝ (p, (M q).inverse p)).comp
        ((0 : E →L[ℝ] E).prod (fderiv ℝ (fun u ↦ (M u).inverse p) q))) q :=
    (hasFDerivAt_const p q).inner ℝ hinvpDiff.hasFDerivAt
  have hhalf : HasFDerivAt (fun u ↦ (1 / 2 : ℝ) * ⟪p, (M u).inverse p⟫_ℝ)
      ((1 / 2 : ℝ) • ((fderivInnerCLM ℝ (p, (M q).inverse p)).comp
        ((0 : E →L[ℝ] E).prod (fderiv ℝ (fun u ↦ (M u).inverse p) q)))) q :=
    hinner.const_mul (1 / 2 : ℝ)
  have hfderiv_apply :
      fderiv ℝ (fun u ↦ (M u).inverse p) q δq =
        -((M q).inverse (DM δq v)) := by
    have hev : (fun u ↦ M u ((M u).inverse p)) =ᶠ[nhds q] fun _ ↦ p := by
      filter_upwards
        [hM.continuousAt.eventually (ContinuousLinearMap.IsInvertible.eventually_nhds hqInv)]
        with u hu
      obtain ⟨eu, heu⟩ := hu
      rw [← heu]
      simp
    have hprod := hM.clm_apply hinvpDiff.hasFDerivAt
    have hzero : HasFDerivAt (fun u ↦ M u ((M u).inverse p)) (0 : E →L[ℝ] E) q :=
      (hasFDerivAt_const p q).congr_of_eventuallyEq hev
    have heq := hprod.unique hzero
    have happ := congrArg (fun L : E →L[ℝ] E ↦ L δq) heq
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, zero_apply] at happ
    obtain ⟨e, he⟩ := hqInv
    have hinv_eq : (M q).inverse = (e.symm : E →L[ℝ] E) := by
      rw [← he]
      simp
    have happ' : M q (fderiv ℝ (fun u ↦ (M u).inverse p) q δq) = -(DM δq v) :=
      eq_neg_of_add_eq_zero_left happ
    calc
      fderiv ℝ (fun u ↦ (M u).inverse p) q δq
          = e.symm (e (fderiv ℝ (fun u ↦ (M u).inverse p) q δq)) :=
        (e.symm_apply_apply _).symm
      _ = (M q).inverse (M q (fderiv ℝ (fun u ↦ (M u).inverse p) q δq)) := by
        rw [hinv_eq, ← he]
        rfl
      _ = -((M q).inverse (DM δq v)) := by
        rw [happ', map_neg]
  rw [inner_rieszGrad_left, hhalf.fderiv, inner_rieszGrad_kineticEnergy_fst hM v δq]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, zero_apply, fderivInnerCLM_apply,
    inner_zero_left, smul_eq_mul]
  rw [hfderiv_apply, inner_neg_right]
  have hadj : ⟪p, (M q).inverse (DM δq v)⟫_ℝ = ⟪(M q).inverse p, DM δq v⟫_ℝ := by
    obtain ⟨e, he⟩ := hqInv
    have hinv_eq : (M q).inverse = (e.symm : E →L[ℝ] E) := by
      rw [← he]
      simp
    have hsymInv : IsSelfAdjoint (M q).inverse := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro a b
      have ha : a = M q ((M q).inverse a) := by
        rw [hinv_eq, ← he]
        exact (e.apply_symm_apply a).symm
      have hb : b = M q ((M q).inverse b) := by
        rw [hinv_eq, ← he]
        exact (e.apply_symm_apply b).symm
      calc
        ⟪(M q).inverse a, b⟫_ℝ = ⟪(M q).inverse a, M q ((M q).inverse b)⟫_ℝ := by
          conv_lhs => rw [hb]
        _ = ⟪M q ((M q).inverse a), (M q).inverse b⟫_ℝ := by
          simpa [hSymm.adjoint_eq] using
            ContinuousLinearMap.adjoint_inner_right (M q) ((M q).inverse a) ((M q).inverse b)
        _ = ⟪a, (M q).inverse b⟫_ℝ := by rw [← ha]
    simpa [hsymInv.adjoint_eq] using
      ContinuousLinearMap.adjoint_inner_right (M q).inverse p (DM δq v)
  rw [hadj]
  change (1 / 2 : ℝ) * (-⟪v, DM δq v⟫_ℝ + 0) = -((1 / 2 : ℝ) * ⟪v, DM δq v⟫_ℝ)
  ring

end LegendreAndHamiltonian

end Papers.arxiv_2312_02825
