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
public import PaperLib.Dynamics.Hamiltonian.Nonholonomic.IntegratingFactor

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Ambient Particle Mechanics, Holonomic Reduction, and Linear Kinematic Constraints

Formalizes Section 2.1, Section 2.3, and the affine degree-$p$ remark of Talamucci's paper
`arXiv:2305.17136v1`, built on `PaperLib.Dynamics.Nonholonomic`.

## Main declarations

- `Papers.arxiv_2305_17136.particleVecEquiv`, `Papers.arxiv_2305_17136.particleMassVec`,
  `Papers.arxiv_2305_17136.linearMomentum`, `Papers.arxiv_2305_17136.SatisfiesNewton`:
  Newtonian discrete particle system in $\mathbb{R}^{3N}$ (Eqs. `\label{newton}`).
- `Papers.arxiv_2305_17136.posParamPartial`, `Papers.arxiv_2305_17136.timeParamPartial`,
  `Papers.arxiv_2305_17136.posParamJacobian`, `Papers.arxiv_2305_17136.lagrangianVel`,
  `Papers.arxiv_2305_17136.reducedConstraint`, `Papers.arxiv_2305_17136.explicitVel`:
  holonomic parametrization $X(q, t)$, velocity representation `\label{vellagr}`, reduced
  kinematic constraints `\label{fij}`–`\label{constr}`, and explicit velocity `\label{vellagrm}`.
- `Papers.arxiv_2305_17136.rank_velJacobian_reducedConstraint_eq`:
  full-rank independence of reduced kinematic constraints `\label{vincind}` from `\label{rankr}`
  and holonomic integrability `\label{fjint}`.
- `Papers.arxiv_2305_17136.linearAmbientConstraint`,
  `Papers.arxiv_2305_17136.reducedLinearSigma`, `Papers.arxiv_2305_17136.reducedLinearZeta`,
  `Papers.arxiv_2305_17136.explicitLinearAlpha`,
  `Papers.arxiv_2305_17136.affineDegreeConstraint`,
  `Papers.arxiv_2305_17136.affineDegreeConstraint_iff_decoupled`,
  `Papers.arxiv_2305_17136.affineDegreeConstraint_iff_root`:
  linear and degree-$p$ affine kinematic constraints.

## Source correspondence

`nonolesempi.tex`, Section 2.1 (lines 225–359), Section 2.3
(lines 654–696), and Remark (`\label{constraff,constrexplaff}`, lines 966–980).

## Formalization Notes

- `nonolesempi.tex:282`: prose says "the last $h$ are purely kinematic" (means $k = r - h$).
- `nonolesempi.tex:340`: prose says "selection of $n - k$ variables" (means $k = n - m$ dependent
  velocities).
- `nonolesempi.tex:659`: subscript typo $f_{h+1}$ instead of $f_{h+j}$.
- `nonolesempi.tex:975`: Eq. prints
  $\dot{q}_{m+\nu}^p = (\pm 1)^{p+1}(\dots)^{1/p}$, leaving exponent $p$ on the left-hand side and
  collapsing $(\pm 1)^{p+1}$ to $+1$ when $p$ is odd; repaired in
  `affineDegreeConstraint_decoupled_iff` and `affineDegreeConstraint_iff_root`.
-/

public section

namespace Papers.arxiv_2305_17136

open PaperLib.Dynamics
open scoped Matrix Topology

section CalculusHelpers

/-- Product rule along a curve `t ↦ ∑ i, f i t * g i t` in `ℝ`. -/
theorem deriv_sum_mul {ι : Type*} (s : Finset ι) {f g : ι → ℝ → ℝ} {t : ℝ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) t) (hg : ∀ i ∈ s, DifferentiableAt ℝ (g i) t) :
    deriv (fun τ ↦ ∑ i ∈ s, f i τ * g i τ) t =
      ∑ i ∈ s, (deriv (f i) t * g i t + f i t * deriv (g i) t) := by
  have hd : ∀ i ∈ s, HasDerivAt (fun τ ↦ f i τ * g i τ)
      (deriv (f i) t * g i t + f i t * deriv (g i) t) t :=
    fun i hi ↦ (hf i hi).hasDerivAt.mul (hg i hi).hasDerivAt
  have hs := (HasDerivAt.sum (u := s) hd).deriv
  rwa [Finset.sum_fn] at hs

/-- Coordinate derivative of a vector-valued curve `f : ℝ → Fin d → ℝ` at `t`. -/
theorem deriv_coord_apply {d : ℕ} {f : ℝ → Fin d → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (i : Fin d) :
    deriv (fun τ ↦ f τ i) t = deriv f t i :=
  ((hasFDerivAt_apply (𝕜 := ℝ) i (f t)).comp_hasDerivAt t hf.hasDerivAt).deriv

/-- Coordinatewise `DifferentiableAt` equivalence for curves into `Fin d → ℝ`. -/
theorem differentiableAt_pi_iff {d : ℕ} {f : ℝ → Fin d → ℝ} {t : ℝ} :
    DifferentiableAt ℝ f t ↔ ∀ i : Fin d, DifferentiableAt ℝ (fun τ ↦ f τ i) t :=
  differentiableAt_pi

/-- Derivative of dot product along two differentiable curves in `Fin d → ℝ`. -/
theorem deriv_dotProduct {d : ℕ} {f g : ℝ → Fin d → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    deriv (fun τ ↦ dotProduct (f τ) (g τ)) t =
      dotProduct (deriv f t) (g t) + dotProduct (f t) (deriv g t) := by
  simp only [dotProduct]
  rw [deriv_sum_mul Finset.univ (fun i _ ↦ (differentiableAt_pi.mp hf i))
    (fun i _ ↦ (differentiableAt_pi.mp hg i))]
  simp only [Finset.sum_add_distrib, deriv_coord_apply hf, deriv_coord_apply hg]

/-- Chain rule for `partialDeriv` along a coordinate embedding `φ : (Fin n → ℝ) → Fin d → ℝ`. -/
theorem partialDeriv_comp_fin {n d : ℕ} {g : (Fin d → ℝ) → ℝ} {φ : (Fin n → ℝ) → Fin d → ℝ}
    {q : Fin n → ℝ} (hg : DifferentiableAt ℝ g (φ q)) (hφ : DifferentiableAt ℝ φ q)
    (i : Fin n) :
    partialDeriv i (fun q' ↦ g (φ q')) q =
      ∑ a : Fin d, partialDeriv a g (φ q) * partialDeriv i (fun q' ↦ φ q' a) q :=
  partialDeriv_comp_vec hg hφ i

private def projFirstCLM (m κ : ℕ) : (Fin (m + κ) → ℝ) →L[ℝ] (Fin m → ℝ) where
  toFun := projFirst m κ
  map_add' _ _ := by ext s; simp [projFirst_apply]
  map_smul' _ _ := by ext s; simp [projFirst_apply]
  cont := continuous_pi fun s ↦ by
    have hfun : (fun a : Fin (m + κ) → ℝ ↦ projFirst m κ a s) = fun a ↦ a (Fin.castAdd κ s) :=
      funext fun _ ↦ projFirst_apply _ _ _ _
    rw [hfun]
    exact continuous_apply (Fin.castAdd κ s)

/-- Partial derivative with respect to `Fin.castAdd κ r` of a function composed with
`projFirst m κ`. -/
theorem partialDeriv_projFirst_castAdd {m κ : ℕ} (f : (Fin m → ℝ) → ℝ)
    (v : Fin (m + κ) → ℝ) (hf : DifferentiableAt ℝ f (projFirst m κ v)) (r : Fin m) :
    partialDeriv (Fin.castAdd κ r) (fun v' ↦ f (projFirst m κ v')) v =
      partialDeriv r f (projFirst m κ v) := by
  have hc : HasFDerivAt (fun v' ↦ f (projFirst m κ v'))
      ((fderiv ℝ f (projFirst m κ v)).comp (projFirstCLM m κ)) v :=
    hf.hasFDerivAt.comp v (projFirstCLM m κ).hasFDerivAt
  rw [partialDeriv_apply, hc.fderiv, ContinuousLinearMap.comp_apply, partialDeriv_apply]
  congr 1
  ext s
  change projFirst m κ (Pi.single (M := fun _ : Fin (m + κ) ↦ ℝ) (Fin.castAdd κ r) (1 : ℝ)) s =
    Pi.single (M := fun _ : Fin m ↦ ℝ) r (1 : ℝ) s
  rw [projFirst_apply]
  by_cases hrs : s = r
  · subst hrs; simp
  · have hne : Fin.castAdd κ s ≠ Fin.castAdd κ r := fun h ↦
      hrs (Fin.ext (by simpa [Fin.val_castAdd] using congrArg Fin.val h))
    rw [Pi.single_eq_of_ne (M := fun _ : Fin (m + κ) ↦ ℝ) hne,
      Pi.single_eq_of_ne (M := fun _ : Fin m ↦ ℝ) hrs]

/-- Partial derivative with respect to `Fin.natAdd m μ` of a function composed with
`projFirst m κ` vanishes. -/
theorem partialDeriv_projFirst_natAdd {m κ : ℕ} (f : (Fin m → ℝ) → ℝ)
    (v : Fin (m + κ) → ℝ) (hf : DifferentiableAt ℝ f (projFirst m κ v)) (μ : Fin κ) :
    partialDeriv (Fin.natAdd m μ) (fun v' ↦ f (projFirst m κ v')) v = 0 := by
  have hc : HasFDerivAt (fun v' ↦ f (projFirst m κ v'))
      ((fderiv ℝ f (projFirst m κ v)).comp (projFirstCLM m κ)) v :=
    hf.hasFDerivAt.comp v (projFirstCLM m κ).hasFDerivAt
  rw [partialDeriv_apply, hc.fderiv, ContinuousLinearMap.comp_apply]
  have hz : projFirstCLM m κ (Pi.single (Fin.natAdd m μ) (1 : ℝ)) = 0 := by
    ext s
    have hne : Fin.castAdd κ s ≠ Fin.natAdd m μ := fun h ↦ by
      have hv := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    change projFirst m κ (Pi.single (Fin.natAdd m μ) (1 : ℝ)) s = 0
    rw [projFirst_apply]
    exact Pi.single_eq_of_ne (M := fun _ : Fin (m + κ) ↦ ℝ) hne (1 : ℝ)
  rw [hz, map_zero]

/-- Partial derivative of `v' ↦ v' j` at any point. -/
theorem partialDeriv_coord {d : ℕ} (i j : Fin d) (v : Fin d → ℝ) :
    partialDeriv i (fun v' : Fin d → ℝ ↦ v' j) v = if i = j then 1 else 0 := by
  split_ifs with hij
  · subst hij; exact partialDeriv_coord_self i v
  · exact partialDeriv_coord_of_ne hij v

end CalculusHelpers

section ParticleSystem

/-- Equivalence between `N` particle positions in `ℝ³` (`Fin N → Fin 3 → ℝ`) and ambient
coordinates in `ℝ^{3N}` (`Fin (3 * N) → ℝ`), matching `(x₁, y₁, z₁, ..., x_N, y_N, z_N)`. -/
def particleVecEquiv (N : ℕ) : (Fin N → Fin 3 → ℝ) ≃ (Fin (3 * N) → ℝ) where
  toFun P k := P ⟨k.val / 3, Nat.div_lt_of_lt_mul (by linarith [k.isLt])⟩
    ⟨k.val % 3, Nat.mod_lt _ (by omega)⟩
  invFun X i c := X ⟨3 * i.val + c.val, by omega⟩
  left_inv P := by
    ext i c
    simp only [Nat.mul_add_div (by omega : 0 < 3), Nat.mul_add_mod]
    have hc : c.val / 3 = 0 := Nat.div_eq_of_lt c.isLt
    have hm : c.val % 3 = c.val := Nat.mod_eq_of_lt c.isLt
    refine congrArg₂ P (Fin.ext ?_) (Fin.ext ?_) <;> simp [hc, hm]
  right_inv X := by
    ext k
    refine congrArg X (Fin.ext ?_)
    exact Nat.div_add_mod k.val 3

theorem particleVecEquiv_toFun (N : ℕ) :
    (particleVecEquiv N : (Fin N → Fin 3 → ℝ) → Fin (3 * N) → ℝ) =
      fun P k ↦ P ⟨k.val / 3, Nat.div_lt_of_lt_mul (by linarith [k.isLt])⟩
        ⟨k.val % 3, Nat.mod_lt _ (by omega)⟩ := by rfl

@[simp] theorem particleVecEquiv_apply {N : ℕ} (P : Fin N → Fin 3 → ℝ) (k : Fin (3 * N)) :
    particleVecEquiv N P k =
      P ⟨k.val / 3, Nat.div_lt_of_lt_mul (by linarith [k.isLt])⟩
        ⟨k.val % 3, Nat.mod_lt _ (by omega)⟩ := by rfl

@[simp] theorem particleVecEquiv_symm_apply {N : ℕ} (X : Fin (3 * N) → ℝ) (i : Fin N)
    (c : Fin 3) :
    (particleVecEquiv N).symm X i c = X ⟨3 * i.val + c.val, by omega⟩ := by rfl

/-- Mass-weighted ambient position vector `X^{(M)} = (M₁ x₁, M₁ y₁, M₁ z₁, ..., M_N z_N)`. -/
def particleMassVec {N : ℕ} (M : Fin N → ℝ) (X : Fin (3 * N) → ℝ) : Fin (3 * N) → ℝ :=
  particleVecEquiv N fun i c ↦ M i * (particleVecEquiv N).symm X i c

theorem particleMassVec_def {N : ℕ} (M : Fin N → ℝ) (X : Fin (3 * N) → ℝ) :
    particleMassVec M X =
      particleVecEquiv N fun i c ↦ M i * (particleVecEquiv N).symm X i c := by rfl

theorem particleMassVec_apply {N : ℕ} (M : Fin N → ℝ) (X : Fin (3 * N) → ℝ)
    (k : Fin (3 * N)) :
    particleMassVec M X k = M ⟨k.val / 3, Nat.div_lt_of_lt_mul (by linarith [k.isLt])⟩ *
      X ⟨3 * (k.val / 3) + k.val % 3, by have := Nat.div_add_mod k.val 3; omega⟩ := by rfl

/-- Componentwise mass vector `massOfCoord M : Fin (3 * N) → ℝ`. -/
def massOfCoord {N : ℕ} (M : Fin N → ℝ) (k : Fin (3 * N)) : ℝ :=
  M ⟨k.val / 3, Nat.div_lt_of_lt_mul (by linarith [k.isLt])⟩

theorem massOfCoord_def {N : ℕ} (M : Fin N → ℝ) (k : Fin (3 * N)) :
    massOfCoord M k = M ⟨k.val / 3, Nat.div_lt_of_lt_mul (by linarith [k.isLt])⟩ := by rfl

@[simp] theorem massOfCoord_apply {N : ℕ} (M : Fin N → ℝ) (k : Fin (3 * N)) :
    massOfCoord M k = M ⟨k.val / 3, Nat.div_lt_of_lt_mul (by linarith [k.isLt])⟩ := by rfl

/-- Coordinate identity `particleMassVec M X k = massOfCoord M k * X k`. -/
@[simp] theorem particleMassVec_eq_mul {N : ℕ} (M : Fin N → ℝ) (X : Fin (3 * N) → ℝ)
    (k : Fin (3 * N)) :
    particleMassVec M X k = massOfCoord M k * X k := by
  simp only [particleMassVec_apply, massOfCoord_apply]
  congr 2
  exact Fin.ext (Nat.div_add_mod k.val 3)

/-- Linear momentum vector `Q = \dot{X}^{(M)}`. -/
def linearMomentum {D : ℕ} (m : Fin D → ℝ) (v : Fin D → ℝ) : Fin D → ℝ :=
  fun k ↦ m k * v k

theorem linearMomentum_def {D : ℕ} (m : Fin D → ℝ) (v : Fin D → ℝ) :
    linearMomentum m v = fun k ↦ m k * v k := by rfl

@[simp] theorem linearMomentum_apply {D : ℕ} (m : Fin D → ℝ) (v : Fin D → ℝ) (k : Fin D) :
    linearMomentum m v k = m k * v k := by rfl

/-- Newton's equation `\dot{Q} = F + \Phi` at time `t`. -/
def SatisfiesNewton {D : ℕ} (m : Fin D → ℝ) (X : ℝ → Fin D → ℝ)
    (F Φ : ℝ → Fin D → ℝ) (t : ℝ) : Prop :=
  deriv (fun s ↦ linearMomentum m (deriv X s)) t = F t + Φ t

theorem satisfiesNewton_def {D : ℕ} (m : Fin D → ℝ) (X F Φ : ℝ → Fin D → ℝ) (t : ℝ) :
    SatisfiesNewton m X F Φ t ↔
      deriv (fun s ↦ linearMomentum m (deriv X s)) t = F t + Φ t := by rfl

@[simp] theorem satisfiesNewton_iff {D : ℕ} {m : Fin D → ℝ} {X F Φ : ℝ → Fin D → ℝ} {t : ℝ} :
    SatisfiesNewton m X F Φ t ↔
      deriv (fun s ↦ linearMomentum m (deriv X s)) t = F t + Φ t := by rfl

end ParticleSystem

section HolonomicReduction

variable {D n h k : ℕ}

/-- Position partial derivative `\partial_{q_i} X(q, t) \in \mathbb{R}^D`. -/
noncomputable def posParamPartial (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    (q : Fin n → ℝ) (t : ℝ) (i : Fin n) : Fin D → ℝ :=
  fun a ↦ partialDeriv i (fun q' ↦ X q' t a) q

theorem posParamPartial_def (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    (q : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    posParamPartial X q t i = fun a ↦ partialDeriv i (fun q' ↦ X q' t a) q := by rfl

@[simp] theorem posParamPartial_apply (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    (q : Fin n → ℝ) (t : ℝ) (i : Fin n) (a : Fin D) :
    posParamPartial X q t i a = partialDeriv i (fun q' ↦ X q' t a) q := by rfl

/-- Time partial derivative `\partial_t X(q, t) \in \mathbb{R}^D`. -/
noncomputable def timeParamPartial (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    (q : Fin n → ℝ) (t : ℝ) : Fin D → ℝ :=
  fun a ↦ deriv (fun s ↦ X q s a) t

theorem timeParamPartial_def (X : (Fin n → ℝ) → ℝ → Fin D → ℝ) (q : Fin n → ℝ) (t : ℝ) :
    timeParamPartial X q t = fun a ↦ deriv (fun s ↦ X q s a) t := by rfl

@[simp] theorem timeParamPartial_apply (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    (q : Fin n → ℝ) (t : ℝ) (a : Fin D) :
    timeParamPartial X q t a = deriv (fun s ↦ X q s a) t := by rfl

/-- Coordinate Jacobian matrix `J_q X(q, t) \in M_{D \times n}(\mathbb{R})`. -/
noncomputable def posParamJacobian (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    (q : Fin n → ℝ) (t : ℝ) : Matrix (Fin D) (Fin n) ℝ :=
  Matrix.of fun a i ↦ posParamPartial X q t i a

theorem posParamJacobian_def (X : (Fin n → ℝ) → ℝ → Fin D → ℝ) (q : Fin n → ℝ) (t : ℝ) :
    posParamJacobian X q t = Matrix.of fun a i ↦ posParamPartial X q t i a := by rfl

@[simp] theorem posParamJacobian_apply (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    (q : Fin n → ℝ) (t : ℝ) (a : Fin D) (i : Fin n) :
    posParamJacobian X q t a i = posParamPartial X q t i a := by rfl

/-- Lagrangian velocity representation
`\dot{X}(q, \dot{q}, t) = \sum_{i=1}^n \frac{\partial X}{\partial q_i}\dot{q}_i +
\frac{\partial X}{\partial t}`. -/
noncomputable def lagrangianVel (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    (q v : Fin n → ℝ) (t : ℝ) : Fin D → ℝ :=
  fun a ↦ ∑ i : Fin n, posParamPartial X q t i a * v i + timeParamPartial X q t a

theorem lagrangianVel_def (X : (Fin n → ℝ) → ℝ → Fin D → ℝ) (q v : Fin n → ℝ) (t : ℝ) :
    lagrangianVel X q v t =
      fun a ↦ ∑ i : Fin n, posParamPartial X q t i a * v i + timeParamPartial X q t a := by rfl

@[simp] theorem lagrangianVel_apply (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    (q v : Fin n → ℝ) (t : ℝ) (a : Fin D) :
    lagrangianVel X q v t a =
      ∑ i : Fin n, posParamPartial X q t i a * v i + timeParamPartial X q t a := by rfl

/-- Along a differentiable trajectory `q : ℝ → Fin n → ℝ` with differentiable
`X : (q, t) ↦ X q t`, the time derivative of `s ↦ X (q s) s` equals
`lagrangianVel X (q t) (deriv q t) t`. -/
theorem deriv_param_eq_lagrangianVel (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hX : ∀ a : Fin D,
      DifferentiableAt ℝ (fun p : (Fin n → ℝ) × ℝ ↦ X p.1 p.2 a) (q t, t))
    (hq : DifferentiableAt ℝ q t) :
    deriv (fun s ↦ X (q s) s) t = lagrangianVel X (q t) (deriv q t) t := by
  ext a
  have hcoord : DifferentiableAt ℝ (fun s ↦ X (q s) s) t :=
    differentiableAt_pi.mpr fun b ↦
      (hX b).comp (f := fun s : ℝ ↦ (q s, s)) t (hq.prodMk differentiableAt_id)
  rw [← deriv_coord_apply hcoord a, lagrangianVel_apply]
  let g : (Fin n → ℝ) × ℝ → ℝ := fun p ↦ X p.1 p.2 a
  have hc := HasFDerivAt.comp (f := fun s : ℝ ↦ (q s, s)) t (hX a).hasFDerivAt
    (hq.hasDerivAt.hasFDerivAt.prodMk (hasDerivAt_id t).hasFDerivAt)
  have hd : deriv (fun s ↦ X (q s) s a) t = fderiv ℝ g (q t, t) (deriv q t, 1) := by
    simpa [Function.comp_def, g] using hc.hasDerivAt.deriv
  have hdecomp : (deriv q t, (1 : ℝ)) =
      (∑ i : Fin n, deriv q t i • ((Pi.single i (1 : ℝ) : Fin n → ℝ), (0 : ℝ))) +
        ((0 : Fin n → ℝ), (1 : ℝ)) := by
    apply Prod.ext
    · ext j; simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum]
  rw [hd, hdecomp]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) ?_
  · have hpos := congrArg (fun L ↦ L (Pi.single i (1 : ℝ)))
      (HasFDerivAt.comp (f := fun q' : Fin n → ℝ ↦ (q', t)) (q t) (hX a).hasFDerivAt
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) (q t) t)).fderiv
    rw [mul_comm]; refine congrArg (· * deriv q t i) ?_
    simpa [Function.comp_def, posParamPartial_apply, partialDeriv_apply, g] using hpos.symm
  · have htime := (HasFDerivAt.comp (f := fun s : ℝ ↦ (q t, s)) t (hX a).hasFDerivAt
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (q t) t)).hasDerivAt.deriv
    simpa [Function.comp_def, timeParamPartial_apply, g] using htime.symm

/-- Reduced nonholonomic constraint functions
`\phi_j(q, \dot{q}, t) = f_{h+j}(X(q,t), \dot{X}(q,\dot{q},t), t)` for `j : Fin k`. -/
noncomputable def reducedConstraint
    (f : Fin (h + k) → (Fin D → ℝ) → (Fin D → ℝ) → ℝ → ℝ)
    (X : (Fin n → ℝ) → ℝ → Fin D → ℝ) :
    Fin k → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ :=
  fun j q v t ↦ f (Fin.natAdd h j) (X q t) (lagrangianVel X q v t) t

theorem reducedConstraint_def
    (f : Fin (h + k) → (Fin D → ℝ) → (Fin D → ℝ) → ℝ → ℝ)
    (X : (Fin n → ℝ) → ℝ → Fin D → ℝ) :
    reducedConstraint f X =
      fun j q v t ↦ f (Fin.natAdd h j) (X q t) (lagrangianVel X q v t) t := by rfl

@[simp] theorem reducedConstraint_apply
    (f : Fin (h + k) → (Fin D → ℝ) → (Fin D → ℝ) → ℝ → ℝ)
    (X : (Fin n → ℝ) → ℝ → Fin D → ℝ) (j : Fin k) (q v : Fin n → ℝ) (t : ℝ) :
    reducedConstraint f X j q v t =
      f (Fin.natAdd h j) (X q t) (lagrangianVel X q v t) t := by rfl

/-- Holonomic block of the ambient velocity Jacobian (first `h` constraints). -/
noncomputable def holVelJacobian
    (f : Fin (h + k) → (Fin D → ℝ) → (Fin D → ℝ) → ℝ → ℝ)
    (X v : Fin D → ℝ) (t : ℝ) : Matrix (Fin h) (Fin D) ℝ :=
  Matrix.of fun j a ↦ velPartial a (f (Fin.castAdd k j)) X v t

@[simp] theorem holVelJacobian_apply
    (f : Fin (h + k) → (Fin D → ℝ) → (Fin D → ℝ) → ℝ → ℝ)
    (X v : Fin D → ℝ) (t : ℝ) (j : Fin h) (a : Fin D) :
    holVelJacobian f X v t j a = velPartial a (f (Fin.castAdd k j)) X v t := by rfl

/-- Kinematic block of the ambient velocity Jacobian (last `k` constraints). -/
noncomputable def kinVelJacobian
    (f : Fin (h + k) → (Fin D → ℝ) → (Fin D → ℝ) → ℝ → ℝ)
    (X v : Fin D → ℝ) (t : ℝ) : Matrix (Fin k) (Fin D) ℝ :=
  Matrix.of fun j a ↦ velPartial a (f (Fin.natAdd h j)) X v t

@[simp] theorem kinVelJacobian_apply
    (f : Fin (h + k) → (Fin D → ℝ) → (Fin D → ℝ) → ℝ → ℝ)
    (X v : Fin D → ℝ) (t : ℝ) (j : Fin k) (a : Fin D) :
    kinVelJacobian f X v t j a = velPartial a (f (Fin.natAdd h j)) X v t := by rfl

/-- Chain-rule factorization `J_{\dot{q}}(\phi_1, \dots, \phi_k) =
J_{\dot{X}}(f_{h+1}, \dots, f_{h+k}) \, J_q X`. -/
theorem velJacobian_reducedConstraint_eq_mul
    (f : Fin (h + k) → (Fin D → ℝ) → (Fin D → ℝ) → ℝ → ℝ)
    (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    {q v : Fin n → ℝ} {t : ℝ}
    (hf : ∀ j : Fin k,
      DifferentiableAt ℝ (fun v' ↦ f (Fin.natAdd h j) (X q t) v' t) (lagrangianVel X q v t)) :
    velJacobian (reducedConstraint f X) q v t =
      kinVelJacobian f (X q t) (lagrangianVel X q v t) t * posParamJacobian X q t := by
  ext j i
  rw [velJacobian_apply, velPartial_apply, Matrix.mul_apply]
  have hrc : (fun v' ↦ reducedConstraint f X j q v' t) =
      fun v' ↦ f (Fin.natAdd h j) (X q t) (lagrangianVel X q v' t) t :=
    funext fun v' ↦ reducedConstraint_apply f X j q v' t
  rw [hrc]
  have hL : DifferentiableAt ℝ (fun v' ↦ lagrangianVel X q v' t) v :=
    differentiableAt_pi.mpr fun a ↦
      (DifferentiableAt.fun_sum fun r _ ↦
        (differentiableAt_pi.mp differentiableAt_id r).const_mul _).add (differentiableAt_const _)
  rw [partialDeriv_comp_fin (hf j) hL i]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [kinVelJacobian_apply, velPartial_apply, posParamJacobian_apply, posParamPartial_apply]
  refine congrArg (_ * ·) ?_
  have hterm : ∀ r : Fin n,
      DifferentiableAt ℝ (fun v' : Fin n → ℝ ↦ posParamPartial X q t r a * v' r) v :=
    fun r ↦ (differentiableAt_pi.mp differentiableAt_id r).const_mul _
  simp only [lagrangianVel_apply]
  rw [partialDeriv_add i (DifferentiableAt.fun_sum fun r _ ↦ hterm r) (differentiableAt_const _),
    partialDeriv_const, add_zero, partialDeriv_finset_sum Finset.univ i fun r _ ↦ hterm r,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun r _ hri ↦ by
      rw [partialDeriv_const_mul, partialDeriv_coord_of_ne hri.symm, mul_zero],
    partialDeriv_const_mul, partialDeriv_coord_self, mul_one]
  rfl

/-- Holonomic integrability condition `\frac{d\psi_j}{dt} = f_j(X, \dot{X}, t)` for `j < h`
and vanishing `\psi_j(X(q,t), t) = 0`. -/
def IsHolonomicIntegrable
    (f : Fin (h + k) → (Fin D → ℝ) → (Fin D → ℝ) → ℝ → ℝ)
    (ψ : Fin h → (Fin D → ℝ) → ℝ → ℝ)
    (X : (Fin n → ℝ) → ℝ → Fin D → ℝ) (t : ℝ) : Prop :=
  (∀ (j : Fin h) (X' v' : Fin D → ℝ),
    f (Fin.castAdd k j) X' v' t = totalTimeJet (ψ j) X' v' t) ∧
  (∀ (j : Fin h) (q' : Fin n → ℝ), ψ j (X q' t) t = 0)

theorem isHolonomicIntegrable_def
    (f : Fin (h + k) → (Fin D → ℝ) → (Fin D → ℝ) → ℝ → ℝ)
    (ψ : Fin h → (Fin D → ℝ) → ℝ → ℝ)
    (X : (Fin n → ℝ) → ℝ → Fin D → ℝ) (t : ℝ) :
    IsHolonomicIntegrable f ψ X t ↔
      (∀ (j : Fin h) (X' v' : Fin D → ℝ),
        f (Fin.castAdd k j) X' v' t = totalTimeJet (ψ j) X' v' t) ∧
      (∀ (j : Fin h) (q' : Fin n → ℝ), ψ j (X q' t) t = 0) := by rfl

private lemma holVelJacobian_mul_posParamJacobian_eq_zero
    {f : Fin (h + k) → (Fin D → ℝ) → (Fin D → ℝ) → ℝ → ℝ}
    {ψ : Fin h → (Fin D → ℝ) → ℝ → ℝ}
    {X : (Fin n → ℝ) → ℝ → Fin D → ℝ} {q v : Fin n → ℝ} {t : ℝ}
    (hint : IsHolonomicIntegrable f ψ X t)
    (hψ : ∀ j : Fin h, DifferentiableAt ℝ (fun X' ↦ ψ j X' t) (X q t))
    (hX : DifferentiableAt ℝ (fun q' ↦ X q' t) q) :
    holVelJacobian f (X q t) (lagrangianVel X q v t) t * posParamJacobian X q t = 0 := by
  ext j i
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have h1 : ∀ a : Fin D, holVelJacobian f (X q t) (lagrangianVel X q v t) t j a =
      partialDeriv a (fun X' ↦ ψ j X' t) (X q t) := fun a ↦ by
    rw [holVelJacobian_apply, velPartial_apply]
    have hfun : (fun v' ↦ f (Fin.castAdd k j) (X q t) v' t) =
        fun v' ↦ totalTimeJet (ψ j) (X q t) v' t :=
      funext fun v' ↦ hint.1 j (X q t) v'
    rw [hfun, ← velPartial_apply]
    exact velPartial_totalTimeJet a (ψ j) (X q t) (lagrangianVel X q v t) t
  have h2 : (fun q' ↦ ψ j (X q' t) t) = fun _ ↦ (0 : ℝ) := funext (hint.2 j)
  have hzero : partialDeriv i (fun q' ↦ ψ j (X q' t) t) q = 0 := by
    rw [h2, partialDeriv_const]
  rw [partialDeriv_comp_fin (hψ j) hX i] at hzero
  rw [← hzero]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [h1 a, posParamJacobian_apply, posParamPartial_apply]

/-- Full-rank independence of the reduced kinematic constraints
`\mathrm{rank}\, J_{\dot{q}}(\phi_1, \dots, \phi_k) = k`, from ambient full rank,
holonomic integrability, and full-rank parametrization `J_q X`. -/
theorem rank_velJacobian_reducedConstraint_eq
    (f : Fin (h + k) → (Fin D → ℝ) → (Fin D → ℝ) → ℝ → ℝ)
    (ψ : Fin h → (Fin D → ℝ) → ℝ → ℝ)
    (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    {q v : Fin n → ℝ} {t : ℝ} (hn : n + h = D)
    (hrank_f : (velJacobian f (X q t) (lagrangianVel X q v t) t).rank = h + k)
    (hrank_X : (posParamJacobian X q t).rank = n)
    (hint : IsHolonomicIntegrable f ψ X t)
    (hf_kin : ∀ j : Fin k,
      DifferentiableAt ℝ (fun v' ↦ f (Fin.natAdd h j) (X q t) v' t) (lagrangianVel X q v t))
    (hψ : ∀ j : Fin h, DifferentiableAt ℝ (fun X' ↦ ψ j X' t) (X q t))
    (hX : DifferentiableAt ℝ (fun q' ↦ X q' t) q) :
    (velJacobian (reducedConstraint f X) q v t).rank = k := by
  let B : Matrix (Fin (h + k)) (Fin D) ℝ := velJacobian f (X q t) (lagrangianVel X q v t) t
  let B_hol : Matrix (Fin h) (Fin D) ℝ := holVelJacobian f (X q t) (lagrangianVel X q v t) t
  let B_kin : Matrix (Fin k) (Fin D) ℝ := kinVelJacobian f (X q t) (lagrangianVel X q v t) t
  let J : Matrix (Fin D) (Fin n) ℝ := posParamJacobian X q t
  have hB_inj : Function.Injective Bᵀ.mulVecLin := by
    have h1 : Module.finrank ℝ (LinearMap.range Bᵀ.mulVecLin) = h + k := by
      rw [← Matrix.rank, Matrix.rank_transpose B, hrank_f]
    have hsum := LinearMap.finrank_range_add_finrank_ker Bᵀ.mulVecLin
    have hker : Module.finrank ℝ (LinearMap.ker Bᵀ.mulVecLin) = 0 := by
      rw [h1, Module.finrank_fin_fun] at hsum
      omega
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.finrank_eq_zero.mp hker
  have hBT_split : ∀ (d : Fin h → ℝ) (c : Fin k → ℝ),
      Bᵀ.mulVec (Fin.addCases d c) = B_holᵀ.mulVec d + B_kinᵀ.mulVec c := by
    intro d c
    ext a
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Matrix.transpose_apply,
      Fin.sum_univ_add, B, B_hol, B_kin, velJacobian_apply, holVelJacobian_apply,
      kinVelJacobian_apply, Fin.addCases_left, Fin.addCases_right]
  have hBhol_inj : Function.Injective B_holᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro d hd
    let w : Fin (h + k) → ℝ := Fin.addCases d (0 : Fin k → ℝ)
    have h0 : Bᵀ.mulVec w = 0 := by
      rw [hBT_split d (0 : Fin k → ℝ), show B_holᵀ.mulVec d = 0 from hd,
        show B_kinᵀ.mulVec (0 : Fin k → ℝ) = 0 from Matrix.mulVec_zero _, add_zero]
    have hadd : w = 0 := hB_inj <| by
      change Bᵀ.mulVec w = Bᵀ.mulVec 0
      rw [h0, Matrix.mulVec_zero]
    ext j
    have hj := congrFun hadd (Fin.castAdd k j)
    simpa [w, Fin.addCases_left] using hj
  have hJ_ker_finrank : Module.finrank ℝ (LinearMap.ker Jᵀ.mulVecLin) = h := by
    have hJT_rank : Module.finrank ℝ (LinearMap.range Jᵀ.mulVecLin) = n := by
      rw [← Matrix.rank, Matrix.rank_transpose]; exact hrank_X
    have hsum := LinearMap.finrank_range_add_finrank_ker Jᵀ.mulVecLin
    rw [hJT_rank, Module.finrank_fin_fun] at hsum
    omega
  have hle : LinearMap.range B_holᵀ.mulVecLin ≤ LinearMap.ker Jᵀ.mulVecLin := by
    rintro _ ⟨d, rfl⟩
    rw [LinearMap.mem_ker]
    change Jᵀ.mulVec (B_holᵀ.mulVec d) = 0
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      holVelJacobian_mul_posParamJacobian_eq_zero hint hψ hX,
      Matrix.transpose_zero, Matrix.zero_mulVec]
  have hrange_finrank : Module.finrank ℝ (LinearMap.range B_holᵀ.mulVecLin) = h := by
    rw [LinearMap.finrank_range_of_inj hBhol_inj, Module.finrank_fin_fun]
  have hsub_eq : LinearMap.range B_holᵀ.mulVecLin = LinearMap.ker Jᵀ.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [hrange_finrank, hJ_ker_finrank])
  have hprod_inj : Function.Injective (B_kin * J)ᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have hmem : B_kinᵀ.mulVec c ∈ LinearMap.ker Jᵀ.mulVecLin := by
      rw [LinearMap.mem_ker]
      change Jᵀ.mulVec (B_kinᵀ.mulVec c) = 0
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
      exact hc
    rw [← hsub_eq, LinearMap.mem_range] at hmem
    obtain ⟨d, hd⟩ := hmem
    let w : Fin (h + k) → ℝ := Fin.addCases (-d) c
    have h0 : Bᵀ.mulVec w = 0 := by
      rw [hBT_split (-d) c, Matrix.mulVec_neg, show B_holᵀ.mulVec d = B_kinᵀ.mulVec c from hd]
      abel
    have hadd : w = 0 := hB_inj <| by
      change Bᵀ.mulVec w = Bᵀ.mulVec 0
      rw [h0, Matrix.mulVec_zero]
    ext j
    have hj := congrFun hadd (Fin.natAdd h j)
    simpa [w, Fin.addCases_right] using hj
  rw [velJacobian_reducedConstraint_eq_mul f X hf_kin, ← Matrix.rank_transpose,
    Matrix.rank, LinearMap.finrank_range_of_inj hprod_inj, Module.finrank_fin_fun]

/-- Unconditional non-degenerate joint-hypothesis witness for
`rank_velJacobian_reducedConstraint_eq` and `IsHolonomicIntegrable`: a particle in `ℝ³`
(`D = 3`) constrained to the parabolic cylinder `z - x² = 0` (`h = 1`, `n = 2`) with the
nonholonomic skate constraint `ẏ - x ẋ = 0` (`k = 1`). -/
theorem rank_velJacobian_reducedConstraint_nonvacuity :
    ∃ (f : Fin (1 + 1) → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ)
      (ψ : Fin 1 → (Fin 3 → ℝ) → ℝ → ℝ)
      (X : (Fin 2 → ℝ) → ℝ → Fin 3 → ℝ) (q v : Fin 2 → ℝ) (t : ℝ),
      2 + 1 = 3 ∧
      (velJacobian f (X q t) (lagrangianVel X q v t) t).rank = 1 + 1 ∧
      (posParamJacobian X q t).rank = 2 ∧
      IsHolonomicIntegrable f ψ X t ∧
      (∀ j : Fin 1,
        DifferentiableAt ℝ (fun v' ↦ f (Fin.natAdd 1 j) (X q t) v' t)
          (lagrangianVel X q v t)) ∧
      (∀ j : Fin 1, DifferentiableAt ℝ (fun X' ↦ ψ j X' t) (X q t)) ∧
      DifferentiableAt ℝ (fun q' ↦ X q' t) q ∧
      (velJacobian (reducedConstraint f X) q v t).rank = 1 := by
  let ψ : Fin 1 → (Fin 3 → ℝ) → ℝ → ℝ := fun _ X' _ ↦ X' 2 - X' 0 ^ 2
  let f : Fin (1 + 1) → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ :=
    fun i X' v' t' ↦ if i = 0 then totalTimeJet (ψ 0) X' v' t' else v' 1 - X' 0 * v' 0
  let X : (Fin 2 → ℝ) → ℝ → Fin 3 → ℝ := fun q' _ ↦ ![q' 0, q' 1, q' 0 ^ 2]
  have hint : IsHolonomicIntegrable f ψ X 0 := by
    refine ⟨fun j X' v' ↦ ?_, fun j q' ↦ ?_⟩
    · obtain rfl := Subsingleton.elim j 0; rfl
    · obtain rfl := Subsingleton.elim j 0; simp [ψ, X]
  have hcoord3 : ∀ a : Fin 3, DifferentiableAt ℝ (fun X' : Fin 3 → ℝ ↦ X' a) 0 :=
    fun a ↦ differentiableAt_pi.mp differentiableAt_id a
  have hX0 : X 0 0 = 0 := by ext a; fin_cases a <;> simp [X]
  have hψ : ∀ j : Fin 1, DifferentiableAt ℝ (fun X' ↦ ψ j X' 0) (X 0 0) := fun j ↦ by
    obtain rfl := Subsingleton.elim j 0
    rw [hX0]
    simpa [ψ, sq] using (hcoord3 2).fun_sub ((hcoord3 0).fun_mul (hcoord3 0))
  have hcoord2 : ∀ i : Fin 2, DifferentiableAt ℝ (fun q' : Fin 2 → ℝ ↦ q' i) 0 :=
    fun i ↦ differentiableAt_pi.mp differentiableAt_id i
  have hX : DifferentiableAt ℝ (fun q' ↦ X q' 0) 0 := by
    rw [differentiableAt_pi]
    intro a; fin_cases a
    · exact hcoord2 0
    · exact hcoord2 1
    · simpa [X, sq] using (hcoord2 0).fun_mul (hcoord2 0)
  have hv0 : lagrangianVel X 0 0 0 = 0 := by
    ext a
    rw [lagrangianVel_apply, timeParamPartial_apply, deriv_const]
    simp
  have hf_kin : ∀ j : Fin 1,
      DifferentiableAt ℝ (fun v' ↦ f (Fin.natAdd 1 j) (X 0 0) v' 0) (lagrangianVel X 0 0 0) :=
    fun j ↦ by
      obtain rfl := Subsingleton.elim j 0
      rw [hX0, hv0]
      simpa [f] using (hcoord3 1).fun_sub ((hcoord3 0).const_mul (0 : ℝ))
  have hrank_f : (velJacobian f (X 0 0) (lagrangianVel X 0 0 0) 0).rank = 1 + 1 := by
    let B := velJacobian f (X 0 0) (lagrangianVel X 0 0 0) 0
    let G : Matrix (Fin 3) (Fin 2) ℝ := ![ ![0, 0], ![0, 1], ![1, 0] ]
    have hBG : B * G = 1 := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      have hrow0 : ∀ a : Fin 3, B 0 a = if a = 2 then 1 else 0 := fun a ↦ by
        simp only [B, velJacobian_apply, velPartial_apply]
        have hfun0 : (fun v' : Fin 3 → ℝ ↦ f 0 (X 0 0) v' 0) =
            fun v' ↦ totalTimeJet (ψ 0) (X 0 0) v' 0 := by
          ext v'; simp [f]
        rw [hfun0, ← velPartial_apply, velPartial_totalTimeJet, hX0]
        have hfun : (fun X' : Fin 3 → ℝ ↦ ψ 0 X' 0) = fun X' ↦ X' 2 - X' 0 * X' 0 := by
          ext X'; simp [ψ, sq]
        rw [hfun, partialDeriv_sub a (hcoord3 2) ((hcoord3 0).fun_mul (hcoord3 0)),
          partialDeriv_mul a (hcoord3 0) (hcoord3 0), partialDeriv_coord, partialDeriv_coord]
        fin_cases a <;> simp
      have hrow1 : ∀ a : Fin 3, B 1 a = if a = 1 then 1 else 0 := fun a ↦ by
        simp only [B, velJacobian_apply, velPartial_apply]
        have hfun : (fun v' : Fin 3 → ℝ ↦ f 1 (X 0 0) v' 0) = fun v' ↦ v' 1 := by
          ext v'; simp [f, hX0]
        rw [hfun, partialDeriv_coord]
      fin_cases i <;> fin_cases j <;> simp [hrow0, hrow1, G]
    refine le_antisymm (by simpa [Fintype.card_fin] using B.rank_le_card_height) ?_
    calc 1 + 1 = Fintype.card (Fin 2) := (Fintype.card_fin 2).symm
      _ = (1 : Matrix (Fin 2) (Fin 2) ℝ).rank := Matrix.rank_one.symm
      _ = (B * G).rank := by rw [hBG]
      _ ≤ B.rank := Matrix.rank_mul_le_left B G
  have hrank_X : (posParamJacobian X 0 0).rank = 2 := by
    let J := posParamJacobian X 0 0
    let L : Matrix (Fin 2) (Fin 3) ℝ := ![ ![1, 0, 0], ![0, 1, 0] ]
    have hLJ : L * J = 1 := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      have hcol : ∀ (a : Fin 3) (r : Fin 2), J a r =
          if a = 0 ∧ r = 0 then 1 else if a = 1 ∧ r = 1 then 1 else 0 := fun a r ↦ by
        simp only [J, posParamJacobian_apply, posParamPartial_apply]
        rcases a with ⟨a, ha⟩
        interval_cases a
        · have hf0 : (fun q' : Fin 2 → ℝ ↦ X q' 0 ⟨0, ha⟩) = fun q' ↦ q' 0 := by ext q'; simp [X]
          rw [hf0, partialDeriv_coord]; fin_cases r <;> simp
        · have hf1 : (fun q' : Fin 2 → ℝ ↦ X q' 0 ⟨1, ha⟩) = fun q' ↦ q' 1 := by ext q'; simp [X]
          rw [hf1, partialDeriv_coord]; fin_cases r <;> simp
        · have hf2 : (fun q' : Fin 2 → ℝ ↦ X q' 0 ⟨2, ha⟩) = fun q' ↦ q' 0 * q' 0 := by
            ext q'; simp [X, sq]
          rw [hf2, partialDeriv_mul r (hcoord2 0) (hcoord2 0), partialDeriv_coord]
          fin_cases r <;> simp
      fin_cases i <;> fin_cases j <;> simp [hcol, L]
    refine le_antisymm (by simpa [Fintype.card_fin] using J.rank_le_card_width) ?_
    calc 2 = Fintype.card (Fin 2) := (Fintype.card_fin 2).symm
      _ = (1 : Matrix (Fin 2) (Fin 2) ℝ).rank := Matrix.rank_one.symm
      _ = (L * J).rank := by rw [hLJ]
      _ ≤ J.rank := Matrix.rank_mul_le_right L J
  exact ⟨f, ψ, X, 0, 0, 0, rfl, hrank_f, hrank_X, hint, hf_kin, hψ, hX,
    rank_velJacobian_reducedConstraint_eq f ψ X rfl hrank_f hrank_X hint hf_kin hψ hX⟩

/-- Reduced velocity `lagrangianVel` evaluated after substituting dependent velocities
`v_{m+\nu} = \alpha_\nu(q, v_m, t)`. -/
noncomputable def explicitVel {m κ : ℕ} (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) : Fin D → ℝ :=
  lagrangianVel X q (Fin.addCases v_m fun ν ↦ α ν q v_m t) t

theorem explicitVel_def {m κ : ℕ} (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) :
    explicitVel X α q v_m t =
      lagrangianVel X q (Fin.addCases v_m fun ν ↦ α ν q v_m t) t := by rfl

@[simp] theorem explicitVel_apply {m κ : ℕ} (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) (a : Fin D) :
    explicitVel X α q v_m t a =
      ∑ r : Fin m, posParamPartial X q t (Fin.castAdd κ r) a * v_m r +
      ∑ ν : Fin κ, posParamPartial X q t (Fin.natAdd m ν) a * α ν q v_m t +
      timeParamPartial X q t a := by
  simp only [explicitVel_def, lagrangianVel_apply, Fin.sum_univ_add,
    Fin.addCases_left, Fin.addCases_right]

/-- A velocity vector `v : Fin (m + κ) → ℝ` satisfies `explicitConstraint α ν q v t = 0` for all
`ν` if and only if `v = Fin.addCases (projFirst m κ v) (fun ν ↦ α ν q (projFirst m κ v) t)`. -/
theorem explicitConstraint_eq_zero_iff {m κ : ℕ}
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q v : Fin (m + κ) → ℝ) (t : ℝ) :
    (∀ ν : Fin κ, explicitConstraint α ν q v t = 0) ↔
      v = Fin.addCases (projFirst m κ v) (fun ν ↦ α ν q (projFirst m κ v) t) := by
  constructor
  · intro h
    ext i
    induction i using Fin.addCases with
    | left r => simp [Fin.addCases_left, projFirst_apply]
    | right ν =>
      have hν := h ν
      simp only [explicitConstraint_apply, sub_eq_zero] at hν
      simp [Fin.addCases_right, hν]
  · intro h ν
    have hν := congrFun h (Fin.natAdd m ν)
    simp only [Fin.addCases_right] at hν
    simp [explicitConstraint_apply, hν]

/-- If `reducedConstraint f X` is solved explicitly by `α`, then `explicitVel` coincides with
`lagrangianVel` along every constraint-compatible trajectory. -/
theorem explicitVel_eq_lagrangianVel {m κ : ℕ}
    (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    {q v : Fin (m + κ) → ℝ} {t : ℝ}
    (h : ∀ ν : Fin κ, explicitConstraint α ν q v t = 0) :
    explicitVel X α q (projFirst m κ v) t = lagrangianVel X q v t := by
  rw [explicitVel_def, ← (explicitConstraint_eq_zero_iff α q v t).mp h]

end HolonomicReduction

section LinearAndAffineConstraints

variable {D n m κ : ℕ}

/-- Linear ambient kinematic constraint `f_{h+j}(X, \dot{X}, t) = \eta_j(X, t) \cdot \dot{X} +
\theta_j(X, t)`. -/
def linearAmbientConstraint (η : Fin κ → (Fin D → ℝ) → ℝ → Fin D → ℝ)
    (θ : Fin κ → (Fin D → ℝ) → ℝ → ℝ) :
    Fin κ → (Fin D → ℝ) → (Fin D → ℝ) → ℝ → ℝ :=
  fun j X v t ↦ dotProduct (η j X t) v + θ j X t

@[simp] theorem linearAmbientConstraint_apply
    (η : Fin κ → (Fin D → ℝ) → ℝ → Fin D → ℝ) (θ : Fin κ → (Fin D → ℝ) → ℝ → ℝ)
    (j : Fin κ) (X v : Fin D → ℝ) (t : ℝ) :
    linearAmbientConstraint η θ j X v t = dotProduct (η j X t) v + θ j X t := by rfl

/-- Induced linear coefficients `\sigma_{j,i}(q, t) = \eta_j(X(q,t), t) \cdot \partial_{q_i} X`.
-/
noncomputable def reducedLinearSigma (η : Fin κ → (Fin D → ℝ) → ℝ → Fin D → ℝ)
    (X : (Fin n → ℝ) → ℝ → Fin D → ℝ) (j : Fin κ) (i : Fin n) (q : Fin n → ℝ) (t : ℝ) : ℝ :=
  dotProduct (η j (X q t) t) (posParamPartial X q t i)

@[simp] theorem reducedLinearSigma_apply (η : Fin κ → (Fin D → ℝ) → ℝ → Fin D → ℝ)
    (X : (Fin n → ℝ) → ℝ → Fin D → ℝ) (j : Fin κ) (i : Fin n) (q : Fin n → ℝ) (t : ℝ) :
    reducedLinearSigma η X j i q t = dotProduct (η j (X q t) t) (posParamPartial X q t i) := by
  rfl

/-- Induced affine coefficients `\zeta_j(q, t) = \eta_j(X(q,t), t) \cdot \partial_t X +
\theta_j(X(q,t), t)`. -/
noncomputable def reducedLinearZeta (η : Fin κ → (Fin D → ℝ) → ℝ → Fin D → ℝ)
    (θ : Fin κ → (Fin D → ℝ) → ℝ → ℝ) (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    (j : Fin κ) (q : Fin n → ℝ) (t : ℝ) : ℝ :=
  dotProduct (η j (X q t) t) (timeParamPartial X q t) + θ j (X q t) t

@[simp] theorem reducedLinearZeta_apply (η : Fin κ → (Fin D → ℝ) → ℝ → Fin D → ℝ)
    (θ : Fin κ → (Fin D → ℝ) → ℝ → ℝ) (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    (j : Fin κ) (q : Fin n → ℝ) (t : ℝ) :
    reducedLinearZeta η θ X j q t =
      dotProduct (η j (X q t) t) (timeParamPartial X q t) + θ j (X q t) t := by rfl

/-- Reduction of `linearAmbientConstraint` under `X(q, t)` matches `Dynamics.linearConstraint`
with coefficients `reducedLinearSigma` and `reducedLinearZeta`. -/
theorem linearAmbientConstraint_reduced_eq (η : Fin κ → (Fin D → ℝ) → ℝ → Fin D → ℝ)
    (θ : Fin κ → (Fin D → ℝ) → ℝ → ℝ) (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    (j : Fin κ) (q v : Fin n → ℝ) (t : ℝ) :
    linearAmbientConstraint η θ j (X q t) (lagrangianVel X q v t) t =
      linearConstraint (fun j' i q' t' ↦ reducedLinearSigma η X j' i q' t')
        (reducedLinearZeta η θ X) j q v t := by
  simp only [linearAmbientConstraint_apply, linearConstraint_apply, reducedLinearSigma_apply,
    reducedLinearZeta_apply, dotProduct, lagrangianVel_apply, Finset.mul_sum, mul_add]
  rw [Finset.sum_add_distrib, Finset.sum_comm, add_assoc]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) rfl
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- Explicit linear constraint functions `\alpha_\nu(q, v_m, t) = \sum_{j=1}^m \alpha_{\nu,j}(q,t)
v_{m,j} + \beta_\nu(q,t)`. -/
def explicitLinearAlpha (αMat : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (β : Fin κ → (Fin (m + κ) → ℝ) → ℝ → ℝ) :
    Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ :=
  fun ν q v_m t ↦ ∑ j : Fin m, αMat ν j q t * v_m j + β ν q t

@[simp] theorem explicitLinearAlpha_apply
    (αMat : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (β : Fin κ → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (ν : Fin κ) (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) :
    explicitLinearAlpha αMat β ν q v_m t = ∑ j : Fin m, αMat ν j q t * v_m j + β ν q t := by rfl

/-- Block-matrix resolution of linear constraints `\sum_i \sigma_{\nu,i} v_i + \zeta_\nu = 0`
into `explicitLinearAlpha` when the dependent `κ × κ` block `σ_dep` is invertible. -/
theorem explicitLinearAlpha_iff_linearConstraint
    (σ : Fin κ → Fin (m + κ) → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (ζ : Fin κ → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (q v : Fin (m + κ) → ℝ) (t : ℝ)
    (hdet : IsUnit (Matrix.of (fun ν μ : Fin κ ↦ σ ν (Fin.natAdd m μ) q t)).det) :
    let σDep : Matrix (Fin κ) (Fin κ) ℝ :=
      Matrix.of fun ν μ ↦ σ ν (Fin.natAdd m μ) q t
    let σInd : Matrix (Fin κ) (Fin m) ℝ :=
      Matrix.of fun ν j ↦ σ ν (Fin.castAdd κ j) q t
    let αMat : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ :=
      fun ν j _ _ ↦ -(σDep⁻¹ * σInd) ν j
    let β : Fin κ → (Fin (m + κ) → ℝ) → ℝ → ℝ :=
      fun ν _ _ ↦ -(σDep⁻¹).mulVec (fun μ ↦ ζ μ q t) ν
    (∀ ν : Fin κ, linearConstraint σ ζ ν q v t = 0) ↔
      (∀ ν : Fin κ, explicitConstraint (explicitLinearAlpha αMat β) ν q v t = 0) := by
  intro σDep σInd αMat β
  have hinv : σDep⁻¹ * σDep = 1 := Matrix.nonsing_inv_mul σDep hdet
  have hinvmul : σDep * σDep⁻¹ = 1 := Matrix.mul_nonsing_inv σDep hdet
  constructor
  · intro h ν
    have heq : σDep.mulVec (projLast m κ v) =
        -(σInd.mulVec (projFirst m κ v) + fun μ ↦ ζ μ q t) := by
      ext μ
      have hμ := h μ
      simp only [linearConstraint_apply, Fin.sum_univ_add] at hμ
      simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, Pi.add_apply, σDep, σInd,
        Matrix.of_apply, projLast_apply, projFirst_apply]
      linarith
    have hsol := congrArg σDep⁻¹.mulVec heq
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.mulVec_neg,
      Matrix.mulVec_add, Matrix.mulVec_mulVec] at hsol
    have hν := congrFun hsol ν
    simp only [explicitConstraint_apply, explicitLinearAlpha_apply, projLast_apply,
      projFirst_apply, αMat, β, Matrix.mulVec, dotProduct, Pi.neg_apply, Pi.add_apply,
      neg_mul, Finset.sum_neg_distrib] at hν ⊢
    linarith [hν]
  · intro h ν
    have heq : projLast m κ v =
        -((σDep⁻¹ * σInd).mulVec (projFirst m κ v) + σDep⁻¹.mulVec (fun μ ↦ ζ μ q t)) := by
      ext μ
      have hμ := h μ
      simp only [explicitConstraint_apply, explicitLinearAlpha_apply, αMat, β,
        Matrix.mulVec, dotProduct, Pi.neg_apply, Pi.add_apply, projLast_apply, projFirst_apply,
        neg_mul, Finset.sum_neg_distrib, sub_eq_zero] at hμ ⊢
      linarith [hμ]
    have hmul := congrArg σDep.mulVec heq
    rw [Matrix.mulVec_neg, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hinvmul, Matrix.one_mul,
      Matrix.one_mulVec] at hmul
    have hν := congrFun hmul ν
    simp only [linearConstraint_apply, Fin.sum_univ_add]
    have hline : σDep.mulVec (projLast m κ v) ν +
        σInd.mulVec (projFirst m κ v) ν + ζ ν q t = 0 := by
      rw [hν]; simp only [Pi.neg_apply, Pi.add_apply]; ring
    simp only [Matrix.mulVec, dotProduct, σDep, σInd, Matrix.of_apply, projLast_apply,
      projFirst_apply] at hline ⊢
    linarith [hline]

/-- Affine nonholonomic constraint of degree `p : ℕ`:
`\sigma_i(q, t) + \sum_{j=1}^n \zeta_{i,j}(q, t) v_j^p = 0`. -/
def affineDegreeConstraint (p : ℕ)
    (σ : Fin κ → (Fin n → ℝ) → ℝ → ℝ)
    (ζ : Fin κ → Fin n → (Fin n → ℝ) → ℝ → ℝ) :
    Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ :=
  fun i q v t ↦ σ i q t + ∑ j : Fin n, ζ i j q t * v j ^ p

@[simp] theorem affineDegreeConstraint_apply (p : ℕ)
    (σ : Fin κ → (Fin n → ℝ) → ℝ → ℝ)
    (ζ : Fin κ → Fin n → (Fin n → ℝ) → ℝ → ℝ)
    (i : Fin κ) (q v : Fin n → ℝ) (t : ℝ) :
    affineDegreeConstraint p σ ζ i q v t = σ i q t + ∑ j : Fin n, ζ i j q t * v j ^ p := by rfl

/-- Explicit power-root resolution for decoupled degree-`p` affine constraints,
covering both odd and even `p ≥ 1`. -/
theorem affineDegreeConstraint_decoupled_iff {p : ℕ} (hp : 1 ≤ p)
    (αMat : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (β : Fin κ → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (q v : Fin (m + κ) → ℝ) (t : ℝ) :
    (∀ ν : Fin κ,
      v (Fin.natAdd m ν) ^ p =
        ∑ j : Fin m, αMat ν j q t * v (Fin.castAdd κ j) ^ p + β ν q t) ↔
      (∀ ν : Fin κ,
        let rhs := ∑ j : Fin m, αMat ν j q t * v (Fin.castAdd κ j) ^ p + β ν q t
        if Even p then 0 ≤ rhs ∧
          (v (Fin.natAdd m ν) = rhs ^ ((1 : ℝ) / p) ∨
            v (Fin.natAdd m ν) = -rhs ^ ((1 : ℝ) / p))
        else (0 ≤ rhs → v (Fin.natAdd m ν) = rhs ^ ((1 : ℝ) / p)) ∧
          (rhs < 0 → v (Fin.natAdd m ν) = -(-rhs) ^ ((1 : ℝ) / p))) := by
  refine forall_congr' fun ν ↦ ?_
  dsimp only
  set rhs := ∑ j : Fin m, αMat ν j q t * v (Fin.castAdd κ j) ^ p + β ν q t
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinv_rpow : ∀ {x : ℝ}, 0 ≤ x → (x ^ ((1 : ℝ) / p)) ^ p = x := fun {x} hx ↦ by
    rw [← Real.rpow_natCast (x ^ ((1 : ℝ) / p)) p, ← Real.rpow_mul hx, one_div_mul_cancel hp0,
      Real.rpow_one]
  have hrpow_inv : ∀ {x : ℝ}, 0 ≤ x → (x ^ p) ^ ((1 : ℝ) / p) = x := fun {x} hx ↦ by
    rw [← Real.rpow_natCast x p, ← Real.rpow_mul hx, mul_one_div_cancel hp0, Real.rpow_one]
  split_ifs with heven
  · constructor
    · intro h
      have h0 : 0 ≤ rhs := by rw [← h]; exact heven.pow_nonneg _
      refine ⟨h0, ?_⟩
      by_cases hv : 0 ≤ v (Fin.natAdd m ν)
      · left; rw [← h, hrpow_inv hv]
      · right
        have hnv : 0 ≤ -v (Fin.natAdd m ν) := by linarith
        have hneg : (-v (Fin.natAdd m ν)) ^ p = rhs := by rw [heven.neg_pow, h]
        linarith [hrpow_inv hnv, congrArg (· ^ ((1 : ℝ) / p)) hneg]
    · rintro ⟨_, h1 | h2⟩
      · rw [h1, hinv_rpow ‹0 ≤ rhs›]
      · rw [h2, heven.neg_pow, hinv_rpow ‹0 ≤ rhs›]
  · have hodd : Odd p := Nat.not_even_iff_odd.mp heven
    constructor
    · intro h
      refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
      · have hv0 : 0 ≤ v (Fin.natAdd m ν) := by
          by_contra hlt
          push Not at hlt
          have hpow : v (Fin.natAdd m ν) ^ p < 0 := hodd.pow_neg_iff.mpr hlt
          linarith
        rw [← h, hrpow_inv hv0]
      · have hv0 : v (Fin.natAdd m ν) < 0 := by
          by_contra hge
          push Not at hge
          have hpow : 0 ≤ v (Fin.natAdd m ν) ^ p := pow_nonneg hge p
          linarith
        have hneg : (-v (Fin.natAdd m ν)) ^ p = -rhs := by rw [hodd.neg_pow, h]
        linarith [hrpow_inv (le_of_lt (neg_pos.mpr hv0)), congrArg (· ^ ((1 : ℝ) / p)) hneg]
    · rintro ⟨hge, hlt⟩
      by_cases hr : 0 ≤ rhs
      · rw [hge hr, hinv_rpow hr]
      · have hnr : 0 ≤ -rhs := by linarith
        rw [hlt (lt_of_not_ge hr), hodd.neg_pow, hinv_rpow hnr, neg_neg]

/-- Block-matrix reduction of degree-`p` affine constraints into decoupled
explicit `p`-th power equations whenever the dependent `κ × κ` block `ζ_dep` is invertible. -/
theorem affineDegreeConstraint_iff_decoupled (p : ℕ)
    (σ : Fin κ → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (ζ : Fin κ → Fin (m + κ) → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (q v : Fin (m + κ) → ℝ) (t : ℝ)
    (hdet : IsUnit (Matrix.of (fun ν μ : Fin κ ↦ ζ ν (Fin.natAdd m μ) q t)).det) :
    let ζDep : Matrix (Fin κ) (Fin κ) ℝ :=
      Matrix.of fun ν μ ↦ ζ ν (Fin.natAdd m μ) q t
    let ζInd : Matrix (Fin κ) (Fin m) ℝ :=
      Matrix.of fun ν j ↦ ζ ν (Fin.castAdd κ j) q t
    let αMat : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ :=
      fun ν j _ _ ↦ -(ζDep⁻¹ * ζInd) ν j
    let β : Fin κ → (Fin (m + κ) → ℝ) → ℝ → ℝ :=
      fun ν _ _ ↦ -(ζDep⁻¹).mulVec (fun μ ↦ σ μ q t) ν
    (∀ i : Fin κ, affineDegreeConstraint p σ ζ i q v t = 0) ↔
      (∀ ν : Fin κ,
        v (Fin.natAdd m ν) ^ p =
          ∑ j : Fin m, αMat ν j q t * v (Fin.castAdd κ j) ^ p + β ν q t) := by
  intro ζDep ζInd αMat β
  have hlin : (∀ i : Fin κ, affineDegreeConstraint p σ ζ i q v t = 0) ↔
      (∀ i : Fin κ, linearConstraint ζ σ i q (fun j ↦ v j ^ p) t = 0) :=
    forall_congr' fun i ↦ by
      simp only [affineDegreeConstraint_apply, linearConstraint_apply, add_comm]
  have heq := explicitLinearAlpha_iff_linearConstraint ζ σ q (fun j ↦ v j ^ p) t hdet
  dsimp only at heq
  rw [hlin, heq]
  refine forall_congr' fun ν ↦ ?_
  simp only [explicitConstraint_apply, explicitLinearAlpha_apply, projFirst_apply, sub_eq_zero]
  rfl

/-- Combined power-root resolution of `\label{constraff}` under invertible dependent `ζ`-block for
all degrees `p ≥ 1`, bridging `affineDegreeConstraint` to the repaired explicit form of
`\label{constrexplaff}`. -/
theorem affineDegreeConstraint_iff_root {p : ℕ} (hp : 1 ≤ p)
    (σ : Fin κ → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (ζ : Fin κ → Fin (m + κ) → (Fin (m + κ) → ℝ) → ℝ → ℝ)
    (q v : Fin (m + κ) → ℝ) (t : ℝ)
    (hdet : IsUnit (Matrix.of (fun ν μ : Fin κ ↦ ζ ν (Fin.natAdd m μ) q t)).det) :
    let ζDep : Matrix (Fin κ) (Fin κ) ℝ :=
      Matrix.of fun ν μ ↦ ζ ν (Fin.natAdd m μ) q t
    let ζInd : Matrix (Fin κ) (Fin m) ℝ :=
      Matrix.of fun ν j ↦ ζ ν (Fin.castAdd κ j) q t
    let αMat : Fin κ → Fin m → (Fin (m + κ) → ℝ) → ℝ → ℝ :=
      fun ν j _ _ ↦ -(ζDep⁻¹ * ζInd) ν j
    let β : Fin κ → (Fin (m + κ) → ℝ) → ℝ → ℝ :=
      fun ν _ _ ↦ -(ζDep⁻¹).mulVec (fun μ ↦ σ μ q t) ν
    (∀ i : Fin κ, affineDegreeConstraint p σ ζ i q v t = 0) ↔
      (∀ ν : Fin κ,
        let rhs := ∑ j : Fin m, αMat ν j q t * v (Fin.castAdd κ j) ^ p + β ν q t
        if Even p then 0 ≤ rhs ∧
          (v (Fin.natAdd m ν) = rhs ^ ((1 : ℝ) / p) ∨
            v (Fin.natAdd m ν) = -rhs ^ ((1 : ℝ) / p))
        else (0 ≤ rhs → v (Fin.natAdd m ν) = rhs ^ ((1 : ℝ) / p)) ∧
          (rhs < 0 → v (Fin.natAdd m ν) = -(-rhs) ^ ((1 : ℝ) / p))) := by
  intro ζDep ζInd αMat β
  exact (affineDegreeConstraint_iff_decoupled p σ ζ q v t hdet).trans
    (affineDegreeConstraint_decoupled_iff hp αMat β q v t)

end LinearAndAffineConstraints

end Papers.arxiv_2305_17136
