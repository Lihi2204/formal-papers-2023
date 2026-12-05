module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Orvieto, "An Accelerated Lyapunov
   Function for Polyak's Heavy-Ball on Convex Quadratics", arXiv:2301.05799 (v1),
   https://arxiv.org/abs/2301.05799. Original paper copyright (c) 2023 Antonio Orvieto, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Papers.arxiv_2301_05799.QuadraticsAndAlgorithms

import PaperLib.Analysis.Matrix.HurwitzLyapunov
import PaperLib.Optimization.Control.Controllability.Gramian
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Continuous-Time Harmonic Oscillator Energy, Linear Lyapunov Equations, and Su–Boyd Functional

Harmonic oscillator phase-space matrices and energy invariants, continuous-time linear Lyapunov
equations (with counterexamples to omitting positive definiteness or assuming Hurwitz equivalence
for marginal stability, plus sharp Hurwitz and marginal-stability theorems), and the Su–Boyd–Candès
Lyapunov functional bridge to quadratic pendulum energy for Antonio Orvieto, *An Accelerated
Lyapunov Function for Polyak's Heavy-Ball on Convex Quadratics* (`arXiv:2301.05799v1`), Section 2.1.

## Main declarations

* **Harmonic oscillator & pendulum energy**: `IsHarmonicOscillatorSolOn` (`_def`, `_iff`),
  `pendulumMatrix` (`_def`, `_inl_inl`, `_inl_inr`, `_inr_inl`, `_inr_inr`),
  `pendulumEnergyMatrix` (`_def`, `_inl_inl`, `_inl_inr`, `_inr_inl`, `_inr_inr`),
  `isSymm_pendulumEnergyMatrix`, `pendulumEnergyMatrix_mul_pendulumMatrix_add_transpose_mul`,
  `posSemidef_pendulumEnergyMatrix_iff`, `posDef_pendulumEnergyMatrix_iff`,
  `pendulumEnergy` (`_def`, `_apply`), `pendulumEnergy_eq_dotProduct_pendulumEnergyMatrix`,
  `hasDerivWithinAt_pendulumEnergy`, `pendulumEnergy_eq_of_isHarmonicOscillatorSolOn`,
  `isHarmonicOscillatorSolOn_iff_pendulumMatrix`.
* **Continuous-time linear Lyapunov equations**: `continuousLyapunovDrift` (`_def`, `_apply`),
  `hasDerivWithinAt_dotProduct_mulVec_of_lyapunov_eq`,
  `isLyapunovStable_continuousLyapunovDrift_of_posDef_posSemidef`,
  `isLyapunovStable_pendulumMatrix_of_posDef`,
  `not_isLyapunovStable_one_and_forall_posSemidef_exists_isSymm_lyapunov`,
  `isLyapunovStable_harmonicOscillator_and_not_exists_isSymm_lyapunov_one`,
  `isHurwitzStable_iff_forall_posDef_existsUnique_lyapunov`,
  `isHurwitzStable_iff_exists_posDef_lyapunov`, `exists_hurwitz_lyapunov_fin_two`.
* **Su–Boyd–Candès Lyapunov functional**: `suBoydLyapunov` (`_def`, `_apply`),
  `suBoydLyapunov_quadObj_two_eq_pendulumEnergy`.

## Source correspondence

From `main.tex`, Section 2.1
(`\label{sec:quadratic_invariants_cont}`, `lines 171–219`):
* First-order oscillator block system `u'' = -A u` (`lines 174–186`):
  `IsHarmonicOscillatorSolOn`, `pendulumMatrix`, `isHarmonicOscillatorSolOn_iff_pendulumMatrix`,
  `isLyapunovStable_pendulumMatrix_of_posDef`.
* Continuous-time linear Lyapunov equations (`\label{eq:lyapunov_eq_cont}`, `lines 187–196`):
  `continuousLyapunovDrift`, `hasDerivWithinAt_dotProduct_mulVec_of_lyapunov_eq`,
  `isLyapunovStable_continuousLyapunovDrift_of_posDef_posSemidef`,
  `not_isLyapunovStable_one_and_forall_posSemidef_exists_isSymm_lyapunov`,
  `isLyapunovStable_harmonicOscillator_and_not_exists_isSymm_lyapunov_one`,
  `isHurwitzStable_iff_forall_posDef_existsUnique_lyapunov`,
  `isHurwitzStable_iff_exists_posDef_lyapunov`, `exists_hurwitz_lyapunov_fin_two`.
* Pendulum energy & Su–Boyd–Candès functional (`\label{eq:energy_continuous}`, `lines 198–218`):
  `pendulumEnergyMatrix`, `posSemidef_pendulumEnergyMatrix_iff`, `posDef_pendulumEnergyMatrix_iff`,
  `pendulumEnergy`,
  `hasDerivWithinAt_pendulumEnergy`, `pendulumEnergy_eq_of_isHarmonicOscillatorSolOn`,
  `suBoydLyapunov`, `suBoydLyapunov_quadObj_two_eq_pendulumEnergy`.

## Formalization notes

In Section 2.1 (`arXiv:2301.05799v1`, `lines 188–195`), the
printed biconditional for `y' = F y` omits positive definiteness of `P` and states equivalence
with marginal Lyapunov stability rather than asymptotic (Hurwitz) stability:
1. Without `P.PosDef`, `F = (1 : Matrix (Fin 2) (Fin 2) ℝ)` is Lyapunov unstable at `0`, yet for
   every `Q.PosSemidef`, `P = -(1 / 2 : ℝ) • Q` is symmetric and satisfies `P * F + Fᵀ * P = -Q`
   (`not_isLyapunovStable_one_and_forall_posSemidef_exists_isSymm_lyapunov`).
2. Even without `P.PosDef` on the forward side, `Matrix.harmonicOscillatorMatrix` on `Fin 2 → ℝ`
   is Lyapunov stable at `0`, yet admits no symmetric `P` solving
   `P * F + Fᵀ * P = -(1 : Matrix (Fin 2) (Fin 2) ℝ)` because `trace (P * F + Fᵀ * P) = 0 ≠ -2`
   (`isLyapunovStable_harmonicOscillator_and_not_exists_isSymm_lyapunov_one`).

Both sharp theorems are formalized: Hurwitz stability vs unique `P.PosDef` solvability for all
`Q.PosDef` (`isHurwitzStable_iff_forall_posDef_existsUnique_lyapunov`,
`isHurwitzStable_iff_exists_posDef_lyapunov`) and Lyapunov stability from `P.PosDef` and
`Q.PosSemidef` (`isLyapunovStable_continuousLyapunovDrift_of_posDef_posSemidef`).
-/

public section

noncomputable section

namespace Papers.arxiv_2301_05799

open Filter Function Matrix Metric Set Topology ODE
open scoped InnerProductSpace MatrixOrder

/-- A real function on a convex subset `S ⊆ ℝ` with nonpositive derivative within `S` at every
point of `S` is antitone on `S`. -/
theorem antitoneOn_of_hasDerivWithinAt_nonpos_convex {S : Set ℝ} (hSc : Convex ℝ S)
    {V V' : ℝ → ℝ} (hV : ∀ s ∈ S, HasDerivWithinAt V (V' s) S s) (hnonpos : ∀ s ∈ S, V' s ≤ 0) :
    AntitoneOn V S :=
  antitoneOn_of_hasDerivWithinAt_nonpos hSc (fun s hs ↦ (hV s hs).continuousWithinAt)
    (fun x hx ↦ (hV x (interior_subset hx)).mono interior_subset)
    fun x hx ↦ hnonpos x (interior_subset hx)

section HarmonicOscillatorAndPendulumMatrices

variable {ι : Type*} [DecidableEq ι]

/-- Phase-space drift block matrix `[0, 1; -A, 0]` on `ι ⊕ ι` for the linearized pendulum
`(u', v') = (v, -A u)`. -/
def pendulumMatrix (A : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks 0 1 (-A) 0

/-- Defining formula for `pendulumMatrix`. -/
theorem pendulumMatrix_def (A : Matrix ι ι ℝ) :
    pendulumMatrix A = Matrix.fromBlocks 0 1 (-A) 0 := by
  unfold pendulumMatrix; rfl

@[simp] theorem pendulumMatrix_inl_inl (A : Matrix ι ι ℝ) (i j : ι) :
    pendulumMatrix A (Sum.inl i) (Sum.inl j) = 0 := by
  rw [pendulumMatrix_def]; rfl
@[simp] theorem pendulumMatrix_inl_inr (A : Matrix ι ι ℝ) (i j : ι) :
    pendulumMatrix A (Sum.inl i) (Sum.inr j) = (1 : Matrix ι ι ℝ) i j := by
  rw [pendulumMatrix_def]; rfl
@[simp] theorem pendulumMatrix_inr_inl (A : Matrix ι ι ℝ) (i j : ι) :
    pendulumMatrix A (Sum.inr i) (Sum.inl j) = -A i j := by
  rw [pendulumMatrix_def]; rfl
@[simp] theorem pendulumMatrix_inr_inr (A : Matrix ι ι ℝ) (i j : ι) :
    pendulumMatrix A (Sum.inr i) (Sum.inr j) = 0 := by
  rw [pendulumMatrix_def]; rfl

/-- Phase-space energy block matrix `[A, 0; 0, 1]` on `ι ⊕ ι` representing twice the Hamiltonian
energy of the linearized pendulum. -/
def pendulumEnergyMatrix (A : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks A 0 0 1

/-- Defining formula for `pendulumEnergyMatrix`. -/
theorem pendulumEnergyMatrix_def (A : Matrix ι ι ℝ) :
    pendulumEnergyMatrix A = Matrix.fromBlocks A 0 0 1 := by
  unfold pendulumEnergyMatrix; rfl

@[simp] theorem pendulumEnergyMatrix_inl_inl (A : Matrix ι ι ℝ) (i j : ι) :
    pendulumEnergyMatrix A (Sum.inl i) (Sum.inl j) = A i j := by
  rw [pendulumEnergyMatrix_def]; rfl
@[simp] theorem pendulumEnergyMatrix_inl_inr (A : Matrix ι ι ℝ) (i j : ι) :
    pendulumEnergyMatrix A (Sum.inl i) (Sum.inr j) = 0 := by
  rw [pendulumEnergyMatrix_def]; rfl
@[simp] theorem pendulumEnergyMatrix_inr_inl (A : Matrix ι ι ℝ) (i j : ι) :
    pendulumEnergyMatrix A (Sum.inr i) (Sum.inl j) = 0 := by
  rw [pendulumEnergyMatrix_def]; rfl
@[simp] theorem pendulumEnergyMatrix_inr_inr (A : Matrix ι ι ℝ) (i j : ι) :
    pendulumEnergyMatrix A (Sum.inr i) (Sum.inr j) = (1 : Matrix ι ι ℝ) i j := by
  rw [pendulumEnergyMatrix_def]; rfl

/-- When `A` is symmetric, `pendulumEnergyMatrix A` is symmetric. -/
theorem isSymm_pendulumEnergyMatrix {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    (pendulumEnergyMatrix A).IsSymm := by
  rw [IsSymm, pendulumEnergyMatrix_def, Matrix.fromBlocks_transpose, hA.eq,
    Matrix.transpose_zero, Matrix.transpose_one]

/-- `pendulumEnergyMatrix A` is positive semidefinite if and only if `A` is positive
semidefinite. -/
theorem posSemidef_pendulumEnergyMatrix_iff [Finite ι]
    (A : Matrix ι ι ℝ) :
    (pendulumEnergyMatrix A).PosSemidef ↔ A.PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Invertible (1 : Matrix ι ι ℝ) := invertibleOne
  have hfrom := PosDef.fromBlocks₂₂ A (0 : Matrix ι ι ℝ) (PosDef.one : (1 : Matrix ι ι ℝ).PosDef)
  simpa [pendulumEnergyMatrix_def] using hfrom

/-- `pendulumEnergyMatrix A` is positive definite if and only if `A` is positive definite. -/
theorem posDef_pendulumEnergyMatrix_iff [Finite ι]
    (A : Matrix ι ι ℝ) :
    (pendulumEnergyMatrix A).PosDef ↔ A.PosDef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.posDef_iff_dotProduct_mulVec]
  have hherm : (pendulumEnergyMatrix A).IsHermitian ↔ A.IsHermitian :=
    ⟨fun h ↦ by ext i j; simpa [Matrix.conjTranspose_apply, pendulumEnergyMatrix_def] using
        congrFun (congrFun h (Sum.inl i)) (Sum.inl j),
     fun h ↦ by
       ext i j
       rcases i with i | i <;> rcases j with j | j <;>
         simp [Matrix.conjTranspose_apply, pendulumEnergyMatrix_def, Matrix.one_apply, eq_comm]
       simpa [Matrix.conjTranspose_apply] using congrFun (congrFun h j) i⟩
  have hquad : ∀ z : ι ⊕ ι → ℝ, star z ⬝ᵥ (pendulumEnergyMatrix A *ᵥ z) =
      (z ∘ Sum.inl) ⬝ᵥ (A *ᵥ (z ∘ Sum.inl)) + (z ∘ Sum.inr) ⬝ᵥ (z ∘ Sum.inr) := fun z ↦ by
    conv_lhs => arg 2; rw [← Sum.elim_comp_inl_inr z, pendulumEnergyMatrix_def,
      Matrix.fromBlocks_mulVec]
    simp [dotProduct, Fintype.sum_sum_type, star_trivial]
  refine and_congr hherm ⟨fun hpos x hx ↦ ?_, fun hpos z hz ↦ ?_⟩
  · have h1 := hpos (x := Sum.elim x 0) fun h0 ↦ hx (funext fun i ↦ congrFun h0 (Sum.inl i))
    rw [hquad] at h1; simpa [Function.comp_def] using h1
  · rw [hquad]
    have hnn : ∀ w : ι → ℝ, 0 ≤ w ⬝ᵥ (A *ᵥ w) := fun w ↦ by
      by_cases hw : w = 0; · simp [hw]
      · exact (hpos hw).le
    have hv_nn : 0 ≤ (z ∘ Sum.inr) ⬝ᵥ (z ∘ Sum.inr) := by
      simpa [star_trivial] using dotProduct_self_star_nonneg (z ∘ Sum.inr)
    by_cases hu : z ∘ Sum.inl = 0
    · have hv : z ∘ Sum.inr ≠ 0 := fun hv0 ↦ hz <| funext fun k ↦ by
        rcases k with i | i; exacts [congrFun hu i, congrFun hv0 i]
      have hv_pos : 0 < (z ∘ Sum.inr) ⬝ᵥ (z ∘ Sum.inr) := by
        simpa [star_trivial] using dotProduct_self_star_pos_iff.2 hv
      linarith [hnn (z ∘ Sum.inl)]
    · have hu_pos : 0 < (z ∘ Sum.inl) ⬝ᵥ (A *ᵥ (z ∘ Sum.inl)) := by
        simpa [star_trivial] using hpos hu
      linarith

end HarmonicOscillatorAndPendulumMatrices

section PendulumEnergyAndOscillatorBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Solution predicate for the continuous-time vector harmonic oscillator `u''(t) = -A u(t)` in
first-order form `(u, du)` on `EuclideanSpace ℝ ι` within `S ⊆ ℝ`. -/
def IsHarmonicOscillatorSolOn (S : Set ℝ) (A : Matrix ι ι ℝ)
    (u du : ℝ → EuclideanSpace ℝ ι) : Prop :=
  ∀ t ∈ S, HasDerivWithinAt u (du t) S t ∧ HasDerivWithinAt du (-A.toEuclideanLin (u t)) S t

/-- Defining formula for `IsHarmonicOscillatorSolOn`. -/
theorem isHarmonicOscillatorSolOn_def (S : Set ℝ) (A : Matrix ι ι ℝ)
    (u du : ℝ → EuclideanSpace ℝ ι) :
    IsHarmonicOscillatorSolOn S A u du =
      (∀ t ∈ S, HasDerivWithinAt u (du t) S t ∧
        HasDerivWithinAt du (-A.toEuclideanLin (u t)) S t) := by
  unfold IsHarmonicOscillatorSolOn; rfl

@[simp, grind =]
theorem isHarmonicOscillatorSolOn_iff {S : Set ℝ} {A : Matrix ι ι ℝ}
    {u du : ℝ → EuclideanSpace ℝ ι} :
    IsHarmonicOscillatorSolOn S A u du ↔
      ∀ t ∈ S, HasDerivWithinAt u (du t) S t ∧
        HasDerivWithinAt du (-A.toEuclideanLin (u t)) S t := by
  rw [isHarmonicOscillatorSolOn_def]

/-- Homogeneous (`Q = 0`) continuous-time Lyapunov equation
`pendulumEnergyMatrix A * pendulumMatrix A + (pendulumMatrix A)ᵀ * pendulumEnergyMatrix A = 0`
when `A` is symmetric. -/
theorem pendulumEnergyMatrix_mul_pendulumMatrix_add_transpose_mul {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) :
    pendulumEnergyMatrix A * pendulumMatrix A +
        (pendulumMatrix A)ᵀ * pendulumEnergyMatrix A = 0 := by
  rw [pendulumEnergyMatrix_def, pendulumMatrix_def, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
  simp [hA.eq]

/-- Twice the total energy (Hamiltonian) `⟪u, A.toEuclideanLin u⟫_ℝ + ‖v‖ ^ 2` of the linearized
pendulum in phase space. -/
def pendulumEnergy (A : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) : ℝ :=
  ⟪u, A.toEuclideanLin u⟫_ℝ + ‖v‖ ^ 2

/-- Defining formula for `pendulumEnergy`. -/
theorem pendulumEnergy_def (A : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    pendulumEnergy A u v = ⟪u, A.toEuclideanLin u⟫_ℝ + ‖v‖ ^ 2 := by
  unfold pendulumEnergy; rfl

@[simp, grind =]
theorem pendulumEnergy_apply (A : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    pendulumEnergy A u v = ⟪u, A.toEuclideanLin u⟫_ℝ + ‖v‖ ^ 2 := by
  rw [pendulumEnergy_def]

private lemma inner_toEuclideanLin_eq_dotProduct (A : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) :=
  Matrix.inner_toEuclideanCLM A u v

/-- Quadratic-form representation of `pendulumEnergy` via `pendulumEnergyMatrix`:
`pendulumEnergy A u v` equals
`Sum.elim u.ofLp v.ofLp ⬝ᵥ (pendulumEnergyMatrix A *ᵥ Sum.elim u.ofLp v.ofLp)`. -/
theorem pendulumEnergy_eq_dotProduct_pendulumEnergyMatrix (A : Matrix ι ι ℝ)
    (u v : EuclideanSpace ℝ ι) :
    pendulumEnergy A u v =
      Sum.elim u.ofLp v.ofLp ⬝ᵥ (pendulumEnergyMatrix A *ᵥ Sum.elim u.ofLp v.ofLp) := by
  rw [pendulumEnergy_def, pendulumEnergyMatrix_def, Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, Matrix.one_mulVec, add_zero, zero_add,
    sumElim_dotProduct_sumElim, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hv : ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq v
  rw [inner_toEuclideanLin_eq_dotProduct, hv]

/-- Conservation (`d/dt = 0`) of `pendulumEnergy` along any solution `(u, du)` of
`IsHarmonicOscillatorSolOn` when `A` is symmetric. -/
theorem hasDerivWithinAt_pendulumEnergy {S : Set ℝ} {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    {u du : ℝ → EuclideanSpace ℝ ι} (hu : IsHarmonicOscillatorSolOn S A u du) {t : ℝ}
    (ht : t ∈ S) :
    HasDerivWithinAt (fun s ↦ pendulumEnergy A (u s) (du s)) 0 S t := by
  obtain ⟨hut, hdut⟩ := hu t ht
  have hTu : HasDerivWithinAt (fun s ↦ A.toEuclideanLin (u s)) (A.toEuclideanLin (du t)) S t :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A).hasFDerivAt.comp_hasDerivWithinAt t hut
  have hsymm : ⟪u t, A.toEuclideanLin (du t)⟫_ℝ = ⟪du t, A.toEuclideanLin (u t)⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]
  refine ((hut.inner ℝ hTu).add hdut.norm_sq).congr_deriv ?_
  rw [hsymm, inner_neg_right]
  ring

/-- Constancy of `pendulumEnergy` along any solution `(u, du)` of
`IsHarmonicOscillatorSolOn` on a convex time domain `S ⊆ ℝ` when `A` is symmetric. -/
theorem pendulumEnergy_eq_of_isHarmonicOscillatorSolOn {S : Set ℝ} (hSc : Convex ℝ S)
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) {u du : ℝ → EuclideanSpace ℝ ι}
    (hu : IsHarmonicOscillatorSolOn S A u du) {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) :
    pendulumEnergy A (u s) (du s) = pendulumEnergy A (u t) (du t) := by
  have hanti1 : AntitoneOn (fun τ ↦ pendulumEnergy A (u τ) (du τ)) S :=
    antitoneOn_of_hasDerivWithinAt_nonpos_convex hSc
      (fun τ hτ ↦ hasDerivWithinAt_pendulumEnergy hA hu hτ) (fun _ _ ↦ le_rfl)
  have hanti2 : AntitoneOn (fun τ ↦ -pendulumEnergy A (u τ) (du τ)) S :=
    antitoneOn_of_hasDerivWithinAt_nonpos_convex hSc
      (fun τ hτ ↦ by
        simpa only [neg_zero] using (hasDerivWithinAt_pendulumEnergy hA hu hτ).fun_neg)
      (fun _ _ ↦ le_rfl)
  rcases le_total s t with hst | hts
  · exact le_antisymm (neg_le_neg_iff.mp (hanti2 hs ht hst)) (hanti1 hs ht hst)
  · exact le_antisymm (hanti1 ht hs hts) (neg_le_neg_iff.mp (hanti2 ht hs hts))

/-- **First-order block matrix equivalence for the harmonic oscillator**: `(u, v)` solves
`u'' = -A u` on `S` if and only if the stacked phase-space trajectory `t ↦ Sum.elim (u t).ofLp
(v t).ofLp` satisfies `y'(t) = pendulumMatrix A *ᵥ y(t)` within `S`. -/
theorem isHarmonicOscillatorSolOn_iff_pendulumMatrix {S : Set ℝ} {A : Matrix ι ι ℝ}
    {u v : ℝ → EuclideanSpace ℝ ι} :
    IsHarmonicOscillatorSolOn S A u v ↔
      ∀ t ∈ S, HasDerivWithinAt (fun s ↦ Sum.elim (u s).ofLp (v s).ofLp)
        (pendulumMatrix A *ᵥ Sum.elim (u t).ofLp (v t).ofLp) S t := by
  rw [isHarmonicOscillatorSolOn_iff]
  refine forall₂_congr fun t _ ↦ ?_
  let e : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ) := EuclideanSpace.equiv ι ℝ
  have he_u : HasDerivWithinAt u (v t) S t ↔
      ∀ i : ι, HasDerivWithinAt (fun s ↦ (u s).ofLp i) ((v t).ofLp i) S t := by
    rw [← hasDerivWithinAt_pi]
    exact ⟨fun h ↦ e.hasFDerivAt.comp_hasDerivWithinAt t h,
      fun h ↦ e.symm.hasFDerivAt.comp_hasDerivWithinAt t h⟩
  have he_v : HasDerivWithinAt v (-A.toEuclideanLin (u t)) S t ↔
      ∀ i : ι, HasDerivWithinAt (fun s ↦ (v s).ofLp i) ((-A.toEuclideanLin (u t)).ofLp i) S t := by
    rw [← hasDerivWithinAt_pi]
    exact ⟨fun h ↦ e.hasFDerivAt.comp_hasDerivWithinAt t h,
      fun h ↦ e.symm.hasFDerivAt.comp_hasDerivWithinAt t h⟩
  have hmul : pendulumMatrix A *ᵥ Sum.elim (u t).ofLp (v t).ofLp =
      Sum.elim (v t).ofLp (-A.toEuclideanLin (u t)).ofLp := by
    rw [pendulumMatrix_def, Matrix.fromBlocks_mulVec]
    ext k
    rcases k with i | i
    · simp
    · simpa using congrFun (Matrix.neg_mulVec A (v := (u t).ofLp)) i
  rw [hasDerivWithinAt_pi, Sum.forall, he_u, he_v, hmul]
  simp only [Sum.elim_inl, Sum.elim_inr]

end PendulumEnergyAndOscillatorBridge

section ContinuousLyapunovEquations

variable {n : Type*} [Fintype n]

/-- Autonomous linear vector field `y ↦ F *ᵥ y` on `n → ℝ` associated with `y' = F y`. -/
def continuousLyapunovDrift (F : Matrix n n ℝ) : (n → ℝ) → (n → ℝ) :=
  fun y ↦ F *ᵥ y

/-- Defining formula for `continuousLyapunovDrift`. -/
theorem continuousLyapunovDrift_def (F : Matrix n n ℝ) :
    continuousLyapunovDrift F = fun y ↦ F *ᵥ y := by
  unfold continuousLyapunovDrift; rfl

@[simp, grind =]
theorem continuousLyapunovDrift_apply (F : Matrix n n ℝ) (y : n → ℝ) :
    continuousLyapunovDrift F y = F *ᵥ y := by
  rw [continuousLyapunovDrift_def]

private lemma hasDerivWithinAt_mulVec_coord {m : Type*} (M : Matrix m n ℝ) {y : ℝ → n → ℝ}
    {y' : n → ℝ} {S : Set ℝ} {t : ℝ} (hy : HasDerivWithinAt y y' S t) (i : m) :
    HasDerivWithinAt (fun s ↦ (M *ᵥ y s) i) ((M *ᵥ y') i) S t := by
  have hcoord : ∀ j, HasDerivWithinAt (fun s ↦ y s j) (y' j) S t := hasDerivWithinAt_pi.1 hy
  simpa only [Matrix.mulVec, dotProduct] using
    HasDerivWithinAt.fun_sum fun j _ ↦ (hcoord j).const_mul (M i j)

private lemma hasDerivWithinAt_dotProduct_mulVec_raw (P : Matrix n n ℝ)
    {y : ℝ → n → ℝ} {y' : n → ℝ} {S : Set ℝ} {t : ℝ} (hy : HasDerivWithinAt y y' S t) :
    HasDerivWithinAt (fun s ↦ y s ⬝ᵥ (P *ᵥ y s)) (y' ⬝ᵥ (P *ᵥ y t) + y t ⬝ᵥ (P *ᵥ y')) S t := by
  have hy_i : ∀ i, HasDerivWithinAt (fun s ↦ y s i) (y' i) S t := hasDerivWithinAt_pi.1 hy
  have hPy_i : ∀ i, HasDerivWithinAt (fun s ↦ (P *ᵥ y s) i) ((P *ᵥ y') i) S t :=
    fun i ↦ hasDerivWithinAt_mulVec_coord P hy i
  have hsum : HasDerivWithinAt (fun s ↦ ∑ i : n, y s i * (P *ᵥ y s) i)
      (∑ i : n, (y' i * (P *ᵥ y t) i + y t i * (P *ᵥ y') i)) S t :=
    HasDerivWithinAt.fun_sum fun i _ ↦ (hy_i i).mul (hPy_i i)
  simpa only [dotProduct, Finset.sum_add_distrib] using hsum

/-- **Exact quadratic Lyapunov derivative identity**: for any `P, Q : Matrix n n ℝ` with `P.IsSymm`
and `P * F + Fᵀ * P = -Q`, along any trajectory satisfying `HasDerivWithinAt y (F *ᵥ y t) S t`,
`t ↦ y t ⬝ᵥ (P *ᵥ y t)` has derivative `-(y t ⬝ᵥ (Q *ᵥ y t))` within `S` at `t`. -/
theorem hasDerivWithinAt_dotProduct_mulVec_of_lyapunov_eq {F P Q : Matrix n n ℝ} (hP : P.IsSymm)
    (hlyap : P * F + Fᵀ * P = -Q) {y : ℝ → n → ℝ} {S : Set ℝ} {t : ℝ}
    (hy : HasDerivWithinAt y (F *ᵥ y t) S t) :
    HasDerivWithinAt (fun s ↦ y s ⬝ᵥ (P *ᵥ y s)) (-(y t ⬝ᵥ (Q *ᵥ y t))) S t := by
  refine (hasDerivWithinAt_dotProduct_mulVec_raw P hy).congr_deriv ?_
  have h1 : (F *ᵥ y t) ⬝ᵥ (P *ᵥ y t) = y t ⬝ᵥ ((Fᵀ * Pᵀ) *ᵥ y t) := by
    calc (F *ᵥ y t) ⬝ᵥ (P *ᵥ y t)
        = (P *ᵥ y t) ⬝ᵥ (F *ᵥ y t) := dotProduct_comm _ _
      _ = (Fᵀ *ᵥ (P *ᵥ y t)) ⬝ᵥ y t := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = y t ⬝ᵥ ((Fᵀ * P) *ᵥ y t) := by rw [dotProduct_comm, Matrix.mulVec_mulVec]
      _ = y t ⬝ᵥ ((Fᵀ * Pᵀ) *ᵥ y t) := by rw [hP.eq]
  rw [h1, hP.eq, Matrix.mulVec_mulVec, ← dotProduct_add, ← Matrix.add_mulVec, add_comm (Fᵀ * P),
    hlyap, Matrix.neg_mulVec, dotProduct_neg]

/-- **Lyapunov sufficiency for marginal stability (`Q.PosSemidef`)**: if `P.PosDef`,
`Q.PosSemidef`, and `P * F + Fᵀ * P = -Q`, then the origin `0` is Lyapunov stable for
`continuousLyapunovDrift F`. -/
theorem isLyapunovStable_continuousLyapunovDrift_of_posDef_posSemidef
    {F P Q : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosSemidef)
    (hlyap : P * F + Fᵀ * P = -Q) :
    IsLyapunovStable (continuousLyapunovDrift F) 0 := by
  classical
  refine ⟨by simp, fun ε hε ↦ ?_⟩
  obtain ⟨α, β, hα, hβ, hbds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ P) continuous_const fun _ ↦ hP
  have hnorm_le_l2 : ∀ v : n → ℝ, ‖v‖ ^ 2 ≤ ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖ ^ 2 :=
    fun v ↦ pow_le_pow_left₀ (norm_nonneg _)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
        PiLp.norm_apply_le (WithLp.toLp 2 v) i) 2
  have hl2_le_norm : ∀ v : n → ℝ,
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖ ^ 2 ≤ (Fintype.card n : ℝ) * ‖v‖ ^ 2 := fun v ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    exact (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i)
      2).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
  let C : ℝ := β * ((Fintype.card n : ℝ) + 1)
  have hC : 0 < C := mul_pos hβ (by positivity)
  let δ : ℝ := Real.sqrt (α / C) * ε
  have hδ : 0 < δ := mul_pos (Real.sqrt_pos.mpr (div_pos hα hC)) hε
  refine ⟨δ, hδ, fun T hT y hy hinit t ht ↦ ?_⟩
  have hPsym : P.IsSymm := by
    simpa [Matrix.IsSymm, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hP.isHermitian
  have hV_le : y t ⬝ᵥ (P *ᵥ y t) ≤ y 0 ⬝ᵥ (P *ᵥ y 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos_convex (convex_Icc 0 T)
      (fun s hs ↦ hasDerivWithinAt_dotProduct_mulVec_of_lyapunov_eq hPsym hlyap
        (by simpa using hy.hasDerivWithinAt hs))
      (fun s _ ↦ by
        have hnn : 0 ≤ y s ⬝ᵥ (Q *ᵥ y s) := by
          simpa [star_trivial] using hQ.dotProduct_mulVec_nonneg (y s)
        linarith) ⟨le_rfl, hT⟩ ht ht.1
  have hlo : α * ‖y t‖ ^ 2 ≤ y t ⬝ᵥ (P *ᵥ y t) := by
    have h1 := (hbds () (WithLp.toLp 2 (y t))).1
    rw [Matrix.toQuadraticForm'_apply] at h1
    exact (mul_le_mul_of_nonneg_left (hnorm_le_l2 (y t)) hα.le).trans h1
  have hhi : y 0 ⬝ᵥ (P *ᵥ y 0) ≤ C * ‖y 0‖ ^ 2 := by
    have h2 := (hbds () (WithLp.toLp 2 (y 0))).2
    rw [Matrix.toQuadraticForm'_apply] at h2
    exact h2.trans ((mul_le_mul_of_nonneg_left (hl2_le_norm _) hβ.le).trans
      (by dsimp [C]; nlinarith [sq_nonneg ‖y 0‖]))
  have hinit0 : ‖y 0‖ < δ := by simpa using hinit
  have hsq_lt : ‖y 0‖ ^ 2 < (α / C) * ε ^ 2 := by
    have h := sq_lt_sq' (by linarith [norm_nonneg (y 0), hδ]) hinit0
    rwa [show δ ^ 2 = (α / C) * ε ^ 2 by
      dsimp [δ]; rw [mul_pow, Real.sq_sqrt (div_nonneg hα.le hC.le)]] at h
  have hC_mul : C * ‖y 0‖ ^ 2 < α * ε ^ 2 :=
    (mul_lt_mul_of_pos_left hsq_lt hC).trans_eq (by field_simp [hC.ne'])
  simpa using lt_of_pow_lt_pow_left₀ 2 hε.le (by nlinarith : ‖y t‖ ^ 2 < ε ^ 2)

/-- **Lyapunov stability of the linearized pendulum for `A.PosDef`**: when `A` is positive
definite, `pendulumEnergyMatrix A` is positive definite and solves the homogeneous Lyapunov
equation with `Q = 0`, yielding Lyapunov stability of `pendulumMatrix A` at the origin. -/
theorem isLyapunovStable_pendulumMatrix_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    IsLyapunovStable (continuousLyapunovDrift (pendulumMatrix A)) 0 := by
  have hAsymm : A.IsSymm := by
    simpa [Matrix.IsSymm, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hA.isHermitian
  exact isLyapunovStable_continuousLyapunovDrift_of_posDef_posSemidef
    ((posDef_pendulumEnergyMatrix_iff A).2 hA) Matrix.PosSemidef.zero
    (by
      simpa only [neg_zero] using pendulumEnergyMatrix_mul_pendulumMatrix_add_transpose_mul hAsymm)

/-- **Counterexample to omitting `P.PosDef` in the continuous-time Lyapunov equation**:
for `F = (1 : Matrix (Fin 2) (Fin 2) ℝ)`, the origin is not Lyapunov stable for `y' = F y`, yet for
every positive semidefinite `Q : Matrix (Fin 2) (Fin 2) ℝ`, there exists a symmetric matrix `P`
(`P = -(1 / 2 : ℝ) • Q`) satisfying `P * F + Fᵀ * P = -Q`. -/
theorem not_isLyapunovStable_one_and_forall_posSemidef_exists_isSymm_lyapunov :
    ¬ IsLyapunovStable (continuousLyapunovDrift (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 ∧
      ∀ Q : Matrix (Fin 2) (Fin 2) ℝ, Q.PosSemidef →
        ∃ P : Matrix (Fin 2) (Fin 2) ℝ,
          P.IsSymm ∧ P * (1 : Matrix (Fin 2) (Fin 2) ℝ) +
            (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * P = -Q := by
  constructor
  · intro hstab
    obtain ⟨δ, hδ, hball⟩ := hstab.2 1 zero_lt_one
    let c : ℝ := δ / 2
    have hc_pos : 0 < c := half_pos hδ
    let T : ℝ := max 0 (Real.log (2 / c))
    have hT : 0 ≤ T := le_max_left _ _
    let y : ℝ → Fin 2 → ℝ := fun t i ↦ if i = 0 then c * Real.exp t else 0
    have hy_sol : IsLocalForwardODESol
        (continuousLyapunovDrift (1 : Matrix (Fin 2) (Fin 2) ℝ)) univ (y 0) T y := by
      refine ⟨hT, rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ hasDerivWithinAt_pi.2 fun i ↦ ?_⟩
      fin_cases i
      · simp only [y, continuousLyapunovDrift_apply, Matrix.one_mulVec]
        exact ((Real.hasDerivAt_exp t).const_mul c).hasDerivWithinAt
      · simp only [y, continuousLyapunovDrift_apply, Matrix.one_mulVec]
        exact hasDerivWithinAt_const t _ 0
    have hy0_norm : ‖y 0 - 0‖ < δ := by
      rw [sub_zero]
      have hle : ‖y 0‖ ≤ c := (pi_norm_le_iff_of_nonneg hc_pos.le).2 fun i ↦ by
        fin_cases i
        · simp [y, abs_of_pos hc_pos]
        · have h10 : (1 : Fin 2) ≠ 0 := by decide
          simp [y, h10, hc_pos.le]
      have hc_lt : c < δ := half_lt_self hδ
      linarith
    have hlt := hball T hT y hy_sol hy0_norm T ⟨hT, le_rfl⟩
    rw [sub_zero] at hlt
    have hexp_ge : 2 / c ≤ Real.exp T := by
      rw [← Real.exp_log (div_pos zero_lt_two hc_pos)]
      exact Real.exp_le_exp.mpr (le_max_right _ _)
    have hyT0 : 2 ≤ y T 0 := by
      simp only [y, ↓reduceIte]
      calc (2 : ℝ) = c * (2 / c) := by field_simp [hc_pos.ne']
        _ ≤ c * Real.exp T := mul_le_mul_of_nonneg_left hexp_ge hc_pos.le
    linarith [hyT0.trans ((le_abs_self _).trans (norm_le_pi_norm (y T) 0))]
  · intro Q hQ
    refine ⟨-(1 / 2 : ℝ) • Q, ?_, ?_⟩
    · have hQsymm : Q.IsSymm := by
        simpa [Matrix.IsSymm, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
          using hQ.isHermitian
      rw [Matrix.IsSymm, Matrix.transpose_smul, hQsymm.eq]
    · rw [Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
      ring

/-- **Counterexample separating marginal Lyapunov stability from Hurwitz stability**:
the undamped `2 × 2` harmonic oscillator `Matrix.harmonicOscillatorMatrix` is Lyapunov stable at
`0`, yet admits no symmetric matrix `P` solving
`P * F + Fᵀ * P = -(1 : Matrix (Fin 2) (Fin 2) ℝ)`. -/
theorem isLyapunovStable_harmonicOscillator_and_not_exists_isSymm_lyapunov_one :
    IsLyapunovStable (continuousLyapunovDrift Matrix.harmonicOscillatorMatrix) 0 ∧
      ¬ ∃ P : Matrix (Fin 2) (Fin 2) ℝ,
          P.IsSymm ∧ P * Matrix.harmonicOscillatorMatrix +
            Matrix.harmonicOscillatorMatrixᵀ * P = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  constructor
  · refine isLyapunovStable_continuousLyapunovDrift_of_posDef_posSemidef
      (P := (1 : Matrix (Fin 2) (Fin 2) ℝ)) (Q := 0) Matrix.PosDef.one Matrix.PosSemidef.zero ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.harmonicOscillatorMatrix_apply]
  · rintro ⟨P, hPsymm, hlyap⟩
    have h00 := congrFun (congrFun hlyap 0) 0
    have h11 := congrFun (congrFun hlyap 1) 1
    have hsym01 : P 1 0 = P 0 1 := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hPsymm 0) 1
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.neg_apply, Matrix.one_apply, Matrix.harmonicOscillatorMatrix_apply, Fin.isValue]
      at h00 h11
    norm_num at h00 h11
    linarith

end ContinuousLyapunovEquations

section HurwitzLyapunovEquivalence

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma isHurwitzStable_of_exists_posDef_lyapunov {F P Q : Matrix n n ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hlyap : P * F + Fᵀ * P = -Q) :
    F.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z w hw hFw
  let u : n → ℝ := fun i ↦ (w i).re
  let v : n → ℝ := fun i ↦ (w i).im
  have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h; push Not at h; apply hw; ext i
    exact Complex.ext (by simpa [u] using congrFun h.1 i) (by simpa [v] using congrFun h.2 i)
  have hFu : F *ᵥ u = z.re • u - z.im • v := by
    ext i; simpa [u, v, Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re] using
      congrArg Complex.re (congrFun hFw i)
  have hFv : F *ᵥ v = z.im • u + z.re • v := by
    ext i; have him := congrArg Complex.im (congrFun hFw i)
    simp only [u, v, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
      Pi.smul_apply, smul_eq_mul, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Pi.add_apply] at him ⊢
    linarith
  have hPt : Pᵀ = P := by
    simpa [Matrix.IsSymm, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hP.isHermitian
  have hPsym : ∀ x y : n → ℝ, x ⬝ᵥ (P *ᵥ y) = y ⬝ᵥ (P *ᵥ x) := fun x y ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPt, dotProduct_comm]
  have hquad_eq : ∀ x : n → ℝ, 2 * (x ⬝ᵥ (P *ᵥ (F *ᵥ x))) = -(x ⬝ᵥ (Q *ᵥ x)) := fun x ↦ by
    have h1 : x ⬝ᵥ ((P * F + Fᵀ * P) *ᵥ x) = -(x ⬝ᵥ (Q *ᵥ x)) := by
      rw [hlyap, Matrix.neg_mulVec, dotProduct_neg]
    have h2 : x ⬝ᵥ ((P * F + Fᵀ * P) *ᵥ x) = 2 * (x ⬝ᵥ (P *ᵥ (F *ᵥ x))) := by
      have hterm : x ⬝ᵥ ((Fᵀ * P) *ᵥ x) = x ⬝ᵥ (P *ᵥ (F *ᵥ x)) := by
        calc x ⬝ᵥ ((Fᵀ * P) *ᵥ x)
            = (Fᵀ *ᵥ (P *ᵥ x)) ⬝ᵥ x := by rw [← Matrix.mulVec_mulVec, dotProduct_comm]
          _ = (P *ᵥ x) ⬝ᵥ (F *ᵥ x) := by rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
          _ = x ⬝ᵥ (P *ᵥ (F *ᵥ x)) := by rw [dotProduct_comm, hPsym x (F *ᵥ x)]
      rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, hterm]
      ring
    linarith
  have hrate : 2 * (u ⬝ᵥ (P *ᵥ (F *ᵥ u)) + v ⬝ᵥ (P *ᵥ (F *ᵥ v))) =
      2 * z.re * (u ⬝ᵥ (P *ᵥ u) + v ⬝ᵥ (P *ᵥ v)) := by
    rw [hFu, hFv, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_sub, dotProduct_add, dotProduct_smul,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, hPsym u v]
    ring
  have hpos_sum {M : Matrix n n ℝ} (hM : M.PosDef) : 0 < u ⬝ᵥ (M *ᵥ u) + v ⬝ᵥ (M *ᵥ v) := by
    have huM : 0 ≤ u ⬝ᵥ (M *ᵥ u) := by
      simpa [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg u
    have hvM : 0 ≤ v ⬝ᵥ (M *ᵥ v) := by
      simpa [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg v
    rcases huv_ne with hu | hv
    · linarith [show 0 < u ⬝ᵥ (M *ᵥ u) by simpa [star_trivial] using hM.dotProduct_mulVec_pos hu]
    · linarith [show 0 < v ⬝ᵥ (M *ᵥ v) by simpa [star_trivial] using hM.dotProduct_mulVec_pos hv]
  nlinarith [hpos_sum hP, hpos_sum hQ, hrate, hquad_eq u, hquad_eq v]

private lemma existsUnique_posDef_lyapunov_of_isHurwitzStable {F Q : Matrix n n ℝ}
    (hF : F.IsHurwitzStable) (hQ : Q.PosDef) :
    ∃! P : Matrix n n ℝ, P.PosDef ∧ P * F + Fᵀ * P = -Q := by
  have hFt : Fᵀ.IsHurwitzStable := hF.transpose
  let B : Matrix n n ℝ := CFC.sqrt Q
  have hB_symm : Bᵀ = B := by
    simpa [Matrix.IsSymm, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Q)).isHermitian
  have hBB : B * Bᵀ = Q := by rw [hB_symm]; exact CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg
  have hB_ctrl : Fᵀ.IsControllable B := by
    rw [Matrix.isControllable_iff_isObservable_transpose, Matrix.isObservable_iff_forall_eq_zero]
    intro v hv
    have h0 := hv 0
    rw [pow_zero, Matrix.mul_one, hB_symm] at h0
    obtain ⟨u, hu⟩ := hQ.isStrictlyPositive.isUnit_cfcSqrt
    calc v = (1 : Matrix n n ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = ((↑u⁻¹ : Matrix n n ℝ) * B) *ᵥ v := by rw [show B = u from hu.symm, u.inv_mul]
      _ = (↑u⁻¹ : Matrix n n ℝ) *ᵥ (B *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  let P₀ := infiniteControllabilityGramian Fᵀ B
  have hP₀_eq : P₀ * F + Fᵀ * P₀ = -Q := by
    have hgram := hFt.mul_infiniteControllabilityGramian_add_mul_transpose B
    rw [Matrix.transpose_transpose, hBB] at hgram
    simpa only [P₀, add_comm] using hgram
  refine ⟨P₀, ⟨hFt.posDef_infiniteControllabilityGramian hB_ctrl, hP₀_eq⟩, fun P ⟨_, hP_eq⟩ ↦ ?_⟩
  exact hFt.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq
    (by rw [Matrix.transpose_transpose, hBB, add_comm]; exact hP_eq)

/-- **Continuous-time Lyapunov theorem (universal positive-definite form)**:
`F : Matrix n n ℝ` is Hurwitz stable if and only if for every positive definite `Q`, there exists a
unique positive definite `P` solving `P * F + Fᵀ * P = -Q`. -/
theorem isHurwitzStable_iff_forall_posDef_existsUnique_lyapunov (F : Matrix n n ℝ) :
    F.IsHurwitzStable ↔
      ∀ Q : Matrix n n ℝ, Q.PosDef → ∃! P : Matrix n n ℝ, P.PosDef ∧ P * F + Fᵀ * P = -Q :=
  ⟨fun hF _ hQ ↦ existsUnique_posDef_lyapunov_of_isHurwitzStable hF hQ, fun hall ↦
    let ⟨_, ⟨hP, hlyap⟩, _⟩ := hall 1 Matrix.PosDef.one
    isHurwitzStable_of_exists_posDef_lyapunov hP Matrix.PosDef.one hlyap⟩

/-- **Continuous-time Lyapunov theorem (existential `P.PosDef, Q.PosDef` form)**:
`F : Matrix n n ℝ` is Hurwitz stable if and only if there exist positive definite matrices `P, Q`
satisfying `P * F + Fᵀ * P = -Q`. -/
theorem isHurwitzStable_iff_exists_posDef_lyapunov (F : Matrix n n ℝ) :
    F.IsHurwitzStable ↔
      ∃ P Q : Matrix n n ℝ, P.PosDef ∧ Q.PosDef ∧ P * F + Fᵀ * P = -Q :=
  ⟨fun hF ↦
    let ⟨P, ⟨hP, hlyap⟩, _⟩ := existsUnique_posDef_lyapunov_of_isHurwitzStable hF Matrix.PosDef.one
    ⟨P, 1, hP, Matrix.PosDef.one, hlyap⟩,
   fun ⟨_, _, hP, hQ, hlyap⟩ ↦ isHurwitzStable_of_exists_posDef_lyapunov hP hQ hlyap⟩

/-- Non-degenerate `2 × 2` Hurwitz witness: the damped harmonic oscillator
`Matrix.harmonicOscillatorMatrix - Matrix.firstCoordObserverGain 1 * Matrix.firstCoordOutputMatrix`
is Hurwitz stable and admits a unique positive definite Lyapunov matrix `P` solving
`P * F + Fᵀ * P = -(1 : Matrix (Fin 2) (Fin 2) ℝ)`. -/
theorem exists_hurwitz_lyapunov_fin_two :
    let F : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.harmonicOscillatorMatrix -
        Matrix.firstCoordObserverGain 1 * Matrix.firstCoordOutputMatrix
    F.IsHurwitzStable ∧
      ∃! P : Matrix (Fin 2) (Fin 2) ℝ,
        P.PosDef ∧ P * F + Fᵀ * P = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro F
  have hF : F.IsHurwitzStable := Matrix.isHurwitzStable_dampedHarmonicOscillator zero_lt_one
  exact ⟨hF, (isHurwitzStable_iff_forall_posDef_existsUnique_lyapunov F).1 hF 1 Matrix.PosDef.one⟩

end HurwitzLyapunovEquivalence

section SuBoydLyapunov

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Su–Boyd–Candès continuous-time Lyapunov function
`V(q, dq, t) = 2 * t ^ 2 * (f q - fStar) + ‖t • dq + (r - 1) • (q - qStar)‖ ^ 2`. -/
def suBoydLyapunov (f : E → ℝ) (qStar : E) (fStar r t : ℝ) (q dq : E) : ℝ :=
  2 * t ^ 2 * (f q - fStar) + ‖t • dq + (r - 1) • (q - qStar)‖ ^ 2

/-- Defining formula for `suBoydLyapunov`. -/
theorem suBoydLyapunov_def (f : E → ℝ) (qStar : E) (fStar r t : ℝ) (q dq : E) :
    suBoydLyapunov f qStar fStar r t q dq =
      2 * t ^ 2 * (f q - fStar) + ‖t • dq + (r - 1) • (q - qStar)‖ ^ 2 := by
  unfold suBoydLyapunov; rfl

@[simp, grind =]
theorem suBoydLyapunov_apply (f : E → ℝ) (qStar : E) (fStar r t : ℝ) (q dq : E) :
    suBoydLyapunov f qStar fStar r t q dq =
      2 * t ^ 2 * (f q - fStar) + ‖t • dq + (r - 1) • (q - qStar)‖ ^ 2 := by
  rw [suBoydLyapunov_def]

end

/-- On `quadObj A qStar fStar` at `r = 2`, `suBoydLyapunov` coincides identically with
`pendulumEnergy` under `u = t • (q - qStar)` and `v = t • dq + (q - qStar)`. -/
theorem suBoydLyapunov_quadObj_two_eq_pendulumEnergy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (qStar : EuclideanSpace ℝ ι) (fStar t : ℝ) (q dq : EuclideanSpace ℝ ι) :
    suBoydLyapunov (quadObj A qStar fStar) qStar fStar 2 t q dq =
      pendulumEnergy A (t • (q - qStar)) (t • dq + (q - qStar)) := by
  rw [suBoydLyapunov_apply, quadObj_apply, pendulumEnergy_apply, map_smul, inner_smul_left,
    inner_smul_right, starRingEnd_apply, star_trivial, show (2 : ℝ) - 1 = 1 by ring, one_smul]
  ring

end SuBoydLyapunov

end Papers.arxiv_2301_05799
