module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Schneeberger, Florian Dörfler,
   Silvia Mastellone, "SOS Construction of Compatible Control Lyapunov and Barrier Functions",
   arXiv:2305.01222 (v1), https://arxiv.org/abs/2305.01222v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

import PaperLib.Algebra.Order.Positivstellensatz
import PaperLib.Algebra.Order.RealNullstellensatz
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Ring.SumsOfSquares
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Positivstellensätze and Sum-of-Squares Certificates for Compatible CLFs and CBFs

This module formalizes the mathematical preliminaries, Positivstellensatz specializations, and
sum-of-squares (SOS) certificates from Schneeberger, Dörfler, and Mastellone, *"SOS Construction
of Compatible Control Lyapunov and Barrier Functions"* (`arXiv:2305.01222v1`):

1. **Preliminaries and polynomial control systems**: evaluation `polyEval` of multivariate
   polynomials on Euclidean state spaces `EuclideanSpace ℝ (Fin n)`, positive definiteness
   `IsPosDefWrt` with respect to an equilibrium `xStar`, affine-in-control polynomial systems
   `PolyControlSystem n m` (`evalDrift`, `evalInputMatrix`, `closedLoop`, `IsEquilibrium`), and
   the 3-state, 2-input DC/AC power converter system `dcAcConverterSystem`.
2. **Positivstellensatz specializations**:
   - `positivstellensatz_weak`: specialization of the Krivine–Stengle weak Positivstellensatz
     for two polynomial inequalities `0 ≤ f₁ x`, `0 ≤ f₂ x`, one nonzero polynomial `g₁ x ≠ 0`,
     and `m + 1` polynomial equalities `h j x = 0`, proved under standard Lean axioms from
     `MvPolynomial.forall_eval_eq_zero_on_basicClosedSet_iff`.
   - `putinar_positivstellensatz`: specialization of Putinar's Positivstellensatz under
     compactness of `{x | 0 ≤ f₂ x}`, proved under standard Lean axioms via Wörmann's
     compactness theorem and Putinar's Positivstellensatz for Archimedean quadratic modules.
3. **Polynomial gradients and SOS certificates**: partial-derivative gradient vector
   `PolyGradient` and its Fréchet derivative identity `fderiv_polyEval`, together with the SOS
   certificates `IsCLFSOSCertificate`, `IsCBFSOSCertificate`, and
   `IsCompatibleSOSCertificate`, the rational feedback law `rationalController`, and the pointwise
   dissipation lemmas `clf_dissipation` and `cbf_dissipation`.

## Main declarations

- `Papers.arxiv_2305_01222.polyEval`, `Papers.arxiv_2305_01222.IsPosDefWrt`,
  `Papers.arxiv_2305_01222.PolyControlSystem`, `Papers.arxiv_2305_01222.IsEquilibrium`,
  `Papers.arxiv_2305_01222.dcAcConverterSystem`.
- `Papers.arxiv_2305_01222.positivstellensatz_weak`,
  `Papers.arxiv_2305_01222.putinar_positivstellensatz`.
- `Papers.arxiv_2305_01222.PolyGradient`, `Papers.arxiv_2305_01222.fderiv_polyEval`,
  `Papers.arxiv_2305_01222.continuous_polyEval`,
  `Papers.arxiv_2305_01222.IsCLFSOSCertificate`,
  `Papers.arxiv_2305_01222.IsCBFSOSCertificate`,
  `Papers.arxiv_2305_01222.IsCompatibleSOSCertificate`,
  `Papers.arxiv_2305_01222.rationalController`.

## Source correspondence

Corresponds to `ifacconf.tex`:
- Section 2.1 (Notation, Eqs. (1)–(2)): `polyEval`, `IsPosDefWrt`, `PolyControlSystem`,
  `PolyControlSystem.evalDrift`, `PolyControlSystem.evalInputMatrix`,
  `PolyControlSystem.closedLoop`, `IsEquilibrium`.
- Section 2.3 (Positivstellensätze):
  - `\label{thm:positivstellensatz}` (Eqs. (4)–(5)): `positivstellensatz_weak`.
  - `\label{thm:putinar_positivstellensatz}` (Eqs. (6)–(8)): `putinar_positivstellensatz`.
- Section 3.1–3.2 (CLF and CBF SOS constraints, Eqs. (12)–(14), (18)): `PolyGradient`,
  `fderiv_polyEval`, `IsCLFSOSCertificate`, `IsCBFSOSCertificate`, `rationalController`,
  `IsCLFSOSCertificate.clf_dissipation`, `IsCBFSOSCertificate.cbf_dissipation`.
- Section 4.2 (Compatible CLF and CBFs, Eq. (26)): `IsCompatibleSOSCertificate`.
- Section 7 (Simulation, Eqs. (35)–(36)): `dcAcConverterSystem`.
-/

public section

namespace Papers.arxiv_2305_01222

open MvPolynomial
open scoped Matrix

/-! ### Preliminaries and polynomial control systems -/

section Preliminaries

/-- Evaluation of a multivariate real polynomial `p` at a Euclidean state vector
`x : EuclideanSpace ℝ (Fin n)`. -/
@[expose] def polyEval {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  MvPolynomial.eval x p

/-- Explicit definitional formula for `polyEval`. -/
theorem polyEval_def {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    polyEval p x = MvPolynomial.eval x p := rfl

/-- Evaluation formula for `polyEval`. -/
@[grind =] theorem polyEval_apply {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    polyEval p x = MvPolynomial.eval x p := rfl

/-- Every sum-of-squares polynomial evaluates nonnegatively on `EuclideanSpace ℝ (Fin n)`. -/
theorem polyEval_nonneg_of_isSumSq {n : ℕ} {s : MvPolynomial (Fin n) ℝ} (hs : IsSumSq s)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ polyEval s x :=
  MvPolynomial.isSumSq_eval_nonneg hs x

private lemma isSumSq_C_of_nonneg {n : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    IsSumSq (MvPolynomial.C r : MvPolynomial (Fin n) ℝ) :=
  (show (MvPolynomial.C r : MvPolynomial (Fin n) ℝ) = MvPolynomial.C (Real.sqrt r) ^ 2 by
    rw [← map_pow, Real.sq_sqrt hr]) ▸ (IsSquare.sq _).isSumSq

private lemma isSumSq_of_sub_C_isSumSq {n : ℕ} {s : MvPolynomial (Fin n) ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hs : IsSumSq (s - MvPolynomial.C r)) :
    IsSumSq s :=
  (show s = (s - MvPolynomial.C r) + MvPolynomial.C r by ring) ▸
    hs.add (isSumSq_C_of_nonneg hr)

/-- A scalar function `V : EuclideanSpace ℝ (Fin n) → ℝ` is *positive definite with respect to*
`xStar` if `V xStar = 0` and `0 < V x` for all `x ≠ xStar`. -/
@[expose] def IsPosDefWrt {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  V xStar = 0 ∧ ∀ x, x ≠ xStar → 0 < V x

/-- Explicit definitional formula for `IsPosDefWrt`. -/
theorem isPosDefWrt_def {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    IsPosDefWrt V xStar = (V xStar = 0 ∧ ∀ x, x ≠ xStar → 0 < V x) := rfl

/-- Characterization of `IsPosDefWrt`. -/
@[grind =] theorem isPosDefWrt_iff {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    IsPosDefWrt V xStar ↔ V xStar = 0 ∧ ∀ x, x ≠ xStar → 0 < V x := Iff.rfl

/-- Any function positive definite with respect to `xStar` is globally nonnegative. -/
theorem IsPosDefWrt.nonneg {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hV : IsPosDefWrt V xStar)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ V x := by
  rcases eq_or_ne x xStar with rfl | hne
  · exact le_of_eq hV.1.symm
  · exact (hV.2 x hne).le

/-- Control-affine polynomial dynamical system `dx/dt = f(x) + G(x) u` with `n` states and `m`
control inputs. -/
@[ext] structure PolyControlSystem (n m : ℕ) where
  /-- Drift polynomial vector `f(x) ∈ (ℝ[x])^n`. -/
  f : Fin n → MvPolynomial (Fin n) ℝ
  /-- Input-coupling polynomial matrix `G(x) ∈ (ℝ[x])^{n × m}`. -/
  G : Matrix (Fin n) (Fin m) (MvPolynomial (Fin n) ℝ)

namespace PolyControlSystem

/-- Evaluation of the drift vector field `f(x)` at a state `x : EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def evalDrift {n m : ℕ} (sys : PolyControlSystem n m)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ polyEval (sys.f i) x)

/-- Explicit definitional formula for `PolyControlSystem.evalDrift`. -/
theorem evalDrift_def {n m : ℕ} (sys : PolyControlSystem n m) (x : EuclideanSpace ℝ (Fin n)) :
    sys.evalDrift x = WithLp.toLp 2 (fun i ↦ polyEval (sys.f i) x) := rfl

/-- Coordinate evaluation of `PolyControlSystem.evalDrift`. -/
@[simp, grind =] theorem evalDrift_apply {n m : ℕ} (sys : PolyControlSystem n m)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    sys.evalDrift x i = polyEval (sys.f i) x := rfl

/-- Evaluation of the input-coupling matrix `G(x)` at a state `x : EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def evalInputMatrix {n m : ℕ} (sys : PolyControlSystem n m)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin m) ℝ :=
  sys.G.map (fun p ↦ polyEval p x)

/-- Explicit definitional formula for `PolyControlSystem.evalInputMatrix`. -/
theorem evalInputMatrix_def {n m : ℕ} (sys : PolyControlSystem n m)
    (x : EuclideanSpace ℝ (Fin n)) :
    sys.evalInputMatrix x = sys.G.map (fun p ↦ polyEval p x) := rfl

/-- Entry evaluation of `PolyControlSystem.evalInputMatrix`. -/
@[simp, grind =] theorem evalInputMatrix_apply {n m : ℕ} (sys : PolyControlSystem n m)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (j : Fin m) :
    sys.evalInputMatrix x i j = polyEval (sys.G i j) x := rfl

/-- Closed-loop vector field `f(x) + G(x) u(x)` induced by state feedback
`u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)`. -/
@[expose] noncomputable def closedLoop {n m : ℕ} (sys : PolyControlSystem n m)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  sys.evalDrift x + WithLp.toLp 2 ((sys.evalInputMatrix x).mulVec (u x))

/-- Explicit definitional formula for `PolyControlSystem.closedLoop`. -/
theorem closedLoop_def {n m : ℕ} (sys : PolyControlSystem n m)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    sys.closedLoop u x =
      sys.evalDrift x + WithLp.toLp 2 ((sys.evalInputMatrix x).mulVec (u x)) := rfl

/-- Coordinate evaluation of `PolyControlSystem.closedLoop`. -/
@[simp, grind =] theorem closedLoop_apply {n m : ℕ} (sys : PolyControlSystem n m)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    sys.closedLoop u x i =
      polyEval (sys.f i) x + ∑ j, polyEval (sys.G i j) x * (u x) j := by
  simp [closedLoop, Matrix.mulVec, dotProduct]

end PolyControlSystem

/-- A state `xStar` is an *equilibrium* of the closed-loop system induced by `sys` and state
feedback controller `u` if `sys.closedLoop u xStar = 0`. -/
@[expose] def IsEquilibrium {n m : ℕ} (sys : PolyControlSystem n m)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  sys.closedLoop u xStar = 0

/-- Explicit definitional formula for `IsEquilibrium`. -/
theorem isEquilibrium_def {n m : ℕ} (sys : PolyControlSystem n m)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    IsEquilibrium sys u xStar = (sys.closedLoop u xStar = 0) := rfl

/-- Characterization of `IsEquilibrium`. -/
@[simp, grind =] theorem isEquilibrium_iff {n m : ℕ} (sys : PolyControlSystem n m)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    IsEquilibrium sys u xStar ↔ sys.closedLoop u xStar = 0 := Iff.rfl

/-- Coordinate characterization of `IsEquilibrium`. -/
theorem isEquilibrium_iff_forall {n m : ℕ} (sys : PolyControlSystem n m)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    IsEquilibrium sys u xStar ↔
      ∀ i, polyEval (sys.f i) xStar + ∑ j, polyEval (sys.G i j) xStar * (u xStar) j = 0 := by
  rw [isEquilibrium_iff, PiLp.ext_iff]
  simp

/-- Canonical 3-state, 2-input DC/AC power converter polynomial control system from the paper's
simulation benchmark. -/
@[expose] noncomputable def dcAcConverterSystem : PolyControlSystem 3 2 where
  f := fun i ↦ match i with
    | ⟨0, _⟩ => C (-0.05) * X 0 - C 57.9 * X 1 + C 0.00919 * X 2
    | ⟨1, _⟩ => C 1710 * X 0 + C 314 * X 2
    | ⟨2, _⟩ => C (-0.271) * X 0 - C 314 * X 1
  G := Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => C 0.05 - C 57.9 * X 1
    | ⟨0, _⟩, ⟨1, _⟩ => -(C 57.9 * X 2)
    | ⟨1, _⟩, ⟨0, _⟩ => C 1710 + C 1710 * X 0
    | ⟨1, _⟩, ⟨1, _⟩ => 0
    | ⟨2, _⟩, ⟨0, _⟩ => 0
    | ⟨2, _⟩, ⟨1, _⟩ => C 1710 + C 1710 * X 0

/-- Drift polynomial entries of `dcAcConverterSystem`. -/
@[simp, grind =] theorem dcAcConverterSystem_f_apply (i : Fin 3) :
    dcAcConverterSystem.f i = match i with
      | ⟨0, _⟩ => C (-0.05) * X 0 - C 57.9 * X 1 + C 0.00919 * X 2
      | ⟨1, _⟩ => C 1710 * X 0 + C 314 * X 2
      | ⟨2, _⟩ => C (-0.271) * X 0 - C 314 * X 1 := rfl

/-- Input-matrix polynomial entries of `dcAcConverterSystem`. -/
@[simp, grind =] theorem dcAcConverterSystem_G_apply (i : Fin 3) (j : Fin 2) :
    dcAcConverterSystem.G i j = match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => C 0.05 - C 57.9 * X 1
      | ⟨0, _⟩, ⟨1, _⟩ => -(C 57.9 * X 2)
      | ⟨1, _⟩, ⟨0, _⟩ => C 1710 + C 1710 * X 0
      | ⟨1, _⟩, ⟨1, _⟩ => 0
      | ⟨2, _⟩, ⟨0, _⟩ => 0
      | ⟨2, _⟩, ⟨1, _⟩ => C 1710 + C 1710 * X 0 := rfl

/-- The origin `0` is an equilibrium of `dcAcConverterSystem` under zero feedback input. -/
theorem isEquilibrium_dcAcConverterSystem_zero :
    IsEquilibrium dcAcConverterSystem (fun _ ↦ 0) 0 := by
  rw [isEquilibrium_iff_forall]
  intro i
  fin_cases i <;> simp [polyEval_apply]

end Preliminaries

/-! ### Positivstellensatz specializations -/

section Positivstellensaetze

/-- Specialization of the Krivine–Stengle weak Positivstellensatz: if the basic semialgebraic
set `{x | 0 ≤ f₁ x ∧ 0 ≤ f₂ x ∧ g₁ x ≠ 0 ∧ ∀ j, h j x = 0}` is empty in `EuclideanSpace ℝ (Fin n)`,
then there exist sum-of-squares polynomials `s₁, s₂, s₃`, polynomials `p j`, and `k > 0` such that
`-(s₁ * f₁ + s₂ * f₂ + s₃ * (f₁ * f₂)) - ∑ j, p j * h j - g₁ ^ (2 * k)` is a sum of squares. -/
theorem positivstellensatz_weak {n m : ℕ} (f₁ f₂ g₁ : MvPolynomial (Fin n) ℝ)
    (h : Fin (m + 1) → MvPolynomial (Fin n) ℝ)
    (hEmpty : {x : EuclideanSpace ℝ (Fin n) |
      0 ≤ polyEval f₁ x ∧ 0 ≤ polyEval f₂ x ∧ polyEval g₁ x ≠ 0 ∧
        ∀ j, polyEval (h j) x = 0} = ∅) :
    ∃ (s₁ s₂ s₃ : MvPolynomial (Fin n) ℝ) (p : Fin (m + 1) → MvPolynomial (Fin n) ℝ) (k : ℕ),
      0 < k ∧ IsSumSq s₁ ∧ IsSumSq s₂ ∧ IsSumSq s₃ ∧
      IsSumSq (-(s₁ * f₁ + s₂ * f₂ + s₃ * (f₁ * f₂)) - ∑ j, p j * h j - g₁ ^ (2 * k)) := by
  classical
  let G : Set (MvPolynomial (Fin n) ℝ) :=
    {f₁, f₂} ∪ Set.range h ∪ Set.range (fun j ↦ -h j)
  have hG_fin : G.Finite :=
    (((Set.finite_singleton f₂).insert f₁).union (Set.finite_range h)).union (Set.finite_range _)
  have hvan : ∀ y ∈ MvPolynomial.basicClosedSet G, MvPolynomial.eval y g₁ = 0 := by
    intro y hy
    let x : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm y
    have hx1 : 0 ≤ polyEval f₁ x := hy f₁ (by simp [G])
    have hx2 : 0 ≤ polyEval f₂ x := hy f₂ (by simp [G])
    have hxh : ∀ j, polyEval (h j) x = 0 := fun j ↦ by
      have hpos : 0 ≤ MvPolynomial.eval y (h j) := hy (h j) (by simp [G])
      have hneg : 0 ≤ MvPolynomial.eval y (-h j) := hy (-h j) (by simp [G])
      rw [map_neg] at hneg
      change MvPolynomial.eval y (h j) = 0
      linarith
    by_contra hg1
    have hx_mem : x ∈ {x : EuclideanSpace ℝ (Fin n) |
        0 ≤ polyEval f₁ x ∧ 0 ≤ polyEval f₂ x ∧ polyEval g₁ x ≠ 0 ∧
          ∀ j, polyEval (h j) x = 0} :=
      ⟨hx1, hx2, hg1, hxh⟩
    rw [hEmpty] at hx_mem
    exact hx_mem
  obtain ⟨k₀, hk₀⟩ := (MvPolynomial.forall_eval_eq_zero_on_basicClosedSet_iff hG_fin g₁).mp hvan
  have hk : ∃ k : ℕ, 0 < k ∧ -(g₁ ^ (2 * k)) ∈ Subsemiring.preorderingClosure G := by
    rcases eq_or_ne k₀ 0 with rfl | hk0
    · refine ⟨1, one_pos, ?_⟩
      have hneg1 : (-1 : MvPolynomial (Fin n) ℝ) ∈ Subsemiring.preorderingClosure G := by
        simpa using hk₀
      have hg2 : g₁ ^ 2 ∈ Subsemiring.preorderingClosure G :=
        Subsemiring.sumSq_le_preorderingClosure G
          (Subsemiring.mem_sumSq.mpr (IsSquare.sq g₁).isSumSq)
      exact (show -(g₁ ^ (2 * 1)) = (-1) * g₁ ^ 2 by ring) ▸
        (Subsemiring.preorderingClosure G).mul_mem hneg1 hg2
    · exact ⟨k₀, Nat.pos_of_ne_zero hk0, hk₀⟩
  obtain ⟨k, hk_pos, hk_mem⟩ := hk
  let S : Subsemiring (MvPolynomial (Fin n) ℝ) :=
    { carrier := {q | ∃ (s₀ s₁ s₂ s₃ : MvPolynomial (Fin n) ℝ)
          (p : Fin (m + 1) → MvPolynomial (Fin n) ℝ),
        IsSumSq s₀ ∧ IsSumSq s₁ ∧ IsSumSq s₂ ∧ IsSumSq s₃ ∧
        q = s₀ + (s₁ * f₁ + s₂ * f₂ + s₃ * (f₁ * f₂)) + ∑ j, p j * h j}
      zero_mem' := ⟨0, 0, 0, 0, 0, .zero, .zero, .zero, .zero, by simp⟩
      one_mem' := ⟨1, 0, 0, 0, 0, .one, .zero, .zero, .zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₀, a₁, a₂, a₃, pa, ha₀, ha₁, ha₂, ha₃, rfl⟩
          ⟨b₀, b₁, b₂, b₃, pb, hb₀, hb₁, hb₂, hb₃, rfl⟩
        refine ⟨a₀ + b₀, a₁ + b₁, a₂ + b₂, a₃ + b₃, pa + pb,
          ha₀.add hb₀, ha₁.add hb₁, ha₂.add hb₂, ha₃.add hb₃, ?_⟩
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        ring
      mul_mem' := by
        rintro _ _ ⟨a₀, a₁, a₂, a₃, pa, ha₀, ha₁, ha₂, ha₃, rfl⟩
          ⟨b₀, b₁, b₂, b₃, pb, hb₀, hb₁, hb₂, hb₃, rfl⟩
        let A := a₀ + (a₁ * f₁ + a₂ * f₂ + a₃ * (f₁ * f₂))
        let B := b₀ + (b₁ * f₁ + b₂ * f₂ + b₃ * (f₁ * f₂))
        let Ia := ∑ j, pa j * h j
        let Ib := ∑ j, pb j * h j
        refine ⟨
          a₀ * b₀ + a₁ * b₁ * f₁ ^ 2 + a₂ * b₂ * f₂ ^ 2 + a₃ * b₃ * (f₁ * f₂) ^ 2,
          a₀ * b₁ + a₁ * b₀ + a₂ * b₃ * f₂ ^ 2 + a₃ * b₂ * f₂ ^ 2,
          a₀ * b₂ + a₂ * b₀ + a₁ * b₃ * f₁ ^ 2 + a₃ * b₁ * f₁ ^ 2,
          a₀ * b₃ + a₃ * b₀ + a₁ * b₂ + a₂ * b₁,
          fun j ↦ A * pb j + pa j * B + pa j * Ib,
          (((ha₀.mul hb₀).add ((ha₁.mul hb₁).mul (IsSquare.sq f₁).isSumSq)).add
            ((ha₂.mul hb₂).mul (IsSquare.sq f₂).isSumSq)).add
            ((ha₃.mul hb₃).mul (IsSquare.sq (f₁ * f₂)).isSumSq),
          (((ha₀.mul hb₁).add (ha₁.mul hb₀)).add
            ((ha₂.mul hb₃).mul (IsSquare.sq f₂).isSumSq)).add
            ((ha₃.mul hb₂).mul (IsSquare.sq f₂).isSumSq),
          (((ha₀.mul hb₂).add (ha₂.mul hb₀)).add
            ((ha₁.mul hb₃).mul (IsSquare.sq f₁).isSumSq)).add
            ((ha₃.mul hb₁).mul (IsSquare.sq f₁).isSumSq),
          (((ha₀.mul hb₃).add (ha₃.mul hb₀)).add (ha₁.mul hb₂)).add (ha₂.mul hb₁),
          ?_⟩
        have hI : ∑ j, (A * pb j + pa j * B + pa j * Ib) * h j = A * Ib + Ia * B + Ia * Ib := by
          have hterm : ∀ j, (A * pb j + pa j * B + pa j * Ib) * h j =
              A * (pb j * h j) + (pa j * h j) * B + (pa j * h j) * Ib := fun j ↦ by ring
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Ia, Ib]
        change (A + Ia) * (B + Ib) = _
        rw [hI]
        dsimp [A, B]
        ring }
  have hle : Subsemiring.preorderingClosure G ≤ S := by
    rw [Subsemiring.preorderingClosure_le_iff]
    refine ⟨fun s hs ↦ ⟨s, 0, 0, 0, 0, Subsemiring.mem_sumSq.mp hs, .zero, .zero, .zero, by simp⟩,
      fun g hg ↦ ?_⟩
    rcases hg with ((rfl | rfl) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · exact ⟨0, 1, 0, 0, 0, .zero, .one, .zero, .zero, by simp⟩
    · exact ⟨0, 0, 1, 0, 0, .zero, .zero, .one, .zero, by simp⟩
    · exact ⟨0, 0, 0, 0, Pi.single j 1, .zero, .zero, .zero, .zero, by simp [Pi.single_apply]⟩
    · exact ⟨0, 0, 0, 0, Pi.single j (-1), .zero, .zero, .zero, .zero, by simp [Pi.single_apply]⟩
  obtain ⟨s₀, s₁, s₂, s₃, p, hs₀, hs₁, hs₂, hs₃, hq⟩ := hle hk_mem
  have hrew : -(s₁ * f₁ + s₂ * f₂ + s₃ * (f₁ * f₂)) - ∑ j, p j * h j - g₁ ^ (2 * k) = s₀ := by
    calc -(s₁ * f₁ + s₂ * f₂ + s₃ * (f₁ * f₂)) - ∑ j, p j * h j - g₁ ^ (2 * k)
        = -g₁ ^ (2 * k) - (s₁ * f₁ + s₂ * f₂ + s₃ * (f₁ * f₂)) - ∑ j, p j * h j := by ring
      _ = (s₀ + (s₁ * f₁ + s₂ * f₂ + s₃ * (f₁ * f₂)) + ∑ j, p j * h j) -
            (s₁ * f₁ + s₂ * f₂ + s₃ * (f₁ * f₂)) - ∑ j, p j * h j := by rw [hq]
      _ = s₀ := by ring
  exact ⟨s₁, s₂, s₃, p, k, hk_pos, hs₁, hs₂, hs₃, hrew ▸ hs₀⟩

/-- Specialization of Putinar's Positivstellensatz: if `{x | 0 ≤ f₂ x}` is compact in
`EuclideanSpace ℝ (Fin n)` and `{x | 0 ≤ f₁ x ∧ 0 ≤ f₂ x ∧ ∀ j, h j x = 0}` is empty, then
there exist a sum-of-squares polynomial `s₂` and polynomials `p j` such that
`-(f₁ + s₂ * f₂) - ∑ j, p j * h j` is a sum of squares. -/
theorem putinar_positivstellensatz {n m : ℕ} (f₁ f₂ : MvPolynomial (Fin n) ℝ)
    (h : Fin (m + 1) → MvPolynomial (Fin n) ℝ)
    (hCompact : IsCompact {x : EuclideanSpace ℝ (Fin n) | 0 ≤ polyEval f₂ x})
    (hEmpty : {x : EuclideanSpace ℝ (Fin n) |
      0 ≤ polyEval f₁ x ∧ 0 ≤ polyEval f₂ x ∧ ∀ j, polyEval (h j) x = 0} = ∅) :
    ∃ (s₂ : MvPolynomial (Fin n) ℝ) (p : Fin (m + 1) → MvPolynomial (Fin n) ℝ),
      IsSumSq s₂ ∧ IsSumSq (-(f₁ + s₂ * f₂) - ∑ j, p j * h j) := by
  classical
  let G : Set (MvPolynomial (Fin n) ℝ) :=
    {f₂} ∪ Set.range h ∪ Set.range (fun j ↦ -h j)
  let M : AddSubmonoid (MvPolynomial (Fin n) ℝ) := AddSubmonoid.quadraticModuleClosure G
  have hM_qm : M.IsQuadraticModule := AddSubmonoid.isQuadraticModule_quadraticModuleClosure G
  have hCompact_pi :
      IsCompact (MvPolynomial.basicClosedSet ({f₂} : Set (MvPolynomial (Fin n) ℝ))) := by
    let φ := (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
    have himg : φ '' {x : EuclideanSpace ℝ (Fin n) | 0 ≤ polyEval f₂ x} =
        MvPolynomial.basicClosedSet ({f₂} : Set (MvPolynomial (Fin n) ℝ)) := by
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, polyEval_apply,
        MvPolynomial.mem_basicClosedSet_iff, Set.mem_singleton_iff, forall_eq, φ]
      refine ⟨?_, fun hy ↦ ⟨(EuclideanSpace.equiv (Fin n) ℝ).symm y, hy, rfl⟩⟩
      rintro ⟨x, hx, rfl⟩
      exact hx
    rw [← himg]
    exact hCompact.image φ.continuous
  have hPre_arch :
      (Subsemiring.preorderingClosure
        ({f₂} : Set (MvPolynomial (Fin n) ℝ))).toAddSubmonoid.IsArchimedeanQuadraticModule :=
    (MvPolynomial.isCompact_basicClosedSet_iff_isArchimedeanQuadraticModule_preorderingClosure
      (Set.finite_singleton f₂)).mp hCompact_pi
  have hPre_le :
      (Subsemiring.preorderingClosure
        ({f₂} : Set (MvPolynomial (Fin n) ℝ))).toAddSubmonoid ≤ M := by
    let S₂ : Subsemiring (MvPolynomial (Fin n) ℝ) :=
      { carrier :=
          {q | ∃ s₀ s₁ : MvPolynomial (Fin n) ℝ, IsSumSq s₀ ∧ IsSumSq s₁ ∧ q = s₀ + s₁ * f₂}
        zero_mem' := ⟨0, 0, .zero, .zero, by simp⟩
        one_mem' := ⟨1, 0, .one, .zero, by simp⟩
        add_mem' := by
          rintro _ _ ⟨a₀, a₁, ha₀, ha₁, rfl⟩ ⟨b₀, b₁, hb₀, hb₁, rfl⟩
          exact ⟨a₀ + b₀, a₁ + b₁, ha₀.add hb₀, ha₁.add hb₁, by ring⟩
        mul_mem' := by
          rintro _ _ ⟨a₀, a₁, ha₀, ha₁, rfl⟩ ⟨b₀, b₁, hb₀, hb₁, rfl⟩
          exact ⟨a₀ * b₀ + a₁ * b₁ * f₂ ^ 2, a₀ * b₁ + a₁ * b₀,
            (ha₀.mul hb₀).add ((ha₁.mul hb₁).mul (IsSquare.sq f₂).isSumSq),
            (ha₀.mul hb₁).add (ha₁.mul hb₀), by ring⟩ }
    have hS₂ : Subsemiring.preorderingClosure ({f₂} : Set (MvPolynomial (Fin n) ℝ)) ≤ S₂ :=
      Subsemiring.preorderingClosure_le_iff.mpr
        ⟨fun s hs ↦ ⟨s, 0, Subsemiring.mem_sumSq.mp hs, .zero, by simp⟩,
          fun g hg ↦ ⟨0, 1, .zero, .one, by rw [Set.mem_singleton_iff.mp hg]; ring⟩⟩
    intro q hq
    obtain ⟨s₀, s₁, hs₀, hs₁, rfl⟩ := hS₂ hq
    exact M.add_mem (hM_qm.mem_of_isSumSq hs₀)
      (hM_qm.isSumSq_mul_mem hs₁ (AddSubmonoid.subset_quadraticModuleClosure G (by simp [G])))
  have hM_arch : M.IsArchimedeanQuadraticModule :=
    ⟨hM_qm, fun f ↦ let ⟨k, hk⟩ := hPre_arch.2 f; ⟨k, hPre_le hk⟩⟩
  have hpos : ∀ y ∈ MvPolynomial.basicClosedSet (M : Set (MvPolynomial (Fin n) ℝ)),
      0 < MvPolynomial.eval y (-f₁) := by
    rw [MvPolynomial.basicClosedSet_quadraticModuleClosure]
    intro y hy
    let x : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm y
    have hx2 : 0 ≤ polyEval f₂ x := hy f₂ (by simp [G])
    have hxh : ∀ j, polyEval (h j) x = 0 := fun j ↦ by
      have hposj : 0 ≤ MvPolynomial.eval y (h j) := hy (h j) (by simp [G])
      have hnegj : 0 ≤ MvPolynomial.eval y (-h j) := hy (-h j) (by simp [G])
      rw [map_neg] at hnegj
      change MvPolynomial.eval y (h j) = 0
      linarith
    have hx1 : ¬ (0 ≤ polyEval f₁ x) := fun hx1 ↦ by
      have hx_mem : x ∈ {x : EuclideanSpace ℝ (Fin n) |
          0 ≤ polyEval f₁ x ∧ 0 ≤ polyEval f₂ x ∧ ∀ j, polyEval (h j) x = 0} :=
        ⟨hx1, hx2, hxh⟩
      rw [hEmpty] at hx_mem
      exact hx_mem
    rw [map_neg]
    change ¬ (0 ≤ MvPolynomial.eval y f₁) at hx1
    linarith
  have hneg_f1_mem : -f₁ ∈ M :=
    MvPolynomial.mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule hM_arch hpos
  let M₀ : AddSubmonoid (MvPolynomial (Fin n) ℝ) :=
    { carrier := {q | ∃ (s₀ s₂ : MvPolynomial (Fin n) ℝ)
          (p : Fin (m + 1) → MvPolynomial (Fin n) ℝ),
        IsSumSq s₀ ∧ IsSumSq s₂ ∧ q = s₀ + s₂ * f₂ + ∑ j, p j * h j}
      zero_mem' := ⟨0, 0, 0, .zero, .zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₀, a₂, pa, ha₀, ha₂, rfl⟩ ⟨b₀, b₂, pb, hb₀, hb₂, rfl⟩
        refine ⟨a₀ + b₀, a₂ + b₂, pa + pb, ha₀.add hb₀, ha₂.add hb₂, ?_⟩
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        ring }
  have hM₀_qm : M₀.IsQuadraticModule := by
    refine AddSubmonoid.isQuadraticModule_iff.mpr ⟨⟨1, 0, 0, .one, .zero, by simp⟩, ?_⟩
    rintro a _ ⟨s₀, s₂, p, hs₀, hs₂, rfl⟩
    refine ⟨a ^ 2 * s₀, a ^ 2 * s₂, fun j ↦ a ^ 2 * p j,
      (IsSquare.sq a).isSumSq.mul hs₀, (IsSquare.sq a).isSumSq.mul hs₂, ?_⟩
    simp only [mul_add, Finset.mul_sum, mul_assoc]
  have hM_le : M ≤ M₀ := by
    rw [AddSubmonoid.quadraticModuleClosure_le_iff hM₀_qm]
    intro g hg
    rcases hg with (rfl | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · exact ⟨0, 1, 0, .zero, .one, by simp⟩
    · exact ⟨0, 0, Pi.single j 1, .zero, .zero, by simp [Pi.single_apply]⟩
    · exact ⟨0, 0, Pi.single j (-1), .zero, .zero, by simp [Pi.single_apply]⟩
  obtain ⟨s₀, s₂, p, hs₀, hs₂, hq⟩ := hM_le hneg_f1_mem
  have hrew : -(f₁ + s₂ * f₂) - ∑ j, p j * h j = s₀ := by
    calc -(f₁ + s₂ * f₂) - ∑ j, p j * h j
        = -f₁ - s₂ * f₂ - ∑ j, p j * h j := by ring
      _ = (s₀ + s₂ * f₂ + ∑ j, p j * h j) - s₂ * f₂ - ∑ j, p j * h j := by rw [hq]
      _ = s₀ := by ring
  exact ⟨s₂, p, hs₂, hrew ▸ hs₀⟩

end Positivstellensaetze

/-! ### Polynomial gradients and SOS stability/safety certificates -/

section Certificates

/-- Symbolic partial-derivative gradient vector `(∂V/∂x₀, ..., ∂V/∂x_{n-1})` of a multivariate
polynomial `V : MvPolynomial (Fin n) ℝ`. -/
@[expose] noncomputable def PolyGradient {n : ℕ} (V : MvPolynomial (Fin n) ℝ) :
    Fin n → MvPolynomial (Fin n) ℝ :=
  fun i ↦ MvPolynomial.pderiv i V

/-- Explicit definitional formula for `PolyGradient`. -/
theorem polyGradient_def {n : ℕ} (V : MvPolynomial (Fin n) ℝ) :
    PolyGradient V = fun i ↦ MvPolynomial.pderiv i V := rfl

/-- Coordinate evaluation of `PolyGradient`. -/
@[simp, grind =] theorem polyGradient_apply {n : ℕ} (V : MvPolynomial (Fin n) ℝ) (i : Fin n) :
    PolyGradient V i = MvPolynomial.pderiv i V := rfl

/-- Fréchet differentiability of `polyEval V` on `EuclideanSpace ℝ (Fin n)` with derivative given
by the partial-derivative linear combination `∑ i, eval x (pderiv i V) • EuclideanSpace.proj i`. -/
theorem hasFDerivAt_polyEval {n : ℕ} (V : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (polyEval V)
      (∑ i : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv i V) •
        EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  classical
  induction V using MvPolynomial.induction_on with
  | C r =>
    have hconst : polyEval (MvPolynomial.C r : MvPolynomial (Fin n) ℝ) = fun _ ↦ r := by
      ext y; simp [polyEval_apply]
    rw [hconst]
    simpa [MvPolynomial.pderiv_C] using hasFDerivAt_const r x
  | add p q ihp ihq =>
    have hadd : polyEval (p + q) = polyEval p + polyEval q := by
      ext y; simp [polyEval_apply]
    rw [hadd]
    simpa [map_add, add_smul, Finset.sum_add_distrib] using ihp.add ihq
  | mul_X p j ihp =>
    have hmul : polyEval (p * X j) = fun y ↦ polyEval p y * EuclideanSpace.proj (𝕜 := ℝ) j y := by
      ext y; simp [polyEval_apply]
    rw [hmul]
    have hproj : HasFDerivAt (EuclideanSpace.proj (𝕜 := ℝ) j)
        (EuclideanSpace.proj (𝕜 := ℝ) j) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
    have hd := ihp.mul hproj
    have hsum :
        polyEval p x • EuclideanSpace.proj (𝕜 := ℝ) j +
          (EuclideanSpace.proj (𝕜 := ℝ) j x) •
            ∑ i : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv i p) •
              EuclideanSpace.proj (𝕜 := ℝ) i =
        ∑ i : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv i (p * X j)) •
          EuclideanSpace.proj (𝕜 := ℝ) i := by
      have hterm : ∀ i : Fin n,
          MvPolynomial.eval x (MvPolynomial.pderiv i (p * X j)) •
            EuclideanSpace.proj (𝕜 := ℝ) i =
          (if i = j then polyEval p x else 0) • EuclideanSpace.proj (𝕜 := ℝ) i +
            (EuclideanSpace.proj (𝕜 := ℝ) j x) •
              (MvPolynomial.eval x (MvPolynomial.pderiv i p) •
                EuclideanSpace.proj (𝕜 := ℝ) i) := fun i ↦ by
        by_cases hij : i = j
        · subst hij
          simp [polyEval_apply, add_smul, smul_smul]
        · simp [hij, smul_smul]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum]
      simp
    exact hsum ▸ hd

/-- The Fréchet derivative of `polyEval V` at `x : EuclideanSpace ℝ (Fin n)` equals the
coordinate-projection linear combination weighted by
`MvPolynomial.eval x (MvPolynomial.pderiv i V)`. -/
theorem fderiv_polyEval {n : ℕ} (V : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (polyEval V) x =
      ∑ i : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv i V) •
        EuclideanSpace.proj (𝕜 := ℝ) i :=
  (hasFDerivAt_polyEval V x).fderiv

/-- Directional Fréchet derivative of `polyEval V` at `x` along `v`. -/
theorem fderiv_polyEval_apply {n : ℕ} (V : MvPolynomial (Fin n) ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (polyEval V) x v =
      ∑ i : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv i V) * v i := by
  rw [fderiv_polyEval]
  simp [smul_eq_mul]

/-- Polynomial evaluation `polyEval p` is continuous on `EuclideanSpace ℝ (Fin n)`. -/
@[continuity, fun_prop] theorem continuous_polyEval {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Continuous (polyEval p) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasFDerivAt_polyEval p x).continuousAt

/-- Rational state-feedback controller `u(x) = p(x) / s₁(x)` synthesized from polynomial numerator
`p : Fin m → MvPolynomial (Fin n) ℝ` and positive denominator `s₁ : MvPolynomial (Fin n) ℝ`. -/
@[expose] noncomputable def rationalController {n m : ℕ} (s₁ : MvPolynomial (Fin n) ℝ)
    (p : Fin m → MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun j ↦ polyEval (p j) x / polyEval s₁ x)

/-- Explicit definitional formula for `rationalController`. -/
theorem rationalController_def {n m : ℕ} (s₁ : MvPolynomial (Fin n) ℝ)
    (p : Fin m → MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    rationalController s₁ p x = WithLp.toLp 2 (fun j ↦ polyEval (p j) x / polyEval s₁ x) := rfl

/-- Coordinate evaluation of `rationalController`. -/
@[simp, grind =] theorem rationalController_apply {n m : ℕ} (s₁ : MvPolynomial (Fin n) ℝ)
    (p : Fin m → MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    rationalController s₁ p x j = polyEval (p j) x / polyEval s₁ x := rfl

/-- Clearing the denominator `s₁(x)` in the closed-loop vector field under `rationalController`. -/
theorem polyEval_s₁_mul_closedLoop_rationalController {n m : ℕ}
    (sys : PolyControlSystem n m) (s₁ : MvPolynomial (Fin n) ℝ)
    (p : Fin m → MvPolynomial (Fin n) ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hs₁ : polyEval s₁ x ≠ 0) (i : Fin n) :
    polyEval s₁ x * (sys.closedLoop (rationalController s₁ p) x) i =
      polyEval s₁ x * polyEval (sys.f i) x +
        ∑ j, polyEval (sys.G i j) x * polyEval (p j) x := by
  rw [PolyControlSystem.closedLoop_apply, mul_add, Finset.mul_sum]
  refine congrArg (polyEval s₁ x * polyEval (sys.f i) x + ·)
    (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [rationalController_apply]
  field_simp [hs₁]

private lemma polyEval_s₁_mul_fderiv_closedLoop {n m : ℕ}
    (sys : PolyControlSystem n m) (F s₁ : MvPolynomial (Fin n) ℝ)
    (p : Fin m → MvPolynomial (Fin n) ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hs₁ : polyEval s₁ x ≠ 0) :
    polyEval s₁ x * fderiv ℝ (polyEval F) x (sys.closedLoop (rationalController s₁ p) x) =
      ∑ i : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv i F) *
        MvPolynomial.eval x (s₁ * sys.f i + ∑ j, sys.G i j * p j) := by
  rw [fderiv_polyEval_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show polyEval s₁ x * (MvPolynomial.eval x (MvPolynomial.pderiv i F) *
      (sys.closedLoop (rationalController s₁ p) x) i) =
    MvPolynomial.eval x (MvPolynomial.pderiv i F) *
      (polyEval s₁ x * (sys.closedLoop (rationalController s₁ p) x) i) by ring]
  rw [polyEval_s₁_mul_closedLoop_rationalController sys s₁ p hs₁ i]
  simp only [polyEval_apply, map_add, map_mul, map_sum]

private lemma le_polyEval_of_isSumSq_sub_C {n : ℕ} {s : MvPolynomial (Fin n) ℝ} {r : ℝ}
    (hs : IsSumSq (s - MvPolynomial.C r)) (x : EuclideanSpace ℝ (Fin n)) :
    r ≤ polyEval s x := by
  have hev := polyEval_nonneg_of_isSumSq hs x
  dsimp only [polyEval] at hev ⊢
  simp only [map_sub, eval_C] at hev
  linarith

/-- SOS certificate for a polynomial Control Lyapunov Function (CLF) `V` with positive-definite
regularization `l`, denominator `s₁`, feedback numerator `p`, and lower bound `ε₁ > 0`. -/
@[expose] def IsCLFSOSCertificate {n m : ℕ} (sys : PolyControlSystem n m)
    (V l s₁ : MvPolynomial (Fin n) ℝ) (p : Fin m → MvPolynomial (Fin n) ℝ) (ε₁ : ℝ) : Prop :=
  (∃ xStar : EuclideanSpace ℝ (Fin n),
    IsPosDefWrt (polyEval V) xStar ∧
    polyEval l xStar = 0 ∧
    ∀ x, x ≠ xStar → polyEval l x ≠ 0) ∧
  0 < ε₁ ∧
  IsSumSq (s₁ - MvPolynomial.C ε₁) ∧
  IsSumSq (-∑ i, MvPolynomial.pderiv i V * (s₁ * sys.f i + ∑ j, sys.G i j * p j) - l ^ 2)

/-- Explicit definitional formula for `IsCLFSOSCertificate`. -/
theorem isCLFSOSCertificate_def {n m : ℕ} (sys : PolyControlSystem n m)
    (V l s₁ : MvPolynomial (Fin n) ℝ) (p : Fin m → MvPolynomial (Fin n) ℝ) (ε₁ : ℝ) :
    IsCLFSOSCertificate sys V l s₁ p ε₁ =
      ((∃ xStar : EuclideanSpace ℝ (Fin n),
        IsPosDefWrt (polyEval V) xStar ∧
        polyEval l xStar = 0 ∧
        ∀ x, x ≠ xStar → polyEval l x ≠ 0) ∧
      0 < ε₁ ∧
      IsSumSq (s₁ - MvPolynomial.C ε₁) ∧
      IsSumSq (-∑ i, MvPolynomial.pderiv i V * (s₁ * sys.f i + ∑ j, sys.G i j * p j) - l ^ 2)) :=
  rfl

/-- Characterization of `IsCLFSOSCertificate`. -/
@[grind =] theorem isCLFSOSCertificate_iff {n m : ℕ} (sys : PolyControlSystem n m)
    (V l s₁ : MvPolynomial (Fin n) ℝ) (p : Fin m → MvPolynomial (Fin n) ℝ) (ε₁ : ℝ) :
    IsCLFSOSCertificate sys V l s₁ p ε₁ ↔
      (∃ xStar : EuclideanSpace ℝ (Fin n),
        IsPosDefWrt (polyEval V) xStar ∧
        polyEval l xStar = 0 ∧
        ∀ x, x ≠ xStar → polyEval l x ≠ 0) ∧
      0 < ε₁ ∧
      IsSumSq (s₁ - MvPolynomial.C ε₁) ∧
      IsSumSq (-∑ i, MvPolynomial.pderiv i V * (s₁ * sys.f i + ∑ j, sys.G i j * p j) - l ^ 2) :=
  Iff.rfl

/-- In a CLF SOS certificate, `s₁` is a sum of squares. -/
theorem IsCLFSOSCertificate.isSumSq_s₁ {n m : ℕ} {sys : PolyControlSystem n m}
    {V l s₁ : MvPolynomial (Fin n) ℝ} {p : Fin m → MvPolynomial (Fin n) ℝ} {ε₁ : ℝ}
    (h : IsCLFSOSCertificate sys V l s₁ p ε₁) :
    IsSumSq s₁ :=
  isSumSq_of_sub_C_isSumSq h.2.1.le h.2.2.1

/-- In a CLF SOS certificate, `ε₁ ≤ polyEval s₁ x` everywhere. -/
theorem IsCLFSOSCertificate.le_polyEval_s₁ {n m : ℕ} {sys : PolyControlSystem n m}
    {V l s₁ : MvPolynomial (Fin n) ℝ} {p : Fin m → MvPolynomial (Fin n) ℝ} {ε₁ : ℝ}
    (h : IsCLFSOSCertificate sys V l s₁ p ε₁) (x : EuclideanSpace ℝ (Fin n)) :
    ε₁ ≤ polyEval s₁ x :=
  le_polyEval_of_isSumSq_sub_C h.2.2.1 x

/-- In a CLF SOS certificate, `0 < polyEval s₁ x` everywhere. -/
theorem IsCLFSOSCertificate.pos_polyEval_s₁ {n m : ℕ} {sys : PolyControlSystem n m}
    {V l s₁ : MvPolynomial (Fin n) ℝ} {p : Fin m → MvPolynomial (Fin n) ℝ} {ε₁ : ℝ}
    (h : IsCLFSOSCertificate sys V l s₁ p ε₁) (x : EuclideanSpace ℝ (Fin n)) :
    0 < polyEval s₁ x :=
  lt_of_lt_of_le h.2.1 (h.le_polyEval_s₁ x)

/-- A CLF SOS certificate guarantees strict Lyapunov decrease `∇V(x) · (f(x) + G(x) u(x)) < 0`
away from the equilibrium under `u = rationalController s₁ p`. -/
theorem IsCLFSOSCertificate.clf_dissipation {n m : ℕ} {sys : PolyControlSystem n m}
    {V l s₁ : MvPolynomial (Fin n) ℝ} {p : Fin m → MvPolynomial (Fin n) ℝ} {ε₁ : ℝ}
    (h : IsCLFSOSCertificate sys V l s₁ p ε₁) :
    ∃ xStar : EuclideanSpace ℝ (Fin n),
      IsPosDefWrt (polyEval V) xStar ∧
      ∀ x, x ≠ xStar →
        fderiv ℝ (polyEval V) x (sys.closedLoop (rationalController s₁ p) x) < 0 := by
  obtain ⟨⟨xStar, hV, _, hl_ne⟩, _, _, hsos⟩ := h
  refine ⟨xStar, hV, fun x hx ↦ ?_⟩
  have hs₁_pos : 0 < polyEval s₁ x := pos_polyEval_s₁ ⟨⟨xStar, hV, ‹_›, hl_ne⟩, ‹_›, ‹_›, hsos⟩ x
  have hev := polyEval_nonneg_of_isSumSq hsos x
  dsimp only [polyEval] at hev
  simp only [map_sub, map_neg, map_sum, map_mul, map_pow] at hev
  have hl_pos : 0 < (MvPolynomial.eval x l) ^ 2 := pow_two_pos_of_ne_zero (hl_ne x hx)
  have hprod_neg :
      polyEval s₁ x * fderiv ℝ (polyEval V) x (sys.closedLoop (rationalController s₁ p) x) < 0 := by
    rw [polyEval_s₁_mul_fderiv_closedLoop sys V s₁ p hs₁_pos.ne']
    linarith
  exact neg_of_mul_neg_right hprod_neg hs₁_pos.le

/-- SOS certificate for a polynomial Control Barrier Function (CBF) `B` with multiplier `pTop`,
denominator `s₁`, feedback numerator `p`, and lower bound `ε₁ > 0`. -/
@[expose] def IsCBFSOSCertificate {n m : ℕ} (sys : PolyControlSystem n m)
    (B s₁ : MvPolynomial (Fin n) ℝ) (p : Fin m → MvPolynomial (Fin n) ℝ)
    (pTop : MvPolynomial (Fin n) ℝ) (ε₁ : ℝ) : Prop :=
  0 < ε₁ ∧
  IsSumSq (s₁ - MvPolynomial.C ε₁) ∧
  IsSumSq (-∑ i, MvPolynomial.pderiv i B * (s₁ * sys.f i + ∑ j, sys.G i j * p j) - pTop * B)

/-- Explicit definitional formula for `IsCBFSOSCertificate`. -/
theorem isCBFSOSCertificate_def {n m : ℕ} (sys : PolyControlSystem n m)
    (B s₁ : MvPolynomial (Fin n) ℝ) (p : Fin m → MvPolynomial (Fin n) ℝ)
    (pTop : MvPolynomial (Fin n) ℝ) (ε₁ : ℝ) :
    IsCBFSOSCertificate sys B s₁ p pTop ε₁ =
      (0 < ε₁ ∧
      IsSumSq (s₁ - MvPolynomial.C ε₁) ∧
      IsSumSq (-∑ i, MvPolynomial.pderiv i B * (s₁ * sys.f i + ∑ j, sys.G i j * p j) - pTop * B)) :=
  rfl

/-- Characterization of `IsCBFSOSCertificate`. -/
@[grind =] theorem isCBFSOSCertificate_iff {n m : ℕ} (sys : PolyControlSystem n m)
    (B s₁ : MvPolynomial (Fin n) ℝ) (p : Fin m → MvPolynomial (Fin n) ℝ)
    (pTop : MvPolynomial (Fin n) ℝ) (ε₁ : ℝ) :
    IsCBFSOSCertificate sys B s₁ p pTop ε₁ ↔
      0 < ε₁ ∧
      IsSumSq (s₁ - MvPolynomial.C ε₁) ∧
      IsSumSq (-∑ i, MvPolynomial.pderiv i B * (s₁ * sys.f i + ∑ j, sys.G i j * p j) - pTop * B) :=
  Iff.rfl

/-- In a CBF SOS certificate, `s₁` is a sum of squares. -/
theorem IsCBFSOSCertificate.isSumSq_s₁ {n m : ℕ} {sys : PolyControlSystem n m}
    {B s₁ : MvPolynomial (Fin n) ℝ} {p : Fin m → MvPolynomial (Fin n) ℝ}
    {pTop : MvPolynomial (Fin n) ℝ} {ε₁ : ℝ}
    (h : IsCBFSOSCertificate sys B s₁ p pTop ε₁) :
    IsSumSq s₁ :=
  isSumSq_of_sub_C_isSumSq h.1.le h.2.1

/-- In a CBF SOS certificate, `ε₁ ≤ polyEval s₁ x` everywhere. -/
theorem IsCBFSOSCertificate.le_polyEval_s₁ {n m : ℕ} {sys : PolyControlSystem n m}
    {B s₁ : MvPolynomial (Fin n) ℝ} {p : Fin m → MvPolynomial (Fin n) ℝ}
    {pTop : MvPolynomial (Fin n) ℝ} {ε₁ : ℝ}
    (h : IsCBFSOSCertificate sys B s₁ p pTop ε₁) (x : EuclideanSpace ℝ (Fin n)) :
    ε₁ ≤ polyEval s₁ x :=
  le_polyEval_of_isSumSq_sub_C h.2.1 x

/-- In a CBF SOS certificate, `0 < polyEval s₁ x` everywhere. -/
theorem IsCBFSOSCertificate.pos_polyEval_s₁ {n m : ℕ} {sys : PolyControlSystem n m}
    {B s₁ : MvPolynomial (Fin n) ℝ} {p : Fin m → MvPolynomial (Fin n) ℝ}
    {pTop : MvPolynomial (Fin n) ℝ} {ε₁ : ℝ}
    (h : IsCBFSOSCertificate sys B s₁ p pTop ε₁) (x : EuclideanSpace ℝ (Fin n)) :
    0 < polyEval s₁ x :=
  lt_of_lt_of_le h.1 (h.le_polyEval_s₁ x)

/-- On the zero level set `{x | polyEval B x = 0}`, a CBF SOS certificate enforces
`∇B(x) · (f(x) + G(x) u(x)) ≤ 0` under `u = rationalController s₁ p`. -/
theorem IsCBFSOSCertificate.cbf_dissipation {n m : ℕ} {sys : PolyControlSystem n m}
    {B s₁ : MvPolynomial (Fin n) ℝ} {p : Fin m → MvPolynomial (Fin n) ℝ}
    {pTop : MvPolynomial (Fin n) ℝ} {ε₁ : ℝ}
    (h : IsCBFSOSCertificate sys B s₁ p pTop ε₁) {x : EuclideanSpace ℝ (Fin n)}
    (hx : polyEval B x = 0) :
    fderiv ℝ (polyEval B) x (sys.closedLoop (rationalController s₁ p) x) ≤ 0 := by
  have hs₁_pos : 0 < polyEval s₁ x := h.pos_polyEval_s₁ x
  have hev := polyEval_nonneg_of_isSumSq h.2.2 x
  dsimp only [polyEval] at hev hx
  simp only [map_sub, map_neg, map_sum, map_mul] at hev
  rw [hx, mul_zero, sub_zero] at hev
  have hprod_nonpos :
      polyEval s₁ x * fderiv ℝ (polyEval B) x (sys.closedLoop (rationalController s₁ p) x) ≤ 0 := by
    rw [polyEval_s₁_mul_fderiv_closedLoop sys B s₁ p hs₁_pos.ne']
    linarith
  exact nonpos_of_mul_nonpos_right hprod_nonpos hs₁_pos

/-- Unified SOS compatibility certificate coupling a CLF `V` and `t` CBFs `B : Fin t → ℝ[x]`
via a shared rational controller `p / s₁` and allowable-set polynomials `w : Fin t → ℝ[x]`. -/
@[expose] def IsCompatibleSOSCertificate {n m t : ℕ} (sys : PolyControlSystem n m)
    (V l s₁ : MvPolynomial (Fin n) ℝ) (B : Fin t → MvPolynomial (Fin n) ℝ)
    (p : Fin m → MvPolynomial (Fin n) ℝ) (pTop s₄ : Fin t → MvPolynomial (Fin n) ℝ)
    (w : Fin t → MvPolynomial (Fin n) ℝ) (ε₁ : ℝ) : Prop :=
  0 < ε₁ ∧
  IsSumSq (-∑ i, MvPolynomial.pderiv i V * (s₁ * sys.f i + ∑ j, sys.G i j * p j) - l ^ 2) ∧
  (∀ k : Fin t,
    IsSumSq (-∑ i, MvPolynomial.pderiv i (B k) *
      (s₁ * sys.f i + ∑ j, sys.G i j * p j) - pTop k * B k)) ∧
  (∀ k : Fin t, IsSumSq (B k - s₄ k * w k)) ∧
  IsSumSq (s₁ - MvPolynomial.C ε₁) ∧
  ∀ k : Fin t, IsSumSq (s₄ k)

/-- Explicit definitional formula for `IsCompatibleSOSCertificate`. -/
theorem isCompatibleSOSCertificate_def {n m t : ℕ} (sys : PolyControlSystem n m)
    (V l s₁ : MvPolynomial (Fin n) ℝ) (B : Fin t → MvPolynomial (Fin n) ℝ)
    (p : Fin m → MvPolynomial (Fin n) ℝ) (pTop s₄ : Fin t → MvPolynomial (Fin n) ℝ)
    (w : Fin t → MvPolynomial (Fin n) ℝ) (ε₁ : ℝ) :
    IsCompatibleSOSCertificate sys V l s₁ B p pTop s₄ w ε₁ =
      (0 < ε₁ ∧
      IsSumSq (-∑ i, MvPolynomial.pderiv i V * (s₁ * sys.f i + ∑ j, sys.G i j * p j) - l ^ 2) ∧
      (∀ k : Fin t,
        IsSumSq (-∑ i, MvPolynomial.pderiv i (B k) *
          (s₁ * sys.f i + ∑ j, sys.G i j * p j) - pTop k * B k)) ∧
      (∀ k : Fin t, IsSumSq (B k - s₄ k * w k)) ∧
      IsSumSq (s₁ - MvPolynomial.C ε₁) ∧
      ∀ k : Fin t, IsSumSq (s₄ k)) :=
  rfl

/-- Characterization of `IsCompatibleSOSCertificate`. -/
@[grind =] theorem isCompatibleSOSCertificate_iff {n m t : ℕ} (sys : PolyControlSystem n m)
    (V l s₁ : MvPolynomial (Fin n) ℝ) (B : Fin t → MvPolynomial (Fin n) ℝ)
    (p : Fin m → MvPolynomial (Fin n) ℝ) (pTop s₄ : Fin t → MvPolynomial (Fin n) ℝ)
    (w : Fin t → MvPolynomial (Fin n) ℝ) (ε₁ : ℝ) :
    IsCompatibleSOSCertificate sys V l s₁ B p pTop s₄ w ε₁ ↔
      0 < ε₁ ∧
      IsSumSq (-∑ i, MvPolynomial.pderiv i V * (s₁ * sys.f i + ∑ j, sys.G i j * p j) - l ^ 2) ∧
      (∀ k : Fin t,
        IsSumSq (-∑ i, MvPolynomial.pderiv i (B k) *
          (s₁ * sys.f i + ∑ j, sys.G i j * p j) - pTop k * B k)) ∧
      (∀ k : Fin t, IsSumSq (B k - s₄ k * w k)) ∧
      IsSumSq (s₁ - MvPolynomial.C ε₁) ∧
      ∀ k : Fin t, IsSumSq (s₄ k) :=
  Iff.rfl

/-- In a compatible SOS certificate, `s₁` is a sum of squares. -/
theorem IsCompatibleSOSCertificate.isSumSq_s₁ {n m t : ℕ} {sys : PolyControlSystem n m}
    {V l s₁ : MvPolynomial (Fin n) ℝ} {B : Fin t → MvPolynomial (Fin n) ℝ}
    {p : Fin m → MvPolynomial (Fin n) ℝ} {pTop s₄ : Fin t → MvPolynomial (Fin n) ℝ}
    {w : Fin t → MvPolynomial (Fin n) ℝ} {ε₁ : ℝ}
    (h : IsCompatibleSOSCertificate sys V l s₁ B p pTop s₄ w ε₁) :
    IsSumSq s₁ :=
  isSumSq_of_sub_C_isSumSq h.1.le h.2.2.2.2.1

/-- In a compatible SOS certificate, `ε₁ ≤ polyEval s₁ x` everywhere. -/
theorem IsCompatibleSOSCertificate.le_polyEval_s₁ {n m t : ℕ} {sys : PolyControlSystem n m}
    {V l s₁ : MvPolynomial (Fin n) ℝ} {B : Fin t → MvPolynomial (Fin n) ℝ}
    {p : Fin m → MvPolynomial (Fin n) ℝ} {pTop s₄ : Fin t → MvPolynomial (Fin n) ℝ}
    {w : Fin t → MvPolynomial (Fin n) ℝ} {ε₁ : ℝ}
    (h : IsCompatibleSOSCertificate sys V l s₁ B p pTop s₄ w ε₁)
    (x : EuclideanSpace ℝ (Fin n)) :
    ε₁ ≤ polyEval s₁ x :=
  le_polyEval_of_isSumSq_sub_C h.2.2.2.2.1 x

/-- In a compatible SOS certificate, `0 < polyEval s₁ x` everywhere. -/
theorem IsCompatibleSOSCertificate.pos_polyEval_s₁ {n m t : ℕ} {sys : PolyControlSystem n m}
    {V l s₁ : MvPolynomial (Fin n) ℝ} {B : Fin t → MvPolynomial (Fin n) ℝ}
    {p : Fin m → MvPolynomial (Fin n) ℝ} {pTop s₄ : Fin t → MvPolynomial (Fin n) ℝ}
    {w : Fin t → MvPolynomial (Fin n) ℝ} {ε₁ : ℝ}
    (h : IsCompatibleSOSCertificate sys V l s₁ B p pTop s₄ w ε₁)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 < polyEval s₁ x :=
  lt_of_lt_of_le h.1 (h.le_polyEval_s₁ x)

/-- Every compatible SOS certificate induces a CBF SOS certificate for each barrier index `k`. -/
theorem IsCompatibleSOSCertificate.isCBFSOSCertificate {n m t : ℕ} {sys : PolyControlSystem n m}
    {V l s₁ : MvPolynomial (Fin n) ℝ} {B : Fin t → MvPolynomial (Fin n) ℝ}
    {p : Fin m → MvPolynomial (Fin n) ℝ} {pTop s₄ : Fin t → MvPolynomial (Fin n) ℝ}
    {w : Fin t → MvPolynomial (Fin n) ℝ} {ε₁ : ℝ}
    (h : IsCompatibleSOSCertificate sys V l s₁ B p pTop s₄ w ε₁) (k : Fin t) :
    IsCBFSOSCertificate sys (B k) s₁ p (pTop k) ε₁ :=
  ⟨h.1, h.2.2.2.2.1, h.2.2.1 k⟩

/-- Every compatible SOS certificate with positive-definite `V` and `l` around `xStar` induces a
CLF SOS certificate. -/
theorem IsCompatibleSOSCertificate.isCLFSOSCertificate {n m t : ℕ} {sys : PolyControlSystem n m}
    {V l s₁ : MvPolynomial (Fin n) ℝ} {B : Fin t → MvPolynomial (Fin n) ℝ}
    {p : Fin m → MvPolynomial (Fin n) ℝ} {pTop s₄ : Fin t → MvPolynomial (Fin n) ℝ}
    {w : Fin t → MvPolynomial (Fin n) ℝ} {ε₁ : ℝ}
    (h : IsCompatibleSOSCertificate sys V l s₁ B p pTop s₄ w ε₁)
    (xStar : EuclideanSpace ℝ (Fin n)) (hV : IsPosDefWrt (polyEval V) xStar)
    (hl0 : polyEval l xStar = 0) (hl_ne : ∀ x, x ≠ xStar → polyEval l x ≠ 0) :
    IsCLFSOSCertificate sys V l s₁ p ε₁ :=
  ⟨⟨xStar, hV, hl0, hl_ne⟩, h.1, h.2.2.2.2.1, h.2.1⟩

end Certificates

end Papers.arxiv_2305_01222
