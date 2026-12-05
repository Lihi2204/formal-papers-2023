module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reyhaneh Aghaei Saem, Ali Hamed Moosavian,
   "Classical Algorithm for the Mean Value problem over Short-Time Hamiltonian Evolutions",
   arXiv:2301.11420, https://arxiv.org/abs/2301.11420. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import TauCeti.Analysis.ODE.DysonSeries
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Finset.NoncommProd

/-!
# Core Definitions for Short-Time Hamiltonian Mean Value Simulation

This module defines the multi-qubit Hilbert space, local operator embeddings, time-ordered Dyson
unitary evolutions, Trotterized product approximations, geometrically 2-local time-dependent
Hamiltonians on finite graphs, and the 2D and 3D square/cubic lattice graphs used throughout our
formalization of Reyhaneh Aghaei Saem and Ali Hamed Moosavian,
*Classical Algorithm for the Mean Value problem over Short-Time Hamiltonian Evolutions*
(`arXiv:2301.11420`).

## Main definitions

* `Papers.arxiv_2301_11420.QubitSpace`, `QubitOp`, `SingleQubitOp`: multi-qubit Hilbert space
  `EuclideanSpace ℂ (V → Bool)` and its C⋆-algebra of bounded linear operators.
* `Papers.arxiv_2301_11420.zeroState`, `expectationValue`: initial product state `|0^n⟩` and
  expectation value `⟨ψ | O | ψ⟩`.
* `Papers.arxiv_2301_11420.embedOp`, `embedSingle`, `tensorObservable`: isometric ⋆-algebra
  embeddings of local subsystem operators and tensor-product observables `O₁ ⊗ ⋯ ⊗ Oₙ`.
* `Papers.arxiv_2301_11420.dysonEvolution`, `trotterUnitary`: exact time-ordered unitary
  evolution (eq. (2), `main.tex:74`) and `N`-step Trotter approximation (eq. (11), `main.tex:181`).
* `Papers.arxiv_2301_11420.graphBall`, `LocalHamiltonian`: graph `L`-neighborhoods and
  geometrically 2-local time-dependent Hamiltonians `H(t) = ∑_e u_e(t) h_e` (Section 3,
  `main.tex:149-158`).
* `Papers.arxiv_2301_11420.gridGraph2D`, `gridGraph3D`: 2D and 3D lattice graphs.
-/

public section

open scoped InnerProductSpace Matrix
open Finset

namespace Papers.arxiv_2301_11420

/-! ### Multi-qubit Hilbert spaces and operator algebras -/

/-- The multi-qubit Hilbert space on a vertex set `V`: `EuclideanSpace ℂ (V → Bool)`. -/
abbrev QubitSpace (V : Type*) := EuclideanSpace ℂ (V → Bool)

/-- Bounded linear operators on the multi-qubit Hilbert space `QubitSpace V`. -/
abbrev QubitOp (V : Type*) := QubitSpace V →L[ℂ] QubitSpace V

/-- Single-qubit bounded linear operators on `EuclideanSpace ℂ Bool`. -/
abbrev SingleQubitOp := EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool

/-- The computational basis product state `|0^n⟩` on qubits indexed by `V`. -/
noncomputable def zeroState (V : Type*) [Fintype V] : QubitSpace V :=
  Cslib.Quantum.ket (fun _ : V ↦ false)

/-- Coordinate value of `zeroState V` on a computational basis bitstring `x`. -/
theorem zeroState_ofLp (V : Type*) [Fintype V] (x : V → Bool) :
    (zeroState V).ofLp x = if x = fun _ : V ↦ false then 1 else 0 :=
  Cslib.Quantum.ket_apply _ x

/-- Norm of the computational basis state `|0^n⟩` is `1`. -/
@[simp]
theorem norm_zeroState (V : Type*) [Fintype V] [DecidableEq V] : ‖zeroState V‖ = 1 :=
  Cslib.Quantum.norm_ket _

/-- Quantum expectation value `⟨ψ | O | ψ⟩` of an operator `O` in state `ψ`. -/
noncomputable def expectationValue {V : Type*} [Fintype V] [DecidableEq V] (ψ : QubitSpace V)
    (O : QubitOp V) : ℂ :=
  ⟪ψ, O ψ⟫_ℂ

/-- Inner-product evaluation of `expectationValue`. -/
theorem expectationValue_eq_inner {V : Type*} [Fintype V] [DecidableEq V] (ψ : QubitSpace V)
    (O : QubitOp V) :
    expectationValue ψ O = ⟪ψ, O ψ⟫_ℂ := by
  unfold expectationValue; rfl

/-- Linearity of `expectationValue` in scalar multiples. -/
theorem expectationValue_smul {V : Type*} [Fintype V] [DecidableEq V] (ψ : QubitSpace V) (c : ℂ)
    (O : QubitOp V) :
    expectationValue ψ (c • O) = c * expectationValue ψ O := by
  simp only [expectationValue, FunLike.coe_smul, Pi.smul_apply, inner_smul_right]

/-- Additivity of `expectationValue` over finite sums. -/
theorem expectationValue_sum {V ι : Type*} [Fintype V] [DecidableEq V] (ψ : QubitSpace V)
    (s : Finset ι) (f : ι → QubitOp V) :
    expectationValue ψ (∑ i ∈ s, f i) = ∑ i ∈ s, expectationValue ψ (f i) := by
  simp only [expectationValue, FunLike.coe_sum, Finset.sum_apply, inner_sum]

/-- The expectation value difference is bounded by the operator norm when `‖ψ‖ = 1`. -/
theorem norm_expectationValue_sub_le {V : Type*} [Fintype V] [DecidableEq V] {ψ : QubitSpace V}
    (hψ : ‖ψ‖ = 1) (A B : QubitOp V) :
    ‖expectationValue ψ A - expectationValue ψ B‖ ≤ ‖A - B‖ := by
  have hsub : expectationValue ψ A - expectationValue ψ B = ⟪ψ, (A - B) ψ⟫_ℂ := by
    simp [expectationValue, inner_sub_right]
  rw [hsub]
  calc
    ‖⟪ψ, (A - B) ψ⟫_ℂ‖ ≤ ‖ψ‖ * ‖(A - B) ψ‖ := norm_inner_le_norm ψ ((A - B) ψ)
    _ ≤ ‖ψ‖ * (‖A - B‖ * ‖ψ‖) := by gcongr; exact (A - B).le_opNorm ψ
    _ = ‖A - B‖ := by rw [hψ]; ring

/-- Expectation value of `U† O U` in `ψ` equals the expectation value of `O` in `U ψ`. -/
theorem expectationValue_conj {V : Type*} [Fintype V] [DecidableEq V] (ψ : QubitSpace V)
    (U O : QubitOp V) :
    expectationValue ψ (star U * O * U) = expectationValue (U ψ) O := by
  simp only [expectationValue, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-! ### Time-ordered Dyson unitary evolution and Trotter products -/

section Dynamics

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]

/-- The skew-adjoint generator `-(i / ℏ) • H(t)` for a time-dependent Hamiltonian `H`. -/
noncomputable def schrodingerGenerator (ℏ : ℝ) (H : ℝ → B) (t : ℝ) : B :=
  (-(Complex.I / (ℏ : ℂ))) • H t

/-- Pointwise formula for `schrodingerGenerator`. -/
theorem schrodingerGenerator_eq (ℏ : ℝ) (H : ℝ → B) (t : ℝ) :
    schrodingerGenerator ℏ H t = (-(Complex.I / (ℏ : ℂ))) • H t := by
  unfold schrodingerGenerator; rfl

/-- Additivity of `schrodingerGenerator` in the Hamiltonian. -/
theorem schrodingerGenerator_add (ℏ : ℝ) (H₁ H₂ : ℝ → B) (t : ℝ) :
    schrodingerGenerator ℏ (fun s ↦ H₁ s + H₂ s) t =
      schrodingerGenerator ℏ H₁ t + schrodingerGenerator ℏ H₂ t := by
  simp [schrodingerGenerator, smul_add]

/-- Continuity of the Schrödinger generator for a continuous Hamiltonian path. -/
@[fun_prop]
theorem continuous_schrodingerGenerator (ℏ : ℝ) {H : ℝ → B} (hH : Continuous H) :
    Continuous (schrodingerGenerator ℏ H) :=
  continuous_const.smul hH

/-- For a Hermitian Hamiltonian path, the Schrödinger generator is skew-adjoint. -/
theorem star_schrodingerGenerator [StarRing B] [StarModule ℂ B] (ℏ : ℝ) {H : ℝ → B}
    (hHerm : ∀ t, IsSelfAdjoint (H t)) (t : ℝ) :
    star (schrodingerGenerator ℏ H t) = -schrodingerGenerator ℏ H t := by
  simp only [schrodingerGenerator, star_smul, (hHerm t).star_eq, star_neg, star_div₀,
    Complex.star_def, Complex.conj_I, Complex.conj_ofReal, neg_div, neg_neg, neg_smul]

/-- The exact time-ordered unitary evolution operator
`U(t) = T : [exp(-(i/ℏ) ∫₀ᵗ H(t') dt')]` (eq. (2), `main.tex:74`), realized via
`TauCeti.dysonSeriesLeft`. -/
noncomputable def dysonEvolution (ℏ : ℝ) (H : ℝ → B) (t : ℝ) : B :=
  TauCeti.dysonSeriesLeft (schrodingerGenerator ℏ H) t

@[simp]
theorem dysonEvolution_zero (ℏ : ℝ) (H : ℝ → B) : dysonEvolution ℏ H 0 = 1 :=
  TauCeti.dysonSeriesLeft_zero _

/-- A single Trotter step `exp(-(i/ℏ) δt H(j δt))` from eq. (11) (`main.tex:181`). -/
noncomputable def trotterStep (ℏ : ℝ) (H : ℝ → B) (δt : ℝ) (j : ℕ) : B :=
  NormedSpace.exp ((-(Complex.I / (ℏ : ℂ)) * (δt : ℂ)) • H ((j : ℝ) * δt))

/-- Pointwise formula for `trotterStep`. -/
theorem trotterStep_eq (ℏ : ℝ) (H : ℝ → B) (δt : ℝ) (j : ℕ) :
    trotterStep ℏ H δt j =
      NormedSpace.exp ((-(Complex.I / (ℏ : ℂ)) * (δt : ℂ)) • H ((j : ℝ) * δt)) := by
  unfold trotterStep; rfl

/-- Right-to-left (time-ordered) product `W_k * W_{k-1} * ⋯ * W_1` of Trotter steps. -/
noncomputable def trotterProdAux (ℏ : ℝ) (H : ℝ → B) (δt : ℝ) : ℕ → B
  | 0 => 1
  | k + 1 => trotterStep ℏ H δt (k + 1) * trotterProdAux ℏ H δt k

@[simp]
theorem trotterProdAux_zero (ℏ : ℝ) (H : ℝ → B) (δt : ℝ) :
    trotterProdAux ℏ H δt 0 = 1 := by
  simp [trotterProdAux]

@[simp]
theorem trotterProdAux_succ (ℏ : ℝ) (H : ℝ → B) (δt : ℝ) (k : ℕ) :
    trotterProdAux ℏ H δt (k + 1) =
      trotterStep ℏ H δt (k + 1) * trotterProdAux ℏ H δt k := by
  simp [trotterProdAux]

/-- The `N`-step Trotter approximation `W(t, N) = ∏_{j=1}^N exp(-(i/ℏ) δt H(j δt))`
with `δt = t / N` (eq. (11), `main.tex:181`), ordered right-to-left in time. -/
noncomputable def trotterUnitary (ℏ : ℝ) (H : ℝ → B) (t : ℝ) (N : ℕ) : B :=
  trotterProdAux ℏ H (t / (N : ℝ)) N

/-- Characterization of `trotterUnitary` via `trotterProdAux`. -/
theorem trotterUnitary_eq (ℏ : ℝ) (H : ℝ → B) (t : ℝ) (N : ℕ) :
    trotterUnitary ℏ H t N = trotterProdAux ℏ H (t / (N : ℝ)) N := by
  unfold trotterUnitary; rfl

section CompleteDynamics

variable [CompleteSpace B]

/-- The Dyson evolution solves the left Schrödinger ODE `U'(t) = -(i/ℏ) H(t) U(t)`. -/
theorem hasDerivAt_dysonEvolution (ℏ : ℝ) {H : ℝ → B} (hH : Continuous H) (t : ℝ) :
    HasDerivAt (dysonEvolution ℏ H) (schrodingerGenerator ℏ H t * dysonEvolution ℏ H t) t :=
  TauCeti.hasDerivAt_dysonSeriesLeft (continuous_schrodingerGenerator ℏ hH) t

/-- Continuity of the Dyson evolution. -/
@[fun_prop]
theorem continuous_dysonEvolution (ℏ : ℝ) {H : ℝ → B} (hH : Continuous H) :
    Continuous (dysonEvolution ℏ H) :=
  TauCeti.continuous_dysonSeriesLeft (continuous_schrodingerGenerator ℏ hH)

/-- The Schrödinger ODE in physics form: `i ℏ U'(t) = H(t) U(t)` (eq. (14), `main.tex:201`). -/
theorem hasDerivAt_dysonEvolution_scaled {ℏ : ℝ} (hℏ : ℏ ≠ 0) {H : ℝ → B} (hH : Continuous H)
    (t : ℝ) :
    HasDerivAt (fun s ↦ (Complex.I * (ℏ : ℂ)) • dysonEvolution ℏ H s)
      (H t * dysonEvolution ℏ H t) t := by
  have hd := (hasDerivAt_dysonEvolution ℏ hH t).const_smul (Complex.I * (ℏ : ℂ))
  refine hd.congr_deriv ?_
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  simp only [schrodingerGenerator, smul_mul_assoc, smul_smul]
  have hcoeff : Complex.I * (ℏ : ℂ) * -(Complex.I / (ℏ : ℂ)) = 1 := by
    field_simp [hℏC]
    simp [Complex.I_sq]
  rw [hcoeff, one_smul]

/-- For a constant Hamiltonian, the Dyson evolution reduces to the exponential `exp(-(i t/ℏ) H)`. -/
theorem dysonEvolution_const (ℏ : ℝ) (H₀ : B) (t : ℝ) :
    dysonEvolution ℏ (fun _ ↦ H₀) t =
      NormedSpace.exp (t • ((-(Complex.I / (ℏ : ℂ))) • H₀)) :=
  TauCeti.dysonSeriesLeft_const _ t

/-- Uniqueness of solutions to `f'(t) = -(i/ℏ) H(t) f(t)`. -/
theorem eq_dysonEvolution_mul (ℏ : ℝ) {H : ℝ → B} (hH : Continuous H) {f : ℝ → B}
    (hf : ∀ t, HasDerivAt f (schrodingerGenerator ℏ H t * f t) t) (t : ℝ) :
    f t = dysonEvolution ℏ H t * f 0 :=
  TauCeti.eq_dysonSeriesLeft_mul (continuous_schrodingerGenerator ℏ hH) hf t

section StarDynamics

variable [StarRing B] [StarModule ℂ B] [ContinuousStar B]

/-- For a Hermitian Hamiltonian path, `star (dysonEvolution ℏ H t)` equals the right Dyson series
of the negated generator. -/
theorem star_dysonEvolution_eq_dysonSeries_neg (ℏ : ℝ) {H : ℝ → B} (hH : Continuous H)
    (hHerm : ∀ t, IsSelfAdjoint (H t)) (t : ℝ) :
    star (dysonEvolution ℏ H t) = TauCeti.dysonSeries (-schrodingerGenerator ℏ H) t := by
  have hcont : Continuous (-schrodingerGenerator ℏ H) :=
    (continuous_schrodingerGenerator ℏ hH).neg
  have hderiv : ∀ s, HasDerivAt (fun r ↦ star (dysonEvolution ℏ H r))
      (star (dysonEvolution ℏ H s) * (-schrodingerGenerator ℏ H) s) s := by
    intro s
    have h1 := (hasDerivAt_dysonEvolution ℏ hH s).star
    refine h1.congr_deriv ?_
    rw [star_mul, star_schrodingerGenerator ℏ hHerm s, Pi.neg_apply]
  have h := TauCeti.eq_mul_dysonSeries hcont hderiv t
  simpa [dysonEvolution_zero] using h

/-- For a continuous Hermitian Hamiltonian path, the Dyson evolution `U(t)` is unitary. -/
theorem dysonEvolution_mem_unitary (ℏ : ℝ) {H : ℝ → B} (hH : Continuous H)
    (hHerm : ∀ t, IsSelfAdjoint (H t)) (t : ℝ) :
    dysonEvolution ℏ H t ∈ unitary B := by
  have hcont := continuous_schrodingerGenerator ℏ hH
  rw [Unitary.mem_iff, star_dysonEvolution_eq_dysonSeries_neg ℏ hH hHerm t]
  exact ⟨TauCeti.dysonSeries_neg_mul_dysonSeriesLeft hcont t,
    TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hcont t⟩

/-- Derivative of the adjoint Dyson evolution `U†(t)`. -/
theorem hasDerivAt_star_dysonEvolution (ℏ : ℝ) {H : ℝ → B} (hH : Continuous H)
    (hHerm : ∀ t, IsSelfAdjoint (H t)) (t : ℝ) :
    HasDerivAt (fun s ↦ star (dysonEvolution ℏ H s))
      (-(star (dysonEvolution ℏ H t) * schrodingerGenerator ℏ H t)) t := by
  have h1 := (hasDerivAt_dysonEvolution ℏ hH t).star
  refine h1.congr_deriv ?_
  rw [star_mul, star_schrodingerGenerator ℏ hHerm t, mul_neg]

/-- The exponential of `-(i/ℏ) δt H₀` is unitary whenever `H₀` is self-adjoint. -/
theorem exp_smul_mem_unitary (ℏ : ℝ) {H₀ : B} (hHerm : IsSelfAdjoint H₀) (δt : ℝ) :
    NormedSpace.exp ((-(Complex.I / (ℏ : ℂ)) * (δt : ℂ)) • H₀) ∈ unitary B := by
  have h1 : (-(Complex.I / (ℏ : ℂ)) * (δt : ℂ)) • H₀ =
      δt • ((-(Complex.I / (ℏ : ℂ))) • H₀) := by
    rw [← Complex.coe_smul, smul_smul, mul_comm]
  rw [h1, ← dysonEvolution_const]
  exact dysonEvolution_mem_unitary ℏ continuous_const (fun _ ↦ hHerm) δt

/-- Every Trotter product of a Hermitian Hamiltonian path is unitary. -/
theorem trotterProdAux_mem_unitary (ℏ : ℝ) {H : ℝ → B} (hHerm : ∀ t, IsSelfAdjoint (H t))
    (δt : ℝ) (k : ℕ) :
    trotterProdAux ℏ H δt k ∈ unitary B := by
  induction k with
  | zero => exact one_mem _
  | succ k ih =>
    rw [trotterProdAux_succ]
    exact mul_mem (exp_smul_mem_unitary ℏ (hHerm _) δt) ih

/-- The `N`-step Trotter approximation `W(t, N)` is unitary for Hermitian `H`. -/
theorem trotterUnitary_mem_unitary (ℏ : ℝ) {H : ℝ → B} (hHerm : ∀ t, IsSelfAdjoint (H t))
    (t : ℝ) (N : ℕ) :
    trotterUnitary ℏ H t N ∈ unitary B :=
  trotterProdAux_mem_unitary ℏ hHerm _ N

end StarDynamics

end CompleteDynamics

end Dynamics

/-! ### Telescoping product inequality for contractions -/

/-- Telescoping norm bound for finite ordered list products of contractions:
`‖(∏ aᵢ) - (∏ bᵢ)‖ ≤ ∑ ‖aᵢ - bᵢ‖` when `‖aᵢ‖ ≤ 1` and `‖bᵢ‖ ≤ 1`. -/
theorem norm_list_prod_sub_le {B : Type*} [NormedRing B] [NormOneClass B] {ι : Type*}
    (l : List ι) (a b : ι → B) (ha : ∀ x ∈ l, ‖a x‖ ≤ 1) (hb : ∀ x ∈ l, ‖b x‖ ≤ 1) :
    ‖(l.map a).prod - (l.map b).prod‖ ≤ (l.map fun x ↦ ‖a x - b x‖).sum := by
  have hprod_le : ∀ (xs : List ι) (f : ι → B), (∀ x ∈ xs, ‖f x‖ ≤ 1) → ‖(xs.map f).prod‖ ≤ 1 := by
    intro xs f hf
    induction xs with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons, List.prod_cons]
      calc ‖f y * (ys.map f).prod‖ ≤ ‖f y‖ * ‖(ys.map f).prod‖ := norm_mul_le _ _
        _ ≤ 1 * 1 := mul_le_mul (hf y (by simp))
            (ih fun z hz ↦ hf z (List.mem_cons_of_mem _ hz)) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have hax : ‖a x‖ ≤ 1 := ha x (by simp)
    have hpb : ‖(xs.map b).prod‖ ≤ 1 := hprod_le xs b fun z hz ↦ hb z (List.mem_cons_of_mem _ hz)
    have hsplit : a x * (xs.map a).prod - b x * (xs.map b).prod =
        a x * ((xs.map a).prod - (xs.map b).prod) + (a x - b x) * (xs.map b).prod := by
      rw [mul_sub, sub_mul]; abel
    rw [hsplit]
    calc
      ‖a x * ((xs.map a).prod - (xs.map b).prod) + (a x - b x) * (xs.map b).prod‖
        ≤ ‖a x * ((xs.map a).prod - (xs.map b).prod)‖ + ‖(a x - b x) * (xs.map b).prod‖ :=
          norm_add_le _ _
      _ ≤ ‖a x‖ * ‖(xs.map a).prod - (xs.map b).prod‖ + ‖a x - b x‖ * ‖(xs.map b).prod‖ := by
          gcongr <;> exact norm_mul_le _ _
      _ ≤ 1 * ‖(xs.map a).prod - (xs.map b).prod‖ + ‖a x - b x‖ * 1 := by
          gcongr
      _ = ‖a x - b x‖ + ‖(xs.map a).prod - (xs.map b).prod‖ := by ring
      _ ≤ ‖a x - b x‖ + (xs.map fun y ↦ ‖a y - b y‖).sum := by
          gcongr
          exact ih (fun z hz ↦ ha z (List.mem_cons_of_mem _ hz))
            (fun z hz ↦ hb z (List.mem_cons_of_mem _ hz))

/-! ### Isometric local operator embeddings -/

section Embeddings

variable {V : Type*}

/-- Restriction of a bitstring `x : V → Bool` to a subset `S : Finset V`. -/
def restrictBits (S : Finset V) (x : V → Bool) : S → Bool := fun v ↦ x v.1

@[simp]
theorem restrictBits_apply (S : Finset V) (x : V → Bool) (v : S) :
    restrictBits S x v = x v.1 := by
  unfold restrictBits; rfl

/-- Exterior configuration of a bitstring `x : V → Bool` outside `S : Finset V`. -/
def exteriorBits (S : Finset V) (x : V → Bool) : {v : V // v ∉ S} → Bool := fun v ↦ x v.1

@[simp]
theorem exteriorBits_apply (S : Finset V) (x : V → Bool) (v : {v : V // v ∉ S}) :
    exteriorBits S x v = x v.1 := by
  unfold exteriorBits; rfl

section SplitBits

variable [DecidableEq V]

/-- Equivalence splitting `V → Bool` into interior bits on `S` and exterior bits off `S`. -/
def splitBitsEquiv (S : Finset V) :
    (V → Bool) ≃ (S → Bool) × ({v : V // v ∉ S} → Bool) where
  toFun x := (restrictBits S x, exteriorBits S x)
  invFun p v := if h : v ∈ S then p.1 ⟨v, h⟩ else p.2 ⟨v, h⟩
  left_inv x := by
    ext v
    by_cases h : v ∈ S <;> simp [restrictBits, exteriorBits, h]
  right_inv p := by
    ext v
    · simp [restrictBits, v.2]
    · simp [exteriorBits, v.2]

theorem splitBitsEquiv_symm_apply_of_mem (S : Finset V) (b : S → Bool)
    (r : {v : V // v ∉ S} → Bool) {v : V} (hv : v ∈ S) :
    (splitBitsEquiv S).symm (b, r) v = b ⟨v, hv⟩ := by
  simp [splitBitsEquiv, hv]

theorem splitBitsEquiv_symm_apply_of_notMem (S : Finset V) (b : S → Bool)
    (r : {v : V // v ∉ S} → Bool) {v : V} (hv : v ∉ S) :
    (splitBitsEquiv S).symm (b, r) v = r ⟨v, hv⟩ := by
  simp [splitBitsEquiv, hv]

@[simp]
theorem restrictBits_splitBitsEquiv_symm (S : Finset V) (b : S → Bool)
    (r : {v : V // v ∉ S} → Bool) :
    restrictBits S ((splitBitsEquiv S).symm (b, r)) = b := by
  ext v; exact splitBitsEquiv_symm_apply_of_mem S b r v.2

@[simp]
theorem exteriorBits_splitBitsEquiv_symm (S : Finset V) (b : S → Bool)
    (r : {v : V // v ∉ S} → Bool) :
    exteriorBits S ((splitBitsEquiv S).symm (b, r)) = r := by
  ext v; exact splitBitsEquiv_symm_apply_of_notMem S b r v.2

section MatrixEmbed

variable [Fintype V]

/-- Matrix-level embedding of an operator supported on `S ⊆ V` into the full qubit space `V`,
acting as the identity on all qubits outside `S`. -/
def embedMatrix (S : Finset V) (A : Matrix (S → Bool) (S → Bool) ℂ) :
    Matrix (V → Bool) (V → Bool) ℂ :=
  Matrix.of fun y x ↦
    if ∀ v : V, v ∉ S → y v = x v then
      A (restrictBits S y) (restrictBits S x)
    else 0

theorem embedMatrix_apply (S : Finset V) (A : Matrix (S → Bool) (S → Bool) ℂ) (y x : V → Bool) :
    embedMatrix S A y x =
      if ∀ v : V, v ∉ S → y v = x v then A (restrictBits S y) (restrictBits S x) else 0 := by
  unfold embedMatrix; rfl

theorem embedMatrix_one (S : Finset V) :
    embedMatrix S (1 : Matrix (S → Bool) (S → Bool) ℂ) = 1 := by
  ext y x
  simp only [embedMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases hyx : y = x
  · subst hyx; simp
  · split_ifs with h1 h2
    · exfalso
      apply hyx
      ext v
      by_cases hv : v ∈ S
      · exact congrFun h2 ⟨v, hv⟩
      · exact h1 v hv
    · rfl
    · rfl

theorem embedMatrix_add (S : Finset V) (A B : Matrix (S → Bool) (S → Bool) ℂ) :
    embedMatrix S (A + B) = embedMatrix S A + embedMatrix S B := by
  ext y x
  simp only [embedMatrix, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> simp

theorem embedMatrix_smul (S : Finset V) (c : ℂ) (A : Matrix (S → Bool) (S → Bool) ℂ) :
    embedMatrix S (c • A) = c • embedMatrix S A := by
  ext y x
  simp only [embedMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem embedMatrix_conjTranspose (S : Finset V) (A : Matrix (S → Bool) (S → Bool) ℂ) :
    embedMatrix S Aᴴ = (embedMatrix S A)ᴴ := by
  ext y x
  simp only [embedMatrix, Matrix.of_apply, Matrix.conjTranspose_apply]
  have heq : (∀ v : V, v ∉ S → y v = x v) ↔ (∀ v : V, v ∉ S → x v = y v) :=
    ⟨fun h v hv ↦ (h v hv).symm, fun h v hv ↦ (h v hv).symm⟩
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (heq.mp h1) h2
  · exact absurd (heq.mpr h2) h1
  · simp

theorem embedMatrix_mul (S : Finset V) (A B : Matrix (S → Bool) (S → Bool) ℂ) :
    embedMatrix S (A * B) = embedMatrix S A * embedMatrix S B := by
  ext y x
  simp only [embedMatrix, Matrix.of_apply, Matrix.mul_apply]
  by_cases hxy : ∀ v : V, v ∉ S → y v = x v
  · rw [ite_eq_left hxy]
    rw [← (splitBitsEquiv S).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single (exteriorBits S x)]
    · have h1 : ∀ v : V, v ∉ S → y v = (splitBitsEquiv S).symm (b, exteriorBits S x) v := by
        intro v hv
        rw [splitBitsEquiv_symm_apply_of_notMem S b (exteriorBits S x) hv, exteriorBits_apply]
        exact hxy v hv
      have h2 : ∀ v : V, v ∉ S → (splitBitsEquiv S).symm (b, exteriorBits S x) v = x v := by
        intro v hv
        rw [splitBitsEquiv_symm_apply_of_notMem S b (exteriorBits S x) hv, exteriorBits_apply]
      rw [ite_eq_left h1, ite_eq_left h2, restrictBits_splitBitsEquiv_symm]
    · intro r _ hr
      have hne : ¬∀ v : V, v ∉ S → (splitBitsEquiv S).symm (b, r) v = x v := by
        intro hall
        apply hr
        ext v
        simpa [splitBitsEquiv_symm_apply_of_notMem S b r v.2, exteriorBits_apply] using hall v.1 v.2
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right hxy]
    symm
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases h1 : ∀ v : V, v ∉ S → y v = z v
    · have h2 : ¬∀ v : V, v ∉ S → z v = x v := fun h2 ↦
        hxy fun v hv ↦ (h1 v hv).trans (h2 v hv)
      simp [h2]
    · simp [h1]

/-- Isometric ⋆-algebra embedding of local operators on `S ⊆ V` into `QubitOp V`. -/
noncomputable def embedOp (S : Finset V) : QubitOp S →⋆ₐ[ℂ] QubitOp V where
  toFun A :=
    Matrix.toEuclideanCLM (𝕜 := ℂ) (embedMatrix S ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm A))
  map_one' := by simp [embedMatrix_one]
  map_mul' A B := by simp [embedMatrix_mul]
  map_zero' := by
    have h0 : embedMatrix S (0 : Matrix (S → Bool) (S → Bool) ℂ) = 0 := by
      ext y x; simp [embedMatrix]
    simp [h0]
  map_add' A B := by simp [embedMatrix_add]
  commutes' c := by
    change Matrix.toEuclideanCLM (𝕜 := ℂ)
      (embedMatrix S ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (algebraMap ℂ (QubitOp S) c))) =
      algebraMap ℂ (QubitOp V) c
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, map_one,
      embedMatrix_smul, embedMatrix_one, map_smul, map_one]
  map_star' A := by
    change Matrix.toEuclideanCLM (𝕜 := ℂ)
      (embedMatrix S ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (star A))) =
      star (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (embedMatrix S ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm A)))
    rw [map_star, Matrix.star_eq_conjTranspose, embedMatrix_conjTranspose,
      ← Matrix.star_eq_conjTranspose, map_star]

/-- Matrix entries of `embedOp S A`. -/
theorem toMatrix_embedOp (S : Finset V) (A : QubitOp S) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (embedOp S A) =
      embedMatrix S ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm A) := by
  simp [embedOp]

/-- Fiberwise action of `embedOp S A`: restricting a vector to fixed exterior bits `r`
commutes with `embedOp S A`. -/
theorem embedOp_apply_ofLp (S : Finset V) (A : QubitOp S) (ψ : QubitSpace V)
    (b : S → Bool) (r : {v : V // v ∉ S} → Bool) :
    (embedOp S A ψ).ofLp ((splitBitsEquiv S).symm (b, r)) =
      (A (WithLp.toLp 2 fun b' ↦ ψ.ofLp ((splitBitsEquiv S).symm (b', r)))).ofLp b := by
  have hL : (embedOp S A ψ).ofLp =
      embedMatrix S ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm A) *ᵥ ψ.ofLp := by
    rw [← Matrix.ofLp_toEuclideanCLM (𝕜 := ℂ)]
    rfl
  have hR : (A (WithLp.toLp 2 fun b' ↦ ψ.ofLp ((splitBitsEquiv S).symm (b', r)))).ofLp =
      (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm A *ᵥ
        fun b' ↦ ψ.ofLp ((splitBitsEquiv S).symm (b', r)) := by
    conv_lhs => rw [← (Matrix.toEuclideanCLM (𝕜 := ℂ)).apply_symm_apply A]
    rw [Matrix.ofLp_toEuclideanCLM]
  rw [hL, hR]
  simp only [Matrix.mulVec, dotProduct, embedMatrix, Matrix.of_apply]
  rw [← (splitBitsEquiv S).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b' _ ↦ ?_
  rw [Finset.sum_eq_single r]
  · have hcond : ∀ v : V, v ∉ S →
        (splitBitsEquiv S).symm (b, r) v = (splitBitsEquiv S).symm (b', r) v := by
      intro v hv
      rw [splitBitsEquiv_symm_apply_of_notMem S b r hv,
        splitBitsEquiv_symm_apply_of_notMem S b' r hv]
    rw [ite_eq_left hcond, restrictBits_splitBitsEquiv_symm, restrictBits_splitBitsEquiv_symm]
  · intro r' _ hr'
    have hne : ¬∀ v : V, v ∉ S →
        (splitBitsEquiv S).symm (b, r) v = (splitBitsEquiv S).symm (b', r') v := by
      intro h
      apply hr'
      ext v
      have hv := h v.1 v.2
      rw [splitBitsEquiv_symm_apply_of_notMem S b r v.2,
        splitBitsEquiv_symm_apply_of_notMem S b' r' v.2] at hv
      exact hv.symm
    simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- `embedOp S` is an isometry: `‖embedOp S A‖ = ‖A‖`. -/
@[simp]
theorem norm_embedOp (S : Finset V) (A : QubitOp S) : ‖embedOp S A‖ = ‖A‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun ψ ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [← (splitBitsEquiv S).symm.sum_comp, ← (splitBitsEquiv S).symm.sum_comp]
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    let φr : QubitSpace S := WithLp.toLp 2 fun b' ↦ ψ.ofLp ((splitBitsEquiv S).symm (b', r))
    have hL : ∑ b : S → Bool, ‖(embedOp S A ψ).ofLp ((splitBitsEquiv S).symm (b, r))‖ ^ 2 =
        ‖A φr‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun b _ ↦ by rw [embedOp_apply_ofLp]
    have hR : ∑ b : S → Bool, ‖ψ.ofLp ((splitBitsEquiv S).symm (b, r))‖ ^ 2 = ‖φr‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
    rw [hL, hR, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm φr) 2
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun φ ↦ ?_
    let r₀ : {v : V // v ∉ S} → Bool := fun _ ↦ false
    let ψ : QubitSpace V := WithLp.toLp 2 fun x ↦
      if exteriorBits S x = r₀ then φ.ofLp (restrictBits S x) else 0
    have hψ_norm : ‖ψ‖ = ‖φ‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, ← (splitBitsEquiv S).symm.sum_comp, Fintype.sum_prod_type_right]
      rw [Finset.sum_eq_single r₀]
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp [ψ]
      · intro r _ hr
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp [ψ, hr]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hAφ_le : ‖A φ‖ ≤ ‖embedOp S A ψ‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, ← (splitBitsEquiv S).symm.sum_comp, Fintype.sum_prod_type_right]
      have hterm : ∑ b : S → Bool, ‖(A φ).ofLp b‖ ^ 2 =
          ∑ b : S → Bool, ‖(embedOp S A ψ).ofLp ((splitBitsEquiv S).symm (b, r₀))‖ ^ 2 := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [embedOp_apply_ofLp]
        have hslice : (WithLp.toLp 2 fun b' ↦ ψ.ofLp ((splitBitsEquiv S).symm (b', r₀))) = φ := by
          ext b'
          simp [ψ]
        rw [hslice]
      rw [hterm]
      exact Finset.single_le_sum (f := fun r ↦ ∑ b : S → Bool,
        ‖(embedOp S A ψ).ofLp ((splitBitsEquiv S).symm (b, r))‖ ^ 2)
        (fun r _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r₀)
    calc
      ‖A φ‖ ≤ ‖embedOp S A ψ‖ := hAφ_le
      _ ≤ ‖embedOp S A‖ * ‖ψ‖ := (embedOp S A).le_opNorm ψ
      _ = ‖embedOp S A‖ * ‖φ‖ := by rw [hψ_norm]

/-- `embedOp S` is continuous (in fact an isometry). -/
@[fun_prop]
theorem continuous_embedOp (S : Finset V) : Continuous (embedOp S) := by
  refine Isometry.continuous ?_
  rw [isometry_iff_dist_eq]
  intro A B
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_embedOp]

/-- Operators supported on disjoint vertex sets commute. -/
theorem embedOp_commute_of_disjoint {S T : Finset V} (hST : Disjoint S T)
    (A : QubitOp S) (B : QubitOp T) :
    Commute (embedOp S A) (embedOp T B) := by
  change embedOp S A * embedOp T B = embedOp T B * embedOp S A
  apply EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
  simp only [map_mul, toMatrix_embedOp]
  ext y x
  set MA := (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm A
  set MB := (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm B
  simp only [Matrix.mul_apply, embedMatrix, Matrix.of_apply]
  by_cases hrest : ∀ v : V, v ∉ S → v ∉ T → y v = x v
  · let z₁ : V → Bool := fun v ↦ if v ∈ S then x v else y v
    let z₂ : V → Bool := fun v ↦ if v ∈ T then x v else y v
    have hsum1 : ∑ z : V → Bool,
        (if ∀ v, v ∉ S → y v = z v then MA (restrictBits S y) (restrictBits S z) else 0) *
        (if ∀ v, v ∉ T → z v = x v then MB (restrictBits T z) (restrictBits T x) else 0) =
        MA (restrictBits S y) (restrictBits S x) * MB (restrictBits T y) (restrictBits T x) := by
      rw [Finset.sum_eq_single z₁]
      · have hz1S : ∀ v, v ∉ S → y v = z₁ v := fun v hv ↦ by simp [z₁, hv]
        have hz1T : ∀ v, v ∉ T → z₁ v = x v := by
          intro v hvT
          by_cases hvS : v ∈ S
          · simp [z₁, hvS]
          · simp [z₁, hvS, hrest v hvS hvT]
        have hrS : restrictBits S z₁ = restrictBits S x := by
          ext v; simp [z₁, v.2]
        have hrT : restrictBits T z₁ = restrictBits T y := by
          ext v
          have hvS : v.1 ∉ S := Finset.disjoint_right.mp hST v.2
          simp [z₁, hvS]
        rw [ite_eq_left hz1S, ite_eq_left hz1T, hrS, hrT]
      · intro z _ hz
        by_cases h1 : ∀ v, v ∉ S → y v = z v
        · by_cases h2 : ∀ v, v ∉ T → z v = x v
          · exfalso; apply hz; ext v
            by_cases hvS : v ∈ S
            · have hvT : v ∉ T := Finset.disjoint_left.mp hST hvS
              simp [z₁, hvS, h2 v hvT]
            · simp [z₁, hvS, (h1 v hvS).symm]
          · simp [h2]
        · simp [h1]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hsum2 : ∑ z : V → Bool,
        (if ∀ v, v ∉ T → y v = z v then MB (restrictBits T y) (restrictBits T z) else 0) *
        (if ∀ v, v ∉ S → z v = x v then MA (restrictBits S z) (restrictBits S x) else 0) =
        MB (restrictBits T y) (restrictBits T x) * MA (restrictBits S y) (restrictBits S x) := by
      rw [Finset.sum_eq_single z₂]
      · have hz2T : ∀ v, v ∉ T → y v = z₂ v := fun v hv ↦ by simp [z₂, hv]
        have hz2S : ∀ v, v ∉ S → z₂ v = x v := by
          intro v hvS
          by_cases hvT : v ∈ T
          · simp [z₂, hvT]
          · simp [z₂, hvT, hrest v hvS hvT]
        have hrT : restrictBits T z₂ = restrictBits T x := by
          ext v; simp [z₂, v.2]
        have hrS : restrictBits S z₂ = restrictBits S y := by
          ext v
          have hvT : v.1 ∉ T := Finset.disjoint_left.mp hST v.2
          simp [z₂, hvT]
        rw [ite_eq_left hz2T, ite_eq_left hz2S, hrT, hrS]
      · intro z _ hz
        by_cases h1 : ∀ v, v ∉ T → y v = z v
        · by_cases h2 : ∀ v, v ∉ S → z v = x v
          · exfalso; apply hz; ext v
            by_cases hvT : v ∈ T
            · have hvS : v ∉ S := Finset.disjoint_right.mp hST hvT
              simp [z₂, hvT, h2 v hvS]
            · simp [z₂, hvT, (h1 v hvT).symm]
          · simp [h2]
        · simp [h1]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hsum1, hsum2, mul_comm]
  · push Not at hrest
    obtain ⟨v₀, hv₀S, hv₀T, hv₀ne⟩ := hrest
    have hL : ∑ z : V → Bool,
        (if ∀ v, v ∉ S → y v = z v then MA (restrictBits S y) (restrictBits S z) else 0) *
        (if ∀ v, v ∉ T → z v = x v then MB (restrictBits T z) (restrictBits T x) else 0) = 0 := by
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases h1 : ∀ v, v ∉ S → y v = z v
      · have h2 : ¬∀ v, v ∉ T → z v = x v := fun h2 ↦
          hv₀ne ((h1 v₀ hv₀S).trans (h2 v₀ hv₀T))
        simp [h2]
      · simp [h1]
    have hR : ∑ z : V → Bool,
        (if ∀ v, v ∉ T → y v = z v then MB (restrictBits T y) (restrictBits T z) else 0) *
        (if ∀ v, v ∉ S → z v = x v then MA (restrictBits S z) (restrictBits S x) else 0) = 0 := by
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases h1 : ∀ v, v ∉ T → y v = z v
      · have h2 : ¬∀ v, v ∉ S → z v = x v := fun h2 ↦
          hv₀ne ((h1 v₀ hv₀T).trans (h2 v₀ hv₀S))
        simp [h2]
      · simp [h1]
    rw [hL, hR]

/-- `embedOp S` commutes with `NormedSpace.exp`. -/
theorem embedOp_exp (S : Finset V) (A : QubitOp S) :
    embedOp S (NormedSpace.exp A) = NormedSpace.exp (embedOp S A) := by
  let f : ℝ → QubitOp V := fun t ↦ embedOp S (NormedSpace.exp (t • A))
  have hf : ∀ t, HasDerivAt f (embedOp S A * f t) t := by
    intro t
    have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t
    let hL : QubitOp S →L[ℝ] QubitOp V :=
      { toLinearMap := (embedOp S).toLinearMap.restrictScalars ℝ
        cont := continuous_embedOp S }
    have h2 := hL.hasFDerivAt.comp_hasDerivAt t h1
    refine h2.congr_deriv ?_
    change embedOp S (A * NormedSpace.exp (t • A)) = _
    exact map_mul (embedOp S) A (NormedSpace.exp (t • A))
  have huniq := TauCeti.eq_dysonSeriesLeft_mul (p := fun _ ↦ embedOp S A) continuous_const hf 1
  simp only [f, one_smul, zero_smul, NormedSpace.exp_zero, map_one, mul_one,
    TauCeti.dysonSeriesLeft_const] at huniq
  exact huniq

/-- `embedOp S` commutes with `dysonEvolution`. -/
theorem embedOp_dysonEvolution (S : Finset V) (ℏ : ℝ) {H : ℝ → QubitOp S} (hH : Continuous H)
    (t : ℝ) :
    embedOp S (dysonEvolution ℏ H t) = dysonEvolution ℏ (fun s ↦ embedOp S (H s)) t := by
  let hL : QubitOp S →L[ℝ] QubitOp V :=
    { toLinearMap := (embedOp S).toLinearMap.restrictScalars ℝ
      cont := continuous_embedOp S }
  have hf : ∀ s, HasDerivAt (fun r ↦ embedOp S (dysonEvolution ℏ H r))
      (schrodingerGenerator ℏ (fun r ↦ embedOp S (H r)) s *
        embedOp S (dysonEvolution ℏ H s)) s := by
    intro s
    have h1 := hL.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_dysonEvolution ℏ hH s)
    refine h1.congr_deriv ?_
    change embedOp S (schrodingerGenerator ℏ H s * dysonEvolution ℏ H s) = _
    simp [schrodingerGenerator, map_mul, map_smul]
  have h := eq_dysonEvolution_mul ℏ ((continuous_embedOp S).comp hH) hf t
  simpa [dysonEvolution_zero, Function.comp_def] using h

/-- `embedOp S` commutes with `trotterUnitary`. -/
theorem embedOp_trotterUnitary (S : Finset V) (ℏ : ℝ) (H : ℝ → QubitOp S) (t : ℝ) (N : ℕ) :
    embedOp S (trotterUnitary ℏ H t N) = trotterUnitary ℏ (fun s ↦ embedOp S (H s)) t N := by
  suffices h : ∀ (δt : ℝ) (k : ℕ),
      embedOp S (trotterProdAux ℏ H δt k) =
        trotterProdAux ℏ (fun s ↦ embedOp S (H s)) δt k from
    h (t / (N : ℝ)) N
  intro δt k
  induction k with
  | zero => simp [trotterProdAux]
  | succ k ih =>
    simp only [trotterProdAux_succ, map_mul, ih, trotterStep, embedOp_exp, map_smul]

/-- Inclusion embedding of a sub-region `S ⊆ T` into `QubitOp T`. -/
noncomputable def embedSub {S T : Finset V} (hST : S ⊆ T) : QubitOp S →⋆ₐ[ℂ] QubitOp T :=
  let S' : Finset T := T.attach.filter (fun v ↦ v.1 ∈ S)
  let e : S ≃ S' :=
    { toFun := fun v ↦ ⟨⟨v.1, hST v.2⟩, by simp [S', v.2]⟩
      invFun := fun v ↦ ⟨v.1.1, (Finset.mem_filter.mp v.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let iso : QubitSpace S ≃ₗᵢ[ℂ] QubitSpace S' :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.arrowCongr e (Equiv.refl Bool))
  (embedOp S').comp iso.conjStarAlgEquiv.toStarAlgHom

/-- Compatibility of nested embeddings: `embedOp T (embedSub hST A) = embedOp S A`. -/
theorem embedOp_embedSub {S T : Finset V} (hST : S ⊆ T) (A : QubitOp S) :
    embedOp T (embedSub hST A) = embedOp S A := by
  apply EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
  ext y x
  rw [toMatrix_embedOp, toMatrix_embedOp]
  simp only [embedMatrix, Matrix.of_apply, embedSub, StarAlgHom.comp_apply, toMatrix_embedOp]
  by_cases hS : ∀ v : V, v ∉ S → y v = x v
  · have hT : ∀ v : V, v ∉ T → y v = x v := fun v hv ↦ hS v (fun h ↦ hv (hST h))
    rw [ite_eq_left hT, ite_eq_left hS]
    let S' : Finset T := T.attach.filter (fun v ↦ v.1 ∈ S)
    have hS' : ∀ v : T, v ∉ S' → restrictBits T y v = restrictBits T x v := by
      intro v hv
      have hvS : v.1 ∉ S := fun hmem ↦ hv (by simp [S', hmem])
      exact hS v.1 hvS
    rw [ite_eq_left hS']
    let e : S ≃ S' :=
      { toFun := fun v ↦ ⟨⟨v.1, hST v.2⟩, by simp [S', v.2]⟩
        invFun := fun v ↦ ⟨v.1.1, (Finset.mem_filter.mp v.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let iso : QubitSpace S ≃ₗᵢ[ℂ] QubitSpace S' :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.arrowCongr e (Equiv.refl Bool))
    have hmat : ∀ (u w : S' → Bool),
        (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (iso.conjStarAlgEquiv A) u w =
          (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm A (u ∘ e) (w ∘ e) := by
      intro u w
      have hL := LinearMap.toMatrixOrthonormal_apply_apply
        (EuclideanSpace.basisFun (S' → Bool) ℂ) (iso.conjStarAlgEquiv A).toLinearMap u w
      have hR := LinearMap.toMatrixOrthonormal_apply_apply
        (EuclideanSpace.basisFun (S → Bool) ℂ) A.toLinearMap (u ∘ e) (w ∘ e)
      change LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (S' → Bool) ℂ)
        (iso.conjStarAlgEquiv A).toLinearMap u w =
        LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (S → Bool) ℂ) A.toLinearMap
          (u ∘ e) (w ∘ e)
      rw [hL, hR]
      simp only [ContinuousLinearMap.coe_coe, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
      rw [← iso.symm.inner_map_map]
      have hsymm (b : S' → Bool) :
          iso.symm (EuclideanSpace.basisFun (S' → Bool) ℂ b) =
            EuclideanSpace.basisFun (S → Bool) ℂ (b ∘ e) := by
        simp only [iso, EuclideanSpace.basisFun_apply, LinearIsometryEquiv.piLpCongrLeft_symm,
          EuclideanSpace.piLpCongrLeft_single]
        congr 1
      rw [hsymm u, hsymm w, iso.symm_apply_apply]
    exact hmat _ _
  · rw [ite_eq_right hS]
    by_cases hT : ∀ v : V, v ∉ T → y v = x v
    · rw [ite_eq_left hT]
      let S' : Finset T := T.attach.filter (fun v ↦ v.1 ∈ S)
      have hnotS' : ¬∀ v : T, v ∉ S' → restrictBits T y v = restrictBits T x v := by
        intro hall
        apply hS
        intro v hvS
        by_cases hvT : v ∈ T
        · exact hall ⟨v, hvT⟩ (by simp [S', hvS])
        · exact hT v hvT
      rw [ite_eq_right hnotS']
    · rw [ite_eq_right hT]

/-- Isometric ⋆-algebra embedding of a single-qubit operator onto site `v : V`. -/
noncomputable def embedSingle (v : V) : SingleQubitOp →⋆ₐ[ℂ] QubitOp V :=
  let eqv : Bool ≃ (({v} : Finset V) → Bool) :=
    { toFun := fun b _ ↦ b
      invFun := fun f ↦ f ⟨v, Finset.mem_singleton_self v⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ by
        ext ⟨w, hw⟩
        have hwv : w = v := Finset.mem_singleton.mp hw
        subst hwv; rfl }
  let iso : EuclideanSpace ℂ Bool ≃ₗᵢ[ℂ] QubitSpace ({v} : Finset V) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eqv
  (embedOp {v}).comp iso.conjStarAlgEquiv.toStarAlgHom

/-- Matrix entries of `embedSingle v A`. -/
theorem toMatrix_embedSingle (v : V) (A : SingleQubitOp) (y x : V → Bool) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (embedSingle v A) y x =
      if ∀ z : V, z ≠ v → y z = x z then
        (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm A (y v) (x v)
      else 0 := by
  simp only [embedSingle, StarAlgHom.comp_apply, toMatrix_embedOp, embedMatrix, Matrix.of_apply,
    Finset.mem_singleton]
  split_ifs with h1
  · let eqv : Bool ≃ (({v} : Finset V) → Bool) :=
      { toFun := fun b _ ↦ b
        invFun := fun f ↦ f ⟨v, Finset.mem_singleton_self v⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun f ↦ by
          ext ⟨z, hz⟩; have := Finset.mem_singleton.mp hz; subst this; rfl }
    let iso : EuclideanSpace ℂ Bool ≃ₗᵢ[ℂ] QubitSpace ({v} : Finset V) :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eqv
    have hL := LinearMap.toMatrixOrthonormal_apply_apply
      (EuclideanSpace.basisFun (({v} : Finset V) → Bool) ℂ)
      (iso.conjStarAlgEquiv A).toLinearMap (restrictBits {v} y) (restrictBits {v} x)
    have hR := LinearMap.toMatrixOrthonormal_apply_apply
      (EuclideanSpace.basisFun Bool ℂ) A.toLinearMap (y v) (x v)
    change LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (({v} : Finset V) → Bool) ℂ)
      (iso.conjStarAlgEquiv A).toLinearMap (restrictBits {v} y) (restrictBits {v} x) =
      LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun Bool ℂ) A.toLinearMap (y v) (x v)
    rw [hL, hR]
    simp only [ContinuousLinearMap.coe_coe, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
    rw [← iso.symm.inner_map_map]
    have hsymm (b : V → Bool) :
        iso.symm (EuclideanSpace.basisFun (({v} : Finset V) → Bool) ℂ (restrictBits {v} b)) =
          EuclideanSpace.basisFun Bool ℂ (b v) := by
      simp only [iso, EuclideanSpace.basisFun_apply, LinearIsometryEquiv.piLpCongrLeft_symm,
        EuclideanSpace.piLpCongrLeft_single]
      rfl
    rw [hsymm y, hsymm x, iso.symm_apply_apply]
  · rfl

/-- Nesting a single-qubit embedding inside `embedOp S` yields `embedSingle w.1`. -/
theorem embedOp_embedSingle (S : Finset V) (w : S) (A : SingleQubitOp) :
    embedOp S (embedSingle w A) = embedSingle w.1 A := by
  apply EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
  ext y x
  rw [toMatrix_embedOp, embedMatrix_apply, toMatrix_embedSingle, toMatrix_embedSingle]
  by_cases h1 : ∀ z : V, z ≠ w.1 → y z = x z
  · have hS : ∀ z : V, z ∉ S → y z = x z := fun z hz ↦ h1 z (fun h ↦ hz (h ▸ w.2))
    have hW : ∀ z : S, z ≠ w → restrictBits S y z = restrictBits S x z :=
      fun z hz ↦ h1 z.1 (fun h ↦ hz (Subtype.ext h))
    rw [ite_eq_left hS, ite_eq_left hW, ite_eq_left h1]
    rfl
  · rw [ite_eq_right h1]
    split_ifs with hS hW
    · exfalso; apply h1; intro z hz
      by_cases hm : z ∈ S
      · exact hW ⟨z, hm⟩ (fun h ↦ hz (congrArg Subtype.val h))
      · exact hS z hm
    · rfl
    · rfl

/-- `embedSingle v` is an isometry: `‖embedSingle v O‖ = ‖O‖`. -/
@[simp]
theorem norm_embedSingle (v : V) (O : SingleQubitOp) : ‖embedSingle v O‖ = ‖O‖ := by
  simp only [embedSingle, StarAlgHom.comp_apply, norm_embedOp]
  let eqv : Bool ≃ (({v} : Finset V) → Bool) :=
    { toFun := fun b _ ↦ b
      invFun := fun f ↦ f ⟨v, Finset.mem_singleton_self v⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ by
        ext ⟨w, hw⟩
        have hwv : w = v := Finset.mem_singleton.mp hw
        subst hwv; rfl }
  let iso : EuclideanSpace ℂ Bool ≃ₗᵢ[ℂ] QubitSpace ({v} : Finset V) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eqv
  change ‖iso.conjStarAlgEquiv O‖ = ‖O‖
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg O) fun x ↦ ?_
    simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, iso.norm_map]
    calc ‖O (iso.symm x)‖ ≤ ‖O‖ * ‖iso.symm x‖ := O.le_opNorm _
      _ = ‖O‖ * ‖x‖ := by rw [iso.symm.norm_map]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have h1 : ‖O x‖ = ‖iso.conjStarAlgEquiv O (iso x)‖ := by
      simp [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
    rw [h1]
    calc ‖iso.conjStarAlgEquiv O (iso x)‖ ≤ ‖iso.conjStarAlgEquiv O‖ * ‖iso x‖ :=
          (iso.conjStarAlgEquiv O).le_opNorm _
      _ = ‖iso.conjStarAlgEquiv O‖ * ‖x‖ := by rw [iso.norm_map]

/-- Single-qubit operators on distinct sites commute. -/
theorem embedSingle_commute {v w : V} (hvw : v ≠ w) (A B : SingleQubitOp) :
    Commute (embedSingle v A) (embedSingle w B) :=
  embedOp_commute_of_disjoint (Finset.disjoint_singleton.mpr hvw) _ _

/-- Single-qubit operator at `v` commutes with any operator supported away from `v`. -/
theorem embedSingle_commute_embedOp {v : V} {S : Finset V} (hv : v ∉ S)
    (A : SingleQubitOp) (B : QubitOp S) :
    Commute (embedSingle v A) (embedOp S B) :=
  embedOp_commute_of_disjoint (Finset.disjoint_singleton_left.mpr hv) _ B

/-- Tensor-product observable `O = ⨂_{v ∈ V} O_v` (eq. (3), `main.tex:78`). -/
noncomputable def tensorObservable (O : V → SingleQubitOp) : QubitOp V :=
  Finset.univ.noncommProd (fun v ↦ embedSingle v (O v)) fun v _ w _ hvw ↦
    embedSingle_commute hvw (O v) (O w)

/-- `tensorObservable O` equals the product of `embedSingle v (O v)` in any ordering of `V`. -/
theorem tensorObservable_eq_list_prod (O : V → SingleQubitOp) (l : List V)
    (hl : l.Nodup) (hmem : ∀ v : V, v ∈ l) :
    tensorObservable O = (l.map fun v ↦ embedSingle v (O v)).prod := by
  have htoFinset : l.toFinset = Finset.univ := by
    ext v; simp [hmem v]
  have hcomm : (l.toFinset : Set V).Pairwise (Function.onFun Commute fun v ↦ embedSingle v (O v)) :=
    fun v _ w _ hvw ↦ embedSingle_commute hvw (O v) (O w)
  have hprod := Finset.noncommProd_toFinset (f := fun v ↦ embedSingle v (O v)) l hcomm hl
  rw [tensorObservable]
  convert hprod using 1
  exact Finset.noncommProd_congr htoFinset.symm (fun _ _ ↦ rfl) _

/-- Tensor product of Hermitian single-qubit observables is Hermitian. -/
theorem isSelfAdjoint_tensorObservable {O : V → SingleQubitOp}
    (hO : ∀ v, IsSelfAdjoint (O v)) :
    IsSelfAdjoint (tensorObservable O) := by
  have hstar : ∀ v : V, star (embedSingle v (O v)) = embedSingle v (O v) := fun v ↦ by
    rw [← map_star, (hO v).star_eq]
  obtain ⟨l, hl, hmem⟩ := Finset.exists_list_nodup_eq (Finset.univ : Finset V)
  have hmem' : ∀ v : V, v ∈ l := fun v ↦ by
    have : v ∈ l.toFinset := by rw [hmem]; exact Finset.mem_univ v
    exact List.mem_toFinset.mp this
  rw [tensorObservable_eq_list_prod O l hl hmem']
  clear hmem hmem'
  induction l with
  | nil => simp [IsSelfAdjoint]
  | cons v vs ih =>
    have hnodup := List.nodup_cons.mp hl
    have hih := ih hnodup.2
    simp only [List.map_cons, List.prod_cons, IsSelfAdjoint, star_mul, hstar v, hih.star_eq]
    have hcv : Commute (embedSingle v (O v)) (vs.map fun w ↦ embedSingle w (O w)).prod := by
      refine Commute.list_prod_right _ _ fun x hx ↦ ?_
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact embedSingle_commute (fun h ↦ hnodup.1 (by rwa [h])) (O v) (O w)
    exact hcv.symm.eq

end MatrixEmbed

end SplitBits

end Embeddings

/-! ### Graph neighborhoods and 2-local Hamiltonians -/

section LocalHamiltonian

variable {V : Type*} [Fintype V]

/-- The `L`-neighborhood `A ∪ ∂_L(A)` of a vertex subset `A` in a finite graph `G`,
defined using extended graph distance `G.edist` so disconnected vertices are never included. -/
noncomputable def graphBall (G : SimpleGraph V) (L : ℕ) (A : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ ∃ a ∈ A, G.edist a v ≤ (L : ℕ∞)

theorem mem_graphBall_iff {G : SimpleGraph V} {L : ℕ} {A : Finset V} {v : V} :
    v ∈ graphBall G L A ↔ ∃ a ∈ A, G.edist a v ≤ (L : ℕ∞) := by
  classical
  simp [graphBall]

theorem subset_graphBall (G : SimpleGraph V) (L : ℕ) (A : Finset V) :
    A ⊆ graphBall G L A := by
  intro a ha
  rw [mem_graphBall_iff]
  exact ⟨a, ha, by simp⟩

variable [DecidableEq V]

/-- A geometrically 2-local time-dependent Hermitian Hamiltonian
`H(t) = ∑_{e ∈ E(G)} u_e(t) h_e` on a finite graph `G` (`main.tex:149-150`). -/
@[ext]
structure LocalHamiltonian (G : SimpleGraph V) where
  /-- Time-dependent real scalar coupling `u_e(t)` on each edge `e`. -/
  coeff : Sym2 V → ℝ → ℝ
  /-- Local 2-qubit Hermitian operator `h_e` supported on the endpoints `e.toFinset`. -/
  term : (e : Sym2 V) → QubitOp e.toFinset
  /-- Each local term `h_e` is Hermitian on edges of `G`. -/
  hermitian : ∀ e ∈ G.edgeSet, IsSelfAdjoint (term e)
  /-- Each coupling `u_e(t)` is continuous in `t`. -/
  continuous_coeff : ∀ e ∈ G.edgeSet, Continuous (coeff e)

namespace LocalHamiltonian

variable {G : SimpleGraph V} (H : LocalHamiltonian G)

/-- The embedded edge term `u_e(t) h_e` acting on the full `n`-qubit Hilbert space. -/
noncomputable def edgeOp (e : Sym2 V) (t : ℝ) : QubitOp V :=
  (H.coeff e t : ℂ) • embedOp e.toFinset (H.term e)

/-- Formula for `H.edgeOp e t`. -/
theorem edgeOp_eq (e : Sym2 V) (t : ℝ) :
    H.edgeOp e t = (H.coeff e t : ℂ) • embedOp e.toFinset (H.term e) := by
  unfold edgeOp; rfl

/-- Operator norm of `H.edgeOp e t`. -/
theorem norm_edgeOp (e : Sym2 V) (t : ℝ) :
    ‖H.edgeOp e t‖ = |H.coeff e t| * ‖H.term e‖ := by
  simp only [edgeOp, norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_embedOp]

/-- The full time-dependent Hamiltonian `H(t) = ∑_{e ∈ E(G)} u_e(t) h_e` (`main.tex:149`). -/
noncomputable def total (t : ℝ) : QubitOp V := by
  classical
  exact ∑ e ∈ G.edgeFinset, H.edgeOp e t

/-- Sum representation of `H.total t`. -/
theorem total_eq_sum [DecidableRel G.Adj] (t : ℝ) :
    H.total t = ∑ e ∈ G.edgeFinset, H.edgeOp e t := by
  classical
  unfold total
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext e
  simp [SimpleGraph.mem_edgeFinset]

/-- Edges of `G` contained in the `L`-ball `graphBall G L A`. -/
noncomputable def localEdges (G : SimpleGraph V) (A : Finset V) (L : ℕ) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter fun e ↦ e.toFinset ⊆ graphBall G L A

/-- Membership characterization for `localEdges G A L`. -/
theorem mem_localEdges_iff [DecidableRel G.Adj] {A : Finset V} {L : ℕ} {e : Sym2 V} :
    e ∈ localEdges G A L ↔ e ∈ G.edgeFinset ∧ e.toFinset ⊆ graphBall G L A := by
  classical
  simp [localEdges, SimpleGraph.mem_edgeFinset]

/-- The truncated local Hamiltonian `H_A(t) = ∑_{e ⊆ A ∪ ∂_L(A)} u_e(t) h_e`
acting on the full Hilbert space (`main.tex:152`). -/
noncomputable def localTotal (A : Finset V) (L : ℕ) (t : ℝ) : QubitOp V :=
  ∑ e ∈ localEdges G A L, H.edgeOp e t

/-- Sum representation of `H.localTotal A L t`. -/
theorem localTotal_eq_sum (A : Finset V) (L : ℕ) (t : ℝ) :
    H.localTotal A L t = ∑ e ∈ localEdges G A L, H.edgeOp e t := by
  unfold localTotal; rfl

/-- The intrinsic local Hamiltonian acting strictly on the `2^{|B_L(A)|}`-dimensional
Hilbert space `QubitSpace (graphBall G L A)`. -/
noncomputable def localIntrinsic (A : Finset V) (L : ℕ) (t : ℝ) :
    QubitOp (graphBall G L A) :=
  ∑ e ∈ (localEdges G A L).attach,
    (H.coeff e.1 t : ℂ) • embedSub (by
      classical
      exact (Finset.mem_filter.mp e.2).2) (H.term e.1)

/-- Embedding the intrinsic local Hamiltonian yields `H.localTotal A L t`. -/
theorem embedOp_localIntrinsic (A : Finset V) (L : ℕ) (t : ℝ) :
    embedOp (graphBall G L A) (H.localIntrinsic A L t) = H.localTotal A L t := by
  simp only [localIntrinsic, localTotal, edgeOp, map_sum, map_smul, embedOp_embedSub]
  exact Finset.sum_attach (localEdges G A L) fun e ↦
    (H.coeff e t : ℂ) • embedOp e.toFinset (H.term e)

private theorem continuous_finset_sum_aux {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℝ → E} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t := by
      funext t; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `H.total`. -/
@[fun_prop]
theorem continuous_total : Continuous H.total := by
  classical
  refine continuous_finset_sum_aux _ fun e he ↦ ?_
  have heS : e ∈ G.edgeSet := G.mem_edgeFinset.mp he
  exact (Complex.continuous_ofReal.comp (H.continuous_coeff e heS)).smul continuous_const

/-- Continuity of `H.localTotal A L`. -/
@[fun_prop]
theorem continuous_localTotal (A : Finset V) (L : ℕ) : Continuous (H.localTotal A L) := by
  classical
  refine continuous_finset_sum_aux _ fun e he ↦ ?_
  have heS : e ∈ G.edgeSet := G.mem_edgeFinset.mp (Finset.mem_filter.mp he).1
  exact (Complex.continuous_ofReal.comp (H.continuous_coeff e heS)).smul continuous_const

/-- Continuity of `H.localIntrinsic A L`. -/
@[fun_prop]
theorem continuous_localIntrinsic (A : Finset V) (L : ℕ) : Continuous (H.localIntrinsic A L) := by
  classical
  refine continuous_finset_sum_aux _ fun e _ ↦ ?_
  have heS : e.1 ∈ G.edgeSet := G.mem_edgeFinset.mp (Finset.mem_filter.mp e.2).1
  exact (Complex.continuous_ofReal.comp (H.continuous_coeff e.1 heS)).smul continuous_const

/-- `H.edgeOp e t` is Hermitian on edges of `G`. -/
theorem isSelfAdjoint_edgeOp {e : Sym2 V} (he : e ∈ G.edgeSet) (t : ℝ) :
    IsSelfAdjoint (H.edgeOp e t) := by
  simp only [edgeOp, IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, ← map_star,
    (H.hermitian e he).star_eq]

/-- `H.total t` is Hermitian. -/
theorem isSelfAdjoint_total (t : ℝ) : IsSelfAdjoint (H.total t) := by
  classical
  simp only [total, IsSelfAdjoint, star_sum]
  exact Finset.sum_congr rfl fun e he ↦ (H.isSelfAdjoint_edgeOp (G.mem_edgeFinset.mp he) t).star_eq

/-- `H.localTotal A L t` is Hermitian. -/
theorem isSelfAdjoint_localTotal (A : Finset V) (L : ℕ) (t : ℝ) :
    IsSelfAdjoint (H.localTotal A L t) := by
  classical
  simp only [localTotal, IsSelfAdjoint, star_sum]
  exact Finset.sum_congr rfl fun e he ↦
    (H.isSelfAdjoint_edgeOp (G.mem_edgeFinset.mp (Finset.mem_filter.mp he).1) t).star_eq

/-- `H.localIntrinsic A L t` is Hermitian. -/
theorem isSelfAdjoint_localIntrinsic (A : Finset V) (L : ℕ) (t : ℝ) :
    IsSelfAdjoint (H.localIntrinsic A L t) := by
  classical
  simp only [localIntrinsic, IsSelfAdjoint, star_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have heS : e.1 ∈ G.edgeSet := G.mem_edgeFinset.mp (Finset.mem_filter.mp e.2).1
  simp only [star_smul, Complex.star_def, Complex.conj_ofReal, ← map_star,
    (H.hermitian e.1 heS).star_eq]

/-- Exact global time evolution `U(t)` of `H` (eq. (2), `main.tex:74`). -/
noncomputable def globalEvolution (ℏ : ℝ) (t : ℝ) : QubitOp V :=
  dysonEvolution ℏ H.total t

/-- Characterization of `H.globalEvolution` via `dysonEvolution`. -/
theorem globalEvolution_eq (ℏ : ℝ) (t : ℝ) :
    H.globalEvolution ℏ t = dysonEvolution ℏ H.total t := by
  unfold globalEvolution; rfl

@[simp]
theorem globalEvolution_zero (ℏ : ℝ) : H.globalEvolution ℏ 0 = 1 :=
  dysonEvolution_zero ℏ H.total

/-- Exact local time evolution `V_A(t)` of `H_A` on the full Hilbert space (eq. (8),
`main.tex:157`). -/
noncomputable def localEvolution (ℏ : ℝ) (A : Finset V) (L : ℕ) (t : ℝ) : QubitOp V :=
  dysonEvolution ℏ (H.localTotal A L) t

/-- Characterization of `H.localEvolution` via `dysonEvolution`. -/
theorem localEvolution_eq (ℏ : ℝ) (A : Finset V) (L : ℕ) (t : ℝ) :
    H.localEvolution ℏ A L t = dysonEvolution ℏ (H.localTotal A L) t := by
  unfold localEvolution; rfl

@[simp]
theorem localEvolution_zero (ℏ : ℝ) (A : Finset V) (L : ℕ) :
    H.localEvolution ℏ A L 0 = 1 :=
  dysonEvolution_zero ℏ (H.localTotal A L)

/-- Intrinsic local time evolution acting strictly on `QubitSpace (graphBall G L A)`. -/
noncomputable def localEvolutionIntrinsic (ℏ : ℝ) (A : Finset V) (L : ℕ) (t : ℝ) :
    QubitOp (graphBall G L A) :=
  dysonEvolution ℏ (H.localIntrinsic A L) t

/-- The local evolution `V_A(t)` is the embedding of the intrinsic lightcone evolution. -/
theorem embedOp_localEvolutionIntrinsic (ℏ : ℝ) (A : Finset V) (L : ℕ) (t : ℝ) :
    embedOp (graphBall G L A) (H.localEvolutionIntrinsic ℏ A L t) =
      H.localEvolution ℏ A L t := by
  rw [localEvolutionIntrinsic, localEvolution,
    embedOp_dysonEvolution _ ℏ (H.continuous_localIntrinsic A L) t]
  congr 1
  funext s
  exact H.embedOp_localIntrinsic A L s

/-- The exact quantum mean value `μ = ⟨0^n | U†(T) O U(T) | 0^n⟩` (eqs. (1) and (3),
`main.tex:68,80`). -/
noncomputable def meanValue (ℏ : ℝ) (O : V → SingleQubitOp) (T : ℝ) : ℂ :=
  expectationValue (zeroState V)
    (star (H.globalEvolution ℏ T) * tensorObservable O * H.globalEvolution ℏ T)

/-- Unfolding formula for `H.meanValue`. -/
theorem meanValue_eq (ℏ : ℝ) (O : V → SingleQubitOp) (T : ℝ) :
    H.meanValue ℏ O T = expectationValue (zeroState V)
      (star (H.globalEvolution ℏ T) * tensorObservable O * H.globalEvolution ℏ T) := by
  unfold meanValue; rfl

end LocalHamiltonian

end LocalHamiltonian

/-! ### 2D and 3D Lattice Graphs -/

/-- The 2D `m × m` square lattice graph on `Fin m × Fin m` (`main.tex:70,111`). -/
def gridGraph2D (m : ℕ) : SimpleGraph (Fin m × Fin m) where
  Adj u v :=
    (u.1.val + 1 = v.1.val ∧ u.2 = v.2) ∨
    (v.1.val + 1 = u.1.val ∧ u.2 = v.2) ∨
    (u.1 = v.1 ∧ u.2.val + 1 = v.2.val) ∨
    (u.1 = v.1 ∧ v.2.val + 1 = u.2.val)
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h1, h2.symm⟩)
    · exact Or.inl ⟨h1, h2.symm⟩
    · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, h2⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h1.symm, h2⟩))⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega⟩

/-- Adjacency characterization for `gridGraph2D`. -/
theorem gridGraph2D_adj (m : ℕ) (u v : Fin m × Fin m) :
    (gridGraph2D m).Adj u v ↔
      (u.1.val + 1 = v.1.val ∧ u.2 = v.2) ∨
      (v.1.val + 1 = u.1.val ∧ u.2 = v.2) ∨
      (u.1 = v.1 ∧ u.2.val + 1 = v.2.val) ∨
      (u.1 = v.1 ∧ v.2.val + 1 = u.2.val) := by
  unfold gridGraph2D; rfl

/-- Decidable adjacency for `gridGraph2D`. -/
instance instDecidableRelGridGraph2D (m : ℕ) : DecidableRel (gridGraph2D m).Adj :=
  fun u v ↦ decidable_of_iff' _ (gridGraph2D_adj m u v)

/-- The 3D `m × m × m` cubic lattice graph on `Fin m × Fin m × Fin m` (`main.tex:70,138`). -/
def gridGraph3D (m : ℕ) : SimpleGraph (Fin m × Fin m × Fin m) where
  Adj u v :=
    ((u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val) ∧ u.2 = v.2) ∨
    (u.1 = v.1 ∧ (u.2.1.val + 1 = v.2.1.val ∨ v.2.1.val + 1 = u.2.1.val) ∧ u.2.2 = v.2.2) ∨
    (u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ (u.2.2.val + 1 = v.2.2.val ∨ v.2.2.val + 1 = u.2.2.val))
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨h1 | h1, h2⟩ | ⟨h1, h2 | h2, h3⟩ | ⟨h1, h2, h3 | h3⟩
    · exact Or.inl ⟨Or.inr h1, h2.symm⟩
    · exact Or.inl ⟨Or.inl h1, h2.symm⟩
    · exact Or.inr (Or.inl ⟨h1.symm, Or.inr h2, h3.symm⟩)
    · exact Or.inr (Or.inl ⟨h1.symm, Or.inl h2, h3.symm⟩)
    · exact Or.inr (Or.inr ⟨h1.symm, h2.symm, Or.inr h3⟩)
    · exact Or.inr (Or.inr ⟨h1.symm, h2.symm, Or.inl h3⟩)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨h1 | h1, _⟩ | ⟨_, h2 | h2, _⟩ | ⟨_, _, h3 | h3⟩ <;> omega⟩

/-- Adjacency characterization for `gridGraph3D`. -/
theorem gridGraph3D_adj (m : ℕ) (u v : Fin m × Fin m × Fin m) :
    (gridGraph3D m).Adj u v ↔
      ((u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val) ∧ u.2 = v.2) ∨
      (u.1 = v.1 ∧ (u.2.1.val + 1 = v.2.1.val ∨ v.2.1.val + 1 = u.2.1.val) ∧ u.2.2 = v.2.2) ∨
      (u.1 = v.1 ∧ u.2.1 = v.2.1 ∧
        (u.2.2.val + 1 = v.2.2.val ∨ v.2.2.val + 1 = u.2.2.val)) := by
  unfold gridGraph3D; rfl

/-- Decidable adjacency for `gridGraph3D`. -/
instance instDecidableRelGridGraph3D (m : ℕ) : DecidableRel (gridGraph3D m).Adj :=
  fun u v ↦ decidable_of_iff' _ (gridGraph3D_adj m u v)

end Papers.arxiv_2301_11420
