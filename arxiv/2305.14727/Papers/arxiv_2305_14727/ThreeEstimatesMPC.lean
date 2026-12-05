module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelo Saadeh, Pierre Senellart, Stéphane
   Bressan, "Confidential Truth Finding with Multi-Party Computation (Extended Version)",
   arXiv:2305.14727, https://arxiv.org/abs/2305.14727. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Composition
public import CslibFrontier.Computability.Circuit.Pi
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2305_14727.ArithCircuitMPC
public import Papers.arxiv_2305_14727.ConditionedAddition
public import Papers.arxiv_2305_14727.ConditionedAdditionMPC
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# MPC 3-Estimates Algorithm (Algorithm 1) and Theorem 1 (Passive Security)

This module formalizes Algorithm 1 (`alg:3est`, `main.tex:347-391`), Theorem 1
(`main.tex:393-399`), and the Section 4.2 arithmetic-circuit constructions (pre-computed linear
normalization `h(x) = 0.5x + 0.25` and sign-free Cosine reciprocal `x · (x²)⁻¹`) of
[Saadeh–Senellart–Bressan, *Confidential Truth Finding with Multi-Party Computation
(Extended Version)*, arXiv:2305.14727].

## Main definitions

- `condPolyOneCirc`, `condPolyNegOneCirc`, `condPolyZeroCirc`, `condPolyCirc`: arithmetic circuits
  for the degree-2 conditioned-addition equality indicators (`main.tex:319-330`).
- `newtonInvCirc`: linear-size arithmetic circuit for `iters` iterations of Newton–Raphson
  inversion (`main.tex:275-279`).
- `affineVecCirc`, `paperLinearNormCirc`: pre-computed linear normalization circuits
  (`main.tex:419-422`).
- `cosineSignFreeInvCirc`: sign-free reciprocal circuit `x · inv(x²)` for Cosine
  (`main.tex:430-436`).
- `threeEstimatesCircuit`: arithmetic circuit realizing `T` iterations of Algorithm 1 (`alg:3est`,
  `main.tex:347-391`) on `n` sources and `k` queries.
- `threeEstimatesBeaverProtocol`, `twoServerThreeEstimatesProtocol`: `(m + 1)`-party and
  two-server (`Fin 3`, with `0` = Client, `1` = Server 1, `2` = Server 2) Beaver-triple MPC
  protocols executing Algorithm 1 in `beaverTripleWorld`.

## Main results

- `eval_threeEstimatesCircuit`: exact functional equivalence between `threeEstimatesCircuit` and
  `threeEstimatesRun` over any commutative ring `R`.
- `client_output_threeEstimatesBeaverProtocol`: on every supported execution in
  `beaverTripleWorld p m`, the client (`0`) recovers the exact Algorithm 1 outputs `(y, δ, θ)`.
- `theorem_threeEstimates_passive_security`, `theorem_threeEstimates_server_indep`: Theorem 1
  (`main.tex:393-399`) for arbitrary modulus `p` (including `p = 2^q`) and arbitrary `m ≥ 1`
  servers against every static coalition missing at least one server.
- `theorem_twoServer_threeEstimates_passive_security`: explicit two-server (`m = 2`) Theorem 1
  covering all five non-colluding coalitions `{1}`, `{2}`, `{0}`, `{0, 1}`, `{0, 2}`
  (`main.tex:180-181, 350, 393-399`).
- `witness_threeEstimates_odd_prime`, `witness_threeEstimates_powerOfTwo_ring`: unconditional
  non-degenerate joint witnesses over `ZMod 101` (odd prime) and `ZMod 256` (`2^8`).
-/

public section

namespace Papers.arxiv_2305_14727

open Cslib Cslib.Probability Cslib.Circuits
open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Beaver
open Cslib.Crypto.Protocols.MPC.Composition

/-! ### Elementary arithmetic-circuit combinators -/

/-- Constant `1`-output arithmetic circuit on `n` inputs outputting `c`. -/
@[expose] def constCirc {R : Type*} (n : ℕ) (c : R) : Circuit (arithSignature R) n 1 :=
  Circuit.oneGate (.const c) Fin.elim0

/-- Evaluating `constCirc n c` always returns `c`. -/
@[simp] theorem eval_constCirc {R : Type*} [Semiring R] {n : ℕ} (c : R) (x : Fin n → R) :
    (constCirc n c).eval (arithInterpretation R) x 0 = c :=
  rfl

/-- Variable-projection `1`-output arithmetic circuit reading input wire `i`. -/
@[expose] def varCirc {R : Type*} {n : ℕ} (i : Fin n) : Circuit (arithSignature R) n 1 :=
  Circuit.wiring (arithSignature R) (fun _ => i)

/-- Evaluating `varCirc i` returns input `x i`. -/
@[simp] theorem eval_varCirc {R : Type*} [Semiring R] {n : ℕ} (i : Fin n) (x : Fin n → R) :
    (varCirc i).eval (arithInterpretation R) x 0 = x i :=
  rfl

/-- Single binary addition gate circuit `Fin 2 → Fin 1`. -/
@[expose] def addGateCirc (R : Type*) : Circuit (arithSignature R) 2 1 :=
  Circuit.oneGate .add id

/-- Single binary multiplication gate circuit `Fin 2 → Fin 1`. -/
@[expose] def mulGateCirc (R : Type*) : Circuit (arithSignature R) 2 1 :=
  Circuit.oneGate .mul id

/-- Sum of two `1`-output arithmetic circuits on shared inputs. -/
@[expose] def addCirc {R : Type*} {n : ℕ}
    (c₁ c₂ : Circuit (arithSignature R) n 1) : Circuit (arithSignature R) n 1 :=
  (addGateCirc R).comp (c₁.append c₂)

/-- Evaluating `addCirc c₁ c₂` adds the outputs of `c₁` and `c₂`. -/
@[simp] theorem eval_addCirc {R : Type*} [Semiring R] {n : ℕ}
    (c₁ c₂ : Circuit (arithSignature R) n 1) (x : Fin n → R) :
    (addCirc c₁ c₂).eval (arithInterpretation R) x 0 =
      c₁.eval (arithInterpretation R) x 0 + c₂.eval (arithInterpretation R) x 0 := by
  simp [addCirc, addGateCirc, arithInterpretation, Fin.append, Fin.addCases]

/-- Product of two `1`-output arithmetic circuits on shared inputs. -/
@[expose] def mulCirc {R : Type*} {n : ℕ}
    (c₁ c₂ : Circuit (arithSignature R) n 1) : Circuit (arithSignature R) n 1 :=
  (mulGateCirc R).comp (c₁.append c₂)

/-- Evaluating `mulCirc c₁ c₂` multiplies the outputs of `c₁` and `c₂`. -/
@[simp] theorem eval_mulCirc {R : Type*} [Semiring R] {n : ℕ}
    (c₁ c₂ : Circuit (arithSignature R) n 1) (x : Fin n → R) :
    (mulCirc c₁ c₂).eval (arithInterpretation R) x 0 =
      c₁.eval (arithInterpretation R) x 0 * c₂.eval (arithInterpretation R) x 0 := by
  simp [mulCirc, mulGateCirc, arithInterpretation, Fin.append, Fin.addCases]

/-- Negation of a `1`-output arithmetic circuit via multiplication by `-1`. -/
@[expose] def negCirc {R : Type*} [Ring R] {n : ℕ}
    (c : Circuit (arithSignature R) n 1) : Circuit (arithSignature R) n 1 :=
  mulCirc (constCirc n (-1)) c

/-- Evaluating `negCirc c` negates the output of `c`. -/
@[simp] theorem eval_negCirc {R : Type*} [Ring R] {n : ℕ}
    (c : Circuit (arithSignature R) n 1) (x : Fin n → R) :
    (negCirc c).eval (arithInterpretation R) x 0 = -(c.eval (arithInterpretation R) x 0) := by
  simp [negCirc]

/-- Difference of two `1`-output arithmetic circuits on shared inputs. -/
@[expose] def subCirc {R : Type*} [Ring R] {n : ℕ}
    (c₁ c₂ : Circuit (arithSignature R) n 1) : Circuit (arithSignature R) n 1 :=
  addCirc c₁ (negCirc c₂)

/-- Evaluating `subCirc c₁ c₂` subtracts the output of `c₂` from `c₁`. -/
@[simp] theorem eval_subCirc {R : Type*} [Ring R] {n : ℕ}
    (c₁ c₂ : Circuit (arithSignature R) n 1) (x : Fin n → R) :
    (subCirc c₁ c₂).eval (arithInterpretation R) x 0 =
      c₁.eval (arithInterpretation R) x 0 - c₂.eval (arithInterpretation R) x 0 := by
  simp [subCirc, sub_eq_add_neg]

/-- Public scalar multiple of a `1`-output arithmetic circuit. -/
@[expose] def scaleCirc {R : Type*} {n : ℕ} (a : R)
    (c : Circuit (arithSignature R) n 1) : Circuit (arithSignature R) n 1 :=
  mulCirc (constCirc n a) c

/-- Evaluating `scaleCirc a c` scales the output of `c` by `a`. -/
@[simp] theorem eval_scaleCirc {R : Type*} [Semiring R] {n : ℕ} (a : R)
    (c : Circuit (arithSignature R) n 1) (x : Fin n → R) :
    (scaleCirc a c).eval (arithInterpretation R) x 0 =
      a * c.eval (arithInterpretation R) x 0 := by
  simp [scaleCirc]

/-- Finite sum of `k` single-output arithmetic circuits on shared inputs. -/
@[expose] def sumCirc {R : Type*} [Semiring R] {n : ℕ} :
    {k : ℕ} → (Fin k → Circuit (arithSignature R) n 1) → Circuit (arithSignature R) n 1
  | 0, _ => constCirc n 0
  | _ + 1, cs => addCirc (sumCirc fun i => cs i.castSucc) (cs (Fin.last _))

/-- Evaluating `sumCirc cs` computes the `Finset.univ` sum of the outputs of `cs i`. -/
@[simp] theorem eval_sumCirc {R : Type*} [Semiring R] {n k : ℕ}
    (cs : Fin k → Circuit (arithSignature R) n 1) (x : Fin n → R) :
    (sumCirc cs).eval (arithInterpretation R) x 0 =
      ∑ i : Fin k, (cs i).eval (arithInterpretation R) x 0 := by
  induction k with
  | zero => simp [sumCirc]
  | succ k ih =>
    rw [sumCirc, eval_addCirc, ih, Fin.sum_univ_castSucc]

/-- Sequential `T`-fold iteration of an endomorphism circuit `step : Circuit σ n n`. -/
@[expose] def iterCirc {σ : Signature} {n : ℕ} (step : Circuit σ n n) :
    ℕ → Circuit σ n n
  | 0 => Circuit.wiring σ id
  | T + 1 => step.comp (iterCirc step T)

/-- Evaluating `iterCirc step T` equals `T`-fold functional iteration `(step.eval I)^[T]`. -/
@[simp] theorem eval_iterCirc {σ : Signature} {U : Type*} {n : ℕ} (I : Interpretation σ U)
    (step : Circuit σ n n) (T : ℕ) (x : Fin n → U) :
    (iterCirc step T).eval I x = (step.eval I)^[T] x := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [iterCirc, Circuit.eval_comp, ih, Function.iterate_succ_apply']

/-- Composing a `1`-input circuit `f` after a `1`-output circuit `c` applies `f` to `c`'s scalar
output `c.eval (arithInterpretation R) x 0`. -/
@[simp] theorem eval_comp_one {R : Type*} [Semiring R] {n : ℕ}
    (f : Circuit (arithSignature R) 1 1) (c : Circuit (arithSignature R) n 1) (x : Fin n → R) :
    (f.comp c).eval (arithInterpretation R) x 0 =
      f.eval (arithInterpretation R) (fun _ => c.eval (arithInterpretation R) x 0) 0 := by
  rw [Circuit.eval_comp]
  congr 1
  funext i
  fin_cases i
  rfl

/-! ### Paper component circuits (§4.1 and §4.2) -/

/-- Degree-2 arithmetic circuit for `P_1(z) = cHalf * (z² + z)` (`main.tex:321`). -/
@[expose] def condPolyOneCirc {R : Type*} (cHalf : R) : Circuit (arithSignature R) 1 1 :=
  scaleCirc cHalf (addCirc (mulCirc (varCirc 0) (varCirc 0)) (varCirc 0))

/-- Evaluating `condPolyOneCirc cHalf` yields `condPolyOne cHalf z`. -/
@[simp] theorem eval_condPolyOneCirc {R : Type*} [CommRing R] (cHalf z : R) :
    (condPolyOneCirc cHalf).eval (arithInterpretation R) (fun _ => z) 0 =
      condPolyOne cHalf z := by
  simp only [condPolyOneCirc, eval_scaleCirc, eval_addCirc, eval_mulCirc, eval_varCirc, ← sq]
  rfl

/-- Degree-2 arithmetic circuit for `P_{-1}(z) = cHalf * (z² - z)` (`main.tex:319`). -/
@[expose] def condPolyNegOneCirc {R : Type*} [Ring R] (cHalf : R) :
    Circuit (arithSignature R) 1 1 :=
  scaleCirc cHalf (subCirc (mulCirc (varCirc 0) (varCirc 0)) (varCirc 0))

/-- Evaluating `condPolyNegOneCirc cHalf` yields `condPolyNegOne cHalf z`. -/
@[simp] theorem eval_condPolyNegOneCirc {R : Type*} [CommRing R] (cHalf z : R) :
    (condPolyNegOneCirc cHalf).eval (arithInterpretation R) (fun _ => z) 0 =
      condPolyNegOne cHalf z := by
  simp only [condPolyNegOneCirc, eval_scaleCirc, eval_subCirc, eval_mulCirc, eval_varCirc, ← sq]
  rfl

/-- Degree-2 arithmetic circuit for `P_0(z) = 1 - z²` (`main.tex:320`). -/
@[expose] def condPolyZeroCirc {R : Type*} [Ring R] : Circuit (arithSignature R) 1 1 :=
  subCirc (constCirc 1 1) (mulCirc (varCirc 0) (varCirc 0))

/-- Evaluating `condPolyZeroCirc` yields `condPolyZero z`. -/
@[simp] theorem eval_condPolyZeroCirc {R : Type*} [CommRing R] (z : R) :
    (condPolyZeroCirc (R := R)).eval (arithInterpretation R) (fun _ => z) 0 =
      condPolyZero z := by
  simp only [condPolyZeroCirc, eval_subCirc, eval_constCirc, eval_mulCirc, eval_varCirc, ← sq]
  rfl

/-- Dispatching arithmetic circuit for the three degree-2 equality-indicator polynomials
`P_κ(z)` (`κ ∈ {-1, 0, 1}`, `main.tex:319-330`). -/
@[expose] def condPolyCirc {R : Type*} [Ring R] (cHalf : R) :
    TernaryKey → Circuit (arithSignature R) 1 1
  | .negOne => condPolyNegOneCirc cHalf
  | .zero => condPolyZeroCirc
  | .one => condPolyOneCirc cHalf

/-- Evaluating `condPolyCirc cHalf κ` yields `condPoly cHalf κ z`. -/
@[simp] theorem eval_condPolyCirc {R : Type*} [CommRing R] (cHalf : R) (κ : TernaryKey) (z : R) :
    (condPolyCirc cHalf κ).eval (arithInterpretation R) (fun _ => z) 0 =
      condPoly cHalf κ z := by
  cases κ <;> simp only [condPolyCirc, eval_condPolyNegOneCirc, eval_condPolyZeroCirc,
    eval_condPolyOneCirc] <;> rfl

/-- Single Newton–Raphson step `(a, y) ↦ y * (2 - a * y)` (`main.tex:275-279`). -/
@[expose] def newtonInvStepCirc {R : Type*} [Ring R] : Circuit (arithSignature R) 2 1 :=
  mulCirc (varCirc 1) (subCirc (constCirc 2 2) (mulCirc (varCirc 0) (varCirc 1)))

/-- State-transition circuit `(a, y) ↦ (a, y * (2 - a * y))` for linear-size iteration. -/
@[expose] def newtonStateStepCirc {R : Type*} [Ring R] : Circuit (arithSignature R) 2 2 :=
  (varCirc 0).append newtonInvStepCirc

private theorem eval_newtonStateStepCirc {R : Type*} [Ring R] (a y : R) :
    (newtonStateStepCirc (R := R)).eval (arithInterpretation R)
        (Fin.append (fun _ : Fin 1 => a) (fun _ : Fin 1 => y)) =
      Fin.append (fun _ : Fin 1 => a) (fun _ : Fin 1 => newtonInvStep a y) := by
  funext i
  fin_cases i
  · simp [newtonStateStepCirc, Fin.append, Fin.addCases]
  · simp [newtonStateStepCirc, newtonInvStepCirc, Fin.append, Fin.addCases]
    rfl

/-- Linear-size arithmetic circuit computing `iters` Newton–Raphson inverse iterations
`newtonInvIter a y0 iters` (`main.tex:275-279`, CrypTen `Π_inv`). -/
@[expose] def newtonInvCirc {R : Type*} [Ring R] (y0 : R) (iters : ℕ) :
    Circuit (arithSignature R) 1 1 :=
  (varCirc 1).comp ((iterCirc newtonStateStepCirc iters).comp ((varCirc 0).append (constCirc 1 y0)))

/-- Evaluating `newtonInvCirc y0 iters` on `a` computes `newtonInvIter a y0 iters`. -/
@[simp] theorem eval_newtonInvCirc {R : Type*} [Ring R] (y0 : R) (iters : ℕ) (a : R) :
    (newtonInvCirc y0 iters).eval (arithInterpretation R) (fun _ => a) 0 =
      newtonInvIter a y0 iters := by
  have hiter : ∀ t : ℕ,
      ((newtonStateStepCirc (R := R)).eval (arithInterpretation R))^[t]
        (Fin.append (fun _ : Fin 1 => a) (fun _ : Fin 1 => y0)) =
      Fin.append (fun _ : Fin 1 => a) (fun _ : Fin 1 => newtonInvIter a y0 t) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih, eval_newtonStateStepCirc]
      rfl
  have hinit : ((varCirc (R := R) (0 : Fin 1)).append (constCirc 1 y0)).eval
      (arithInterpretation R) (fun _ => a) =
      Fin.append (fun _ : Fin 1 => a) (fun _ : Fin 1 => y0) := by
    funext i
    fin_cases i <;> simp [Fin.append, Fin.addCases]
  rw [newtonInvCirc, Circuit.eval_comp, Circuit.eval_comp, hinit, eval_iterCirc, hiter]
  simp [Fin.append, Fin.addCases]

/-- Scalar affine map `x ↦ a * x + b` as an arithmetic circuit. -/
@[expose] def affineScalarCirc {R : Type*} (a b : R) : Circuit (arithSignature R) 1 1 :=
  addCirc (scaleCirc a (varCirc 0)) (constCirc 1 b)

/-- Coordinatewise pre-computed linear normalization circuit `x ↦ (fun i => a * x i + b)`
(`main.tex:419-422`). -/
@[expose] def affineVecCirc {R : Type*} (d : ℕ) (a b : R) : Circuit (arithSignature R) d d :=
  Circuit.pi fun i => (affineScalarCirc a b).comp (varCirc i)

/-- Evaluating `affineVecCirc d a b` applies `x ↦ a * x + b` coordinatewise. -/
@[simp] theorem eval_affineVecCirc {R : Type*} [Semiring R] (d : ℕ) (a b : R) (x : Fin d → R) :
    (affineVecCirc d a b).eval (arithInterpretation R) x = fun i => a * x i + b := by
  funext i
  simp [affineVecCirc, affineScalarCirc]

/-- Concrete Section 4.2 linear normalization circuit `h(x) = 0.5 x + 0.25` (`main.tex:420`) over
`ZMod p` using `halfZMod p` (`1/2`) and `halfZMod p * halfZMod p` (`1/4`). -/
@[expose] def paperLinearNormCirc (p d : ℕ) : Circuit (arithSignature (ZMod p)) d d :=
  affineVecCirc d (halfZMod p) (halfZMod p * halfZMod p)

/-- Evaluating `paperLinearNormCirc p d` computes `x ↦ halfZMod p * x + halfZMod p ^ 2`. -/
@[simp] theorem eval_paperLinearNormCirc (p d : ℕ) (x : Fin d → ZMod p) :
    (paperLinearNormCirc p d).eval (arithInterpretation (ZMod p)) x =
      fun i => halfZMod p * x i + halfZMod p * halfZMod p :=
  eval_affineVecCirc d (halfZMod p) (halfZMod p * halfZMod p) x

/-- Sign-free reciprocal circuit `x ↦ x * inv(x²)` for Cosine (`main.tex:430-436`), avoiding secure
sign/absolute-value comparison protocols. -/
@[expose] def cosineSignFreeInvCirc {R : Type*}
    (invCirc : Circuit (arithSignature R) 1 1) : Circuit (arithSignature R) 1 1 :=
  mulCirc (varCirc 0) (invCirc.comp (mulCirc (varCirc 0) (varCirc 0)))

/-- Evaluating `cosineSignFreeInvCirc invCirc` yields `x * inv(x²)`. -/
@[simp] theorem eval_cosineSignFreeInvCirc {R : Type*} [Semiring R]
    (invCirc : Circuit (arithSignature R) 1 1) (x : R) :
    (cosineSignFreeInvCirc invCirc).eval (arithInterpretation R) (fun _ => x) 0 =
      x * invCirc.eval (arithInterpretation R) (fun _ => x ^ 2) 0 := by
  simp [cosineSignFreeInvCirc, sq]

/-- When `invCirc` evaluates to the exact multiplicative inverse on `x²` (over any field `K`),
`cosineSignFreeInvCirc invCirc` computes `x⁻¹` without extracting `sign(x)` (`main.tex:432-436`).
-/
theorem eval_cosineSignFreeInvCirc_eq_inv {K : Type*} [Field K]
    (invCirc : Circuit (arithSignature K) 1 1) {x : K}
    (hinv : invCirc.eval (arithInterpretation K) (fun _ => x ^ 2) 0 = (x ^ 2)⁻¹) :
    (cosineSignFreeInvCirc invCirc).eval (arithInterpretation K) (fun _ => x) 0 = x⁻¹ := by
  rw [eval_cosineSignFreeInvCirc, hinv]
  by_cases hx : x = 0
  · subst hx; simp
  · exact mul_sq_inv_eq_inv hx

/-! ### Packing / unpacking between matrices, `ThreeEstimatesState`, and flat circuit wires -/

/-- Flatten an `n × k` matrix `v : Fin n → Fin k → R` to `Fin (n * k) → R` via `finProdFinEquiv`.
-/
@[expose] def packMatrix {R : Type*} {n k : ℕ} (v : Fin n → Fin k → R) : Fin (n * k) → R :=
  fun idx => v (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

/-- Unflatten `u : Fin (n * k) → R` back into an `n × k` matrix `Fin n → Fin k → R`. -/
@[expose] def unpackMatrix {R : Type*} {n k : ℕ} (u : Fin (n * k) → R) : Fin n → Fin k → R :=
  fun i j => u (finProdFinEquiv (i, j))

/-- `unpackMatrix` is left inverse to `packMatrix`. -/
@[simp] theorem unpackMatrix_packMatrix {R : Type*} {n k : ℕ} (v : Fin n → Fin k → R) :
    unpackMatrix (packMatrix v) = v := by
  funext i j
  simp only [unpackMatrix, packMatrix, Equiv.symm_apply_apply]

/-- `packMatrix` is left inverse to `unpackMatrix`. -/
@[simp] theorem packMatrix_unpackMatrix {R : Type*} {n k : ℕ} (u : Fin (n * k) → R) :
    packMatrix (unpackMatrix u) = u := by
  funext idx
  simp only [packMatrix, unpackMatrix, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Pack a `ThreeEstimatesState R n k` into `Fin ((k + k) + n) → R` in order `(y, δ, θ)`. -/
@[expose] def packState {R : Type*} {n k : ℕ} (st : ThreeEstimatesState R n k) :
    Fin ((k + k) + n) → R :=
  Fin.append (Fin.append st.truth st.difficulty) st.untrust

/-- Unpack `u : Fin ((k + k) + n) → R` into `ThreeEstimatesState R n k`. -/
@[expose] def unpackState {R : Type*} {n k : ℕ} (u : Fin ((k + k) + n) → R) :
    ThreeEstimatesState R n k where
  truth := fun j => u (Fin.castAdd n (Fin.castAdd k j))
  difficulty := fun j => u (Fin.castAdd n (Fin.natAdd k j))
  untrust := fun i => u (Fin.natAdd (k + k) i)

/-- `unpackState` is left inverse to `packState`. -/
@[simp] theorem unpackState_packState {R : Type*} {n k : ℕ} (st : ThreeEstimatesState R n k) :
    unpackState (packState st) = st := by
  ext j
  · simp only [unpackState, packState, Fin.append_left]
  · simp only [unpackState, packState, Fin.append_left, Fin.append_right]
  · simp only [unpackState, packState, Fin.append_right]

/-- `packState` is left inverse to `unpackState`. -/
@[simp] theorem packState_unpackState {R : Type*} {n k : ℕ} (u : Fin ((k + k) + n) → R) :
    packState (unpackState u) = u := by
  funext idx
  refine Fin.addCases (fun idx1 => ?_) (fun i => ?_) idx
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) idx1
    · simp only [packState, unpackState, Fin.append_left]
    · simp only [packState, unpackState, Fin.append_left, Fin.append_right]
  · simp only [packState, unpackState, Fin.append_right]

/-- Wire count of the full internal loop state `(σ, τ, y, δ, θ)` for `n` sources and `k` queries.
-/
@[expose, reducible] def ThreeEstWireCount (n k : ℕ) : ℕ :=
  (n * k + n * k) + ((k + k) + n)

/-- Wire index of precomputed indicator `σ^{ij}` in `Fin (ThreeEstWireCount n k)`. -/
@[expose] def idxSigma (n k : ℕ) (i : Fin n) (j : Fin k) : Fin (ThreeEstWireCount n k) :=
  Fin.castAdd ((k + k) + n) (Fin.castAdd (n * k) (finProdFinEquiv (i, j)))

/-- Wire index of precomputed indicator `τ^{ij}` in `Fin (ThreeEstWireCount n k)`. -/
@[expose] def idxTau (n k : ℕ) (i : Fin n) (j : Fin k) : Fin (ThreeEstWireCount n k) :=
  Fin.castAdd ((k + k) + n) (Fin.natAdd (n * k) (finProdFinEquiv (i, j)))

/-- Wire index of query truth value `y^j` in `Fin (ThreeEstWireCount n k)`. -/
@[expose] def idxTruth (n k : ℕ) (j : Fin k) : Fin (ThreeEstWireCount n k) :=
  Fin.natAdd (n * k + n * k) (Fin.castAdd n (Fin.castAdd k j))

/-- Wire index of query difficulty `δ^j` in `Fin (ThreeEstWireCount n k)`. -/
@[expose] def idxDiff (n k : ℕ) (j : Fin k) : Fin (ThreeEstWireCount n k) :=
  Fin.natAdd (n * k + n * k) (Fin.castAdd n (Fin.natAdd k j))

/-- Wire index of source untrustworthiness `θ^i` in `Fin (ThreeEstWireCount n k)`. -/
@[expose] def idxUntrust (n k : ℕ) (i : Fin n) : Fin (ThreeEstWireCount n k) :=
  Fin.natAdd (n * k + n * k) (Fin.natAdd (k + k) i)

/-- Pack `(σ, τ, st)` into the full internal loop-state vector `Fin (ThreeEstWireCount n k) → R`.
-/
@[expose] def packFullState {R : Type*} {n k : ℕ} (σ τ : Fin n → Fin k → R)
    (st : ThreeEstimatesState R n k) : Fin (ThreeEstWireCount n k) → R :=
  Fin.append (Fin.append (packMatrix σ) (packMatrix τ)) (packState st)

@[simp] private theorem packFullState_idxSigma {R : Type*} {n k : ℕ}
    (σ τ : Fin n → Fin k → R) (st : ThreeEstimatesState R n k) (i : Fin n) (j : Fin k) :
    packFullState σ τ st (idxSigma n k i j) = σ i j := by
  simp only [packFullState, idxSigma, packMatrix, Fin.append_left, Equiv.symm_apply_apply]

@[simp] private theorem packFullState_idxTau {R : Type*} {n k : ℕ}
    (σ τ : Fin n → Fin k → R) (st : ThreeEstimatesState R n k) (i : Fin n) (j : Fin k) :
    packFullState σ τ st (idxTau n k i j) = τ i j := by
  simp only [packFullState, idxTau, packMatrix, Fin.append_left, Fin.append_right,
    Equiv.symm_apply_apply]

@[simp] private theorem packFullState_idxTruth {R : Type*} {n k : ℕ}
    (σ τ : Fin n → Fin k → R) (st : ThreeEstimatesState R n k) (j : Fin k) :
    packFullState σ τ st (idxTruth n k j) = st.truth j := by
  simp only [packFullState, idxTruth, packState, Fin.append_left, Fin.append_right]

@[simp] private theorem packFullState_idxDiff {R : Type*} {n k : ℕ}
    (σ τ : Fin n → Fin k → R) (st : ThreeEstimatesState R n k) (j : Fin k) :
    packFullState σ τ st (idxDiff n k j) = st.difficulty j := by
  simp only [packFullState, idxDiff, packState, Fin.append_left, Fin.append_right]

@[simp] private theorem packFullState_idxUntrust {R : Type*} {n k : ℕ}
    (σ τ : Fin n → Fin k → R) (st : ThreeEstimatesState R n k) (i : Fin n) :
    packFullState σ τ st (idxUntrust n k i) = st.untrust i := by
  simp only [packFullState, idxUntrust, packState, Fin.append_right]

@[simp] private theorem packFullState_comp_idxTruth {R : Type*} {n k : ℕ}
    (σ τ : Fin n → Fin k → R) (st : ThreeEstimatesState R n k) :
    packFullState σ τ st ∘ idxTruth n k = st.truth :=
  funext (packFullState_idxTruth σ τ st)

@[simp] private theorem packFullState_comp_idxDiff {R : Type*} {n k : ℕ}
    (σ τ : Fin n → Fin k → R) (st : ThreeEstimatesState R n k) :
    packFullState σ τ st ∘ idxDiff n k = st.difficulty :=
  funext (packFullState_idxDiff σ τ st)

@[simp] private theorem packFullState_comp_idxUntrust {R : Type*} {n k : ℕ}
    (σ τ : Fin n → Fin k → R) (st : ThreeEstimatesState R n k) :
    packFullState σ τ st ∘ idxUntrust n k = st.untrust :=
  funext (packFullState_idxUntrust σ τ st)

/-! ### Algorithm 1 (`alg:3est`) arithmetic circuit (`main.tex:347-391`) -/

/-- Initialization circuit of Algorithm 1 (`main.tex:352-362`): precomputes
`σ^{ij} = P_1(v^{ij})`, `τ^{ij} = P_{-1}(v^{ij})`, and initializes `y = 0`, `δ = delta0`,
`θ = theta0`. -/
@[expose] def threeEstimatesInitCirc {R : Type*} [Ring R] (cHalf theta0 delta0 : R) (n k : ℕ) :
    Circuit (arithSignature R) (n * k) (ThreeEstWireCount n k) :=
  let σCirc := Circuit.pi fun idx : Fin (n * k) => (condPolyOneCirc cHalf).comp (varCirc idx)
  let τCirc := Circuit.pi fun idx : Fin (n * k) => (condPolyNegOneCirc cHalf).comp (varCirc idx)
  let y0Circ := Circuit.pi fun _ : Fin k => constCirc (n * k) (0 : R)
  let δ0Circ := Circuit.pi fun _ : Fin k => constCirc (n * k) delta0
  let θ0Circ := Circuit.pi fun _ : Fin n => constCirc (n * k) theta0
  (σCirc.append τCirc).append ((y0Circ.append δ0Circ).append θ0Circ)

private theorem eval_threeEstimatesInitCirc {R : Type*} [CommRing R] (cHalf theta0 delta0 : R)
    {n k : ℕ} (v : Fin n → Fin k → R) :
    (threeEstimatesInitCirc cHalf theta0 delta0 n k).eval (arithInterpretation R) (packMatrix v) =
      packFullState
        (fun i j => condPolyOne cHalf (v i j))
        (fun i j => condPolyNegOne cHalf (v i j))
        ⟨fun _ => 0, fun _ => delta0, fun _ => theta0⟩ := by
  simp only [threeEstimatesInitCirc, Circuit.eval_append, Circuit.eval_pi, eval_comp_one,
    eval_varCirc, eval_condPolyOneCirc, eval_condPolyNegOneCirc, eval_constCirc]
  rfl

/-- Truth-value update stage of Algorithm 1 (`main.tex:365-371`): updates `y` and applies
`normYCirc`, preserving `(σ, τ, δ, θ)`. -/
@[expose] def threeEstimatesUpdateYCirc {R : Type*} [Ring R] {n k : ℕ}
    (invCirc : Circuit (arithSignature R) 1 1)
    (normYCirc : Circuit (arithSignature R) k k) :
    Circuit (arithSignature R) (ThreeEstWireCount n k) (ThreeEstWireCount n k) :=
  let N := ThreeEstWireCount n k
  let passSigmaTau := Circuit.wiring (arithSignature R)
    (Fin.castAdd ((k + k) + n) : Fin (n * k + n * k) → Fin N)
  let yRawCirc : Circuit (arithSignature R) N k :=
    Circuit.pi fun j =>
      let posViews := sumCirc fun i =>
        mulCirc (varCirc (idxSigma n k i j))
          (subCirc (constCirc N 1)
            (mulCirc (varCirc (idxUntrust n k i)) (varCirc (idxDiff n k j))))
      let negViews := sumCirc fun i =>
        mulCirc (varCirc (idxTau n k i j))
          (mulCirc (varCirc (idxUntrust n k i)) (varCirc (idxDiff n k j)))
      let nbViews := sumCirc fun i =>
        addCirc (varCirc (idxSigma n k i j)) (varCirc (idxTau n k i j))
      mulCirc (addCirc posViews negViews) (invCirc.comp nbViews)
  let passDelta := Circuit.wiring (arithSignature R) (idxDiff n k)
  let passTheta := Circuit.wiring (arithSignature R) (idxUntrust n k)
  passSigmaTau.append (((normYCirc.comp yRawCirc).append passDelta).append passTheta)

private theorem eval_threeEstimatesUpdateYCirc {R : Type*} [CommRing R] {n k : ℕ}
    (invCirc : Circuit (arithSignature R) 1 1)
    (normYCirc : Circuit (arithSignature R) k k)
    (σ τ : Fin n → Fin k → R) (st : ThreeEstimatesState R n k) :
    (threeEstimatesUpdateYCirc invCirc normYCirc).eval (arithInterpretation R)
        (packFullState σ τ st) =
      packFullState σ τ
        ⟨normYCirc.eval (arithInterpretation R) fun j =>
          ((∑ i : Fin n, σ i j * (1 - st.untrust i * st.difficulty j)) +
            (∑ i : Fin n, τ i j * (st.untrust i * st.difficulty j))) *
            invCirc.eval (arithInterpretation R)
              (fun _ => ∑ i : Fin n, (σ i j + τ i j)) 0,
          st.difficulty, st.untrust⟩ := by
  simp only [threeEstimatesUpdateYCirc, Circuit.eval_append, Circuit.eval_wiring,
    Circuit.eval_comp, Circuit.eval_pi, eval_mulCirc, eval_addCirc, eval_sumCirc, eval_subCirc,
    eval_constCirc, eval_varCirc, eval_comp_one, packFullState_idxSigma, packFullState_idxTau,
    packFullState_idxDiff, packFullState_idxUntrust, packFullState_comp_idxDiff,
    packFullState_comp_idxUntrust]
  unfold packFullState packState
  simp only [Fin.append_comp_castAdd]

/-- Difficulty-score update stage of Algorithm 1 (`main.tex:372-378`): updates `δ` using the newly
updated `y` and applies `normDeltaCirc`, preserving `(σ, τ, y, θ)`. -/
@[expose] def threeEstimatesUpdateDeltaCirc {R : Type*} [Ring R] {n k : ℕ}
    (invCirc : Circuit (arithSignature R) 1 1)
    (normDeltaCirc : Circuit (arithSignature R) k k) :
    Circuit (arithSignature R) (ThreeEstWireCount n k) (ThreeEstWireCount n k) :=
  let N := ThreeEstWireCount n k
  let passSigmaTau := Circuit.wiring (arithSignature R)
    (Fin.castAdd ((k + k) + n) : Fin (n * k + n * k) → Fin N)
  let passTruth := Circuit.wiring (arithSignature R) (idxTruth n k)
  let deltaRawCirc : Circuit (arithSignature R) N k :=
    Circuit.pi fun j =>
      let posViews := sumCirc fun i =>
        mulCirc
          (mulCirc (varCirc (idxSigma n k i j))
            (subCirc (constCirc N 1) (varCirc (idxTruth n k j))))
          (invCirc.comp (varCirc (idxUntrust n k i)))
      let negViews := sumCirc fun i =>
        mulCirc
          (mulCirc (varCirc (idxTau n k i j)) (varCirc (idxTruth n k j)))
          (invCirc.comp (varCirc (idxUntrust n k i)))
      let nbViews := sumCirc fun i =>
        addCirc (varCirc (idxSigma n k i j)) (varCirc (idxTau n k i j))
      mulCirc (addCirc posViews negViews) (invCirc.comp nbViews)
  let passTheta := Circuit.wiring (arithSignature R) (idxUntrust n k)
  passSigmaTau.append ((passTruth.append (normDeltaCirc.comp deltaRawCirc)).append passTheta)

private theorem eval_threeEstimatesUpdateDeltaCirc {R : Type*} [CommRing R] {n k : ℕ}
    (invCirc : Circuit (arithSignature R) 1 1)
    (normDeltaCirc : Circuit (arithSignature R) k k)
    (σ τ : Fin n → Fin k → R) (st : ThreeEstimatesState R n k) :
    (threeEstimatesUpdateDeltaCirc invCirc normDeltaCirc).eval (arithInterpretation R)
        (packFullState σ τ st) =
      packFullState σ τ
        ⟨st.truth,
          normDeltaCirc.eval (arithInterpretation R) fun j =>
            ((∑ i : Fin n, σ i j * (1 - st.truth j) *
                invCirc.eval (arithInterpretation R) (fun _ => st.untrust i) 0) +
              (∑ i : Fin n, τ i j * st.truth j *
                invCirc.eval (arithInterpretation R) (fun _ => st.untrust i) 0)) *
              invCirc.eval (arithInterpretation R)
                (fun _ => ∑ i : Fin n, (σ i j + τ i j)) 0,
          st.untrust⟩ := by
  simp only [threeEstimatesUpdateDeltaCirc, Circuit.eval_append, Circuit.eval_wiring,
    Circuit.eval_comp, Circuit.eval_pi, eval_mulCirc, eval_addCirc, eval_sumCirc, eval_subCirc,
    eval_constCirc, eval_varCirc, eval_comp_one, packFullState_idxSigma, packFullState_idxTau,
    packFullState_idxTruth, packFullState_idxUntrust, packFullState_comp_idxTruth,
    packFullState_comp_idxUntrust]
  unfold packFullState packState
  simp only [Fin.append_comp_castAdd]

/-- Untrustworthiness update stage of Algorithm 1 (`main.tex:379-385`): updates `θ` using the newly
updated `(y, δ)` and applies `normThetaCirc`, preserving `(σ, τ, y, δ)`. -/
@[expose] def threeEstimatesUpdateThetaCirc {R : Type*} [Ring R] {n k : ℕ}
    (invCirc : Circuit (arithSignature R) 1 1)
    (normThetaCirc : Circuit (arithSignature R) n n) :
    Circuit (arithSignature R) (ThreeEstWireCount n k) (ThreeEstWireCount n k) :=
  let N := ThreeEstWireCount n k
  let passSigmaTau := Circuit.wiring (arithSignature R)
    (Fin.castAdd ((k + k) + n) : Fin (n * k + n * k) → Fin N)
  let passTruth := Circuit.wiring (arithSignature R) (idxTruth n k)
  let passDelta := Circuit.wiring (arithSignature R) (idxDiff n k)
  let thetaRawCirc : Circuit (arithSignature R) N n :=
    Circuit.pi fun i =>
      let posFacts := sumCirc fun j =>
        mulCirc
          (mulCirc (varCirc (idxSigma n k i j))
            (subCirc (constCirc N 1) (varCirc (idxTruth n k j))))
          (invCirc.comp (varCirc (idxDiff n k j)))
      let negFacts := sumCirc fun j =>
        mulCirc
          (mulCirc (varCirc (idxTau n k i j)) (varCirc (idxTruth n k j)))
          (invCirc.comp (varCirc (idxDiff n k j)))
      let nbFacts := sumCirc fun j =>
        addCirc (varCirc (idxSigma n k i j)) (varCirc (idxTau n k i j))
      mulCirc (addCirc posFacts negFacts) (invCirc.comp nbFacts)
  passSigmaTau.append ((passTruth.append passDelta).append (normThetaCirc.comp thetaRawCirc))

private theorem eval_threeEstimatesUpdateThetaCirc {R : Type*} [CommRing R] {n k : ℕ}
    (invCirc : Circuit (arithSignature R) 1 1)
    (normThetaCirc : Circuit (arithSignature R) n n)
    (σ τ : Fin n → Fin k → R) (st : ThreeEstimatesState R n k) :
    (threeEstimatesUpdateThetaCirc invCirc normThetaCirc).eval (arithInterpretation R)
        (packFullState σ τ st) =
      packFullState σ τ
        ⟨st.truth, st.difficulty,
          normThetaCirc.eval (arithInterpretation R) fun i =>
            ((∑ j : Fin k, σ i j * (1 - st.truth j) *
                invCirc.eval (arithInterpretation R) (fun _ => st.difficulty j) 0) +
              (∑ j : Fin k, τ i j * st.truth j *
                invCirc.eval (arithInterpretation R) (fun _ => st.difficulty j) 0)) *
              invCirc.eval (arithInterpretation R)
                (fun _ => ∑ j : Fin k, (σ i j + τ i j)) 0⟩ := by
  simp only [threeEstimatesUpdateThetaCirc, Circuit.eval_append, Circuit.eval_wiring,
    Circuit.eval_comp, Circuit.eval_pi, eval_mulCirc, eval_addCirc, eval_sumCirc, eval_subCirc,
    eval_constCirc, eval_varCirc, eval_comp_one, packFullState_idxSigma, packFullState_idxTau,
    packFullState_idxTruth, packFullState_idxDiff, packFullState_comp_idxTruth,
    packFullState_comp_idxDiff]
  unfold packFullState packState
  simp only [Fin.append_comp_castAdd]

/-- One full iteration circuit of Algorithm 1 (`main.tex:364-386`): sequentially updates `y`, then
`δ`, then `θ`. -/
@[expose] def threeEstimatesStepCirc {R : Type*} [Ring R] {n k : ℕ}
    (invCirc : Circuit (arithSignature R) 1 1)
    (normYCirc : Circuit (arithSignature R) k k)
    (normDeltaCirc : Circuit (arithSignature R) k k)
    (normThetaCirc : Circuit (arithSignature R) n n) :
    Circuit (arithSignature R) (ThreeEstWireCount n k) (ThreeEstWireCount n k) :=
  (threeEstimatesUpdateThetaCirc invCirc normThetaCirc).comp
    ((threeEstimatesUpdateDeltaCirc invCirc normDeltaCirc).comp
      (threeEstimatesUpdateYCirc invCirc normYCirc))

private theorem eval_threeEstimatesStepCirc {R : Type*} [CommRing R] {n k : ℕ}
    (invCirc : Circuit (arithSignature R) 1 1)
    (normYCirc : Circuit (arithSignature R) k k)
    (normDeltaCirc : Circuit (arithSignature R) k k)
    (normThetaCirc : Circuit (arithSignature R) n n)
    (σ τ : Fin n → Fin k → R) (st : ThreeEstimatesState R n k) :
    (threeEstimatesStepCirc invCirc normYCirc normDeltaCirc normThetaCirc).eval
        (arithInterpretation R) (packFullState σ τ st) =
      packFullState σ τ
        (threeEstimatesStep
          (fun a => invCirc.eval (arithInterpretation R) (fun _ => a) 0)
          (normYCirc.eval (arithInterpretation R))
          (normDeltaCirc.eval (arithInterpretation R))
          (normThetaCirc.eval (arithInterpretation R)) σ τ st) := by
  rw [threeEstimatesStepCirc, Circuit.eval_comp, Circuit.eval_comp,
    eval_threeEstimatesUpdateYCirc, eval_threeEstimatesUpdateDeltaCirc,
    eval_threeEstimatesUpdateThetaCirc]
  rfl

/-- Extraction wiring dropping the internal `(σ, τ)` wires and outputting `(y, δ, θ)`. -/
@[expose] def threeEstimatesExtractCirc (R : Type*) (n k : ℕ) :
    Circuit (arithSignature R) (ThreeEstWireCount n k) ((k + k) + n) :=
  Circuit.wiring (arithSignature R) (Fin.natAdd (n * k + n * k))

/-- Complete arithmetic circuit for `T` iterations of Algorithm 1 (`alg:3est`,
`main.tex:347-391`), taking packed source answers `packMatrix v : Fin (n * k) → R` and outputting
packed estimates `packState (y, δ, θ) : Fin ((k + k) + n) → R`. -/
@[expose] def threeEstimatesCircuit {R : Type*} [Ring R] {n k : ℕ}
    (cHalf theta0 delta0 : R)
    (invCirc : Circuit (arithSignature R) 1 1)
    (normYCirc : Circuit (arithSignature R) k k)
    (normDeltaCirc : Circuit (arithSignature R) k k)
    (normThetaCirc : Circuit (arithSignature R) n n)
    (T : ℕ) : Circuit (arithSignature R) (n * k) ((k + k) + n) :=
  (threeEstimatesExtractCirc R n k).comp
    ((iterCirc (threeEstimatesStepCirc invCirc normYCirc normDeltaCirc normThetaCirc) T).comp
      (threeEstimatesInitCirc cHalf theta0 delta0 n k))

/-- **Exact packed evaluation of `threeEstimatesCircuit`**: evaluating Algorithm 1's arithmetic
circuit on `packMatrix v` yields `packState (threeEstimatesRun ...)`. -/
theorem eval_threeEstimatesCircuit_packed {R : Type*} [CommRing R] {n k : ℕ}
    (cHalf theta0 delta0 : R)
    (invCirc : Circuit (arithSignature R) 1 1)
    (normYCirc : Circuit (arithSignature R) k k)
    (normDeltaCirc : Circuit (arithSignature R) k k)
    (normThetaCirc : Circuit (arithSignature R) n n)
    (T : ℕ) (v : Fin n → Fin k → R) :
    (threeEstimatesCircuit cHalf theta0 delta0 invCirc normYCirc normDeltaCirc normThetaCirc T).eval
        (arithInterpretation R) (packMatrix v) =
      packState (threeEstimatesRun cHalf theta0 delta0
        (fun a => invCirc.eval (arithInterpretation R) (fun _ => a) 0)
        (normYCirc.eval (arithInterpretation R))
        (normDeltaCirc.eval (arithInterpretation R))
        (normThetaCirc.eval (arithInterpretation R)) T v) := by
  let σ : Fin n → Fin k → R := fun i j => condPolyOne cHalf (v i j)
  let τ : Fin n → Fin k → R := fun i j => condPolyNegOne cHalf (v i j)
  let init : ThreeEstimatesState R n k := ⟨fun _ => 0, fun _ => delta0, fun _ => theta0⟩
  have hiter : ∀ t : ℕ,
      ((threeEstimatesStepCirc invCirc normYCirc normDeltaCirc normThetaCirc).eval
        (arithInterpretation R))^[t] (packFullState σ τ init) =
      packFullState σ τ
        ((threeEstimatesStep
          (fun a => invCirc.eval (arithInterpretation R) (fun _ => a) 0)
          (normYCirc.eval (arithInterpretation R))
          (normDeltaCirc.eval (arithInterpretation R))
          (normThetaCirc.eval (arithInterpretation R)) σ τ)^[t] init) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        eval_threeEstimatesStepCirc]
  rw [threeEstimatesCircuit, Circuit.eval_comp, Circuit.eval_comp,
    eval_threeEstimatesInitCirc, eval_iterCirc, hiter,
    threeEstimatesExtractCirc, Circuit.eval_wiring]
  exact Fin.append_comp_natAdd _ _

/-- **Exact unpacked evaluation of `threeEstimatesCircuit`**: unpacking the circuit output recovers
`threeEstimatesRun` identically over any commutative ring `R`. -/
theorem eval_threeEstimatesCircuit {R : Type*} [CommRing R] {n k : ℕ}
    (cHalf theta0 delta0 : R)
    (invCirc : Circuit (arithSignature R) 1 1)
    (normYCirc : Circuit (arithSignature R) k k)
    (normDeltaCirc : Circuit (arithSignature R) k k)
    (normThetaCirc : Circuit (arithSignature R) n n)
    (T : ℕ) (v : Fin n → Fin k → R) :
    unpackState
        ((threeEstimatesCircuit cHalf theta0 delta0 invCirc
          normYCirc normDeltaCirc normThetaCirc T).eval
          (arithInterpretation R) (packMatrix v)) =
      threeEstimatesRun cHalf theta0 delta0
        (fun a => invCirc.eval (arithInterpretation R) (fun _ => a) 0)
        (normYCirc.eval (arithInterpretation R))
        (normDeltaCirc.eval (arithInterpretation R))
        (normThetaCirc.eval (arithInterpretation R)) T v := by
  rw [eval_threeEstimatesCircuit_packed, unpackState_packState]

/-! ### MPC Protocols and Theorem 1 (`main.tex:393-399`) -/

/-- `(m + 1)`-party Beaver-triple MPC protocol executing Algorithm 1 (`alg:3est`,
`main.tex:347-391`): party `0` is the client and parties `j.succ` (`j : Fin m`) are the servers
holding additive shares of the source answers `v^{ij}` over `ZMod p`. -/
@[expose] noncomputable def threeEstimatesBeaverProtocol (p m : ℕ) [NeZero m] {n k : ℕ}
    (cHalf theta0 delta0 : ZMod p)
    (invCirc : Circuit (arithSignature (ZMod p)) 1 1)
    (normYCirc : Circuit (arithSignature (ZMod p)) k k)
    (normDeltaCirc : Circuit (arithSignature (ZMod p)) k k)
    (normThetaCirc : Circuit (arithSignature (ZMod p)) n n)
    (T : ℕ) :=
  arithCircuitBeaverProtocol p m
    (threeEstimatesCircuit cHalf theta0 delta0 invCirc normYCirc normDeltaCirc normThetaCirc T)

/-- Two-server specialization (`m = 2`, parties `Fin 3` with `0` = Client, `1` = Server 1,
`2` = Server 2) of Algorithm 1 (`main.tex:180-181, 350, 393-399`). -/
noncomputable abbrev twoServerThreeEstimatesProtocol (p : ℕ) {n k : ℕ}
    (cHalf theta0 delta0 : ZMod p)
    (invCirc : Circuit (arithSignature (ZMod p)) 1 1)
    (normYCirc : Circuit (arithSignature (ZMod p)) k k)
    (normDeltaCirc : Circuit (arithSignature (ZMod p)) k k)
    (normThetaCirc : Circuit (arithSignature (ZMod p)) n n)
    (T : ℕ) :=
  threeEstimatesBeaverProtocol p 2 cHalf theta0 delta0
    invCirc normYCirc normDeltaCirc normThetaCirc T

/-- **Theorem 1 (Correctness, `main.tex:393-399`)**: on every supported execution of Algorithm 1
(`threeEstimatesBeaverProtocol`) in `beaverTripleWorld p m` from initial additive shares of
`v : Fin n → Fin k → ZMod p`, the client (`0`) outputs the exact truth values `y`, difficulties
`δ`, and source untrustworthiness scores `θ` computed by `threeEstimatesRun`. -/
theorem client_output_threeEstimatesBeaverProtocol {p m n k : ℕ} [NeZero p] [NeZero m]
    (cHalf theta0 delta0 : ZMod p)
    (invCirc : Circuit (arithSignature (ZMod p)) 1 1)
    (normYCirc : Circuit (arithSignature (ZMod p)) k k)
    (normDeltaCirc : Circuit (arithSignature (ZMod p)) k k)
    (normThetaCirc : Circuit (arithSignature (ZMod p)) n n)
    (T : ℕ) (v : Fin n → Fin k → ZMod p) :
    ∀ res ∈ ((additiveShareSetup p m (n * k) (packMatrix v)).bind
        ((threeEstimatesBeaverProtocol p m cHalf theta0 delta0
          invCirc normYCirc normDeltaCirc normThetaCirc T).evalWith
          (beaverTripleWorld p m))).support,
      unpackState (res.2 0) =
        threeEstimatesRun cHalf theta0 delta0
          (fun a => invCirc.eval (arithInterpretation (ZMod p)) (fun _ => a) 0)
          (normYCirc.eval (arithInterpretation (ZMod p)))
          (normDeltaCirc.eval (arithInterpretation (ZMod p)))
          (normThetaCirc.eval (arithInterpretation (ZMod p))) T v := by
  intro res hres
  have hraw := client_output_arithCircuitBeaverProtocol
    (threeEstimatesCircuit cHalf theta0 delta0 invCirc normYCirc normDeltaCirc normThetaCirc T)
    (packMatrix v) res hres
  rw [hraw, eval_threeEstimatesCircuit]

/-- **Theorem 1 (Passive Security, `main.tex:393-399`)**: for EVERY modulus `p` (including
`p = 2^q`), EVERY `m ≥ 1` servers + `1` client, EVERY `(n, k, T)`, EVERY answer matrix
`v : Fin n → Fin k → ZMod p`, and EVERY static coalition `I : Finset (Fin (m + 1))` missing at
least one server (`hj₀ : j₀.succ ∉ I`), the real joint distribution of `I`'s views and all
parties' outputs in `beaverTripleWorld p m` equals the ideal distribution simulated solely from
`I`'s ideal output (`clientCircuitOut`, giving the client `packState (threeEstimatesRun ...)` and
every server `()`). -/
theorem theorem_threeEstimates_passive_security {p m n k : ℕ} [NeZero p] [NeZero m]
    (cHalf theta0 delta0 : ZMod p)
    (invCirc : Circuit (arithSignature (ZMod p)) 1 1)
    (normYCirc : Circuit (arithSignature (ZMod p)) k k)
    (normDeltaCirc : Circuit (arithSignature (ZMod p)) k k)
    (normThetaCirc : Circuit (arithSignature (ZMod p)) n n)
    (T : ℕ) {I : Finset (Fin (m + 1))} {j₀ : Fin m} (hj₀ : j₀.succ ∉ I)
    (v : Fin n → Fin k → ZMod p) :
    let C := threeEstimatesCircuit cHalf theta0 delta0
      invCirc normYCirc normDeltaCirc normThetaCirc T
    ProbComp.eval (idealJoint
        (Functionality.ofDeterministic (fun _ : Fin (m + 1) → Unit =>
          Fin.cases
            (packState (threeEstimatesRun cHalf theta0 delta0
              (fun a => invCirc.eval (arithInterpretation (ZMod p)) (fun _ => a) 0)
              (normYCirc.eval (arithInterpretation (ZMod p)))
              (normDeltaCirc.eval (arithInterpretation (ZMod p)))
              (normThetaCirc.eval (arithInterpretation (ZMod p))) T v))
            (fun _ => ())))
        I (arithCircuitBeaverSetupSim p m C I j₀) (fun _ => ())) =
      (additiveShareSetup p m (n * k) (packMatrix v)).bind
        ((threeEstimatesBeaverProtocol p m cHalf theta0 delta0
          invCirc normYCirc normDeltaCirc normThetaCirc T).realJoint
          (beaverTripleWorld p m) I) := by
  dsimp only
  have hout :
      Fin.cases
        (packState (threeEstimatesRun cHalf theta0 delta0
          (fun a => invCirc.eval (arithInterpretation (ZMod p)) (fun _ => a) 0)
          (normYCirc.eval (arithInterpretation (ZMod p)))
          (normDeltaCirc.eval (arithInterpretation (ZMod p)))
          (normThetaCirc.eval (arithInterpretation (ZMod p))) T v))
        (fun _ => ()) =
      clientCircuitOut p m
        (threeEstimatesCircuit cHalf theta0 delta0 invCirc
          normYCirc normDeltaCirc normThetaCirc T)
        (packMatrix v) :=
    clientCircuitOut_eq_finCases _ _ _
      (eval_threeEstimatesCircuit_packed cHalf theta0 delta0 invCirc
        normYCirc normDeltaCirc normThetaCirc T v)
  rw [hout]
  exact perfectPassiveSecure_arithCircuitBeaver _ hj₀ (packMatrix v)

/-- **Theorem 1 (Zero-Leakage Server View Independence, `main.tex:397-399`)**: any server-only
coalition missing at least one server (`0 ∉ I`, `j₀.succ ∉ I`) observes the exact same marginal
view distribution for every pair of secret source answer matrices `v₁, v₂`. -/
theorem theorem_threeEstimates_server_indep {p m n k : ℕ} [NeZero p] [NeZero m]
    (cHalf theta0 delta0 : ZMod p)
    (invCirc : Circuit (arithSignature (ZMod p)) 1 1)
    (normYCirc : Circuit (arithSignature (ZMod p)) k k)
    (normDeltaCirc : Circuit (arithSignature (ZMod p)) k k)
    (normThetaCirc : Circuit (arithSignature (ZMod p)) n n)
    (T : ℕ) {I : Finset (Fin (m + 1))} {j₀ : Fin m} (hj₀ : j₀.succ ∉ I)
    (hClient : (0 : Fin (m + 1)) ∉ I) (v₁ v₂ : Fin n → Fin k → ZMod p) :
    ((additiveShareSetup p m (n * k) (packMatrix v₁)).bind
        ((threeEstimatesBeaverProtocol p m cHalf theta0 delta0
          invCirc normYCirc normDeltaCirc normThetaCirc T).evalWith
          (beaverTripleWorld p m))).map (fun r => I.restrict r.1) =
      ((additiveShareSetup p m (n * k) (packMatrix v₂)).bind
        ((threeEstimatesBeaverProtocol p m cHalf theta0 delta0
          invCirc normYCirc normDeltaCirc normThetaCirc T).evalWith
          (beaverTripleWorld p m))).map (fun r => I.restrict r.1) :=
  serverViewDist_arithCircuitBeaver_indep _ hj₀ hClient (packMatrix v₁) (packMatrix v₂)

/-- **Two-Server Theorem 1 (`main.tex:180-181, 350, 393-399`)**: in the paper's two-server
setting (`m = 2`: `0` = Client, `1` = Server 1, `2` = Server 2), for EVERY static coalition
`I : Finset (Fin 3)` that does NOT contain both servers simultaneously
(`hNoCollude : ¬((1 : Fin 3) ∈ I ∧ (2 : Fin 3) ∈ I)` — covering `{1}`, `{2}`, `{0}`, `{0, 1}`,
and `{0, 2}`), Algorithm 1 delivers the exact `(y, δ, θ)` estimates to the client with perfect
passive security. -/
theorem theorem_twoServer_threeEstimates_passive_security {p n k : ℕ} [NeZero p]
    (cHalf theta0 delta0 : ZMod p)
    (invCirc : Circuit (arithSignature (ZMod p)) 1 1)
    (normYCirc : Circuit (arithSignature (ZMod p)) k k)
    (normDeltaCirc : Circuit (arithSignature (ZMod p)) k k)
    (normThetaCirc : Circuit (arithSignature (ZMod p)) n n)
    (T : ℕ) {I : Finset (Fin 3)}
    (hNoCollude : ¬((1 : Fin 3) ∈ I ∧ (2 : Fin 3) ∈ I))
    (v : Fin n → Fin k → ZMod p) :
    (∀ res ∈ ((additiveShareSetup p 2 (n * k) (packMatrix v)).bind
        ((twoServerThreeEstimatesProtocol p cHalf theta0 delta0
          invCirc normYCirc normDeltaCirc normThetaCirc T).evalWith
          (beaverTripleWorld p 2))).support,
      unpackState (res.2 0) =
        threeEstimatesRun cHalf theta0 delta0
          (fun a => invCirc.eval (arithInterpretation (ZMod p)) (fun _ => a) 0)
          (normYCirc.eval (arithInterpretation (ZMod p)))
          (normDeltaCirc.eval (arithInterpretation (ZMod p)))
          (normThetaCirc.eval (arithInterpretation (ZMod p))) T v) ∧
    ∃ j₀ : Fin 2, j₀.succ ∉ I ∧
      ProbComp.eval (idealJoint
          (Functionality.ofDeterministic (fun _ : Fin 3 → Unit =>
            Fin.cases
              (packState (threeEstimatesRun cHalf theta0 delta0
                (fun a => invCirc.eval (arithInterpretation (ZMod p)) (fun _ => a) 0)
                (normYCirc.eval (arithInterpretation (ZMod p)))
                (normDeltaCirc.eval (arithInterpretation (ZMod p)))
                (normThetaCirc.eval (arithInterpretation (ZMod p))) T v))
              (fun _ => ())))
          I
          (arithCircuitBeaverSetupSim p 2
            (threeEstimatesCircuit cHalf theta0 delta0 invCirc
              normYCirc normDeltaCirc normThetaCirc T) I j₀)
          (fun _ => ())) =
        (additiveShareSetup p 2 (n * k) (packMatrix v)).bind
          ((twoServerThreeEstimatesProtocol p cHalf theta0 delta0
            invCirc normYCirc normDeltaCirc normThetaCirc T).realJoint
            (beaverTripleWorld p 2) I) := by
  refine ⟨client_output_threeEstimatesBeaverProtocol cHalf theta0 delta0
    invCirc normYCirc normDeltaCirc normThetaCirc T v, ?_⟩
  by_cases h1 : (1 : Fin 3) ∈ I
  · have h2 : (2 : Fin 3) ∉ I := fun h2 => hNoCollude ⟨h1, h2⟩
    refine ⟨(1 : Fin 2), h2, ?_⟩
    exact theorem_threeEstimates_passive_security cHalf theta0 delta0
      invCirc normYCirc normDeltaCirc normThetaCirc T (j₀ := (1 : Fin 2)) h2 v
  · refine ⟨(0 : Fin 2), h1, ?_⟩
    exact theorem_threeEstimates_passive_security cHalf theta0 delta0
      invCirc normYCirc normDeltaCirc normThetaCirc T (j₀ := (0 : Fin 2)) h1 v

/-- **One-step Section 2 fidelity of Algorithm 1 in MPC**: for any odd modulus `p > 1`, ternary
source answers `v^{ij} ∈ {-1, 0, 1}`, and `cHalf = halfZMod p`, the client's recovered truth value
after 1 iteration of `threeEstimatesBeaverProtocol` equals the exact Section 2 filtered-sum
3-Estimates equation (`main.tex:166-171`). -/
theorem client_output_threeEstimates_oneStep_eq_sec2 {p m n k : ℕ}
    [NeZero p] [NeZero m] (hp1 : 1 < p) (hp : Odd p) (theta0 delta0 : ZMod p)
    (invCirc : Circuit (arithSignature (ZMod p)) 1 1)
    (normYCirc : Circuit (arithSignature (ZMod p)) k k)
    (normDeltaCirc : Circuit (arithSignature (ZMod p)) k k)
    (normThetaCirc : Circuit (arithSignature (ZMod p)) n n)
    (v : Fin n → Fin k → ZMod p) (hv : ∀ i j, IsTernary (v i j)) :
    ∀ res ∈ ((additiveShareSetup p m (n * k) (packMatrix v)).bind
        ((threeEstimatesBeaverProtocol p m (halfZMod p) theta0 delta0
          invCirc normYCirc normDeltaCirc normThetaCirc 1).evalWith
          (beaverTripleWorld p m))).support,
      (unpackState (res.2 0)).truth =
        normYCirc.eval (arithInterpretation (ZMod p)) (fun j =>
          threeEstimatesTruthNum v (fun _ => delta0) (fun _ => theta0) j *
            invCirc.eval (arithInterpretation (ZMod p))
              (fun _ => respondingSourcesCount v j) 0) := by
  intro res hres
  have hrun := client_output_threeEstimatesBeaverProtocol (halfZMod p) theta0 delta0
    invCirc normYCirc normDeltaCirc normThetaCirc 1 v res hres
  rw [hrun]
  let _ : Fact (1 < p) := ⟨hp1⟩
  exact threeEstimatesStep_truth_eq_sec2 (two_mul_halfZMod hp)
    (fun a => invCirc.eval (arithInterpretation (ZMod p)) (fun _ => a) 0)
    (normYCirc.eval (arithInterpretation (ZMod p)))
    (normDeltaCirc.eval (arithInterpretation (ZMod p)))
    (normThetaCirc.eval (arithInterpretation (ZMod p)))
    v hv ⟨fun _ => 0, fun _ => delta0, fun _ => theta0⟩

/-- Two-server specialization of `client_output_threeEstimates_oneStep_eq_sec2`. -/
theorem client_output_twoServer_threeEstimates_oneStep_eq_sec2 {p n k : ℕ}
    [NeZero p] (hp1 : 1 < p) (hp : Odd p) (theta0 delta0 : ZMod p)
    (invCirc : Circuit (arithSignature (ZMod p)) 1 1)
    (normYCirc : Circuit (arithSignature (ZMod p)) k k)
    (normDeltaCirc : Circuit (arithSignature (ZMod p)) k k)
    (normThetaCirc : Circuit (arithSignature (ZMod p)) n n)
    (v : Fin n → Fin k → ZMod p) (hv : ∀ i j, IsTernary (v i j)) :
    ∀ res ∈ ((additiveShareSetup p 2 (n * k) (packMatrix v)).bind
        ((twoServerThreeEstimatesProtocol p (halfZMod p) theta0 delta0
          invCirc normYCirc normDeltaCirc normThetaCirc 1).evalWith
          (beaverTripleWorld p 2))).support,
      (unpackState (res.2 0)).truth =
        normYCirc.eval (arithInterpretation (ZMod p)) (fun j =>
          threeEstimatesTruthNum v (fun _ => delta0) (fun _ => theta0) j *
            invCirc.eval (arithInterpretation (ZMod p))
              (fun _ => respondingSourcesCount v j) 0) :=
  client_output_threeEstimates_oneStep_eq_sec2 hp1 hp theta0 delta0
    invCirc normYCirc normDeltaCirc normThetaCirc v hv

/-! ### Section 4.2 Cosine sign-free reciprocal in MPC (`main.tex:430-436`) -/

/-- `(m + 1)`-party Beaver-triple MPC protocol for the Section 4.2 sign-free Cosine reciprocal
`x ↦ x · Π_inv(x²)` (`main.tex:430-436`). -/
@[expose] noncomputable def cosineSignFreeInvBeaverProtocol (p m : ℕ) [NeZero m]
    (invCirc : Circuit (arithSignature (ZMod p)) 1 1) :=
  arithCircuitBeaverProtocol p m (cosineSignFreeInvCirc invCirc)

/-- **Correctness and passive security of the Section 4.2 sign-free Cosine reciprocal protocol**:
the client recovers `x * inv(x²)` with exact passive security against every coalition missing at
least one server. -/
theorem cosineSignFreeInvBeaverProtocol_correct_and_secure {p m : ℕ} [NeZero p] [NeZero m]
    (invCirc : Circuit (arithSignature (ZMod p)) 1 1)
    {I : Finset (Fin (m + 1))} {j₀ : Fin m} (hj₀ : j₀.succ ∉ I) (x : ZMod p) :
    (∀ res ∈ ((additiveShareSetup p m 1 (fun _ => x)).bind
        ((cosineSignFreeInvBeaverProtocol p m invCirc).evalWith
          (beaverTripleWorld p m))).support,
      res.2 0 0 = x * invCirc.eval (arithInterpretation (ZMod p)) (fun _ => x ^ 2) 0) ∧
    ProbComp.eval (idealJoint
        (Functionality.ofDeterministic (fun _ : Fin (m + 1) → Unit =>
          clientCircuitOut p m (cosineSignFreeInvCirc invCirc) (fun _ => x)))
        I (arithCircuitBeaverSetupSim p m (cosineSignFreeInvCirc invCirc) I j₀) (fun _ => ())) =
      (additiveShareSetup p m 1 (fun _ => x)).bind
        ((cosineSignFreeInvBeaverProtocol p m invCirc).realJoint
          (beaverTripleWorld p m) I) := by
  refine ⟨fun res hres => ?_,
    perfectPassiveSecure_arithCircuitBeaver (cosineSignFreeInvCirc invCirc) hj₀ (fun _ => x)⟩
  have h := client_output_arithCircuitBeaverProtocol
    (cosineSignFreeInvCirc invCirc) (fun _ => x) res hres
  simpa [eval_cosineSignFreeInvCirc] using congrFun h 0

/-! ### Unconditional non-degenerate joint witnesses -/

/-- Concrete `3 × 2` ternary answer matrix over `ZMod p` containing all three distinct ternary
values `{-1, 0, 1}` across disagreeing sources and queries. -/
@[expose] def sampleTernaryViews (p : ℕ) : Fin 3 → Fin 2 → ZMod p :=
  ![![1, -1], ![0, 1], ![-1, 0]]

private theorem isTernary_sampleTernaryViews (p : ℕ) (i : Fin 3) (j : Fin 2) :
    IsTernary (sampleTernaryViews p i j) := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact isTernary_toRing .one
    | exact isTernary_toRing .zero
    | exact isTernary_toRing .negOne

/-- **Unconditional non-degenerate joint witness over odd prime `p = 101`, `m = 2` servers,
`n = 3` sources, `k = 2` queries, `T = 2` iterations**: simultaneously instantiates Lemma 1
(`condEqBeaverProtocol`, `condAddBeaverProtocol`), Algorithm 1 (`twoServerThreeEstimatesProtocol`
with `newtonInvCirc` and `paperLinearNormCirc 101`), Section 2 filtered-sum fidelity, and
Theorem 1 passive security on all five non-colluding coalitions `{1}`, `{2}`, `{0}`, `{0, 1}`,
`{0, 2}`. -/
theorem witness_threeEstimates_odd_prime :
    let v := sampleTernaryViews 101
    let invCirc := newtonInvCirc (R := ZMod 101) 1 2
    let normY := paperLinearNormCirc 101 2
    let normDelta := paperLinearNormCirc 101 2
    let normTheta := paperLinearNormCirc 101 3
    (∀ i j, IsTernary (v i j)) ∧
    v 0 0 = 1 ∧ v 1 0 = 0 ∧ v 2 0 = -1 ∧
    (∀ κ : TernaryKey,
      PerfectSemiHonestPrivateProper
        (condEqBeaverProtocol 101 2 (halfZMod 101) κ)
        (beaverTripleWorld 101 2)
        (condEqFunctionality 101 2 (halfZMod 101) κ)
        (fun I => composeSim (condEqHybridProtocol 101 2 (halfZMod 101) κ)
          (condEqHybridSim 101 2 2 κ I) (beaverMulSubSim 101 2))) ∧
    (∀ κ : TernaryKey,
      PerfectSemiHonestPrivateProper
        (condAddBeaverProtocol 101 2 3 (halfZMod 101) κ)
        (beaverTripleWorld 101 2)
        (condAddFunctionality 101 2 3 (halfZMod 101) κ)
        (fun I => composeSim (condAddHybridProtocol 101 2 3 (halfZMod 101) κ)
          (condAddHybridSim 101 2 2 (halfZMod 101) κ I) (beaverMulSubSim 101 2))) ∧
    (∀ res ∈ ((additiveShareSetup 101 2 (3 * 2) (packMatrix v)).bind
        ((twoServerThreeEstimatesProtocol 101 (halfZMod 101) 40 10
          invCirc normY normDelta normTheta 1).evalWith
          (beaverTripleWorld 101 2))).support,
      (unpackState (res.2 0)).truth =
        normY.eval (arithInterpretation (ZMod 101)) (fun j =>
          threeEstimatesTruthNum v (fun _ => 10) (fun _ => 40) j *
            invCirc.eval (arithInterpretation (ZMod 101))
              (fun _ => respondingSourcesCount v j) 0)) ∧
    (∀ I : Finset (Fin 3), I ∈ ([{1}, {2}, {0}, {0, 1}, {0, 2}] : List (Finset (Fin 3))) →
      (∀ res ∈ ((additiveShareSetup 101 2 (3 * 2) (packMatrix v)).bind
          ((twoServerThreeEstimatesProtocol 101 (halfZMod 101) 40 10
            invCirc normY normDelta normTheta 2).evalWith
            (beaverTripleWorld 101 2))).support,
        unpackState (res.2 0) =
          threeEstimatesRun (halfZMod 101) 40 10
            (fun a => invCirc.eval (arithInterpretation (ZMod 101)) (fun _ => a) 0)
            (normY.eval (arithInterpretation (ZMod 101)))
            (normDelta.eval (arithInterpretation (ZMod 101)))
            (normTheta.eval (arithInterpretation (ZMod 101))) 2 v) ∧
      ∃ j₀ : Fin 2, j₀.succ ∉ I ∧
        ProbComp.eval (idealJoint
            (Functionality.ofDeterministic (fun _ : Fin 3 → Unit =>
              Fin.cases
                (packState (threeEstimatesRun (halfZMod 101) 40 10
                  (fun a => invCirc.eval (arithInterpretation (ZMod 101)) (fun _ => a) 0)
                  (normY.eval (arithInterpretation (ZMod 101)))
                  (normDelta.eval (arithInterpretation (ZMod 101)))
                  (normTheta.eval (arithInterpretation (ZMod 101))) 2 v))
                (fun _ => ())))
            I
            (arithCircuitBeaverSetupSim 101 2
              (threeEstimatesCircuit (halfZMod 101) 40 10 invCirc
                normY normDelta normTheta 2) I j₀)
            (fun _ => ())) =
          (additiveShareSetup 101 2 (3 * 2) (packMatrix v)).bind
            ((twoServerThreeEstimatesProtocol 101 (halfZMod 101) 40 10
              invCirc normY normDelta normTheta 2).realJoint
              (beaverTripleWorld 101 2) I)) := by
  have hodd : Odd 101 := ⟨50, by omega⟩
  refine ⟨isTernary_sampleTernaryViews 101, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro κ
    exact perfectSemiHonestPrivateProper_condEqBeaver (p := 101) (m := 2) hodd κ
  · intro κ
    exact perfectSemiHonestPrivateProper_condAddBeaver (p := 101) (m := 2) (k := 2)
      (halfZMod 101) κ
  · have hp1 : 1 < 101 := by decide
    exact client_output_twoServer_threeEstimates_oneStep_eq_sec2 hp1 hodd 40 10
      (newtonInvCirc (R := ZMod 101) 1 2)
      (paperLinearNormCirc 101 2) (paperLinearNormCirc 101 2) (paperLinearNormCirc 101 3)
      (sampleTernaryViews 101) (isTernary_sampleTernaryViews 101)
  · intro I hI
    have hnc : ¬((1 : Fin 3) ∈ I ∧ (2 : Fin 3) ∈ I) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hI
      rcases hI with rfl | rfl | rfl | rfl | rfl <;> decide
    exact theorem_twoServer_threeEstimates_passive_security (halfZMod 101) 40 10
      (newtonInvCirc (R := ZMod 101) 1 2)
      (paperLinearNormCirc 101 2) (paperLinearNormCirc 101 2) (paperLinearNormCirc 101 3)
      2 hnc (sampleTernaryViews 101)

/-- **Unconditional non-degenerate joint witness over the power-of-two ring `ZMod 256` (`2^8`,
matching `main.tex:183`)**: simultaneously witnesses Lemma 1 (`condAddBeaverProtocol`
`PerfectSemiHonestPrivateProper` and `condEqBeaverProtocol` view independence) and Theorem 1
(`twoServerThreeEstimatesProtocol` exact correctness and passive security on all five
non-colluding coalitions) over a non-field ring where `2` is not invertible. -/
theorem witness_threeEstimates_powerOfTwo_ring :
    let p : ℕ := 256
    let v := sampleTernaryViews p
    let invCirc := newtonInvCirc (R := ZMod p) 1 1
    let normY := affineVecCirc (R := ZMod p) 2 1 0
    let normDelta := affineVecCirc (R := ZMod p) 2 1 0
    let normTheta := affineVecCirc (R := ZMod p) 3 1 0
    (∀ (κ : TernaryKey) (z₁ z₂ : Fin 2 → ZMod p), z₁ 0 = z₂ 0 →
      ((condEqBeaverProtocol p 2 1 κ).evalWith (beaverTripleWorld p 2) z₁).map
          (fun r => ({(0 : Fin 2)} : Finset (Fin 2)).restrict r.1) =
        ((condEqBeaverProtocol p 2 1 κ).evalWith (beaverTripleWorld p 2) z₂).map
          (fun r => ({(0 : Fin 2)} : Finset (Fin 2)).restrict r.1)) ∧
    (∀ κ : TernaryKey,
      PerfectSemiHonestPrivateProper
        (condAddBeaverProtocol p 2 3 1 κ)
        (beaverTripleWorld p 2)
        (condAddFunctionality p 2 3 1 κ)
        (fun I => composeSim (condAddHybridProtocol p 2 3 1 κ)
          (condAddHybridSim p 2 2 1 κ I) (beaverMulSubSim p 2))) ∧
    (∀ I : Finset (Fin 3), I ∈ ([{1}, {2}, {0}, {0, 1}, {0, 2}] : List (Finset (Fin 3))) →
      (∀ res ∈ ((additiveShareSetup p 2 (3 * 2) (packMatrix v)).bind
          ((twoServerThreeEstimatesProtocol p 1 40 10
            invCirc normY normDelta normTheta 1).evalWith
            (beaverTripleWorld p 2))).support,
        unpackState (res.2 0) =
          threeEstimatesRun 1 40 10
            (fun a => invCirc.eval (arithInterpretation (ZMod p)) (fun _ => a) 0)
            (normY.eval (arithInterpretation (ZMod p)))
            (normDelta.eval (arithInterpretation (ZMod p)))
            (normTheta.eval (arithInterpretation (ZMod p))) 1 v) ∧
      ∃ j₀ : Fin 2, j₀.succ ∉ I ∧
        ProbComp.eval (idealJoint
            (Functionality.ofDeterministic (fun _ : Fin 3 → Unit =>
              Fin.cases
                (packState (threeEstimatesRun 1 40 10
                  (fun a => invCirc.eval (arithInterpretation (ZMod p)) (fun _ => a) 0)
                  (normY.eval (arithInterpretation (ZMod p)))
                  (normDelta.eval (arithInterpretation (ZMod p)))
                  (normTheta.eval (arithInterpretation (ZMod p))) 1 v))
                (fun _ => ())))
            I
            (arithCircuitBeaverSetupSim p 2
              (threeEstimatesCircuit 1 40 10 invCirc
                normY normDelta normTheta 1) I j₀)
            (fun _ => ())) =
          (additiveShareSetup p 2 (3 * 2) (packMatrix v)).bind
            ((twoServerThreeEstimatesProtocol p 1 40 10
              invCirc normY normDelta normTheta 1).realJoint
              (beaverTripleWorld p 2) I)) := by
  refine ⟨?_, fun κ =>
      perfectSemiHonestPrivateProper_condAddBeaver (p := 256) (m := 2) (k := 2) 1 κ, ?_⟩
  · intro κ z₁ z₂ hz
    refine viewDist_condEqBeaverProtocol_eq (p := 256) (m := 2) 1 κ (by decide) ?_
    ext ⟨i, hi⟩
    simp only [Finset.mem_singleton] at hi
    subst hi
    exact hz
  · intro I hI
    have hnc : ¬((1 : Fin 3) ∈ I ∧ (2 : Fin 3) ∈ I) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hI
      rcases hI with rfl | rfl | rfl | rfl | rfl <;> decide
    exact theorem_twoServer_threeEstimates_passive_security (1 : ZMod 256) 40 10
      (newtonInvCirc (R := ZMod 256) 1 1)
      (affineVecCirc (R := ZMod 256) 2 1 0)
      (affineVecCirc (R := ZMod 256) 2 1 0)
      (affineVecCirc (R := ZMod 256) 3 1 0)
      1 hnc (sampleTernaryViews 256)

end Papers.arxiv_2305_14727
