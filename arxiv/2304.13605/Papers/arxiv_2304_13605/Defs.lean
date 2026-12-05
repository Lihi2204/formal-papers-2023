module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Gaillard, Gorav Jindal, "On the Order
   of Power Series and the Sum of Square Roots Problem", arXiv:2304.13605,
   https://arxiv.org/abs/2304.13605. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.RingTheory.PowerSeries.Order
public import TauCeti.RingTheory.Derivation.Wronskian.Basic

import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Core Definitions for "On the Order of Power Series and the Sum of Square Roots Problem"

This module collects the foundational definitions and decision/promise problems from
Louis Gaillard and Gorav Jindal, *On the Order of Power Series and the Sum of Square Roots
Problem* (`arXiv:2304.13605`):

- Maximal order `maxOrder` ($\mathcal{O}(\mathcal{F})$) and `maxOrderFamily`
  ($\mathcal{O}(f_1, \dots, f_n)$) of finite-dimensional subspaces of formal power series
  (`arxiv.tex:179-182`).
- Formal power series Wronskian `psWronskian` (`arxiv.tex:184-185`) via
  `TauCeti.RingTheory.Derivation.Wronskian.Basic` (`Derivation.wronskian`), and Vandermonde
  determinant `vandermondeDet` (`arxiv.tex:266-268`) via `Mathlib.LinearAlgebra.Vandermonde`.
- Formal power series constructions `expPoly`, `coshPoly`, `sinhPoly`, `cosPoly`, `sinPoly`,
  `rationalRealPow`, and `logPoly` for Section 3 and Section 5.
- Integer straight-line programs (`SLPOp`, `IntSLP`, `IntSLP.IsValid`, `IntSLP.eval`,
  `IntSLP.evalMod`) and the complexity problems `SSR` (`pb:SSR`), `PosSLP` (`pb:posslp`),
  `SSReq` (`pb:SSReq`), `SSRSLP` (`pb:SSRSLP`), `OneDimSSRSLP` (`pb:1dimSSR`),
  `PerfectSquareSLP` (`pb:perfect_square`), and `LogForm` (`pb:log_form`).
- Randomized polynomial-time Turing reductions to promise oracles
  (`PromiseBPPWithPromiseOracle`), generalizing `Cslib.Complexity.RPWithPromiseOracle` and
  `Cslib.Complexity.PromiseProblem.PolyTimeTuringReducible`.
- Prime density function `nonSquarePrimeDensity` ($d_a(x)$, `arxiv.tex:424-425`).
-/

public section

namespace Papers.arxiv_2304_13605

open PowerSeries Polynomial
open scoped BigOperators

/-! ### Section 1 & 2: Power Series Orders and Wronskians -/

/-- The maximal order $\mathcal{O}(\mathcal{F}) = \sup\{\mathrm{ord}(f) \mid
f \in \mathcal{F} \setminus \{0\}\} \in \mathbb{N} \cup \{\infty\}$ of a subspace
$\mathcal{F} \subseteq K\llbracket X \rrbracket$ (`arxiv.tex:179-182`). -/
noncomputable def maxOrder {K : Type*} [CommSemiring K] (F : Submodule K K⟦X⟧) : ℕ∞ :=
  ⨆ (f : K⟦X⟧) (_ : f ∈ F) (_ : f ≠ 0), f.order

/-- The maximal order $\mathcal{O}(f_1, \dots, f_n) = \mathcal{O}(\mathrm{span}(f_1, \dots,
f_n))$ of a finite family of formal power series (`arxiv.tex:181-182`). -/
noncomputable def maxOrderFamily {K : Type*} [CommSemiring K] {n : ℕ}
    (f : Fin n → K⟦X⟧) : ℕ∞ :=
  maxOrder (Submodule.span K (Set.range f))

/-- Any nonzero power series in `F` has order at most `maxOrder F`. -/
theorem order_le_maxOrder {K : Type*} [CommSemiring K] {F : Submodule K K⟦X⟧}
    {f : K⟦X⟧} (hf : f ∈ F) (hf0 : f ≠ 0) : f.order ≤ maxOrder F :=
  le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le hf0 le_rfl))

/-- `maxOrder F ≤ m` if and only if every nonzero power series in `F` has order at most `m`. -/
theorem maxOrder_le_iff {K : Type*} [CommSemiring K] {F : Submodule K K⟦X⟧} {m : ℕ∞} :
    maxOrder F ≤ m ↔ ∀ f ∈ F, f ≠ 0 → f.order ≤ m := by
  simp only [maxOrder, iSup_le_iff]

/-- The Wronskian determinant $W(f_1, \dots, f_n) = \det((f_j^{(i)})_{0 \le i, j < n})$
of a family of formal power series over `K` (`arxiv.tex:184-185`), defined as
`(PowerSeries.derivative).wronskian f`. -/
@[expose] noncomputable def psWronskian {K : Type*} [CommRing K] {n : ℕ}
    (f : Fin n → K⟦X⟧) : K⟦X⟧ :=
  (PowerSeries.derivative (R := K)).wronskian f

/-- Matrix characterization of `psWronskian`. -/
theorem psWronskian_eq_det {K : Type*} [CommRing K] {n : ℕ} (f : Fin n → K⟦X⟧) :
    psWronskian f =
      Matrix.det (Matrix.of fun i j : Fin n ↦
        (PowerSeries.derivative (R := K) : K⟦X⟧ → K⟦X⟧)^[i.val] (f j)) :=
  Derivation.wronskian_def _ f

/-- The Vandermonde determinant $V(d_1, \dots, d_n) = \det((d_j^{i-1})_{1 \le i, j \le n})
= \prod_{1 \le i < j \le n} (d_j - d_i)$ (`arxiv.tex:266-268`). -/
@[expose] noncomputable def vandermondeDet {K : Type*} [CommRing K] {n : ℕ} (d : Fin n → K) : K :=
  (Matrix.vandermonde d).det

/-- Product formula for the Vandermonde determinant. -/
theorem vandermondeDet_eq_prod {K : Type*} [CommRing K] {n : ℕ} (d : Fin n → K) :
    vandermondeDet d = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (d j - d i) :=
  Matrix.det_vandermonde d

/-- Transpose-matrix characterization matching $\det((d_j^{i-1})_{1 \le i, j \le n})$. -/
theorem vandermondeDet_eq_det_transpose {K : Type*} [CommRing K] {n : ℕ} (d : Fin n → K) :
    vandermondeDet d = Matrix.det (Matrix.of fun i j : Fin n ↦ d j ^ i.val) := by
  rw [vandermondeDet, ← Matrix.det_transpose]
  rfl

/-! ### Section 3 & 5: Formal Power Series for Elementary Functions of Polynomials -/

/-- The formal power series $\exp(f(x)) \in \mathbb{C}\llbracket X \rrbracket$ for a complex
polynomial $f \in \mathbb{C}[X]$, defined by $\exp(f(0)) \cdot \exp(f(x) - f(0))$. -/
@[expose] noncomputable def expPoly (f : ℂ[X]) : ℂ⟦X⟧ :=
  PowerSeries.C (Complex.exp (f.eval 0)) *
    (PowerSeries.exp ℂ).subst ((f : ℂ⟦X⟧) - PowerSeries.C (f.eval 0))

/-- The formal power series $\cosh(f(x)) = \frac{1}{2}(\exp(f(x)) + \exp(-f(x)))$
for $f \in \mathbb{C}[X]$. -/
@[expose] noncomputable def coshPoly (f : ℂ[X]) : ℂ⟦X⟧ :=
  (1 / 2 : ℂ) • (expPoly f + expPoly (-f))

/-- The formal power series $\sinh(f(x)) = \frac{1}{2}(\exp(f(x)) - \exp(-f(x)))$
for $f \in \mathbb{C}[X]$. -/
@[expose] noncomputable def sinhPoly (f : ℂ[X]) : ℂ⟦X⟧ :=
  (1 / 2 : ℂ) • (expPoly f - expPoly (-f))

/-- The formal power series $\cos(f(x)) = \frac{1}{2}(\exp(i f(x)) + \exp(-i f(x)))$
for $f \in \mathbb{C}[X]$. -/
@[expose] noncomputable def cosPoly (f : ℂ[X]) : ℂ⟦X⟧ :=
  (1 / 2 : ℂ) • (expPoly (Polynomial.C Complex.I * f) + expPoly (Polynomial.C (-Complex.I) * f))

/-- The formal power series $\sin(f(x)) = \frac{1}{2i}(\exp(i f(x)) - \exp(-i f(x)))$
for $f \in \mathbb{C}[X]$. -/
@[expose] noncomputable def sinPoly (f : ℂ[X]) : ℂ⟦X⟧ :=
  (1 / (2 * Complex.I) : ℂ) •
    (expPoly (Polynomial.C Complex.I * f) - expPoly (Polynomial.C (-Complex.I) * f))

/-- Tag selecting one of the four functions $\varphi \in \{\cosh, \sinh, \cos, \sin\}$
in Corollary 1(ii) (`arxiv.tex:322`). -/
inductive TrigHypKind : Type where
  /-- Hyperbolic cosine $\cosh$. -/
  | cosh
  /-- Hyperbolic sine $\sinh$. -/
  | sinh
  /-- Cosine $\cos$. -/
  | cos
  /-- Sine $\sin$. -/
  | sin
  deriving DecidableEq, Repr

/-- Apply the selected trigonometric or hyperbolic function to a complex polynomial as a formal
power series. -/
@[expose] noncomputable def trigHypPoly : TrigHypKind → ℂ[X] → ℂ⟦X⟧
  | .cosh, f => coshPoly f
  | .sinh, f => sinhPoly f
  | .cos, f => cosPoly f
  | .sin, f => sinPoly f

/-- The formal power series $(p(x) / q(x))^{\alpha} \in \mathbb{C}\llbracket X \rrbracket$
for complex polynomials $p, q$ with $p(0), q(0) \neq 0$ and real exponent $\alpha \in \mathbb{R}$,
defined via `PowerSeries.binomialSeries`. -/
@[expose] noncomputable def rationalRealPow (p q : ℂ[X]) (α : ℝ) : ℂ⟦X⟧ :=
  PowerSeries.C ((p.eval 0 / q.eval 0) ^ (α : ℂ)) *
    (PowerSeries.binomialSeries ℂ (α : ℂ)).subst
      (PowerSeries.C (q.eval 0 / p.eval 0) * ((p : ℂ⟦X⟧) * (q : ℂ⟦X⟧)⁻¹) - 1)

/-- The formal power series $\log(f(x)) \in \mathbb{R}\llbracket X \rrbracket$ for a real
polynomial $f \in \mathbb{R}[X]$ with $f(0) > 0$, defined as
$\log(f(0)) + \log_{\mathrm{of}}(f(0)^{-1} f(x))$. -/
@[expose] noncomputable def logPoly (f : ℝ[X]) : ℝ⟦X⟧ :=
  PowerSeries.C (Real.log (f.eval 0)) +
    PowerSeries.logOf (PowerSeries.C (f.eval 0)⁻¹ * (f : ℝ⟦X⟧))

/-! ### Section 1 & 4: Straight-Line Programs and Complexity Problems -/

/-- Binary arithmetic operations $\{+, -, *\}$ allowed in an integer straight-line program
(`arxiv.tex:131`). -/
inductive SLPOp : Type where
  /-- Integer addition. -/
  | add
  /-- Integer subtraction. -/
  | sub
  /-- Integer multiplication. -/
  | mul
  deriving DecidableEq, Repr

/-- Evaluate an `SLPOp` on integers. -/
@[expose] def SLPOp.evalInt : SLPOp → ℤ → ℤ → ℤ
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y

/-- Evaluate an `SLPOp` modulo `m : ℕ` on residues in `{0, ..., m - 1}`. -/
@[expose] def SLPOp.evalMod (m : ℕ) : SLPOp → ℕ → ℕ → ℕ
  | .add, x, y => (x + y) % m
  | .sub, x, y => (x + (m - y % m)) % m
  | .mul, x, y => (x * y) % m

/-- A single instruction of an integer straight-line program: operation `op` applied to
previously computed registers `lhs` and `rhs`. -/
@[ext] structure SLPInstr : Type where
  /-- The binary arithmetic operation. -/
  op : SLPOp
  /-- Left operand register index. -/
  lhs : ℕ
  /-- Right operand register index. -/
  rhs : ℕ
  deriving DecidableEq, Repr

/-- An integer straight-line program (SLP) `P = (b_0, b_1, ..., b_ℓ)` with `b_0 = 1` and
instruction list `steps` of length `ℓ` (`arxiv.tex:130-132`). -/
@[ext] structure IntSLP : Type where
  /-- The sequence of `ℓ` instructions producing `b_1, ..., b_ℓ` from `b_0 = 1`. -/
  steps : List SLPInstr
  deriving DecidableEq, Repr

/-- The size (length) `ℓ` of an integer straight-line program. -/
@[expose] def IntSLP.size (P : IntSLP) : ℕ := P.steps.length

/-- Syntactic validity of an SLP: step `i` (producing `b_{i+1}`) only references registers
`lhs, rhs ≤ i` (i.e. indices `< i + 1`). -/
@[expose] def IntSLP.IsValid (P : IntSLP) : Prop :=
  ∀ (i : ℕ) (h : i < P.steps.length), P.steps[i].lhs ≤ i ∧ P.steps[i].rhs ≤ i

/-- Compute the register table `[b_0, b_1, ..., b_ℓ]` of an integer SLP starting from `b_0 = 1`. -/
@[expose] def IntSLP.evalTable (P : IntSLP) : List ℤ :=
  P.steps.foldl (fun regs instr =>
    regs ++ [instr.op.evalInt (regs.getD instr.lhs 0) (regs.getD instr.rhs 0)]) [1]

/-- The integer `b_ℓ` computed by an integer straight-line program `P`. -/
@[expose] def IntSLP.eval (P : IntSLP) : ℤ :=
  (P.evalTable).getLast (by
    unfold evalTable
    suffices ∀ (l : List SLPInstr) (acc : List ℤ), acc ≠ [] →
        l.foldl (fun regs instr =>
          regs ++ [instr.op.evalInt (regs.getD instr.lhs 0) (regs.getD instr.rhs 0)]) acc ≠ [] from
      this P.steps [1] (by simp)
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons _ _ ih => intro acc _; exact ih _ (by simp))

/-- Compute the register table `[b_0 mod m, ..., b_ℓ mod m]` of an SLP modulo `m`. -/
@[expose] def IntSLP.evalModTable (P : IntSLP) (m : ℕ) : List ℕ :=
  P.steps.foldl (fun regs instr =>
    regs ++ [instr.op.evalMod m (regs.getD instr.lhs 0) (regs.getD instr.rhs 0)]) [1 % m]

/-- Evaluate an integer straight-line program `P` modulo a natural number `m`. -/
@[expose] def IntSLP.evalMod (P : IntSLP) (m : ℕ) : ℕ :=
  (P.evalModTable m).getLast (by
    unfold evalModTable
    suffices ∀ (l : List SLPInstr) (acc : List ℕ), acc ≠ [] →
        l.foldl (fun regs instr =>
          regs ++ [instr.op.evalMod m (regs.getD instr.lhs 0) (regs.getD instr.rhs 0)]) acc ≠ []
      from this P.steps [1 % m] (by simp)
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons _ _ ih => intro acc _; exact ih _ (by simp))

/-- An instance of the Sum of Square Roots problem (`pb:SSR`, `pb:SSReq`): a list of pairs
`(a_i, δ_i)` where `a_i : ℕ` and `δ_i : Bool` (`false ↦ 1`, `true ↦ -1`). -/
@[ext] structure SSRInstance : Type where
  /-- List of `(radicand, signIsNeg)` terms. -/
  terms : List (ℕ × Bool)
  deriving DecidableEq, Repr

/-- Convert a Boolean sign flag (`false ↦ 1`, `true ↦ -1`) to a real sign in `{-1, 1}`. -/
@[expose] def signReal (neg : Bool) : ℝ := if neg then -1 else 1

/-- The signed sum of square roots $\sum_i \delta_i \sqrt{a_i}$ of an `SSRInstance`. -/
noncomputable def SSRInstance.sum (inst : SSRInstance) : ℝ :=
  (inst.terms.map fun t => signReal t.2 * Real.sqrt (t.1 : ℝ)).sum

/-- Problem 1 (`pb:SSR`, `arxiv.tex:127-128`): decide whether $\sum_i \delta_i \sqrt{a_i} > 0$
for positive integers $a_i$ and signs $\delta_i \in \{-1, 1\}$. -/
def SSR : Cslib.Complexity.PromiseProblem SSRInstance where
  yes := {inst | (∀ t ∈ inst.terms, 0 < t.1) ∧ 0 < inst.sum}
  no := {inst | (∀ t ∈ inst.terms, 0 < t.1) ∧ inst.sum ≤ 0}
  disjoint := Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2.2 h1.2

/-- Problem 2 (`pb:posslp`, `arxiv.tex:132-133`): decide whether a valid integer SLP computes
a positive integer. -/
def PosSLP : Cslib.Complexity.PromiseProblem IntSLP where
  yes := {P | P.IsValid ∧ 0 < P.eval}
  no := {P | P.IsValid ∧ P.eval ≤ 0}
  disjoint := Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2.2 h1.2

/-- Problem 3 (`pb:SSReq`, `arxiv.tex:143-145`): decide whether $\sum_i \delta_i \sqrt{a_i} = 0$
for positive integers $a_i$ and signs $\delta_i \in \{-1, 1\}$. -/
def SSReq : Cslib.Complexity.PromiseProblem SSRInstance where
  yes := {inst | (∀ t ∈ inst.terms, 0 < t.1) ∧ inst.sum = 0}
  no := {inst | (∀ t ∈ inst.terms, 0 < t.1) ∧ inst.sum ≠ 0}
  disjoint := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2

/-- An instance of $\mathrm{SSR}_{\mathrm{SLP}}$ (`pb:SSRSLP`, `pb:1dimSSR`):
a list of pairs `(P_i, δ_i)` where `P_i` is an integer SLP and `δ_i : Bool` encodes a sign
in `{-1, 1}`. -/
@[ext] structure SSRSLPInstance : Type where
  /-- List of `(SLP, signIsNeg)` terms. -/
  terms : List (IntSLP × Bool)
  deriving DecidableEq, Repr

/-- Every SLP in an `SSRSLPInstance` is syntactically valid and evaluates to a positive integer. -/
@[expose] def SSRSLPInstance.AllPositive (inst : SSRSLPInstance) : Prop :=
  ∀ t ∈ inst.terms, t.1.IsValid ∧ 0 < t.1.eval

/-- The signed sum of square roots $\sum_i \delta_i \sqrt{a_i}$ where $a_i$ is computed by
the SLP `P_i`. -/
@[expose] noncomputable def SSRSLPInstance.sum (inst : SSRSLPInstance) : ℝ :=
  (inst.terms.map fun t => signReal t.2 * Real.sqrt (t.1.eval : ℝ)).sum

/-- The $\mathbb{Q}$-linear span of the square roots $\sqrt{a_i}$ of an `SSRSLPInstance`. -/
@[expose] noncomputable def SSRSLPInstance.sqrtSpan (inst : SSRSLPInstance) : Submodule ℚ ℝ :=
  Submodule.span ℚ ((fun t : IntSLP × Bool => Real.sqrt (t.1.eval : ℝ)) '' {t | t ∈ inst.terms})

/-- Problem 6 (`pb:SSRSLP`, `arxiv.tex:221-224`): given SLPs computing positive integers
$a_1, \dots, a_n$ and signs $\delta_i \in \{-1, 1\}$, decide whether
$\sum_{i=1}^n \delta_i \sqrt{a_i} = 0$. -/
@[expose] def SSRSLP : Cslib.Complexity.PromiseProblem SSRSLPInstance where
  yes := {inst | inst.AllPositive ∧ inst.sum = 0}
  no := {inst | inst.AllPositive ∧ inst.sum ≠ 0}
  disjoint := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2

/-- Problem 7 (`pb:1dimSSR`, `arxiv.tex:227-228`): one-dimensional variant of `SSRSLP` with
the promise that $\dim_{\mathbb{Q}}(\mathrm{span}_{\mathbb{Q}}(\sqrt{a_1}, \dots,
\sqrt{a_n})) = 1$. -/
@[expose] def OneDimSSRSLP : Cslib.Complexity.PromiseProblem SSRSLPInstance where
  yes := {inst | inst.AllPositive ∧ Module.finrank ℚ inst.sqrtSpan = 1 ∧ inst.sum = 0}
  no := {inst | inst.AllPositive ∧ Module.finrank ℚ inst.sqrtSpan = 1 ∧ inst.sum ≠ 0}
  disjoint := Set.disjoint_left.mpr fun _ h1 h2 => h2.2.2 h1.2.2

/-- Problem 8 (`pb:perfect_square`, `arxiv.tex:410-413`): given a valid SLP computing a positive
integer `a`, decide whether `a` is a perfect square. -/
@[expose] def PerfectSquareSLP : Cslib.Complexity.PromiseProblem IntSLP where
  yes := {P | P.IsValid ∧ 0 < P.eval ∧ IsSquare P.eval}
  no := {P | P.IsValid ∧ 0 < P.eval ∧ ¬IsSquare P.eval}
  disjoint := Set.disjoint_left.mpr fun _ h1 h2 => h2.2.2 h1.2.2

/-- Randomized polynomial-time Turing reducibility (bounded two-sided error $\le 1/3$) between
promise problems, directly generalizing `Cslib.Complexity.RPWithPromiseOracle` and
`Cslib.Complexity.PromiseProblem.PolyTimeTuringReducible`: a single strict polynomial-time
oracle program `V : α × List Bool → Bool`, using `p(|encA a|)` random bits, solves `X` with
bounded error against every oracle language solving `Q`. -/
@[expose] def PromiseBPPWithPromiseOracle {α β : Type} (Q : Cslib.Complexity.PromiseProblem β)
    (encQ : β ↪ List Bool) (encA : α ↪ List Bool) :
    Set (Cslib.Complexity.PromiseProblem α) :=
  {X | ∃ p : Polynomial ℕ,
    Cslib.Complexity.PolyTimeOracleProgram (Turing.MultiTapeTM.encPair encA
      Turing.MultiTapeTM.encBits) Turing.MultiTapeTM.encBool
      (fun A => Q.SolvedBy (fun b => @decide (encQ b ∈ A) (Classical.propDecidable _)))
      (fun V => X.SolvesWithBoundedError encA p V)}

/-- The density $d_a(x)$ of primes $p \le x$ not dividing $4a$ for which $a$ is not a square
modulo $p$ (`arxiv.tex:424-425`). -/
@[expose] noncomputable def nonSquarePrimeDensity (a : ℕ) (x : ℝ) : ℝ :=
  (((@Finset.filter ℕ (fun p => ¬(p ∣ 4 * a) ∧ ¬IsSquare (a : ZMod p))
      (Classical.decPred _) (Nat.primesLE ⌊x⌋₊)).card : ℕ) : ℝ) /
    ((Nat.primeCounting ⌊x⌋₊ : ℕ) : ℝ)

/-! ### Section 5: Sums of Logarithms Problem -/

/-- An instance of Problem 9 (`pb:log_form`, `arxiv.tex:461-462`): lists of integers
`(a_i, c_i)` with `a_i > 0`. -/
@[ext] structure LogFormInstance : Type where
  /-- List of `(argument, coefficient)` pairs `(a_i, c_i)`. -/
  terms : List (ℕ × ℤ)
  deriving DecidableEq, Repr

/-- The linear form in logarithms $\sum_i c_i \log(a_i)$. -/
noncomputable def LogFormInstance.sum (inst : LogFormInstance) : ℝ :=
  (inst.terms.map fun t => (t.2 : ℝ) * Real.log (t.1 : ℝ)).sum

/-- Problem 9 (`pb:log_form`, `arxiv.tex:461-462`): given lists `(a_i)` of positive integers and
`(c_i)` of integers, decide whether $\sum_i c_i \log(a_i) > 0$. -/
def LogForm : Cslib.Complexity.PromiseProblem LogFormInstance where
  yes := {inst | (∀ t ∈ inst.terms, 0 < t.1) ∧ 0 < inst.sum}
  no := {inst | (∀ t ∈ inst.terms, 0 < t.1) ∧ inst.sum ≤ 0}
  disjoint := Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2.2 h1.2

/-! ### Semantic API Lemmas -/

/-- Evaluating a family of monic polynomials of degrees `0, ..., n - 1` at `d` yields a matrix
whose determinant equals `vandermondeDet d`. -/
theorem vandermondeDet_eq_det_eval_monic {K : Type*} [CommRing K] {n : ℕ}
    (d : Fin n → K) (p : Fin n → K[X])
    (hdeg : ∀ j : Fin n, (p j).natDegree = j.val) (hmon : ∀ j : Fin n, (p j).Monic) :
    Matrix.det (Matrix.of fun i j : Fin n ↦ (p j).eval (d i)) = vandermondeDet d := by
  rw [vandermondeDet]
  exact (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde d p hdeg hmon).symm

/-- A ring homomorphism preserves `vandermondeDet`. -/
theorem map_vandermondeDet {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) {n : ℕ} (d : Fin n → K) :
    f (vandermondeDet d) = vandermondeDet (fun j ↦ f (d j)) := by
  have hmap : Matrix.vandermonde (fun j ↦ f (d j)) = f.mapMatrix (Matrix.vandermonde d) := by
    ext i j; simp [Matrix.vandermonde]
  rw [vandermondeDet, vandermondeDet, hmap, ← RingHom.map_det]

/-- Over an integral domain, `vandermondeDet d ≠ 0` iff `d` is injective. -/
theorem vandermondeDet_ne_zero_iff {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}
    {d : Fin n → K} : vandermondeDet d ≠ 0 ↔ Function.Injective d := by
  rw [vandermondeDet, Matrix.det_vandermonde_ne_zero_iff]

/-- The empty Vandermonde determinant is `1`. -/
@[simp] theorem vandermondeDet_zero {K : Type*} [CommRing K] (d : Fin 0 → K) :
    vandermondeDet d = 1 := by
  simp [vandermondeDet]

private lemma hasSubst_sub_eval_zero {K : Type*} [CommRing K] (f : K[X]) :
    PowerSeries.HasSubst ((f : K⟦X⟧) - PowerSeries.C (f.eval 0)) := by
  refine PowerSeries.HasSubst.of_constantCoeff_zero ?_
  change PowerSeries.constantCoeff ((f : K⟦X⟧) - PowerSeries.C (f.eval 0)) = 0
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, PowerSeries.coeff_zero_C,
    Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero, sub_self]

/-- Constant term of `expPoly f` is `Complex.exp (f.eval 0)`. -/
theorem constantCoeff_expPoly (f : ℂ[X]) :
    PowerSeries.constantCoeff (expPoly f) = Complex.exp (f.eval 0) := by
  rw [expPoly, map_mul, PowerSeries.constantCoeff_C]
  have hsub : PowerSeries.constantCoeff
      ((PowerSeries.exp ℂ).subst ((f : ℂ⟦X⟧) - PowerSeries.C (f.eval 0))) = 1 := by
    erw [PowerSeries.constantCoeff_subst (hasSubst_sub_eval_zero f)]
    have hfin : PowerSeries.coeff 0 (PowerSeries.exp ℂ) = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_exp]
    rw [finsum_eq_single _ 0]
    · simp [hfin]
    · intro d hd
      have hc : MvPowerSeries.constantCoeff ((f : ℂ⟦X⟧) - PowerSeries.C (f.eval 0)) = 0 := by
        change PowerSeries.constantCoeff ((f : ℂ⟦X⟧) - PowerSeries.C (f.eval 0)) = 0
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, PowerSeries.coeff_zero_C,
          Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero, sub_self]
      rw [map_pow, hc, zero_pow hd, smul_zero]
  rw [hsub, mul_one]

/-- `expPoly f` has order `0`. -/
theorem order_expPoly (f : ℂ[X]) : (expPoly f).order = 0 := by
  apply le_antisymm _ bot_le
  refine PowerSeries.order_le 0 ?_
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_expPoly]
  exact Complex.exp_ne_zero _

/-- First-order ODE satisfied by `expPoly f`: `(expPoly f)' = f' * expPoly f`. -/
theorem derivative_expPoly (f : ℂ[X]) :
    PowerSeries.derivative (expPoly f) = (f.derivative : ℂ⟦X⟧) * expPoly f := by
  rw [expPoly, Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_C, mul_zero,
    add_zero, PowerSeries.derivative_subst (hasSubst_sub_eval_zero f),
    PowerSeries.derivative_exp, map_sub, PowerSeries.derivative_coe, PowerSeries.derivative_C,
    sub_zero]
  ring

/-- `expPoly (α X)` equals `PowerSeries.rescale α (PowerSeries.exp ℂ)`. -/
theorem expPoly_C_mul_X (α : ℂ) :
    expPoly (Polynomial.C α * Polynomial.X) = PowerSeries.rescale α (PowerSeries.exp ℂ) := by
  rw [expPoly]
  have h0 : (Polynomial.C α * Polynomial.X).eval 0 = 0 := by simp
  rw [h0, Complex.exp_zero, map_one, one_mul, map_zero, sub_zero,
    Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
  have hs : PowerSeries.HasSubst (PowerSeries.C α * (PowerSeries.X : ℂ⟦X⟧)) := by
    refine PowerSeries.HasSubst.of_constantCoeff_zero ?_
    rw [map_mul, show MvPowerSeries.constantCoeff (PowerSeries.X : ℂ⟦X⟧) = 0 from
      PowerSeries.constantCoeff_X, mul_zero]
  ext k
  rw [PowerSeries.coeff_rescale]
  erw [PowerSeries.coeff_subst hs]
  rw [finsum_eq_single _ k]
  · rw [mul_pow, ← map_pow (PowerSeries.C (R := ℂ))]
    change PowerSeries.coeff k (PowerSeries.exp ℂ) •
        PowerSeries.coeff k (PowerSeries.C (α ^ k) * (PowerSeries.X : ℂ⟦X⟧) ^ k) = _
    rw [PowerSeries.coeff_C_mul_X_pow]
    simp [mul_comm]
  · intro d hd
    rw [mul_pow, ← map_pow (PowerSeries.C (R := ℂ))]
    change PowerSeries.coeff d (PowerSeries.exp ℂ) •
        PowerSeries.coeff k (PowerSeries.C (α ^ d) * (PowerSeries.X : ℂ⟦X⟧) ^ d) = 0
    rw [PowerSeries.coeff_C_mul_X_pow]
    simp [hd.symm]

/-- Linear-combination expansion of `coshPoly f` in terms of `expPoly`. -/
theorem coshPoly_eq_linear_comb (f : ℂ[X]) :
    coshPoly f = (1 / 2 : ℂ) • expPoly f + (1 / 2 : ℂ) • expPoly (-f) := by
  rw [coshPoly, smul_add]

/-- Linear-combination expansion of `sinhPoly f` in terms of `expPoly`. -/
theorem sinhPoly_eq_linear_comb (f : ℂ[X]) :
    sinhPoly f = (1 / 2 : ℂ) • expPoly f + (-(1 / 2 : ℂ)) • expPoly (-f) := by
  rw [sinhPoly, sub_eq_add_neg, smul_add, smul_neg, ← neg_smul]

/-- Linear-combination expansion of `cosPoly f` in terms of `expPoly`. -/
theorem cosPoly_eq_linear_comb (f : ℂ[X]) :
    cosPoly f =
      (1 / 2 : ℂ) • expPoly (Polynomial.C Complex.I * f) +
        (1 / 2 : ℂ) • expPoly (Polynomial.C (-Complex.I) * f) := by
  rw [cosPoly, smul_add]

/-- Linear-combination expansion of `sinPoly f` in terms of `expPoly`. -/
theorem sinPoly_eq_linear_comb (f : ℂ[X]) :
    sinPoly f =
      (1 / (2 * Complex.I) : ℂ) • expPoly (Polynomial.C Complex.I * f) +
        (-(1 / (2 * Complex.I) : ℂ)) • expPoly (Polynomial.C (-Complex.I) * f) := by
  rw [sinPoly, sub_eq_add_neg, smul_add, smul_neg, ← neg_smul]

/-- `trigHypPoly` on `.cosh` equals `coshPoly`. -/
@[simp] theorem trigHypPoly_cosh (f : ℂ[X]) : trigHypPoly .cosh f = coshPoly f := rfl

/-- `trigHypPoly` on `.sinh` equals `sinhPoly`. -/
@[simp] theorem trigHypPoly_sinh (f : ℂ[X]) : trigHypPoly .sinh f = sinhPoly f := rfl

/-- `trigHypPoly` on `.cos` equals `cosPoly`. -/
@[simp] theorem trigHypPoly_cos (f : ℂ[X]) : trigHypPoly .cos f = cosPoly f := rfl

/-- `trigHypPoly` on `.sin` equals `sinPoly`. -/
@[simp] theorem trigHypPoly_sin (f : ℂ[X]) : trigHypPoly .sin f = sinPoly f := rfl

private lemma derivative_binomialSeries_mul_one_add_X (α : ℂ) :
    PowerSeries.derivative (PowerSeries.binomialSeries ℂ α) * (1 + PowerSeries.X) =
      PowerSeries.C α * PowerSeries.binomialSeries ℂ α := by
  ext n
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_C_mul, PowerSeries.binomialSeries_coeff]
  have hsum : ∑ p ∈ Finset.antidiagonal n,
      PowerSeries.coeff p.1 (PowerSeries.derivative (PowerSeries.binomialSeries ℂ α)) *
        PowerSeries.coeff p.2 (1 + PowerSeries.X) =
      PowerSeries.coeff n (PowerSeries.derivative (PowerSeries.binomialSeries ℂ α)) +
        if n = 0 then 0 else
          PowerSeries.coeff (n - 1) (PowerSeries.derivative (PowerSeries.binomialSeries ℂ α)) := by
    cases n with
    | zero => simp
    | succ n =>
      rw [Finset.sum_eq_add (n + 1, 0) (n, 1) (by simp)]
      · simp
      · intro p hp ⟨h1, h2⟩
        have hmem := Finset.mem_antidiagonal.mp hp
        have hp2 : p.2 ≠ 0 ∧ p.2 ≠ 1 := by
          constructor <;> intro heq
          · apply h1; ext <;> omega
          · apply h2; ext <;> omega
        simp only [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X, hp2.1, hp2.2,
          ↓reduceIte, add_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h
      · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h
  rw [hsum, PowerSeries.coeff_derivative, PowerSeries.binomialSeries_coeff]
  simp only [smul_eq_mul, mul_one]
  cases n with
  | zero =>
    simp
  | succ n =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      PowerSeries.coeff_derivative, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one]
    have hrec : Ring.choose α (n + 1 + 1) * ((n + 1 + 1 : ℕ) : ℂ) =
        (α - ((n + 1 : ℕ) : ℂ)) * Ring.choose α (n + 1) := by
      have h1 := Ring.descPochhammer_eq_factorial_smul_choose α (n + 1 + 1)
      have h2 := Ring.descPochhammer_eq_factorial_smul_choose α (n + 1)
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
        Polynomial.smeval_X, Polynomial.smeval_natCast, h2, Nat.factorial_succ (n + 1)] at h1
      simp only [nsmul_eq_mul, Nat.cast_mul, pow_one, pow_zero, mul_one] at h1
      have hfac1 : ((n + 1).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      apply mul_left_cancel₀ hfac1
      linear_combination h1.symm
    have hrec' : Ring.choose α (n + 1 + 1) * ((n + 1 : ℂ) + 1) =
        (α - ((n + 1 : ℕ) : ℂ)) * Ring.choose α (n + 1) := by
      simpa [Nat.cast_add] using hrec
    push_cast at hrec' ⊢
    linear_combination hrec'

private lemma hasSubst_rational_sub_one {p q : ℂ[X]} (hp0 : p.eval 0 ≠ 0) (hq0 : q.eval 0 ≠ 0) :
    PowerSeries.HasSubst
      (PowerSeries.C (q.eval 0 / p.eval 0) * ((p : ℂ⟦X⟧) * (q : ℂ⟦X⟧)⁻¹) - 1) := by
  refine PowerSeries.HasSubst.of_constantCoeff_zero ?_
  change PowerSeries.constantCoeff
      (PowerSeries.C (q.eval 0 / p.eval 0) * ((p : ℂ⟦X⟧) * (q : ℂ⟦X⟧)⁻¹) - 1) = 0
  have hcq : PowerSeries.constantCoeff (q : ℂ⟦X⟧) = q.eval 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.coeff_zero_eq_eval_zero]
  have hcp : PowerSeries.constantCoeff (p : ℂ⟦X⟧) = p.eval 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.coeff_zero_eq_eval_zero]
  have hq_inv : PowerSeries.constantCoeff (q : ℂ⟦X⟧)⁻¹ = (q.eval 0)⁻¹ := by
    have hmul : (q : ℂ⟦X⟧) * (q : ℂ⟦X⟧)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rwa [hcq])
    have hc := congrArg PowerSeries.constantCoeff hmul
    rw [map_mul, map_one, hcq] at hc
    exact eq_inv_of_mul_eq_one_right hc
  have h0 : PowerSeries.constantCoeff
      (PowerSeries.C (q.eval 0 / p.eval 0) * ((p : ℂ⟦X⟧) * (q : ℂ⟦X⟧)⁻¹) - 1) =
      (q.eval 0 / p.eval 0) * (p.eval 0 * (q.eval 0)⁻¹) - 1 := by
    rw [map_sub, map_one, map_mul, map_mul]
    erw [PowerSeries.constantCoeff_C, hcp, hq_inv]
  rw [h0]
  field_simp [hp0, hq0]
  ring

/-- `rationalRealPow p q α` has order `0` when `p(0) ≠ 0` and `q(0) ≠ 0`. -/
theorem order_rationalRealPow {p q : ℂ[X]} (hp0 : p.eval 0 ≠ 0) (hq0 : q.eval 0 ≠ 0) (α : ℝ) :
    (rationalRealPow p q α).order = 0 := by
  apply le_antisymm _ bot_le
  refine PowerSeries.order_le 0 ?_
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, rationalRealPow, map_mul,
    PowerSeries.constantCoeff_C]
  have hsub : PowerSeries.constantCoeff
      ((PowerSeries.binomialSeries ℂ (α : ℂ)).subst
        (PowerSeries.C (q.eval 0 / p.eval 0) * ((p : ℂ⟦X⟧) * (q : ℂ⟦X⟧)⁻¹) - 1)) = 1 := by
    erw [PowerSeries.constantCoeff_subst (hasSubst_rational_sub_one hp0 hq0)]
    rw [finsum_eq_single _ 0]
    · simp [PowerSeries.binomialSeries_coeff]
    · intro d hd
      have hu0 : MvPowerSeries.constantCoeff
          (PowerSeries.C (q.eval 0 / p.eval 0) * ((p : ℂ⟦X⟧) * (q : ℂ⟦X⟧)⁻¹) - 1) = 0 := by
        have hcq : PowerSeries.constantCoeff (q : ℂ⟦X⟧) = q.eval 0 := by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
            Polynomial.coeff_zero_eq_eval_zero]
        have hcp : PowerSeries.constantCoeff (p : ℂ⟦X⟧) = p.eval 0 := by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
            Polynomial.coeff_zero_eq_eval_zero]
        have hq_inv : PowerSeries.constantCoeff (q : ℂ⟦X⟧)⁻¹ = (q.eval 0)⁻¹ := by
          have hmul : (q : ℂ⟦X⟧) * (q : ℂ⟦X⟧)⁻¹ = 1 :=
            PowerSeries.mul_inv_cancel _ (by rwa [hcq])
          have hc := congrArg PowerSeries.constantCoeff hmul
          rw [map_mul, map_one, hcq] at hc
          exact eq_inv_of_mul_eq_one_right hc
        change PowerSeries.constantCoeff _ = 0
        rw [map_sub, map_one, map_mul, map_mul]
        erw [PowerSeries.constantCoeff_C, hcp, hq_inv]
        field_simp [hp0, hq0]
        ring
      rw [map_pow, hu0, zero_pow hd, smul_zero]
  rw [hsub, mul_one]
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero hp0 hq0))

/-- First-order ODE satisfied by `rationalRealPow p q α`:
$(pq) y' = \alpha (p' q - p q') y$. -/
theorem derivative_rationalRealPow {p q : ℂ[X]} (hp0 : p.eval 0 ≠ 0) (hq0 : q.eval 0 ≠ 0)
    (α : ℝ) :
    ((p * q : ℂ[X]) : ℂ⟦X⟧) * PowerSeries.derivative (rationalRealPow p q α) =
      ((Polynomial.C (α : ℂ) * (p.derivative * q - p * q.derivative) : ℂ[X]) : ℂ⟦X⟧) *
        rationalRealPow p q α := by
  let u : ℂ⟦X⟧ := PowerSeries.C (q.eval 0 / p.eval 0) * ((p : ℂ⟦X⟧) * (q : ℂ⟦X⟧)⁻¹) - 1
  have hu : PowerSeries.HasSubst u := hasSubst_rational_sub_one hp0 hq0
  have hcq : PowerSeries.constantCoeff (q : ℂ⟦X⟧) = q.eval 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.coeff_zero_eq_eval_zero]
  have hqmul : (q : ℂ⟦X⟧) * (q : ℂ⟦X⟧)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rwa [hcq])
  have hB : PowerSeries.derivative (PowerSeries.binomialSeries ℂ (α : ℂ)) * (1 + PowerSeries.X) =
      PowerSeries.C (α : ℂ) * PowerSeries.binomialSeries ℂ (α : ℂ) :=
    derivative_binomialSeries_mul_one_add_X (α : ℂ)
  have hB_sub :
      (PowerSeries.derivative (PowerSeries.binomialSeries ℂ (α : ℂ))).subst u * (1 + u) =
        PowerSeries.C (α : ℂ) * (PowerSeries.binomialSeries ℂ (α : ℂ)).subst u := by
    have h1 := congrArg (PowerSeries.substAlgHom hu) hB
    rw [map_mul, map_add, map_one, map_mul,
      show PowerSeries.substAlgHom hu (PowerSeries.C (α : ℂ)) = PowerSeries.C (α : ℂ) from
        (PowerSeries.substAlgHom hu).commutes (α : ℂ)] at h1
    simpa only [PowerSeries.coe_substAlgHom, PowerSeries.subst_X hu] using h1
  have h1u : 1 + u = PowerSeries.C (q.eval 0 / p.eval 0) * ((p : ℂ⟦X⟧) * (q : ℂ⟦X⟧)⁻¹) := by
    dsimp only [u]; ring
  have hdu : PowerSeries.derivative u =
      PowerSeries.C (q.eval 0 / p.eval 0) *
        ((p.derivative : ℂ⟦X⟧) * (q : ℂ⟦X⟧)⁻¹ -
          (p : ℂ⟦X⟧) * ((q : ℂ⟦X⟧)⁻¹ ^ 2 * (q.derivative : ℂ⟦X⟧))) := by
    dsimp only [u]
    rw [map_sub, PowerSeries.derivative_one, sub_zero, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      PowerSeries.derivative_C, mul_zero, add_zero, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      PowerSeries.derivative_coe, PowerSeries.derivative_inv', PowerSeries.derivative_coe]
    ring
  have hdy : PowerSeries.derivative (rationalRealPow p q α) =
      PowerSeries.C ((p.eval 0 / q.eval 0) ^ (α : ℂ)) *
        ((PowerSeries.derivative (PowerSeries.binomialSeries ℂ (α : ℂ))).subst u *
          PowerSeries.derivative u) := by
    rw [rationalRealPow, Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_C,
      mul_zero, add_zero, PowerSeries.derivative_subst hu]
  have hscale : PowerSeries.C (q.eval 0 / p.eval 0) * ((p : ℂ⟦X⟧) * (q : ℂ⟦X⟧)) *
      PowerSeries.derivative (rationalRealPow p q α) =
      PowerSeries.C (q.eval 0 / p.eval 0) *
        (PowerSeries.C (α : ℂ) *
          ((p.derivative : ℂ⟦X⟧) * (q : ℂ⟦X⟧) - (p : ℂ⟦X⟧) * (q.derivative : ℂ⟦X⟧))) *
        rationalRealPow p q α := by
    rw [hdy, rationalRealPow]
    have hq2 : (q : ℂ⟦X⟧) ^ 2 * (q : ℂ⟦X⟧)⁻¹ ^ 2 = 1 := by
      rw [← mul_pow, hqmul, one_pow]
    have hq_du : (q : ℂ⟦X⟧) ^ 2 * PowerSeries.derivative u =
        PowerSeries.C (q.eval 0 / p.eval 0) *
          ((p.derivative : ℂ⟦X⟧) * (q : ℂ⟦X⟧) - (p : ℂ⟦X⟧) * (q.derivative : ℂ⟦X⟧)) := by
      rw [hdu]
      calc (q : ℂ⟦X⟧) ^ 2 * (PowerSeries.C (q.eval 0 / p.eval 0) *
              ((p.derivative : ℂ⟦X⟧) * (q : ℂ⟦X⟧)⁻¹ -
                (p : ℂ⟦X⟧) * ((q : ℂ⟦X⟧)⁻¹ ^ 2 * (q.derivative : ℂ⟦X⟧))))
          = PowerSeries.C (q.eval 0 / p.eval 0) *
              ((p.derivative : ℂ⟦X⟧) * (q : ℂ⟦X⟧) * ((q : ℂ⟦X⟧) * (q : ℂ⟦X⟧)⁻¹) -
                (p : ℂ⟦X⟧) * (q.derivative : ℂ⟦X⟧) * ((q : ℂ⟦X⟧) ^ 2 * (q : ℂ⟦X⟧)⁻¹ ^ 2)) := by
            ring
        _ = PowerSeries.C (q.eval 0 / p.eval 0) *
              ((p.derivative : ℂ⟦X⟧) * (q : ℂ⟦X⟧) - (p : ℂ⟦X⟧) * (q.derivative : ℂ⟦X⟧)) := by
            rw [hqmul, hq2, mul_one, mul_one]
    calc PowerSeries.C (q.eval 0 / p.eval 0) * ((p : ℂ⟦X⟧) * (q : ℂ⟦X⟧)) *
          (PowerSeries.C ((p.eval 0 / q.eval 0) ^ (α : ℂ)) *
            ((PowerSeries.derivative (PowerSeries.binomialSeries ℂ (α : ℂ))).subst u *
              PowerSeries.derivative u))
        = PowerSeries.C ((p.eval 0 / q.eval 0) ^ (α : ℂ)) *
            ((PowerSeries.derivative (PowerSeries.binomialSeries ℂ (α : ℂ))).subst u * (1 + u)) *
            ((q : ℂ⟦X⟧) ^ 2 * PowerSeries.derivative u) := by
          rw [h1u]
          have hqinv : (q : ℂ⟦X⟧)⁻¹ * (q : ℂ⟦X⟧) ^ 2 = (q : ℂ⟦X⟧) := by
            calc (q : ℂ⟦X⟧)⁻¹ * (q : ℂ⟦X⟧) ^ 2 = ((q : ℂ⟦X⟧) * (q : ℂ⟦X⟧)⁻¹) * (q : ℂ⟦X⟧) := by
                  ring
              _ = (q : ℂ⟦X⟧) := by rw [hqmul, one_mul]
          calc PowerSeries.C (q.eval 0 / p.eval 0) * ((p : ℂ⟦X⟧) * (q : ℂ⟦X⟧)) *
                (PowerSeries.C ((p.eval 0 / q.eval 0) ^ (α : ℂ)) *
                  ((PowerSeries.derivative (PowerSeries.binomialSeries ℂ (α : ℂ))).subst u *
                    PowerSeries.derivative u))
              = PowerSeries.C ((p.eval 0 / q.eval 0) ^ (α : ℂ)) *
                  (PowerSeries.derivative (PowerSeries.binomialSeries ℂ (α : ℂ))).subst u *
                  PowerSeries.C (q.eval 0 / p.eval 0) * (p : ℂ⟦X⟧) *
                  ((q : ℂ⟦X⟧)⁻¹ * (q : ℂ⟦X⟧) ^ 2) * PowerSeries.derivative u := by
                rw [hqinv]; ring
            _ = PowerSeries.C ((p.eval 0 / q.eval 0) ^ (α : ℂ)) *
                  ((PowerSeries.derivative (PowerSeries.binomialSeries ℂ (α : ℂ))).subst u *
                    (PowerSeries.C (q.eval 0 / p.eval 0) * ((p : ℂ⟦X⟧) * (q : ℂ⟦X⟧)⁻¹))) *
                  ((q : ℂ⟦X⟧) ^ 2 * PowerSeries.derivative u) := by ring
      _ = PowerSeries.C ((p.eval 0 / q.eval 0) ^ (α : ℂ)) *
            (PowerSeries.C (α : ℂ) * (PowerSeries.binomialSeries ℂ (α : ℂ)).subst u) *
            (PowerSeries.C (q.eval 0 / p.eval 0) *
              ((p.derivative : ℂ⟦X⟧) * (q : ℂ⟦X⟧) - (p : ℂ⟦X⟧) * (q.derivative : ℂ⟦X⟧))) := by
          rw [hB_sub, hq_du]
      _ = PowerSeries.C (q.eval 0 / p.eval 0) *
            (PowerSeries.C (α : ℂ) *
              ((p.derivative : ℂ⟦X⟧) * (q : ℂ⟦X⟧) - (p : ℂ⟦X⟧) * (q.derivative : ℂ⟦X⟧))) *
            (PowerSeries.C ((p.eval 0 / q.eval 0) ^ (α : ℂ)) *
              (PowerSeries.binomialSeries ℂ (α : ℂ)).subst u) := by ring
  have hc_ne : (PowerSeries.C (q.eval 0 / p.eval 0) : ℂ⟦X⟧) ≠ 0 := by
    intro h0
    have := congrArg PowerSeries.constantCoeff h0
    rw [PowerSeries.constantCoeff_C, map_zero] at this
    exact div_ne_zero hq0 hp0 this
  exact mul_left_cancel₀ hc_ne (by
    calc PowerSeries.C (q.eval 0 / p.eval 0) *
          (((p * q : ℂ[X]) : ℂ⟦X⟧) * PowerSeries.derivative (rationalRealPow p q α))
        = PowerSeries.C (q.eval 0 / p.eval 0) * ((p : ℂ⟦X⟧) * (q : ℂ⟦X⟧)) *
            PowerSeries.derivative (rationalRealPow p q α) := by
          rw [Polynomial.coe_mul]; ring
      _ = PowerSeries.C (q.eval 0 / p.eval 0) *
            (((Polynomial.C (α : ℂ) * (p.derivative * q - p * q.derivative) : ℂ[X]) : ℂ⟦X⟧) *
              rationalRealPow p q α) := by
          rw [hscale, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_sub,
            Polynomial.coe_mul, Polynomial.coe_mul]
          ring)

/-- Derivative of `logPoly f` matches the derivative of `PowerSeries.logOf (f(0)⁻¹ f)`. -/
theorem derivative_logPoly (f : ℝ[X]) :
    PowerSeries.derivative (logPoly f) =
      PowerSeries.derivative (PowerSeries.logOf (PowerSeries.C (f.eval 0)⁻¹ * (f : ℝ⟦X⟧))) := by
  simp [logPoly, map_add]

/-- When `f.eval 0 = 1`, `logPoly f` simplifies to `(PowerSeries.log ℝ).subst (f - 1)`. -/
theorem logPoly_eq_subst_of_eval_zero_eq_one {f : ℝ[X]} (hf0 : f.eval 0 = 1) :
    logPoly f = (PowerSeries.log ℝ).subst ((f : ℝ⟦X⟧) - 1) := by
  simp [logPoly, hf0, PowerSeries.logOf_eq]

/-- Evaluating `SLPOp.add` on integers. -/
@[simp] theorem SLPOp.evalInt_add (x y : ℤ) : SLPOp.add.evalInt x y = x + y := rfl

/-- Evaluating `SLPOp.sub` on integers. -/
@[simp] theorem SLPOp.evalInt_sub (x y : ℤ) : SLPOp.sub.evalInt x y = x - y := rfl

/-- Evaluating `SLPOp.mul` on integers. -/
@[simp] theorem SLPOp.evalInt_mul (x y : ℤ) : SLPOp.mul.evalInt x y = x * y := rfl

/-- Evaluating `SLPOp.add` modulo `m`. -/
@[simp] theorem SLPOp.evalMod_add (m x y : ℕ) : SLPOp.add.evalMod m x y = (x + y) % m := rfl

/-- Evaluating `SLPOp.sub` modulo `m`. -/
@[simp] theorem SLPOp.evalMod_sub (m x y : ℕ) :
    SLPOp.sub.evalMod m x y = (x + (m - y % m)) % m := rfl

/-- Evaluating `SLPOp.mul` modulo `m`. -/
@[simp] theorem SLPOp.evalMod_mul (m x y : ℕ) : SLPOp.mul.evalMod m x y = (x * y) % m := rfl

/-- Size of an SLP constructed from an instruction list `l`. -/
@[simp] theorem IntSLP.size_mk (l : List SLPInstr) : (IntSLP.mk l).size = l.length := rfl

private lemma foldl_evalTable_length (l : List SLPInstr) (acc : List ℤ) :
    (l.foldl (fun regs instr =>
      regs ++ [instr.op.evalInt (regs.getD instr.lhs 0) (regs.getD instr.rhs 0)]) acc).length =
      acc.length + l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons instr l ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    simp only [List.length_append, List.length_singleton]
    omega

private lemma foldl_evalTable_prefix (l : List SLPInstr) (acc : List ℤ) (k : ℕ)
    (hk : k < acc.length) :
    (l.foldl (fun regs instr =>
      regs ++ [instr.op.evalInt (regs.getD instr.lhs 0) (regs.getD instr.rhs 0)]) acc)[k]? =
      acc[k]? := by
  induction l generalizing acc with
  | nil => rfl
  | cons instr l ih =>
    simp only [List.foldl_cons]
    have hk' :
        k < (acc ++ [instr.op.evalInt (acc.getD instr.lhs 0) (acc.getD instr.rhs 0)]).length := by
      simp; omega
    rw [ih _ hk', List.getElem?_append_left hk]

private lemma foldl_evalModTable_length (m : ℕ) (l : List SLPInstr) (acc : List ℕ) :
    (l.foldl (fun regs instr =>
      regs ++ [instr.op.evalMod m (regs.getD instr.lhs 0) (regs.getD instr.rhs 0)]) acc).length =
      acc.length + l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons instr l ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    simp only [List.length_append, List.length_singleton]
    omega

/-- Register table of the empty SLP is `[1]`. -/
@[simp] theorem IntSLP.evalTable_nil : (IntSLP.mk []).evalTable = [1] := rfl

/-- Snoc recursion for `IntSLP.evalTable`. -/
theorem IntSLP.evalTable_snoc (l : List SLPInstr) (instr : SLPInstr) :
    (IntSLP.mk (l ++ [instr])).evalTable =
      let regs := (IntSLP.mk l).evalTable
      regs ++ [instr.op.evalInt (regs.getD instr.lhs 0) (regs.getD instr.rhs 0)] := by
  simp [IntSLP.evalTable, List.foldl_append]

/-- Length of `P.evalTable` is `P.size + 1`. -/
theorem IntSLP.evalTable_length (P : IntSLP) : P.evalTable.length = P.size + 1 := by
  rw [IntSLP.evalTable, foldl_evalTable_length]
  simp [IntSLP.size, Nat.add_comm]

/-- Register `0` of `P.evalTable` is always `1`. -/
theorem IntSLP.evalTable_zero (P : IntSLP) : P.evalTable[0]? = some 1 := by
  rw [IntSLP.evalTable, foldl_evalTable_prefix P.steps [1] 0 (by simp)]
  rfl

/-- `P.eval` equals entry `P.size` of `P.evalTable`. -/
theorem IntSLP.eval_eq_getElem_size (P : IntSLP) :
    P.eval = P.evalTable[P.size]'(by rw [P.evalTable_length]; omega) := by
  rw [IntSLP.eval, List.getLast_eq_getElem]
  congr 1
  rw [P.evalTable_length]
  omega

/-- Modular register table of the empty SLP is `[1 % m]`. -/
@[simp] theorem IntSLP.evalModTable_nil (m : ℕ) : (IntSLP.mk []).evalModTable m = [1 % m] := rfl

/-- Snoc recursion for `IntSLP.evalModTable`. -/
theorem IntSLP.evalModTable_snoc (l : List SLPInstr) (instr : SLPInstr) (m : ℕ) :
    (IntSLP.mk (l ++ [instr])).evalModTable m =
      let regs := (IntSLP.mk l).evalModTable m
      regs ++ [instr.op.evalMod m (regs.getD instr.lhs 0) (regs.getD instr.rhs 0)] := by
  simp [IntSLP.evalModTable, List.foldl_append]

/-- Length of `P.evalModTable m` is `P.size + 1`. -/
theorem IntSLP.evalModTable_length (P : IntSLP) (m : ℕ) :
    (P.evalModTable m).length = P.size + 1 := by
  rw [IntSLP.evalModTable, foldl_evalModTable_length]
  simp [IntSLP.size, Nat.add_comm]

/-- `P.evalModTable m` is always nonempty. -/
theorem IntSLP.evalModTable_ne_nil (P : IntSLP) (m : ℕ) : P.evalModTable m ≠ [] := by
  intro h
  have := P.evalModTable_length m
  rw [h] at this
  simp at this

/-- `P.evalMod m` equals entry `P.size` of `P.evalModTable m`. -/
theorem IntSLP.evalMod_eq_getElem_size (P : IntSLP) (m : ℕ) :
    P.evalMod m = (P.evalModTable m)[P.size]'(by rw [P.evalModTable_length]; omega) := by
  rw [IntSLP.evalMod, List.getLast_eq_getElem]
  congr 1
  rw [P.evalModTable_length]
  omega

/-- `P.evalMod m` equals the head of the reversed modular register table. -/
theorem IntSLP.evalMod_eq_reverse_headD (P : IntSLP) (m : ℕ) :
    P.evalMod m = (P.evalModTable m).reverse.headD 0 := by
  have hne := P.evalModTable_ne_nil m
  have hsplit : P.evalModTable m =
      (P.evalModTable m).dropLast ++ [(P.evalModTable m).getLast hne] :=
    (List.dropLast_append_getLast hne).symm
  conv_rhs => rw [hsplit]
  simp only [IntSLP.evalMod, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.headD_cons]

/-- Positive sign flag (`false`) evaluates to `1`. -/
@[simp] theorem signReal_false : signReal false = 1 := rfl

/-- Negative sign flag (`true`) evaluates to `-1`. -/
@[simp] theorem signReal_true : signReal true = -1 := rfl

/-- Indexed `Fin`-sum formula for `SSRSLPInstance.sum`. -/
theorem SSRSLPInstance.sum_eq_fin_sum (inst : SSRSLPInstance) :
    inst.sum = ∑ i : Fin inst.terms.length,
      signReal (inst.terms[i]).2 * Real.sqrt ((inst.terms[i]).1.eval : ℝ) := by
  rw [SSRSLPInstance.sum, ← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi1 _
    simp

/-- Evaluating `SSRSLPInstance.sum` on a mapped term list. -/
theorem SSRSLPInstance.sum_mk_map {α : Type*} (l : List α) (g : α → IntSLP × Bool) :
    (SSRSLPInstance.mk (l.map g)).sum =
      (l.map fun x => signReal (g x).2 * Real.sqrt ((g x).1.eval : ℝ)).sum := by
  simp [SSRSLPInstance.sum, List.map_map, Function.comp_def]

/-- A submodule contains `inst.sqrtSpan` iff it contains `√(t.1.eval)` for every `t ∈ inst.terms`.
-/
theorem SSRSLPInstance.sqrtSpan_le_iff (inst : SSRSLPInstance) {M : Submodule ℚ ℝ} :
    inst.sqrtSpan ≤ M ↔ ∀ t ∈ inst.terms, Real.sqrt (t.1.eval : ℝ) ∈ M := by
  rw [SSRSLPInstance.sqrtSpan, Submodule.span_le]
  constructor
  · intro h t ht; exact h ⟨t, ht, rfl⟩
  · rintro h _ ⟨t, ht, rfl⟩; exact h t ht

/-- Every term's square root belongs to `inst.sqrtSpan`. -/
theorem SSRSLPInstance.sqrt_mem_sqrtSpan {inst : SSRSLPInstance} {t : IntSLP × Bool}
    (ht : t ∈ inst.terms) : Real.sqrt (t.1.eval : ℝ) ∈ inst.sqrtSpan :=
  Submodule.subset_span ⟨t, ht, rfl⟩

/-- Express `nonSquarePrimeDensity a x` using the cardinality of `Nat.primesLE ⌊x⌋₊`. -/
theorem nonSquarePrimeDensity_eq_div_primesLE_card (a : ℕ) (x : ℝ) :
    nonSquarePrimeDensity a x =
      (((@Finset.filter ℕ (fun p => ¬(p ∣ 4 * a) ∧ ¬IsSquare (a : ZMod p))
          (Classical.decPred _) (Nat.primesLE ⌊x⌋₊)).card : ℕ) : ℝ) /
        ((Nat.primesLE ⌊x⌋₊).card : ℝ) := by
  rw [nonSquarePrimeDensity, Nat.primesLE_card_eq_primeCounting]

/-- Value of `nonSquarePrimeDensity` at a natural-number cutoff `n`. -/
theorem nonSquarePrimeDensity_natCast (a n : ℕ) :
    nonSquarePrimeDensity a (n : ℝ) =
      (((@Finset.filter ℕ (fun p => ¬(p ∣ 4 * a) ∧ ¬IsSquare (a : ZMod p))
          (Classical.decPred _) (Nat.primesLE n)).card : ℕ) : ℝ) /
        ((Nat.primeCounting n : ℕ) : ℝ) := by
  rw [nonSquarePrimeDensity, Nat.floor_natCast]

/-- For `x ≥ 2`, `nonSquarePrimeDensity a x` lies in `[0, 1]`. -/
theorem nonSquarePrimeDensity_mem_Icc (a : ℕ) {x : ℝ} (hx2 : 2 ≤ x) :
    0 ≤ nonSquarePrimeDensity a x ∧ nonSquarePrimeDensity a x ≤ 1 := by
  rw [nonSquarePrimeDensity]
  have hcard_le : (@Finset.filter ℕ (fun p => ¬(p ∣ 4 * a) ∧ ¬IsSquare (a : ZMod p))
      (Classical.decPred _) (Nat.primesLE ⌊x⌋₊)).card ≤ Nat.primeCounting ⌊x⌋₊ := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact Finset.card_le_card (@Finset.filter_subset ℕ _ (Classical.decPred _) _)
  have hpi_pos : (0 : ℝ) < (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
    have h2mem : 2 ∈ Nat.primesLE ⌊x⌋₊ :=
      Nat.mem_primesLE.mpr ⟨Nat.le_floor (by exact_mod_cast hx2), Nat.prime_two⟩
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨2, h2mem⟩)
  exact ⟨by positivity, (div_le_one hpi_pos).mpr (by exact_mod_cast hcard_le)⟩

end Papers.arxiv_2304_13605
