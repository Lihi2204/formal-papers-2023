module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Barlag, Florian Chudigiewitsch,
   Sabrina Alexandra Gaube, "Logical Characterization of Algebraic Circuit Classes over Integral
   Domains", arXiv:2302.13764, https://arxiv.org/abs/2302.13764. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.Circuit.OrderedRingCircuit
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Finset.Max

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Definitions, Metafinite Structures, and First-Order Logic over Integral Domains

This module formalizes Section 2 (`\label{section:preliminaries}`) and the logical foundations of
Section 3 of Timon Barlag, Florian Chudigiewitsch, and Sabrina Alexandra Gaube,
*"Logical Characterization of Algebraic Circuit Classes over Integral Domains"*
(`arXiv:2302.13764`):

* Algebraic preliminaries (Definitions 2.2–2.15): rings with unit, integral domains, polynomial
  rings (`Polynomial`, `MvPolynomial`), quadratic ring extensions `R[f]`, fields, strict total
  orders, and order-induced sign `sign_{(R, <)}` (`\label{definition:sign-from-order}`).
* Algebraic circuits over `(R, <)` (Definitions 2.16–2.24): gates, size and depth
  (`\label{definition:size-and-depth}`), circuit families, and the nonuniform complexity classes
  `ACRing R i` (`\label{definition:AC_R}`) and `NCRing R i` (`\label{definition:NC_R}`), built on
  `PaperLib.OrderedRingCircuit`.
* Ranked metafinite `R`-structures (`\label{definition:R-structure}`), two-sorted first-order logic
  `FO_R` with index terms and number terms (Definition 2.28), the `SUM_R`, `PROD_R`, and `MAX_R`
  aggregator rules (`\label{definition:sum_prod_max_rule}`), non-uniform extensions `FO_R[F]` and
  `Arb_R` (Definitions 3.1–3.2), and Observation 2.32 (`FO_R = FO_R + MAX_R`).
-/

public section

namespace Papers.arxiv_2302_13764

open PaperLib PaperLib.OrderedRingCircuit Cslib Cslib.Circuits

universe u

/-! ## Section 2: Algebraic Preliminaries and Order-Induced Sign -/

/-- Recall of Definition 2.5 & 2.6 (`\label{def:polynomial}`): univariate polynomials `R[X]` over a
ring `R` with coefficientwise equality and convolution multiplication. -/
abbrev PolynomialRing (R : Type u) [Ring R] : Type u := Polynomial R

/-- Two univariate polynomials over `R` are equal iff all coefficients agree (Definition 2.5). -/
theorem polynomial_eq_iff_coeff {R : Type u} [Ring R] (f g : PolynomialRing R) :
    f = g ↔ ∀ i : ℕ, f.coeff i = g.coeff i := by
  constructor
  · rintro rfl _
    rfl
  · intro h
    ext i
    exact h i

/-- Remark 2.7 (`arxiv_ringcircs.tex:498`): multivariate polynomial rings over a field (or any
integral domain) are integral domains. -/
theorem mvPolynomial_isDomain (F σ : Type u) [Field F] : IsDomain (MvPolynomial σ F) :=
  inferInstance

/-- Quadratic ring extension `R[f] = {a + f b | a, b ∈ R}` with `f^2 = sq` (Definition 2.8,
`arxiv_ringcircs.tex:502-515`). -/
@[ext]
structure AdjoinElemTwo (R : Type u) (sq : R) where
  /-- Constant coefficient `a ∈ R`. -/
  re : R
  /-- Coefficient `b ∈ R` of the adjoined element `f`. -/
  im : R

namespace AdjoinElemTwo

variable {R : Type u} [CommRing R] {sq : R}

/-- Addition `(a + f b) + (c + f d) = (a + c) + f (b + d)` (Definition 2.8). -/
def add (x y : AdjoinElemTwo R sq) : AdjoinElemTwo R sq :=
  ⟨x.re + y.re, x.im + y.im⟩

/-- Multiplication `(a + f b)(c + f d) = (a c + sq * b d) + f (a d + b c)` (Definition 2.8). -/
def mul (x y : AdjoinElemTwo R sq) : AdjoinElemTwo R sq :=
  ⟨x.re * y.re + sq * (x.im * y.im), x.re * y.im + x.im * y.re⟩

/-- Additive zero `0 + f · 0` in `AdjoinElemTwo R sq`. -/
def zero : AdjoinElemTwo R sq := ⟨0, 0⟩

/-- Multiplicative unit `1 + f · 0` in `AdjoinElemTwo R sq`. -/
def one : AdjoinElemTwo R sq := ⟨1, 0⟩

/-- Additive negation `(-a) + f (-b)` in `AdjoinElemTwo R sq`. -/
def neg (x : AdjoinElemTwo R sq) : AdjoinElemTwo R sq := ⟨-x.re, -x.im⟩

instance instZero : Zero (AdjoinElemTwo R sq) := ⟨zero⟩
instance instOne : One (AdjoinElemTwo R sq) := ⟨one⟩
instance instAdd : Add (AdjoinElemTwo R sq) := ⟨add⟩
instance instNeg : Neg (AdjoinElemTwo R sq) := ⟨neg⟩
instance instMul : Mul (AdjoinElemTwo R sq) := ⟨mul⟩
instance instSMulNat : SMul ℕ (AdjoinElemTwo R sq) := ⟨fun n a => ⟨n • a.re, n • a.im⟩⟩
instance instSMulInt : SMul ℤ (AdjoinElemTwo R sq) := ⟨fun n a => ⟨n • a.re, n • a.im⟩⟩

@[simp] theorem zero_re : (0 : AdjoinElemTwo R sq).re = 0 := by rfl
@[simp] theorem zero_im : (0 : AdjoinElemTwo R sq).im = 0 := by rfl
@[simp] theorem one_re : (1 : AdjoinElemTwo R sq).re = 1 := by rfl
@[simp] theorem one_im : (1 : AdjoinElemTwo R sq).im = 0 := by rfl
@[simp] theorem add_re (x y : AdjoinElemTwo R sq) : (x + y).re = x.re + y.re := by rfl
@[simp] theorem add_im (x y : AdjoinElemTwo R sq) : (x + y).im = x.im + y.im := by rfl
@[simp] theorem neg_re (x : AdjoinElemTwo R sq) : (-x).re = -x.re := by rfl
@[simp] theorem neg_im (x : AdjoinElemTwo R sq) : (-x).im = -x.im := by rfl
@[simp] theorem mul_re (x y : AdjoinElemTwo R sq) :
    (x * y).re = x.re * y.re + sq * (x.im * y.im) := by rfl
@[simp] theorem mul_im (x y : AdjoinElemTwo R sq) :
    (x * y).im = x.re * y.im + x.im * y.re := by rfl
theorem nsmul_re (n : ℕ) (x : AdjoinElemTwo R sq) : (n • x).re = n • x.re := by rfl
theorem nsmul_im (n : ℕ) (x : AdjoinElemTwo R sq) : (n • x).im = n • x.im := by rfl
theorem zsmul_re (n : ℤ) (x : AdjoinElemTwo R sq) : (n • x).re = n • x.re := by rfl
theorem zsmul_im (n : ℤ) (x : AdjoinElemTwo R sq) : (n • x).im = n • x.im := by rfl

instance instCommRing : CommRing (AdjoinElemTwo R sq) where
  add := (· + ·)
  add_assoc a b c := by ext <;> simp <;> ring
  zero := 0
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := (· • ·)
  nsmul_zero a := by ext <;> simp [nsmul_re, nsmul_im]
  nsmul_succ n a := by ext <;> simp [nsmul_re, nsmul_im, add_mul, one_mul]
  neg := Neg.neg
  zsmul := (· • ·)
  zsmul_zero' a := by ext <;> simp [zsmul_re, zsmul_im]
  zsmul_succ' n a := by ext <;> simp [zsmul_re, zsmul_im, add_mul, one_mul]
  zsmul_neg' n a := by
    ext <;> simp [zsmul_re, zsmul_im, Int.negSucc_eq] <;> ring
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  mul := (· * ·)
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one := 1
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

end AdjoinElemTwo

/-- Order-induced sign function `sign_{(R, <)}(x) = 1` if `0 < x`, `0` otherwise
(Definition 2.15, `\label{definition:sign-from-order}`, `arxiv_ringcircs.tex:566-575`). -/
noncomputable abbrev signFromOrder (R : Type u) [Zero R] [One R] [LT R] (x : R) : R :=
  PaperLib.OrderedRingCircuit.orderSign R x

theorem signFromOrder_eq_orderSign (R : Type u) [Zero R] [One R] [LT R] (x : R) :
    signFromOrder R x = PaperLib.OrderedRingCircuit.orderSign R x := by
  rfl

/-! ## Section 2.1: Algebraic Circuits and Complexity Classes `AC^i_R`, `NC^i_R` -/

/-- An algebraic circuit over `(R, <)` with `n` input wires and `m` output wires
(Definition 2.16, `arxiv_ringcircs.tex:587-602`). -/
abbrev AlgebraicCircuit (R : Type u) (n m : ℕ) : Type u :=
  Circuit (algSignature R) n m

/-- Function `f_C : R^n → R^m` computed by an `R`-circuit `C` (Definition 2.21,
`arxiv_ringcircs.tex:638-644`). -/
noncomputable def circuitFunc {R : Type u} [CommRing R] [LT R] {n m : ℕ}
    (C : AlgebraicCircuit R n m) : (Fin n → R) → (Fin m → R) :=
  C.eval (algInterpretation R)

/-- A family of `R`-circuits `C = (C_n)_{n ∈ ℕ}` with `m n` outputs at input length `n`,
where each `C_n` is a simple DAG (Definition 2.22, `arxiv_ringcircs.tex:646-652`). -/
structure AlgebraicCircuitFamily (R : Type u) (m : ℕ → ℕ) where
  /-- The circuit `C_n` for input length `n`. -/
  circuit : ∀ n : ℕ, AlgebraicCircuit R n (m n)
  /-- No node is a predecessor of the same gate more than once. -/
  simple : ∀ n : ℕ, IsSimpleDAG (circuit n)

/-- Word-to-word map `f_C : R^* → R^*` computed by an algebraic circuit family `C`
(Definition 2.22, `arxiv_ringcircs.tex:647-650`). -/
noncomputable def familyFunc {R : Type u} [CommRing R] [LT R] {m : ℕ → ℕ}
    (C : AlgebraicCircuitFamily R m) (w : List R) : List R :=
  List.ofFn (circuitFunc (C.circuit w.length) (fun i => w[i]))

/-- Size profile `n ↦ |C_n|` of an algebraic circuit family (Definition 2.22). -/
def familySize {R : Type u} {m : ℕ → ℕ} (C : AlgebraicCircuitFamily R m) (n : ℕ) : ℕ :=
  (C.circuit n).size

/-- Depth profile `n ↦ depth(C_n)` of an algebraic circuit family (Definition 2.22). -/
def familyDepth {R : Type u} {m : ℕ → ℕ} (C : AlgebraicCircuitFamily R m) (n : ℕ) : ℕ :=
  (C.circuit n).depth

/-- **`AC^i_R`** (`\label{definition:AC_R}`, `arxiv_ringcircs.tex:656-658`): languages in `R^*`
decidable by `R`-circuit families of polynomial size `O(n^{O(1)})` and depth `O((log_2 n)^i)`. -/
abbrev ACRing (R : Type u) [CommRing R] [LT R] (i : ℕ) : Set (Language R) :=
  PaperLib.OrderedRingCircuit.AC R i

theorem ACRing_eq_AC (R : Type u) [CommRing R] [LT R] (i : ℕ) :
    ACRing R i = PaperLib.OrderedRingCircuit.AC R i := by
  rfl

/-- **`NC^i_R`** (`\label{definition:NC_R}`, `arxiv_ringcircs.tex:660-662`): languages in `R^*`
decidable by bounded-fan-in (`≤ 2`) `R`-circuit families of polynomial size `O(n^{O(1)})` and
depth `O((log_2 n)^i)`. -/
abbrev NCRing (R : Type u) [CommRing R] [LT R] (i : ℕ) : Set (Language R) :=
  PaperLib.OrderedRingCircuit.NC R i

theorem NCRing_eq_NC (R : Type u) [CommRing R] [LT R] (i : ℕ) :
    NCRing R i = PaperLib.OrderedRingCircuit.NC R i := by
  rfl

/-! ## Section 2.2: Ranked `R`-Structures and Two-Sorted First-Order Logic `FO_R` -/

/-- Two-sorted metafinite vocabulary `σ = (L_s, L_f)` consisting of skeleton function symbols,
skeleton predicate symbols, and `R`-valued weight function symbols
(Definitions 2.26 & 2.28, `arxiv_ringcircs.tex:738-772`). -/
structure MetafiniteSig where
  /-- Skeleton function symbols of arity `k` (`A^k → A`). -/
  skelFun : ℕ → Type
  /-- Skeleton relation symbols of arity `k` (`A^k → Prop`). -/
  skelRel : ℕ → Type
  /-- Weight function symbols of arity `k` (`A^k → R`). -/
  weightFun : ℕ → Type

/-- Ranked `R`-structure `D = (A, F)` over signature `σ`: a finite linearly ordered skeleton
universe `Carrier` together with interpretations of skeleton functions, skeleton predicates, and
`R`-valued weight functions (`\label{definition:R-structure}`, Remark 2.27,
`arxiv_ringcircs.tex:738-751`). -/
structure RankedRStructure (R : Type u) (σ : MetafiniteSig) where
  /-- Finite universe `A` of the skeleton. -/
  Carrier : Type
  /-- Finiteness of the skeleton universe. -/
  [fintypeCarrier : Fintype Carrier]
  /-- Strict linear ranking order on the skeleton universe (Remark 2.27). -/
  [linearOrderCarrier : LinearOrder Carrier]
  /-- Interpretation of skeleton function symbols `A^k → A`. -/
  interpSkelFun : ∀ {k : ℕ}, σ.skelFun k → (Fin k → Carrier) → Carrier
  /-- Interpretation of skeleton relation symbols as subsets of `A^k`. -/
  interpSkelRel : ∀ {k : ℕ}, σ.skelRel k → Set (Fin k → Carrier)
  /-- Interpretation of weight function symbols `A^k → R`. -/
  interpWeight : ∀ {k : ℕ}, σ.weightFun k → (Fin k → Carrier) → R

instance instFintypeRankedRStructureCarrier {R : Type u} {σ : MetafiniteSig}
    (D : RankedRStructure R σ) : Fintype D.Carrier :=
  D.fintypeCarrier

instance instLinearOrderRankedRStructureCarrier {R : Type u} {σ : MetafiniteSig}
    (D : RankedRStructure R σ) : LinearOrder D.Carrier :=
  D.linearOrderCarrier

/-- Vocabulary of circuit input structures: no skeleton functions or predicates beyond the ranking
order, and a single unary weight symbol `f_element` (`arxiv_ringcircs.tex:929-931`). -/
abbrev circuitSig : MetafiniteSig where
  skelFun _ := Empty
  skelRel _ := Empty
  weightFun
    | 1 => Unit
    | _ => Empty

/-- Circuit structure encoding an input tuple `x : Fin n → R` on skeleton `Fin n` with
`f_element(i) = x(i)` (`arxiv_ringcircs.tex:929-931`). -/
abbrev circuitStructure {R : Type u} {n : ℕ} (x : Fin n → R) : RankedRStructure R circuitSig where
  Carrier := Fin n
  interpSkelFun f := nomatch f
  interpSkelRel P := nomatch P
  interpWeight {k} X args :=
    match k, X with
    | 1, () => x (args 0)

theorem circuitStructure_interpWeight {R : Type u} {n : ℕ} (x : Fin n → R)
    (args : Fin 1 → Fin n) :
    (circuitStructure x).interpWeight (k := 1) () args = x (args 0) := by
  rfl

/-- Syntactic feature flags selecting which term-construction rules extend base `FO_R`. -/
structure TermFlags where
  /-- Unbounded `SUM_R` aggregator rule (`\sumi`). -/
  hasSum : Bool := false
  /-- Unbounded `PROD_R` aggregator rule (`\prodi`). -/
  hasProd : Bool := false
  /-- Unbounded `MAX_R` aggregator rule (`\maxi`). -/
  hasMax : Bool := false
  /-- Binary `<`-comparison indicator number term `χ[t₁ < t₂]`. -/
  hasCmp : Bool := false
  deriving DecidableEq

/-- Pure `FO_R` term flags (no aggregators, unary `sign` only). -/
abbrev foFlags : TermFlags := {}

/-- `FO_R + MAX_R` term flags (Observation 2.32). -/
abbrev foMaxFlags : TermFlags := { hasMax := true }

/-- `FO_R + SUM_R + PROD_R` term flags (Theorem 3.3). -/
abbrev foSumProdFlags : TermFlags := { hasSum := true, hasProd := true }

/-- `FO_R + SUM_R + PROD_R + MAX_R` term flags. -/
abbrev foSumProdMaxFlags : TermFlags := { hasSum := true, hasProd := true, hasMax := true }

/-- `FO_{R, <} + SUM_R + PROD_R` term flags with binary `<` characteristic number terms. -/
abbrev foSumProdCmpFlags : TermFlags := { hasSum := true, hasProd := true, hasCmp := true }

/-- Index terms over `v` free skeleton variables (`Definition 2.28(1)`,
`arxiv_ringcircs.tex:758`). -/
inductive IndexTerm (σ : MetafiniteSig) (v : ℕ) : Type where
  /-- Skeleton variable `x_i`. -/
  | var (i : Fin v) : IndexTerm σ v
  /-- Application of a `k`-ary skeleton function symbol in `L_s`. -/
  | app {k : ℕ} (f : σ.skelFun k) (args : Fin k → IndexTerm σ v) : IndexTerm σ v

/-- Rename free variables in an `IndexTerm`. -/
def IndexTerm.rename {σ : MetafiniteSig} {v w : ℕ} (ρ : Fin v → Fin w) :
    IndexTerm σ v → IndexTerm σ w
  | .var i => .var (ρ i)
  | .app f args => .app f (fun j => (args j).rename ρ)

/-- Evaluate an `IndexTerm` in a ranked `R`-structure `D` under environment `env`. -/
def IndexTerm.eval {R : Type u} {σ : MetafiniteSig} {v : ℕ}
    (D : RankedRStructure R σ) (env : Fin v → D.Carrier) : IndexTerm σ v → D.Carrier
  | .var i => env i
  | .app f args => D.interpSkelFun f (fun j => (args j).eval D env)

@[simp]
theorem IndexTerm.eval_var {R : Type u} {σ : MetafiniteSig} {v : ℕ}
    (D : RankedRStructure R σ) (env : Fin v → D.Carrier) (i : Fin v) :
    (IndexTerm.var (σ := σ) i).eval D env = env i := by rfl

@[simp]
theorem IndexTerm.eval_app {R : Type u} {σ : MetafiniteSig} {v k : ℕ}
    (D : RankedRStructure R σ) (env : Fin v → D.Carrier)
    (f : σ.skelFun k) (args : Fin k → IndexTerm σ v) :
    (IndexTerm.app f args).eval D env = D.interpSkelFun f (fun j => (args j).eval D env) := by rfl

@[simp]
theorem IndexTerm.eval_rename {R : Type u} {σ : MetafiniteSig} {v w : ℕ}
    (D : RankedRStructure R σ) (ρ : Fin v → Fin w) (env : Fin w → D.Carrier)
    (h : IndexTerm σ v) :
    (h.rename ρ).eval D env = h.eval D (env ∘ ρ) := by
  induction h with
  | var i => rfl
  | app f args ih =>
    simp only [rename, eval]
    congr 1
    funext j
    exact ih j

/-- Number terms over `(R, σ, L_a)` with `v` free skeleton variables
(Definitions 2.28(2)–(4), 2.30, and 3.1, `arxiv_ringcircs.tex:759-805, 936-944`). -/
inductive NumTerm (R : Type u) (σ : MetafiniteSig) (L_a : ℕ → Type)
    (flags : TermFlags) : ℕ → Type u where
  /-- Ring constant `c ∈ R`. -/
  | const {v : ℕ} (c : R) : NumTerm R σ L_a flags v
  /-- Input weight function application `X(h_1, ..., h_k)` for `X ∈ L_f`. -/
  | weightApp {v k : ℕ} (X : σ.weightFun k) (args : Fin k → IndexTerm σ v) :
      NumTerm R σ L_a flags v
  /-- Auxiliary function symbol application `g(h_1, ..., h_k)` for `g ∈ L_a`. -/
  | auxApp {v k : ℕ} (g : L_a k) (args : Fin k → IndexTerm σ v) :
      NumTerm R σ L_a flags v
  /-- Addition `t₁ + t₂`. -/
  | add {v : ℕ} (t₁ t₂ : NumTerm R σ L_a flags v) : NumTerm R σ L_a flags v
  /-- Multiplication `t₁ × t₂`. -/
  | mul {v : ℕ} (t₁ t₂ : NumTerm R σ L_a flags v) : NumTerm R σ L_a flags v
  /-- Order-induced sign `sign_{(R, <)}(t)`. -/
  | sign {v : ℕ} (t : NumTerm R σ L_a flags v) : NumTerm R σ L_a flags v
  /-- Binary `<`-comparison characteristic term `χ[t₁ < t₂]`, enabled when `flags.hasCmp`. -/
  | cmpLt {v : ℕ} (h : flags.hasCmp = true) (t₁ t₂ : NumTerm R σ L_a flags v) :
      NumTerm R σ L_a flags v
  /-- Unbounded sum aggregator `sum_{x̄}(t(w̄, x̄))`, enabled when `flags.hasSum`. -/
  | sum {v : ℕ} (h : flags.hasSum = true) (k : ℕ)
      (body : NumTerm R σ L_a flags (v + k)) : NumTerm R σ L_a flags v
  /-- Unbounded product aggregator `prod_{x̄}(t(w̄, x̄))`, enabled when `flags.hasProd`. -/
  | prod {v : ℕ} (h : flags.hasProd = true) (k : ℕ)
      (body : NumTerm R σ L_a flags (v + k)) : NumTerm R σ L_a flags v
  /-- Unbounded maximization aggregator `max_{x̄}(t(w̄, x̄))`, enabled when `flags.hasMax`. -/
  | max {v : ℕ} (h : flags.hasMax = true) (k : ℕ)
      (body : NumTerm R σ L_a flags (v + k)) : NumTerm R σ L_a flags v

/-- Lift a variable renaming `Fin v → Fin w` under `k` bound variables to
`Fin (v + k) → Fin (w + k)`. -/
def liftRename {v w : ℕ} (k : ℕ) (ρ : Fin v → Fin w) : Fin (v + k) → Fin (w + k) :=
  Fin.addCases (fun i => Fin.castAdd k (ρ i)) (fun j => Fin.natAdd w j)

@[simp]
theorem append_comp_liftRename {α : Type*} {v w k : ℕ} (ρ : Fin v → Fin w)
    (env : Fin w → α) (tup : Fin k → α) :
    Fin.append env tup ∘ liftRename k ρ = Fin.append (env ∘ ρ) tup := by
  funext x
  induction x using Fin.addCases with
  | left i => simp [liftRename]
  | right j => simp [liftRename]

/-- Rename free variables in a `NumTerm`. -/
def NumTerm.rename {R : Type u} {σ : MetafiniteSig} {L_a : ℕ → Type} {flags : TermFlags}
    {v w : ℕ} (ρ : Fin v → Fin w) : NumTerm R σ L_a flags v → NumTerm R σ L_a flags w
  | .const c => .const c
  | .weightApp X args => .weightApp X (fun j => (args j).rename ρ)
  | .auxApp g args => .auxApp g (fun j => (args j).rename ρ)
  | .add t₁ t₂ => .add (t₁.rename ρ) (t₂.rename ρ)
  | .mul t₁ t₂ => .mul (t₁.rename ρ) (t₂.rename ρ)
  | .sign t => .sign (t.rename ρ)
  | .cmpLt h t₁ t₂ => .cmpLt h (t₁.rename ρ) (t₂.rename ρ)
  | .sum h k body => .sum h k (body.rename (liftRename k ρ))
  | .prod h k body => .prod h k (body.rename (liftRename k ρ))
  | .max h k body => .max h k (body.rename (liftRename k ρ))

/-- Syntactic node count of a `NumTerm` (invariant under variable renaming). -/
def NumTerm.nodeSize {R : Type u} {σ : MetafiniteSig} {L_a : ℕ → Type} {flags : TermFlags}
    {v : ℕ} : NumTerm R σ L_a flags v → ℕ
  | .const _ => 1
  | .weightApp _ _ => 1
  | .auxApp _ _ => 1
  | .add t₁ t₂ => t₁.nodeSize + t₂.nodeSize + 1
  | .mul t₁ t₂ => t₁.nodeSize + t₂.nodeSize + 1
  | .sign t => t.nodeSize + 1
  | .cmpLt _ t₁ t₂ => t₁.nodeSize + t₂.nodeSize + 1
  | .sum _ _ body => body.nodeSize + 1
  | .prod _ _ body => body.nodeSize + 1
  | .max _ _ body => body.nodeSize + 1

@[simp]
theorem NumTerm.nodeSize_rename {R : Type u} {σ : MetafiniteSig} {L_a : ℕ → Type}
    {flags : TermFlags} {v w : ℕ} (ρ : Fin v → Fin w) (t : NumTerm R σ L_a flags v) :
    (t.rename ρ).nodeSize = t.nodeSize := by
  induction t generalizing w with
  | const _ | weightApp _ _ | auxApp _ _ => rfl
  | add t₁ t₂ ih₁ ih₂ => simp [rename, nodeSize, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ => simp [rename, nodeSize, ih₁, ih₂]
  | sign t ih => simp [rename, nodeSize, ih]
  | cmpLt _ t₁ t₂ ih₁ ih₂ => simp [rename, nodeSize, ih₁, ih₂]
  | sum _ k body ih => simp [rename, nodeSize, ih]
  | prod _ k body ih => simp [rename, nodeSize, ih]
  | max _ k body ih => simp [rename, nodeSize, ih]

/-- Auxiliary interpretation mapping each `k`-ary symbol in `L_a` to a function `A^k → R`. -/
abbrev AuxInterp (R : Type u) (A : Type) (L_a : ℕ → Type) : Type u :=
  ∀ {k : ℕ}, L_a k → (Fin k → A) → R

/-- Finite maximum over a finite domain `ι`, returning `0` when `ι` is empty and the `<`-maximum
of `f` over `Finset.univ` when `ι` is nonempty. -/
noncomputable def finMaxVal {R : Type u} [Zero R] [LinearOrder R] {ι : Type} [Fintype ι]
    (f : ι → R) : R :=
  if h : (Finset.univ : Finset ι).Nonempty then
    ((Finset.univ : Finset ι).image f).max' (h.image f)
  else
    0

/-- Evaluate a `NumTerm` in a ranked `R`-structure `D` with auxiliary interpretation `aux` and
variable assignment `env : Fin v → D.Carrier`. -/
noncomputable def NumTerm.eval {R : Type u} [CommRing R] [LinearOrder R]
    {σ : MetafiniteSig} {L_a : ℕ → Type} {flags : TermFlags} {v : ℕ}
    (D : RankedRStructure R σ) (aux : AuxInterp R D.Carrier L_a)
    (env : Fin v → D.Carrier) : NumTerm R σ L_a flags v → R
  | .const c => c
  | .weightApp X args => D.interpWeight X (fun j => (args j).eval D env)
  | .auxApp g args => aux g (fun j => (args j).eval D env)
  | .add t₁ t₂ => t₁.eval D aux env + t₂.eval D aux env
  | .mul t₁ t₂ => t₁.eval D aux env * t₂.eval D aux env
  | .sign t => signFromOrder R (t.eval D aux env)
  | .cmpLt _ t₁ t₂ =>
      @ite R (t₁.eval D aux env < t₂.eval D aux env)
        (Classical.propDecidable _) 1 0
  | .sum _ k body =>
      ∑ tup : Fin k → D.Carrier, body.eval D aux (Fin.append env tup)
  | .prod _ k body =>
      ∏ tup : Fin k → D.Carrier, body.eval D aux (Fin.append env tup)
  | .max _ k body =>
      finMaxVal (fun tup : Fin k → D.Carrier => body.eval D aux (Fin.append env tup))

section NumTermEvalSimps

variable {R : Type u} [CommRing R] [LinearOrder R] {σ : MetafiniteSig} {L_a : ℕ → Type}
  {flags : TermFlags} {v : ℕ} (D : RankedRStructure R σ) (aux : AuxInterp R D.Carrier L_a)
  (env : Fin v → D.Carrier)

@[simp] theorem NumTerm.eval_const (c : R) :
    (NumTerm.const (σ := σ) (L_a := L_a) (flags := flags) c).eval D aux env = c := by rfl

@[simp] theorem NumTerm.eval_weightApp {k : ℕ} (X : σ.weightFun k) (args : Fin k → IndexTerm σ v) :
    (NumTerm.weightApp (R := R) (L_a := L_a) (flags := flags) X args).eval D aux env =
      D.interpWeight X (fun j => (args j).eval D env) := by rfl

@[simp] theorem NumTerm.eval_auxApp {k : ℕ} (g : L_a k) (args : Fin k → IndexTerm σ v) :
    (NumTerm.auxApp (R := R) (flags := flags) g args).eval D aux env =
      aux g (fun j => (args j).eval D env) := by rfl

@[simp] theorem NumTerm.eval_add (t₁ t₂ : NumTerm R σ L_a flags v) :
    (NumTerm.add t₁ t₂).eval D aux env = t₁.eval D aux env + t₂.eval D aux env := by rfl

@[simp] theorem NumTerm.eval_mul (t₁ t₂ : NumTerm R σ L_a flags v) :
    (NumTerm.mul t₁ t₂).eval D aux env = t₁.eval D aux env * t₂.eval D aux env := by rfl

@[simp] theorem NumTerm.eval_sign (t : NumTerm R σ L_a flags v) :
    (NumTerm.sign t).eval D aux env = signFromOrder R (t.eval D aux env) := by rfl

@[simp] theorem NumTerm.eval_cmpLt (h : flags.hasCmp = true) (t₁ t₂ : NumTerm R σ L_a flags v) :
    (NumTerm.cmpLt h t₁ t₂).eval D aux env =
      @ite R (t₁.eval D aux env < t₂.eval D aux env) (Classical.propDecidable _) 1 0 := by rfl

@[simp] theorem NumTerm.eval_sum (h : flags.hasSum = true) (k : ℕ)
    (body : NumTerm R σ L_a flags (v + k)) :
    (NumTerm.sum h k body).eval D aux env =
      ∑ tup : Fin k → D.Carrier, body.eval D aux (Fin.append env tup) := by rfl

@[simp] theorem NumTerm.eval_prod (h : flags.hasProd = true) (k : ℕ)
    (body : NumTerm R σ L_a flags (v + k)) :
    (NumTerm.prod h k body).eval D aux env =
      ∏ tup : Fin k → D.Carrier, body.eval D aux (Fin.append env tup) := by rfl

@[simp] theorem NumTerm.eval_max (h : flags.hasMax = true) (k : ℕ)
    (body : NumTerm R σ L_a flags (v + k)) :
    (NumTerm.max h k body).eval D aux env =
      finMaxVal (fun tup : Fin k → D.Carrier => body.eval D aux (Fin.append env tup)) := by rfl

end NumTermEvalSimps

@[simp]
theorem NumTerm.eval_rename {R : Type u} [CommRing R] [LinearOrder R]
    {σ : MetafiniteSig} {L_a : ℕ → Type} {flags : TermFlags} {v w : ℕ}
    (D : RankedRStructure R σ) (aux : AuxInterp R D.Carrier L_a)
    (ρ : Fin v → Fin w) (env : Fin w → D.Carrier) (t : NumTerm R σ L_a flags v) :
    (t.rename ρ).eval D aux env = t.eval D aux (env ∘ ρ) := by
  induction t generalizing w with
  | const _ => rfl
  | weightApp X args => simp [rename, eval]
  | auxApp g args => simp [rename, eval]
  | add t₁ t₂ ih₁ ih₂ => simp [rename, eval, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ => simp [rename, eval, ih₁, ih₂]
  | sign t ih => simp [rename, eval, ih]
  | cmpLt _ t₁ t₂ ih₁ ih₂ => simp [rename, eval, ih₁, ih₂]
  | sum _ k body ih => simp [rename, eval, ih]
  | prod _ k body ih => simp [rename, eval, ih]
  | max _ k body ih => simp [rename, eval, ih]

/-- First-order formulae over `(R, σ, L_a)` with `v` free skeleton variables
(Definition 2.28, `arxiv_ringcircs.tex:769-772`). -/
inductive FOFormula (R : Type u) (σ : MetafiniteSig) (L_a : ℕ → Type)
    (flags : TermFlags) : ℕ → Type u where
  /-- Equality of index terms `h₁ = h₂`. -/
  | idxEq {v : ℕ} (h₁ h₂ : IndexTerm σ v) : FOFormula R σ L_a flags v
  /-- Ranking inequality of index terms `h₁ < h₂` (Remark 2.27). -/
  | idxLt {v : ℕ} (h₁ h₂ : IndexTerm σ v) : FOFormula R σ L_a flags v
  /-- Skeleton predicate `P(h_1, ..., h_k)` for `P ∈ L_s`. -/
  | relApp {v k : ℕ} (P : σ.skelRel k) (args : Fin k → IndexTerm σ v) :
      FOFormula R σ L_a flags v
  /-- Equality of number terms `t₁ = t₂`. -/
  | numEq {v : ℕ} (t₁ t₂ : NumTerm R σ L_a flags v) : FOFormula R σ L_a flags v
  /-- Strict inequality of number terms `t₁ < t₂`. -/
  | numLt {v : ℕ} (t₁ t₂ : NumTerm R σ L_a flags v) : FOFormula R σ L_a flags v
  /-- Negation `¬ φ`. -/
  | not {v : ℕ} (φ : FOFormula R σ L_a flags v) : FOFormula R σ L_a flags v
  /-- Conjunction `φ ∧ ψ`. -/
  | and {v : ℕ} (φ ψ : FOFormula R σ L_a flags v) : FOFormula R σ L_a flags v
  /-- Disjunction `φ ∨ ψ`. -/
  | or {v : ℕ} (φ ψ : FOFormula R σ L_a flags v) : FOFormula R σ L_a flags v
  /-- Implication `φ → ψ`. -/
  | imp {v : ℕ} (φ ψ : FOFormula R σ L_a flags v) : FOFormula R σ L_a flags v
  /-- Bi-implication `φ ↔ ψ`. -/
  | iff {v : ℕ} (φ ψ : FOFormula R σ L_a flags v) : FOFormula R σ L_a flags v
  /-- Existential quantification `∃ x ∈ A, φ` over the finite skeleton. -/
  | ex {v : ℕ} (φ : FOFormula R σ L_a flags (v + 1)) : FOFormula R σ L_a flags v
  /-- Universal quantification `∀ x ∈ A, φ` over the finite skeleton. -/
  | all {v : ℕ} (φ : FOFormula R σ L_a flags (v + 1)) : FOFormula R σ L_a flags v

/-- Rename free variables in an `FOFormula`. -/
def FOFormula.rename {R : Type u} {σ : MetafiniteSig} {L_a : ℕ → Type} {flags : TermFlags}
    {v w : ℕ} (ρ : Fin v → Fin w) : FOFormula R σ L_a flags v → FOFormula R σ L_a flags w
  | .idxEq h₁ h₂ => .idxEq (h₁.rename ρ) (h₂.rename ρ)
  | .idxLt h₁ h₂ => .idxLt (h₁.rename ρ) (h₂.rename ρ)
  | .relApp P args => .relApp P (fun j => (args j).rename ρ)
  | .numEq t₁ t₂ => .numEq (t₁.rename ρ) (t₂.rename ρ)
  | .numLt t₁ t₂ => .numLt (t₁.rename ρ) (t₂.rename ρ)
  | .not φ => .not (φ.rename ρ)
  | .and φ ψ => .and (φ.rename ρ) (ψ.rename ρ)
  | .or φ ψ => .or (φ.rename ρ) (ψ.rename ρ)
  | .imp φ ψ => .imp (φ.rename ρ) (ψ.rename ρ)
  | .iff φ ψ => .iff (φ.rename ρ) (ψ.rename ρ)
  | .ex φ => .ex (φ.rename (liftRename 1 ρ))
  | .all φ => .all (φ.rename (liftRename 1 ρ))

/-- Closed `FO_R` sentences (`0` free variables). -/
abbrev FOSentence (R : Type u) (σ : MetafiniteSig) (L_a : ℕ → Type) (flags : TermFlags) :
    Type u :=
  FOFormula R σ L_a flags 0

/-- Satisfaction relation `D, aux, env ⊨ φ` for `FO_R` formulae
(Definition 2.28, `arxiv_ringcircs.tex:769-786`). -/
def FOFormula.Realize {R : Type u} [CommRing R] [LinearOrder R]
    {σ : MetafiniteSig} {L_a : ℕ → Type} {flags : TermFlags} {v : ℕ}
    (D : RankedRStructure R σ) (aux : AuxInterp R D.Carrier L_a)
    (env : Fin v → D.Carrier) : FOFormula R σ L_a flags v → Prop
  | .idxEq h₁ h₂ => h₁.eval D env = h₂.eval D env
  | .idxLt h₁ h₂ => h₁.eval D env < h₂.eval D env
  | .relApp P args => (fun j => (args j).eval D env) ∈ D.interpSkelRel P
  | .numEq t₁ t₂ => t₁.eval D aux env = t₂.eval D aux env
  | .numLt t₁ t₂ => t₁.eval D aux env < t₂.eval D aux env
  | .not φ => ¬ φ.Realize D aux env
  | .and φ ψ => φ.Realize D aux env ∧ ψ.Realize D aux env
  | .or φ ψ => φ.Realize D aux env ∨ ψ.Realize D aux env
  | .imp φ ψ => φ.Realize D aux env → ψ.Realize D aux env
  | .iff φ ψ => (φ.Realize D aux env ↔ ψ.Realize D aux env)
  | .ex φ => ∃ a : D.Carrier, φ.Realize D aux (Fin.snoc env a)
  | .all φ => ∀ a : D.Carrier, φ.Realize D aux (Fin.snoc env a)

section FOFormulaRealizeSimps

variable {R : Type u} [CommRing R] [LinearOrder R] {σ : MetafiniteSig} {L_a : ℕ → Type}
  {flags : TermFlags} {v : ℕ} (D : RankedRStructure R σ) (aux : AuxInterp R D.Carrier L_a)
  (env : Fin v → D.Carrier)

@[simp] theorem FOFormula.realize_idxEq (h₁ h₂ : IndexTerm σ v) :
    (FOFormula.idxEq (R := R) (L_a := L_a) (flags := flags) h₁ h₂).Realize D aux env ↔
      h₁.eval D env = h₂.eval D env := by rfl

@[simp] theorem FOFormula.realize_idxLt (h₁ h₂ : IndexTerm σ v) :
    (FOFormula.idxLt (R := R) (L_a := L_a) (flags := flags) h₁ h₂).Realize D aux env ↔
      h₁.eval D env < h₂.eval D env := by rfl

@[simp] theorem FOFormula.realize_relApp {k : ℕ} (P : σ.skelRel k) (args : Fin k → IndexTerm σ v) :
    (FOFormula.relApp (R := R) (L_a := L_a) (flags := flags) P args).Realize D aux env ↔
      (fun j => (args j).eval D env) ∈ D.interpSkelRel P := by rfl

@[simp] theorem FOFormula.realize_numEq (t₁ t₂ : NumTerm R σ L_a flags v) :
    (FOFormula.numEq t₁ t₂).Realize D aux env ↔ t₁.eval D aux env = t₂.eval D aux env := by rfl

@[simp] theorem FOFormula.realize_numLt (t₁ t₂ : NumTerm R σ L_a flags v) :
    (FOFormula.numLt t₁ t₂).Realize D aux env ↔ t₁.eval D aux env < t₂.eval D aux env := by rfl

@[simp] theorem FOFormula.realize_not (φ : FOFormula R σ L_a flags v) :
    (FOFormula.not φ).Realize D aux env ↔ ¬ φ.Realize D aux env := by rfl

theorem FOFormula.realize_and (φ ψ : FOFormula R σ L_a flags v) :
    (FOFormula.and φ ψ).Realize D aux env ↔ φ.Realize D aux env ∧ ψ.Realize D aux env := by rfl

theorem FOFormula.realize_or (φ ψ : FOFormula R σ L_a flags v) :
    (FOFormula.or φ ψ).Realize D aux env ↔ φ.Realize D aux env ∨ ψ.Realize D aux env := by rfl

theorem FOFormula.realize_imp (φ ψ : FOFormula R σ L_a flags v) :
    (FOFormula.imp φ ψ).Realize D aux env ↔ (φ.Realize D aux env → ψ.Realize D aux env) := by rfl

theorem FOFormula.realize_iff (φ ψ : FOFormula R σ L_a flags v) :
    (FOFormula.iff φ ψ).Realize D aux env ↔ (φ.Realize D aux env ↔ ψ.Realize D aux env) := by rfl

theorem FOFormula.realize_ex (φ : FOFormula R σ L_a flags (v + 1)) :
    (FOFormula.ex φ).Realize D aux env ↔ ∃ a : D.Carrier, φ.Realize D aux (Fin.snoc env a) := by
  rfl

theorem FOFormula.realize_all (φ : FOFormula R σ L_a flags (v + 1)) :
    (FOFormula.all φ).Realize D aux env ↔ ∀ a : D.Carrier, φ.Realize D aux (Fin.snoc env a) := by
  rfl

end FOFormulaRealizeSimps

private theorem snoc_comp_liftRename_one {α : Type*} {v w : ℕ} (ρ : Fin v → Fin w)
    (env : Fin w → α) (a : α) :
    Fin.snoc env a ∘ liftRename 1 ρ = Fin.snoc (env ∘ ρ) a := by
  funext x
  refine Fin.addCases (m := v) (n := 1) (fun i => ?_) (fun j => ?_) x
  · simp only [Function.comp_apply, liftRename, Fin.addCases_left]
    have h1 : Fin.castAdd 1 (ρ i) = Fin.castSucc (ρ i) := rfl
    have h2 : Fin.castAdd 1 i = Fin.castSucc i := rfl
    rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc, Function.comp_apply]
  · have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    simp only [Function.comp_apply, liftRename, Fin.addCases_right]
    have h1 : Fin.natAdd w (0 : Fin 1) = Fin.last w := by ext; simp
    have h2 : Fin.natAdd v (0 : Fin 1) = Fin.last v := by ext; simp
    rw [h1, h2, Fin.snoc_last, Fin.snoc_last]

@[simp]
theorem FOFormula.realize_rename {R : Type u} [CommRing R] [LinearOrder R]
    {σ : MetafiniteSig} {L_a : ℕ → Type} {flags : TermFlags} {v w : ℕ}
    (D : RankedRStructure R σ) (aux : AuxInterp R D.Carrier L_a)
    (ρ : Fin v → Fin w) (env : Fin w → D.Carrier) (φ : FOFormula R σ L_a flags v) :
    (φ.rename ρ).Realize D aux env ↔ φ.Realize D aux (env ∘ ρ) := by
  induction φ generalizing w with
  | idxEq _ _ => simp [rename, Realize]
  | idxLt _ _ => simp [rename, Realize]
  | relApp _ _ => simp [rename, Realize]
  | numEq _ _ => simp [rename, Realize]
  | numLt _ _ => simp [rename, Realize]
  | not _ ih => exact not_congr (ih ρ env)
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ ρ env) (ih₂ ρ env)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ ρ env) (ih₂ ρ env)
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ ρ env) (ih₂ ρ env)
  | iff _ _ ih₁ ih₂ => exact iff_congr (ih₁ ρ env) (ih₂ ρ env)
  | ex _ ih =>
    simp only [rename, Realize]
    refine exists_congr fun a => ?_
    rw [ih, snoc_comp_liftRename_one]
  | all _ ih =>
    simp only [rename, Realize]
    refine forall_congr' fun a => ?_
    rw [ih, snoc_comp_liftRename_one]

/-! ## Section 3 Definitions: Function Extensions `FO_R[F]` and `Arb_R` -/

/-- A finite-arity function `f : R^k → R` over `R` (Definition 3.2). -/
abbrev FinFunc (R : Type u) : Type u := Σ k : ℕ, (Fin k → R) → R

/-- **`Arb_R`** (`arxiv_ringcircs.tex:948-950`): the set of all functions `f : R^k → R` for
`k ∈ ℕ`. -/
def Arb (R : Type u) : Set (FinFunc R) := Set.univ

/-- Every finite-arity function `f : R^k → R` belongs to `Arb R`. -/
@[simp] theorem mem_arb {R : Type u} (f : FinFunc R) : f ∈ Arb R := by trivial

/-- Non-uniform language class `FO_R[F]` with syntax extensions `flags`
(Definition 3.1, `arxiv_ringcircs.tex:941-947`): languages `S ⊆ R^*` defined on circuit structures
by a fixed sentence `φ` over `(circuitSig, L_a)` with finite auxiliary vocabulary `L_a`, where at
each input length `n` each symbol of `L_a` is interpreted via a function in `F` composed with an
index encoding `Fin n → R`. -/
def FORingExt (R : Type u) [CommRing R] [LinearOrder R]
    (F : Set (FinFunc R)) (flags : TermFlags) : Set (Language R) :=
  {S | ∃ (L_a : ℕ → Type) (_ : ∀ k, Fintype (L_a k)) (m : ℕ) (_ : ∀ k ≥ m, IsEmpty (L_a k))
      (φ : FOSentence R circuitSig L_a flags),
    ∀ n : ℕ, ∃ (idx : Fin n → R) (interp : ∀ {k : ℕ}, L_a k → (Fin k → R) → R),
      (∀ {k : ℕ} (g : L_a k), (⟨k, interp g⟩ : FinFunc R) ∈ F) ∧
      ∀ x : Fin n → R,
        List.ofFn x ∈ S ↔
          φ.Realize (circuitStructure x)
            (fun {_} g args => interp g (fun j => idx (args j))) Fin.elim0}

/-- Membership characterization for `FORingExt`. -/
theorem mem_foringExt_iff {R : Type u} [CommRing R] [LinearOrder R]
    {F : Set (FinFunc R)} {flags : TermFlags} {S : Language R} :
    S ∈ FORingExt R F flags ↔
      ∃ (L_a : ℕ → Type) (_ : ∀ k, Fintype (L_a k)) (m : ℕ) (_ : ∀ k ≥ m, IsEmpty (L_a k))
        (φ : FOSentence R circuitSig L_a flags),
      ∀ n : ℕ, ∃ (idx : Fin n → R) (interp : ∀ {k : ℕ}, L_a k → (Fin k → R) → R),
        (∀ {k : ℕ} (g : L_a k), (⟨k, interp g⟩ : FinFunc R) ∈ F) ∧
        ∀ x : Fin n → R,
          List.ofFn x ∈ S ↔
            φ.Realize (circuitStructure x)
              (fun {_} g args => interp g (fun j => idx (args j))) Fin.elim0 := by
  rfl

/-- Pure `FO_R` class of sets of ranked `R`-structures over a fixed signature `σ`
(`arxiv_ringcircs.tex:785-786`). -/
def FORingStrucClass (R : Type u) [CommRing R] [LinearOrder R] (σ : MetafiniteSig)
    (flags : TermFlags) : Set (Set (RankedRStructure R σ)) :=
  {S | ∃ φ : FOSentence R σ (fun _ => Empty) flags,
    ∀ D : RankedRStructure R σ,
      D ∈ S ↔ φ.Realize D (fun g => nomatch g) Fin.elim0}

/-! ## Observation 2.32: Elimination of `MAX_R` (`FO_R = FO_R + MAX_R`) -/

section MaxElimination

/-- Wrap `k` existential quantifiers around a formula in `v + k` variables. -/
def exTuple {R : Type u} {σ : MetafiniteSig} {L_a : ℕ → Type} {flags : TermFlags} :
    ∀ (k : ℕ) {v : ℕ}, FOFormula R σ L_a flags (v + k) → FOFormula R σ L_a flags v
  | 0, _, φ => φ
  | k + 1, _, φ => exTuple k (.ex φ)

/-- Wrap `k` universal quantifiers around a formula in `v + k` variables. -/
def allTuple {R : Type u} {σ : MetafiniteSig} {L_a : ℕ → Type} {flags : TermFlags} :
    ∀ (k : ℕ) {v : ℕ}, FOFormula R σ L_a flags (v + k) → FOFormula R σ L_a flags v
  | 0, _, φ => φ
  | k + 1, _, φ => allTuple k (.all φ)

private theorem snoc_append_eq {α : Type*} {v k : ℕ} (env : Fin v → α)
    (tupInit : Fin k → α) (a : α) :
    Fin.snoc (Fin.append env tupInit) a = Fin.append env (Fin.snoc tupInit a) := by
  funext x
  refine Fin.addCases (m := v) (n := k + 1) (fun i => ?_) (fun j => ?_) x
  · have hcast : Fin.castAdd (k + 1) i = Fin.castSucc (Fin.castAdd k i) := rfl
    rw [Fin.append_left, hcast, Fin.snoc_castSucc, Fin.append_left]
  · refine Fin.lastCases ?_ (fun m => ?_) j
    · have hlast : Fin.natAdd v (Fin.last k) = Fin.last (v + k) := by ext; simp
      rw [Fin.append_right, Fin.snoc_last, hlast]
      exact Fin.snoc_last _ _
    · have hcast : Fin.natAdd v m.castSucc = Fin.castSucc (Fin.natAdd v m) := rfl
      rw [Fin.append_right, Fin.snoc_castSucc, hcast, Fin.snoc_castSucc, Fin.append_right]

theorem realize_exTuple {R : Type u} [CommRing R] [LinearOrder R]
    {σ : MetafiniteSig} {L_a : ℕ → Type} {flags : TermFlags} :
    ∀ (k : ℕ) {v : ℕ} (D : RankedRStructure R σ) (aux : AuxInterp R D.Carrier L_a)
      (env : Fin v → D.Carrier) (φ : FOFormula R σ L_a flags (v + k)),
      (exTuple k φ).Realize D aux env ↔
        ∃ tup : Fin k → D.Carrier, φ.Realize D aux (Fin.append env tup)
  | 0, _, D, aux, env, φ => by
    constructor
    · intro h
      refine ⟨Fin.elim0, ?_⟩
      have heq : Fin.append env Fin.elim0 = env := by
        funext i
        exact Fin.append_left env Fin.elim0 i
      rwa [heq]
    · rintro ⟨tup, h⟩
      have heq : Fin.append env tup = env := by
        funext i
        exact Fin.append_left env tup i
      rwa [heq] at h
  | k + 1, _, D, aux, env, φ => by
    simp only [exTuple, realize_exTuple k, FOFormula.Realize, snoc_append_eq]
    constructor
    · rintro ⟨tupInit, a, ha⟩
      exact ⟨Fin.snoc tupInit a, ha⟩
    · rintro ⟨tup, htup⟩
      refine ⟨fun i => tup i.castSucc, tup (Fin.last k), ?_⟩
      have hsnoc : Fin.snoc (α := fun _ => D.Carrier)
          (fun i : Fin k => tup i.castSucc) (tup (Fin.last k)) = tup := by
        funext j
        induction j using Fin.lastCases with
        | last => simp
        | cast m => simp
      rwa [hsnoc]

theorem realize_allTuple {R : Type u} [CommRing R] [LinearOrder R]
    {σ : MetafiniteSig} {L_a : ℕ → Type} {flags : TermFlags} :
    ∀ (k : ℕ) {v : ℕ} (D : RankedRStructure R σ) (aux : AuxInterp R D.Carrier L_a)
      (env : Fin v → D.Carrier) (φ : FOFormula R σ L_a flags (v + k)),
      (allTuple k φ).Realize D aux env ↔
        ∀ tup : Fin k → D.Carrier, φ.Realize D aux (Fin.append env tup)
  | 0, _, D, aux, env, φ => by
    constructor
    · intro h tup
      have heq : Fin.append env tup = env := by
        funext i
        exact Fin.append_left env tup i
      rwa [heq]
    · intro h
      have heq : Fin.append env Fin.elim0 = env := by
        funext i
        exact Fin.append_left env Fin.elim0 i
      rw [← heq]
      exact h Fin.elim0
  | k + 1, _, D, aux, env, φ => by
    simp only [allTuple, realize_allTuple k, FOFormula.Realize, snoc_append_eq]
    constructor
    · intro h tup
      have ha := h (fun i => tup i.castSucc) (tup (Fin.last k))
      have hsnoc : Fin.snoc (α := fun _ => D.Carrier)
          (fun i : Fin k => tup i.castSucc) (tup (Fin.last k)) = tup := by
        funext j
        induction j using Fin.lastCases with
        | last => simp
        | cast m => simp
      rwa [hsnoc] at ha
    · intro h tupInit a
      exact h (Fin.snoc tupInit a)

/-- Continuation-passing translator eliminating all `max` aggregators from a `foMaxFlags` number
term into pure `foFlags` formulae. -/
def transMaxTermCPS {R : Type u} [Zero R] {σ : MetafiniteSig} {L_a : ℕ → Type} {v : ℕ}
    (t : NumTerm R σ L_a foMaxFlags v)
    (K : ∀ {w : ℕ}, (Fin v → Fin w) → NumTerm R σ L_a foFlags w → FOFormula R σ L_a foFlags w) :
    FOFormula R σ L_a foFlags v :=
  match t with
  | .const c => K id (.const c)
  | .weightApp X args => K id (.weightApp X args)
  | .auxApp g args => K id (.auxApp g args)
  | .sign s =>
      transMaxTermCPS s (fun ρ s' => K ρ (.sign s'))
  | .add s₁ s₂ =>
      transMaxTermCPS s₁ (fun ρ₁ s₁' =>
        transMaxTermCPS (s₂.rename ρ₁) (fun ρ₂ s₂' =>
          K (ρ₂ ∘ ρ₁) (.add (s₁'.rename ρ₂) s₂')))
  | .mul s₁ s₂ =>
      transMaxTermCPS s₁ (fun ρ₁ s₁' =>
        transMaxTermCPS (s₂.rename ρ₁) (fun ρ₂ s₂' =>
          K (ρ₂ ∘ ρ₁) (.mul (s₁'.rename ρ₂) s₂')))
  | .cmpLt h _ _ => nomatch h
  | .sum h _ _ => nomatch h
  | .prod h _ _ => nomatch h
  | .max _ 0 body =>
      transMaxTermCPS (body : NumTerm R σ L_a foMaxFlags v) K
  | .max _ (m + 1) body =>
      let k := m + 1
      let emptyCarrier : FOFormula R σ L_a foFlags v :=
        .not (.ex (.idxEq (.var (Fin.last v)) (.var (Fin.last v))))
      let liftLeft : Fin (v + k) → Fin ((v + k) + k) := Fin.castAdd k
      let liftRight : Fin (v + k) → Fin ((v + k) + k) :=
        Fin.addCases (fun i => Fin.castAdd k (Fin.castAdd k i)) (fun j => Fin.natAdd (v + k) j)
      let notLtOther : FOFormula R σ L_a foFlags ((v + k) + k) :=
        transMaxTermCPS (body.rename liftLeft) (fun ρ₁ b₁ =>
          transMaxTermCPS ((body.rename liftRight).rename ρ₁) (fun ρ₂ b₂ =>
            .not (.numLt (b₁.rename ρ₂) b₂)))
      let isMaximal : FOFormula R σ L_a foFlags (v + k) := allTuple k notLtOther
      let bodyCont : FOFormula R σ L_a foFlags (v + k) :=
        transMaxTermCPS body (fun ρ b' => K (ρ ∘ Fin.castAdd k) b')
      .or (.and emptyCarrier (K id (.const 0)))
        (exTuple k (.and isMaximal bodyCont))
termination_by t.nodeSize
decreasing_by
  all_goals simp_wf
  all_goals simp [NumTerm.nodeSize]

private theorem realize_transMaxTermCPS {R : Type u} [CommRing R] [LinearOrder R]
    {σ : MetafiniteSig} {L_a : ℕ → Type} :
    ∀ (n : ℕ) {v : ℕ} (t : NumTerm R σ L_a foMaxFlags v) (_ : t.nodeSize ≤ n)
      (D : RankedRStructure R σ) (aux : AuxInterp R D.Carrier L_a)
      (env : Fin v → D.Carrier) (P : R → Prop)
      (K : ∀ {w : ℕ}, (Fin v → Fin w) → NumTerm R σ L_a foFlags w → FOFormula R σ L_a foFlags w)
      (_ : ∀ {w : ℕ} (ρ : Fin v → Fin w) (u : NumTerm R σ L_a foFlags w)
        (env' : Fin w → D.Carrier),
        (∀ i, env' (ρ i) = env i) →
        ((K ρ u).Realize D aux env' ↔ P (u.eval D aux env'))),
      (transMaxTermCPS t K).Realize D aux env ↔ P (t.eval D aux env)
  | 0, _, t, hn, _, _, _, _, _, _ => by
    cases t <;> simp [NumTerm.nodeSize] at hn
  | n + 1, v, t, hn, D, aux, env, P, K, hK => by
    cases t with
    | const c =>
      rw [transMaxTermCPS]
      exact hK id (.const c) env (fun _ => rfl)
    | weightApp X args =>
      rw [transMaxTermCPS]
      exact hK id (.weightApp X args) env (fun _ => rfl)
    | auxApp g args =>
      rw [transMaxTermCPS]
      exact hK id (.auxApp g args) env (fun _ => rfl)
    | sign s =>
      rw [transMaxTermCPS]
      simp only [NumTerm.nodeSize] at hn
      exact realize_transMaxTermCPS n s (by omega) D aux env
        (fun r => P (signFromOrder R r)) (fun ρ s' => K ρ (.sign s'))
        (fun ρ s' env' henv' => hK ρ (.sign s') env' henv')
    | add s₁ s₂ =>
      rw [transMaxTermCPS]
      simp only [NumTerm.nodeSize] at hn
      refine realize_transMaxTermCPS n s₁ (by omega) D aux env
        (fun r₁ => P (r₁ + s₂.eval D aux env)) _ ?_
      intro w₁ ρ₁ s₁' env₁ henv₁
      have hs₂ : (s₂.rename ρ₁).eval D aux env₁ = s₂.eval D aux env := by
        rw [NumTerm.eval_rename]
        congr 1
        funext i
        exact henv₁ i
      rw [← hs₂]
      refine realize_transMaxTermCPS n (s₂.rename ρ₁) (by simp; omega) D aux env₁
        (fun r₂ => P (s₁'.eval D aux env₁ + r₂)) _ ?_
      intro w₂ ρ₂ s₂' env₂ henv₂
      have hs₁' : (s₁'.rename ρ₂).eval D aux env₂ = s₁'.eval D aux env₁ := by
        rw [NumTerm.eval_rename]
        congr 1
        funext i
        exact henv₂ i
      rw [← hs₁']
      exact hK (ρ₂ ∘ ρ₁) (.add (s₁'.rename ρ₂) s₂') env₂
        (fun i => (henv₂ (ρ₁ i)).trans (henv₁ i))
    | mul s₁ s₂ =>
      rw [transMaxTermCPS]
      simp only [NumTerm.nodeSize] at hn
      refine realize_transMaxTermCPS n s₁ (by omega) D aux env
        (fun r₁ => P (r₁ * s₂.eval D aux env)) _ ?_
      intro w₁ ρ₁ s₁' env₁ henv₁
      have hs₂ : (s₂.rename ρ₁).eval D aux env₁ = s₂.eval D aux env := by
        rw [NumTerm.eval_rename]
        congr 1
        funext i
        exact henv₁ i
      rw [← hs₂]
      refine realize_transMaxTermCPS n (s₂.rename ρ₁) (by simp; omega) D aux env₁
        (fun r₂ => P (s₁'.eval D aux env₁ * r₂)) _ ?_
      intro w₂ ρ₂ s₂' env₂ henv₂
      have hs₁' : (s₁'.rename ρ₂).eval D aux env₂ = s₁'.eval D aux env₁ := by
        rw [NumTerm.eval_rename]
        congr 1
        funext i
        exact henv₂ i
      rw [← hs₁']
      exact hK (ρ₂ ∘ ρ₁) (.mul (s₁'.rename ρ₂) s₂') env₂
        (fun i => (henv₂ (ρ₁ i)).trans (henv₁ i))
    | cmpLt h _ _ => nomatch h
    | sum h _ _ => nomatch h
    | prod h _ _ => nomatch h
    | max hmax k body =>
      cases k with
      | zero =>
        rw [transMaxTermCPS]
        simp only [NumTerm.nodeSize] at hn
        have hbody : (body : NumTerm R σ L_a foMaxFlags v).eval D aux env =
            (NumTerm.max hmax 0 body).eval D aux env := by
          simp only [NumTerm.eval, finMaxVal]
          have hne : (Finset.univ : Finset (Fin 0 → D.Carrier)).Nonempty :=
            ⟨Fin.elim0, Finset.mem_univ _⟩
          split_ifs
          have himg : (Finset.univ : Finset (Fin 0 → D.Carrier)).image
              (fun tup => body.eval D aux (Fin.append env tup)) =
              {(body : NumTerm R σ L_a foMaxFlags v).eval D aux env} := by
            ext r
            simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨tup, rfl⟩
              congr 1
              funext x
              exact Fin.append_left env tup x
            · rintro rfl
              refine ⟨Fin.elim0, ?_⟩
              congr 1
              funext x
              exact Fin.append_left env Fin.elim0 x
          exact (Finset.max'_singleton _).symm.trans (by congr 1; exact himg.symm)
        rw [← hbody]
        exact realize_transMaxTermCPS n (body : NumTerm R σ L_a foMaxFlags v) (by omega)
          D aux env P K hK
      | succ m =>
        rw [transMaxTermCPS]
        simp only [NumTerm.nodeSize] at hn
        let k := m + 1
        dsimp only [FOFormula.Realize]
        by_cases hempty : IsEmpty D.Carrier
        · have hnotEx : ¬ ∃ a : D.Carrier,
              IndexTerm.eval D (Fin.snoc env a) (IndexTerm.var (Fin.last v)) =
                IndexTerm.eval D (Fin.snoc env a) (IndexTerm.var (Fin.last v)) :=
            fun ⟨a, _⟩ => hempty.false a
          have hnoTup : ¬ ∃ tup : Fin k → D.Carrier, True :=
            fun ⟨tup, _⟩ => hempty.false (tup 0)
          have hmaxZero : (NumTerm.max hmax k body).eval D aux env = 0 := by
            simp only [NumTerm.eval, finMaxVal]
            split_ifs with hcond
            · obtain ⟨tup, -⟩ := hcond
              exact (hempty.false (tup 0)).elim
            · rfl
          rw [hmaxZero]
          constructor
          · rintro (⟨-, hK0⟩ | hex)
            · exact (hK id (.const 0) env (fun _ => rfl)).mp hK0
            · rw [realize_exTuple] at hex
              obtain ⟨tup, -⟩ := hex
              exact absurd ⟨tup, trivial⟩ hnoTup
          · intro hP0
            exact Or.inl ⟨hnotEx, (hK id (.const 0) env (fun _ => rfl)).mpr hP0⟩
        · rw [not_isEmpty_iff] at hempty
          obtain ⟨a₀⟩ := hempty
          have hexSelf : ∃ a : D.Carrier,
              IndexTerm.eval D (Fin.snoc env a) (IndexTerm.var (Fin.last v)) =
                IndexTerm.eval D (Fin.snoc env a) (IndexTerm.var (Fin.last v)) :=
            ⟨a₀, rfl⟩
          have hneUniv : (Finset.univ : Finset (Fin k → D.Carrier)).Nonempty :=
            ⟨fun _ => a₀, Finset.mem_univ _⟩
          let valFn : (Fin k → D.Carrier) → R :=
            fun tup => body.eval D aux (Fin.append env tup)
          have hmaxEq : (NumTerm.max hmax k body).eval D aux env =
              ((Finset.univ : Finset (Fin k → D.Carrier)).image valFn).max'
                (hneUniv.image valFn) := by
            simp [NumTerm.eval, finMaxVal, hneUniv, valFn]
          set M := ((Finset.univ : Finset (Fin k → D.Carrier)).image valFn).max'
            (hneUniv.image valFn)
          rw [hmaxEq]
          -- Helper characterizing `isMaximal` and `bodyCont` at each `tup`
          have hbranch : ∀ tup : Fin k → D.Carrier,
              ((FOFormula.and
                (allTuple k
                  (transMaxTermCPS (body.rename (Fin.castAdd k)) (fun ρ₁ b₁ =>
                    transMaxTermCPS
                      ((body.rename
                          (Fin.addCases (fun i => Fin.castAdd k (Fin.castAdd k i))
                            (fun j => Fin.natAdd (v + k) j))).rename ρ₁)
                      (fun ρ₂ b₂ => .not (.numLt (b₁.rename ρ₂) b₂)))))
                (transMaxTermCPS body (fun ρ b' => K (ρ ∘ Fin.castAdd k) b'))).Realize D aux
                (Fin.append env tup)) ↔
              (∀ tup' : Fin k → D.Carrier, ¬ (valFn tup < valFn tup')) ∧ P (valFn tup) := by
            intro tup
            dsimp only [FOFormula.Realize]
            rw [realize_allTuple]
            have hcont : (transMaxTermCPS body (fun ρ b' => K (ρ ∘ Fin.castAdd k) b')).Realize
                D aux (Fin.append env tup) ↔ P (valFn tup) := by
              refine realize_transMaxTermCPS n body (by omega) D aux (Fin.append env tup) P _ ?_
              intro w ρ b' env' henv'
              refine hK (ρ ∘ Fin.castAdd k) b' env' fun i => ?_
              exact (henv' (Fin.castAdd k i)).trans (Fin.append_left env tup i)
            have hcmp : ∀ tup' : Fin k → D.Carrier,
                (transMaxTermCPS (body.rename (Fin.castAdd k)) (fun ρ₁ b₁ =>
                  transMaxTermCPS
                    ((body.rename
                        (Fin.addCases (fun i => Fin.castAdd k (Fin.castAdd k i))
                          (fun j => Fin.natAdd (v + k) j))).rename ρ₁)
                    (fun ρ₂ b₂ => .not (.numLt (b₁.rename ρ₂) b₂)))).Realize D aux
                  (Fin.append (Fin.append env tup) tup') ↔
                ¬ (valFn tup < valFn tup') := by
              intro tup'
              let env2 := Fin.append (Fin.append env tup) tup'
              have hL : (body.rename (Fin.castAdd k)).eval D aux env2 = valFn tup := by
                rw [NumTerm.eval_rename]
                congr 1
                funext x
                exact Fin.append_left (Fin.append env tup) tup' x
              let liftR : Fin (v + k) → Fin ((v + k) + k) :=
                Fin.addCases (fun i => Fin.castAdd k (Fin.castAdd k i))
                  (fun j => Fin.natAdd (v + k) j)
              have hR : (body.rename liftR).eval D aux env2 = valFn tup' := by
                rw [NumTerm.eval_rename]
                congr 1
                funext x
                induction x using Fin.addCases with
                | left i =>
                  simp only [Function.comp_apply, liftR, Fin.addCases_left, env2,
                    Fin.append_left]
                | right j =>
                  simp only [Function.comp_apply, liftR, Fin.addCases_right, env2,
                    Fin.append_right]
              rw [← hL, ← hR]
              refine realize_transMaxTermCPS n (body.rename (Fin.castAdd k))
                (by simp; omega) D aux env2
                (fun r₁ => ¬ (r₁ < (body.rename liftR).eval D aux env2)) _ ?_
              intro w₁ ρ₁ b₁ env₁' henv₁'
              have hR₁ : ((body.rename liftR).rename ρ₁).eval D aux env₁' =
                  (body.rename liftR).eval D aux env2 := by
                rw [NumTerm.eval_rename]
                congr 1
                funext z
                exact henv₁' z
              rw [← hR₁]
              refine realize_transMaxTermCPS n ((body.rename liftR).rename ρ₁)
                (by simp; omega) D aux env₁'
                (fun r₂ => ¬ (b₁.eval D aux env₁' < r₂)) _ ?_
              intro w₂ ρ₂ b₂ env₂' henv₂'
              have hb₁ : (b₁.rename ρ₂).eval D aux env₂' = b₁.eval D aux env₁' := by
                rw [NumTerm.eval_rename]
                congr 1
                funext z
                exact henv₂' z
              simp only [FOFormula.Realize, hb₁]
            exact and_congr (forall_congr' hcmp) hcont
          constructor
          · rintro (⟨hfalse, -⟩ | hex)
            · exact absurd hexSelf hfalse
            · rw [realize_exTuple] at hex
              obtain ⟨tup, htup⟩ := hex
              rw [hbranch tup] at htup
              obtain ⟨hmaxTup, hPtup⟩ := htup
              have heqM : valFn tup = M := by
                apply le_antisymm
                · exact Finset.le_max' _ _ (Finset.mem_image_of_mem valFn (Finset.mem_univ tup))
                · rw [Finset.max'_le_iff]
                  intro y hy
                  obtain ⟨tup', -, rfl⟩ := Finset.mem_image.mp hy
                  exact not_lt.mp (hmaxTup tup')
              rwa [← heqM]
          · intro hPM
            right
            rw [realize_exTuple]
            have hmemM := Finset.max'_mem
              ((Finset.univ : Finset (Fin k → D.Carrier)).image valFn) (hneUniv.image valFn)
            obtain ⟨tup₀, -, htup₀⟩ := Finset.mem_image.mp hmemM
            refine ⟨tup₀, (hbranch tup₀).mpr ⟨?_, ?_⟩⟩
            · intro tup'
              rw [htup₀]
              exact not_lt.mpr
                (Finset.le_max' _ _ (Finset.mem_image_of_mem valFn (Finset.mem_univ tup')))
            · rwa [htup₀]

/-- Eliminate all occurrences of `MAX_R` from an `FO_R + MAX_R` formula, producing a pure `FO_R`
formula over the same signature and auxiliary symbols (Observation 2.32,
`arxiv_ringcircs.tex:816-822`). -/
def elimMaxFormula {R : Type u} [Zero R] {σ : MetafiniteSig} {L_a : ℕ → Type} :
    ∀ {v : ℕ}, FOFormula R σ L_a foMaxFlags v → FOFormula R σ L_a foFlags v
  | _, .idxEq h₁ h₂ => .idxEq h₁ h₂
  | _, .idxLt h₁ h₂ => .idxLt h₁ h₂
  | _, .relApp P args => .relApp P args
  | _, .numEq t₁ t₂ =>
      transMaxTermCPS t₁ (fun ρ₁ s₁ =>
        transMaxTermCPS (t₂.rename ρ₁) (fun ρ₂ s₂ =>
          .numEq (s₁.rename ρ₂) s₂))
  | _, .numLt t₁ t₂ =>
      transMaxTermCPS t₁ (fun ρ₁ s₁ =>
        transMaxTermCPS (t₂.rename ρ₁) (fun ρ₂ s₂ =>
          .numLt (s₁.rename ρ₂) s₂))
  | _, .not φ => .not (elimMaxFormula φ)
  | _, .and φ ψ => .and (elimMaxFormula φ) (elimMaxFormula ψ)
  | _, .or φ ψ => .or (elimMaxFormula φ) (elimMaxFormula ψ)
  | _, .imp φ ψ => .imp (elimMaxFormula φ) (elimMaxFormula ψ)
  | _, .iff φ ψ => .iff (elimMaxFormula φ) (elimMaxFormula ψ)
  | _, .ex φ => .ex (elimMaxFormula φ)
  | _, .all φ => .all (elimMaxFormula φ)

/-- `elimMaxFormula φ` is semantically equivalent to `φ` on every ranked `R`-structure `D`. -/
theorem realize_elimMaxFormula {R : Type u} [CommRing R] [LinearOrder R]
    {σ : MetafiniteSig} {L_a : ℕ → Type} {v : ℕ}
    (D : RankedRStructure R σ) (aux : AuxInterp R D.Carrier L_a)
    (env : Fin v → D.Carrier) (φ : FOFormula R σ L_a foMaxFlags v) :
    (elimMaxFormula φ).Realize D aux env ↔ φ.Realize D aux env := by
  induction φ with
  | idxEq _ _ | idxLt _ _ | relApp _ _ => rfl
  | numEq t₁ t₂ =>
    dsimp only [elimMaxFormula, FOFormula.Realize]
    refine realize_transMaxTermCPS t₁.nodeSize t₁ le_rfl D aux env
      (fun r₁ => r₁ = t₂.eval D aux env) _ ?_
    intro w₁ ρ₁ s₁ env₁ henv₁
    have ht₂ : (t₂.rename ρ₁).eval D aux env₁ = t₂.eval D aux env := by
      rw [NumTerm.eval_rename]
      congr 1
      funext i
      exact henv₁ i
    rw [← ht₂]
    refine realize_transMaxTermCPS (t₂.rename ρ₁).nodeSize (t₂.rename ρ₁) le_rfl D aux env₁
      (fun r₂ => s₁.eval D aux env₁ = r₂) _ ?_
    intro w₂ ρ₂ s₂ env₂ henv₂
    have hs₁ : (s₁.rename ρ₂).eval D aux env₂ = s₁.eval D aux env₁ := by
      rw [NumTerm.eval_rename]
      congr 1
      funext i
      exact henv₂ i
    simp only [FOFormula.Realize, hs₁]
  | numLt t₁ t₂ =>
    dsimp only [elimMaxFormula, FOFormula.Realize]
    refine realize_transMaxTermCPS t₁.nodeSize t₁ le_rfl D aux env
      (fun r₁ => r₁ < t₂.eval D aux env) _ ?_
    intro w₁ ρ₁ s₁ env₁ henv₁
    have ht₂ : (t₂.rename ρ₁).eval D aux env₁ = t₂.eval D aux env := by
      rw [NumTerm.eval_rename]
      congr 1
      funext i
      exact henv₁ i
    rw [← ht₂]
    refine realize_transMaxTermCPS (t₂.rename ρ₁).nodeSize (t₂.rename ρ₁) le_rfl D aux env₁
      (fun r₂ => s₁.eval D aux env₁ < r₂) _ ?_
    intro w₂ ρ₂ s₂ env₂ henv₂
    have hs₁ : (s₁.rename ρ₂).eval D aux env₂ = s₁.eval D aux env₁ := by
      rw [NumTerm.eval_rename]
      congr 1
      funext i
      exact henv₂ i
    simp only [FOFormula.Realize, hs₁]
  | not φ ih => exact not_congr (ih env)
  | and φ ψ ih₁ ih₂ => exact and_congr (ih₁ env) (ih₂ env)
  | or φ ψ ih₁ ih₂ => exact or_congr (ih₁ env) (ih₂ env)
  | imp φ ψ ih₁ ih₂ => exact imp_congr (ih₁ env) (ih₂ env)
  | iff φ ψ ih₁ ih₂ => exact iff_congr (ih₁ env) (ih₂ env)
  | ex φ ih =>
    exact exists_congr fun a => ih (Fin.snoc env a)
  | all φ ih =>
    exact forall_congr' fun a => ih (Fin.snoc env a)

/-- Pure `FO_R` embeds into `FO_R + MAX_R` by casting flags. -/
def castFoToMaxTerm {R : Type u} {σ : MetafiniteSig} {L_a : ℕ → Type} :
    ∀ {v : ℕ}, NumTerm R σ L_a foFlags v → NumTerm R σ L_a foMaxFlags v
  | _, .const c => .const c
  | _, .weightApp X args => .weightApp X args
  | _, .auxApp g args => .auxApp g args
  | _, .add t₁ t₂ => .add (castFoToMaxTerm t₁) (castFoToMaxTerm t₂)
  | _, .mul t₁ t₂ => .mul (castFoToMaxTerm t₁) (castFoToMaxTerm t₂)
  | _, .sign t => .sign (castFoToMaxTerm t)
  | _, .cmpLt h _ _ => nomatch h
  | _, .sum h _ _ => nomatch h
  | _, .prod h _ _ => nomatch h
  | _, .max h _ _ => nomatch h

/-- Embed a pure `FO_R` formula into `FO_R + MAX_R`. -/
def castFoToMaxFormula {R : Type u} {σ : MetafiniteSig} {L_a : ℕ → Type} :
    ∀ {v : ℕ}, FOFormula R σ L_a foFlags v → FOFormula R σ L_a foMaxFlags v
  | _, .idxEq h₁ h₂ => .idxEq h₁ h₂
  | _, .idxLt h₁ h₂ => .idxLt h₁ h₂
  | _, .relApp P args => .relApp P args
  | _, .numEq t₁ t₂ => .numEq (castFoToMaxTerm t₁) (castFoToMaxTerm t₂)
  | _, .numLt t₁ t₂ => .numLt (castFoToMaxTerm t₁) (castFoToMaxTerm t₂)
  | _, .not φ => .not (castFoToMaxFormula φ)
  | _, .and φ ψ => .and (castFoToMaxFormula φ) (castFoToMaxFormula ψ)
  | _, .or φ ψ => .or (castFoToMaxFormula φ) (castFoToMaxFormula ψ)
  | _, .imp φ ψ => .imp (castFoToMaxFormula φ) (castFoToMaxFormula ψ)
  | _, .iff φ ψ => .iff (castFoToMaxFormula φ) (castFoToMaxFormula ψ)
  | _, .ex φ => .ex (castFoToMaxFormula φ)
  | _, .all φ => .all (castFoToMaxFormula φ)

private theorem eval_castFoToMaxTerm {R : Type u} [CommRing R] [LinearOrder R]
    {σ : MetafiniteSig} {L_a : ℕ → Type} {v : ℕ}
    (D : RankedRStructure R σ) (aux : AuxInterp R D.Carrier L_a)
    (env : Fin v → D.Carrier) (t : NumTerm R σ L_a foFlags v) :
    (castFoToMaxTerm t).eval D aux env = t.eval D aux env := by
  induction t with
  | const _ | weightApp _ _ | auxApp _ _ => rfl
  | add _ _ ih₁ ih₂ => simp [castFoToMaxTerm, NumTerm.eval, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp [castFoToMaxTerm, NumTerm.eval, ih₁, ih₂]
  | sign _ ih => simp [castFoToMaxTerm, NumTerm.eval, ih]
  | cmpLt h _ _ | sum h _ _ | prod h _ _ | max h _ _ => nomatch h

theorem realize_castFoToMaxFormula {R : Type u} [CommRing R] [LinearOrder R]
    {σ : MetafiniteSig} {L_a : ℕ → Type} {v : ℕ}
    (D : RankedRStructure R σ) (aux : AuxInterp R D.Carrier L_a)
    (env : Fin v → D.Carrier) (φ : FOFormula R σ L_a foFlags v) :
    (castFoToMaxFormula φ).Realize D aux env ↔ φ.Realize D aux env := by
  induction φ with
  | idxEq _ _ | idxLt _ _ | relApp _ _ => rfl
  | numEq t₁ t₂ => simp [castFoToMaxFormula, FOFormula.Realize, eval_castFoToMaxTerm]
  | numLt t₁ t₂ => simp [castFoToMaxFormula, FOFormula.Realize, eval_castFoToMaxTerm]
  | not _ ih => exact not_congr (ih env)
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ env) (ih₂ env)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ env) (ih₂ env)
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ env) (ih₂ env)
  | iff _ _ ih₁ ih₂ => exact iff_congr (ih₁ env) (ih₂ env)
  | ex _ ih => exact exists_congr fun a => ih (Fin.snoc env a)
  | all _ ih => exact forall_congr' fun a => ih (Fin.snoc env a)

/-- **Observation 2.32** (`arxiv_ringcircs.tex:816-822`, structure-class form):
`FO_R = FO_R + MAX_R` over every signature `σ` and every linearly ordered commutative ring `R`. -/
theorem foRing_eq_foRingMax_struc (R : Type u) [CommRing R] [LinearOrder R] (σ : MetafiniteSig) :
    FORingStrucClass R σ foFlags = FORingStrucClass R σ foMaxFlags := by
  ext S
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨castFoToMaxFormula φ, fun D => ?_⟩
    rw [realize_castFoToMaxFormula]
    exact hφ D
  · rintro ⟨φ, hφ⟩
    refine ⟨elimMaxFormula φ, fun D => ?_⟩
    rw [realize_elimMaxFormula]
    exact hφ D

/-- **Observation 2.32** (`arxiv_ringcircs.tex:816-822`, language-class form with extensions `F`):
`FO_R[F] = FO_R[F] + MAX_R` for any function family `F`. -/
theorem foRing_eq_foRingMax (R : Type u) [CommRing R] [LinearOrder R] (F : Set (FinFunc R)) :
    FORingExt R F foFlags = FORingExt R F foMaxFlags := by
  ext S
  constructor
  · rintro ⟨L_a, hfin, m, hemp, φ, hφ⟩
    refine ⟨L_a, hfin, m, hemp, castFoToMaxFormula φ, fun n => ?_⟩
    obtain ⟨idx, interp, hF, hx⟩ := hφ n
    refine ⟨idx, interp, hF, fun x => ?_⟩
    rw [realize_castFoToMaxFormula]
    exact hx x
  · rintro ⟨L_a, hfin, m, hemp, φ, hφ⟩
    refine ⟨L_a, hfin, m, hemp, elimMaxFormula φ, fun n => ?_⟩
    obtain ⟨idx, interp, hF, hx⟩ := hφ n
    refine ⟨idx, interp, hF, fun x => ?_⟩
    rw [realize_elimMaxFormula]
    exact hx x

end MaxElimination

end Papers.arxiv_2302_13764
