module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liye Guo, Deivid Vale, "Analyzing Innermost
   Runtime Complexity Through Tuple Interpretations", arXiv:2303.13256,
   https://arxiv.org/abs/2303.13256, DOI: https://doi.org/10.4204/EPTCS.376.5. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2303_13256.TupleAlgebra
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Polynomial Bounds for Innermost Runtime Complexity (`arXiv:2303.13256`, §4)

This module formalizes Section 4 (*Polynomial Bounds for Innermost Runtime Complexity*,
`main.tex:1511–1797`) of Liye Guo and Deivid Vale, *"Analyzing Innermost Runtime Complexity
Through Tuple Interpretations"* (`arXiv:2303.13256`, EPTCS 376, pp. 34–48, 2023), under
standard Lean axioms.

## Main definitions

* `Papers.«arxiv-2303.13256».natTupleKey`: canonical `ℕ`-tuple sort interpretation key
  `J_B(ι) = (ℕ^{K[ι]}, ⊒)` with `K[ι] ≥ 1` (`main.tex:1098–1106`, `1538–1542`).
* `Papers.«arxiv-2303.13256».IsLinearlyBoundedSize`,
  `Papers.«arxiv-2303.13256».IsAdditiveSize`,
  `Papers.«arxiv-2303.13256».IsLogarithmicallyBoundedSize`,
  `Papers.«arxiv-2303.13256».IsPolynomiallyBoundedSize`: Definition 10
  (`def:size-int-add-lin-bounded`, `main.tex:1571–1592`) and its logarithmic and polynomial
  counterparts.
* `Papers.«arxiv-2303.13256».IsAdditiveInterp`: Definition 11 (`def:additive-int`,
  `main.tex:1665–1669`).
* `Papers.«arxiv-2303.13256».IsLinearlyBoundedCost`,
  `Papers.«arxiv-2303.13256».IsAdditiveCost`,
  `Papers.«arxiv-2303.13256».IsPolynomiallyBoundedCost`: Definition 12 (`def:cost-tuple-bounds`,
  `main.tex:1677–1689`).
* `Papers.«arxiv-2303.13256».HasBigOBound`: discrete asymptotic `𝒪(g(n))` upper bound on an
  `ℕ∞`-valued complexity function (`(∀ n, f n ≠ ⊤) ∧ ∃ C N₀, 0 < C ∧ ∀ n ≥ N₀, f n ≤ C * g n`).

## Main results

* `Papers.«arxiv-2303.13256».additive_constructors_data_size_bound` and
  `Papers.«arxiv-2303.13256».linearlyBounded_constructors_data_size_bound`: Lemma 7(i)–(ii)
  (`lemma:add-linear-size-bounds`, `main.tex:1613–1633`), plus exponential sharpness witness
  `Papers.«arxiv-2303.13256».linearlyBounded_sharpness_add` (`main.tex:1634–1650`).
* `Papers.«arxiv-2303.13256».irc_isBigO_log`,
  `Papers.«arxiv-2303.13256».irc_isBigO_linear`,
  `Papers.«arxiv-2303.13256».irc_isBigO_pow`, and
  `Papers.«arxiv-2303.13256».irc_isBigO_poly`: Lemma 8(i)–(iii)
  (`lemma:int-bounds-imply-irc-bounds`, `main.tex:1697–1717`), establishing `𝒪(log n)`, `𝒪(n)`,
  and `𝒪(n^k)` upper bounds on `irc_R(n)` for compatible constructor TRSs (and TRSs with
  zero-cost normal forms) with zero-cost constructors over finite signatures.
-/

public section

namespace Papers.arxiv_2303_13256

open PaperLib

universe u v w

/-! ### `ℕ`-tuple sort interpretation keys and uncurried component evaluation (§4.1) -/

/-- Canonical `ℕ`-tuple sort interpretation key `J_B(ι) = (ℕ^{K[ι]}, ⊒)` (`main.tex:1098–1106`,
`1538–1542`), ordered componentwise by `x ⊒ y ↔ ∀ j, x_j ≥ y_j` with minimum `0`. -/
abbrev natTupleKey {B : Type u} (K : B → ℕ) (_hK : ∀ ι : B, 1 ≤ K ι) : InterpKey.{u, 0} B where
  carrier ι := Fin (K ι) → ℕ
  qoset ι :=
    PaperLib.TermRewriting.QuasiOrderedSetWithMin.mkOfBot
      (fun x y ↦ ∀ j : Fin (K ι), x j ≥ y j)
      (fun _ ↦ 0)
      (fun _ _ ↦ le_rfl)
      (fun h₁ h₂ j ↦ le_trans (h₂ j) (h₁ j))
      (fun _ _ ↦ Nat.zero_le _)

section NatTupleComponents

variable {B : Type u} {K : B → ℕ} {hK : ∀ ι : B, 1 ≤ K ι}

@[simp]
theorem natTupleKey_ge_iff (ι : B) (x y : Fin (K ι) → ℕ) :
    ((natTupleKey K hK).qoset ι).ge x y ↔ ∀ j : Fin (K ι), x j ≥ y j :=
  Iff.rfl

@[simp]
theorem natTupleKey_bot_apply (ι : B) (j : Fin (K ι)) :
    ((natTupleKey K hK).qoset ι).bot j = 0 :=
  rfl

/-- Uncurried tuple `(x₁, …, xₘ) ∈ ℕ^{K[ι₁]} × ⋯ × ℕ^{K[ιₘ]}` of input size arguments for a
curried argument sort list `[ι₁, …, ιₘ]` (`main.tex:1554–1569`). -/
abbrev ArgSizeTuple (K : B → ℕ) : List B → Type u
  | [] => PUnit.{u + 1}
  | ι :: rest => (Fin (K ι) → ℕ) × ArgSizeTuple K rest

/-- Total coordinate sum `∑_{i = 1}^m ∑_{j = 1}^{K[ιᵢ]} x_{ij}` of an `ArgSizeTuple`
(`main.tex:1580, 1589`). -/
@[expose]
def argSizeSum {K : B → ℕ} : ∀ {args : List B}, ArgSizeTuple K args → ℕ
  | [], _ => 0
  | _ :: _, (x, rest) => (∑ j, x j) + argSizeSum rest

@[simp]
theorem argSizeSum_nil (u : ArgSizeTuple K []) : argSizeSum u = 0 :=
  rfl

@[simp]
theorem argSizeSum_cons {ι : B} {rest : List B}
    (x : Fin (K ι) → ℕ) (tail : ArgSizeTuple K rest) :
    argSizeSum (args := ι :: rest) (x, tail) = (∑ j, x j) + argSizeSum tail :=
  rfl

@[simp]
theorem argSizeSum_unit : argSizeSum (K := K) (args := []) PUnit.unit = 0 :=
  rfl

/-- Total number of scalar `ℕ` coordinates `∑_{i = 1}^m K[ιᵢ]` in `ArgSizeTuple K args`. -/
@[expose]
def argCoordCount (K : B → ℕ) : List B → ℕ
  | [] => 0
  | ι :: rest => K ι + argCoordCount K rest

/-- Pointwise coordinate upper bound `AllCoordsLe xs M`: every coordinate `x_{ij}` in `xs`
satisfies `x_{ij} ≤ M`. -/
@[expose]
def AllCoordsLe {K : B → ℕ} : ∀ {args : List B}, ArgSizeTuple K args → ℕ → Prop
  | [], _, _ => True
  | _ :: _, (x, rest), M => (∀ j, x j ≤ M) ∧ AllCoordsLe rest M

/-- Elementary monotonicity of `Finset.sum` on `ℕ`. -/
theorem finset_sum_le_sum_nat {α : Type*} (s : Finset α)
    {f g : α → ℕ} (h : ∀ x ∈ s, f x ≤ g x) :
    (∑ x ∈ s, f x) ≤ ∑ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact Nat.add_le_add (h a (Finset.mem_insert_self a s'))
      (ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx))

/-- Elementary single-term lower bound on `Finset.sum` over `ℕ`. -/
theorem finset_single_le_sum_nat {α : Type*} (s : Finset α)
    (f : α → ℕ) {a : α} (ha : a ∈ s) :
    f a ≤ ∑ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => cases ha
  | @insert b s' hb ih =>
    rw [Finset.sum_insert hb]
    rcases Finset.mem_insert.mp ha with rfl | hmem
    · omega
    · have := ih hmem
      omega

/-- Under `AllCoordsLe xs M`, `argSizeSum xs ≤ argCoordCount K args * M`. -/
theorem argSizeSum_le_of_allCoordsLe {K : B → ℕ} :
    ∀ {args : List B} {xs : ArgSizeTuple K args} {M : ℕ},
      AllCoordsLe xs M → argSizeSum xs ≤ argCoordCount K args * M
  | [], _, _, _ => by simp [argCoordCount]
  | ι :: rest, (x, tail), M, ⟨hx, htail⟩ => by
    have h₁ : (∑ j : Fin (K ι), x j) ≤ K ι * M := by
      calc
        (∑ j : Fin (K ι), x j) ≤ ∑ _j : Fin (K ι), M :=
          finset_sum_le_sum_nat Finset.univ fun j _ ↦ hx j
        _ = K ι * M := by simp
    have h₂ := argSizeSum_le_of_allCoordsLe htail
    dsimp [argCoordCount]
    rw [Nat.add_mul]
    exact Nat.add_le_add h₁ h₂

/-- Evaluate a curried size function `f^s ∈ S_σ` on `xs = (x₁, …, xₘ)` to obtain the output
tuple `(f^s_1(xs), …, f^s_{K[κ]}(xs)) ∈ ℕ^{K[κ]}` (`main.tex:1564–1569`). -/
@[expose]
def evalSize :
    ∀ {σ : SimpleType B},
      SizeCarrier (natTupleKey K hK) σ → ArgSizeTuple K σ.argSorts →
      (Fin (K σ.targetSort) → ℕ)
  | .base _, s, _ => s
  | .arrow _ τ, f, (x, rest) => evalSize (σ := τ) (f x) rest

@[simp]
theorem evalSize_base {κ : B}
    (s : SizeCarrier (natTupleKey K hK) (.base κ)) (u : ArgSizeTuple K []) :
    evalSize (hK := hK) (σ := .base κ) s u = s :=
  rfl

@[simp]
theorem evalSize_arrow {ι : B} {τ : SimpleType B}
    (f : SizeCarrier (natTupleKey K hK) (.arrow ι τ))
    (x : Fin (K ι) → ℕ) (rest : ArgSizeTuple K τ.argSorts) :
    evalSize (hK := hK) (σ := .arrow ι τ) f (x, rest) = evalSize (f x) rest :=
  rfl

/-- Extract the `m + 1` numeric cost components `[e₀, e₁(x₁), …, eₘ(x₁, …, xₘ)]` of a cost
tuple `f^c ∈ C_σ` written in full form (1) (`eq:cost-tuple-full-form`, `main.tex:1276–1284`). -/
@[expose]
def evalCostComponents :
    ∀ {σ : SimpleType B},
      CostCarrier (natTupleKey K hK) σ → ArgSizeTuple K σ.argSorts → List ℕ
  | .base _, c, _ => [c.cost]
  | .arrow _ _, c, (x, rest) => c.cost :: evalCostComponents (c.size x) rest

@[simp]
theorem evalCostComponents_base {κ : B}
    (c : CostCarrier (natTupleKey K hK) (.base κ)) (u : ArgSizeTuple K []) :
    evalCostComponents (hK := hK) (σ := .base κ) c u = [c.cost] :=
  rfl

@[simp]
theorem evalCostComponents_arrow {ι : B} {τ : SimpleType B}
    (c : CostCarrier (natTupleKey K hK) (.arrow ι τ))
    (x : Fin (K ι) → ℕ) (rest : ArgSizeTuple K τ.argSorts) :
    evalCostComponents (hK := hK) (σ := .arrow ι τ) c (x, rest) =
      c.cost :: evalCostComponents (c.size x) rest :=
  rfl

/-- Length of `evalCostComponents fc xs` is `σ.arityLen + 1`. -/
theorem length_evalCostComponents {σ : SimpleType B}
    (fc : CostCarrier (natTupleKey K hK) σ) (xs : ArgSizeTuple K σ.argSorts) :
    (evalCostComponents fc xs).length = σ.arityLen + 1 := by
  induction σ with
  | base _ => rfl
  | arrow _ τ ih =>
    rcases xs with ⟨x, rest⟩
    simp only [evalCostComponents_arrow, List.length_cons]
    rw [ih (fc.size x) rest]

/-! ### Boundedness predicates on size and cost tuples (Definitions 10–12) -/

/-- Definition 10(a) (`def:size-int-add-lin-bounded`, `main.tex:1573–1581`): a size function
`f^s ∈ S_σ` is linearly bounded if there is `a > 0` such that every output component `f^s_l`
satisfies `f^s_l(x₁, …, xₘ) ≤ a (1 + ∑_{i, j} x_{ij})`. -/
@[expose]
def IsLinearlyBoundedSize {σ : SimpleType B}
    (fs : SizeCarrier (natTupleKey K hK) σ) : Prop :=
  ∃ a : ℕ, 0 < a ∧ ∀ (xs : ArgSizeTuple K σ.argSorts) (l : Fin (K σ.targetSort)),
    evalSize fs xs l ≤ a * (1 + argSizeSum xs)

/-- Definition 10(b) (`def:size-int-add-lin-bounded`, `main.tex:1583–1591`): a size function
`f^s ∈ S_σ` is additive if there is `a ∈ ℕ` such that
`∑_{l = 1}^{K[κ]} f^s_l(x₁, …, xₘ) ≤ a + ∑_{i, j} x_{ij}`. -/
@[expose]
def IsAdditiveSize {σ : SimpleType B}
    (fs : SizeCarrier (natTupleKey K hK) σ) : Prop :=
  ∃ a : ℕ, ∀ xs : ArgSizeTuple K σ.argSorts,
    (∑ l : Fin (K σ.targetSort), evalSize fs xs l) ≤ a + argSizeSum xs

/-- Logarithmic boundedness of a size function `f^s ∈ S_σ` (`main.tex:1703`): there is `a ∈ ℕ`
such that every output component satisfies
`f^s_l(x₁, …, xₘ) ≤ a (1 + ⌊log₂(1 + ∑_{i, j} x_{ij})⌋)`. -/
@[expose]
def IsLogarithmicallyBoundedSize {σ : SimpleType B}
    (fs : SizeCarrier (natTupleKey K hK) σ) : Prop :=
  ∃ a : ℕ, ∀ (xs : ArgSizeTuple K σ.argSorts) (l : Fin (K σ.targetSort)),
    evalSize fs xs l ≤ a * (1 + Nat.log 2 (1 + argSizeSum xs))

/-- Polynomial boundedness of a size function `f^s ∈ S_σ` (`main.tex:1714`, `1839`): there exist
`a, d ∈ ℕ` such that every output component satisfies
`f^s_l(x₁, …, xₘ) ≤ a (1 + ∑_{i, j} x_{ij})^d`. -/
@[expose]
def IsPolynomiallyBoundedSize {σ : SimpleType B}
    (fs : SizeCarrier (natTupleKey K hK) σ) : Prop :=
  ∃ a d : ℕ, ∀ (xs : ArgSizeTuple K σ.argSorts) (l : Fin (K σ.targetSort)),
    evalSize fs xs l ≤ a * (1 + argSizeSum xs) ^ d

/-- Every additive size function is linearly bounded. -/
theorem IsAdditiveSize.isLinearlyBoundedSize {σ : SimpleType B}
    {fs : SizeCarrier (natTupleKey K hK) σ} (h : IsAdditiveSize fs) :
    IsLinearlyBoundedSize fs := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a + 1, Nat.succ_pos a, fun xs l ↦ ?_⟩
  have hle : evalSize fs xs l ≤ ∑ j : Fin (K σ.targetSort), evalSize fs xs j :=
    finset_single_le_sum_nat Finset.univ (evalSize fs xs) (Finset.mem_univ l)
  have hsum := ha xs
  have hmul : a + argSizeSum xs ≤ (a + 1) * (1 + argSizeSum xs) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
    omega
  exact hle.trans (hsum.trans hmul)

/-- Every linearly bounded size function is polynomially bounded (with degree `d = 1`). -/
theorem IsLinearlyBoundedSize.isPolynomiallyBoundedSize {σ : SimpleType B}
    {fs : SizeCarrier (natTupleKey K hK) σ} (h : IsLinearlyBoundedSize fs) :
    IsPolynomiallyBoundedSize fs := by
  obtain ⟨a, _, ha⟩ := h
  exact ⟨a, 1, fun xs l ↦ by simpa using ha xs l⟩

/-- Definition 12 (`def:cost-tuple-bounds`, linear case, `main.tex:1677–1684`): a cost tuple
`f^c ∈ C_σ` is linearly bounded if there is `a > 0` such that every component `eᵢ` (`0 ≤ i ≤ m`)
in full form (1) satisfies `eᵢ ≤ a (1 + ∑_{i, j} x_{ij})`. -/
@[expose]
def IsLinearlyBoundedCost {σ : SimpleType B}
    (fc : CostCarrier (natTupleKey K hK) σ) : Prop :=
  ∃ a : ℕ, 0 < a ∧ ∀ xs : ArgSizeTuple K σ.argSorts,
    ∀ e ∈ evalCostComponents fc xs, e ≤ a * (1 + argSizeSum xs)

/-- Definition 12 (`def:cost-tuple-bounds`, additive case, `main.tex:1677–1684`): a cost tuple
`f^c ∈ C_σ` is additively bounded if there is `a ∈ ℕ` such that every component `eᵢ`
(`0 ≤ i ≤ m`) in full form (1) satisfies `eᵢ ≤ a + ∑_{i, j} x_{ij}`. -/
@[expose]
def IsAdditiveCost {σ : SimpleType B}
    (fc : CostCarrier (natTupleKey K hK) σ) : Prop :=
  ∃ a : ℕ, ∀ xs : ArgSizeTuple K σ.argSorts,
    ∀ e ∈ evalCostComponents fc xs, e ≤ a + argSizeSum xs

/-- Polynomial boundedness of a cost tuple `f^c ∈ C_σ` (`main.tex:1685–1688`, `1714`): there
exist `a, d ∈ ℕ` such that every component `eᵢ` (`0 ≤ i ≤ m`) in full form (1) satisfies
`eᵢ ≤ a (1 + ∑_{i, j} x_{ij})^d`. -/
@[expose]
def IsPolynomiallyBoundedCost {σ : SimpleType B}
    (fc : CostCarrier (natTupleKey K hK) σ) : Prop :=
  ∃ a d : ℕ, ∀ xs : ArgSizeTuple K σ.argSorts,
    ∀ e ∈ evalCostComponents fc xs, e ≤ a * (1 + argSizeSum xs) ^ d

/-- Every additively bounded cost tuple is polynomially bounded (with degree `d = 1`). -/
theorem IsAdditiveCost.isPolynomiallyBoundedCost {σ : SimpleType B}
    {fc : CostCarrier (natTupleKey K hK) σ} (h : IsAdditiveCost fc) :
    IsPolynomiallyBoundedCost fc := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a + 1, 1, fun xs e he ↦ ?_⟩
  have hle := ha xs e he
  rw [Nat.pow_one, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
  omega

/-- Definition 12 (`def:cost-tuple-bounds`, combined tuple bound, `main.tex:1685–1688`): a tuple
`J_f ∈ ⦇σ⦈` is additively bounded if both `J_f^c` and `J_f^s` are additively bounded. -/
@[expose]
def IsAdditiveTuple {σ : SimpleType B}
    (t : TypeInterp (natTupleKey K hK) σ) : Prop :=
  IsAdditiveCost t.cost ∧ IsAdditiveSize t.size

/-- Definition 12 (`def:cost-tuple-bounds`, combined polynomial bound, `main.tex:1685–1688`,
`1714`): a tuple `J_f ∈ ⦇σ⦈` is polynomially bounded if both `J_f^c` and `J_f^s` are
polynomially bounded. -/
@[expose]
def IsPolynomiallyBoundedTuple {σ : SimpleType B}
    (t : TypeInterp (natTupleKey K hK) σ) : Prop :=
  IsPolynomiallyBoundedCost t.cost ∧ IsPolynomiallyBoundedSize t.size

end NatTupleComponents

/-! ### Spine evaluation, Definition 11, and Lemma 7 (`main.tex:1613–1669`) -/

section SpineAndDataBounds

variable {B : Type u} {F : Type v} {V : B → Type w} {sig : SyntaxSignature B F}
  {K : B → ℕ} {hK : ∀ ι : B, 1 ≤ K ι}

/-- Curried argument list `(t₁, …, tₘ)` matching `args = [ι₁, …, ιₘ]`. -/
inductive TermArgs (sig : SyntaxSignature B F) (V : B → Type w) :
    List B → Type (max u v w)
  /-- Empty argument list. -/
  | nil : TermArgs sig V []
  /-- Prepend `t : ι` to `rest`. -/
  | cons {ι : B} {rest : List B}
      (head : Term sig V (.base ι)) (tail : TermArgs sig V rest) :
      TermArgs sig V (ι :: rest)

/-- Apply a curried head term `u : σ` to arguments `args : TermArgs sig V σ.argSorts` to obtain
`u t₁ … tₘ : Term sig V (.base σ.targetSort)`. -/
@[expose]
def applyArgs :
    ∀ {σ : SimpleType B}, Term sig V σ → TermArgs sig V σ.argSorts →
      Term sig V (.base σ.targetSort)
  | .base _, s, .nil => s
  | .arrow _ τ, s, .cons t rest => applyArgs (σ := τ) (.app s t) rest

@[simp]
theorem applyArgs_base {κ : B} (s : Term sig V (.base κ)) :
    applyArgs s .nil = s :=
  rfl

@[simp]
theorem applyArgs_arrow {ι : B} {τ : SimpleType B}
    (s : Term sig V (.arrow ι τ)) (t : Term sig V (.base ι))
    (rest : TermArgs sig V τ.argSorts) :
    applyArgs s (.cons t rest) = applyArgs (.app s t) rest :=
  rfl

/-- Sum of absolute term sizes `∑_{i = 1}^m |tᵢ|` of `args`. -/
@[expose]
def termArgsSize : ∀ {args : List B}, TermArgs sig V args → ℕ
  | [], .nil => 0
  | _ :: _, .cons t rest => t.size + termArgsSize rest

@[simp]
theorem termArgsSize_nil : termArgsSize (sig := sig) (V := V) .nil = 0 :=
  rfl

@[simp]
theorem termArgsSize_cons {ι : B} {rest : List B}
    (t : Term sig V (.base ι)) (tail : TermArgs sig V rest) :
    termArgsSize (.cons t tail) = t.size + termArgsSize tail :=
  rfl

/-- Absolute size of `applyArgs u args` equals `|u| + ∑ |tᵢ|`. -/
theorem size_applyArgs {σ : SimpleType B}
    (u : Term sig V σ) (args : TermArgs sig V σ.argSorts) :
    (applyArgs u args).size = u.size + termArgsSize args := by
  induction σ with
  | base _ =>
    cases args
    simp
  | arrow _ _ ih =>
    cases args with
    | cons t rest =>
      rw [applyArgs_arrow, ih (.app u t) rest, Term.size_app, termArgsSize_cons]
      omega

/-- Extract `ArgSizeTuple K args` of interpreted sizes `(⟦t₁⟧^s, …, ⟦tₘ⟧^s)`. -/
@[expose]
def termArgsInterpSizes
    (symInterp : ∀ f : F, TypeInterp (natTupleKey K hK) (sig.arity f))
    (α : Valuation ⟨natTupleKey K hK, symInterp⟩ V) :
    ∀ {args : List B}, TermArgs sig V args → ArgSizeTuple K args
  | [], .nil => PUnit.unit
  | _ :: _, .cons t rest =>
    ((interp ⟨natTupleKey K hK, symInterp⟩ α t).size,
      termArgsInterpSizes symInterp α rest)

@[simp]
theorem termArgsInterpSizes_nil
    (symInterp : ∀ f : F, TypeInterp (natTupleKey K hK) (sig.arity f))
    (α : Valuation ⟨natTupleKey K hK, symInterp⟩ V) :
    termArgsInterpSizes symInterp α .nil = PUnit.unit :=
  rfl

@[simp]
theorem termArgsInterpSizes_cons
    (symInterp : ∀ f : F, TypeInterp (natTupleKey K hK) (sig.arity f))
    (α : Valuation ⟨natTupleKey K hK, symInterp⟩ V)
    {ι : B} {rest : List B} (t : Term sig V (.base ι)) (tail : TermArgs sig V rest) :
    termArgsInterpSizes symInterp α (.cons t tail) =
      ((interp ⟨natTupleKey K hK, symInterp⟩ α t).size,
        termArgsInterpSizes symInterp α tail) :=
  rfl

/-- Sum of numeric argument costs `∑_{i = 1}^m numericCost(⟦tᵢ⟧)`. -/
@[expose]
def termArgsNumericCost
    (J : CostSizeTupleAlgebra.{u, v, 0} sig) (α : Valuation J V) :
    ∀ {args : List B}, TermArgs sig V args → ℕ
  | [], .nil => 0
  | _ :: _, .cons t rest => (interp J α t).cost.cost + termArgsNumericCost J α rest

@[simp]
theorem termArgsNumericCost_nil
    (J : CostSizeTupleAlgebra.{u, v, 0} sig) (α : Valuation J V) :
    termArgsNumericCost J α .nil = 0 :=
  rfl

@[simp]
theorem termArgsNumericCost_cons
    (J : CostSizeTupleAlgebra.{u, v, 0} sig) (α : Valuation J V)
    {ι : B} {rest : List B} (t : Term sig V (.base ι)) (tail : TermArgs sig V rest) :
    termArgsNumericCost J α (.cons t tail) =
      (interp J α t).cost.cost + termArgsNumericCost J α tail :=
  rfl

/-- Exact formula for `(interp J α (applyArgs u args)).size` and
`numericCost (interp J α (applyArgs u args))` on a `natTupleKey` algebra:
* `⟦u t₁ … tₘ⟧^s = evalSize (⟦u⟧^s) (⟦t₁⟧^s, …, ⟦tₘ⟧^s)`,
* `⟦u t₁ … tₘ⟧^c = ∑_{r = 0}^m eᵣ(⟦t₁⟧^s, …, ⟦tᵣ⟧^s) + ∑_{i = 1}^m ⟦tᵢ⟧^c`. -/
theorem interp_applyArgs_natTuple
    (symInterp : ∀ f : F, TypeInterp (natTupleKey K hK) (sig.arity f))
    (α : Valuation ⟨natTupleKey K hK, symInterp⟩ V) :
    let J : CostSizeTupleAlgebra.{u, v, 0} sig := ⟨natTupleKey K hK, symInterp⟩
    ∀ {σ : SimpleType B} (u : Term sig V σ) (args : TermArgs sig V σ.argSorts),
      (interp J α (applyArgs u args)).size =
        evalSize (hK := hK) (interp J α u).size (termArgsInterpSizes symInterp α args) ∧
      (interp J α (applyArgs u args)).cost.cost =
        (evalCostComponents (hK := hK) (interp J α u).cost
          (termArgsInterpSizes symInterp α args)).sum +
          termArgsNumericCost J α args := by
  intro J σ u args
  induction σ with
  | base κ =>
    cases args with
    | nil =>
      dsimp [applyArgs, evalSize, evalCostComponents, termArgsInterpSizes, termArgsNumericCost]
      exact ⟨rfl, by omega⟩
  | arrow ι τ ih =>
    cases args with
    | cons t rest =>
      obtain ⟨hsz, hcost⟩ := ih (.app u t) rest
      refine ⟨hsz, ?_⟩
      dsimp [applyArgs]
      rw [hcost]
      cases τ with
      | base κ =>
        cases rest with
        | nil =>
          rw [interp_app]
          dsimp [J, evalCostComponents, termArgsInterpSizes, termArgsNumericCost]
          omega
      | arrow κ ρ =>
        cases rest with
        | cons t₂ rest₂ =>
          rw [interp_app]
          dsimp [J, evalCostComponents, termArgsInterpSizes, termArgsNumericCost]
          omega

/-- Definition 11 (`def:additive-int`, `main.tex:1665–1669`): a tuple algebra `J` over
`natTupleKey K hK` is additive if `J_c^s` is additive for every constructor `c ∈ C`. -/
@[expose]
def IsAdditiveInterp (R : TRS sig V)
    (symInterp : ∀ f : F, TypeInterp (natTupleKey K hK) (sig.arity f)) : Prop :=
  ∀ c : F, IsConstructor R c → IsAdditiveSize (symInterp c).size

/-- Lemma 7(i) (`lemma:add-linear-size-bounds`, part (i), `main.tex:1617–1624`): over a finite
signature `F`, if `J_c^s` is additive for all data constructors `c ∈ C`, then there exists a
uniform constant `b > 0` such that for all `n ∈ ℕ` and all data terms `d` with `|d| ≤ n`, every
size component `⟦d⟧^s_l` satisfies `⟦d⟧^s_l ≤ b · n`. -/
theorem additive_constructors_data_size_bound [Finite F]
    (R : TRS sig V)
    (symInterp : ∀ f : F, TypeInterp (natTupleKey K hK) (sig.arity f))
    (hadd : IsAdditiveInterp R symInterp) :
    let J : CostSizeTupleAlgebra.{u, v, 0} sig := ⟨natTupleKey K hK, symInterp⟩
    ∃ b : ℕ, 0 < b ∧
      ∀ (n : ℕ) {ι : B} (d : Term sig V (.base ι)) (α : Valuation J V),
        IsDataTerm R d → d.size ≤ n →
        ∀ l : Fin (K ι), (interp J α d).size l ≤ b * n := by
  classical
  let J : CostSizeTupleAlgebra.{u, v, 0} sig := ⟨natTupleKey K hK, symInterp⟩
  let _ : Fintype F := Fintype.ofFinite F
  let aOf : F → ℕ := fun c ↦
    if hc : IsConstructor R c then (hadd c hc).choose else 0
  let b : ℕ := (Finset.univ.sup aOf) + 1
  have hb_pos : 0 < b := Nat.succ_pos _
  have ha_le_b : ∀ c : F, IsConstructor R c →
      ∀ xs : ArgSizeTuple K (sig.arity c).argSorts,
        (∑ l : Fin (K (sig.arity c).targetSort), evalSize (symInterp c).size xs l) ≤
          b + argSizeSum xs := by
    intro c hc xs
    have hspec := (hadd c hc).choose_spec xs
    have hle : (hadd c hc).choose ≤ b := by
      have hmem : aOf c ≤ Finset.univ.sup aOf :=
        Finset.le_sup (f := aOf) (Finset.mem_univ c)
      dsimp [aOf, b] at hmem ⊢
      simp only [hc, ↓reduceDIte] at hmem
      omega
    omega
  have hsum_bound :
      ∀ (α : Valuation J V) {σ : SimpleType B} (s : Term sig V σ),
        IsConstructorSpine R s →
        ∀ (args : TermArgs sig V σ.argSorts),
          argSizeSum (termArgsInterpSizes symInterp α args) ≤ b * termArgsSize args →
          (∑ l : Fin (K σ.targetSort), (interp J α (applyArgs s args)).size l) ≤
            b * (applyArgs s args).size := by
    intro α σ s hs
    induction hs with
    | @sym c hc =>
      intro args hargs
      obtain ⟨hsz, _⟩ := interp_applyArgs_natTuple symInterp α (.sym c) args
      rw [hsz, interp_sym, size_applyArgs, Term.size_sym, Nat.mul_add, Nat.mul_one]
      have hc_bound := ha_le_b c hc (termArgsInterpSizes symInterp α args)
      dsimp only
      omega
    | @app κ τ s₁ d _ _ ih₁ ih₂ =>
      intro args hargs
      have hd_sum : (∑ l : Fin (K κ), (interp J α d).size l) ≤ b * d.size := by
        simpa using ih₂ .nil (by simp)
      refine ih₁ (.cons d args) ?_
      simp only [termArgsInterpSizes_cons, termArgsSize_cons, Nat.mul_add]
      dsimp only [argSizeSum, J] at hd_sum ⊢
      omega
  refine ⟨b, hb_pos, fun n {ι} d α hd hdn l ↦ ?_⟩
  have htot : (∑ l : Fin (K ι), (interp J α d).size l) ≤ b * d.size := by
    simpa using hsum_bound α d hd .nil (by simp)
  have hcomp : (interp J α d).size l ≤ ∑ j : Fin (K ι), (interp J α d).size j :=
    finset_single_le_sum_nat Finset.univ ((interp J α d).size) (Finset.mem_univ l)
  exact hcomp.trans (htot.trans (Nat.mul_le_mul_left b hdn))

/-- Elementary product-vs-sum helper for powers of `2`: for a non-empty list of exponents
`e₁, …, eₖ ≥ 1`, `∑_{i = 1}^k 2^{eᵢ} ≤ 2^{∑_{i = 1}^k eᵢ}`. -/
private theorem sum_two_pow_le_two_pow_sum :
    ∀ (es : List ℕ), es ≠ [] → (∀ e ∈ es, 1 ≤ e) →
      (es.map (2 ^ ·)).sum ≤ 2 ^ es.sum
  | [], hne, _ => False.elim (hne rfl)
  | [e], _, _ => by simp
  | e₁ :: e₂ :: rest, _, hpos => by
    have h₁ : 1 ≤ e₁ := hpos e₁ (List.mem_cons_self ..)
    have htail_pos : ∀ e ∈ e₂ :: rest, 1 ≤ e :=
      fun e he ↦ hpos e (List.mem_cons_of_mem e₁ he)
    have ih := sum_two_pow_le_two_pow_sum (e₂ :: rest) (List.cons_ne_nil _ _) htail_pos
    have hsum_tail_pos : 1 ≤ (e₂ :: rest).sum := by
      have h₂ := hpos e₂ (List.mem_cons_of_mem e₁ (List.mem_cons_self ..))
      simp only [List.sum_cons]
      omega
    have hpow₁ : 2 ≤ 2 ^ e₁ := by
      calc
        2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ e₁ := Nat.pow_le_pow_right (by decide) h₁
    have hpow₂ : 2 ≤ 2 ^ (e₂ :: rest).sum := by
      calc
        2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (e₂ :: rest).sum := Nat.pow_le_pow_right (by decide) hsum_tail_pos
    rw [List.map_cons, List.sum_cons, List.sum_cons, Nat.pow_add]
    have h1 : 2 ^ e₁ + 2 ^ (e₂ :: rest).sum ≤ 2 * 2 ^ e₁ ∨
        2 ^ e₁ + 2 ^ (e₂ :: rest).sum ≤ 2 * 2 ^ (e₂ :: rest).sum := by omega
    rcases h1 with hle | hle
    · have hmul : 2 * 2 ^ e₁ ≤ 2 ^ e₁ * 2 ^ (e₂ :: rest).sum := by
        rw [Nat.mul_comm 2 (2 ^ e₁)]
        exact Nat.mul_le_mul_left (2 ^ e₁) hpow₂
      omega
    · have hmul : 2 * 2 ^ (e₂ :: rest).sum ≤ 2 ^ e₁ * 2 ^ (e₂ :: rest).sum :=
        Nat.mul_le_mul_right (2 ^ (e₂ :: rest).sum) hpow₁
      omega

/-- Elementary inequality `n + 1 ≤ 2 ^ n` for all `n : ℕ`. -/
theorem succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    rw [Nat.pow_succ]
    omega

/-- Lemma 7(ii) (`lemma:add-linear-size-bounds`, part (ii), `main.tex:1626–1632`): over a finite
signature `F`, if `J_c^s` is linearly bounded for all data constructors `c ∈ C`, then there
exists a uniform constant `b > 0` such that for all `n ∈ ℕ` and all data terms `d` with
`|d| ≤ n`, every size component `⟦d⟧^s_l` satisfies `⟦d⟧^s_l ≤ 2^{b · n}`. -/
theorem linearlyBounded_constructors_data_size_bound [Finite F]
    (R : TRS sig V)
    (symInterp : ∀ f : F, TypeInterp (natTupleKey K hK) (sig.arity f))
    (hlin : ∀ c : F, IsConstructor R c → IsLinearlyBoundedSize (symInterp c).size) :
    let J : CostSizeTupleAlgebra.{u, v, 0} sig := ⟨natTupleKey K hK, symInterp⟩
    ∃ b : ℕ, 0 < b ∧
      ∀ (n : ℕ) {ι : B} (d : Term sig V (.base ι)) (α : Valuation J V),
        IsDataTerm R d → d.size ≤ n →
        ∀ l : Fin (K ι), (interp J α d).size l ≤ 2 ^ (b * n) := by
  classical
  let J : CostSizeTupleAlgebra.{u, v, 0} sig := ⟨natTupleKey K hK, symInterp⟩
  let _ : Fintype F := Fintype.ofFinite F
  let coeffOf : F → ℕ := fun c ↦
    if hc : IsConstructor R c then
      K (sig.arity c).targetSort * (hlin c hc).choose
    else 0
  let C : ℕ := (Finset.univ.sup coeffOf) + 1
  let b : ℕ := 2 * C
  have hb_pos : 0 < b := by
    dsimp [b, C]
    omega
  have h2b : 2 * C ≤ 2 ^ b := by
    have h1 : b + 1 ≤ 2 ^ b := succ_le_two_pow b
    dsimp [b] at h1 ⊢
    omega
  have hc_sum : ∀ c : F, IsConstructor R c →
      ∀ xs : ArgSizeTuple K (sig.arity c).argSorts,
        (∑ l : Fin (K (sig.arity c).targetSort), evalSize (symInterp c).size xs l) ≤
          C * (1 + argSizeSum xs) := by
    intro c hc xs
    have hspec := (hlin c hc).choose_spec.2 xs
    have hsum : (∑ l : Fin (K (sig.arity c).targetSort), evalSize (symInterp c).size xs l) ≤
        (K (sig.arity c).targetSort * (hlin c hc).choose) * (1 + argSizeSum xs) := by
      calc
        (∑ l, evalSize (symInterp c).size xs l)
            ≤ ∑ _l : Fin (K (sig.arity c).targetSort),
                (hlin c hc).choose * (1 + argSizeSum xs) :=
          finset_sum_le_sum_nat Finset.univ fun l _ ↦ hspec l
        _ = (K (sig.arity c).targetSort * (hlin c hc).choose) * (1 + argSizeSum xs) := by
          simp [Nat.mul_assoc]
    have hC_le : K (sig.arity c).targetSort * (hlin c hc).choose ≤ C := by
      have hmem : coeffOf c ≤ Finset.univ.sup coeffOf :=
        Finset.le_sup (f := coeffOf) (Finset.mem_univ c)
      dsimp [coeffOf, C] at hmem ⊢
      simp only [hc, ↓reduceDIte] at hmem
      omega
    exact hsum.trans (Nat.mul_le_mul_right _ hC_le)
  let argsExps : ∀ {args : List B}, TermArgs sig V args → List ℕ :=
    fun {args} targs ↦ by
      induction targs with
      | nil => exact []
      | cons t _ ih => exact (b * t.size) :: ih
  have hexps_sum : ∀ {args : List B} (targs : TermArgs sig V args),
      (argsExps targs).sum = b * termArgsSize targs := by
    intro args targs
    induction targs with
    | nil => simp [argsExps, termArgsSize]
    | cons t _ ih =>
      simp only [argsExps, List.sum_cons, termArgsSize, ih, Nat.mul_add]
  have hexps_pos : ∀ {args : List B} (targs : TermArgs sig V args),
      ∀ e ∈ argsExps targs, 1 ≤ e := by
    intro args targs
    induction targs with
    | nil =>
      intro _ he
      cases he
    | cons t _ ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | hmem
      · exact Nat.mul_pos hb_pos t.one_le_size
      · exact ih e hmem
  have hargs_cases : ∀ (α : Valuation J V) {l : List B} (targs : TermArgs sig V l),
      (l = [] ∧ termArgsSize targs = 0 ∧
        argSizeSum (termArgsInterpSizes symInterp α targs) = 0) ∨
      (l ≠ [] ∧ 1 ≤ termArgsSize targs ∧ argsExps targs ≠ []) := by
    intro α l targs
    cases targs with
    | nil => exact Or.inl ⟨rfl, rfl, rfl⟩
    | cons t _ =>
      refine Or.inr ⟨by simp, ?_, by simp [argsExps]⟩
      dsimp [termArgsSize]
      have := t.one_le_size
      omega
  have hrec :
      ∀ (α : Valuation J V) {σ : SimpleType B} (s : Term sig V σ),
        IsConstructorSpine R s →
        ∀ (args : TermArgs sig V σ.argSorts),
          1 + argSizeSum (termArgsInterpSizes symInterp α args) ≤
            (if σ.argSorts = [] then 1 else ((argsExps args).map (2 ^ ·)).sum) →
          1 + (∑ l : Fin (K σ.targetSort), (interp J α (applyArgs s args)).size l) ≤
            2 ^ (b * (applyArgs s args).size) := by
    intro α σ s hs
    induction hs with
    | @sym c hc =>
      intro args hargs
      obtain ⟨hsz, _⟩ := interp_applyArgs_natTuple symInterp α (.sym c) args
      rw [hsz, interp_sym, size_applyArgs, Term.size_sym]
      have hcs := hc_sum c hc (termArgsInterpSizes symInterp α args)
      rcases hargs_cases α args with ⟨hnil, hts0, _⟩ | ⟨hne, hts1, hexps_ne⟩
      · simp only [hnil, ↓reduceIte] at hargs
        rw [hts0]
        have hmul : C * (1 + argSizeSum (termArgsInterpSizes symInterp α args)) ≤ C * 1 :=
          Nat.mul_le_mul_left C hargs
        have hC_pos : 1 ≤ C := by dsimp [C]; omega
        calc
          1 + (∑ l, evalSize (symInterp c).size (termArgsInterpSizes symInterp α args) l)
              ≤ 1 + C * 1 := Nat.add_le_add_left (hcs.trans hmul) 1
          _ ≤ 2 * C := by omega
          _ ≤ 2 ^ (b * (1 + 0)) := by simpa using h2b
      · simp only [hne, ↓reduceIte] at hargs
        have hpow_sum := sum_two_pow_le_two_pow_sum (argsExps args) hexps_ne (hexps_pos args)
        rw [hexps_sum] at hpow_sum
        have hts_pos : 1 ≤ b * termArgsSize args := Nat.mul_pos hb_pos hts1
        have h1_le_pow : 1 ≤ 2 ^ (b * termArgsSize args) :=
          Nat.one_le_pow _ 2 (by decide)
        have hC_pos : 1 ≤ C := by dsimp [C]; omega
        have h1_le_Cpow : 1 ≤ C * 2 ^ (b * termArgsSize args) :=
          Nat.mul_pos hC_pos h1_le_pow
        have hmul_cs : C * (1 + argSizeSum (termArgsInterpSizes symInterp α args)) ≤
            C * 2 ^ (b * termArgsSize args) :=
          Nat.mul_le_mul_left C (hargs.trans hpow_sum)
        calc
          1 + (∑ l, evalSize (symInterp c).size (termArgsInterpSizes symInterp α args) l)
              ≤ 1 + C * 2 ^ (b * termArgsSize args) :=
            Nat.add_le_add_left (hcs.trans hmul_cs) 1
          _ ≤ (2 * C) * 2 ^ (b * termArgsSize args) := by
            rw [Nat.two_mul C, Nat.add_mul C C]
            omega
          _ ≤ 2 ^ b * 2 ^ (b * termArgsSize args) := Nat.mul_le_mul_right _ h2b
          _ = 2 ^ (b * (1 + termArgsSize args)) := by
            rw [← Nat.pow_add, Nat.mul_add, Nat.mul_one]
    | @app ι τ s₁ d _ _ ih₁ ih₂ =>
      intro args hargs
      have hd_bound : 1 + (∑ l : Fin (K ι), (interp J α d).size l) ≤ 2 ^ (b * d.size) := by
        simpa using ih₂ .nil (by simp)
      refine ih₁ (.cons d args) ?_
      simp only [reduceCtorEq, ↓reduceIte, argsExps, List.map_cons,
        List.sum_cons, termArgsInterpSizes_cons]
      dsimp only [argSizeSum, J] at hd_bound ⊢
      rcases hargs_cases α args with ⟨_, _, h0⟩ | ⟨hne, _, _⟩
      · rw [h0]
        omega
      · simp only [hne, ↓reduceIte] at hargs
        dsimp only [argsExps] at hargs
        omega
  refine ⟨b, hb_pos, fun n {ι} d α hd hdn l ↦ ?_⟩
  have htot : 1 + (∑ j : Fin (K ι), (interp J α d).size j) ≤ 2 ^ (b * d.size) := by
    simpa using hrec α d hd .nil (by simp)
  have hcomp : (interp J α d).size l ≤ ∑ j : Fin (K ι), (interp J α d).size j :=
    finset_single_le_sum_nat Finset.univ ((interp J α d).size) (Finset.mem_univ l)
  calc
    (interp J α d).size l ≤ 2 ^ (b * d.size) := by omega
    _ ≤ 2 ^ (b * n) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left b hdn)

/-- Sharpness witness for Lemma 7(ii) (`main.tex:1634–1650`): under the linearly bounded
constructor interpretation `J_0 = ⟨0, 1⟩` and `J_s = ⟨(λ x. 0), λ x. 2x + 1⟩`, the unary
numeral `s^n(0)` has exact size interpretation `2^(n + 1) - 1 ≥ 2^n` (exponential in `|s^n(0)| =
n + 1`). (Note: iterating `x ↦ 2x + 1` `n` times from `1` yields `2^(n + 1) - 1`, which
disagrees with the printed `2^n + n` at `main.tex:1648` for all `n ≥ 2`; see `README.md`
`## Formalization Notes`.) -/
theorem linearlyBounded_sharpness_add (n : ℕ) :
    Nat.iterate (fun x : ℕ ↦ 2 * x + 1) n 1 = 2 ^ (n + 1) - 1 ∧
      (2 ≤ n → Nat.iterate (fun x : ℕ ↦ 2 * x + 1) n 1 ≠ 2 ^ n + n) ∧
      2 ^ n ≤ Nat.iterate (fun x : ℕ ↦ 2 * x + 1) n 1 := by
  have hEq : Nat.iterate (fun x : ℕ ↦ 2 * x + 1) n 1 = 2 ^ (n + 1) - 1 := by
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
      rw [Nat.pow_succ]
      omega
  have hlt : ∀ m ≥ 2, m + 1 < 2 ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hm with hEqk | hgt
      · have hk : k = 1 := by omega
        subst hk
        decide
      · have ih' := ih (by omega)
        rw [Nat.pow_succ]
        omega
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  rw [hEq, Nat.pow_succ]
  refine ⟨rfl, fun hn ↦ ?_, by omega⟩
  have h2n := hlt n hn
  omega

end SpineAndDataBounds

/-! ### Asymptotic `𝒪` Complexity Bounds: Lemma 8 (`lemma:int-bounds-imply-irc-bounds`) -/

/-- Discrete asymptotic upper bound `f(n) ∈ 𝒪(g(n))` (`HasBigOBound f g`) for an `ℕ∞`-valued
complexity function `f : ℕ → ℕ∞` and growth function `g : ℕ → ℕ`: `f(n) < ⊤` for all `n ∈ ℕ`,
and there exist constants `C > 0` and `N₀ ∈ ℕ` such that `f(n) ≤ C · g(n)` for all `n ≥ N₀`. -/
@[expose]
def HasBigOBound (f : ℕ → ℕ∞) (g : ℕ → ℕ) : Prop :=
  (∀ n : ℕ, f n ≠ ⊤) ∧ ∃ C N₀ : ℕ, 0 < C ∧ ∀ n ≥ N₀, f n ≤ ((C * g n : ℕ) : ℕ∞)

/-- Explicit characterization of `HasBigOBound`. -/
theorem hasBigOBound_iff {f : ℕ → ℕ∞} {g : ℕ → ℕ} :
    HasBigOBound f g ↔
      (∀ n : ℕ, f n ≠ ⊤) ∧ ∃ C N₀ : ℕ, 0 < C ∧ ∀ n ≥ N₀, f n ≤ ((C * g n : ℕ) : ℕ∞) :=
  Iff.rfl

section RuntimeComplexityBounds

variable {B : Type u} {F : Type v} {V : B → Type w} {sig : SyntaxSignature B F}
  {K : B → ℕ} {hK : ∀ ι : B, 1 ≤ K ι}

/-- Soundness regime for innermost runtime complexity upper bounds: either `R` is a constructor
TRS (`IsConstructorTRS R`) or every base-sort normal form has zero cost under some valuation `α`
(`∃ α, HasZeroCostNormalForms R J α`), paired with zero-cost constructors
(`HasZeroCostConstructors R J`). -/
@[expose]
def IsSoundInnermostAlgebra (R : TRS sig V)
    (J : CostSizeTupleAlgebra.{u, v, 0} sig) : Prop :=
  HasZeroCostConstructors R J ∧
    (IsConstructorTRS R ∨ ∃ α : Valuation J V, HasZeroCostNormalForms R J α)

/-- Master numeric-cost bound for basic terms: under `IsCompatible R J` and
`IsSoundInnermostAlgebra R J` on `J = ⟨natTupleKey K hK, symInterp⟩`, every basic term
`s = f d₁ … dₘ` has `termDerivationHeight (InnermostStep R) s ≤
  ∑_{r=0}^m e_r(⟦d₁⟧^s, …, ⟦d_r⟧^s)`. -/
theorem basicTerm_dh_le_defined_cost_sum
    {R : TRS sig V}
    {symInterp : ∀ f : F, TypeInterp (natTupleKey K hK) (sig.arity f)}
    (hcomp : IsCompatible R ⟨natTupleKey K hK, symInterp⟩)
    (hsound : IsSoundInnermostAlgebra R ⟨natTupleKey K hK, symInterp⟩) :
    let J : CostSizeTupleAlgebra.{u, v, 0} sig := ⟨natTupleKey K hK, symInterp⟩
    ∃ α : Valuation J V,
      ∀ {ι : B} (s : Term sig V (.base ι)),
        IsBasicTerm R s →
        ∃ (f : F) (_hf : IsDefinedSymbol R f)
          (args : TermArgs sig V (sig.arity f).argSorts),
          s.size = 1 + termArgsSize args ∧
          termDerivationHeight (InnermostStep R) s ≤
            ((evalCostComponents (symInterp f).cost
              (termArgsInterpSizes symInterp α args)).sum : ℕ∞) ∧
          (∀ (Bnd : ℕ),
            (∀ {κ : B} (d : Term sig V (.base κ)),
              IsDataTerm R d → d.size ≤ s.size → ∀ l : Fin (K κ), (interp J α d).size l ≤ Bnd) →
            AllCoordsLe (termArgsInterpSizes symInterp α args) Bnd) ∧
          (∀ (b : ℕ),
            (∀ {κ : B} (d : Term sig V (.base κ)),
              IsDataTerm R d → (∑ l : Fin (K κ), (interp J α d).size l) ≤ b * d.size) →
            argSizeSum (termArgsInterpSizes symInterp α args) ≤ b * s.size) := by
  let J : CostSizeTupleAlgebra.{u, v, 0} sig := ⟨natTupleKey K hK, symInterp⟩
  obtain ⟨hzc, hmode⟩ := hsound
  have hex_α : ∃ α : Valuation J V,
      ∀ {ι : B} (s : Term sig V (.base ι)),
        termDerivationHeight (InnermostStep R) s ≤ (numericCost J.key (interp J α s) : ℕ∞) := by
    rcases hmode with hctrs | ⟨α, hnf⟩
    · exact ⟨Valuation.default J V, fun s ↦
        (constructor_trs_terminating_and_dh_le hctrs hzc hcomp (Valuation.default J V)).2 s⟩
    · exact ⟨α, fun s ↦
        (innermost_terminating_and_dh_le_of_zeroCostNormalForms hcomp α hnf).2 s⟩
  obtain ⟨α, hdh_le⟩ := hex_α
  refine ⟨α, fun {ι} s hbs ↦ ?_⟩
  have hrec :
      ∀ {σ : SimpleType B} (u : Term sig V σ),
        IsDefinedSpine R u →
        ∀ (args : TermArgs sig V σ.argSorts),
          termArgsNumericCost J α args = 0 →
          (∀ (Bnd : ℕ) (N : ℕ), termArgsSize args ≤ N →
            (∀ {κ : B} (d : Term sig V (.base κ)),
              IsDataTerm R d → d.size ≤ N → ∀ l : Fin (K κ), (interp J α d).size l ≤ Bnd) →
            AllCoordsLe (termArgsInterpSizes symInterp α args) Bnd) →
          (∀ (b : ℕ),
            (∀ {κ : B} (d : Term sig V (.base κ)),
              IsDataTerm R d → (∑ l : Fin (K κ), (interp J α d).size l) ≤ b * d.size) →
            argSizeSum (termArgsInterpSizes symInterp α args) ≤ b * termArgsSize args) →
          ∃ (f : F) (_hf : IsDefinedSymbol R f)
            (allArgs : TermArgs sig V (sig.arity f).argSorts),
            (applyArgs u args).size = 1 + termArgsSize allArgs ∧
            (interp J α (applyArgs u args)).cost.cost =
              (evalCostComponents (symInterp f).cost
                (termArgsInterpSizes symInterp α allArgs)).sum ∧
            (∀ (Bnd : ℕ),
              (∀ {κ : B} (d : Term sig V (.base κ)),
                IsDataTerm R d → d.size ≤ (applyArgs u args).size →
                ∀ l : Fin (K κ), (interp J α d).size l ≤ Bnd) →
              AllCoordsLe (termArgsInterpSizes symInterp α allArgs) Bnd) ∧
            (∀ (b : ℕ),
              (∀ {κ : B} (d : Term sig V (.base κ)),
                IsDataTerm R d → (∑ l : Fin (K κ), (interp J α d).size l) ≤ b * d.size) →
              argSizeSum (termArgsInterpSizes symInterp α allArgs) ≤
                b * (applyArgs u args).size) := by
    intro σ u hu
    induction hu with
    | @sym f hf =>
      intro args hcost0 hcoords hsum
      obtain ⟨_, hcost⟩ := interp_applyArgs_natTuple symInterp α (.sym f) args
      refine ⟨f, hf, args, ?_, ?_, ?_, ?_⟩
      · rw [size_applyArgs, Term.size_sym]
      · rw [hcost, interp_sym, hcost0, Nat.add_zero]
      · intro Bnd hB
        refine hcoords Bnd (applyArgs (.sym f) args).size ?_ hB
        rw [size_applyArgs, Term.size_sym]
        omega
      · intro b hb
        have h1 := hsum b hb
        rw [size_applyArgs, Term.size_sym, Nat.mul_add]
        omega
    | @app κ τ u₁ d _ hd ih =>
      intro args hcost0 hcoords hsum
      have hd_zc : (interp J α d).cost.cost = 0 :=
        (isZeroCostTuple_base_iff (interp J α d)).mp (hd.isZeroCostTuple hzc α)
      refine ih (.cons d args) ?_ ?_ ?_
      · simp only [termArgsNumericCost_cons, hd_zc, hcost0]
      · intro Bnd N hN hB
        rw [termArgsSize_cons] at hN
        rw [termArgsInterpSizes_cons]
        exact ⟨fun l ↦ hB d hd (by omega) l, hcoords Bnd N (by omega) hB⟩
      · intro b hb
        rw [termArgsInterpSizes_cons, argSizeSum_cons, termArgsSize_cons, Nat.mul_add]
        exact Nat.add_le_add (hb d hd) (hsum b hb)
  obtain ⟨f, hf, allArgs, hsz, hcost, hcoords, hsum⟩ := hrec s hbs .nil rfl
    (fun _ _ _ _ ↦ trivial)
    (fun _ _ ↦ by simp)
  refine ⟨f, hf, allArgs, hsz, ?_, hcoords, hsum⟩
  have hdh := hdh_le s
  dsimp [applyArgs] at hcost
  rw [numericCost_eq, hcost] at hdh
  exact hdh

private theorem targetSort_arity_of_headSymbol?_eq_some :
    ∀ {σ : SimpleType B} (u : Term sig V σ) {c : F},
      u.headSymbol? = some c → (sig.arity c).targetSort = σ.targetSort
  | _, .sym _, _, h => by
    rw [Term.headSymbol?_sym] at h
    injection h with hEq
    rw [hEq]
  | _, .var _, _, h => by
    rw [Term.headSymbol?_var] at h
    cases h
  | _, .app u _, _, h => by
    rw [Term.headSymbol?_app] at h
    exact targetSort_arity_of_headSymbol?_eq_some u h

/-- Shared coordinate-sum bound `∑_l ⟦d⟧^s_l ≤ b · |d|` on data terms from
`additive_constructors_data_size_bound`. -/
private theorem exists_dataTerm_coordSum_bound [Finite F]
    (R : TRS sig V)
    (symInterp : ∀ f : F, TypeInterp (natTupleKey K hK) (sig.arity f))
    (hadd : IsAdditiveInterp R symInterp) :
    let J : CostSizeTupleAlgebra.{u, v, 0} sig := ⟨natTupleKey K hK, symInterp⟩
    ∃ b : ℕ,
      ∀ (α : Valuation J V) {κ : B} (d : Term sig V (.base κ)),
        IsDataTerm R d → (∑ l : Fin (K κ), (interp J α d).size l) ≤ b * d.size := by
  classical
  let J : CostSizeTupleAlgebra.{u, v, 0} sig := ⟨natTupleKey K hK, symInterp⟩
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨b_data, _, hb_data⟩ := additive_constructors_data_size_bound R symInterp hadd
  let K_max : ℕ := (Finset.univ.sup fun f : F ↦ K (sig.arity f).targetSort) + 1
  refine ⟨K_max * b_data, fun α {κ} d hd ↦ ?_⟩
  have hK_le : K κ ≤ K_max := by
    obtain ⟨c, _, hhead⟩ := hd.exists_head_constructor
    have hκ : (sig.arity c).targetSort = κ :=
      targetSort_arity_of_headSymbol?_eq_some d hhead
    rw [← hκ]
    have := Finset.le_sup (f := fun f : F ↦ K (sig.arity f).targetSort) (Finset.mem_univ c)
    dsimp [K_max]
    omega
  calc
    (∑ l : Fin (K κ), (interp J α d).size l)
        ≤ ∑ _l : Fin (K κ), b_data * d.size :=
      finset_sum_le_sum_nat Finset.univ fun l _ ↦ hb_data d.size d α hd le_rfl l
    _ = K κ * (b_data * d.size) := by simp
    _ ≤ K_max * (b_data * d.size) := Nat.mul_le_mul_right _ hK_le
    _ = (K_max * b_data) * d.size := (Nat.mul_assoc K_max b_data d.size).symm

private theorem list_sum_le_length_mul :
    ∀ (l : List ℕ) (M : ℕ), (∀ e ∈ l, e ≤ M) → l.sum ≤ l.length * M
  | [], _, _ => by simp
  | x :: xs, M, h => by
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hx : x ≤ M := h x (List.mem_cons_self ..)
    have hxs := list_sum_le_length_mul xs M fun e he ↦ h e (List.mem_cons_of_mem x he)
    omega

/-- Shared upper bound on `(evalCostComponents (symInterp f).cost xs).sum` over `[Fintype F]`. -/
private theorem sum_evalCostComponents_le_max_arity [Fintype F]
    (symInterp : ∀ f : F, TypeInterp (natTupleKey K hK) (sig.arity f))
    (f : F) (xs : ArgSizeTuple K (sig.arity f).argSorts) (M : ℕ)
    (hM : ∀ e ∈ evalCostComponents (symInterp f).cost xs, e ≤ M) :
    (evalCostComponents (symInterp f).cost xs).sum ≤
      ((Finset.univ.sup fun g : F ↦ (sig.arity g).arityLen) + 1) * M := by
  have h1 := list_sum_le_length_mul _ M hM
  have hlen : (evalCostComponents (symInterp f).cost xs).length ≤
      (Finset.univ.sup fun g : F ↦ (sig.arity g).arityLen) + 1 := by
    rw [length_evalCostComponents]
    have := Finset.le_sup (f := fun g : F ↦ (sig.arity g).arityLen) (Finset.mem_univ f)
    omega
  exact h1.trans (Nat.mul_le_mul_right M hlen)

/-- Lemma 8(i) (`lemma:int-bounds-imply-irc-bounds`, part (i), `main.tex:1701–1705`): over a
finite signature `F`, if `R` is compatible with a sound innermost tuple algebra `(⦇·⦈, J)`
over `natTupleKey K hK` such that `J_f^s` is logarithmically bounded and `J_f^c` is additively
bounded for all `f ∈ F` (with zero-cost constructors), then `irc_R(n) ∈ 𝒪(log n)`. -/
theorem irc_isBigO_log [Finite F]
    (R : TRS sig V)
    (symInterp : ∀ f : F, TypeInterp (natTupleKey K hK) (sig.arity f))
    (hcomp : IsCompatible R ⟨natTupleKey K hK, symInterp⟩)
    (hsound : IsSoundInnermostAlgebra R ⟨natTupleKey K hK, symInterp⟩)
    (hlog : ∀ f : F, IsLogarithmicallyBoundedSize (symInterp f).size)
    (hadd_c : ∀ f : F, IsAdditiveCost (symInterp f).cost) :
    HasBigOBound (irc R) (Nat.log 2) := by
  classical
  let J : CostSizeTupleAlgebra.{u, v, 0} sig := ⟨natTupleKey K hK, symInterp⟩
  let _ : Fintype F := Fintype.ofFinite F
  let A_log : ℕ := (Finset.univ.sup fun f : F ↦ (hlog f).choose) + 1
  let D_coord : ℕ := (Finset.univ.sup fun f : F ↦ argCoordCount K (sig.arity f).argSorts) + 1
  let N_exp : ℕ := 2 * A_log * D_coord + 2
  let M : ℕ := 2 * A_log * N_exp
  have hM_step : A_log * (1 + Nat.log 2 (1 + D_coord * M)) ≤ M := by
    have hlt_pow : 1 + D_coord * M < 2 ^ (2 * N_exp) := by
      have hN1 : N_exp + 1 ≤ 2 ^ N_exp := succ_le_two_pow N_exp
      have hsq : (N_exp + 1) * (N_exp + 1) ≤ 2 ^ (2 * N_exp) := by
        calc
          (N_exp + 1) * (N_exp + 1) ≤ 2 ^ N_exp * 2 ^ N_exp := Nat.mul_le_mul hN1 hN1
          _ = 2 ^ (2 * N_exp) := by
            rw [← Nat.pow_add, Nat.two_mul]
      have hDM : D_coord * M ≤ N_exp * N_exp := by
        have h1 : 2 * A_log * D_coord ≤ N_exp := by dsimp [N_exp]; omega
        calc
          D_coord * M = (2 * A_log * D_coord) * N_exp := by
            dsimp [M]
            rw [← Nat.mul_assoc, Nat.mul_comm D_coord (2 * A_log), Nat.mul_assoc]
          _ ≤ N_exp * N_exp := Nat.mul_le_mul_right N_exp h1
      have hquad : 1 + D_coord * M < (N_exp + 1) * (N_exp + 1) := by
        have hN_pos : 1 ≤ N_exp := by dsimp [N_exp]; omega
        calc
          1 + D_coord * M ≤ 1 + N_exp * N_exp := Nat.add_le_add_left hDM 1
          _ < N_exp * N_exp + N_exp + N_exp + 1 := by omega
          _ = (N_exp + 1) * (N_exp + 1) := by
            simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.add_assoc]
      exact hquad.trans_le hsq
    have hlog_lt : Nat.log 2 (1 + D_coord * M) < 2 * N_exp :=
      Nat.log_lt_of_lt_pow (by omega) hlt_pow
    have hle_2N : 1 + Nat.log 2 (1 + D_coord * M) ≤ 2 * N_exp := by omega
    calc
      A_log * (1 + Nat.log 2 (1 + D_coord * M)) ≤ A_log * (2 * N_exp) :=
        Nat.mul_le_mul_left A_log hle_2N
      _ = M := by
        dsimp [M]
        rw [← Nat.mul_assoc, Nat.mul_comm A_log 2]
  have hdata_M :
      ∀ (α : Valuation J V) {ι : B} (d : Term sig V (.base ι)),
        IsDataTerm R d → ∀ l : Fin (K ι), (interp J α d).size l ≤ M := by
    intro α
    have hrec :
        ∀ {σ : SimpleType B} (s : Term sig V σ),
          IsConstructorSpine R s →
          ∀ (args : TermArgs sig V σ.argSorts),
            AllCoordsLe (termArgsInterpSizes symInterp α args) M →
            ∀ l : Fin (K σ.targetSort), (interp J α (applyArgs s args)).size l ≤ M := by
      intro σ s hs
      induction hs with
      | @sym c _ =>
        intro args hcoords l
        obtain ⟨hsz, _⟩ := interp_applyArgs_natTuple symInterp α (.sym c) args
        rw [hsz]
        have hc_log := (hlog c).choose_spec (termArgsInterpSizes symInterp α args) l
        have ha_le : (hlog c).choose ≤ A_log := by
          have := Finset.le_sup (f := fun f : F ↦ (hlog f).choose) (Finset.mem_univ c)
          dsimp [A_log]
          omega
        have hD_le : argCoordCount K (sig.arity c).argSorts ≤ D_coord := by
          have := Finset.le_sup
            (f := fun f : F ↦ argCoordCount K (sig.arity f).argSorts) (Finset.mem_univ c)
          dsimp [D_coord]
          omega
        have hsum_le : argSizeSum (termArgsInterpSizes symInterp α args) ≤ D_coord * M :=
          (argSizeSum_le_of_allCoordsLe hcoords).trans (Nat.mul_le_mul_right M hD_le)
        have hlog_mono : Nat.log 2 (1 + argSizeSum (termArgsInterpSizes symInterp α args)) ≤
            Nat.log 2 (1 + D_coord * M) :=
          Nat.log_mono_right (by omega)
        calc
          evalSize (symInterp c).size (termArgsInterpSizes symInterp α args) l
              ≤ (hlog c).choose *
                  (1 + Nat.log 2 (1 + argSizeSum (termArgsInterpSizes symInterp α args))) := hc_log
          _ ≤ A_log * (1 + Nat.log 2 (1 + D_coord * M)) :=
            Nat.mul_le_mul ha_le (Nat.add_le_add_left hlog_mono 1)
          _ ≤ M := hM_step
      | @app ι τ s₁ d _ _ ih₁ ih₂ =>
        intro args hcoords
        refine ih₁ (.cons d args) ?_
        rw [termArgsInterpSizes_cons]
        exact ⟨ih₂ .nil trivial, hcoords⟩
    intro ι d hd l
    exact hrec d hd .nil trivial l
  obtain ⟨α, hmaster⟩ := basicTerm_dh_le_defined_cost_sum hcomp hsound
  let A_cost : ℕ := (Finset.univ.sup fun f : F ↦ (hadd_c f).choose) + 1
  let L_max : ℕ := (Finset.univ.sup fun f : F ↦ (sig.arity f).arityLen) + 1
  let B_const : ℕ := L_max * (A_cost + D_coord * M) + 1
  have hirc_bound : ∀ n : ℕ, irc R n ≤ (B_const : ℕ∞) := by
    intro n
    rw [irc_le_iff]
    intro ι s hbs _
    obtain ⟨f, _, args, _, hdh, hcoords, _⟩ := hmaster s hbs
    have hall : AllCoordsLe (termArgsInterpSizes symInterp α args) M :=
      hcoords M fun d hd _ l ↦ hdata_M α d hd l
    have hD_le : argCoordCount K (sig.arity f).argSorts ≤ D_coord := by
      have := Finset.le_sup
        (f := fun g : F ↦ argCoordCount K (sig.arity g).argSorts) (Finset.mem_univ f)
      dsimp [D_coord]
      omega
    have hsum_le : argSizeSum (termArgsInterpSizes symInterp α args) ≤ D_coord * M :=
      (argSizeSum_le_of_allCoordsLe hall).trans (Nat.mul_le_mul_right M hD_le)
    have ha_le : (hadd_c f).choose ≤ A_cost := by
      have := Finset.le_sup (f := fun g : F ↦ (hadd_c g).choose) (Finset.mem_univ f)
      dsimp [A_cost]
      omega
    have hsum_cost := sum_evalCostComponents_le_max_arity symInterp f
      (termArgsInterpSizes symInterp α args) (A_cost + D_coord * M) fun e he ↦ by
        have := (hadd_c f).choose_spec (termArgsInterpSizes symInterp α args) e he
        omega
    have hle_B : (evalCostComponents (symInterp f).cost
        (termArgsInterpSizes symInterp α args)).sum ≤ B_const := by
      dsimp [B_const, L_max]
      omega
    exact hdh.trans (Nat.cast_le.mpr hle_B)
  have hfin : ∀ n : ℕ, irc R n ≠ ⊤ := fun n htop ↦ by
    have h := hirc_bound n
    rw [htop] at h
    exact absurd h (by simp)
  refine ⟨hfin, B_const, 2, by dsimp [B_const]; omega, fun n hn ↦ ?_⟩
  have hlog_pos : 1 ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by decide) (by simpa using hn)
  have hmul : B_const ≤ B_const * Nat.log 2 n := by
    simpa using Nat.mul_le_mul_left B_const hlog_pos
  exact (hirc_bound n).trans (Nat.cast_le.mpr hmul)

/-- Lemma 8(ii) (`lemma:int-bounds-imply-irc-bounds`, part (ii), `main.tex:1707–1710`): over a
finite signature `F`, if `R` is compatible with a sound innermost tuple algebra `(⦇·⦈, J)`
over `natTupleKey K hK` and `J_f` is additively bounded for all `f ∈ F` (with zero-cost
constructors), then `irc_R(n) ∈ 𝒪(n)`. -/
theorem irc_isBigO_linear [Finite F]
    (R : TRS sig V)
    (symInterp : ∀ f : F, TypeInterp (natTupleKey K hK) (sig.arity f))
    (hcomp : IsCompatible R ⟨natTupleKey K hK, symInterp⟩)
    (hsound : IsSoundInnermostAlgebra R ⟨natTupleKey K hK, symInterp⟩)
    (hadd : ∀ f : F, IsAdditiveTuple (symInterp f)) :
    HasBigOBound (irc R) (fun n : ℕ ↦ n) := by
  classical
  let J : CostSizeTupleAlgebra.{u, v, 0} sig := ⟨natTupleKey K hK, symInterp⟩
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨b, hdata_sum⟩ :=
    exists_dataTerm_coordSum_bound R symInterp (fun c _ ↦ (hadd c).2)
  obtain ⟨α, hmaster⟩ := basicTerm_dh_le_defined_cost_sum hcomp hsound
  let A_cost : ℕ := (Finset.univ.sup fun f : F ↦ (hadd f).1.choose) + 1
  let L_max : ℕ := (Finset.univ.sup fun f : F ↦ (sig.arity f).arityLen) + 1
  let C_lin : ℕ := L_max * (A_cost + b) + 1
  have hirc_bound : ∀ n ≥ 1, irc R n ≤ ((C_lin * n : ℕ) : ℕ∞) := by
    intro n hn
    rw [irc_le_iff]
    intro ι s hbs hsn
    obtain ⟨f, _, args, _, hdh, _, hsum⟩ := hmaster s hbs
    have harg_le : argSizeSum (termArgsInterpSizes symInterp α args) ≤ b * n :=
      (hsum b (hdata_sum α)).trans (Nat.mul_le_mul_left b hsn)
    have ha_le : (hadd f).1.choose ≤ A_cost := by
      have := Finset.le_sup (f := fun g : F ↦ (hadd g).1.choose) (Finset.mem_univ f)
      dsimp [A_cost]
      omega
    have hsum_cost := sum_evalCostComponents_le_max_arity symInterp f
      (termArgsInterpSizes symInterp α args) ((A_cost + b) * n) fun e he ↦ by
        have h1 := (hadd f).1.choose_spec (termArgsInterpSizes symInterp α args) e he
        have h2 : A_cost ≤ A_cost * n := by
          simpa using Nat.mul_le_mul_left A_cost hn
        rw [Nat.add_mul]
        omega
    have hle_C : L_max * ((A_cost + b) * n) ≤ C_lin * n := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right n (by dsimp [C_lin]; omega)
    exact hdh.trans (Nat.cast_le.mpr (hsum_cost.trans hle_C))
  have hfin : ∀ n : ℕ, irc R n ≠ ⊤ := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · intro htop
      have h := hirc_bound n (Nat.pos_of_ne_zero hn0)
      rw [htop] at h
      exact not_lt_of_ge h (ENat.natCast_lt_top _)
  exact ⟨hfin, C_lin, 1, by dsimp [C_lin]; omega, hirc_bound⟩

/-- Explicit-degree form of Lemma 8(iii) (`lemma:int-bounds-imply-irc-bounds`, part (iii),
`main.tex:1712–1716`): over a finite signature `F`, if `R` is compatible with a sound innermost
tuple algebra `(⦇·⦈, J)` over `natTupleKey K hK`, `J_c` is additively bounded (with zero cost)
for all constructors `c ∈ C`, and every defined symbol `f ∈ D` has cost bounded by
`a · (1 + ∑_{i, j} x_{ij})^k` for a uniform degree `k ∈ ℕ`, then `irc_R(n) ∈ 𝒪(n^k)`. -/
theorem irc_isBigO_pow [Finite F]
    (R : TRS sig V)
    (symInterp : ∀ f : F, TypeInterp (natTupleKey K hK) (sig.arity f))
    (hcomp : IsCompatible R ⟨natTupleKey K hK, symInterp⟩)
    (hsound : IsSoundInnermostAlgebra R ⟨natTupleKey K hK, symInterp⟩)
    (hadd_ctr : ∀ c : F, IsConstructor R c → IsAdditiveTuple (symInterp c))
    (k : ℕ)
    (hpoly_def : ∀ f : F, IsDefinedSymbol R f →
      ∃ a : ℕ, ∀ xs : ArgSizeTuple K (sig.arity f).argSorts,
        ∀ e ∈ evalCostComponents (symInterp f).cost xs, e ≤ a * (1 + argSizeSum xs) ^ k) :
    HasBigOBound (irc R) (fun n : ℕ ↦ n ^ k) := by
  classical
  let J : CostSizeTupleAlgebra.{u, v, 0} sig := ⟨natTupleKey K hK, symInterp⟩
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨b, hdata_sum⟩ :=
    exists_dataTerm_coordSum_bound R symInterp (fun c hc ↦ (hadd_ctr c hc).2)
  obtain ⟨α, hmaster⟩ := basicTerm_dh_le_defined_cost_sum hcomp hsound
  let coeffDef : F → ℕ := fun f ↦
    if hf : IsDefinedSymbol R f then (hpoly_def f hf).choose else 0
  let A_poly : ℕ := (Finset.univ.sup coeffDef) + 1
  let L_max : ℕ := (Finset.univ.sup fun f : F ↦ (sig.arity f).arityLen) + 1
  let C_poly : ℕ := L_max * (A_poly * (1 + b) ^ k) + 1
  have hirc_bound : ∀ n ≥ 1, irc R n ≤ ((C_poly * n ^ k : ℕ) : ℕ∞) := by
    intro n hn
    rw [irc_le_iff]
    intro ι s hbs hsn
    obtain ⟨f, hf, args, _, hdh, _, hsum⟩ := hmaster s hbs
    have harg_le : argSizeSum (termArgsInterpSizes symInterp α args) ≤ b * n :=
      (hsum b (hdata_sum α)).trans (Nat.mul_le_mul_left b hsn)
    have ha_le : (hpoly_def f hf).choose ≤ A_poly := by
      have hmem := Finset.le_sup (f := coeffDef) (Finset.mem_univ f)
      dsimp [coeffDef, A_poly] at hmem ⊢
      simp only [hf, ↓reduceDIte] at hmem
      omega
    have hsum_cost := sum_evalCostComponents_le_max_arity symInterp f
      (termArgsInterpSizes symInterp α args) (A_poly * ((1 + b) ^ k * n ^ k)) fun e he ↦ by
        have hspec := (hpoly_def f hf).choose_spec
          (termArgsInterpSizes symInterp α args) e he
        have hpow₁ : (1 + argSizeSum (termArgsInterpSizes symInterp α args)) ^ k ≤
            (1 + b * n) ^ k :=
          Nat.pow_le_pow_left (by omega) k
        have h1bn : 1 + b * n ≤ (1 + b) * n := by
          rw [Nat.add_mul, Nat.one_mul]
          omega
        have hpow₂ : (1 + b * n) ^ k ≤ (1 + b) ^ k * n ^ k := by
          rw [← Nat.mul_pow]
          exact Nat.pow_le_pow_left h1bn k
        exact hspec.trans (Nat.mul_le_mul ha_le (hpow₁.trans hpow₂))
    have hle_C : L_max * (A_poly * ((1 + b) ^ k * n ^ k)) ≤ C_poly * n ^ k := by
      rw [← Nat.mul_assoc A_poly, ← Nat.mul_assoc L_max]
      exact Nat.mul_le_mul_right (n ^ k) (by dsimp [C_poly]; omega)
    exact hdh.trans (Nat.cast_le.mpr (hsum_cost.trans hle_C))
  have hfin : ∀ n : ℕ, irc R n ≠ ⊤ := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · intro htop
      have h := hirc_bound n (Nat.pos_of_ne_zero hn0)
      rw [htop] at h
      exact not_lt_of_ge h (ENat.natCast_lt_top _)
  exact ⟨hfin, C_poly, 1, by dsimp [C_poly]; omega, hirc_bound⟩

/-- Lemma 8(iii) (`lemma:int-bounds-imply-irc-bounds`, part (iii), `main.tex:1712–1716`): over a
finite signature `F`, if `R` is compatible with a sound innermost tuple algebra `(⦇·⦈, J)`
over `natTupleKey K hK`, `J_c` is additively bounded (with zero cost) for all constructors
`c ∈ C`, and `J_f` is polynomially bounded for all defined symbols `f ∈ D`, then there exists
`k ∈ ℕ` such that `irc_R(n) ∈ 𝒪(n^k)`. -/
theorem irc_isBigO_poly [Finite F]
    (R : TRS sig V)
    (symInterp : ∀ f : F, TypeInterp (natTupleKey K hK) (sig.arity f))
    (hcomp : IsCompatible R ⟨natTupleKey K hK, symInterp⟩)
    (hsound : IsSoundInnermostAlgebra R ⟨natTupleKey K hK, symInterp⟩)
    (hadd_ctr : ∀ c : F, IsConstructor R c → IsAdditiveTuple (symInterp c))
    (hpoly_def : ∀ f : F, IsDefinedSymbol R f → IsPolynomiallyBoundedTuple (symInterp f)) :
    ∃ k : ℕ, HasBigOBound (irc R) (fun n : ℕ ↦ n ^ k) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let degDef : F → ℕ := fun f ↦
    if hf : IsDefinedSymbol R f then (hpoly_def f hf).1.choose_spec.choose else 0
  let k : ℕ := Finset.univ.sup degDef
  refine ⟨k, irc_isBigO_pow R symInterp hcomp hsound hadd_ctr k fun f hf ↦ ?_⟩
  refine ⟨(hpoly_def f hf).1.choose, fun xs e he ↦ ?_⟩
  have hspec := (hpoly_def f hf).1.choose_spec.choose_spec xs e he
  have hd_le : (hpoly_def f hf).1.choose_spec.choose ≤ k := by
    have hmem := Finset.le_sup (f := degDef) (Finset.mem_univ f)
    dsimp [degDef, k] at hmem ⊢
    simpa only [hf, ↓reduceDIte] using hmem
  have hpow : (1 + argSizeSum xs) ^ (hpoly_def f hf).1.choose_spec.choose ≤
      (1 + argSizeSum xs) ^ k :=
    Nat.pow_le_pow_right (by omega) hd_le
  exact hspec.trans (Nat.mul_le_mul_left _ hpow)

end RuntimeComplexityBounds

end Papers.arxiv_2303_13256
