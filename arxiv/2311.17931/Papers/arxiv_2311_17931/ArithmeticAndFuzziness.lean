module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirco A. Mannucci, "Model Theory of
   Ultrafinitism II: Deconstructing the Term Model (First Draft)", arXiv:2311.17931 (v1),
   https://arxiv.org/abs/2311.17931v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17931.Frames
public import PaperLib.ModelTheory.Arithmetic.SemiringLanguage
public import Mathlib.SetTheory.ZFC.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Graham Arithmetic, Feasible Set Theory, and Depth-Derived Fuzziness

Formalizes the arithmetic and set-theoretic applications of Esenin-Volpin models and the
depth-derived fuzzy truth values corresponding to Sections 5--7 (`main.tex:443-465`,
`main.tex:471-497`, `main.tex:524-591`, `main.tex:601-688`, `main.tex:707-728`) of
`arXiv:2311.17931v1`.

## Main declarations

- `grahamExtraLang`, `grahamLang`, `knuthUpArrow`, `grahamSeq`, `graham64`, `grahamNatStructure`,
  `ModelsInt`, `ModelsSentence`, `ModelsTheory`, `grahamAxioms`, `graham64Inaccessible`,
  `graham64Theory`, `grahamAxioms_true_in_nat`, `graham64Theory_unsatisfiable`.
- `Fig1World`, `figDom`, `figure1VolpinFrame`, `worldDepth_fig1_w6`, `worldDepth_fig1_w7`,
  `worldDepth_fig1_w8`, `maxDepth_figure1VolpinFrame`, `figure1_nonvacuous`.
- `inaccSeq`, `inaccAxiom`, `inaccTheory`, `inaccAxiom_false_in_nat`,
  `inaccTheory_refuted_in_nat`.
- `vonNeumannNat`, `IsFIZFClosed`, `vonNeumannNat_feasible`, `fizf_inconsistent`, `fizfLang`,
  `Fig2World`, `fig2VolpinFrame`, `fig2_empty_forced`, `fig2_holes_and_transfinite_proxy`.
- `depthFuzzyValue`, `minForcingDepth`, `minForcingDepth_and`, `minForcingDepth_or`,
  `imp_depth_counterexample`, `all_depth_counterexample`.

## Source correspondence

- `main.tex:443-465`: `grahamExtraLang`, `grahamLang`, `knuthUpArrow`, `grahamSeq`, `graham64`,
  `grahamNatStructure`, `grahamAxioms`, `graham64Inaccessible`, `grahamAxioms_true_in_nat`,
  `graham64Theory_unsatisfiable`.
- `main.tex:471-497`: `Fig1World`, `figDom`, `figure1VolpinFrame`, `worldDepth_fig1_w6`,
  `worldDepth_fig1_w7`, `worldDepth_fig1_w8`, `maxDepth_figure1VolpinFrame`.
- `main.tex:524-591`: `vonNeumannNat`, `IsFIZFClosed`, `vonNeumannNat_feasible`,
  `fizf_inconsistent`, `fizfLang`, `Fig2World`, `fig2VolpinFrame`.
- `main.tex:601-688`: `depthFuzzyValue`, `minForcingDepth`, `minForcingDepth_and`,
  `minForcingDepth_or`, `imp_depth_counterexample`, `all_depth_counterexample`.
- `main.tex:707-728`: `inaccSeq`, `inaccAxiom`, `inaccTheory`, `inaccAxiom_false_in_nat`,
  `inaccTheory_refuted_in_nat`.

## Formalization Notes

- `main.tex:480,483` (Figure 1): `w_8` omits `2^2 = 4` present in its ancestor `w_5`, so
  `figDom .w8` includes `4` alongside `0, 1, 65536, g_64` to satisfy domain persistence.
- `main.tex:617-618`: the implication formula omits `(d - ·)/d` normalization and fails as a
  depth identity (`imp_depth_counterexample`).
- `main.tex:622-624`: universal forcing checks weak extensions `w ≤ w_1`, so at a leaf of
  depth `d`, `∀ x, φ(x)` can be forced at depth `d` rather than `d + 1`
  (`all_depth_counterexample`).
-/

public section

namespace Papers.arxiv_2311_17931

open FirstOrder FirstOrder.Language

universe u v w u'

/-! ### 1. Graham Arithmetic, Up-Arrow Growth, and Classical Unsatisfiability -/

section GrahamArithmetic

/-- Additional function symbols for Graham arithmetic: successor `S` and Knuth up-arrow `↑`. -/
inductive grahamExtraFunc : ℕ → Type
  /-- Unary successor function symbol `S`. -/
  | succ : grahamExtraFunc 1
  /-- Ternary Knuth up-arrow function symbol `x ↑^z y`. -/
  | upArrow : grahamExtraFunc 3
  deriving DecidableEq

/-- Additional relation symbol for Graham arithmetic: binary strict order `<`. -/
inductive grahamExtraRel : ℕ → Type
  /-- Strict less-than relation symbol `<`. -/
  | lt : grahamExtraRel 2
  deriving DecidableEq

/-- Signature extension `(S, ↑, <)` for Graham arithmetic. -/
@[expose] def grahamExtraLang : FirstOrder.Language.{0, 0} where
  Functions := grahamExtraFunc
  Relations := grahamExtraRel

/-- First-order language of Graham arithmetic: `(0, 1, +, *, ≤)` extended by `(S, ↑, <)`. -/
@[expose] def grahamLang : FirstOrder.Language.{0, 0} :=
  FirstOrder.Language.arithmetic.sum grahamExtraLang

/-- Zero-indexed Knuth up-arrow operation `x ↑^z y` on natural numbers. -/
def knuthUpArrow (x : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => x
  | 0, y + 1 => x * knuthUpArrow x 0 y
  | z + 1, y + 1 => knuthUpArrow x z (knuthUpArrow x (z + 1) y)

/-- Base case `x ↑^z 0 = x` of `knuthUpArrow`. -/
lemma knuthUpArrow_zero_right (x z : ℕ) : knuthUpArrow x z 0 = x := by
  cases z <;> simp [knuthUpArrow]

/-- Zero-arrow step `x ↑^0 (y + 1) = x * (x ↑^0 y)` of `knuthUpArrow`. -/
lemma knuthUpArrow_zero_succ (x y : ℕ) :
    knuthUpArrow x 0 (y + 1) = x * knuthUpArrow x 0 y := by
  simp [knuthUpArrow]

/-- Higher-arrow step `x ↑^(z + 1) (y + 1) = x ↑^z (x ↑^(z + 1) y)` of `knuthUpArrow`. -/
lemma knuthUpArrow_succ_succ (x z y : ℕ) :
    knuthUpArrow x (z + 1) (y + 1) = knuthUpArrow x z (knuthUpArrow x (z + 1) y) := by
  simp [knuthUpArrow]

private lemma knuthUpArrow_ge_base {x : ℕ} (hx : 1 ≤ x) (z y : ℕ) : x ≤ knuthUpArrow x z y := by
  induction z generalizing y with
  | zero =>
    induction y with
    | zero => rw [knuthUpArrow_zero_right]
    | succ y ih =>
      rw [knuthUpArrow_zero_succ]
      exact le_mul_of_one_le_right (Nat.zero_le x) (le_trans hx ih)
  | succ z ihz =>
    induction y with
    | zero => rw [knuthUpArrow_zero_right]
    | succ y _ => rw [knuthUpArrow_succ_succ]; exact ihz _

private lemma knuthUpArrow_gt_right {x : ℕ} (hx : 2 ≤ x) (z y : ℕ) : y < knuthUpArrow x z y := by
  induction z generalizing y with
  | zero =>
    induction y with
    | zero => rw [knuthUpArrow_zero_right]; omega
    | succ y ih =>
      rw [knuthUpArrow_zero_succ]
      have hge : 2 ≤ knuthUpArrow x 0 y := le_trans hx (knuthUpArrow_ge_base (by omega) 0 y)
      have h2 : y + 1 < 2 * knuthUpArrow x 0 y := by omega
      exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ hx)
  | succ z ihz =>
    induction y with
    | zero => rw [knuthUpArrow_zero_right]; omega
    | succ y ih => rw [knuthUpArrow_succ_succ]; exact lt_of_le_of_lt ih (ihz _)

private lemma knuthUpArrow_lt_succ_right {x : ℕ} (hx : 2 ≤ x) (z y : ℕ) :
    knuthUpArrow x z y < knuthUpArrow x z (y + 1) := by
  cases z with
  | zero =>
    rw [knuthUpArrow_zero_succ]
    have hpos : 0 < knuthUpArrow x 0 y :=
      lt_of_lt_of_le Nat.zero_lt_two (le_trans hx (knuthUpArrow_ge_base (by omega) 0 y))
    exact lt_of_lt_of_le (by omega : knuthUpArrow x 0 y < 2 * knuthUpArrow x 0 y)
      (Nat.mul_le_mul_right _ hx)
  | succ z => rw [knuthUpArrow_succ_succ]; exact knuthUpArrow_gt_right hx z _

private lemma knuthUpArrow_mono_right {x : ℕ} (hx : 2 ≤ x) (z : ℕ) {y₁ y₂ : ℕ} (hy : y₁ ≤ y₂) :
    knuthUpArrow x z y₁ ≤ knuthUpArrow x z y₂ := by
  induction hy with
  | refl => exact le_rfl
  | @step m _ ih => exact le_trans ih (le_of_lt (knuthUpArrow_lt_succ_right hx z m))

/-- Graham's sequence `g_n` defined by `g_1 = 3 ↑^3 2` and `g_{n+1} = 3 ↑^{g_n} 2`. -/
def grahamSeq : ℕ → ℕ
  | 0 => 0
  | 1 => knuthUpArrow 3 3 2
  | n + 2 => knuthUpArrow 3 (grahamSeq (n + 1)) 2

lemma grahamSeq_zero : grahamSeq 0 = 0 := by rfl

lemma grahamSeq_one : grahamSeq 1 = knuthUpArrow 3 3 2 := by rfl

lemma grahamSeq_succ_succ (n : ℕ) :
    grahamSeq (n + 2) = knuthUpArrow 3 (grahamSeq (n + 1)) 2 := by rfl

/-- Graham's number `g_64`. -/
abbrev graham64 : ℕ := grahamSeq 64

private lemma knuthUpArrow_three_two_lt_succ (z : ℕ) :
    knuthUpArrow 3 z 2 < knuthUpArrow 3 (z + 1) 2 := by
  have h1 : knuthUpArrow 3 z 2 < knuthUpArrow 3 z 3 := knuthUpArrow_lt_succ_right (by omega) z 2
  have h2 : knuthUpArrow 3 z 3 = knuthUpArrow 3 (z + 1) 1 := by
    rw [show (1 : ℕ) = 0 + 1 by rfl, knuthUpArrow_succ_succ, knuthUpArrow_zero_right]
  have h3 : knuthUpArrow 3 (z + 1) 1 < knuthUpArrow 3 (z + 1) 2 :=
    knuthUpArrow_lt_succ_right (by omega) (z + 1) 1
  omega

private lemma knuthUpArrow_three_lt_two (z : ℕ) : z < knuthUpArrow 3 z 2 := by
  induction z with
  | zero =>
    rw [show (2 : ℕ) = 1 + 1 by rfl, knuthUpArrow_zero_succ, knuthUpArrow_zero_succ,
      knuthUpArrow_zero_right]
    decide
  | succ z ih => exact lt_of_le_of_lt ih (knuthUpArrow_three_two_lt_succ z)

private lemma pow_base_lt_grahamSeq_one : 65536 < grahamSeq 1 := by
  have h10 : 65536 < knuthUpArrow 3 0 10 := by
    simp only [knuthUpArrow_zero_succ, knuthUpArrow_zero_right]
    decide
  have h81 : 10 ≤ knuthUpArrow 3 1 1 := by
    rw [show (1 : ℕ) = 0 + 1 by rfl, knuthUpArrow_succ_succ, knuthUpArrow_zero_right]
    simp only [knuthUpArrow_zero_succ, knuthUpArrow_zero_right]
    decide
  have h12 : knuthUpArrow 3 0 10 ≤ knuthUpArrow 3 1 2 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, knuthUpArrow_succ_succ]
    exact knuthUpArrow_mono_right (by omega) 0 h81
  have h23 : knuthUpArrow 3 1 2 < knuthUpArrow 3 3 2 :=
    lt_trans (knuthUpArrow_three_two_lt_succ 1) (knuthUpArrow_three_two_lt_succ 2)
  rw [grahamSeq_one]; omega

private lemma grahamSeq_strictMono_succ (n : ℕ) : grahamSeq (n + 1) < grahamSeq (n + 2) := by
  rw [grahamSeq_succ_succ]; exact knuthUpArrow_three_lt_two _

private lemma lt_graham64 : 65536 < graham64 := by
  have hmono : ∀ n : ℕ, 65536 < grahamSeq (n + 1) := by
    intro n
    induction n with
    | zero => exact pow_base_lt_grahamSeq_one
    | succ n ih => exact lt_trans ih (grahamSeq_strictMono_succ n)
  exact hmono 63

/-- Classical satisfaction of an intuitionistic bounded `L`-formula in an `L`-structure `S`. -/
def ModelsInt {L : FirstOrder.Language.{u, v}} {U : Type w} (S : L.Structure U) :
    ∀ {n : ℕ}, IntBoundedFormula L Empty n → (Fin n → U) → Prop
  | _, .falsum, _ => False
  | _, .equal t₁ t₂, ρ =>
      @Term.realize L U S _ (Sum.elim Empty.elim ρ) t₁ =
        @Term.realize L U S _ (Sum.elim Empty.elim ρ) t₂
  | _, .rel R ts, ρ =>
      @Structure.RelMap L U S _ R
        (fun i ↦ @Term.realize L U S _ (Sum.elim Empty.elim ρ) (ts i))
  | _, .and φ ψ, ρ => ModelsInt S φ ρ ∧ ModelsInt S ψ ρ
  | _, .or φ ψ, ρ => ModelsInt S φ ρ ∨ ModelsInt S ψ ρ
  | _, .imp φ ψ, ρ => ModelsInt S φ ρ → ModelsInt S ψ ρ
  | _, .all φ, ρ => ∀ a : U, ModelsInt S φ (Fin.snoc ρ a)
  | _, .ex φ, ρ => ∃ a : U, ModelsInt S φ (Fin.snoc ρ a)

/-- Classical satisfaction of a closed intuitionistic sentence in an `L`-structure `S`. -/
def ModelsSentence {L : FirstOrder.Language.{u, v}} {U : Type w} (S : L.Structure U)
    (φ : IntSentence L) : Prop :=
  ModelsInt S φ Fin.elim0

/-- Classical satisfaction of a set of closed intuitionistic sentences in an `L`-structure `S`. -/
def ModelsTheory {L : FirstOrder.Language.{u, v}} {U : Type w} (S : L.Structure U)
    (T : IntTheory L) : Prop :=
  ∀ φ ∈ T, ModelsSentence S φ

@[simp] lemma modelsInt_falsum {L : FirstOrder.Language.{u, v}} {U : Type w} (S : L.Structure U)
    {n : ℕ} (ρ : Fin n → U) : ModelsInt S .falsum ρ ↔ False := by simp [ModelsInt]

@[simp] lemma modelsInt_equal {L : FirstOrder.Language.{u, v}} {U : Type w} (S : L.Structure U)
    {n : ℕ} (t₁ t₂ : L.Term (Empty ⊕ Fin n)) (ρ : Fin n → U) :
    ModelsInt S (.equal t₁ t₂) ρ ↔
      @Term.realize L U S _ (Sum.elim Empty.elim ρ) t₁ =
        @Term.realize L U S _ (Sum.elim Empty.elim ρ) t₂ := by simp [ModelsInt]

@[simp] lemma modelsInt_rel {L : FirstOrder.Language.{u, v}} {U : Type w} (S : L.Structure U)
    {n l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (Empty ⊕ Fin n)) (ρ : Fin n → U) :
    ModelsInt S (.rel R ts) ρ ↔
      @Structure.RelMap L U S _ R
        (fun i ↦ @Term.realize L U S _ (Sum.elim Empty.elim ρ) (ts i)) := by simp [ModelsInt]

@[simp] lemma modelsInt_and {L : FirstOrder.Language.{u, v}} {U : Type w} (S : L.Structure U)
    {n : ℕ} (φ ψ : IntBoundedFormula L Empty n) (ρ : Fin n → U) :
    ModelsInt S (.and φ ψ) ρ ↔ ModelsInt S φ ρ ∧ ModelsInt S ψ ρ := by simp [ModelsInt]

@[simp] lemma modelsInt_or {L : FirstOrder.Language.{u, v}} {U : Type w} (S : L.Structure U)
    {n : ℕ} (φ ψ : IntBoundedFormula L Empty n) (ρ : Fin n → U) :
    ModelsInt S (.or φ ψ) ρ ↔ ModelsInt S φ ρ ∨ ModelsInt S ψ ρ := by simp [ModelsInt]

@[simp] lemma modelsInt_imp {L : FirstOrder.Language.{u, v}} {U : Type w} (S : L.Structure U)
    {n : ℕ} (φ ψ : IntBoundedFormula L Empty n) (ρ : Fin n → U) :
    ModelsInt S (.imp φ ψ) ρ ↔ (ModelsInt S φ ρ → ModelsInt S ψ ρ) := by simp [ModelsInt]

@[simp] lemma modelsInt_all {L : FirstOrder.Language.{u, v}} {U : Type w} (S : L.Structure U)
    {n : ℕ} (φ : IntBoundedFormula L Empty (n + 1)) (ρ : Fin n → U) :
    ModelsInt S (.all φ) ρ ↔ ∀ a : U, ModelsInt S φ (Fin.snoc ρ a) := by simp [ModelsInt]

@[simp] lemma modelsInt_ex {L : FirstOrder.Language.{u, v}} {U : Type w} (S : L.Structure U)
    {n : ℕ} (φ : IntBoundedFormula L Empty (n + 1)) (ρ : Fin n → U) :
    ModelsInt S (.ex φ) ρ ↔ ∃ a : U, ModelsInt S φ (Fin.snoc ρ a) := by simp [ModelsInt]

lemma modelsSentence_def {L : FirstOrder.Language.{u, v}} {U : Type w} (S : L.Structure U)
    (φ : IntSentence L) : ModelsSentence S φ = ModelsInt S φ Fin.elim0 := by rfl

/-- Canonical `grahamLang`-structure on `ℕ`, extending `CompatibleArithmetic ℕ` with `Nat.succ`,
`knuthUpArrow`, and `(<)`. -/
@[instance_reducible]
def grahamNatStructure : grahamLang.Structure ℕ where
  funMap
    | .inl f => FirstOrder.Arithmetic.instCompatibleArithmeticNat.funMap f
    | .inr .succ => fun x ↦ Nat.succ (x 0)
    | .inr .upArrow => fun x ↦ knuthUpArrow (x 0) (x 1) (x 2)
  RelMap
    | .inl r => FirstOrder.Arithmetic.instCompatibleArithmeticNat.RelMap r
    | .inr .lt => fun x ↦ x 0 < x 1

/-- Constant symbol `0` term in `grahamLang`. -/
abbrev gZero {α : Type*} : grahamLang.Term α := .func (.inl (.inl .zero)) ![]
/-- Constant symbol `1` term in `grahamLang`. -/
abbrev gOne {α : Type*} : grahamLang.Term α := .func (.inl (.inl .one)) ![]
/-- Binary addition term in `grahamLang`. -/
abbrev gAdd {α : Type*} (t₁ t₂ : grahamLang.Term α) : grahamLang.Term α :=
  .func (.inl (.inl .add)) ![t₁, t₂]
/-- Binary multiplication term in `grahamLang`. -/
abbrev gMul {α : Type*} (t₁ t₂ : grahamLang.Term α) : grahamLang.Term α :=
  .func (.inl (.inl .mul)) ![t₁, t₂]
/-- Unary successor term in `grahamLang`. -/
abbrev gSucc {α : Type*} (t : grahamLang.Term α) : grahamLang.Term α := .func (.inr .succ) ![t]
/-- Ternary Knuth up-arrow term in `grahamLang`. -/
abbrev gUpArrow {α : Type*} (x z y : grahamLang.Term α) : grahamLang.Term α :=
  .func (.inr .upArrow) ![x, z, y]
/-- Binary `≤` relation symbol in `grahamLang`. -/
abbrev gLeRel : grahamLang.Relations 2 := .inl (.inr .le)
/-- Binary `<` relation symbol in `grahamLang`. -/
abbrev gLtRel : grahamLang.Relations 2 := .inr .lt
/-- Bound variable term in `grahamLang`. -/
abbrev gBv {n : ℕ} (i : Fin n) : grahamLang.Term (Empty ⊕ Fin n) := .var (.inr i)
/-- Atomic equality formula in `grahamLang`. -/
abbrev gEq {n : ℕ} (t₁ t₂ : grahamLang.Term (Empty ⊕ Fin n)) :
    IntBoundedFormula grahamLang Empty n := .equal t₁ t₂
/-- Atomic `≤` formula in `grahamLang`. -/
abbrev gLe {n : ℕ} (t₁ t₂ : grahamLang.Term (Empty ⊕ Fin n)) :
    IntBoundedFormula grahamLang Empty n := .rel gLeRel ![t₁, t₂]
/-- Atomic `<` formula in `grahamLang`. -/
abbrev gLt {n : ℕ} (t₁ t₂ : grahamLang.Term (Empty ⊕ Fin n)) :
    IntBoundedFormula grahamLang Empty n := .rel gLtRel ![t₁, t₂]

/-- Successor numeral `S^n 0` as a `grahamLang`-term. -/
def gNumeral {α : Type*} : ℕ → grahamLang.Term α
  | 0 => gZero
  | n + 1 => gSucc (gNumeral n)

/-- Syntactic Graham term representing `g_n`. -/
def grahamTerm {α : Type*} : ℕ → grahamLang.Term α
  | 0 => gZero
  | 1 => gUpArrow (gNumeral 3) (gNumeral 3) (gNumeral 2)
  | n + 2 => gUpArrow (gNumeral 3) (grahamTerm (n + 1)) (gNumeral 2)

/-- Closed `grahamLang`-term representing `g_64`. -/
def g64Term : grahamLang.Term Empty := grahamTerm 64

@[simp] private lemma realize_gZero_nat {α : Type*} (v : α → ℕ) :
    @Term.realize grahamLang ℕ grahamNatStructure α v gZero = 0 := by rfl

@[simp] private lemma realize_gOne_nat {α : Type*} (v : α → ℕ) :
    @Term.realize grahamLang ℕ grahamNatStructure α v gOne = 1 := by rfl

@[simp] private lemma realize_gAdd_nat {α : Type*} (v : α → ℕ) (t₁ t₂ : grahamLang.Term α) :
    @Term.realize grahamLang ℕ grahamNatStructure α v (gAdd t₁ t₂) =
      @Term.realize grahamLang ℕ grahamNatStructure α v t₁ +
        @Term.realize grahamLang ℕ grahamNatStructure α v t₂ := by rfl

@[simp] private lemma realize_gMul_nat {α : Type*} (v : α → ℕ) (t₁ t₂ : grahamLang.Term α) :
    @Term.realize grahamLang ℕ grahamNatStructure α v (gMul t₁ t₂) =
      @Term.realize grahamLang ℕ grahamNatStructure α v t₁ *
        @Term.realize grahamLang ℕ grahamNatStructure α v t₂ := by rfl

@[simp] private lemma realize_gSucc_nat {α : Type*} (v : α → ℕ) (t : grahamLang.Term α) :
    @Term.realize grahamLang ℕ grahamNatStructure α v (gSucc t) =
      @Term.realize grahamLang ℕ grahamNatStructure α v t + 1 := by rfl

@[simp] private lemma realize_gUpArrow_nat {α : Type*} (v : α → ℕ)
    (x z y : grahamLang.Term α) :
    @Term.realize grahamLang ℕ grahamNatStructure α v (gUpArrow x z y) =
      knuthUpArrow (@Term.realize grahamLang ℕ grahamNatStructure α v x)
        (@Term.realize grahamLang ℕ grahamNatStructure α v z)
        (@Term.realize grahamLang ℕ grahamNatStructure α v y) := by rfl

@[simp] private lemma realize_gNumeral_nat {α : Type*} (v : α → ℕ) (n : ℕ) :
    @Term.realize grahamLang ℕ grahamNatStructure α v (gNumeral n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [gNumeral, realize_gSucc_nat, ih]

private lemma realize_grahamTerm_nat {α : Type*} (v : α → ℕ) (n : ℕ) :
    @Term.realize grahamLang ℕ grahamNatStructure α v (grahamTerm n) = grahamSeq n := by
  match n with
  | 0 => rfl
  | 1 =>
    rw [grahamTerm, realize_gUpArrow_nat, realize_gNumeral_nat, realize_gNumeral_nat,
      grahamSeq_one]
  | n + 2 =>
    rw [grahamTerm, realize_gUpArrow_nat, realize_gNumeral_nat, realize_gNumeral_nat,
      realize_grahamTerm_nat v (n + 1), grahamSeq_succ_succ]

private lemma realize_g64Term_nat :
    @Term.realize grahamLang ℕ grahamNatStructure Empty Empty.elim g64Term = graham64 :=
  realize_grahamTerm_nat Empty.elim 64

/-- Finite list of axioms for Graham arithmetic: Robinson's `Q`, order/irreflexivity axioms,
and the three Knuth up-arrow axioms. -/
def grahamAxiomList : List (IntSentence grahamLang) :=
  [ .all (gEq (gSucc (gBv 0)) gZero).neg
  , .all (.all (.imp (gEq (gSucc (gBv 0)) (gSucc (gBv 1))) (gEq (gBv 0) (gBv 1))))
  , .all (.or (gEq (gBv 0) gZero) (.ex (gEq (gBv 0) (gSucc (gBv 1)))))
  , .all (gEq (gAdd (gBv 0) gZero) (gBv 0))
  , .all (.all (gEq (gAdd (gBv 0) (gSucc (gBv 1))) (gSucc (gAdd (gBv 0) (gBv 1)))))
  , .all (gEq (gMul (gBv 0) gZero) gZero)
  , .all (.all (gEq (gMul (gBv 0) (gSucc (gBv 1))) (gAdd (gMul (gBv 0) (gBv 1)) (gBv 0))))
  , gEq gOne (gSucc gZero)
  , .all (gLt (gBv 0) (gBv 0)).neg
  , .all (gLt (gBv 0) gZero).neg
  , .all (.all (IntBoundedFormula.biimp (gLt (gBv 0) (gSucc (gBv 1)))
      (.or (gLt (gBv 0) (gBv 1)) (gEq (gBv 0) (gBv 1)))))
  , .all (.all (IntBoundedFormula.biimp (gLe (gBv 0) (gBv 1))
      (.or (gLt (gBv 0) (gBv 1)) (gEq (gBv 0) (gBv 1)))))
  , .all (.all (gEq (gUpArrow (gBv 0) (gBv 1) gZero) (gBv 0)))
  , .all (.all (gEq (gUpArrow (gBv 0) gZero (gSucc (gBv 1)))
      (gMul (gBv 0) (gUpArrow (gBv 0) gZero (gBv 1)))))
  , .all (.all (.all (gEq (gUpArrow (gBv 0) (gSucc (gBv 1)) (gSucc (gBv 2)))
      (gUpArrow (gBv 0) (gBv 1) (gUpArrow (gBv 0) (gSucc (gBv 1)) (gBv 2)))))) ]

/-- Formal theory of Graham arithmetic `GRAHAM`. -/
def grahamAxioms : IntTheory grahamLang := {φ | φ ∈ grahamAxiomList}

/-- Sentence asserting inaccessibility of `g_64`: `∀ n, n < g_64`. -/
def graham64Inaccessible : IntSentence grahamLang :=
  .all (gLt (gBv 0) (g64Term.relabel Sum.inl))

/-- Inconsistent theory `GRAHAM(g_64)` extending `grahamAxioms` with `graham64Inaccessible`. -/
def graham64Theory : IntTheory grahamLang := insert graham64Inaccessible grahamAxioms

/-- Every axiom of `grahamAxioms` holds in the standard natural-number structure. -/
theorem grahamAxioms_true_in_nat : ModelsTheory grahamNatStructure grahamAxioms := by
  intro φ hφ
  rw [modelsSentence_def]
  change φ ∈ grahamAxiomList at hφ
  simp only [grahamAxiomList, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · simp [IntBoundedFormula.neg_def]
  · intro x y h; simpa using h
  · intro x; cases x with | zero => left; rfl | succ n => right; exact ⟨n, rfl⟩
  · intro x; rfl
  · intro x y; rfl
  · intro x
    simp only [modelsInt_equal, realize_gMul_nat, realize_gZero_nat]
    exact Nat.mul_zero x
  · intro x y; simp only [modelsInt_equal, realize_gMul_nat, realize_gSucc_nat, realize_gAdd_nat]
    change x * (y + 1) = x * y + x; ring
  · rfl
  · intro x
    simp only [IntBoundedFormula.neg_def, modelsInt_imp, modelsInt_rel, modelsInt_falsum]
    intro h; exact Nat.lt_irrefl x h
  · intro x
    simp only [IntBoundedFormula.neg_def, modelsInt_imp, modelsInt_rel, modelsInt_falsum]
    intro h; exact Nat.not_lt_zero x h
  · intro x y
    simp only [IntBoundedFormula.biimp_def, modelsInt_and, modelsInt_imp, modelsInt_rel,
      modelsInt_or, modelsInt_equal]
    change (x < y + 1 → x < y ∨ x = y) ∧ (x < y ∨ x = y → x < y + 1); omega
  · intro x y
    simp only [IntBoundedFormula.biimp_def, modelsInt_and, modelsInt_imp, modelsInt_rel,
      modelsInt_or, modelsInt_equal]
    change (x ≤ y → x < y ∨ x = y) ∧ (x < y ∨ x = y → x ≤ y); omega
  · intro x z; simp only [modelsInt_equal, realize_gUpArrow_nat, realize_gZero_nat]
    exact knuthUpArrow_zero_right _ _
  · intro x y
    simp only [modelsInt_equal, realize_gUpArrow_nat, realize_gZero_nat, realize_gSucc_nat,
      realize_gMul_nat]
    exact knuthUpArrow_zero_succ _ _
  · intro x z y; simp only [modelsInt_equal, realize_gUpArrow_nat, realize_gSucc_nat]
    exact knuthUpArrow_succ_succ _ _ _

/-- No `grahamLang`-structure satisfying the order/irreflexivity axioms of `grahamAxioms` can
satisfy `graham64Inaccessible`. -/
theorem graham64Theory_unsatisfiable {U : Type*} (S : grahamLang.Structure U)
    (hS : ModelsTheory S graham64Theory) : False := by
  have hirrefl : ModelsSentence S (.all (gLt (gBv 0) (gBv 0)).neg) := by
    refine hS _ (Set.mem_insert_of_mem _ ?_)
    change (.all (gLt (gBv 0) (gBv 0)).neg) ∈ grahamAxiomList
    simp [grahamAxiomList]
  have hinacc : ModelsSentence S graham64Inaccessible := hS _ (Set.mem_insert _ _)
  let b : U := @Term.realize grahamLang U S Empty Empty.elim g64Term
  simp only [graham64Inaccessible, modelsSentence_def, modelsInt_all, modelsInt_rel] at hinacc
  have hspec := hinacc b
  have hrelabel :
      @Term.realize grahamLang U S (Empty ⊕ Fin 1) (Sum.elim Empty.elim (Fin.snoc Fin.elim0 b))
        (g64Term.relabel Sum.inl) = b := by
    let _ := S; rw [Term.realize_relabel]; rfl
  have heval :
      (fun i : Fin 2 ↦ @Term.realize grahamLang U S (Empty ⊕ Fin 1)
        (Sum.elim Empty.elim (Fin.snoc Fin.elim0 b)) (![gBv 0, g64Term.relabel Sum.inl] i)) =
        ![b, b] := by
    ext i; fin_cases i <;> [rfl; exact hrelabel]
  rw [heval] at hspec
  simp only [modelsSentence_def, modelsInt_all, IntBoundedFormula.neg_def, modelsInt_imp,
    modelsInt_rel, modelsInt_falsum] at hirrefl
  have heval2 :
      (fun i : Fin 2 ↦ @Term.realize grahamLang U S (Empty ⊕ Fin 1)
        (Sum.elim Empty.elim (Fin.snoc Fin.elim0 b)) (![gBv 0, gBv 0] i)) = ![b, b] := by
    ext i; fin_cases i <;> rfl
  exact hirrefl b (heval2 ▸ hspec)

/-- In the standard model `ℕ`, `graham64Inaccessible` fails explicitly at `n = graham64`. -/
theorem graham64Inaccessible_false_in_nat_at_graham64 :
    ¬ ModelsInt grahamNatStructure (gLt (gBv 0) (g64Term.relabel Sum.inl)) ![graham64] := by
  simp only [modelsInt_rel]
  have hrel :
      @Term.realize grahamLang ℕ grahamNatStructure (Empty ⊕ Fin 1)
        (Sum.elim Empty.elim ![graham64]) (g64Term.relabel Sum.inl) = graham64 := by
    let _ := grahamNatStructure; rw [Term.realize_relabel]; exact realize_g64Term_nat
  change ¬ (graham64 <
    @Term.realize grahamLang ℕ grahamNatStructure (Empty ⊕ Fin 1)
      (Sum.elim Empty.elim ![graham64]) (g64Term.relabel Sum.inl))
  rw [hrel]; exact Nat.lt_irrefl graham64

end GrahamArithmetic

/-! ### 2. Figure 1 Volpin Frame and Chains of Inaccessibles -/

section Figure1AndInaccessibles

/-- Eight-world finite rooted tree for Figure 1 of the paper. -/
inductive Fig1World : Type
  /-- Root world `{0}`. -/ | w1
  /-- Branch world `{0, 1}`. -/ | w2
  /-- Branch world `{0, 2}`. -/ | w3
  /-- World `{0, 1, 2}`. -/ | w4
  /-- World `{0, 1, 4}`. -/ | w5
  /-- Leaf world `{0, 2, 16}`. -/ | w6
  /-- Leaf world `{0, 1, 2, 16}`. -/ | w7
  /-- Leaf world `{0, 1, 4, 65536, g_64}`. -/ | w8
  deriving DecidableEq

namespace Fig1World

/-- Equivalence `Fig1World ≃ Fin 8`. -/
def equivFin : Fig1World ≃ Fin 8 where
  toFun | w1 => 0 | w2 => 1 | w3 => 2 | w4 => 3 | w5 => 4 | w6 => 5 | w7 => 6 | w8 => 7
  invFun | 0 => w1 | 1 => w2 | 2 => w3 | 3 => w4 | 4 => w5 | 5 => w6 | 6 => w7 | 7 => w8
  left_inv w := by cases w <;> rfl
  right_inv i := by rcases i with ⟨v, hv⟩; match v with | 0|1|2|3|4|5|6|7 => rfl | _+8 => omega

instance instFintype : Fintype Fig1World := Fintype.ofEquiv (Fin 8) equivFin.symm

/-- Decidable tree ancestor relation on `Fig1World`. -/
def leBool : Fig1World → Fig1World → Bool
  | w1, _ => true
  | w2, w2 | w2, w4 | w2, w5 | w2, w7 | w2, w8 => true
  | w3, w3 | w3, w6 | w4, w4 | w4, w7 | w5, w5 | w5, w8 => true
  | w6, w6 | w7, w7 | w8, w8 => true
  | _, _ => false

instance instPartialOrder : PartialOrder Fig1World where
  le u v := leBool u v = true
  le_refl u := by cases u <;> rfl
  le_trans u v w h₁ h₂ := by cases u <;> cases v <;> cases w <;> simp_all [leBool]
  le_antisymm u v h₁ h₂ := by cases u <;> cases v <;> simp_all [leBool]

instance instDecidableLE : DecidableRel (· ≤ · : Fig1World → Fig1World → Prop) :=
  fun u v ↦ inferInstanceAs (Decidable (leBool u v = true))

instance instDecidableLT : DecidableRel (· < · : Fig1World → Fig1World → Prop) :=
  fun u v ↦ decidable_of_iff (u ≤ v ∧ ¬ v ≤ u) lt_iff_le_not_ge.symm

instance instOrderBot : OrderBot Fig1World where
  bot := w1
  bot_le w := by cases w <;> rfl

lemma tree_pred_linear (w u₁ u₂ : Fig1World) (h₁ : u₁ ≤ w) (h₂ : u₂ ≤ w) :
    u₁ ≤ u₂ ∨ u₂ ≤ u₁ := by
  cases w <;> cases u₁ <;> cases u₂ <;> simp_all [LE.le, leBool]

end Fig1World

/-- World domains for the Figure 1 Esenin-Volpin model of Graham arithmetic. -/
def figDom : Fig1World → Set ℕ
  | .w1 => {0}
  | .w2 => {0, 1}
  | .w3 => {0, 2}
  | .w4 => {0, 1, 2}
  | .w5 => {0, 1, 4}
  | .w6 => {0, 2, 16}
  | .w7 => {0, 1, 2, 16}
  | .w8 => {0, 1, 4, 65536, graham64}

private lemma zero_mem_figDom (w : Fig1World) : 0 ∈ figDom w := by
  cases w <;> simp only [figDom, Set.mem_insert_iff, Set.mem_singleton_iff, true_or]

private lemma figDom_mono {w w' : Fig1World} (h : w ≤ w') : figDom w ⊆ figDom w' := by
  cases w <;> cases w'
  all_goals
    first
    | exact fun _ hx ↦ hx
    | (exfalso; revert h; decide)
    | (intro x hx; simp only [figDom, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto)

private def stdGrahamFun : ∀ {n : ℕ}, grahamLang.Functions n → (Fin n → ℕ) → ℕ
  | _, .inl (.inl .zero), _ => 0
  | _, .inl (.inl .one), _ => 1
  | _, .inl (.inl .add), a => a 0 + a 1
  | _, .inl (.inl .mul), a => a 0 * a 1
  | _, .inl (.inr f), _ => f.elim
  | _, .inr .succ, a => a 0 + 1
  | _, .inr .upArrow, a => knuthUpArrow (a 0) (a 1) (a 2)

private def figAncList : Fig1World → List Fig1World
  | .w1 => [.w1] | .w2 => [.w1, .w2] | .w3 => [.w1, .w3] | .w4 => [.w1, .w2, .w4]
  | .w5 => [.w1, .w2, .w5] | .w6 => [.w1, .w3, .w6]
  | .w7 => [.w1, .w2, .w4, .w7] | .w8 => [.w1, .w2, .w5, .w8]

private lemma figAncList_self (w : Fig1World) : w ∈ figAncList w := by
  cases w <;> simp [figAncList]

private lemma figAncList_le {v w : Fig1World} (hv : v ∈ figAncList w) : v ≤ w := by
  cases w <;> cases v <;> simp_all [figAncList, LE.le, Fig1World.leBool]

private lemma figAncList_prefix {w w' : Fig1World} (h : w ≤ w') :
    figAncList w <+: figAncList w' := by
  cases w <;> cases w' <;> simp_all [LE.le, Fig1World.leBool, figAncList]

private def firstSome (g : Fig1World → Option ℕ) : List Fig1World → Option ℕ
  | [] => none
  | v :: vs => match g v with | some b => some b | none => firstSome g vs

private lemma firstSome_append (g : Fig1World → Option ℕ) (l₁ l₂ : List Fig1World) {b : ℕ}
    (h : firstSome g l₁ = some b) : firstSome g (l₁ ++ l₂) = some b := by
  induction l₁ with
  | nil => simp [firstSome] at h
  | cons v vs ih =>
    simp only [firstSome, List.cons_append] at h ⊢
    cases hg : g v with
    | some x => rw [hg] at h; exact h
    | none => rw [hg] at h; exact ih h

private lemma firstSome_mem (g : Fig1World → Option ℕ) (l : List Fig1World) {b : ℕ}
    (h : firstSome g l = some b) : ∃ v ∈ l, g v = some b := by
  induction l with
  | nil => simp [firstSome] at h
  | cons v vs ih =>
    simp only [firstSome] at h
    cases hg : g v with
    | some x =>
      rw [hg] at h
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨v, List.mem_cons_self .., hg⟩
    | none =>
      rw [hg] at h
      rcases ih h with ⟨u, hu, hgu⟩
      exact ⟨u, List.mem_cons_of_mem v hu, hgu⟩

private lemma firstSome_isSome_of_mem (g : Fig1World → Option ℕ) (l : List Fig1World)
    {v : Fig1World} (hv : v ∈ l) (hg : (g v).isSome) : (firstSome g l).isSome := by
  induction l with
  | nil => simp at hv
  | cons u us ih =>
    simp only [firstSome]
    cases hgu : g u with
    | some x => simp
    | none =>
      rcases List.mem_cons.mp hv with rfl | hus
      · simp [hgu] at hg
      · exact ih hus

private noncomputable def figFunRaw {n : ℕ} (f : grahamLang.Functions n)
    (a : Fin n → ℕ) (v : Fig1World) : Option ℕ := by
  classical
  exact if stdGrahamFun f a ∈ figDom v then some (stdGrahamFun f a)
    else if ∃ u : Fig1World, u < v ∧ ∀ i, a i ∈ figDom u then some 0
    else none

/-- Figure 1 finite Esenin-Volpin model over `grahamLang`. -/
noncomputable def figure1VolpinFrame : VolpinFrame grahamLang Fig1World ℕ where
  tree_pred_linear := Fig1World.tree_pred_linear
  dom := figDom
  dom_finite w := by
    cases w <;> simp only [figDom, Set.finite_insert, Set.finite_singleton]
  dom_nonempty w := ⟨0, zero_mem_figDom w⟩
  dom_mono := figDom_mono
  delta := figDom
  delta_subset _ := Set.Subset.rfl
  relInterp {n} R _ a :=
    match n with
    | 2 => match R with
      | .inl (.inr .le) => decide (a 0 ≤ a 1)
      | .inr .lt => decide (a 0 < a 1)
      | .inl (.inl r) => Empty.elim r
    | _ => false
  rel_mono {_} _ {_ _} _ _ h := h
  funInterp {n} f w a := firstSome (figFunRaw f a) (figAncList w)
  fun_mem_dom {n} f w a b h := by
    rcases firstSome_mem (figFunRaw f a) (figAncList w) h with ⟨v, hv, hgv⟩
    have hvw : v ≤ w := figAncList_le hv
    simp only [figFunRaw] at hgv
    split_ifs at hgv with hstd hex
    · cases hgv; exact figDom_mono hvw hstd
    · cases hgv; exact zero_mem_figDom w
  fun_mono {n} f {w w'} a b hww' h := by
    rcases figAncList_prefix hww' with ⟨t, ht⟩
    rw [← ht]
    exact firstSome_append (figFunRaw f a) (figAncList w) t h
  fun_oneStep {n} f {w w'} a hww' ha := by
    refine firstSome_isSome_of_mem (figFunRaw f a) (figAncList w') (figAncList_self w') ?_
    simp only [figFunRaw]
    split_ifs with hstd hex
    · rfl
    · rfl
    · exact False.elim (hex ⟨w, hww', ha⟩)

private lemma worldDepth_eq_card_filter {W : Type*} [Fintype W] [PartialOrder W]
    [DecidableLT W] (w : W) : worldDepth w = (Finset.univ.filter (· < w)).card := by
  rw [worldDepth_def]
  have hs : ((Finset.univ.filter (· < w) : Finset W) : Set W) = Set.Iio w := by ext x; simp
  rw [← hs, Set.ncard_coe_finset]

/-- Depth of Figure 1 leaf `w6` is `2`. -/
theorem worldDepth_fig1_w6 : worldDepth Fig1World.w6 = 2 := by
  rw [worldDepth_eq_card_filter]; decide

/-- Depth of Figure 1 leaf `w7` is `3`. -/
theorem worldDepth_fig1_w7 : worldDepth Fig1World.w7 = 3 := by
  rw [worldDepth_eq_card_filter]; decide

/-- Depth of Figure 1 leaf `w8` is `3`. -/
theorem worldDepth_fig1_w8 : worldDepth Fig1World.w8 = 3 := by
  rw [worldDepth_eq_card_filter]; decide

/-- Maximal depth of `figure1VolpinFrame` is `3`. -/
theorem maxDepth_figure1VolpinFrame : maxDepth figure1VolpinFrame = 3 := by
  have hle : worldDepth Fig1World.w8 ≤ maxDepth figure1VolpinFrame :=
    worldDepth_le_maxDepth figure1VolpinFrame .w8
  rw [worldDepth_fig1_w8] at hle
  have hsup : maxDepth figure1VolpinFrame ≤ 3 := by
    obtain ⟨w, hw⟩ := exists_worldDepth_eq_maxDepth figure1VolpinFrame
    rw [← hw, worldDepth_eq_card_filter]
    cases w <;> decide
  omega

/-- Non-vacuity of Figure 1: `0 ∈ figDom .w1`, `graham64 ∈ figDom .w8` with `65536 < graham64`,
and incomparable branches. -/
theorem figure1_nonvacuous :
    0 ∈ figDom .w1 ∧ graham64 ∈ figDom .w8 ∧ 65536 < graham64 ∧
      ¬ (Fig1World.w6 ≤ .w7) ∧ ¬ (Fig1World.w7 ≤ .w6) ∧
      ¬ (Fig1World.w7 ≤ .w8) ∧ ¬ (Fig1World.w8 ≤ .w7) :=
  ⟨zero_mem_figDom .w1, by simp only [figDom, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto,
    lt_graham64, by decide, by decide, by decide, by decide⟩

/-- Hierarchy of inaccessible numbers `k_0 = 3 ↑↑ 10` (`knuthUpArrow 3 1 9` in zero-indexed
notation) and `k_{i+1} = 3 ↑^{i+3} k_i`. -/
def inaccSeq : ℕ → ℕ
  | 0 => knuthUpArrow 3 1 9
  | i + 1 => knuthUpArrow 3 (i + 2) (inaccSeq i)

/-- Closed `grahamLang`-term representing `inaccSeq i`. -/
def inaccTerm : ℕ → grahamLang.Term Empty
  | 0 => gUpArrow (gNumeral 3) (gNumeral 1) (gNumeral 9)
  | i + 1 => gUpArrow (gNumeral 3) (gNumeral (i + 2)) (inaccTerm i)

@[simp] private lemma realize_inaccTerm_nat (i : ℕ) :
    @Term.realize grahamLang ℕ grahamNatStructure Empty Empty.elim (inaccTerm i) =
      inaccSeq i := by
  induction i with
  | zero => simp only [inaccTerm, inaccSeq, realize_gUpArrow_nat, realize_gNumeral_nat]
  | succ i ih => simp only [inaccTerm, inaccSeq, realize_gUpArrow_nat, realize_gNumeral_nat, ih]

/-- Axiom `∀ n, 3 ↑^{i+1} n < k_i` asserting inaccessibility of `k_i`. -/
def inaccAxiom (i : ℕ) : IntSentence grahamLang :=
  .all (gLt (gUpArrow (gNumeral 3) (gNumeral i) (gBv 0)) ((inaccTerm i).relabel Sum.inl))

/-- Finite chain-of-inaccessibles theory `Q ∪ ⋃_{i=0}^{N-2} {∀ n, 3 ↑^{i+1} n < k_i}`. -/
def inaccTheory (N : ℕ) : IntTheory grahamLang :=
  grahamAxioms ∪ {φ | ∃ i : ℕ, i + 2 ≤ N ∧ φ = inaccAxiom i}

/-- Each axiom `inaccAxiom i` is classically false in `ℕ` (witnessed at `n = inaccSeq i`). -/
theorem inaccAxiom_false_in_nat (i : ℕ) :
    ¬ ModelsSentence grahamNatStructure (inaccAxiom i) := by
  intro h
  simp only [inaccAxiom, modelsSentence_def, modelsInt_all, modelsInt_rel] at h
  have h0 := h (inaccSeq i)
  have hrel :
      @Term.realize grahamLang ℕ grahamNatStructure (Empty ⊕ Fin 1)
        (Sum.elim Empty.elim (Fin.snoc Fin.elim0 (inaccSeq i)))
        ((inaccTerm i).relabel Sum.inl) = inaccSeq i := by
    let _ := grahamNatStructure; rw [Term.realize_relabel]; exact realize_inaccTerm_nat i
  have hl :
      @Term.realize grahamLang ℕ grahamNatStructure (Empty ⊕ Fin 1)
        (Sum.elim Empty.elim (Fin.snoc Fin.elim0 (inaccSeq i)))
        (gUpArrow (gNumeral 3) (gNumeral i) (gBv 0)) = knuthUpArrow 3 i (inaccSeq i) := by
    rw [realize_gUpArrow_nat, realize_gNumeral_nat, realize_gNumeral_nat]; rfl
  change @Term.realize grahamLang ℕ grahamNatStructure (Empty ⊕ Fin 1)
      (Sum.elim Empty.elim (Fin.snoc Fin.elim0 (inaccSeq i)))
      (gUpArrow (gNumeral 3) (gNumeral i) (gBv 0)) <
    @Term.realize grahamLang ℕ grahamNatStructure (Empty ⊕ Fin 1)
      (Sum.elim Empty.elim (Fin.snoc Fin.elim0 (inaccSeq i)))
      ((inaccTerm i).relabel Sum.inl) at h0
  rw [hl, hrel] at h0
  exact Nat.lt_asymm h0 (knuthUpArrow_gt_right (by omega : 2 ≤ 3) i (inaccSeq i))

/-- For `N ≥ 2`, the chain-of-inaccessibles theory `inaccTheory N` is refuted in `ℕ`. -/
theorem inaccTheory_refuted_in_nat {N : ℕ} (hN : 2 ≤ N) :
    ¬ ModelsTheory grahamNatStructure (inaccTheory N) := by
  intro h; exact inaccAxiom_false_in_nat 0 (h (inaccAxiom 0) (Or.inr ⟨0, hN, rfl⟩))

end Figure1AndInaccessibles

/-! ### 3. Feasible Set Theory `FIZF` and Figure 2 -/

section FeasibleSetTheory

/-- Von Neumann finite ordinal embedding `ℕ → ZFSet.{0}` (`0 ↦ ∅`, `n + 1 ↦ n ∪ {n}`). -/
def vonNeumannNat : ℕ → ZFSet.{0}
  | 0 => ∅
  | n + 1 => vonNeumannNat n ∪ {vonNeumannNat n}

lemma vonNeumannNat_zero : vonNeumannNat 0 = ∅ := by rfl

lemma vonNeumannNat_succ (n : ℕ) :
    vonNeumannNat (n + 1) = vonNeumannNat n ∪ {vonNeumannNat n} := by rfl

lemma vonNeumannNat_mem_succ (n : ℕ) : vonNeumannNat n ∈ vonNeumannNat (n + 1) := by
  rw [vonNeumannNat_succ]; simp [ZFSet.mem_union, ZFSet.mem_singleton]

lemma vonNeumannNat_subset_succ (n : ℕ) : vonNeumannNat n ⊆ vonNeumannNat (n + 1) := by
  intro x hx; rw [vonNeumannNat_succ]; simp [ZFSet.mem_union, hx]

lemma vonNeumannNat_mem_of_lt {m n : ℕ} (h : m < n) : vonNeumannNat m ∈ vonNeumannNat n := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero m h)
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
    · exact vonNeumannNat_subset_succ n (ih hlt)
    · exact vonNeumannNat_mem_succ m

/-- Injectivity of the von Neumann ordinal embedding `vonNeumannNat`. -/
theorem vonNeumannNat_injective : Function.Injective vonNeumannNat := by
  intro m n h
  rcases Nat.lt_trichotomy m n with hlt | rfl | hgt
  · have hm : vonNeumannNat m ∈ vonNeumannNat n := vonNeumannNat_mem_of_lt hlt
    rw [h] at hm; exact False.elim (ZFSet.mem_irrefl _ hm)
  · rfl
  · have hn : vonNeumannNat n ∈ vonNeumannNat m := vonNeumannNat_mem_of_lt hgt
    rw [← h] at hn; exact False.elim (ZFSet.mem_irrefl _ hn)

/-- Closure of a feasibility predicate `F` under `∅`, binary union `∪`, and unordered pairing. -/
def IsFIZFClosed (F : ZFSet.{0} → Prop) : Prop :=
  F ∅ ∧ (∀ a b : ZFSet.{0}, F a → F b → F (a ∪ b)) ∧ (∀ a b : ZFSet.{0}, F a → F b → F {a, b})

lemma isFIZFClosed_def (F : ZFSet.{0} → Prop) :
    IsFIZFClosed F =
      (F ∅ ∧ (∀ a b : ZFSet.{0}, F a → F b → F (a ∪ b)) ∧
        (∀ a b : ZFSet.{0}, F a → F b → F {a, b})) := by rfl

/-- Joint non-vacuity witness: the hereditarily finite sets `V_ω` satisfy `IsFIZFClosed`. -/
theorem isFIZFClosed_hereditarilyFinite :
    IsFIZFClosed (fun x : ZFSet.{0} ↦ ∃ n : ℕ, x ∈ ZFSet.powerset^[n] ∅) := by
  have hsub : ∀ n : ℕ, ZFSet.powerset^[n] ∅ ⊆ ZFSet.powerset^[n + 1] ∅ := by
    intro n
    induction n with
    | zero => intro x hx; exact False.elim (ZFSet.notMem_empty _ hx)
    | succ n ih =>
      intro x hx
      rw [Function.iterate_succ_apply', ZFSet.mem_powerset] at hx ⊢
      exact fun y hy ↦ ih (hx hy)
  have hmono : ∀ {m n : ℕ}, m ≤ n → ZFSet.powerset^[m] ∅ ⊆ ZFSet.powerset^[n] ∅ := by
    intro m n h
    induction h with
    | refl => exact fun _ hx ↦ hx
    | @step k _ ih => exact fun x hx ↦ hsub k (ih hx)
  refine ⟨⟨1, by rw [Function.iterate_one, ZFSet.mem_powerset]⟩, ?_, ?_⟩
  · rintro a b ⟨n₁, ha⟩ ⟨n₂, hb⟩
    let n := max n₁ n₂
    have ha' : a ∈ (ZFSet.powerset^[n] ∅).powerset :=
      Function.iterate_succ_apply' ZFSet.powerset n ∅ ▸ hsub n (hmono (le_max_left _ _) ha)
    have hb' : b ∈ (ZFSet.powerset^[n] ∅).powerset :=
      Function.iterate_succ_apply' ZFSet.powerset n ∅ ▸ hsub n (hmono (le_max_right _ _) hb)
    refine ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply', ZFSet.mem_powerset]
    intro x hx
    rcases ZFSet.mem_union.mp hx with h | h
    · exact ZFSet.mem_powerset.mp ha' h
    · exact ZFSet.mem_powerset.mp hb' h
  · rintro a b ⟨n₁, ha⟩ ⟨n₂, hb⟩
    let n := max n₁ n₂
    have haMem : a ∈ ZFSet.powerset^[n] ∅ := hmono (le_max_left _ _) ha
    have hbMem : b ∈ ZFSet.powerset^[n] ∅ := hmono (le_max_right _ _) hb
    refine ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply', ZFSet.mem_powerset]
    intro x hx
    rcases ZFSet.mem_pair.mp hx with rfl | rfl <;> assumption

/-- Constructively, every finite von Neumann ordinal satisfies any `FIZF`-closed predicate. -/
theorem vonNeumannNat_feasible {F : ZFSet.{0} → Prop} (hF : IsFIZFClosed F) :
    ∀ n : ℕ, F (vonNeumannNat n)
  | 0 => by rw [vonNeumannNat_zero]; exact hF.1
  | n + 1 => by
    rw [vonNeumannNat_succ]
    have hn : F (vonNeumannNat n) := vonNeumannNat_feasible hF n
    have hsing : F {vonNeumannNat n} := by
      simpa only [ZFSet.pair_eq_singleton] using hF.2.2 (vonNeumannNat n) (vonNeumannNat n) hn hn
    exact hF.2.1 (vonNeumannNat n) {vonNeumannNat n} hn hsing

/-- Inconsistency of `FIZF` with non-feasibility of `vonNeumannNat graham64`. -/
theorem fizf_inconsistent {F : ZFSet.{0} → Prop} (hF : IsFIZFClosed F)
    (hg64 : ¬ F (vonNeumannNat graham64)) : False :=
  hg64 (vonNeumannNat_feasible hF graham64)

/-- Function symbol of `fizfLang` (`∅`). -/
inductive FizfFunc : ℕ → Type
  /-- Empty-set constant symbol `∅`. -/
  | empty : FizfFunc 0
  deriving DecidableEq

/-- Relation symbols of `fizfLang` (`F` unary feasibility and `∈` binary membership). -/
inductive FizfRel : ℕ → Type
  /-- Unary feasibility predicate symbol `F`. -/
  | feasible : FizfRel 1
  /-- Binary set membership relation `∈`. -/
  | mem : FizfRel 2
  deriving DecidableEq

/-- Set-theoretic language `(∅, ∈, F)` for feasible set theory. -/
abbrev fizfLang : FirstOrder.Language.{0, 0} where
  Functions := FizfFunc
  Relations := FizfRel

/-- Closed empty-set term `∅` in `fizfLang`. -/
abbrev fizfEmptyTerm {α : Type*} : fizfLang.Term α := .func .empty ![]
/-- Closed sentence `F(∅)` in `fizfLang`. -/
def fizfEmptyFeasible : IntSentence fizfLang := .rel .feasible ![fizfEmptyTerm]
/-- Open unary formula `F(x)` in `fizfLang`. -/
def fizfFeasibleFormula : IntBoundedFormula fizfLang Empty 1 :=
  .rel .feasible ![.var (.inr 0)]

/-- Four-world finite rooted tree for the Figure 2 `FIZF` Volpin frame. -/
inductive Fig2World : Type
  /-- Root world `{∅}`. -/ | root
  /-- Branch world `{∅, 1}`. -/ | side
  /-- Intermediate cone world `{∅, 1, 2, 3}`. -/ | mid
  /-- Leaf world `{∅, 1, 2, 3, g_64, g_64 + 1}`. -/ | leaf
  deriving DecidableEq

namespace Fig2World

/-- Equivalence `Fig2World ≃ Fin 4`. -/
def equivFin : Fig2World ≃ Fin 4 where
  toFun | root => 0 | side => 1 | mid => 2 | leaf => 3
  invFun | 0 => root | 1 => side | 2 => mid | 3 => leaf
  left_inv w := by cases w <;> rfl
  right_inv i := by rcases i with ⟨v, hv⟩; match v with | 0|1|2|3 => rfl | _+4 => omega

instance instFintype : Fintype Fig2World := Fintype.ofEquiv (Fin 4) equivFin.symm

/-- Decidable tree ancestor relation on `Fig2World`. -/
def leBool (u v : Fig2World) : Bool := u == v || u == .root || (u == .mid && v == .leaf)

instance instPartialOrder : PartialOrder Fig2World where
  le u v := leBool u v = true
  le_refl u := by cases u <;> decide
  le_trans u v w h₁ h₂ := by cases u <;> cases v <;> cases w <;> simp_all [leBool]
  le_antisymm u v h₁ h₂ := by cases u <;> cases v <;> simp_all [leBool]

instance instDecidableLE : DecidableRel (· ≤ · : Fig2World → Fig2World → Prop) :=
  fun u v ↦ inferInstanceAs (Decidable (leBool u v = true))

instance instOrderBot : OrderBot Fig2World where
  bot := root
  bot_le w := by cases w <;> decide

lemma tree_pred_linear (w u₁ u₂ : Fig2World) (h₁ : u₁ ≤ w) (h₂ : u₂ ≤ w) :
    u₁ ≤ u₂ ∨ u₂ ≤ u₁ := by
  cases w <;> cases u₁ <;> cases u₂ <;> simp_all [LE.le, leBool]

end Fig2World

/-- Transfinite-proxy ordinal set strictly above `vonNeumannNat graham64`. -/
def fig2TransfiniteProxy : ZFSet.{0} := vonNeumannNat (graham64 + 1)

private def fig2Dom : Fig2World → Set ZFSet.{0}
  | .root => {vonNeumannNat 0}
  | .side => {vonNeumannNat 0, vonNeumannNat 1}
  | .mid => {vonNeumannNat 0, vonNeumannNat 1, vonNeumannNat 2, vonNeumannNat 3}
  | .leaf =>
      {vonNeumannNat 0, vonNeumannNat 1, vonNeumannNat 2, vonNeumannNat 3,
        vonNeumannNat graham64, fig2TransfiniteProxy}

private noncomputable def fig2Rel1 (a : Fin 1 → ZFSet.{0}) : Bool := by
  classical
  exact decide (a 0 = vonNeumannNat 0 ∨ a 0 = vonNeumannNat 2 ∨ a 0 = vonNeumannNat 3)

private lemma fig2Rel1_eq_true (a : Fin 1 → ZFSet.{0}) :
    fig2Rel1 a = true ↔
      a 0 = vonNeumannNat 0 ∨ a 0 = vonNeumannNat 2 ∨ a 0 = vonNeumannNat 3 := by
  classical
  simp [fig2Rel1]

/-- Figure 2 finite rooted-tree Volpin frame over `fizfLang` and `ZFSet.{0}` exhibiting
feasibility holes and a transfinite-proxy set above `g_64`. -/
noncomputable def fig2VolpinFrame : VolpinFrame fizfLang Fig2World ZFSet.{0} where
  tree_pred_linear := Fig2World.tree_pred_linear
  dom := fig2Dom
  dom_finite w := by cases w <;> simp only [fig2Dom, Set.finite_insert, Set.finite_singleton]
  dom_nonempty w := ⟨vonNeumannNat 0, by
    cases w <;> simp only [fig2Dom, Set.mem_insert_iff, Set.mem_singleton_iff, true_or]⟩
  dom_mono {w w'} h := by
    cases w <;> cases w'
    all_goals
      first
      | exact fun _ hx ↦ hx
      | (exfalso; revert h; decide)
      | (intro x hx
         simp only [fig2Dom, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
         tauto)
  delta := fig2Dom
  delta_subset _ := Set.Subset.rfl
  relInterp {n} R _ a :=
    match n, R with
    | 1, .feasible => fig2Rel1 a
    | 2, .mem => @decide (a 0 ∈ a 1) (Classical.propDecidable _)
  rel_mono {_} _ {_ _} _ _ h := h
  funInterp {n} f _ _ := match n, f with | 0, .empty => some (vonNeumannNat 0)
  fun_mem_dom {n} f w _ b h := by
    cases f
    cases h; cases w <;>
      simp only [fig2Dom, Set.mem_insert_iff, Set.mem_singleton_iff, true_or]
  fun_mono {n} f _ _ _ _ _ h := by cases f; exact h
  fun_oneStep {n} f _ _ _ _ _ := by cases f; rfl

@[simp] private lemma fig2_dom_leaf : fig2VolpinFrame.dom .leaf = fig2Dom .leaf := by rfl

@[simp] private lemma fig2_funInterp_empty (w : Fig2World) (a : Fin 0 → ZFSet.{0}) :
    fig2VolpinFrame.funInterp .empty w a = some (vonNeumannNat 0) := by rfl

private lemma fig2_relInterp_feasible_iff (w : Fig2World) (a : Fin 1 → ZFSet.{0}) :
    fig2VolpinFrame.relInterp .feasible w a = true ↔
      a 0 = vonNeumannNat 0 ∨ a 0 = vonNeumannNat 2 ∨ a 0 = vonNeumannNat 3 :=
  fig2Rel1_eq_true a

/-- In `fig2VolpinFrame`, `F(∅)` is forced at the root and hence at every world. -/
theorem fig2_empty_forced (w : Fig2World) :
    ForcesSentence fig2VolpinFrame w fizfEmptyFeasible := by
  rw [forcesSentence_def, fizfEmptyFeasible, forces_rel]
  refine ⟨![vonNeumannNat 0], fun i ↦ ?_, ?_⟩
  · fin_cases i
    simp only [Matrix.cons_val_fin_one]
    rw [VolpinFrame.evalTerm_func_def]
    split_ifs with hvac
    · exact fig2_funInterp_empty w _
    · exact False.elim (hvac fun j ↦ j.elim0)
  · rw [fig2_relInterp_feasible_iff]; left; rfl

private lemma not_forces_feasible_of_ne {x : ZFSet.{0}} (h0 : x ≠ vonNeumannNat 0)
    (h2 : x ≠ vonNeumannNat 2) (h3 : x ≠ vonNeumannNat 3) :
    ¬ Forces fig2VolpinFrame fizfFeasibleFormula ![x] .leaf := by
  rw [fizfFeasibleFormula, forces_rel]
  rintro ⟨a, ha, hrel⟩
  have ha0 : a 0 = x := by
    have h := ha 0
    simp only [Matrix.cons_val_zero] at h
    rw [VolpinFrame.evalTerm_var_inr] at h
    split_ifs at h
    exact Option.some.inj h.symm
  rw [fig2_relInterp_feasible_iff, ha0] at hrel
  rcases hrel with rfl | rfl | rfl <;> contradiction

/-- The leaf domain of `fig2VolpinFrame` contains `∅, 1, 2, 3, vonNeumannNat graham64` and
`fig2TransfiniteProxy`, with `vonNeumannNat graham64 ∈ fig2TransfiniteProxy`, while `1`,
`graham64`, and `fig2TransfiniteProxy` are unfeasible holes. -/
theorem fig2_holes_and_transfinite_proxy :
    vonNeumannNat 0 ∈ fig2VolpinFrame.dom .leaf ∧
    vonNeumannNat 1 ∈ fig2VolpinFrame.dom .leaf ∧
    vonNeumannNat 2 ∈ fig2VolpinFrame.dom .leaf ∧
    vonNeumannNat 3 ∈ fig2VolpinFrame.dom .leaf ∧
    vonNeumannNat graham64 ∈ fig2VolpinFrame.dom .leaf ∧
    fig2TransfiniteProxy ∈ fig2VolpinFrame.dom .leaf ∧
    vonNeumannNat graham64 ∈ fig2TransfiniteProxy ∧
    ¬ Forces fig2VolpinFrame fizfFeasibleFormula ![vonNeumannNat 1] .leaf ∧
    ¬ Forces fig2VolpinFrame fizfFeasibleFormula ![vonNeumannNat graham64] .leaf ∧
    ¬ Forces fig2VolpinFrame fizfFeasibleFormula ![fig2TransfiniteProxy] .leaf := by
  have hne : ∀ {k : ℕ}, k ≠ 0 → k ≠ 2 → k ≠ 3 →
      vonNeumannNat k ≠ vonNeumannNat 0 ∧ vonNeumannNat k ≠ vonNeumannNat 2 ∧
        vonNeumannNat k ≠ vonNeumannNat 3 :=
    fun hk0 hk2 hk3 ↦
      ⟨fun h ↦ hk0 (vonNeumannNat_injective h), fun h ↦ hk2 (vonNeumannNat_injective h),
        fun h ↦ hk3 (vonNeumannNat_injective h)⟩
  have hg : 3 < graham64 := lt_trans (by decide : 3 < 65536) lt_graham64
  have h1 := hne (by omega : 1 ≠ 0) (by omega) (by omega)
  have h64 := hne (by omega : graham64 ≠ 0) (by omega) (by omega)
  have htp := hne (by omega : graham64 + 1 ≠ 0) (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, vonNeumannNat_mem_succ graham64,
    not_forces_feasible_of_ne h1.1 h1.2.1 h1.2.2,
    not_forces_feasible_of_ne h64.1 h64.2.1 h64.2.2, ?_⟩
  · simp only [fig2_dom_leaf, fig2Dom, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · simp only [fig2_dom_leaf, fig2Dom, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · simp only [fig2_dom_leaf, fig2Dom, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · simp only [fig2_dom_leaf, fig2Dom, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · simp only [fig2_dom_leaf, fig2Dom, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · simp only [fig2_dom_leaf, fig2Dom, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · exact not_forces_feasible_of_ne htp.1 htp.2.1 htp.2.2

end FeasibleSetTheory

/-! ### 4. Fuzziness is in the Depth and Composite Depth Identities -/

section DepthFuzziness

/-- Depth-derived fuzzy truth value `(d - d_φ) / d` on `[0, 1]`. -/
noncomputable def depthFuzzyValue (d dφ : ℕ) : ℝ := ((d : ℝ) - (dφ : ℝ)) / (d : ℝ)

lemma depthFuzzyValue_def (d dφ : ℕ) :
    depthFuzzyValue d dφ = ((d : ℝ) - (dφ : ℝ)) / (d : ℝ) := by rfl

/-- `depthFuzzyValue d dφ` is nonnegative whenever `0 < d` and `dφ ≤ d`. -/
theorem depthFuzzyValue_nonneg {d dφ : ℕ} (hd : 0 < d) (h : dφ ≤ d) :
    0 ≤ depthFuzzyValue d dφ := by
  rw [depthFuzzyValue_def]
  exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)) (Nat.cast_pos.mpr hd).le

/-- `depthFuzzyValue d dφ` is at most `1` whenever `0 < d`. -/
theorem depthFuzzyValue_le_one {d dφ : ℕ} (hd : 0 < d) : depthFuzzyValue d dφ ≤ 1 := by
  rw [depthFuzzyValue_def, div_le_one (Nat.cast_pos.mpr hd)]
  linarith [Nat.cast_nonneg (α := ℝ) dφ]

/-- `depthFuzzyValue d` is antitone in the forcing depth `dφ` when `0 < d`. -/
theorem depthFuzzyValue_anti {d dφ₁ dφ₂ : ℕ} (hd : 0 < d) (h : dφ₁ ≤ dφ₂) :
    depthFuzzyValue d dφ₂ ≤ depthFuzzyValue d dφ₁ := by
  rw [depthFuzzyValue_def, depthFuzzyValue_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_pos.mpr hd).le
  have h' : (dφ₁ : ℝ) ≤ dφ₂ := Nat.cast_le.mpr h
  linarith

/-- Minimal world depth along the ancestor path to `leaf` at which `φ` is forced. -/
noncomputable def minForcingDepth {L : FirstOrder.Language.{u, v}} {W : Type w} {U : Type u'}
    [Finite W] [PartialOrder W] [OrderBot W] (M : VolpinFrame L W U) (leaf : W)
    (φ : IntSentence L) : ℕ :=
  sInf {k : ℕ | ∃ u : W, u ≤ leaf ∧ worldDepth u = k ∧ ForcesSentence M u φ}

lemma minForcingDepth_def {L : FirstOrder.Language.{u, v}} {W : Type w} {U : Type u'}
    [Finite W] [PartialOrder W] [OrderBot W] (M : VolpinFrame L W U) (leaf : W)
    (φ : IntSentence L) :
    minForcingDepth M leaf φ =
      sInf {k : ℕ | ∃ u : W, u ≤ leaf ∧ worldDepth u = k ∧ ForcesSentence M u φ} := by rfl

section PathDepthProperties

variable {L : FirstOrder.Language.{u, v}} {W : Type w} {U : Type u'}
variable [Finite W] [PartialOrder W] [OrderBot W]

omit [OrderBot W] in
private lemma worldDepth_le_of_le {u₁ u₂ : W} (h : u₁ ≤ u₂) : worldDepth u₁ ≤ worldDepth u₂ := by
  rcases lt_or_eq_of_le h with hlt | rfl
  · exact le_of_lt (worldDepth_lt_of_lt hlt)
  · exact le_rfl

private lemma ancestor_le_iff_worldDepth_le (M : VolpinFrame L W U) {leaf u₁ u₂ : W}
    (hu₁ : u₁ ≤ leaf) (hu₂ : u₂ ≤ leaf) : u₁ ≤ u₂ ↔ worldDepth u₁ ≤ worldDepth u₂ := by
  refine ⟨worldDepth_le_of_le, fun hdep ↦ ?_⟩
  rcases M.tree_pred_linear leaf u₁ u₂ hu₁ hu₂ with h12 | h21
  · exact h12
  · rcases lt_or_eq_of_le h21 with hlt | rfl
    · exact False.elim (Nat.not_lt.mpr hdep (worldDepth_lt_of_lt hlt))
    · exact le_rfl

private lemma ancestor_lt_iff_worldDepth_lt (M : VolpinFrame L W U) {leaf u₁ u₂ : W}
    (hu₁ : u₁ ≤ leaf) (hu₂ : u₂ ≤ leaf) : u₁ < u₂ ↔ worldDepth u₁ < worldDepth u₂ := by
  refine ⟨worldDepth_lt_of_lt, fun hdep ↦ ?_⟩
  have hle : u₁ ≤ u₂ := (ancestor_le_iff_worldDepth_le M hu₁ hu₂).mpr (le_of_lt hdep)
  refine lt_of_le_of_ne hle ?_
  intro heq; subst heq; exact Nat.lt_irrefl _ hdep

private lemma exists_ancestor_worldDepth_eq (M : VolpinFrame L W U) (leaf : W) {k : ℕ}
    (hk : k ≤ worldDepth leaf) : ∃ u : W, u ≤ leaf ∧ worldDepth u = k := by
  classical
  let _ := Fintype.ofFinite W
  let A : Finset W := Finset.univ.filter (· ≤ leaf)
  let B : Finset W := Finset.univ.filter (· < leaf)
  have hA_eq : A = insert leaf B := by
    ext x; simp only [A, B, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    exact le_iff_eq_or_lt
  have hB_card : B.card = worldDepth leaf := by
    rw [worldDepth_def]; have hs : (B : Set W) = Set.Iio leaf := by ext x; simp [B]
    rw [← hs, Set.ncard_coe_finset]
  have hA_card : A.card = worldDepth leaf + 1 := by
    rw [hA_eq, Finset.card_insert_of_notMem (by simp [B]), hB_card]
  have himg_sub : A.image worldDepth ⊆ Finset.range (worldDepth leaf + 1) := by
    intro m hm; rcases Finset.mem_image.mp hm with ⟨u, hu, rfl⟩
    exact Finset.mem_range.mpr
      (Nat.lt_succ_of_le (worldDepth_le_of_le (Finset.mem_filter.mp hu).2))
  have hinj : Set.InjOn worldDepth (A : Set W) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have h1 : u₁ ≤ leaf := (Finset.mem_filter.mp (Finset.mem_coe.mp hu₁)).2
    have h2 : u₂ ≤ leaf := (Finset.mem_filter.mp (Finset.mem_coe.mp hu₂)).2
    exact le_antisymm ((ancestor_le_iff_worldDepth_le M h1 h2).mpr heq.le)
      ((ancestor_le_iff_worldDepth_le M h2 h1).mpr heq.symm.le)
  have hcard_eq : (Finset.range (worldDepth leaf + 1)).card ≤ (A.image worldDepth).card := by
    rw [Finset.card_image_of_injOn hinj, hA_card, Finset.card_range]
  have himg_eq : A.image worldDepth = Finset.range (worldDepth leaf + 1) :=
    (Finset.eq_of_subset_of_card_le himg_sub hcard_eq).symm ▸ rfl
  have hk_mem : k ∈ A.image worldDepth := by
    rw [himg_eq]; exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  rcases Finset.mem_image.mp hk_mem with ⟨u, hu, hwu⟩
  exact ⟨u, (Finset.mem_filter.mp hu).2, hwu⟩

lemma minForcingDepth_spec (M : VolpinFrame L W U) (leaf : W) (φ : IntSentence L)
    (hφ : ∃ u : W, u ≤ leaf ∧ ForcesSentence M u φ) :
    (∃ u : W, u ≤ leaf ∧ worldDepth u = minForcingDepth M leaf φ ∧ ForcesSentence M u φ) ∧
      (∀ u : W, u ≤ leaf → ForcesSentence M u φ → minForcingDepth M leaf φ ≤ worldDepth u) := by
  rcases hφ with ⟨u₀, hu₀, hf₀⟩
  have hne : {k : ℕ | ∃ u : W, u ≤ leaf ∧ worldDepth u = k ∧ ForcesSentence M u φ}.Nonempty :=
    ⟨worldDepth u₀, u₀, hu₀, rfl, hf₀⟩
  refine ⟨Nat.sInf_mem hne, fun u hu hf ↦ Nat.sInf_le ⟨u, hu, rfl, hf⟩⟩

lemma forcesSentence_ancestor_iff_minForcingDepth_le (M : VolpinFrame L W U) (leaf : W)
    (φ : IntSentence L) (hφ : ∃ u : W, u ≤ leaf ∧ ForcesSentence M u φ)
    {w : W} (hw : w ≤ leaf) :
    ForcesSentence M w φ ↔ minForcingDepth M leaf φ ≤ worldDepth w := by
  obtain ⟨⟨u, hu, hdu, hfu⟩, hmin⟩ := minForcingDepth_spec M leaf φ hφ
  constructor
  · exact hmin w hw
  · intro hle
    rw [← hdu, ← ancestor_le_iff_worldDepth_le M hu hw] at hle
    rw [forcesSentence_def] at hfu ⊢
    exact forces_mono hle hfu

/-- Exact conjunction depth identity along the ancestor path to `leaf`. -/
theorem minForcingDepth_and (M : VolpinFrame L W U) (leaf : W) (φ ψ : IntSentence L)
    (hφ : ∃ u : W, u ≤ leaf ∧ ForcesSentence M u φ)
    (hψ : ∃ u : W, u ≤ leaf ∧ ForcesSentence M u ψ)
    (hlt : max (minForcingDepth M leaf φ) (minForcingDepth M leaf ψ) < worldDepth leaf) :
    minForcingDepth M leaf (.and φ ψ) =
      max (minForcingDepth M leaf φ) (minForcingDepth M leaf ψ) + 1 := by
  set dφ := minForcingDepth M leaf φ
  set dψ := minForcingDepth M leaf ψ
  obtain ⟨uφ, huφ, hduφ, hfuφ⟩ := (minForcingDepth_spec M leaf φ hφ).1
  obtain ⟨uψ, huψ, hduψ, hfuψ⟩ := (minForcingDepth_spec M leaf ψ hψ).1
  obtain ⟨w, hw, hdw⟩ := exists_ancestor_worldDepth_eq M leaf (Nat.succ_le_of_lt hlt)
  have hfw : ForcesSentence M w (.and φ ψ) := by
    rw [forcesSentence_def, forces_and]
    rw [forcesSentence_def] at hfuφ hfuψ
    refine ⟨uφ, uψ, ?_, ?_, hfuφ, hfuψ⟩
    · rw [ancestor_lt_iff_worldDepth_lt M huφ hw, hduφ, hdw]
      exact Nat.lt_succ_of_le (le_max_left dφ dψ)
    · rw [ancestor_lt_iff_worldDepth_lt M huψ hw, hduψ, hdw]
      exact Nat.lt_succ_of_le (le_max_right dφ dψ)
  have hand_ex : ∃ u : W, u ≤ leaf ∧ ForcesSentence M u (.and φ ψ) := ⟨w, hw, hfw⟩
  have hle1 : minForcingDepth M leaf (.and φ ψ) ≤ max dφ dψ + 1 := by
    have h := (minForcingDepth_spec M leaf (.and φ ψ) hand_ex).2 w hw hfw
    rwa [hdw] at h
  have hle2 : max dφ dψ + 1 ≤ minForcingDepth M leaf (.and φ ψ) := by
    obtain ⟨u, hu, hdu, hfu⟩ := (minForcingDepth_spec M leaf (.and φ ψ) hand_ex).1
    rw [forcesSentence_def, forces_and] at hfu
    rcases hfu with ⟨w₁, w₂, hw₁, hw₂, hf₁, hf₂⟩
    rw [← forcesSentence_def] at hf₁ hf₂
    have hd₁ : dφ ≤ worldDepth w₁ :=
      (minForcingDepth_spec M leaf φ hφ).2 w₁ (le_trans (le_of_lt hw₁) hu) hf₁
    have hd₂ : dψ ≤ worldDepth w₂ :=
      (minForcingDepth_spec M leaf ψ hψ).2 w₂ (le_trans (le_of_lt hw₂) hu) hf₂
    rw [← hdu]
    exact Nat.succ_le_of_lt (max_lt (lt_of_le_of_lt hd₁ (worldDepth_lt_of_lt hw₁))
      (lt_of_le_of_lt hd₂ (worldDepth_lt_of_lt hw₂)))
  exact le_antisymm hle1 hle2

/-- Exact disjunction depth identity along the ancestor path to `leaf` when both disjuncts
are forced along the path. -/
theorem minForcingDepth_or (M : VolpinFrame L W U) (leaf : W) (φ ψ : IntSentence L)
    (hφ : ∃ u : W, u ≤ leaf ∧ ForcesSentence M u φ)
    (hψ : ∃ u : W, u ≤ leaf ∧ ForcesSentence M u ψ)
    (hlt : min (minForcingDepth M leaf φ) (minForcingDepth M leaf ψ) < worldDepth leaf) :
    minForcingDepth M leaf (.or φ ψ) =
      min (minForcingDepth M leaf φ) (minForcingDepth M leaf ψ) + 1 := by
  set dφ := minForcingDepth M leaf φ
  set dψ := minForcingDepth M leaf ψ
  obtain ⟨uφ, huφ, hduφ, hfuφ⟩ := (minForcingDepth_spec M leaf φ hφ).1
  obtain ⟨uψ, huψ, hduψ, hfuψ⟩ := (minForcingDepth_spec M leaf ψ hψ).1
  obtain ⟨w, hw, hdw⟩ := exists_ancestor_worldDepth_eq M leaf (Nat.succ_le_of_lt hlt)
  have hfw : ForcesSentence M w (.or φ ψ) := by
    rw [forcesSentence_def, forces_or]
    rw [forcesSentence_def] at hfuφ hfuψ
    rcases le_total dφ dψ with hle | hle
    · refine ⟨uφ, ?_, Or.inl hfuφ⟩
      rw [ancestor_lt_iff_worldDepth_lt M huφ hw, hduφ, hdw, min_eq_left hle]
      exact Nat.lt_succ_self dφ
    · refine ⟨uψ, ?_, Or.inr hfuψ⟩
      rw [ancestor_lt_iff_worldDepth_lt M huψ hw, hduψ, hdw, min_eq_right hle]
      exact Nat.lt_succ_self dψ
  have hor_ex : ∃ u : W, u ≤ leaf ∧ ForcesSentence M u (.or φ ψ) := ⟨w, hw, hfw⟩
  have hle1 : minForcingDepth M leaf (.or φ ψ) ≤ min dφ dψ + 1 := by
    have h := (minForcingDepth_spec M leaf (.or φ ψ) hor_ex).2 w hw hfw
    rwa [hdw] at h
  have hle2 : min dφ dψ + 1 ≤ minForcingDepth M leaf (.or φ ψ) := by
    obtain ⟨u, hu, hdu, hfu⟩ := (minForcingDepth_spec M leaf (.or φ ψ) hor_ex).1
    rw [forcesSentence_def, forces_or] at hfu
    rcases hfu with ⟨w₁, hw₁, hf₁ | hf₁⟩
    · rw [← forcesSentence_def] at hf₁
      have hd₁ : dφ ≤ worldDepth w₁ :=
        (minForcingDepth_spec M leaf φ hφ).2 w₁ (le_trans (le_of_lt hw₁) hu) hf₁
      rw [← hdu]
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (le_trans (min_le_left _ _) hd₁)
        (worldDepth_lt_of_lt hw₁))
    · rw [← forcesSentence_def] at hf₁
      have hd₁ : dψ ≤ worldDepth w₁ :=
        (minForcingDepth_spec M leaf ψ hψ).2 w₁ (le_trans (le_of_lt hw₁) hu) hf₁
      rw [← hdu]
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (le_trans (min_le_right _ _) hd₁)
        (worldDepth_lt_of_lt hw₁))
  exact le_antisymm hle1 hle2

end PathDepthProperties

/-- Nullary relation symbols of `propPairLang`. -/
inductive PropPairRel : ℕ → Type
  /-- First nullary proposition symbol. -/
  | p : PropPairRel 0
  /-- Second nullary proposition symbol. -/
  | q : PropPairRel 0
  deriving DecidableEq

/-- Minimal language with two nullary proposition symbols. -/
abbrev propPairLang : FirstOrder.Language.{0, 0} where
  Functions _ := Empty
  Relations := PropPairRel

/-- Depth-`2` linear Volpin frame where `p` is forced only at depth `2` and `q` at `0`. -/
noncomputable def impCounterFrame : VolpinFrame propPairLang (Fin 3) ℕ where
  tree_pred_linear _ _ _ _ _ := le_total _ _
  dom _ := {0}
  dom_finite _ := Set.finite_singleton 0
  dom_nonempty _ := ⟨0, rfl⟩
  dom_mono _ := Set.Subset.rfl
  delta _ := {0}
  delta_subset _ := Set.Subset.rfl
  relInterp {n} R w _ :=
    match n, R with
    | 0, .q => true
    | 0, .p => decide (w = 2)
  rel_mono {n} R {w w'} _ hww' h := by
    cases R with
    | p =>
      simp only [decide_eq_true_eq] at h ⊢
      exact le_antisymm (Fin.le_last w') (h ▸ hww')
    | q => rfl
  funInterp f := Empty.elim f
  fun_mem_dom f := Empty.elim f
  fun_mono f := Empty.elim f
  fun_oneStep f := Empty.elim f

private lemma impCounterFrame_relInterp_p (w : Fin 3) (a : Fin 0 → ℕ) :
    impCounterFrame.relInterp .p w a = decide (w = 2) := by rfl

private lemma impCounterFrame_relInterp_q (w : Fin 3) (a : Fin 0 → ℕ) :
    impCounterFrame.relInterp .q w a = true := by rfl

/-- Sharp counterexample to the informal implication depth/value formula on a depth-`2` chain. -/
theorem imp_depth_counterexample :
    let φ : IntSentence propPairLang := .rel0 .p
    let ψ : IntSentence propPairLang := .rel0 .q
    worldDepth (2 : Fin 3) = 2 ∧
    minForcingDepth impCounterFrame 2 φ = 2 ∧
    minForcingDepth impCounterFrame 2 ψ = 0 ∧
    minForcingDepth impCounterFrame 2 (.imp φ ψ) = 0 ∧
    minForcingDepth impCounterFrame 2 (.imp φ ψ) ≠
      max (minForcingDepth impCounterFrame 2 φ) (minForcingDepth impCounterFrame 2 ψ) ∧
    depthFuzzyValue 2 (minForcingDepth impCounterFrame 2 (.imp φ ψ)) = 1 := by
  intro φ ψ
  have hd2 : worldDepth (2 : Fin 3) = 2 := worldDepth_fin 2
  have hφ : minForcingDepth impCounterFrame 2 φ = 2 := by
    have h2 : ForcesSentence impCounterFrame 2 φ := by
      dsimp only [φ]
      rw [forcesSentence_def, forces_rel0, impCounterFrame_relInterp_p]
      decide
    refine le_antisymm ?_ ?_
    · have h := (minForcingDepth_spec impCounterFrame 2 φ ⟨2, le_rfl, h2⟩).2 2 le_rfl h2
      rwa [hd2] at h
    · obtain ⟨u, _, hdu, hfu⟩ := (minForcingDepth_spec impCounterFrame 2 φ ⟨2, le_rfl, h2⟩).1
      dsimp only [φ] at hfu
      rw [forcesSentence_def, forces_rel0, impCounterFrame_relInterp_p,
        decide_eq_true_eq] at hfu
      rw [← hdu, hfu, hd2]
  have hψ : minForcingDepth impCounterFrame 2 ψ = 0 := by
    have h0 : ForcesSentence impCounterFrame 0 ψ := by
      dsimp only [ψ]; rw [forcesSentence_def, forces_rel0, impCounterFrame_relInterp_q]
    have hle := (minForcingDepth_spec impCounterFrame 2 ψ ⟨0, bot_le, h0⟩).2 0 bot_le h0
    rw [worldDepth_fin] at hle; exact Nat.le_zero.mp hle
  have himp : minForcingDepth impCounterFrame 2 (.imp φ ψ) = 0 := by
    have h0 : ForcesSentence impCounterFrame 0 (.imp φ ψ) := by
      rw [forcesSentence_def, forces_imp]; intro w₁ _ _
      dsimp only [ψ]; rw [forces_rel0, impCounterFrame_relInterp_q]
    have hle :=
      (minForcingDepth_spec impCounterFrame 2 (.imp φ ψ) ⟨0, bot_le, h0⟩).2 0 bot_le h0
    rw [worldDepth_fin] at hle; exact Nat.le_zero.mp hle
  refine ⟨hd2, hφ, hψ, himp, by rw [hφ, hψ, himp]; decide, ?_⟩
  rw [himp, depthFuzzyValue_def]; norm_num

/-- Depth-`1` linear Volpin frame over `toyUnaryLang` where the unary predicate holds at depth `1`
for every element of `dom 1`, yet fails at depth `0`. -/
noncomputable def allCounterFrame : VolpinFrame toyUnaryLang (Fin 2) ℕ where
  tree_pred_linear _ _ _ _ _ := le_total _ _
  dom | 0 => {0} | 1 => {0, 1}
  dom_finite w := by fin_cases w <;> simp only [Set.finite_insert, Set.finite_singleton]
  dom_nonempty w := by fin_cases w <;> exact ⟨0, by simp⟩
  dom_mono {w w'} h := by
    fin_cases w <;> fin_cases w'
    · exact Set.Subset.rfl
    · intro x hx; simp_all
    · exact absurd h (by decide)
    · exact Set.Subset.rfl
  delta | 0 => {0} | 1 => {0, 1}
  delta_subset _ := Set.Subset.rfl
  relInterp {n} R w _ := match n with | 1 => decide (w = 1) | _ => false
  rel_mono {n} R {w w'} _ hww' h := by
    cases n with
    | zero => exact Empty.elim R
    | succ m =>
      cases m with
      | zero =>
        simp only [decide_eq_true_eq] at h ⊢
        exact le_antisymm (Fin.le_last w') (h ▸ hww')
      | succ _ => exact Empty.elim R
  funInterp {n} f _ _ := match n with | 0 => some 0 | _ + 1 => Empty.elim f
  fun_mem_dom {n} f w _ b h := by
    cases n with | zero => cases h; fin_cases w <;> simp | succ _ => exact Empty.elim f
  fun_mono {n} f _ _ _ _ _ h := by
    cases n with | zero => exact h | succ _ => exact Empty.elim f
  fun_oneStep {n} f _ _ _ _ _ := by
    cases n with | zero => rfl | succ _ => exact Empty.elim f

@[simp] private lemma allCounterFrame_dom_zero : allCounterFrame.dom 0 = ({0} : Set ℕ) := by rfl
@[simp] private lemma allCounterFrame_dom_one : allCounterFrame.dom 1 = ({0, 1} : Set ℕ) := by rfl
@[simp] private lemma allCounterFrame_relInterp (R : toyUnaryLang.Relations 1) (w : Fin 2)
    (a : Fin 1 → ℕ) : allCounterFrame.relInterp R w a = decide (w = 1) := by rfl

/-- Sharp counterexample to the informal universal-quantifier depth formula on a depth-`1`
chain. -/
theorem all_depth_counterexample :
    let φ : IntBoundedFormula toyUnaryLang Empty 1 :=
      .rel (l := 1) (() : toyUnaryLang.Relations 1) ![.var (.inr 0)]
    worldDepth (1 : Fin 2) = 1 ∧
    (∀ a ∈ allCounterFrame.dom 1,
      ¬ Forces allCounterFrame φ ![a] 0 ∧ Forces allCounterFrame φ ![a] 1) ∧
    minForcingDepth allCounterFrame 1 (.all φ) = 1 ∧
    minForcingDepth allCounterFrame 1 (.all φ) ≠ 1 + 1 := by
  intro φ
  let R : toyUnaryLang.Relations 1 := ()
  have hφ : φ = .rel R ![.var (.inr 0)] := rfl
  have hd1 : worldDepth (1 : Fin 2) = 1 := worldDepth_fin 1
  have hinst : ∀ a ∈ allCounterFrame.dom 1,
      ¬ Forces allCounterFrame φ ![a] 0 ∧ Forces allCounterFrame φ ![a] 1 := by
    intro a ha
    constructor
    · rw [hφ, forces_rel]; rintro ⟨b, _, hrel⟩
      rw [allCounterFrame_relInterp] at hrel; revert hrel; decide
    · rw [hφ, forces_rel]
      refine ⟨![a], fun i ↦ ?_, by rw [allCounterFrame_relInterp]; decide⟩
      fin_cases i
      simp only [Matrix.cons_val_fin_one]
      rw [VolpinFrame.evalTerm_var_inr]
      split_ifs with hmem
      · rfl
      · exact absurd ha hmem
  have hall1 : ForcesSentence allCounterFrame 1 (.all φ) := by
    rw [forcesSentence_def, forces_all]
    intro w₁ hw₁ a ha
    have hw1eq : w₁ = 1 := le_antisymm (Fin.le_last w₁) hw₁
    subst hw1eq
    have hsnoc : Fin.snoc Fin.elim0 a = ![a] := by ext i; fin_cases i; rfl
    rw [hsnoc]; exact (hinst a ha).2
  have hall0 : ¬ ForcesSentence allCounterFrame 0 (.all φ) := by
    intro h0; rw [forcesSentence_def, forces_all] at h0
    have h0' := h0 0 le_rfl 0 (by simp)
    have hsnoc : Fin.snoc (Fin.elim0 : Fin 0 → ℕ) 0 = ![0] := by ext i; fin_cases i; rfl
    rw [hsnoc] at h0'; exact (hinst 0 (by simp)).1 h0'
  have hmin : minForcingDepth allCounterFrame 1 (.all φ) = 1 := by
    have hle := (minForcingDepth_spec allCounterFrame 1 (.all φ) ⟨1, le_rfl, hall1⟩).2 1 le_rfl
      hall1
    rw [worldDepth_fin] at hle
    obtain ⟨u, _, hdu, hfu⟩ :=
      (minForcingDepth_spec allCounterFrame 1 (.all φ) ⟨1, le_rfl, hall1⟩).1
    have hge : 1 ≤ worldDepth u := by
      fin_cases u
      · exact False.elim (hall0 hfu)
      · rw [worldDepth_fin]
    exact le_antisymm hle (hdu ▸ hge)
  exact ⟨hd1, hinst, hmin, by omega⟩

end DepthFuzziness

end Papers.arxiv_2311_17931
