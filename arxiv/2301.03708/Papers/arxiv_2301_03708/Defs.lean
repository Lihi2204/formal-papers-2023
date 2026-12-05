module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arto Salomaa, Kai Salomaa, Taylor J. Smith,
   "Descriptional Complexity of Finite Automata -- Selected Highlights", arXiv:2301.03708,
   https://arxiv.org/abs/2301.03708, DOI: https://doi.org/10.46298/fi.10876. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Languages.MyhillNerode
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Computability.NFA
public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.RE
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Descriptional Complexity of Finite Automata

Core definitions supporting the formalization of Arto Salomaa, Kai Salomaa, and Taylor J. Smith,
*Descriptional Complexity of Finite Automata -- Selected Highlights* (`arXiv:2301.03708`):

- Section 2: Descriptional systems, complexity measures, trade-off upper bounds, and
  non-recursive trade-offs (Kutrib's framework).
- Section 3: Accepting-run counts, unambiguous NFAs (UFAs), finitely ambiguous NFAs (FNFAs),
  and polynomially ambiguous NFAs (PNFAs), together with matrix-product run-counting lemmas.
- Section 4: Deterministic state complexity (`stateComplexity`), Definition 1
  (`IsStateComplexityUpperBound`), marked concatenation, `(∩, ♯)`-compositions (`CapSharpComp`),
  and positive-integer-coefficient multivariate polynomials (`PosIntPoly`).
-/

public section

namespace Papers.arxiv_2301_03708

open scoped Computability

/-! ## Section 2: Descriptional Systems and Non-Recursive Trade-offs -/

/-- A descriptional system over alphabet `α` with descriptor type `D`, mapping each descriptor
`r : D` to the formal language `lang r` that it represents. -/
@[ext]
structure DescriptionalSystem (α : Type*) (D : Type*) where
  /-- The language represented by a descriptor. -/
  lang : D → Language α

/-- A descriptional system for recursive languages in Kutrib's sense: membership `w ∈ S.lang r`
is uniformly computable in `(r, w)`. -/
def DescriptionalSystem.IsEffective {α D : Type*} [Primcodable α] [Primcodable D]
    (S : DescriptionalSystem α D) : Prop :=
  ComputablePred fun p : D × List α => p.2 ∈ S.lang p.1

/-- A complexity measure on a descriptional system (Kutrib 2005): a total computable function
`c : D → ℕ` whose sublevel sets `{r | c r ≤ n}` are effectively enumerable finite lists. -/
def IsComplexityMeasure {D : Type*} [Primcodable D] (c : D → ℕ) : Prop :=
  Computable c ∧
    ∃ enumLe : ℕ → List D, Computable enumLe ∧ ∀ n r, r ∈ enumLe n ↔ c r ≤ n

/-- `f : ℕ → ℕ` is a size-blow-up upper bound for converting representations from `S₁` (measured
by `c₁`) to `S₂` (measured by `c₂`). -/
def IsTradeoffUpperBound {α D₁ D₂ : Type*}
    (S₁ : DescriptionalSystem α D₁) (c₁ : D₁ → ℕ)
    (S₂ : DescriptionalSystem α D₂) (c₂ : D₂ → ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ r₁ : D₁, (∃ r₂ : D₂, S₂.lang r₂ = S₁.lang r₁) →
    ∃ r₂ : D₂, S₂.lang r₂ = S₁.lang r₁ ∧ c₂ r₂ ≤ f (c₁ r₁)

/-- The descriptional trade-off from `(S₁, c₁)` to `(S₂, c₂)` is non-recursive if no total
computable function upper-bounds the size blow-up. -/
def HasNonRecursiveTradeoff {α D₁ D₂ : Type*}
    (S₁ : DescriptionalSystem α D₁) (c₁ : D₁ → ℕ)
    (S₂ : DescriptionalSystem α D₂) (c₂ : D₂ → ℕ) : Prop :=
  ∀ f : ℕ → ℕ, Computable f → ¬ IsTradeoffUpperBound S₁ c₁ S₂ c₂ f

theorem DescriptionalSystem.isEffective_iff {α D : Type*} [Primcodable α] [Primcodable D]
    {S : DescriptionalSystem α D} :
    S.IsEffective ↔ ComputablePred fun p : D × List α => p.2 ∈ S.lang p.1 :=
  Iff.rfl

theorem isComplexityMeasure_iff {D : Type*} [Primcodable D] {c : D → ℕ} :
    IsComplexityMeasure c ↔
      Computable c ∧
        ∃ enumLe : ℕ → List D, Computable enumLe ∧ ∀ n r, r ∈ enumLe n ↔ c r ≤ n :=
  Iff.rfl

theorem isTradeoffUpperBound_iff {α D₁ D₂ : Type*}
    {S₁ : DescriptionalSystem α D₁} {c₁ : D₁ → ℕ}
    {S₂ : DescriptionalSystem α D₂} {c₂ : D₂ → ℕ} {f : ℕ → ℕ} :
    IsTradeoffUpperBound S₁ c₁ S₂ c₂ f ↔
      ∀ r₁ : D₁, (∃ r₂ : D₂, S₂.lang r₂ = S₁.lang r₁) →
        ∃ r₂ : D₂, S₂.lang r₂ = S₁.lang r₁ ∧ c₂ r₂ ≤ f (c₁ r₁) :=
  Iff.rfl

theorem hasNonRecursiveTradeoff_iff {α D₁ D₂ : Type*}
    {S₁ : DescriptionalSystem α D₁} {c₁ : D₁ → ℕ}
    {S₂ : DescriptionalSystem α D₂} {c₂ : D₂ → ℕ} :
    HasNonRecursiveTradeoff S₁ c₁ S₂ c₂ ↔
      ∀ f : ℕ → ℕ, Computable f → ¬ IsTradeoffUpperBound S₁ c₁ S₂ c₂ f :=
  Iff.rfl

/-! ## Section 3: Ambiguity of Nondeterministic Finite Automata -/

/-- Number of concrete `NFA.Path` computations from state `s` to state `t` on input `w`. -/
noncomputable def pathCount {α σ : Type*} (M : NFA α σ) (s t : σ) (w : List α) : ℕ :=
  Nat.card (M.Path s t w)

/-- The degree of ambiguity of an NFA `M` on input string `w`: the number of accepting
computations of `M` on `w`. -/
noncomputable def acceptingRunCount {α σ : Type*} (M : NFA α σ) (w : List α) : ℕ :=
  Nat.card (Σ s : M.start, Σ t : M.accept, M.Path s.1 t.1 w)

/-- An NFA is *unambiguous* (UFA) if every string has at most one accepting computation. -/
def IsUFA {α σ : Type*} (M : NFA α σ) : Prop :=
  ∀ w : List α, acceptingRunCount M w ≤ 1

/-- An NFA is *finitely ambiguous* (FNFA) if its degree of ambiguity is bounded by a constant. -/
def IsFNFA {α σ : Type*} (M : NFA α σ) : Prop :=
  ∃ d : ℕ, ∀ w : List α, acceptingRunCount M w ≤ d

/-- An NFA is *polynomially ambiguous* (PNFA) if its degree of ambiguity on `w` is bounded by a
polynomial in the length of `w`. -/
def IsPNFA {α σ : Type*} (M : NFA α σ) : Prop :=
  ∃ p : Polynomial ℕ, ∀ w : List α, acceptingRunCount M w ≤ p.eval w.length

theorem isUFA_iff {α σ : Type*} {M : NFA α σ} :
    IsUFA M ↔ ∀ w : List α, acceptingRunCount M w ≤ 1 :=
  Iff.rfl

theorem isFNFA_iff {α σ : Type*} {M : NFA α σ} :
    IsFNFA M ↔ ∃ d : ℕ, ∀ w : List α, acceptingRunCount M w ≤ d :=
  Iff.rfl

theorem isPNFA_iff {α σ : Type*} {M : NFA α σ} :
    IsPNFA M ↔ ∃ p : Polynomial ℕ, ∀ w : List α, acceptingRunCount M w ≤ p.eval w.length :=
  Iff.rfl

theorem IsUFA.isFNFA {α σ : Type*} {M : NFA α σ} (h : IsUFA M) : IsFNFA M :=
  ⟨1, h⟩

theorem IsFNFA.isPNFA {α σ : Type*} {M : NFA α σ} (h : IsFNFA M) : IsPNFA M := by
  rcases h with ⟨d, hd⟩
  exact ⟨Polynomial.C d, fun w => by simpa using hd w⟩

/-- Equivalence classifying paths on the empty word. -/
private def pathNilEquiv {α σ : Type*} (M : NFA α σ) (s t : σ) :
    M.Path s t [] ≃ PLift (s = t) where
  toFun p := by
    cases p with
    | nil _ => exact ⟨rfl⟩
  invFun h := h.down ▸ NFA.Path.nil s
  left_inv p := by
    cases p with
    | nil _ => rfl
  right_inv h := by
    cases h with
    | up h =>
      cases h
      rfl

/-- Equivalence decomposing a path on `a :: w` by its first transition. -/
private def pathConsEquiv {α σ : Type*} (M : NFA α σ) (s t : σ) (a : α) (w : List α) :
    M.Path s t (a :: w) ≃ Σ u : {u : σ // u ∈ M.step s a}, M.Path u.1 t w where
  toFun p := by
    cases p with
    | cons u _ _ _ _ hu p' => exact ⟨⟨u, hu⟩, p'⟩
  invFun x := NFA.Path.cons x.1.1 s t a w x.1.2 x.2
  left_inv p := by
    cases p with
    | cons _ _ _ _ _ _ _ => rfl
  right_inv x := by
    rcases x with ⟨⟨u, hu⟩, p'⟩
    rfl

private theorem pathConsEquiv_cons {α σ : Type*} (M : NFA α σ) (s' s t : σ) (a : α)
    (w : List α) (h : s' ∈ M.step s a) (p : M.Path s' t w) :
    pathConsEquiv M s t a w (NFA.Path.cons s' s t a w h p) = ⟨⟨s', h⟩, p⟩ :=
  rfl

/-- Concatenation of two NFA paths. -/
def pathAppend {α σ : Type*} {M : NFA α σ} {s u t : σ} {x y : List α} :
    M.Path s u x → M.Path u t y → M.Path s t (x ++ y)
  | NFA.Path.nil _, q => q
  | NFA.Path.cons s' _ _ a x' h p', q => NFA.Path.cons s' _ _ a (x' ++ y) h (pathAppend p' q)

/-- Splitting an NFA path on `x ++ y` at the boundary between `x` and `y`. -/
private def pathSplit {α σ : Type*} {M : NFA α σ} {s t : σ} :
    ∀ (x : List α) {y : List α}, M.Path s t (x ++ y) → Σ u : σ, M.Path s u x × M.Path u t y
  | [], _, p => ⟨s, NFA.Path.nil s, p⟩
  | a :: x', y, p =>
    let e := pathConsEquiv M s t a (x' ++ y) p
    let z := pathSplit x' e.2
    ⟨z.1, NFA.Path.cons e.1.1 s z.1 a x' e.1.2 z.2.1, z.2.2⟩

private theorem pathSplit_append {α σ : Type*} {M : NFA α σ} {s u t : σ}
    {x y : List α} (p : M.Path s u x) (q : M.Path u t y) :
    pathSplit x (pathAppend p q) = ⟨u, p, q⟩ := by
  induction p with
  | nil _ => rfl
  | cons s' s u a x' h p' ih =>
    simp only [pathAppend, pathSplit, pathConsEquiv_cons]
    generalize hz : pathSplit x' (pathAppend p' q) = z
    rw [ih q] at hz
    subst hz
    rfl

private theorem pathAppend_split {α σ : Type*} {M : NFA α σ} {s t : σ}
    {x y : List α} (p : M.Path s t (x ++ y)) :
    pathAppend (pathSplit x p).2.1 (pathSplit x p).2.2 = p := by
  induction x generalizing s with
  | nil => rfl
  | cons a x' ih =>
    cases p with
    | cons s' _ _ _ _ h p' =>
      simp only [pathSplit, pathAppend]
      exact congrArg (NFA.Path.cons s' s t a (x' ++ y) h) (ih p')

/-- Bijection splitting paths on `x ++ y` by their intermediate state. -/
def pathAppendEquiv {α σ : Type*} (M : NFA α σ) (s t : σ) (x y : List α) :
    M.Path s t (x ++ y) ≃ Σ u : σ, M.Path s u x × M.Path u t y where
  toFun := pathSplit x
  invFun z := pathAppend z.2.1 z.2.2
  left_inv := pathAppend_split
  right_inv z := by
    rcases z with ⟨u, p, q⟩
    exact pathSplit_append p q

/-- On a finite state space, there are finitely many paths between any two states on a word. -/
theorem finite_path {α σ : Type*} [Finite σ] (M : NFA α σ) (s t : σ) (w : List α) :
    Finite (M.Path s t w) := by
  induction w generalizing s with
  | nil =>
    exact Finite.of_equiv _ (pathNilEquiv M s t).symm
  | cons a w ih =>
    have : ∀ u : {u : σ // u ∈ M.step s a}, Finite (M.Path u.1 t w) := fun u => ih u.1
    exact Finite.of_equiv _ (pathConsEquiv M s t a w).symm

theorem pathCount_nil {α σ : Type*} [DecidableEq σ] (M : NFA α σ) (s t : σ) :
    pathCount M s t [] = if s = t then 1 else 0 := by
  unfold pathCount
  rw [Nat.card_congr (pathNilEquiv M s t)]
  by_cases h : s = t
  · subst h
    simp
  · simp only [h, ↓reduceIte]
    have : IsEmpty (PLift (s = t)) := ⟨fun x => h x.down⟩
    simp

theorem pathCount_cons {α σ : Type*} [Fintype σ] (M : NFA α σ)
    (s t : σ) (a : α) (w : List α) :
    pathCount M s t (a :: w) =
      ∑ u : σ, (@ite ℕ (u ∈ M.step s a) (Classical.propDecidable _) 1 0) * pathCount M u t w := by
  classical
  have : ∀ u : σ, Finite (M.Path u t w) := fun u => finite_path M u t w
  unfold pathCount
  rw [Nat.card_congr (pathConsEquiv M s t a w), Nat.card_sigma]
  have h2 :
      ∑ u : {u : σ // u ∈ M.step s a}, Nat.card (M.Path u.1 t w) =
        ∑ u : σ, if u ∈ M.step s a then Nat.card (M.Path u t w) else 0 := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun u : σ => u ∈ M.step s a))
      (fun _ => by simp) (fun u => Nat.card (M.Path u t w))]
    rw [Finset.sum_filter]
  rw [h2]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> simp

theorem pathCount_append {α σ : Type*} [Fintype σ] (M : NFA α σ)
    (s t : σ) (x y : List α) :
    pathCount M s t (x ++ y) = ∑ u : σ, pathCount M s u x * pathCount M u t y := by
  have : ∀ u : σ, Finite (M.Path s u x) := fun u => finite_path M s u x
  have : ∀ u : σ, Finite (M.Path u t y) := fun u => finite_path M u t y
  unfold pathCount
  rw [Nat.card_congr (pathAppendEquiv M s t x y), Nat.card_sigma]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact Nat.card_prod _ _

theorem pathCount_mul_le_append {α σ : Type*} [Finite σ] (M : NFA α σ)
    (s u t : σ) (x y : List α) :
    pathCount M s u x * pathCount M u t y ≤ pathCount M s t (x ++ y) := by
  have := Fintype.ofFinite σ
  rw [pathCount_append]
  exact Finset.single_le_sum (f := fun r => pathCount M s r x * pathCount M r t y)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)

theorem acceptingRunCount_congr_of_equiv {α σ₁ σ₂ : Type*}
    {M₁ : NFA α σ₁} {M₂ : NFA α σ₂} {w : List α}
    (e : (Σ s : M₁.start, Σ t : M₁.accept, M₁.Path s.1 t.1 w) ≃
      (Σ s : M₂.start, Σ t : M₂.accept, M₂.Path s.1 t.1 w)) :
    acceptingRunCount M₁ w = acceptingRunCount M₂ w :=
  Nat.card_congr e

theorem pathCount_pos_iff_nonempty {α σ : Type*} [Finite σ] (M : NFA α σ)
    (s t : σ) (w : List α) :
    0 < pathCount M s t w ↔ Nonempty (M.Path s t w) := by
  have hfin : Finite (M.Path s t w) := finite_path M s t w
  rw [pathCount, Nat.card_pos_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, hfin⟩⟩

theorem pathCount_pos_iff_mem_evalFrom {α σ : Type*} [Finite σ] (M : NFA α σ)
    (s t : σ) (w : List α) :
    0 < pathCount M s t w ↔ t ∈ M.evalFrom {s} w := by
  rw [pathCount_pos_iff_nonempty, NFA.mem_evalFrom_iff_nonempty_path]

theorem acceptingRunCount_eq_sum {α σ : Type*} [Fintype σ] (M : NFA α σ) (w : List α) :
    acceptingRunCount M w =
      ∑ s : σ, ∑ t : σ,
        (@ite ℕ (s ∈ M.start) (Classical.propDecidable _) 1 0) *
          (@ite ℕ (t ∈ M.accept) (Classical.propDecidable _) 1 0) * pathCount M s t w := by
  classical
  have : ∀ s t : σ, Finite (M.Path s t w) := fun s t => finite_path M s t w
  unfold acceptingRunCount pathCount
  rw [Nat.card_sigma]
  have hinner :
      ∀ s : M.start,
        Nat.card (Σ t : M.accept, M.Path s.1 t.1 w) =
          ∑ t : σ, (if t ∈ M.accept then 1 else 0) * Nat.card (M.Path s.1 t w) := by
    intro s
    rw [Nat.card_sigma]
    rw [← Finset.sum_subtype (Finset.univ.filter (fun t : σ => t ∈ M.accept))
      (fun _ => by simp) (fun t => Nat.card (M.Path s.1 t w))]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> simp
  simp_rw [hinner]
  rw [← Finset.sum_subtype (Finset.univ.filter (fun s : σ => s ∈ M.start))
    (fun _ => by simp)
    (fun s => ∑ t : σ, (if t ∈ M.accept then 1 else 0) * Nat.card (M.Path s t w))]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s ∈ M.start
  · simp [hs]
  · simp [hs]

theorem pathCount_le_acceptingRunCount {α σ : Type*} [Finite σ] (M : NFA α σ)
    {s t : σ} (hs : s ∈ M.start) (ht : t ∈ M.accept) (w : List α) :
    pathCount M s t w ≤ acceptingRunCount M w := by
  classical
  have := Fintype.ofFinite σ
  rw [acceptingRunCount_eq_sum]
  have ha : pathCount M s t w =
      (if s ∈ M.start then 1 else 0) * (if t ∈ M.accept then 1 else 0) * pathCount M s t w := by
    simp [hs, ht]
  rw [ha]
  exact le_trans
    (Finset.single_le_sum (f := fun t' =>
      (if s ∈ M.start then 1 else 0) * (if t' ∈ M.accept then 1 else 0) * pathCount M s t' w)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ t))
    (Finset.single_le_sum (f := fun s' => ∑ t' : σ,
      (if s' ∈ M.start then 1 else 0) * (if t' ∈ M.accept then 1 else 0) * pathCount M s' t' w)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ s))

theorem acceptingRunCount_pos_iff_mem_accepts {α σ : Type*} [Finite σ]
    (M : NFA α σ) (w : List α) :
    0 < acceptingRunCount M w ↔ w ∈ M.accepts := by
  have : ∀ s : M.start, ∀ t : M.accept, Finite (M.Path s.1 t.1 w) :=
    fun s t => finite_path M s.1 t.1 w
  unfold acceptingRunCount
  rw [Nat.card_pos_iff, NFA.accepts_iff_exists_path]
  constructor
  · rintro ⟨⟨⟨s, hs⟩, ⟨t, ht⟩, p⟩, _⟩
    exact ⟨s, hs, t, ht, ⟨p⟩⟩
  · rintro ⟨s, hs, t, ht, ⟨p⟩⟩
    exact ⟨⟨⟨⟨s, hs⟩, ⟨t, ht⟩, p⟩⟩, inferInstance⟩

/-- Transition count matrix of an NFA `M` on a single letter `a`. -/
noncomputable def stepMatrix {α σ : Type*} (M : NFA α σ) (a : α) : Matrix σ σ ℕ :=
  Matrix.of fun s t => @ite ℕ (t ∈ M.step s a) (Classical.propDecidable _) 1 0

/-- Path count matrix of an NFA `M` on a word `w`. -/
noncomputable def pathMatrix {α σ : Type*} (M : NFA α σ) (w : List α) : Matrix σ σ ℕ :=
  Matrix.of fun s t => pathCount M s t w

theorem pathMatrix_nil {α σ : Type*} [DecidableEq σ] (M : NFA α σ) :
    pathMatrix M [] = 1 := by
  ext s t
  simp [pathMatrix, pathCount_nil, Matrix.one_apply]

theorem pathMatrix_singleton {α σ : Type*} [Finite σ] (M : NFA α σ) (a : α) :
    pathMatrix M [a] = stepMatrix M a := by
  classical
  have := Fintype.ofFinite σ
  ext s t
  simp only [pathMatrix, stepMatrix, Matrix.of_apply]
  rw [pathCount_cons]
  simp only [pathCount_nil, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

theorem pathMatrix_append {α σ : Type*} [Fintype σ] (M : NFA α σ) (x y : List α) :
    pathMatrix M (x ++ y) = pathMatrix M x * pathMatrix M y := by
  ext s t
  simp [pathMatrix, pathCount_append, Matrix.mul_apply]

/-! ## Section 4: Operational State Complexity and `(∩, ♯)`-Compositions -/

/-- The deterministic state complexity `sc(L)` of a language `L`: the cardinality of its
Myhill-Nerode quotient (equivalently, the minimal number of states of a DFA accepting `L`). -/
noncomputable def stateComplexity {α : Type} (L : Language α) : ℕ :=
  Nat.card L.NerodeQuotient

/-- Convert a Mathlib `DFA` to a Cslib deterministic finite acceptor `DA.FinAcc`. -/
def dfaToCslib {α σ : Type} (M : DFA α σ) : Cslib.Automata.DA.FinAcc σ α :=
  ⟨⟨⟨M.step⟩, M.start⟩, M.accept⟩

theorem dfaToCslib_language {α σ : Type} (M : DFA α σ) :
    Cslib.Automata.Acceptor.language (dfaToCslib M) = M.accepts := by
  ext w
  rfl

/-- Convert a Cslib deterministic finite acceptor `DA.FinAcc` to a Mathlib `DFA`. -/
def cslibToDFA {α σ : Type} (M : Cslib.Automata.DA.FinAcc σ α) : DFA α σ where
  step := M.tr
  start := M.start
  accept := M.accept

theorem cslibToDFA_accepts {α σ : Type} (M : Cslib.Automata.DA.FinAcc σ α) :
    (cslibToDFA M).accepts = Cslib.Automata.Acceptor.language M := by
  ext w
  rfl

theorem stateComplexity_pos {α : Type} {L : Language α} (hL : L.IsRegular) :
    0 < stateComplexity L := by
  have : Finite L.NerodeQuotient := Language.IsRegular.iff_finite_nerodeQuotient.mp hL
  have : Nonempty L.NerodeQuotient := ⟨Quotient.mk _ []⟩
  exact Nat.card_pos

theorem stateComplexity_le_of_dfa {α σ : Type} [Fintype σ] {M : DFA α σ} {L : Language α}
    (hM : M.accepts = L) : stateComplexity L ≤ Fintype.card σ := by
  have h := Language.dfa_num_state_min (M := dfaToCslib M)
  rw [dfaToCslib_language, hM] at h
  simpa [stateComplexity, Nat.card_eq_fintype_card] using h

theorem exists_dfa_of_isRegular {α : Type} {L : Language α} (hL : L.IsRegular) :
    ∃ (Q : Type) (_ : Fintype Q) (M : DFA α Q),
      M.accepts = L ∧ Fintype.card Q = stateComplexity L := by
  have hfin : Finite L.NerodeQuotient := Language.IsRegular.iff_finite_nerodeQuotient.mp hL
  let _ : Fintype L.NerodeQuotient := Fintype.ofFinite _
  refine ⟨L.NerodeQuotient, inferInstance, cslibToDFA L.NerodeCongruenceDA, ?_, ?_⟩
  · rw [cslibToDFA_accepts, Language.nerodeCongruenceDA_language_eq]
  · rw [stateComplexity, Nat.card_eq_fintype_card]

theorem stateComplexity_ge_of_pairwise_distinguishable {α : Type} {L : Language α}
    (hL : L.IsRegular) {ws : Set (List α)} [Finite ws]
    (hws : ws.Pairwise fun x y => ∃ z, ¬ (x ++ z ∈ L ↔ y ++ z ∈ L)) :
    Nat.card ws ≤ stateComplexity L := by
  obtain ⟨Q, _, M, hM, hcard⟩ := exists_dfa_of_isRegular hL
  have hpair : ws.Pairwise (¬ L.NerodeCongruence.r · ·) := by
    intro x hx y hy hne hrel
    obtain ⟨z, hz⟩ := hws hx hy hne
    exact hz (hrel z)
  have hge := Language.dfa_num_state_ge (M := dfaToCslib M) hpair
    (by rw [dfaToCslib_language, hM])
  rw [Nat.card_eq_fintype_card (α := Q), hcard] at hge
  exact hge

/-- **Definition 1 (`datta1`)**: For an `m`-ary regularity-preserving language operation `f`, a
(deterministic) *state complexity upper bound* of `f` is a function `g : (Fin m → ℕ) → ℕ` such
that for any regular languages `L₁, …, Lₘ`, the language `f(L₁, …, Lₘ)` has a DFA with at most
`g(sc(L₁), …, sc(Lₘ))` states. -/
def IsStateComplexityUpperBound {m : ℕ} {Out : Type → Type}
    (f : ∀ {α : Type}, (Fin m → Language α) → Language (Out α))
    (g : (Fin m → ℕ) → ℕ) : Prop :=
  ∀ (α : Type) (L : Fin m → Language α),
    (∀ i, (L i).IsRegular) →
      ∃ (Q : Type) (_ : Fintype Q) (M : DFA (Out α) Q),
        M.accepts = f L ∧ Fintype.card Q ≤ g (fun i => stateComplexity (L i))

/-- A function `g` is the *precise worst-case state complexity* of `f` if it is a state
complexity upper bound of `f` and is attained for every tuple of positive integers. -/
def IsPreciseWorstCaseStateComplexity {m : ℕ} {Out : Type → Type}
    (f : ∀ {α : Type}, (Fin m → Language α) → Language (Out α))
    (g : (Fin m → ℕ) → ℕ) : Prop :=
  IsStateComplexityUpperBound f g ∧
    ∀ n : Fin m → ℕ, (∀ i, 1 ≤ n i) →
      ∃ (α : Type) (L : Fin m → Language α),
        (∀ i, (L i).IsRegular ∧ stateComplexity (L i) = n i) ∧
          stateComplexity (f L) = g n

theorem isStateComplexityUpperBound_iff {m : ℕ} {Out : Type → Type}
    {f : ∀ {α : Type}, (Fin m → Language α) → Language (Out α)}
    {g : (Fin m → ℕ) → ℕ} :
    IsStateComplexityUpperBound f g ↔
      ∀ (α : Type) (L : Fin m → Language α),
        (∀ i, (L i).IsRegular) →
          ∃ (Q : Type) (_ : Fintype Q) (M : DFA (Out α) Q),
            M.accepts = f L ∧ Fintype.card Q ≤ g (fun i => stateComplexity (L i)) :=
  Iff.rfl

theorem isPreciseWorstCaseStateComplexity_iff {m : ℕ} {Out : Type → Type}
    {f : ∀ {α : Type}, (Fin m → Language α) → Language (Out α)}
    {g : (Fin m → ℕ) → ℕ} :
    IsPreciseWorstCaseStateComplexity f g ↔
      IsStateComplexityUpperBound f g ∧
        ∀ n : Fin m → ℕ, (∀ i, 1 ≤ n i) →
          ∃ (α : Type) (L : Fin m → Language α),
            (∀ i, (L i).IsRegular ∧ stateComplexity (L i) = n i) ∧
              stateComplexity (f L) = g n :=
  Iff.rfl

/-- Lift a language over `α` into `Option α` via `some` (avoiding the fresh marker `none`). -/
def liftLanguage {α : Type} (L : Language α) : Language (Option α) :=
  {w | ∃ u ∈ L, w = u.map some}

theorem mem_liftLanguage_iff {α : Type} {L : Language α} {w : List (Option α)} :
    w ∈ liftLanguage L ↔ ∃ u ∈ L, w = u.map some :=
  Iff.rfl

/-- Marked concatenation `L₁ ♯ L₂ ♯ ⋯ ♯ Lᵣ` of a nonempty list of languages, using `none` in
`Option α` as the fresh marker symbol `♯`. -/
def markedConcat {α : Type} : List (Language α) → Language (Option α)
  | [] => 0
  | [L] => liftLanguage L
  | L :: Ls => liftLanguage L * ({[none]} : Language (Option α)) * markedConcat Ls

@[simp]
theorem markedConcat_nil {α : Type} : markedConcat ([] : List (Language α)) = 0 := by
  rfl

@[simp]
theorem markedConcat_singleton {α : Type} (L : Language α) :
    markedConcat [L] = liftLanguage L := by
  rfl

theorem markedConcat_cons_cons {α : Type} (L₁ L₂ : Language α) (Ls : List (Language α)) :
    markedConcat (L₁ :: L₂ :: Ls) =
      liftLanguage L₁ * ({[none]} : Language (Option α)) * markedConcat (L₂ :: Ls) := by
  rfl

/-- A `(∩, ♯)`-composition over `numVars ≥ 2` language variables: an expression
`β₁ ♯ β₂ ♯ ⋯ ♯ βᵣ` (`r ≥ 2`) where each `βⱼ` is a nonempty intersection of distinct language
variables from `{L₀, …, L_{numVars - 1}}`. -/
@[ext]
structure CapSharpComp where
  /-- Number of language variables (`n ≥ 2`). -/
  numVars : ℕ
  /-- At least two language variables (`n ≥ 2`). -/
  two_le_numVars : 2 ≤ numVars
  /-- Factors `β₁, …, βᵣ`, each given by a nonempty nodup list of variable indices `< numVars`. -/
  terms : List (List ℕ)
  /-- At least two marked-concatenation factors (`r ≥ 2`). -/
  two_le_terms : 2 ≤ terms.length
  /-- Every factor `βⱼ` is nonempty (`1 ≤ tⱼ`). -/
  terms_nonempty : ∀ t ∈ terms, t ≠ []
  /-- Variable indices within each factor `βⱼ` are pairwise distinct. -/
  terms_nodup : ∀ t ∈ terms, t.Nodup
  /-- Every variable index in every factor is `< numVars`. -/
  terms_lt : ∀ t ∈ terms, ∀ k ∈ t, k < numVars

/-- Evaluate an intersection factor `t` on a tuple of languages `L`. -/
def evalInterTerm {α : Type} {n : ℕ} (L : Fin n → Language α) (t : List ℕ) : Language α :=
  {w | ∀ k ∈ t, ∀ hk : k < n, w ∈ L ⟨k, hk⟩}

theorem mem_evalInterTerm_iff {α : Type} {n : ℕ} {L : Fin n → Language α}
    {t : List ℕ} {w : List α} :
    w ∈ evalInterTerm L t ↔ ∀ k ∈ t, ∀ hk : k < n, w ∈ L ⟨k, hk⟩ :=
  Iff.rfl

/-- Evaluate a `(∩, ♯)`-composition `C` as a `C.numVars`-ary language operation outputting a
language over `Option α` (where `none` is the fresh marker `♯`). -/
def CapSharpComp.eval {α : Type} (C : CapSharpComp)
    (L : Fin C.numVars → Language α) : Language (Option α) :=
  markedConcat (C.terms.map (evalInterTerm L))

theorem CapSharpComp.eval_eq {α : Type} (C : CapSharpComp)
    (L : Fin C.numVars → Language α) :
    C.eval L = markedConcat (C.terms.map (evalInterTerm L)) := by
  rfl

/-- A multivariate polynomial with positive integer coefficients over `numVars` variables,
represented by a nonempty list of monomials `(coeff, exps)` with `coeff ≥ 1` and
`exps.length = numVars`. -/
@[ext]
structure PosIntPoly where
  /-- Number of variables. -/
  numVars : ℕ
  /-- Nonempty list of `(coeff, exps)` monomials. -/
  monomials : List (ℕ × List ℕ)
  /-- The polynomial has at least one term (hence is nonzero with positive coefficients). -/
  monomials_nonempty : monomials ≠ []
  /-- Every coefficient is a positive integer (`≥ 1`). -/
  coeff_pos : ∀ m ∈ monomials, 1 ≤ m.1
  /-- Every exponent vector has length `numVars`. -/
  exps_len : ∀ m ∈ monomials, m.2.length = numVars

/-- Evaluate a single monomial `(c, exps)` on an assignment `x : Fin n → ℕ`. -/
def evalMonomial {n : ℕ} (m : ℕ × List ℕ) (x : Fin n → ℕ) : ℕ :=
  m.1 * ∏ i : Fin n, (x i) ^ (m.2.getD i.1 0)

theorem evalMonomial_eq {n : ℕ} (m : ℕ × List ℕ) (x : Fin n → ℕ) :
    evalMonomial m x = m.1 * ∏ i : Fin n, (x i) ^ (m.2.getD i.1 0) := by
  rfl

/-- Evaluate a `PosIntPoly` at `x : Fin P.numVars → ℕ`. -/
def PosIntPoly.eval (P : PosIntPoly) (x : Fin P.numVars → ℕ) : ℕ :=
  (P.monomials.map (fun m => evalMonomial m x)).sum

theorem PosIntPoly.eval_eq (P : PosIntPoly) (x : Fin P.numVars → ℕ) :
    P.eval x = (P.monomials.map (fun m => evalMonomial m x)).sum := by
  rfl

/-- Convert a `PosIntPoly` into Mathlib's `MvPolynomial (Fin P.numVars) ℕ`. -/
noncomputable def PosIntPoly.toMvPolynomial (P : PosIntPoly) : MvPolynomial (Fin P.numVars) ℕ :=
  (P.monomials.map fun m =>
    MvPolynomial.C m.1 * ∏ i : Fin P.numVars, (MvPolynomial.X i) ^ (m.2.getD i.1 0)).sum

theorem PosIntPoly.eval_eq_mvPolynomial_eval (P : PosIntPoly) (x : Fin P.numVars → ℕ) :
    P.eval x = MvPolynomial.eval x P.toMvPolynomial := by
  unfold PosIntPoly.eval PosIntPoly.toMvPolynomial evalMonomial
  induction P.monomials with
  | nil => simp
  | cons m ms ih =>
    simp only [List.map_cons, List.sum_cons, map_add, map_mul, MvPolynomial.eval_C, map_prod,
      map_pow, MvPolynomial.eval_X, ih]

/-- Evaluate `P` at an assignment indexed by `Fin n` given `P.numVars = n`. -/
def PosIntPoly.evalCast (P : PosIntPoly) {n : ℕ} (h : P.numVars = n) (x : Fin n → ℕ) : ℕ :=
  P.eval (fun i => x ⟨i.1, h ▸ i.2⟩)

theorem PosIntPoly.evalCast_eq (P : PosIntPoly) {n : ℕ} (h : P.numVars = n) (x : Fin n → ℕ) :
    P.evalCast h x = P.eval (fun i => x ⟨i.1, h ▸ i.2⟩) := by
  rfl

/-! ### `Primcodable` Instances for `CapSharpComp` and `PosIntPoly` -/

/-- Validity predicate for raw `(numVars, terms)` encodings of `CapSharpComp`. -/
@[expose]
def IsValidCapSharpRaw (p : ℕ × List (List ℕ)) : Prop :=
  2 ≤ p.1 ∧ 2 ≤ p.2.length ∧ ∀ t ∈ p.2, t ≠ [] ∧ t.Nodup ∧ ∀ k ∈ t, k < p.1

instance instDecidablePredIsValidCapSharpRaw : DecidablePred IsValidCapSharpRaw := fun p => by
  unfold IsValidCapSharpRaw
  infer_instance

theorem primrecPred_isValidCapSharpRaw : PrimrecPred IsValidCapSharpRaw := by
  have h1 : PrimrecPred fun p : ℕ × List (List ℕ) => 2 ≤ p.1 :=
    Primrec.nat_le.comp (Primrec.const 2) Primrec.fst
  have h2 : PrimrecPred fun p : ℕ × List (List ℕ) => 2 ≤ p.2.length :=
    Primrec.nat_le.comp (Primrec.const 2) (Primrec.list_length.comp Primrec.snd)
  have hnd : PrimrecPred (List.Nodup : List ℕ → Prop) := by
    have hinner : PrimrecRel (fun (j : ℕ) (li : List ℕ × ℕ) =>
        li.2 = j ∨ li.1[li.2]? ≠ li.1[j]?) :=
      (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).or
        (Primrec.eq.comp
          (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.snd)
            (Primrec.snd.comp Primrec.snd))
          (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)).not
    have hj0 : PrimrecRel (fun (n : ℕ) (li : List ℕ × ℕ) =>
        ∀ j < n, li.2 = j ∨ li.1[li.2]? ≠ li.1[j]?) :=
      ((PrimrecRel.forall_mem_list hinner).comp
        (Primrec.list_range.comp Primrec.fst) Primrec.snd).of_eq fun _ => by simp
    have hj : PrimrecRel (fun (i : ℕ) (l : List ℕ) =>
        ∀ j < l.length, i = j ∨ l[i]? ≠ l[j]?) :=
      hj0.comp (Primrec.list_length.comp Primrec.snd) (Primrec.pair Primrec.snd Primrec.fst)
    have hall0 : PrimrecRel (fun (n : ℕ) (l : List ℕ) =>
        ∀ i < n, ∀ j < l.length, i = j ∨ l[i]? ≠ l[j]?) :=
      ((PrimrecRel.forall_mem_list hj).comp
        (Primrec.list_range.comp Primrec.fst) Primrec.snd).of_eq fun _ => by simp
    have hall : PrimrecPred fun l : List ℕ =>
        ∀ i < l.length, ∀ j < l.length, i = j ∨ l[i]? ≠ l[j]? :=
      hall0.comp Primrec.list_length Primrec.id
    refine hall.of_eq fun l => ?_
    rw [List.nodup_iff_injective_getElem]
    constructor
    · intro h i j hij
      rcases h i.1 i.2 j.1 j.2 with heq | hne
      · exact Fin.ext heq
      · exact absurd (by simp [hij]) hne
    · intro h i hi j hj
      by_cases hij : i = j
      · exact Or.inl hij
      · right
        intro heq
        simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
          Option.some.injEq] at heq
        exact hij (congrArg Fin.val (h (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq))
  have hterm : PrimrecRel fun (t : List ℕ) (n : ℕ) =>
      t ≠ [] ∧ t.Nodup ∧ ∀ k ∈ t, k < n := by
    have hne : PrimrecRel fun (t : List ℕ) (_ : ℕ) => t ≠ [] :=
      (Primrec.eq.comp Primrec.fst (Primrec.const ([] : List ℕ))).not
    have hnd' : PrimrecRel fun (t : List ℕ) (_ : ℕ) => t.Nodup :=
      hnd.comp Primrec.fst
    have hlt : PrimrecRel fun (t : List ℕ) (n : ℕ) => ∀ k ∈ t, k < n :=
      PrimrecRel.forall_mem_list Primrec.nat_lt
    exact hne.and (hnd'.and hlt)
  have h3 : PrimrecPred fun p : ℕ × List (List ℕ) =>
      ∀ t ∈ p.2, t ≠ [] ∧ t.Nodup ∧ ∀ k ∈ t, k < p.1 :=
    (PrimrecRel.forall_mem_list hterm).comp Primrec.snd Primrec.fst
  exact h1.and (h2.and h3)

/-- Equivalence between `CapSharpComp` and its valid raw encoding subtype. -/
def capSharpEquivSubtype : CapSharpComp ≃ {p : ℕ × List (List ℕ) // IsValidCapSharpRaw p} where
  toFun C := ⟨(C.numVars, C.terms),
    ⟨C.two_le_numVars, C.two_le_terms, fun t ht =>
      ⟨C.terms_nonempty t ht, C.terms_nodup t ht, C.terms_lt t ht⟩⟩⟩
  invFun p :=
    { numVars := p.1.1
      two_le_numVars := p.2.1
      terms := p.1.2
      two_le_terms := p.2.2.1
      terms_nonempty := fun t ht => (p.2.2.2 t ht).1
      terms_nodup := fun t ht => (p.2.2.2 t ht).2.1
      terms_lt := fun t ht => (p.2.2.2 t ht).2.2 }
  left_inv C := by cases C; rfl
  right_inv p := by rcases p with ⟨⟨n, ts⟩, h⟩; rfl

instance instPrimcodableCapSharpRawSubtype :
    Primcodable {p : ℕ × List (List ℕ) // IsValidCapSharpRaw p} :=
  Primcodable.subtype primrecPred_isValidCapSharpRaw

instance instPrimcodableCapSharpComp : Primcodable CapSharpComp :=
  Primcodable.ofEquiv _ capSharpEquivSubtype

theorem primrec_capSharpComp_numVars : Primrec CapSharpComp.numVars :=
  (Primrec.fst.comp (Primrec.subtype_val.comp
    (Primrec.of_equiv (e := capSharpEquivSubtype)))).of_eq fun _ => rfl

/-- Validity predicate for raw `(numVars, monomials)` encodings of `PosIntPoly`. -/
@[expose]
def IsValidPosIntPolyRaw (p : ℕ × List (ℕ × List ℕ)) : Prop :=
  p.2 ≠ [] ∧ ∀ m ∈ p.2, 1 ≤ m.1 ∧ m.2.length = p.1

instance instDecidablePredIsValidPosIntPolyRaw : DecidablePred IsValidPosIntPolyRaw := fun p => by
  unfold IsValidPosIntPolyRaw
  infer_instance

theorem primrecPred_isValidPosIntPolyRaw : PrimrecPred IsValidPosIntPolyRaw := by
  have h1 : PrimrecPred fun p : ℕ × List (ℕ × List ℕ) => p.2 ≠ [] :=
    (Primrec.eq.comp Primrec.snd (Primrec.const ([] : List (ℕ × List ℕ)))).not
  have hmon : PrimrecRel fun (m : ℕ × List ℕ) (n : ℕ) => 1 ≤ m.1 ∧ m.2.length = n :=
    (Primrec.nat_le.comp (Primrec.const 1) (Primrec.fst.comp Primrec.fst)).and
      (Primrec.eq.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
  have h2 : PrimrecPred fun p : ℕ × List (ℕ × List ℕ) =>
      ∀ m ∈ p.2, 1 ≤ m.1 ∧ m.2.length = p.1 :=
    (PrimrecRel.forall_mem_list hmon).comp Primrec.snd Primrec.fst
  exact h1.and h2

/-- Equivalence between `PosIntPoly` and its valid raw encoding subtype. -/
def posIntPolyEquivSubtype :
    PosIntPoly ≃ {p : ℕ × List (ℕ × List ℕ) // IsValidPosIntPolyRaw p} where
  toFun P := ⟨(P.numVars, P.monomials),
    ⟨P.monomials_nonempty, fun m hm => ⟨P.coeff_pos m hm, P.exps_len m hm⟩⟩⟩
  invFun p :=
    { numVars := p.1.1
      monomials := p.1.2
      monomials_nonempty := p.2.1
      coeff_pos := fun m hm => (p.2.2 m hm).1
      exps_len := fun m hm => (p.2.2 m hm).2 }
  left_inv P := by cases P; rfl
  right_inv p := by rcases p with ⟨⟨n, ms⟩, h⟩; rfl

instance instPrimcodablePosIntPolyRawSubtype :
    Primcodable {p : ℕ × List (ℕ × List ℕ) // IsValidPosIntPolyRaw p} :=
  Primcodable.subtype primrecPred_isValidPosIntPolyRaw

instance instPrimcodablePosIntPoly : Primcodable PosIntPoly :=
  Primcodable.ofEquiv _ posIntPolyEquivSubtype

theorem primrec_posIntPoly_numVars : Primrec PosIntPoly.numVars :=
  (Primrec.fst.comp (Primrec.subtype_val.comp
    (Primrec.of_equiv (e := posIntPolyEquivSubtype)))).of_eq fun _ => rfl

/-- Construct a `CapSharpComp` via `Primrec` from a valid raw `(numVars, terms)` pair. -/
theorem primrec_mk_capSharpComp {α : Type*} [Primcodable α]
    {f : α → CapSharpComp}
    (hf : Primrec fun a => ((f a).numVars, (f a).terms)) : Primrec f := by
  have hsub : Primrec fun a => capSharpEquivSubtype (f a) :=
    Primrec.subtype_mk hf
  exact (Primrec.of_equiv_symm.comp hsub).of_eq fun a => capSharpEquivSubtype.symm_apply_apply _

/-- Construct a `PosIntPoly` via `Primrec` from a valid raw `(numVars, monomials)` pair. -/
theorem primrec_mk_posIntPoly {α : Type*} [Primcodable α]
    {f : α → PosIntPoly}
    (hf : Primrec fun a => ((f a).numVars, (f a).monomials)) : Primrec f := by
  have hsub : Primrec fun a => posIntPolyEquivSubtype (f a) :=
    Primrec.subtype_mk hf
  exact (Primrec.of_equiv_symm.comp hsub).of_eq fun a => posIntPolyEquivSubtype.symm_apply_apply _

end Papers.arxiv_2301_03708
