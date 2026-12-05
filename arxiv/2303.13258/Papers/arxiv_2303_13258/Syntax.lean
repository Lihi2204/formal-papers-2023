module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sebastián Urciuoli, "A Formal Proof of the Strong Normalization Theorem for System T in Agda",
arXiv:2303.13258 (EPTCS 376, 2023, pp. 81-99, DOI: 10.4204/EPTCS.376.8),
https://arxiv.org/abs/2303.13258. Original paper copyright (c) 2023 Sebastián Urciuoli, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2303_13258/README.md. -/

public import Mathlib.Basic.Nontrivial.Defs
public import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Set

/-!
# First-Order Abstract Syntax and Stoughton Multiple Substitutions

This module formalizes the parameterized first-order abstract syntax (FOAS) of lambda terms with
constants, inductive free and fresh variable relations, and Stoughton's capture-avoiding multiple
substitutions with canonical fresh-variable selection.

Variables are represented by natural numbers `ℕ`, and constants range over an arbitrary type `C`.
During substitution into an abstraction `lam x M`, the bound variable is deterministically renamed
to the least natural number fresh for the restriction `(σ, lam x M)`, yielding a primitive
recursive, capture-avoiding substitution operation whose composition law holds up to strict
equality.

## Main declarations

- `Papers.arxiv_2303_13258.Term`, `Papers.arxiv_2303_13258.PureTerm`: lambda terms
  parameterized by a constant type `C`, and pure lambda terms `Term Empty`.
- `Papers.arxiv_2303_13258.Term.size`, `Papers.arxiv_2303_13258.Term.fv`: structural term
  size and computable free-variable list.
- `Papers.arxiv_2303_13258.Free`, `Papers.arxiv_2303_13258.Fresh`: inductive free and fresh
  variable relations, together with their equivalence to membership in `Term.fv` and mutual
  negation.
- `Papers.arxiv_2303_13258.Subst`, `Papers.arxiv_2303_13258.Subst.iota`,
  `Papers.arxiv_2303_13258.Subst.update`: multiple substitutions, the identity substitution, and
  pointwise update.
- `Papers.arxiv_2303_13258.FreshRestr`: freshness on substitution-term restrictions.
- `Papers.arxiv_2303_13258.firstNotIn`, `Papers.arxiv_2303_13258.chooseFresh`,
  `Papers.arxiv_2303_13258.freshRestr_chooseFresh`: computable least-fresh-variable selector on
  lists and restrictions, and its soundness theorem.
- `Papers.arxiv_2303_13258.Term.subst`, `Papers.arxiv_2303_13258.Term.subst1`:
  capture-avoiding multiple and unary substitution actions.
- `Papers.arxiv_2303_13258.fresh_subst_iff`, `Papers.arxiv_2303_13258.free_subst_iff`,
  `Papers.arxiv_2303_13258.subst_eq_of_agree`, `Papers.arxiv_2303_13258.subst_comp`,
  `Papers.arxiv_2303_13258.subst_iota_subst`, `Papers.arxiv_2303_13258.subst_iota_idem`,
  `Papers.arxiv_2303_13258.size_subst_of_var`, `Papers.arxiv_2303_13258.size_subst1_var`:
  structural laws for substitution, exact composition, and variable-renaming size invariance.
- `Papers.arxiv_2303_13258.subst_lam_id_example`,
  `Papers.arxiv_2303_13258.subst_ordering_example`: concrete bound-variable ordering examples.

## Source correspondence

- `main.tex` (`arXiv:2303.13258`, EPTCS 376, 2023):
  -  (lines 207–253): `Term`, `PureTerm`, `Free`, `Fresh`.
  - : `Term`.
  - : `PureTerm`.
  -  (lines 254–347): `Subst`, `Subst.iota`, `Subst.update`,
    `FreshRestr`, `firstNotIn`, `chooseFresh`, `freshRestr_chooseFresh`, `Term.subst`,
    `Term.subst1`, `subst_lam_id_example`, `subst_ordering_example`.
  - : `Subst.update`.
  - : `FreshRestr`.
  - : `freshRestr_chooseFresh`.
  - : `Term.subst`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_13258

universe u

/-! ### First-Order Lambda Terms with Constants -/

/-- Lambda terms in first-order abstract syntax with natural-number variable names and constants in
an arbitrary type `C`. -/
inductive Term (C : Type u) : Type u where
  /-- Constant symbol. -/
  | k : C → Term C
  /-- Variable name. -/
  | v : ℕ → Term C
  /-- Lambda abstraction binding a variable name in a body term. -/
  | lam : ℕ → Term C → Term C
  /-- Term application. -/
  | app : Term C → Term C → Term C
  deriving Repr, DecidableEq

/-- Default inhabitant of `Term C`, given by the variable `v 0`. -/
instance instInhabitedTerm {C : Type u} : Inhabited (Term C) :=
  ⟨.v 0⟩

/-- `Term C` is always nontrivial since distinct variable names yield distinct terms. -/
instance instNontrivialTerm {C : Type u} : Nontrivial (Term C) :=
  ⟨⟨.v 0, .v 1, by simp⟩⟩

/-- Pure lambda terms, obtained by instantiating constants with the empty type `Empty`. -/
abbrev PureTerm : Type := Term Empty

/-- Structural size of a lambda term, counting every constructor occurrence as `1`. -/
def Term.size {C : Type u} : Term C → ℕ
  | .k _ => 1
  | .v _ => 1
  | .lam _ M => M.size + 1
  | .app M N => M.size + N.size + 1

@[simp, grind =]
theorem Term.size_k {C : Type u} (c : C) : (Term.k c).size = 1 := rfl

@[simp, grind =]
theorem Term.size_v {C : Type u} (x : ℕ) : (Term.v x : Term C).size = 1 := rfl

@[simp, grind =]
theorem Term.size_lam {C : Type u} (x : ℕ) (M : Term C) : (Term.lam x M).size = M.size + 1 := rfl

@[simp, grind =]
theorem Term.size_app {C : Type u} (M N : Term C) : (Term.app M N).size = M.size + N.size + 1 := rfl

/-- Every lambda term has strictly positive structural size. -/
theorem Term.size_pos {C : Type u} (M : Term C) : 0 < M.size := by
  cases M <;> simp [Term.size]

/-- Computable list of free variable names occurring in a lambda term (possibly with duplicates). -/
def Term.fv {C : Type u} : Term C → List ℕ
  | .k _ => []
  | .v x => [x]
  | .app M N => M.fv ++ N.fv
  | .lam x M => M.fv.filter (fun y ↦ y != x)

@[simp, grind =]
theorem Term.fv_k {C : Type u} (c : C) : (Term.k c).fv = [] := rfl

@[simp, grind =]
theorem Term.fv_v {C : Type u} (x : ℕ) : (Term.v x : Term C).fv = [x] := rfl

@[simp, grind =]
theorem Term.fv_app {C : Type u} (M N : Term C) : (Term.app M N).fv = M.fv ++ N.fv := rfl

@[simp, grind =]
theorem Term.fv_lam {C : Type u} (x : ℕ) (M : Term C) :
    (Term.lam x M).fv = M.fv.filter (fun y ↦ y != x) := rfl

/-! ### Free and Fresh Variable Relations -/

/-- `Free x M` holds when the variable name `x` occurs free in the lambda term `M`. -/
inductive Free {C : Type u} : ℕ → Term C → Prop where
  /-- A variable occurs free in itself. -/
  | v (x : ℕ) : Free x (.v x)
  /-- A variable free in the function part is free in the application. -/
  | appL {x : ℕ} {M N : Term C} : Free x M → Free x (.app M N)
  /-- A variable free in the argument part is free in the application. -/
  | appR {x : ℕ} {M N : Term C} : Free x N → Free x (.app M N)
  /-- A variable distinct from the binder and free in the body is free in the abstraction. -/
  | lam {x y : ℕ} {M : Term C} : x ≠ y → Free x M → Free x (.lam y M)

/-- `Fresh x M` holds when the variable name `x` has no free occurrence in the lambda term `M`. -/
inductive Fresh {C : Type u} : ℕ → Term C → Prop where
  /-- Every variable is fresh in a constant. -/
  | k (x : ℕ) (c : C) : Fresh x (.k c)
  /-- A variable is fresh in any distinct variable. -/
  | v {x y : ℕ} : x ≠ y → Fresh x (.v y)
  /-- A variable fresh in both subterms is fresh in their application. -/
  | app {x : ℕ} {M N : Term C} : Fresh x M → Fresh x N → Fresh x (.app M N)
  /-- A bound variable is fresh in an abstraction that binds it. -/
  | lamEq (x : ℕ) (M : Term C) : Fresh x (.lam x M)
  /-- A variable distinct from the binder and fresh in the body is fresh in the abstraction. -/
  | lamNe {x y : ℕ} {M : Term C} : x ≠ y → Fresh x M → Fresh x (.lam y M)

@[simp, grind =]
theorem free_k_iff {C : Type u} {x : ℕ} {c : C} : Free x (.k c) ↔ False :=
  ⟨fun h ↦ (by cases h), False.elim⟩

@[simp, grind =]
theorem free_v_iff {C : Type u} {x y : ℕ} : Free x (.v y : Term C) ↔ x = y :=
  ⟨fun h ↦ (by cases h; rfl), fun h ↦ h ▸ Free.v x⟩

@[simp, grind =]
theorem free_app_iff {C : Type u} {x : ℕ} {M N : Term C} :
    Free x (.app M N) ↔ Free x M ∨ Free x N := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim Free.appL Free.appR⟩
  cases h with
  | appL hM => exact Or.inl hM
  | appR hN => exact Or.inr hN

@[simp, grind =]
theorem free_lam_iff {C : Type u} {x y : ℕ} {M : Term C} :
    Free x (.lam y M) ↔ x ≠ y ∧ Free x M := by
  refine ⟨fun h ↦ ?_, fun ⟨hne, hM⟩ ↦ Free.lam hne hM⟩
  cases h with
  | lam hne hM => exact ⟨hne, hM⟩

@[simp, grind =]
theorem fresh_k_iff {C : Type u} {x : ℕ} {c : C} : Fresh x (.k c) ↔ True :=
  ⟨fun _ ↦ trivial, fun _ ↦ Fresh.k x c⟩

@[simp, grind =]
theorem fresh_v_iff {C : Type u} {x y : ℕ} : Fresh x (.v y : Term C) ↔ x ≠ y := by
  refine ⟨fun h ↦ ?_, Fresh.v⟩
  cases h with
  | v hne => exact hne

@[simp, grind =]
theorem fresh_app_iff {C : Type u} {x : ℕ} {M N : Term C} :
    Fresh x (.app M N) ↔ Fresh x M ∧ Fresh x N := by
  refine ⟨fun h ↦ ?_, fun ⟨hM, hN⟩ ↦ Fresh.app hM hN⟩
  cases h with
  | app hM hN => exact ⟨hM, hN⟩

@[simp, grind =]
theorem fresh_lam_iff {C : Type u} {x y : ℕ} {M : Term C} :
    Fresh x (.lam y M) ↔ x = y ∨ Fresh x M := by
  constructor
  · intro h
    cases h with
    | lamEq => exact Or.inl rfl
    | lamNe _ hM => exact Or.inr hM
  · rintro (rfl | hM)
    · exact Fresh.lamEq x M
    · by_cases hxy : x = y
      · subst hxy
        exact Fresh.lamEq x M
      · exact Fresh.lamNe hxy hM

/-- Membership in the computed list `M.fv` is equivalent to the inductive predicate `Free`. -/
theorem mem_fv_iff_free {C : Type u} {x : ℕ} {M : Term C} : x ∈ M.fv ↔ Free x M := by
  induction M with
  | k c => simp
  | v y => simp
  | app M N ihM ihN => simp [ihM, ihN]
  | lam y M ih =>
    simp [ih, and_comm]

/-- Non-membership in the computed list `M.fv` is equivalent to the inductive predicate `Fresh`. -/
theorem not_mem_fv_iff_fresh {C : Type u} {x : ℕ} {M : Term C} : x ∉ M.fv ↔ Fresh x M := by
  induction M with
  | k c => simp
  | v y => simp
  | app M N ihM ihN =>
    simp [ihM, ihN]
  | lam y M ih =>
    simp only [Term.fv_lam, List.mem_filter, bne_iff_ne, ne_eq, not_and, not_not, fresh_lam_iff]
    constructor
    · intro h
      by_cases hxy : x = y
      · exact Or.inl hxy
      · exact Or.inr (ih.mp fun hx ↦ hxy (h hx))
    · rintro (rfl | hM) hx
      · rfl
      · exact False.elim ((ih.mpr hM) hx)

/-- `Free x M` holds if and only if `x` is not fresh in `M`. -/
theorem free_iff_not_fresh {C : Type u} {x : ℕ} {M : Term C} : Free x M ↔ ¬ Fresh x M := by
  rw [← mem_fv_iff_free, ← not_mem_fv_iff_fresh, not_not]

/-- `Fresh x M` holds if and only if `x` is not free in `M`. -/
theorem fresh_iff_not_free {C : Type u} {x : ℕ} {M : Term C} : Fresh x M ↔ ¬ Free x M := by
  rw [← not_mem_fv_iff_fresh, ← mem_fv_iff_free]

/-! ### Multiple Substitutions, Update, Restrictions, and Fresh Choice -/

/-- A multiple substitution maps every variable name to a lambda term. -/
abbrev Subst (C : Type u) : Type u := ℕ → Term C

/-- The identity substitution mapping every variable `x` to `.v x`. -/
def Subst.iota {C : Type u} : Subst C := Term.v

/-- Definitional expansion of `Subst.iota`. -/
theorem Subst.iota_def {C : Type u} : (Subst.iota : Subst C) = Term.v := rfl

@[simp, grind =]
theorem Subst.iota_apply {C : Type u} (x : ℕ) : (Subst.iota : Subst C) x = .v x := rfl

/-- Pointwise update of a substitution `σ` at variable `x` with term `M`. -/
def Subst.update {C : Type u} (σ : Subst C) (x : ℕ) (M : Term C) : Subst C :=
  fun y ↦ if x = y then M else σ y

/-- Definitional expansion of `Subst.update`. -/
theorem Subst.update_def {C : Type u} (σ : Subst C) (x : ℕ) (M : Term C) :
    Subst.update σ x M = fun y ↦ if x = y then M else σ y := rfl

/-- Pointwise application of `Subst.update σ x M`. -/
theorem Subst.update_apply {C : Type u} (σ : Subst C) (x : ℕ) (M : Term C) (y : ℕ) :
    Subst.update σ x M y = if x = y then M else σ y := rfl

@[simp, grind =]
theorem Subst.update_self {C : Type u} (σ : Subst C) (x : ℕ) (M : Term C) :
    Subst.update σ x M x = M := by
  simp [Subst.update]

@[simp, grind =]
theorem Subst.update_of_ne {C : Type u} (σ : Subst C) {x y : ℕ} (h : x ≠ y) (M : Term C) :
    Subst.update σ x M y = σ y := by
  simp [Subst.update, h]

@[simp, grind =]
theorem Subst.update_update_self {C : Type u} (σ : Subst C) (x : ℕ) (M N : Term C) :
    Subst.update (Subst.update σ x M) x N = Subst.update σ x N := by
  funext y
  by_cases h : x = y <;> simp [Subst.update, h]

/-- Updates at distinct variable names commute. -/
theorem Subst.update_comm {C : Type u} (σ : Subst C) {x y : ℕ} (h : x ≠ y) (M N : Term C) :
    Subst.update (Subst.update σ x M) y N = Subst.update (Subst.update σ y N) x M := by
  funext z
  by_cases hxz : x = z
  · subst hxz
    simp [Subst.update, h.symm]
  · by_cases hyz : y = z
    · subst hyz
      simp [Subst.update, h]
    · simp [Subst.update, hxz, hyz]

/-- `FreshRestr x σ M` states that `x` is fresh in the restriction `(σ, M)`, i.e. fresh in `σ y`
for every variable `y` free in `M`. -/
def FreshRestr {C : Type u} (x : ℕ) (σ : Subst C) (M : Term C) : Prop :=
  ∀ y, Free y M → Fresh x (σ y)

/-- Definitional expansion of `FreshRestr`. -/
theorem freshRestr_def {C : Type u} (x : ℕ) (σ : Subst C) (M : Term C) :
    FreshRestr x σ M = (∀ y, Free y M → Fresh x (σ y)) :=
  rfl

@[simp, grind =]
theorem freshRestr_iff {C : Type u} {x : ℕ} {σ : Subst C} {M : Term C} :
    FreshRestr x σ M ↔ ∀ y, Free y M → Fresh x (σ y) :=
  Iff.rfl

end Papers.arxiv_2303_13258
end

public section

namespace Papers.arxiv_2303_13258

/-- Bounded search helper returning the least natural number `≥ k` not in `l` within `fuel`
steps. -/
private def firstNotInGo (l : List ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | fuel + 1, k => if k ∈ l then firstNotInGo l fuel (k + 1) else k

/-- Returns the least natural number not occurring in the list `l`. -/
def firstNotIn (l : List ℕ) : ℕ :=
  firstNotInGo l (l.length + 1) 0

end Papers.arxiv_2303_13258
end

@[expose] public section

namespace Papers.arxiv_2303_13258

universe u

private theorem mem_of_le_of_lt_firstNotInGo (l : List ℕ) :
    ∀ fuel k m, k ≤ m → m < firstNotInGo l fuel k → m ∈ l
  | 0, k, m, hkm, hlt => by
    simp only [firstNotInGo] at hlt
    omega
  | fuel + 1, k, m, hkm, hlt => by
    unfold firstNotInGo at hlt
    by_cases hk : k ∈ l
    · simp only [hk, ↓reduceIte] at hlt
      by_cases hEq : m = k
      · rwa [hEq]
      · exact mem_of_le_of_lt_firstNotInGo l fuel (k + 1) m (by omega) hlt
    · simp only [hk, ↓reduceIte] at hlt
      omega

private theorem firstNotInGo_lt_or_not_mem (l : List ℕ) :
    ∀ fuel k, (firstNotInGo l fuel k = k + fuel ∧ ∀ m, k ≤ m → m < k + fuel → m ∈ l) ∨
      firstNotInGo l fuel k ∉ l
  | 0, k => Or.inl ⟨by simp [firstNotInGo], fun m hkm hlt ↦ by omega⟩
  | fuel + 1, k => by
    unfold firstNotInGo
    by_cases hk : k ∈ l
    · simp only [hk, ↓reduceIte]
      rcases firstNotInGo_lt_or_not_mem l fuel (k + 1) with ⟨heq, hall⟩ | hnot
      · refine Or.inl ⟨by omega, fun m hkm hlt ↦ ?_⟩
        by_cases hEq : m = k
        · rwa [hEq]
        · exact hall m (by omega) (by omega)
      · exact Or.inr hnot
    · simp only [hk, ↓reduceIte]
      exact Or.inr id

private theorem exists_not_mem_ge_of_length (k : ℕ) (l : List ℕ) :
    ∃ m, k ≤ m ∧ m ≤ k + l.length ∧ m ∉ l := by
  match l with
  | [] => exact ⟨k, Nat.le_refl k, Nat.le_refl k, List.not_mem_nil⟩
  | a :: t =>
    by_cases hk : k ∈ a :: t
    · rcases List.mem_iff_append.mp hk with ⟨l₁, l₂, heq⟩
      have hlen : (l₁ ++ l₂).length = t.length := by
        have hlen' : (a :: t).length = (l₁ ++ k :: l₂).length := congrArg List.length heq
        simp only [List.length_cons, List.length_append] at hlen' ⊢
        omega
      rcases exists_not_mem_ge_of_length (k + 1) (l₁ ++ l₂) with ⟨m, hkm, hmlen, hmnot⟩
      refine ⟨m, by omega, by simp only [List.length_cons]; omega, ?_⟩
      intro hmem
      rw [heq] at hmem
      simp only [List.mem_append, List.mem_cons] at hmem
      rcases hmem with hl₁ | rfl | hl₂
      · exact hmnot (List.mem_append_left l₂ hl₁)
      · omega
      · exact hmnot (List.mem_append_right l₁ hl₂)
    · exact ⟨k, Nat.le_refl k, Nat.le_add_right k (a :: t).length, hk⟩
termination_by l.length
decreasing_by
  simp only [List.length_cons]
  omega

@[simp, grind =]
theorem firstNotIn_nil : firstNotIn [] = 0 := by
  unfold firstNotIn
  rfl

/-- The natural number selected by `firstNotIn l` does not belong to `l`. -/
theorem not_mem_firstNotIn (l : List ℕ) : firstNotIn l ∉ l := by
  unfold firstNotIn
  rcases firstNotInGo_lt_or_not_mem l (l.length + 1) 0 with ⟨_, hall⟩ | hnot
  · rcases exists_not_mem_ge_of_length 0 l with ⟨m, _, hmle, hmnot⟩
    exact False.elim (hmnot (hall m (Nat.zero_le m) (by omega)))
  · exact hnot

/-- Every natural number strictly smaller than `firstNotIn l` belongs to `l`. -/
theorem mem_of_lt_firstNotIn {l : List ℕ} {m : ℕ} (hm : m < firstNotIn l) : m ∈ l := by
  unfold firstNotIn at hm
  exact mem_of_le_of_lt_firstNotInGo l (l.length + 1) 0 m (Nat.zero_le m) hm

/-- `firstNotIn` depends only on the set of elements of the list. -/
theorem firstNotIn_eq_of_mem_iff {l₁ l₂ : List ℕ} (h : ∀ n, n ∈ l₁ ↔ n ∈ l₂) :
    firstNotIn l₁ = firstNotIn l₂ := by
  apply Nat.le_antisymm
  · by_contra hlt
    have hgt : firstNotIn l₂ < firstNotIn l₁ := Nat.lt_of_not_ge hlt
    exact not_mem_firstNotIn l₂ ((h _).mp (mem_of_lt_firstNotIn hgt))
  · by_contra hlt
    have hgt : firstNotIn l₁ < firstNotIn l₂ := Nat.lt_of_not_ge hlt
    exact not_mem_firstNotIn l₁ ((h _).mpr (mem_of_lt_firstNotIn hgt))

/-- Canonical fresh-variable choice function `χ` for a restriction `(σ, M)`: selects the least
natural number not free in `σ x` for any `x` free in `M`. -/
def chooseFresh {C : Type u} (σ : Subst C) (M : Term C) : ℕ :=
  firstNotIn (M.fv.flatMap (fun x ↦ (σ x).fv))

/-- Definitional expansion of `chooseFresh`. -/
theorem chooseFresh_def {C : Type u} (σ : Subst C) (M : Term C) :
    chooseFresh σ M = firstNotIn (M.fv.flatMap (fun x ↦ (σ x).fv)) :=
  rfl

/-- Membership in the flattened free-variable list of a restriction `(σ, M)` characterizes the
variables free in `σ x` for some `x` free in `M`. -/
theorem mem_flatMap_fv_iff {C : Type u} {σ : Subst C} {M : Term C} {n : ℕ} :
    n ∈ M.fv.flatMap (fun x ↦ (σ x).fv) ↔ ∃ x, Free x M ∧ Free n (σ x) := by
  simp only [List.mem_flatMap, mem_fv_iff_free]

/-- `chooseFresh σ M` is fresh in the restriction `(σ, M)`. -/
theorem freshRestr_chooseFresh {C : Type u} (σ : Subst C) (M : Term C) :
    FreshRestr (chooseFresh σ M) σ M := by
  intro y hy
  rw [← not_mem_fv_iff_fresh]
  intro hmem
  apply not_mem_firstNotIn (M.fv.flatMap (fun x ↦ (σ x).fv))
  rw [mem_flatMap_fv_iff]
  exact ⟨y, hy, mem_fv_iff_free.mp hmem⟩

/-- Two restrictions with the same set of free variables in their images produce the same
`chooseFresh` variable. -/
theorem chooseFresh_eq_of_free_fv_iff {C : Type u} {σ₁ σ₂ : Subst C} {M₁ M₂ : Term C}
    (h : ∀ n, (∃ x, Free x M₁ ∧ Free n (σ₁ x)) ↔ (∃ x, Free x M₂ ∧ Free n (σ₂ x))) :
    chooseFresh σ₁ M₁ = chooseFresh σ₂ M₂ := by
  apply firstNotIn_eq_of_mem_iff
  intro n
  rw [mem_flatMap_fv_iff, mem_flatMap_fv_iff]
  exact h n

/-- Choosing a fresh variable for the identity substitution yields a variable fresh in `M`. -/
theorem chooseFresh_iota_fresh {C : Type u} (M : Term C) :
    Fresh (chooseFresh Subst.iota M) M := by
  rw [fresh_iff_not_free]
  intro hfree
  have hfresh := freshRestr_chooseFresh Subst.iota M (chooseFresh Subst.iota M) hfree
  simp at hfresh

/-! ### Action of Substitution and Structural Laws -/

/-- Action of a multiple substitution `σ` on a lambda term, renaming every bound variable to the
canonically chosen fresh variable `chooseFresh σ (.lam x M)`. -/
def Term.subst {C : Type u} : Term C → Subst C → Term C
  | .k c, _ => .k c
  | .v x, σ => σ x
  | .app M N, σ => .app (M.subst σ) (N.subst σ)
  | .lam x M, σ =>
      let y := chooseFresh σ (.lam x M)
      .lam y (M.subst (Subst.update σ x (.v y)))

@[simp, grind =]
theorem Term.subst_k {C : Type u} (c : C) (σ : Subst C) : (Term.k c).subst σ = .k c := rfl

@[simp, grind =]
theorem Term.subst_v {C : Type u} (x : ℕ) (σ : Subst C) : (Term.v x).subst σ = σ x := rfl

@[simp, grind =]
theorem Term.subst_app {C : Type u} (M N : Term C) (σ : Subst C) :
    (Term.app M N).subst σ = .app (M.subst σ) (N.subst σ) := rfl

@[simp, grind =]
theorem Term.subst_lam {C : Type u} (x : ℕ) (M : Term C) (σ : Subst C) :
    (Term.lam x M).subst σ =
      .lam (chooseFresh σ (.lam x M))
        (M.subst (Subst.update σ x (.v (chooseFresh σ (.lam x M))))) := rfl

/-- Unary substitution `M [ N / x ]`, defined as the action of updating the identity substitution
at `x` with `N`. -/
def Term.subst1 {C : Type u} (M N : Term C) (x : ℕ) : Term C :=
  M.subst (Subst.update Subst.iota x N)

/-- Definitional expansion of `Term.subst1`. -/
theorem Term.subst1_def {C : Type u} (M N : Term C) (x : ℕ) :
    M.subst1 N x = M.subst (Subst.update Subst.iota x N) := rfl

/-- A variable `z` is fresh in `M.subst σ` if and only if it is fresh in the restriction `(σ, M)`.
-/
theorem fresh_subst_iff {C : Type u} {z : ℕ} {M : Term C} {σ : Subst C} :
    Fresh z (M.subst σ) ↔ FreshRestr z σ M := by
  induction M generalizing σ with
  | k c =>
    simp [FreshRestr]
  | v x =>
    simp [FreshRestr]
  | app M N ihM ihN =>
    simp only [Term.subst_app, fresh_app_iff, ihM, ihN, freshRestr_iff, free_app_iff]
    constructor
    · rintro ⟨hM, hN⟩ y (hy | hy)
      · exact hM y hy
      · exact hN y hy
    · intro h
      exact ⟨fun y hy ↦ h y (Or.inl hy), fun y hy ↦ h y (Or.inr hy)⟩
  | lam x M ih =>
    simp only [Term.subst_lam, fresh_lam_iff, ih, freshRestr_iff, free_lam_iff]
    set y := chooseFresh σ (.lam x M)
    constructor
    · rintro (rfl | hbody) w ⟨hwx, hwM⟩
      · exact freshRestr_chooseFresh σ (.lam x M) w (Free.lam hwx hwM)
      · have hfresh := hbody w hwM
        rwa [Subst.update_of_ne σ (Ne.symm hwx)] at hfresh
    · intro h
      by_cases hzy : z = y
      · exact Or.inl hzy
      · refine Or.inr fun w hwM ↦ ?_
        by_cases hxw : x = w
        · subst hxw
          simpa [Subst.update] using hzy
        · rw [Subst.update_of_ne σ hxw]
          exact h w ⟨Ne.symm hxw, hwM⟩

/-- A variable `z` is free in `M.subst σ` if and only if it is free in `σ y` for some `y` free in
`M`. -/
theorem free_subst_iff {C : Type u} {z : ℕ} {M : Term C} {σ : Subst C} :
    Free z (M.subst σ) ↔ ∃ y, Free y M ∧ Free z (σ y) := by
  rw [free_iff_not_fresh, fresh_subst_iff, freshRestr_iff]
  push Not
  simp [free_iff_not_fresh]

/-- Substitutions that agree on all free variables of `M` produce identical substituted terms. -/
theorem subst_eq_of_agree {C : Type u} {M : Term C} {σ τ : Subst C}
    (h : ∀ x, Free x M → σ x = τ x) : M.subst σ = M.subst τ := by
  induction M generalizing σ τ with
  | k c => rfl
  | v x =>
    exact h x (Free.v x)
  | app M N ihM ihN =>
    simp only [Term.subst_app]
    congr 1
    · exact ihM fun x hx ↦ h x (Free.appL hx)
    · exact ihN fun x hx ↦ h x (Free.appR hx)
  | lam x M ih =>
    have hchi : chooseFresh σ (.lam x M) = chooseFresh τ (.lam x M) := by
      apply chooseFresh_eq_of_free_fv_iff
      intro n
      constructor
      · rintro ⟨w, hw, hn⟩
        exact ⟨w, hw, h w hw ▸ hn⟩
      · rintro ⟨w, hw, hn⟩
        exact ⟨w, hw, (h w hw).symm ▸ hn⟩
    simp only [Term.subst_lam, hchi]
    congr 1
    apply ih
    intro w hw
    by_cases hxw : x = w
    · subst hxw
      simp
    · rw [Subst.update_of_ne σ hxw, Subst.update_of_ne τ hxw]
      exact h w (Free.lam (Ne.symm hxw) hw)

/-- Exact composition law for multiple substitutions: sequential substitution equals a single
substitution by the pointwise composed substitution. -/
theorem subst_comp {C : Type u} (M : Term C) (σ τ : Subst C) :
    (M.subst σ).subst τ = M.subst (fun x ↦ (σ x).subst τ) := by
  induction M generalizing σ τ with
  | k c => rfl
  | v x => rfl
  | app M N ihM ihN =>
    simp [ihM, ihN]
  | lam x M ih =>
    set y := chooseFresh σ (.lam x M)
    set z := chooseFresh τ (.lam y (M.subst (Subst.update σ x (.v y))))
    set z' := chooseFresh (fun w ↦ (σ w).subst τ) (.lam x M)
    have hzz' : z = z' := by
      apply chooseFresh_eq_of_free_fv_iff
      intro n
      constructor
      · rintro ⟨w, hw, hn⟩
        rw [free_lam_iff, free_subst_iff] at hw
        rcases hw with ⟨hwy, ⟨u, huM, hwu⟩⟩
        by_cases hxu : x = u
        · subst hxu
          rw [Subst.update_self, free_v_iff] at hwu
          exact False.elim (hwy hwu)
        · rw [Subst.update_of_ne σ hxu] at hwu
          refine ⟨u, Free.lam (Ne.symm hxu) huM, ?_⟩
          rw [free_subst_iff]
          exact ⟨w, hwu, hn⟩
      · rintro ⟨u, hu, hn⟩
        rw [free_lam_iff] at hu
        rcases hu with ⟨hux, huM⟩
        rw [free_subst_iff] at hn
        rcases hn with ⟨w, hwu, hnw⟩
        have hwy : w ≠ y := by
          intro heq
          subst heq
          have hyfresh := freshRestr_chooseFresh σ (.lam x M) u (Free.lam hux huM)
          exact (fresh_iff_not_free.mp hyfresh) hwu
        refine ⟨w, Free.lam hwy ?_, hnw⟩
        rw [free_subst_iff]
        exact ⟨u, huM, by rwa [Subst.update_of_ne σ (Ne.symm hux)]⟩
    simp only [Term.subst_lam]
    change Term.lam z ((M.subst (Subst.update σ x (.v y))).subst (Subst.update τ y (.v z))) =
      Term.lam z' (M.subst (Subst.update (fun w ↦ (σ w).subst τ) x (.v z')))
    rw [ih, hzz']
    congr 1
    apply subst_eq_of_agree
    intro u huM
    by_cases hxu : x = u
    · subst hxu
      simp [Subst.update]
    · rw [Subst.update_of_ne σ hxu, Subst.update_of_ne _ hxu]
      apply subst_eq_of_agree
      intro w hwu
      have hwy : y ≠ w := by
        intro heq
        subst heq
        have hyfresh := freshRestr_chooseFresh σ (.lam x M) u (Free.lam (Ne.symm hxu) huM)
        exact (fresh_iff_not_free.mp hyfresh) hwu
      exact Subst.update_of_ne τ hwy (.v z')

/-- Applying the identity substitution before any substitution `σ` has no effect on the result. -/
theorem subst_iota_subst {C : Type u} (M : Term C) (σ : Subst C) :
    (M.subst Subst.iota).subst σ = M.subst σ := by
  rw [subst_comp]
  rfl

/-- Applying the identity substitution is idempotent. -/
theorem subst_iota_idem {C : Type u} (M : Term C) :
    (M.subst Subst.iota).subst Subst.iota = M.subst Subst.iota :=
  subst_iota_subst M Subst.iota

/-- A variable-to-variable substitution preserves structural term size. -/
theorem size_subst_of_var {C : Type u} (M : Term C) {σ : Subst C}
    (h : ∀ x, ∃ y, σ x = .v y) : (M.subst σ).size = M.size := by
  induction M generalizing σ with
  | k c => rfl
  | v x =>
    rcases h x with ⟨y, hy⟩
    simp [hy]
  | app M N ihM ihN =>
    simp [ihM h, ihN h]
  | lam x M ih =>
    simp only [Term.subst_lam, Term.size_lam]
    congr 1
    apply ih
    intro w
    by_cases hxw : x = w
    · subst hxw
      exact ⟨chooseFresh σ (.lam x M), by simp⟩
    · rw [Subst.update_of_ne σ hxw]
      exact h w

/-- Unary variable renaming preserves structural term size. -/
theorem size_subst1_var {C : Type u} (M : Term C) (x y : ℕ) :
    (M.subst1 (.v y) x).size = M.size := by
  apply size_subst_of_var
  intro w
  by_cases hxw : x = w
  · subst hxw
    exact ⟨y, by simp⟩
  · exact ⟨w, by simp [Subst.update_of_ne _ hxw]⟩

/-! ### Concrete Bound-Variable Ordering Examples -/

/-- Substituting into the closed identity abstraction `λ v₁. v₁` canonically renames its binder to
`v₀` regardless of the substitution `σ`. -/
theorem subst_lam_id_example {C : Type u} (σ : Subst C) :
    (Term.lam 1 (.v 1)).subst σ = .lam 0 (.v 0) := by
  have hfv : (Term.lam 1 (.v 1) : Term C).fv = [] := by
    simp
  have hchi : chooseFresh σ (Term.lam 1 (.v 1)) = 0 := by
    rw [chooseFresh_def, hfv, List.flatMap_nil, firstNotIn_nil]
  rw [Term.subst_lam, hchi, Term.subst_v, Subst.update_self]

/-- Bound-variable ordering example on a nested pure lambda term: unary substitution `[v₀ / v₁]`
renames the outer-to-inner binders `v₃, v₂, v₀` to `v₁, v₂, v₃`. -/
theorem subst_ordering_example :
    (Term.lam 3 (.lam 2 (.lam 0 (.app (.app (.app (.v 0) (.v 1)) (.v 2)) (.v 3)))) :
        PureTerm).subst1 (.v 0) 1 =
      .lam 1 (.lam 2 (.lam 3 (.app (.app (.app (.v 3) (.v 0)) (.v 2)) (.v 1)))) := by
  unfold Term.subst1 Term.subst chooseFresh firstNotIn
  rfl

/-- Non-vacuity witness for `Free`: variable `0` occurs free in `.v 0`. -/
theorem exists_free {C : Type u} : ∃ (x : ℕ) (M : Term C), Free x M :=
  ⟨0, .v 0, Free.v 0⟩

/-- Non-vacuity witness for `Fresh`: variable `0` is fresh in `.v 1`. -/
theorem exists_fresh {C : Type u} : ∃ (x : ℕ) (M : Term C), Fresh x M :=
  ⟨0, .v 1, Fresh.v (by decide)⟩

end Papers.arxiv_2303_13258
