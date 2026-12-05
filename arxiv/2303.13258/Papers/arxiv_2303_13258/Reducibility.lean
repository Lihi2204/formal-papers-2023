module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sebastián Urciuoli, "A Formal Proof of the Strong Normalization Theorem for System T in Agda",
arXiv:2303.13258 (EPTCS 376, 2023, pp. 81-99, DOI: 10.4204/EPTCS.376.8),
https://arxiv.org/abs/2303.13258. Original paper copyright (c) 2023 Sebastián Urciuoli, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2303_13258/README.md. -/

public import PaperLib.Computability.TypeTheory.SimpleType
public import Papers.arxiv_2303_13258.Reduction

/-!
# Reducibility Logical Relation, Neutral Terms, and Contexts

This module formalizes Tait–Girard reducibility for simple types (`SimpleType`) parameterized by a
reduction relation, neutral terms via application vectors, the three reducibility properties
(`CR1`, `CR2`, `CR3`), typing contexts with deterministic left-to-right membership lookup, and
reducible substitutions.

## Main declarations

- `Papers.arxiv_2303_13258.Red`, `Papers.arxiv_2303_13258.Red.closure_alpha`: logical relation
  of reducible terms over `SimpleType` and its closure under alpha-conversion.
- `Papers.arxiv_2303_13258.AppVec`, `Papers.arxiv_2303_13258.Term.appHead`,
  `Papers.arxiv_2303_13258.Term.appArity`: application spines and spine head/arity invariants.
- `Papers.arxiv_2303_13258.Neutral`, `Papers.arxiv_2303_13258.Neutral.app`,
  `Papers.arxiv_2303_13258.CondContr`: neutral terms and the contraction regularity condition
  excluding variable-headed redexes.
- `Papers.arxiv_2303_13258.cr1`, `Papers.arxiv_2303_13258.cr2`, `Papers.arxiv_2303_13258.cr3`:
  mutual reducibility properties showing reducible terms are strongly normalizing, closed under
  reduction, and inhabited by neutral terms whose reducts are reducible.
- `Papers.arxiv_2303_13258.Cxt`, `Papers.arxiv_2303_13258.MemCxt`,
  `Papers.arxiv_2303_13258.Cxt.lookup`: variable typing contexts, subsingleton left-to-right
  membership witnesses, and type lookup.
- `Papers.arxiv_2303_13258.RedSubst`, `Papers.arxiv_2303_13258.redSubst_iota`,
  `Papers.arxiv_2303_13258.redSubst_update`: reducible substitutions and preservation under the
  identity substitution and context extension.
- `Papers.arxiv_2303_13258.redSubst_betaStep_iota_singleton`,
  `Papers.arxiv_2303_13258.not_red_betaStep_omega`: non-vacuity and non-tautology benchmark
  witnesses.

## Source correspondence

- `main.tex` (`arXiv:2303.13258`, EPTCS 376, 2023):
  -  (lines 565–756): `SimpleType` (from
    `PaperLib.Computability.TypeTheory.SimpleType`), `Red`, `Red.closure_alpha`, `AppVec`,
    `Neutral`, `Neutral.app`, `CondContr`, `cr1`, `cr2`, `cr3`, `Cxt`, `MemCxt`, `Cxt.lookup`,
    `RedSubst`, `redSubst_iota`, `redSubst_update`.
  - : `Red`.
  - : `Red.closure_alpha`.
  - : `Neutral.app`.
  - : `CondContr`.
  - : `cr1`, `cr2`, `cr3`.
  - : `RedSubst`.
  - : `redSubst_iota`.
  - : `redSubst_update`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_13258

universe u

/-! ### Reducible Terms and Alpha-Closure -/

/-- The Tait–Girard reducibility predicate `Red r α M` for a reduction relation `r`, defined by
recursion on the simple type `α : SimpleType`. -/
def Red {C : Type u} (r : Term C → Term C → Prop) : SimpleType → Term C → Prop
  | .base, M => StrongNorm r M
  | .arrow α β, M => ∀ {N : Term C}, Red r α N → Red r β (.app M N)

/-- Base case of `Red` at `SimpleType.base`. -/
@[simp, grind =]
theorem red_base {C : Type u} {r : Term C → Term C → Prop} {M : Term C} :
    Red r .base M ↔ StrongNorm r M := Iff.rfl

/-- Arrow case of `Red` at `SimpleType.arrow α β`. -/
@[simp, grind =]
theorem red_arrow {C : Type u} {r : Term C → Term C → Prop} {α β : SimpleType} {M : Term C} :
    Red r (.arrow α β) M ↔ ∀ {N : Term C}, Red r α N → Red r β (.app M N) := Iff.rfl

/-- Reducibility is closed under alpha-conversion whenever the underlying reduction relation
commutes with alpha-conversion. -/
theorem Red.closure_alpha {C : Type u} {r : Term C → Term C → Prop} (hcomm : CommAlpha r)
    {α : SimpleType} {M N : Term C} (hM : Red r α M) (hα : Alpha M N) : Red r α N := by
  induction α generalizing M N with
  | base => exact StrongNorm.closure_alpha hcomm hM hα
  | arrow α β _ ihβ =>
    intro P hP
    exact ihβ (hM hP) (Alpha.app hα (Alpha.refl P))

/-! ### Application Vectors, Spine Invariants, and Neutral Terms -/

/-- `AppVec M V` holds when `V = M · N₁ · ... · Nₙ` is obtained by applying `M` to zero or more
arguments. -/
inductive AppVec {C : Type u} : Term C → Term C → Prop where
  /-- Zero-argument spine at head `M`. -/
  | nil {M : Term C} : AppVec M M
  /-- Extending an application spine by one more argument `P`. -/
  | cons {M N : Term C} : AppVec M N → ∀ {P : Term C}, AppVec M (.app N P)

/-- Leftmost non-application head of a term. -/
def Term.appHead {C : Type u} : Term C → Term C
  | .app M _ => M.appHead
  | M => M

@[simp, grind =]
theorem Term.appHead_k {C : Type u} (c : C) : (Term.k c).appHead = .k c := rfl

@[simp, grind =]
theorem Term.appHead_v {C : Type u} (x : ℕ) : (Term.v x : Term C).appHead = .v x := rfl

@[simp, grind =]
theorem Term.appHead_lam {C : Type u} (x : ℕ) (M : Term C) :
    (Term.lam x M).appHead = .lam x M := rfl

@[simp, grind =]
theorem Term.appHead_app {C : Type u} (M N : Term C) :
    (Term.app M N).appHead = M.appHead := rfl

/-- Number of leading applications along the leftmost spine of a term. -/
def Term.appArity {C : Type u} : Term C → ℕ
  | .app M _ => M.appArity + 1
  | _ => 0

@[simp, grind =]
theorem Term.appArity_k {C : Type u} (c : C) : (Term.k c).appArity = 0 := rfl

@[simp, grind =]
theorem Term.appArity_v {C : Type u} (x : ℕ) : (Term.v x : Term C).appArity = 0 := rfl

@[simp, grind =]
theorem Term.appArity_lam {C : Type u} (x : ℕ) (M : Term C) :
    (Term.lam x M).appArity = 0 := rfl

@[simp, grind =]
theorem Term.appArity_app {C : Type u} (M N : Term C) :
    (Term.app M N).appArity = M.appArity + 1 := rfl

/-- Any term in an application spine `AppVec M V` has the same leftmost head as `M`. -/
theorem AppVec.appHead_eq {C : Type u} {M V : Term C} (h : AppVec M V) :
    V.appHead = M.appHead := by
  induction h with
  | nil => rfl
  | cons _ ih => simpa using ih

/-- Any term in an application spine `AppVec M V` has leftmost arity at least `M.appArity`. -/
theorem AppVec.appArity_le {C : Type u} {M V : Term C} (h : AppVec M V) :
    M.appArity ≤ V.appArity := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons _ ih =>
    simp only [Term.appArity_app]
    omega

/-- A term `M` is neutral with respect to a contraction relation `contr` if applying `M` to one
or more arguments never yields a `contr`-redex. -/
def Neutral {C : Type u} (contr : Term C → Term C → Prop) (M : Term C) : Prop :=
  ∀ {V : Term C}, AppVec M V → ∀ {P Q : Term C}, ¬ contr (.app V P) Q

/-- Definitional expansion of `Neutral`. -/
theorem neutral_def {C : Type u} (contr : Term C → Term C → Prop) (M : Term C) :
    Neutral contr M = (∀ {V : Term C}, AppVec M V → ∀ {P Q : Term C}, ¬ contr (.app V P) Q) :=
  rfl

/-- Equivalence characterization of `Neutral`. -/
@[simp, grind =]
theorem neutral_iff {C : Type u} {contr : Term C → Term C → Prop} {M : Term C} :
    Neutral contr M ↔ ∀ {V : Term C}, AppVec M V → ∀ {P Q : Term C}, ¬ contr (.app V P) Q :=
  Iff.rfl

/-- Application preserves neutrality. -/
theorem Neutral.app {C : Type u} {contr : Term C → Term C → Prop} {M N : Term C}
    (h : Neutral contr M) : Neutral contr (.app M N) := by
  intro V hV P Q hcontr
  have hV' : AppVec M V := by
    clear hcontr
    induction hV with
    | nil => exact AppVec.cons AppVec.nil
    | cons _ ih => exact AppVec.cons ih
  exact h hV' hcontr

/-- Regularity condition on a contraction relation `contr`: no variable-headed application spine
`AppVec (.v x) N` is a `contr`-redex. -/
def CondContr {C : Type u} (contr : Term C → Term C → Prop) : Prop :=
  ∀ {x : ℕ} {N : Term C}, AppVec (.v x) N → ∀ {Q : Term C}, ¬ contr N Q

/-- Definitional expansion of `CondContr`. -/
theorem condContr_def {C : Type u} (contr : Term C → Term C → Prop) :
    CondContr contr = (∀ {x : ℕ} {N : Term C}, AppVec (.v x) N → ∀ {Q : Term C}, ¬ contr N Q) :=
  rfl

/-- Equivalence characterization of `CondContr`. -/
@[simp, grind =]
theorem condContr_iff {C : Type u} {contr : Term C → Term C → Prop} :
    CondContr contr ↔ ∀ {x : ℕ} {N : Term C}, AppVec (.v x) N → ∀ {Q : Term C}, ¬ contr N Q :=
  Iff.rfl

private theorem cr_mutual {C : Type u} {contr : Term C → Term C → Prop} (hcond : CondContr contr)
    (α : SimpleType) :
    (∀ {M : Term C}, Red (RedStep contr) α M → StrongNorm (RedStep contr) M) ∧
    (∀ {M N : Term C}, Red (RedStep contr) α M → RedStep contr M N → Red (RedStep contr) α N) ∧
    (∀ {M : Term C}, Neutral contr M →
      (∀ {N : Term C}, RedStep contr M N → Red (RedStep contr) α N) →
      Red (RedStep contr) α M) := by
  induction α with
  | base =>
    refine ⟨id, ?_, ?_⟩
    · intro M N hsn hstep
      exact hsn.inv hstep
    · intro M _ hN
      exact StrongNorm.intro fun N hstep ↦ hN hstep
  | arrow β γ ihβ ihγ =>
    refine ⟨?_, ?_, ?_⟩
    · intro M hM
      have hNe0 : Neutral contr (.v 0) := by
        intro V hV P Q hcontr
        exact hcond (AppVec.cons hV) hcontr
      have hNoStep0 : ∀ {N : Term C}, ¬ RedStep contr (.v 0) N := by
        intro N hstep
        rw [redStep_v_iff] at hstep
        exact hcond AppVec.nil hstep
      have hRed0 : Red (RedStep contr) β (.v 0) :=
        ihβ.2.2 hNe0 fun hstep ↦ False.elim (hNoStep0 hstep)
      have hApp : Red (RedStep contr) γ (.app M (.v 0)) := hM hRed0
      have hsnApp : StrongNorm (RedStep contr) (.app M (.v 0)) := ihγ.1 hApp
      exact hsnApp.inversion_app.1
    · intro M N hM hstep P hP
      exact ihγ.2.1 (hM hP) (RedStep.appL hstep)
    · intro M hNe hM P hP
      have hsnP : StrongNorm (RedStep contr) P := ihβ.1 hP
      induction Relation.isNormalizingAt_iff.mp hsnP with
      | intro P' hacc ihP' =>
        refine ihγ.2.2 (Neutral.app hNe) fun {R} hR ↦ ?_
        rw [redStep_app_iff] at hR
        rcases hR with hcontr | ⟨M', rfl, hM'⟩ | ⟨P'', rfl, hP''⟩
        · exact False.elim (hNe AppVec.nil hcontr)
        · exact hM hM' hP
        · exact ihP' P'' hP'' (ihβ.2.1 hP hP'')
            (Relation.isNormalizingAt_iff.mpr (hacc P'' hP''))

/-- `CR1`: every reducible term is strongly normalizing. -/
theorem cr1 {C : Type u} {contr : Term C → Term C → Prop} (hcond : CondContr contr)
    {α : SimpleType} {M : Term C} (hM : Red (RedStep contr) α M) :
    StrongNorm (RedStep contr) M :=
  (cr_mutual hcond α).1 hM

/-- `CR2`: reducibility is preserved by single-step reduction. -/
theorem cr2 {C : Type u} {contr : Term C → Term C → Prop} (hcond : CondContr contr)
    {α : SimpleType} {M N : Term C} (hM : Red (RedStep contr) α M)
    (hstep : RedStep contr M N) : Red (RedStep contr) α N :=
  (cr_mutual hcond α).2.1 hM hstep

/-- `CR3`: a neutral term is reducible whenever all of its one-step reducts are reducible. -/
theorem cr3 {C : Type u} {contr : Term C → Term C → Prop} (hcond : CondContr contr)
    {α : SimpleType} {M : Term C} (hNe : Neutral contr M)
    (hstep : ∀ {N : Term C}, RedStep contr M N → Red (RedStep contr) α N) :
    Red (RedStep contr) α M :=
  (cr_mutual hcond α).2.2 hNe hstep

/-! ### Typing Contexts, Membership Lookup, and Reducible Substitutions -/

/-- Variable typing contexts represented as association lists `(x, α)`, searched left-to-right. -/
abbrev Cxt : Type := List (ℕ × SimpleType)

/-- Evidence that variable `x` is declared in context `Γ` at its leftmost occurrence. -/
inductive MemCxt : ℕ → Cxt → Type where
  /-- Variable `x` appears at the head of `(x, α) :: Γ`. -/
  | here {x : ℕ} {α : SimpleType} {Γ : Cxt} : MemCxt x ((x, α) :: Γ)
  /-- Variable `x ≠ y` appears further down in `Γ`. -/
  | there {x y : ℕ} {α : SimpleType} {Γ : Cxt} : x ≠ y → MemCxt x Γ → MemCxt x ((y, α) :: Γ)

/-- Leftmost context membership witnesses are unique when they exist. -/
instance instSubsingletonMemCxt {x : ℕ} {Γ : Cxt} : Subsingleton (MemCxt x Γ) where
  allEq a b := by
    induction a with
    | here =>
      cases b with
      | here => rfl
      | there hne _ => exact False.elim (hne rfl)
    | there hne a ih =>
      cases b with
      | here => exact False.elim (hne rfl)
      | there _ b => exact congrArg (MemCxt.there hne) (ih b)

/-- Type assigned to variable `x` by its leftmost witness `k : MemCxt x Γ`. -/
def Cxt.lookup : (Γ : Cxt) → {x : ℕ} → MemCxt x Γ → SimpleType
  | (_, α) :: _, _, .here => α
  | _ :: Γ, _, .there _ k => Cxt.lookup Γ k

/-- Lookup on a head witness `MemCxt.here` returns the head type. -/
@[simp, grind =]
theorem Cxt.lookup_here {x : ℕ} {α : SimpleType} {Γ : Cxt} :
    Cxt.lookup ((x, α) :: Γ) MemCxt.here = α := rfl

/-- Lookup on a tail witness `MemCxt.there` recurses into the tail context. -/
@[simp, grind =]
theorem Cxt.lookup_there {x y : ℕ} {α : SimpleType} {Γ : Cxt} (hne : x ≠ y)
    (k : MemCxt x Γ) :
    Cxt.lookup ((y, α) :: Γ) (MemCxt.there hne k) = Cxt.lookup Γ k := rfl

/-- A context membership witness `MemCxt x Γ` exists if and only if `x` occurs among the declared
variable names of `Γ`. -/
theorem nonempty_memCxt_iff_mem_map {x : ℕ} {Γ : Cxt} :
    Nonempty (MemCxt x Γ) ↔ x ∈ Γ.map Prod.fst := by
  induction Γ with
  | nil =>
    exact ⟨fun ⟨k⟩ ↦ (nomatch k), fun h ↦ by simp at h⟩
  | cons hd tl ih =>
    rcases hd with ⟨y, α⟩
    simp only [List.map_cons, List.mem_cons]
    constructor
    · rintro ⟨k⟩
      cases k with
      | here => exact Or.inl rfl
      | there hne k' => exact Or.inr (ih.mp ⟨k'⟩)
    · intro h
      by_cases hxy : x = y
      · subst hxy
        exact ⟨MemCxt.here⟩
      · rcases h with rfl | htl
        · exact False.elim (hxy rfl)
        · rcases ih.mpr htl with ⟨k'⟩
          exact ⟨MemCxt.there hxy k'⟩

/-- A substitution `σ` is reducible under context `Γ` with respect to `r` if `σ x` is reducible
at `Γ.lookup k` for every variable declaration `k : MemCxt x Γ`. -/
def RedSubst {C : Type u} (r : Term C → Term C → Prop) (σ : Subst C) (Γ : Cxt) : Prop :=
  ∀ (x : ℕ) (k : MemCxt x Γ), Red r (Γ.lookup k) (σ x)

/-- Definitional expansion of `RedSubst`. -/
theorem redSubst_def {C : Type u} (r : Term C → Term C → Prop) (σ : Subst C) (Γ : Cxt) :
    RedSubst r σ Γ = (∀ (x : ℕ) (k : MemCxt x Γ), Red r (Γ.lookup k) (σ x)) := rfl

/-- Equivalence characterization of `RedSubst`. -/
@[simp, grind =]
theorem redSubst_iff {C : Type u} {r : Term C → Term C → Prop} {σ : Subst C} {Γ : Cxt} :
    RedSubst r σ Γ ↔ ∀ (x : ℕ) (k : MemCxt x Γ), Red r (Γ.lookup k) (σ x) := Iff.rfl

/-- The identity substitution `Subst.iota` is reducible in every context whenever the contraction
relation satisfies `CondContr`. -/
theorem redSubst_iota {C : Type u} {contr : Term C → Term C → Prop} (hcond : CondContr contr)
    {Γ : Cxt} : RedSubst (RedStep contr) Subst.iota Γ := by
  intro x k
  have hNe : Neutral contr (.v x) := by
    intro V hV P Q hcontr
    exact hcond (AppVec.cons hV) hcontr
  rw [Subst.iota_apply]
  refine cr3 hcond hNe fun {N} hstep ↦ ?_
  rw [redStep_v_iff] at hstep
  exact False.elim (hcond AppVec.nil hstep)

/-- Updating a reducible substitution `σ` under `Γ` with a reducible term `N` of type `α` at
variable `x` yields a reducible substitution under `(x, α) :: Γ`. -/
theorem redSubst_update {C : Type u} {r : Term C → Term C → Prop} {σ : Subst C} {Γ : Cxt}
    (hσ : RedSubst r σ Γ) (x : ℕ) {α : SimpleType} {N : Term C} (hN : Red r α N) :
    RedSubst r (Subst.update σ x N) ((x, α) :: Γ) := by
  intro y k
  cases k with
  | here => simpa using hN
  | there hyx k' =>
    simpa [Subst.update_of_ne σ (Ne.symm hyx)] using hσ y k'

/-! ### Non-Vacuity and Non-Tautology Benchmark Witnesses -/

private theorem condContr_beta_local {C : Type u} : CondContr (@BetaContraction C) := by
  intro x N hV Q hcontr
  cases hcontr with
  | @beta y M' P' =>
    have hhead := hV.appHead_eq
    simp at hhead

/-- Positive non-vacuity witness: `Subst.iota` is reducible under `BetaStep` in the nonempty
context `[(0, SimpleType.base)]`. -/
theorem redSubst_betaStep_iota_singleton :
    RedSubst (@BetaStep Empty) Subst.iota [(0, SimpleType.base)] :=
  redSubst_iota condContr_beta_local

/-- Negative non-tautology witness: the looping term `(λ v₀. v₀ v₀) (λ v₀. v₀ v₀)` is not
reducible at `SimpleType.base` under `BetaStep`. -/
theorem not_red_betaStep_omega :
    ¬ Red (@BetaStep Empty) .base
        (.app (.lam 0 (.app (.v 0) (.v 0))) (.lam 0 (.app (.v 0) (.v 0)))) :=
  not_strongNorm_betaStep_omega

end Papers.arxiv_2303_13258
