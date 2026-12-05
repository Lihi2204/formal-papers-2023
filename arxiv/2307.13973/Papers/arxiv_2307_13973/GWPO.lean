module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teppei Saito, Nao Hirokawa, "Generalizing
   Weighted Path Orders", arXiv:2307.13973, https://arxiv.org/abs/2307.13973. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Finite.Defs
public import Papers.arxiv_2307_13973.Defs
public import Papers.arxiv_2307_13973.SPO
public import Papers.arxiv_2307_13973.WPO

import Mathlib.Order.RelClasses

/-!
# Generalized Weighted Path Orders and Algebra Interpretation Classes

This module formalizes Section 4 of Teppei Saito and Nao Hirokawa,
*Generalizing Weighted Path Orders* (`arXiv:2307.13973`): generalized weighted path orders
(`GWPO`) via root-marked signatures `L.sum L`, their soundness as reduction orders, their
coincidence with `WPO` on simple algebras with matching marked/unmarked interpretations, and
the linear and max/plus interpretation classes over `ℕ`.

## Main results

- `gwpo_isReductionTriple`: `(≳, ⊐∼, ⊐)` is a reduction triple on `L.Term V`
  (Proposition in Section 4, `main.tex:479-482`).
- `gwpo_isReductionOrder`: every generalized weighted path order is a reduction order
  (`cor:gwpo`, `main.tex:491-495`).
- `gwpo_eq_wpo`: `>_{gwpo}` and `>_{wpo}` coincide when `A` is simple and `f_A = f♯_A`
  (`main.tex:497-501`).
- `LinearInterp.isWeaklyMonotone`, `LinearInterp.isWellFounded`,
  `LinearInterp.isSimple_of_coeff_true`, `linearWPO_not_orient_duplicating`,
  `MaxPlusInterp.isWeaklyMonotone`, `MaxPlusInterp.isWellFounded`,
  `MaxPlusInterp.isSimple_of_nonneg`: properties of linear and max/plus interpretations
  (`main.tex:591-618, 635-639`).
-/

public section

namespace Papers.arxiv_2307_13973

open FirstOrder FirstOrder.Language

universe u v w z

/-! ### Reducts and GWPO Soundness -/

section GWPOTheory

variable {L : Language.{u, v}} {M : Type w} {V : Type z}

/-- Pulling back a weakly monotone algebra along a language morphism preserves weak monotonicity. -/
theorem OrderedAlgebra.isWeaklyMonotone_reduct {L' : Language.{u, v}} (φ : L →ᴸ L')
    (A : OrderedAlgebra L' M) (hmono : A.IsWeaklyMonotone) :
    (A.reduct φ).IsWeaklyMonotone :=
  fun f a b i hne hgt ↦ hmono (φ.onFunction f) a b i hne hgt

/-- Pulling back a simple algebra along a language morphism preserves simplicity. -/
theorem OrderedAlgebra.isSimple_reduct {L' : Language.{u, v}} (φ : L →ᴸ L')
    (A : OrderedAlgebra L' M) (hsimp : A.IsSimple) :
    (A.reduct φ).IsSimple :=
  fun f a i ↦ hsimp (φ.onFunction f) a i

/-- `algGe` on a reduct coincides with `algGe` on mapped terms. -/
theorem OrderedAlgebra.algGe_reduct_iff {L' : Language.{u, v}} (φ : L →ᴸ L')
    (A : OrderedAlgebra L' M) (s t : L.Term V) :
    (A.reduct φ).algGe s t ↔ A.algGe (φ.onTerm s) (φ.onTerm t) := by
  constructor
  · intro h α
    rw [← A.eval_reduct φ, ← A.eval_reduct φ]
    exact h α
  · intro h α
    rw [A.eval_reduct φ, A.eval_reduct φ]
    exact h α

/-- The order pair `gwpoOrderPair A prec` is stable under substitutions. -/
theorem gwpoOrderPair_isStable (A : OrderedAlgebra (L.sum L) M) [Nonempty M]
    (prec : Precedence L) :
    (gwpoOrderPair A prec (V := V)).IsStable := by
  constructor
  · intro s t σ hst
    rw [gwpoOrderPair_ge, gwpoPairGe_iff] at hst ⊢
    rw [s.markRoot_subst σ, t.markRoot_subst σ, s.rootSym_subst σ, t.rootSym_subst σ]
    rcases hst with hgt | ⟨hge, hprec⟩
    · exact Or.inl (A.algGt_closedUnderSubst (fun x ↦ LHom.sumInl.onTerm (σ x)) hgt)
    · exact Or.inr ⟨A.algGe_closedUnderSubst (fun x ↦ LHom.sumInl.onTerm (σ x)) hge, hprec⟩
  · intro s t σ hst
    rw [gwpoOrderPair_gt, gwpoPairGt_iff] at hst ⊢
    rw [s.markRoot_subst σ, t.markRoot_subst σ, s.rootSym_subst σ, t.rootSym_subst σ]
    rcases hst with hgt | ⟨hge, hprec⟩
    · exact Or.inl (A.algGt_closedUnderSubst (fun x ↦ LHom.sumInl.onTerm (σ x)) hgt)
    · exact Or.inr ⟨A.algGe_closedUnderSubst (fun x ↦ LHom.sumInl.onTerm (σ x)) hge, hprec⟩

/-- Well-foundedness of `⊐` in `gwpoOrderPair` when `A` and `prec.gt` are well-founded. -/
theorem gwpoOrderPair_isWellFounded_of_prec_wf (A : OrderedAlgebra (L.sum L) M) [Nonempty M]
    (hA : A.IsWellFounded) (prec : Precedence L) (hprec : Relation.Terminating prec.gt) :
    (gwpoOrderPair A prec (V := V)).IsWellFounded := by
  obtain ⟨m⟩ := ‹Nonempty M›
  let α₀ : V → M := fun _ ↦ m
  let φ : NonVarTerm L V → M × FuncSym L := fun s ↦ (A.eval α₀ s.markRoot, s.rootSym)
  have hwf_lex : WellFounded
      (Prod.Lex (fun a b : M ↦ A.gt b a) (fun f g : FuncSym L ↦ prec.gt g f)) :=
    WellFounded.prod_lex hA hprec
  refine Subrelation.wf (r := InvImage (Prod.Lex (fun a b ↦ A.gt b a) (fun f g ↦ prec.gt g f)) φ)
    ?_ (InvImage.wf φ hwf_lex)
  intro t s hst
  rw [gwpoOrderPair_gt, gwpoPairGt_iff] at hst
  rcases hst with hgt | ⟨hge, hp⟩
  · exact Prod.Lex.left _ _ (hgt α₀)
  · rcases hge α₀ with hgt | heq
    · exact Prod.Lex.left _ _ hgt
    · change Prod.Lex _ _ (A.eval α₀ t.markRoot, t.rootSym) (A.eval α₀ s.markRoot, s.rootSym)
      rw [heq]
      exact Prod.Lex.right _ hp

/-- Harmony between `gwpoWeak A` and `gwpoOrderPair A prec` for weakly monotone `A`. -/
theorem gwpo_hasHarmony (A : OrderedAlgebra (L.sum L) M) [Nonempty M]
    (hmono : A.IsWeaklyMonotone) (prec : Precedence L) :
    HasHarmony (gwpoWeak A (V := V)) (gwpoOrderPair A prec) := by
  intro n f ss ts i hne hge
  rw [gwpoOrderPair_ge, gwpoPairGe_iff]
  refine Or.inr ⟨?_, prec.ge_refl ⟨n, f⟩⟩
  have hge' : A.algGe (LHom.sumInl.onTerm (ss i)) (LHom.sumInl.onTerm (ts i)) :=
    (A.algGe_reduct_iff LHom.sumInl (ss i) (ts i)).mp ((gwpoWeak_iff A _ _).mp hge)
  exact A.algGe_closedUnderContexts hmono (Sum.inr f)
    (fun j ↦ LHom.sumInl.onTerm (ss j)) (fun j ↦ LHom.sumInl.onTerm (ts j)) i
    (fun j hj ↦ congrArg LHom.sumInl.onTerm (hne j hj)) hge'

/-- **Proposition (`main.tex:479-482`)**: The triple `(≳, ⊐∼, ⊐)` is a reduction triple
on `L.Term V`. -/
theorem gwpo_isReductionTriple [Finite (FuncSym L)] (A : OrderedAlgebra (L.sum L) M) [Nonempty M]
    (hmono : A.IsWeaklyMonotone) (hA : A.IsWellFounded) (prec : Precedence L) :
    IsReductionTriple (gwpoWeak A (V := V)) (gwpoOrderPair A prec) :=
  ⟨(A.reduct LHom.sumInl).algGe_isRewritePreorder (A.isWeaklyMonotone_reduct LHom.sumInl hmono),
    gwpoOrderPair_isStable A prec,
    gwpoOrderPair_isWellFounded_of_prec_wf A hA prec prec.terminating_gt,
    gwpo_hasHarmony A hmono prec⟩

/-- **Corollary (`cor:gwpo`, `main.tex:491-495`)**: Every generalized weighted path order
induced from a weakly monotone well-founded `(L.sum L)`-algebra and precedence on a finite
signature is a reduction order. -/
theorem gwpo_isReductionOrder [Finite (FuncSym L)] (A : OrderedAlgebra (L.sum L) M) [Nonempty M]
    (hmono : A.IsWeaklyMonotone) (hA : A.IsWellFounded) (prec : Precedence L) :
    IsReductionOrder (GWPO (V := V) A prec) :=
  mspo_isReductionOrder (gwpo_isReductionTriple A hmono hA prec)

/-- When `f_A = f♯_A` for every `f`, evaluating `s♯` in `A` equals evaluating `s` in `A|_F`. -/
theorem eval_markRoot_eq_eval_reduct (A : OrderedAlgebra (L.sum L) M)
    (hmark : ∀ {n : ℕ} (f : L.Functions n) (a : Fin n → M),
      A.funInterp (Sum.inl f) a = A.funInterp (Sum.inr f) a)
    (α : V → M) (s : NonVarTerm L V) :
    A.eval α s.markRoot = (A.reduct LHom.sumInl).eval α s.toTerm := by
  cases s with
  | mk n f ts =>
    change A.funInterp (Sum.inr f) (fun i ↦ A.eval α (LHom.sumInl.onTerm (ts i))) =
      A.funInterp (Sum.inl f) (fun i ↦ (A.reduct LHom.sumInl).eval α (ts i))
    rw [← hmark f]
    congr 1
    funext i
    exact (A.eval_reduct LHom.sumInl α (ts i)).symm

/-- When `f_A = f♯_A` for all `f`, `gwpoOrderPair A prec` coincides with
`wpoOrderPair (A.reduct LHom.sumInl) prec`. -/
theorem gwpoOrderPair_eq_wpoOrderPair (A : OrderedAlgebra (L.sum L) M) [Nonempty M]
    (hmark : ∀ {n : ℕ} (f : L.Functions n) (a : Fin n → M),
      A.funInterp (Sum.inl f) a = A.funInterp (Sum.inr f) a)
    (prec : Precedence L) :
    gwpoOrderPair A prec (V := V) = wpoOrderPair (A.reduct LHom.sumInl) prec := by
  apply OrderPair.ext
  · funext s t
    apply propext
    rw [gwpoOrderPair_ge, wpoOrderPair_ge, gwpoPairGe_iff, wpoPairGe_iff,
      OrderedAlgebra.algGt_iff, OrderedAlgebra.algGt_iff,
      OrderedAlgebra.algGe_iff, OrderedAlgebra.algGe_iff]
    simp only [eval_markRoot_eq_eval_reduct A hmark]
    exact Iff.rfl
  · funext s t
    apply propext
    rw [gwpoOrderPair_gt, wpoOrderPair_gt, gwpoPairGt_iff, wpoPairGt_iff,
      OrderedAlgebra.algGt_iff, OrderedAlgebra.algGt_iff,
      OrderedAlgebra.algGe_iff, OrderedAlgebra.algGe_iff]
    simp only [eval_markRoot_eq_eval_reduct A hmark]
    exact Iff.rfl

/-- **Corollary (`main.tex:497-501`)**: The relations `>_{gwpo}` and `>_{wpo}` coincide,
provided that `A` is simple and `f_A(x₁, ..., xₙ) = f♯_A(x₁, ..., xₙ)` for all `f ∈ F`. -/
theorem gwpo_eq_wpo (A : OrderedAlgebra (L.sum L) M) [Nonempty M]
    (hsimp : A.IsSimple)
    (hmark : ∀ {n : ℕ} (f : L.Functions n) (a : Fin n → M),
      A.funInterp (Sum.inl f) a = A.funInterp (Sum.inr f) a)
    (prec : Precedence L) :
    GWPO (V := V) A prec = WPO (A.reduct LHom.sumInl) prec := by
  have hpair := gwpoOrderPair_eq_wpoOrderPair (V := V) A hmark prec
  have hcoinc := wpo_eq_spo_eq_mspo (V := V) (A.reduct LHom.sumInl)
    (A.isSimple_reduct LHom.sumInl hsimp) prec
  funext s t
  apply propext
  rw [gwpo_iff, gwpoWeak_iff, hpair]
  have hmspo : MSPO (A.reduct LHom.sumInl).algGe (wpoOrderPair (A.reduct LHom.sumInl) prec) s t ↔
      WPO (A.reduct LHom.sumInl) prec s t := by
    rw [← hcoinc.2, ← hcoinc.1]
  exact hmspo

end GWPOTheory

/-! ### Linear and Max/Plus Interpretation Classes over `ℕ` (`main.tex:591-618, 635-639`) -/

section InterpretationClasses

private def natFinSum : ∀ {n : ℕ}, (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, f => f 0 + natFinSum (fun i ↦ f i.succ)

private theorem le_natFinSum : ∀ {n : ℕ} (f : Fin n → ℕ) (i : Fin n), f i ≤ natFinSum f
  | 0, _, i => Fin.elim0 i
  | _ + 1, f, i =>
    Fin.cases (Nat.le_add_right _ _)
      (fun j ↦ Nat.le_trans (le_natFinSum (fun k ↦ f k.succ) j) (Nat.le_add_left _ _)) i

private theorem natFinSum_mono :
    ∀ {n : ℕ} {f g : Fin n → ℕ}, (∀ i, f i ≤ g i) → natFinSum f ≤ natFinSum g
  | 0, _, _, _ => Nat.le_refl 0
  | _ + 1, _, _, h => Nat.add_le_add (h 0) (natFinSum_mono (fun i ↦ h i.succ))

private def natFinMax : ∀ {n : ℕ}, (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, f => max (f 0) (natFinMax (fun i ↦ f i.succ))

private theorem le_natFinMax : ∀ {n : ℕ} (f : Fin n → ℕ) (i : Fin n), f i ≤ natFinMax f
  | 0, _, i => Fin.elim0 i
  | _ + 1, f, i =>
    Fin.cases (Nat.le_max_left _ _)
      (fun j ↦ Nat.le_trans (le_natFinMax (fun k ↦ f k.succ) j) (Nat.le_max_right _ _)) i

private theorem natFinMax_mono :
    ∀ {n : ℕ} {f g : Fin n → ℕ}, (∀ i, f i ≤ g i) → natFinMax f ≤ natFinMax g
  | 0, _, _, _ => Nat.le_refl 0
  | _ + 1, _, _, h => max_le_max (h 0) (natFinMax_mono (fun i ↦ h i.succ))

/-- Parameters of a linear interpretation over `ℕ`:
`f_A(x₁, ..., xₙ) = c₀ + c₁ x₁ + ⋯ + cₙ xₙ` with `c₀ ∈ ℕ` and `cᵢ ∈ {0, 1}` (`main.tex:593-595`). -/
structure LinearInterp (L : Language.{u, v}) where
  /-- Constant term `c₀ ∈ ℕ` for each function symbol. -/
  const : ∀ {n : ℕ}, L.Functions n → ℕ
  /-- Linear coefficient `cᵢ ∈ {0, 1}` (encoded as `Bool`) for each argument position. -/
  coeff : ∀ {n : ℕ}, L.Functions n → Fin n → Bool

/-- Evaluate a linear interpretation on an argument tuple. -/
def LinearInterp.evalFun {L : Language.{u, v}} (P : LinearInterp L) {n : ℕ}
    (f : L.Functions n) (a : Fin n → ℕ) : ℕ :=
  P.const f + natFinSum (fun i ↦ if P.coeff f i then a i else 0)

/-- The ordered `L`-algebra on `(ℕ, >)` determined by a linear interpretation `P`. -/
def LinearInterp.toOrderedAlgebra {L : Language.{u, v}} (P : LinearInterp L) :
    OrderedAlgebra L ℕ where
  toStructure := { funMap := fun f a ↦ P.evalFun f a, RelMap := fun _ _ ↦ False }
  gt := fun a b ↦ b < a
  gt_irrefl := Nat.lt_irrefl
  gt_trans := fun hab hbc ↦ Nat.lt_trans hbc hab

/-- Every linear interpretation over `ℕ` is well-founded. -/
theorem LinearInterp.isWellFounded {L : Language.{u, v}} (P : LinearInterp L) :
    P.toOrderedAlgebra.IsWellFounded :=
  Nat.lt_wfRel.wf

/-- Every linear interpretation over `ℕ` is weakly monotone. -/
theorem LinearInterp.isWeaklyMonotone {L : Language.{u, v}} (P : LinearInterp L) :
    P.toOrderedAlgebra.IsWeaklyMonotone := by
  intro n f a b i hne hgt
  have hle : P.evalFun f b ≤ P.evalFun f a := by
    refine Nat.add_le_add_left (natFinSum_mono fun j ↦ ?_) _
    by_cases hj : j = i
    · subst hj
      cases P.coeff f j
      · exact Nat.le_refl 0
      · exact Nat.le_of_lt hgt
    · rw [hne j hj]
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr heq.symm

/-- A linear interpretation with all coefficients equal to `1` (`true`) is simple. -/
theorem LinearInterp.isSimple_of_coeff_true {L : Language.{u, v}} (P : LinearInterp L)
    (hcoeff : ∀ {n : ℕ} (f : L.Functions n) (i : Fin n), P.coeff f i = true) :
    P.toOrderedAlgebra.IsSimple := by
  intro n f a i
  have hle : a i ≤ P.evalFun f a := by
    have hsum := le_natFinSum (fun j ↦ if P.coeff f j then a j else 0) i
    simp only [hcoeff f i, ↓reduceIte] at hsum
    exact Nat.le_trans hsum (Nat.le_add_left _ _)
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr heq.symm

private theorem linearInterp_funInterp {L : Language.{u, v}} (P : LinearInterp L) {n : ℕ}
    (f : L.Functions n) (a : Fin n → ℕ) :
    P.toOrderedAlgebra.funInterp f a = P.evalFun f a :=
  rfl

/-- Linear WPOs (all coefficients `1`) cannot orient the variable-duplicating rule
`f(x) → g(x, x)` (`main.tex:635-637`). -/
theorem linearWPO_not_orient_duplicating {L : Language.{u, v}} {V : Type w}
    (P : LinearInterp L)
    (hcoeff : ∀ {n : ℕ} (f : L.Functions n) (i : Fin n), P.coeff f i = true)
    (prec : Precedence L) (f : L.Functions 1) (g : L.Functions 2) (x : V) :
    ¬ WPO P.toOrderedAlgebra prec
        (Term.func f ![Term.var x]) (Term.func g ![Term.var x, Term.var x]) := by
  intro hwpo
  have hge := WPO.algGe_of_wpo hwpo (fun _ ↦ P.const f + 1)
  have hle : P.toOrderedAlgebra.eval (fun _ ↦ P.const f + 1)
      (Term.func g ![Term.var x, Term.var x]) ≤
      P.toOrderedAlgebra.eval (fun _ ↦ P.const f + 1) (Term.func f ![Term.var x]) := by
    rcases hge with hlt | heq
    · exact Nat.le_of_lt hlt
    · exact Nat.le_of_eq heq.symm
  simp only [OrderedAlgebra.eval_func, OrderedAlgebra.eval_var, linearInterp_funInterp,
    LinearInterp.evalFun, natFinSum, hcoeff, ↓reduceIte,
    Matrix.cons_val_zero, Matrix.cons_val_succ] at hle
  omega

/-- Parameters of a max/plus interpretation over `ℕ`:
`f_A(x₁, ..., xₙ) = max { c₀, c₁ + d₁ x₁, ..., cₙ + dₙ xₙ }` with `c₀ ∈ ℕ`, `cᵢ ∈ ℤ`, and
`dᵢ ∈ {0, 1}` (`main.tex:608-609`). -/
structure MaxPlusInterp (L : Language.{u, v}) where
  /-- Base constant `c₀ ∈ ℕ` for each function symbol. -/
  const : ∀ {n : ℕ}, L.Functions n → ℕ
  /-- Integer offset `cᵢ ∈ ℤ` for each argument position. -/
  shift : ∀ {n : ℕ}, L.Functions n → Fin n → ℤ
  /-- Coefficient `dᵢ ∈ {0, 1}` (encoded as `Bool`) for each argument position. -/
  coeff : ∀ {n : ℕ}, L.Functions n → Fin n → Bool

/-- Evaluate a max/plus interpretation on an argument tuple in `ℕ`. -/
def MaxPlusInterp.evalFun {L : Language.{u, v}} (P : MaxPlusInterp L) {n : ℕ}
    (f : L.Functions n) (a : Fin n → ℕ) : ℕ :=
  max (P.const f)
    (natFinMax (fun i ↦ Int.toNat (P.shift f i + if P.coeff f i then (a i : ℤ) else 0)))

/-- The ordered `L`-algebra on `(ℕ, >)` determined by a max/plus interpretation `P`. -/
def MaxPlusInterp.toOrderedAlgebra {L : Language.{u, v}} (P : MaxPlusInterp L) :
    OrderedAlgebra L ℕ where
  toStructure := { funMap := fun f a ↦ P.evalFun f a, RelMap := fun _ _ ↦ False }
  gt := fun a b ↦ b < a
  gt_irrefl := Nat.lt_irrefl
  gt_trans := fun hab hbc ↦ Nat.lt_trans hbc hab

/-- Every max/plus interpretation over `ℕ` is well-founded. -/
theorem MaxPlusInterp.isWellFounded {L : Language.{u, v}} (P : MaxPlusInterp L) :
    P.toOrderedAlgebra.IsWellFounded :=
  Nat.lt_wfRel.wf

/-- Every max/plus interpretation over `ℕ` is weakly monotone. -/
theorem MaxPlusInterp.isWeaklyMonotone {L : Language.{u, v}} (P : MaxPlusInterp L) :
    P.toOrderedAlgebra.IsWeaklyMonotone := by
  intro n f a b i hne hgt
  have hle : P.evalFun f b ≤ P.evalFun f a := by
    refine max_le_max (Nat.le_refl _) (natFinMax_mono fun j ↦ ?_)
    by_cases hj : j = i
    · subst hj
      cases P.coeff f j
      · exact Nat.le_refl _
      · simp only [↓reduceIte]
        have hlt : b j < a j := hgt
        exact Int.toNat_le_toNat (by omega)
    · rw [hne j hj]
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr heq.symm

/-- A max/plus interpretation with nonnegative shifts `cᵢ ≥ 0` and all `dᵢ = 1` (`true`) is
simple (`main.tex:610-613`). -/
theorem MaxPlusInterp.isSimple_of_nonneg {L : Language.{u, v}} (P : MaxPlusInterp L)
    (hshift : ∀ {n : ℕ} (f : L.Functions n) (i : Fin n), 0 ≤ P.shift f i)
    (hcoeff : ∀ {n : ℕ} (f : L.Functions n) (i : Fin n), P.coeff f i = true) :
    P.toOrderedAlgebra.IsSimple := by
  intro n f a i
  have hle : a i ≤ P.evalFun f a := by
    have hmax := le_natFinMax
      (fun j ↦ Int.toNat (P.shift f j + if P.coeff f j then (a j : ℤ) else 0)) i
    have hterm : a i ≤ Int.toNat (P.shift f i + if P.coeff f i then (a i : ℤ) else 0) := by
      simp only [hcoeff f i, ↓reduceIte]
      have h0 := hshift f i
      omega
    exact Nat.le_trans hterm (Nat.le_trans hmax (Nat.le_max_right _ _))
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr heq.symm

end InterpretationClasses

end Papers.arxiv_2307_13973
