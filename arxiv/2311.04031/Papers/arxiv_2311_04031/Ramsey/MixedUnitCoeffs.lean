module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Bergsträßer, Moses Ganardi, Anthony
   W. Lin, Georg Zetzsche, "Ramsey Quantifiers in Linear Arithmetics", arXiv:2311.04031,
   https://arxiv.org/abs/2311.04031. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04031.Defs
public import Papers.arxiv_2311_04031.LIRA.Decomposition
public import Papers.arxiv_2311_04031.Ramsey.PresburgerMain
public import Papers.arxiv_2311_04031.Ramsey.RealMain
public import Papers.arxiv_2311_04031.Ramsey.RealMainPolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixed LIRA Ramsey Elimination Construction and Unit-Coefficient Translation

This module constructs the linear-size existential LIRA formula `elimRamseyLIRA` eliminating a
Ramsey quantifier from an arbitrary existential LIRA formula (`main.tex:1741-1809`), proves that
all intermediate `LinAtom` formulas emitted by `decomposeLIRA`, `elimRamseyLIA`, and
`elimRamseyLRA` have unit variable coefficients (`±1`) enabling linear-size embedding back into
`LIRATerm`/`LIRAAtom`, and establishes the linear size bound `size_elimRamseyLIRA_le`:

* `Papers.arxiv_2311_04031.LinExpr.UnitCoeffs`, `unitTermToLIRA`, `unitLinExprToLIRA`,
  `unitLinAtomToLIRA`: unit-coefficient predicate and linear-size translation to `LIRATerm`.
* `Papers.arxiv_2311_04031.mixedLIAInput`, `mixedLRAInput`, `elimRamseyLIRA`: mixed LIRA
  Ramsey-elimination construction combining `decomposeLIRA`, `elimRamseyLIA`, and `elimRamseyLRA`.
* `Papers.arxiv_2311_04031.size_elimRamseyLIRA_le`: linear size bound on `elimRamseyLIRA`.

Semantic equivalence over `ℝ` and `ℚ` is proved in `Ramsey/MixedMain.lean`, and polynomial-time
computability plus `NP`-completeness are proved in `Ramsey/MixedMainPolyTime.lean`.
-/

public section

namespace Papers.arxiv_2311_04031

/-! ### Step 1: Unit-Coefficient Predicate and Translation to `LIRATerm`/`LIRAAtom` -/

/-- Every variable term of a `LinExpr` has coefficient `1` or `-1`. -/
@[expose] def LinExpr.UnitCoeffs (e : LinExpr) : Prop :=
  ∀ p ∈ e.terms, p.1 = 1 ∨ p.1 = -1

/-- Every atom expression has unit variable coefficients. -/
@[expose] def LinAtom.UnitCoeffs : LinAtom → Prop
  | .lt e => e.UnitCoeffs
  | .eq e => e.UnitCoeffs

/-- Every `DecompAtom` expression has unit variable coefficients. -/
@[expose] def DecompAtom.UnitCoeffs : DecompAtom → Prop
  | .lia a => a.UnitCoeffs
  | .lra a => a.UnitCoeffs

/-- Translate a single unit-coefficient term `(c, v)` into a `LIRATerm` using renaming `ren`. -/
@[expose] def unitTermToLIRA (ren : ℕ → ℕ) (p : ℤ × ℕ) : LIRATerm :=
  if p.1 = 1 then .var (ren p.2)
  else if p.1 = -1 then .neg (.var (ren p.2))
  else .const 0

/-- Explicit conditional form of `unitTermToLIRA`. -/
theorem unitTermToLIRA_eq (ren : ℕ → ℕ) (p : ℤ × ℕ) :
    unitTermToLIRA ren p =
      if p.1 = 1 then .var (ren p.2)
      else if p.1 = -1 then .neg (.var (ren p.2))
      else .const 0 := rfl

/-- Translate a unit-coefficient `LinExpr` into a `LIRATerm` under variable renaming `ren`. -/
@[expose] def unitLinExprToLIRA (ren : ℕ → ℕ) (e : LinExpr) : LIRATerm :=
  e.terms.foldl (fun acc p => .add acc (unitTermToLIRA ren p)) (.const e.const)

/-- Explicit fold form of `unitLinExprToLIRA`. -/
theorem unitLinExprToLIRA_eq (ren : ℕ → ℕ) (e : LinExpr) :
    unitLinExprToLIRA ren e =
      e.terms.foldl (fun acc p => .add acc (unitTermToLIRA ren p)) (.const e.const) := rfl

/-- Translate a unit-coefficient `LinAtom` into a `LIRAAtom` under variable renaming `ren`. -/
@[expose] def unitLinAtomToLIRA (ren : ℕ → ℕ) : LinAtom → LIRAAtom
  | .lt e => .lt (unitLinExprToLIRA ren e) (.const 0)
  | .eq e => .eq (unitLinExprToLIRA ren e) (.const 0)

/-- Evaluating `unitLinExprToLIRA ren e` equals evaluating `e` under `val ∘ ren` whenever `e` has
unit variable coefficients. -/
theorem eval_unitLinExprToLIRA {R : Type*} [CommRing R] [LinearOrder R] [FloorRing R]
    (ren : ℕ → ℕ) (val : ℕ → R) {e : LinExpr} (hu : e.UnitCoeffs) :
    (unitLinExprToLIRA ren e).eval val = e.eval (val ∘ ren) := by
  rcases e with ⟨c, terms⟩
  simp only [LinExpr.UnitCoeffs] at hu
  simp only [unitLinExprToLIRA, LinExpr.eval_eq_const_add_sum]
  suffices h : ∀ (init : LIRATerm) (ls : List (ℤ × ℕ)),
      (∀ p ∈ ls, p.1 = 1 ∨ p.1 = -1) →
      (ls.foldl (fun acc p => LIRATerm.add acc (unitTermToLIRA ren p)) init).eval val =
        init.eval val + (ls.map fun p => (p.1 : R) * val (ren p.2)).sum by
    simpa [Function.comp_def] using h (.const c) terms hu
  intro init ls hls
  induction ls generalizing init with
  | nil => simp
  | cons p rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih _ (fun q hq => hls q (List.mem_cons_of_mem _ hq))]
    have hp := hls p (List.mem_cons_self ..)
    simp only [LIRATerm.eval_add,       unitTermToLIRA]
    rcases hp with h1 | hm1
    · rw [h1]
      simp only [↓reduceIte, LIRATerm.eval_var,         Int.cast_one, one_mul]
      ring
    · rw [hm1]
      have hne : (-1 : ℤ) ≠ 1 := by decide
      simp only [hne, ↓reduceIte, LIRATerm.eval_var,         LIRATerm.eval_neg, Int.cast_neg,
        Int.cast_one, neg_mul, one_mul]
      ring

/-- Evaluating `unitLinAtomToLIRA ren a` is equivalent to evaluating `a` under `val ∘ ren`. -/
theorem eval_unitLinAtomToLIRA {R : Type*} [CommRing R] [LinearOrder R] [FloorRing R]
    (ren : ℕ → ℕ) (val : ℕ → R) {a : LinAtom} (hu : a.UnitCoeffs) :
    (unitLinAtomToLIRA ren a).eval val ↔ a.eval (val ∘ ren) := by
  cases a with
  | lt e =>
    simp only [unitLinAtomToLIRA, LIRAAtom.eval_lt, LinAtom.eval_lt,
      LIRATerm.eval_const,         Int.cast_zero,
      eval_unitLinExprToLIRA ren val hu]
  | eq e =>
    simp only [unitLinAtomToLIRA, LIRAAtom.eval_eq,       LinAtom.eval_eq, LIRATerm.eval_const,
      Int.cast_zero,
      eval_unitLinExprToLIRA ren val hu]

/-- Evaluating `φ.map (unitLinAtomToLIRA ren)` agrees with evaluating `φ` under `val ∘ ren`. -/
theorem eval_map_unitLinAtomToLIRA {R : Type*} [CommRing R] [LinearOrder R] [FloorRing R]
    (ren : ℕ → ℕ) (val : ℕ → R) {φ : BoolFormula LinAtom}
    (hu : ∀ a ∈ φ.atoms, a.UnitCoeffs) :
    (φ.map (unitLinAtomToLIRA ren)).eval (LIRAAtom.eval val) ↔
      φ.eval (LinAtom.eval (val ∘ ren)) := by
  rw [BoolFormula.eval_map]
  exact BoolFormula.eval_congr_atoms fun a ha => eval_unitLinAtomToLIRA ren val (hu a ha)

/-- Linear size bound for `unitLinExprToLIRA`. -/
theorem size_unitLinExprToLIRA_le (ren : ℕ → ℕ) (e : LinExpr) :
    (unitLinExprToLIRA ren e).size ≤ 2 * e.size := by
  rcases e with ⟨c, terms⟩
  simp only [unitLinExprToLIRA, LinExpr.size_eq_const_add_sum]
  suffices h : ∀ (init : LIRATerm) (ls : List (ℤ × ℕ)),
      (ls.foldl (fun acc p => LIRATerm.add acc (unitTermToLIRA ren p)) init).size ≤
        init.size + 2 * (ls.map fun p => p.1.natAbs.size + 2).sum by
    have h0 := h (.const c) terms
    simp only [LIRATerm.size_const,       ] at h0
    omega
  intro init ls
  induction ls generalizing init with
  | nil => simp
  | cons p rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hterm : (unitTermToLIRA ren p).size ≤ 2 := by
      simp only [unitTermToLIRA]
      split_ifs <;> simp
    have := ih (.add init (unitTermToLIRA ren p))
    simp only [LIRATerm.size_add,       ] at this
    omega

/-- Linear size bound for `unitLinAtomToLIRA`. -/
theorem size_unitLinAtomToLIRA_le (ren : ℕ → ℕ) (a : LinAtom) :
    (unitLinAtomToLIRA ren a).size ≤ 2 * a.size + 2 := by
  cases a with
  | lt e =>
    have h := size_unitLinExprToLIRA_le ren e
    simp only [unitLinAtomToLIRA, LIRAAtom.size_lt, LIRATerm.size_const,
      LinAtom.size_lt,
        Int.natAbs_zero,
      Nat.size_zero]
    omega
  | eq e =>
    have h := size_unitLinExprToLIRA_le ren e
    simp only [unitLinAtomToLIRA, LIRAAtom.size_eq, LIRATerm.size_const,
        LinAtom.size_eq, Int.natAbs_zero,
      Nat.size_zero]
    omega

/-- Linear size bound for mapping `unitLinAtomToLIRA` over a `BoolFormula`. -/
theorem size_map_unitLinAtomToLIRA_le (ren : ℕ → ℕ) (φ : BoolFormula LinAtom) :
    (φ.map (unitLinAtomToLIRA ren)).size LIRAAtom.size ≤ 4 * φ.size LinAtom.size := by
  induction φ with
  | atom a =>
    have h := size_unitLinAtomToLIRA_le ren a
    simp only [BoolFormula.map_atom, BoolFormula.size_atom]; omega
  | tt => simp
  | ff => simp
  | not _ ih => simp only [BoolFormula.map_not, BoolFormula.size_not]; omega
  | and _ _ ih₁ ih₂ => simp only [BoolFormula.map_and, BoolFormula.size_and]; omega
  | or _ _ ih₁ ih₂ => simp only [BoolFormula.map_or, BoolFormula.size_or]; omega

/-! ### Step 2: Unit-Coefficient Preservation Through Decomposition and Ramsey Elimination -/

private theorem mem_fst_of_mem_zipIdx {α : Type*} {l : List α} {p : α × ℕ}
    (h : p ∈ l.zipIdx) : p.1 ∈ l := by
  rw [List.mem_iff_getElem] at h
  obtain ⟨j, hj, hget⟩ := h
  simp only [List.length_zipIdx] at hj
  simp only [List.getElem_zipIdx, zero_add] at hget
  rw [← hget]
  exact List.getElem_mem hj

private theorem unitCoeffs_neg {e : LinExpr} (h : e.UnitCoeffs) : e.neg.UnitCoeffs := by
  intro p hp
  simp only [LinExpr.neg_terms, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  rcases h q hq with h1 | hm1 <;> [exact Or.inr (by omega); exact Or.inl (by omega)]

private theorem unitCoeffs_add {e₁ e₂ : LinExpr} (h₁ : e₁.UnitCoeffs) (h₂ : e₂.UnitCoeffs) :
    (e₁.add e₂).UnitCoeffs := by
  intro p hp
  simp only [LinExpr.add_terms, List.mem_append] at hp
  exact hp.elim (h₁ p) (h₂ p)

private theorem unitCoeffs_sub {e₁ e₂ : LinExpr} (h₁ : e₁.UnitCoeffs) (h₂ : e₂.UnitCoeffs) :
    (e₁.sub e₂).UnitCoeffs :=
  unitCoeffs_add h₁ (unitCoeffs_neg h₂)

private theorem unitCoeffs_var (v : ℕ) : (LinExpr.var v).UnitCoeffs := by
  intro p hp; simp only [LinExpr.var_terms,
    List.mem_singleton] at hp; subst hp; exact Or.inl rfl

private theorem unitCoeffs_zero : LinExpr.zero.UnitCoeffs := by
  intro p hp; simp at hp

private theorem unitCoeffs_ofConst (c : ℤ) : (LinExpr.ofConst c).UnitCoeffs := by
  intro p hp; simp at hp

private theorem unitCoeffs_conjList {α : Type} {P : α → Prop} {ls : List (BoolFormula α)}
    (h : ∀ φ ∈ ls, ∀ a ∈ φ.atoms, P a) :
    ∀ a ∈ (BoolFormula.conjList ls).atoms, P a := by
  induction ls with
  | nil => intro a ha; simp at ha
  | cons φ rest ih =>
    cases rest with
    | nil => exact h φ (List.mem_cons_self ..)
    | cons ψ rs =>
      intro a ha
      simp only [        BoolFormula.conjList_cons_cons,           BoolFormula.atoms_and,
            List.mem_append] at ha
      rcases ha with ha | ha
      · exact h φ (List.mem_cons_self ..) a ha
      · exact ih (fun χ hχ => h χ (List.mem_cons_of_mem _ hχ)) a ha

private theorem unitCoeffs_disjList {α : Type} {P : α → Prop} {ls : List (BoolFormula α)}
    (h : ∀ φ ∈ ls, ∀ a ∈ φ.atoms, P a) :
    ∀ a ∈ (BoolFormula.disjList ls).atoms, P a := by
  induction ls with
  | nil => intro a ha; simp at ha
  | cons φ rest ih =>
    cases rest with
    | nil => exact h φ (List.mem_cons_self ..)
    | cons ψ rs =>
      intro a ha
      simp only [        BoolFormula.disjList_cons_cons,           BoolFormula.atoms_or,
            List.mem_append] at ha
      rcases ha with ha | ha
      · exact h φ (List.mem_cons_self ..) a ha
      · exact ih (fun χ hχ => h χ (List.mem_cons_of_mem _ hχ)) a ha

private theorem atoms_mem_bind {α β : Type} {f : α → BoolFormula β} {φ : BoolFormula α} {b : β}
    (hb : b ∈ (φ.bind f).atoms) : ∃ a ∈ φ.atoms, b ∈ (f a).atoms := by
  induction φ with
  | atom a => exact ⟨a, by simp, hb⟩
  | tt => simp at hb
  | ff => simp at hb
  | not _ ih => exact ih hb
  | and _ _ ih₁ ih₂ =>
    simp only [      BoolFormula.bind_and,         BoolFormula.atoms_and,
          List.mem_append] at hb ⊢
    rcases hb with h | h
    · obtain ⟨a, ha, hb'⟩ := ih₁ h; exact ⟨a, Or.inl ha, hb'⟩
    · obtain ⟨a, ha, hb'⟩ := ih₂ h; exact ⟨a, Or.inr ha, hb'⟩
  | or _ _ ih₁ ih₂ =>
    simp only [      BoolFormula.bind_or,           BoolFormula.atoms_or, List.mem_append] at hb ⊢
    rcases hb with h | h
    · obtain ⟨a, ha, hb'⟩ := ih₁ h; exact ⟨a, Or.inl ha, hb'⟩
    · obtain ⟨a, ha, hb'⟩ := ih₂ h; exact ⟨a, Or.inr ha, hb'⟩

private theorem atoms_mem_toNNF {α : Type} {pol : Bool} {φ : BoolFormula α} {p : Bool × α}
    (hp : p ∈ (φ.toNNF pol).atoms) : p.2 ∈ φ.atoms := by
  induction φ generalizing pol with
  | atom a =>
    simp only [BoolFormula.toNNF_atom,       BoolFormula.atoms_atom,
          List.mem_singleton] at hp
    rw [hp]; simp
  | tt => cases pol <;> simp at hp
  | ff => cases pol <;> simp at hp
  | not _ ih => exact ih hp
  | and _ _ ih₁ ih₂ =>
    cases pol <;>
      simp only [        BoolFormula.toNNF_and, Bool.false_eq_true,
          ↓reduceIte,             BoolFormula.atoms_and, BoolFormula.atoms_or,
        List.mem_append] at hp ⊢ <;>
      exact hp.elim (fun h => Or.inl (ih₁ h)) (fun h => Or.inr (ih₂ h))
  | or _ _ ih₁ ih₂ =>
    cases pol <;>
      simp only [        BoolFormula.toNNF_or, Bool.false_eq_true,
          ↓reduceIte,             BoolFormula.atoms_and, BoolFormula.atoms_or,
        List.mem_append] at hp ⊢ <;>
      exact hp.elim (fun h => Or.inl (ih₁ h)) (fun h => Or.inr (ih₂ h))

private theorem atoms_mem_map {α β : Type} {f : α → β} {φ : BoolFormula α} {b : β}
    (hb : b ∈ (φ.map f).atoms) : ∃ a ∈ φ.atoms, f a = b := by
  induction φ with
  | atom a =>
    simp at hb
    exact ⟨a, by simp, hb.symm⟩
  | tt => simp at hb
  | ff => simp at hb
  | not _ ih => exact ih hb
  | and _ _ ih₁ ih₂ =>
    simp only [      BoolFormula.map_and,         BoolFormula.atoms_and,
          List.mem_append] at hb ⊢
    rcases hb with h | h
    · obtain ⟨a, ha, rfl⟩ := ih₁ h; exact ⟨a, Or.inl ha, rfl⟩
    · obtain ⟨a, ha, rfl⟩ := ih₂ h; exact ⟨a, Or.inr ha, rfl⟩
  | or _ _ ih₁ ih₂ =>
    simp only [      BoolFormula.map_or,           BoolFormula.atoms_or, List.mem_append] at hb ⊢
    rcases hb with h | h
    · obtain ⟨a, ha, rfl⟩ := ih₁ h; exact ⟨a, Or.inl ha, rfl⟩
    · obtain ⟨a, ha, rfl⟩ := ih₂ h; exact ⟨a, Or.inr ha, rfl⟩

private theorem atoms_mem_mapAtomsIdx {α β : Type} {f : ℕ → α → β} {φ : BoolFormula α} {b : β}
    (hb : b ∈ (φ.mapAtomsIdx f).atoms) : ∃ k a, f k a = b := by
  suffices h : ∀ idx, b ∈ (φ.mapAtomsIdxAux f idx).2.atoms → ∃ k a, f k a = b from h 0 hb
  clear hb
  induction φ with
  | atom a =>
    intro idx hb
    simp at hb
    exact ⟨idx, a, hb.symm⟩
  | tt => intro _ hb; simp at hb
  | ff => intro _ hb; simp at hb
  | not _ ih => intro idx hb; exact ih idx hb
  | and _ _ ih₁ ih₂ =>
    intro idx hb
    simp only [      BoolFormula.mapAtomsIdxAux_and,
          BoolFormula.atoms_and,             List.mem_append] at hb
    exact hb.elim (ih₁ idx) (ih₂ _)
  | or _ _ ih₁ ih₂ =>
    intro idx hb
    simp only [        BoolFormula.mapAtomsIdxAux_or,           BoolFormula.atoms_or,
            List.mem_append] at hb
    exact hb.elim (ih₁ idx) (ih₂ _)

/-- Every atom emitted by `decomposeLIRA` has unit variable coefficients. -/
theorem unitCoeffs_decomposeLIRA (φ : ExLIRAFormula) :
    ∀ a ∈ (decomposeLIRA φ).body.atoms, a.UnitCoeffs := by
  have hfrac : ∀ v, ∀ a ∈ (fracBoundFormula v).atoms, a.UnitCoeffs := by
    intro v a ha
    simp only [atoms_fracBoundFormula, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;>
      (intro p hp; simp only [LinExpr.var_terms,
        List.mem_singleton] at hp; subst hp; exact Or.inl rfl)
  have hsort : ∀ b v, ∀ a ∈ (sortConstrFormula b v).atoms, a.UnitCoeffs := by
    intro b v a ha
    cases b
    · exact hfrac v a (by simpa [atoms_sortConstrFormula] using ha)
    · simp only [atoms_sortConstrFormula, ↓reduceIte, List.mem_singleton] at ha
      subst ha; exact unitCoeffs_var v
  have hflat : ∀ numOrig nextVar (t : LIRATerm),
      ∀ c ∈ (flattenTermAux numOrig nextVar t).2.2, ∀ a ∈ c.atoms, a.UnitCoeffs := by
    intro numOrig nextVar t
    induction t generalizing nextVar with
    | const c =>
      intro f hf a ha
      simp only [flattenTermAux_const, List.mem_singleton] at hf; subst hf
      simp only [atoms_varConstFormula, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;>
        (intro p hp; simp only [LinExpr.var_terms,
          List.mem_singleton] at hp; subst hp; exact Or.inl rfl)
    | var v =>
      intro f hf
      simp only [flattenTermAux_var] at hf
      split_ifs at hf
      · simp at hf
      · simp only [List.mem_singleton] at hf; subst hf
        intro a ha
        simp only [atoms_varConstFormula, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;>
          (intro p hp; simp only [LinExpr.var_terms, List.mem_singleton] at hp;
           subst hp; exact Or.inl rfl)
    | add t₁ t₂ ih₁ ih₂ =>
      intro f hf a ha
      simp only [flattenTermAux_add] at hf
      rcases h2 : flattenTermAux numOrig nextVar t₂ with ⟨u₂, nv₂, cs₂⟩
      rcases h1 : flattenTermAux numOrig nv₂ t₁ with ⟨u₁, nv₁, cs₁⟩
      rw [h2, h1] at hf
      simp only [List.mem_cons, List.mem_append] at hf
      rcases hf with rfl | hmem | hmem
      · simp only [atoms_varAddFormula, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at ha
        rcases ha with ha | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hfrac _ a ha
        · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> exact Or.inl rfl
        · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl <;> simp
        · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl <;> simp
        · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> exact Or.inl rfl
        · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl <;> simp
        · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl <;> simp
      · exact ih₁ nv₂ f (by rw [h1]; exact hmem) a ha
      · exact ih₂ nextVar f (by rw [h2]; exact hmem) a ha
    | neg t ih =>
      intro f hf a ha
      simp only [flattenTermAux_neg] at hf
      rcases h1 : flattenTermAux numOrig nextVar t with ⟨u₁, nv₁, cs₁⟩
      rw [h1] at hf
      simp only [List.mem_cons] at hf
      rcases hf with rfl | hmem
      · simp only [atoms_varNegFormula, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at ha
        rcases ha with ha | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hfrac _ a ha
        · exact unitCoeffs_var _
        · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> exact Or.inl rfl
        · exact unitCoeffs_var _
        · exact unitCoeffs_var _
        · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> exact Or.inl rfl
        · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> exact Or.inl rfl
      · exact ih nextVar f (by rw [h1]; exact hmem) a ha
    | floor t ih =>
      intro f hf a ha
      simp only [flattenTermAux_floor] at hf
      rcases h1 : flattenTermAux numOrig nextVar t with ⟨u₁, nv₁, cs₁⟩
      rw [h1] at hf
      simp only [List.mem_cons] at hf
      rcases hf with rfl | hmem
      · simp only [atoms_varFloorFormula, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> simp
        · exact unitCoeffs_var _
      · exact ih nextVar f (by rw [h1]; exact hmem) a ha
  have hbody : ∀ numOrig nextVar (ψ : BoolFormula LIRAAtom),
      (∀ c ∈ (decompBodyAux numOrig nextVar ψ).2.1, ∀ a ∈ c.atoms, a.UnitCoeffs) ∧
      (∀ a ∈ (decompBodyAux numOrig nextVar ψ).2.2.atoms, a.UnitCoeffs) := by
    intro numOrig nextVar ψ
    induction ψ generalizing nextVar with
    | atom at_ =>
      cases at_ with
      | lt t₁ t₂ =>
        simp only [decompBodyAux_atom_lt]
        rcases h1 : flattenTermAux numOrig nextVar t₁ with ⟨u₁, nv₁, cs₁⟩
        rcases h2 : flattenTermAux numOrig nv₁ t₂ with ⟨u₂, nv₂, cs₂⟩
        refine ⟨fun c hc a ha => ?_, fun a ha => ?_⟩
        · simp only [List.mem_append] at hc
          rcases hc with hc | hc
          · exact hflat numOrig nv₁ t₂ c (by rw [h2]; exact hc) a ha
          · exact hflat numOrig nextVar t₁ c (by rw [h1]; exact hc) a ha
        · simp only [atoms_ltDecompFormula, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl <;>
            (intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp;
             rcases hp with rfl | rfl <;> simp)
      | eq t₁ t₂ =>
        simp only [decompBodyAux_atom_eq]
        rcases h1 : flattenTermAux numOrig nextVar t₁ with ⟨u₁, nv₁, cs₁⟩
        rcases h2 : flattenTermAux numOrig nv₁ t₂ with ⟨u₂, nv₂, cs₂⟩
        refine ⟨fun c hc a ha => ?_, fun a ha => ?_⟩
        · simp only [List.mem_append] at hc
          rcases hc with hc | hc
          · exact hflat numOrig nv₁ t₂ c (by rw [h2]; exact hc) a ha
          · exact hflat numOrig nextVar t₁ c (by rw [h1]; exact hc) a ha
        · simp only [atoms_eqDecompFormula, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;>
            (intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp;
             rcases hp with rfl | rfl <;> simp)
    | tt => simp
    | ff => simp
    | not ψ ih =>
      simp only [        decompBodyAux_not]
      rcases h1 : decompBodyAux numOrig nextVar ψ with ⟨nv, cs, out⟩
      have hi := ih nextVar; rw [h1] at hi; exact hi
    | and ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [        decompBodyAux_and]
      rcases h1 : decompBodyAux numOrig nextVar ψ₁ with ⟨nv₁, cs₁, out₁⟩
      rcases h2 : decompBodyAux numOrig nv₁ ψ₂ with ⟨nv₂, cs₂, out₂⟩
      have hi₁ := ih₁ nextVar; rw [h1] at hi₁
      have hi₂ := ih₂ nv₁; rw [h2] at hi₂
      refine ⟨fun c hc a ha => ?_, fun a ha => ?_⟩
      · rcases List.mem_append.mp hc with hc | hc
        · exact hi₂.1 c hc a ha
        · exact hi₁.1 c hc a ha
      · simp only [        BoolFormula.atoms_and,           List.mem_append] at ha
        exact ha.elim (hi₁.2 a) (hi₂.2 a)
    | or ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [        decompBodyAux_or]
      rcases h1 : decompBodyAux numOrig nextVar ψ₁ with ⟨nv₁, cs₁, out₁⟩
      rcases h2 : decompBodyAux numOrig nv₁ ψ₂ with ⟨nv₂, cs₂, out₂⟩
      have hi₁ := ih₁ nextVar; rw [h1] at hi₁
      have hi₂ := ih₂ nv₁; rw [h2] at hi₂
      refine ⟨fun c hc a ha => ?_, fun a ha => ?_⟩
      · rcases List.mem_append.mp hc with hc | hc
        · exact hi₂.1 c hc a ha
        · exact hi₁.1 c hc a ha
      · simp only [        BoolFormula.atoms_or,           List.mem_append] at ha
        exact ha.elim (hi₁.2 a) (hi₂.2 a)
  intro a ha
  simp only [    decomposeLIRA_body,       BoolFormula.atoms_and,         List.mem_append] at ha
  have hb := hbody (φ.freeSorts.length + φ.boundSorts.length)
    (φ.freeSorts.length + φ.boundSorts.length) φ.body
  rcases ha with ha | ha | ha
  · exact hb.2 a ha
  · refine unitCoeffs_conjList (fun ψ hψ => ?_) a ha
    rw [List.mem_map] at hψ
    obtain ⟨p, _, rfl⟩ := hψ
    exact hsort p.1 p.2
  · exact unitCoeffs_conjList hb.1 a ha

private theorem unitCoeffs_liaRExpr {d' base : ℕ} {e : LinExpr} (h : e.UnitCoeffs) :
    (liaRExpr d' base e).UnitCoeffs := by
  intro p hp
  simp only [liaRExpr_terms, List.mem_filterMap] at hp
  obtain ⟨q, hq, hsome⟩ := hp
  split_ifs at hsome
  cases hsome
  exact h q hq

private theorem unitCoeffs_liaSExpr {d' base : ℕ} {e : LinExpr} (h : e.UnitCoeffs) :
    (liaSExpr d' base e).UnitCoeffs := by
  intro p hp
  simp only [liaSExpr_terms, List.mem_filterMap] at hp
  obtain ⟨q, hq, hsome⟩ := hp
  split_ifs at hsome
  cases hsome
  rcases h q hq with h1 | hm1 <;> [exact Or.inr (by omega); exact Or.inl (by omega)]

private theorem unitCoeffs_liaTZExpr {d' m : ℕ} {e : LinExpr} (h : e.UnitCoeffs) :
    (liaTZExpr d' m e).UnitCoeffs := by
  intro p hp
  simp only [liaTZExpr_terms, List.mem_filterMap] at hp
  obtain ⟨q, hq, hsome⟩ := hp
  split_ifs at hsome
  cases hsome
  rcases h q hq with h1 | hm1 <;> [exact Or.inr (by omega); exact Or.inl (by omega)]

private theorem unitCoeffs_ramseySubstBody {inp : RamseyLinInput}
    (h : ∀ a ∈ inp.body.atoms, a.UnitCoeffs) :
    ∀ a ∈ (ramseySubstBody inp).atoms, a.UnitCoeffs := by
  have hsubExpr : ∀ {e : LinExpr}, e.UnitCoeffs →
      (ramseySubstExpr inp.dim inp.numFree inp.numBound e).UnitCoeffs := by
    intro e he p hp
    simp only [ramseySubstExpr_terms, List.mem_flatMap] at hp
    obtain ⟨q, hq, hqp⟩ := hp
    have hq1 := he q hq
    split_ifs at hqp
    · simp only [List.mem_singleton] at hqp; subst hqp; exact hq1
    · simp only [List.mem_singleton] at hqp; subst hqp; exact hq1
    · simp only [List.mem_singleton] at hqp; subst hqp; exact hq1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hqp
      rcases hqp with rfl | rfl <;> exact hq1
    · simp at hqp
  intro a ha
  simp only [ramseySubstBody_eq,     BoolFormula.atoms_and,       List.mem_append] at ha
  rcases ha with ha | ha
  · obtain ⟨a₀, ha₀, rfl⟩ := atoms_mem_map ha
    cases a₀ with
    | lt e => exact hsubExpr (h _ ha₀)
    | eq e => exact hsubExpr (h _ ha₀)
  · refine unitCoeffs_disjList (fun ψ hψ => ?_) a ha
    rw [List.mem_map] at hψ
    obtain ⟨l, _, rfl⟩ := hψ
    intro a' ha'
    simp only [BoolFormula.atoms_atom,       BoolFormula.atoms_or,
        List.mem_append, List.mem_singleton] at ha'
    rcases ha' with rfl | rfl <;> exact unitCoeffs_sub (unitCoeffs_var _) (unitCoeffs_var _)

/-- `elimRamseyLIA` preserves unit variable coefficients. -/
theorem unitCoeffs_elimRamseyLIA {inp : RamseyLinInput}
    (h : ∀ a ∈ inp.body.atoms, a.UnitCoeffs) :
    ∀ a ∈ (elimRamseyLIA inp).body.atoms, a.UnitCoeffs := by
  have hpos : ∀ e ∈ (ramseyLIAPosBody inp).atoms, e.UnitCoeffs := by
    intro e he
    obtain ⟨p, hp, hpe⟩ := atoms_mem_bind he
    have ha := unitCoeffs_ramseySubstBody h p.2 (atoms_mem_toNNF hp)
    rcases p with ⟨pol, a⟩
    cases pol <;> cases a with
    | lt e₀ =>
      simp only [liaPosAtom_true_lt, liaPosAtom_false_lt,         BoolFormula.atoms_atom,
        List.mem_singleton] at hpe
      subst hpe
      first | exact ha | exact unitCoeffs_neg ha
    | eq e₀ =>
      simp only [liaPosAtom_true_eq, liaPosAtom_false_eq,
        BoolFormula.atoms_atom,           BoolFormula.atoms_and, BoolFormula.atoms_or,
          List.mem_singleton,
            List.mem_append] at hpe
      rcases hpe with rfl | rfl
      · exact ha
      · exact unitCoeffs_neg ha
  have hbool : ∀ v a, a ∈ (mkBoolDom v).atoms → a.UnitCoeffs := by
    intro v a ha
    simp only [atoms_mkBoolDom, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;>
      exact unitCoeffs_sub (unitCoeffs_var _) (unitCoeffs_ofConst _)
  have htheta : ∀ m d' k a, a ∈ (liaThetaAtom m d' k).atoms → a.UnitCoeffs := by
    intro m d' k a ha
    simp only [atoms_liaThetaAtom, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at ha
    rcases ha with ha | ha | (rfl | rfl) | rfl
    · exact hbool _ a ha
    · exact hbool _ a ha
    · exact unitCoeffs_sub (unitCoeffs_var _) unitCoeffs_zero
    · exact unitCoeffs_sub (unitCoeffs_var _) (unitCoeffs_var _)
    · exact unitCoeffs_sub (unitCoeffs_var _) (unitCoeffs_ofConst _)
  have hgam : ∀ m d' k e, e.UnitCoeffs → ∀ a ∈ (liaGammaAtom m d' k e).atoms, a.UnitCoeffs := by
    intro m d' k e he a ha
    simp only [atoms_liaGammaAtom, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact unitCoeffs_sub (unitCoeffs_var _) (unitCoeffs_ofConst _)
    · exact unitCoeffs_sub (unitCoeffs_var _) unitCoeffs_zero
    · exact unitCoeffs_sub (unitCoeffs_var _) (unitCoeffs_liaRExpr he)
    · exact unitCoeffs_sub unitCoeffs_zero (unitCoeffs_liaRExpr he)
    · exact unitCoeffs_sub (unitCoeffs_var _) unitCoeffs_zero
    · exact unitCoeffs_sub (unitCoeffs_add (unitCoeffs_liaSExpr he) (unitCoeffs_liaTZExpr he))
        (unitCoeffs_var _)
    · exact unitCoeffs_sub (unitCoeffs_liaSExpr he) unitCoeffs_zero
    · exact unitCoeffs_sub (unitCoeffs_var _) (unitCoeffs_ofConst _)
    · exact unitCoeffs_sub unitCoeffs_zero (unitCoeffs_liaSExpr he)
  intro a ha
  simp only [elimRamseyLIA_body,
      BoolFormula.atoms_and, List.mem_append] at ha
  rcases ha with ha | ha | ha | ha | ha
  · obtain ⟨k, _, rfl⟩ := atoms_mem_mapAtomsIdx ha
    exact unitCoeffs_sub (unitCoeffs_var _) (unitCoeffs_ofConst _)
  · refine unitCoeffs_conjList (fun ψ hψ => ?_) a ha
    rw [List.mem_map] at hψ; obtain ⟨_, _, rfl⟩ := hψ; exact hbool _
  · refine unitCoeffs_conjList (fun ψ hψ => ?_) a ha
    rw [List.mem_map] at hψ; obtain ⟨_, _, rfl⟩ := hψ; exact htheta _ _ _
  · refine unitCoeffs_disjList (fun ψ hψ => ?_) a ha
    rw [List.mem_map] at hψ; obtain ⟨_, _, rfl⟩ := hψ
    intro a' ha'; simp only [BoolFormula.atoms_atom,       BoolFormula.atoms_not,
      List.mem_singleton] at ha'; subst ha'
    exact unitCoeffs_sub (unitCoeffs_var _) unitCoeffs_zero
  · refine unitCoeffs_conjList (fun ψ hψ => ?_) a ha
    rw [List.mem_map] at hψ
    obtain ⟨p, hp, rfl⟩ := hψ
    exact hgam _ _ _ p.1 (hpos p.1 (mem_fst_of_mem_zipIdx hp))

/-- `elimRamseyLRA` preserves unit variable coefficients. -/
theorem unitCoeffs_elimRamseyLRA {inp : RamseyLinInput}
    (h : ∀ a ∈ inp.body.atoms, a.UnitCoeffs) :
    ∀ a ∈ (elimRamseyLRA inp).body.atoms, a.UnitCoeffs := by
  have hpos : ∀ a ∈ (ramseyLRAPosBody inp).atoms, a.UnitCoeffs := by
    intro a ha
    obtain ⟨p, hp, hpa⟩ := atoms_mem_bind ha
    have ha₀ := unitCoeffs_ramseySubstBody h p.2 (atoms_mem_toNNF hp)
    rcases p with ⟨pol, a₀⟩
    cases pol with
    | true =>
      simp only [lraPosAtom_true, BoolFormula.atoms_atom,
          List.mem_singleton] at hpa
      rwa [hpa]
    | false =>
      cases a₀ with
      | lt e₀ =>
        simp only [lraPosAtom_false_lt,           BoolFormula.atoms_atom,
          BoolFormula.atoms_or, List.mem_append,
              List.mem_singleton] at hpa
        rcases hpa with rfl | rfl
        · exact ha₀
        · exact unitCoeffs_neg ha₀
      | eq e₀ =>
        simp only [lraPosAtom_false_eq,
          BoolFormula.atoms_atom,             BoolFormula.atoms_or, List.mem_append,
              List.mem_singleton] at hpa
        rcases hpa with rfl | rfl
        · exact ha₀
        · exact unitCoeffs_neg ha₀
  have heqInt : ∀ v c a, a ∈ (mkEqInt v c).atoms → a.UnitCoeffs := by
    intro v c a ha
    simp only [mkEqInt_eq, BoolFormula.atoms_atom,               List.mem_singleton] at ha
    subst ha
    exact unitCoeffs_sub (unitCoeffs_var _) (unitCoeffs_ofConst _)
  have hdom5 : ∀ v a, a ∈ (mkDom5 v).atoms → a.UnitCoeffs := by
    intro v a ha
    simp only [mkDom5_eq,       BoolFormula.atoms_or,         List.mem_append] at ha
    rcases ha with ha | ha | ha | ha | ha <;> exact heqInt _ _ a ha
  have hdom4 : ∀ v a, a ∈ (mkDom4 v).atoms → a.UnitCoeffs := by
    intro v a ha
    simp only [mkDom4_eq,       BoolFormula.atoms_or,         List.mem_append] at ha
    rcases ha with ha | ha | ha | ha <;> exact heqInt _ _ a ha
  have htheta : ∀ m d' k a₀, a₀.UnitCoeffs →
      ∀ a ∈ (lraThetaAtom m d' k a₀).atoms, a.UnitCoeffs := by
    intro m d' k a₀ ha₀ a ha
    cases a₀ with
    | eq _ => simp at ha
    | lt e =>
      exact all_atoms_lraThetaLt (P := LinAtom.UnitCoeffs) m d' k e
        (fun v c => unitCoeffs_sub (unitCoeffs_var v) (unitCoeffs_ofConst c))
        (unitCoeffs_sub (unitCoeffs_var _)
          (unitCoeffs_add (unitCoeffs_var _) (unitCoeffs_liaTZExpr ha₀)))
        (unitCoeffs_sub (unitCoeffs_add (unitCoeffs_var _) (unitCoeffs_liaTZExpr ha₀))
          (unitCoeffs_var _)) a ha
  have hgam : ∀ m d' k a₀, a₀.UnitCoeffs → ∀ a ∈ (lraGammaAtom m d' k a₀).atoms, a.UnitCoeffs := by
    intro m d' k a₀ ha₀ a ha
    cases a₀ with
    | lt e =>
      exact all_atoms_lraGammaLt (P := LinAtom.UnitCoeffs) m d' k e
        (fun v c => unitCoeffs_sub (unitCoeffs_var v) (unitCoeffs_ofConst c))
        (fun _ _ => unitCoeffs_sub (unitCoeffs_liaRExpr ha₀) (unitCoeffs_var _))
        (fun _ => unitCoeffs_sub (unitCoeffs_liaRExpr ha₀) unitCoeffs_zero)
        (fun _ => unitCoeffs_sub (unitCoeffs_liaRExpr ha₀) unitCoeffs_zero)
        (fun _ => unitCoeffs_sub unitCoeffs_zero (unitCoeffs_liaRExpr ha₀))
        (fun _ _ => unitCoeffs_sub (unitCoeffs_liaSExpr ha₀) (unitCoeffs_var _))
        (fun _ => unitCoeffs_sub (unitCoeffs_liaSExpr ha₀) unitCoeffs_zero)
        (fun _ => unitCoeffs_sub (unitCoeffs_liaSExpr ha₀) unitCoeffs_zero)
        (fun _ => unitCoeffs_sub unitCoeffs_zero (unitCoeffs_liaSExpr ha₀)) a ha
    | eq e =>
      exact all_atoms_lraGammaEq (P := LinAtom.UnitCoeffs) m d' k e
        (fun v c => unitCoeffs_sub (unitCoeffs_var v) (unitCoeffs_ofConst c))
        (fun _ => unitCoeffs_sub (unitCoeffs_liaRExpr ha₀) unitCoeffs_zero)
        (fun _ => unitCoeffs_sub (unitCoeffs_liaSExpr ha₀) unitCoeffs_zero)
        (unitCoeffs_sub (unitCoeffs_sub (unitCoeffs_liaRExpr ha₀) (unitCoeffs_liaSExpr ha₀))
          (unitCoeffs_liaTZExpr ha₀)) a ha
  have hbool : ∀ v a, a ∈ (mkBoolDom v).atoms → a.UnitCoeffs := by
    intro v a ha
    simp only [atoms_mkBoolDom, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;>
      exact unitCoeffs_sub (unitCoeffs_var _) (unitCoeffs_ofConst _)
  intro a ha
  simp only [elimRamseyLRA_body,
      BoolFormula.atoms_and, List.mem_append] at ha
  rcases ha with ha | ha | ha | ha | ha
  · obtain ⟨k, _, rfl⟩ := atoms_mem_mapAtomsIdx ha
    exact unitCoeffs_sub (unitCoeffs_var _) (unitCoeffs_ofConst _)
  · refine unitCoeffs_conjList (fun ψ hψ => ?_) a ha
    rw [List.mem_map] at hψ; obtain ⟨_, _, rfl⟩ := hψ; exact hbool _
  · refine unitCoeffs_conjList (fun ψ hψ => ?_) a ha
    rw [List.mem_map] at hψ; obtain ⟨p, hp, rfl⟩ := hψ
    exact htheta _ _ _ p.1 (hpos p.1 (mem_fst_of_mem_zipIdx hp))
  · refine unitCoeffs_disjList (fun ψ hψ => ?_) a ha
    rw [List.mem_map] at hψ; obtain ⟨_, _, rfl⟩ := hψ
    intro a' ha'; simp only [BoolFormula.atoms_atom,       BoolFormula.atoms_not,
      List.mem_singleton] at ha'; subst ha'
    exact unitCoeffs_sub (unitCoeffs_var _) unitCoeffs_zero
  · refine unitCoeffs_conjList (fun ψ hψ => ?_) a ha
    rw [List.mem_map] at hψ; obtain ⟨p, hp, rfl⟩ := hψ
    exact hgam _ _ _ p.1 (hpos p.1 (mem_fst_of_mem_zipIdx hp))

/-! ### Step 3: Constructing `elimRamseyLIRA` (`main.tex:1747-1783`) -/

/-- Shift bound-variable indices `≥ nFree` upward by `shift` in a `LinExpr`. -/
@[expose] def shiftBoundExpr (nFree shift : ℕ) (e : LinExpr) : LinExpr :=
  ⟨e.const, e.terms.map fun p => (p.1, if p.2 < nFree then p.2 else p.2 + shift)⟩

/-- Shift bound-variable indices `≥ nFree` upward by `shift` in a `LinAtom`. -/
@[expose] def shiftBoundAtom (nFree shift : ℕ) : LinAtom → LinAtom
  | .lt e => .lt (shiftBoundExpr nFree shift e)
  | .eq e => .eq (shiftBoundExpr nFree shift e)

/-- Guarded atom clause `q_k = 1 → ±a'` for either the LIA (`isLia = true`) or LRA
(`isLia = false`) subformula (`main.tex:1765-1771`). -/
@[expose] def mkMixedSplitAtom (isLia : Bool) (d m N k : ℕ) (p : Bool × DecompAtom) :
    BoolFormula LinAtom :=
  let qVar := 2 * d + m + k
  let wrap (a : LinAtom) : BoolFormula LinAtom :=
    let a' := shiftBoundAtom (2 * d + m) N a
    BoolFormula.imp (.atom (LinAtom.mkEq (.var qVar) (.ofConst 1)))
      (if p.1 then .atom a' else .not (.atom a'))
  match isLia, p.2 with
  | true, .lia a => wrap a
  | false, .lra a => wrap a
  | _, _ => .tt

@[simp] theorem mkMixedSplitAtom_true_lia (d m N k : ℕ) (pol : Bool) (a : LinAtom) :
    mkMixedSplitAtom true d m N k (pol, .lia a) =
      BoolFormula.imp (.atom (LinAtom.mkEq (.var (2 * d + m + k)) (.ofConst 1)))
        (if pol then .atom (shiftBoundAtom (2 * d + m) N a)
         else .not (.atom (shiftBoundAtom (2 * d + m) N a))) := rfl
@[simp] theorem mkMixedSplitAtom_true_lra (d m N k : ℕ) (pol : Bool) (a : LinAtom) :
    mkMixedSplitAtom true d m N k (pol, .lra a) = .tt := rfl
@[simp] theorem mkMixedSplitAtom_false_lia (d m N k : ℕ) (pol : Bool) (a : LinAtom) :
    mkMixedSplitAtom false d m N k (pol, .lia a) = .tt := rfl
@[simp] theorem mkMixedSplitAtom_false_lra (d m N k : ℕ) (pol : Bool) (a : LinAtom) :
    mkMixedSplitAtom false d m N k (pol, .lra a) =
      BoolFormula.imp (.atom (LinAtom.mkEq (.var (2 * d + m + k)) (.ofConst 1)))
        (if pol then .atom (shiftBoundAtom (2 * d + m) N a)
         else .not (.atom (shiftBoundAtom (2 * d + m) N a))) := rfl

/-- Underlying `ExLIRAFormula` passed to `decomposeLIRA` for `inp : RamseyLIRAInput`. -/
@[expose, simps] def mixedOrigEx (inp : RamseyLIRAInput) : ExLIRAFormula :=
  { freeSorts := inp.dimSorts ++ inp.dimSorts ++ inp.freeSorts
    boundSorts := inp.boundSorts
    body := inp.body }

/-- Decomposed NNF body of `mixedOrigEx inp`. -/
@[expose] def mixedDecompNNF (inp : RamseyLIRAInput) : BoolFormula (Bool × DecompAtom) :=
  (decomposeLIRA (mixedOrigEx inp)).body.toNNF true

/-- Explicit formula for `mixedDecompNNF`. -/
theorem mixedDecompNNF_eq (inp : RamseyLIRAInput) :
    mixedDecompNNF inp = (decomposeLIRA (mixedOrigEx inp)).body.toNNF true := rfl

/-- Pure LIA `RamseyLinInput` extracted from `inp` (`main.tex:1779`). -/
@[expose, simps] def mixedLIAInput (inp : RamseyLIRAInput) : RamseyLinInput :=
  let d := inp.dimSorts.length
  let m := inp.freeSorts.length
  let dec := decomposeLIRA (mixedOrigEx inp)
  let atoms := (dec.body.toNNF true).atoms
  let N := atoms.length
  { dim := d
    numFree := m + N
    numBound := dec.numBoundInt
    body := BoolFormula.conjList (atoms.zipIdx.map fun p => mkMixedSplitAtom true d m N p.2 p.1) }

/-- Pure LRA `RamseyLinInput` extracted from `inp` (`main.tex:1777`). -/
@[expose, simps] def mixedLRAInput (inp : RamseyLIRAInput) : RamseyLinInput :=
  let d := inp.dimSorts.length
  let m := inp.freeSorts.length
  let dec := decomposeLIRA (mixedOrigEx inp)
  let atoms := (dec.body.toNNF true).atoms
  let N := atoms.length
  { dim := d
    numFree := m + N
    numBound := dec.numBoundReal
    body := BoolFormula.conjList (atoms.zipIdx.map fun p => mkMixedSplitAtom false d m N p.2 p.1) }

/-- Variable renaming for `elimRamseyLIA` / `elimRamseyLRA` output formulas when embedded in
`elimRamseyLIRA`: maps `z` (`0..m-1`) to `offZ`, `q` (`m..m+N-1`) to `offQ`, bound variables
(`m+N..m+N+bRam-1`) to `offRam`, and out-of-range indices to `offZero` (where `extend2` is `0`). -/
@[expose] def renMixedRam (m N bRam offZ offQ offRam offZero v : ℕ) : ℕ :=
  if v < m then offZ + v
  else if v < m + N then offQ + (v - m)
  else if v < m + N + bRam then offRam + (v - (m + N))
  else offZero

/-- Explicit branch form of `renMixedRam`. -/
theorem renMixedRam_eq (m N bRam offZ offQ offRam offZero v : ℕ) :
    renMixedRam m N bRam offZ offQ offRam offZero v =
      if v < m then offZ + v
      else if v < m + N then offQ + (v - m)
      else if v < m + N + bRam then offRam + (v - (m + N))
      else offZero := rfl

/-- Variable renaming for diagonal (`x = y`) subformulas when embedded in `elimRamseyLIRA`:
maps both `x` (`0..d-1`) and `y` (`d..2*d-1`) to `offX`, `z` (`2*d..2*d+m-1`) to `offZ`,
`q` (`2*d+m..2*d+m+N-1`) to `offQ`, `w` (`2*d+m+N..2*d+m+N+bW-1`) to `offW`, and out-of-range
indices to `offZero` (where `extend2` is `0`). -/
@[expose] def renMixedDiag (d m N bW offX offZ offQ offW offZero v : ℕ) : ℕ :=
  if v < d then offX + v
  else if v < 2 * d then offX + (v - d)
  else if v < 2 * d + m then offZ + (v - 2 * d)
  else if v < 2 * d + m + N then offQ + (v - (2 * d + m))
  else if v < 2 * d + m + N + bW then offW + (v - (2 * d + m + N))
  else offZero

/-- Explicit branch form of `renMixedDiag`. -/
theorem renMixedDiag_eq (d m N bW offX offZ offQ offW offZero v : ℕ) :
    renMixedDiag d m N bW offX offZ offQ offW offZero v =
      if v < d then offX + v
      else if v < 2 * d then offX + (v - d)
      else if v < 2 * d + m then offZ + (v - 2 * d)
      else if v < 2 * d + m + N then offQ + (v - (2 * d + m))
      else if v < 2 * d + m + N + bW then offW + (v - (2 * d + m + N))
      else offZero := rfl

/-- Construct the linear-size existential LIRA formula equivalent to `∃^ram x, y : ∃ w : body`
(**Theorems `thm:mixed-main` and `thm:mixed-rational-main`**, `main.tex:1743-1809`). -/
@[expose, simps] def elimRamseyLIRA (inp : RamseyLIRAInput) : ExLIRAFormula :=
  let d := inp.dimSorts.length
  let m := inp.freeSorts.length
  let dec := decomposeLIRA (mixedOrigEx inp)
  let bI := dec.numBoundInt
  let bR := dec.numBoundReal
  let nnf := dec.body.toNNF true
  let N := nnf.atoms.length
  let liaInp := mixedLIAInput inp
  let lraInp := mixedLRAInput inp
  let liaRam := elimRamseyLIA liaInp
  let lraRam := elimRamseyLRA lraInp
  let offZI := m
  let offZR := 2 * m
  let offQ := 3 * m
  let offR := 3 * m + N
  let offLiaRam := offR + 1
  let offLiaDiagX := offLiaRam + liaRam.numBound
  let offLiaDiagW := offLiaDiagX + d
  let offLraRam := offLiaDiagW + bI
  let offLraDiagX := offLraRam + lraRam.numBound
  let offLraDiagW := offLraDiagX + d
  let offZero := offLraDiagW + bR
  let boundSorts : List Bool :=
    List.replicate m true ++
    List.replicate m false ++
    List.replicate N true ++
    [true] ++
    List.replicate liaRam.numBound true ++
    List.replicate (d + bI) true ++
    List.replicate lraRam.numBound false ++
    List.replicate (d + bR) false
  let zLink := BoolFormula.conjList ((List.range m).map fun i =>
    .and (.atom (.eq (.var (offZI + i)) (.floor (.var i))))
         (.atom (.eq (.add (.var (offZI + i)) (.var (offZR + i))) (.var i))))
  let qDom := BoolFormula.conjList ((List.range N).map fun k =>
    .or (.atom (.eq (.var (offQ + k)) (.const 0)))
        (.atom (.eq (.var (offQ + k)) (.const 1))))
  let rDom : BoolFormula LIRAAtom :=
    .or (.atom (.eq (.var offR) (.const 0))) (.atom (.eq (.var offR) (.const 1)))
  let sigma := nnf.mapAtomsIdx fun k _ => LIRAAtom.eq (.var (offQ + k)) (.const 1)
  let liaRamF := liaRam.body.map
    (unitLinAtomToLIRA (renMixedRam m N liaRam.numBound offZI offQ offLiaRam offZero))
  let liaDiagF := liaInp.body.map
    (unitLinAtomToLIRA (renMixedDiag d m N bI offLiaDiagX offZI offQ offLiaDiagW offZero))
  let lraRamF := lraRam.body.map
    (unitLinAtomToLIRA (renMixedRam m N lraRam.numBound offZR offQ offLraRam offZero))
  let lraDiagF := lraInp.body.map
    (unitLinAtomToLIRA (renMixedDiag d m N bR offLraDiagX offZR offQ offLraDiagW offZero))
  let intBranch : BoolFormula LIRAAtom :=
    .or liaRamF (.and (.atom (.eq (.var offR) (.const 1))) liaDiagF)
  let realBranch : BoolFormula LIRAAtom :=
    .or lraRamF (.and (.atom (.eq (.var offR) (.const 0))) lraDiagF)
  { freeSorts := inp.freeSorts
    boundSorts := boundSorts
    body := .and zLink (.and qDom (.and rDom (.and sigma (.and intBranch realBranch)))) }

/-- Evaluating `shiftBoundExpr` shifts variables at indices `≥ nFree` upward by `shift`. -/
theorem eval_shiftBoundExpr {R : Type*} [CommRing R] (nFree shift : ℕ) (e : LinExpr)
    (val : ℕ → R) :
    (shiftBoundExpr nFree shift e).eval val =
      e.eval (fun i => if i < nFree then val i else val (i + shift)) := by
  rcases e with ⟨c, terms⟩
  simp only [shiftBoundExpr, LinExpr.eval_eq_const_add_sum, List.map_map, Function.comp_def]
  congr 1; congr 1
  apply List.map_congr_left
  intro p _
  split_ifs <;> rfl

/-- Evaluating `shiftBoundAtom` shifts variables at indices `≥ nFree` upward by `shift`. -/
theorem eval_shiftBoundAtom {R : Type*} [CommRing R] [LT R] (nFree shift : ℕ) (a : LinAtom)
    (val : ℕ → R) :
    (shiftBoundAtom nFree shift a).eval val ↔
      a.eval (fun i => if i < nFree then val i else val (i + shift)) := by
  cases a with
  | lt e => simp [shiftBoundAtom, eval_shiftBoundExpr]
  | eq e => simp [shiftBoundAtom, eval_shiftBoundExpr]

private theorem unitCoeffs_shiftBoundAtom {nFree shift : ℕ} {a : LinAtom} (h : a.UnitCoeffs) :
    (shiftBoundAtom nFree shift a).UnitCoeffs := by
  cases a with
  | lt e =>
    intro p hp
    simp only [shiftBoundExpr, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp; exact h q hq
  | eq e =>
    intro p hp
    simp only [shiftBoundExpr, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp; exact h q hq

/-- Every atom in `(mixedLIAInput inp).body` has unit variable coefficients. -/
theorem unitCoeffs_mixedLIAInput (inp : RamseyLIRAInput) :
    ∀ a ∈ (mixedLIAInput inp).body.atoms, a.UnitCoeffs := by
  have hdec := unitCoeffs_decomposeLIRA (mixedOrigEx inp)
  refine unitCoeffs_conjList fun ψ hψ => ?_
  rw [List.mem_map] at hψ
  obtain ⟨⟨p, k⟩, hmem, rfl⟩ := hψ
  have hp : p ∈ ((decomposeLIRA (mixedOrigEx inp)).body.toNNF true).atoms :=
    mem_fst_of_mem_zipIdx hmem
  have ha := hdec p.2 (atoms_mem_toNNF hp)
  cases hp2 : p.2 with
  | lra _ => intro a ha'; simp [mkMixedSplitAtom, hp2] at ha'
  | lia a₀ =>
    rw [hp2] at ha
    intro a ha'
    simp only [mkMixedSplitAtom, hp2, BoolFormula.imp_eq_or_not, BoolFormula.atoms_atom,
      BoolFormula.atoms_not,         BoolFormula.atoms_or, List.mem_append,
      List.mem_singleton] at ha'
    rcases ha' with rfl | ha'
    · exact unitCoeffs_sub (unitCoeffs_var _) (unitCoeffs_ofConst _)
    · cases hp1 : p.1 <;>
        simp only [hp1, Bool.false_eq_true, ↓reduceIte, BoolFormula.atoms_atom,
          BoolFormula.atoms_not,           List.mem_singleton] at ha' <;>
        subst ha' <;> exact unitCoeffs_shiftBoundAtom ha

/-- Every atom in `(mixedLRAInput inp).body` has unit variable coefficients. -/
theorem unitCoeffs_mixedLRAInput (inp : RamseyLIRAInput) :
    ∀ a ∈ (mixedLRAInput inp).body.atoms, a.UnitCoeffs := by
  have hdec := unitCoeffs_decomposeLIRA (mixedOrigEx inp)
  refine unitCoeffs_conjList fun ψ hψ => ?_
  rw [List.mem_map] at hψ
  obtain ⟨⟨p, k⟩, hmem, rfl⟩ := hψ
  have hp : p ∈ ((decomposeLIRA (mixedOrigEx inp)).body.toNNF true).atoms :=
    mem_fst_of_mem_zipIdx hmem
  have ha := hdec p.2 (atoms_mem_toNNF hp)
  cases hp2 : p.2 with
  | lia _ => intro a ha'; simp [mkMixedSplitAtom, hp2] at ha'
  | lra a₀ =>
    rw [hp2] at ha
    intro a ha'
    simp only [mkMixedSplitAtom, hp2, BoolFormula.imp_eq_or_not, BoolFormula.atoms_atom,
      BoolFormula.atoms_not,         BoolFormula.atoms_or, List.mem_append,
      List.mem_singleton] at ha'
    rcases ha' with rfl | ha'
    · exact unitCoeffs_sub (unitCoeffs_var _) (unitCoeffs_ofConst _)
    · cases hp1 : p.1 <;>
        simp only [hp1, Bool.false_eq_true, ↓reduceIte, BoolFormula.atoms_atom,
          BoolFormula.atoms_not,           List.mem_singleton] at ha' <;>
        subst ha' <;> exact unitCoeffs_shiftBoundAtom ha

/-! ### Step 4: Linear Size Bound (`main.tex:1743-1746`, `1800-1803`) -/

private theorem size_shiftBoundAtom (nFree shift : ℕ) (a : LinAtom) :
    (shiftBoundAtom nFree shift a).size = a.size := by
  cases a with
  | lt e =>
    simp [shiftBoundAtom, shiftBoundExpr, LinExpr.size_eq_const_add_sum, List.map_map,
      Function.comp_def]
  | eq e =>
    simp [shiftBoundAtom, shiftBoundExpr, LinExpr.size_eq_const_add_sum, List.map_map,
      Function.comp_def]

private theorem size_mkMixedSplitAtom_le (isLia : Bool) (d m N k : ℕ) (p : Bool × DecompAtom) :
    (mkMixedSplitAtom isLia d m N k p).size LinAtom.size ≤ p.2.size + 12 := by
  have hq : (LinAtom.mkEq (.var (2 * d + m + k)) (.ofConst 1)).size = 6 := by
    simp only [LinAtom.size_eq, LinAtom.mkEq_eq_eq, LinExpr.size_eq_const_add_sum,
      LinExpr.sub_const, LinExpr.sub_terms,       LinExpr.var_const, LinExpr.var_terms,
        LinExpr.ofConst_const, LinExpr.ofConst_terms,
        List.map_cons, List.map_nil, List.append_nil, List.sum_cons,
      List.sum_nil]
    decide
  cases isLia
  · cases hp2 : p.2 with
    | lia a => simp only [mkMixedSplitAtom, hp2, BoolFormula.size_tt,
        DecompAtom.size_lia]; omega
    | lra a =>
      simp only [mkMixedSplitAtom, hp2, BoolFormula.imp_eq_or_not, BoolFormula.size_atom,
        BoolFormula.size_not,           BoolFormula.size_or, DecompAtom.size_lra]
      cases p.1 <;>
        simp only [Bool.false_eq_true, ↓reduceIte, BoolFormula.size_atom,
          BoolFormula.size_not,           size_shiftBoundAtom, hq] <;> omega
  · cases hp2 : p.2 with
    | lia a =>
      simp only [mkMixedSplitAtom, hp2, BoolFormula.imp_eq_or_not, BoolFormula.size_atom,
        BoolFormula.size_not,           BoolFormula.size_or, DecompAtom.size_lia]
      cases p.1 <;>
        simp only [Bool.false_eq_true, ↓reduceIte, BoolFormula.size_atom,
          BoolFormula.size_not,           size_shiftBoundAtom, hq] <;> omega
    | lra a => simp only [mkMixedSplitAtom, hp2, BoolFormula.size_tt,
        DecompAtom.size_lra]; omega

private theorem size_mixedSplitInput_le (isLia : Bool) (inp : RamseyLIRAInput) :
    (if isLia then mixedLIAInput inp else mixedLRAInput inp).size ≤ 7000 * inp.size + 400 := by
  have horig : (mixedOrigEx inp).size ≤ 2 * inp.size := by
    simp only [mixedOrigEx, ExLIRAFormula.size_eq, RamseyLIRAInput.size_eq, List.length_append]
    omega
  have hdec := size_decomposeLIRA_le (mixedOrigEx inp)
  let dec := decomposeLIRA (mixedOrigEx inp)
  let nnf := dec.body.toNNF true
  let atoms := nnf.atoms
  let N := atoms.length
  have hnnf : nnf.size (fun p : Bool × DecompAtom => p.2.size) ≤
      dec.body.size DecompAtom.size :=
    BoolFormula.size_toNNF_le DecompAtom.size true dec.body
  have hN : N ≤ nnf.size (fun p : Bool × DecompAtom => p.2.size) :=
    BoolFormula.atoms_length_le_size (fun p : Bool × DecompAtom => p.2.size) nnf
  have hsum : (atoms.map fun p => p.2.size).sum ≤
      nnf.size (fun p : Bool × DecompAtom => p.2.size) :=
    BoolFormula.sum_atoms_size_le (fun p : Bool × DecompAtom => p.2.size) nnf
  have hlist : ∀ (l : List (Bool × DecompAtom)) (off : ℕ),
      ((l.zipIdx off).map fun q =>
        (mkMixedSplitAtom isLia inp.dimSorts.length inp.freeSorts.length N q.2 q.1).size
          LinAtom.size).sum ≤
        (l.map fun p => p.2.size).sum + 12 * l.length := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons p rest ih =>
      intro off
      simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, List.length_cons]
      have h1 := size_mkMixedSplitAtom_le isLia inp.dimSorts.length inp.freeSorts.length N off p
      have h2 := ih (off + 1)
      omega
  have hconj := BoolFormula.size_conjList_le LinAtom.size
    (atoms.zipIdx.map fun q =>
      mkMixedSplitAtom isLia inp.dimSorts.length inp.freeSorts.length N q.2 q.1)
  have hsum' := hlist atoms 0
  simp only [List.map_map, Function.comp_def, List.length_map, List.length_zipIdx] at hconj hsum'
  have hd : inp.dimSorts.length ≤ inp.size := by simp [RamseyLIRAInput.size_eq]; omega
  have hm : inp.freeSorts.length ≤ inp.size := by simp [RamseyLIRAInput.size_eq]; omega
  have hdecSz : dec.numBoundInt + dec.numBoundReal + dec.body.size DecompAtom.size ≤ dec.size := by
    simp [ExDecompFormula.size_eq]
  cases isLia
  · simp only [Bool.false_eq_true, ↓reduceIte, mixedLRAInput, RamseyLinInput.size_eq]
    dsimp only [dec, nnf, atoms, N] at hdec hnnf hN hsum hconj hsum' hdecSz ⊢
    omega
  · simp only [↓reduceIte, mixedLIAInput, RamseyLinInput.size_eq]
    dsimp only [dec, nnf, atoms, N] at hdec hnnf hN hsum hconj hsum' hdecSz ⊢
    omega

/-- **Theorem `thm:mixed-main` / `thm:mixed-rational-main`** (linear size bound,
`main.tex:1743-1746`, `1800-1803`): `(elimRamseyLIRA inp).size` is linear in `inp.size`. -/
theorem size_elimRamseyLIRA_le (inp : RamseyLIRAInput) :
    (elimRamseyLIRA inp).size ≤ 3000000000 * inp.size + 300000000 := by
  have horig : (mixedOrigEx inp).size ≤ 2 * inp.size := by
    simp only [mixedOrigEx, ExLIRAFormula.size_eq, RamseyLIRAInput.size_eq, List.length_append]
    omega
  have hdec := size_decomposeLIRA_le (mixedOrigEx inp)
  have hliaInp : (mixedLIAInput inp).size ≤ 7000 * inp.size + 400 :=
    by simpa using size_mixedSplitInput_le true inp
  have hlraInp : (mixedLRAInput inp).size ≤ 7000 * inp.size + 400 :=
    by simpa using size_mixedSplitInput_le false inp
  have hliaRam := size_elimRamseyLIA_le (mixedLIAInput inp)
  have hlraRam := size_elimRamseyLRA_le (mixedLRAInput inp)
  let d := inp.dimSorts.length
  let m := inp.freeSorts.length
  let dec := decomposeLIRA (mixedOrigEx inp)
  let nnf := dec.body.toNNF true
  let N := nnf.atoms.length
  have hd : d ≤ inp.size := by simp [d, RamseyLIRAInput.size_eq]; omega
  have hm : m ≤ inp.size := by simp [m, RamseyLIRAInput.size_eq]; omega
  have hnnf : nnf.size (fun p : Bool × DecompAtom => p.2.size) ≤
      dec.body.size DecompAtom.size :=
    BoolFormula.size_toNNF_le DecompAtom.size true dec.body
  have hN : N ≤ nnf.size (fun p : Bool × DecompAtom => p.2.size) :=
    BoolFormula.atoms_length_le_size (fun p : Bool × DecompAtom => p.2.size) nnf
  have hzLink : (BoolFormula.conjList ((List.range m).map fun i =>
      BoolFormula.and (.atom (.eq (.var (m + i)) (.floor (.var i))))
        (.atom (.eq (.add (.var (m + i)) (.var (2 * m + i))) (.var i))))).size LIRAAtom.size ≤
      14 * m + 1 := by
    have h1 := BoolFormula.size_conjList_le LIRAAtom.size ((List.range m).map fun i =>
      BoolFormula.and (.atom (.eq (.var (m + i)) (.floor (.var i))))
        (.atom (.eq (.add (.var (m + i)) (.var (2 * m + i))) (.var i))))
    have hitem : ∀ i : ℕ, (BoolFormula.and (.atom (.eq (.var (m + i)) (.floor (.var i))))
        (.atom (.eq (.add (.var (m + i)) (.var (2 * m + i))) (.var i)))).size LIRAAtom.size =
        12 := fun _ => by simp only [BoolFormula.size_atom,           BoolFormula.size_and,
          LIRAAtom.size_eq,               LIRATerm.size_var, LIRATerm.size_add, LIRATerm.size_floor]
    simp only [List.map_map, Function.comp_def, hitem, List.length_map, List.length_range,
      List.map_const', List.sum_replicate, smul_eq_mul] at h1
    omega
  have hqDom : (BoolFormula.conjList ((List.range N).map fun k =>
      BoolFormula.or (.atom (.eq (.var (3 * m + k)) (.const 0)))
        (.atom (.eq (.var (3 * m + k)) (.const 1))))).size LIRAAtom.size ≤ 12 * N + 1 := by
    have h1 := BoolFormula.size_conjList_le LIRAAtom.size ((List.range N).map fun k =>
      BoolFormula.or (.atom (.eq (.var (3 * m + k)) (.const 0)))
        (.atom (.eq (.var (3 * m + k)) (.const 1))))
    have hitem : ∀ k : ℕ, (BoolFormula.or (.atom (.eq (.var (3 * m + k)) (.const 0)))
        (.atom (.eq (.var (3 * m + k)) (.const 1)))).size LIRAAtom.size = 10 := fun _ => by
      simp only [BoolFormula.size_atom,         BoolFormula.size_or,           LIRAAtom.size_eq,
        LIRATerm.size_const, LIRATerm.size_var
            ]; decide
    simp only [List.map_map, Function.comp_def, hitem, List.length_map, List.length_range,
      List.map_const', List.sum_replicate, smul_eq_mul] at h1
    omega
  have hsig : (nnf.mapAtomsIdx fun k _ => LIRAAtom.eq (.var (3 * m + k)) (.const 1)).size
      LIRAAtom.size ≤ 5 * nnf.size (fun p : Bool × DecompAtom => p.2.size) := by
    refine BoolFormula.size_mapAtomsIdxAux_le _ (fun p : Bool × DecompAtom => p.2.size)
      LIRAAtom.size 4 (fun k _ => ?_) 0 nnf
    have : (LIRAAtom.eq (.var (3 * m + k)) (.const 1)).size = 4 := by
      simp only [LIRAAtom.size_eq, LIRATerm.size_const, LIRATerm.size_var
        ]; decide
    omega
  have h1 := size_map_unitLinAtomToLIRA_le
    (renMixedRam m N (elimRamseyLIA (mixedLIAInput inp)).numBound m (3 * m) (3 * m + N + 1)
      (3 * m + N + 1 + (elimRamseyLIA (mixedLIAInput inp)).numBound + d + dec.numBoundInt +
        (elimRamseyLRA (mixedLRAInput inp)).numBound + d + dec.numBoundReal))
    (elimRamseyLIA (mixedLIAInput inp)).body
  have h2 := size_map_unitLinAtomToLIRA_le
    (renMixedDiag d m N dec.numBoundInt
      (3 * m + N + 1 + (elimRamseyLIA (mixedLIAInput inp)).numBound) m (3 * m)
      (3 * m + N + 1 + (elimRamseyLIA (mixedLIAInput inp)).numBound + d)
      (3 * m + N + 1 + (elimRamseyLIA (mixedLIAInput inp)).numBound + d + dec.numBoundInt +
        (elimRamseyLRA (mixedLRAInput inp)).numBound + d + dec.numBoundReal))
    (mixedLIAInput inp).body
  have h3 := size_map_unitLinAtomToLIRA_le
    (renMixedRam m N (elimRamseyLRA (mixedLRAInput inp)).numBound (2 * m) (3 * m)
      (3 * m + N + 1 + (elimRamseyLIA (mixedLIAInput inp)).numBound + d + dec.numBoundInt)
      (3 * m + N + 1 + (elimRamseyLIA (mixedLIAInput inp)).numBound + d + dec.numBoundInt +
        (elimRamseyLRA (mixedLRAInput inp)).numBound + d + dec.numBoundReal))
    (elimRamseyLRA (mixedLRAInput inp)).body
  have h4 := size_map_unitLinAtomToLIRA_le
    (renMixedDiag d m N dec.numBoundReal
      (3 * m + N + 1 + (elimRamseyLIA (mixedLIAInput inp)).numBound + d + dec.numBoundInt +
        (elimRamseyLRA (mixedLRAInput inp)).numBound) (2 * m) (3 * m)
      (3 * m + N + 1 + (elimRamseyLIA (mixedLIAInput inp)).numBound + d + dec.numBoundInt +
        (elimRamseyLRA (mixedLRAInput inp)).numBound + d)
      (3 * m + N + 1 + (elimRamseyLIA (mixedLIAInput inp)).numBound + d + dec.numBoundInt +
        (elimRamseyLRA (mixedLRAInput inp)).numBound + d + dec.numBoundReal))
    (mixedLRAInput inp).body
  have hrDom : (BoolFormula.or (.atom (.eq (.var (3 * m + N)) (.const 0)))
      (.atom (.eq (.var (3 * m + N)) (.const 1)))).size LIRAAtom.size = 10 := by
    simp only [BoolFormula.size_atom,       BoolFormula.size_or,         LIRAAtom.size_eq,
      LIRATerm.size_const, LIRATerm.size_var
          ]; decide
  have hr1 : (LIRAAtom.eq (.var (3 * m + N)) (.const 1)).size = 4 := by
    simp only [LIRAAtom.size_eq, LIRATerm.size_const, LIRATerm.size_var
      ]; decide
  have hr0 : (LIRAAtom.eq (.var (3 * m + N)) (.const 0)).size = 3 := by
    simp only [LIRAAtom.size_eq, LIRATerm.size_const, LIRATerm.size_var
      ]; decide
  simp only [elimRamseyLIRA, ExLIRAFormula.size_eq, BoolFormula.size_atom,     BoolFormula.size_and,
    BoolFormula.size_or,
      List.length_append,
    List.length_replicate, List.length_cons, List.length_nil]
  simp only [ExLinFormula.size_eq, RamseyLinInput.size_eq] at hliaRam hlraRam hliaInp hlraInp
  simp only [ExDecompFormula.size_eq] at hdec
  dsimp only [d, m, dec, nnf, N] at hdec hd hm hnnf hN hzLink hqDom hsig h1 h2 h3 h4 hrDom hr1 hr0 ⊢
  omega

/-! ### Step 5: Packing, Index-Shift, and Congruence Helpers for Semantic Equivalence -/

/-- Pack two `d`-vectors and an `m`-vector into a `(d + d + m)`-vector. -/
@[expose] def mixedPack3 {α : Type*} {d m : ℕ} (x y : Fin d → α) (z : Fin m → α) :
    Fin (d + d + m) → α := fun i =>
  if h1 : i.val < d then x ⟨i.val, h1⟩
  else if h2 : i.val < 2 * d then y ⟨i.val - d, by omega⟩
  else z ⟨i.val - 2 * d, by omega⟩

@[simp] theorem mixedPack3_x {α : Type*} {d m : ℕ} (x y : Fin d → α) (z : Fin m → α)
    (i : Fin (d + d + m)) (h : i.val < d) : mixedPack3 x y z i = x ⟨i.val, h⟩ := by
  simp [mixedPack3, h]
@[simp] theorem mixedPack3_y {α : Type*} {d m : ℕ} (x y : Fin d → α) (z : Fin m → α)
    (i : Fin (d + d + m)) (h1 : d ≤ i.val) (h2 : i.val < 2 * d) :
    mixedPack3 x y z i = y ⟨i.val - d, by omega⟩ := by
  simp [mixedPack3, not_lt.mpr h1, h2]
@[simp] theorem mixedPack3_z {α : Type*} {d m : ℕ} (x y : Fin d → α) (z : Fin m → α)
    (i : Fin (d + d + m)) (h : 2 * d ≤ i.val) :
    mixedPack3 x y z i = z ⟨i.val - 2 * d, by omega⟩ := by
  have h1 : ¬i.val < d := by omega
  have h2 : ¬i.val < 2 * d := by omega
  simp [mixedPack3, h1, h2]

/-- `extend2 (mixedPack3 x y z) w` agrees with `extend4 x y z w`. -/
theorem extend2_mixedPack3_eq_extend4 {α : Type*} [Zero α] {d m b : ℕ}
    (x y : Fin d → α) (z : Fin m → α) (w : Fin b → α) :
    extend2 (mixedPack3 x y z) w = extend4 x y z w := by
  funext i
  by_cases h1 : i < d
  · simp [mixedPack3, h1, show i < d + d + m by omega]
  · by_cases h2 : i < 2 * d
    · rw [extend2_left _ _ (by omega), extend4_of_y _ _ _ _ (by omega) (by omega)]
      simp [mixedPack3, h1, h2]
    · by_cases h3 : i < 2 * d + m
      · rw [extend2_left _ _ (by omega), extend4_of_z _ _ _ _ (by omega) (by omega)]
        simp [mixedPack3, h1, h2]
      · by_cases h4 : i < 2 * d + m + b
        · rw [extend2_of_right _ _ (i := i) (by omega) (by omega),
            extend4_of_w _ _ _ _ (by omega) (by omega)]
          congr 1; ext; dsimp; omega
        · rw [extend2_ge _ _ (i := i) (by omega), extend4_ge _ _ _ _ (by omega)]

/-- Shifting bound-variable indices across the `q`-indicator block recovers `extend4 x y z w`. -/
theorem shift_extend4_eq {R : Type*} [CommRing R] {d m N b : ℕ}
    (x y : Fin d → R) (z : Fin m → R) (q : Fin N → R) (w : Fin b → R) :
    (fun i => if i < 2 * d + m then extend4 x y (Fin.append z q) w i
      else extend4 x y (Fin.append z q) w (i + N)) = extend4 x y z w := by
  funext i
  by_cases h1 : i < d
  · have hlt : i < 2 * d + m := by omega
    simp [hlt, extend4_x _ _ _ _ h1]
  · by_cases h2 : i < 2 * d
    · have hlt : i < 2 * d + m := by omega
      have hsub : i - d < d := by omega
      have heq : d + (i - d) = i := by omega
      simp only [hlt, ↓reduceIte]
      conv_lhs => rw [← heq]
      conv_rhs => rw [← heq]
      rw [extend4_y _ _ _ _ hsub, extend4_y _ _ _ _ hsub]
    · by_cases h3 : i < 2 * d + m
      · have hsub : i - 2 * d < m := by omega
        have hsub' : i - 2 * d < m + N := by omega
        have heq : 2 * d + (i - 2 * d) = i := by omega
        simp only [h3, ↓reduceIte]
        conv_lhs => rw [← heq]
        conv_rhs => rw [← heq]
        rw [extend4_z _ _ _ _ hsub', extend4_z _ _ _ _ hsub]
        simp [Fin.append, Fin.addCases, hsub]
      · simp only [h3, ↓reduceIte]
        by_cases h4 : i - (2 * d + m) < b
        · have heq1 : 2 * d + (m + N) + (i - (2 * d + m)) = i + N := by omega
          have heq2 : 2 * d + m + (i - (2 * d + m)) = i := by omega
          conv_lhs => rw [← heq1]
          conv_rhs => rw [← heq2]
          rw [extend4_w _ _ _ _ h4, extend4_w _ _ _ _ h4]
        · have hge1 : 2 * d + (m + N) + b ≤ i + N := by omega
          have hge2 : 2 * d + m + b ≤ i := by omega
          rw [extend4_ge _ _ _ _ hge1, extend4_ge _ _ _ _ hge2]

/-- Injectivity of the integer-plus-fractional decomposition `i + r` for `r ∈ [0, 1)`. -/
theorem intCast_add_frac_inj {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] [FloorRing K] {i₁ i₂ : ℤ} {r₁ r₂ : K}
    (h₁ : 0 ≤ r₁ ∧ r₁ < 1) (h₂ : 0 ≤ r₂ ∧ r₂ < 1)
    (heq : (i₁ : K) + r₁ = (i₂ : K) + r₂) : i₁ = i₂ ∧ r₁ = r₂ := by
  have hf1 : ⌊(i₁ : K) + r₁⌋ = i₁ := by
    rw [Int.floor_intCast_add, Int.floor_eq_zero_iff.mpr h₁, add_zero]
  have hf2 : ⌊(i₂ : K) + r₂⌋ = i₂ := by
    rw [Int.floor_intCast_add, Int.floor_eq_zero_iff.mpr h₂, add_zero]
  have hi : i₁ = i₂ := by rw [← hf1, heq, hf2]
  subst hi
  exact ⟨rfl, by linarith⟩

/-- Characterize which entries of `elimRamseyLIRA`'s 8-segment `boundSorts` list are integer-sorted
(`true`). -/
theorem getElem_boundSorts_iff (a b c d e f g : ℕ) (j : ℕ)
    (hj : j < (List.replicate a true ++ List.replicate b false ++ List.replicate c true ++
      [true] ++ List.replicate d true ++ List.replicate e true ++ List.replicate f false ++
      List.replicate g false).length) :
    (List.replicate a true ++ List.replicate b false ++ List.replicate c true ++
      [true] ++ List.replicate d true ++ List.replicate e true ++ List.replicate f false ++
      List.replicate g false)[j]'hj = true ↔
    j < a ∨ (a + b ≤ j ∧ j < a + b + c + 1 + d + e) := by
  by_cases hG : j < (List.replicate a true ++ List.replicate b false ++ List.replicate c true ++
      [true] ++ List.replicate d true ++ List.replicate e true ++ List.replicate f false).length
  · rw [List.getElem_append_left hG]
    by_cases hF : j < (List.replicate a true ++ List.replicate b false ++ List.replicate c true ++
        [true] ++ List.replicate d true ++ List.replicate e true).length
    · rw [List.getElem_append_left hF]
      by_cases hE : j < (List.replicate a true ++ List.replicate b false ++ List.replicate c true ++
          [true] ++ List.replicate d true).length
      · rw [List.getElem_append_left hE]
        by_cases hD : j < (List.replicate a true ++ List.replicate b false ++
            List.replicate c true ++ [true]).length
        · rw [List.getElem_append_left hD]
          by_cases hOne : j < (List.replicate a true ++ List.replicate b false ++
              List.replicate c true).length
          · rw [List.getElem_append_left hOne]
            by_cases hC : j < (List.replicate a true ++ List.replicate b false).length
            · rw [List.getElem_append_left hC]
              by_cases hB : j < (List.replicate a true).length
              · rw [List.getElem_append_left hB, List.getElem_replicate]
                simp only [List.length_replicate] at hB
                exact ⟨fun _ => Or.inl hB, fun _ => rfl⟩
              · rw [List.getElem_append_right (Nat.le_of_not_lt hB), List.getElem_replicate]
                simp only [List.length_append, List.length_replicate] at hC hB
                exact ⟨fun h => Bool.noConfusion h, fun h => by omega⟩
            · rw [List.getElem_append_right (Nat.le_of_not_lt hC), List.getElem_replicate]
              simp only [List.length_append, List.length_replicate] at hOne hC
              exact ⟨fun _ => Or.inr ⟨by omega, by omega⟩, fun _ => rfl⟩
          · rw [List.getElem_append_right (Nat.le_of_not_lt hOne)]
            simp only [List.length_append, List.length_replicate, List.length_cons,
              List.length_nil] at hD hOne
            have h0 : j - (a + b + c) = 0 := by omega
            simp only [List.length_append, List.length_replicate, h0, List.getElem_cons_zero]
            exact ⟨fun _ => Or.inr ⟨by omega, by omega⟩, fun _ => trivial⟩
        · rw [List.getElem_append_right (Nat.le_of_not_lt hD), List.getElem_replicate]
          simp only [List.length_append, List.length_replicate, List.length_cons,
            List.length_nil] at hE hD
          exact ⟨fun _ => Or.inr ⟨by omega, by omega⟩, fun _ => rfl⟩
      · rw [List.getElem_append_right (Nat.le_of_not_lt hE), List.getElem_replicate]
        simp only [List.length_append, List.length_replicate, List.length_cons,
          List.length_nil] at hF hE
        exact ⟨fun _ => Or.inr ⟨by omega, by omega⟩, fun _ => rfl⟩
    · rw [List.getElem_append_right (Nat.le_of_not_lt hF), List.getElem_replicate]
      simp only [List.length_append, List.length_replicate, List.length_cons,
        List.length_nil] at hG hF
      exact ⟨fun h => Bool.noConfusion h, fun h => by omega⟩
  · rw [List.getElem_append_right (Nat.le_of_not_lt hG), List.getElem_replicate]
    simp only [List.length_append, List.length_replicate, List.length_cons,
      List.length_nil] at hj hG
    exact ⟨fun h => Bool.noConfusion h, fun h => by omega⟩

/-- Evaluating a `BoolFormula LinAtom` on integer values cast into an ordered field `K` agrees with
evaluating it in `ℤ`. -/
theorem eval_boolFormula_intCast {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (φ : BoolFormula LinAtom) (valI : ℕ → ℤ) :
    φ.eval (LinAtom.eval (fun i => (valI i : K))) ↔ φ.eval (LinAtom.eval valI) := by
  induction φ with
  | atom a =>
    cases a with
    | lt e =>
      have hm := LinExpr.map_eval (Int.castRingHom K) valI e
      simp only [Int.coe_castRingHom, Function.comp_def] at hm
      simp only [BoolFormula.eval_atom,         LinAtom.eval_lt,
          ← hm]
      exact_mod_cast Iff.rfl
    | eq e =>
      have hm := LinExpr.map_eval (Int.castRingHom K) valI e
      simp only [Int.coe_castRingHom, Function.comp_def] at hm
      simp only [BoolFormula.eval_atom,           LinAtom.eval_eq, ← hm]
      exact_mod_cast Iff.rfl
  | tt => rfl
  | ff => rfl
  | not _ ih => exact not_congr ih
  | and _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact or_congr ih₁ ih₂

/-- Length of `(elimRamseyLIRA inp).boundSorts`. -/
theorem elimRamseyLIRA_boundSorts_length (inp : RamseyLIRAInput) :
    (elimRamseyLIRA inp).boundSorts.length =
      inp.freeSorts.length + inp.freeSorts.length + (mixedDecompNNF inp).atoms.length + 1 +
      (elimRamseyLIA (mixedLIAInput inp)).numBound +
      (inp.dimSorts.length + (decomposeLIRA (mixedOrigEx inp)).numBoundInt) +
      (elimRamseyLRA (mixedLRAInput inp)).numBound +
      (inp.dimSorts.length + (decomposeLIRA (mixedOrigEx inp)).numBoundReal) := by
  simp only [elimRamseyLIRA, mixedDecompNNF, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]

/-- Congruence for `BoolFormula.mapAtomsIdx` comparing two indexed atom renamings positionally. -/
theorem eval_mapAtomsIdx_congr {α β γ : Type} (f₁ : ℕ → α → β) (f₂ : ℕ → α → γ)
    (v₁ : β → Prop) (v₂ : γ → Prop) (φ : BoolFormula α)
    (h : ∀ (k : ℕ) (hk : k < φ.atoms.length),
      v₁ (f₁ k (φ.atoms[k]'hk)) ↔ v₂ (f₂ k (φ.atoms[k]'hk))) :
    (φ.mapAtomsIdx f₁).eval v₁ ↔ (φ.mapAtomsIdx f₂).eval v₂ := by
  suffices aux : ∀ (ψ : BoolFormula α) (idx : ℕ),
      (∀ (k : ℕ) (hk : k < ψ.atoms.length),
        v₁ (f₁ (idx + k) (ψ.atoms[k]'hk)) ↔ v₂ (f₂ (idx + k) (ψ.atoms[k]'hk))) →
      ((ψ.mapAtomsIdxAux f₁ idx).2.eval v₁ ↔ (ψ.mapAtomsIdxAux f₂ idx).2.eval v₂) by
    exact aux φ 0 fun k hk => by simpa using h k hk
  intro ψ
  induction ψ with
  | atom a =>
    intro idx hidx
    simpa using
      hidx 0 (by simp)
  | tt => intro _ _; rfl
  | ff => intro _ _; rfl
  | not ψ ih => intro idx hidx; exact not_congr (ih idx hidx)
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    intro idx hidx
    simp only [      BoolFormula.mapAtomsIdxAux_and,
          BoolFormula.eval_and]
    refine and_congr (ih₁ idx fun k hk => ?_) ?_
    · have hk' : k < (ψ₁.and ψ₂).atoms.length := by
        simp only [          BoolFormula.atoms_and,             List.length_append]; omega
      have hget : (ψ₁.and ψ₂).atoms[k]'hk' = ψ₁.atoms[k]'hk := by
        simp only [          BoolFormula.atoms_and,             List.getElem_append_left hk]
      simpa only [hget] using hidx k hk'
    · rw [BoolFormula.mapAtomsIdxAux_fst, BoolFormula.mapAtomsIdxAux_fst]
      refine ih₂ (idx + ψ₁.atoms.length) fun k hk => ?_
      have hk' : ψ₁.atoms.length + k < (ψ₁.and ψ₂).atoms.length := by
        simp only [          BoolFormula.atoms_and,             List.length_append]; omega
      have hget : (ψ₁.and ψ₂).atoms[ψ₁.atoms.length + k]'hk' = ψ₂.atoms[k]'hk := by
        simp only [          BoolFormula.atoms_and]
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simp
      have hadd : idx + ψ₁.atoms.length + k = idx + (ψ₁.atoms.length + k) := by omega
      simpa only [hadd, hget] using hidx (ψ₁.atoms.length + k) hk'
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    intro idx hidx
    simp only [        BoolFormula.mapAtomsIdxAux_or,           BoolFormula.eval_or]
    refine or_congr (ih₁ idx fun k hk => ?_) ?_
    · have hk' : k < (ψ₁.or ψ₂).atoms.length := by
        simp only [          BoolFormula.atoms_or,             List.length_append]; omega
      have hget : (ψ₁.or ψ₂).atoms[k]'hk' = ψ₁.atoms[k]'hk := by
        simp only [          BoolFormula.atoms_or,             List.getElem_append_left hk]
      simpa only [hget] using hidx k hk'
    · rw [BoolFormula.mapAtomsIdxAux_fst, BoolFormula.mapAtomsIdxAux_fst]
      refine ih₂ (idx + ψ₁.atoms.length) fun k hk => ?_
      have hk' : ψ₁.atoms.length + k < (ψ₁.or ψ₂).atoms.length := by
        simp only [          BoolFormula.atoms_or,             List.length_append]; omega
      have hget : (ψ₁.or ψ₂).atoms[ψ₁.atoms.length + k]'hk' = ψ₂.atoms[k]'hk := by
        simp only [          BoolFormula.atoms_or]
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simp
      have hadd : idx + ψ₁.atoms.length + k = idx + (ψ₁.atoms.length + k) := by omega
      simpa only [hadd, hget] using hidx (ψ₁.atoms.length + k) hk'

end Papers.arxiv_2311_04031
