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

public import Papers.arxiv_2311_04031.QE.RamseyExistsLIA
public import Papers.arxiv_2311_04031.Ramsey.PresburgerProfiles
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith

/-!
# Ramsey Quantifier Elimination in Linear Integer Arithmetic (`main-presburger`)

This module constructs the linear-size existential LIA formula `elimRamseyLIA` eliminating the
Ramsey quantifier from an arbitrary existential LIA formula (`main.tex:1073-1078` and
`1265-1329`) and proves its semantic equivalence and linear size bound. Polynomial-time
computability (`ComputableInPolyTime`) is established in `PresburgerMainPolyTime.lean`.

## Main definitions

* `Papers.arxiv_2311_04031.BoolFormula.bind`: monadic substitution of formulas for atoms.
* `Papers.arxiv_2311_04031.ramseySubstExpr` / `ramseySubstBody`: linear-size elimination of inner
  existential variables `w ↦ v₁ + w₂` plus `x ≠ y`.
* `Papers.arxiv_2311_04031.elimRamseyLIA`: the existential LIA formula equivalent to
  `∃^ram x, y : ∃ w : body(x, y, z, w)` over `ℤ`.

## Main results

* `Papers.arxiv_2311_04031.elimRamseyLIA_sat_iff`: semantic equivalence of `elimRamseyLIA`
  over `ℤ` (**Theorem `main-presburger`** correctness).
* `Papers.arxiv_2311_04031.size_elimRamseyLIA_le`: linear size bound on `elimRamseyLIA`
  (**Theorem `main-presburger`** linear size).
-/

public section

namespace Papers.arxiv_2311_04031

/-! ### Monadic Atom Substitution on `BoolFormula` -/

/-- Substitute a Boolean formula `f a` for every atom occurrence `a` in `φ`. -/
@[expose] def BoolFormula.bind {α β : Type} (f : α → BoolFormula β) :
    BoolFormula α → BoolFormula β
  | .atom a => f a
  | .tt => .tt
  | .ff => .ff
  | .not φ => .not (φ.bind f)
  | .and φ ψ => .and (φ.bind f) (ψ.bind f)
  | .or φ ψ => .or (φ.bind f) (ψ.bind f)

@[simp] theorem BoolFormula.bind_atom {α β : Type} (f : α → BoolFormula β) (a : α) :
    (BoolFormula.atom a).bind f = f a := rfl
@[simp] theorem BoolFormula.bind_tt {α β : Type} (f : α → BoolFormula β) :
    (BoolFormula.tt : BoolFormula α).bind f = .tt := rfl
@[simp] theorem BoolFormula.bind_ff {α β : Type} (f : α → BoolFormula β) :
    (BoolFormula.ff : BoolFormula α).bind f = .ff := rfl
@[simp] theorem BoolFormula.bind_not {α β : Type} (f : α → BoolFormula β) (φ : BoolFormula α) :
    (BoolFormula.not φ).bind f = .not (φ.bind f) := rfl
@[simp] theorem BoolFormula.bind_and {α β : Type} (f : α → BoolFormula β)
    (φ ψ : BoolFormula α) : (BoolFormula.and φ ψ).bind f = .and (φ.bind f) (ψ.bind f) := rfl
@[simp] theorem BoolFormula.bind_or {α β : Type} (f : α → BoolFormula β)
    (φ ψ : BoolFormula α) : (BoolFormula.or φ ψ).bind f = .or (φ.bind f) (ψ.bind f) := rfl

/-- Semantics of `BoolFormula.bind`. -/
@[simp]
theorem BoolFormula.eval_bind {α β : Type} (f : α → BoolFormula β) (v : β → Prop)
    (φ : BoolFormula α) : (φ.bind f).eval v ↔ φ.eval (fun a => (f a).eval v) := by
  induction φ with
  | atom a => rfl
  | tt => rfl
  | ff => rfl
  | not φ ih => simp [BoolFormula.bind, ih]
  | and φ ψ ih₁ ih₂ => simp [BoolFormula.bind, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [BoolFormula.bind, ih₁, ih₂]

/-- `BoolFormula.bind` preserves positivity when every substituted formula is positive. -/
theorem BoolFormula.isPositive_bind {α β : Type} {f : α → BoolFormula β}
    {φ : BoolFormula α} (hφ : φ.IsPositive) (hf : ∀ a, (f a).IsPositive) :
    (φ.bind f).IsPositive := by
  induction φ with
  | atom a => exact hf a
  | tt => trivial
  | ff => trivial
  | not _ => exact False.elim hφ
  | and φ ψ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | or φ ψ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩

/-- Size bound for `BoolFormula.bind`. -/
theorem BoolFormula.size_bind_le {α β : Type} (f : α → BoolFormula β) (sA : α → ℕ) (sB : β → ℕ)
    (C : ℕ) (hC : 1 ≤ C) (hf : ∀ a, (f a).size sB ≤ C * (sA a + 1)) (φ : BoolFormula α) :
    (φ.bind f).size sB ≤ C * φ.size sA := by
  induction φ with
  | atom a => simpa [BoolFormula.bind] using hf a
  | tt => simp only [BoolFormula.bind, BoolFormula.size_tt]; omega
  | ff => simp only [BoolFormula.bind, BoolFormula.size_ff]; omega
  | not φ ih =>
    simp only [BoolFormula.bind, BoolFormula.size_not]
    nlinarith
  | and φ ψ ih₁ ih₂ =>
    simp only [BoolFormula.bind, BoolFormula.size_and]
    nlinarith
  | or φ ψ ih₁ ih₂ =>
    simp only [BoolFormula.bind, BoolFormula.size_or]
    nlinarith

/-- Number of atom occurrences is bounded by formula size. -/
theorem BoolFormula.atoms_length_le_size {α : Type} (s : α → ℕ) (φ : BoolFormula α) :
    φ.atoms.length ≤ φ.size s := by
  induction φ with
  | atom a => simp
  | tt => simp
  | ff => simp
  | not φ ih => simp only [BoolFormula.atoms_not, BoolFormula.size_not]; omega
  | and φ ψ ih₁ ih₂ => simp only [BoolFormula.atoms_and, BoolFormula.size_and,
    List.length_append]; omega
  | or φ ψ ih₁ ih₂ => simp only [BoolFormula.atoms_or, BoolFormula.size_or,
    List.length_append]; omega

/-- Sum of atom sizes is bounded by formula size. -/
theorem BoolFormula.sum_atoms_size_le {α : Type} (s : α → ℕ) (φ : BoolFormula α) :
    (φ.atoms.map s).sum ≤ φ.size s := by
  induction φ with
  | atom a => simp
  | tt => simp
  | ff => simp
  | not φ ih => simp only [BoolFormula.atoms_not, BoolFormula.size_not]; omega
  | and φ ψ ih₁ ih₂ =>
    simp only [BoolFormula.atoms_and, BoolFormula.size_and, List.map_append, List.sum_append]; omega
  | or φ ψ ih₁ ih₂ =>
    simp only [BoolFormula.atoms_or, BoolFormula.size_or, List.map_append, List.sum_append]; omega

/-! ### Step 1: Eliminating Inner Existentials `w ↦ v₁ + w₂` plus `x ≠ y` -/

/-- Substitute `w_r ↦ v₁_r + w₂_r` in a linear expression over `(x, y, z, w)` to produce a linear
expression over `((x, v₁, v₂), (y, w₁, w₂), z)` with dimension `d' = d + 2 * b`. -/
@[expose, simps] def ramseySubstExpr (d m b : ℕ) (e : LinExpr) : LinExpr :=
  let d' := d + 2 * b
  ⟨e.const, e.terms.flatMap fun p =>
    if p.2 < d then [(p.1, p.2)]
    else if p.2 < 2 * d then [(p.1, d' + (p.2 - d))]
    else if p.2 < 2 * d + m then [(p.1, 2 * d' + (p.2 - 2 * d))]
    else if p.2 < 2 * d + m + b then
      let r := p.2 - (2 * d + m)
      [(p.1, d + r), (p.1, d' + d + b + r)]
    else []⟩

/-- Apply `ramseySubstExpr` to a `LinAtom`. -/
@[expose] def ramseySubstAtom (d m b : ℕ) : LinAtom → LinAtom
  | .lt e => .lt (ramseySubstExpr d m b e)
  | .eq e => .eq (ramseySubstExpr d m b e)

@[simp] theorem ramseySubstAtom_lt (d m b : ℕ) (e : LinExpr) :
    ramseySubstAtom d m b (.lt e) = .lt (ramseySubstExpr d m b e) := rfl
@[simp] theorem ramseySubstAtom_eq (d m b : ℕ) (e : LinExpr) :
    ramseySubstAtom d m b (.eq e) = .eq (ramseySubstExpr d m b e) := rfl

/-- Disjunction encoding `x ≠ y` on the first `d` coordinates of `X, Y : Fin d' → R`. -/
@[expose] def ramseyXNeqY (d d' : ℕ) : BoolFormula LinAtom :=
  BoolFormula.disjList ((List.range d).map fun l =>
    .or (.atom (.lt ((LinExpr.var l).sub (.var (d' + l)))))
        (.atom (.lt ((LinExpr.var (d' + l)).sub (.var l)))))

/-- Quantifier-free body obtained from `inp` by applying `w ↦ v₁ + w₂` and conjoining `x ≠ y`. -/
@[expose] def ramseySubstBody (inp : RamseyLinInput) : BoolFormula LinAtom :=
  let d' := inp.dim + 2 * inp.numBound
  .and (inp.body.map (ramseySubstAtom inp.dim inp.numFree inp.numBound)) (ramseyXNeqY inp.dim d')

/-- Explicit conjunction form of `ramseySubstBody`. -/
theorem ramseySubstBody_eq (inp : RamseyLinInput) :
    ramseySubstBody inp =
      .and (inp.body.map (ramseySubstAtom inp.dim inp.numFree inp.numBound))
        (ramseyXNeqY inp.dim (inp.dim + 2 * inp.numBound)) := rfl

/-- Pack `(x, v₁, v₂)` into a vector of dimension `d + 2 * b`. -/
@[expose] def packRamseyVec {R : Type*} {d b : ℕ}
    (x : Fin d → R) (v₁ v₂ : Fin b → R) : Fin (d + 2 * b) → R := fun i =>
  if h1 : i.val < d then x ⟨i.val, h1⟩
  else if h2 : i.val - d < b then v₁ ⟨i.val - d, h2⟩
  else v₂ ⟨i.val - (d + b), by omega⟩

@[simp] theorem packRamseyVec_x {R : Type*} {d b : ℕ} (x : Fin d → R) (v₁ v₂ : Fin b → R)
    (i : Fin (d + 2 * b)) (h : i.val < d) : packRamseyVec x v₁ v₂ i = x ⟨i.val, h⟩ := by
  simp [packRamseyVec, h]
@[simp] theorem packRamseyVec_v1 {R : Type*} {d b : ℕ} (x : Fin d → R) (v₁ v₂ : Fin b → R)
    (i : Fin (d + 2 * b)) (h1 : d ≤ i.val) (h2 : i.val - d < b) :
    packRamseyVec x v₁ v₂ i = v₁ ⟨i.val - d, h2⟩ := by
  simp [packRamseyVec, not_lt.mpr h1, h2]
@[simp] theorem packRamseyVec_v2 {R : Type*} {d b : ℕ} (x : Fin d → R) (v₁ v₂ : Fin b → R)
    (i : Fin (d + 2 * b)) (h1 : d + b ≤ i.val) :
    packRamseyVec x v₁ v₂ i = v₂ ⟨i.val - (d + b), by omega⟩ := by
  have ha : ¬i.val < d := by omega
  have hb : ¬i.val - d < b := by omega
  simp [packRamseyVec, ha, hb]

/-- Evaluation of `ramseySubstExpr` on packed vectors matches `w = v₁ + w₂`. -/
theorem eval_ramseySubstExpr {R : Type*} [CommRing R] {d m b : ℕ}
    (x y : Fin d → R) (v₁ v₂ w₁ w₂ : Fin b → R) (z : Fin m → R) (e : LinExpr) :
    (ramseySubstExpr d m b e).eval
      (extend4 (packRamseyVec x v₁ v₂) (packRamseyVec y w₁ w₂) z (Fin.elim0 : Fin 0 → R)) =
    e.eval (extend4 x y z (v₁ + w₂)) := by
  let d' := d + 2 * b
  let val' := extend4 (packRamseyVec x v₁ v₂) (packRamseyVec y w₁ w₂) z (Fin.elim0 : Fin 0 → R)
  let val := extend4 x y z (v₁ + w₂)
  change (e.const : R) +
    ((e.terms.flatMap _).map fun p : ℤ × ℕ => (p.1 : R) * val' p.2).sum =
    (e.const : R) + (e.terms.map fun p : ℤ × ℕ => (p.1 : R) * val p.2).sum
  congr 1
  induction e.terms with
  | nil => simp
  | cons p rest ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      ih]
    congr 1
    by_cases h1 : p.2 < d
    · have h1' : p.2 < d' := by omega
      simp [h1, val', val, extend4_x _ _ _ _ h1', packRamseyVec]
    · by_cases h2 : p.2 < 2 * d
      · have h2d : p.2 - d < d := by omega
        have h2d' : p.2 - d < d' := by omega
        have hidx : d + (p.2 - d) = p.2 := by omega
        simp only [h1, h2, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero]
        dsimp only [val', val]
        rw [extend4_y _ _ _ _ h2d']
        conv_rhs => rw [← hidx]
        rw [extend4_y _ _ _ _ h2d]
        simp [packRamseyVec, h2d]
      · by_cases h3 : p.2 < 2 * d + m
        · have h3m : p.2 - 2 * d < m := by omega
          have hidx : 2 * d + (p.2 - 2 * d) = p.2 := by omega
          simp only [h1, h2, h3, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero]
          dsimp only [val', val]
          rw [extend4_z _ _ _ _ h3m]
          conv_rhs => rw [← hidx]
          rw [extend4_z _ _ _ _ h3m]
        · by_cases h4 : p.2 < 2 * d + m + b
          · have h4b : p.2 - (2 * d + m) < b := by omega
            have hidx : 2 * d + m + (p.2 - (2 * d + m)) = p.2 := by omega
            have hlt1 : d + (p.2 - (2 * d + m)) < d' := by omega
            have hlt2 : d + b + (p.2 - (2 * d + m)) < d' := by omega
            have hidx2 : d' + d + b + (p.2 - (2 * d + m)) = d' + (d + b + (p.2 - (2 * d + m))) :=
              by omega
            simp only [h1, h2, h3, h4, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, add_zero]
            dsimp only [val', val]
            rw [extend4_x _ _ _ _ hlt1, hidx2, extend4_y _ _ _ _ hlt2]
            conv_rhs => rw [← hidx]
            rw [extend4_w _ _ _ _ h4b]
            have hn1 : ¬d + (p.2 - (2 * d + m)) < d := by omega
            have hn2 : d + (p.2 - (2 * d + m)) - d < b := by omega
            have hn3 : ¬d + b + (p.2 - (2 * d + m)) < d := by omega
            have hn4 : ¬d + b + (p.2 - (2 * d + m)) - d < b := by omega
            simp only [packRamseyVec, hn1, hn2, hn3, hn4, ↓reduceDIte, Pi.add_apply]
            have heq1 : (⟨d + (p.2 - (2 * d + m)) - d, hn2⟩ : Fin b) =
                ⟨p.2 - (2 * d + m), h4b⟩ := by ext; simp
            have heq2 : (⟨d + b + (p.2 - (2 * d + m)) - (d + b), by omega⟩ : Fin b) =
                ⟨p.2 - (2 * d + m), h4b⟩ := by ext; simp
            rw [heq1, heq2, mul_add]
          · simp only [h1, h2, h3, h4, ↓reduceIte, List.map_nil, List.sum_nil]
            have hge : val p.2 = 0 := extend4_ge _ _ _ _ (by omega)
            rw [hge, mul_zero]

/-- Semantics of `ramseyXNeqY` over any linearly ordered ring. -/
theorem eval_ramseyXNeqY {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {d d' m : ℕ} (hd : d ≤ d') (X Y : Fin d' → R) (z : Fin m → R) :
    (ramseyXNeqY d d').eval (LinAtom.eval (extend4 X Y z (Fin.elim0 : Fin 0 → R))) ↔
      (fun l : Fin d => X ⟨l.val, by omega⟩) ≠ (fun l : Fin d => Y ⟨l.val, by omega⟩) := by
  simp only [ramseyXNeqY, BoolFormula.eval_disjList, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, hdisj⟩ heq
    have hl' : l < d' := by omega
    have hxy : X ⟨l, hl'⟩ = Y ⟨l, hl'⟩ := congrFun heq ⟨l, hl⟩
    simp only [BoolFormula.eval_atom, BoolFormula.eval_or, LinAtom.eval_lt, LinExpr.eval_sub,
      LinExpr.eval_var,
      extend4_x _ _ _ _ hl', extend4_y _ _ _ _ hl', sub_lt_zero] at hdisj
    rw [hxy] at hdisj
    exact hdisj.elim (lt_irrefl _) (lt_irrefl _)
  · intro hne
    have hex : ∃ l : Fin d, X ⟨l.val, by omega⟩ ≠ Y ⟨l.val, by omega⟩ := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨l, hl⟩ := hex
    have hl' : l.val < d' := by omega
    refine ⟨_, ⟨l.val, l.isLt, rfl⟩, ?_⟩
    simp only [BoolFormula.eval_atom, BoolFormula.eval_or, LinAtom.eval_lt, LinExpr.eval_sub,
      LinExpr.eval_var,
      extend4_x _ _ _ _ hl', extend4_y _ _ _ _ hl', sub_lt_zero]
    exact lt_or_gt_of_ne hl

/-- Size bound for `ramseySubstExpr`. -/
theorem size_ramseySubstExpr_le (d m b : ℕ) (e : LinExpr) :
    (ramseySubstExpr d m b e).size ≤ 2 * e.size := by
  simp only [ramseySubstExpr, LinExpr.size_eq_const_add_sum]
  suffices h : (((e.terms.flatMap fun p =>
      if p.2 < d then [(p.1, p.2)]
      else if p.2 < 2 * d then [(p.1, d + 2 * b + (p.2 - d))]
      else if p.2 < 2 * d + m then [(p.1, 2 * (d + 2 * b) + (p.2 - 2 * d))]
      else if p.2 < 2 * d + m + b then
        [(p.1, d + (p.2 - (2 * d + m))), (p.1, d + 2 * b + d + b + (p.2 - (2 * d + m)))]
      else []).map fun p => p.1.natAbs.size + 2).sum) ≤
      2 * (e.terms.map fun p => p.1.natAbs.size + 2).sum by omega
  induction e.terms with
  | nil => simp
  | cons p rest ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    split_ifs <;> simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> omega

/-- Size bound for `ramseyXNeqY`. -/
theorem size_ramseyXNeqY_le (d d' : ℕ) :
    (ramseyXNeqY d d').size LinAtom.size ≤ 25 * d + 1 := by
  dsimp only [ramseyXNeqY]
  have h1 := BoolFormula.size_disjList_le LinAtom.size ((List.range d).map fun l =>
    .or (.atom (.lt ((LinExpr.var l).sub (.var (d' + l)))))
        (.atom (.lt ((LinExpr.var (d' + l)).sub (.var l)))))
  have hsum : ∀ l : List ℕ,
      ((l.map fun k => BoolFormula.size LinAtom.size
        (.or (.atom (.lt ((LinExpr.var k).sub (.var (d' + k)))))
             (.atom (.lt ((LinExpr.var (d' + k)).sub (.var k)))))).sum) ≤ 24 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons k rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hitem : BoolFormula.size LinAtom.size
          (.or (.atom (.lt ((LinExpr.var k).sub (.var (d' + k)))))
               (.atom (.lt ((LinExpr.var (d' + k)).sub (.var k))))) = 19 := by
        simp only [BoolFormula.size_atom, BoolFormula.size_or, LinAtom.size_lt,
          LinExpr.size_eq_const_add_sum, LinExpr.sub_const, LinExpr.sub_terms,
            LinExpr.var_const, LinExpr.var_terms, List.map_cons, List.map_nil, List.cons_append,
              List.nil_append,
          List.sum_cons, List.sum_nil]
        decide
      omega
  have h2 := hsum (List.range d)
  simp only [List.map_map, Function.comp_def, List.length_map, List.length_range] at h1 h2
  omega

/-- Size bound for `ramseySubstBody`. -/
theorem size_ramseySubstBody_le (inp : RamseyLinInput) :
    (ramseySubstBody inp).size LinAtom.size ≤ 25 * inp.size + 2 := by
  dsimp only [ramseySubstBody]
  simp only [BoolFormula.size_and, RamseyLinInput.size_eq]
  have hmap : ∀ φ : BoolFormula LinAtom,
      (φ.map (ramseySubstAtom inp.dim inp.numFree inp.numBound)).size LinAtom.size ≤
        2 * φ.size LinAtom.size := by
    intro φ
    induction φ with
    | atom a =>
      cases a with
      | lt e =>
        have := size_ramseySubstExpr_le inp.dim inp.numFree inp.numBound e
        simp only [BoolFormula.map_atom, ramseySubstAtom, BoolFormula.size_atom,
          LinAtom.size_lt]; omega
      | eq e =>
        have := size_ramseySubstExpr_le inp.dim inp.numFree inp.numBound e
        simp only [BoolFormula.map_atom, ramseySubstAtom, BoolFormula.size_atom,
          LinAtom.size_eq]; omega
    | tt => simp
    | ff => simp
    | not φ ih => simp only [BoolFormula.map_not, BoolFormula.size_not]; omega
    | and φ ψ ih₁ ih₂ => simp only [BoolFormula.map_and, BoolFormula.size_and]; omega
    | or φ ψ ih₁ ih₂ => simp only [BoolFormula.map_or, BoolFormula.size_or]; omega
  have h1 := hmap inp.body
  have h2 := size_ramseyXNeqY_le inp.dim (inp.dim + 2 * inp.numBound)
  omega

/-! ### Step 2: Positive Strict-Inequality Form Over `ℤ` -/

/-- Convert a signed `LinAtom` `(pol, a)` into an equivalent positive Boolean combination of
strict inequalities `e < 0` over `ℤ`. -/
@[expose] def liaPosAtom : Bool × LinAtom → BoolFormula LinExpr
  | (true, .lt e) => .atom e
  | (false, .lt e) => .atom ⟨-e.const - 1, e.terms.map fun p => (-p.1, p.2)⟩
  | (true, .eq e) =>
    .and (.atom ⟨e.const - 1, e.terms⟩)
         (.atom ⟨-e.const - 1, e.terms.map fun p => (-p.1, p.2)⟩)
  | (false, .eq e) => .or (.atom e) (.atom e.neg)

@[simp] theorem liaPosAtom_true_lt (e : LinExpr) : liaPosAtom (true, .lt e) = .atom e := rfl
@[simp] theorem liaPosAtom_false_lt (e : LinExpr) :
    liaPosAtom (false, .lt e) = .atom ⟨-e.const - 1, e.terms.map fun p => (-p.1, p.2)⟩ := rfl
@[simp] theorem liaPosAtom_true_eq (e : LinExpr) :
    liaPosAtom (true, .eq e) =
      .and (.atom ⟨e.const - 1, e.terms⟩)
           (.atom ⟨-e.const - 1, e.terms.map fun p => (-p.1, p.2)⟩) := rfl
@[simp] theorem liaPosAtom_false_eq (e : LinExpr) :
    liaPosAtom (false, .eq e) = .or (.atom e) (.atom e.neg) := rfl

/-- Semantics of `liaPosAtom` over `ℤ`. -/
theorem eval_liaPosAtom (val : ℕ → ℤ) (p : Bool × LinAtom) :
    (liaPosAtom p).eval (fun e => e.eval val < 0) ↔
      if p.1 then p.2.eval val else ¬p.2.eval val := by
  rcases p with ⟨pol, a⟩
  have hneg : ∀ e : LinExpr,
      (⟨-e.const - 1, e.terms.map fun q => (-q.1, q.2)⟩ : LinExpr).eval val = -e.eval val - 1 := by
    intro e
    have h1 := LinExpr.eval_neg val e
    simp only [LinExpr.neg_const, LinExpr.neg_terms, LinExpr.eval_eq_const_add_sum,
      Int.cast_id] at h1 ⊢
    linarith
  have hsub1 : ∀ e : LinExpr,
      (⟨e.const - 1, e.terms⟩ : LinExpr).eval val = e.eval val - 1 := by
    intro e
    simp only [LinExpr.eval_eq_const_add_sum, Int.cast_id]
    linarith
  cases pol with
  | true =>
    cases a with
    | lt e => simp [liaPosAtom]
    | eq e =>
      simp only [liaPosAtom, BoolFormula.eval_atom, BoolFormula.eval_and, LinAtom.eval_eq,
        ↓reduceIte, hneg, hsub1]
      omega
  | false =>
    cases a with
    | lt e =>
      simp only [liaPosAtom, BoolFormula.eval_atom, LinAtom.eval_lt, Bool.false_eq_true, ↓reduceIte,
        hneg]
      omega
    | eq e =>
      simp only [liaPosAtom, BoolFormula.eval_atom, BoolFormula.eval_or, LinAtom.eval_eq,
        Bool.false_eq_true, ↓reduceIte,
        LinExpr.eval_neg]
      omega

/-- `liaPosAtom` always produces a positive Boolean formula. -/
theorem isPositive_liaPosAtom (p : Bool × LinAtom) : (liaPosAtom p).IsPositive := by
  rcases p with ⟨pol, a⟩
  cases pol <;> cases a <;> trivial

private theorem nat_size_add_one_le (n : ℕ) : (n + 1).size ≤ n.size + 1 := by
  rw [Nat.size_le]
  have h1 : n < 2 ^ n.size := Nat.lt_size_self n
  have h2 : 1 ≤ 2 ^ n.size := Nat.one_le_two_pow
  rw [pow_succ]; omega

private theorem int_sub_one_natAbs_size_le (c : ℤ) : (c - 1).natAbs.size ≤ c.natAbs.size + 1 := by
  have hle : (c - 1).natAbs ≤ c.natAbs + 1 := by omega
  exact (Nat.size_le_size hle).trans (nat_size_add_one_le c.natAbs)

/-- Size bound for `liaPosAtom`. -/
theorem size_liaPosAtom_le (p : Bool × LinAtom) :
    (liaPosAtom p).size LinExpr.size ≤ 4 * (p.2.size + 1) := by
  rcases p with ⟨pol, a⟩
  cases pol <;> cases a with
  | lt e =>
    simp only [liaPosAtom, BoolFormula.size_atom, LinAtom.size_lt, LinExpr.size_eq_const_add_sum,
      List.map_map,
      Function.comp_def, Int.natAbs_neg]
    have h1 := int_sub_one_natAbs_size_le (-e.const)
    rw [Int.natAbs_neg] at h1
    omega
  | eq e =>
    simp only [liaPosAtom, BoolFormula.size_atom, BoolFormula.size_and, BoolFormula.size_or,
      LinAtom.size_eq, LinExpr.size_eq_const_add_sum, LinExpr.neg_const, LinExpr.neg_terms,
        List.map_map,
      Function.comp_def, Int.natAbs_neg]
    have h1 := int_sub_one_natAbs_size_le e.const
    have h2 := int_sub_one_natAbs_size_le (-e.const)
    rw [Int.natAbs_neg] at h2
    omega

/-- Positive strict-inequality form of `ramseySubstBody inp` over `ℤ`. -/
@[expose] def ramseyLIAPosBody (inp : RamseyLinInput) : BoolFormula LinExpr :=
  ((ramseySubstBody inp).toNNF true).bind liaPosAtom

/-- Semantics of `ramseyLIAPosBody` over `ℤ`. -/
theorem eval_ramseyLIAPosBody (inp : RamseyLinInput) (val : ℕ → ℤ) :
    (ramseyLIAPosBody inp).eval (fun e => e.eval val < 0) ↔
      (ramseySubstBody inp).eval (LinAtom.eval val) := by
  simp only [ramseyLIAPosBody, BoolFormula.eval_bind, eval_liaPosAtom]
  simpa using BoolFormula.eval_toNNF (LinAtom.eval val) true (ramseySubstBody inp)

/-- `ramseyLIAPosBody` is always positive. -/
theorem isPositive_ramseyLIAPosBody (inp : RamseyLinInput) :
    (ramseyLIAPosBody inp).IsPositive :=
  BoolFormula.isPositive_bind (BoolFormula.isPositive_toNNF true _) isPositive_liaPosAtom

/-- Size bound for `ramseyLIAPosBody`. -/
theorem size_ramseyLIAPosBody_le (inp : RamseyLinInput) :
    (ramseyLIAPosBody inp).size LinExpr.size ≤ 100 * inp.size + 8 := by
  have h1 := BoolFormula.size_bind_le liaPosAtom (fun p : Bool × LinAtom => p.2.size)
    LinExpr.size 4 (by omega) size_liaPosAtom_le ((ramseySubstBody inp).toNNF true)
  have h2 := BoolFormula.size_toNNF_le LinAtom.size true (ramseySubstBody inp)
  have h3 := size_ramseySubstBody_le inp
  dsimp only [ramseyLIAPosBody]
  omega

/-! ### Step 3: Sparse Linear Expressions for `r_k, s_k, t_k, h_k` and Formula Construction -/

/-- Sparse expression for `r^T v` (variables `0 .. d'-1` of `e` relocated to `base .. base+d'-1`).
-/
@[expose, simps] def liaRExpr (d' base : ℕ) (e : LinExpr) : LinExpr :=
  ⟨0, e.terms.filterMap fun p => if p.2 < d' then some (p.1, base + p.2) else none⟩

/-- Sparse expression for `s^T v` (variables `d' .. 2*d'-1` of `e`, negated and relocated to
`base .. base+d'-1`). -/
@[expose, simps] def liaSExpr (d' base : ℕ) (e : LinExpr) : LinExpr :=
  ⟨0, e.terms.filterMap fun p =>
    if d' ≤ p.2 ∧ p.2 < 2 * d' then some (-p.1, base + (p.2 - d')) else none⟩

/-- Sparse expression for `t^T z + h` (variables `2*d' .. 2*d'+m-1` of `e` negated and relocated
to `0 .. m-1`, plus `-e.const`). -/
@[expose, simps] def liaTZExpr (d' m : ℕ) (e : LinExpr) : LinExpr :=
  ⟨-e.const, e.terms.filterMap fun p =>
    if 2 * d' ≤ p.2 ∧ p.2 < 2 * d' + m then some (-p.1, p.2 - 2 * d') else none⟩

/-- Sparse expression for `s^T a₀ + t^T z + h`. -/
@[expose] def liaGExpr (d' m : ℕ) (e : LinExpr) : LinExpr :=
  (liaSExpr d' m e).add (liaTZExpr d' m e)

/-- Variable index for `q_k` (`k`-th atom indicator) in `elimRamseyLIA`. -/
@[expose] def liaQVar (m d' k : ℕ) : ℕ := m + 2 * d' + 5 * k

/-- Explicit formula for `liaQVar`. -/
theorem liaQVar_eq (m d' k : ℕ) : liaQVar m d' k = m + 2 * d' + 5 * k := rfl

/-- Variable index for `p_{2k-1}` in `elimRamseyLIA`. -/
@[expose] def liaP1Var (m d' k : ℕ) : ℕ := m + 2 * d' + 5 * k + 1

/-- Variable index for `p_{2k}` in `elimRamseyLIA`. -/
@[expose] def liaP2Var (m d' k : ℕ) : ℕ := m + 2 * d' + 5 * k + 2

/-- Variable index for `ω_{2k-1}` in `elimRamseyLIA`. -/
@[expose] def liaW1Var (m d' k : ℕ) : ℕ := m + 2 * d' + 5 * k + 3

/-- Variable index for `ω_{2k}` in `elimRamseyLIA`. -/
@[expose] def liaW2Var (m d' k : ℕ) : ℕ := m + 2 * d' + 5 * k + 4

/-- `0`-or-`1` domain constraint `x_v = 0 ∨ x_v = 1`. -/
@[expose] def mkBoolDom (v : ℕ) : BoolFormula LinAtom :=
  .or (.atom (LinAtom.mkEq (.var v) .zero)) (.atom (LinAtom.mkEq (.var v) (.ofConst 1)))

/-- Semantics of `mkBoolDom v`. -/
theorem eval_mkBoolDom {R : Type*} [Ring R] [LT R] (val : ℕ → R) (v : ℕ) :
    (mkBoolDom v).eval (LinAtom.eval val) ↔ val v = 0 ∨ val v = 1 := by
  simp [mkBoolDom, sub_eq_zero]

/-- Atoms of `mkBoolDom v`. -/
theorem atoms_mkBoolDom (v : ℕ) :
    (mkBoolDom v).atoms = [LinAtom.mkEq (.var v) .zero, LinAtom.mkEq (.var v) (.ofConst 1)] := rfl

/-- Size of `mkBoolDom v`. -/
theorem size_mkBoolDom (v : ℕ) : (mkBoolDom v).size LinAtom.size = 14 := by
  simp only [mkBoolDom, BoolFormula.size_or, BoolFormula.size_atom, LinAtom.size_eq,
    LinAtom.mkEq_eq_eq, LinExpr.size_eq_const_add_sum, LinExpr.sub_const, LinExpr.sub_terms,
    LinExpr.var_const, LinExpr.var_terms, LinExpr.zero_const, LinExpr.zero_terms,
    LinExpr.ofConst_const, LinExpr.ofConst_terms, List.map_cons, List.map_nil, List.append_nil,
    List.sum_cons, List.sum_nil]
  decide

/-- Admissibility constraint `θ_k` (`main.tex:1312`) for atom index `k`. -/
@[expose] def liaThetaAtom (m d' k : ℕ) : BoolFormula LinAtom :=
  let p1 := liaP1Var m d' k
  let p2 := liaP2Var m d' k
  let w1 := liaW1Var m d' k
  let w2 := liaW2Var m d' k
  .and (mkBoolDom w1)
    (.and (mkBoolDom w2)
      (.or (.and (.atom (LinAtom.mkEq (.var w1) .zero))
                 (.atom (LinAtom.mkLt (.var p1) (.var p2))))
           (.atom (LinAtom.mkEq (.var w2) (.ofConst 1)))))

/-- Atoms of `liaThetaAtom m d' k`. -/
theorem atoms_liaThetaAtom (m d' k : ℕ) :
    (liaThetaAtom m d' k).atoms =
      (mkBoolDom (liaW1Var m d' k)).atoms ++
        ((mkBoolDom (liaW2Var m d' k)).atoms ++
          ([LinAtom.mkEq (.var (liaW1Var m d' k)) .zero,
            LinAtom.mkLt (.var (liaP1Var m d' k)) (.var (liaP2Var m d' k))] ++
            [LinAtom.mkEq (.var (liaW2Var m d' k)) (.ofConst 1)])) := rfl

/-- Compatibility constraint `q_k = 1 → γ_k` (`main.tex:1299-1301`) for atom `e` at index `k`. -/
@[expose] def liaGammaAtom (m d' k : ℕ) (e : LinExpr) : BoolFormula LinAtom :=
  let q := liaQVar m d' k
  let p1 := liaP1Var m d' k
  let p2 := liaP2Var m d' k
  let w1 := liaW1Var m d' k
  let w2 := liaW2Var m d' k
  let c1 := BoolFormula.imp (.atom (LinAtom.mkEq (.var w1) .zero))
    (.and (LinAtom.mkLe (liaRExpr d' m e) (.var p1))
          (LinAtom.mkLe (liaRExpr d' (m + d') e) .zero))
  let c2 := BoolFormula.imp (.atom (LinAtom.mkEq (.var w2) .zero))
    (.and (LinAtom.mkLe (.var p2) (liaGExpr d' m e))
          (LinAtom.mkLe .zero (liaSExpr d' (m + d') e)))
  let c3 := BoolFormula.imp (.atom (LinAtom.mkEq (.var w2) (.ofConst 1)))
    (.atom (LinAtom.mkLt .zero (liaSExpr d' (m + d') e)))
  BoolFormula.imp (.atom (LinAtom.mkEq (.var q) (.ofConst 1))) (.and c1 (.and c2 c3))

/-- Atoms of `liaGammaAtom m d' k e`. -/
theorem atoms_liaGammaAtom (m d' k : ℕ) (e : LinExpr) :
    (liaGammaAtom m d' k e).atoms =
      [LinAtom.mkEq (.var (liaQVar m d' k)) (.ofConst 1),
       LinAtom.mkEq (.var (liaW1Var m d' k)) .zero,
       .lt ((LinExpr.var (liaP1Var m d' k)).sub (liaRExpr d' m e)),
       .lt (LinExpr.zero.sub (liaRExpr d' (m + d') e)),
       LinAtom.mkEq (.var (liaW2Var m d' k)) .zero,
       .lt ((liaGExpr d' m e).sub (.var (liaP2Var m d' k))),
       .lt ((liaSExpr d' (m + d') e).sub .zero),
       LinAtom.mkEq (.var (liaW2Var m d' k)) (.ofConst 1),
       LinAtom.mkLt .zero (liaSExpr d' (m + d') e)] := rfl

/-- Non-zero step constraint `step ≠ 0` (`main.tex:1315`). -/
@[expose] def liaStepNeZero (m d' : ℕ) : BoolFormula LinAtom :=
  BoolFormula.disjList ((List.range d').map fun l =>
    .not (.atom (LinAtom.mkEq (.var (m + d' + l)) .zero)))

/-- Explicit disjunction form of `liaStepNeZero`. -/
theorem liaStepNeZero_eq (m d' : ℕ) :
    liaStepNeZero m d' =
      BoolFormula.disjList ((List.range d').map fun l =>
        .not (.atom (LinAtom.mkEq (.var (m + d' + l)) .zero))) := rfl

/-- Construct the linear-size existential LIA formula equivalent to `∃^ram x, y : ∃ w : body`
(**Theorem `main-presburger`**, `main.tex:1287-1317`). -/
@[expose, simps] def elimRamseyLIA (inp : RamseyLinInput) : ExLinFormula :=
  let m := inp.numFree
  let d' := inp.dim + 2 * inp.numBound
  let φPos := ramseyLIAPosBody inp
  let atoms := φPos.atoms
  let N := atoms.length
  let φ' := φPos.mapAtomsIdx fun k _ => LinAtom.mkEq (.var (liaQVar m d' k)) (.ofConst 1)
  let qDom := BoolFormula.conjList ((List.range N).map fun k => mkBoolDom (liaQVar m d' k))
  let theta := BoolFormula.conjList ((List.range N).map fun k => liaThetaAtom m d' k)
  let stepNe := liaStepNeZero m d'
  let gammas := BoolFormula.conjList (atoms.zipIdx.map fun p => liaGammaAtom m d' p.2 p.1)
  { numFree := m
    numBound := 2 * d' + 5 * N
    body := .and φ' (.and qDom (.and theta (.and stepNe gammas))) }

/-! ### Sparse Evaluation Identities Relating `liaRExpr`/`liaSExpr`/`liaTZExpr` to `intDot` -/

private theorem eval_filterMap_slice {R : Type*} [CommRing R] {n : ℕ}
    (terms : List (ℤ × ℕ)) (off base : ℕ) (sgn : ℤ) (val : ℕ → R) (v : Fin n → R)
    (hv : ∀ i : Fin n, val (base + i.val) = v i) :
    ((terms.filterMap fun p =>
      if off ≤ p.2 ∧ p.2 < off + n then some (sgn * p.1, base + (p.2 - off)) else none).map
      fun q => (q.1 : R) * val q.2).sum =
      ∑ i : Fin n, ((sgn * ((terms.filter fun q => q.2 == off + i.val).map Prod.fst).sum : ℤ) : R)
        * v i := by
  induction terms with
  | nil => simp
  | cons p rest ih =>
    simp only [List.filterMap_cons]
    have hfilt : ∀ i : Fin n,
        (((p :: rest).filter (fun q => q.2 == off + i.val)).map Prod.fst).sum =
        (if p.2 = off + i.val then p.1 else 0) +
        ((rest.filter (fun q => q.2 == off + i.val)).map Prod.fst).sum := fun i => by
      by_cases h : p.2 = off + i.val <;> simp [h]
    simp_rw [hfilt, mul_add]
    push_cast at ih ⊢
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib, ← ih]
    by_cases hp : off ≤ p.2 ∧ p.2 < off + n
    · simp only [hp, and_self, ↓reduceIte, List.map_cons, List.sum_cons]
      congr 1
      have hlt : p.2 - off < n := by omega
      rw [Finset.sum_eq_single ⟨p.2 - off, hlt⟩]
      · have heq : p.2 = off + (⟨p.2 - off, hlt⟩ : Fin n).val := by dsimp; omega
        rw [← hv ⟨p.2 - off, hlt⟩]
        simp only [eq_true heq, ↓reduceIte, Int.cast_mul]
      · intro b _ hb
        have hne : p.2 ≠ off + b.val := fun heq => hb (Fin.ext (by dsimp; omega))
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [hp, ↓reduceIte]
      have hzero : ∑ i : Fin n, (sgn : R) * (if p.2 = off + i.val then (p.1 : R) else 0) * v i =
          0 := Finset.sum_eq_zero fun i _ => by
        have hne : p.2 ≠ off + i.val := by omega
        simp [hne]
      rw [hzero, zero_add]

/-- Evaluating `liaRExpr` on a shifted block yields the corresponding dot product. -/
theorem eval_liaRExpr_eq_intDot {R : Type*} [CommRing R] {d' base : ℕ}
    (e : LinExpr) (val : ℕ → R) (v : Fin d' → R)
    (hv : ∀ i : Fin d', val (base + i.val) = v i) :
    (liaRExpr d' base e).eval val = ∑ i : Fin d', (e.coeff i.val : R) * v i := by
  have h := eval_filterMap_slice e.terms 0 base 1 val v hv
  simpa only [liaRExpr, LinExpr.eval_eq_const_add_sum, LinExpr.coeff_eq_sum_filter, Int.cast_zero,
    zero_add, Nat.zero_le, true_and, Nat.sub_zero, one_mul] using h

/-- Evaluating `liaSExpr` on a shifted block yields the negated `y`-block dot product. -/
theorem eval_liaSExpr_eq_intDot {R : Type*} [CommRing R] {d' base : ℕ}
    (e : LinExpr) (val : ℕ → R) (v : Fin d' → R)
    (hv : ∀ i : Fin d', val (base + i.val) = v i) :
    (liaSExpr d' base e).eval val = ∑ i : Fin d', (-e.coeff (d' + i.val) : R) * v i := by
  have h := eval_filterMap_slice e.terms d' base (-1) val v hv
  have h2d : d' + d' = 2 * d' := by omega
  simpa only [liaSExpr, LinExpr.eval_eq_const_add_sum, LinExpr.coeff_eq_sum_filter, Int.cast_zero,
    zero_add, h2d, neg_one_mul, Int.cast_neg] using h

/-- Evaluating `liaTZExpr` on `z` yields the negated `z`-block dot product plus `-e.const`. -/
theorem eval_liaTZExpr_eq_intDot {R : Type*} [CommRing R] {d' m : ℕ}
    (e : LinExpr) (val : ℕ → R) (z : Fin m → R)
    (hz : ∀ i : Fin m, val i.val = z i) :
    (liaTZExpr d' m e).eval val =
      (∑ i : Fin m, (-e.coeff (2 * d' + i.val) : R) * z i) + (-e.const : R) := by
  have h := eval_filterMap_slice e.terms (2 * d') 0 (-1) val z (fun i => by simpa using hz i)
  simp only [liaTZExpr, LinExpr.eval_eq_const_add_sum, LinExpr.coeff_eq_sum_filter, Int.cast_neg]
  rw [add_comm]
  congr 1
  simpa only [zero_add, neg_one_mul, Int.cast_neg] using h

private theorem eval_extend4_eq_sub_intDot {d' m : ℕ} (e : LinExpr)
    (X Y : Fin d' → ℤ) (z : Fin m → ℤ) :
    e.eval (extend4 X Y z (Fin.elim0 : Fin 0 → ℤ)) =
      intDot (fun i => e.coeff i.val) X -
      (intDot (fun i => -e.coeff (d' + i.val)) Y +
       intDot (fun i => -e.coeff (2 * d' + i.val)) z + (-e.const)) := by
  let val := extend4 X Y z (Fin.elim0 : Fin 0 → ℤ)
  have hre : (liaRExpr d' 0 e).eval val = intDot (fun i => e.coeff i.val) X := by
    simpa [intDot_eq_sum] using eval_liaRExpr_eq_intDot (base := 0) e val X
      (fun i => by simp [val])
  have hse : (liaSExpr d' d' e).eval val = intDot (fun i => -e.coeff (d' + i.val)) Y := by
    simpa [intDot_eq_sum] using eval_liaSExpr_eq_intDot (base := d') e val Y
      (fun i => by simp [val, extend4_y _ _ _ _ i.isLt])
  have htze : (liaTZExpr d' m e).eval (fun j => val (2 * d' + j)) =
      intDot (fun i => -e.coeff (2 * d' + i.val)) z + (-e.const) := by
    simpa [intDot_eq_sum] using eval_liaTZExpr_eq_intDot (d' := d') (m := m) e
      (fun j => val (2 * d' + j)) z (fun i => by simp [val, extend4_z _ _ _ _ i.isLt])
  rw [← hre, ← hse, add_assoc, ← htze]
  clear hre hse htze
  rcases e with ⟨c, terms⟩
  simp only [liaRExpr, liaSExpr, liaTZExpr, LinExpr.eval_eq_const_add_sum, Int.cast_id, zero_add]
  suffices hsum : (terms.map fun p => p.1 * val p.2).sum =
      ((terms.filterMap fun p => if p.2 < d' then some (p.1, p.2) else none).map
        fun p => p.1 * val p.2).sum -
      ((terms.filterMap fun p =>
        if d' ≤ p.2 ∧ p.2 < 2 * d' then some (-p.1, d' + (p.2 - d')) else none).map
        fun p => p.1 * val p.2).sum -
      ((terms.filterMap fun p =>
        if 2 * d' ≤ p.2 ∧ p.2 < 2 * d' + m then some (-p.1, p.2 - 2 * d') else none).map
        fun p => p.1 * val (2 * d' + p.2)).sum by linarith
  induction terms with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons, List.filterMap_cons]
    by_cases h1 : p.2 < d'
    · have hn2 : ¬(d' ≤ p.2 ∧ p.2 < 2 * d') := by omega
      have hn3 : ¬(2 * d' ≤ p.2 ∧ p.2 < 2 * d' + m) := by omega
      simp only [h1, hn2, hn3, ↓reduceIte, List.map_cons, List.sum_cons]
      linarith
    · by_cases h2 : d' ≤ p.2 ∧ p.2 < 2 * d'
      · have hn3 : ¬(2 * d' ≤ p.2 ∧ p.2 < 2 * d' + m) := by omega
        have heq : d' + (p.2 - d') = p.2 := by omega
        simp only [h1, h2, and_self, hn3, ↓reduceIte, List.map_cons, List.sum_cons, heq]
        linarith
      · by_cases h3 : 2 * d' ≤ p.2 ∧ p.2 < 2 * d' + m
        · have heq : 2 * d' + (p.2 - 2 * d') = p.2 := by omega
          simp only [h1, h2, h3, and_self, ↓reduceIte, List.map_cons, List.sum_cons, heq]
          linarith
        · have hv0 : val p.2 = 0 := extend4_ge _ _ _ _ (by omega)
          simp only [h1, h2, h3, ↓reduceIte, hv0, mul_zero, zero_add]
          exact ih

/-! ### Step 4: Semantic Equivalence (**Theorem `main-presburger`**) -/

/-- Build the conjunctive `PresburgerSystem` selected by an indicator list `sel : List (Fin N)`
from the atom list `atoms : List LinExpr`. -/
private def mkSelectedLIASys (d' m : ℕ) (atoms : List LinExpr) (sel : List (Fin atoms.length)) :
    PresburgerSystem d' m sel.length 0 where
  r i j := (atoms[(sel[i.val]'i.isLt).val]'(sel[i.val]'i.isLt).isLt).coeff j.val
  s i j := -(atoms[(sel[i.val]'i.isLt).val]'(sel[i.val]'i.isLt).isLt).coeff (d' + j.val)
  t i j := -(atoms[(sel[i.val]'i.isLt).val]'(sel[i.val]'i.isLt).isLt).coeff (2 * d' + j.val)
  h i := -(atoms[(sel[i.val]'i.isLt).val]'(sel[i.val]'i.isLt).isLt).const
  u i := Fin.elim0 i
  v i := Fin.elim0 i
  w i := Fin.elim0 i
  dConst i := Fin.elim0 i
  modPred i := Fin.elim0 i
  modEq i := Fin.elim0 i

/-- **Theorem `main-presburger`** (semantic equivalence, `main.tex:1073-1078` & `1265-1329`):
For every `RamseyLinInput` and parameter valuation `z : Fin inp.numFree → ℤ`, the existential LIA
formula `elimRamseyLIA inp` is satisfied at `z` if and only if
`∃^ram x, y : ∃ w : body(x, y, z, w)` holds over `ℤ`. -/
theorem elimRamseyLIA_sat_iff (inp : RamseyLinInput) (z : Fin inp.numFree → ℤ) :
    (elimRamseyLIA inp).Sat ℤ z ↔ inp.Holds ℤ z := by
  classical
  let m := inp.numFree
  let d' := inp.dim + 2 * inp.numBound
  let φPos := ramseyLIAPosBody inp
  let atoms := φPos.atoms
  let N := atoms.length
  -- First reduce `inp.Holds ℤ z` to an infinite clique for `φPos` on `Fin d' → ℤ`
  have hcl_iff : inp.Holds ℤ z ↔
      HasInfiniteClique (fun X Y : Fin d' → ℤ =>
        φPos.eval (fun e => e.eval (extend4 X Y z (Fin.elim0 : Fin 0 → ℤ)) < 0)) := by
    rw [ramsey_exists_presburger_ex]
    constructor
    · rintro ⟨seq, hseq_inj, hseq_edge⟩
      refine ⟨fun i => packRamseyVec (seq i).1 (seq i).2.1 (seq i).2.2, ?_, fun i j hij => ?_⟩
      · intro i j heq
        apply hseq_inj
        ext1
        · funext l
          have h := congrFun heq ⟨l.val, by omega⟩
          simpa [packRamseyVec, l.isLt] using h
        · ext1
          · funext l
            have h := congrFun heq ⟨inp.dim + l.val, by omega⟩
            have h1 : ¬inp.dim + l.val < inp.dim := by omega
            have h2 : inp.dim + l.val - inp.dim < inp.numBound := by omega
            simpa [packRamseyVec, h1, h2] using h
          · funext l
            have h := congrFun heq ⟨inp.dim + inp.numBound + l.val, by omega⟩
            have h1 : ¬inp.dim + inp.numBound + l.val < inp.dim := by omega
            have h2 : ¬inp.dim + inp.numBound + l.val - inp.dim < inp.numBound := by omega
            simpa [packRamseyVec, h1, h2] using h
      · dsimp only [φPos]
        rw [eval_ramseyLIAPosBody]
        obtain ⟨hbody, hne⟩ := hseq_edge hij
        constructor
        · rw [BoolFormula.eval_map]
          refine (BoolFormula.eval_congr_atoms fun a _ => ?_).mpr hbody
          cases a with
          | lt e =>
            simpa [Function.comp_apply, ramseySubstAtom] using
              congrArg (· < 0) (eval_ramseySubstExpr (seq i).1 (seq j).1
                (seq i).2.1 (seq i).2.2 (seq j).2.1 (seq j).2.2 z e)
          | eq e =>
            simpa [Function.comp_apply, ramseySubstAtom] using
              congrArg (· = 0) (eval_ramseySubstExpr (seq i).1 (seq j).1
                (seq i).2.1 (seq i).2.2 (seq j).2.1 (seq j).2.2 z e)
        · rw [eval_ramseyXNeqY (by omega : inp.dim ≤ d')]
          have h1 : (fun l : Fin inp.dim =>
              packRamseyVec (seq i).1 (seq i).2.1 (seq i).2.2 ⟨l.val, by omega⟩) = (seq i).1 := by
            funext l; simp [packRamseyVec, l.isLt]
          have h2 : (fun l : Fin inp.dim =>
              packRamseyVec (seq j).1 (seq j).2.1 (seq j).2.2 ⟨l.val, by omega⟩) = (seq j).1 := by
            funext l; simp [packRamseyVec, l.isLt]
          rw [h1, h2]
          exact hne
    · rintro ⟨seq, hseq_inj, hseq_edge⟩
      let unpack : (Fin d' → ℤ) → (Fin inp.dim → ℤ) × (Fin inp.numBound → ℤ) ×
          (Fin inp.numBound → ℤ) := fun X =>
        (fun l => X ⟨l.val, by omega⟩,
         fun l => X ⟨inp.dim + l.val, by omega⟩,
         fun l => X ⟨inp.dim + inp.numBound + l.val, by omega⟩)
      have hpack_unpack : ∀ X : Fin d' → ℤ,
          packRamseyVec (unpack X).1 (unpack X).2.1 (unpack X).2.2 = X := by
        intro X; funext i
        dsimp only [packRamseyVec, unpack]
        split_ifs with h1 h2
        · rfl
        · congr 1; ext; dsimp; omega
        · congr 1; ext; dsimp; omega
      refine ⟨fun i => unpack (seq i), ?_, fun i j hij => ?_⟩
      · intro i j heq
        dsimp only at heq
        apply hseq_inj
        rw [← hpack_unpack (seq i), ← hpack_unpack (seq j), heq]
      · have hpos := hseq_edge hij
        dsimp only [φPos] at hpos
        rw [eval_ramseyLIAPosBody] at hpos
        obtain ⟨hbody, hne⟩ := hpos
        rw [eval_ramseyXNeqY (by omega : inp.dim ≤ d')] at hne
        refine ⟨?_, hne⟩
        rw [BoolFormula.eval_map] at hbody
        refine (BoolFormula.eval_congr_atoms fun a _ => ?_).mp hbody
        cases a with
        | lt e =>
          have he := eval_ramseySubstExpr (unpack (seq i)).1 (unpack (seq j)).1
            (unpack (seq i)).2.1 (unpack (seq i)).2.2
            (unpack (seq j)).2.1 (unpack (seq j)).2.2 z e
          rw [hpack_unpack, hpack_unpack] at he
          simpa [Function.comp_apply, ramseySubstAtom] using congrArg (· < 0) he
        | eq e =>
          have he := eval_ramseySubstExpr (unpack (seq i)).1 (unpack (seq j)).1
            (unpack (seq i)).2.1 (unpack (seq i)).2.2
            (unpack (seq j)).2.1 (unpack (seq j)).2.2 z e
          rw [hpack_unpack, hpack_unpack] at he
          simpa [Function.comp_apply, ramseySubstAtom] using congrArg (· = 0) he
  rw [hcl_iff]
  constructor
  · -- Soundness: `elimRamseyLIA.Sat ℤ z → HasInfiniteClique φPos`
    rintro ⟨bound, hsat⟩
    let val := extend2 z bound
    have hsat' : (φPos.mapAtomsIdx fun k _ =>
          LinAtom.mkEq (.var (liaQVar m d' k)) (.ofConst 1)).eval (LinAtom.eval val) ∧
        (BoolFormula.conjList ((List.range N).map fun k => mkBoolDom (liaQVar m d' k))).eval
          (LinAtom.eval val) ∧
        (BoolFormula.conjList ((List.range N).map fun k => liaThetaAtom m d' k)).eval
          (LinAtom.eval val) ∧
        (liaStepNeZero m d').eval (LinAtom.eval val) ∧
        (BoolFormula.conjList (atoms.zipIdx.map fun p => liaGammaAtom m d' p.2 p.1)).eval
          (LinAtom.eval val) := by
      simpa [elimRamseyLIA, m, d', φPos, atoms, N, val] using hsat
    obtain ⟨hφ', hqDom, htheta, hstepNe, hgammas⟩ := hsat'
    let a₀ : Fin d' → ℤ := fun l => val (m + l.val)
    let step : Fin d' → ℤ := fun l => val (m + d' + l.val)
    let sel : List (Fin N) :=
      (List.finRange N).filter fun k => decide (val (liaQVar m d' k.val) = 1)
    let sys := mkSelectedLIASys d' m atoms sel
    let prof : PresburgerProfile sel.length := fun i =>
      let k := (sel[i.val]'i.isLt).val
      (if val (liaW1Var m d' k) = 1 then ⊤ else (val (liaP1Var m d' k) : WithTop ℤ),
       if val (liaW2Var m d' k) = 1 then ⊤ else (val (liaP2Var m d' k) : WithTop ℤ))
    have hstep_ne : step ≠ 0 := by
      simp only [liaStepNeZero, BoolFormula.eval_disjList, List.mem_map, List.mem_range] at hstepNe
      obtain ⟨_, ⟨l, hl, rfl⟩, hne⟩ := hstepNe
      simp only [BoolFormula.eval_atom, BoolFormula.eval_not, LinAtom.eval_eq, LinAtom.mkEq_eq_eq,
        LinExpr.eval_sub, LinExpr.eval_var,
        LinExpr.eval_zero, sub_zero] at hne
      intro h0
      exact hne (by simpa [step] using congrFun h0 ⟨l, hl⟩)
    have htheta_k : ∀ k : ℕ, k < N →
        (val (liaW1Var m d' k) = 0 ∨ val (liaW1Var m d' k) = 1) ∧
        (val (liaW2Var m d' k) = 0 ∨ val (liaW2Var m d' k) = 1) ∧
        ((val (liaW1Var m d' k) = 0 ∧ val (liaP1Var m d' k) < val (liaP2Var m d' k)) ∨
          val (liaW2Var m d' k) = 1) := by
      intro k hk
      simp only [BoolFormula.eval_conjList, List.mem_map, List.mem_range] at htheta
      have h := htheta _ ⟨k, hk, rfl⟩
      simp only [liaThetaAtom, mkBoolDom, BoolFormula.eval_atom, BoolFormula.eval_and,
        BoolFormula.eval_or, LinAtom.eval_lt, LinAtom.eval_eq, LinAtom.mkEq_eq_eq,
        LinAtom.mkLt_eq_lt, LinExpr.eval_sub, LinExpr.eval_var, LinExpr.eval_zero,
          LinExpr.eval_ofConst,
        Int.cast_id, sub_zero, sub_eq_zero, sub_lt_zero] at h
      exact h
    have hgam_k : ∀ (k : ℕ) (hk : k < N), val (liaQVar m d' k) = 1 →
        let e := atoms[k]'hk
        (val (liaW1Var m d' k) = 0 →
          intDot (fun l => e.coeff l.val) a₀ ≤ val (liaP1Var m d' k) ∧
          intDot (fun l => e.coeff l.val) step ≤ 0) ∧
        (val (liaW2Var m d' k) = 0 →
          val (liaP2Var m d' k) ≤
            intDot (fun l => -e.coeff (d' + l.val)) a₀ +
            intDot (fun l => -e.coeff (2 * d' + l.val)) z + (-e.const) ∧
          0 ≤ intDot (fun l => -e.coeff (d' + l.val)) step) ∧
        (val (liaW2Var m d' k) = 1 →
          0 < intDot (fun l => -e.coeff (d' + l.val)) step) := by
      intro k hk hqk
      simp only [BoolFormula.eval_conjList, List.mem_map] at hgammas
      have hmem : (atoms[k]'hk, k) ∈ atoms.zipIdx := by
        rw [List.mem_iff_getElem]
        exact ⟨k, by simpa [N] using hk, by simp [List.getElem_zipIdx]⟩
      have h := hgammas _ ⟨(atoms[k]'hk, k), hmem, rfl⟩
      simp only [liaGammaAtom, BoolFormula.eval_imp, BoolFormula.eval_atom, BoolFormula.eval_not,
        BoolFormula.eval_and, LinAtom.eval_lt, LinAtom.eval_eq, LinAtom.mkEq_eq_eq,
        LinAtom.mkLe_eq_not_lt, LinAtom.mkLt_eq_lt, LinExpr.eval_sub, LinExpr.eval_var,
          LinExpr.eval_zero,
        LinExpr.eval_ofConst, Int.cast_id, sub_zero, sub_eq_zero, sub_lt_zero, not_lt,
        liaGExpr, LinExpr.eval_add] at h
      have h' := h hqk
      have hr0 : (liaRExpr d' m (atoms[k]'hk)).eval val =
          intDot (fun l => (atoms[k]'hk).coeff l.val) a₀ := by
        simpa [intDot_eq_sum] using eval_liaRExpr_eq_intDot (atoms[k]'hk) val a₀ (fun _ => rfl)
      have hrs : (liaRExpr d' (m + d') (atoms[k]'hk)).eval val =
          intDot (fun l => (atoms[k]'hk).coeff l.val) step := by
        simpa [intDot_eq_sum] using eval_liaRExpr_eq_intDot (atoms[k]'hk) val step (fun _ => rfl)
      have hs0 : (liaSExpr d' m (atoms[k]'hk)).eval val =
          intDot (fun l => -(atoms[k]'hk).coeff (d' + l.val)) a₀ := by
        simpa [intDot_eq_sum] using eval_liaSExpr_eq_intDot (atoms[k]'hk) val a₀ (fun _ => rfl)
      have hss : (liaSExpr d' (m + d') (atoms[k]'hk)).eval val =
          intDot (fun l => -(atoms[k]'hk).coeff (d' + l.val)) step := by
        simpa [intDot_eq_sum] using eval_liaSExpr_eq_intDot (atoms[k]'hk) val step (fun _ => rfl)
      have htz : (liaTZExpr d' m (atoms[k]'hk)).eval val =
          intDot (fun l => -(atoms[k]'hk).coeff (2 * d' + l.val)) z + (-(atoms[k]'hk).const) := by
        simpa [intDot_eq_sum] using eval_liaTZExpr_eq_intDot (d' := d') (m := m) (atoms[k]'hk) val z
          (fun i => by simp [val, extend2_left _ _ i.isLt])
      rw [hr0, hrs, hs0, hss, htz, ← add_assoc] at h'
      exact h'
    have hsel_q : ∀ i : Fin sel.length, val (liaQVar m d' (sel[i.val]'i.isLt).val) = 1 := by
      intro i
      have hmem : sel[i.val]'i.isLt ∈ sel := List.getElem_mem i.isLt
      simp only [sel, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hmem
      exact hmem
    have hadm : prof.Admissible := by
      intro i
      let k := sel[i.val]'i.isLt
      obtain ⟨hw1, hw2, had⟩ := htheta_k k.val k.isLt
      dsimp only [prof]
      rcases had with ⟨hw10, hlt⟩ | hw21
      · by_cases h2 : val (liaW2Var m d' k.val) = 1
        · right; simp [k, h2]
        · left
          have h1 : val (liaW1Var m d' k.val) ≠ 1 := by omega
          simp only [k, h1, h2, ↓reduceIte]
          exact WithTop.coe_lt_coe.mpr hlt
      · right; simp [k, hw21]
    have hcomp : ∃ a, sys.CompatibleSeq prof z a := by
      rw [presburger_compatible_iff_arith_prog]
      refine ⟨a₀, step, hstep_ne, ?_, ?_, ?_, fun j => Fin.elim0 j⟩
      · intro i
        let k := sel[i.val]'i.isLt
        obtain ⟨hw1, hw2, _⟩ := htheta_k k.val k.isLt
        obtain ⟨hg1, hg2, _⟩ := hgam_k k.val k.isLt (hsel_q i)
        dsimp only [prof]
        constructor
        · by_cases h1 : val (liaW1Var m d' k.val) = 1
          · simp [k, h1]
          · have h10 : val (liaW1Var m d' k.val) = 0 := by omega
            simp only [k, h1, ↓reduceIte]
            exact (hg1 h10).1
        · by_cases h2 : val (liaW2Var m d' k.val) = 1
          · simp [k, h2]
          · have h20 : val (liaW2Var m d' k.val) = 0 := by omega
            simp only [k, h2, ↓reduceIte]
            exact (hg2 h20).1
      · intro i
        let k := sel[i.val]'i.isLt
        obtain ⟨hw1, hw2, _⟩ := htheta_k k.val k.isLt
        obtain ⟨hg1, hg2, _⟩ := hgam_k k.val k.isLt (hsel_q i)
        dsimp only [prof]
        constructor
        · intro hne1
          have h1 : val (liaW1Var m d' k.val) ≠ 1 := by intro h; simp [k, h] at hne1
          exact (hg1 (by omega)).2
        · intro hne2
          have h2 : val (liaW2Var m d' k.val) ≠ 1 := by intro h; simp [k, h] at hne2
          exact (hg2 (by omega)).2
      · intro i htop
        let k := sel[i.val]'i.isLt
        obtain ⟨_, _, hg3⟩ := hgam_k k.val k.isLt (hsel_q i)
        dsimp only [prof] at htop
        by_cases h2 : val (liaW2Var m d' k.val) = 1
        · exact hg3 h2
        · simp [k, h2] at htop
    obtain ⟨seq, hseq_inj, hseq_edge⟩ :=
      (presburger_clique_iff_admissible_compatible sys z).mpr ⟨prof, hadm, hcomp⟩
    refine ⟨seq, hseq_inj, fun i j hij => ?_⟩
    refine (isPositive_ramseyLIAPosBody inp).eval_of_mapAtomsIdx _ _ _ (fun k hk hqk => ?_) hφ'
    simp only [LinAtom.eval_eq, LinAtom.mkEq_eq_eq, LinExpr.eval_sub, LinExpr.eval_var,
      LinExpr.eval_ofConst, Int.cast_id, sub_eq_zero] at hqk
    have hmem : (⟨k, hk⟩ : Fin N) ∈ sel := by
      simp [sel, hqk]
    rw [List.mem_iff_getElem] at hmem
    obtain ⟨idx, hidx, heq_idx⟩ := hmem
    have hlt := (hseq_edge hij).1 ⟨idx, hidx⟩
    dsimp only [PresburgerSystem.f_eq_intDot, PresburgerSystem.g_eq_intDot, sys,
      mkSelectedLIASys] at hlt
    simp only [heq_idx] at hlt
    rw [eval_extend4_eq_sub_intDot]
    linarith
  · -- Completeness: `HasInfiniteClique φPos → elimRamseyLIA.Sat ℤ z`
    rintro ⟨seq, hseq_inj, hseq_edge⟩
    let col : ℕ → ℕ → (Fin N → Bool) := fun i j k =>
      decide ((atoms[k.val]'k.isLt).eval (extend4 (seq i) (seq j) z (Fin.elim0 : Fin 0 → ℤ)) < 0)
    obtain ⟨τ, sub, hsub_mono, hτ⟩ := ramsey_subseq col
    let sel : List (Fin N) := (List.finRange N).filter fun k => τ k
    let sys := mkSelectedLIASys d' m atoms sel
    have hcl_sys : HasInfiniteClique (sys.Holds z) := by
      refine ⟨seq ∘ sub, hseq_inj.comp hsub_mono.injective, fun i j hij => ⟨fun r => ?_,
        fun j => Fin.elim0 j⟩⟩
      let k := sel[r.val]'r.isLt
      have hτk : τ k = true := by
        have hmem : k ∈ sel := List.getElem_mem r.isLt
        simp only [sel, List.mem_filter, List.mem_finRange, true_and] at hmem
        exact hmem
      have hcol := congrFun (hτ hij) k
      simp only [col, hτk, decide_eq_true_eq] at hcol
      rw [eval_extend4_eq_sub_intDot] at hcol
      dsimp only [PresburgerSystem.f_eq_intDot, PresburgerSystem.g_eq_intDot, sys, mkSelectedLIASys,
        Function.comp_apply]
      dsimp only [k] at hcol
      linarith
    obtain ⟨prof, hadm, hcomp⟩ := (presburger_clique_iff_admissible_compatible sys z).mp hcl_sys
    obtain ⟨a₀, step, hstep_ne, hA0, hAdir, hBpos, _⟩ :=
      (presburger_compatible_iff_arith_prog sys prof z).mp hcomp
    -- Extend `prof` from `sel` to all `k : Fin N`
    let profFull : Fin N → ℤ × ℤ × ℤ × ℤ := fun k =>
      if hmem : k ∈ sel then
        let idx := sel.idxOf k
        have hidx : idx < sel.length := List.idxOf_lt_length_of_mem hmem
        let p := prof ⟨idx, hidx⟩
        (match p.1 with | ⊤ => 0 | (u : ℤ) => u,
         match p.2 with | ⊤ => 0 | (b : ℤ) => b,
         match p.1 with | ⊤ => 1 | (_ : ℤ) => 0,
         match p.2 with | ⊤ => 1 | (_ : ℤ) => 0)
      else (0, 1, 0, 0)
    let bound : Fin (2 * d' + 5 * N) → ℤ := fun idx =>
      if h1 : idx.val < d' then a₀ ⟨idx.val, h1⟩
      else if h2 : idx.val < 2 * d' then step ⟨idx.val - d', by omega⟩
      else
        let off := idx.val - 2 * d'
        let k : Fin N := ⟨off / 5, by omega⟩
        match off % 5 with
        | 0 => if τ k then 1 else 0
        | 1 => (profFull k).1
        | 2 => (profFull k).2.1
        | 3 => (profFull k).2.2.1
        | _ => (profFull k).2.2.2
    let val := extend2 z bound
    have hva0 : ∀ l : Fin d', val (m + l.val) = a₀ l := fun l => by
      have hlt : l.val < 2 * d' + 5 * N := by omega
      dsimp only [val]
      rw [extend2_right z bound hlt]
      simp [bound, l.isLt]
    have hvstep : ∀ l : Fin d', val (m + d' + l.val) = step l := fun l => by
      have hlt : d' + l.val < 2 * d' + 5 * N := by omega
      have hadd : m + d' + l.val = inp.numFree + (d' + l.val) := by dsimp [m]; omega
      have hn1 : ¬d' + l.val < d' := by omega
      have h2 : d' + l.val < 2 * d' := by omega
      dsimp only [val]
      rw [hadd, extend2_right z bound hlt]
      simp [bound, hn1, h2]
    have hvq : ∀ k : Fin N, val (liaQVar m d' k.val) = if τ k then 1 else 0 := fun k => by
      have hlt : 2 * d' + 5 * k.val < 2 * d' + 5 * N := by omega
      have hadd : liaQVar m d' k.val = inp.numFree + (2 * d' + 5 * k.val) := by
        dsimp [liaQVar, m]; omega
      have hn1 : ¬2 * d' + 5 * k.val < d' := by omega
      have hn2 : ¬2 * d' + 5 * k.val < 2 * d' := by omega
      dsimp only [val]
      rw [hadd, extend2_right z bound hlt]
      simp [bound, hn1, hn2]
    have hvp1 : ∀ k : Fin N, val (liaP1Var m d' k.val) = (profFull k).1 := fun k => by
      have hlt : 2 * d' + 5 * k.val + 1 < 2 * d' + 5 * N := by omega
      have hadd : liaP1Var m d' k.val = inp.numFree + (2 * d' + 5 * k.val + 1) := by
        dsimp [liaP1Var, m]; omega
      have hn1 : ¬2 * d' + 5 * k.val + 1 < d' := by omega
      have hn2 : ¬2 * d' + 5 * k.val + 1 < 2 * d' := by omega
      have hdiv : (2 * d' + 5 * k.val + 1 - 2 * d') / 5 = k.val := by omega
      have hmod : (2 * d' + 5 * k.val + 1 - 2 * d') % 5 = 1 := by omega
      dsimp only [val]
      rw [hadd, extend2_right z bound hlt]
      simp [bound, hn1, hn2, hdiv, hmod]
    have hvp2 : ∀ k : Fin N, val (liaP2Var m d' k.val) = (profFull k).2.1 := fun k => by
      have hlt : 2 * d' + 5 * k.val + 2 < 2 * d' + 5 * N := by omega
      have hadd : liaP2Var m d' k.val = inp.numFree + (2 * d' + 5 * k.val + 2) := by
        dsimp [liaP2Var, m]; omega
      have hn1 : ¬2 * d' + 5 * k.val + 2 < d' := by omega
      have hn2 : ¬2 * d' + 5 * k.val + 2 < 2 * d' := by omega
      have hdiv : (2 * d' + 5 * k.val + 2 - 2 * d') / 5 = k.val := by omega
      have hmod : (2 * d' + 5 * k.val + 2 - 2 * d') % 5 = 2 := by omega
      dsimp only [val]
      rw [hadd, extend2_right z bound hlt]
      simp [bound, hn1, hn2, hdiv, hmod]
    have hvw1 : ∀ k : Fin N, val (liaW1Var m d' k.val) = (profFull k).2.2.1 := fun k => by
      have hlt : 2 * d' + 5 * k.val + 3 < 2 * d' + 5 * N := by omega
      have hadd : liaW1Var m d' k.val = inp.numFree + (2 * d' + 5 * k.val + 3) := by
        dsimp [liaW1Var, m]; omega
      have hn1 : ¬2 * d' + 5 * k.val + 3 < d' := by omega
      have hn2 : ¬2 * d' + 5 * k.val + 3 < 2 * d' := by omega
      have hdiv : (2 * d' + 5 * k.val + 3 - 2 * d') / 5 = k.val := by omega
      have hmod : (2 * d' + 5 * k.val + 3 - 2 * d') % 5 = 3 := by omega
      dsimp only [val]
      rw [hadd, extend2_right z bound hlt]
      simp [bound, hn1, hn2, hdiv, hmod]
    have hvw2 : ∀ k : Fin N, val (liaW2Var m d' k.val) = (profFull k).2.2.2 := fun k => by
      have hlt : 2 * d' + 5 * k.val + 4 < 2 * d' + 5 * N := by omega
      have hadd : liaW2Var m d' k.val = inp.numFree + (2 * d' + 5 * k.val + 4) := by
        dsimp [liaW2Var, m]; omega
      have hn1 : ¬2 * d' + 5 * k.val + 4 < d' := by omega
      have hn2 : ¬2 * d' + 5 * k.val + 4 < 2 * d' := by omega
      have hdiv : (2 * d' + 5 * k.val + 4 - 2 * d') / 5 = k.val := by omega
      have hmod : (2 * d' + 5 * k.val + 4 - 2 * d') % 5 = 4 := by omega
      dsimp only [val]
      rw [hadd, extend2_right z bound hlt]
      simp [bound, hn1, hn2, hdiv, hmod]
    refine ⟨bound, ?_⟩
    simp only [elimRamseyLIA, BoolFormula.eval_and]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- `φ'` holds because `φPos` holds at `(seq (sub 0), seq (sub 1))`
      have h01 : sub 0 < sub 1 := hsub_mono (by omega : (0 : ℕ) < 1)
      have hsat01 := hseq_edge h01
      refine (BoolFormula.eval_mapAtomsIdx _ _ _ _ fun k hk => ?_).mpr hsat01
      have hcol := congrFun (hτ (by omega : (0 : ℕ) < 1)) ⟨k, hk⟩
      simp only [LinAtom.eval_eq, LinAtom.mkEq_eq_eq, LinExpr.eval_sub, LinExpr.eval_var,
        LinExpr.eval_ofConst, Int.cast_id, sub_eq_zero]
      change val (liaQVar m d' k) = 1 ↔ _
      rw [hvq ⟨k, hk⟩]
      simp only [col] at hcol
      dsimp only [atoms, φPos] at hcol
      cases htk : τ ⟨k, hk⟩
      · rw [htk] at hcol
        rw [decide_eq_false_iff_not] at hcol
        simp [hcol]
      · rw [htk] at hcol
        rw [decide_eq_true_eq] at hcol
        simp [hcol]
    · -- `qDom`
      simp only [BoolFormula.eval_conjList, List.mem_map, List.mem_range]
      rintro _ ⟨k, hk, rfl⟩
      simp only [mkBoolDom, BoolFormula.eval_atom, BoolFormula.eval_or, LinAtom.eval_eq,
        LinAtom.mkEq_eq_eq, LinExpr.eval_sub,
        LinExpr.eval_var, LinExpr.eval_zero, LinExpr.eval_ofConst, Int.cast_id, sub_zero,
        sub_eq_zero]
      change val (liaQVar m d' k) = 0 ∨ val (liaQVar m d' k) = 1
      rw [hvq ⟨k, hk⟩]
      cases τ ⟨k, hk⟩ <;> simp
    · -- `theta`
      simp only [BoolFormula.eval_conjList, List.mem_map, List.mem_range]
      rintro _ ⟨k, hk, rfl⟩
      simp only [liaThetaAtom, mkBoolDom, BoolFormula.eval_atom, BoolFormula.eval_and,
        BoolFormula.eval_or, LinAtom.eval_lt, LinAtom.eval_eq, LinAtom.mkEq_eq_eq,
        LinAtom.mkLt_eq_lt, LinExpr.eval_sub, LinExpr.eval_var, LinExpr.eval_zero,
          LinExpr.eval_ofConst,
        Int.cast_id, sub_zero, sub_eq_zero, sub_lt_zero]
      change (val (liaW1Var m d' k) = 0 ∨ val (liaW1Var m d' k) = 1) ∧
        (val (liaW2Var m d' k) = 0 ∨ val (liaW2Var m d' k) = 1) ∧
        ((val (liaW1Var m d' k) = 0 ∧ val (liaP1Var m d' k) < val (liaP2Var m d' k)) ∨
          val (liaW2Var m d' k) = 1)
      rw [hvp1 ⟨k, hk⟩, hvp2 ⟨k, hk⟩, hvw1 ⟨k, hk⟩, hvw2 ⟨k, hk⟩]
      dsimp only [profFull]
      split_ifs with hmem
      · have had := hadm ⟨sel.idxOf ⟨k, hk⟩, List.idxOf_lt_length_of_mem hmem⟩
        cases hp1 : (prof ⟨sel.idxOf ⟨k, hk⟩, List.idxOf_lt_length_of_mem hmem⟩).1 with
        | top =>
          cases hp2 : (prof ⟨sel.idxOf ⟨k, hk⟩, List.idxOf_lt_length_of_mem hmem⟩).2 with
          | top => simp
          | coe b =>
            rw [hp1, hp2] at had
            rcases had with hlt | htop
            · exact absurd hlt (not_lt_of_ge le_top)
            · simp at htop
        | coe u =>
          cases hp2 : (prof ⟨sel.idxOf ⟨k, hk⟩, List.idxOf_lt_length_of_mem hmem⟩).2 with
          | top => simp
          | coe b =>
            rw [hp1, hp2] at had
            have hub : u < b := by
              rcases had with hlt | htop
              · exact WithTop.coe_lt_coe.mp hlt
              · simp at htop
            simp [hub]
      · simp
    · -- `step ≠ 0`
      have hex : ∃ l : Fin d', step l ≠ 0 := by
        by_contra hall; push Not at hall; exact hstep_ne (funext hall)
      obtain ⟨l, hl⟩ := hex
      simp only [liaStepNeZero, BoolFormula.eval_disjList, List.mem_map, List.mem_range]
      refine ⟨_, ⟨l.val, l.isLt, rfl⟩, ?_⟩
      simp only [BoolFormula.eval_atom, BoolFormula.eval_not, LinAtom.eval_eq, LinAtom.mkEq_eq_eq,
        LinExpr.eval_sub, LinExpr.eval_var,
        LinExpr.eval_zero, sub_zero]
      change val (m + d' + l.val) ≠ 0
      rwa [hvstep l]
    · -- `gammas`
      simp only [BoolFormula.eval_conjList, List.mem_map]
      rintro _ ⟨⟨e, k⟩, hmem, rfl⟩
      rw [List.mem_iff_getElem] at hmem
      obtain ⟨idx, hidx, heq_pair⟩ := hmem
      simp only [List.length_zipIdx] at hidx
      simp only [List.getElem_zipIdx, zero_add, Prod.mk.injEq] at heq_pair
      obtain ⟨rfl, rfl⟩ := heq_pair
      simp only [liaGammaAtom, BoolFormula.eval_imp, BoolFormula.eval_atom, BoolFormula.eval_not,
        BoolFormula.eval_and, LinAtom.eval_lt, LinAtom.eval_eq, LinAtom.mkEq_eq_eq,
        LinAtom.mkLe_eq_not_lt, LinAtom.mkLt_eq_lt, LinExpr.eval_sub, LinExpr.eval_var,
          LinExpr.eval_zero,
        LinExpr.eval_ofConst, Int.cast_id, sub_zero, sub_eq_zero, sub_lt_zero, not_lt,
        liaGExpr, LinExpr.eval_add]
      change val (liaQVar m d' idx) = 1 → _
      intro hqk
      rw [hvq ⟨idx, hidx⟩] at hqk
      have hτ_true : τ ⟨idx, hidx⟩ = true := by
        cases h : τ ⟨idx, hidx⟩
        · simp [h] at hqk
        · rfl
      have hmem_sel : (⟨idx, hidx⟩ : Fin N) ∈ sel := by simp [sel, hτ_true]
      let r : Fin sel.length := ⟨sel.idxOf ⟨idx, hidx⟩, List.idxOf_lt_length_of_mem hmem_sel⟩
      have hsel_r : sel[r.val]'r.isLt = ⟨idx, hidx⟩ := List.getElem_idxOf r.isLt
      have hr0 : (liaRExpr d' m (atoms[idx]'hidx)).eval val = sys.f r a₀ := by
        have h := eval_liaRExpr_eq_intDot (atoms[idx]'hidx) val a₀ hva0
        simpa [PresburgerSystem.f_eq_intDot, intDot_eq_sum, sys, mkSelectedLIASys, hsel_r] using h
      have hrs : (liaRExpr d' (m + d') (atoms[idx]'hidx)).eval val = sys.f r step := by
        have h := eval_liaRExpr_eq_intDot (atoms[idx]'hidx) val step hvstep
        simpa [PresburgerSystem.f_eq_intDot, intDot_eq_sum, sys, mkSelectedLIASys, hsel_r] using h
      have hs0 : (liaSExpr d' m (atoms[idx]'hidx)).eval val = intDot (sys.s r) a₀ := by
        have h := eval_liaSExpr_eq_intDot (atoms[idx]'hidx) val a₀ hva0
        simpa [intDot_eq_sum, sys, mkSelectedLIASys, hsel_r] using h
      have hss : (liaSExpr d' (m + d') (atoms[idx]'hidx)).eval val = intDot (sys.s r) step := by
        have h := eval_liaSExpr_eq_intDot (atoms[idx]'hidx) val step hvstep
        simpa [intDot_eq_sum, sys, mkSelectedLIASys, hsel_r] using h
      have htz : (liaTZExpr d' m (atoms[idx]'hidx)).eval val =
          intDot (sys.t r) z + sys.h r := by
        have h := eval_liaTZExpr_eq_intDot (d' := d') (m := m) (atoms[idx]'hidx) val z
          (fun i => by simp [val, extend2_left _ _ i.isLt])
        simpa [intDot_eq_sum, sys, mkSelectedLIASys, hsel_r] using h
      change (val (liaW1Var m d' idx) = 0 →
          (liaRExpr d' m (atoms[idx]'hidx)).eval val ≤ val (liaP1Var m d' idx) ∧
          (liaRExpr d' (m + d') (atoms[idx]'hidx)).eval val ≤ 0) ∧
        (val (liaW2Var m d' idx) = 0 →
          val (liaP2Var m d' idx) ≤
            (liaSExpr d' m (atoms[idx]'hidx)).eval val +
            (liaTZExpr d' m (atoms[idx]'hidx)).eval val ∧
          0 ≤ (liaSExpr d' (m + d') (atoms[idx]'hidx)).eval val) ∧
        (val (liaW2Var m d' idx) = 1 →
          0 < (liaSExpr d' (m + d') (atoms[idx]'hidx)).eval val)
      rw [hr0, hrs, hs0, hss, htz, hvp1 ⟨idx, hidx⟩, hvp2 ⟨idx, hidx⟩,
        hvw1 ⟨idx, hidx⟩, hvw2 ⟨idx, hidx⟩]
      dsimp only [profFull]
      simp only [hmem_sel, ↓reduceDIte]
      refine ⟨?_, ?_, ?_⟩
      · intro hw10
        cases hp1 : (prof r).1 with
        | top => simp [r, hp1] at hw10
        | coe u =>
          have h1 := (hA0 r).1; rw [hp1] at h1
          have h2 := (hAdir r).1 (by rw [hp1]; simp)
          simpa [r, hp1] using And.intro h1 h2
      · intro hw20
        cases hp2 : (prof r).2 with
        | top => simp [r, hp2] at hw20
        | coe b =>
          have h1 := (hA0 r).2; rw [hp2] at h1
          have h2 := (hAdir r).2 (by rw [hp2]; simp)
          dsimp only [PresburgerSystem.g_eq_intDot] at h1
          simpa [r, hp2, add_assoc] using And.intro h1 h2
      · intro hw21
        cases hp2 : (prof r).2 with
        | top => exact hBpos r hp2
        | coe b => simp [r, hp2] at hw21

/-! ### Step 5: Linear Size Bound (**Theorem `main-presburger`**) -/

private theorem filterMap_size_sum_le (terms : List (ℤ × ℕ)) (f : ℤ × ℕ → Option (ℤ × ℕ))
    (hf : ∀ p q, f p = some q → q.1.natAbs = p.1.natAbs) :
    ((terms.filterMap f).map fun q => q.1.natAbs.size + 2).sum ≤
      (terms.map fun p => p.1.natAbs.size + 2).sum := by
  induction terms with
  | nil => simp
  | cons p rest ih =>
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
    cases hfp : f p with
    | none => dsimp only; omega
    | some q =>
      have hq := hf p q hfp
      simp only [List.map_cons, List.sum_cons, hq]
      omega

private theorem size_liaRExpr_le (d' base : ℕ) (e : LinExpr) :
    (liaRExpr d' base e).size ≤ e.size + 1 := by
  simp only [liaRExpr, LinExpr.size_eq_const_add_sum]
  have h0 : (Int.natAbs 0).size = 0 := by decide
  have h := filterMap_size_sum_le e.terms
    (fun p => if p.2 < d' then some (p.1, base + p.2) else none)
    (fun p q h => by split_ifs at h; cases h; rfl)
  omega

private theorem size_liaSExpr_le (d' base : ℕ) (e : LinExpr) :
    (liaSExpr d' base e).size ≤ e.size + 1 := by
  simp only [liaSExpr, LinExpr.size_eq_const_add_sum]
  have h0 : (Int.natAbs 0).size = 0 := by decide
  have h := filterMap_size_sum_le e.terms
    (fun p => if d' ≤ p.2 ∧ p.2 < 2 * d' then some (-p.1, base + (p.2 - d')) else none)
    (fun p q h => by split_ifs at h; cases h; simp)
  omega

private theorem size_liaGExpr_le (d' m : ℕ) (e : LinExpr) :
    (liaGExpr d' m e).size ≤ 2 * e.size + 2 := by
  simp only [liaGExpr, liaSExpr, liaTZExpr, LinExpr.add_const, LinExpr.add_terms,
    LinExpr.size_eq_const_add_sum, List.map_append,
    List.sum_append, zero_add, Int.natAbs_neg]
  have h1 := filterMap_size_sum_le e.terms
    (fun p => if d' ≤ p.2 ∧ p.2 < 2 * d' then some (-p.1, m + (p.2 - d')) else none)
    (fun p q h => by split_ifs at h; cases h; simp)
  have h2 := filterMap_size_sum_le e.terms
    (fun p => if 2 * d' ≤ p.2 ∧ p.2 < 2 * d' + m then some (-p.1, p.2 - 2 * d') else none)
    (fun p q h => by split_ifs at h; cases h; simp)
  omega

private theorem size_liaThetaAtom (m d' k : ℕ) :
    (liaThetaAtom m d' k).size LinAtom.size = 54 := by
  simp only [liaThetaAtom, size_mkBoolDom, BoolFormula.size_and, BoolFormula.size_or,
    BoolFormula.size_atom, LinAtom.size_eq, LinAtom.size_lt, LinAtom.mkEq_eq_eq,
    LinAtom.mkLt_eq_lt, LinExpr.size_eq_const_add_sum, LinExpr.sub_const, LinExpr.sub_terms,
    LinExpr.var_const, LinExpr.var_terms, LinExpr.zero_const, LinExpr.zero_terms,
    LinExpr.ofConst_const, LinExpr.ofConst_terms, List.map_cons, List.map_nil, List.cons_append,
    List.append_nil, List.nil_append, List.sum_cons, List.sum_nil]
  decide

private theorem size_liaGammaAtom_le (m d' k : ℕ) (e : LinExpr) :
    (liaGammaAtom m d' k e).size LinAtom.size ≤ 6 * e.size + 100 := by
  have hr1 := size_liaRExpr_le d' m e; have hr2 := size_liaRExpr_le d' (m + d') e
  have hs := size_liaSExpr_le d' (m + d') e; have hg := size_liaGExpr_le d' m e
  have hsub_size : ∀ e₁ e₂ : LinExpr, (e₁.sub e₂).size ≤ e₁.size + e₂.size := fun e₁ e₂ => by
    simp only [LinExpr.sub_const, LinExpr.sub_terms, LinExpr.size_eq_const_add_sum,
      List.map_append, List.sum_append, List.map_map, Function.comp_def, Int.natAbs_neg]
    have hconst : (e₁.const + -e₂.const).natAbs.size ≤
        e₁.const.natAbs.size + e₂.const.natAbs.size + 1 := by
      refine (Nat.size_le_size (by omega : (e₁.const + -e₂.const).natAbs ≤
        e₁.const.natAbs + e₂.const.natAbs)).trans (Nat.size_le.mpr ?_)
      have h1 := Nat.lt_size_self e₁.const.natAbs; have h2 := Nat.lt_size_self e₂.const.natAbs
      have h3 := Nat.pow_le_pow_right (n := 2) (by omega)
        (Nat.le_add_right e₁.const.natAbs.size e₂.const.natAbs.size)
      have h4 := Nat.pow_le_pow_right (n := 2) (by omega)
        (Nat.le_add_left e₂.const.natAbs.size e₁.const.natAbs.size)
      rw [pow_succ]; omega
    omega
  simp only [liaGammaAtom, BoolFormula.imp_eq_or_not, BoolFormula.size_and, BoolFormula.size_or,
    BoolFormula.size_not, BoolFormula.size_atom, LinAtom.size_eq, LinAtom.size_lt,
    LinAtom.mkEq_eq_eq, LinAtom.mkLe_eq_not_lt, LinAtom.mkLt_eq_lt]
  have hs1 := hsub_size (.var (liaQVar m d' k)) (.ofConst 1)
  have hs2 := hsub_size (.var (liaW1Var m d' k)) .zero
  have hs3 := hsub_size (.var (liaP1Var m d' k)) (liaRExpr d' m e)
  have hs4 := hsub_size .zero (liaRExpr d' (m + d') e)
  have hs5 := hsub_size (.var (liaW2Var m d' k)) .zero
  have hs6 := hsub_size (liaGExpr d' m e) (.var (liaP2Var m d' k))
  have hs7 := hsub_size (liaSExpr d' (m + d') e) .zero
  have hs8 := hsub_size (.var (liaW2Var m d' k)) (.ofConst 1)
  have hs9 := hsub_size .zero (liaSExpr d' (m + d') e)
  have hvar : ∀ v : ℕ, (LinExpr.var v).size = 4 := fun v => by
    simp only [LinExpr.size_eq_const_add_sum, LinExpr.var_const, LinExpr.var_terms, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil]; decide
  have hzero : LinExpr.zero.size = 1 := by decide
  have hone : (LinExpr.ofConst 1).size = 2 := by decide
  simp only [hvar, hzero, hone] at hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9; omega

/-- **Theorem `main-presburger`** (linear size bound, `main.tex:1073-1078`):
The existential LIA formula `elimRamseyLIA inp` has size linear in `inp.size`. -/
theorem size_elimRamseyLIA_le (inp : RamseyLinInput) :
    (elimRamseyLIA inp).size ≤ 20000 * inp.size + 2000 := by
  simp only [elimRamseyLIA, ExLinFormula.size_eq]
  set m := inp.numFree; set d' := inp.dim + 2 * inp.numBound
  set φPos := ramseyLIAPosBody inp; set atoms := φPos.atoms; set N := atoms.length
  have hφPos : φPos.size LinExpr.size ≤ 100 * inp.size + 8 := size_ramseyLIAPosBody_le inp
  have hN : N ≤ φPos.size LinExpr.size := BoolFormula.atoms_length_le_size LinExpr.size φPos
  have hsumAtoms : (atoms.map LinExpr.size).sum ≤ φPos.size LinExpr.size :=
    BoolFormula.sum_atoms_size_le LinExpr.size φPos
  have hd' : d' ≤ 2 * inp.size := by simp only [d', RamseyLinInput.size_eq]; omega
  have hm : m ≤ inp.size := by simp only [m, RamseyLinInput.size_eq]; omega
  have hφ' : (φPos.mapAtomsIdx fun k _ =>
      LinAtom.mkEq (.var (liaQVar m d' k)) (.ofConst 1)).size LinAtom.size ≤
      8 * φPos.size LinExpr.size :=
    BoolFormula.size_mapAtomsIdxAux_le _ LinExpr.size LinAtom.size 7 (fun k _ => by
      have hitem : (LinAtom.mkEq (.var (liaQVar m d' k)) (.ofConst 1)).size = 6 := by
        simp only [LinAtom.size_eq, LinAtom.mkEq_eq_eq, LinExpr.size_eq_const_add_sum,
          LinExpr.sub_const, LinExpr.sub_terms, LinExpr.var_const, LinExpr.var_terms,
          LinExpr.ofConst_const, LinExpr.ofConst_terms, List.map_cons, List.map_nil,
          List.append_nil, List.sum_cons, List.sum_nil]; decide
      omega) 0 φPos
  have hqDom : (BoolFormula.conjList ((List.range N).map fun k =>
      mkBoolDom (liaQVar m d' k))).size LinAtom.size ≤ 15 * N + 1 := by
    have h1 := BoolFormula.size_conjList_le LinAtom.size
      ((List.range N).map fun k => mkBoolDom (liaQVar m d' k))
    have h2 : (((List.range N).map fun k =>
        (mkBoolDom (liaQVar m d' k)).size LinAtom.size).sum) = 14 * N := by
      simp [size_mkBoolDom, mul_comm]
    simp only [List.map_map, Function.comp_def, List.length_map, List.length_range] at h1; omega
  have htheta : (BoolFormula.conjList ((List.range N).map fun k =>
      liaThetaAtom m d' k)).size LinAtom.size ≤ 55 * N + 1 := by
    have h1 := BoolFormula.size_conjList_le LinAtom.size
      ((List.range N).map fun k => liaThetaAtom m d' k)
    have h2 : (((List.range N).map fun k =>
        (liaThetaAtom m d' k).size LinAtom.size).sum) = 54 * N := by
      simp [size_liaThetaAtom, mul_comm]
    simp only [List.map_map, Function.comp_def, List.length_map, List.length_range] at h1; omega
  have hstep : (liaStepNeZero m d').size LinAtom.size ≤ 8 * d' + 1 := by
    dsimp only [liaStepNeZero]
    have h1 := BoolFormula.size_disjList_le LinAtom.size ((List.range d').map fun l =>
      .not (.atom (LinAtom.mkEq (.var (m + d' + l)) .zero)))
    have hitem : ∀ l : ℕ, (BoolFormula.not (.atom (LinAtom.mkEq (.var (m + d' + l)) .zero))).size
        LinAtom.size = 7 := fun l => by
      simp only [BoolFormula.size_not, BoolFormula.size_atom, LinAtom.size_eq, LinAtom.mkEq_eq_eq,
        LinExpr.size_eq_const_add_sum, LinExpr.sub_const, LinExpr.sub_terms, LinExpr.var_const,
        LinExpr.var_terms, LinExpr.zero_const, LinExpr.zero_terms, List.map_cons, List.map_nil,
        List.append_nil, List.sum_cons, List.sum_nil]; decide
    have h2 : (((List.range d').map fun l => (BoolFormula.not (.atom (LinAtom.mkEq
        (.var (m + d' + l)) .zero))).size LinAtom.size).sum) = 7 * d' := by simp [hitem, mul_comm]
    simp only [List.map_map, Function.comp_def, List.length_map, List.length_range] at h1; omega
  have hgam : (BoolFormula.conjList (atoms.zipIdx.map fun p =>
      liaGammaAtom m d' p.2 p.1)).size LinAtom.size ≤
      6 * (atoms.map LinExpr.size).sum + 101 * N + 1 := by
    have h1 := BoolFormula.size_conjList_le LinAtom.size
      (atoms.zipIdx.map fun p => liaGammaAtom m d' p.2 p.1)
    have h2 : ∀ (l : List LinExpr) (off : ℕ),
        ((l.zipIdx off).map fun p => (liaGammaAtom m d' p.2 p.1).size LinAtom.size).sum ≤
          6 * (l.map LinExpr.size).sum + 100 * l.length := fun l => by
      induction l with
      | nil => intro off; simp
      | cons e rest ih =>
        intro off; simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, List.length_cons]
        have he := size_liaGammaAtom_le m d' off e; have hr := ih (off + 1); omega
    have h3 := h2 atoms 0
    simp only [List.map_map, Function.comp_def, List.length_map, List.length_zipIdx] at h1 h3; omega
  simp only [BoolFormula.size_and]; omega

end Papers.arxiv_2311_04031
