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
public import Papers.arxiv_2311_04031.Ramsey.PresburgerMain
public import Papers.arxiv_2311_04031.Ramsey.RealProfiles
import Papers.arxiv_2311_04031.QE.RamseyExistsLRA
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ramsey Quantifier Elimination in Real & Rational Arithmetic (`thm:real-main`, `thm:rational-main`)

This module constructs the linear-size existential LRA / `⟨ℚ; +, <, 1, 0⟩` formula `elimRamseyLRA`
eliminating a Ramsey quantifier from an arbitrary existential linear arithmetic formula
(`main.tex:1332-1335`, `1614-1739`), and proves:

* `Papers.arxiv_2311_04031.elimRamseyLRA_sound`: soundness over every Archimedean linearly
  ordered field `K` (including both `ℝ` and `ℚ`), directly via `real_vectors_implies_compatible`
  and `real_compatible_implies_clique`.
* `Papers.arxiv_2311_04031.elimRamseyLRA_sat_iff_real`: full semantic equivalence over `ℝ`
  (**Theorem `thm:real-main`**).
* `Papers.arxiv_2311_04031.elimRamseyLRA_sat_iff_rat`: full semantic equivalence over `ℚ`
  (**Theorem `thm:rational-main`**), transferring real satisfiability to `ℚ` via
  `elementary_equiv_real_rat` and obtaining rational cliques from `elimRamseyLRA_sound`.

Linear size and polynomial-time computability of `elimRamseyLRA` are proved in
`Ramsey/RealMainPolyTime.lean`.
-/

public section

namespace Papers.arxiv_2311_04031

/-! ### Step 1: Positive Normal Form Over Linearly Ordered Rings -/

/-- Replace a polarized `LinAtom` by a positive Boolean combination of `LinAtom`s over any
linearly ordered commutative ring (`main.tex:1619-1621`). -/
@[expose] def lraPosAtom : Bool × LinAtom → BoolFormula LinAtom
  | (true, a) => .atom a
  | (false, .lt e) => .or (.atom (.eq e)) (.atom (.lt e.neg))
  | (false, .eq e) => .or (.atom (.lt e)) (.atom (.lt e.neg))

@[simp] theorem lraPosAtom_true (a : LinAtom) : lraPosAtom (true, a) = .atom a := rfl
@[simp] theorem lraPosAtom_false_lt (e : LinExpr) :
    lraPosAtom (false, .lt e) = .or (.atom (.eq e)) (.atom (.lt e.neg)) := rfl
@[simp] theorem lraPosAtom_false_eq (e : LinExpr) :
    lraPosAtom (false, .eq e) = .or (.atom (.lt e)) (.atom (.lt e.neg)) := rfl

/-- Semantics of `lraPosAtom` over any linearly ordered commutative ring. -/
theorem eval_lraPosAtom {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (val : ℕ → K) (p : Bool × LinAtom) :
    (lraPosAtom p).eval (LinAtom.eval val) ↔
      (if p.1 then p.2.eval val else ¬p.2.eval val) := by
  rcases p with ⟨pol, a⟩
  cases pol with
  | true => simp [lraPosAtom]
  | false =>
    cases a with
    | lt e =>
      simp only [lraPosAtom, BoolFormula.eval_atom,         BoolFormula.eval_or, LinAtom.eval_lt,
          LinAtom.eval_eq, LinExpr.eval_neg,
        Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro (heq | hneg) hlt <;> linarith
      · intro hnot
        have hge : 0 ≤ e.eval val := not_lt.mp hnot
        rcases eq_or_lt_of_le hge with heq | hpos
        · exact Or.inl heq.symm
        · exact Or.inr (by linarith)
    | eq e =>
      simp only [lraPosAtom, BoolFormula.eval_atom,         BoolFormula.eval_or, LinAtom.eval_lt,
          LinAtom.eval_eq, LinExpr.eval_neg,
        Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro (hlt | hneg) heq <;> linarith
      · intro hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl hlt
        · exact Or.inr (by linarith)

/-- `lraPosAtom` always yields a positive Boolean formula. -/
theorem isPositive_lraPosAtom (p : Bool × LinAtom) : (lraPosAtom p).IsPositive := by
  rcases p with ⟨pol, a⟩
  cases pol <;> cases a <;> simp [lraPosAtom]

/-- Linear size bound for `lraPosAtom`. -/
theorem size_lraPosAtom_le (p : Bool × LinAtom) :
    (lraPosAtom p).size LinAtom.size ≤ 3 * (p.2.size + 1) := by
  rcases p with ⟨pol, a⟩
  cases pol <;> cases a with
  | lt e =>
    simp only [lraPosAtom, BoolFormula.size_atom,       BoolFormula.size_or,
      LinAtom.size_lt, LinAtom.size_eq, LinExpr.size_eq_const_add_sum, LinExpr.neg_const,
          LinExpr.neg_terms,
      List.map_map, Function.comp_def, Int.natAbs_neg]
    omega
  | eq e =>
    simp only [lraPosAtom, BoolFormula.size_atom,       BoolFormula.size_or,
      LinAtom.size_lt, LinAtom.size_eq, LinExpr.size_eq_const_add_sum, LinExpr.neg_const,
          LinExpr.neg_terms,
      List.map_map, Function.comp_def, Int.natAbs_neg]
    omega

/-- Positive Boolean form of `ramseySubstBody inp` with `LinAtom` leaves (`main.tex:1619`). -/
@[expose] def ramseyLRAPosBody (inp : RamseyLinInput) : BoolFormula LinAtom :=
  ((ramseySubstBody inp).toNNF true).bind lraPosAtom

/-- Semantics of `ramseyLRAPosBody` over any linearly ordered commutative ring. -/
theorem eval_ramseyLRAPosBody {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (inp : RamseyLinInput) (val : ℕ → K) :
    (ramseyLRAPosBody inp).eval (LinAtom.eval val) ↔
      (ramseySubstBody inp).eval (LinAtom.eval val) := by
  simp only [ramseyLRAPosBody, BoolFormula.eval_bind, eval_lraPosAtom]
  simpa using BoolFormula.eval_toNNF (LinAtom.eval val) true (ramseySubstBody inp)

/-- `ramseyLRAPosBody` is always positive. -/
theorem isPositive_ramseyLRAPosBody (inp : RamseyLinInput) :
    (ramseyLRAPosBody inp).IsPositive :=
  BoolFormula.isPositive_bind (BoolFormula.isPositive_toNNF true _) isPositive_lraPosAtom

/-- Linear size bound for `ramseyLRAPosBody`. -/
theorem size_ramseyLRAPosBody_le (inp : RamseyLinInput) :
    (ramseyLRAPosBody inp).size LinAtom.size ≤ 75 * inp.size + 6 := by
  have h1 := BoolFormula.size_bind_le lraPosAtom (fun p : Bool × LinAtom => p.2.size)
    LinAtom.size 3 (by omega) size_lraPosAtom_le ((ramseySubstBody inp).toNNF true)
  have h2 := BoolFormula.size_toNNF_le LinAtom.size true (ramseySubstBody inp)
  have h3 := size_ramseySubstBody_le inp
  dsimp only [ramseyLRAPosBody]
  omega

/-! ### Step 2: Variable Layout and Formula Construction (`main.tex:1625-1678`) -/

/-- Variable index for atom indicator `q_k` in `elimRamseyLRA`. -/
@[expose] def lraQVar (m d' k : ℕ) : ℕ := m + 3 * d' + 5 * k

/-- Explicit formula for `lraQVar`. -/
theorem lraQVar_eq (m d' k : ℕ) : lraQVar m d' k = m + 3 * d' + 5 * k := rfl

/-- Variable index for limit value `ρ_k` in `elimRamseyLRA`. -/
@[expose] def lraRhoVar (m d' k : ℕ) : ℕ := m + 3 * d' + 5 * k + 1

/-- Variable index for limit value `σ_k` in `elimRamseyLRA`. -/
@[expose] def lraSigmaVar (m d' k : ℕ) : ℕ := m + 3 * d' + 5 * k + 2

/-- Variable index for convergence type code `t_{ρ,k}` in `elimRamseyLRA`. -/
@[expose] def lraTRhoVar (m d' k : ℕ) : ℕ := m + 3 * d' + 5 * k + 3

/-- Variable index for convergence type code `t_{σ,k}` in `elimRamseyLRA`. -/
@[expose] def lraTSigmaVar (m d' k : ℕ) : ℕ := m + 3 * d' + 5 * k + 4

/-- Atomic equality `x_v = c` for an integer constant `c`. -/
@[expose] def mkEqInt (v : ℕ) (c : ℤ) : BoolFormula LinAtom :=
  .atom (LinAtom.mkEq (.var v) (.ofConst c))

/-- Explicit atomic form of `mkEqInt`. -/
theorem mkEqInt_eq (v : ℕ) (c : ℤ) :
    mkEqInt v c = .atom (LinAtom.mkEq (.var v) (.ofConst c)) := rfl

/-- Domain constraint `x_v ∈ {-2, -1, 0, 1, 2}` (`main.tex:1667`). -/
@[expose] def mkDom5 (v : ℕ) : BoolFormula LinAtom :=
  .or (mkEqInt v (-2))
    (.or (mkEqInt v (-1)) (.or (mkEqInt v 0) (.or (mkEqInt v 1) (mkEqInt v 2))))

/-- Explicit disjunction form of `mkDom5`. -/
theorem mkDom5_eq (v : ℕ) :
    mkDom5 v = .or (mkEqInt v (-2))
      (.or (mkEqInt v (-1)) (.or (mkEqInt v 0) (.or (mkEqInt v 1) (mkEqInt v 2)))) := rfl

/-- Domain constraint `x_v ∈ {-1, 0, 1, 2}` (`main.tex:1667`). -/
@[expose] def mkDom4 (v : ℕ) : BoolFormula LinAtom :=
  .or (mkEqInt v (-1)) (.or (mkEqInt v 0) (.or (mkEqInt v 1) (mkEqInt v 2)))

/-- Explicit disjunction form of `mkDom4`. -/
theorem mkDom4_eq (v : ℕ) :
    mkDom4 v = .or (mkEqInt v (-1)) (.or (mkEqInt v 0) (.or (mkEqInt v 1) (mkEqInt v 2))) := rfl

/-- Admissibility constraint `θ_k` for a strict inequality atom `e < 0` (`main.tex:1666-1671`,
including the `t_{σ,k} ≠ 2` guard on `t_{ρ,k} = 1` matching `RealProfile.Admissible`). -/
@[expose] def lraThetaLt (m d' k : ℕ) (e : LinExpr) : BoolFormula LinAtom :=
  let ρ := lraRhoVar m d' k
  let σ := lraSigmaVar m d' k
  let tρ := lraTRhoVar m d' k
  let tσ := lraTSigmaVar m d' k
  let rhs := (LinExpr.var σ).add (liaTZExpr d' m e)
  let cStrict := BoolFormula.imp
    (.or (.and (.or (mkEqInt tρ (-1)) (mkEqInt tρ 0)) (.or (mkEqInt tσ 0) (mkEqInt tσ 1)))
         (.and (mkEqInt tρ (-1)) (mkEqInt tσ (-1))))
    (.atom (LinAtom.mkLt (.var ρ) rhs))
  let cWeak := BoolFormula.imp
    (.or (.and (mkEqInt tρ 0) (mkEqInt tσ (-1)))
         (.and (mkEqInt tρ 1) (.not (mkEqInt tσ 2))))
    (LinAtom.mkLe (.var ρ) rhs)
  .and (mkDom5 tρ) (.and (mkDom4 tσ)
    (.and (BoolFormula.imp (mkEqInt tρ 2) (mkEqInt tσ 2))
      (.and cStrict cWeak)))

/-- Admissibility constraint `θ_k` for atom `a` at index `k`. -/
@[expose] def lraThetaAtom (m d' k : ℕ) : LinAtom → BoolFormula LinAtom
  | .lt e => lraThetaLt m d' k e
  | .eq _ => .tt

@[simp] theorem lraThetaAtom_lt (m d' k : ℕ) (e : LinExpr) :
    lraThetaAtom m d' k (.lt e) = lraThetaLt m d' k e := rfl
@[simp] theorem lraThetaAtom_eq (m d' k : ℕ) (e : LinExpr) :
    lraThetaAtom m d' k (.eq e) = .tt := rfl

/-- Compatibility constraint `q_k = 1 → λ_k ∧ χ_k ∧ δ_k ∧ μ_k` for a strict inequality atom
`e < 0` (`main.tex:1637-1659`). -/
@[expose] def lraGammaLt (m d' k : ℕ) (e : LinExpr) : BoolFormula LinAtom :=
  let q := lraQVar m d' k
  let ρ := lraRhoVar m d' k
  let σ := lraSigmaVar m d' k
  let tρ := lraTRhoVar m d' k
  let tσ := lraTSigmaVar m d' k
  let ra := liaRExpr d' m e
  let rdc := liaRExpr d' (m + d') e
  let rdinf := liaRExpr d' (m + 2 * d') e
  let sa := liaSExpr d' m e
  let sdc := liaSExpr d' (m + d') e
  let sdinf := liaSExpr d' (m + 2 * d') e
  let lam := .and
    (BoolFormula.imp (.or (mkEqInt tρ (-1)) (mkEqInt tρ 1))
      (.and (.atom (LinAtom.mkEq ra (.var ρ))) (.atom (LinAtom.mkEq rdinf .zero))))
    (BoolFormula.imp (.or (mkEqInt tσ (-1)) (mkEqInt tσ 1))
      (.and (.atom (LinAtom.mkEq sa (.var σ))) (.atom (LinAtom.mkEq sdinf .zero))))
  let chi := .and
    (BoolFormula.imp (mkEqInt tρ 0)
      (.and (.atom (LinAtom.mkEq ra (.var ρ)))
        (.and (.atom (LinAtom.mkEq rdc .zero)) (.atom (LinAtom.mkEq rdinf .zero)))))
    (BoolFormula.imp (mkEqInt tσ 0)
      (.and (.atom (LinAtom.mkEq sa (.var σ)))
        (.and (.atom (LinAtom.mkEq sdc .zero)) (.atom (LinAtom.mkEq sdinf .zero)))))
  let del := .and
    (BoolFormula.imp (mkEqInt tρ (-1)) (.atom (LinAtom.mkLt rdc .zero)))
    (.and (BoolFormula.imp (mkEqInt tρ 1) (.atom (LinAtom.mkLt .zero rdc)))
      (.and (BoolFormula.imp (mkEqInt tσ (-1)) (.atom (LinAtom.mkLt sdc .zero)))
        (BoolFormula.imp (mkEqInt tσ 1) (.atom (LinAtom.mkLt .zero sdc)))))
  let mu := .and
    (BoolFormula.imp (mkEqInt tρ (-2)) (.atom (LinAtom.mkLt rdinf .zero)))
    (.and (BoolFormula.imp (mkEqInt tρ 2) (.atom (LinAtom.mkLt .zero rdinf)))
      (.and (BoolFormula.imp (mkEqInt tσ (-2)) (.atom (LinAtom.mkLt sdinf .zero)))
        (BoolFormula.imp (mkEqInt tσ 2) (.atom (LinAtom.mkLt .zero sdinf)))))
  BoolFormula.imp (mkEqInt q 1) (.and lam (.and chi (.and del mu)))

/-- Compatibility constraint `q_k = 1 → ε_k` for an equality atom `e = 0` (`main.tex:1661-1664`). -/
@[expose] def lraGammaEq (m d' k : ℕ) (e : LinExpr) : BoolFormula LinAtom :=
  let q := lraQVar m d' k
  let ua := liaRExpr d' m e
  let udc := liaRExpr d' (m + d') e
  let udinf := liaRExpr d' (m + 2 * d') e
  let va := liaSExpr d' m e
  let vdc := liaSExpr d' (m + d') e
  let vdinf := liaSExpr d' (m + 2 * d') e
  let wz := liaTZExpr d' m e
  BoolFormula.imp (mkEqInt q 1)
    (.and (.atom (LinAtom.mkEq udc .zero))
      (.and (.atom (LinAtom.mkEq udinf .zero))
        (.and (.atom (LinAtom.mkEq vdc .zero))
          (.and (.atom (LinAtom.mkEq vdinf .zero))
            (.atom (LinAtom.mkEq (ua.sub va) wz))))))

/-- Compatibility constraint for atom `a` at index `k`. -/
@[expose] def lraGammaAtom (m d' k : ℕ) : LinAtom → BoolFormula LinAtom
  | .lt e => lraGammaLt m d' k e
  | .eq e => lraGammaEq m d' k e

@[simp] theorem lraGammaAtom_lt (m d' k : ℕ) (e : LinExpr) :
    lraGammaAtom m d' k (.lt e) = lraGammaLt m d' k e := rfl
@[simp] theorem lraGammaAtom_eq (m d' k : ℕ) (e : LinExpr) :
    lraGammaAtom m d' k (.eq e) = lraGammaEq m d' k e := rfl

/-- Construct the linear-size existential LRA / `⟨ℚ; +, <, 1, 0⟩` formula equivalent to
`∃^ram x, y : ∃ w : body` (**Theorems `thm:real-main` and `thm:rational-main`**,
`main.tex:1614-1739`). -/
@[expose, simps] def elimRamseyLRA (inp : RamseyLinInput) : ExLinFormula :=
  let m := inp.numFree
  let d' := inp.dim + 2 * inp.numBound
  let φPos := ramseyLRAPosBody inp
  let atoms := φPos.atoms
  let N := atoms.length
  let φ' := φPos.mapAtomsIdx fun k _ => LinAtom.mkEq (.var (lraQVar m d' k)) (.ofConst 1)
  let qDom := BoolFormula.conjList ((List.range N).map fun k => mkBoolDom (lraQVar m d' k))
  let theta := BoolFormula.conjList (atoms.zipIdx.map fun p => lraThetaAtom m d' p.2 p.1)
  let stepNe := liaStepNeZero m d'
  let gammas := BoolFormula.conjList (atoms.zipIdx.map fun p => lraGammaAtom m d' p.2 p.1)
  { numFree := m
    numBound := 3 * d' + 5 * N
    body := .and φ' (.and qDom (.and theta (.and stepNe gammas))) }

/-- Size upper bound for `lraThetaLt`. -/
theorem size_lraThetaLt_le (m d' k : ℕ) (e : LinExpr) :
    (lraThetaLt m d' k e).size LinAtom.size ≤ 2 * (liaTZExpr d' m e).size + 260 := by
  simp only [lraThetaLt, mkDom5, mkDom4, mkEqInt, BoolFormula.size_atom, BoolFormula.size_not,
    BoolFormula.size_and, BoolFormula.size_or, BoolFormula.imp_eq_or_not, LinAtom.mkEq_eq_eq,
    LinAtom.mkLt_eq_lt, LinAtom.mkLe_eq_not_lt, LinAtom.size_lt, LinAtom.size_eq,
    LinExpr.add_const, LinExpr.add_terms, LinExpr.sub_const, LinExpr.sub_terms, LinExpr.var_const,
    LinExpr.var_terms, LinExpr.ofConst_const, LinExpr.ofConst_terms, LinExpr.size_eq_const_add_sum,
    List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.map_map, Function.comp_def, Int.natAbs_neg]
  have h0 : Nat.size 0 = 0 := by decide
  have h1 : Nat.size 1 = 1 := by decide
  have h2 : (Int.natAbs 2).size = 2 := by decide
  have hsz := LinExpr.size_eq_const_add_sum (liaTZExpr d' m e)
  simp only [neg_neg, neg_zero, zero_add, add_zero, Int.natAbs_zero, Int.natAbs_one, Int.natAbs_neg,
    h0, h1, h2] at *
  omega

/-- Size upper bound for `lraGammaLt`. -/
theorem size_lraGammaLt_le (m d' k : ℕ) (e : LinExpr) :
    (lraGammaLt m d' k e).size LinAtom.size ≤
      2 * (liaRExpr d' m e).size + 3 * (liaRExpr d' (m + d') e).size +
        4 * (liaRExpr d' (m + 2 * d') e).size + 2 * (liaSExpr d' m e).size +
        3 * (liaSExpr d' (m + d') e).size + 4 * (liaSExpr d' (m + 2 * d') e).size + 350 := by
  simp only [lraGammaLt, mkEqInt, BoolFormula.size_atom, BoolFormula.size_not, BoolFormula.size_and,
    BoolFormula.size_or, BoolFormula.imp_eq_or_not, LinAtom.mkEq_eq_eq, LinAtom.mkLt_eq_lt,
    LinAtom.size_lt, LinAtom.size_eq, LinExpr.sub_const, LinExpr.sub_terms, LinExpr.var_const,
    LinExpr.var_terms, LinExpr.ofConst_const, LinExpr.ofConst_terms, LinExpr.zero_const,
    LinExpr.zero_terms, LinExpr.size_eq_const_add_sum, List.map_append, List.sum_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.map_map, Function.comp_def,
    Int.natAbs_neg, Int.natAbs_zero, Int.natAbs_one, zero_add, add_zero, neg_zero]
  have h0 : Nat.size 0 = 0 := by decide
  have h1 : Nat.size 1 = 1 := by decide
  have h2 : (Int.natAbs 2).size = 2 := by decide
  simp only [h0, h1, h2]
  have hr1 := LinExpr.size_eq_const_add_sum (liaRExpr d' m e)
  have hr2 := LinExpr.size_eq_const_add_sum (liaRExpr d' (m + d') e)
  have hr3 := LinExpr.size_eq_const_add_sum (liaRExpr d' (m + 2 * d') e)
  have hs1 := LinExpr.size_eq_const_add_sum (liaSExpr d' m e)
  have hs2 := LinExpr.size_eq_const_add_sum (liaSExpr d' (m + d') e)
  have hs3 := LinExpr.size_eq_const_add_sum (liaSExpr d' (m + 2 * d') e)
  simp only [liaRExpr_const, liaSExpr_const, Int.natAbs_zero,
    h0] at hr1 hr2 hr3 hs1 hs2 hs3 ⊢; omega

/-- Size upper bound for `lraGammaEq`. -/
theorem size_lraGammaEq_le (m d' k : ℕ) (e : LinExpr) :
    (lraGammaEq m d' k e).size LinAtom.size ≤
      (liaRExpr d' m e).size + (liaRExpr d' (m + d') e).size +
        (liaRExpr d' (m + 2 * d') e).size + (liaSExpr d' m e).size +
        (liaSExpr d' (m + d') e).size + (liaSExpr d' (m + 2 * d') e).size +
        (liaTZExpr d' m e).size + 200 := by
  simp only [lraGammaEq, mkEqInt, BoolFormula.size_atom, BoolFormula.size_not, BoolFormula.size_and,
    BoolFormula.size_or, BoolFormula.imp_eq_or_not, LinAtom.mkEq_eq_eq, LinAtom.size_eq,
    LinExpr.sub_const, LinExpr.sub_terms, LinExpr.var_const, LinExpr.var_terms,
    LinExpr.ofConst_const, LinExpr.ofConst_terms, LinExpr.zero_const, LinExpr.zero_terms,
    LinExpr.size_eq_const_add_sum, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.map_map, Function.comp_def, Int.natAbs_neg,
    Int.natAbs_one, zero_add, add_zero, neg_zero]
  have h0 : Nat.size 0 = 0 := by decide
  have h1 : Nat.size 1 = 1 := by decide
  simp only [h1]
  have hr1 := LinExpr.size_eq_const_add_sum (liaRExpr d' m e)
  have hr2 := LinExpr.size_eq_const_add_sum (liaRExpr d' (m + d') e)
  have hr3 := LinExpr.size_eq_const_add_sum (liaRExpr d' (m + 2 * d') e)
  have hs1 := LinExpr.size_eq_const_add_sum (liaSExpr d' m e)
  have hs2 := LinExpr.size_eq_const_add_sum (liaSExpr d' (m + d') e)
  have hs3 := LinExpr.size_eq_const_add_sum (liaSExpr d' (m + 2 * d') e)
  have htz := LinExpr.size_eq_const_add_sum (liaTZExpr d' m e)
  simp only [liaRExpr_const, liaSExpr_const, neg_zero, zero_add, add_zero, Int.natAbs_zero,
    Int.natAbs_neg, h0] at hr1 hr2 hr3 hs1 hs2 hs3 ⊢; omega

/-- Atom-predicate closure for `lraThetaLt`. -/
theorem all_atoms_lraThetaLt {P : LinAtom → Prop} (m d' k : ℕ) (e : LinExpr)
    (heq : ∀ v c, P (LinAtom.mkEq (.var v) (.ofConst c)))
    (hlt1 : P (LinAtom.mkLt (.var (lraRhoVar m d' k))
      ((LinExpr.var (lraSigmaVar m d' k)).add (liaTZExpr d' m e))))
    (hlt2 : P (LinAtom.mkLt ((LinExpr.var (lraSigmaVar m d' k)).add (liaTZExpr d' m e))
      (.var (lraRhoVar m d' k)))) :
    ∀ a ∈ (lraThetaLt m d' k e).atoms, P a := by
  intro a ha
  simp only [lraThetaLt, mkDom5, mkDom4, mkEqInt, BoolFormula.imp_eq_or_not, LinAtom.mkLe_eq_not_lt,
    BoolFormula.atoms_and, BoolFormula.atoms_or, BoolFormula.atoms_not, BoolFormula.atoms_atom,
    List.mem_append, List.mem_singleton, or_assoc] at ha
  repeat' (rcases (ha : _ ∨ _) with rfl | ha)
  all_goals try subst ha
  all_goals first | exact heq _ _ | exact hlt1 | exact hlt2

/-- Atom-predicate closure for `lraGammaLt`. -/
theorem all_atoms_lraGammaLt {P : LinAtom → Prop} (m d' k : ℕ) (e : LinExpr)
    (heq : ∀ v c, P (LinAtom.mkEq (.var v) (.ofConst c)))
    (hrv : ∀ b v, P (LinAtom.mkEq (liaRExpr d' b e) (.var v)))
    (hrz : ∀ b, P (LinAtom.mkEq (liaRExpr d' b e) .zero))
    (hrlt : ∀ b, P (LinAtom.mkLt (liaRExpr d' b e) .zero))
    (hzrlt : ∀ b, P (LinAtom.mkLt .zero (liaRExpr d' b e)))
    (hsv : ∀ b v, P (LinAtom.mkEq (liaSExpr d' b e) (.var v)))
    (hsz : ∀ b, P (LinAtom.mkEq (liaSExpr d' b e) .zero))
    (hslt : ∀ b, P (LinAtom.mkLt (liaSExpr d' b e) .zero))
    (hzslt : ∀ b, P (LinAtom.mkLt .zero (liaSExpr d' b e))) :
    ∀ a ∈ (lraGammaLt m d' k e).atoms, P a := by
  intro a ha
  simp only [lraGammaLt, mkEqInt, BoolFormula.imp_eq_or_not, BoolFormula.atoms_and,
    BoolFormula.atoms_or, BoolFormula.atoms_not, BoolFormula.atoms_atom, List.mem_append,
    List.mem_singleton, or_assoc] at ha
  repeat' (rcases (ha : _ ∨ _) with rfl | ha)
  all_goals try subst ha
  all_goals first | exact heq _ _ | exact hrv _ _ | exact hrz _ | exact hrlt _ |
    exact hzrlt _ | exact hsv _ _ | exact hsz _ | exact hslt _ | exact hzslt _

/-- Atom-predicate closure for `lraGammaEq`. -/
theorem all_atoms_lraGammaEq {P : LinAtom → Prop} (m d' k : ℕ) (e : LinExpr)
    (heq : ∀ v c, P (LinAtom.mkEq (.var v) (.ofConst c)))
    (hrz : ∀ b, P (LinAtom.mkEq (liaRExpr d' b e) .zero))
    (hsz : ∀ b, P (LinAtom.mkEq (liaSExpr d' b e) .zero))
    (hdiff : P (LinAtom.mkEq ((liaRExpr d' m e).sub (liaSExpr d' m e)) (liaTZExpr d' m e))) :
    ∀ a ∈ (lraGammaEq m d' k e).atoms, P a := by
  intro a ha
  simp only [lraGammaEq, mkEqInt, BoolFormula.imp_eq_or_not, BoolFormula.atoms_and,
    BoolFormula.atoms_or, BoolFormula.atoms_not, BoolFormula.atoms_atom, List.mem_append,
    List.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact heq _ _ | exact hrz _ | exact hsz _ | exact hdiff

/-! ### Step 3: Sparse Evaluation and Convergence-Type Decoding Helpers -/

private theorem eval_mkEq_iff {K : Type*} [CommRing K] [LinearOrder K]
    (val : ℕ → K) (e₁ e₂ : LinExpr) :
    (LinAtom.mkEq e₁ e₂).eval val ↔ e₁.eval val = e₂.eval val := by
  simp [LinAtom.mkEq_eq_eq, LinExpr.eval_sub, sub_eq_zero]

private theorem eval_mkLt_iff {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (val : ℕ → K) (e₁ e₂ : LinExpr) :
    (LinAtom.mkLt e₁ e₂).eval val ↔ e₁.eval val < e₂.eval val := by
  simp [LinAtom.mkLt_eq_lt, LinExpr.eval_sub]

private theorem eval_mkLe_iff {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (val : ℕ → K) (e₁ e₂ : LinExpr) :
    (LinAtom.mkLe e₁ e₂).eval (LinAtom.eval val) ↔ e₁.eval val ≤ e₂.eval val := by
  simp [LinAtom.mkLe_eq_not_lt, LinExpr.eval_sub]

private theorem eval_mkEqInt_iff {K : Type*} [CommRing K] [LinearOrder K]
    (val : ℕ → K) (v : ℕ) (c : ℤ) :
    (mkEqInt v c).eval (LinAtom.eval val) ↔ val v = (c : K) := by
  simp [mkEqInt, LinAtom.mkEq_eq_eq, LinExpr.eval_sub, sub_eq_zero]

private theorem boolFormula_eval_congr {α : Type} (φ : BoolFormula α) (v w : α → Prop)
    (h : ∀ a, v a ↔ w a) : φ.eval v ↔ φ.eval w := by
  induction φ with
  | atom a => exact h a
  | tt => rfl
  | ff => rfl
  | not _ ih => exact not_congr ih
  | and _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact or_congr ih₁ ih₂

private theorem eval_ramseySubstBody_iff {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (inp : RamseyLinInput)
    (x y : Fin inp.dim → K) (v₁ v₂ w₁ w₂ : Fin inp.numBound → K) (z : Fin inp.numFree → K) :
    (ramseySubstBody inp).eval
        (LinAtom.eval (extend4 (packRamseyVec x v₁ v₂) (packRamseyVec y w₁ w₂) z
          (Fin.elim0 : Fin 0 → K))) ↔
      inp.body.eval (LinAtom.eval (extend4 x y z (v₁ + w₂))) ∧ x ≠ y := by
  simp only [ramseySubstBody_eq,     BoolFormula.eval_and, BoolFormula.eval_map]
  constructor
  · rintro ⟨hb, hne⟩
    refine ⟨?_, ?_⟩
    · refine (boolFormula_eval_congr inp.body _ _ ?_).mp hb
      intro a
      cases a with
      | lt e => simp [eval_ramseySubstExpr]
      | eq e => simp [eval_ramseySubstExpr]
    · have hneq := (eval_ramseyXNeqY (by omega : inp.dim ≤ inp.dim + 2 * inp.numBound)
        (packRamseyVec x v₁ v₂) (packRamseyVec y w₁ w₂) z).mp hne
      have hx : (fun l : Fin inp.dim => packRamseyVec x v₁ v₂ ⟨l.val, by omega⟩) = x := by
        funext l; simp [l.isLt]
      have hy : (fun l : Fin inp.dim => packRamseyVec y w₁ w₂ ⟨l.val, by omega⟩) = y := by
        funext l; simp [l.isLt]
      rwa [hx, hy] at hneq
  · rintro ⟨hb, hne⟩
    refine ⟨?_, ?_⟩
    · refine (boolFormula_eval_congr inp.body _ _ ?_).mpr hb
      intro a
      cases a with
      | lt e => simp [eval_ramseySubstExpr]
      | eq e => simp [eval_ramseySubstExpr]
    · rw [eval_ramseyXNeqY (by omega : inp.dim ≤ inp.dim + 2 * inp.numBound)]
      have hx : (fun l : Fin inp.dim => packRamseyVec x v₁ v₂ ⟨l.val, by omega⟩) = x := by
        funext l; simp [l.isLt]
      have hy : (fun l : Fin inp.dim => packRamseyVec y w₁ w₂ ⟨l.val, by omega⟩) = y := by
        funext l; simp [l.isLt]
      rwa [hx, hy]

private theorem eval_liaRExpr_eq_fieldDot {K : Type*} [CommRing K] {d' base : ℕ}
    (e : LinExpr) (val : ℕ → K) (v : Fin d' → K)
    (hv : ∀ i : Fin d', val (base + i.val) = v i) :
    (liaRExpr d' base e).eval val = fieldDot (fun i : Fin d' => (e.coeff i.val : K)) v := by
  rw [fieldDot_eq_sum]; exact eval_liaRExpr_eq_intDot e val v hv

private theorem eval_liaSExpr_eq_fieldDot {K : Type*} [CommRing K] {d' base : ℕ}
    (e : LinExpr) (val : ℕ → K) (v : Fin d' → K)
    (hv : ∀ i : Fin d', val (base + i.val) = v i) :
    (liaSExpr d' base e).eval val =
      fieldDot (fun i : Fin d' => (-e.coeff (d' + i.val) : K)) v := by
  rw [fieldDot_eq_sum]; exact eval_liaSExpr_eq_intDot e val v hv

private theorem eval_liaTZExpr_eq_fieldDot {K : Type*} [CommRing K] {d' m : ℕ}
    (e : LinExpr) (val : ℕ → K) (z : Fin m → K)
    (hz : ∀ i : Fin m, val i.val = z i) :
    (liaTZExpr d' m e).eval val =
      fieldDot (fun i : Fin m => (-e.coeff (2 * d' + i.val) : K)) z + (-e.const : K) := by
  rw [fieldDot_eq_sum]; exact eval_liaTZExpr_eq_intDot e val z hz

private theorem eval_extend4_eq_sub_fieldDot {K : Type*} [CommRing K] {d' m : ℕ}
    (e : LinExpr) (X Y : Fin d' → K) (z : Fin m → K) :
    e.eval (extend4 X Y z (Fin.elim0 : Fin 0 → K)) =
      fieldDot (fun i : Fin d' => (e.coeff i.val : K)) X -
      (fieldDot (fun i : Fin d' => (-e.coeff (d' + i.val) : K)) Y +
       fieldDot (fun i : Fin m => (-e.coeff (2 * d' + i.val) : K)) z + (-e.const : K)) := by
  let val := extend4 X Y z (Fin.elim0 : Fin 0 → K)
  have hre : (liaRExpr d' 0 e).eval val = fieldDot (fun i => (e.coeff i.val : K)) X :=
    eval_liaRExpr_eq_fieldDot (base := 0) e val X (fun i => by simp [val])
  have hse : (liaSExpr d' d' e).eval val =
      fieldDot (fun i => (-e.coeff (d' + i.val) : K)) Y :=
    eval_liaSExpr_eq_fieldDot (base := d') e val Y
      (fun i => by simp [val, extend4_y _ _ _ _ i.isLt])
  have htze : (liaTZExpr d' m e).eval (fun j => val (2 * d' + j)) =
      fieldDot (fun i => (-e.coeff (2 * d' + i.val) : K)) z + (-e.const : K) :=
    eval_liaTZExpr_eq_fieldDot (d' := d') (m := m) e
      (fun j => val (2 * d' + j)) z (fun i => by simp [val, extend4_z _ _ _ _ i.isLt])
  rw [← hre, ← hse, add_assoc, ← htze]
  clear hre hse htze
  rcases e with ⟨c, terms⟩
  simp only [liaRExpr_const, liaRExpr_terms, liaSExpr_const, liaSExpr_terms, liaTZExpr_const,
    liaTZExpr_terms, LinExpr.eval_eq_const_add_sum, Int.cast_zero, Int.cast_neg, zero_add]
  suffices hsum : (terms.map fun p => (p.1 : K) * val p.2).sum =
      ((terms.filterMap fun p => if p.2 < d' then some (p.1, p.2) else none).map
        fun p => (p.1 : K) * val p.2).sum -
      ((terms.filterMap fun p =>
        if d' ≤ p.2 ∧ p.2 < 2 * d' then some (-p.1, d' + (p.2 - d')) else none).map
        fun p => (p.1 : K) * val p.2).sum -
      ((terms.filterMap fun p =>
        if 2 * d' ≤ p.2 ∧ p.2 < 2 * d' + m then some (-p.1, p.2 - 2 * d') else none).map
        fun p => (p.1 : K) * val (2 * d' + p.2)).sum by rw [hsum]; ring
  induction terms with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons, List.filterMap_cons]
    by_cases h1 : p.2 < d'
    · have hn2 : ¬(d' ≤ p.2 ∧ p.2 < 2 * d') := by omega
      have hn3 : ¬(2 * d' ≤ p.2 ∧ p.2 < 2 * d' + m) := by omega
      simp only [h1, hn2, hn3, ↓reduceIte, List.map_cons, List.sum_cons]
      rw [ih]; ring
    · by_cases h2 : d' ≤ p.2 ∧ p.2 < 2 * d'
      · have hn3 : ¬(2 * d' ≤ p.2 ∧ p.2 < 2 * d' + m) := by omega
        have heq : d' + (p.2 - d') = p.2 := by omega
        simp only [h1, h2, and_self, hn3, ↓reduceIte, List.map_cons, List.sum_cons, heq,
          Int.cast_neg]
        rw [ih]; ring
      · by_cases h3 : 2 * d' ≤ p.2 ∧ p.2 < 2 * d' + m
        · have heq : 2 * d' + (p.2 - 2 * d') = p.2 := by omega
          simp only [h1, h2, h3, and_self, ↓reduceIte, List.map_cons, List.sum_cons, heq,
            Int.cast_neg]
          rw [ih]; ring
        · have hv0 : val p.2 = 0 := extend4_ge _ _ _ _ (by omega)
          simp only [h1, h2, h3, ↓reduceIte, hv0, mul_zero, zero_add]
          exact ih

private noncomputable def convTypeOfVal {K : Type*} [CommRing K] (x : K) : ConvType := by
  classical
  exact if x = ((-2 : ℤ) : K) then .negInf
    else if x = ((-1 : ℤ) : K) then .dec
    else if x = 0 then .const
    else if x = 1 then .inc
    else .posInf

private theorem convTypeOfVal_code {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (t : ConvType) : convTypeOfVal (t.code : K) = t := by
  cases t <;> simp only [convTypeOfVal, ConvType.code_negInf, ConvType.code_dec,
    ConvType.code_const, ConvType.code_inc, ConvType.code_posInf, Int.cast_neg, Int.cast_ofNat,
      Int.cast_one,
    Int.cast_zero] <;> split_ifs <;> first | rfl | linarith

private theorem val_eq_code_of_dom5 {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {x : K}
    (hx : x = ((-2 : ℤ) : K) ∨ x = ((-1 : ℤ) : K) ∨ x = (0 : K) ∨ x = (1 : K) ∨ x = (2 : K)) :
    ((convTypeOfVal x).code : K) = x := by
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · rw [show ((-2 : ℤ) : K) = (ConvType.negInf.code : K) from rfl, convTypeOfVal_code]
  · rw [show ((-1 : ℤ) : K) = (ConvType.dec.code : K) from rfl, convTypeOfVal_code]
  · rw [show (0 : K) = (ConvType.const.code : K) by simp, convTypeOfVal_code]
  · rw [show (1 : K) = (ConvType.inc.code : K) by simp, convTypeOfVal_code]
  · rw [show (2 : K) = (ConvType.posInf.code : K) by simp, convTypeOfVal_code]

private theorem convType_eq_iff_code_eq {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {t₁ t₂ : ConvType} :
    (t₁.code : K) = (t₂.code : K) ↔ t₁ = t₂ := by
  constructor
  · intro h
    have := congrArg (convTypeOfVal (K := K)) h
    rwa [convTypeOfVal_code, convTypeOfVal_code] at this
  · intro h; rw [h]

private def LinAtom.expr : LinAtom → LinExpr
  | .lt e => e
  | .eq e => e

private def mkSelectedRealSys (K : Type*) [CommRing K] (d' m : ℕ) (atoms : List LinAtom)
    (selLt selEq : List (Fin atoms.length)) :
    RealSystem K d' m selLt.length selEq.length where
  r i j := ((atoms[(selLt[i.val]'i.isLt).val]'(selLt[i.val]'i.isLt).isLt).expr.coeff j.val : K)
  s i j :=
    (-((atoms[(selLt[i.val]'i.isLt).val]'(selLt[i.val]'i.isLt).isLt).expr.coeff (d' + j.val)) : K)
  t i j :=
    (-((atoms[(selLt[i.val]'i.isLt).val]'(selLt[i.val]'i.isLt).isLt).expr.coeff
      (2 * d' + j.val)) : K)
  h i := (-((atoms[(selLt[i.val]'i.isLt).val]'(selLt[i.val]'i.isLt).isLt).expr.const) : K)
  u i j := ((atoms[(selEq[i.val]'i.isLt).val]'(selEq[i.val]'i.isLt).isLt).expr.coeff j.val : K)
  v i j :=
    (-((atoms[(selEq[i.val]'i.isLt).val]'(selEq[i.val]'i.isLt).isLt).expr.coeff (d' + j.val)) : K)
  w i j :=
    (-((atoms[(selEq[i.val]'i.isLt).val]'(selEq[i.val]'i.isLt).isLt).expr.coeff
      (2 * d' + j.val)) : K)
  dConst i := (-((atoms[(selEq[i.val]'i.isLt).val]'(selEq[i.val]'i.isLt).isLt).expr.const) : K)

/-! ### Step 4: Soundness Over Any Archimedean Linearly Ordered Field `K` -/

/-- Soundness of `elimRamseyLRA` uniformly over every Archimedean linearly ordered field `K`
(covering both `ℝ` and `ℚ`, `main.tex:1679-1739`). -/
theorem elimRamseyLRA_sound {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] (inp : RamseyLinInput) (z : Fin inp.numFree → K)
    (hsat : (elimRamseyLRA inp).Sat K z) : inp.Holds K z := by
  classical
  let m := inp.numFree
  let d := inp.dim
  let b := inp.numBound
  let d' := d + 2 * b
  let φPos := ramseyLRAPosBody inp
  let atoms := φPos.atoms
  let N := atoms.length
  simp only [ExLinFormula.sat_iff, elimRamseyLRA] at hsat
  obtain ⟨bound, hbody⟩ := hsat
  let val : ℕ → K := extend2 z bound
  have hval_z : ∀ i : Fin m, val i.val = z i := fun i => extend2_left z bound i.isLt
  have hval_b : ∀ j : Fin (3 * d' + 5 * N), val (m + j.val) = bound j := fun j =>
    extend2_right z bound j.isLt
  simp only [    BoolFormula.eval_and] at hbody
  obtain ⟨hφ', _, htheta, hstepNe, hgammas⟩ := hbody
  let a : Fin d' → K := fun i => bound ⟨i.val, by omega⟩
  let dc : Fin d' → K := fun i => bound ⟨d' + i.val, by omega⟩
  let dinf : Fin d' → K := fun i => bound ⟨2 * d' + i.val, by omega⟩
  have hva : ∀ i : Fin d', val (m + i.val) = a i := fun i => hval_b ⟨i.val, by omega⟩
  have hvdc : ∀ i : Fin d', val (m + d' + i.val) = dc i := fun i => by
    have heq : m + d' + i.val = m + (d' + i.val) := by omega
    rw [heq]; exact hval_b ⟨d' + i.val, by omega⟩
  have hvdinf : ∀ i : Fin d', val (m + 2 * d' + i.val) = dinf i := fun i => by
    have heq : m + 2 * d' + i.val = m + (2 * d' + i.val) := by omega
    rw [heq]; exact hval_b ⟨2 * d' + i.val, by omega⟩
  have hdc_ne : dc ≠ 0 := by
    rw [liaStepNeZero_eq, BoolFormula.eval_disjList] at hstepNe
    obtain ⟨ψ, hψ_mem, hψ_ev⟩ := hstepNe
    rw [List.mem_map] at hψ_mem
    obtain ⟨l, hl_mem, rfl⟩ := hψ_mem
    rw [List.mem_range] at hl_mem
    simp only [BoolFormula.eval_atom,       BoolFormula.eval_not, eval_mkEq_iff,
        LinExpr.eval_var, LinExpr.eval_zero] at hψ_ev
    intro h0
    apply hψ_ev
    change val (m + d' + l) = 0
    rw [hvdc ⟨l, hl_mem⟩, h0]
    rfl
  let isLtSel : Fin N → Bool := fun k =>
    match atoms[k.val]'k.isLt with
    | .lt _ => decide (val (lraQVar m d' k.val) = 1)
    | .eq _ => false
  let isEqSel : Fin N → Bool := fun k =>
    match atoms[k.val]'k.isLt with
    | .lt _ => false
    | .eq _ => decide (val (lraQVar m d' k.val) = 1)
  let selLt : List (Fin N) := (List.finRange N).filter isLtSel
  let selEq : List (Fin N) := (List.finRange N).filter isEqSel
  let sys := mkSelectedRealSys K d' m atoms selLt selEq
  let p : RealProfile K selLt.length :=
    { ρ := fun i => val (lraRhoVar m d' (selLt[i.val]'i.isLt).val)
      σ := fun i => val (lraSigmaVar m d' (selLt[i.val]'i.isLt).val)
      tρ := fun i => convTypeOfVal (val (lraTRhoVar m d' (selLt[i.val]'i.isLt).val))
      tσ := fun i => convTypeOfVal (val (lraTSigmaVar m d' (selLt[i.val]'i.isLt).val)) }
  have htheta_at : ∀ k : Fin N,
      (lraThetaAtom m d' k.val (atoms[k.val]'k.isLt)).eval (LinAtom.eval val) := by
    intro k
    rw [BoolFormula.eval_conjList] at htheta
    refine htheta _ (List.mem_map.mpr ⟨(atoms[k.val]'k.isLt, k.val), ?_, rfl⟩)
    have hget : atoms.zipIdx[k.val]'(by simp [N, k.isLt]) = (atoms[k.val]'k.isLt, k.val) := by
      simp
    rw [← hget]
    exact List.getElem_mem _
  have hgamma_at : ∀ k : Fin N,
      (lraGammaAtom m d' k.val (atoms[k.val]'k.isLt)).eval (LinAtom.eval val) := by
    intro k
    rw [BoolFormula.eval_conjList] at hgammas
    refine hgammas _ (List.mem_map.mpr ⟨(atoms[k.val]'k.isLt, k.val), ?_, rfl⟩)
    have hget : atoms.zipIdx[k.val]'(by simp [N, k.isLt]) = (atoms[k.val]'k.isLt, k.val) := by
      simp
    rw [← hget]
    exact List.getElem_mem _
  have hlt_spec : ∀ i : Fin selLt.length,
      ∃ e : LinExpr, atoms[(selLt[i.val]'i.isLt).val]'(selLt[i.val]'i.isLt).isLt = .lt e ∧
        val (lraQVar m d' (selLt[i.val]'i.isLt).val) = 1 := by
    intro i
    have hmem : selLt[i.val]'i.isLt ∈ selLt := List.getElem_mem i.isLt
    rw [List.mem_filter] at hmem
    have hfilt := hmem.2
    dsimp only [isLtSel] at hfilt
    split at hfilt
    · next e heq => exact ⟨e, heq, of_decide_eq_true hfilt⟩
    · simp at hfilt
  have heq_spec : ∀ j : Fin selEq.length,
      ∃ e : LinExpr, atoms[(selEq[j.val]'j.isLt).val]'(selEq[j.val]'j.isLt).isLt = .eq e ∧
        val (lraQVar m d' (selEq[j.val]'j.isLt).val) = 1 := by
    intro j
    have hmem : selEq[j.val]'j.isLt ∈ selEq := List.getElem_mem j.isLt
    rw [List.mem_filter] at hmem
    have hfilt := hmem.2
    dsimp only [isEqSel] at hfilt
    split at hfilt
    · simp at hfilt
    · next e heq => exact ⟨e, heq, of_decide_eq_true hfilt⟩
  have hcode_dom : ∀ i : Fin selLt.length,
      ((p.tρ i).code : K) = val (lraTRhoVar m d' (selLt[i.val]'i.isLt).val) ∧
      ((p.tσ i).code : K) = val (lraTSigmaVar m d' (selLt[i.val]'i.isLt).val) ∧
      p.tσ i ≠ .negInf := by
    intro i
    obtain ⟨e, heq, _⟩ := hlt_spec i
    have hth := htheta_at (selLt[i.val]'i.isLt)
    rw [heq] at hth
    simp only [lraThetaAtom, lraThetaLt, mkDom5, mkDom4,       BoolFormula.eval_and,
      BoolFormula.eval_or,
        eval_mkEqInt_iff,
      Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] at hth
    obtain ⟨hdom5, hdom4, _, _, _⟩ := hth
    have hρc : ((p.tρ i).code : K) = val (lraTRhoVar m d' (selLt[i.val]'i.isLt).val) :=
      val_eq_code_of_dom5 (by simpa using hdom5)
    have hσc : ((p.tσ i).code : K) = val (lraTSigmaVar m d' (selLt[i.val]'i.isLt).val) :=
      val_eq_code_of_dom5 (Or.inr (by simpa using hdom4))
    refine ⟨hρc, hσc, fun hneg => ?_⟩
    rw [hneg, ConvType.code_negInf] at hσc
    simp only [Int.cast_neg, Int.cast_ofNat] at hσc
    rcases hdom4 with h1 | h1 | h1 | h1 <;> linarith
  have hadm : p.Admissible sys z := by
    intro i
    obtain ⟨e, heq, _⟩ := hlt_spec i
    obtain ⟨hρc, hσc, hσne⟩ := hcode_dom i
    have hth := htheta_at (selLt[i.val]'i.isLt)
    rw [heq] at hth
    simp only [lraThetaAtom, lraThetaLt, BoolFormula.eval_atom,       BoolFormula.eval_not,
      BoolFormula.eval_and, BoolFormula.eval_or,
        BoolFormula.eval_imp, eval_mkEqInt_iff,
      eval_mkLt_iff, eval_mkLe_iff, LinExpr.eval_var, LinExpr.eval_add] at hth
    obtain ⟨_, _, hinf, hstrict, hweak⟩ := hth
    have hrhs : (liaTZExpr d' m e).eval val = fieldDot (sys.t i) z + sys.h i := by
      have h1 := eval_liaTZExpr_eq_fieldDot (d' := d') (m := m) e val z hval_z
      simpa only [sys, mkSelectedRealSys, heq, LinAtom.expr] using h1
    rw [hrhs] at hstrict hweak
    refine ⟨hσne, ?_, ?_, ?_⟩
    · intro hρ2
      have h1 : val (lraTRhoVar m d' (selLt[i.val]'i.isLt).val) = ((2 : ℤ) : K) := by
        rw [← hρc, hρ2]; rfl
      have h2 := hinf h1
      rw [← hσc] at h2
      exact (convType_eq_iff_code_eq (K := K) (t₂ := .posInf)).mp h2
    · intro hcond
      have hante : ((val (lraTRhoVar m d' (selLt[i.val]'i.isLt).val) = ((-1 : ℤ) : K) ∨
          val (lraTRhoVar m d' (selLt[i.val]'i.isLt).val) = ((0 : ℤ) : K)) ∧
          (val (lraTSigmaVar m d' (selLt[i.val]'i.isLt).val) = ((0 : ℤ) : K) ∨
          val (lraTSigmaVar m d' (selLt[i.val]'i.isLt).val) = ((1 : ℤ) : K))) ∨
          (val (lraTRhoVar m d' (selLt[i.val]'i.isLt).val) = ((-1 : ℤ) : K) ∧
          val (lraTSigmaVar m d' (selLt[i.val]'i.isLt).val) = ((-1 : ℤ) : K)) := by
        rw [← hρc, ← hσc]
        rcases hcond with ⟨h1 | h1, h2 | h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
      have hlt := hstrict hante
      dsimp only [p]; linarith
    · intro hcond
      have hante : (val (lraTRhoVar m d' (selLt[i.val]'i.isLt).val) = ((0 : ℤ) : K) ∧
          val (lraTSigmaVar m d' (selLt[i.val]'i.isLt).val) = ((-1 : ℤ) : K)) ∨
          (val (lraTRhoVar m d' (selLt[i.val]'i.isLt).val) = ((1 : ℤ) : K) ∧
          ¬val (lraTSigmaVar m d' (selLt[i.val]'i.isLt).val) = ((2 : ℤ) : K)) := by
        rw [← hρc, ← hσc]
        rcases hcond with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by rw [h1]; rfl, by rw [h2]; rfl⟩
        · refine Or.inr ⟨by rw [h1]; rfl, fun heq2 => h2 ?_⟩
          exact (convType_eq_iff_code_eq (K := K) (t₂ := .posInf)).mp heq2
      have hle := hweak hante
      dsimp only [p]; linarith
  have hcomp : sys.CompatibleVectors p z a dc dinf := by
    refine ⟨hdc_ne, ?_, ?_, ?_, ?_⟩
    · intro i
      obtain ⟨e, heq, hq1⟩ := hlt_spec i
      obtain ⟨hρc, hσc, _⟩ := hcode_dom i
      have hg := hgamma_at (selLt[i.val]'i.isLt)
      rw [heq] at hg
      simp only [lraGammaAtom, lraGammaLt, BoolFormula.eval_atom,         BoolFormula.eval_and,
        BoolFormula.eval_or,
          BoolFormula.eval_imp, eval_mkEqInt_iff,
        eval_mkEq_iff, eval_mkLt_iff, LinExpr.eval_var, LinExpr.eval_zero, Int.cast_one] at hg
      obtain ⟨⟨hlam1, hlam2⟩, ⟨hchi1, hchi2⟩, _, _⟩ := hg hq1
      have hra : (liaRExpr d' m e).eval val = fieldDot (sys.r i) a := by
        simpa only [sys, mkSelectedRealSys, heq, LinAtom.expr] using
          eval_liaRExpr_eq_fieldDot e val a hva
      have hsa : (liaSExpr d' m e).eval val = fieldDot (sys.s i) a := by
        simpa only [sys, mkSelectedRealSys, heq, LinAtom.expr] using
          eval_liaSExpr_eq_fieldDot e val a hva
      constructor
      · intro hfin
        cases ht : p.tρ i <;> simp only [ht, ConvType.isFinite_negInf, ConvType.isFinite_dec,
          ConvType.isFinite_const, ConvType.isFinite_inc, ConvType.isFinite_posInf,
            Bool.false_eq_true] at hfin
        · rw [← hra]; exact (hlam1 (Or.inl (by rw [← hρc, ht]; rfl))).1
        · rw [← hra]; exact (hchi1 (by rw [← hρc, ht]; rfl)).1
        · rw [← hra]; exact (hlam1 (Or.inr (by rw [← hρc, ht]; simp))).1
      · intro hfin
        cases ht : p.tσ i <;> simp only [ht, ConvType.isFinite_negInf, ConvType.isFinite_dec,
          ConvType.isFinite_const, ConvType.isFinite_inc, ConvType.isFinite_posInf,
            Bool.false_eq_true] at hfin
        · rw [← hsa]; exact (hlam2 (Or.inl (by rw [← hσc, ht]; rfl))).1
        · rw [← hsa]; exact (hchi2 (by rw [← hσc, ht]; rfl)).1
        · rw [← hsa]; exact (hlam2 (Or.inr (by rw [← hσc, ht]; simp))).1
    · intro i
      obtain ⟨e, heq, hq1⟩ := hlt_spec i
      obtain ⟨hρc, hσc, _⟩ := hcode_dom i
      have hg := hgamma_at (selLt[i.val]'i.isLt)
      rw [heq] at hg
      simp only [lraGammaAtom, lraGammaLt, BoolFormula.eval_atom,         BoolFormula.eval_and,
        BoolFormula.eval_or,
          BoolFormula.eval_imp, eval_mkEqInt_iff,
        eval_mkEq_iff, eval_mkLt_iff, LinExpr.eval_var, LinExpr.eval_zero, Int.cast_one] at hg
      obtain ⟨_, ⟨hchi1, hchi2⟩, ⟨hd1, hd2, hd3, hd4⟩, _⟩ := hg hq1
      have hrdc : (liaRExpr d' (m + d') e).eval val = fieldDot (sys.r i) dc := by
        simpa only [sys, mkSelectedRealSys, heq, LinAtom.expr] using
          eval_liaRExpr_eq_fieldDot e val dc hvdc
      have hsdc : (liaSExpr d' (m + d') e).eval val = fieldDot (sys.s i) dc := by
        simpa only [sys, mkSelectedRealSys, heq, LinAtom.expr] using
          eval_liaSExpr_eq_fieldDot e val dc hvdc
      refine ⟨fun ht => ?_, fun ht => ?_, fun ht => ?_,
        fun ht => ?_, fun ht => ?_, fun ht => ?_⟩
      · rw [← hrdc]; exact hd2 (by rw [← hρc, ht]; simp)
      · rw [← hrdc]; exact hd1 (by rw [← hρc, ht]; rfl)
      · rw [← hrdc]; exact (hchi1 (by rw [← hρc, ht]; rfl)).2.1
      · rw [← hsdc]; exact hd4 (by rw [← hσc, ht]; simp)
      · rw [← hsdc]; exact hd3 (by rw [← hσc, ht]; rfl)
      · rw [← hsdc]; exact (hchi2 (by rw [← hσc, ht]; rfl)).2.1
    · intro i
      obtain ⟨e, heq, hq1⟩ := hlt_spec i
      obtain ⟨hρc, hσc, _⟩ := hcode_dom i
      have hg := hgamma_at (selLt[i.val]'i.isLt)
      rw [heq] at hg
      simp only [lraGammaAtom, lraGammaLt, BoolFormula.eval_atom,         BoolFormula.eval_and,
        BoolFormula.eval_or,
          BoolFormula.eval_imp, eval_mkEqInt_iff,
        eval_mkEq_iff, eval_mkLt_iff, LinExpr.eval_var, LinExpr.eval_zero, Int.cast_one] at hg
      obtain ⟨⟨hlam1, hlam2⟩, ⟨hchi1, hchi2⟩, _, ⟨hm1, hm2, hm3, hm4⟩⟩ := hg hq1
      have hrdinf : (liaRExpr d' (m + 2 * d') e).eval val = fieldDot (sys.r i) dinf := by
        simpa only [sys, mkSelectedRealSys, heq, LinAtom.expr] using
          eval_liaRExpr_eq_fieldDot e val dinf hvdinf
      have hsdinf : (liaSExpr d' (m + 2 * d') e).eval val = fieldDot (sys.s i) dinf := by
        simpa only [sys, mkSelectedRealSys, heq, LinAtom.expr] using
          eval_liaSExpr_eq_fieldDot e val dinf hvdinf
      refine ⟨fun hfin => ?_, fun hfin => ?_, fun ht => ?_,
        fun ht => ?_, fun ht => ?_, fun ht => ?_⟩
      · cases ht : p.tρ i <;> simp only [ht, ConvType.isFinite_negInf, ConvType.isFinite_dec,
        ConvType.isFinite_const, ConvType.isFinite_inc, ConvType.isFinite_posInf,
          Bool.false_eq_true] at hfin
        · rw [← hrdinf]; exact (hlam1 (Or.inl (by rw [← hρc, ht]; rfl))).2
        · rw [← hrdinf]; exact (hchi1 (by rw [← hρc, ht]; rfl)).2.2
        · rw [← hrdinf]; exact (hlam1 (Or.inr (by rw [← hρc, ht]; simp))).2
      · cases ht : p.tσ i <;> simp only [ht, ConvType.isFinite_negInf, ConvType.isFinite_dec,
        ConvType.isFinite_const, ConvType.isFinite_inc, ConvType.isFinite_posInf,
          Bool.false_eq_true] at hfin
        · rw [← hsdinf]; exact (hlam2 (Or.inl (by rw [← hσc, ht]; rfl))).2
        · rw [← hsdinf]; exact (hchi2 (by rw [← hσc, ht]; rfl)).2.2
        · rw [← hsdinf]; exact (hlam2 (Or.inr (by rw [← hσc, ht]; simp))).2
      · rw [← hrdinf]; exact hm2 (by rw [← hρc, ht]; rfl)
      · rw [← hrdinf]; exact hm1 (by rw [← hρc, ht]; rfl)
      · rw [← hsdinf]; exact hm4 (by rw [← hσc, ht]; rfl)
      · rw [← hsdinf]; exact hm3 (by rw [← hσc, ht]; rfl)
    · intro j
      obtain ⟨e, heq, hq1⟩ := heq_spec j
      have hg := hgamma_at (selEq[j.val]'j.isLt)
      rw [heq] at hg
      simp only [lraGammaAtom, lraGammaEq, BoolFormula.eval_atom,         BoolFormula.eval_and,
        BoolFormula.eval_imp, eval_mkEqInt_iff,
        eval_mkEq_iff, LinExpr.eval_sub, LinExpr.eval_zero, Int.cast_one] at hg
      obtain ⟨h1, h2, h3, h4, h5⟩ := hg hq1
      have hua : (liaRExpr d' m e).eval val = fieldDot (sys.u j) a := by
        simpa only [sys, mkSelectedRealSys, heq, LinAtom.expr] using
          eval_liaRExpr_eq_fieldDot e val a hva
      have hudc : (liaRExpr d' (m + d') e).eval val = fieldDot (sys.u j) dc := by
        simpa only [sys, mkSelectedRealSys, heq, LinAtom.expr] using
          eval_liaRExpr_eq_fieldDot e val dc hvdc
      have hudinf : (liaRExpr d' (m + 2 * d') e).eval val = fieldDot (sys.u j) dinf := by
        simpa only [sys, mkSelectedRealSys, heq, LinAtom.expr] using
          eval_liaRExpr_eq_fieldDot e val dinf hvdinf
      have hva' : (liaSExpr d' m e).eval val = fieldDot (sys.v j) a := by
        simpa only [sys, mkSelectedRealSys, heq, LinAtom.expr] using
          eval_liaSExpr_eq_fieldDot e val a hva
      have hvdc' : (liaSExpr d' (m + d') e).eval val = fieldDot (sys.v j) dc := by
        simpa only [sys, mkSelectedRealSys, heq, LinAtom.expr] using
          eval_liaSExpr_eq_fieldDot e val dc hvdc
      have hvdinf' : (liaSExpr d' (m + 2 * d') e).eval val = fieldDot (sys.v j) dinf := by
        simpa only [sys, mkSelectedRealSys, heq, LinAtom.expr] using
          eval_liaSExpr_eq_fieldDot e val dinf hvdinf
      have hwz : (liaTZExpr d' m e).eval val = fieldDot (sys.w j) z + sys.dConst j := by
        simpa only [sys, mkSelectedRealSys, heq, LinAtom.expr] using
          eval_liaTZExpr_eq_fieldDot (d' := d') (m := m) e val z hval_z
      rw [hudc] at h1; rw [hudinf] at h2; rw [hvdc'] at h3; rw [hvdinf'] at h4
      rw [hua, hva', hwz] at h5
      exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨aSeq, haSeq⟩ := real_vectors_implies_compatible sys p z a dc dinf hcomp
  obtain ⟨seqX, hseqX_inj, hseqX_edge⟩ :=
    real_compatible_implies_clique sys z p hadm aSeq haSeq
  rw [ramsey_exists_real_ex]
  let unpack : (Fin d' → K) → (Fin d → K) × (Fin b → K) × (Fin b → K) := fun X =>
    (fun i => X ⟨i.val, by omega⟩,
     fun r => X ⟨d + r.val, by omega⟩,
     fun r => X ⟨d + b + r.val, by omega⟩)
  have hpack_unpack : ∀ X : Fin d' → K,
      packRamseyVec (unpack X).1 (unpack X).2.1 (unpack X).2.2 = X := by
    intro X; funext i
    simp only [unpack]
    by_cases h1 : i.val < d
    · simp [h1]
    · by_cases h2 : i.val - d < b
      · have hsub : d + (i.val - d) = i.val := by omega
        rw [packRamseyVec_v1 _ _ _ i (by omega) h2]
        congr 1; exact Fin.ext hsub
      · have hsub : d + b + (i.val - (d + b)) = i.val := by omega
        rw [packRamseyVec_v2 _ _ _ i (by omega)]
        congr 1; exact Fin.ext hsub
  have hsubst_edge : ∀ ⦃i j : ℕ⦄, i < j →
      (ramseySubstBody inp).eval
        (LinAtom.eval (extend4 (seqX i) (seqX j) z (Fin.elim0 : Fin 0 → K))) := by
    intro i j hij
    have hsys := hseqX_edge hij
    rw [← eval_ramseyLRAPosBody]
    have himp : ∀ (k : ℕ) (hk : k < φPos.atoms.length),
        (LinAtom.mkEq (.var (lraQVar m d' k)) (.ofConst 1)).eval val →
        (φPos.atoms[k]'hk).eval (extend4 (seqX i) (seqX j) z (Fin.elim0 : Fin 0 → K)) := by
      intro k hk hqk
      simp only [eval_mkEq_iff, LinExpr.eval_var, LinExpr.eval_ofConst, Int.cast_one] at hqk
      cases hget : atoms[k]'hk with
      | lt e =>
        have hmem : (⟨k, hk⟩ : Fin N) ∈ selLt := by
          rw [List.mem_filter]
          refine ⟨List.mem_finRange _, ?_⟩
          simp [isLtSel, hget, hqk]
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem
        have hlt := hsys.1 ⟨idx, hidx_lt⟩
        have hev := eval_extend4_eq_sub_fieldDot e (seqX i) (seqX j) z
        have hsys_r : sys.r ⟨idx, hidx_lt⟩ = fun l => (e.coeff l.val : K) := by
          funext l; simp [sys, mkSelectedRealSys, hidx_eq, hget, LinAtom.expr]
        have hsys_s : sys.s ⟨idx, hidx_lt⟩ = fun l => (-e.coeff (d' + l.val) : K) := by
          funext l; simp [sys, mkSelectedRealSys, hidx_eq, hget, LinAtom.expr]
        have hsys_t : sys.t ⟨idx, hidx_lt⟩ = fun l => (-e.coeff (2 * d' + l.val) : K) := by
          funext l; simp [sys, mkSelectedRealSys, hidx_eq, hget, LinAtom.expr]
        have hsys_h : sys.h ⟨idx, hidx_lt⟩ = (-e.const : K) := by
          simp [sys, mkSelectedRealSys, hidx_eq, hget, LinAtom.expr]
        rw [hsys_r, hsys_s, hsys_t, hsys_h] at hlt
        simp only [LinAtom.eval_lt]
        linarith
      | eq e =>
        have hmem : (⟨k, hk⟩ : Fin N) ∈ selEq := by
          rw [List.mem_filter]
          refine ⟨List.mem_finRange _, ?_⟩
          simp [isEqSel, hget, hqk]
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem
        have heq_h := hsys.2 ⟨idx, hidx_lt⟩
        have hev := eval_extend4_eq_sub_fieldDot e (seqX i) (seqX j) z
        have hsys_u : sys.u ⟨idx, hidx_lt⟩ = fun l => (e.coeff l.val : K) := by
          funext l; simp [sys, mkSelectedRealSys, hidx_eq, hget, LinAtom.expr]
        have hsys_v : sys.v ⟨idx, hidx_lt⟩ = fun l => (-e.coeff (d' + l.val) : K) := by
          funext l; simp [sys, mkSelectedRealSys, hidx_eq, hget, LinAtom.expr]
        have hsys_w : sys.w ⟨idx, hidx_lt⟩ = fun l => (-e.coeff (2 * d' + l.val) : K) := by
          funext l; simp [sys, mkSelectedRealSys, hidx_eq, hget, LinAtom.expr]
        have hsys_d : sys.dConst ⟨idx, hidx_lt⟩ = (-e.const : K) := by
          simp [sys, mkSelectedRealSys, hidx_eq, hget, LinAtom.expr]
        simp only [RealSystem.eqHolds_iff, hsys_u, hsys_v, hsys_w, hsys_d] at heq_h
        simp only [LinAtom.eval_eq]
        linarith
    exact (isPositive_ramseyLRAPosBody inp).eval_of_mapAtomsIdx _ _ _ himp hφ'
  refine ⟨fun i => unpack (seqX i), ?_, fun i j hij => ?_⟩
  · intro i j heq
    dsimp only at heq
    apply hseqX_inj
    have h1 := hpack_unpack (seqX i)
    have h2 := hpack_unpack (seqX j)
    rw [heq] at h1
    exact h1.symm.trans h2
  · have hev := hsubst_edge hij
    rw [← hpack_unpack (seqX i), ← hpack_unpack (seqX j)] at hev
    exact (eval_ramseySubstBody_iff inp _ _ _ _ _ _ z).mp hev

/-! ### Step 5: Completeness Over `ℝ` and Equivalence Over `ℝ` (**Theorem `thm:real-main`**) -/

/-- Completeness of `elimRamseyLRA` over `ℝ` (`main.tex:1679-1691`). -/
theorem elimRamseyLRA_complete_real (inp : RamseyLinInput) (z : Fin inp.numFree → ℝ)
    (hholds : inp.Holds ℝ z) : (elimRamseyLRA inp).Sat ℝ z := by
  classical
  let m := inp.numFree
  let d := inp.dim
  let b := inp.numBound
  let d' := d + 2 * b
  let φPos := ramseyLRAPosBody inp
  let atoms := φPos.atoms
  let N := atoms.length
  rw [ramsey_exists_real_ex] at hholds
  obtain ⟨seq, _, hseq_edge⟩ := hholds
  let seqX : ℕ → Fin d' → ℝ := fun i => packRamseyVec (seq i).1 (seq i).2.1 (seq i).2.2
  have hseqX_inj : Function.Injective seqX := by
    intro i j heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hne1 := (hseq_edge hlt).2
      apply hne1
      funext l
      have hl := congrFun heq ⟨l.val, by omega⟩
      have hl' : (⟨l.val, by omega⟩ : Fin (d + 2 * b)).val < d := l.isLt
      simp only [seqX, packRamseyVec_x, hl'] at hl
      exact hl
    · have hne1 := (hseq_edge hgt).2
      apply hne1
      funext l
      have hl := congrFun heq ⟨l.val, by omega⟩
      have hl' : (⟨l.val, by omega⟩ : Fin (d + 2 * b)).val < d := l.isLt
      simp only [seqX, packRamseyVec_x, hl'] at hl
      exact hl.symm
  have hseqX_pos : ∀ ⦃i j : ℕ⦄, i < j →
      φPos.eval (LinAtom.eval (extend4 (seqX i) (seqX j) z (Fin.elim0 : Fin 0 → ℝ))) := by
    intro i j hij
    rw [eval_ramseyLRAPosBody]
    exact (eval_ramseySubstBody_iff inp _ _ _ _ _ _ z).mpr (hseq_edge hij)
  let colorFn : ℕ → ℕ → (Fin N → Bool) := fun i j k =>
    decide ((atoms[k.val]'k.isLt).eval (extend4 (seqX i) (seqX j) z (Fin.elim0 : Fin 0 → ℝ)))
  obtain ⟨col, φ, hφ_mono, hcol⟩ := ramsey_subseq colorFn
  let isLtSel : Fin N → Bool := fun k =>
    match atoms[k.val]'k.isLt with
    | .lt _ => col k
    | .eq _ => false
  let isEqSel : Fin N → Bool := fun k =>
    match atoms[k.val]'k.isLt with
    | .lt _ => false
    | .eq _ => col k
  let selLt : List (Fin N) := (List.finRange N).filter isLtSel
  let selEq : List (Fin N) := (List.finRange N).filter isEqSel
  let sys := mkSelectedRealSys ℝ d' m atoms selLt selEq
  have hsys_clique : HasInfiniteClique (sys.Holds z) := by
    refine ⟨seqX ∘ φ, hseqX_inj.comp hφ_mono.injective,
      fun i j hij => ⟨fun idx => ?_, fun idx => ?_⟩⟩
    · have hmem : selLt[idx.val]'idx.isLt ∈ selLt := List.getElem_mem idx.isLt
      rw [List.mem_filter] at hmem
      have hfilt := hmem.2
      dsimp only [isLtSel] at hfilt
      split at hfilt
      · next e heq =>
        have htr : (atoms[(selLt[idx.val]'idx.isLt).val]'(selLt[idx.val]'idx.isLt).isLt).eval
            (extend4 (seqX (φ i)) (seqX (φ j)) z (Fin.elim0 : Fin 0 → ℝ)) := by
          have hc := congrFun (hcol hij) (selLt[idx.val]'idx.isLt)
          dsimp only [colorFn] at hc
          rw [hfilt] at hc
          exact of_decide_eq_true hc
        rw [heq] at htr
        have hev := eval_extend4_eq_sub_fieldDot e (seqX (φ i)) (seqX (φ j)) z
        simp only [LinAtom.eval_lt] at htr
        simp only [sys, mkSelectedRealSys, heq, LinAtom.expr, Function.comp_apply]
        linarith
      · simp at hfilt
    · have hmem : selEq[idx.val]'idx.isLt ∈ selEq := List.getElem_mem idx.isLt
      rw [List.mem_filter] at hmem
      have hfilt := hmem.2
      dsimp only [isEqSel] at hfilt
      split at hfilt
      · simp at hfilt
      · next e heq =>
        have htr : (atoms[(selEq[idx.val]'idx.isLt).val]'(selEq[idx.val]'idx.isLt).isLt).eval
            (extend4 (seqX (φ i)) (seqX (φ j)) z (Fin.elim0 : Fin 0 → ℝ)) := by
          have hc := congrFun (hcol hij) (selEq[idx.val]'idx.isLt)
          dsimp only [colorFn] at hc
          rw [hfilt] at hc
          exact of_decide_eq_true hc
        rw [heq] at htr
        have hev := eval_extend4_eq_sub_fieldDot e (seqX (φ i)) (seqX (φ j)) z
        simp only [LinAtom.eval_eq] at htr
        simp only [RealSystem.eqHolds_iff, sys, mkSelectedRealSys, heq, LinAtom.expr,
          Function.comp_apply]
        linarith
  obtain ⟨p, hadm, aSeq, haSeq⟩ := (real_clique_iff_admissible_compatible sys z).mp hsys_clique
  obtain ⟨a, dc, dinf, hcomp⟩ := (real_compatible_iff_vectors sys p z).mp ⟨aSeq, haSeq⟩
  let qVal : ℕ → ℝ := fun k =>
    if hk : k < N then if col ⟨k, hk⟩ then 1 else 0 else 0
  let profVal : ℕ → ℕ → ℝ := fun k off =>
    if hk : k < N then
      if hmem : (⟨k, hk⟩ : Fin N) ∈ selLt then
        let idx : Fin selLt.length := ⟨selLt.idxOf ⟨k, hk⟩, List.idxOf_lt_length_of_mem hmem⟩
        match off with
        | 1 => p.ρ idx
        | 2 => p.σ idx
        | 3 => ((p.tρ idx).code : ℝ)
        | _ => ((p.tσ idx).code : ℝ)
      else
        match off with
        | 1 => 0
        | 2 => 0
        | 3 => ((-2 : ℤ) : ℝ)
        | _ => ((2 : ℤ) : ℝ)
    else 0
  let bound : Fin (3 * d' + 5 * N) → ℝ := fun j =>
    if h1 : j.val < d' then a ⟨j.val, h1⟩
    else if h2 : j.val < 2 * d' then dc ⟨j.val - d', by omega⟩
    else if h3 : j.val < 3 * d' then dinf ⟨j.val - 2 * d', by omega⟩
    else
      let off := (j.val - 3 * d') % 5
      let k := (j.val - 3 * d') / 5
      if off = 0 then qVal k else profVal k off
  let val : ℕ → ℝ := extend2 z bound
  have hval_z : ∀ i : Fin m, val i.val = z i := fun i => extend2_left z bound i.isLt
  have hva : ∀ i : Fin d', val (m + i.val) = a i := fun i => by
    have hlt : i.val < 3 * d' + 5 * N := by omega
    rw [show val (m + i.val) = bound ⟨i.val, hlt⟩ from extend2_right z bound hlt]
    simp [bound, i.isLt]
  have hvdc : ∀ i : Fin d', val (m + d' + i.val) = dc i := fun i => by
    have hlt : d' + i.val < 3 * d' + 5 * N := by omega
    have heq : m + d' + i.val = m + (d' + i.val) := by omega
    rw [heq, show val (m + (d' + i.val)) = bound ⟨d' + i.val, hlt⟩ from extend2_right z bound hlt]
    have h1 : ¬(d' + i.val < d') := by omega
    have h2 : d' + i.val < 2 * d' := by omega
    simp only [bound, h1, ↓reduceDIte, h2]
    congr 1; ext; dsimp; omega
  have hvdinf : ∀ i : Fin d', val (m + 2 * d' + i.val) = dinf i := fun i => by
    have hlt : 2 * d' + i.val < 3 * d' + 5 * N := by omega
    have heq : m + 2 * d' + i.val = m + (2 * d' + i.val) := by omega
    rw [heq, show val (m + (2 * d' + i.val)) = bound ⟨2 * d' + i.val, hlt⟩ from
      extend2_right z bound hlt]
    have h1 : ¬(2 * d' + i.val < d') := by omega
    have h2 : ¬(2 * d' + i.val < 2 * d') := by omega
    have h3 : 2 * d' + i.val < 3 * d' := by omega
    simp only [bound, h1, h2, ↓reduceDIte, h3]
    congr 1; ext; dsimp; omega
  have hval_q : ∀ k : Fin N, val (lraQVar m d' k.val) = if col k then 1 else 0 := fun k => by
    have hlt : 3 * d' + 5 * k.val < 3 * d' + 5 * N := by omega
    have heq : lraQVar m d' k.val = m + (3 * d' + 5 * k.val) := by dsimp [lraQVar]; omega
    rw [heq, show val (m + (3 * d' + 5 * k.val)) = bound ⟨3 * d' + 5 * k.val, hlt⟩ from
      extend2_right z bound hlt]
    have h1 : ¬(3 * d' + 5 * k.val < d') := by omega
    have h2 : ¬(3 * d' + 5 * k.val < 2 * d') := by omega
    have h3 : ¬(3 * d' + 5 * k.val < 3 * d') := by omega
    have hmod : (3 * d' + 5 * k.val - 3 * d') % 5 = 0 := by omega
    have hdiv : (3 * d' + 5 * k.val - 3 * d') / 5 = k.val := by omega
    simp only [bound, h1, h2, h3, ↓reduceDIte, hmod, hdiv, ↓reduceIte, qVal, k.isLt]
  have hval_prof : ∀ (k : Fin N) (off : ℕ), 1 ≤ off → off ≤ 4 →
      val (m + 3 * d' + 5 * k.val + off) = profVal k.val off := fun k off hlo hhi => by
    have hlt : 3 * d' + 5 * k.val + off < 3 * d' + 5 * N := by omega
    have heq : m + 3 * d' + 5 * k.val + off = m + (3 * d' + 5 * k.val + off) := by omega
    rw [heq, show val (m + (3 * d' + 5 * k.val + off)) =
      bound ⟨3 * d' + 5 * k.val + off, hlt⟩ from extend2_right z bound hlt]
    have h1 : ¬(3 * d' + 5 * k.val + off < d') := by omega
    have h2 : ¬(3 * d' + 5 * k.val + off < 2 * d') := by omega
    have h3 : ¬(3 * d' + 5 * k.val + off < 3 * d') := by omega
    have hmod : (3 * d' + 5 * k.val + off - 3 * d') % 5 = off := by omega
    have hdiv : (3 * d' + 5 * k.val + off - 3 * d') / 5 = k.val := by omega
    have hne0 : off ≠ 0 := by omega
    simp only [bound, h1, h2, h3, ↓reduceDIte, hmod, hdiv, hne0, ↓reduceIte]
  refine ⟨bound, ?_⟩
  change BoolFormula.eval (LinAtom.eval val)
    (.and (φPos.mapAtomsIdx fun k _ => LinAtom.mkEq (.var (lraQVar m d' k)) (.ofConst 1))
      (.and (BoolFormula.conjList ((List.range N).map fun k => mkBoolDom (lraQVar m d' k)))
        (.and (BoolFormula.conjList (atoms.zipIdx.map fun p => lraThetaAtom m d' p.2 p.1))
          (.and (liaStepNeZero m d')
            (BoolFormula.conjList (atoms.zipIdx.map fun p => lraGammaAtom m d' p.2 p.1))))))
  simp only [    BoolFormula.eval_and]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hpos01 := hseqX_pos (show φ 0 < φ 1 from hφ_mono (by omega))
    have hev_iff : ∀ (k : ℕ) (hk : k < φPos.atoms.length),
        (LinAtom.mkEq (.var (lraQVar m d' k)) (.ofConst 1)).eval val ↔
        (φPos.atoms[k]'hk).eval
          (extend4 (seqX (φ 0)) (seqX (φ 1)) z (Fin.elim0 : Fin 0 → ℝ)) := by
      intro k hk
      have hc := congrFun (hcol (show (0 : ℕ) < 1 by omega)) ⟨k, hk⟩
      dsimp only [colorFn] at hc
      simp only [eval_mkEq_iff, LinExpr.eval_var, LinExpr.eval_ofConst, Int.cast_one,
        hval_q ⟨k, hk⟩]
      cases hck : col ⟨k, hk⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_ne_one, false_iff]
        rw [hck] at hc
        exact of_decide_eq_false hc
      · simp only [↓reduceIte, true_iff]
        rw [hck] at hc
        exact of_decide_eq_true hc
    exact (BoolFormula.eval_mapAtomsIdx _ _ _ φPos hev_iff).mpr hpos01
  · rw [BoolFormula.eval_conjList]
    intro ψ hψ
    rw [List.mem_map] at hψ
    obtain ⟨k, hk_mem, rfl⟩ := hψ
    rw [List.mem_range] at hk_mem
    simp only [eval_mkBoolDom,       hval_q ⟨k, hk_mem⟩]
    cases col ⟨k, hk_mem⟩ <;> simp
  · rw [BoolFormula.eval_conjList]
    intro ψ hψ
    rw [List.mem_map] at hψ
    obtain ⟨⟨a_k, k⟩, hmem, rfl⟩ := hψ
    obtain ⟨hk_lt, ha_eq⟩ : k < N ∧ atoms[k]? = some a_k := by
      rw [List.mem_iff_getElem] at hmem
      obtain ⟨j, hj, hget⟩ := hmem
      simp only [List.length_zipIdx] at hj
      simp only [List.getElem_zipIdx, zero_add, Prod.mk.injEq] at hget
      obtain ⟨rfl, rfl⟩ := hget
      exact ⟨hj, by rw [List.getElem?_eq_getElem hj]⟩
    cases a_k with
    | eq _ => simp [lraThetaAtom]
    | lt e =>
      have hρ := hval_prof ⟨k, hk_lt⟩ 1 (by omega) (by omega)
      have hσ := hval_prof ⟨k, hk_lt⟩ 2 (by omega) (by omega)
      have htρ := hval_prof ⟨k, hk_lt⟩ 3 (by omega) (by omega)
      have htσ := hval_prof ⟨k, hk_lt⟩ 4 (by omega) (by omega)
      dsimp only [lraThetaAtom, lraThetaLt]
      simp only [BoolFormula.eval_atom,         BoolFormula.eval_not, BoolFormula.eval_and,
        BoolFormula.eval_or, BoolFormula.eval_imp,
          mkDom5, mkDom4, eval_mkEqInt_iff,
        eval_mkLt_iff, eval_mkLe_iff, LinExpr.eval_var, LinExpr.eval_add]
      change _ ∧ _ ∧ _ ∧ _ ∧ _
      have hρ' : val (lraRhoVar m d' k) = profVal k 1 := hρ
      have hσ' : val (lraSigmaVar m d' k) = profVal k 2 := hσ
      have htρ' : val (lraTRhoVar m d' k) = profVal k 3 := htρ
      have htσ' : val (lraTSigmaVar m d' k) = profVal k 4 := htσ
      rw [hρ', hσ', htρ', htσ']
      by_cases hmem_lt : (⟨k, hk_lt⟩ : Fin N) ∈ selLt
      · let idx : Fin selLt.length := ⟨selLt.idxOf ⟨k, hk_lt⟩,
          List.idxOf_lt_length_of_mem hmem_lt⟩
        have hidx_get : selLt[idx.val]'idx.isLt = ⟨k, hk_lt⟩ := List.getElem_idxOf idx.isLt
        have ha_idx :
            atoms[(selLt[idx.val]'idx.isLt).val]'(selLt[idx.val]'idx.isLt).isLt = .lt e := by
          rw [hidx_get]
          rw [List.getElem?_eq_getElem hk_lt] at ha_eq
          exact Option.some.inj ha_eq
        have hp1 : profVal k 1 = p.ρ idx := by simp [profVal, hk_lt, hmem_lt, idx]
        have hp2 : profVal k 2 = p.σ idx := by simp [profVal, hk_lt, hmem_lt, idx]
        have hp3 : profVal k 3 = ((p.tρ idx).code : ℝ) := by simp [profVal, hk_lt, hmem_lt, idx]
        have hp4 : profVal k 4 = ((p.tσ idx).code : ℝ) := by simp [profVal, hk_lt, hmem_lt, idx]
        rw [hp1, hp2, hp3, hp4]
        obtain ⟨hσne, hinf, hstrict, hweak⟩ := hadm idx
        have htz : (liaTZExpr d' m e).eval val = fieldDot (sys.t idx) z + sys.h idx := by
          have h1 := eval_liaTZExpr_eq_fieldDot (d' := d') (m := m) e val z hval_z
          simpa only [sys, mkSelectedRealSys, ha_idx, LinAtom.expr] using h1
        rw [htz]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · cases p.tρ idx <;> simp
        · cases ht : p.tσ idx with
          | negInf => exact absurd ht hσne
          | dec | const | inc | posInf => simp
        · intro h2
          have ht2 : p.tρ idx = .posInf :=
            (convType_eq_iff_code_eq (K := ℝ) (t₂ := .posInf)).mp h2
          rw [hinf ht2]; rfl
        · rintro (⟨h1 | h1, h2 | h2⟩ | ⟨h1, h2⟩)
          · have h1' := (convType_eq_iff_code_eq (K := ℝ) (t₂ := .dec)).mp h1
            have h2' := (convType_eq_iff_code_eq (K := ℝ) (t₂ := .const)).mp h2
            have := hstrict (Or.inl ⟨Or.inl h1', Or.inl h2'⟩); linarith
          · have h1' := (convType_eq_iff_code_eq (K := ℝ) (t₂ := .dec)).mp h1
            have h2' := (convType_eq_iff_code_eq (K := ℝ) (t₂ := .inc)).mp h2
            have := hstrict (Or.inl ⟨Or.inl h1', Or.inr h2'⟩); linarith
          · have h1' := (convType_eq_iff_code_eq (K := ℝ) (t₂ := .const)).mp h1
            have h2' := (convType_eq_iff_code_eq (K := ℝ) (t₂ := .const)).mp h2
            have := hstrict (Or.inl ⟨Or.inr h1', Or.inl h2'⟩); linarith
          · have h1' := (convType_eq_iff_code_eq (K := ℝ) (t₂ := .const)).mp h1
            have h2' := (convType_eq_iff_code_eq (K := ℝ) (t₂ := .inc)).mp h2
            have := hstrict (Or.inl ⟨Or.inr h1', Or.inr h2'⟩); linarith
          · have h1' := (convType_eq_iff_code_eq (K := ℝ) (t₂ := .dec)).mp h1
            have h2' := (convType_eq_iff_code_eq (K := ℝ) (t₂ := .dec)).mp h2
            have := hstrict (Or.inr ⟨h1', h2'⟩); linarith
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · have h1' := (convType_eq_iff_code_eq (K := ℝ) (t₂ := .const)).mp h1
            have h2' := (convType_eq_iff_code_eq (K := ℝ) (t₂ := .dec)).mp h2
            have := hweak (Or.inl ⟨h1', h2'⟩); linarith
          · have h1' := (convType_eq_iff_code_eq (K := ℝ) (t₂ := .inc)).mp h1
            have h2' : p.tσ idx ≠ .posInf := fun heq2 => h2 (by rw [heq2]; rfl)
            have := hweak (Or.inr ⟨h1', h2'⟩); linarith
      · simp only [profVal, hk_lt, ↓reduceDIte, hmem_lt, Int.cast_neg, Int.cast_ofNat,
          Int.cast_one, Int.cast_zero]
        refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
        · rintro (⟨h1 | h1, _⟩ | ⟨h1, _⟩) <;> norm_num at h1
        · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> norm_num at h1
  · obtain ⟨l, hl⟩ : ∃ l : Fin d', dc l ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hcomp.1 (funext hall)
    rw [liaStepNeZero_eq, BoolFormula.eval_disjList]
    refine ⟨.not (.atom (LinAtom.mkEq (.var (m + d' + l.val)) .zero)),
      List.mem_map.mpr ⟨l.val, List.mem_range.mpr l.isLt, rfl⟩, ?_⟩
    simp only [BoolFormula.eval_atom,       BoolFormula.eval_not, eval_mkEq_iff,
        LinExpr.eval_var, LinExpr.eval_zero, hvdc l]
    exact hl
  · rw [BoolFormula.eval_conjList]
    intro ψ hψ
    rw [List.mem_map] at hψ
    obtain ⟨⟨a_k, k⟩, hmem, rfl⟩ := hψ
    obtain ⟨hk_lt, ha_eq⟩ : k < N ∧ atoms[k]? = some a_k := by
      rw [List.mem_iff_getElem] at hmem
      obtain ⟨j, hj, hget⟩ := hmem
      simp only [List.length_zipIdx] at hj
      simp only [List.getElem_zipIdx, zero_add, Prod.mk.injEq] at hget
      obtain ⟨rfl, rfl⟩ := hget
      exact ⟨hj, by rw [List.getElem?_eq_getElem hj]⟩
    have ha_get : atoms[k]'hk_lt = a_k := by
      rw [List.getElem?_eq_getElem hk_lt] at ha_eq
      exact Option.some.inj ha_eq
    cases a_k with
    | lt e =>
      simp only [lraGammaAtom, lraGammaLt, BoolFormula.eval_atom,         BoolFormula.eval_and,
        BoolFormula.eval_or,
          BoolFormula.eval_imp, eval_mkEqInt_iff,
        eval_mkEq_iff, eval_mkLt_iff, LinExpr.eval_var, LinExpr.eval_zero, Int.cast_one,
        hval_q ⟨k, hk_lt⟩]
      intro hq1
      have hcolk : col ⟨k, hk_lt⟩ = true := by
        cases hc : col ⟨k, hk_lt⟩
        · simp [hc] at hq1
        · rfl
      have hmem_lt : (⟨k, hk_lt⟩ : Fin N) ∈ selLt := by
        rw [List.mem_filter]
        exact ⟨List.mem_finRange _, by simp [isLtSel, ha_get, hcolk]⟩
      let idx : Fin selLt.length := ⟨selLt.idxOf ⟨k, hk_lt⟩,
        List.idxOf_lt_length_of_mem hmem_lt⟩
      have hidx_get : selLt[idx.val]'idx.isLt = ⟨k, hk_lt⟩ := List.getElem_idxOf idx.isLt
      have ha_idx :
          atoms[(selLt[idx.val]'idx.isLt).val]'(selLt[idx.val]'idx.isLt).isLt = .lt e := by
        rw [hidx_get]; exact ha_get
      have hρ' : val (lraRhoVar m d' k) = p.ρ idx := by
        dsimp only [lraRhoVar]
        rw [hval_prof ⟨k, hk_lt⟩ 1 (by omega) (by omega)]; simp [profVal, hk_lt, hmem_lt, idx]
      have hσ' : val (lraSigmaVar m d' k) = p.σ idx := by
        dsimp only [lraSigmaVar]
        rw [hval_prof ⟨k, hk_lt⟩ 2 (by omega) (by omega)]; simp [profVal, hk_lt, hmem_lt, idx]
      have htρ' : val (lraTRhoVar m d' k) = ((p.tρ idx).code : ℝ) := by
        dsimp only [lraTRhoVar]
        rw [hval_prof ⟨k, hk_lt⟩ 3 (by omega) (by omega)]; simp [profVal, hk_lt, hmem_lt, idx]
      have htσ' : val (lraTSigmaVar m d' k) = ((p.tσ idx).code : ℝ) := by
        dsimp only [lraTSigmaVar]
        rw [hval_prof ⟨k, hk_lt⟩ 4 (by omega) (by omega)]; simp [profVal, hk_lt, hmem_lt, idx]
      have hra : (liaRExpr d' m e).eval val = fieldDot (sys.r idx) a := by
        simpa only [sys, mkSelectedRealSys, ha_idx, LinAtom.expr] using
          eval_liaRExpr_eq_fieldDot e val a hva
      have hrdc : (liaRExpr d' (m + d') e).eval val = fieldDot (sys.r idx) dc := by
        simpa only [sys, mkSelectedRealSys, ha_idx, LinAtom.expr] using
          eval_liaRExpr_eq_fieldDot e val dc hvdc
      have hrdinf : (liaRExpr d' (m + 2 * d') e).eval val = fieldDot (sys.r idx) dinf := by
        simpa only [sys, mkSelectedRealSys, ha_idx, LinAtom.expr] using
          eval_liaRExpr_eq_fieldDot e val dinf hvdinf
      have hsa : (liaSExpr d' m e).eval val = fieldDot (sys.s idx) a := by
        simpa only [sys, mkSelectedRealSys, ha_idx, LinAtom.expr] using
          eval_liaSExpr_eq_fieldDot e val a hva
      have hsdc : (liaSExpr d' (m + d') e).eval val = fieldDot (sys.s idx) dc := by
        simpa only [sys, mkSelectedRealSys, ha_idx, LinAtom.expr] using
          eval_liaSExpr_eq_fieldDot e val dc hvdc
      have hsdinf : (liaSExpr d' (m + 2 * d') e).eval val = fieldDot (sys.s idx) dinf := by
        simpa only [sys, mkSelectedRealSys, ha_idx, LinAtom.expr] using
          eval_liaSExpr_eq_fieldDot e val dinf hvdinf
      obtain ⟨_, hcA, hcDC, hcInf, _⟩ := hcomp
      obtain ⟨hA1, hA2⟩ := hcA idx
      obtain ⟨hDC1, hDC2, hDC3, hDC4, hDC5, hDC6⟩ := hcDC idx
      obtain ⟨hI1, hI2, hI3, hI4, hI5, hI6⟩ := hcInf idx
      rw [hρ', hσ', htρ', htσ', hra, hrdc, hrdinf, hsa, hsdc, hsdinf]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
      · rintro (h | h)
        · have ht := (convType_eq_iff_code_eq (K := ℝ) (t₂ := .dec)).mp h
          exact ⟨hA1 (by simp [ht]), hI1 (by simp [ht])⟩
        · have ht := (convType_eq_iff_code_eq (K := ℝ) (t₂ := .inc)).mp
            (by simpa using h)
          exact ⟨hA1 (by simp [ht]), hI1 (by simp [ht])⟩
      · rintro (h | h)
        · have ht := (convType_eq_iff_code_eq (K := ℝ) (t₂ := .dec)).mp h
          exact ⟨hA2 (by simp [ht]), hI2 (by simp [ht])⟩
        · have ht := (convType_eq_iff_code_eq (K := ℝ) (t₂ := .inc)).mp
            (by simpa using h)
          exact ⟨hA2 (by simp [ht]), hI2 (by simp [ht])⟩
      · intro h
        have ht := (convType_eq_iff_code_eq (K := ℝ) (t₂ := .const)).mp h
        exact ⟨hA1 (by simp [ht]), hDC3 ht,
          hI1 (by simp [ht])⟩
      · intro h
        have ht := (convType_eq_iff_code_eq (K := ℝ) (t₂ := .const)).mp h
        exact ⟨hA2 (by simp [ht]), hDC6 ht,
          hI2 (by simp [ht])⟩
      · intro h; exact hDC2 ((convType_eq_iff_code_eq (K := ℝ) (t₂ := .dec)).mp h)
      · intro h
        exact hDC1 ((convType_eq_iff_code_eq (K := ℝ) (t₂ := .inc)).mp
          (by simpa using h))
      · intro h; exact hDC5 ((convType_eq_iff_code_eq (K := ℝ) (t₂ := .dec)).mp h)
      · intro h
        exact hDC4 ((convType_eq_iff_code_eq (K := ℝ) (t₂ := .inc)).mp
          (by simpa using h))
      · intro h; exact hI4 ((convType_eq_iff_code_eq (K := ℝ) (t₂ := .negInf)).mp h)
      · intro h; exact hI3 ((convType_eq_iff_code_eq (K := ℝ) (t₂ := .posInf)).mp h)
      · intro h; exact hI6 ((convType_eq_iff_code_eq (K := ℝ) (t₂ := .negInf)).mp h)
      · intro h; exact hI5 ((convType_eq_iff_code_eq (K := ℝ) (t₂ := .posInf)).mp h)
    | eq e =>
      simp only [lraGammaAtom, lraGammaEq, BoolFormula.eval_atom,
        BoolFormula.eval_and,           BoolFormula.eval_imp, eval_mkEqInt_iff,
        eval_mkEq_iff, LinExpr.eval_sub, LinExpr.eval_zero, Int.cast_one, hval_q ⟨k, hk_lt⟩]
      intro hq1
      have hcolk : col ⟨k, hk_lt⟩ = true := by
        cases hc : col ⟨k, hk_lt⟩
        · simp [hc] at hq1
        · rfl
      have hmem_eq : (⟨k, hk_lt⟩ : Fin N) ∈ selEq := by
        rw [List.mem_filter]
        exact ⟨List.mem_finRange _, by simp [isEqSel, ha_get, hcolk]⟩
      let idx : Fin selEq.length := ⟨selEq.idxOf ⟨k, hk_lt⟩,
        List.idxOf_lt_length_of_mem hmem_eq⟩
      have hidx_get : selEq[idx.val]'idx.isLt = ⟨k, hk_lt⟩ := List.getElem_idxOf idx.isLt
      have ha_idx :
          atoms[(selEq[idx.val]'idx.isLt).val]'(selEq[idx.val]'idx.isLt).isLt = .eq e := by
        rw [hidx_get]; exact ha_get
      have hua : (liaRExpr d' m e).eval val = fieldDot (sys.u idx) a := by
        simpa only [sys, mkSelectedRealSys, ha_idx, LinAtom.expr] using
          eval_liaRExpr_eq_fieldDot e val a hva
      have hudc : (liaRExpr d' (m + d') e).eval val = fieldDot (sys.u idx) dc := by
        simpa only [sys, mkSelectedRealSys, ha_idx, LinAtom.expr] using
          eval_liaRExpr_eq_fieldDot e val dc hvdc
      have hudinf : (liaRExpr d' (m + 2 * d') e).eval val = fieldDot (sys.u idx) dinf := by
        simpa only [sys, mkSelectedRealSys, ha_idx, LinAtom.expr] using
          eval_liaRExpr_eq_fieldDot e val dinf hvdinf
      have hva' : (liaSExpr d' m e).eval val = fieldDot (sys.v idx) a := by
        simpa only [sys, mkSelectedRealSys, ha_idx, LinAtom.expr] using
          eval_liaSExpr_eq_fieldDot e val a hva
      have hvdc' : (liaSExpr d' (m + d') e).eval val = fieldDot (sys.v idx) dc := by
        simpa only [sys, mkSelectedRealSys, ha_idx, LinAtom.expr] using
          eval_liaSExpr_eq_fieldDot e val dc hvdc
      have hvdinf' : (liaSExpr d' (m + 2 * d') e).eval val = fieldDot (sys.v idx) dinf := by
        simpa only [sys, mkSelectedRealSys, ha_idx, LinAtom.expr] using
          eval_liaSExpr_eq_fieldDot e val dinf hvdinf
      have hwz : (liaTZExpr d' m e).eval val = fieldDot (sys.w idx) z + sys.dConst idx := by
        simpa only [sys, mkSelectedRealSys, ha_idx, LinAtom.expr] using
          eval_liaTZExpr_eq_fieldDot (d' := d') (m := m) e val z hval_z
      rw [hua, hudc, hudinf, hva', hvdc', hvdinf', hwz]
      exact hcomp.2.2.2.2 idx

/-- **Theorem `thm:real-main`** (semantic equivalence, `main.tex:1332-1335` & `1614-1691`):
`elimRamseyLRA inp` is satisfied at `z : Fin inp.numFree → ℝ` iff `inp.Holds ℝ z`. -/
theorem elimRamseyLRA_sat_iff_real (inp : RamseyLinInput) (z : Fin inp.numFree → ℝ) :
    (elimRamseyLRA inp).Sat ℝ z ↔ inp.Holds ℝ z :=
  ⟨elimRamseyLRA_sound inp z, elimRamseyLRA_complete_real inp z⟩

end Papers.arxiv_2311_04031
